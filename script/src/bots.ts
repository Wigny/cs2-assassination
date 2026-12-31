// Bots play the objective (docs/mode.md, "Bots"): a bot VIP goes to the helicopter, the CTs stay with the VIP, the Ts go to
// where one of them last saw it, and otherwise keep moving between their starts. The behaviour itself is
// addon/scripts/ai/assassination/bt_default.kv3; a behaviour tree can walk to a named entity, so this file only keeps
// a few markers in place.
import { Console, Entities, Instance, type CSPlayerPawn, type Entity, type Vector } from 'cs_script/point_script';
import { ENT, TEAM_T } from './constants';

const TREE = 'scripts/ai/assassination/bt_default.kv3';
const VIP_GOAL = 'assassination_bot_vip_goal'; // where a bot VIP goes
const POINT = 'assassination_bot_point';   // where the CTs that lead go
const COVER = 'assassination_bot_cover';   // where the other CTs go
const HUNT = 'assassination_bot_hunt';     // where the Ts go
const AHEAD = 500, CATCH_UP = 400;   // the lead waits this far ahead of the VIP, until the VIP is this near
const BEHIND = 200, TRAIL = 60;      // cover stays this far back on the VIP's own path; how many steps of it are kept
const IN_THE_WAY = 120, STEP = 250;  // a bot nearer than this moves this far off
const ASIDE_SECONDS = 1;
const SET_OUT = 300;                  // a lead waits for the VIP only after it has gone this far from its start
const LEADS_FROM = 100;               // a bot VIP follows the first bot that moves this much farther away from it,
const BEHIND_LEAD = 300;              // this far back on that bot's own path
const TOO_FAR = 700;                  // it stops when a person who is coming after it is farther than this
const PATIENCE_SECONDS = 5, ALONE_SECONDS = 5;   // it stands this long at most, then walks alone this long: standing in the open gets it killed
const STUCK_SECONDS = 3;         // escorts that stand this long far from the VIP go to the escape, until the VIP has moved on by AHEAD
const SEE_EVERY_SECONDS = 0.5;
const LOST_AFTER_SECONDS = 6;   // then the Ts search on, on the VIP's way to the helicopter
const PATROL_SECONDS = 15;      // how long the Ts stay around one place, so they never camp

let lastSeen: Vector | undefined;
let patrolled: Entity | undefined;
let nextLook = 0;
let nextPatrol = 0;
let leadWaits: Vector | undefined;   // where the lead waits now
let trail: Vector[] = [];            // the VIP's path, newest last
let asideUntil = 0;
let lead: CSPlayerPawn | undefined;  // the bot that a bot VIP follows
const walked = new Map<CSPlayerPawn, { away: number; start: Vector; path: Vector[] }>();   // each bot's path, and how far from the VIP it began
let rest: { at: Vector; since: number } | undefined;   // where a bot VIP stands, and since when
let aloneUntil = 0;
let led = false;                     // it has had a lead this round
let stood: { places: Vector[]; since: number } | undefined;   // where the escorts were when they last moved
let detour: Vector | undefined;      // where the VIP was when they found no way to it
let regroup = false;                 // the leads took another way than the VIP: they come back to it
let turnedBack = false;              // the VIP walks back along its own path

export function useTree(): void { Console.SetConvar('mp_bot_ai_bt', TREE); }

function marker(name: string, at: Vector): void {
  const found: Entity | undefined = Entities.FindByName(name)[0];
  if (found) found.Teleport({ position: at });
  else Entities.Spawn([{ classname: 'info_target', origin: at, targetname: name }]);
}

const flat = (a: Vector, b: Vector): number => Math.hypot(a.x - b.x, a.y - b.y);
const apart = (a: Vector, b: Vector): number => Math.hypot(a.x - b.x, a.y - b.y, a.z - b.z);

/** Where a bot VIP goes: after the lead, on the lead's own path, so it is never the first. It waits for a lead and for the people. */
function vipGoal(vip: CSPlayerPawn, bots: CSPlayerPawn[], people: CSPlayerPawn[], goal: Vector): Vector {
  const now = Instance.GetGameTime(), at = vip.GetAbsOrigin();
  if (bots.length + people.length === 0) return goal;
  if (lead && !bots.includes(lead)) lead = undefined;
  if (!lead) {
    // At first the VIP stands, so a bot that gets farther away leads, whichever way the road turns. Later a bot may just have fallen behind.
    lead = bots.find((c) => {
      const p = c.GetAbsOrigin();
      return led ? apart(p, at) > LEADS_FROM && flat(p, goal) < flat(at, goal) : apart(p, at) > (walked.get(c)?.away ?? Infinity) + LEADS_FROM;
    });
    if (lead) led = true;
  }
  // Whatever it waits for, it does not stand in one place for long.
  if (!rest || apart(rest.at, at) > 150) rest = { at, since: now };
  if (now < aloneUntil) return goal;
  if (now - rest.since > PATIENCE_SECONDS) {
    aloneUntil = now + ALONE_SECONDS; led = true; rest = undefined; lead = undefined;
    return goal;
  }
  // Only for a person who is behind and on the way: waiting for one who stands, or is ahead, could last for ever.
  const comes = (c: CSPlayerPawn): boolean => {
    const v = c.GetAbsVelocity();
    return Math.hypot(v.x, v.y) > 50 && flat(c.GetAbsOrigin(), goal) > flat(at, goal);
  };
  if (!lead || people.some((c) => apart(c.GetAbsOrigin(), at) > TOO_FAR && comes(c))) return at;
  const p = lead.GetAbsOrigin(), own = walked.get(lead)!;
  if (apart(p, goal) < BEHIND_LEAD) return goal;
  // Drop what the VIP has walked already, so a lead that comes back does not pull it back, then go to the last point that is
  // far enough behind the lead.
  let near = 0;
  own.path.forEach((q, i) => { if (apart(q, at) <= apart(own.path[near]!, at)) near = i; });
  if (apart(own.path[near]!, at) < BEHIND_LEAD) own.path = own.path.slice(near);
  if (apart(p, at) < BEHIND_LEAD) return at;
  return [...own.path].reverse().find((q) => apart(q, p) > BEHIND_LEAD) ?? at;
}

/**
 * Where the CTs go. The lead walks ahead towards the escape and waits there for the VIP, the others cover from behind and get
 * out of the way. A person who is the VIP decides where to go; a bot goes to the escape, with its escort.
 */
function guard(vip: CSPlayerPawn, cts: CSPlayerPawn[]): void {
  const at = vip.GetAbsOrigin(), goal = Entities.FindByName(ENT.escape)[0]?.GetAbsOrigin() ?? at;
  const botVip = vip.GetPlayerController()?.IsBot() !== false;
  const bots = cts.filter((c) => c !== vip && c.GetPlayerController()?.IsBot());
  for (const c of bots) {
    const p = c.GetAbsOrigin(), known = walked.get(c);
    if (!known) walked.set(c, { away: apart(p, at), start: p, path: [p] });
    else if (apart(known.path[known.path.length - 1]!, p) > 20) known.path.push(p);
  }
  const v = vip.GetAbsVelocity();
  /** In front of a VIP that walks, whichever way it takes; towards the helicopter while it stands. */
  const ahead = (p: Vector): boolean => Math.hypot(v.x, v.y) > 50
    ? (p.x - at.x) * v.x + (p.y - at.y) * v.y > 0 : flat(p, goal) < flat(at, goal);
  if (leadWaits && (apart(leadWaits, at) < CATCH_UP || !ahead(leadWaits))) leadWaits = undefined;
  const places = bots.map((c) => c.GetAbsOrigin());
  // Some start this far ahead. If they waited there, while a bot VIP waits for one of them to set out, nobody would ever move.
  if (!botVip || lead) {
    leadWaits ??= bots.filter((c) => apart(c.GetAbsOrigin(), walked.get(c)!.start) > SET_OUT).map((c) => c.GetAbsOrigin())
      .find((p) => apart(p, at) > AHEAD && apart(p, at) < 2 * AHEAD && ahead(p));
  }
  const farthest = Math.max(0, ...places.filter((p) => flat(p, goal) < flat(at, goal)).map((p) => apart(p, at)));
  if (farthest > 2 * AHEAD) regroup = true; else if (farthest < AHEAD) regroup = false;

  const last = trail[trail.length - 1];
  if (!last || apart(last, at) > 20) {
    // Walking back along its own path unwinds it, so the place retreats before the VIP.
    const back = trail.findIndex((p, i) => i < trail.length - 3 && apart(p, at) < 40);
    turnedBack = back >= 0;
    if (turnedBack) trail.length = back;
    trail.push(at);
    if (trail.length > TRAIL) trail.shift();
  }
  const behind = [...trail].reverse().find((p) => apart(p, at) > BEHIND) ?? trail[0] ?? at;
  const people = cts.filter((c) => c !== vip && !bots.includes(c));
  marker(VIP_GOAL, botVip ? vipGoal(vip, bots, people, goal) : behind);
  const now = Instance.GetGameTime();
  // A person can go where bots find no way to. Then they would stand where they are: they go on to the escape, and try again
  // when the VIP is elsewhere.
  if (!stood || stood.places.length !== places.length || places.some((p, i) => apart(p, stood!.places[i]!) > 50)) stood = { places, since: now };
  if (places.length > 0 && now - stood.since > STUCK_SECONDS && places.every((p) => apart(p, at) > 2 * AHEAD)) {
    detour = at; stood = undefined;
  }
  if (detour && (apart(detour, at) > AHEAD || places.some((p) => apart(p, at) < AHEAD))) detour = undefined;
  if (detour) { marker(POINT, goal); marker(COVER, goal); return; }
  marker(POINT, regroup ? behind : leadWaits ?? goal);
  if (turnedBack) { marker(COVER, behind); return; }
  if (now < asideUntil) return;
  const inTheWay = bots.find((c) => apart(c.GetAbsOrigin(), at) < IN_THE_WAY);
  const aside = inTheWay && freePlace(vip, inTheWay);
  if (aside) asideUntil = now + ASIDE_SECONDS;
  marker(COVER, aside ?? behind);
}

/** A place to step aside to: away from the VIP, or off its path when it walks; free of walls and with ground below. */
function freePlace(vip: CSPlayerPawn, bot: CSPlayerPawn): Vector | undefined {
  const at = vip.GetAbsOrigin(), from = bot.GetAbsOrigin(), v = vip.GetAbsVelocity();
  let away = Math.atan2(from.y - at.y, from.x - at.x);
  if (Math.hypot(v.x, v.y) > 50) {
    const path = Math.atan2(v.y, v.x);
    away = path + (Math.sin(away - path) < 0 ? -1 : 1) * 1.2;
  }
  for (const turn of [0, 0.6, -0.6, 1.2, -1.2, 1.8, -1.8]) {
    const to = { x: from.x + STEP * Math.cos(away + turn), y: from.y + STEP * Math.sin(away + turn), z: from.z };
    const wall = Instance.TraceBox({ mins: { x: -16, y: -16, z: 20 }, maxs: { x: 16, y: 16, z: 70 }, start: from, end: to, ignorePlayers: true });
    if (wall.didHit) continue;
    const ground = Instance.TraceLine({ start: { ...to, z: to.z + 40 }, end: { ...to, z: to.z - 80 }, ignorePlayers: true });
    if (ground.didHit) return ground.end;
  }
  return undefined;
}

/**
 * To another of the Ts' starts. Once the VIP has been seen: only those nearer to the helicopter than it was, and the
 * helicopter itself. The Ts know no more than what one of them saw.
 */
function patrol(): void {
  const all = Entities.FindByClass('info_player_terrorist');
  const own = all.filter((e) => e.GetEntityName() === 'vip_t_spawn');
  let places = own.length > 0 ? own : all;
  const escape = Entities.FindByName(ENT.escape)[0];
  if (lastSeen && escape) {
    const goal = escape.GetAbsOrigin(), left = flat(lastSeen, goal);
    places = [...places.filter((e) => flat(e.GetAbsOrigin(), goal) < left), escape];
  }
  const fresh = places.filter((e) => e !== patrolled);
  const pool = fresh.length > 0 ? fresh : places;
  patrolled = pool[Math.floor(Math.random() * pool.length)];
  if (patrolled) marker(HUNT, patrolled.GetAbsOrigin());
}

export function roundStart(vip: CSPlayerPawn | undefined): void {
  lastSeen = undefined; patrolled = undefined; nextLook = 0;
  leadWaits = undefined; trail = []; asideUntil = 0; turnedBack = false;
  lead = undefined; walked.clear(); rest = undefined; aloneUntil = 0; led = false; regroup = false; stood = undefined; detour = undefined;
  nextPatrol = Instance.GetGameTime() + PATROL_SECONDS;
  patrol();
  if (vip) { guard(vip, []); marker(VIP_GOAL, vip.GetAbsOrigin()); return; }
  // No VIP (warmup, or no CT): the CTs go where the Ts are. Without its markers the tree fills the console with errors.
  const at = Entities.FindByName(HUNT)[0]?.GetAbsOrigin();
  if (at) for (const name of [VIP_GOAL, POINT, COVER]) marker(name, at);
}

function sees(t: CSPlayerPawn, vip: CSPlayerPawn): boolean {
  const from = t.GetEyePosition(), to = vip.GetEyePosition();
  const d = { x: to.x - from.x, y: to.y - from.y, z: to.z - from.z };
  const yaw = (t.GetEyeAngles().yaw * Math.PI) / 180;
  if (d.x * Math.cos(yaw) + d.y * Math.sin(yaw) < 0.5 * Math.hypot(d.x, d.y)) return false;   // 60 degrees each way
  const hit = Instance.TraceLine({ start: from, end: to, ignoreEntity: t });
  return !hit.didHit || hit.hitEntity === vip;
}

export function think(vip: CSPlayerPawn | undefined, ts: CSPlayerPawn[], cts: CSPlayerPawn[]): void {
  if (!vip) return;
  const now = Instance.GetGameTime();
  guard(vip, cts);
  if (now < nextLook) return;
  nextLook = now + SEE_EVERY_SECONDS;
  if (ts.some((t) => t.GetTeamNumber() === TEAM_T && sees(t, vip))) {
    lastSeen = vip.GetAbsOrigin();
    nextPatrol = now + LOST_AFTER_SECONDS;
    marker(HUNT, lastSeen);
  } else if (now >= nextPatrol) {
    nextPatrol = now + PATROL_SECONDS;
    patrol();
  }
}
