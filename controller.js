// sunwrites-1 controller for battle.training Armor (s2 ladder + s3 families)
// Design:
//  - hello(): BFS distance field per objective (+ centre + own spawn) over tiles the
//    rules call passable (terrainSpeed > 0), so hulls path around water, rock, ruins
//    and Season 3 buildings instead of the starter's heading fan.
//  - Ground units are assigned to objectives every tick (hold / capture / contest):
//    an enemy-held point gets a contester even mid-fight, because a contested point
//    scores nothing for the holder. Excess hulls stack on the heaviest point.
//  - Contact memory with velocity estimates; direct guns lead their targets.
//  - Direct-fire hulls hold a range band; in s3 (moveDispersion) they halt to shoot,
//    in s2 they keep their speed. Friendly-fire lane check before firing (s3).
//  - Missile carrier keeps `target` every tick and fires only at full lock.
//  - Artillery fires at clusters with flight-time lead; everyone dodges `incoming`.
//  - Drone spots for the missile carrier and stays outside anti-air range.

const FP = 65536;
const FULL = 4096;

let rules, map, side, W, H;
let fields = [], centreField = null, spawnField = null, objectives0 = [];
let mem = {};
let tickNow = 0;

const DRAFT = ["missile", "mbt", "drone", "scout"];

function dist(ax, ay, bx, by) { return Math.hypot(bx - ax, by - ay); }
function angleTo(ax, ay, bx, by) { return Math.round((Math.atan2(by - ay, bx - ax) / (2 * Math.PI)) * FULL) & (FULL - 1); }
function angDiff(a, b) { let d = (b - a) & (FULL - 1); return d > FULL / 2 ? d - FULL : d; }
function passableTile(tx, ty) {
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return false;
  return (rules.terrainSpeed[map.terrain[ty * W + tx]] ?? 0) > 0;
}
function passable(x, y) { return passableTile(Math.floor(x / FP), Math.floor(y / FP)); }

function bfsField(tx0, ty0) {
  const f = new Uint16Array(W * H).fill(65535);
  if (!passableTile(tx0, ty0)) {
    let found = false;
    for (let r = 1; r < 6 && !found; r++)
      for (let dy = -r; dy <= r && !found; dy++)
        for (let dx = -r; dx <= r; dx++)
          if (passableTile(tx0 + dx, ty0 + dy)) { tx0 += dx; ty0 += dy; found = true; break; }
    if (!found) return f;
  }
  const q = new Int32Array(W * H); let qh = 0, qt = 0;
  const start = ty0 * W + tx0; f[start] = 0; q[qt++] = start;
  while (qh < qt) {
    const cur = q[qh++], cx = cur % W, cy = (cur / W) | 0, d = f[cur] + 1;
    if (cx > 0 && f[cur - 1] === 65535 && passableTile(cx - 1, cy)) { f[cur - 1] = d; q[qt++] = cur - 1; }
    if (cx < W - 1 && f[cur + 1] === 65535 && passableTile(cx + 1, cy)) { f[cur + 1] = d; q[qt++] = cur + 1; }
    if (cy > 0 && f[cur - W] === 65535 && passableTile(cx, cy - 1)) { f[cur - W] = d; q[qt++] = cur - W; }
    if (cy < H - 1 && f[cur + W] === 65535 && passableTile(cx, cy + 1)) { f[cur + W] = d; q[qt++] = cur + W; }
  }
  return f;
}
function fieldAt(f, x, y) {
  const tx = Math.floor(x / FP), ty = Math.floor(y / FP);
  if (tx < 0 || ty < 0 || tx >= W || ty >= H) return 65535;
  return f[ty * W + tx];
}
function gradientGoal(u, f, gx, gy) {
  const ctx = Math.floor(u.x / FP), cty = Math.floor(u.y / FP);
  const cur = fieldAt(f, u.x, u.y);
  let bx = gx, by = gy, bv = Infinity;
  const R = 2;
  for (let dy = -R; dy <= R; dy += R) for (let dx = -R; dx <= R; dx += R) {
    if (!dx && !dy) continue;
    const tx = ctx + dx, ty = cty + dy;
    if (tx < 0 || ty < 0 || tx >= W || ty >= H) continue;
    const v = f[ty * W + tx];
    if (v < bv) { bv = v; bx = tx * FP + FP / 2; by = ty * FP + FP / 2; }
  }
  if (bv === 65535 || bv >= cur + 4) return [gx, gy];
  return [bx, by];
}

function moveOrder(u, spec, gx, gy, field, opts) {
  opts = opts || {};
  const order = {};
  let wx = gx, wy = gy;
  if (field && u.kind !== "drone") { const g = gradientGoal(u, field, gx, gy); wx = g[0]; wy = g[1]; }
  let want = angleTo(u.x, u.y, wx, wy);
  if (u.kind !== "drone") {
    const offsets = [0, 256, -256, 512, -512, 768, -768, 1024, -1024, 1536, -1536];
    let ok = false;
    for (const off of offsets) {
      const a = (want + off) & (FULL - 1), rad = (a / FULL) * 2 * Math.PI;
      if (passable(u.x + Math.cos(rad) * FP * 1.6, u.y + Math.sin(rad) * FP * 1.6)) { want = a; ok = true; break; }
    }
    if (!ok) want = (want + 2048) & (FULL - 1);
  }
  const d = angDiff(u.heading, want);
  order.steer = Math.max(-FP, Math.min(FP, Math.round((d / Math.max(1, spec.turnRate)) * FP)));
  let thr = FP;
  if (Math.abs(d) > 640) thr = Math.round(FP * 0.25);
  else if (Math.abs(d) > 320) thr = Math.round(FP * 0.6);
  if (opts.slowNear && dist(u.x, u.y, gx, gy) < FP * 2) thr = Math.round(FP * 0.4);
  order.throttle = thr;
  if (u.blocked) { order.throttle = -FP; order.steer = FP; }
  return order;
}

function laneBlockedByFriend(u, tx, ty, friends) {
  const dx = tx - u.x, dy = ty - u.y, len2 = dx * dx + dy * dy;
  if (len2 === 0) return false;
  for (const f of friends) {
    if (f.id === u.id || !f.alive) continue;
    const t = ((f.x - u.x) * dx + (f.y - u.y) * dy) / len2;
    if (t < 0.08 || t > 0.98) continue;
    const px = u.x + dx * t, py = u.y + dy * t;
    if (dist(f.x, f.y, px, py) < FP * 1.3) return true;
  }
  return false;
}
function predicted(c, leadTicks) {
  const m = mem[c.id];
  if (!m) return [c.x, c.y];
  return [c.x + m.vx * leadTicks, c.y + m.vy * leadTicks];
}

globalThis.controller = {
  draft(h) {
    const d = h.draft;
    if (!d) return undefined;
    const cost = DRAFT.reduce((c, k) => c + (d.costs[k] ?? 99), 0);
    return cost <= d.budget && DRAFT.every(k => d.roster.includes(k)) ? DRAFT.slice() : undefined;
  },

  hello(h) {
    rules = h.rules; map = h.map; side = h.side; W = map.width; H = map.height;
    objectives0 = h.objectives || [];
    fields = objectives0.map(o => bfsField(Math.floor(o.x / FP), Math.floor(o.y / FP)));
    centreField = bfsField(Math.floor(W / 2), Math.floor(H / 2));
    const sp = map.spawns[side];
    spawnField = bfsField(sp[0], sp[1]);
    mem = {};
  },

  tick(o) {
    tickNow = o.tick;
    const orders = [];
    const seen = {};
    for (const c of o.contacts) {
      seen[c.id] = true;
      const p = mem[c.id];
      if (p && tickNow > p.tick && tickNow - p.tick <= 10) {
        const dt = tickNow - p.tick;
        mem[c.id] = { x: c.x, y: c.y, vx: (c.x - p.x) / dt, vy: (c.y - p.y) / dt, tick: tickNow, kind: c.kind, hpFrac: c.hpFrac };
      } else mem[c.id] = { x: c.x, y: c.y, vx: 0, vy: 0, tick: tickNow, kind: c.kind, hpFrac: c.hpFrac };
    }
    const objectives = o.objectives && o.objectives.length ? o.objectives : objectives0;
    const enemy = 1 - side;
    const mySpawn = map.spawns[side];
    const alive = o.units.filter(u => u.alive);

    // squad focus target: weakest visible contact
    let focus = null, focusHp = Infinity;
    for (const c of o.contacts) if (c.hpFrac < focusHp) { focusHp = c.hpFrac; focus = c; }

    // ---- objective assignment for ground hulls that can fight or capture
    // priority: enemy-held (contest stops their score) > empty > ours (hold with one)
    const ground = alive.filter(u => u.kind !== "drone" && u.kind !== "artillery");
    const prio = objectives.map((ob, i) => {
      let p = ob.weight;
      if (ob.owner === enemy) p *= 2.2; else if (ob.owner === side) p *= 0.4;
      // s3: the heavy centre does not score before centreOpensAt; deprioritise until then
      if (rules.centreOpensAt && tickNow < rules.centreOpensAt && ob.weight >= 3) p *= 0.5;
      return { ob, i, p };
    }).sort((a, b) => b.p - a.p);
    const capOf = (k) => (objectives.length <= 2 ? 2 : (k === 0 ? 2 : 1));
    const assign = {}; // unit id -> {ob, i}
    const taken = new Set();
    prio.forEach((pr, k) => {
      let n = 0;
      const cands = ground.filter(u => !taken.has(u.id))
        .sort((a, b) => dist(a.x, a.y, pr.ob.x, pr.ob.y) - dist(b.x, b.y, pr.ob.x, pr.ob.y));
      for (const u of cands) {
        if (n >= capOf(k)) break;
        // a holder already sitting on our own held point is enough; don't stack
        assign[u.id] = pr; taken.add(u.id); n++;
      }
    });
    for (const u of ground) if (!assign[u.id] && prio.length) assign[u.id] = prio[0];

    for (const u of o.units) {
      if (!u.alive) continue;
      const spec = rules.units[u.kind];
      const order = { id: u.id };
      const gun = spec.gun || {};
      let near = null, nearD = Infinity;
      for (const c of o.contacts) { const d = dist(u.x, u.y, c.x, c.y); if (d < nearD) { nearD = d; near = c; } }

      let dodge = null;
      for (const inc of o.incoming || []) {
        const splash = (rules.units.artillery && rules.units.artillery.gun.splash) || FP * 3;
        if (dist(u.x, u.y, inc.x, inc.y) < splash * 1.4 && inc.ticks < 40) { dodge = inc; break; }
      }

      let goal = null, field = centreField, holdHere = false;
      const asg = assign[u.id];

      if (u.kind === "drone") {
        if (near) {
          const back = angleTo(near.x, near.y, u.x, u.y), rad = (back / FULL) * 2 * Math.PI;
          goal = [near.x + Math.cos(rad) * FP * 21, near.y + Math.sin(rad) * FP * 21];
        } else if (prio.length) {
          const es = map.spawns[enemy];
          const a = angleTo(prio[0].ob.x, prio[0].ob.y, es[0] * FP, es[1] * FP), rad = (a / FULL) * 2 * Math.PI;
          goal = [prio[0].ob.x + Math.cos(rad) * FP * 9, prio[0].ob.y + Math.sin(rad) * FP * 9];
        }
        field = null;
      } else if (u.kind === "artillery") {
        const heavy = prio.length ? prio[0] : null;
        if (u.ammo === 0) { goal = [mySpawn[0] * FP + FP / 2, mySpawn[1] * FP + FP / 2]; field = spawnField; }
        else if (heavy) {
          const a = angleTo(heavy.ob.x, heavy.ob.y, mySpawn[0] * FP, mySpawn[1] * FP), rad = (a / FULL) * 2 * Math.PI;
          goal = [heavy.ob.x + Math.cos(rad) * FP * 14, heavy.ob.y + Math.sin(rad) * FP * 14];
          field = fields[heavy.i] || centreField;
          if (dist(u.x, u.y, goal[0], goal[1]) < FP * 3) holdHere = true;
        }
        if (near && gun.minRange && nearD < gun.minRange * 1.15) { goal = [mySpawn[0] * FP + FP / 2, mySpawn[1] * FP + FP / 2]; field = spawnField; holdHere = false; }
      } else if (asg) {
        goal = [asg.ob.x, asg.ob.y]; field = fields[asg.i] || centreField;
        if (dist(u.x, u.y, asg.ob.x, asg.ob.y) < asg.ob.radius * 0.8) holdHere = true; // on the point: contest/hold achieved
      }

      // missile carrier: support positioning relative to its target when not capturing
      if (u.kind === "missile" && u.ammo !== 0 && near) {
        const wantD = gun.maxRange * 0.72;
        if (nearD > wantD + FP * 2) { goal = [near.x, near.y]; field = centreField; holdHere = false; }
        else if (nearD < gun.minRange * 1.6) { const a = angleTo(near.x, near.y, u.x, u.y), rad = (a / FULL) * 2 * Math.PI; goal = [u.x + Math.cos(rad) * FP * 8, u.y + Math.sin(rad) * FP * 8]; field = centreField; holdHere = false; }
        else if (!asg) holdHere = true;
      }
      if (u.kind === "missile" && u.ammo === 0) { goal = [mySpawn[0] * FP + FP / 2, mySpawn[1] * FP + FP / 2]; field = spawnField; holdHere = false; }

      // ---- combat positioning for direct-fire hulls (not when the job is to sit on a point)
      const directGun = gun.mode === "direct";
      if (directGun && focus && focus !== near && dist(u.x, u.y, focus.x, focus.y) <= gun.maxRange * 1.1) { near = focus; nearD = dist(u.x, u.y, focus.x, focus.y); }
      if (directGun && near && !holdHere) {
        const lo = gun.maxRange * (u.kind === "scout" ? 0.62 : 0.5), hi = gun.maxRange * 0.85;
        if (nearD > hi) { goal = [near.x, near.y]; field = centreField; }
        else if (nearD < lo) { const a = angleTo(near.x, near.y, u.x, u.y), rad = (a / FULL) * 2 * Math.PI; goal = [u.x + Math.cos(rad) * FP * 6, u.y + Math.sin(rad) * FP * 6]; field = centreField; }
        else holdHere = true;
      }
      // a scout on an enemy point should not chase a heavier hull off it; kite handled by band above

      // ---- movement
      if (o.canMove) {
        if (dodge) {
          const a = angleTo(dodge.x, dodge.y, u.x, u.y), rad = (a / FULL) * 2 * Math.PI;
          const mv = moveOrder(u, spec, u.x + Math.cos(rad) * FP * 6, u.y + Math.sin(rad) * FP * 6, null, {});
          order.throttle = mv.throttle; order.steer = mv.steer;
        } else if (goal && !holdHere) {
          const mv = moveOrder(u, spec, goal[0], goal[1], field, { slowNear: true });
          order.throttle = mv.throttle; order.steer = mv.steer;
        } else order.throttle = 0;
        if (u.blocked && order.throttle > 0) { order.throttle = -FP; order.steer = FP; }
      }

      // ---- weapons
      if (u.kind === "missile") {
        let tgt = null, bestScore = -1;
        const value = { mbt: 5, artillery: 5, missile: 4, apc: 3, engineer: 3, scout: 2, drone: 1 };
        for (const c of o.contacts) {
          const d = dist(u.x, u.y, c.x, c.y);
          if (d < gun.minRange * 0.9 || d > gun.maxRange * 1.05) continue;
          const s = (value[c.kind] || 1) * 1000 - (c.hpFrac / 65536) * 100 - d / FP;
          if (s > bestScore) { bestScore = s; tgt = c; }
        }
        if (tgt) {
          order.target = tgt.id;
          if (u.lockTarget === tgt.id && u.lockTicks >= (gun.lockTicks || 40) && u.reload === 0 && u.ammo !== 0) order.fire = true;
        }
      } else if (u.kind === "artillery") {
        if (u.reload === 0 && u.ammo !== 0) {
          let tgt = null, bestScore = -1;
          for (const c of o.contacts) {
            let cluster = 0;
            for (const c2 of o.contacts) if (dist(c.x, c.y, c2.x, c2.y) < FP * 3.2) cluster++;
            const d = dist(u.x, u.y, c.x, c.y);
            if (d < gun.minRange || d > gun.maxRange) continue;
            const s = cluster * 100 - d / FP * 0.1;
            if (s > bestScore) { bestScore = s; tgt = c; }
          }
          if (tgt) {
            const dTiles = dist(u.x, u.y, tgt.x, tgt.y) / FP;
            const p = predicted(tgt, 40 + dTiles);
            order.fire = [Math.round(p[0]), Math.round(p[1])];
          }
        }
      } else if (directGun && near) {
        const dTiles = nearD / FP;
        const shellT = gun.shellSpeed ? dTiles / (gun.shellSpeed / FP) : 0;
        const p = predicted(near, Math.min(60, shellT + 2));
        order.aimAt = [Math.round(p[0]), Math.round(p[1])];
        const aimed = Math.abs(angDiff(u.turret, angleTo(u.x, u.y, p[0], p[1]))) <= gun.aimTolerance;
        const needsStill = !!(gun.moveDispersion);
        const stillEnough = !needsStill || order.throttle === 0 || u.speed === 0 || nearD < gun.maxRange * 0.55;
        if (u.reload === 0 && aimed && nearD <= gun.maxRange && stillEnough) {
          if (!laneBlockedByFriend(u, p[0], p[1], o.units)) order.fire = true;
        }
      } else if (u.kind === "engineer") {
        if (near && spec.secondary && u.reload2 === 0 && nearD <= spec.secondary.maxRange) {
          if (Math.abs(angDiff(u.heading, angleTo(u.x, u.y, near.x, near.y))) < 200) order.fire = true;
        }
        if (asg && dist(u.x, u.y, asg.ob.x, asg.ob.y) < asg.ob.radius * 0.8 && u.charges && u.charges.mine > 0 && !o.mines.some(m => dist(m.x, m.y, u.x, u.y) < FP * 2)) order.ability = "mine";
        else if (dodge && u.charges && u.charges.smoke > 0) order.ability = "smoke";
      }
      orders.push(order);
    }
    return { units: orders };
  },
};
