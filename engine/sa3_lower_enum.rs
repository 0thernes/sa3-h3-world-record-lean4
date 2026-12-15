// 24-core Rust exact rational affine-arrangement enumerator for Round-3 Sherali-Adams on 3-APs (Dossier Point 26).
// Generalizes Angle14's refined.mjs to arbitrary special triple-ratio sets with exact i128 specialization & full LP export.
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// SPDX-License-Identifier: Apache-2.0
use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::sync::Mutex;
use std::time::Instant;

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 { a = -a; }
    if b < 0 { b = -b; }
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

// Compute exact safe specialization base B > 4! * (max_s_plus_t)^3 * (2*max_s_plus_t)!
fn tri_type(mut x: i128, mut y: i128, mut z: i128, ratios: &[(i128, i128)]) -> i32 {
    if x > y { std::mem::swap(&mut x, &mut y); }
    if y > z { std::mem::swap(&mut y, &mut z); }
    if x > y { std::mem::swap(&mut x, &mut y); }
    if x == y || y == z { return 2; } // pair
    let p = y - x;
    let q = z - y;
    if p == q { return -1; } // 3-AP -> vanishes!
    for (idx, &(s, t)) in ratios.iter().enumerate() {
        if t * p == s * q || s * p == t * q {
            return 4 + idx as i32;
        }
    }
    3 // generic triple
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
struct QuadKey {
    // Either special exact normalized gap tuple (p, q, r) when >= 2 faces are special, OR face multiset!
    kind: u8, // 0 = face multiset [f0<=f1<=f2<=f3], 1 = exact gap (p, q, r)
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

fn quad_key(mut faces: [i32; 4], mut sites: [i128; 4]) -> Option<QuadKey> {
    if faces[0] == -1 || faces[1] == -1 || faces[2] == -1 || faces[3] == -1 {
        return None; // contains 3-AP -> vanishes!
    }
    // Count how many faces are special (>= 4)
    let mut n_spec = 0usize;
    for &f in &faces { if f >= 4 { n_spec += 1; } }
    if n_spec >= 2 {
        // Two special faces on 4 points UNIQUELY determine all ratios of the 4 points (0 degrees of freedom)!
        // So the exact primitive gap triple (p, q, r) is ALREADY fixed by the plane arrangement!
        sites.sort_unstable();
        let g0 = sites[1] - sites[0];
        let g1 = sites[2] - sites[1];
        let g2 = sites[3] - sites[2];
        let g = gcd_i128(gcd_i128(g0, g1), g2);
        let p = (g0 / g) as u32;
        let q = (g1 / g) as u32;
        let r = (g2 / g) as u32;
        let (x, y, z) = if (p, q, r) <= (r, q, p) { (p, q, r) } else { (r, q, p) };
        return Some(QuadKey { kind: 1, a: x, b: y, c: z, d: 0 });
    }
    faces.sort_unstable();
    Some(QuadKey {
        kind: 0,
        a: faces[0] as u32,
        b: faces[1] as u32,
        c: faces[2] as u32,
        d: faces[3] as u32,
    })
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let preset = args.get(1).map(|s| s.as_str()).unwrap_or("p7");
    let out_file = args.get(2).map(|s| s.as_str()).unwrap_or("patterns.txt");
    let t0 = Instant::now();

    let ratios: Vec<(i128, i128)> = match preset {
        "a14" => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7)],
        "p7"  => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5)],
        "p9"  => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5),(2,5),(3,5)],
        "p10" => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5),(2,5),(3,5),(2,3)],
        "p12" => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5),(2,5),(3,5),(1,4),(4,5),(5,7)],
        "p12b" => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5),(3,5),(1,4),(5,7),(1,8),(3,11)],
        "p13" => vec![(1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5),(3,5),(1,4),(5,7),(1,8),(1,11),(3,11)],
        _ => panic!("unknown preset"),
    };

    // Build all affine hyperplanes for E=(0,1,2) and U=(x,y,z)
    let mut all_ratios: Vec<(i128, i128)> = vec![(1, 1)];
    all_ratios.extend_from_slice(&ratios);
    let max_st = all_ratios.iter().map(|&(s, t)| s + t).max().unwrap();
    // Safe base B > 4! * max_st^3 * (2*max_st) = 48 * max_st^4:
    // Use B = 10_000_000i128 (fits easily in i128: B^3 = 10^21, det ~ 10^25 << 1.7e38!)
    let b_base: i128 = if max_st <= 12 { 10_000_000i128 } else { 100_000_000i128 };
    let safe_bound = 48i128 * max_st * max_st * max_st * max_st;
    assert!(b_base > safe_bound * 4, "B={} not > 4*{}", b_base, safe_bound);

    let triples = [
        [0usize, 1, 2],
        [0, 1, 3], [0, 2, 3], [1, 2, 3],
        [0, 1, 4], [0, 2, 4], [1, 2, 4],
        [0, 1, 5], [0, 2, 5], [1, 2, 5],
    ];
    let perms = [
        [0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]
    ];
    let mut row_set: HashSet<[i128; 4]> = HashSet::new();
    for &[i, j, k] in &triples {
        for &(s, t) in &all_ratios {
            for &p in &perms {
                let mut c = [0i128; 6];
                let idx = [i, j, k];
                c[idx[p[0]]] = s;
                c[idx[p[1]]] = t;
                c[idx[p[2]]] = -(s + t);
                let mut row = [c[0], c[1], c[2], -c[4] - 2 * c[5]];
                // Normalize sign & gcd to avoid duplicate parallel planes!
                let g = gcd_i128(gcd_i128(row[0], row[1]), gcd_i128(row[2], row[3]));
                if g == 0 { continue; }
                for v in &mut row { *v /= g; }
                // Canonical sign: first nonzero > 0
                for &v in &row {
                    if v != 0 {
                        if v < 0 { for x in &mut row { *x = -*x; } }
                        break;
                    }
                }
                row_set.insert(row);
            }
        }
    }
    let mut planes: Vec<[i128; 4]> = row_set.into_iter().collect();
    // Add coordinate planes x_i = 0, 1, 2, B^(i+1)
    let b_pows = [b_base, b_base * b_base, b_base * b_base * b_base];
    for i in 0..3usize {
        for &h in &[0i128, 1, 2, b_pows[i]] {
            let mut row = [0i128; 4];
            row[i] = 1;
            row[3] = h;
            planes.push(row);
        }
    }
    let n_planes = planes.len();
    let total_triples = (n_planes as u64) * (n_planes as u64 - 1) * (n_planes as u64 - 2) / 6;
    println!("[{}] #ratios={} (max_st={}), #planes={}, C(P,3)={} ({:.2}s)",
        preset, ratios.len(), max_st, n_planes, total_triples, t0.elapsed().as_secs_f64());

    #[inline]
    fn det3(a: i128, b: i128, c: i128, d: i128, e: i128, f: i128, g: i128, h: i128, l: i128) -> i128 {
        a * (e * l - f * h) - b * (d * l - f * g) + c * (d * h - e * g)
    }

    // Pattern signature: (h, [ext0, ext1, ext2]) where ext = (on_x, on_y, on_z, i, j, k, quad_opt)
    // Wait: we compress each valid profile into exact linear constraints right inside each thread!
    // Each profile has: base = [0, 1, 1, 2, 1, 2, 2, h], and 3 extensions E[0..3]!
    // Encode each moment type as i32: -1=zero, 0=unit, 1=a, 2=b, 3=gen_tri, 4..=spec_tri,
    // and quads via QuadKey!
    type PatSig = (i32, [(bool, bool, bool, i32, i32, i32, Option<QuadKey>); 3]);

    let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
    let global_pats: Mutex<HashSet<PatSig>> = Mutex::new(HashSet::new());
    let global_sys: Mutex<u64> = Mutex::new(0);
    let planes_ref = &planes;
    let ratios_ref = &ratios;
    let gp_ref = &global_pats;
    let gs_ref = &global_sys;

    std::thread::scope(|s| {
        for tid in 0..n_threads {
            s.spawn(move || {
                let mut local_pats: HashSet<PatSig> = HashSet::new();
                let mut local_sys = 0u64;
                for i in (2..n_planes).skip(tid).step_by(n_threads) {
                    let [a, b, c, r] = planes_ref[i];
                    for j in 1..i {
                        let [d, e, f, sv] = planes_ref[j];
                        let m0 = b * f - c * e;
                        let m1 = c * d - a * f;
                        let m2 = a * e - b * d;
                        if m0 == 0 && m1 == 0 && m2 == 0 { continue; }
                        for k in 0..j {
                            let [g, h, l, tv] = planes_ref[k];
                            let m = g * m0 + h * m1 + l * m2;
                            if m == 0 { continue; }
                            let x = det3(r, b, c, sv, e, f, tv, h, l);
                            let y = det3(a, r, c, d, sv, f, g, tv, l);
                            let z = det3(a, b, r, d, e, sv, g, h, tv);
                            if x == y || x == z || y == z { continue; }
                            local_sys += 1;
                            let e_pts = [0i128, m, 2 * m];
                            let ht = tri_type(x, y, z, ratios_ref);
                            let mut exts = [(false, false, false, 0i32, 0i32, 0i32, None); 3];
                            for ei in 0..3usize {
                                let ep = e_pts[ei];
                                let ox = x == ep; let oy = y == ep; let oz = z == ep;
                                let ti = tri_type(x, y, ep, ratios_ref);
                                let tj = tri_type(x, z, ep, ratios_ref);
                                let tk = tri_type(y, z, ep, ratios_ref);
                                let qk = if ox || oy || oz {
                                    None // last entry equals ht, not a quad!
                                } else {
                                    quad_key([ht, ti, tj, tk], [x, y, z, ep])
                                };
                                exts[ei] = (ox, oy, oz, ti, tj, tk, qk);
                            }
                            local_pats.insert((ht, exts));
                        }
                    }
                }
                gp_ref.lock().unwrap().extend(local_pats);
                *gs_ref.lock().unwrap() += local_sys;
            });
        }
    });

    let pats = global_pats.into_inner().unwrap();
    let n_sys = *global_sys.lock().unwrap();
    println!("[{}] Valid systems: {}, unique patterns: {} ({:.2}s)",
        preset, n_sys, pats.len(), t0.elapsed().as_secs_f64());

    // Assign integer IDs to all QuadKeys and export ALL unique lift + atom inequalities!
    let mut qmap: HashMap<QuadKey, i32> = HashMap::new();
    let q_base = 4 + ratios.len() as i32;
    let mut q_list: Vec<QuadKey> = Vec::new();
    for &(_, exts) in &pats {
        for ext in exts {
            if let Some(qk) = ext.6 {
                qmap.entry(qk).or_insert_with(|| {
                    let id = q_base + q_list.len() as i32;
                    q_list.push(qk);
                    id
                });
            }
        }
    }
    println!("[{}] Distinct quadruple classes: {} (total vars: {})", preset, q_list.len(), q_base as usize + q_list.len());

    // Build deduplicated linear inequalities in PARALLEL across all CPU cores!
    let pats_vec: Vec<PatSig> = pats.into_iter().collect();
    let global_ineqs: Mutex<HashSet<Vec<(i32, i32)>>> = Mutex::new(HashSet::new());
    let chunk = (pats_vec.len() + n_threads - 1) / n_threads;
    let qmap_ref = &qmap;
    let gi_ref = &global_ineqs;
    std::thread::scope(|s| {
        for ch in pats_vec.chunks(chunk.max(1)) {
            s.spawn(move || {
                let mut local_ineqs: HashSet<Vec<(i32, i32)>> = HashSet::new();
                for &(ht, exts) in ch {
                    let base = [0i32, 1, 1, 2, 1, 2, 2, ht];
                    let mut ext_arr = [[0i32; 8]; 3];
                    for ei in 0..3 {
                        let (ox, oy, oz, ti, tj, tk, qk) = exts[ei];
                        let last = if ox || oy || oz { ht } else { qk.map(|q| qmap_ref[&q]).unwrap_or(-1) };
                        ext_arr[ei] = [1, if ox {1} else {2}, if oy {1} else {2}, ti, if oz {1} else {2}, tj, tk, last];
                    }
                    for mask in 0..8usize {
                        let neg = (!mask) & 7;
                        let mut acc: Vec<(i32, i32)> = Vec::with_capacity(24);
                        let mut sub = neg;
                        loop {
                            let sm = mask | sub;
                            let sgn = if (sub.count_ones() & 1) == 0 { 1i32 } else { -1i32 };
                            if base[sm] >= 0 { acc.push((base[sm], 2 * sgn)); }
                            for ei in 0..3 {
                                if ext_arr[ei][sm] >= 0 { acc.push((ext_arr[ei][sm], -sgn)); }
                            }
                            if sub == 0 { break; }
                            sub = (sub - 1) & neg;
                        }
                        acc.sort_unstable_by_key(|t| t.0);
                        let mut merged: Vec<(i32, i32)> = Vec::new();
                        for (k, v) in acc {
                            if let Some(last) = merged.last_mut() { if last.0 == k { last.1 += v; continue; } }
                            merged.push((k, v));
                        }
                        merged.retain(|t| t.1 != 0);
                        if !merged.is_empty() { local_ineqs.insert(merged); }
                    }
                    for ei in 0..3 {
                        let (ox, oy, oz, _, _, _, _) = exts[ei];
                        if ox || oy || oz { continue; }
                        let mut v16 = [0i32; 16];
                        for idx_s in 0..8 { v16[idx_s] = base[idx_s]; v16[8 + idx_s] = ext_arr[ei][idx_s]; }
                        for mask in 0..16usize {
                            let neg = (!mask) & 15;
                            let mut acc: Vec<(i32, i32)> = Vec::with_capacity(16);
                            let mut sub = neg;
                            loop {
                                let sm = mask | sub;
                                let sgn = if (sub.count_ones() & 1) == 0 { 1i32 } else { -1i32 };
                                if v16[sm] >= 0 { acc.push((v16[sm], sgn)); }
                                if sub == 0 { break; }
                                sub = (sub - 1) & neg;
                            }
                            acc.sort_unstable_by_key(|t| t.0);
                            let mut merged: Vec<(i32, i32)> = Vec::new();
                            for (k, v) in acc {
                                if let Some(last) = merged.last_mut() { if last.0 == k { last.1 += v; continue; } }
                                merged.push((k, v));
                            }
                            merged.retain(|t| t.1 != 0);
                            if !merged.is_empty() { local_ineqs.insert(merged); }
                        }
                    }
                }
                gi_ref.lock().unwrap().extend(local_ineqs);
            });
        }
    });
    let ineqs = global_ineqs.into_inner().unwrap();

    let mut f = BufWriter::new(File::create(out_file).unwrap());
    // Header: #ratios, #quads, #ineqs
    writeln!(f, "META {} {} {}", ratios.len(), q_list.len(), ineqs.len()).unwrap();
    for (idx, qk) in q_list.iter().enumerate() {
        writeln!(f, "Q {} {} {} {} {} {}", q_base + idx as i32, qk.kind, qk.a, qk.b, qk.c, qk.d).unwrap();
    }
    for row in &ineqs {
        for (i, &(k, v)) in row.iter().enumerate() {
            if i > 0 { write!(f, " ").unwrap(); }
            write!(f, "{}:{}", k, v).unwrap();
        }
        writeln!(f).unwrap();
    }
    println!("[{}] Wrote {} unique exact infinite-Q inequalities ({:.2}s)", preset, ineqs.len(), t0.elapsed().as_secs_f64());
}
