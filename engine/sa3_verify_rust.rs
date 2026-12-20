// Independent Zero-Float Rust i128 All-Q Verifier for the SA_3(H_3) assignment 1616/4195 (D = 4195).
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// Affiliation: Independent Researcher, Spokane, Washington, USA
// SPDX-License-Identifier: Apache-2.0
//
// Directly verifies that the 12-ratio integer-scaled pseudo-distribution y1616 (D=4195, a=1616)
// satisfies ALL 8 lifted edge inequalities and ALL 16 four-site atom inequalities across EVERY
// attainable rational affine arrangement of (E=(0,1,2), U=(x,y,z)) in Q (45,382,039 systems).
// Zero floating point, zero external crates, zero LP solver.

use std::collections::{HashMap, HashSet};
use std::env;
use std::convert::TryFrom;
use std::fs;
use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::time::Instant;

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 { a = -a; }
    if b < 0 { b = -b; }
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

const RATIOS: [(i128, i128); 12] = [
    (1,2),(1,3),(1,7),(1,6),(3,4),(2,7),(1,5),(2,5),(3,5),(1,4),(4,5),(5,7)
];
const W_UNIT: i64 = 4195;
const W_SINGLE: i64 = 1616;
const W_PAIR: i64 = 508;
const TRI_W: [i64; 16] = [0, 0, 0, 116, 208, 124, 168, 112, 94, 92, 96, 116, 94, 112, 116, 108];

#[inline]
fn quad_kind0_w(fmax: usize) -> i64 {
    match fmax {
        3 => 34, 4 => 42, 5 => 32, 6 => 58, 7 => 16, 9 => 34, 12 => 42, 13 => 34, _ => 0
    }
}

#[inline]
fn tri_class(mut x: i128, mut y: i128, mut z: i128) -> usize {
    if x > y { std::mem::swap(&mut x, &mut y); }
    if y > z { std::mem::swap(&mut y, &mut z); }
    if x > y { std::mem::swap(&mut x, &mut y); }
    if x == y || y == z { return 2; }
    let p = y - x;
    let q = z - y;
    if p == q { return 0; } // 3-AP -> 0
    for (idx, &(s, t)) in RATIOS.iter().enumerate() {
        if t * p == s * q || s * p == t * q { return 4 + idx; }
    }
    3
}

#[inline]
fn tri_weight(x: i128, y: i128, z: i128) -> i64 {
    let c = tri_class(x, y, z);
    if c == 2 { W_PAIR } else { TRI_W[c] }
}

#[inline]
fn quad_weight(mut sites: [i128; 4], q1_map: &HashMap<(u32, u32, u32), i64>) -> i64 {
    sites.sort_unstable();
    if sites[0] == sites[1] || sites[1] == sites[2] || sites[2] == sites[3] {
        // Deduplicate -> triple/pair/single
        let mut uniq = [0i128; 4]; let mut n = 0usize;
        for &v in &sites { if n == 0 || uniq[n-1] != v { uniq[n] = v; n += 1; } }
        return match n {
            1 => W_SINGLE,
            2 => W_PAIR,
            3 => tri_weight(uniq[0], uniq[1], uniq[2]),
            _ => unreachable!(),
        };
    }
    let f0 = tri_class(sites[0], sites[1], sites[2]);
    let f1 = tri_class(sites[0], sites[1], sites[3]);
    let f2 = tri_class(sites[0], sites[2], sites[3]);
    let f3 = tri_class(sites[1], sites[2], sites[3]);
    if f0 == 0 || f1 == 0 || f2 == 0 || f3 == 0 { return 0; }
    let nspec = (f0 >= 4) as usize + (f1 >= 4) as usize + (f2 >= 4) as usize + (f3 >= 4) as usize;
    if nspec >= 2 {
        let g0 = sites[1] - sites[0];
        let g1 = sites[2] - sites[1];
        let g2 = sites[3] - sites[2];
        let g = gcd_i128(gcd_i128(g0, g1), g2);
        let a = u32::try_from(g0 / g).expect("gap outside u32");
        let b = u32::try_from(g1 / g).expect("gap outside u32");
        let c = u32::try_from(g2 / g).expect("gap outside u32");
        let key = if a <= c { (a, b, c) } else { (c, b, a) };
        *q1_map.get(&key).unwrap_or(&0)
    } else {
        let fmax = f0.max(f1).max(f2).max(f3);
        quad_kind0_w(fmax)
    }
}

#[inline]
fn det3(a: i128, b: i128, c: i128, d: i128, e: i128, f: i128, g: i128, h: i128, l: i128) -> i128 {
    a * (e * l - f * h) - b * (d * l - f * g) + c * (d * h - e * g)
}

fn load_q1_from_json(path: &str) -> HashMap<(u32, u32, u32), i64> {
    // Minimal zero-dependency parser for "q1_nonzero": [{"gaps": [a, b, c], "w": w}, ...]
    let txt = fs::read_to_string(path).expect("failed to read cert json");
    let start = txt.find("\"q1_nonzero\"").expect("q1_nonzero missing");
    let sub = &txt[start..];
    let arr_end = sub.find(']').and_then(|_| sub.find("\"upper_angle14\"")).unwrap_or(sub.len());
    let block = &sub[..arr_end];
    let mut map = HashMap::new();
    let mut pos = 0;
    while let Some(gi) = block[pos..].find("\"gaps\"") {
        let s = pos + gi;
        let lb = block[s..].find('[').unwrap() + s + 1;
        let rb = block[lb..].find(']').unwrap() + lb;
        let nums: Vec<u32> = block[lb..rb].split(',').map(|x| x.trim().parse().unwrap()).collect();
        let wi = block[rb..].find("\"w\"").unwrap() + rb;
        let col = block[wi..].find(':').unwrap() + wi + 1;
        let end_w = block[col..].find('}').unwrap() + col;
        let w: i64 = block[col..end_w].trim().parse().unwrap();
        assert_eq!(nums.len(), 3, "expected exactly three gaps");
        assert!(map.insert((nums[0], nums[1], nums[2]), w).is_none(), "duplicate gap key");
        pos = end_w;
    }
    assert_eq!(map.len(), 146, "expected 146 nonzero q1 entries");
    map
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let json_path = args.get(1).map(|s| s.as_str()).unwrap_or("../data/cert_sa3_world_record.json");
    let t0 = Instant::now();
    let q1_map = load_q1_from_json(json_path);

    let mut all_ratios: Vec<(i128, i128)> = vec![(1, 1)];
    all_ratios.extend_from_slice(&RATIOS);
    let b_base: i128 = 10_000_000i128; // > 10 * 48 * 12^4 = 9,953,280
    let triples = [
        [0usize, 1, 2],
        [0, 1, 3], [0, 2, 3], [1, 2, 3],
        [0, 1, 4], [0, 2, 4], [1, 2, 4],
        [0, 1, 5], [0, 2, 5], [1, 2, 5],
    ];
    let perms = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
    let mut row_set: HashSet<[i128; 4]> = HashSet::new();
    for &[i, j, k] in &triples {
        for &(s, t) in &all_ratios {
            for &p in &perms {
                let mut c = [0i128; 6];
                let idx = [i, j, k];
                c[idx[p[0]]] = s; c[idx[p[1]]] = t; c[idx[p[2]]] = -(s + t);
                let mut row = [c[0], c[1], c[2], -c[4] - 2 * c[5]];
                let g = gcd_i128(gcd_i128(row[0], row[1]), gcd_i128(row[2], row[3]));
                if g == 0 { continue; }
                for v in &mut row { *v /= g; }
                for &v in &row { if v != 0 { if v < 0 { for x in &mut row { *x = -*x; } } break; } }
                row_set.insert(row);
            }
        }
    }
    let mut planes: Vec<[i128; 4]> = row_set.into_iter().collect();
    let b_pows = [b_base, b_base * b_base, b_base * b_base * b_base];
    for i in 0..3usize {
        for &h in &[0i128, 1, 2, b_pows[i]] {
            let mut row = [0i128; 4]; row[i] = 1; row[3] = h;
            planes.push(row);
        }
    }
    let n_planes = planes.len();
    assert_eq!(n_planes, 762, "expected 762 affine planes for 12-ratio family");

    let available = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    let n_threads = env::var("SA3_THREADS").map(|s| s.parse::<usize>().expect("invalid SA3_THREADS"))
        .unwrap_or(available).clamp(1, available);
    let total_sys = AtomicU64::new(0);
    let total_neg = AtomicU64::new(0);
    let total_tight = AtomicU64::new(0);
    let min_lift = AtomicI64::new(i64::MAX);
    let min_atom = AtomicI64::new(i64::MAX);

    let planes_ref = &planes;
    let q1_ref = &q1_map;
    let ts_ref = &total_sys;
    let tn_ref = &total_neg;
    let tt_ref = &total_tight;
    let ml_ref = &min_lift;
    let ma_ref = &min_atom;

    std::thread::scope(|s| {
        for tid in 0..n_threads {
            s.spawn(move || {
                let mut l_sys = 0u64;
                let mut l_neg = 0u64;
                let mut l_tight = 0u64;
                let mut l_ml = i64::MAX;
                let mut l_ma = i64::MAX;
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
                            l_sys += 1;
                            let e_pts = [0i128, m, 2 * m];
                            let hw = tri_weight(x, y, z);
                            let base = [W_UNIT, W_SINGLE, W_SINGLE, W_PAIR, W_SINGLE, W_PAIR, W_PAIR, hw];
                            let mut ext = [[0i64; 8]; 3];
                            for ei in 0..3 {
                                let ep = e_pts[ei];
                                let ox = x == ep; let oy = y == ep; let oz = z == ep;
                                let last = if ox || oy || oz { hw } else { quad_weight([x, y, z, ep], q1_ref) };
                                ext[ei] = [
                                    W_SINGLE,
                                    if ox { W_SINGLE } else { W_PAIR },
                                    if oy { W_SINGLE } else { W_PAIR },
                                    tri_weight(x, y, ep),
                                    if oz { W_SINGLE } else { W_PAIR },
                                    tri_weight(x, z, ep),
                                    tri_weight(y, z, ep),
                                    last,
                                ];
                            }
                            // 8 lifts via Mobius transform
                            let mut lv = [0i64; 8];
                            for p in 0..8 { lv[p] = 2 * base[p] - ext[0][p] - ext[1][p] - ext[2][p]; }
                            for bit in [1usize, 2, 4] {
                                for p in 0..8 { if (p & bit) == 0 { lv[p] -= lv[p | bit]; } }
                            }
                            for &v in &lv {
                                if v < l_ml { l_ml = v; }
                                if v < 0 { l_neg += 1; }
                                if v == 0 { l_tight += 1; }
                            }
                            // 16 atoms for each non-overlapping ep
                            for ei in 0..3 {
                                let ep = e_pts[ei];
                                if ep == x || ep == y || ep == z { continue; }
                                let mut av = [0i64; 16];
                                for p in 0..8 { av[p] = base[p]; av[8 + p] = ext[ei][p]; }
                                for bit in [1usize, 2, 4, 8] {
                                    for p in 0..16 { if (p & bit) == 0 { av[p] -= av[p | bit]; } }
                                }
                                for &v in &av {
                                    if v < l_ma { l_ma = v; }
                                    if v < 0 { l_neg += 1; }
                                }
                            }
                        }
                    }
                }
                ts_ref.fetch_add(l_sys, Ordering::Relaxed);
                tn_ref.fetch_add(l_neg, Ordering::Relaxed);
                tt_ref.fetch_add(l_tight, Ordering::Relaxed);
                ml_ref.fetch_min(l_ml, Ordering::Relaxed);
                ma_ref.fetch_min(l_ma, Ordering::Relaxed);
            });
        }
    });

    let sys = total_sys.load(Ordering::Relaxed);
    let neg = total_neg.load(Ordering::Relaxed);
    let tight = total_tight.load(Ordering::Relaxed);
    let ml = min_lift.load(Ordering::Relaxed);
    let ma = min_atom.load(Ordering::Relaxed);
    println!("=== INDEPENDENT RUST i128 ALL-Q VERIFIER FOR 1616/4195 (D=4195) ===");
    println!("  planes        = {}", n_planes);
    println!("  valid_systems = {}", sys);
    println!("  min_lift      = {} (tight_lifts = {})", ml, tight);
    println!("  min_4_atom    = {}", ma);
    println!("  negatives     = {}", neg);
    println!("  elapsed       = {:.2}s", t0.elapsed().as_secs_f64());
    assert_eq!(sys, 45_382_039, "unexpected system count");
    assert_eq!(neg, 0, "FAILED: negative slack detected!");
    assert_eq!(ml, 0, "expected sharp min_lift = 0");
    assert_eq!(ma, 0, "expected sharp min_atom = 0");
    assert_eq!(tight, 1_190_217, "unexpected tight lift count");
    println!("  >>> PASS: 45,382,039 systems checked. See the paper for the coverage argument.");
}
