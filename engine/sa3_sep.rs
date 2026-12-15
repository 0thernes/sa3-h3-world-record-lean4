// Fast Rust cutting-plane separator for Sherali-Adams Round-3 on H_3([N]) (Dossier Point 26).
// Reads current LP dual moment values y[pattern] from stdin (or file), scans ALL primitive lifts
// on [0, W] up to W=48, and emits the most violated lifted rows!
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// SPDX-License-Identifier: Apache-2.0
use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

#[inline]
fn canonical_code(sites_in: &[u32; 4], len: usize) -> u64 {
    // Deduplicate & sort small array of <= 4 ints
    let mut s = [0u32; 4];
    let mut n = 0usize;
    for i in 0..len {
        let v = sites_in[i];
        let mut dup = false;
        for j in 0..n {
            if s[j] == v { dup = true; break; }
        }
        if !dup {
            s[n] = v;
            n += 1;
        }
    }
    // Insertion sort (n <= 4)
    for i in 1..n {
        let key = s[i];
        let mut j = i;
        while j > 0 && s[j - 1] > key {
            s[j] = s[j - 1];
            j -= 1;
        }
        s[j] = key;
    }
    if n == 0 { return 0; }
    if n == 1 { return 1; }
    if n == 2 { return 2; } // Any 2-element subset has gap (1,) after dividing by gcd!
    if n == 3 {
        let g0 = s[1] - s[0];
        let g1 = s[2] - s[1];
        if g0 == g1 { return u64::MAX; } // 3-AP!
        let g = gcd(g0, g1);
        let a = g0 / g;
        let b = g1 / g;
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        return (3u64 << 48) | ((x as u64) << 16) | (y as u64);
    }
    // n == 4: check all 4 triples for 3-AP
    if s[0] + s[2] == 2 * s[1] || s[0] + s[3] == 2 * s[1] ||
       s[0] + s[3] == 2 * s[2] || s[1] + s[3] == 2 * s[2] {
        return u64::MAX;
    }
    let g0 = s[1] - s[0];
    let g1 = s[2] - s[1];
    let g2 = s[3] - s[2];
    let g = gcd(gcd(g0, g1), g2);
    let a = g0 / g;
    let b = g1 / g;
    let c = g2 / g;
    let (x, y, z) = if (a, b, c) <= (c, b, a) { (a, b, c) } else { (c, b, a) };
    (4u64 << 48) | ((x as u64) << 32) | ((y as u64) << 16) | (z as u64)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: sa3_sep <W> <y_vals_file> <out_rows_file> [top_k]");
        std::process::exit(1);
    }
    let w_max: u32 = args[1].parse().unwrap();
    let y_file = &args[2];
    let out_file = &args[3];
    let top_k: usize = if args.len() >= 5 { args[4].parse().unwrap() } else { 4000 };

    let mut y_map: HashMap<u64, f64> = HashMap::new();
    let mut default_y3 = 0.0f64;
    let mut default_y4 = 0.0f64;
    for line in fs::read_to_string(y_file).unwrap().lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.is_empty() { continue; }
        if parts[0] == "DEF3" { default_y3 = parts[1].parse().unwrap(); continue; }
        if parts[0] == "DEF4" { default_y4 = parts[1].parse().unwrap(); continue; }
        let code: u64 = parts[0].parse().unwrap();
        let val: f64 = parts[1].parse().unwrap();
        y_map.insert(code, val);
    }
    let get_y = |code: u64| -> f64 {
        if code == u64::MAX { return 0.0; }
        if code == 0 { return 1.0; }
        if let Some(&v) = y_map.get(&code) { return v; }
        let kind = code >> 48;
        if kind == 3 { default_y3 } else if kind == 4 { default_y4 } else { 0.0 }
    };

    let t0 = Instant::now();
    // Each lift gives sum coef * y >= 0; violation = -sum coef * y > 1e-9!
    let mut viols: Vec<(f64, [u32; 6])> = Vec::new();
    let mut scanned = 0u64;

    for d in 1..=(w_max / 2) {
        for a in 0..=(w_max - 2 * d) {
            let edge = [a, a + d, a + 2 * d];
            let x_end = if a > 0 { 0 } else { w_max - 2 };
            for x in 0..=x_end {
                let g_adx = gcd(gcd(a, d), x);
                for y in (x + 1)..w_max {
                    let g_adxy = gcd(g_adx, y);
                    for z in (y + 1)..=w_max {
                        if gcd(g_adxy, z) > 1 { continue; }
                        let u = [x, y, z];
                        // Precompute canonical codes for all 8 subsets of u and 8x3 subsets of u + edge!
                        let mut c_base = [0u64; 8];
                        let mut c_ext = [[0u64; 3]; 8];
                        let mut y_base = [0.0f64; 8];
                        let mut y_ext = [[0.0f64; 3]; 8];
                        for sm in 0..8usize {
                            let mut arr = [0u32; 4];
                            let mut n = 0usize;
                            if (sm & 1) != 0 { arr[n] = u[0]; n += 1; }
                            if (sm & 2) != 0 { arr[n] = u[1]; n += 1; }
                            if (sm & 4) != 0 { arr[n] = u[2]; n += 1; }
                            let cb = canonical_code(&arr, n);
                            c_base[sm] = cb;
                            y_base[sm] = get_y(cb);
                            if cb == u64::MAX {
                                // Already has 3-AP -> adding any vertex still has 3-AP!
                                c_ext[sm] = [u64::MAX; 3];
                                y_ext[sm] = [0.0; 3];
                            } else {
                                for ei in 0..3 {
                                    arr[n] = edge[ei];
                                    let ce = canonical_code(&arr, n + 1);
                                    c_ext[sm][ei] = ce;
                                    y_ext[sm][ei] = get_y(ce);
                                }
                            }
                        }
                        // Now evaluate all 8 sign masks in O(1)!
                        for mask in 0..8usize {
                            scanned += 1;
                            if c_base[mask] == u64::MAX { continue; }
                            let neg_bits = (!mask) & 7;
                            let mut val = 0.0f64;
                            // Iterate submasks of neg_bits
                            let mut sub = neg_bits;
                            loop {
                                let sm = mask | sub;
                                let sgn = if (sub.count_ones() & 1) == 0 { 1.0 } else { -1.0 };
                                let term = 2.0 * y_base[sm] - (y_ext[sm][0] + y_ext[sm][1] + y_ext[sm][2]);
                                val += sgn * term;
                                if sub == 0 { break; }
                                sub = (sub - 1) & neg_bits;
                            }
                            if val < -1e-7 {
                                viols.push((-val, [a, d, x, y, z, mask as u32]));
                            }
                        }
                    }
                }
            }
        }
    }
    viols.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    viols.truncate(top_k);
    let mut out = String::new();
    for (v, r) in &viols {
        out.push_str(&format!("{:.12e} {} {} {} {} {} {}\n", v, r[0], r[1], r[2], r[3], r[4], r[5]));
    }
    fs::write(out_file, out).unwrap();
    println!("W={} scanned={} viols={} max_viol={:.3e} ({:.2}s)",
        w_max, scanned, viols.len(),
        viols.first().map(|x| x.0).unwrap_or(0.0),
        t0.elapsed().as_secs_f64());
}
