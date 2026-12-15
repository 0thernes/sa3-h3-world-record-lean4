// Fast Rust generator of ALL primitive SA_3 lifted edge inequalities AND degree-4 atom nonnegativity
// inequalities on [0, W] (Author: Alexander Stephen Donahue, ORCID 0009-0006-8168-9648, Apache-2.0).
use std::collections::HashMap;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::time::Instant;

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 { let t = a % b; a = b; b = t; }
    a
}

#[inline]
fn canonical_code(sites_in: &[u32; 4], len: usize) -> u64 {
    let mut s = [0u32; 4];
    let mut n = 0usize;
    for i in 0..len {
        let v = sites_in[i];
        let mut dup = false;
        for j in 0..n { if s[j] == v { dup = true; break; } }
        if !dup { s[n] = v; n += 1; }
    }
    for i in 1..n {
        let key = s[i]; let mut j = i;
        while j > 0 && s[j - 1] > key { s[j] = s[j - 1]; j -= 1; }
        s[j] = key;
    }
    if n == 0 { return 0; }
    if n == 1 { return 1; }
    if n == 2 { return 2; }
    if n == 3 {
        let g0 = s[1] - s[0]; let g1 = s[2] - s[1];
        if g0 == g1 { return u64::MAX; }
        let g = gcd(g0, g1);
        let a = g0 / g; let b = g1 / g;
        let (x, y) = if a <= b { (a, b) } else { (b, a) };
        return (3u64 << 48) | ((x as u64) << 16) | (y as u64);
    }
    if s[0] + s[2] == 2 * s[1] || s[0] + s[3] == 2 * s[1] ||
       s[0] + s[3] == 2 * s[2] || s[1] + s[3] == 2 * s[2] {
        return u64::MAX;
    }
    let g0 = s[1] - s[0]; let g1 = s[2] - s[1]; let g2 = s[3] - s[2];
    let g = gcd(gcd(g0, g1), g2);
    let a = g0 / g; let b = g1 / g; let c = g2 / g;
    let (x, y, z) = if (a, b, c) <= (c, b, a) { (a, b, c) } else { (c, b, a) };
    (4u64 << 48) | ((x as u64) << 32) | ((y as u64) << 16) | (z as u64)
}

#[inline]
fn pat_span(code: u64) -> u32 {
    let kind = code >> 48;
    if kind <= 2 { return 1; }
    if kind == 3 {
        return (((code >> 16) & 0xFFFF) + (code & 0xFFFF)) as u32;
    }
    (((code >> 32) & 0xFFFF) + ((code >> 16) & 0xFFFF) + (code & 0xFFFF)) as u32
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let w_max: u32 = args[1].parse().unwrap();
    let p_max: u32 = args[2].parse().unwrap();
    let out_path = &args[3];
    let t0 = Instant::now();

    // meta: [kind(0=edge,1=atom), a/u0, d/u1, x/u2, y/u3, z/0, mask]
    let mut rows: HashMap<Vec<(u64, i32)>, [u32; 7]> = HashMap::new();

    // 1. Edge lifts: (2 - x_a - x_{a+d} - x_{a+2d}) * prod_I x * prod_J (1-x) >= 0
    for d in 1..=(w_max / 2) {
        for a in 0..=(w_max - 2 * d) {
            let edge = [a, a + d, a + 2 * d];
            let x_end = if a > 0 { 0 } else { w_max - 2 };
            for x in 0..=x_end {
                let gadx = gcd(gcd(a, d), x);
                for y in (x + 1)..w_max {
                    let gadxy = gcd(gadx, y);
                    for z in (y + 1)..=w_max {
                        if gcd(gadxy, z) > 1 { continue; }
                        let u = [x, y, z];
                        let mut c_base = [0u64; 8];
                        let mut c_ext = [[0u64; 3]; 8];
                        for sm in 0..8usize {
                            let mut arr = [0u32; 4]; let mut n = 0usize;
                            if (sm & 1) != 0 { arr[n] = u[0]; n += 1; }
                            if (sm & 2) != 0 { arr[n] = u[1]; n += 1; }
                            if (sm & 4) != 0 { arr[n] = u[2]; n += 1; }
                            let cb = canonical_code(&arr, n);
                            c_base[sm] = cb;
                            if cb == u64::MAX { c_ext[sm] = [u64::MAX; 3]; }
                            else {
                                for ei in 0..3 {
                                    arr[n] = edge[ei];
                                    c_ext[sm][ei] = canonical_code(&arr, n + 1);
                                }
                            }
                        }
                        for mask in 0..8usize {
                            if c_base[mask] == u64::MAX { continue; }
                            let neg_bits = (!mask) & 7;
                            let mut terms: Vec<(u64, i32)> = Vec::with_capacity(16);
                            let mut ok_span = true;
                            let mut sub = neg_bits;
                            loop {
                                let sm = mask | sub;
                                let sgn = if (sub.count_ones() & 1) == 0 { 1i32 } else { -1i32 };
                                let cb = c_base[sm];
                                if cb != u64::MAX {
                                    if pat_span(cb) > p_max { ok_span = false; break; }
                                    terms.push((cb, 2 * sgn));
                                }
                                for ei in 0..3 {
                                    let ce = c_ext[sm][ei];
                                    if ce != u64::MAX {
                                        if pat_span(ce) > p_max { ok_span = false; break; }
                                        terms.push((ce, -sgn));
                                    }
                                }
                                if !ok_span { break; }
                                if sub == 0 { break; }
                                sub = (sub - 1) & neg_bits;
                            }
                            if !ok_span { continue; }
                            terms.sort_unstable_by_key(|t| t.0);
                            let mut merged: Vec<(u64, i32)> = Vec::with_capacity(terms.len());
                            for (k, v) in terms {
                                if let Some(last) = merged.last_mut() {
                                    if last.0 == k { last.1 += v; continue; }
                                }
                                merged.push((k, v));
                            }
                            merged.retain(|t| t.1 != 0);
                            if !merged.is_empty() {
                                rows.entry(merged).or_insert([0, a, d, x, y, z, mask as u32]);
                            }
                        }
                    }
                }
            }
        }
    }
    let n_edge = rows.len();

    // 2. Degree-4 atom nonnegativity: prod_{i in I} x_i prod_{j in J} (1 - x_j) >= 0, I u J = {0, u1, u2, u3}
    for u1 in 1..=(w_max - 2) {
        for u2 in (u1 + 1)..=(w_max - 1) {
            let g12 = gcd(u1, u2);
            for u3 in (u2 + 1)..=w_max {
                if gcd(g12, u3) > 1 { continue; }
                let u = [0u32, u1, u2, u3];
                let mut c_sub = [0u64; 16];
                let mut ok = true;
                for sm in 0..16usize {
                    let mut arr = [0u32; 4]; let mut n = 0usize;
                    for b in 0..4 { if (sm & (1 << b)) != 0 { arr[n] = u[b]; n += 1; } }
                    let c = canonical_code(&arr, n);
                    if c != u64::MAX && pat_span(c) > p_max { ok = false; break; }
                    c_sub[sm] = c;
                }
                if !ok { continue; }
                // Skip mask = 15 (pure y_S >= 0, already enforced by bounds=(0,None))
                for mask in 0..15usize {
                    if c_sub[mask] == u64::MAX { continue; }
                    let neg_bits = (!mask) & 15;
                    let mut terms: Vec<(u64, i32)> = Vec::with_capacity(16);
                    let mut sub = neg_bits;
                    loop {
                        let sm = mask | sub;
                        let sgn = if (sub.count_ones() & 1) == 0 { 1i32 } else { -1i32 };
                        let c = c_sub[sm];
                        if c != u64::MAX { terms.push((c, sgn)); }
                        if sub == 0 { break; }
                        sub = (sub - 1) & neg_bits;
                    }
                    terms.sort_unstable_by_key(|t| t.0);
                    let mut merged: Vec<(u64, i32)> = Vec::with_capacity(terms.len());
                    for (k, v) in terms {
                        if let Some(last) = merged.last_mut() {
                            if last.0 == k { last.1 += v; continue; }
                        }
                        merged.push((k, v));
                    }
                    merged.retain(|t| t.1 != 0);
                    if !merged.is_empty() {
                        rows.entry(merged).or_insert([1, 0, u1, u2, u3, 0, mask as u32]);
                    }
                }
            }
        }
    }

    let mut f = BufWriter::new(File::create(out_path).unwrap());
    for (terms, meta) in &rows {
        write!(f, "{} {} {} {} {} {} {}", meta[0], meta[1], meta[2], meta[3], meta[4], meta[5], meta[6]).unwrap();
        for (k, v) in terms {
            write!(f, " {}:{}", k, v).unwrap();
        }
        writeln!(f).unwrap();
    }
    println!("W={} P={} edge_rows={} total_with_atoms={} ({:.2}s)",
        w_max, p_max, n_edge, rows.len(), t0.elapsed().as_secs_f64());
}
