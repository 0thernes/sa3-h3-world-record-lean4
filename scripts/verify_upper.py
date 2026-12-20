"""Reconstruct the Angle14 inequality in the affine moment model using integers.

Source: Alexander Stephen Donahue, Atlas lab/sa3-angle14/upper.json.
The coefficients give an upper bound. They do not supply a matching primal.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def key(sites):
    """Normalize a set of up to four sites by translation, scale and reflection."""
    s = sorted(set(sites))
    if len(s) <= 1:
        return ("one",) if s else ("unit",)
    if any(x + z == 2*y for x, y, z in combinations(s, 3)):
        return None
    gaps = tuple(y-x for x, y in zip(s, s[1:]))
    scale = gcd(*gaps)
    norm = tuple(g//scale for g in gaps)
    return min(norm, norm[::-1])


def expand(rows):
    result = Counter()
    for row in rows:
        if len(row) != 7 or any(type(v) is not int for v in row):
            raise ValueError("expected seven integers")
        w,a,d,x,y,z,mask = row
        if not (0 <= x < y < z <= 30 and 0 <= a < a+d < a+2*d <= 30
                and 0 <= mask < 8 and w > 0):
            raise ValueError("invalid weight, sites or mask")
        for flags in range(8):
            if flags & mask != mask:
                continue
            selected = [v for i,v in enumerate((x,y,z)) if flags & (1 << i)]
            term = w * (-1)**((flags ^ mask).bit_count())
            for extra,coeff in [((),2), ((a,),-1), ((a+d,),-1), ((a+2*d,),-1)]:
                shape = key(selected + list(extra))
                if shape is not None:
                    result[shape] += coeff * term
    return {k:v for k,v in result.items() if v}


def verify(rows):
    if len(rows) != 35:
        raise ValueError("expected 35 weighted lifts")
    expected = {("unit",):7776, ("one",):-20165, (2,9,12):-54}
    if expand(rows) != expected:
        raise ValueError("the signed lift sum has the wrong coefficients")
    return Fraction(7776,20165)


def main():
    rows = json.loads((ROOT/"data/angle14-upper.json").read_text("utf8"))
    upper = verify(rows)
    for i in range(len(rows)):
        changed = [r.copy() for r in rows]
        changed[i][0] += 1
        try:
            verify(changed)
        except ValueError:
            continue
        raise RuntimeError(f"weight change {i} escaped detection")
    print("35 weighted lifts = 7776 - 20165 p - 54 q(2,9,12)")
    print(f"Affine-model upper bound {upper}. All 35 weight changes rejected.")


if __name__ == "__main__":
    main()
