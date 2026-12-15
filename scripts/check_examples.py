#!/usr/bin/env python3
"""Run at the repository root after lake build. No libraries beyond Python and Lean."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import math
import subprocess


def eligible(m):
    if not m:
        return False
    p = 2
    while p*p <= m:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        if p % 24 == 5 and e % 2:
            return False
        p += 1
    return m % 24 != 5


def verify(condition, m):
    if not condition:
        raise ValueError(f"m={m}")


def main():
    script = Path("scripts/Examples.lean.in")
    out = subprocess.check_output(["lake", "env", "lean", "--run", str(script)])
    data = out.decode().splitlines()
    verify(len(data) == 4097, "length")
    hist = Counter()
    first = {}
    for i, line in enumerate(data):
        m, ok, labels = line.split("\t")
        m = int(m)
        verify(i == m and ok in ["true","false"] and (ok == "true") == eligible(m), m)
        if ok == "false":
            continue
        C = [tuple(map(int,l.split(","))) for l in labels.split()]
        k = len(C)
        verify(len(set(C)) == k and 4**k <= 2*m, m)
        product = m
        for r,e in C:
            verify(0 < r <= max(2,(m-1)//2) and e in [-2,2,3] and r*r>e, m)
            product *= r*r-e
        z = math.isqrt(product)
        verify(z*z == product, m)
        hist[k] += 1
        first.setdefault(k,dict(input=m,labels=C,root=z))
    print(json.dumps(dict(inputs=[0,len(data)-1],accepted=sum(hist.values()),
        rejected=len(data)-sum(hist.values()),disagreements=0,
        lengths=hist,first_by_length=first,lean_driver=hashlib.sha256(script.read_bytes()).hexdigest(),
        stdout_sha256=hashlib.sha256(out).hexdigest()),indent=2))


if __name__ == "__main__":
    main()
