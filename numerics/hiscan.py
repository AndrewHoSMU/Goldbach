"""Scale-range dependence of the Rayleigh-Ritz lower bound for ||T_N||.

usage: python hiscan.py OUTFILE N M hi1 hi2 ...
Appends one line per hi to OUTFILE.  Uses the repository's ritz3.run unchanged.
"""
import sys, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ritz3

out = open(sys.argv[1], "a")
N = int(sys.argv[2]); M = int(sys.argv[3]); his = [int(h) for h in sys.argv[4:]]
for hi in his:
    t0 = time.time()
    R = ritz3.run(N, hi=hi, r=0.1, M=M, verbose=True)
    ev = R["ev"]
    out.write(f"N={N} hi={hi} M={M} S={R['S']:.5f} delta={R['delta']:.6f} lower={R['lower']:.6f} "
              f"ratio={R['ratio']:.4f} sAB={R['sAB']:.6f} evmin={ev[0]:+.6f} evmax={ev[-1]:+.6f} "
              f"secs={time.time()-t0:.0f}\n")
    out.flush()
