import sys, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ritz3
out = open(sys.argv[1], "a")
for N in [2**k for k in range(13, 23)] + [30030, 510510]:
    for hi in (1, 2):
        t0 = time.time(); R = ritz3.run(N, hi=hi, r=0.1, M=501, verbose=False)
        out.write(f"N={N} hi={hi} S={R['S']:.5f} delta={R['delta']:.6f} lower={R['lower']:.6f} "
                  f"ratio_delta={R['ratio']:.4f} lower_over_S={R['lower']/R['S']:.6f} sAB={R['sAB']:.6f} "
                  f"secs={time.time()-t0:.0f}\n"); out.flush()
