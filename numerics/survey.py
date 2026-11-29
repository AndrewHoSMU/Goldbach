"""Lower bounds for ||T_N||/delta_N at a spread of even N just above the paper's threshold e^10,
together with the random-model prediction for the dominant block (model.py)."""
import math, sys, numpy as np
import ritz3, model

def main(count=40, hi=128):
    us = np.linspace(math.log(22028), math.log(300000), count)
    rows = []
    for u in us:
        N = 2 * int(round(math.exp(u) / 2))
        res = ritz3.run(N, hi=hi, r=0.1, M=501, verbose=False)
        mod = model.model_AB(N, hi=hi, r=0.1, verbose=False)
        rows.append((N, res["S"], res["delta"], res["sAB"] / res["delta"], res["ratio"], mod["ratio"]))
        print(f"N={N:>7}  S(N)={res['S']:.3f}  3|N:{'y' if N%3==0 else 'n'}  AB/delta={rows[-1][3]:.3f}  "
              f"||T_N||/delta >= {rows[-1][4]:.3f}   model AB/delta={rows[-1][5]:.3f}", flush=True)
    r = np.array([x[4] for x in rows]); ab = np.array([x[3] for x in rows]); mo = np.array([x[5] for x in rows])
    print(f"\n{len(rows)} moduli: lower bound exceeds delta_N for {(r>1).sum()} of them; "
          f"mean {r.mean():.3f}, min {r.min():.3f}, max {r.max():.3f}")
    print(f"AB block: data mean {ab.mean():.3f} (sd {ab.std():.3f});  model mean {mo.mean():.3f};  "
          f"data/model mean {np.mean(ab/mo):.3f} (sd {np.std(ab/mo):.3f})")

if __name__ == "__main__":
    main(*(int(a) for a in sys.argv[1:]))
