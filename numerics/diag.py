import sys, math, numpy as np
sys.path.insert(0, sys.argv[1]); import ritz2
N = int(sys.argv[2]); hi = int(sys.argv[3])
R = ritz2.run(N, hi=hi, r=0.05, M=1001, verbose=True)
ev, U, edges, nA = R["ev"], R["evec"], R["edges"], R["nA"]
for idx in (0, -1):
    u = U[:, idx]            # coefficients of V = sum u_i 1_cell_i (unnormalised basis)
    a, b = edges[:-1], edges[1:]
    alpha = 1/math.log(N)
    # norm density per cell
    from scipy import integrate
    g = np.array([integrate.quad(lambda t: 1/(t*(t**(-2*alpha)+t**(-.25))), a[i], b[i])[0] for i in range(len(a))])/(2*math.pi)
    w = u*u*g; w /= w.sum()
    print(f"eigenvalue {ev[idx]:.5f}: share of squared norm by scale t:")
    bins = [2, 10, 100, 1000, N/2, 2*N, 8*N, 32*N, 64*N, 128*N, hi*N*1.0001]
    for lo_, hi_ in zip(bins[:-1], bins[1:]):
        m = (a >= lo_*0.9999) & (a < hi_*0.9999)
        print(f"   t in [{lo_:.4g}, {hi_:.4g}) : {w[m].sum():.3f}")
    top = np.argsort(-w)[:6]
    print("   heaviest cells:", [(round(a[i],1), round(w[i],3)) for i in top])
