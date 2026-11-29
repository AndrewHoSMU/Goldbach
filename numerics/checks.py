# Independent checks of closed-form identities used in the paper.
import mpmath as mp, math
mp.mp.dps = 30
B = lambda a,b: mp.gamma(a)*mp.gamma(b)/mp.gamma(a+b)
X1 = lambda s: mp.gamma((mp.mpf(3)/2-s)/2)/mp.gamma((mp.mpf(3)/2+s)/2)
# (4.4)  K^-(s,z) = 2^{1-w} Gamma(w) cos(pi w/2) X1(s) X1(z)
worst = 0
for s,z in [(mp.mpc(0.11,0.7),mp.mpc(0.11,-1.3)),(mp.mpc(0.3,2.1),mp.mpc(0.05,0.4)),(mp.mpc(1.2,-0.3),mp.mpc(0.9,5))]:
    w = s+z
    lhs = B(0.5-s,w)+B(0.5-z,w)-B(0.5-s,0.5-z)
    rhs = 2**(1-w)*mp.gamma(w)*mp.cos(mp.pi*w/2)*X1(s)*X1(z)
    worst = max(worst, abs(lhs-rhs)/abs(rhs))
print("(4.4) Beta/Gamma factorization, max rel err:", mp.nstr(worst,5))
# functional-equation step in (2.12): 2^{1-w}Gamma(w)cos(pi w/2)zeta(w) = pi^w zeta(1-w)
w = mp.mpc(0.22,1.7)
print("(2.12) zeta step rel err:", mp.nstr(abs(2**(1-w)*mp.gamma(w)*mp.cos(mp.pi*w/2)*mp.zeta(w)-mp.pi**w*mp.zeta(1-w))/abs(mp.zeta(1-w)),5))

# sieve
def primes_upto(n):
    s = bytearray([1])*(n+1); s[0:2]=b'\0\0'
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
P = primes_upto(2_000_000)
C2 = 1.0
for p in P[1:]: C2 *= 1-1/(p-1)**2
def S(N):
    v = 2*C2; m = N
    for p in P:
        if p*p > m: break
        if m%p==0:
            if p>2: v *= (p-1)/(p-2)
            while m%p==0: m//=p
    if m>2: v *= (m-1)/(m-2)
    return v
N = 30030
print("C2 ~", C2, " S(30030) =", S(N))
print("delta_N =", math.sqrt(S(N)/N)*math.log(N)**1.5, "(paper: 0.432310239587548)")
ps = set(primes_upto(N))
print("unordered Goldbach pairs of 30030:", sum(1 for p in ps if p<=N//2 and (N-p) in ps), "(paper: 905)")
# Lemma 4.3: sum_k S(kN) k^{-w} = S(N) zeta(w) prod_{p>2,p∤N}(1+p^{-w}/(p-2)) at w=2, N=30
N=30; w=2.0
lhs = sum(S(k*N)/k**w for k in range(1,200001))
rhs = S(N)*float(mp.zeta(w))
for p in P[1:]:
    if N%p: rhs *= 1+p**-w/(p-2)
print("Lemma 4.3 Euler product (N=30,w=2): series", lhs, "product", rhs)
# residue N/phi(N) = S(N)*prod_{p>2,p∤N}(1+1/(p(p-2)))
r = S(N)
for p in P[1:]:
    if N%p: r *= 1+1/(p*(p-2))
print("residue check:", r, "vs N/phi(N) =", 30/8)
