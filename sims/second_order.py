"""Second-order Laplace upper (and lower) bound with explicit remainders.
z = sqrt(n) Hh^{1/2} h ~ N(0,I) on U = {|z| <= s sqrt p}; f3 = -(n/6) D3[h^3] (odd), g4 = -(n/24) D4(beta*)[h^4],
e^{x} <= 1 + x + x^2/2 e^{|x|}; E[f3 g4] = 0; remainder of the 4th-order Taylor beyond beta*: v5 = n Delta4 rho^4 / 24."""
import numpy as np
from ref import *

def Q_matrix(m, bs, st):
    om, eta, ts = m['omega'], m['eta'], st['t']
    return 2*om/ts**2*((3*om + 6*eta*ts)*np.eye(m['p']) - 3*st['K'] - (8*om**2/ts + 12*eta*om)*np.outer(bs, bs))

def wick_E_lin2quad2(b, Qm):
    """E[(b.z)^2 (z Q z)^2], z ~ N(0,I), Q symmetric"""
    tr = np.trace(Qm); return (b@b)*tr**2 + 2*(b@b)*np.sum(Qm*Qm) + 4*tr*(b@Qm@b) + 8*b@Qm@Qm@b

def E_D4_star(m, bs, st, Sig):
    """E_{h~N(0,Sig)} D^4 J(beta*)[h^4] from the polynomial form in a = h K* h, b = beta* . h, c = |h|^2."""
    om, eta, ts = m['omega'], m['eta'], st['t']; K = st['K']; I = np.eye(m['p'])
    def EAB(A, B): SA, SB = Sig@A, Sig@B; return np.trace(SA)*np.trace(SB) + 2*np.trace(SA@SB)
    def EAu2(A, u): SA = Sig@A; return np.trace(SA)*(u@Sig@u) + 2*u@Sig@A@Sig@u
    def Eu4(u): return 3*(u@Sig@u)**2
    Eb4 = Eu4(bs); Eb2c = EAu2(I, bs); Ec2 = EAB(I, I); Eab2 = EAu2(K, bs); Eac = EAB(K, I)
    return om/ts**2*(om*(144*om**2*Eb4/ts**2 - 96*om*Eb2c/ts + 6*Ec2) + 12*(4*om*Eab2/ts - Eac)
                     + 12*eta*ts*(16*om**2*Eb4/ts**2 - 12*om*Eb2c/ts + Ec2))

def second_order(m, bs, st, n, s2, theta, rng, nd=200):
    """returns dict with log upper bound, log lower bound (on the ball part), and the pieces."""
    p = m['p']; ts = st['t']; nu = st['nu']; Hh = st['Hh']; lam = st['evH'][0]; evK = st['evK']
    ev, V = np.linalg.eigh(Hh); W = V@np.diag(ev**-0.5)@V.T          # Hh^{-1/2}
    Sig = np.linalg.inv(n*Hh)
    Qm = Q_matrix(m, bs, st); bt = W@bs; Qt = W@Qm@W
    sig3sq = wick_E_lin2quad2(bt, Qt)/(36*n)                          # E f3^2
    m4 = -n/24*E_D4_star(m, bs, st, Sig)                               # E g4
    A3 = bs@np.linalg.solve(st['K'], bs)
    rho = np.sqrt(s2*p/(n*lam))
    # sup |D4(beta*)[v^4]| and the modulus Delta4 on the ball (sampled)
    Vd = rng.standard_normal((nd, p)); Vd /= np.linalg.norm(Vd, axis=1)[:, None]
    d4s = np.array([D4(m, bs, v) for v in Vd]); M4o = np.abs(d4s).max()
    Delta4 = 0.0
    for k in range(60):
        u = rng.standard_normal(p); u /= np.linalg.norm(u); b = bs + rho*(k % 4 + 1)/4*u
        Delta4 = max(Delta4, max(abs(D4(m, b, v) - D4(m, bs, v)) for v in Vd[:40]))
    M4o *= 1.15; Delta4 *= 1.3                                         # sampling safety
    # M5 = sup over the ball and unit v of |D^5 J(beta)[v^5]| via central differences of the closed-form D4
    M5 = 0.0; hh = 1e-3
    for k in range(40):
        u = rng.standard_normal(p); u /= np.linalg.norm(u); b = bs + rho*(k % 4 + 1)/4*u
        for v in Vd[:30]:
            M5 = max(M5, abs(D4(m, b + hh*v, v) - D4(m, b - hh*v, v))/(2*hh))
    M5 *= 1.3
    E_h5 = 2**2.5*special.gamma((p+5)/2)/special.gamma(p/2)/(n*lam)**2.5
    Y = n*M5*rho**5/120
    F = np.linalg.norm(bt)*np.linalg.eigvalsh(Qt)[[0, -1]].__abs__().max()*s2**1.5*p**1.5/(6*np.sqrt(n))
    G4 = M4o*s2**2*p**2/(24*n*lam**2)
    v5 = Delta4*s2**2*p**2/(24*n*lam**2)
    s4sq = M4o**2*p*(p+2)*(p+4)*(p+6)/(576*n**2*lam**4)
    tailU = chi2u(p, s2*p)
    quint = n*M5/120*E_h5
    ball_up = 1 + m4 + np.sqrt(s4sq*tailU) + 0.5*np.exp(F+G4)*(sig3sq + s4sq) + np.exp(Y+F+G4)*quint
    # lower bound on the ball part: e^x >= 1 + x + x^2/2 - |x|^3/6 e^{|x|};  E[x^2 1_U] >= E x^2 - sqrt(E x^4 gamma(U^c)), E x^4 <= 2(E f3^4 + E g4^4) <= 2(729 sig3sq^2 + ...)
    Eh16 = np.prod([p + 2*k for k in range(8)])/(n*lam)**8
    Eg4_4 = (n*M4o/24)**4*Eh16
    Ex4 = 8*(729*sig3sq**2 + Eg4_4)                                    # (a+b)^4 <= 8(a^4+b^4); hypercontractivity for f3
    ball_lo = ((1 - tailU) + m4 - np.sqrt(s4sq*tailU) + 0.5*sig3sq - 0.5*np.sqrt(Ex4*tailU)
               - (F+G4)*np.exp(F+G4)/6*(sig3sq + s4sq)) - np.exp(F+G4)*quint
    G0 = G(m, st, n)
    T = theta*ts
    tail2 = theta**(p/2)*np.sqrt(1 + nu*ts*A3)*chi2u(p, s2*p/(theta*(1 + nu*ts*A3)))
    up = np.logaddexp(G0 + np.log(ball_up + tail2), log_tails(m, st, n, theta))
    lo = G0 + np.log(ball_lo) if ball_lo > 0 else None
    return dict(up=up, lo=lo, m4=m4, sig3sq=sig3sq, F=F, G4=G4, v5=v5, quint=quint, M5=M5, Y=Y, s4sq=s4sq, tailU=tailU, tail2=tail2, b1_over_n=m4 + 0.5*sig3sq, M4o=M4o, Delta4=Delta4)

if __name__ == '__main__':
    rng = np.random.default_rng(0)
    # --- verify the Wick formulas by Monte Carlo (p=4)
    m = make_model(800, 4, seed=5); bs, Jst = minimize(m); st = star(m, bs); n = 800
    Sig = np.linalg.inv(n*st['Hh']); L = np.linalg.cholesky(Sig); Z = rng.standard_normal((400000, 4)); Hs = Z@L.T
    Qm = Q_matrix(m, bs, st); ev, V = np.linalg.eigh(st['Hh']); W = V@np.diag(ev**-0.5)@V.T
    mc = np.mean((Z@(W@bs))**2*np.einsum('ij,jk,ik->i', Z, W@Qm@W, Z)**2); print("Wick lin2quad2:", wick_E_lin2quad2(W@bs, W@Qm@W), "MC:", mc)
    d4 = np.array([D4(m, bs, h/np.linalg.norm(h))*np.linalg.norm(h)**4 for h in Hs[:60000]]); print("E D4[h^4]:", E_D4_star(m, bs, st, Sig), "MC:", d4.mean(), "+-", d4.std()/np.sqrt(len(d4)))
    # --- bounds vs truth
    print(f"{'p':>2} {'n':>6} {'regime':10s} | {'log(N/G0)':>9} {'b1/n':>8} | {'2nd-order up':>12} {'2nd-order lo':>12} | {'doc best up':>11} {'doc best lo':>11} | F  G4  v5  tailU")
    for p in (2, 3, 4):
        for n in (300, 1000, 3000, 10000, 30000):
            for name, kw in (('correct', {}), ('over(0.7)', dict(sigma_true=0.7))):
                bt = np.array([0.7, -0.4, 0.3, -0.5, 0.35, 0.2, -0.3, 0.25][:p]); m = make_model(n, p, seed=3, beta_true=bt, **kw)
                bs, Jst = minimize(m); st = star(m, bs); N = N_quad(m, bs, Jst, n) if p <= 3 else N_is(m, bs, Jst, n, nsamp=1_500_000)[0]
                G0 = G(m, st, n); best = None
                for th in C_theta(m, n):
                    for s2 in (2, 3, 4, 6, 9):
                        r = second_order(m, bs, st, n, s2, th, rng)
                        if best is None or r['up'] < best['up']: best = r; best_s2 = s2
                lo_cands = [second_order(m, bs, st, n, s2, 2.0, rng)['lo'] for s2 in (2, 3, 4, 6, 9)]; lo = max([v for v in lo_cands if v is not None], default=np.nan)
                up_doc = min(v for v in best_upper_all(m, bs, st, n, rng).values() if v is not None); lo_doc = max(v for v in best_lower(m, bs, st, n, rng).values() if v is not None)
                print(f"{p:2d} {n:6d} {name:10s} | {np.log(N)-G0:+9.4f} {best['b1_over_n']:+8.4f} | {best['up']-np.log(N):+12.4f} {lo-np.log(N):+12.4f} | {up_doc-np.log(N):+11.4f} {lo_doc-np.log(N):+11.4f} | F={best['F']:.2f} G4={best['G4']:.3f} quint={best['quint']:.4f} M5={best['M5']:.1f} tail={best['tailU']:.1e} s2={best_s2}", flush=True)
