"""Second-order upper bound on a cylinder with layered variance shells (candidate replacement for Lemma 22).
Whitened z = sqrt(n) Hh^{1/2} h, e = bt/|bt| (bt = Hh^{-1/2} beta*), u = e.z, z_perp = z - u e.
Cylinder U' = {|u| <= sw, |z_perp|^2 <= s2 (p-1)};  on U', |z|^2 <= R2 = sw^2 + s2 (p-1).
Inside U': |f3| <= |bt| sw |Qt|_op R2 / (6 sqrt n)  (u3c),  |g4| <= M4o R2^2/(24 n lam^2),  |y| <= M5 R2^{5/2}/(120 n^{3/2} lam^{5/2}).
Outside U' on {t <= T}: shells t in (theta_{k-1} t*, theta_k t*], dominated by exp(-n h K* h/(2 theta_k t*) - w_k);
under that Gaussian z has covariance theta_k[(1+nu t A3) e e^T + (I - e e^T)]."""
import numpy as np
from ref import *
from second_order import Q_matrix, wick_E_lin2quad2, E_D4_star

def derivative_bounds(m, bs, st, n, rho, rng, nd=200):
    p = m['p']; Vd = rng.standard_normal((nd, p)); Vd /= np.linalg.norm(Vd, axis=1)[:, None]
    M4o = 1.15*np.abs([D4(m, bs, v) for v in Vd]).max()
    M5 = 0.0; hh = 1e-3
    for k in range(40):
        u = rng.standard_normal(p); u /= np.linalg.norm(u); b = bs + rho*(k % 4 + 1)/4*u
        for v in Vd[:30]:
            M5 = max(M5, abs(D4(m, b + hh*v, v) - D4(m, b - hh*v, v))/(2*hh))
    return M4o, 1.3*M5

def pieces(m, bs, st, n):
    p = m['p']; Hh = st['Hh']; ev, V = np.linalg.eigh(Hh); W = V@np.diag(ev**-0.5)@V.T
    Qm = Q_matrix(m, bs, st); bt = W@bs; Qt = W@Qm@W
    A3 = bs@np.linalg.solve(st['K'], bs)
    return dict(bt=bt, Qt=Qt, lam=ev[0], A3=A3, r1=1 + st['nu']*st['t']*A3,
                sig3sq=wick_E_lin2quad2(bt, Qt)/(36*n), m4=-n/24*E_D4_star(m, bs, st, np.linalg.inv(n*Hh)),
                Qop=np.abs(np.linalg.eigvalsh(Qt)).max())

def cylinder_upper(m, bs, st, n, s2, cw, Theta, dk, rng, P=None, derivs=None, layered=True):
    """log upper bound; sw = cw sqrt(r1); shells theta_k = 1 + k dk/sqrt(n) up to Theta (then annulus as in Lemma 22)."""
    p = m['p']; P = P or pieces(m, bs, st, n); lam = P['lam']; r1 = P['r1']; ts = st['t']
    sw = cw*np.sqrt(r1); R2 = sw**2 + s2*(p - 1); rho = np.sqrt(R2/(n*lam))
    M4o, M5 = derivs if derivs is not None else derivative_bounds(m, bs, st, n, rho, rng)
    u3 = np.linalg.norm(P['bt'])*sw*P['Qop']*R2/(6*np.sqrt(n))
    u4 = M4o*R2**2/(24*n*lam**2); u5 = M5*R2**2.5/(120*n**1.5*lam**2.5)
    m42 = M4o**2*p*(p+2)*(p+4)*(p+6)/(576*n**2*lam**4)
    q5 = 2**2.5*special.gamma((p+5)/2)/special.gamma(p/2)*M5/(120*n**1.5*lam**2.5)
    inU = (1 - chi2u(1, sw**2))*(1 - chi2u(p-1, s2*(p-1)))
    tauc = 1 - inU
    ball = inU + P['m4'] + np.sqrt(m42*tauc) + 0.5*np.exp(u3+u4)*(P['sig3sq'] + m42) + np.exp(u3+u4+u5)*q5
    # outside the cylinder, below T = Theta t*
    def outmass(th): return th**(p/2)*np.sqrt(r1)*min(1.0, chi2u(1, sw**2/(th*r1)) + chi2u(p-1, s2*(p-1)/th))
    out = outmass(1.0)                                        # t <= t*
    if layered:
        ths = list(1 + dk*np.arange(1, 10_000)/np.sqrt(n)); ths = [t for t in ths if t < Theta] + [Theta]
        prev = 1.0
        for th in ths:
            w = n*ell(prev)/2 + n*m['eta']*ts*(prev - 1)**2/(2*m['omega']*th)
            out += np.exp(-w)*outmass(th); prev = th
    else:
        out = outmass(Theta)
    G0 = G(m, st, n)
    return np.logaddexp(G0 + np.log(ball + out), log_tails(m, st, n, Theta)), dict(u3=u3, u4=u4, u5=u5, ball=ball, out=out)

def best_cylinder(m, bs, st, n, rng, verbose=False):
    P = pieces(m, bs, st, n); best = (np.inf, None)
    Thetas = sorted(set(C_theta(m, n) + [1.5, 2.0, 3.0]))
    for s2 in (1.5, 2, 3, 4, 6):
        for cw in (2.5, 3, 3.5, 4, 5):
            sw2 = cw**2*P['r1']; rho = np.sqrt((sw2 + s2*(m['p']-1))/(n*P['lam']))
            dv = derivative_bounds(m, bs, st, n, rho, rng)
            for Th in Thetas:
                for dk in (0.5, 1.0, 2.0):
                    v, info = cylinder_upper(m, bs, st, n, s2, cw, Th, dk, rng, P, dv)
                    if v < best[0]: best = (v, dict(s2=s2, cw=cw, Theta=Th, dk=dk, **info))
    return best

def regime_models(p, n):
    bt = np.array([0.7, -0.4, 0.3, -0.5, 0.35, 0.2, -0.3, 0.25][:p])
    yield 'correct', make_model(n, p, seed=3, beta_true=bt)
    yield 'over(0.7)', make_model(n, p, seed=3, beta_true=bt, sigma_true=0.7)
    cs = np.ones(p); cs[-1] = 0.3
    yield 'under(1.6)+weak', make_model(n, p, seed=3, beta_true=np.r_[bt[:-1], 0.0], sigma_true=1.6, col_scales=cs)
    yield 'collinear(.98)', make_model(n, p, seed=3, beta_true=bt, collinear=(1, 0, 0.98))

if __name__ == '__main__':
    import sys, time
    from second_order import second_order
    rng = np.random.default_rng(0)
    ps = [int(a) for a in sys.argv[1].split(',')] if len(sys.argv) > 1 else [8]
    ns = [int(a) for a in sys.argv[2].split(',')] if len(sys.argv) > 2 else [1000, 3000, 10000]
    for p in ps:
        for n in ns:
            for name, m in regime_models(p, n):
                bs, Jst = minimize(m); st = star(m, bs)
                if p <= 3: N = N_quad(m, bs, Jst, n)
                else: N = N_is(m, bs, Jst, n, nsamp=1_500_000)[0]
                old = min(second_order(m, bs, st, n, s2, th, rng)['up'] for th in C_theta(m, n) for s2 in (2, 3, 4, 6, 9, 16, 25))
                v, info = best_cylinder(m, bs, st, n, rng)
                P = pieces(m, bs, st, n)
                print(f"p={p} n={n:6d} {name:16s} old22={old-np.log(N):+.4f}  cyl={v-np.log(N):+.4f}  r1={P['r1']:.2f} "
                      + ' '.join(f"{k}={info[k]:.3g}" for k in ('s2','cw','Theta','dk','u3','u4','u5','ball','out')), flush=True)
