"""Reference harness (numpy): models, minimizer, exact-ish N, and the document's bounds.
Run from a directory other than /tmp.  All quantities in ORIGINAL coordinates unless noted."""
import numpy as np
from scipy import special, optimize

# ------------------------------------------------------------------ model
def make_model(n, p, seed=0, beta_true=None, sigma_true=1.0, sigma=1.0, alpha=0.6, omega=0.7,
               neta=1.0, col_scales=None, collinear=None):
    rng = np.random.default_rng(seed)
    Z = rng.standard_normal((n, p))
    if collinear is not None:            # (j, k, rho): column j := rho*col k + sqrt(1-rho^2)*col j
        j, k, r = collinear
        Z[:, j] = r*Z[:, k] + np.sqrt(1-r*r)*Z[:, j]
    if col_scales is not None:
        Z = Z*np.asarray(col_scales)[None, :]
    if beta_true is None:
        beta_true = rng.normal(0, 0.8, p)
    beta_true = np.asarray(beta_true, float)
    tt = 1 + omega*beta_true@beta_true
    Y = alpha*Z@beta_true + sigma_true*np.sqrt(tt)*rng.standard_normal(n)
    return dict(n=n, p=p, omega=omega, eta=neta/n, sigma=sigma, alpha=alpha, Z=Z, Y=Y,
                H=alpha**2*Z.T@Z/(n*sigma**2), g=alpha*Z.T@Y/(n*sigma**2), y=Y@Y/(n*sigma**2))

def submodel(m, cols):
    cols = list(cols)
    return dict(n=m['n'], p=len(cols), omega=m['omega'], eta=m['eta'], sigma=m['sigma'], alpha=m['alpha'],
                Z=m['Z'][:, cols], Y=m['Y'], H=m['H'][np.ix_(cols, cols)], g=m['g'][cols], y=m['y'])

def ring_model(p, n, y=10.0, omega=1.0, eta=0.01):
    H = np.diag([2.0, 1.0] + [1.0]*(p-2)); g = np.zeros(p); g[0] = 1.0
    return dict(n=n, p=p, omega=omega, eta=eta, H=H, g=g, y=y)

# ------------------------------------------------------------------ criterion
def t_of(m, b): return 1 + m['omega']*np.sum(b*b, axis=-1)
def r_of(m, b): return m['y'] - 2*(b@m['g']) + np.einsum('...i,ij,...j->...', b, m['H'], b)
def J(m, b):
    t = t_of(m, b); return 0.5*np.log(t) + r_of(m, b)/(2*t) + m['eta']*np.sum(b*b, axis=-1)/2
def kappa(m, b): t = t_of(m, b); return m['omega']*(1 - r_of(m, b)/t) + m['eta']*t
def grad(m, b):
    t, r = t_of(m, b), r_of(m, b); w = m['H']@b - m['g']
    return m['omega']*b/t*(1 - r/t) + w/t + m['eta']*b
def hess(m, b):
    t, r, k = t_of(m, b), r_of(m, b), kappa(m, b); w = m['H']@b - m['g']; om = m['omega']; p = m['p']
    return (m['H'] + k*np.eye(p))/t - 2*om/t**2*(np.outer(b, w) + np.outer(w, b)) + 2*om**2/t**2*(2*r/t - 1)*np.outer(b, b)

def D3(m, b, v):
    """exact D^3 J(b)[v,v,v] for unit v (eq. D3)"""
    t = t_of(m, b); om = m['omega']; k = kappa(m, b); xi = 4*om*(b@v)**2/t
    return om/t**2*(2*(b@v)*(om*(3-2*xi) - 3*v@(m['H']@v) - 3*k + 3*m['eta']*t*(2-xi)) + 6*t*(xi-1)*(v@grad(m, b)))
def D4(m, b, v):
    t = t_of(m, b); om = m['omega']; k = kappa(m, b); xi = 4*om*(b@v)**2/t
    return om/t**2*(om*(9*xi*xi-24*xi+6) + 12*(v@(m['H']@v) + k)*(xi-1) + 12*m['eta']*t*(xi*xi-3*xi+1)
                    + 48*om*(2-xi)*(b@v)*(v@grad(m, b)))

def minimize(m, nstart=12, seed=0):
    rng = np.random.default_rng(seed); p = m['p']; best = None
    starts = [np.zeros(p)] + [rng.normal(0, 1.5, p) for _ in range(nstart)]
    if 'H' in m and p >= 1:
        try: starts.append(np.linalg.solve(m['H'] + 1e-9*np.eye(p), m['g']))
        except Exception: pass
    for x0 in starts:
        res = optimize.minimize(lambda b: J(m, b), x0, jac=lambda b: grad(m, b), method='BFGS', options=dict(gtol=1e-12, maxiter=2000))
        x = res.x
        for _ in range(30):                       # Newton polish
            gr = grad(m, x)
            if np.linalg.norm(gr) < 1e-13: break
            Hm = hess(m, x); ev = np.linalg.eigvalsh(Hm)
            if ev[0] < 1e-9: Hm = Hm + (1e-6 - ev[0])*np.eye(p)
            d = np.linalg.solve(Hm, gr); step = 1.0; f = J(m, x)
            while step > 1e-10 and J(m, x - step*d) > f: step *= 0.5
            x = x - step*d
        f = J(m, x)
        if best is None or f < best[1] - 1e-14: best = (x, f)
    return best

def star(m, bs):
    ts, rs = t_of(m, bs), r_of(m, bs); k = m['omega']*(1 - rs/ts) + m['eta']*ts
    K = m['H'] + k*np.eye(m['p']); nu = 2*m['omega']**2/ts**2 + 4*m['eta']*m['omega']/ts
    Hh = K/ts + nu*np.outer(bs, bs)
    return dict(t=ts, r=rs, kappa=k, K=K, nu=nu, Hh=Hh, evK=np.linalg.eigvalsh(K), evH=np.linalg.eigvalsh(Hh))

# ------------------------------------------------------------------ N: quadrature (p<=3) and importance sampling
def N_quad(m, bs, Jst, n, nsig=12.0, per_sig=12, window=None):
    st = star(m, bs); p = m['p']
    lam = st['evH'][0]
    if lam <= 1e-12 or window is not None:
        w = window if window is not None else 4.0; M = 1500 if p <= 2 else 220
        axes = [np.linspace(bs[i]-w, bs[i]+w, M) for i in range(p)]
    else:
        sig = 1/np.sqrt(n*lam); w = nsig*sig; M = int(2*nsig*per_sig)+1
        axes = [np.linspace(bs[i]-w, bs[i]+w, M) for i in range(p)]
    grids = np.meshgrid(*axes, indexing='ij'); B = np.stack([g.ravel() for g in grids], -1)
    vals = np.exp(np.clip(-n*(J(m, B) - Jst), -700, 0))
    h = np.prod([a[1]-a[0] for a in axes])
    return vals.sum()*h

def N_is(m, bs, Jst, n, nsamp=2_000_000, df=5, scale=1.4, seed=1, chunk=500_000):
    """importance sampling with a multivariate-t proposal centred at bs; returns (estimate, rel. std. err.)"""
    rng = np.random.default_rng(seed); st = star(m, bs); p = m['p']
    Sig = scale**2*np.linalg.inv(n*st['Hh']); L = np.linalg.cholesky(Sig); logdet = 2*np.log(np.diag(L)).sum()
    tot, tot2, cnt = 0.0, 0.0, 0
    lognorm = special.gammaln((df+p)/2) - special.gammaln(df/2) - p/2*np.log(df*np.pi) - 0.5*logdet
    while cnt < nsamp:
        k = min(chunk, nsamp-cnt)
        z = rng.standard_normal((k, p)); u = rng.chisquare(df, k)
        h = (z@L.T)/np.sqrt(u/df)[:, None]; B = bs + h
        q = np.linalg.solve(L, h.T).T; quad = np.sum(q*q, axis=1)
        logq = lognorm - (df+p)/2*np.log1p(quad/df)
        logw = -n*(J(m, B) - Jst) - logq
        w = np.exp(logw); tot += w.sum(); tot2 += (w*w).sum(); cnt += k
    mean = tot/cnt; var = tot2/cnt - mean*mean
    return mean, np.sqrt(var/cnt)/mean

# ------------------------------------------------------------------ helpers
def chi2u(k, x): return special.chdtrc(k, x)
def sph(p): return 2*np.pi**(p/2)/special.gamma(p/2)
def ell(u): return np.log(u) + 1/u - 1
def Rinf(m): return np.sqrt((np.exp(2*m['y']+4)-1)/m['omega'])

def sample_derivs(m, bs, rho, rng, npts=80, ndir=60):
    """(M3, M4+, M4-) sampled on the ball of radius rho (over-estimates the sup only by sampling error)."""
    p = m['p']; M3 = M4p = M4m = 0.0
    pts = [bs] + [bs + rho*(k % 4 + 1)/4*u for k, u in enumerate(rng.standard_normal((npts, p)))]
    for b in pts:
        b = np.asarray(b, float)
        if b is not bs and np.linalg.norm(b-bs) > 0:
            b = bs + (b-bs)/np.linalg.norm(b-bs)*min(np.linalg.norm(b-bs), rho)
        V = rng.standard_normal((ndir, p)); V /= np.linalg.norm(V, axis=1)[:, None]
        for v in V:
            d3 = abs(D3(m, b, v)); d4 = D4(m, b, v)
            M3 = max(M3, d3); M4p = max(M4p, d4); M4m = max(M4m, -d4)
    return M3, M4p, M4m

# ------------------------------------------------------------------ the document's bounds (log values)
def G(m, st, n, c=0.0): return (m['p']/2)*np.log(2*np.pi/n) - 0.5*np.linalg.slogdet(st['Hh'] + c*np.eye(m['p']))[1]

def log_shell(m, bs, st, n, theta, mu):
    """eq. shell with V_+ = eigen-directions of K* with eigenvalue >= mu (only the full-V_+ case is implemented exactly;
    for a flat block we return None)."""
    p = m['p']; T = theta*st['t']; ev = st['evK']
    if ev[0] < mu: return None
    core = (p/2)*np.log(2*np.pi*T/n) - 0.5*np.log(ev).sum()
    return np.logaddexp(core, log_tails(m, st, n, theta))

def C_theta(m, n):
    p = m['p']; L = p*np.log(2*n*Rinf(m)); out = [2.0]
    if 0 < 16*L < n: out.append(1/(1-2*np.sqrt(L/n)))
    L1 = p*np.log(n)
    if 16*L1 < n: out.append(1/(1-2*np.sqrt(L1/n)))
    return out

def log_tails(m, st, n, theta):
    """log of the smaller of (annulus+far tail) [old] and the alternative annulus eq. annulus [when admissible]"""
    p = m['p']; T = theta*st['t']; RT = np.sqrt((T-1)/m['omega'])
    old = np.exp(-n*ell(theta)/2)*sph(p)/p*max(Rinf(m)**p - RT**p, 0) + np.exp(-n)*(2*np.pi/(n*m['eta']))**(p/2)
    v = np.log(old + 1e-300)
    if p >= 2 and n*(1-1/theta) >= p+2:
        v = min(v, (p/2)*np.log(np.pi*T/m['omega']) - special.gammaln(p/2) - n*ell(theta)/2)
    return v

def log_laplace(m, bs, st, n, theta, rho, M4m):
    p = m['p']; ts = st['t']; K = st['K']; nu = st['nu']; ev = st['evK']
    c3 = 5*m['omega'] + 3*ev[-1] + 6*m['eta']*ts
    Om = st['Hh'] - M4m*rho**2/12*np.eye(p) - n*m['omega']**2*rho**4*c3**2/(9*ts**4)*np.outer(bs, bs)
    if np.linalg.eigvalsh(Om)[0] <= 0: return None
    T = theta*ts
    t1 = (p/2)*np.log(2*np.pi/n) - 0.5*np.linalg.slogdet(Om)[1]
    t2 = (2*np.pi*T/n)**(p/2)*np.exp(-0.5*np.log(ev).sum())*chi2u(p, n*ev[0]*rho**2/T)
    RT = np.sqrt((T-1)/m['omega']); ann = np.exp(-n*ell(theta)/2)*sph(p)/p*max(Rinf(m)**p - RT**p, 0)
    tail = np.exp(-n)*(2*np.pi/(n*m['eta']))**(p/2)
    return np.logaddexp(t1, np.log(t2 + ann + tail + 1e-300))

def log_clean1(m, st, n, M3, lam):
    p = m['p']; c = M3/3*np.sqrt(2*p/(n*lam))
    return np.log(0.8427) + G(m, st, n, c)
def log_clean2(m, st, n, M4p, lam):
    p = m['p']; Hi = np.linalg.inv(st['Hh'])
    d4 = M4p*(np.trace(Hi)**2 + 2*np.trace(Hi@Hi))/(24*n)
    v = np.exp(-d4) - 0.0456
    return None if v <= 0 else G(m, st, n) + np.log(v)
def log_iso(m, bs, st, n, rhobar=None, mass=True):
    p = m['p']; ts = st['t']; lam = st['evH'][0]
    if rhobar is None:
        cands = [(4*p*ts**2/(n*m['omega']**2))**0.25]
        if lam > 0: cands.append(np.sqrt(2*p/(n*lam)))
        rhobar = min(cands)
    tm = 1 + m['omega']*max(np.linalg.norm(bs)-rhobar, 0)**2
    u = tm/ts; Ups = 2*ell(u)/(u-1)**2 if abs(u-1) > 1e-10 else 1.0
    C = Ups/(4*ts**2) + m['eta']/(2*m['omega']*tm)
    Om = st['K']/tm + 8*C*m['omega']**2*np.outer(bs, bs) + 2*C*m['omega']**2*rhobar*(4*np.linalg.norm(bs)+rhobar)*np.eye(p)
    evO = np.linalg.eigvalsh(Om)
    mf = 1 - chi2u(p, n*rhobar**2*evO[0]) if mass else 1.0
    return (p/2)*np.log(2*np.pi/n) - 0.5*np.linalg.slogdet(Om)[1] + np.log(mf)

def best_upper(m, bs, st, n, rng):
    out = {}
    for th in C_theta(m, n):
        v = log_shell(m, bs, st, n, th, st['evK'][0]);  out[f'shell(th={th:.3f})'] = v
        for c in (2, 3, 4, 6):
            rho = np.sqrt(c*th*st['t']*m['p']/(n*st['evK'][0]))
            M3, M4p, M4m = sample_derivs(m, bs, rho, rng, npts=40, ndir=30)
            v = log_laplace(m, bs, st, n, th, rho, 1.3*M4m); out[f'laplace(th={th:.2f},c={c})'] = v
    return out

def best_lower(m, bs, st, n, rng):
    out = {}; p = m['p']; lam = st['evH'][0]
    if lam > 0:
        for c in (4, 6, 9):
            rho = np.sqrt(c*p/(n*lam)); M3, M4p, M4m = sample_derivs(m, bs, rho, rng, npts=40, ndir=30)
            if c >= 2: out[f'clean1(rho^2={c}p/nlam)'] = log_clean1(m, st, n, 1.2*M3, lam)
            out[f'clean2(rho^2={c}p/nlam)'] = log_clean2(m, st, n, 1.2*M4p, lam)
    out['iso'] = log_iso(m, bs, st, n)
    if lam > 0:
        from second_order import second_order
        for s2 in (2, 3, 4, 6, 9):
            try:
                v = second_order(m, bs, st, n, s2, 2.0, rng)['lo']
                if v is not None: out[f'second(s2={s2})'] = v
            except Exception: pass
            from radial import radial_ball
            v = radial_ball(m, bs, st, n, s2, rng, lower=True)
            if v > 0: out[f'radial(s2={s2})'] = G(m, st, n) + np.log(v)
    from newbounds import log_nearflat
    ev = np.sort(st['evK'])
    for mu in [0.5*(ev[i]+ev[i+1]) for i in range(len(ev)-1) if ev[i+1] > ev[i]*(1+1e-9)]:
        for vt in (0.5, 1, 2, 4):
            for vtp in (0.5, 1, 2, 4):
                v = log_nearflat(m, bs, st, n, mu, vt, vtp)
                if v is not None: out[f'nearflat(mu={mu:.3g},vt={vt},vtp={vtp})'] = v
    return out

if __name__ == '__main__':
    rng = np.random.default_rng(0)
    for p in (2, 3):
        for n in (1000, 10000):
            m = make_model(n, p, seed=3, beta_true=[0.7, -0.4, 0.3][:p]); bs, Jst = minimize(m); st = star(m, bs)
            Nq = N_quad(m, bs, Jst, n); Ni, se = N_is(m, bs, Jst, n, nsamp=400_000)
            print(f"p={p} n={n}: N_quad={Nq:.6e} N_is={Ni:.6e} (rel se {se:.1e})  logG0={G(m, st, n):.4f} logN={np.log(Nq):.4f}")
            up = best_upper(m, bs, st, n, rng); lo = best_lower(m, bs, st, n, rng)
            print("   upper:", {k: (round(v-np.log(Nq), 4) if v is not None else None) for k, v in up.items()})
            print("   lower:", {k: (round(v-np.log(Nq), 4) if v is not None else None) for k, v in lo.items()})
    # finite-difference check of D3/D4
    m = make_model(500, 3, seed=1); b = np.array([0.3, -0.2, 0.5]); v = np.array([0.6, 0.0, 0.8]); hstep = 1e-2
    f = lambda s: J(m, b + s*v)
    fd3 = (f(2*hstep) - 2*f(hstep) + 2*f(-hstep) - f(-2*hstep))/(2*hstep**3)
    fd4 = (f(2*hstep) - 4*f(hstep) + 6*f(0) - 4*f(-hstep) + f(-2*hstep))/hstep**4
    print("D3 closed form", D3(m, b, v), "fd", fd3, " D4 closed form", D4(m, b, v), "fd", fd4)

# ------------------------------------------------------------------ shell bound with a flat block (eq. flatj), and an offset-aware k=1 variant
def Phi_bar(k, A, b0, vpl):
    """eq. flatj: flat-block factor for dim V_+^perp = k, offset norm b0 = |proj_{V_+^perp} beta*|, vpl = v_+^*."""
    from math import gamma as G_, floor, comb, pi, sqrt
    if k == 0: return 1.0
    if k == 1: return 2**1.25*G_(1.25)*A**-0.25
    kap = (k-2)/2; q = floor(kap)
    def m(i):   # i half-integer or integer >= 0
        if abs(i - round(i)) < 1e-12 and i >= 0:   # integer: sharper form
            i = int(round(i)); return b0**(2*i) + sum(comb(i, j)*b0**(2*(i-j))*(8*vpl)**(j/2)*G_((j+1)/2)/(2*sqrt(pi)) for j in range(1, i+1))
        two_i = int(round(2*i))
        return b0**(2*i) + sum(comb(two_i, j)*b0**(2*i-j)*(8*vpl)**(j/4)*G_((j+2)/4)/(2*sqrt(pi)) for j in range(1, two_i+1))
    s = sqrt(pi/A)*m(kap)
    for j in range(q+1):
        s += comb(q, j)*(G_((j+1)/2)*A**(-(j+1)/2)*m(kap-j) + ((abs(kap-round(kap)) > 1e-12)*G_((2*j+3)/4)*A**(-(2*j+3)/4)*m(q-j)))
    return pi**(kap+1)/(2*G_(kap+1))*s

def log_shell_general(m, bs, st, n, theta, mu, offset_aware=False):
    """eq. shell for any threshold mu (eigen-directions of K* below mu form the flat block).  With offset_aware and
    a one-dimensional flat block, use  int e^{-A(s^2-c)^2} ds <= min{2.1558 A^{-1/4}, (4/3) sqrt(pi/(A c0)) + sqrt(c0) e^{-9 A c0^2/16}
    + 2.1558 A^{-1/4} P(c < c0)}  with c0 = b0^2/2, P(c<c0) = P(|beta_+|^2 > |beta*|^2 - c0) under the V_+ Gaussian (bounded by Markov on the chi-square)."""
    p = m['p']; T = theta*st['t']; ev, U = np.linalg.eigh(st['K'])
    plus = ev >= mu; k = int((~plus).sum()); dimp = p - k
    A = n*m['omega']**2/(4*T**2) + n*m['eta']*m['omega']/(2*T)
    bp = U[:, plus].T@bs; b0 = np.linalg.norm(U[:, ~plus].T@bs)
    vpl = (T/n)*np.sum(bp**2/ev[plus]) if dimp > 0 else 0.0
    core_plus = (dimp/2)*np.log(2*np.pi*T/n) - 0.5*np.log(ev[plus]).sum() if dimp > 0 else 0.0
    Phi = Phi_bar(k, A, b0, vpl)
    if offset_aware and k == 1 and b0 > 0 and dimp > 0:
        c0 = b0**2/2
        # c = |beta*|^2 - |beta_+|^2 < c0  iff  |beta_+|^2 > |bp|^2 + b0^2 - c0 = |bp|^2 + c0.  Under h_+ ~ N(0, (T/n) K_+^{-1}):
        # |bp + h_+|^2 <= |bp|^2 + 2 bp.h_+ + |h_+|^2 ; bound P via Chebyshev/Markov on the quadratic: E|h_+|^2 = tr((T/n)K_+^{-1}), var(2 bp.h_+) = 4 vpl.
        mean_extra = (T/n)*np.sum(1/ev[plus]); sd_lin = 2*np.sqrt(vpl)
        # P(2bp.h + |h|^2 > c0) <= P(2 bp.h > c0/2) + P(|h|^2 > c0/2) ; Gaussian tail + Markov (crude but explicit)
        P = 0.5*special.erfc((c0/2)/(sd_lin*np.sqrt(2))) + min(1.0, mean_extra/(c0/2))
        Phi = min(Phi, (4/3)*np.sqrt(np.pi/(A*c0)) + np.sqrt(c0)*np.exp(-9*A*c0**2/16) + 2**1.25*special.gamma(1.25)*A**-0.25*P)
    core = core_plus + np.log(Phi)
    return np.logaddexp(core, log_tails(m, st, n, theta))

def best_upper_all(m, bs, st, n, rng):
    from newbounds import log_shell_off
    from second_order import second_order
    out = best_upper(m, bs, st, n, rng); ev = np.sort(st['evK'])
    if st['evK'][0] > 0 and st['evH'][0] > 0:
        from nearflat_upper2 import nearflat_upper2
        for th in C_theta(m, n):
            for s2 in (2, 3, 4, 6, 9, 16, 25):
                try: out[f'second(th={th:.2f},s2={s2})'] = second_order(m, bs, st, n, s2, th, rng)['up']
                except Exception: pass
                for Th in (th,):
                    for dk in (1.0, 2.0, 3.0, 4.0):
                        try:
                            from radial import radial_upper, pieces, derivative_bounds, signed_D4
                            P = pieces(m, bs, st, n); R2 = s2*m['p']
                            dv = derivative_bounds(m, bs, st, n, np.sqrt(R2/(n*P['lam'])), rng)
                            out[f'radial(th={th:.2f},s2={s2},dk={dk})'] = radial_upper(m, bs, st, n, s2, Th, dk, P, dv, signed_D4(m, bs, rng))[0]
                        except Exception: pass
                for g in (0.25, 0.5):
                    try:
                        r = nearflat_upper2(m, bs, st, n, s2, th, g, rng)
                        if r is not None: out[f'nfsecond(th={th:.2f},s2={s2},g={g})'] = r[0]
                    except Exception: pass
    # thresholds strictly between consecutive eigenvalues (avoid rounding ties), plus below the smallest
    mus = [ev[0]*0.5] + [0.5*(ev[i]+ev[i+1]) for i in range(len(ev)-1) if ev[i+1] > ev[i]*(1+1e-9)]
    for th in C_theta(m, n):
        for mu in mus:
            out[f'shellflat(th={th:.2f},mu={mu:.3g})'] = log_shell_general(m, bs, st, n, th, mu)
            for g in (0.5, 0.75, 0.9):
                for t0 in (0.5, 0.75):
                    v = log_shell_off(m, bs, st, n, th, mu, g, t0)
                    if v is not None: out[f'flat1off(th={th:.2f},mu={mu:.3g},g={g},t0={t0})'] = v
    return out

def N_is_mix(m, bs, Jst, n, nsamp=4_000_000, df=5, scale=1.4, wg=0.9, seed=11, chunk=500_000):
    """defensive-mixture importance sampling: wg*N(0,(n Hh)^{-1}) + (1-wg)*t_df(scale); returns (estimate, rel. std. err.)"""
    rng = np.random.default_rng(seed); st = star(m, bs); p = m['p']
    S0 = np.linalg.inv(n*st['Hh']); L0 = np.linalg.cholesky(S0); ld0 = 2*np.log(np.diag(L0)).sum()
    L1 = scale*L0; ld1 = ld0 + 2*p*np.log(scale)
    lnt = special.gammaln((df+p)/2) - special.gammaln(df/2) - p/2*np.log(df*np.pi) - 0.5*ld1
    lng = -p/2*np.log(2*np.pi) - 0.5*ld0
    tot, tot2, cnt = 0.0, 0.0, 0
    while cnt < nsamp:
        k = min(chunk, nsamp-cnt); z = rng.standard_normal((k, p))
        pick = rng.random(k) < wg; u = rng.chisquare(df, k)
        h = np.where(pick[:, None], z@L0.T, (z@L1.T)/np.sqrt(u/df)[:, None])
        q0 = np.linalg.solve(L0, h.T).T; d0 = np.sum(q0*q0, axis=1); d1 = d0/scale**2
        logq = np.logaddexp(np.log(wg) + lng - d0/2, np.log(1-wg) + lnt - (df+p)/2*np.log1p(d1/df))
        w = np.exp(-n*(J(m, bs + h) - Jst) - logq); tot += w.sum(); tot2 += (w*w).sum(); cnt += k
    mean = tot/cnt; var = tot2/cnt - mean*mean
    return mean, np.sqrt(var/cnt)/mean
