"""Few-case posterior-selection simulation: noisy-covariate working model vs ordinary regression.
DGP: X0 = tau_x sigma N(0,1)^{n x p}, Z = X0 + tau_z sigma E, Y = X0 beta0 + sigma eps, beta0 = b on S0 (random signs).
Posteriors over all 2^p supports with the same Bernoulli prior (odds varpi = 1/p) and slab N(0, tau_b^2):
  ours   : marginal of the working model (eq. likelihood), coefficient integral by Laplace + second-order b1/n;
  naive  : ordinary Gaussian regression of Y on Z (exact marginal);
  oracle : ordinary Gaussian regression of Y on X0 (exact marginal).
Also records, for the one-omission models S0\\{j}: the realized gap g, the bound (lambda_min(Hhat0)/2) bhat_j^2 (idea A),
and the manuscript's population gap constant c_{D,U} D_S/sigma^2."""
import numpy as np, itertools, sys, time
from ref import t_of, r_of, J, grad, hess, minimize, star, G as logG
from cylinder import pieces

SIG, TX, TZ, TB = 1.0, 1.0, 0.6, 1.0
ALPHA = TX**2/(TX**2 + TZ**2); OMEGA = TX**2*TZ**2/(TX**2 + TZ**2)

def model_stats(Z, Y, n, cols):
    Zs = Z[:, cols]
    return dict(n=n, p=len(cols), omega=OMEGA, eta=1/(TB**2*n*SIG**2), H=ALPHA**2*Zs.T@Zs/(n*SIG**2),
                g=ALPHA*Zs.T@Y/(n*SIG**2), y=Y@Y/(n*SIG**2))

def log_marg_ours(Z, Y, n, cols, cache):
    """log of (n eta/2pi)^{|S|/2} I_S  (common factor (2 pi sigma^2)^{-n/2} dropped)"""
    if len(cols) == 0: return -n*(Y@Y)/(2*n*SIG**2), None
    m = model_stats(Z, Y, n, cols); bs, Jst = minimize(m, nstart=2)
    st = star(m, bs); lg = logG(m, st, n)
    corr = 0.0
    if st['evK'][0] > 1e-8 and st['evH'][0] > 1e-8:
        try: P = pieces(m, bs, st, n); corr = np.log1p(max(P['m4'] + 0.5*P['sig3sq'], -0.5))
        except Exception: corr = 0.0
    k = len(cols); neta = 1/(TB**2*SIG**2)
    cache[tuple(cols)] = (bs, Jst, st)
    return 0.5*k*np.log(neta/(2*np.pi)) - n*Jst + lg + corr, (bs, Jst, st)

def log_marg_gauss(X, Y, cols):
    """ordinary regression: Y ~ N(0, sigma^2 I + tau_b^2 X_S X_S'), without the common (2 pi)^{-n/2}"""
    n = len(Y)
    if len(cols) == 0: return -0.5*n*np.log(SIG**2) - 0.5*(Y@Y)/SIG**2
    Xs = X[:, cols]; k = len(cols)
    M = np.eye(k)*SIG**2/TB**2 + Xs.T@Xs; L = np.linalg.cholesky(M); v = np.linalg.solve(L, Xs.T@Y)
    logdet = n*np.log(SIG**2) + 2*np.log(np.diag(L)).sum() - k*np.log(SIG**2/TB**2)
    return -0.5*logdet - 0.5*(Y@Y - v@v)/SIG**2

def posterior_true(logs, p, true_idx):
    lw = np.array([l + len(S)*np.log(1/p) for S, l in logs]); lw -= lw.max(); w = np.exp(lw)
    return w[true_idx]/w.sum()

def one_dataset(n, p, s0, b, rng):
    X0 = TX*SIG*rng.standard_normal((n, p)); Z = X0 + TZ*SIG*rng.standard_normal((n, p))
    beta = np.zeros(p); beta[:s0] = b*rng.choice([-1, 1], s0)
    Y = X0@beta + SIG*rng.standard_normal(n)
    supports = [list(S) for k in range(p+1) for S in itertools.combinations(range(p), k)]
    ti = supports.index(list(range(s0)))
    cache = {}
    ours = [(S, log_marg_ours(Z, Y, n, S, cache)[0]) for S in supports]
    naive = [(S, log_marg_gauss(Z, Y, S)) for S in supports]
    oracle = [(S, log_marg_gauss(X0, Y, S)) for S in supports]
    out = dict(ours=posterior_true(ours, p, ti), naive=posterior_true(naive, p, ti), oracle=posterior_true(oracle, p, ti))
    # idea-A diagnostics on one-omission models
    bs0, J0, st0 = cache[tuple(range(s0))]; lam0 = st0['evH'][0]
    G = X0.T@X0/(n*SIG**2); kD = max(0.0, np.linalg.eigvalsh(G - TX**2*np.eye(p))[-1]); phib = TX**2 + kD
    B = np.linalg.norm(beta); c = ALPHA*TX**2; cDU = (c/(4*np.exp((np.sqrt(phib)*B + 2)**2)))/phib
    ratios = []
    for j in range(s0):
        S = [i for i in range(s0) if i != j]
        Jst = cache[tuple(S)][1] if S else Y@Y/(2*n*SIG**2)
        g = Jst - J0; ideaA = 0.5*lam0*bs0[j]**2
        XS = X0[:, S]; mu = X0@beta
        res = mu - (XS@np.linalg.lstsq(XS, mu, rcond=None)[0] if S else 0)
        DS = res@res/n
        ratios.append((g, ideaA, cDU*DS/SIG**2))
    out['diag'] = ratios
    return out

if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
    p = 8; reps = 8
    for n in (200, 800):
        for s0 in (1, 2, 4):
            for cmul in (0.5, 0.75, 1.0, 1.5, 2.0, 3.0):
                b = cmul*np.sqrt(np.log(p*n)/n); t0 = time.time()
                rs = [one_dataset(n, p, s0, b, rng) for _ in range(reps)]
                d = np.array([x for r in rs for x in r['diag']])
                print(f"n={n:4d} s0={s0} c={cmul:4.2f} b={b:.3f} nb^2={n*b*b:6.2f} | P(S0|Y): ours={np.mean([r['ours'] for r in rs]):.3f} "
                      f"naive={np.mean([r['naive'] for r in rs]):.3f} oracle={np.mean([r['oracle'] for r in rs]):.3f} | "
                      f"gap/ideaA={np.median(d[:,0]/d[:,1]):.2f} gap/cDU*D={np.median(d[:,0]/np.maximum(d[:,2],1e-300)):.2e} ({time.time()-t0:.0f}s)", flush=True)
