"""Prior-threshold check: posterior probability of S0 as the prior penalty Lambda varies, with strong signal so
that omissions do not bind.  Exact posterior over all 2^p supports, same Bernoulli prior for: ours (working model,
Laplace + second-order marginal of select_sim), naive regression on Z, oracle regression on X0.
The prior enters as q^{|S|} with log q = -Lambda + log c; we sweep the excess Lambda + 1/2 log n - log P around 0.
Theory: the addition sum needs Lambda + 1/2 log n - log P - 1/2 loglog P -> infinity (Gaussian noise columns),
and Lambda + 1/2 log n >= log P - O(1) is necessary."""
import numpy as np, itertools, sys, time
from select_sim import log_marg_ours, log_marg_gauss, SIG, TX, TZ, TB

def logs_for_dataset(n, p, s0, b, rng):
    X0 = TX*SIG*rng.standard_normal((n, p)); Z = X0 + TZ*SIG*rng.standard_normal((n, p))
    beta = np.zeros(p); beta[:s0] = b*rng.choice([-1, 1], s0); Y = X0@beta + SIG*rng.standard_normal(n)
    sup = [S for k in range(p+1) for S in itertools.combinations(range(p), k)]
    cache = {}
    ours = np.array([log_marg_ours(Z, Y, n, list(S), cache)[0] for S in sup])
    naive = np.array([log_marg_gauss(Z, Y, list(S)) for S in sup])
    orac = np.array([log_marg_gauss(X0, Y, list(S)) for S in sup])
    sizes = np.array([len(S) for S in sup]); ti = sup.index(tuple(range(s0)))
    return ours, naive, orac, sizes, ti

def post_true(lm, sizes, ti, logq):
    lw = lm + sizes*logq; lw -= lw.max(); w = np.exp(lw); return w[ti]/w.sum()

if __name__ == '__main__':
    n, p, s0, reps = int(sys.argv[1]), int(sys.argv[2]), 2, int(sys.argv[3])
    b = 0.6; rng = np.random.default_rng(7); P = p - s0
    excess = np.arange(-3.0, 4.01, 0.5)          # Lambda + 1/2 log n - log P
    # q = c*varpi with the slab normalization absorbed: ours/regression marginals already contain the slab volume,
    # so use log q = -(Lambda) directly with Lambda = excess - 1/2 log n + log P
    res = {k: np.zeros(len(excess)) for k in ('ours', 'naive', 'oracle')}
    t0 = time.time()
    for r in range(reps):
        o, nv, orc, sz, ti = logs_for_dataset(n, p, s0, b, rng)
        for i, e in enumerate(excess):
            lam = e - 0.5*np.log(n) + np.log(P)
            res['ours'][i] += post_true(o, sz, ti, -lam)/reps
            res['naive'][i] += post_true(nv, sz, ti, -lam)/reps
            res['oracle'][i] += post_true(orc, sz, ti, -lam)/reps
        print(f"rep {r+1}/{reps} ({time.time()-t0:.0f}s)", flush=True)
    print(f"n={n} p={p} s0={s0} b={b} reps={reps}; columns: excess = Lambda + 1/2 log n - log P, P(S0|Y)")
    print("excess  ours   naive  oracle   (1/2 loglog P = %.2f)" % (0.5*np.log(np.log(P))))
    for i, e in enumerate(excess):
        print(f"{e:6.1f}  {res['ours'][i]:.3f}  {res['naive'][i]:.3f}  {res['oracle'][i]:.3f}")
