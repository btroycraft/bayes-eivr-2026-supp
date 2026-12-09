"""Single-addition threshold at large P.  For the true support S0 and its P single-column supersets, the posterior
odds sum is R1 = exp(-Lambda) * sum_j exp(d_j), d_j = log I_{S0+j} - log I_{S0} (marginal log ratio, slab volume
included).  R1 = 1 at Lambda + 1/2 log n - log P = T, with T = logsumexp(d_j) - log P + 1/2 log n.
If the addition threshold were 2 log P, T would grow like log P; the regression threshold log P + 1/2 loglog P makes
T grow like 1/2 loglog P + O(1).  Reported for: ours (working model), naive regression on Z, oracle on X0."""
import numpy as np, sys
from scipy.special import logsumexp
from select_sim import log_marg_ours, log_marg_gauss, SIG, TX, TZ

rng = np.random.default_rng(11)
n, s0, b, reps = 1000, 2, 0.6, 6
print(f"n={n} s0={s0} b={b} reps={reps}")
print("   P   log P  .5loglogP |  T_ours  T_naive  T_oracle   (mean over reps; s.d. in brackets)")
for P in (20, 100, 500, 2000):
    p = s0 + P; T = {'o': [], 'n': [], 'r': []}
    for r in range(reps):
        X0 = TX*SIG*rng.standard_normal((n, p)); Z = X0 + TZ*SIG*rng.standard_normal((n, p))
        beta = np.zeros(p); beta[:s0] = b*rng.choice([-1, 1], s0); Y = X0@beta + SIG*rng.standard_normal(n)
        S0 = list(range(s0)); cache = {}
        l0o = log_marg_ours(Z, Y, n, S0, cache)[0]; l0n = log_marg_gauss(Z, Y, S0); l0r = log_marg_gauss(X0, Y, S0)
        do = np.array([log_marg_ours(Z, Y, n, S0+[j], cache)[0] - l0o for j in range(s0, p)])
        dn = np.array([log_marg_gauss(Z, Y, S0+[j]) - l0n for j in range(s0, p)])
        dr = np.array([log_marg_gauss(X0, Y, S0+[j]) - l0r for j in range(s0, p)])
        for k, d in (('o', do), ('n', dn), ('r', dr)):
            T[k].append(logsumexp(d) - np.log(P) + 0.5*np.log(n))
    f = lambda v: f"{np.mean(v):6.2f}[{np.std(v):.2f}]"
    print(f"{P:5d}  {np.log(P):5.2f}  {0.5*np.log(np.log(P)):5.2f}    | {f(T['o'])} {f(T['n'])} {f(T['r'])}", flush=True)
