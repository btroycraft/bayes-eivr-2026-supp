"""Beta-min threshold in the i.i.d. Gaussian benchmark.  S0 = {0, 1}, beta0 = (b, 1.0); the competitor is the single
omission {1}.  Posterior odds Pi({1})/Pi(S0) = exp(Lambda) * I_{1}/I_{S0} for the working model (ours) and, with the
same Lambda, for regression on Z (naive) and on X0 (oracle).  For each Lambda we find b* where the median log odds
crosses 0 and report n b*^2/2 and the excess n b*^2/2 - (Lambda + 1/2 log(n/2pi)) (in units where the Schur curvature
is not yet applied; compare with the closed-form s_j of the benchmark theorem)."""
import numpy as np, sys
from select_sim import log_marg_ours, log_marg_gauss, SIG, TX, TZ

def logodds(n, b, Lam, rng):
    p = 2; X0 = TX*SIG*rng.standard_normal((n, p)); Z = X0 + TZ*SIG*rng.standard_normal((n, p))
    beta = np.array([b, 1.0]); Y = X0@beta + SIG*rng.standard_normal(n); cache = {}
    o = log_marg_ours(Z, Y, n, [1], cache)[0] - log_marg_ours(Z, Y, n, [0, 1], cache)[0]
    nv = log_marg_gauss(Z, Y, [1]) - log_marg_gauss(Z, Y, [0, 1])
    orc = log_marg_gauss(X0, Y, [1]) - log_marg_gauss(X0, Y, [0, 1])
    return Lam + np.array([o, nv, orc])

n, reps = int(sys.argv[1]), int(sys.argv[2])
rng = np.random.default_rng(21)
print(f"n={n} reps={reps}; b* (median log odds = 0) and n b*^2/2 for ours / naive Z / oracle X0")
for Lam in (2.0, 5.0, 10.0, 20.0):
    W = Lam + 0.5*np.log(n/(2*np.pi))
    guess = np.sqrt(2*W/n)
    grid = guess*np.linspace(0.6, 2.4, 13)
    med = np.array([np.median([logodds(n, b, Lam, rng) for _ in range(reps)], axis=0) for b in grid])
    bs = []
    for k in range(3):
        m = med[:, k]; idx = np.where((m[:-1] > 0) & (m[1:] <= 0))[0]
        if len(idx):
            i = idx[0]; t = m[i]/(m[i]-m[i+1]); bs.append(grid[i] + t*(grid[i+1]-grid[i]))
        else: bs.append(np.nan)
    bs = np.array(bs)
    print(f"Lambda={Lam:5.1f} W={W:6.2f} | b*: {bs[0]:.4f} {bs[1]:.4f} {bs[2]:.4f} | n b*^2/2: "
          f"{n*bs[0]**2/2:7.2f} {n*bs[1]**2/2:7.2f} {n*bs[2]**2/2:7.2f}", flush=True)
