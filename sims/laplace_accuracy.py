"""Accuracy of the second-order Laplace evaluation used by select_sim.py (log_marg_ours) against numerical
quadrature of the exact coefficient integral (ref.N_quad), for supports of size 1-3, in the simulation
settings of Section 6.  Reports the error of log I_S (Laplace minus quadrature)."""
import numpy as np
from ref import minimize, star, N_quad, G as logG
from cylinder import pieces
from select_sim import model_stats, SIG, TX, TZ
rng = np.random.default_rng(7)
print("n  |S|  b    max|err|  mean|err|   (log scale; 8 datasets each)")
for n in (200, 800):
    for k in (1, 2, 3):
        for b in (0.1, 0.3, 0.6):
            errs = []
            for rep in range(8):
                p = 4; X0 = TX*SIG*rng.standard_normal((n, p)); Z = X0 + TZ*SIG*rng.standard_normal((n, p))
                beta = np.zeros(p); beta[:2] = b*rng.choice([-1, 1], 2); Y = X0@beta + SIG*rng.standard_normal(n)
                cols = list(range(k)); m = model_stats(Z, Y, n, cols); bs, Jst = minimize(m, nstart=2)
                st = star(m, bs); lap = logG(m, st, n)
                try: P = pieces(m, bs, st, n); lap += np.log1p(max(P['m4'] + 0.5*P['sig3sq'], -0.5))
                except Exception: pass
                q = np.log(N_quad(m, bs, Jst, n, per_sig=10 if k == 3 else 12))
                errs.append(lap - q)
            e = np.abs(errs)
            print(f"{n:4d} {k:3d} {b:4.1f}  {e.max():.2e}  {e.mean():.2e}", flush=True)
