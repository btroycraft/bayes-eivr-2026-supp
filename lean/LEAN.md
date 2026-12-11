# The paper in Lean: design, departures and progress

Lean 4.36.0, Mathlib v4.36.0. Library `BayesEIVR` (this folder). Paper: `main.tex` of the companion repository,
"Posterior Support Recovery for Bayesian Linear Regression with Noisy Covariates". Each declaration's docstring cites
the paper label it formalizes and its status. There are no `axiom` declarations, and no definition contains
`sorry`. A result counts as proved only when its declaration and everything it uses are free of `sorry`
(`#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`).

Build: `lake build` (first build of Mathlib's cache takes a few minutes; later builds about a minute).

## Representation

- The scales `σ, τ_z, τ_x, τ_β` are the fields of `Scales`; `α`, `ω` and `v(b) = 1 + ω‖b‖²` are definitions on it.
- Data `(Y, Z)` are `Data n p` (`Y : Fin n → ℝ`, `Z : Matrix (Fin n) (Fin p) ℝ`). A support is `S : Finset (Fin p)`, and
  a coefficient vector on `S` is a function `S → ℝ`. The Euclidean squared norm is the explicit `sqNorm`, because
  Mathlib's norm on function types is the sup norm. Balls are written as sets `{b | sqNorm (b - c) ≤ r²}`.
- `J_S`, `m_S` and the support posterior are defined exactly as in `appA:eq:criterion` and `eq:posterior`; `m_S` is a
  Bochner integral against Lebesgue measure on `S → ℝ`. For `S = ∅` the space `∅ → ℝ` is a point of mass one,
  which gives the paper's convention for `m_∅` without a special case.
- Derivatives are taken along lines: the gradient `grad` and the Hessian matrix `hess` are the explicit formulas of
  `appA:lem:expansion`(i) and `appA:eq:hessgen`, and theorems prove that they are the first and second derivatives
  of `u ↦ J_S(b + u h)`. Loewner inequalities `A ⪰ μ I` are written as `∀ x, μ ‖x‖² ≤ xᵀAx`.
- Derivative tensors `D^k f(x)` are Mathlib's `iteratedFDeriv ℝ k f x`. Because Mathlib's norm on `ι → ℝ` is the
  sup norm, the paper's Euclidean bound `‖D^k f(x)‖_op ≤ M` is the predicate `OpBound k f x M`:
  `|D^k f(x)[u₁, …, u_k]| ≤ M ‖u₁‖ ⋯ ‖u_k‖` for all directions (`Derivatives.lean`). `J_S` is analytic
  (`contDiff_J`), so its tensors are symmetric, and their diagonal values are proved equal to `grad`, `hess`, `d3J`
  and `d4J` (`AppA/Tensor.lean`).
- `λ_min` and `λ_1 = λ_max` are defined by the Rayleigh quotient (`lamMin`, `lamMax`); for symmetric matrices these
  are the extreme eigenvalues.
- For `S' ⊆ S` a vector on `S` is split as `(b', d)` with `d` indexed by `Blk S' S = {j : S // j ∉ S'}`; `join` and
  `pad` reassemble it, and `integral_split` is Fubini–Tonelli for this split.
- `χ²_d(x)` is `chiSqTail d x`, defined from the product of standard normal laws.
- The truth is `Truth n p` (`X0`, `β0`). The noise `(ε, E)` lives on `Noise n p` with the product standard normal law
  `noiseLaw n p`; `s.data θ ω` is the data `(Y, Z)` of `eq:data`, and `E₀[f] = s.E0 θ f`. `G = X₀ᵀX₀/(nσ²)` is
  `Truth.G`.

## Shared definitions (consolidated 2026-12-11)

- `stdGauss ι` and `stdGaussMat α β` (`StdGauss.lean`) are the standard Gaussian product laws on `ι → ℝ` and on
  matrices; every part of the library uses them (`noiseLaw` is `stdGauss ⊗ stdGaussMat`).
- `opNormRect` and `sMinRect` (`MatrixNorms.lean`) are the operator norm and smallest singular value of a rectangular
  matrix, with `opNormRect_eq_iSup_mulVec`, `opNormRect_eq_sqrt_lamMax` and `sMinRect_eq_sqrt_lamMin`.
- `dyadicSelMin` (`MeasSelect.lean`) is the one measurable selection of a global minimizer (nested dyadic bisection;
  `measurable_dyadicSelMin`, `dyadicSelMin_isMin`, `dyadicSelMin_eq_of_unique`). `leakMin` (App D) and `measBetaStar`
  (App I) are defined through it.

## Departures from the paper

- Lemma `appA:lem:posterior`(c) and (d) are stated for the posterior restricted to an arbitrary finite class of
  supports (the unrestricted posterior is the class of all supports).
- `appA:lem:nested`(ii)-(iii) are stated for an arbitrary point `x₀`; the paper's `x₀ = (b̂_{S'}, 0_D)` is the
  special case, with `J_S(x₀) = min J_{S'}` from part (i).
- `appA:lem:det` holds also for `S' = S`; the paper assumes `S' ⊊ S`.
- `appA:lem:posterior`(c): the posterior of the working model is defined by Bayes' formula from the joint density
  of `(Y, Z)` given `S`, with the latent design and the coefficients integrated out (`marginal`, `bayesPosterior`),
  for `0 < π_n < 1`, and proved equal to `posterior`.
- `appA:lem:posterior`(a) and (b) are stated as identities of normal densities (`gpdf`): (a) factorizes the joint
  density of `(X_{ij}, Z_{ij})` into the density of `Z_{ij}` times the `N(αZ_{ij}, ωσ²)` density, and (b) integrates a
  latent row against the regression density. These are the density forms of the conditional-law statements.
- `appA:lem:derivs`: `D³J_S(x)[h,h,h]` and `D⁴J_S(x)[h,h,h,h]` are the third and fourth derivatives of
  `u ↦ J_S(x + u h)` (`d3J`, `d4J`); the mixed form `D³J_S(b̂)[h,h,k]` is the derivative of `u ↦ hᵀ∇²J_S(b̂ + u k)h`.
  The absolute constant of (ii) is explicit, `c₁ = 200`.
- Banach's theorem on symmetric multilinear forms (the paper's conventions paragraph) is replaced by the
  polarization bound `‖T‖_op ≤ (k^k/k!) sup_{‖h‖=1} |T[h, …, h]|` (`polarization_bound`, `opBound_of_diag`). Where the
  paper passes from a diagonal bound to an operator norm, the Lean constant is larger by `k^k/k!` (`9/2` for `k = 3`,
  `32/3` for `k = 4`); for example `opBound_four_J` is `appA:lem:derivs`(ii) for `‖D⁴J_S‖_op` with `(32/3) c₁`.
- `appA:lem:split` holds for every support, including `S = ∅`.
- `appA:thm:nested` (`AppA/NestedThm.lean`, helpers `NestedAux1`-`NestedAux10`): the Gaussian vector `ξ` of
  `appA:eq:nest-dec` is not introduced; the integral over `d` is kept and the exponential-moment bound is applied to
  `b' ↦ n s(b')ᵀd` at fixed `d`. The boundary term of the mean identity `appA:eq:mean` is bounded by translating the
  ball (no divergence theorem), so `T_∂` carries `e^{-nλ₋r₁²/8}` in place of `e^{-nλ₋r₁²/2}`. The radii are
  `r₂ = ε r̄₂`, `r₁ = ε r̄₁` with explicit `r̄₁, r̄₂`; tails use volume and Gaussian bounds (no chi-square tail in
  `d`; `log 3 ≤ 2` in place of `log(1 + T₁) + T₃ ≤ 2`); the third-moment constant is `5^{3/4}` in place of `8√e`.
  `{(∇²J_S(b̂_{S'}, 0_D)⁻¹)_{DD}}⁻¹` is `omitCurv (Dpred S' S) _`. The constants are explicit: `c₂ = nestedC2` is a
  polynomial in `λ₋⁻¹, λ₊, M₃, M₄, B̄, C_y, ω, (σ²τ_β²)⁻¹`.
- `appA:thm:omit` (`AppA/OmitThm.lean`, helpers `OmitAux1`-`OmitAux9`) is named `omit_comparison` (`omit` is a Lean
  keyword) and carries `0 < n` (the condition `c₇(|U|+2) log(c₇ n) ≤ n` does not exclude `n = 0` since `log 0 = 0`);
  `S = U` is allowed. The profile point `b⋆(d)` minimizes `J_U(·, d)` over the ball `K`, not globally. The path identity
  `appA:eq:path` is proved as an inequality by a one-sided touching argument (`touch_le`), without the implicit
  function theorem; the denominator is bounded by Taylor's formula in `d`, pairing `u` with `-u` (`gauss_ball_lower`),
  without the Hessian of `log f_K`; the flux term is bounded by ball translation (exponent `nλ₋r₀²/32`); chi-square
  tails are replaced by `nλ₊r₀² ≥ 16|U|`. Constants are explicit and differ from the paper's: path distances use
  `λ₊/λ₋` for `C₁`, `‖𝐇_bb e‖ ≤ λ₊‖e‖` replaces the eigenvalue argument (factor `λ₊/λ₋` in `C₁₄`), and `r₀` uses
  `λ₋/(3(M₃+1))`.
- Appendix D, part 1 (`AppD/Score.lean`, `AppD/Phi.lean`, `AppD/PhiAux1.lean`): the gain exponent is real-valued
  (`gainExp`, an `sInf`) together with the predicate `phiFinite` (`ε₋ ≤ ½` and `λ^G ≥ λ₋`); `gainExpE : EReal` carries
  the paper's `φ = ∞` off `phiFinite`. `g⁻`, `g⁺` are the inf and sup of `vᵀGv/‖v‖²` over nonzero `v` vanishing on `S₀`
  with at most `s̄` nonzero coordinates (both `0` when `p = |S₀|` or `s̄ = 0`). `λ₁(K_j)` is proved equal to the rank-one
  formula. The constant of `appB:lem:orders`(b) is re-proved in explicit form (`orders_b_explicit`, `ordC`). In
  `appD:cor:phibound` the convexity of `ψ` and display `appD:eq:phib` are not used: the point
  `u' = min{(1-θ)/(2φ^G), ℓ_g/2}` is inserted into the infimum directly; constants are larger than the paper's
  (denominators bounded below by `λ₋`). "Monotone" in `appD:lem:orders`(b) is `MonotoneOn ∨ AntitoneOn`.
- `appD:thm:super` (`AppD/Super.lean`, `SuperAux1`-`SuperAux3`): the nested theorem is applied with `M₄ = (32/3) M4reg`
  (polarization in place of Banach's theorem); `c₁` has the extra entry `4/(λ₋r²)` (the Jensen radius condition
  `16|S₀| ≤ nλ₋r²`), and the loss constant `C₂` is slightly larger (`|U|/(2√n) ≤ ¼ + |U|²/(4n)`). The posterior is
  restricted to any finite class containing `S₀` and `U`. "For all large `n`" is only `|S₀| ≥ 1` (A1).
- `appD:lem:leak` (`AppD/Leak.lean`, `SuperAux4`-`SuperAux6`): conditioning on `(ε, E_{S₀})` is Tonelli's theorem after
  a measure-preserving split of the noise at column `j` (`leakColSplit`); `b̂_{S₀}` is replaced on `𝓔_L` by a measurable
  minimizer `leakMin` (the shared dyadic selection of `MeasSelect.lean`), so no Borel selection theorem is needed; the bounds
  are on outer measure. The chi-square tail of `‖E_{S₀}ᵀX_{0,j}‖` is proved through orthonormal noise forms
  (`leakMapOrth`). The bound on `L̄²` uses `np ≥ 2`.
- `appD:thm:addsum` (`AppD/Addsum.lean`, `AddsumAux1`-`AddsumAux15`): `Ω` uses the real-valued `gainExp` for `φ` (equal
  to the paper's `φ` where `phiFinite` holds, eventually under E2). The net event on `‖M_A‖_op` is replaced by a
  per-column event `addColEv` (complement ≤ `1/(2n)`), so the once-paid `Υ^gain` and per-variable `e^gain` of the
  paper merge into one per-variable cost of the order of the comparison cost, absorbed by `C₀`. Maclaurin's inequality
  is replaced by `∑_{|A|=k} ∏_{j∈A} y_j ≤ (∑_j y_j)^k` with `x_k = x + k log(e(p - |S₀|))`. No Schur complement is
  formed: item `appD:it:base-quad` is a direct quadratic-form bound (`addBlock`) with Taylor's formula and completed
  squares in the eigenbasis of `G_AA`. Conditioning on `(ε, E_{S₀})` is Tonelli's theorem after a measure-preserving
  split of the columns in `A`, with the measurable minimizer `leakMin`. In (c), "for all large `n`" reads: for all
  large `n`, if `Ω ≥ c₅ + 2` at that `n`, the bound holds. Some lint warnings (deprecated `dif_pos`/`if_pos`) remain.
- `appE:cor:count` (`AppE/CountAux1.lean`): a grouping is a labeling `g` of the subsets of `S₀`; the explicit grouping
  `countGrouping` uses arithmetic grids for `Δ_O/W` and `ν_O` with a single top bin for `Δ_O ≥ (1+Iδ)W`, so
  `|𝒫_k| ≤ countN` (a constant), stronger than the paper's `log log n + O_ε(1)` (also proved); the lower bound `C₁` on
  `ν_O` is not needed. Unused hypotheses are dropped (count: A2, D3, E1; group: the standing assumptions and `K ≠ ∅`;
  window: all but A1, A2; size(b): D1). `appE:cor:group` assumes `W > 0` eventually (`thr` is monotone in `ℓ` only for
  `w > 0`). `windowEps` is `½` where the paper's maximum is not positive, so `Slack` holds at every `n`; it equals the
  paper's expression eventually.
- `appE:lem:decomp` (`AppE/Decomp.lean`, `DecompAux1`-`DecompAux5`): "`N(0, C)` on `ℝ^k`" is `IsCentGauss μ C`, every
  linear functional `t ⬝ᵥ ·` has law `gaussianReal 0 (tᵀCt)` (Cramér–Wold; `IsCentGauss.ext` shows it determines the
  measure); `𝐚` is also given as `F_♯N(0, I)` with `FFᵀ = Σ⋆` (no matrix square root). Conditioning on `e⋆` is a
  measure-preserving Householder rotation of each noise row followed by Tonelli's theorem. (a) uses the stationarity
  `popGrad_betaStar` instead of a vanishing mean. All parts assume `n ≥ 1` (otherwise `{𝐞 = 0}` is not null). In (c)
  the tail pieces total `4e^{-x} ≤ 5e^{-x}` for every `x > 0`; the deterministic bound uses `H ⪰ 2λ₋I` and
  `‖𝐚‖ ≤ 3√n`, so `c₂ = decompC2` is larger than the paper's.
- `appE:prop:sum` (`AppE/Sum.lean`, `SumAux1`-`SumAux18`; the three asymptotic lemmas of `SumAux18` were completed by
  Gemini 4 Neon and verified here): the odds use the unrestricted posterior (posterior ratios do not depend on the
  normalizing class). The levels of `𝓔_G` and `𝓔_𝒫` are `x = log log n` in place of `min{log n, √W}` (the probability
  bound has the paper's form). The gap bound uses the Hessian-difference bound of `appB:thm:geometry`(b) in place of
  the third-derivative bound, and the shift bound the averaged Hessian. `m_{S₀}` is bounded below by the Gaussian-ball
  bound of `appA:thm:omit`, so no `M₄` term appears. The truncated first moment is computed from the Gaussian density,
  with constant `2` in place of `2 + at`. `ε^{om}` merges the paper's two envelope terms, `η_W` uses `2Υ` for `4Υ`, and
  the rank-free count is `2^{|S₀|}(p − |S₀| + 1)^{s̄}`. Constants are explicit (`osumA1`, `osumA2`, `osumKL`,
  `osumEpsPsi`, `osumF1`, `osumF2`, `osumK6`) and differ from the paper's.
- Appendix R (`AppR/*.lean`, namespace `BayesEIVR.Regression`): the inactive columns `X_{0,j} = τ_x σ E_{·,j}` use the
  library's noise matrix (independent of `ε`, as R1 requires). `0 < π_n < 1` is an explicit hypothesis. The truncated
  weak law (the paper cites Durrett) is proved directly by truncation at `ζ² ≤ 2 log P`, the exact truncated mean
  `2√(log P/π)` and Chebyshev's inequality. The constants `c₀`-`c₅` are explicit (`regC0`-`regC5`; `36` for `12` in
  `etaSq`), and part (b) is proved without subsequence extraction. `lemma_odds_a` holds also for `T = S`.
- Appendix F and the main results (`AppF/Main.lean`, `MainAux1`-`MainAux3`; written by Gemini 4 Neon, compile errors
  repaired by a second Neon run, verified here): convergence in probability is `∀ δ > 0, P₀{Π(S₀ | Y, Z, 𝒞) < 1 − δ} → 0`
  (outer measure). The summed odds use the unrestricted posterior (same ratios). `cor:regimes` derives E2 instead of
  assuming it; `regimesEps` is `½` where `log{e(p − |S₀|)} ≤ 0`, so `Slack` holds at every `n`; `σ_L²` may be a sequence.
  `cor:schedule` derives B1 from the schedule and does not need `ζ → ∞` for the selection conclusion (it is used in
  `schedule_readings`); `schedulePi` gives an explicit `π_n ∈ (0, 1)` with the stated log-odds. In
  `appF:lem:calibrated`(b) `C_R > 0` is quantified, and the selection clause derives E1 at `C_F = 0` from `L_j = 0`.
- Appendix I (`AppI/*.lean`, namespace `BayesEIVR.AppI`; by Gemini 4 Neon, verified): the Gaussian design is a
  `GaussProblem` with a random latent design under `designLaw`. Results using `appG:lem:norms`(b) carry `GordonBounds`
  (with `d ≥ 1` for the `s_min` half; at `d = 0`, `s_min = 0`), discharged by `gordonBounds_holds`
  (`GordonDischarge.lean`). The measurable maximum theorem (Aliprantis–Border 18.19) is replaced by an explicit Borel
  minimizer `measBetaStar` built by dyadic bisection (`dyadicSelMin`), shown equal to `betaStar` where the minimizer
  is unique. Clause (iv) uses union weights `2^{-k}` for `6/(π²(k+1)²)`, keeping `y_k ≤ 7nρ` and the constant `56`.
  `Ψᵐ ⪯ Hᵐ` is proved on quadratic forms. `0 < n` is explicit in wish and profile; `appI:lem:rates` omits C1 and
  `appI:lem:curv` omits G2.
- `cor:gaussian` (`AppI/Gaussian.lean`; by Gemini 4 Neon, verified): the standing setting and C1 are explicit
  hypotheses; `min_{j∈S₀} β₀ⱼ²` is `G.betaMin n ^ 2`; the B4 slack is `regimesEps`. The design events use the Borel
  minimizer `measBetaStar` and agree with `designEvent ∩ profileEvent` eventually. The transfer to the joint law uses
  `Measure.prod_apply` on the Borel event `{Π(S₀ | Y, Z, 𝒞) < 1 − δ}` (measurable through continuity of `m_T`) and a
  near-worst-design supremum argument in place of the paper's subsequence argument.
- `aS_nonneg` (DetCompare) and `aS_nonneg_of_posDef` (Upper) are duplicates.
- `appB:lem:nets`: "max over 𝒩" is `Finset.sup'` (with a nonemptiness hypothesis, supplied by `IsNet.nonempty`);
  `‖M‖_op` of a symmetric matrix is `opNormSym M`, the supremum of `|xᵀMx|` over unit `x`, proved equal to the
  bilinear supremum and to the largest absolute eigenvalue. `exists_net` holds for every `δ > 0` and dimension.
- Probabilities are stated as `noiseLaw n p A ≤ ENNReal.ofReal …` for an explicit (measurable) bad set `A`; "an event
  of probability at least `1 − c`" is the complement of such an `A`. Extended coordinates `(1, b)` of `appB:lem:quad`
  are indexed by `Option T` (`none` first). In `appB:thm:moments` the absolute constant is `C = 72`, only `0 < n` and
  `|S₀| < p` are used from A1, and the block bounds hold for every `T ⊆ U` with the explicit means of
  `appB:eq:means`.
- `appB:lem:transfer` holds for every `T ⊆ U`, including `T = ∅`. `appB:lem:orders`(b): "`≲`" is an explicit existential
  constant (`C = 48(1 + 2√ω/λ₋)(1 + √(τ_x²+κ)(B + τ_z⁻¹))`), and `κ ≥ 0` is not needed; (a)-(c) use only the eventual
  inequalities of A1. `ε_mom` is a maximum over `𝒰` (`Finset.sup'`, as `S₀ ∈ 𝒰`).
- `appC:lem:criterion`: vectors are embedded in `ℝ^p` and the full `G` is used; the `U`-indexed forms are proved equal.
  Part (c) holds for every `U` (the paper's `U ⊇ S₀` only serves the embedding of `β₀`). The gradient and Hessian of
  `E₀[J_U]` are explicit formulas proved to be the derivatives along lines.
- Constants that the paper introduces as "a constant depending only on …" and that later enter a definition (for
  example `c₁` of `appC:lem:matched`(c), which defines `λ_D` and the radius bound of D2) are explicit closed forms:
  `matchedC1 = ω^{3/2}(14 + 72(1 + ωB²)(1 + 2ατ_x²/ω))`, `mismatchC1 = 144 ω^{3/2}(κ + τ_x²)(B² + α²/ω)`. Their
  third-derivative and Hessian-Lipschitz bounds hold for every `b`, not only for `‖b − β‖ ≤ 1`; `appC:lem:mismatch`(d)
  needs `δ_D ≤ τ_x²` but not `δ_D ≥ 0`. `F^m` is defined over any finite index type.
- `appC:thm:identification`: `β⋆` (`betaStar`) is a chosen global minimizer of `E₀[J_{S₀}]` (one exists for `n ≥ 1`);
  uniqueness is part (a). Condition D2 is the conjunction of `appC:eq:D2a`, the consequence
  `λ_D ≥ ε₀ατ_x²/(2(1+ωB²))` of `appC:eq:D2b` (`lamD_ge_of_D2b`) and `appC:eq:D2c`, as the paper states it uses.
  `appC:lem:Dprime`: all constants are explicit, `c₂` and `C` are chosen before the problem sequence, and
  `h_D ≲ calibration error + 1/n` is `h_D ≤ C (calibration error + 1/n)`; it assumes `0 ≤ B`.
- `appC:lem:identities`(d) holds for every `A` with `S₀ ∪ A ∈ 𝒰` (including `A = ∅`); its Hessian blocks are stated
  entrywise and as the full matrix identity. `appC:lem:schur`: index subsets are decidable predicates (as in `Det.lean`);
  `{(H⁻¹)_{OO}}⁻¹` is `omitCurv O H`; (c) and (d) use only the lower Loewner bound and `λ ≤ λ̄`, and (d) allows `A = ∅`.
- `ν̄²` (`nuBarSq`) is defined as the generalized Rayleigh supremum `sup_{y≠0} yᵀΨ⋆y / yᵀHy`, which equals
  `λ₁(H^{-1/2}Ψ⋆H^{-1/2})`; `nuBarSq_eq_sup_sandwich` proves it is the paper's largest ratio
  `uᵀH⁻¹Ψ⋆H⁻¹u / uᵀH⁻¹u`. `prop:C2` and `C2At` take a general `w > 0` in place of `W`, and the sufficient conditions
  allow `ε ≥ 0`. In `appC:prop:calibrated`, "`liminf ‖β₀‖ > 0`" is "`c ≤ ‖β₀‖` for some `c > 0`, eventually", and the
  limit claims are stated along sequences (`‖β₀‖ → 0`; coordinates `j_n ∈ S₀` with `β₀,j_n → 0`).
- The base event `𝓔₀` is the explicit set `baseEvent` of noise values at which the bounds of `appB:thm:moments` hold;
  its complement has (outer) measure at most `72e^{-x}`, so no measurability is needed. "For all large `n`, on `𝓔₀`"
  is `∀ᶠ n in atTop, ∀ ω ∈ baseEvent …`; the fixed-`n` hypotheses are bundled in `GeoHyp`. In `appB:thm:geometry`, the
  Hessian-difference bound of (b) holds for all `b, b'`, the norm bound of (a) holds for every support, separation in
  (c) is stated for `‖b − β_{0,T}‖ ≥ r`, `ε₀ < 1` is not used, and "`max_{j∉S₀}|L_j|`" is any bound `L` on the `|L_j|`.
- `appB:lem:fit`, `appB:lem:dir`, `appB:prop:K`, `appB:lem:M4`: the constants are explicit (`fitC1`, `dirC1`, `dirC2`,
  `propKC1`, `M4reg`; `dirC1` also depends on `ε₀` through `λ₋`). The averaged Hessian `𝐇` of `appB:eq:fitid` is
  `Hbar`, an entrywise integral of `hess`. `dir_tail` holds for every `U ⊇ S₀` satisfying the upper half of D1; the
  M4 bound uses `‖b‖ ≤ B + r` (sharper than the paper's `B + 3r/2`).
- `appB:lem:gain-orders`: the score split is applied along the fixed direction `h = (−B_Aᵀy, y)`, with a mean-value
  remainder of the same order in place of the term `(B_A − 𝐇_{A0}𝐇_{00}⁻¹)ζ₀`; the gain bounds hold on the gain event
  itself (stronger than on its intersection with `𝓔₀`). The event is `gainEvent` (base event at `x = log log(e^e n)` minus
  the net bad set) and the constants are explicit (`gainC1`, probability constants 105 and 177).
- `appE:lem:T`(b) "continuously differentiable on `[0, ∞)`" is encoded as a derivative within `[0, ∞)` at every
  point together with `ContDiffOn ℝ 1`.
- The chi-square tail bounds of Laurent and Massart, the Gaussian tail and Mills bounds and the net bounds, which the
  paper cites, are proved here (`AppB/Tails.lean`, `AppB/Nets.lean`). Any other cited result not in Mathlib will be
  a separate lemma, marked as external in its docstring and listed below while unproved.

## Progress by paper label

Status: **proved** (no `sorry` in the declaration or its dependencies), **partial**, **todo**.

| Label | Title | Lean | Status |
|---|---|---|---|
| eq:identities | identities for α, ω | `Scales.identities` | proved |
| appA:lem:posterior | Exact working posterior | (a): `latent_factor`; (b): `latent_row`, `row_integral`, `latent_integral`; (c): `marginal`, `marginal_eq`, `priorS`, `bayesPosterior`, `bayesPosterior_eq`; (d): `m_pos_and_le`, `posterior_odds` | proved |
| appA:lem:fiber | Nested slices and the fiber identity | `J_pad`, `minJ_le`, `fiber`, `fiber_ratio` | proved |
| appA:lem:expansion | Stationarity and exact expansion | `exists_minimizer`, `hasDerivAt_J_line`, `stationary_of_isMinimizer`, `expansion`, `expansion_min`, `posSemidef_of_isMinimizer`, `g_dot_eq_of_isMinimizer`, `minimizer_values_eq`, `minimizer_unique` | proved |
| appA:lem:hess | Hessian | `hasDerivAt_grad_line`, `hess_at_min`, `hess_at_min_ge`, `hess_posDef_and_lamMin`, `det_hess_at_min`, `Ntilde_eq`, `aS_le` | proved |
| appA:lem:derivs | Third and fourth derivatives | `d3J`, `d4J`, `hasDerivAt_hess_line`, `hasDerivAt_d3_line`, `Q3`, `d3J_at_min`, `hasDerivAt_hess_dir_at_min`, `abs_d4J_le` (c₁ = 200); tensor form: `contDiff_J`, `iteratedFDeriv_one_J`, `iteratedFDeriv_two_J`, `iteratedFDeriv_three_J`, `iteratedFDeriv_four_J`, `opBound_four_J` | proved |
| appA:lem:split | Rank-free split bound | `split_bound` | proved |
| appA:lem:layered-rate | Layered-shell upper bound | `Rinf`, `Tlay`, `layered_rate`, `Tlay_le` | proved |
| appA:lem:jensen | Quartic Jensen lower bound | `jensen_lower` (any bound M₄), `d4Set`, `bddAbove_d4Set`, `M4`, `jensen_rate` | proved |
| appA:lem:compare | Comparison identity | `compare` | proved |
| appA:lem:nested | Nested minima | `J_pad_min`, `grad_pad_mem`, `grad_pad_not_mem`, `hess_pad_block`, `nested_dist`, `nested_upper`, `nested_lower`, `quad_inv_block` | proved |
| appA:lem:shared | Variance identity and cross block | `varid`, `v_sub_pad`, `hess_pad_cross` | proved |
| appA:lem:det | Nested determinant comparison | `detcomp` | proved |
| appA:def:N, appA:thm:nested | Relative nested bound | `NestedHyp` (N1)-(N4), `Ltilde` (`appA:eq:leak`), `nested` (existential `c₁, c₂, c₃` quantified before `ε`, `n`, supports and data; `c₂ = nestedC2`), `nested_core` (explicit `nestedC1`, `nestedC2`, `nestedC3`) | proved |
| appA:def:O, appA:thm:omit | Omission comparison | `OmitHyp` (O1)-(O3), `omit_comparison` (existential `c₁,…,c₇` quantified before `n`, data, `S`, `U`), `omit_core` (explicit `omitC1`,…,`omitC7`), `blkOS` (`H_{OS}`), `Ltilde` (`appA:eq:leakom`) | proved |
| appB:lem:tails | Gaussian and chi-square tails | `gaussianReal_abs_tail`, `gaussianReal_Ioi_le_min`, `gaussianReal_Ioi_le_mills`, `chiSq_upper_tail`, `chiSq_lower_tail`, `chiSq_two_sided` | proved |
| appB:lem:nets | Euclidean nets | `IsNet`, `exists_net`, `sqrt_sqNorm_le_two_mul_sup'`, `opNormSym`, `opNormSym_eq_iSup_bilin`, `opNormSym_le_two_mul_sup'` | proved |
| appB:lem:quad | Quadratic forms of the statistics | `quad_concentration` (with `Mhat`, `EMhat_eq`, `V_eq`, `map_lin_noise`, `map_orth_noise`) | proved |
| appB:thm:moments | Simultaneous concentration of the sufficient statistics | `moments` (C = 72; with `K`, `tol`, `blocks_le_opNormSym_K`, `opNormSym_K_le`, `union_sum_le`) | proved |
| appB:lem:transfer | Transfer to the criterion | `Jdev`, `transfer_of_opNorm` (deterministic), `transfer` (constants 1/2, 2, 10, 72 as in the paper), `r_sub_E0_r`, `Jdev_eq`, `opBound_two_of_diag` | proved |
| appB:lem:orders | Orders of the rates and tolerances | `lamMinus`, `epsMom`, `epsB`, `orders_a`, `orders_b`, `orders_c_W`, `orders_c_lim` | proved |
| appB:lem:population | Population geometry | `M3`, `population` | proved |
| appB:thm:geometry | Empirical geometry | `baseEvent`, `baseEvent_compl_le`, `baseEvent_log_compl_le`, `baseEvent_transfer`, `bhat`, `bhat_isMinimizer`, `Hblk`, `GeoHyp`, `geometry_a`–`geometry_e`, `Problem.eventually_geoHyp`, `Problem.geometry`, `Problem.geometry_E1` | proved |
| appB:lem:fit | Fit of the true support | `fitC1`, `fit_fixed`, `Problem.fit` | proved |
| appB:lem:dir | Fit identity and directional tails | `Hbar`, `Hbar_bilin`, `Hbar_mulVec`, `dirC1`, `dir_a_fixed`, `Problem.dir_a`, `dirC2`, `dir_tail` | proved |
| appB:prop:K | Curvature margin | `propKC1`, `propK_fixed`, `Problem.propK` | proved |
| appB:lem:M4 | Fourth derivatives | `M4reg`, `M4_fixed`, `Problem.fourth_deriv` | proved |
| appB:def:event | Regularity event | `RegEvent` | proved (definition) |
| appB:prop:event | The regularity event | `Problem.event`, `Tlay_le_one` | proved |
| appB:lem:gain-orders | Order of the realized gain | `gain`, `gainLevel`, `gainEvent`, `gainBad`, `gainC1`, `gain_fixed`, `Problem.gain_orders` (`P(gainEventᶜ) ≤ 105/log n`) | proved |
| appB:def:control | Control event | `controlEvent` | proved (definition) |
| appB:lem:control | The control event | `Problem.control_a` (`≤ 177/log n`), `Problem.control_b`, `control_geometry`, `control_fit`, `control_fourth_deriv` | proved |
| appC:lem:criterion | Population criterion | `E0_r`, `E0_r_eq`, `one_le_E0_r`, `E0_r_U_form`, `E0_J`, `E0_J_pad`, `E0_J_union`, `E0_J_supp_union`, `E0_sqNorm_Y`, `E0_g`, `E0_H`, `E0_r_U`, `popGrad`, `popHess`, `hasDerivAt_E0_J_line`, `hasDerivAt_popGrad_line_zero` | proved |
| appC:lem:matched | Matched criterion | `Fm`, `DeltaM`, `Fm_sub_ge`, `Fm_unique_min`, `Fm_sub_ge_DeltaM`, `iteratedFDeriv_two_Fm_self`, `iteratedFDeriv_two_Fm_self_bounds`, `matchedC1`, `opBound_three_Fm`, `hess_Fm_lipschitz` | proved |
| appC:lem:mismatch | Mismatch remainder | `eD`, `eD_eq_blk`, `AU_quad_bounds`, `QU_ge`, `QU_div_ge`, `QU_le`, `QU_self`, `QU_le_of_dist`, `hess_QU_bounds`, `mismatchC1`, `opBound_three_QU` | proved |
| appC:thm:identification | Identification | `popJ`, `popJ_split`, `contDiff_popJ`, `exists_popJ_min`, `betaStar`, `calErr`, `lamD`, `hD`, `lamPlus`, `idC2`, `RadiusCond`, `D2a`, `D2b`, `D2c`, `D2`, `D3`, `Problem.Calibration`, `lamD_ge_of_D2b`, `identification` | proved |
| appC:lem:Dprime | A sufficient condition for calibration | `rCal`, `r3Cal`, `calThr`, `calC2`, `calC3`, `dprime_fixed`, `calibration_of_small` | proved |
| appC:lem:identities | Identities at the pseudo-true coefficient | `qStar`, `dStar`, `scoreBias`, `scoreVec`, `Problem.E1`, `popGrad_betaStar`, `identities_a`, `identities_b`, `identities_c`, `identities_d`, `hess_pad_identity`, `grad_pad`, `iteratedFDeriv_two_popJ` | proved |
| appC:lem:varcurv | Variance-adjusted curvature | `varcurv`, `varcurv_star` | proved |
| appC:lem:schur | Schur complements | `omitCurv`, `omitCurv_le_quad`, `exists_quad_eq_omitCurv`, `omitCurv_eq_schur`, `omitCurv_eq_blk_of_all`, `omitCurv_bounds`, `omitCurv_perturb`, `omitCurv_sub` | proved |
| appC:cor:omission | Bounds on the omission curvature | `omissionCurv`, `omissionCurv₀`, `betaStarO`, `DeltaO`, `xiA`, `cross_block_le`, `omission` | proved |
| appC:lem:sandwich | Bounds on the variance ratios | `PsiStar`, `sandwich`, `nuBarSq`, `nuBar`, `nuSq`, `nu`, `nuBarSq_eq_sup_sandwich`, `sandwich_le_nuBarSq`, `nuSq_single`, `sandwichC1`, `sandwich_lemma` | proved |
| appC:prop:calibrated | Variance ratios in a calibrated active block | `calVal`, `calibrated_fixed`, `Problem.calibrated` (constant `calibC`), `calVal_eq`, `calVal_le_one`, `calVal_eq_one_iff`, `Problem.calVal_bdd_away`, `Problem.calVal_tendsto_one`, `Problem.nuSq_sub_calVal_tendsto` | proved |
| appD:lem:score | Score bias of added sets | `score_a` (fixed `n` and eventual), `score_b`, `score_c`, `scoreK` (`K_j`), `lamMax_scoreK` | proved |
| appD:def:phi | Gain exponent | `epsMinus`, `epsTheta`, `lamG`, `gainRatio`, `phiG`, `psiG`, `ellG`, `Xi`, `gainSet`, `gainExp` (real, with `phiFinite`), `gainExpE` (`EReal`, `⊤` off `phiFinite`), `gMinus`, `gPlus`, `epsRes` | proved |
| appD:lem:orders | Orders of the tolerances | `phi_orders_a`-`phi_orders_f` (explicit `epsMinusC`, `epsThetaC`, `ordC`) | proved |
| appD:cor:phibound | Explicit bound on the gain exponent | `phibound` (explicit `phiC1`, `phiC2`), `exists_phibound` (constants before the problem), `phibound_ereal` | proved |
| appD:thm:super | Supermodel odds without the comparison loss | `Problem.super` (constants pinned to explicit `superC1`-`superC4`; `c₂ = nestedC2`, `c₃ = nestedC3`), `super_fixed` (fixed `n`, on `RegEvent`), `LtildeJ`, `sqNorm_Ltilde_eq` | proved |
| appD:lem:leak | Size of the realized score bias | `Lbar`, `leakEL`, `leakEbias`, `Problem.leak` (bound `3/(2n)` ≤ `2/n`; explicit `leakC`), `leak_prob`, `Lbar_sq_le` | proved |
| appD:thm:addsum, Ω, B3 | The addition sum; addition margin and condition B3 | `Problem.addsum` (`C₀ = addC0`, `c₅ = addC5`, `C = 76 + e^{c₅/2}`, all before the problem), `addR` (`R_A`), `addSum_fixed`, `Problem.Omega`, `Problem.B3` (`AppD/Addsum.lean`) | proved |
| appE:lem:T | Threshold function | `thr_isGreatest`, `thr_bounds`, `F_minimizer`, `F_hasDerivWithinAt`, `F_hasDerivAt`, `continuous_F_deriv`, `F_contDiffOn`, `F_deriv_ge`, `F_strictMonoOn`, `F_antitoneOn`, `F_ge_iff`, `F_increment`, `lt_sqrt_two_mul_thr`, `thr_monotoneOn_w/ℓ/ν`, `thr_smul`, `sqrt_thr_add_le`, `sqrt_thr_nu_le` | proved |
| appE:cor:count | Counting form of the omission rate | `Problem.count`, `count_fixed`, explicit `countGrouping` (|𝒫_k| ≤ `countN`), `GroupedAt` (`appE:eq:grouped`), `omitGroup`, `numGroups`, `maxLogGroups` | proved |
| appE:cor:group | A group of weak coordinates | `Problem.group`, `groupHyp_single_iff` | proved |
| appE:prop:window | The slack condition | `window_a`, `window_b`, `windowEps` | proved |
| appE:lem:size | Size bounds under the coherence condition | `size_a`, `size_b` | proved |
| appE:lem:decomp | Gaussian part of the true-model fit | `eStar`, `zE`, `chiE`, `SigmaStar`, `ebold`, `rStar`, `abold`, `ellE`, `deltaE`, `xiG`, `uvec`, `uG`, `eventG`; `decomp_a`, `decomp_b` (laws via `IsCentGauss`, independence `IndepFun`), `law_lin_uG`, `eventG_compl_le`, `Problem.decomp_c` (explicit `decompC2`), `decomp_c_core` | proved |
| appE:prop:sum | The omission part of the capped sum | `Problem.omission_sum` (`C = 183`; `a_n = e^{-√W/2}`, `b_n = a_n + osumRF`, chosen before the grouping, `ε`, `ε_add`), per-support bounds `OsumCtx.local_odds` (`appE:eq:local-odds`), `OsumCtx.rankfree`, `OsumCtx.evidence` (`appE:eq:evidence`), `OsumCtx.display`, `osum_EP_prob`, `osum_Rom_moment` (`appE:eq:om-fm`), asymptotics `osum_RF_tendsto`, `osum_ctc_facts`, `osum_margin_eventually` (`AppE/Sum.lean`, `SumAux1`-`SumAux18`) | proved |
| appF:cor:grouped | Selection under a grouped omission rate | `Problem.capped_grouped` (`AppF/Main.lean`) | proved |
| appF:lem:calibrated | A calibrated design | `Problem.calibrated_design` (explicit `calDesignC1`, `calDesignC2`) | proved |
| appG:lem:norms(a) | Gaussian vector norm | `GaussConc.gauss_vec_norm_tail` (`AppG/Concentration.lean`) | proved |
| appG:lem:norms(b) | Gaussian matrix norms | `AppI.gaussMat_norms_b`, `gaussMat_opNorm_tail`, `gaussMat_sMin_tail` (under `GordonBounds`, discharged by `AppI.gordonBounds_holds` from Gordon's theorem) | proved |
| appI:lem:rates | Rate conditions | `AppI.gaussian_rates_a`, `gaussian_rates_b`, `gaussian_rates`; `GaussProblem`, `G1`-`G3` (`AppI/Rates.lean`) | proved |
| appI:lem:wish | Sparse Wishart deviations | `AppI.sparse_wishart` (`AppI/Wish.lean`) | proved |
| appI:lem:design | The design lemma | `AppI.design_lemma`, `design_det`, `design_prob`, `designEvent`, measurable `measBetaStar` (`AppI/Design.lean`, `DesignAux.lean`, `Select.lean`) | proved |
| appI:lem:curv | Curvature and variance ratios | `AppI.gaussian_curv` (`AppI/Curv.lean`) | proved |
| appI:lem:profile | The profile of the score biases | `AppI.scoreBias_profile`, `scoreBias_cond_law`, `profileEvent` (`AppI/Profile.lean`) | proved |
| appI:lem:E3 | Coherence | `AppI.gaussian_E3` (`AppI/Coherence.lean`) | proved |
| appR:lem:odds | Exact odds and exponentiated squares | `Regression.lemma_odds_a` (`regPosterior_eq`, `appR:eq:post`), `lemma_odds_b` (tails and the weak law for `Σ e^{ζ²/2}`) (`AppR/Bench.lean`, `BenchAux1`-`BenchAux2`) | proved |
| appR:prop:bench | The regression benchmark | `Regression.prop_bench_a`, `prop_bench_b`, uniform forms `prop_bench_a_uniform`, `prop_bench_b_uniform`, `prop_bench_b_converse`, `prop_bench_b_boundary_uniform`; conditions `R1`-`R4`; explicit `regC0`-`regC5` (`AppR/*.lean`, by Gemini 4 Neon, verified) | proved |
| prop:C2 | A primitive form of the omission rate | `Truth.betaMin`, `propC2C`, `prop_C2`; condition C2 and its uniform form: `C2At`, `C2unifAt`, `Problem.C2`, `Problem.C2unif`, `C2At_of_unif`, `Problem.C2_of_unif` | proved |
| thm:capped | Strong selection consistency | `Problem.capped` (B3 with `C₀ = addC0`; failure probability constant `cappedC = 259 + e^{addC5/2}`, fixed before the problem; convergence in probability as `∀ δ > 0, P₀{Π(S₀ | Y, Z, 𝒞) < 1 − δ} → 0`) | proved |
| cor:regimes | Explicit addition rates | `Problem.regimes` (E2 derived; `regimesEps`) | proved |
| cor:schedule | A prior schedule matching regression | `Problem.schedule` (B1 derived from the schedule; `scheduleGamma`, `schedulePi`), `schedule_readings` | proved |
| cor:gaussian | The Gaussian design | `AppI.gaussian_design` (design events `gaussianEvent`, Borel measurable, probability → 1; every design sequence in them satisfies the hypotheses of `Problem.capped` other than B3 with `ε/2` in C2 and of `Problem.regimes`(a), with `gaussCR`; selection under the joint law `designLaw ⊗ noiseLaw`) (`AppI/Gaussian.lean`, `GaussianAux1.lean`) | proved |

Supporting files: `Derivatives.lean` (derivative tensors, `OpBound`, line derivatives, polarization), `Linalg.lean` (Rayleigh quotients, Cauchy–Schwarz, inverse bounds), `Det.lean` (determinant and
eigenvalue bounds, Schur complements), `OneDim.lean` (Taylor's formula on `[0,1]` with second-derivative bounds),
`Gaussian.lean` (chi-square tail and the tail of a positive definite quadratic form, ball volumes, Gaussian integrals of quadratic forms with a linear term, the fourth
moment, the Chernoff bound for `χ²`).

## Outside results proved here

These are results the paper cites rather than proves; each is proved in full in Lean.

| Result | Used in | Lean | Status |
|---|---|---|---|
| Prékopa–Leindler inequality (Prékopa 1971, Leindler 1972), with one-dimensional Brunn–Minkowski | `appA:thm:nested` via Brascamp–Lieb (Bobkov–Ledoux, Prop. 2.1); Gaussian concentration for `appG:lem:norms` | `prekopa_leindler`, `prekopa_leindler_real`, `prekopa_leindler_of_aemeasurable`, `volume_add_volume_le_of_isCompact` (`LogConcave/PrekopaLeindler.lean`) | proved |
| Brascamp–Lieb variance inequality for `e^{-V}1_K`, `K` compact convex, `∇²V ⪰ A` on `K` (Brascamp–Lieb 1976; Bobkov–Ledoux 2000, Prop. 2.1), derived from Prékopa–Leindler; moment bounds (b), (c) of the log-concave fact | `appA:thm:nested` | `brascamp_lieb` (`F` of class `C²`), `brascamp_lieb_cov`, `brascamp_lieb_sqNorm`, `brascamp_lieb_moment_three` (`E‖x‖³ ≤ 5^{3/4}(tr A⁻¹)^{3/2}`, sharper than the paper's `8√e`) (`LogConcave/BrascampLieb.lean`) | proved |
| Exponential-moment bound for strongly log-concave measures on compact convex sets, part (a) of the log-concave fact (Bobkov–Ledoux 2000, Prop. 3.1, with Herbst's argument): `E e^{F-EF} ≤ e^{L/2}` when `(F(x)-F(y))² ≤ L‖x-y‖²_A` | `appA:thm:nested` | `lc_mgf`, from Prékopa–Leindler with weights `(1-τ, τ)` and `τ → 1`, without the logarithmic Sobolev inequality (`AppA/NestedAux1.lean`) | proved |
| Laurent–Massart chi-square bounds, Gaussian and Mills tails | `appB:lem:tails` | `AppB/Tails.lean` | proved |
| Gaussian concentration for Lipschitz functions (Tsirelson–Ibragimov–Sudakov; Borell; Vershynin 2012, Prop. 5.34): `E e^{λ(F−EF)} ≤ e^{λ²L²/2}` and the two tails `e^{−t²/(2L²)}` | `appG:lem:norms`(b) | `GaussConc.gauss_lipschitz_mgf`, `gauss_lipschitz_upper_tail`, `gauss_lipschitz_lower_tail`, `gauss_lipschitz_abs_tail` (`AppG/Concentration.lean`, by Gemini 4 Neon, verified): `lc_mgf` applied to `λF` on balls with `V = ‖x‖²/2`, then dominated convergence; no logarithmic Sobolev inequality | proved |
| Gordon's bounds on the expected extreme singular values of a Gaussian matrix (Gordon 1985; Vershynin 2012, Thm. 5.32): `E s_max(A) ≤ √P + √d`, `E s_min(A) ≥ √P − √d` | `appG:lem:norms`(b) | `Gordon.gordon_expected_singMax`, `gordon_expected_singMin` (and `_prod` forms), with Stein's lemma (`stein_stdGauss`, `stein_linear`), Gaussian interpolation (`gaussian_interp_hasDerivAt`), Sudakov–Fernique (`sudakov_fernique`), Gordon's min-max comparison (`gordon_minmax`), and `E‖N_P‖ − E‖N_d‖ ≥ √P − √d` via `a_k a_{k+1} = k` (`gaussNormMean_sub_ge`) (`AppG/Gordon*.lean`, by Gemini 4 Neon, verified) | proved |
| Truncated weak law of large numbers (Durrett, Thm. 2.2.7), in the form `Σ_j e^{ζ_j²/2} / {2P(log P/π)^{1/2}} → 1` in probability | `appR:lem:odds`(b) | `Regression.lemma_odds_b`, `expHalfSqSum_ratio_tail` (truncation and Chebyshev) | proved |
| Measurable maximum theorem (Aliprantis–Border, Thm. 18.19), for the minimizer `β⋆` as a function of the design | `appI:lem:design`, `cor:gaussian` | replaced by the explicit Borel minimizer `AppI.measBetaStar` (`dyadicSelMin`, `Select.lean`) | proved |
| Volumetric nets on spheres | `appB:lem:nets` | `AppB/Nets.lean` | proved |
| Banach's theorem on symmetric multilinear forms | conventions of App A, App D | replaced by `polarization_bound` (constant `k^k/k!`) and, for `k = 2`, the exact parallelogram bound | see departures |

## `sorry` inventory

None at present.
