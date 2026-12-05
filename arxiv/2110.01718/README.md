# Randomized Projection Learning Method for Dynamic Mode Decomposition

Lean 4 formalization of the mathematical theory in Sudam Surasinghe and Erik M. Bollt,
*Randomized Projection Learning Method for Dynamic Mode Decomposition* (`arXiv:2110.01718v1`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes document mathematical statement discrepancies observed in the compiled LaTeX
source of `arXiv:2110.01718v1` (`main.tex`, Sudam Surasinghe and
Erik M. Bollt, *Randomized Projection Learning Method for Dynamic Mode Decomposition*, DOI
`10.3390/math9212803`). Each entry records the compiled source location, a compiling counterexample
on genuine carriers inside `Papers.arxiv_2110_01718`, and the repaired formal statement proved
under standard Lean axioms.

---

### 1. Time-index shift in the Koopman mode expansion (`main.tex:209–212`, Section 2.1)

- **Compiled statement**: Under $x_{n+1} = S(x_n)$ (Eq. (1), `main.tex:176–178`), Eq. (6)
  (`main.tex:210–212`) writes
  $\mathbf{g}(x_{n+1}) = \sum_{i=1}^{\infty} \lambda_i^n \psi_i(\mathbf{x}_0)\boldsymbol{\phi}_i$.
- **Note**: With $x_0$ as the initial state and $x_{n+1} = S^{n+1}(x_0)$, each Koopman
  eigenfunction satisfies $\psi_i(x_{n+1}) = \lambda_i^{n+1}\psi_i(x_0)$, so the exponent on
  $\lambda_i$ for $x_{n+1}$ is $n + 1$ (while $\lambda_i^n$ corresponds to $\mathbf{g}(x_n)$).
- **Counterexample**: `Papers.arxiv_2110_01718.erratum_koopman_expansion_index_shift`
  (`Papers/arxiv_2110_01718/Koopman.lean`) takes $S(x) = 2x$, $\psi = \mathrm{id}$, $\lambda = 2$,
  $\phi = 1$, $g(x) = x$, $x_0 = 1$, giving $g(S^{[0+1]}(x_0)) = 2 \neq 1 = \lambda^0 \psi(x_0)\phi$.
- **Amended formalization**: `koopman_mode_expansion_fin`, `hasSum_koopman_mode_expansion`, and
  `tsum_koopman_mode_expansion` state the expansion at $S^{[n]}(x_0)$ with exponent $\lambda_i^n$
  (hence $\lambda_i^{n+1}$ at $x_{n+1} = S^{[n+1]}(x_0)$).

---

### 2. Column independence of `X` vs. `Φ` in the Vandermonde spectral factorization (`main.tex:233–238`, Section 2.2)

- **Compiled statement**: From $X_{N\times M} = \Phi_{N\times r} T_{r\times M}$ and
  $Y_{N\times M} = \Phi_{N\times r} \Lambda_{r\times r} T_{r\times M}$ (Eq. (9),
  `main.tex:233–236`), `main.tex:237–238` asserts
  $\mathbb{K} = Y X^{\dagger} = \Phi \Lambda T T^{\dagger} \Phi^{\dagger}$ assuming distinct
  eigenvalues $\lambda_i$, linearly independent columns of $X$, and $r \le M$ (with $r \ll M$ in
  `main.tex:238`).
- **Note**: Whenever $r < M$ (`main.tex:238`), $\mathrm{rank}(X) = \mathrm{rank}(\Phi T) \le r < M$,
  so the $M$ columns of $X$ cannot be linearly independent; linear independence must instead be
  assumed on the $r$ mode columns of $\Phi$ ($\mathrm{rank}(\Phi) = r$). Moreover, distinct
  Vandermonde nodes $\lambda_i$ and $r \le M$ alone (giving $\mathrm{rank}(T) = r$) do not suffice
  for $( \Phi T )^{\dagger} = T^{\dagger}\Phi^{\dagger}$ or
  $\mathbb{K} = \Phi \Lambda T T^{\dagger} \Phi^{\dagger}$ when $\Phi$ is rank-deficient.
- **Counterexamples** (`Papers/arxiv_2110_01718/ExactDMD.lean`):
  - `not_mulVec_injective_of_lt`: proves for any $r < M$ that $\mathrm{rank}(\Phi T) \le r$ and
    $\neg \mathrm{Injective}(\Phi T).\mathrm{mulVec}$.
  - `erratum_spectral_factorization_col_indep_and_rank`: combines the $r < M$ column-dependence
    result on `vandermondeRect r M lam` with an explicit Vandermonde counterexample
    ($\lambda = [1, 2]$ injective, $T = \mathrm{vandermondeRect}\;2\;2\;\lambda$ of full rank $2$,
    $\Phi = \begin{bmatrix}1 & 1 \\ 0 & 0\end{bmatrix}$, $X = \Phi T$, $Y = \Phi \Lambda T$) where
    both $(\Phi T)^{\dagger} \neq T^{\dagger}\Phi^{\dagger}$ and
    $\mathbb{K} \neq \Phi \Lambda T T^{\dagger} \Phi^{\dagger}$.
- **Amended formalization**: `rank_vandermondeRect_of_injective` proves $\mathrm{rank}(T) = r$
  from $r \le M$ and injective $\lambda$, and `pinv_mul_of_full_rank`,
  `exactDMD_eq_mul_diagonal_mul_pinv_of_spectral_factorization`, and
  `exactDMD_of_spectral_factorization` prove $(\Phi T)^{\dagger} = T^{\dagger}\Phi^{\dagger}$ and
  $\mathbb{K} = \Phi \Lambda T T^{\dagger}\Phi^{\dagger} = \Phi \Lambda \Phi^{\dagger}$ under
  $\mathrm{rank}(\Phi) = r$ and $\mathrm{rank}(T) = r$.

---

### 3. Unconditional projected DMD conjugation `(P X)† = X† P†` and `K̂ = P K P†` (`main.tex:271–275`, Section 3.1)

- **Compiled statement**: Eq. (11) (`main.tex:272–274`) asserts
  $\hat{\mathbb{K}} = P Y (P X)^{\dagger} = P Y X^{\dagger} P^{\dagger} = P \mathbb{K} P^{\dagger}$
  for any rank-$L$ projection matrix $P \in \mathbb{R}^{L \times N}$.
- **Note**: Even when $P$ has full row rank $L$, $X$ has full column rank, and
  $\mathrm{range}(Y) \subseteq \mathrm{range}(X)$, both $(P X)^{\dagger} = X^{\dagger} P^{\dagger}$
  and $\hat{\mathbb{K}} = P \mathbb{K} P^{\dagger}$ can fail when $P$ is not a coisometry whose
  row space contains $\mathrm{range}(X)$ (though both identities still hold, for example, for
  nonzero scalar multiples of such coisometries or when $P$ and $X$ are both invertible).
- **Counterexample**: `Papers.arxiv_2110_01718.erratum_projectedDMD_ne_conj_pinv`
  (`Papers/arxiv_2110_01718/ProjectedDMD.lean`) takes $P = [1\;\; 1]$, $X = Y = [1\;\; 0]^T$ and
  proves $(PX)^{\dagger} \neq X^{\dagger}P^{\dagger}$ and
  $\hat{\mathbb{K}} \neq P \mathbb{K} P^{\dagger}$.
- **Amended formalization**: `pinv_mul_of_coisometry_of_range_le` proves both identities when
  $P P^* = I$ and $\mathrm{range}(X) \subseteq \mathrm{range}(P^*)$, and
  `projectedDMD_eq_conj_pinv_of_unitary` specializes this to unitary $P$.

---

### 4. Unconditional pseudoinverse eigenvector lifting in Proposition 1 (`main.tex:277–282`, Section 3.1)

- **Compiled statement**: Proposition 1 (`main.tex:277–279`) claims that for
  an eigenpair $(\lambda_L, \phi_L)$ of $\hat{\mathbb{K}}$, $\phi = P^{\dagger}\phi_L$ is an
  eigenvector of $\mathbb{K}$ with eigenvalue $\lambda_L$. Its proof (`main.tex:281`) argues that
  $P(\mathbb{K}\phi - \lambda_L\phi) = 0$ implies $\mathbb{K}\phi - \lambda_L\phi = 0$.
- **Note**: For $L < N$, $P$ has a nontrivial kernel, so $P(\mathbb{K}\phi - \lambda_L\phi) = 0$
  only shows $\mathbb{K}\phi - \lambda_L\phi \in \ker(P)$ and does not imply $\mathbb{K}\phi = \lambda_L\phi$,
  even when $P P^{\dagger} = I$ and $\hat{\mathbb{K}} = P \mathbb{K} P^{\dagger}$.
- **Counterexample**: `Papers.arxiv_2110_01718.erratum_prop1_pinv_lift_not_eigenvector`
  (`Papers/arxiv_2110_01718/ProjectedDMD.lean`) takes $P = [1\;\; 0]$, $X = I_2$,
  $Y = \begin{bmatrix}2 & 0 \\ 1 & 0\end{bmatrix}$, $\lambda = 2$, $\phi_L = [1]$ and shows
  $P P^{\dagger} = 1$, $\hat{\mathbb{K}} = P \mathbb{K} P^{\dagger}$,
  $\hat{\mathbb{K}}\phi_L = 2\phi_L$, yet $\mathbb{K}(P^{\dagger}\phi_L) \neq 2 P^{\dagger}\phi_L$.
- **Amended formalization**: `prop1_repaired_pinv_lift_eigenpair` proves the lifting under the
  invariance condition $\mathrm{range}(\mathbb{K} P^{\dagger}) \subseteq \mathrm{range}(P^{\dagger})$.

---

### 5. Missing range/kernel conditions in rDMD eigenvector lifting (`main.tex:283–292, 322`, Sections 3.1–3.2)

- **Compiled statement**: The derivation at `main.tex:283–291` and prose at `main.tex:322` assert
  that $\hat{\phi} = Y (P X)^{\dagger}\phi_L$ is an eigenvector of $\mathbb{K}$ for every nonzero
  eigenpair $(\lambda, \phi_L)$ of $\hat{\mathbb{K}}$, relying on the unguarded step
  $(PX)^{\dagger} = X^{\dagger}P^{\dagger}$.
- **Note**: Without range invariance $\mathrm{range}(Y) \subseteq \mathrm{range}(X)$ (or
  $(PX)^{\dagger} P = X^{\dagger}$), $Y(PX)^{\dagger}\phi_L$ can fail to be an eigenvector of
  $\mathbb{K}$ even when $\ker(PX) = \ker(X)$; conversely, without kernel preservation
  $\ker(PX) \subseteq \ker(X)$, $\hat{\mathbb{K}}$ can miss nonzero eigenpairs of $\mathbb{K}$
  even when $\mathrm{range}(Y) \subseteq \mathrm{range}(X)$.
- **Counterexamples**:
  - `Papers.arxiv_2110_01718.erratum_rDMDLift_spurious_without_range`
    (`Papers/arxiv_2110_01718/ProjectedDMD.lean`): $P = [1\;\; 1]$, $X = [1\;\; 0]^T$,
    $Y = [0\;\; 1]^T$ satisfy $\ker(PX) = \ker(X)$ and $\hat{\mathbb{K}}\phi_L = \phi_L$, yet
    $\mathbb{K}\hat{\phi} \neq \hat{\phi}$.
  - `Papers.arxiv_2110_01718.erratum_projectedDMD_misses_eigenpair_without_ker`
    (`Papers/arxiv_2110_01718/ProjectedDMD.lean`): $P = [0\;\; 1]$, $X = [1\;\; 0]^T$,
    $Y = [2\;\; 0]^T$ satisfy $\mathrm{range}(Y) \subseteq \mathrm{range}(X)$ and
    $\mathbb{K}[1,0]^T = 2[1,0]^T$, yet $\hat{\mathbb{K}} = 0$ has no eigenvector for $\lambda = 2$.
- **Amended formalization**: `pinv_mul_left_mul_eq_pinv_mul`, `exactDMD_rDMDLift_eigenpair`,
  `projectedDMD_mulVec_eigenpair`, and `eigenpair_projectedDMD_iff_exactDMD_nonzero` establish
  exact bidirectional nonzero eigenpair correspondence and lifting under
  $\ker(PX) \subseteq \ker(X)$ and $\mathrm{range}(Y) \subseteq \mathrm{range}(X)$ (and
  `exactDMD_rDMDLift_eigenpair_of_pinv_mul_eq` under $(PX)^{\dagger} P = X^{\dagger}$). Under
  $\mathrm{rank}(X) \le L$ and $\mathrm{range}(Y) \subseteq \mathrm{range}(X)$,
  `ae_rDMD_eigenpair_correspondence` proves that this correspondence holds almost surely for a
  scaled Gaussian projection matrix $R$.

---

### 6. Unconditional projected variable separation (`main.tex:295–301`, Section 3.1)

- **Compiled statement**: Eq. (12) (`main.tex:297–300`) writes
  $X = P^{\dagger}\tilde{\Phi} T$ and $Y = P^{\dagger}\tilde{\Phi}\Lambda T$ for a general
  projection matrix $P$.
- **Note**: For a general rank-$L$ matrix $P$, the column space of $X$ need not lie in
  $\mathrm{range}(P^{\dagger})$, so no matrix $\tilde{\Phi}$ satisfying
  $X = P^{\dagger}\tilde{\Phi} T$ need exist.
- **Counterexample**: `Papers.arxiv_2110_01718.erratum_projected_var_sep_impossible`
  (`Papers/arxiv_2110_01718/ProjectedDMD.lean`) takes $P = [1\;\; 0]$, $X = [0\;\; 1]^T$, $T = [1]$
  and proves $\neg \exists \tilde{\Phi},\, X = P^{\dagger}\tilde{\Phi} T$.
- **Amended formalization**: `projected_var_sep_of_range_pinv` proves the decomposition when
  $P^{\dagger} P X = X$ and $P^{\dagger} P Y = Y$, and `projectedDMD_spectral_factorization`
  proves the projected spectral recovery directly from $X = \Phi T$, $Y = \Phi\Lambda T$,
  $\mathrm{rank}(P\Phi) = r$, and $\mathrm{rank}(T) = r$.

---

### 7. Naive lifting formula and subspace-embedding hypothesis in Proposition 2 (Error Bound, Eq. (13)) (`main.tex:344–362`, Section 3.2)

- **Compiled statement**: Proposition 2 (Error Bound, Eq. (13), `main.tex:344–350`) defines
  the estimate as $\hat{z}' = Y X^{\dagger} R^{\dagger} R z$, bounds
  $\|z' - \hat{z}'\| \le \|R z' - \hat{\mathbb{K}} R z\| / (1 - \epsilon)$ using the identity
  $\hat{\mathbb{K}} R z = R \hat{z}'$ and the finite point-set JL lemma for
  $L > C\log(M)/\epsilon^2$, and states a probability bound of $\mathcal{O}(1/M^2)$.
- **Discrepancies**:
  1. *Forecasting formula*: The actual rDMD lifting operator shown in Figure 3
     (`main.tex:366–370`) is $\hat{z}' = Y(RX)^{\dagger}Rz$, which unconditionally satisfies
     $R\hat{z}' = \hat{\mathbb{K}}Rz$. The naive formula $Y X^{\dagger} R^{\dagger} R z$ written in
     `main.tex:345` does not satisfy $R\hat{z}' = \hat{\mathbb{K}}Rz$ and violates Eq. (13).
  2. *Subspace embedding vs. point-set isometry*: Applying JL requires preserving the norm of the
     data-dependent residual vector $z' - \hat{z}' \in \mathrm{range}(Y) + \mathrm{span}\{z'\}$,
     not merely pairwise distances among the $M$ columns of $X$ and $Y$; for an $s$-dimensional
     subspace with failure probability $\delta$ (e.g. $\delta = 1/M^2$), an oblivious subspace
     embedding uses $L \ge C \epsilon^{-2} s \ln(s/\delta)$ and achieves success probability at
     least $1 - \delta$.
- **Counterexamples** (`Papers/arxiv_2110_01718/ErrorBound.lean`):
  - `erratum_rDMDNaiveLift_bound_fails`: for every $L \ge 1$ and $0 < \epsilon < 1$, constructs
    full-row-rank $R \in \mathbb{R}^{L \times (L+1)}$, rank-$1$ $X, Y$, and $z, z'$ where $R$ is an
    $\epsilon$-norm subspace embedding on $\mathrm{range}(Y) + \mathrm{span}\{z'\}$ and
    $Y(RX)^{\dagger}Rz = z'$ has zero residual, yet
    $Y X^{\dagger} R^{\dagger} R z \neq z'$ strictly violates Eq. (13).
  - `erratum_jl_pointset_insufficient`: constructs $R = [1\;\; 0]$ that is an exact isometry on all
    column differences of $X$ and $Y$, yet $R z' - \hat{\mathbb{K}} R z = 0$ while
    $\|z' - Y(RX)^{\dagger} R z\| = 1$.
- **Amended formalization**: `rDMDForecast_error_bound_of_isNormSubspaceEmbedding` and
  `rDMDForecast_error_bound_of_isSubspaceEmbedding` prove the deterministic forecasting bounds
  (with both sharp $1/\sqrt{1-\epsilon}$ and $1/(1-\epsilon)$ factors) for
  $\hat{z}' = Y(RX)^{\dagger}Rz$; `rDMDForecast_error_bound_of_isObliviousSubspaceEmbedding`,
  `gaussian_rDMDForecast_error_bound`, `gaussian_rDMDForecast_error_bound_sq`, and
  `algorithm1_gaussian_rDMD_guarantee` prove the strengthened high-probability ($\ge 1 - \delta$,
  including $\ge 1 - 1/M^2$ for $M \ge 4$) Gaussian OSE guarantees.

## Source & Attribution

- **Title**: *Randomized Projection Learning Method for Dynamic Mode Decomposition*
- **Author(s)**: Sudam Surasinghe, Erik M. Bollt
- **Copyright**: Copyright © 2021 Sudam Surasinghe and Erik M. Bollt (source LaTeX template metadata `\copyrightyear{2019}`; preprint submitted 2021-09-22, DOI `10.3390/math9212803`)
- **Source**: https://arxiv.org/abs/2110.01718 (`arXiv:2110.01718v1`); DOI: https://doi.org/10.3390/math9212803; arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, theorems, remarks, algorithmic
constructions, and analytical factorizations in `arXiv:2110.01718v1` (Sections 2.1–2.3, Sections
3.1–3.2 including Algorithm 1 and Figures 1–3, and the separable `sech`-mode snapshot factorization
in Section 4.2). Every theorem compiles under standard Lean axioms with no additional axioms or
conjecture assumptions. Where the compiled preprint omits structural hypotheses or contains
statement discrepancies (such as reduced-mode column dependence vs. mode-column rank, unguarded
pseudoinverse conjugation laws, missing range/kernel hypotheses in eigenvector lifting, or the
naive forecasting lift formula), we commit explicit counterexamples and prove the repaired
statements; see `## Formalization Notes`.

Empirical numerical experiments and plots in Section 4 (logistic-map simulation plots in Section
4.1, numerical timing/error plots in Section 4.2, and the HYCOM Gulf of Mexico oceanographic data
study in Section 4.3) are experimental illustrations rather than mathematical theorems and are not
formalized numerically.

## Module Structure

- [`Koopman.lean`](Papers/arxiv_2110_01718/Koopman.lean): Section 2.1 — Koopman composition operator `koopmanOperator`,
  invariant-subspace restriction `koopmanRestrict`, eigenpairs `IsKoopmanEigenpair`, finite and
  countably infinite (`HasSum` / `tsum`) spectral mode decompositions, time-index-shift formalization note
  witness, and nontrivial eigenpair witnesses.
- [`RandomProjection.lean`](Papers/arxiv_2110_01718/RandomProjection.lean): Section 2.3 — Johnson–Lindenstrauss linear
  dimension reduction (`jl_lemma_linearMap`), two-sided Gaussian random projection tail bounds
  (`random_projection_unit_vector_exp`, `random_projection_unit_vector`,
  `random_projection_unit_vector_combined` including both $\le \delta$ and prefactor-free
  $\le e^{-C_2 L \epsilon^2}$ forms), and almost-sure Gaussian kernel and rank preservation
  (`ae_disjoint_ker_gaussianProjection`, `ae_ker_gaussianScaledMatrix_mul_eq`,
  `ae_rank_gaussianScaledMatrix_mul_eq`).
- [`ExactDMD.lean`](Papers/arxiv_2110_01718/ExactDMD.lean): Section 2.2 & Section 4.2 — Exact DMD operator
  `exactDMD X Y = Y * X.pinv`, left Frobenius matrix least-squares duality and unique minimum-norm
  characterization, rectangular Vandermonde rank and full-rank pseudoinverse spectral recovery,
  Vandermonde counterexamples (`not_mulVec_injective_of_lt`,
  `erratum_spectral_factorization_col_indep_and_rank`), and the separable `sech`-mode snapshot
  factorization (`sechSnapshotX_eq_mul`, `sechSnapshotY_eq_mul`, `rank_sechSnapshotX_le`,
  `range_sechSnapshotY_le_range_sechSnapshotX`, `sechSnapshot_twenty_mode_witness`).
- [`ProjectedDMD.lean`](Papers/arxiv_2110_01718/ProjectedDMD.lean): Section 3.1 — Projected DMD operator
  `projectedDMD P X Y` and lifting map `rDMDLift P X Y`, counterexamples to unguarded conjugation,
  pseudoinverse lifting, variable separation, and range/kernel omission, repaired coisometric and
  unitary conjugation, exact rDMD lifting and bidirectional nonzero eigenpair correspondence,
  compact SVD and QR subspace projection remarks, and almost-sure Gaussian rDMD eigenpair recovery
  (`ae_rDMD_eigenpair_correspondence`, `measureReal_rDMD_eigenpair_correspondence_eq_one`).
- [`ErrorBound.lean`](Papers/arxiv_2110_01718/ErrorBound.lean): Section 3.2 — Algorithm 1 lifting matrix `rDMDLiftMatrix`
  and one-step forecasting operator `rDMDForecast`, deterministic subspace-embedding error bounds
  (both $1/\sqrt{1-\epsilon}$ and $1/(1-\epsilon)$), oblivious-subspace-embedding and strengthened
  Gaussian high-probability ($\ge 1 - \delta$, including $\ge 1 - 1/M^2$) forecasting bounds,
  combined Gaussian eigenpair and forecasting guarantee (`algorithm1_gaussian_rDMD_guarantee`),
  counterexamples for naive lifting and finite point-set JL isometry, and joint intended-domain
  witnesses in the dimension-reduction regime $r = s < L < M < N$
  (`exists_intended_domain_rDMD_witness`, `exists_gaussian_algorithm1_witness`).

## Verification

All declarations reside in `namespace Papers.arxiv_2110_01718` and are verified across all five
submodules with:

```bash
MODULES=(
  Papers.arxiv_2110_01718.Koopman
  Papers.arxiv_2110_01718.RandomProjection
  Papers.arxiv_2110_01718.ExactDMD
  Papers.arxiv_2110_01718.ProjectedDMD
  Papers.arxiv_2110_01718.ErrorBound
)
lake build --no-ansi -q "${MODULES[@]}"
for m in "${MODULES[@]}"; do
  lake exe runLinter --no-build "$m"
  lake exe module-system "$m"
  lake exe axioms --module "$m"
done
```
