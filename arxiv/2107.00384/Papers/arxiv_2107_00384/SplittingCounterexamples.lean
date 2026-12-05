module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A Buccini, P Díaz de Alba, "A variational
   non-linear constrained model for the inversion of FDEM data", arXiv:2107.00384,
   https://arxiv.org/abs/2107.00384, DOI: https://doi.org/10.1088/1361-6420/ac3c54. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.RectNeumannLaplacian
public import Papers.arxiv_2107_00384.Regularization

/-!
# Counterexamples to Finite-Penalty Splitting Equivalence and Neumann Regularization

This module establishes machine-checked counterexamples to two statement discrepancies in
Section 4 of
A. Buccini and P. Díaz de Alba, *A variational non-linear constrained model for the inversion of
FDEM data* (`paper.tex`):

1. **Erratum 1 (`paper.tex:294, 307`) — Finite-`β` quadratic penalty splitting inequivalence**:
   At lines 294 and 307, the paper asserts that *"if `β` is large enough, the solutions of (3) and
   (5) are the same"* and *"if `β` is large enough (possibly `β = ∞`), `Σ* = Ξ* = \widehat{Σ}`"*.
   We prove universally (`xiSubproblem_minimizer_eq_zero_of_eq`) that for every
   `cfg : FDEMDevice`, `N : ℕ`, `0 < q`, `0 < γ`, and `0 < β`, any pair `(S, Ξ)` with `S = Ξ` that
   minimizes the `Ξ`-subproblem functional forces `S = 0` (by injectivity of the Dirichlet
   Laplacian `fdemLaplacianVec` and first-order radial shrinkage `Ξ' = (1 - t) • S`). Using a
   physical `FDEMDevice` (`μ₀ = vacuumPermeability`), we prove in
   `erratum_splitting_global_min_ne` that for every `N > 0` and every `q ∈ (0, 2]`,
   there exist realizable nonzero data `Bδ = fdemDataMat cfg S_ref ≠ 0` and `γ > 0` such that for
   **every** finite `β > 0`, global minimizers `(S*, Ξ*)` of `(5)` exist, every global minimizer
   satisfies `S* ≠ Ξ*`, and no consensus pair `(S, S)` can globally minimize `(5)` (nor solve both
   `(3)` and `(5)`).

2. **Erratum 3 (`paper.tex:449–463, 467, 506, 512, 547–548`) — Neumann Laplacian singularity,
   loss of coercivity, and normal-equation DCT typo**:
   In Section 4.1 (`paper.tex:449–459`), the paper replaces the full-rank Dirichlet Laplacian `D`
   used in Section 3 (`\mathsf{rank}(D) = nN`, `paper.tex:118, 213, 271`) with the 2D reflexive
   (Neumann) discrete Laplacian `Matrix.rectNeumannLaplacian2D N n`. We formalize the resulting
   regularization operator `fdemNeumannLaplacianVec` and prove that constant matrices
   lie in its kernel (`fdemNeumannLaplacianVec_const`), destroying injectivity
   (`not_injective_fdemNeumannLaplacianVec`), positive definiteness
   (`not_posDef_neumannLaplacian2D`), and full rank
   (`rank_neumannLaplacian2D_lt`). Moreover, because passive layered-earth reflection
   bounds force `fdemDataMat cfg` to be uniformly bounded across the entire matrix space
   (`exists_complexFrobeniusNormSq_fdemDataMat_le`), the Neumann-substituted
   variational energy stays uniformly bounded above along `S_k = k · 𝟏 ∈ nonnegMatCone cfg.n N`
   as `‖S_k‖_F² → ∞` for **every** survey `cfg`, `N > 0`, `Bδ`, `γ`, and `q ≠ 0`
   (`erratum_neumann_noisyEnergy_bounded_at_infinity`), refuting coercivity. Finally,
   `erratum_normalEq_dct_formula_mismatch` refutes the extraneous factor `T` in the
   DCT normal equation `Cᵀ(I + η Λᵀ Λ T)C` at `paper.tex:506`.

## Main declarations

* **Erratum 1 (Quadratic splitting penalty inequivalence)**:
  `xiSubproblem_minimizer_eq_zero_of_eq`,
  `erratum_splitting_global_min_ne`.
* **Erratum 3 (Neumann Laplacian kernel, coercivity failure, and DCT normal-equation typo)**:
  `fdemNeumannLaplacianVec`, `fdemNeumannLaplacianVec_const`,
  `not_injective_fdemNeumannLaplacianVec`,
  `not_posDef_neumannLaplacian2D`, `rank_neumannLaplacian2D_lt`,
  `erratum_neumann_coercivity_fails`,
  `exists_complexFrobeniusNormSq_fdemDataMat_le`,
  `erratum_neumann_noisyEnergy_bounded_at_infinity`,
  `exists_neumann_noncoercive_witness`,
  `erratum_normalEq_dct_formula_mismatch`.

## Source correspondence

* `paper.tex`:
  - Section 4 (`\label{sect:min}`, `\label{eq:modelnoise_alt}`, `\label{eq:alt_min}`,
    lines 291–308): `xiSubproblem_minimizer_eq_zero_of_eq`,
    `erratum_splitting_global_min_ne`.
  - Section 4.1 (`\label{eq:fact}`, `\label{eq:2probl_simpl}`, lines 449–512, 545–549):
    `fdemNeumannLaplacianVec`, `fdemNeumannLaplacianVec_const`,
    `not_injective_fdemNeumannLaplacianVec`,
    `not_posDef_neumannLaplacian2D`, `rank_neumannLaplacian2D_lt`,
    `erratum_neumann_coercivity_fails`,
    `exists_complexFrobeniusNormSq_fdemDataMat_le`,
    `erratum_neumann_noisyEnergy_bounded_at_infinity`,
    `exists_neumann_noncoercive_witness`,
    `erratum_normalEq_dct_formula_mismatch`.

## Formalization notes

* **Note 1 (`paper.tex:294, 307`)**: A quadratic penalty `(β / 2) ‖Σ - Ξ‖_F²` is *not* an exact
  penalty for any finite `β > 0`. Whenever `Σ* = Ξ*` at a `Ξ`-subproblem minimizer (and in
  particular at any global minimizer of Eq. (4.1)), the quadratic penalty gradient `(β / 2) ∇_Ξ ‖Σ -
  Ξ‖_F² = β(Ξ - Σ)` vanishes at `Ξ = Σ`, whereas radial contraction `Ξ' = (1 - t) Σ` strictly
  decreases `(γ / q) ‖D(Ξ)‖_q^q` to first order `O(t)` against `O(t²)` penalty cost unless `Σ = 0`.
  Consensus holds only in the limit `β → ∞`.
* **Note 3 (`paper.tex:449–463, 467, 506, 512, 547–548`)**:
  1. Imposing reflexive (Neumann) boundary conditions changes `L` from the invertible Dirichlet
     tridiagonal matrix `diag(2, …, 2) - offdiag(1)` (`\mathsf{rank}(D) = nN`) to the singular
     Neumann Laplacian `L = [[1, -1, …], …, […, -1, 1]]` whose 2D Kronecker sum annihilates all
     constant matrices `c · 𝟏`, so `\mathsf{rank}(D) < nN` and the Neumann-substituted variational
     objective fails to be coercive along `S_k = k · 𝟏 ≥ 0` because `fdemDataMat` is uniformly
     bounded.
  2. Line 506 writes `Cᵀ(I + η Λᵀ Λ T)C ξ^{(k, l+1)}` with an extraneous factor `T`; the true
     spectral factorization of `I + η Dᵀ D` is `Cᵀ(I + η Λᵀ Λ)C` (matching line 510).
  3. Algorithm 1 lines 547–548 write `\widetilde{\mathbf{u}}^{(j)}` and `\mathbf{u}^{(j)}` inside
     the `l`-loop (`\For{l = 1, 2, \ldots}`) outside the `parfor j` scope, which are index typos
     for `\widetilde{\mathbf{u}}^{(l)}` and `\mathbf{u}^{(l)}` (matching lines 487 and 510).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology Matrix

namespace Papers.arxiv_2107_00384

/-! ### Section 1: Erratum 1 — Finite-`β` quadratic splitting penalty inequivalence -/

section SplittingPenaltyCounterexample

/-- Elementary power upper bound on `[0, 1]`: for every `0 < q` and `0 ≤ t ≤ 1`,
`(1 - t) ^ q ≤ 1 - min 1 q * t` (from weighted AM–GM when `q ≤ 1` and monotonicity in the exponent
on `[0, 1]` when `1 ≤ q`). -/
private lemma one_sub_rpow_le {q t : ℝ} (hq : 0 < q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ q ≤ 1 - min 1 q * t := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases le_total q 1 with hq1 | hq1
  · rw [min_eq_right hq1]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hq.le (sub_nonneg.mpr hq1)
      h1t zero_le_one (add_sub_cancel q 1)
    rw [Real.one_rpow, mul_one] at hamgm
    linarith
  · rw [min_eq_left hq1, one_mul]
    rcases eq_or_lt_of_le h1t with h0 | hpos
    · rw [← h0, Real.zero_rpow hq.ne']
    · calc (1 - t) ^ q ≤ (1 - t) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hpos (by linarith) hq1
        _ = 1 - t := Real.rpow_one _

private lemma rpowSum_smul_of_nonneg {ι : Type*} [Fintype ι] (q : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : ι → ℝ) : rpowSum q (c • x) = c ^ q * rpowSum q x := by
  rw [rpowSum_def, rpowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]

/-- **No nonzero consensus in the `Ξ`-subproblem for finite `β > 0`** (`paper.tex:294, 298, 307`):
for any `cfg : FDEMDevice`, `N : ℕ`, `0 < q`, `0 < γ`, and `0 < β`, if `Ξ` globally minimizes the
`Ξ`-subproblem `(γ / q) ‖D(Ξ')‖_q^q + (β / 2) ‖S - Ξ'‖_F²` and `S = Ξ`, then necessarily `S = 0`. -/
theorem xiSubproblem_minimizer_eq_zero_of_eq (cfg : FDEMDevice) (N : ℕ)
    {q γ β : ℝ} (hq : 0 < q) (hγ : 0 < γ) (hβ : 0 < β)
    (S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ)
    (hmin : ∀ Ξ' : Matrix (Fin cfg.n) (Fin N) ℝ,
      (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
        (β / 2) * frobeniusNormSq (S - Ξ) ≤
      (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ') +
        (β / 2) * frobeniusNormSq (S - Ξ'))
    (hSΞ : S = Ξ) : S = 0 := by
  subst hSΞ
  by_contra hS
  have hF_pos : 0 < frobeniusNormSq S :=
    lt_of_le_of_ne (frobeniusNormSq_nonneg S)
      (fun h0 ↦ hS (frobeniusNormSq_eq_zero_iff.mp h0.symm))
  have hD_ne : fdemLaplacianVec cfg.n N S ≠ 0 :=
    fun h0 ↦ hS (fdemLaplacianVec_injective cfg.n N (by rwa [fdemLaplacianVec_zero]))
  have hR_pos : 0 < rpowSum q (fdemLaplacianVec cfg.n N S) :=
    lt_of_le_of_ne (rpowSum_nonneg q _)
      (fun h0 ↦ hD_ne ((rpowSum_eq_zero_iff hq).mp h0.symm))
  set R : ℝ := rpowSum q (fdemLaplacianVec cfg.n N S)
  set F : ℝ := frobeniusNormSq S
  have hmq_pos : 0 < min 1 q := lt_min zero_lt_one hq
  set c : ℝ := (γ / q) * min 1 q * R
  set a : ℝ := (β / 2) * F
  have hc_pos : 0 < c := by positivity
  have ha_pos : 0 < a := by positivity
  set t : ℝ := min (1 / 2) (c / (2 * a))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t ≤ 1 := by linarith
  have ht_ca : t ≤ c / (2 * a) := min_le_right _ _
  have hat_lt : a * t < c := by
    have hle : a * t ≤ a * (c / (2 * a)) := mul_le_mul_of_nonneg_left ht_ca ha_pos.le
    have heq : a * (c / (2 * a)) = c / 2 := by field_simp [ha_pos.ne']
    linarith
  have hat2_lt : a * t ^ 2 < c * t := by nlinarith
  have hval := hmin ((1 - t) • S)
  rw [sub_self, frobeniusNormSq_zero, mul_zero, add_zero] at hval
  have hsub_smul : S - (1 - t) • S = t • S := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [fdemLaplacianVec_smul, rpowSum_smul_of_nonneg q (sub_nonneg.mpr ht1),
    hsub_smul, frobeniusNormSq_smul] at hval
  have hrpow_le : (γ / q) * ((1 - t) ^ q * R) ≤ (γ / q) * R - c * t := by
    have h1 := mul_le_mul_of_nonneg_right (one_sub_rpow_le hq ht_pos.le ht1) hR_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hγ hq).le
    dsimp [c]
    linarith
  have hfrob_eq : (β / 2) * (t ^ 2 * F) = a * t ^ 2 := by dsimp [a]; ring
  linarith

private lemma exists_isMin_splittingObj (cfg : FDEMDevice) (N : ℕ)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) {q γ β : ℝ} (hq : 0 < q) (hγ : 0 < γ) (hβ : 0 < β) :
    ∃ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
      ∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
        (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg Sstar - Bδ) +
            (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξstar) +
            (β / 2) * frobeniusNormSq (Sstar - Ξstar) : ℝ) : EReal) +
          indicatorEReal (nonnegMatCone cfg.n N) Sstar ≤
        (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
            (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
            (β / 2) * frobeniusNormSq (S - Ξ) : ℝ) : EReal) +
          indicatorEReal (nonnegMatCone cfg.n N) S := by
  let E : Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg p.1 - Bδ) +
      (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N p.2) +
      (β / 2) * frobeniusNormSq (p.1 - p.2)
  have hE_cont : Continuous E := by
    refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_const.mul (continuous_complexFrobeniusNormSq.comp
        (((continuous_fdemDataMat cfg N).comp continuous_fst).sub continuous_const))
    · exact continuous_const.mul ((continuous_rpowSum hq.le).comp
        ((continuous_fdemLaplacianVec cfg.n N).comp continuous_snd))
    · exact continuous_const.mul (continuous_frobeniusNormSq.comp
        (continuous_fst.sub continuous_snd))
  let M : ℝ := E (0, 0)
  have hM_nn : 0 ≤ M := by
    dsimp [M, E]
    exact add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _))
      (mul_nonneg (div_pos hγ hq).le (rpowSum_nonneg _ _)))
      (mul_nonneg (by positivity) (frobeniusNormSq_nonneg _))
  let K : Set (Matrix (Fin cfg.n) (Fin N) ℝ × Matrix (Fin cfg.n) (Fin N) ℝ) :=
    {p | p.1 ∈ nonnegMatCone cfg.n N ∧ E p ≤ M}
  have h0_mem : ((0 : Matrix (Fin cfg.n) (Fin N) ℝ), (0 : Matrix (Fin cfg.n) (Fin N) ℝ)) ∈ K :=
    ⟨zero_mem_nonnegMatCone cfg.n N, le_rfl⟩
  have hK_closed : IsClosed K :=
    ((isClosed_nonnegMatCone cfg.n N).preimage continuous_fst).inter
      (isClosed_le hE_cont continuous_const)
  obtain ⟨c₀, hc₀_pos, hcoer⟩ := exists_coercive_const_fdemLaplacianVec cfg.n N
  let Rmax : ℝ := (q / γ) * M
  have hRmax_nn : 0 ≤ Rmax := by dsimp [Rmax]; positivity
  let C₂ : ℝ := ((Fintype.card (Fin N × Fin cfg.n) : ℝ) * (Rmax ^ (1 / q)) ^ 2) / c₀
  let C₁ : ℝ := (2 / β) * M
  let rad : ℝ := Real.sqrt C₁ + Real.sqrt C₂
  let Box : Set (Matrix (Fin cfg.n) (Fin N) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-rad) rad
  have hBox_compact : IsCompact Box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hentry_le : ∀ (A : Matrix (Fin cfg.n) (Fin N) ℝ) (i : Fin cfg.n) (j : Fin N),
      A i j ^ 2 ≤ frobeniusNormSq A := fun A i j ↦ by
    rw [frobeniusNormSq_def]
    exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i))
  have hK_compact : IsCompact K := by
    refine (hBox_compact.prod hBox_compact).of_isClosed_subset hK_closed fun p hp ↦ ?_
    have hEp : E p ≤ M := hp.2
    have hdata_nn : 0 ≤ (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg p.1 - Bδ) :=
      mul_nonneg (by norm_num) (complexFrobeniusNormSq_nonneg _)
    have hrpow_nn : 0 ≤ (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N p.2) :=
      mul_nonneg (div_pos hγ hq).le (rpowSum_nonneg _ _)
    have hfrob_nn : 0 ≤ (β / 2) * frobeniusNormSq (p.1 - p.2) :=
      mul_nonneg (by positivity) (frobeniusNormSq_nonneg _)
    have hrpow_le : rpowSum q (fdemLaplacianVec cfg.n N p.2) ≤ Rmax := by
      have h1 : (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N p.2) ≤ M := by
        dsimp [E] at hEp; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hq hγ).le
      have heq : (q / γ) * ((γ / q) * rpowSum q (fdemLaplacianVec cfg.n N p.2)) =
          rpowSum q (fdemLaplacianVec cfg.n N p.2) := by field_simp [hγ.ne', hq.ne']
      rwa [heq] at hmul
    have heuc_le : euclidNormSq (fdemLaplacianVec cfg.n N p.2) ≤
        (Fintype.card (Fin N × Fin cfg.n) : ℝ) * (Rmax ^ (1 / q)) ^ 2 := by
      rw [euclidNormSq_def]
      calc ∑ r : Fin N × Fin cfg.n, fdemLaplacianVec cfg.n N p.2 r ^ 2
          ≤ ∑ _ : Fin N × Fin cfg.n, (Rmax ^ (1 / q)) ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hsingle : |fdemLaplacianVec cfg.n N p.2 r| ^ q ≤ Rmax :=
              (Finset.single_le_sum (fun s _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
                (Finset.mem_univ r)).trans hrpow_le
            have hpow : (|fdemLaplacianVec cfg.n N p.2 r| ^ q) ^ (1 / q) ≤ Rmax ^ (1 / q) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) q) hsingle (by positivity)
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at hpow
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hpow 2
        _ = (Fintype.card (Fin N × Fin cfg.n) : ℝ) * (Rmax ^ (1 / q)) ^ 2 := by simp
    have hp2_frob : frobeniusNormSq p.2 ≤ C₂ :=
      (le_div_iff₀' hc₀_pos).mpr ((hcoer p.2).trans heuc_le)
    have hdiff_frob : frobeniusNormSq (p.1 - p.2) ≤ C₁ := by
      have h1 : (β / 2) * frobeniusNormSq (p.1 - p.2) ≤ M := by dsimp [E] at hEp; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (div_pos two_pos hβ).le
      have heq : (2 / β) * ((β / 2) * frobeniusNormSq (p.1 - p.2)) =
          frobeniusNormSq (p.1 - p.2) := by field_simp [hβ.ne']
      rwa [heq] at hmul
    refine ⟨fun i _ j _ ↦ ?_, fun i _ j _ ↦ ?_⟩
    · have hd_abs : |(p.1 - p.2) i j| ≤ Real.sqrt C₁ :=
        Real.abs_le_sqrt ((hentry_le (p.1 - p.2) i j).trans hdiff_frob)
      have hp2_abs : |p.2 i j| ≤ Real.sqrt C₂ :=
        Real.abs_le_sqrt ((hentry_le p.2 i j).trans hp2_frob)
      have hp1_abs : |p.1 i j| ≤ rad := by
        calc |p.1 i j| = |(p.1 - p.2) i j + p.2 i j| := by simp [Matrix.sub_apply]
          _ ≤ |(p.1 - p.2) i j| + |p.2 i j| := abs_add_le _ _
          _ ≤ rad := add_le_add hd_abs hp2_abs
      exact abs_le.mp hp1_abs
    · have hp2_abs : |p.2 i j| ≤ Real.sqrt C₂ :=
        Real.abs_le_sqrt ((hentry_le p.2 i j).trans hp2_frob)
      have hle_rad : |p.2 i j| ≤ rad := by
        dsimp [rad]; linarith [Real.sqrt_nonneg C₁]
      exact abs_le.mp hle_rad
  obtain ⟨⟨Sstar, Ξstar⟩, hp_mem, hp_min⟩ :=
    hK_compact.exists_isMinOn ⟨(0, 0), h0_mem⟩ hE_cont.continuousOn
  refine ⟨Sstar, Ξstar, fun S Ξ ↦ ?_⟩
  by_cases hS : S ∈ nonnegMatCone cfg.n N
  · rw [indicatorEReal_of_mem hp_mem.1, indicatorEReal_of_mem hS, add_zero, add_zero,
      EReal.coe_le_coe_iff]
    change E (Sstar, Ξstar) ≤ E (S, Ξ)
    by_cases hEM : E (S, Ξ) ≤ M
    · exact hp_min ⟨hS, hEM⟩
    · push Not at hEM
      exact (hp_min h0_mem).trans hEM.le
  · rw [indicatorEReal_of_notMem hS, EReal.coe_add_top]
    exact le_top

/-- **Disproof of Erratum 1 (`paper.tex:294, 307`)**: there exists a multi-layer physical FDEM
survey `cfg : FDEMDevice` (`cfg.n = 2`, `cfg.μ₀ = vacuumPermeability`) such that for every
horizontal sounding count `N > 0`, there exist a strictly positive conductivity matrix
`S_ref ∈ nonnegMatCone cfg.n N` and nonzero realizable data `Bδ = fdemDataMat cfg S_ref ≠ 0` with
the property that for every exponent `q ∈ (0, 2]`, there exists `γ > 0` such that for **every**
finite penalty `β > 0`:
1. the quadratic splitting objective `(5)` (`\label{eq:modelnoise_alt}`) admits global minimizers;
2. every global minimizer `(S*, Ξ*)` of `(5)` satisfies `S* ≠ Ξ*`;
3. there exists no matrix `S` for which `(S, S)` globally minimizes `(5)`; and
4. no global minimizer `Shat` of `(3)` (`fdemNoisyObj cfg N Bδ γ q`, which exists by
   `exists_isMin_fdemNoisyObj`) yields a consensus global minimizer `(Shat, Shat)` of `(5)`. -/
theorem erratum_splitting_global_min_ne :
    ∃ cfg : FDEMDevice, cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧
      ∀ (N : ℕ), 0 < N →
        ∃ (S_ref : Matrix (Fin cfg.n) (Fin N) ℝ) (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ),
          S_ref ∈ nonnegMatCone cfg.n N ∧ Bδ = fdemDataMat cfg S_ref ∧ Bδ ≠ 0 ∧
          ∀ q ∈ Ioc (0 : ℝ) 2, ∃ γ > 0, ∀ β > 0,
            (∃ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
              ∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg Sstar - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξstar) +
                    (β / 2) * frobeniusNormSq (Sstar - Ξstar) : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) Sstar ≤
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
                    (β / 2) * frobeniusNormSq (S - Ξ) : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) S) ∧
            (∀ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
              (∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg Sstar - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξstar) +
                    (β / 2) * frobeniusNormSq (Sstar - Ξstar) : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) Sstar ≤
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
                    (β / 2) * frobeniusNormSq (S - Ξ) : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) S) →
              Sstar ≠ Ξstar) ∧
            (¬ ∃ S : Matrix (Fin cfg.n) (Fin N) ℝ,
              ∀ S' Ξ' : Matrix (Fin cfg.n) (Fin N) ℝ,
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N S) +
                    (β / 2) * frobeniusNormSq (S - S) : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) S ≤
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S' - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ') +
                    (β / 2) * frobeniusNormSq (S' - Ξ') : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) S') ∧
            ¬ ∃ Shat : Matrix (Fin cfg.n) (Fin N) ℝ,
              (∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
                fdemNoisyObj cfg N Bδ γ q Shat ≤ fdemNoisyObj cfg N Bδ γ q S) ∧
              (∀ S' Ξ' : Matrix (Fin cfg.n) (Fin N) ℝ,
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg Shat - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Shat) +
                    (β / 2) * frobeniusNormSq (Shat - Shat) : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) Shat ≤
                (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S' - Bδ) +
                    (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ') +
                    (β / 2) * frobeniusNormSq (S' - Ξ') : ℝ) : EReal) +
                  indicatorEReal (nonnegMatCone cfg.n N) S') := by
  obtain ⟨ρ₀, hρ₀_pos, hpos⟩ := fdemSingleGen_im_pos_of_small_rho_n_one Nat.zero_lt_one Fin.elim0
    vacuumPermeability_pos (fun _ ↦ 1) zero_lt_one zero_lt_one zero_lt_one
  let cfg : FDEMDevice :=
    { n := 2
      hn := Nat.zero_lt_two
      mρ := 1
      mh := 1
      mω := 1
      d := fun _ ↦ 1
      hd := fun _ ↦ zero_lt_one
      μ₀ := vacuumPermeability
      hμ₀ := vacuumPermeability_pos
      ρ := fun _ ↦ ρ₀
      hρ := fun _ ↦ hρ₀_pos
      h := fun _ ↦ 1
      hh := fun _ ↦ zero_lt_one
      ω := fun _ ↦ 1
      hω := fun _ ↦ zero_lt_one }
  have hvec_ne : fdemVec cfg (fun _ ↦ 1) ≠ 0 := by
    intro h0
    have him := hpos ρ₀ ⟨hρ₀_pos, le_rfl⟩
    have hval := congrArg (fun f : MeasIdx cfg → ℂ ↦ (f (0, 0, 0, 0)).im) h0
    simp only [fdemVec_apply, Pi.zero_apply, Complex.zero_im] at hval
    change (fdemSingleGen 2 Nat.zero_lt_two (fun _ ↦ 1) vacuumPermeability 0 (fun _ ↦ 1)
      (fun _ ↦ vacuumPermeability) 1 1 ρ₀).im = 0 at hval
    rw [fdemSingleGen_two_const Nat.zero_lt_two Nat.zero_lt_one (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) vacuumPermeability_pos 0 1 1 1 ρ₀ zero_lt_one] at hval
    linarith
  refine ⟨cfg, rfl, rfl, fun N hN ↦ ?_⟩
  let S_ref : Matrix (Fin cfg.n) (Fin N) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ := fdemDataMat cfg S_ref
  have hS_ref_cone : S_ref ∈ nonnegMatCone cfg.n N := fun _ _ ↦ zero_le_one
  have hBδ_ne : Bδ ≠ 0 := by
    intro h0
    apply hvec_ne
    ext p
    have hcol : realMatCol S_ref ⟨0, hN⟩ = fun _ ↦ (1 : ℝ) := rfl
    have hval := congrArg (fun M : Matrix (MeasIdx cfg) (Fin N) ℂ ↦ M p ⟨0, hN⟩) h0
    simpa [Bδ, fdemDataMat_apply, hcol] using hval
  refine ⟨S_ref, Bδ, hS_ref_cone, rfl, hBδ_ne, fun q hq ↦ ?_⟩
  have hq_pos : 0 < q := hq.1
  have hB_norm_pos : 0 < complexFrobeniusNormSq Bδ :=
    lt_of_le_of_ne (complexFrobeniusNormSq_nonneg Bδ)
      (fun h0 ↦ hBδ_ne (complexFrobeniusNormSq_eq_zero_iff.mp h0.symm))
  set D_val : ℝ := (1 / 2 : ℝ) * complexFrobeniusNormSq Bδ
  have hD_val_pos : 0 < D_val := by dsimp [D_val]; positivity
  set R_val : ℝ := rpowSum q (fdemLaplacianVec cfg.n N S_ref)
  have hR_val_nn : 0 ≤ R_val := rpowSum_nonneg q _
  let γ : ℝ := q * D_val / (2 * (R_val + 1))
  have hγ_pos : 0 < γ := by dsimp [γ]; positivity
  have hγ_lt : (γ / q) * R_val < D_val := by
    have heq : (γ / q) * R_val = D_val * (R_val / (2 * (R_val + 1))) := by
      dsimp [γ]
      field_simp [hq_pos.ne']
    have hfrac : R_val / (2 * (R_val + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    rw [heq]
    nlinarith
  refine ⟨γ, hγ_pos, fun β hβ ↦ ?_⟩
  have hex := exists_isMin_splittingObj cfg N Bδ hq_pos hγ_pos hβ
  have hno_eq : ∀ Sstar Ξstar : Matrix (Fin cfg.n) (Fin N) ℝ,
      (∀ S Ξ : Matrix (Fin cfg.n) (Fin N) ℝ,
        (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg Sstar - Bδ) +
            (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξstar) +
            (β / 2) * frobeniusNormSq (Sstar - Ξstar) : ℝ) : EReal) +
          indicatorEReal (nonnegMatCone cfg.n N) Sstar ≤
        (((1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg S - Bδ) +
            (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ) +
            (β / 2) * frobeniusNormSq (S - Ξ) : ℝ) : EReal) +
          indicatorEReal (nonnegMatCone cfg.n N) S) →
      Sstar ≠ Ξstar := by
    intro Sstar Ξstar hmin h_eq
    have hSstar_cone : Sstar ∈ nonnegMatCone cfg.n N := by
      by_contra hnot
      have hle := hmin S_ref S_ref
      rw [indicatorEReal_of_notMem hnot, EReal.coe_add_top,
        indicatorEReal_of_mem hS_ref_cone, add_zero] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    have hxi_min : ∀ Ξ' : Matrix (Fin cfg.n) (Fin N) ℝ,
        (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξstar) +
          (β / 2) * frobeniusNormSq (Sstar - Ξstar) ≤
        (γ / q) * rpowSum q (fdemLaplacianVec cfg.n N Ξ') +
          (β / 2) * frobeniusNormSq (Sstar - Ξ') := by
      intro Ξ'
      have hle := hmin Sstar Ξ'
      rw [indicatorEReal_of_mem hSstar_cone, add_zero, add_zero, EReal.coe_le_coe_iff] at hle
      linarith
    have hSstar_zero : Sstar = 0 :=
      xiSubproblem_minimizer_eq_zero_of_eq cfg N hq_pos hγ_pos hβ Sstar Ξstar hxi_min h_eq
    have hΞstar_zero : Ξstar = 0 := h_eq.symm.trans hSstar_zero
    have hcmp := hmin S_ref S_ref
    rw [hSstar_zero, hΞstar_zero, indicatorEReal_of_mem (zero_mem_nonnegMatCone cfg.n N),
      indicatorEReal_of_mem hS_ref_cone, add_zero, add_zero, EReal.coe_le_coe_iff] at hcmp
    have h0_data : complexFrobeniusNormSq (fdemDataMat cfg 0 - Bδ) = complexFrobeniusNormSq Bδ := by
      rw [fdemDataMat_zero, complexFrobeniusNormSq_sub_comm, sub_zero]
    rw [h0_data, fdemLaplacianVec_zero, rpowSum_zero_of_ne_zero hq_pos.ne'] at hcmp
    have hSref_sub : fdemDataMat cfg S_ref - Bδ = 0 := sub_self _
    rw [hSref_sub] at hcmp
    simp only [sub_self, frobeniusNormSq_zero, complexFrobeniusNormSq_zero] at hcmp
    dsimp [D_val, R_val] at hγ_lt
    linarith
  exact ⟨hex, hno_eq, fun ⟨S, hS_min⟩ ↦ hno_eq S S hS_min rfl,
    fun ⟨Shat, _, hShat_min⟩ ↦ hno_eq Shat Shat hShat_min rfl⟩

end SplittingPenaltyCounterexample

/-! ### Section 2: Erratum 3 — Neumann Laplacian singularity, coercivity failure, and DCT typo -/

section NeumannCounterexamples

/-- Discrete two-dimensional reflexive (Neumann) Laplacian regularization operator
`\mathbf{D}_{\mathrm{Neu}}(Σ) = (L_N ⊕ L_n) \, \mathrm{vec}(Σ)` (`paper.tex:449–459`). -/
def fdemNeumannLaplacianVec (n N : ℕ) (S : Matrix (Fin n) (Fin N) ℝ) : Fin N × Fin n → ℝ :=
  Matrix.rectNeumannLaplacian2D N n *ᵥ S.vec

/-- Definitional unfolding of `fdemNeumannLaplacianVec`. -/
theorem fdemNeumannLaplacianVec_def (n N : ℕ) (S : Matrix (Fin n) (Fin N) ℝ) :
    fdemNeumannLaplacianVec n N S = Matrix.rectNeumannLaplacian2D N n *ᵥ S.vec :=
  rfl

/-- Vectorized matrix-sum representation
`\mathbf{D}_{\mathrm{Neu}}(Σ) = \mathrm{vec}(L_n Σ + Σ L_Nᵀ)`. -/
theorem fdemNeumannLaplacianVec_eq_vec_add (n N : ℕ) (S : Matrix (Fin n) (Fin N) ℝ) :
    fdemNeumannLaplacianVec n N S =
      (Matrix.neumannLaplacian1D n * S + S * (Matrix.neumannLaplacian1D N)ᵀ).vec := by
  rw [fdemNeumannLaplacianVec_def, Matrix.rectNeumannLaplacian2D_def,
    Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec]

/-- Value of `fdemNeumannLaplacianVec` at the zero matrix. -/
@[simp, grind =]
theorem fdemNeumannLaplacianVec_zero (n N : ℕ) :
    fdemNeumannLaplacianVec n N (0 : Matrix (Fin n) (Fin N) ℝ) = 0 := by
  simp [fdemNeumannLaplacianVec_def]

/-- Additivity of `fdemNeumannLaplacianVec`. -/
theorem fdemNeumannLaplacianVec_add (n N : ℕ) (S T : Matrix (Fin n) (Fin N) ℝ) :
    fdemNeumannLaplacianVec n N (S + T) =
      fdemNeumannLaplacianVec n N S + fdemNeumannLaplacianVec n N T := by
  simp [fdemNeumannLaplacianVec_def, Matrix.mulVec_add]

/-- Subtraction rule for `fdemNeumannLaplacianVec`. -/
theorem fdemNeumannLaplacianVec_sub (n N : ℕ) (S T : Matrix (Fin n) (Fin N) ℝ) :
    fdemNeumannLaplacianVec n N (S - T) =
      fdemNeumannLaplacianVec n N S - fdemNeumannLaplacianVec n N T := by
  simp [fdemNeumannLaplacianVec_def, Matrix.mulVec_sub]

/-- Scalar multiplication rule for `fdemNeumannLaplacianVec`. -/
theorem fdemNeumannLaplacianVec_smul (n N : ℕ) (c : ℝ) (S : Matrix (Fin n) (Fin N) ℝ) :
    fdemNeumannLaplacianVec n N (c • S) = c • fdemNeumannLaplacianVec n N S := by
  simp [fdemNeumannLaplacianVec_def, Matrix.mulVec_smul]

/-- Every constant conductivity matrix `Matrix.of (fun _ _ ↦ c)` lies in the kernel of
`fdemNeumannLaplacianVec n N`. -/
@[simp]
theorem fdemNeumannLaplacianVec_const (n N : ℕ) (c : ℝ) :
    fdemNeumannLaplacianVec n N (Matrix.of fun _ _ ↦ c) = 0 := by
  rw [fdemNeumannLaplacianVec_def]
  have hvec : (Matrix.of fun (_ : Fin n) (_ : Fin N) ↦ c).vec =
      Function.const (Fin N × Fin n) c := by
    ext ⟨j, i⟩
    simp [Matrix.vec]
  rw [hvec, Matrix.rectNeumannLaplacian2D_mulVec_const_eq_zero]

/-- Non-injectivity of `fdemNeumannLaplacianVec n N` on any nonempty grid (`0 < n`, `0 < N`), in
contrast to `fdemLaplacianVec_injective`. -/
theorem not_injective_fdemNeumannLaplacianVec {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    ¬ Function.Injective (fdemNeumannLaplacianVec n N) := by
  intro hinj
  have heq : fdemNeumannLaplacianVec n N (Matrix.of fun _ _ ↦ (1 : ℝ)) =
      fdemNeumannLaplacianVec n N 0 := by
    rw [fdemNeumannLaplacianVec_const, fdemNeumannLaplacianVec_zero]
  have hmat := hinj heq
  have hval := congrArg (fun M : Matrix (Fin n) (Fin N) ℝ ↦ M ⟨0, hn⟩ ⟨0, hN⟩) hmat
  simp at hval

/-- `Matrix.rectNeumannLaplacian2D N n` is NOT positive definite for any `0 < n` and `0 < N`, since
the nonzero constant vector lies in its kernel. -/
theorem not_posDef_neumannLaplacian2D {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    ¬ (Matrix.rectNeumannLaplacian2D N n).PosDef := by
  intro hpd
  let v : Fin N × Fin n → ℝ := (Matrix.of fun (_ : Fin n) (_ : Fin N) ↦ (1 : ℝ)).vec
  have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (⟨0, hN⟩, ⟨0, hn⟩))
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  have hmul0 : Matrix.rectNeumannLaplacian2D N n *ᵥ v = 0 :=
    fdemNeumannLaplacianVec_const n N 1
  rw [hmul0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Rank deficiency of the 2D Neumann Laplacian (`paper.tex:449–459` vs `paper.tex:118, 213, 271`):
for every `0 < n` and `0 < N`, `(Matrix.rectNeumannLaplacian2D N n).rank < n * N`. -/
theorem rank_neumannLaplacian2D_lt {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    (Matrix.rectNeumannLaplacian2D N n).rank < n * N := by
  let L := (Matrix.rectNeumannLaplacian2D N n).mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm N n] at hrn
  let v : Fin N × Fin n → ℝ := (Matrix.of fun (_ : Fin n) (_ : Fin N) ↦ (1 : ℝ)).vec
  have hv_ker : v ∈ L.ker := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact fdemNeumannLaplacianVec_const n N 1
  have hv_ne : (⟨v, hv_ker⟩ : L.ker) ≠ 0 :=
    fun h0 ↦ one_ne_zero (congrFun (congrArg Subtype.val h0) (⟨0, hN⟩, ⟨0, hn⟩))
  have hker_pos : 0 < Module.finrank ℝ L.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_ker⟩, hv_ne⟩
  have hrank_eq : (Matrix.rectNeumannLaplacian2D N n).rank = Module.finrank ℝ L.range := rfl
  omega

/-- Failure of regularization coercivity for `fdemNeumannLaplacianVec`: for every `0 < n`,
`0 < N`, and `q ≠ 0`, the nonnegative constant sequence `Sseq k = Matrix.of (fun _ _ ↦ (k : ℝ))`
satisfies `frobeniusNormSq (Sseq k) → ∞` while `rpowSum q (fdemNeumannLaplacianVec n N (Sseq k)) =
0` for all `k : ℕ`. -/
theorem erratum_neumann_coercivity_fails {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {q : ℝ} (hq : q ≠ 0) :
    let Sseq : ℕ → Matrix (Fin n) (Fin N) ℝ := fun k ↦ Matrix.of fun _ _ ↦ (k : ℝ)
    (∀ k, Sseq k ∈ nonnegMatCone n N) ∧
      Tendsto (fun k ↦ frobeniusNormSq (Sseq k)) atTop atTop ∧
      ∀ k, rpowSum q (fdemNeumannLaplacianVec n N (Sseq k)) = 0 := by
  intro Sseq
  refine ⟨fun k _ _ ↦ Nat.cast_nonneg k, ?_, fun k ↦ ?_⟩
  · have hmono : ∀ k : ℕ, (k : ℝ) ^ 2 ≤ frobeniusNormSq (Sseq k) := fun k ↦ by
      rw [frobeniusNormSq_def]
      have hcol : (k : ℝ) ^ 2 ≤ ∑ j : Fin N, Sseq k ⟨0, hn⟩ j ^ 2 := by
        simpa [Sseq] using
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (Sseq k ⟨0, hn⟩ j))
            (Finset.mem_univ (⟨0, hN⟩ : Fin N))
      exact hcol.trans (Finset.single_le_sum
        (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
    exact tendsto_atTop_mono hmono
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  · rw [fdemNeumannLaplacianVec_const, rpowSum_zero_of_ne_zero hq]

/-- Uniform boundedness of the layered-earth FDEM forward operator `fdemDataMat cfg`: passive
reflection bounds `‖R_{ω,0}(λ)‖ ≤ 1` imply the existence of `C ≥ 0` (independent of `S`) such that
`complexFrobeniusNormSq (fdemDataMat cfg S) ≤ C` for every `S : Matrix (Fin cfg.n) (Fin N) ℝ`. -/
theorem exists_complexFrobeniusNormSq_fdemDataMat_le (cfg : FDEMDevice) (N : ℕ) :
    ∃ C ≥ 0, ∀ S : Matrix (Fin cfg.n) (Fin N) ℝ,
      complexFrobeniusNormSq (fdemDataMat cfg S) ≤ C := by
  let bnd : MeasIdx cfg → ℝ := fun ⟨ν, t, l, s⟩ ↦
    cfg.ρ t ^ (3 - ν.1) *
      ∫ lam in Ioi (0 : ℝ), lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)
  have hbnd_nn : ∀ p : MeasIdx cfg, 0 ≤ bnd p := fun ⟨ν, t, l, _⟩ ↦ by
    refine mul_nonneg (pow_nonneg (cfg.hρ t).le _) ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
    exact mul_nonneg (pow_nonneg hlam.le _) (Real.exp_pos _).le
  have hvec_le : ∀ (σ : Fin cfg.n → ℝ) (p : MeasIdx cfg),
      ‖fdemVec cfg σ p‖ ≤ bnd p := fun σ ⟨ν, t, l, s⟩ ↦ by
    rw [fdemVec_apply, fdemSingleGen_def, MeasureTheory.hankelTransform_def,
      norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (cfg.hρ t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (cfg.hρ t).le _)
    have hdom : MeasureTheory.IntegrableOn
        (fun lam : ℝ ↦ lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) (Ioi (0 : ℝ))
        MeasureTheory.volume :=
      (integrableOn_pow_mul_exp_neg_Ioi (2 - ν.1)
        (mul_pos zero_lt_two (cfg.hh l))).congr_fun (fun lam _ ↦ by ring_nf) measurableSet_Ioi
    refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
    have hR_le := norm_reflFactorGen_le_one cfg.hn cfg.d cfg.hd cfg.hμ₀ σ
      (fun _ ↦ cfg.μ₀) (fun _ ↦ cfg.hμ₀) (cfg.hω s) hlam
    have hJ_le := Real.abs_besselJ_int_le_one (ν.1 : ℤ) (lam * cfg.ρ t)
    have hpow : lam ^ (1 - ν.1) * lam = lam ^ (2 - ν.1) := by
      have hν : ν.1 ≤ 1 := Nat.lt_succ_iff.mp ν.2
      rw [← pow_succ, show (1 - ν.1) + 1 = 2 - ν.1 by omega]
    calc ‖((lam : ℂ) ^ (1 - ν.1)) * ((Real.exp (-2 * cfg.h l * lam) : ℝ) : ℂ) *
            reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam *
            (Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t) : ℂ) * (lam : ℂ)‖
        = (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) *
            (‖reflFactorGen cfg.n cfg.hn cfg.d cfg.μ₀ σ (fun _ ↦ cfg.μ₀) (cfg.ω s) lam‖ *
              |Real.besselJ (ν.1 : ℤ) (lam * cfg.ρ t)|) := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
            abs_of_pos (Real.exp_pos _)]
          rw [← hpow]
          ring
      _ ≤ (lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam)) * (1 * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul hR_le hJ_le (abs_nonneg _) zero_le_one)
            (mul_nonneg (pow_nonneg hlam.le _) (Real.exp_pos _).le)
      _ = lam ^ (2 - ν.1) * Real.exp (-2 * cfg.h l * lam) := by ring
  let C : ℝ := ∑ p : MeasIdx cfg, ∑ _ : Fin N, bnd p ^ 2
  refine ⟨C, Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun S ↦ ?_⟩
  rw [complexFrobeniusNormSq_eq_sum_norm_sq]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [fdemDataMat_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (hvec_le (realMatCol S j) p) 2

/-- **Disproof of Neumann-model coercivity (`paper.tex:210–213` vs `paper.tex:449–459`)**: for
**every** `cfg : FDEMDevice`, `0 < N`, `Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ`, `γ : ℝ`, and
`q ≠ 0`, along `Sseq k = Matrix.of (fun _ _ ↦ (k : ℝ)) ∈ nonnegMatCone cfg.n N` we have
`frobeniusNormSq (Sseq k) → ∞`, yet the Neumann-substituted variational energy stays uniformly
bounded above (`∃ M, ∀ k, ... ≤ M`) and therefore does NOT tend to `atTop`. -/
theorem erratum_neumann_noisyEnergy_bounded_at_infinity (cfg : FDEMDevice) {N : ℕ} (hN : 0 < N)
    (Bδ : Matrix (MeasIdx cfg) (Fin N) ℂ) (γ : ℝ) {q : ℝ} (hq : q ≠ 0) :
    let Sseq : ℕ → Matrix (Fin cfg.n) (Fin N) ℝ := fun k ↦ Matrix.of fun _ _ ↦ (k : ℝ)
    (∀ k, Sseq k ∈ nonnegMatCone cfg.n N) ∧
      Tendsto (fun k ↦ frobeniusNormSq (Sseq k)) atTop atTop ∧
      (∃ M : ℝ, ∀ k,
        (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq k) - Bδ) +
          (γ / q) * rpowSum q (fdemNeumannLaplacianVec cfg.n N (Sseq k)) ≤ M) ∧
      ¬ Tendsto (fun k ↦
        (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq k) - Bδ) +
          (γ / q) * rpowSum q (fdemNeumannLaplacianVec cfg.n N (Sseq k))) atTop atTop := by
  intro Sseq
  obtain ⟨hcone, hfrob, hrpow⟩ := erratum_neumann_coercivity_fails cfg.hn hN hq
  obtain ⟨C, _, hC⟩ := exists_complexFrobeniusNormSq_fdemDataMat_le cfg N
  let M : ℝ := (1 / 2 : ℝ) * (Real.sqrt C + Real.sqrt (complexFrobeniusNormSq Bδ)) ^ 2
  have hbnd : ∀ k,
      (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq k) - Bδ) +
        (γ / q) * rpowSum q (fdemNeumannLaplacianVec cfg.n N (Sseq k)) ≤ M := fun k ↦ by
    have htri := sqrt_complexFrobeniusNormSq_sub_le (fdemDataMat cfg (Sseq k)) Bδ
    have hsqrt_le : Real.sqrt (complexFrobeniusNormSq (fdemDataMat cfg (Sseq k) - Bδ)) ≤
        Real.sqrt C + Real.sqrt (complexFrobeniusNormSq Bδ) :=
      htri.trans (add_le_add_left (Real.sqrt_le_sqrt (hC (Sseq k))) _)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rw [Real.sq_sqrt (complexFrobeniusNormSq_nonneg _)] at hsq
    have hrk : rpowSum q (fdemNeumannLaplacianVec cfg.n N (Sseq k)) = 0 := hrpow k
    rw [hrk, mul_zero, add_zero]
    dsimp [M]
    linarith
  refine ⟨hcone, hfrob, ⟨M, hbnd⟩, fun htend ↦ ?_⟩
  obtain ⟨k, hk⟩ := (htend.eventually (Ioi_mem_atTop M)).exists
  exact (lt_self_iff_false M).mp (lt_of_lt_of_le hk (hbnd k))

/-- Concrete `2 × 2` physical survey witness (`cfg.n = 2`, `N = 2`, `cfg.μ₀ = vacuumPermeability`,
`Bδ ≠ 0`, `γ = 1 > 0`, `q = 1 ∈ Ioc 0 2`) demonstrating non-vacuity of
`erratum_neumann_noisyEnergy_bounded_at_infinity` on a genuinely coupled multi-layer,
multi-sounding FDEM problem. -/
theorem exists_neumann_noncoercive_witness :
    ∃ (cfg : FDEMDevice) (Bδ : Matrix (MeasIdx cfg) (Fin 2) ℂ)
      (Sseq : ℕ → Matrix (Fin cfg.n) (Fin 2) ℝ) (M : ℝ),
      cfg.n = 2 ∧ cfg.μ₀ = vacuumPermeability ∧ Bδ ≠ 0 ∧
      (∀ k, Sseq k ∈ nonnegMatCone cfg.n 2) ∧
      Tendsto (fun k ↦ frobeniusNormSq (Sseq k)) atTop atTop ∧
      (∀ k,
        (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq k) - Bδ) +
          ((1 : ℝ) / 1) * rpowSum 1 (fdemNeumannLaplacianVec cfg.n 2 (Sseq k)) ≤ M) ∧
      ¬ Tendsto (fun k ↦
        (1 / 2 : ℝ) * complexFrobeniusNormSq (fdemDataMat cfg (Sseq k) - Bδ) +
          ((1 : ℝ) / 1) * rpowSum 1 (fdemNeumannLaplacianVec cfg.n 2 (Sseq k))) atTop atTop := by
  let cfg : FDEMDevice :=
    { n := 2
      hn := by norm_num
      mρ := 1
      mh := 1
      mω := 1
      d := fun _ ↦ 1
      hd := fun _ ↦ zero_lt_one
      μ₀ := vacuumPermeability
      hμ₀ := vacuumPermeability_pos
      ρ := fun _ ↦ 1
      hρ := fun _ ↦ zero_lt_one
      h := fun _ ↦ 1
      hh := fun _ ↦ zero_lt_one
      ω := fun _ ↦ 1
      hω := fun _ ↦ zero_lt_one }
  let Bδ : Matrix (MeasIdx cfg) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hBδ_ne : Bδ ≠ 0 := by
    intro h0
    have hval := congrArg (fun A : Matrix (MeasIdx cfg) (Fin 2) ℂ ↦ A (0, 0, 0, 0) 0) h0
    simp [Bδ] at hval
  obtain ⟨hcone, hfrob, ⟨M, hM⟩, hnot⟩ :=
    erratum_neumann_noisyEnergy_bounded_at_infinity cfg (by norm_num : 0 < 2) Bδ 1 one_ne_zero
  exact ⟨cfg, Bδ, fun k ↦ Matrix.of fun _ _ ↦ (k : ℝ), M, rfl, rfl, hBδ_ne,
    hcone, hfrob, hM, hnot⟩

/-- **Disproof of the normal-equation DCT formula typo (`paper.tex:506`)**: on `Fin 2 × Fin 1` with
`C = (Matrix.rectDctTwoMatrix2D 2 1)ᵀ` and
`Λ = Matrix.diagonal (Matrix.rectNeumannLaplacian2DEig 2 1)`, for every `η ≠ 0`:
1. the true spectral factorization is
   `Cᵀ * (1 + η • (Λᵀ * Λ)) * C = Matrix.rectNeumannNormalOp 2 1 η`;
2. for any matrix `T` with `T (1, 0) (1, 0) ≠ 1`, the paper's line-506 expression
   `Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C` disagrees with `Matrix.rectNeumannNormalOp 2 1 η`; and
3. in particular, `Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C ≠ Matrix.rectNeumannNormalOp 2 1 η` for every
   non-identity scalar multiple `T = c • 1` (`c ≠ 1`, including `T = 0` and `T = 2 • 1`), as well
   as for `T = Λᵀ` and `T = Cᵀ`. -/
theorem erratum_normalEq_dct_formula_mismatch {η : ℝ} (hη : η ≠ 0) :
    let C := (Matrix.rectDctTwoMatrix2D 2 1)ᵀ
    let Λ := Matrix.diagonal (Matrix.rectNeumannLaplacian2DEig 2 1)
    Cᵀ * (1 + η • (Λᵀ * Λ)) * C = Matrix.rectNeumannNormalOp 2 1 η ∧
      (∀ T : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ,
        T ((1 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1)) ≠ 1 →
        Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C ≠ Matrix.rectNeumannNormalOp 2 1 η) ∧
      (∀ c : ℝ, c ≠ 1 →
        Cᵀ * (1 + η • (Λᵀ * Λ * (c • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)))) * C ≠
          Matrix.rectNeumannNormalOp 2 1 η) ∧
      Cᵀ * (1 + η • (Λᵀ * Λ * Λᵀ)) * C ≠ Matrix.rectNeumannNormalOp 2 1 η ∧
      Cᵀ * (1 + η • (Λᵀ * Λ * Cᵀ)) * C ≠ Matrix.rectNeumannNormalOp 2 1 η := by
  intro C Λ
  let p₁ : Fin 2 × Fin 1 := ((1 : Fin 2), (0 : Fin 1))
  have heig₁ : Matrix.rectNeumannLaplacian2DEig 2 1 p₁ = 2 := by
    rw [Matrix.rectNeumannLaplacian2DEig_def, Matrix.neumannLaplacian1DEig_two_one,
      Matrix.neumannLaplacian1DEig_zero, add_zero]
  have hΛ_sq : Λᵀ * Λ = Matrix.diagonal (fun k ↦ Matrix.rectNeumannLaplacian2DEig 2 1 k ^ 2) := by
    dsimp [Λ]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    simp only [sq]
  have hCt : Cᵀ = Matrix.rectDctTwoMatrix2D 2 1 := Matrix.transpose_transpose _
  have htrue : Cᵀ * (1 + η • (Λᵀ * Λ)) * C = Matrix.rectNeumannNormalOp 2 1 η := by
    rw [hCt, Matrix.rectNeumannNormalOp_eq_rectDctTwoMatrix2D_mul_diagonal, hΛ_sq,
      ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_add]
    rfl
  have hgen : ∀ T : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ,
      T p₁ p₁ ≠ 1 → Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C ≠ Matrix.rectNeumannNormalOp 2 1 η := by
    intro T hT heq
    rw [← htrue] at heq
    have hconj : C * (Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C) * Cᵀ =
        C * (Cᵀ * (1 + η • (Λᵀ * Λ)) * C) * Cᵀ := by
      rw [heq]
    have hCCt : C * Cᵀ = 1 := by
      dsimp [C]; rw [hCt, Matrix.rectDctTwoMatrix2D_transpose_mul_self]
    have hmid : 1 + η • (Λᵀ * Λ * T) = 1 + η • (Λᵀ * Λ) := by
      calc 1 + η • (Λᵀ * Λ * T)
          = (C * Cᵀ) * (1 + η • (Λᵀ * Λ * T)) * (C * Cᵀ) := by
              rw [hCCt, Matrix.one_mul, Matrix.mul_one]
        _ = C * (Cᵀ * (1 + η • (Λᵀ * Λ * T)) * C) * Cᵀ := by simp only [Matrix.mul_assoc]
        _ = C * (Cᵀ * (1 + η • (Λᵀ * Λ)) * C) * Cᵀ := hconj
        _ = (C * Cᵀ) * (1 + η • (Λᵀ * Λ)) * (C * Cᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 + η • (Λᵀ * Λ) := by rw [hCCt, Matrix.one_mul, Matrix.mul_one]
    have hval := congrArg (fun M : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ ↦ M p₁ p₁) hmid
    rw [hΛ_sq] at hval
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_mul, Matrix.diagonal_apply_eq, heig₁] at hval
    have hmul0 : η * (4 * (T p₁ p₁ - 1)) = 0 := by linarith
    have h4 : 4 * (T p₁ p₁ - 1) = 0 := (mul_eq_zero.mp hmul0).resolve_left hη
    exact hT (by linarith)
  refine ⟨htrue, hgen, fun c hc ↦ hgen _ (by simpa using hc), ?_, ?_⟩
  · refine hgen Λᵀ ?_
    rw [Matrix.transpose_apply]
    change Matrix.diagonal (Matrix.rectNeumannLaplacian2DEig 2 1) p₁ p₁ ≠ 1
    rw [Matrix.diagonal_apply_eq, heig₁]
    norm_num
  · refine hgen Cᵀ ?_
    rw [Matrix.transpose_apply]
    have hC11 : C p₁ p₁ = -(1 / Real.sqrt 2) := by
      change Matrix.rectDctTwoMatrix2D 2 1 p₁ p₁ = -(1 / Real.sqrt 2)
      rw [Matrix.rectDctTwoMatrix2D_apply, Matrix.dctTwoMatrix_two]
      dsimp [p₁]
      simp
    rw [hC11]
    have hpos : 0 < 1 / Real.sqrt 2 := by positivity
    linarith

end NeumannCounterexamples

end Papers.arxiv_2107_00384

end

end
