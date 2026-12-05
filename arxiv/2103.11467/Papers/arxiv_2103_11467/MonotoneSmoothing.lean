module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Slawomir Stanczak, "Robust Cell-Load Learning with a Small Sample Set", arXiv:2103.11467
   (v1), https://arxiv.org/abs/2103.11467. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11467.MinimaxApproximation

import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone Smoothing Compatibility, Linear Program Equivalence, and On-Demand Prediction

Formalizes Strongin's empirical Lipschitz constant estimator, Beliakov's monotone-Lipschitz sample
compatibility criterion, the exact linear-programming reformulation and existence of minimizers for
the `ℓ₁` monotone-smoothing problem, and the on-demand cell-load learning predictor from Section VI
and Appendix A-F of Awan, Cavalcante, and Stanczak (`arXiv:2103.11467v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_11467.estimatedLipschitzConstant`, `estimatedLipschitzConstant_nonneg`,
  `abs_sub_le_estimatedLipschitzConstant_mul`.
- `Papers.arxiv_2103_11467.IsMonotoneCompatible`, `isMonotoneCompatible_iff_exists_interpolant`.
- `Papers.arxiv_2103_11467.IsSmoothingLPFeasible`,
  `isSmoothingLPFeasible_iff_isMonotoneCompatible`, `l1_residual_le_smoothingLP_objective`,
  `exists_isSmoothingLPFeasible_and_l1_eq`, `smoothingLP_minimizer_iff_l1_minimizer`,
  `exists_monotoneSmoothing_minimizer`.
- `Papers.arxiv_2103_11467.algorithmOnePredictor`,
  `algorithmOnePredictor_isLIMF_and_interpolates`.

## Source correspondence

Corresponds to `daniyal_jrnl_signal_processing_oct.tex`:
- Section VI:
  - `\label{sec:smooth_measurements}`, `\label{algorithm:one}`: `estimatedLipschitzConstant`,
    `algorithmOnePredictor`, `algorithmOnePredictor_isLIMF_and_interpolates`.
- Appendix A-F:
  - Eq.: `IsMonotoneCompatible`,
    `isMonotoneCompatible_iff_exists_interpolant`.
  - Eqs.–: `IsSmoothingLPFeasible`,
    `isSmoothingLPFeasible_iff_isMonotoneCompatible`, `l1_residual_le_smoothingLP_objective`,
    `exists_isSmoothingLPFeasible_and_l1_eq`, `smoothingLP_minimizer_iff_l1_minimizer`,
    `exists_monotoneSmoothing_minimizer`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2103_11467

private lemma posPartVec_sub_self_local {N : ℕ} (x : Fin N → ℝ) : posPartVec (x - x) = 0 := by
  ext j
  simp [posPartVec_apply]

private lemma posPartVec_sub_self_eq_min_local {N : ℕ} (x y : Fin N → ℝ) :
    x - posPartVec (x - y) = fun j ↦ min (x j) (y j) := by
  ext j
  simp only [Pi.sub_apply, posPartVec_apply]
  rcases le_total (x j) (y j) with hxy | hyx
  · have h1 : x j - y j ≤ 0 := sub_nonpos.mpr hxy
    rw [max_eq_right h1, sub_zero, min_eq_left hxy]
  · have h1 : 0 ≤ x j - y j := sub_nonneg.mpr hyx
    rw [max_eq_left h1, sub_sub_cancel, min_eq_right hyx]

/-! ### Empirical Lipschitz Constant Estimation -/

/-- Empirical Strongin Lipschitz constant estimator
`L̃ = max_{r^k ≠ r^j} |y^k - y^j| / ‖r^k - r^j‖` on a finite sample set, guarded against duplicate
sample rate vectors (`rSample k = rSample j`) and defaulting to `0` when all sample rate vectors
coincide. -/
noncomputable def estimatedLipschitzConstant {N : ℕ} {ι : Type*} [Fintype ι]
    (rSample : ι → (Fin N → ℝ)) (ySample : ι → ℝ) : ℝ :=
  by
    classical
    let pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : ι × ι ↦ rSample p.1 ≠ rSample p.2
    exact if h : pairs.Nonempty then
      pairs.sup' h fun p ↦ |ySample p.1 - ySample p.2| / euclideanNorm (rSample p.1 - rSample p.2)
    else 0

/-- Nonnegativity of `estimatedLipschitzConstant`. -/
theorem estimatedLipschitzConstant_nonneg {N : ℕ} {ι : Type*} [Fintype ι]
    (rSample : ι → (Fin N → ℝ)) (ySample : ι → ℝ) :
    0 ≤ estimatedLipschitzConstant rSample ySample := by
  classical
  unfold estimatedLipschitzConstant
  dsimp only
  split_ifs with h
  · obtain ⟨p₀, hp₀⟩ := h
    refine le_trans ?_ (Finset.le_sup' (fun p : ι × ι ↦
      |ySample p.1 - ySample p.2| / euclideanNorm (rSample p.1 - rSample p.2)) hp₀)
    exact div_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
  · exact le_rfl

/-- Pairwise Lipschitz bound satisfied by `estimatedLipschitzConstant` across all distinct sample
rate vectors `rSample k ≠ rSample j`. -/
theorem abs_sub_le_estimatedLipschitzConstant_mul {N : ℕ} {ι : Type*} [Fintype ι]
    (rSample : ι → (Fin N → ℝ)) (ySample : ι → ℝ) {k j : ι} (hkj : rSample k ≠ rSample j) :
    |ySample k - ySample j| ≤
      estimatedLipschitzConstant rSample ySample * euclideanNorm (rSample k - rSample j) := by
  classical
  have hnorm_pos : 0 < euclideanNorm (rSample k - rSample j) := by
    refine lt_of_le_of_ne (euclideanNorm_nonneg _) (Ne.symm ?_)
    rw [ne_eq, euclideanNorm_eq_zero, sub_eq_zero]
    exact hkj
  have hmem : (k, j) ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : ι × ι ↦ rSample p.1 ≠ rSample p.2) := by
    simp [hkj]
  have hle_sup : |ySample k - ySample j| / euclideanNorm (rSample k - rSample j) ≤
      estimatedLipschitzConstant rSample ySample := by
    unfold estimatedLipschitzConstant
    dsimp only
    split_ifs with h
    · exact Finset.le_sup' (fun p : ι × ι ↦
        |ySample p.1 - ySample p.2| / euclideanNorm (rSample p.1 - rSample p.2)) hmem
    · exact False.elim (h ⟨(k, j), hmem⟩)
  exact (div_le_iff₀ hnorm_pos).mp hle_sup

/-! ### Monotone Compatibility and Linear Program Equivalence -/

/-- Monotone-Lipschitz data compatibility condition `ρ̃^k - ρ̃^j ≤ L̃ ‖(r^k - r^j)_+‖`. -/
noncomputable def IsMonotoneCompatible {N : ℕ} {ι : Type*} (Ltilde : ℝ)
    (rSample : ι → (Fin N → ℝ)) (rhoTilde : ι → ℝ) : Prop :=
  ∀ k j : ι, rhoTilde k - rhoTilde j ≤ Ltilde * euclideanNorm (posPartVec (rSample k - rSample j))

/-- Equivalence between `IsMonotoneCompatible` and existence of a scalar monotonic
`L̃`-Lipschitz interpolant on a finite nonempty sample set. -/
theorem isMonotoneCompatible_iff_exists_interpolant {N : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    {Ltilde : ℝ} (hL : 0 ≤ Ltilde) (rSample : ι → (Fin N → ℝ)) (rhoTilde : ι → ℝ) :
    IsMonotoneCompatible Ltilde rSample rhoTilde ↔
      ∃ f : (Fin N → ℝ) → ℝ,
        (∀ x y : Fin N → ℝ, x ≤ y → f x ≤ f y) ∧
        (∀ x y : Fin N → ℝ, |f x - f y| ≤ Ltilde * euclideanNorm (x - y)) ∧
        ∀ k : ι, f (rSample k) = rhoTilde k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hcomp
    let Lvec : Fin 1 → ℝ := fun _ ↦ Ltilde
    let rhoVec : ι → (Fin 1 → ℝ) := fun k _ ↦ rhoTilde k
    let fvec := centralLowerBound Lvec rSample rhoVec
    have hlimf := (isLIMF_def Set.univ Lvec fvec).mp
      (centralLowerBound_isLIMF (fun _ ↦ hL) rSample rhoVec)
    refine ⟨fun r ↦ fvec r 0, ?_, ?_, ?_⟩
    · intro x y hxy
      exact (isMonotoneOnSet_def Set.univ fvec).mp hlimf.2.1 x (mem_univ _) y (mem_univ _) hxy 0
    · intro x y
      exact ((isVecLipschitzOnSet_def Set.univ Lvec fvec).mp hlimf.2.2).2 0
        x (mem_univ _) y (mem_univ _)
    · intro j
      refine le_antisymm ?_ ?_
      · dsimp only [fvec]
        rw [centralLowerBound_apply, Finset.sup'_le_iff]
        intro k _
        have hk := hcomp k j
        simp only [rhoVec, Lvec]
        linarith
      · dsimp only [fvec]
        rw [centralLowerBound_apply]
        have hj : rhoVec j 0 - Lvec 0 * euclideanNorm (posPartVec (rSample j - rSample j)) ≤
            Finset.univ.sup' Finset.univ_nonempty (fun k ↦ rhoVec k 0 -
              Lvec 0 * euclideanNorm (posPartVec (rSample k - rSample j))) :=
          Finset.le_sup' (fun k ↦ rhoVec k 0 -
            Lvec 0 * euclideanNorm (posPartVec (rSample k - rSample j))) (Finset.mem_univ j)
        rw [posPartVec_sub_self_local, euclideanNorm_eq_zero.mpr rfl, mul_zero, sub_zero] at hj
        exact hj
  · rintro ⟨f, hmono, hlip, hinterp⟩ k j
    let z : Fin N → ℝ := fun m ↦ min (rSample k m) (rSample j m)
    have hzj : z ≤ rSample j := fun m ↦ min_le_right _ _
    have hfz_le : f z ≤ f (rSample j) := hmono z (rSample j) hzj
    have hdiffz : rSample k - z = posPartVec (rSample k - rSample j) := by
      have hmin := posPartVec_sub_self_eq_min_local (rSample k) (rSample j)
      ext m
      have hm := congr_fun hmin m
      simp only [Pi.sub_apply, z] at hm ⊢
      linarith
    have hlip_kz := le_trans (le_abs_self _) (hlip (rSample k) z)
    rw [hinterp k, hdiffz] at hlip_kz
    rw [← hinterp j]
    linarith

/-- Feasible set for the monotone-smoothing linear program with residual variables
`q_+, q_- ≥ 0`. -/
noncomputable def IsSmoothingLPFeasible {N : ℕ} {ι : Type*} (Ltilde : ℝ)
    (rSample : ι → (Fin N → ℝ)) (ySample qPlus qMinus : ι → ℝ) : Prop :=
  (∀ k, 0 ≤ qPlus k) ∧ (∀ k, 0 ≤ qMinus k) ∧
    ∀ k j : ι, (qPlus k - qMinus k) - (qPlus j - qMinus j) ≤
      ySample j - ySample k + Ltilde * euclideanNorm (posPartVec (rSample k - rSample j))

/-- Equivalence between linear-program feasibility and monotone-Lipschitz compatibility of the
smoothed values `ρ̃^k = y^k + q_+^k - q_-^k`. -/
theorem isSmoothingLPFeasible_iff_isMonotoneCompatible {N : ℕ} {ι : Type*} (Ltilde : ℝ)
    (rSample : ι → (Fin N → ℝ)) (ySample qPlus qMinus : ι → ℝ) :
    IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus ↔
      (∀ k, 0 ≤ qPlus k) ∧ (∀ k, 0 ≤ qMinus k) ∧
        IsMonotoneCompatible Ltilde rSample (fun k ↦ ySample k + (qPlus k - qMinus k)) := by
  simp only [IsSmoothingLPFeasible, IsMonotoneCompatible]
  constructor
  · rintro ⟨hp, hm, hcon⟩
    refine ⟨hp, hm, fun k j ↦ ?_⟩
    have h1 := hcon k j
    linarith
  · rintro ⟨hp, hm, hcomp⟩
    refine ⟨hp, hm, fun k j ↦ ?_⟩
    have h1 := hcomp k j
    linarith

/-- Converse LP objective bound: for any LP-feasible residual pair `(qPlus, qMinus)`, the `ℓ₁`
residual of the induced compatible load vector `ρ̃^k = y^k + (q_+^k - q_-^k)` never exceeds the LP
objective `∑ k, (q_+^k + q_-^k)`, with equality iff `q_+^k * q_-^k = 0` for every `k`. -/
theorem l1_residual_le_smoothingLP_objective {N : ℕ} {ι : Type*} [Fintype ι]
    {Ltilde : ℝ} {rSample : ι → (Fin N → ℝ)} {ySample qPlus qMinus : ι → ℝ}
    (hfeas : IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus) :
    ∑ k : ι, |(ySample k + (qPlus k - qMinus k)) - ySample k| ≤
      ∑ k : ι, (qPlus k + qMinus k) := by
  rcases hfeas with ⟨hp, hm, _⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsub : (ySample k + (qPlus k - qMinus k)) - ySample k = qPlus k - qMinus k := by ring
  rw [hsub]
  exact (abs_sub (qPlus k) (qMinus k)).trans (by rw [abs_of_nonneg (hp k), abs_of_nonneg (hm k)])

/-- For any measured dataset `(rSample, ySample)` and any `0 ≤ Ltilde`, the monotone-smoothing LP
is feasible and attains the exact `ℓ₁` residual `∑ k, |ρ̃^k - y^k| = ∑ k, (q_+^k + q_-^k)` via
canonical positive/negative residual splitting `q_+^k = max (ρ̃^k - y^k) 0` and
`q_-^k = max (-(ρ̃^k - y^k)) 0`. -/
theorem exists_isSmoothingLPFeasible_and_l1_eq {N : ℕ} {ι : Type*} [Fintype ι]
    {Ltilde : ℝ} (hL : 0 ≤ Ltilde) (rSample : ι → (Fin N → ℝ)) (ySample : ι → ℝ) :
    (∃ qPlus qMinus : ι → ℝ, IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus) ∧
      ∀ rhoTilde : ι → ℝ, IsMonotoneCompatible Ltilde rSample rhoTilde →
        ∃ qPlus qMinus : ι → ℝ,
          IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus ∧
          (∀ k, ySample k + (qPlus k - qMinus k) = rhoTilde k) ∧
          ∑ k : ι, (qPlus k + qMinus k) = ∑ k : ι, |rhoTilde k - ySample k| := by
  have hsplit : ∀ rhoTilde : ι → ℝ, IsMonotoneCompatible Ltilde rSample rhoTilde →
      ∃ qPlus qMinus : ι → ℝ,
        IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus ∧
        (∀ k, ySample k + (qPlus k - qMinus k) = rhoTilde k) ∧
        ∑ k : ι, (qPlus k + qMinus k) = ∑ k : ι, |rhoTilde k - ySample k| := by
    intro rhoTilde hcomp
    let qPlus : ι → ℝ := fun k ↦ max (rhoTilde k - ySample k) 0
    let qMinus : ι → ℝ := fun k ↦ max (-(rhoTilde k - ySample k)) 0
    have hdiff : ∀ k, qPlus k - qMinus k = rhoTilde k - ySample k := by
      intro k
      simp only [qPlus, qMinus]
      rcases le_total 0 (rhoTilde k - ySample k) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
    have hsum : ∀ k, qPlus k + qMinus k = |rhoTilde k - ySample k| := by
      intro k
      simp only [qPlus, qMinus]
      rcases le_total 0 (rhoTilde k - ySample k) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), add_zero, abs_of_nonneg h0]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_add, abs_of_nonpos h0]
    refine ⟨qPlus, qMinus, ?_, fun k ↦ by linarith [hdiff k],
      Finset.sum_congr rfl fun k _ ↦ hsum k⟩
    rw [isSmoothingLPFeasible_iff_isMonotoneCompatible]
    refine ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, ?_⟩
    have heq : (fun k ↦ ySample k + (qPlus k - qMinus k)) = rhoTilde := by
      ext k
      linarith [hdiff k]
    rwa [heq]
  refine ⟨?_, hsplit⟩
  have hconst : IsMonotoneCompatible Ltilde rSample (fun _ ↦ (0 : ℝ)) := by
    intro k j
    rw [sub_self]
    exact mul_nonneg hL (euclideanNorm_nonneg _)
  obtain ⟨qPlus, qMinus, hfeas, _, _⟩ := hsplit (fun _ ↦ 0) hconst
  exact ⟨qPlus, qMinus, hfeas⟩

/-- Exact optimization equivalence between the linear program in Appendix A-F and the `ℓ₁`
monotone-smoothing problem: `(qPlus, qMinus)` minimizes `∑ k, (qPlus k + qMinus k)` over
`IsSmoothingLPFeasible` if and only if `(qPlus, qMinus)` is LP-feasible, achieves tight residual
splitting `∑ k, (qPlus k + qMinus k) = ∑ k, |(ySample k + (qPlus k - qMinus k)) - ySample k|`, and
its smoothed vector `ρ̃^k = y^k + (q_+^k - q_-^k)` minimizes `∑ k, |ρ̃^k - y^k|` over all
`IsMonotoneCompatible` vectors. -/
theorem smoothingLP_minimizer_iff_l1_minimizer {N : ℕ} {ι : Type*} [Fintype ι]
    {Ltilde : ℝ} (hL : 0 ≤ Ltilde) (rSample : ι → (Fin N → ℝ))
    (ySample qPlus qMinus : ι → ℝ) :
    (IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus ∧
      ∀ qPlus' qMinus' : ι → ℝ, IsSmoothingLPFeasible Ltilde rSample ySample qPlus' qMinus' →
        ∑ k : ι, (qPlus k + qMinus k) ≤ ∑ k : ι, (qPlus' k + qMinus' k)) ↔
    (IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus ∧
      ∑ k : ι, (qPlus k + qMinus k) =
        ∑ k : ι, |(ySample k + (qPlus k - qMinus k)) - ySample k| ∧
      ∀ rho : ι → ℝ, IsMonotoneCompatible Ltilde rSample rho →
        ∑ k : ι, |(ySample k + (qPlus k - qMinus k)) - ySample k| ≤
          ∑ k : ι, |rho k - ySample k|) := by
  let rhoStar : ι → ℝ := fun k ↦ ySample k + (qPlus k - qMinus k)
  have hsplit := (exists_isSmoothingLPFeasible_and_l1_eq hL rSample ySample).2
  constructor
  · rintro ⟨hfeas, hminLP⟩
    have hcompStar : IsMonotoneCompatible Ltilde rSample rhoStar :=
      ((isSmoothingLPFeasible_iff_isMonotoneCompatible Ltilde rSample ySample qPlus qMinus).mp
        hfeas).2.2
    obtain ⟨qP0, qM0, hfeas0, _, heq0⟩ := hsplit rhoStar hcompStar
    have hle1 := l1_residual_le_smoothingLP_objective hfeas
    have hle2 : ∑ k : ι, (qPlus k + qMinus k) ≤ ∑ k : ι, |rhoStar k - ySample k| :=
      (hminLP qP0 qM0 hfeas0).trans heq0.le
    have htight : ∑ k : ι, (qPlus k + qMinus k) = ∑ k : ι, |rhoStar k - ySample k| :=
      le_antisymm hle2 hle1
    refine ⟨hfeas, htight, fun rho hcomp ↦ ?_⟩
    obtain ⟨qP', qM', hfeas', _, heq'⟩ := hsplit rho hcomp
    calc
      ∑ k : ι, |rhoStar k - ySample k|
        = ∑ k : ι, (qPlus k + qMinus k) := htight.symm
      _ ≤ ∑ k : ι, (qP' k + qM' k) := hminLP qP' qM' hfeas'
      _ = ∑ k : ι, |rho k - ySample k| := heq'
  · rintro ⟨hfeas, htight, hminL1⟩
    refine ⟨hfeas, fun qP' qM' hfeas' ↦ ?_⟩
    have hcomp' : IsMonotoneCompatible Ltilde rSample (fun k ↦ ySample k + (qP' k - qM' k)) :=
      ((isSmoothingLPFeasible_iff_isMonotoneCompatible Ltilde rSample ySample qP' qM').mp
        hfeas').2.2
    calc
      ∑ k : ι, (qPlus k + qMinus k)
        = ∑ k : ι, |rhoStar k - ySample k| := htight
      _ ≤ ∑ k : ι, |(ySample k + (qP' k - qM' k)) - ySample k| := hminL1 _ hcomp'
      _ ≤ ∑ k : ι, (qP' k + qM' k) := l1_residual_le_smoothingLP_objective hfeas'

/-- Existence of an optimal `ℓ₁` monotone-smoothed vector `rhoStar` and a corresponding optimal
linear-program solution `(qPlus, qMinus)` for every finite dataset `(rSample, ySample)` and every
`0 ≤ Ltilde`. -/
theorem exists_monotoneSmoothing_minimizer {N : ℕ} {ι : Type*} [Fintype ι]
    {Ltilde : ℝ} (hL : 0 ≤ Ltilde) (rSample : ι → (Fin N → ℝ)) (ySample : ι → ℝ) :
    ∃ (rhoStar qPlus qMinus : ι → ℝ),
      IsMonotoneCompatible Ltilde rSample rhoStar ∧
      (∀ k, ySample k + (qPlus k - qMinus k) = rhoStar k) ∧
      IsSmoothingLPFeasible Ltilde rSample ySample qPlus qMinus ∧
      ∑ k : ι, (qPlus k + qMinus k) = ∑ k : ι, |rhoStar k - ySample k| ∧
      (∀ rho : ι → ℝ, IsMonotoneCompatible Ltilde rSample rho →
        ∑ k : ι, |rhoStar k - ySample k| ≤ ∑ k : ι, |rho k - ySample k|) ∧
      (∀ qPlus' qMinus' : ι → ℝ, IsSmoothingLPFeasible Ltilde rSample ySample qPlus' qMinus' →
        ∑ k : ι, (qPlus k + qMinus k) ≤ ∑ k : ι, (qPlus' k + qMinus' k)) := by
  let B : ℝ := ∑ k : ι, |ySample k|
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  let K : Set (ι → ℝ) :=
    {rho | (∀ k : ι, -2 * B ≤ rho k ∧ rho k ≤ 2 * B) ∧
      IsMonotoneCompatible Ltilde rSample rho}
  have h0_comp : IsMonotoneCompatible Ltilde rSample (0 : ι → ℝ) := by
    intro k j
    simp only [Pi.zero_apply, sub_self]
    exact mul_nonneg hL (euclideanNorm_nonneg _)
  have hK_ne : K.Nonempty := by
    refine ⟨0, ?_, h0_comp⟩
    intro k
    simp only [Pi.zero_apply]
    constructor <;> linarith
  have hbox_comp : IsCompact {rho : ι → ℝ | ∀ k : ι, -2 * B ≤ rho k ∧ rho k ≤ 2 * B} := by
    have heq : {rho : ι → ℝ | ∀ k : ι, -2 * B ≤ rho k ∧ rho k ≤ 2 * B} =
        Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-2 * B) (2 * B)) := by
      ext rho
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcomp_closed : IsClosed {rho : ι → ℝ | IsMonotoneCompatible Ltilde rSample rho} := by
    have heq : {rho : ι → ℝ | IsMonotoneCompatible Ltilde rSample rho} =
        ⋂ k : ι, ⋂ j : ι,
          {rho : ι → ℝ |
            rho k - rho j ≤ Ltilde * euclideanNorm (posPartVec (rSample k - rSample j))} := by
      ext rho
      simp [IsMonotoneCompatible]
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun j ↦
      isClosed_le ((continuous_apply k).sub (continuous_apply j)) continuous_const
  have hK_comp : IsCompact K := hbox_comp.inter_right hcomp_closed
  let obj : (ι → ℝ) → ℝ := fun rho ↦ ∑ k : ι, |rho k - ySample k|
  have hobj_cont : ContinuousOn obj K := by
    refine Continuous.continuousOn ?_
    have hsum_cont : Continuous (fun rho : ι → ℝ ↦ ∑ k ∈ (Finset.univ : Finset ι),
        |rho k - ySample k|) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
      · simpa using continuous_const
      · intro a s ha ih
        simp only [Finset.sum_insert ha]
        exact (((continuous_apply a).sub continuous_const).abs).add ih
    exact hsum_cont
  obtain ⟨rhoStar, hrhoStarK, hminK⟩ := hK_comp.exists_isMinOn hK_ne hobj_cont
  have hobj0 : obj 0 = B := by
    simp [obj, B]
  have hStar_le_B : obj rhoStar ≤ B := by
    have h0K : (0 : ι → ℝ) ∈ K := by
      refine ⟨fun k ↦ ?_, h0_comp⟩
      simp only [Pi.zero_apply]
      constructor <;> linarith
    exact (hminK h0K).trans_eq hobj0
  have hmin_all : ∀ rho : ι → ℝ, IsMonotoneCompatible Ltilde rSample rho →
      obj rhoStar ≤ obj rho := by
    intro rho hcomp
    by_cases hmemBox : ∀ k : ι, -2 * B ≤ rho k ∧ rho k ≤ 2 * B
    · exact hminK ⟨hmemBox, hcomp⟩
    · push Not at hmemBox
      obtain ⟨k₀, hk₀⟩ := hmemBox
      have hk₀_gt : 2 * B < |rho k₀| := by
        by_cases hleft : -2 * B ≤ rho k₀
        · have hright : 2 * B < rho k₀ := hk₀ hleft
          exact hright.trans_le (le_abs_self _)
        · have hleft' : rho k₀ < -2 * B := not_le.mp hleft
          have hneg : 2 * B < -rho k₀ := by linarith
          exact hneg.trans_le (neg_le_abs _)
      have hy_le_B : |ySample k₀| ≤ B :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (ySample k)) (Finset.mem_univ k₀)
      have hterm_gt : B < |rho k₀ - ySample k₀| := by
        have htri : |rho k₀| ≤ |rho k₀ - ySample k₀| + |ySample k₀| := by
          have := abs_add_le (rho k₀ - ySample k₀) (ySample k₀)
          simpa using this
        linarith
      have hsum_ge : |rho k₀ - ySample k₀| ≤ obj rho :=
        Finset.single_le_sum (fun k _ ↦ abs_nonneg (rho k - ySample k)) (Finset.mem_univ k₀)
      exact (hStar_le_B.trans hterm_gt.le).trans hsum_ge
  obtain ⟨qPlus, qMinus, hfeas, hrec, hsum_eq⟩ :=
    (exists_isSmoothingLPFeasible_and_l1_eq hL rSample ySample).2 rhoStar hrhoStarK.2
  have htight' : ∑ k : ι, (qPlus k + qMinus k) =
      ∑ k : ι, |(ySample k + (qPlus k - qMinus k)) - ySample k| := by
    simpa [hrec] using hsum_eq
  have hminL1' : ∀ rho : ι → ℝ, IsMonotoneCompatible Ltilde rSample rho →
      ∑ k : ι, |(ySample k + (qPlus k - qMinus k)) - ySample k| ≤
        ∑ k : ι, |rho k - ySample k| := by
    intro rho hcomp
    simpa [hrec, obj] using hmin_all rho hcomp
  have hLP := (smoothingLP_minimizer_iff_l1_minimizer hL rSample ySample qPlus qMinus).mpr
    ⟨hfeas, htight', hminL1'⟩
  exact ⟨rhoStar, qPlus, qMinus, hrhoStarK.2, hrec, hfeas, hsum_eq, hmin_all, hLP.2⟩

/-! ### On-Demand Predictor (Algorithm 1) -/

/-- On-demand predictor applied to smoothed compatible samples `D^com = {(r^k, ρ̃^k)}` and
Lipschitz estimates `Ltilde : Fin M → ℝ`. -/
noncomputable def algorithmOnePredictor {N M : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (Ltilde : Fin M → ℝ) (rSample : ι → (Fin N → ℝ)) (rhoTilde : ι → (Fin M → ℝ)) :
    (Fin N → ℝ) → (Fin M → ℝ) :=
  centralInterpolant Ltilde rSample rhoTilde

/-- The on-demand predictor produces a `LIMF` map on `X` that interpolates the smoothed dataset
`D^com` whenever each component `i` satisfies `IsMonotoneCompatible`. -/
theorem algorithmOnePredictor_isLIMF_and_interpolates {N M : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (X : Set (Fin N → ℝ))
    {Ltilde : Fin M → ℝ} (hL : ∀ i, 0 ≤ Ltilde i)
    (rSample : ι → (Fin N → ℝ)) (rhoTilde : ι → (Fin M → ℝ))
    (hcomp : ∀ i : Fin M, IsMonotoneCompatible (Ltilde i) rSample (fun k ↦ rhoTilde k i)) :
    IsLIMF X Ltilde (algorithmOnePredictor Ltilde rSample rhoTilde) ∧
      ∀ k : ι, algorithmOnePredictor Ltilde rSample rhoTilde (rSample k) = rhoTilde k := by
  refine ⟨centralInterpolant_isLIMF X hL rSample rhoTilde, fun j ↦ ?_⟩
  ext i
  obtain ⟨f_i, hmono_i, hlip_i, hinterp_i⟩ :=
    (isMonotoneCompatible_iff_exists_interpolant (hL i) rSample (fun k ↦ rhoTilde k i)).mp
      (hcomp i)
  let Lvec : Fin 1 → ℝ := fun _ ↦ Ltilde i
  let rhoVec : ι → (Fin 1 → ℝ) := fun k _ ↦ rhoTilde k i
  let fStar : (Fin N → ℝ) → (Fin 1 → ℝ) := fun r _ ↦ f_i r
  have hmono_vec : IsMonotoneOnSet Set.univ fStar := by
    rw [isMonotoneOnSet_def]
    intro x _ y _ hxy _
    exact hmono_i x y hxy
  have hlip_vec : IsVecLipschitzOnSet Set.univ Lvec fStar := by
    rw [isVecLipschitzOnSet_def]
    exact ⟨fun _ ↦ hL i, fun _ x _ y _ ↦ hlip_i x y⟩
  have hinterp_vec : ∀ k, fStar (rSample k) = rhoVec k := by
    intro k
    ext _
    exact hinterp_i k
  have hci := congr_fun
    (centralInterpolant_interpolates
      (X := Set.univ) (fun _ _ _ _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
      hmono_vec hlip_vec hinterp_vec j) 0
  simpa only [algorithmOnePredictor, centralInterpolant_apply, centralLowerBound_apply,
    centralUpperBound_apply, Lvec, rhoVec] using hci

end Papers.arxiv_2103_11467
