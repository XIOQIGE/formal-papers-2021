module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.AlternatingLeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.MixedSobolev
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator
public import Papers.arxiv_2104_06108.TensorTrainAnsatz

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mixed-Canonical TT Orthogonality, Mixed-$H^2$ Regularized Loss, and ALS Sweeps

Formalizes Section 6 (`\label{fig:ALS}`, `main.tex:815–870`) of Oster,
Sallandt, and Schneider (`arXiv:2104.06108`) under standard Lean axioms:
* Site-`p` mixed-canonical form (`IsMixedCanonicalAt`) built directly on
  `TensorTrain.TTDecomposition.IsLeftCanonicalAt` and `IsRightCanonicalAt`, with exact Frobenius
  Parseval identity `sum_eval_sq_updateCore_of_isMixedCanonicalAt` via `Operator.lean` block
  matricizations.
* Exact unsquared mixed-$H^2([a, b]^d)$ regularized empirical regression loss
  `mixedH2RegularizedLoss` (`\eqref{eq:regularizer}`, `main.tex:863`), single-core subproblem
  `alsUnsquaredCoreObjective` with global minimizers `alsUnsquaredOptimalCore` and single-core
  update `alsUnsquaredStep`, plus squared-Frobenius bridge `mixedH2SqRegularizedLoss`
  (`main.tex:866`) to `TensorTrain.fttCoreObjective` and `TensorTrain.fttEmpiricalRisk`.
* Thin isometric matrix QR factorization `thinMatrixQR`, gauge-preserving mixed-canonical center
  shifts (`shiftCenterRight`, `shiftCenterLeft`, `recenterToZero`, `recenterToLast`), canonical
  forward and symmetric ALS sweeps (`alsCanonicalForwardPass`, `alsCanonicalForwardSweep`,
  `alsCanonicalBackwardPass`, `alsCanonicalSymmetricSweep`) with genuine `d ≥ 1` monotonicity and
  iterated `Antitone` decay of `mixedH2RegularizedLoss`, and sweep-residual adaptive penalty
  `alsNextPenaltyOfSweep`.

## Source correspondence (`main.tex`)

* `\label{fig:ALS}`, `\label{eq:regularizer}` (lines 815–870): `IsMixedCanonicalAt`,
  `sum_eval_sq_updateCore_of_isMixedCanonicalAt`, `mixedH2RegularizedLoss`,
  `mixedH2RegularizedLoss_eq_sum_eval_sq`, `alsUnsquaredCoreObjective`,
  `mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective`,
  `exists_minimizer_alsUnsquaredCoreObjective`, `alsUnsquaredOptimalCore`, `alsUnsquaredStep`,
  `mixedH2RegularizedLoss_alsUnsquaredStep_le_of_isMixedCanonicalAt`, `mixedH2SqRegularizedLoss`,
  `mixedH2SqRegularizedLoss_eq_fttEmpiricalRisk_of_orthonormal`,
  `mixedH2SqRegularizedLoss_updateCore_eq_fttCoreObjective`, `thinMatrixQR`, `shiftCenterRight`,
  `shiftCenterLeft`, `recenterToZero`, `recenterToLast`, `alsCanonicalForwardSweep`,
  `alsCanonicalSymmetricSweep`, `antitone_mixedH2RegularizedLoss_iterate_alsCanonicalForwardSweep`,
  `antitone_mixedH2RegularizedLoss_iterate_alsCanonicalSymmetricSweep`, `alsForwardSweep`,
  `alsNextPenalty`, `alsNextPenaltyOfSweep`.
-/

public section

namespace Papers.arxiv_2104_06108

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### 1. Mixed-Canonical TT Orthogonality and Parseval Identity -/

section MixedCanonicalParseval

/-- Site-`p` mixed-canonical TT form: unit boundary ranks `r 0 = r (Fin.last d) = 1`, all cores
strictly left of `p` left-canonical, and all cores strictly right of `p` right-canonical. -/
def IsMixedCanonicalAt {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) : Prop :=
  r 0 = 1 ∧ r (Fin.last d) = 1 ∧
    (∀ q : Fin d, q.1 < p.1 → H.IsLeftCanonicalAt q) ∧
    (∀ q : Fin d, p.1 < q.1 → H.IsRightCanonicalAt q)

/-- Definitional unfolding of `IsMixedCanonicalAt`. -/
theorem isMixedCanonicalAt_def {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    IsMixedCanonicalAt H p = (r 0 = 1 ∧ r (Fin.last d) = 1 ∧
      (∀ q : Fin d, q.1 < p.1 → H.IsLeftCanonicalAt q) ∧
      (∀ q : Fin d, p.1 < q.1 → H.IsRightCanonicalAt q)) := by rfl

@[simp, grind =]
theorem isMixedCanonicalAt_iff {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    IsMixedCanonicalAt H p ↔ r 0 = 1 ∧ r (Fin.last d) = 1 ∧
      (∀ q : Fin d, q.1 < p.1 → H.IsLeftCanonicalAt q) ∧
      (∀ q : Fin d, p.1 < q.1 → H.IsRightCanonicalAt q) := Iff.rfl

private lemma isLeftCanonicalAt_congr {d m : ℕ} {r : Fin (d + 1) → ℕ}
    {T₁ T₂ : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ} {q : Fin d}
    (h : T₁.cores q = T₂.cores q) : T₁.IsLeftCanonicalAt q ↔ T₂.IsLeftCanonicalAt q := by
  have hs : T₁.slice q = T₂.slice q := funext fun s ↦ by
    ext α β; simp [TensorTrain.TTDecomposition.slice_apply, h]
  simp only [TensorTrain.TTDecomposition.isLeftCanonicalAt_iff, hs]

private lemma isRightCanonicalAt_congr {d m : ℕ} {r : Fin (d + 1) → ℕ}
    {T₁ T₂ : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ} {q : Fin d}
    (h : T₁.cores q = T₂.cores q) : T₁.IsRightCanonicalAt q ↔ T₂.IsRightCanonicalAt q := by
  have hs : T₁.slice q = T₂.slice q := funext fun s ↦ by
    ext α β; simp [TensorTrain.TTDecomposition.slice_apply, h]
  simp only [TensorTrain.TTDecomposition.isRightCanonicalAt_iff, hs]

/-- Updating the active core `p` preserves site-`p` mixed-canonicality. -/
theorem isMixedCanonicalAt_updateCore {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    IsMixedCanonicalAt H p → IsMixedCanonicalAt (TensorTrain.updateCore H p C) p := by
  rintro ⟨hr0, hrd, hleft, hright⟩
  have hne : ∀ {q : Fin d}, q ≠ p → (TensorTrain.updateCore H p C).cores q = H.cores q :=
    fun hq ↦ funext fun α ↦ funext fun s ↦ funext fun β ↦
      TensorTrain.updateCore_cores_of_ne H hq C α s β
  exact ⟨hr0, hrd, fun q hq ↦ (isLeftCanonicalAt_congr (hne (by rintro rfl; omega))).mpr
    (hleft q hq), fun q hq ↦ (isRightCanonicalAt_congr (hne (by rintro rfl; omega))).mpr
    (hright q hq)⟩

/-- Under `IsMixedCanonicalAt H p`, replacing core `p` by `C` gives an exact Parseval identity:
the full evaluated tensor squared Frobenius norm `∑ i, ((updateCore H p C).eval i) ^ 2` equals the
single active core squared Frobenius norm `∑ α, ∑ s, ∑ β, (C α s β) ^ 2`. -/
theorem sum_eval_sq_updateCore_of_isMixedCanonicalAt {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (hcanon : IsMixedCanonicalAt H p)
    (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    (∑ i : Fin d → Fin m, ((TensorTrain.updateCore H p C).eval i) ^ 2) =
      ∑ α : Fin (r p.castSucc), ∑ s : Fin m, ∑ β : Fin (r p.succ), (C α s β) ^ 2 := by
  classical
  let T := TensorTrain.updateCore H p C
  obtain ⟨hr0, hrd, hleft, hright⟩ := isMixedCanonicalAt_updateCore H p C hcanon
  let L := T.leftBlockMat p.1 p.2.le
  let R := T.rightBlockMat (p.1 + 1) p.2
  have hL : Lᵀ * L = 1 := T.transpose_leftBlockMat_mul_self p.1 p.2.le hr0 hleft
  have hR : R * Rᵀ = 1 := T.rightBlockMat_mul_transpose_self (p.1 + 1) p.2 hrd hright
  let e : ((q : {q : Fin d // q.1 < p.1}) → Fin m) × Fin m ×
        ((q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin m) ≃ (Fin d → Fin m) :=
    { toFun := fun ⟨u, s, v⟩ q ↦
        if hlt : q.1 < p.1 then u ⟨q, hlt⟩ else if hgt : p.1 + 1 ≤ q.1 then v ⟨q, hgt⟩ else s
      invFun := fun i ↦ (fun q ↦ i q.1, i p, fun q ↦ i q.1)
      left_inv := fun ⟨u, s, v⟩ ↦ Prod.ext (funext fun ⟨q, hq⟩ ↦ by dsimp; rw [dite_eq_left hq])
        (Prod.ext (by dsimp; rw [dite_eq_right (Nat.lt_irrefl _),
            dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self _))])
          (funext fun ⟨q, hq⟩ ↦ by dsimp; rw [dite_eq_right (by omega), dite_eq_left hq]))
      right_inv := fun i ↦ funext fun q ↦ by
        dsimp; split_ifs <;> [rfl; rfl; exact congr_arg i (Fin.ext (by omega))] }
  have heval_usv : ∀ (u : (q : {q : Fin d // q.1 < p.1}) → Fin m) (s : Fin m)
      (v : (q : {q : Fin d // p.1 + 1 ≤ q.1}) → Fin m),
      T.eval (e (u, s, v)) = (L * T.slice p s * R) u v := fun u s v ↦ by
    let u' : (q : {q : Fin d // q.1 < p.1 + 1}) → Fin m := fun q ↦
      if hlt : q.1.1 < p.1 then u ⟨q.1, hlt⟩ else s
    have hidx : TensorTrain.spliceIdx (p.1 + 1) u' v = e (u, s, v) := by
      funext q
      by_cases h1 : q.1 < p.1
      · rw [TensorTrain.spliceIdx_of_lt _ _ (Nat.lt_succ_of_lt h1)]
        dsimp only [u']; simp only [e, Equiv.coe_fn_mk]
        rw [dite_eq_left h1, dite_eq_left h1]
      · by_cases h2 : p.1 + 1 ≤ q.1
        · rw [TensorTrain.spliceIdx_of_ge _ _ h2]
          simp only [e, Equiv.coe_fn_mk]; rw [dite_eq_right h1, dite_eq_left h2]
        · have hlt : q.1 < p.1 + 1 := by omega
          rw [TensorTrain.spliceIdx_of_lt _ _ hlt]
          dsimp only [u']; simp only [e, Equiv.coe_fn_mk]
          rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h2]
    have hu' : (fun q : {q : Fin d // q.1 < p.1} ↦ u' ⟨q.1, Nat.lt_succ_of_lt q.2⟩) = u :=
      funext fun ⟨q, hq⟩ ↦ by dsimp [u']; rw [dite_eq_left hq]
    have hs' : u' ⟨p, Nat.lt_succ_self p.1⟩ = s := by
      dsimp [u']; rw [dite_eq_right (Nat.lt_irrefl _)]
    have hstep : T.prefixSubMat (p.1 + 1) p.2 u' =
        T.prefixSubMat p.1 p.2.le (fun q ↦ u' ⟨q.1, Nat.lt_succ_of_lt q.2⟩) *
          T.slice p (u' ⟨p, Nat.lt_succ_self p.1⟩) := rfl
    have hleft_row : ∀ β, T.leftBlockMat (p.1 + 1) p.2 u' β = (L * T.slice p s) u β := fun β ↦ by
      rw [TensorTrain.TTDecomposition.leftBlockMat_apply, hstep, hu', hs',
        Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp only [L]; rw [TensorTrain.TTDecomposition.leftBlockMat_apply]
    rw [← hidx, ← TensorTrain.prefixUnfolding_apply T.eval (p.1 + 1) u' v,
      T.prefixUnfolding_eval_eq_leftBlockMat_mul_rightBlockMat (p.1 + 1) p.2,
      Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hleft_row β]
  change (∑ i : Fin d → Fin m, (T.eval i) ^ 2) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, heval_usv]
  rw [Finset.sum_comm]
  calc ∑ s : Fin m, ∑ u, ∑ v, ((L * T.slice p s * R) u v) ^ 2
      = ∑ s : Fin m, ∑ α, ∑ β, (T.slice p s α β) ^ 2 :=
        Finset.sum_congr rfl fun s _ ↦ TensorTrain.sum_sq_mul_center_mul_eq hL hR (T.slice p s)
    _ = ∑ α : Fin (r p.castSucc), ∑ s : Fin m, ∑ β : Fin (r p.succ), (C α s β) ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [TensorTrain.TTDecomposition.slice_apply]
        simp only [T, TensorTrain.updateCore_cores_self]; rfl

end MixedCanonicalParseval

/-! ### 2. Mixed-$H^2([a, b]^d)$ Regularized Loss, Single-Core Subproblems, and Bridges -/

section MixedSobolevALS

variable {d m J : ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]

/-- Exact mixed-$H^2([a, b]^d)$ regularized empirical regression objective
(`\label{eq:regularizer}`, `main.tex:863`):
`(1 / J) * ∑ j, (v(x_j) - \tilde v(x_j))^2 + δReg * ‖v‖_{H^2_{mix}([a, b]^d)}`. -/
noncomputable def mixedH2RegularizedLoss (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) : ℝ :=
  (1 / (J : ℝ)) * (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
    δReg * Real.sqrt (MixedBox.mixedH2NormSq a b (TensorTrain.fttEval (fun _ ↦ Φ) H))

/-- Function-level unfolding of `mixedH2RegularizedLoss`. -/
theorem mixedH2RegularizedLoss_def (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ) :
    mixedH2RegularizedLoss (r := r) a b Φ samples targets δReg = fun H ↦ (1 / (J : ℝ)) *
        (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
      δReg * Real.sqrt (MixedBox.mixedH2NormSq a b (TensorTrain.fttEval (fun _ ↦ Φ) H)) := by rfl

@[simp, grind =]
theorem mixedH2RegularizedLoss_apply (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    mixedH2RegularizedLoss a b Φ samples targets δReg H = (1 / (J : ℝ)) *
        (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
      δReg * Real.sqrt (MixedBox.mixedH2NormSq a b (TensorTrain.fttEval (fun _ ↦ Φ) H)) := by rfl

/-- Nonnegativity of `mixedH2RegularizedLoss` whenever `0 ≤ δReg`. -/
theorem mixedH2RegularizedLoss_nonneg (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 ≤ δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    0 ≤ mixedH2RegularizedLoss a b Φ samples targets δReg H :=
  add_nonneg (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg J))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hδ (Real.sqrt_nonneg _))

/-- Parseval identity for `mixedH2RegularizedLoss` under an $H^2([a, b])$-orthonormal basis `Φ`. -/
theorem mixedH2RegularizedLoss_eq_sum_eval_sq {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    mixedH2RegularizedLoss a b Φ samples targets δReg H = (1 / (J : ℝ)) *
        (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
      δReg * Real.sqrt (∑ i : Fin d → Fin m, (H.eval i) ^ 2) := by
  rw [mixedH2RegularizedLoss_apply,
    TensorTrain.mixedH2NormSq_fttEval_eq_sum_eval_sq (fun _ ↦ hΦ) H]

/-- Single-core subproblem objective for the exact unsquared `\eqref{eq:regularizer}` loss at
active mode `p`. -/
noncomputable def alsUnsquaredCoreObjective (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) : ℝ :=
  (1 / (J : ℝ)) * (∑ j : Fin J, ((∑ α, ∑ s, ∑ β, C α s β *
      TensorTrain.fttCoreFeature (fun _ ↦ Φ) H p (samples j) α s β) - targets j) ^ 2) +
    δReg * Real.sqrt (∑ α, ∑ s, ∑ β, (C α s β) ^ 2)

/-- Function-level unfolding of `alsUnsquaredCoreObjective`. -/
theorem alsUnsquaredCoreObjective_def (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (p : Fin d) : alsUnsquaredCoreObjective Φ samples targets δReg H p = fun C ↦ (1 / (J : ℝ)) *
      (∑ j : Fin J, ((∑ α, ∑ s, ∑ β, C α s β *
        TensorTrain.fttCoreFeature (fun _ ↦ Φ) H p (samples j) α s β) - targets j) ^ 2) +
      δReg * Real.sqrt (∑ α, ∑ s, ∑ β, (C α s β) ^ 2) := by rfl

@[simp, grind =]
theorem alsUnsquaredCoreObjective_apply (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (p : Fin d) (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    alsUnsquaredCoreObjective Φ samples targets δReg H p C = (1 / (J : ℝ)) * (∑ j : Fin J,
      ((∑ α, ∑ s, ∑ β, C α s β *
          TensorTrain.fttCoreFeature (fun _ ↦ Φ) H p (samples j) α s β) - targets j) ^ 2) +
        δReg * Real.sqrt (∑ α, ∑ s, ∑ β, (C α s β) ^ 2) := by rfl

/-- Under `MixedBox.IsH2OrthonormalOn a b Φ` and `IsMixedCanonicalAt H p`, the single-core
`mixedH2RegularizedLoss` subproblem equals `alsUnsquaredCoreObjective`. -/
theorem mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective {a b : ℝ}
    {Φ : Fin m → ℝ → ℝ} (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (p : Fin d) (hcanon : IsMixedCanonicalAt H p)
    (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    mixedH2RegularizedLoss a b Φ samples targets δReg (TensorTrain.updateCore H p C) =
      alsUnsquaredCoreObjective Φ samples targets δReg H p C := by
  rw [mixedH2RegularizedLoss_eq_sum_eval_sq hΦ, alsUnsquaredCoreObjective_apply,
    sum_eval_sq_updateCore_of_isMixedCanonicalAt H p hcanon C]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorTrain.fttEval_updateCore]

/-- Existence of a global minimizer of `alsUnsquaredCoreObjective` whenever `0 < δReg`. -/
theorem exists_minimizer_alsUnsquaredCoreObjective (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    ∃ C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ,
      ∀ C', alsUnsquaredCoreObjective Φ samples targets δReg H p C ≤
        alsUnsquaredCoreObjective Φ samples targets δReg H p C' := by
  let E := Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ
  let g : E → ℝ := alsUnsquaredCoreObjective Φ samples targets δReg H p
  have hcont : Continuous g := by simp only [g, alsUnsquaredCoreObjective_def]; fun_prop
  let M : ℝ := g 0; let R₀ : ℝ := max 1 (M / δReg + 1)
  have hR0 : 0 ≤ R₀ := le_trans zero_le_one (le_max_left 1 (M / δReg + 1))
  have hMR : M < δReg * R₀ := by
    have hmul : M + δReg ≤ δReg * R₀ := by
      have hne : δReg ≠ 0 := hδ.ne'
      calc M + δReg = δReg * (M / δReg + 1) := by field_simp [hne]
        _ ≤ δReg * R₀ := (mul_le_mul_iff_right₀ hδ).mpr (le_max_right 1 (M / δReg + 1))
    linarith
  obtain ⟨C₀, _, hC₀_min⟩ := (isCompact_closedBall (0 : E) R₀).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR0⟩ hcont.continuousOn
  refine ⟨C₀, fun C' ↦ ?_⟩
  by_cases hmem : C' ∈ Metric.closedBall (0 : E) R₀
  · exact hC₀_min hmem
  · have hnorm : ¬ ‖C'‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hex : ∃ α s β, R₀ < |C' α s β| := by
      by_contra hall; push Not at hall; apply hnorm
      exact (pi_norm_le_iff_of_nonneg hR0).mpr fun α ↦ (pi_norm_le_iff_of_nonneg hR0).mpr fun s ↦
        (pi_norm_le_iff_of_nonneg hR0).mpr fun β ↦ by simpa [Real.norm_eq_abs] using hall α s β
    obtain ⟨α₀, s₀, β₀, hgt⟩ := hex
    have hle_sum : (C' α₀ s₀ β₀) ^ 2 ≤ ∑ α, ∑ s, ∑ β, (C' α s β) ^ 2 :=
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β₀)).trans
        ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ s₀)).trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg
            fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α₀)))
    have hδ_gt : δReg * R₀ < δReg * Real.sqrt (∑ α, ∑ s, ∑ β, (C' α s β) ^ 2) :=
      mul_lt_mul_of_pos_left (hgt.trans_le ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt hle_sum))) hδ
    have hres_nn : 0 ≤ (1 / (J : ℝ)) * (∑ j : Fin J, ((∑ α, ∑ s, ∑ β, C' α s β *
        TensorTrain.fttCoreFeature (fun _ ↦ Φ) H p (samples j) α s β) - targets j) ^ 2) :=
      mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg J)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hgC' : M < g C' := by rw [show g C' = _ from alsUnsquaredCoreObjective_apply ..]; linarith
    exact (hC₀_min (Metric.mem_closedBall_self hR0)).trans hgC'.le

/-- Canonical global minimizer of `alsUnsquaredCoreObjective` at mode `p` (`0 < δReg`). -/
noncomputable def alsUnsquaredOptimalCore (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ :=
  Classical.choose (exists_minimizer_alsUnsquaredCoreObjective Φ samples targets hδ H p)

/-- Function-level unfolding of `alsUnsquaredOptimalCore`. -/
theorem alsUnsquaredOptimalCore_def (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    alsUnsquaredOptimalCore Φ samples targets hδ H p = Classical.choose
      (exists_minimizer_alsUnsquaredCoreObjective Φ samples targets hδ H p) := by rfl

@[grind =]
theorem alsUnsquaredOptimalCore_apply (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (α : Fin (r p.castSucc)) (s : Fin m) (β : Fin (r p.succ)) :
    alsUnsquaredOptimalCore Φ samples targets hδ H p α s β = Classical.choose
      (exists_minimizer_alsUnsquaredCoreObjective Φ samples targets hδ H p) α s β := by rfl

/-- Optimality specification of `alsUnsquaredOptimalCore`. -/
theorem alsUnsquaredOptimalCore_le (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (C' : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    alsUnsquaredCoreObjective Φ samples targets δReg H p
        (alsUnsquaredOptimalCore Φ samples targets hδ H p) ≤
      alsUnsquaredCoreObjective Φ samples targets δReg H p C' :=
  Classical.choose_spec (exists_minimizer_alsUnsquaredCoreObjective Φ samples targets hδ H p) C'

/-- Single-core ALS step updating core `p` of `H` to `alsUnsquaredOptimalCore`. -/
noncomputable def alsUnsquaredStep (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  TensorTrain.updateCore H p (alsUnsquaredOptimalCore Φ samples targets hδ H p)

/-- Function-level unfolding of `alsUnsquaredStep`. -/
theorem alsUnsquaredStep_def (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg) :
    alsUnsquaredStep (r := r) Φ samples targets hδ = fun H p ↦
      TensorTrain.updateCore H p (alsUnsquaredOptimalCore Φ samples targets hδ H p) := by rfl

@[simp, grind =]
theorem alsUnsquaredStep_apply (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    alsUnsquaredStep Φ samples targets hδ H p =
      TensorTrain.updateCore H p (alsUnsquaredOptimalCore Φ samples targets hδ H p) := by rfl

/-- `alsUnsquaredStep` preserves site-`p` mixed-canonicality. -/
theorem isMixedCanonicalAt_alsUnsquaredStep (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    IsMixedCanonicalAt H p → IsMixedCanonicalAt (alsUnsquaredStep Φ samples targets hδ H p) p :=
  isMixedCanonicalAt_updateCore H p _

/-- Single-core monotonicity of `mixedH2RegularizedLoss` under `alsUnsquaredStep` when `H` is
site-`p` mixed-canonical. -/
theorem mixedH2RegularizedLoss_alsUnsquaredStep_le_of_isMixedCanonicalAt {a b : ℝ}
    {Φ : Fin m → ℝ → ℝ} (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (hcanon : IsMixedCanonicalAt H p) :
    mixedH2RegularizedLoss a b Φ samples targets δReg
        (alsUnsquaredStep Φ samples targets hδ H p) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  rw [alsUnsquaredStep_apply,
    mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective hΦ _ _ _ _ p hcanon]
  conv_rhs => rw [← TensorTrain.updateCore_self H p,
    mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective hΦ _ _ _ _ p hcanon]
  exact alsUnsquaredOptimalCore_le Φ samples targets hδ H p (H.cores p)

/-- Strict improvement of `mixedH2RegularizedLoss` under `alsUnsquaredStep` when a candidate core
`C` strictly beats `H.cores p`. -/
theorem mixedH2RegularizedLoss_alsUnsquaredStep_lt_of_lt {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (hcanon : IsMixedCanonicalAt H p) {C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ}
    (hlt : mixedH2RegularizedLoss a b Φ samples targets δReg (TensorTrain.updateCore H p C) <
      mixedH2RegularizedLoss a b Φ samples targets δReg H) :
    mixedH2RegularizedLoss a b Φ samples targets δReg
        (alsUnsquaredStep Φ samples targets hδ H p) <
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  refine lt_of_le_of_lt ?_ hlt
  rw [alsUnsquaredStep_apply,
    mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective hΦ _ _ _ _ p hcanon,
    mixedH2RegularizedLoss_updateCore_eq_alsUnsquaredCoreObjective hΦ _ _ _ _ p hcanon]
  exact alsUnsquaredOptimalCore_le Φ samples targets hδ H p C

/-- Squared mixed-$H^2([a, b]^d)$ Parseval-Frobenius regularized loss (`main.tex:866`, in the
unnormalized least-squares convention matching `TensorTrain.fttEmpiricalRisk`). -/
noncomputable def mixedH2SqRegularizedLoss (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) : ℝ :=
  (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
    δReg * MixedBox.mixedH2NormSq a b (TensorTrain.fttEval (fun _ ↦ Φ) H)

/-- Function-level unfolding of `mixedH2SqRegularizedLoss`. -/
theorem mixedH2SqRegularizedLoss_def (a b : ℝ) (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) :
    mixedH2SqRegularizedLoss (r := r) a b Φ samples targets δReg = fun H ↦
      (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
        δReg * MixedBox.mixedH2NormSq a b (TensorTrain.fttEval (fun _ ↦ Φ) H) := by rfl

@[simp, grind =]
theorem mixedH2SqRegularizedLoss_apply (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    mixedH2SqRegularizedLoss a b Φ samples targets δReg H =
      (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
        δReg * MixedBox.mixedH2NormSq a b (TensorTrain.fttEval (fun _ ↦ Φ) H) := by rfl

/-- Parseval identity for `mixedH2SqRegularizedLoss` under an $H^2([a, b])$-orthonormal basis `Φ`.
-/
theorem mixedH2SqRegularizedLoss_eq_sum_eval_sq {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    mixedH2SqRegularizedLoss a b Φ samples targets δReg H =
      (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) +
        δReg * ∑ i : Fin d → Fin m, (H.eval i) ^ 2 := by
  rw [mixedH2SqRegularizedLoss_apply,
    TensorTrain.mixedH2NormSq_fttEval_eq_sum_eval_sq (fun _ ↦ hΦ) H]

/-- Under `MixedBox.IsH2OrthonormalOn a b Φ` and `IsMixedCanonicalAt H p`, the single-core
`mixedH2SqRegularizedLoss` subproblem equals `TensorTrain.fttCoreObjective`. -/
theorem mixedH2SqRegularizedLoss_updateCore_eq_fttCoreObjective {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (p : Fin d) (hcanon : IsMixedCanonicalAt H p)
    (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    mixedH2SqRegularizedLoss a b Φ samples targets δReg (TensorTrain.updateCore H p C) =
      TensorTrain.fttCoreObjective (fun _ ↦ Φ) samples targets δReg H p C := by
  rw [mixedH2SqRegularizedLoss_eq_sum_eval_sq hΦ, TensorTrain.fttCoreObjective_apply,
    sum_eval_sq_updateCore_of_isMixedCanonicalAt H p hcanon C]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorTrain.fttEval_updateCore]

/-- Exact relationship between `mixedH2SqRegularizedLoss` and `TensorTrain.fttEmpiricalRisk` at
any site-`p` mixed-canonical TT decomposition: they differ solely by the `C`-independent penalty of
inactive orthogonal cores `q ≠ p`. -/
theorem mixedH2SqRegularizedLoss_updateCore_add_inactive_eq_fttEmpiricalRisk {a b : ℝ}
    {Φ : Fin m → ℝ → ℝ} (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (δReg : ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (p : Fin d) (hcanon : IsMixedCanonicalAt H p)
    (C : Fin (r p.castSucc) → Fin m → Fin (r p.succ) → ℝ) :
    mixedH2SqRegularizedLoss a b Φ samples targets δReg (TensorTrain.updateCore H p C) +
        δReg * ∑ q ∈ Finset.univ.erase p, ∑ α, ∑ s, ∑ β, (H.cores q α s β) ^ 2 =
      TensorTrain.fttEmpiricalRisk (fun _ ↦ Φ) samples targets δReg
        (TensorTrain.updateCore H p C) := by
  rw [mixedH2SqRegularizedLoss_updateCore_eq_fttCoreObjective hΦ _ _ _ _ p hcanon C,
    TensorTrain.fttEmpiricalRisk_updateCore_eq]

/-- A single-core quadratic ALS step monotonically decreases `mixedH2SqRegularizedLoss` whenever `H`
is site-`p` mixed-canonical. -/
theorem mixedH2SqRegularizedLoss_alsStep_le_of_isMixedCanonicalAt {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (hcanon : IsMixedCanonicalAt H p) :
    mixedH2SqRegularizedLoss a b Φ samples targets δReg
        (TensorTrain.alsStep (fun _ ↦ Φ) samples targets hδ H p) ≤
      mixedH2SqRegularizedLoss a b Φ samples targets δReg H := by
  rw [TensorTrain.alsStep_apply,
    mixedH2SqRegularizedLoss_updateCore_eq_fttCoreObjective hΦ _ _ _ _ p hcanon]
  conv_rhs => rw [← TensorTrain.updateCore_self H p,
    mixedH2SqRegularizedLoss_updateCore_eq_fttCoreObjective hΦ _ _ _ _ p hcanon]
  exact TensorTrain.alsOptimalCore_le (fun _ ↦ Φ) samples targets hδ H p (H.cores p)

/-- Left-to-right forward ALS sweep (`List.finRange d`, `main.tex:859–860`) in the squared
Frobenius-penalty convention (`TensorTrain.alsSweep`). -/
noncomputable def alsForwardSweep (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  TensorTrain.alsSweep (fun _ ↦ Φ) samples targets hδ (List.finRange d) H

/-- Function-level unfolding of `alsForwardSweep`. -/
theorem alsForwardSweep_def (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg) : alsForwardSweep (r := r) Φ samples
      targets hδ = TensorTrain.alsSweep (fun _ ↦ Φ) samples targets hδ (List.finRange d) := by rfl

@[simp, grind =]
theorem alsForwardSweep_apply (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) : alsForwardSweep Φ samples targets hδ H =
      TensorTrain.alsSweep (fun _ ↦ Φ) samples targets hδ (List.finRange d) H := by rfl

/-- Single forward ALS sweep monotonically decreases `TensorTrain.fttEmpiricalRisk`. -/
theorem fttEmpiricalRisk_alsForwardSweep_le (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.fttEmpiricalRisk (fun _ ↦ Φ) samples targets δReg
        (alsForwardSweep Φ samples targets hδ H) ≤
      TensorTrain.fttEmpiricalRisk (fun _ ↦ Φ) samples targets δReg H :=
  TensorTrain.fttEmpiricalRisk_alsSweep_le (fun _ ↦ Φ) samples targets hδ (List.finRange d) H

/-- Iterated forward ALS sweeps yield an `Antitone` sequence of regularized empirical risks. -/
theorem antitone_fttEmpiricalRisk_iterate_alsForwardSweep (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    Antitone (fun t : ℕ ↦ TensorTrain.fttEmpiricalRisk (fun _ ↦ Φ) samples targets δReg
      ((alsForwardSweep Φ samples targets hδ)^[t] H)) :=
  TensorTrain.antitone_fttEmpiricalRisk_iterate_alsSweep (fun _ ↦ Φ) samples targets hδ
    (List.finRange d) H

end MixedSobolevALS

/-- Exact `d = 1` equality between `mixedH2SqRegularizedLoss` and `TensorTrain.fttEmpiricalRisk`
when `Φ` is $H^2([a, b])$-orthonormal and `r 0 = r 1 = 1`. -/
theorem mixedH2SqRegularizedLoss_eq_fttEmpiricalRisk_of_orthonormal {m J : ℕ} {r : Fin 2 → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last 1))] {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (hr0 : r 0 = 1) (hr1 : r (Fin.last 1) = 1)
    (samples : Fin J → Fin 1 → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    (H : TensorTrain.TTDecomposition 1 (fun _ ↦ m) r ℝ) :
    mixedH2SqRegularizedLoss a b Φ samples targets δReg H =
      TensorTrain.fttEmpiricalRisk (fun _ ↦ Φ) samples targets δReg H := by
  have hcanon : IsMixedCanonicalAt H 0 :=
    ⟨hr0, hr1, fun q hq ↦ absurd hq (Nat.not_lt_zero _), fun q hq ↦ by omega⟩
  have hsum := sum_eval_sq_updateCore_of_isMixedCanonicalAt H 0 hcanon (H.cores 0)
  rw [TensorTrain.updateCore_self] at hsum
  rw [mixedH2SqRegularizedLoss_eq_sum_eval_sq hΦ, TensorTrain.fttEmpiricalRisk_apply, hsum]
  congr 2; rw [Fin.sum_univ_one]

/-! ### 3. Thin Isometric QR, Mixed-Canonical Center Shifting, and Canonical `d ≥ 1` ALS Sweeps -/

section CanonicalSweeps

private lemma thinMatrixQR_of_bases {ι : Type*} [Fintype ι] {N k kO : ℕ}
    (hkN : k ≤ N) (A : Matrix ι (Fin N) ℝ) (cols : Fin N → EuclideanSpace ℝ ι)
    (hcols : ∀ j i, (cols j).ofLp i = A i j) (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (hmem : ∀ j, cols j ∈ W) (bW : OrthonormalBasis (Fin k) ℝ W)
    (bO : OrthonormalBasis (Fin kO) ℝ Wᗮ) (hkO : ∀ a : Fin N, ¬ a.1 < k → a.1 - k < kO) :
    ∃ (Q : Matrix ι (Fin N) ℝ) (Rmat : Matrix (Fin N) (Fin N) ℝ), Qᵀ * Q = 1 ∧ A = Q * Rmat := by
  classical
  let E := EuclideanSpace ℝ ι
  let q : Fin N → E := fun a ↦
    if h : a.1 < k then (bW ⟨a.1, h⟩ : E) else (bO ⟨a.1 - k, hkO a h⟩ : E)
  have hq_orth : Orthonormal ℝ q := by
    rw [orthonormal_iff_ite]; intro a b
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · dsimp only [q]; rw [dite_eq_left ha, dite_eq_left hb, ← Submodule.coe_inner,
        (orthonormal_iff_ite.mp bW.orthonormal) ⟨a.1, ha⟩ ⟨b.1, hb⟩]
      congr 1; exact propext (by simp [Fin.ext_iff])
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      dsimp only [q]
      rw [dite_eq_left ha, dite_eq_right hb, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact Submodule.inner_right_of_mem_orthogonal (bW ⟨a.1, ha⟩).2 (bO ⟨b.1 - k, hkO b hb⟩).2
    · have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      dsimp only [q]
      rw [dite_eq_right ha, dite_eq_left hb, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact Submodule.inner_left_of_mem_orthogonal (bW ⟨b.1, hb⟩).2 (bO ⟨a.1 - k, hkO a ha⟩).2
    · dsimp only [q]; rw [dite_eq_right ha, dite_eq_right hb, ← Submodule.coe_inner,
        (orthonormal_iff_ite.mp bO.orthonormal) ⟨a.1 - k, hkO a ha⟩ ⟨b.1 - k, hkO b hb⟩]
      congr 1; exact propext (by simp [Fin.ext_iff]; omega)
  let Q : Matrix ι (Fin N) ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  let Rmat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a j ↦
    if h : a.1 < k then ⟪bW ⟨a.1, h⟩, ⟨cols j, hmem j⟩⟫_ℝ else 0
  refine ⟨Q, Rmat, ?_, ?_⟩
  · ext a b
    have hinner := (orthonormal_iff_ite.mp hq_orth) a b
    rw [PiLp.inner_apply] at hinner; rw [Matrix.mul_apply, Matrix.one_apply, ← hinner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Q, RCLike.inner_apply, starRingEnd_apply,
      star_trivial]
    exact mul_comm _ _
  · ext i j
    have hrepr := congr_arg (fun w : W ↦ (w : E).ofLp i) (bW.sum_repr' ⟨cols j, hmem j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrepr
    rw [← hcols j i, ← hrepr, Matrix.mul_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a.1 < k)]
    have hzero : (∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a.1 < k), Q i a * Rmat a j) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        simp only [Rmat, Matrix.of_apply]; rw [dite_eq_right (Finset.mem_filter.mp ha).2, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (c : Fin k) _ ↦ ⟨c.1, lt_of_lt_of_le c.2 hkN⟩)
      (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin N → ℕ) h))
      (fun a ha ↦ ⟨⟨a.1, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun c _ ↦ ?_
    simp only [Q, Rmat, Matrix.of_apply]; dsimp only [q]
    rw [dite_eq_left c.2, dite_eq_left c.2]; ring

/-- Thin isometric QR factorization for arbitrary (possibly rank-deficient) real matrices
`A : Matrix ι (Fin N) ℝ` with `N ≤ Fintype.card ι`: `A = Q * Rmat` with `Qᵀ * Q = 1`. -/
theorem thinMatrixQR {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : N ≤ Fintype.card ι) (A : Matrix ι (Fin N) ℝ) :
    ∃ (Q : Matrix ι (Fin N) ℝ) (Rmat : Matrix (Fin N) (Fin N) ℝ), Qᵀ * Q = 1 ∧ A = Q * Rmat := by
  classical
  let E := EuclideanSpace ℝ ι
  let cols : Fin N → E := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range cols)
  have hkN : Module.finrank ℝ W ≤ N := by
    have hle := (Fintype.linearCombination ℝ cols).finrank_range_le
    rwa [Fintype.range_linearCombination ℝ cols, Module.finrank_fin_fun] at hle
  have hdim : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = Fintype.card ι := by
    simpa [E, finrank_euclideanSpace] using Submodule.finrank_add_finrank_orthogonal W
  exact thinMatrixQR_of_bases hkN A cols (fun _ _ ↦ rfl) W
    (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) (stdOrthonormalBasis ℝ W)
    (stdOrthonormalBasis ℝ Wᗮ) fun a _ ↦ by have := a.2; omega

private lemma prefixMat_eq_of_cores_eq {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (T₁ T₂ : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (k : ℕ) (hk : k ≤ d)
    (hc : ∀ q : Fin d, q.1 < k → T₁.cores q = T₂.cores q) (i : Fin d → Fin m) :
    T₁.prefixMat k hk i = T₂.prefixMat k hk i := by
  induction k with
  | zero => rw [T₁.prefixMat_zero, T₂.prefixMat_zero]
  | succ k ih =>
    rw [T₁.prefixMat_succ, T₂.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) fun q hq ↦ hc q (Nat.lt_succ_of_lt hq)]
    congr 1; ext α β
    simp [TensorTrain.TTDecomposition.slice_apply, hc ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma suffixMat_eq_of_cores_eq {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (T₁ T₂ : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (k : ℕ) (hk : k ≤ d)
    (hc : ∀ q : Fin d, k ≤ q.1 → T₁.cores q = T₂.cores q) (i : Fin d → Fin m) :
    T₁.suffixMat k hk i = T₂.suffixMat k hk i := by
  generalize hgap : d - k = gap
  induction gap generalizing k with
  | zero => have hkd : k = d := by omega
            subst hkd; rw [T₁.suffixMat_last, T₂.suffixMat_last]
  | succ gap ih =>
    have hlt : k < d := by omega
    rw [T₁.suffixMat_eq_slice_mul k hlt, T₂.suffixMat_eq_slice_mul k hlt,
      ih (k + 1) hlt (fun q hq ↦ hc q (Nat.le_of_succ_le hq)) (by omega)]
    congr 1; ext α β; simp [TensorTrain.TTDecomposition.slice_apply, hc ⟨k, hlt⟩ le_rfl]

private lemma thinQR_coreLeft {rL m rR : ℕ} (hr : rR ≤ rL * m) (G : Fin rL → Fin m → Fin rR → ℝ) :
    ∃ (Q : Matrix (Fin rL × Fin m) (Fin rR) ℝ) (Rmat : Matrix (Fin rR) (Fin rR) ℝ),
      Qᵀ * Q = 1 ∧ TensorTrain.coreLeftMat G = Q * Rmat :=
  thinMatrixQR (by simpa [Fintype.card_prod] using hr) (TensorTrain.coreLeftMat G)

private noncomputable def leftQR_Q {rL m rR : ℕ} (hr : rR ≤ rL * m)
    (G : Fin rL → Fin m → Fin rR → ℝ) : Matrix (Fin rL × Fin m) (Fin rR) ℝ :=
  Classical.choose (thinQR_coreLeft hr G)

private noncomputable def leftQR_R {rL m rR : ℕ} (hr : rR ≤ rL * m)
    (G : Fin rL → Fin m → Fin rR → ℝ) : Matrix (Fin rR) (Fin rR) ℝ :=
  Classical.choose (Classical.choose_spec (thinQR_coreLeft hr G))

private lemma leftQR_spec {rL m rR : ℕ} (hr : rR ≤ rL * m) (G : Fin rL → Fin m → Fin rR → ℝ) :
    (leftQR_Q hr G)ᵀ * leftQR_Q hr G = 1 ∧
      TensorTrain.coreLeftMat G = leftQR_Q hr G * leftQR_R hr G :=
  Classical.choose_spec (Classical.choose_spec (thinQR_coreLeft hr G))

private lemma thinQR_coreRight {rL m rR : ℕ} (hr : rL ≤ m * rR) (G : Fin rL → Fin m → Fin rR → ℝ) :
    ∃ (Q : Matrix (Fin m × Fin rR) (Fin rL) ℝ) (Rmat : Matrix (Fin rL) (Fin rL) ℝ),
      Qᵀ * Q = 1 ∧ (TensorTrain.coreRightMat G)ᵀ = Q * Rmat :=
  thinMatrixQR (by simpa [Fintype.card_prod] using hr) (TensorTrain.coreRightMat G)ᵀ

private noncomputable def rightQR_Q {rL m rR : ℕ} (hr : rL ≤ m * rR)
    (G : Fin rL → Fin m → Fin rR → ℝ) : Matrix (Fin m × Fin rR) (Fin rL) ℝ :=
  Classical.choose (thinQR_coreRight hr G)

private noncomputable def rightQR_R {rL m rR : ℕ} (hr : rL ≤ m * rR)
    (G : Fin rL → Fin m → Fin rR → ℝ) : Matrix (Fin rL) (Fin rL) ℝ :=
  Classical.choose (Classical.choose_spec (thinQR_coreRight hr G))

private lemma rightQR_spec {rL m rR : ℕ} (hr : rL ≤ m * rR) (G : Fin rL → Fin m → Fin rR → ℝ) :
    (rightQR_Q hr G)ᵀ * rightQR_Q hr G = 1 ∧
      (TensorTrain.coreRightMat G)ᵀ = rightQR_Q hr G * rightQR_R hr G :=
  Classical.choose_spec (Classical.choose_spec (thinQR_coreRight hr G))

/-- Rightward mixed-canonical center shift (`p → p + 1` for `p.1 + 1 < d`) via thin isometric QR
of `coreLeftMat (H.cores p)`, absorbing `Rmat` left into core `p + 1`. -/
noncomputable def shiftCenterRight {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : p.1 + 1 < d)
    (hr : r p.succ ≤ r p.castSucc * m) : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  let pNext : Fin d := ⟨p.1 + 1, hp⟩
  have hrank : r pNext.castSucc = r p.succ := congr_arg r (Fin.ext rfl)
  ⟨fun q α s β ↦
    if h : q = p then leftQR_Q hr (H.cores p) (h ▸ α, s) (h ▸ β)
    else if h' : q = pNext then ∑ γ : Fin (r p.succ),
      leftQR_R hr (H.cores p) (Fin.cast hrank (h' ▸ α)) γ *
        H.cores pNext (Fin.cast hrank.symm γ) s (h' ▸ β)
    else H.cores q α s β⟩

private lemma shiftCenterRight_cores_of_ne {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : p.1 + 1 < d)
    (hr : r p.succ ≤ r p.castSucc * m) {q : Fin d} (hq1 : q ≠ p) (hq2 : q ≠ ⟨p.1 + 1, hp⟩) :
    (shiftCenterRight H p hp hr).cores q = H.cores q := by
  funext α s β
  change (if h : q = p then _ else if h' : q = ⟨p.1 + 1, hp⟩ then _ else H.cores q α s β) = _
  rw [dite_eq_right hq1, dite_eq_right hq2]

/-- `shiftCenterRight` preserves the represented tensor `H.eval` exactly. -/
theorem eval_shiftCenterRight {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : p.1 + 1 < d)
    (hr : r p.succ ≤ r p.castSucc * m) : (shiftCenterRight H p hp hr).eval = H.eval := by
  let T := shiftCenterRight H p hp hr; let Q := leftQR_Q hr (H.cores p)
  let Rmat := leftQR_R hr (H.cores p)
  have hQR_eq : TensorTrain.coreLeftMat (H.cores p) = Q * Rmat := (leftQR_spec hr (H.cores p)).2
  let pNext : Fin d := ⟨p.1 + 1, hp⟩
  have hrank : r pNext.castSucc = r p.succ := congr_arg r (Fin.ext rfl)
  have hp_ne : pNext ≠ p := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [pNext] at hv; omega
  have hT_p : ∀ α s β, T.cores p α s β = Q (α, s) β := fun α s β ↦ by
    change (if h : p = p then Q (h ▸ α, s) (h ▸ β) else _) = Q (α, s) β; rw [dite_eq_left rfl]
  have hT_next : ∀ α s β, T.cores pNext α s β = ∑ γ : Fin (r p.succ),
      Rmat (Fin.cast hrank α) γ * H.cores pNext (Fin.cast hrank.symm γ) s β := fun α s β ↦ by
    change (if h : pNext = p then _ else if h' : pNext = pNext then _ else _) = _
    rw [dite_eq_right hp_ne, dite_eq_left rfl]
  have hpair : ∀ (s₁ s₂ : Fin m), T.slice ⟨p.1, Nat.lt_of_succ_lt hp⟩ s₁ * T.slice pNext s₂ =
      H.slice ⟨p.1, Nat.lt_of_succ_lt hp⟩ s₁ * H.slice pNext s₂ := fun s₁ s₂ ↦ by
    ext α β; simp only [Matrix.mul_apply, TensorTrain.TTDecomposition.slice_apply]
    change ∑ γ : Fin (r pNext.castSucc), T.cores p α s₁ (Fin.cast hrank γ) * T.cores pNext γ s₂ β =
      ∑ γ : Fin (r pNext.castSucc), H.cores p α s₁ (Fin.cast hrank γ) * H.cores pNext γ s₂ β
    simp_rw [hT_p, hT_next]
    calc ∑ γ : Fin (r pNext.castSucc), Q (α, s₁) (Fin.cast hrank γ) * ∑ δ : Fin (r p.succ),
            Rmat (Fin.cast hrank γ) δ * H.cores pNext (Fin.cast hrank.symm δ) s₂ β
        = ∑ γ : Fin (r p.succ), Q (α, s₁) γ * ∑ δ : Fin (r p.succ),
            Rmat γ δ * H.cores pNext (Fin.cast hrank.symm δ) s₂ β :=
          Fintype.sum_equiv (finCongr hrank) _ _ fun _ ↦ rfl
      _ = ∑ δ : Fin (r p.succ), H.cores p α s₁ δ * H.cores pNext (Fin.cast hrank.symm δ) s₂ β := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          have hqr := congr_fun (congr_fun hQR_eq (α, s₁)) δ
          rw [TensorTrain.coreLeftMat_apply, Matrix.mul_apply] at hqr
          rw [← Finset.sum_mul, ← hqr]
      _ = ∑ γ : Fin (r pNext.castSucc), H.cores p α s₁ (Fin.cast hrank γ) * H.cores pNext γ s₂ β :=
          (Fintype.sum_equiv (finCongr hrank) _ _ fun _ ↦ by simp).symm
  ext i; rw [T.eval_def, H.eval_def]
  suffices hmat : T.prefixMat d le_rfl i = H.prefixMat d le_rfl i by rw [hmat]
  have hlt : ∀ q : Fin d, q.1 < p.1 → T.cores q = H.cores q := fun q hq ↦
    shiftCenterRight_cores_of_ne H p hp hr (fun h ↦ by subst h; exact Nat.lt_irrefl _ hq)
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
  have hge : ∀ q : Fin d, p.1 + 2 ≤ q.1 → T.cores q = H.cores q := fun q hq ↦
    shiftCenterRight_cores_of_ne H p hp hr (fun h ↦ by subst h; omega)
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
  have hpref : T.prefixMat (p.1 + 2) hp i = H.prefixMat (p.1 + 2) hp i := by
    rw [T.prefixMat_succ, T.prefixMat_succ, H.prefixMat_succ, H.prefixMat_succ,
      prefixMat_eq_of_cores_eq T H p.1 (by omega) hlt i, Matrix.mul_assoc, Matrix.mul_assoc, hpair]
  rw [← T.prefixMat_mul_suffixMat (p.1 + 2) hp i, ← H.prefixMat_mul_suffixMat (p.1 + 2) hp i,
    hpref, suffixMat_eq_of_cores_eq T H (p.1 + 2) hp hge i]

/-- Shifting the orthogonality center right from `p` to `⟨p.1 + 1, hp⟩` preserves
mixed-canonicality at the new center `⟨p.1 + 1, hp⟩`. -/
theorem isMixedCanonicalAt_shiftCenterRight {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : p.1 + 1 < d)
    (hr : r p.succ ≤ r p.castSucc * m) :
    IsMixedCanonicalAt H p → IsMixedCanonicalAt (shiftCenterRight H p hp hr) ⟨p.1 + 1, hp⟩ := by
  rintro ⟨hr0, hrd, hleft, hright⟩
  let T := shiftCenterRight H p hp hr
  have hT_p : TensorTrain.coreLeftMat (T.cores p) = leftQR_Q hr (H.cores p) := by
    ext ⟨α, s⟩ β; rw [TensorTrain.coreLeftMat_apply]
    change (if h : p = p then leftQR_Q hr (H.cores p) (h ▸ α, s) (h ▸ β) else _) = _
    rw [dite_eq_left rfl]
  refine ⟨hr0, hrd, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hq_lt | hq_eq
    · exact (isLeftCanonicalAt_congr (shiftCenterRight_cores_of_ne H p hp hr
        (fun h ↦ by subst h; omega)
        (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega))).mpr (hleft q hq_lt)
    · rw [Fin.ext hq_eq, TensorTrain.TTDecomposition.isLeftCanonicalAt_iff_coreLeftMat, hT_p]
      exact (leftQR_spec hr (H.cores p)).1
  · have hpq : p.1 < q.1 := by dsimp at hq; omega
    exact (isRightCanonicalAt_congr (shiftCenterRight_cores_of_ne H p hp hr
      (fun h ↦ by subst h; omega)
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hq hv; omega))).mpr (hright q hpq)

/-- Leftward mixed-canonical center shift (`p → p - 1` for `0 < p.1`) via thin isometric QR
of `(coreRightMat (H.cores p))ᵀ`, absorbing `Rmatᵀ` right into core `p - 1`. -/
noncomputable def shiftCenterLeft {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : 0 < p.1)
    (hr : r p.castSucc ≤ m * r p.succ) : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  let pPrev : Fin d := ⟨p.1 - 1, by omega⟩
  have hrank : r pPrev.succ = r p.castSucc := congr_arg r (Fin.ext (by dsimp [pPrev]; omega))
  ⟨fun q α s β ↦
    if h : q = p then rightQR_Q hr (H.cores p) (s, h ▸ β) (h ▸ α)
    else if h' : q = pPrev then ∑ γ : Fin (r pPrev.succ),
      H.cores pPrev (h' ▸ α) s γ *
        rightQR_R hr (H.cores p) (Fin.cast hrank (h' ▸ β)) (Fin.cast hrank γ)
    else H.cores q α s β⟩

private lemma shiftCenterLeft_cores_of_ne {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : 0 < p.1)
    (hr : r p.castSucc ≤ m * r p.succ) {q : Fin d} (hq1 : q ≠ p) (hq2 : q ≠ ⟨p.1 - 1, by omega⟩) :
    (shiftCenterLeft H p hp hr).cores q = H.cores q := by
  funext α s β
  change (if h : q = p then _ else if h' : q = ⟨p.1 - 1, by omega⟩ then _ else
    H.cores q α s β) = _
  rw [dite_eq_right hq1, dite_eq_right hq2]

/-- `shiftCenterLeft` preserves the represented tensor `H.eval` exactly. -/
theorem eval_shiftCenterLeft {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : 0 < p.1)
    (hr : r p.castSucc ≤ m * r p.succ) : (shiftCenterLeft H p hp hr).eval = H.eval := by
  rcases p with ⟨_ | k, hk2⟩; · exact absurd hp (Nat.lt_irrefl 0)
  let pPrev : Fin d := ⟨k, Nat.lt_of_succ_lt hk2⟩
  let T := shiftCenterLeft H ⟨k + 1, hk2⟩ hp hr; let Q := rightQR_Q hr (H.cores ⟨k + 1, hk2⟩)
  let Rmat := rightQR_R hr (H.cores ⟨k + 1, hk2⟩)
  have hQR_eq : (TensorTrain.coreRightMat (H.cores ⟨k + 1, hk2⟩))ᵀ = Q * Rmat :=
    (rightQR_spec hr (H.cores ⟨k + 1, hk2⟩)).2
  have hp_ne : pPrev ≠ ⟨k + 1, hk2⟩ := fun h ↦ by
    have hv := congr_arg Fin.val h; dsimp [pPrev] at hv; omega
  have hT_p : ∀ α s β, T.cores ⟨k + 1, hk2⟩ α s β = Q (s, β) α := fun α s β ↦ by
    change (if h : (⟨k + 1, hk2⟩ : Fin d) = ⟨k + 1, hk2⟩ then Q (s, h ▸ β) (h ▸ α) else _) = _
    rw [dite_eq_left rfl]
  have hT_prev : ∀ α s β, T.cores pPrev α s β =
      ∑ γ : Fin (r pPrev.succ), H.cores pPrev α s γ * Rmat β γ := fun α s β ↦ by
    change (if h : pPrev = ⟨k + 1, hk2⟩ then _ else if h' : pPrev = pPrev then _ else _) = _
    rw [dite_eq_right hp_ne, dite_eq_left rfl]; rfl
  have hpair : ∀ (s₁ s₂ : Fin m), T.slice pPrev s₁ * T.slice ⟨k + 1, hk2⟩ s₂ =
      H.slice pPrev s₁ * H.slice ⟨k + 1, hk2⟩ s₂ := fun s₁ s₂ ↦ by
    ext α β; simp only [Matrix.mul_apply, TensorTrain.TTDecomposition.slice_apply]
    change ∑ γ : Fin (r pPrev.succ), T.cores pPrev α s₁ γ * T.cores ⟨k + 1, hk2⟩ γ s₂ β =
      ∑ γ : Fin (r pPrev.succ), H.cores pPrev α s₁ γ * H.cores ⟨k + 1, hk2⟩ γ s₂ β
    simp_rw [hT_prev, hT_p, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    have hqr := congr_fun (congr_fun hQR_eq (s₂, β)) δ
    rw [Matrix.transpose_apply, TensorTrain.coreRightMat_apply, Matrix.mul_apply] at hqr
    simp_rw [mul_comm (Rmat _ δ) (Q _ _)]; rw [← Finset.mul_sum]; congr 1; exact hqr.symm
  ext i; rw [T.eval_def, H.eval_def]
  suffices hmat : T.prefixMat d le_rfl i = H.prefixMat d le_rfl i by rw [hmat]
  have hlt : ∀ q : Fin d, q.1 < k → T.cores q = H.cores q := fun q hq ↦
    shiftCenterLeft_cores_of_ne H ⟨k + 1, hk2⟩ hp hr
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
  have hge : ∀ q : Fin d, k + 2 ≤ q.1 → T.cores q = H.cores q := fun q hq ↦
    shiftCenterLeft_cores_of_ne H ⟨k + 1, hk2⟩ hp hr
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
  have hpref : T.prefixMat (k + 2) hk2 i = H.prefixMat (k + 2) hk2 i := by
    rw [T.prefixMat_succ, T.prefixMat_succ, H.prefixMat_succ, H.prefixMat_succ,
      prefixMat_eq_of_cores_eq T H k (by omega) hlt i, Matrix.mul_assoc, Matrix.mul_assoc, hpair]
  rw [← T.prefixMat_mul_suffixMat (k + 2) hk2 i, ← H.prefixMat_mul_suffixMat (k + 2) hk2 i,
    hpref, suffixMat_eq_of_cores_eq T H (k + 2) hk2 hge i]

/-- Shifting the orthogonality center left from `p` to `⟨p.1 - 1, _⟩` preserves
mixed-canonicality at the new center `⟨p.1 - 1, _⟩`. -/
theorem isMixedCanonicalAt_shiftCenterLeft {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) (hp : 0 < p.1)
    (hr : r p.castSucc ≤ m * r p.succ) :
    IsMixedCanonicalAt H p →
      IsMixedCanonicalAt (shiftCenterLeft H p hp hr) ⟨p.1 - 1, by omega⟩ := by
  rintro ⟨hr0, hrd, hleft, hright⟩
  let T := shiftCenterLeft H p hp hr
  have hT_p : TensorTrain.coreRightMat (T.cores p) = (rightQR_Q hr (H.cores p))ᵀ := by
    ext α ⟨s, β⟩; rw [TensorTrain.coreRightMat_apply, Matrix.transpose_apply]
    change (if h : p = p then rightQR_Q hr (H.cores p) (s, h ▸ β) (h ▸ α) else _) = _
    rw [dite_eq_left rfl]
  refine ⟨hr0, hrd, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hqp : q.1 < p.1 := by dsimp at hq; omega
    exact (isLeftCanonicalAt_congr (shiftCenterLeft_cores_of_ne H p hp hr
      (fun h ↦ by subst h; omega)
      (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hq hv; omega))).mpr (hleft q hqp)
  · rcases Nat.lt_or_eq_of_le (show p.1 ≤ q.1 by dsimp at hq; omega) with hq_gt | hq_eq
    · exact (isRightCanonicalAt_congr (shiftCenterLeft_cores_of_ne H p hp hr
        (fun h ↦ by subst h; omega)
        (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega))).mpr (hright q hq_gt)
    · rw [Fin.ext hq_eq.symm, TensorTrain.TTDecomposition.isRightCanonicalAt_iff_coreRightMat,
        hT_p, Matrix.transpose_transpose]
      exact (rightQR_spec hr (H.cores p)).1

private noncomputable def recenterToZeroAux {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) :
    (k : ℕ) → k < d → TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ →
      TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ
  | 0, _, H => H
  | k + 1, hk, H => recenterToZeroAux hrL k (Nat.lt_of_succ_lt hk)
      (shiftCenterLeft H ⟨k + 1, hk⟩ (Nat.succ_pos k) (hrL ⟨k + 1, hk⟩ (Nat.succ_pos k)))

private lemma eval_recenterToZeroAux {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) :
    ∀ (k : ℕ) (hk : k < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ),
      (recenterToZeroAux hrL k hk H).eval = H.eval
  | 0, _, _ => rfl
  | k + 1, hk, H => by
    rw [recenterToZeroAux, eval_recenterToZeroAux hrL k (Nat.lt_of_succ_lt hk),
      eval_shiftCenterLeft]

private lemma isMixedCanonicalAt_recenterToZeroAux {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) :
    ∀ (k : ℕ) (hk : k < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ),
      IsMixedCanonicalAt H ⟨k, hk⟩ →
        IsMixedCanonicalAt (recenterToZeroAux hrL k hk H) ⟨0, Nat.zero_lt_of_lt hk⟩
  | 0, _, _, hcanon => hcanon
  | k + 1, hk, H, hcanon => isMixedCanonicalAt_recenterToZeroAux hrL k (Nat.lt_of_succ_lt hk) _
      (isMixedCanonicalAt_shiftCenterLeft H ⟨k + 1, hk⟩ (Nat.succ_pos k)
        (hrL ⟨k + 1, hk⟩ (Nat.succ_pos k)) hcanon)

/-- Shifts the mixed-canonical orthogonality center from site `p` leftward to site `0`. -/
noncomputable def recenterToZero {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ := recenterToZeroAux hrL p.1 p.2 H

/-- `recenterToZero` preserves `H.eval`. -/
theorem eval_recenterToZero {d m : ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    (recenterToZero hrL H p).eval = H.eval := eval_recenterToZeroAux hrL p.1 p.2 H

/-- `recenterToZero` yields site-`0` mixed-canonicality from site-`p` mixed-canonicality. -/
theorem isMixedCanonicalAt_recenterToZero {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (hcanon : IsMixedCanonicalAt H p) :
    IsMixedCanonicalAt (recenterToZero hrL H p) ⟨0, Nat.zero_lt_of_lt p.2⟩ :=
  isMixedCanonicalAt_recenterToZeroAux hrL p.1 p.2 H hcanon

private noncomputable def recenterToLastAux {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (k : ℕ) (hk : k < d)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  if hlt : k + 1 < d then
    recenterToLastAux hrR (k + 1) hlt (shiftCenterRight H ⟨k, hk⟩ hlt (hrR ⟨k, hk⟩ hlt))
  else H
termination_by d - 1 - k
decreasing_by omega

private lemma eval_recenterToLastAux {d m : ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (k : ℕ) (hk : k < d)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    (recenterToLastAux hrR k hk H).eval = H.eval := by
  generalize hgap : d - 1 - k = gap; induction gap generalizing k H with
  | zero => rw [recenterToLastAux, dite_eq_right (by omega)]
  | succ gap ih =>
    have hlt : k + 1 < d := by omega
    rw [recenterToLastAux, dite_eq_left hlt, ih (k + 1) hlt _ (by omega), eval_shiftCenterRight]

private lemma isMixedCanonicalAt_recenterToLastAux {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (k : ℕ) (hk : k < d)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (hcanon : IsMixedCanonicalAt H ⟨k, hk⟩) :
    IsMixedCanonicalAt (recenterToLastAux hrR k hk H)
      ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
  generalize hgap : d - 1 - k = gap; induction gap generalizing k H with
  | zero =>
    rw [recenterToLastAux, dite_eq_right (by omega)]
    rwa [← (Fin.ext (by dsimp; omega) :
      (⟨k, hk⟩ : Fin d) = ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)]
  | succ gap ih =>
    have hlt : k + 1 < d := by omega
    rw [recenterToLastAux, dite_eq_left hlt]
    exact ih (k + 1) hlt _
      (isMixedCanonicalAt_shiftCenterRight H ⟨k, hk⟩ hlt (hrR _ hlt) hcanon) (by omega)

/-- Shifts the mixed-canonical orthogonality center from site `p` rightward to site `d - 1`. -/
noncomputable def recenterToLast {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ := recenterToLastAux hrR p.1 p.2 H

/-- `recenterToLast` preserves `H.eval`. -/
theorem eval_recenterToLast {d m : ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d) :
    (recenterToLast hrR H p).eval = H.eval := eval_recenterToLastAux hrR p.1 p.2 H

/-- `recenterToLast` yields site-`(d - 1)` mixed-canonicality from site-`p` mixed-canonicality. -/
theorem isMixedCanonicalAt_recenterToLast {d m : ℕ} {r : Fin (d + 1) → ℕ}
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (p : Fin d)
    (hcanon : IsMixedCanonicalAt H p) :
    IsMixedCanonicalAt (recenterToLast hrR H p)
      ⟨d - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.2) zero_lt_one⟩ :=
  isMixedCanonicalAt_recenterToLastAux hrR p.1 p.2 H hcanon

section CanonicalALSSweeps

variable {d m J : ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]

private lemma iterate_preserves {α : Type*} (f : α → α) (P : α → Prop)
    (hf : ∀ x, P x → P (f x)) {x : α} (hx : P x) (t : ℕ) : P (f^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih => rw [Function.iterate_succ_apply']; exact hf _ ih

private lemma mixedH2RegularizedLoss_eq_of_eval_eq (a b : ℝ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) (δReg : ℝ)
    {H₁ H₂ : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ} (heval : H₁.eval = H₂.eval) :
    mixedH2RegularizedLoss a b Φ samples targets δReg H₁ =
      mixedH2RegularizedLoss a b Φ samples targets δReg H₂ := by
  have hftt : TensorTrain.fttEval (fun _ ↦ Φ) H₁ = TensorTrain.fttEval (fun _ ↦ Φ) H₂ := by
    ext x; simp only [TensorTrain.fttEval_eq_sum_eval_mul_prod, heval]
  simp only [mixedH2RegularizedLoss_apply, hftt]

private noncomputable def alsCanonicalForwardPassAux
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (k : ℕ) (hk : k < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  let H' := alsUnsquaredStep Φ samples targets hδ H ⟨k, hk⟩
  if hlt : k + 1 < d then alsCanonicalForwardPassAux hrR Φ samples targets hδ (k + 1) hlt
    (shiftCenterRight H' ⟨k, hk⟩ hlt (hrR ⟨k, hk⟩ hlt))
  else H'
termination_by d - 1 - k
decreasing_by omega

private lemma isMixedCanonicalAt_alsCanonicalForwardPassAux
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg) (k : ℕ)
    (hk : k < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨k, hk⟩) :
    IsMixedCanonicalAt (alsCanonicalForwardPassAux hrR Φ samples targets hδ k hk H)
      ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
  generalize hgap : d - 1 - k = gap; induction gap generalizing k H with
  | zero =>
    rw [alsCanonicalForwardPassAux, dite_eq_right (by omega), ← (Fin.ext (by dsimp; omega) :
      (⟨k, hk⟩ : Fin d) = ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)]
    exact isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨k, hk⟩ hcanon
  | succ gap ih =>
    have hlt : k + 1 < d := by omega
    rw [alsCanonicalForwardPassAux, dite_eq_left hlt]
    exact ih (k + 1) hlt _ (isMixedCanonicalAt_shiftCenterRight _ ⟨k, hk⟩ hlt (hrR _ hlt)
      (isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨k, hk⟩ hcanon)) (by omega)

private lemma mixedH2RegularizedLoss_alsCanonicalForwardPassAux_le
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (k : ℕ) (hk : k < d)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) (hcanon : IsMixedCanonicalAt H ⟨k, hk⟩) :
    mixedH2RegularizedLoss a b Φ samples targets δReg
        (alsCanonicalForwardPassAux hrR Φ samples targets hδ k hk H) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  generalize hgap : d - 1 - k = gap; induction gap generalizing k H with
  | zero =>
    rw [alsCanonicalForwardPassAux, dite_eq_right (by omega)]
    exact mixedH2RegularizedLoss_alsUnsquaredStep_le_of_isMixedCanonicalAt hΦ samples targets hδ H
      ⟨k, hk⟩ hcanon
  | succ gap ih =>
    have hlt : k + 1 < d := by omega
    rw [alsCanonicalForwardPassAux, dite_eq_left hlt]
    have hstep := mixedH2RegularizedLoss_alsUnsquaredStep_le_of_isMixedCanonicalAt hΦ samples
      targets hδ H ⟨k, hk⟩ hcanon
    have hshift := mixedH2RegularizedLoss_eq_of_eval_eq a b Φ samples targets δReg
      (eval_shiftCenterRight (alsUnsquaredStep Φ samples targets hδ H ⟨k, hk⟩)
        ⟨k, hk⟩ hlt (hrR _ hlt))
    have hcanon' := isMixedCanonicalAt_shiftCenterRight _ ⟨k, hk⟩ hlt (hrR _ hlt)
      (isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨k, hk⟩ hcanon)
    exact (ih (k + 1) hlt _ hcanon' (by omega)).trans (hshift.trans_le hstep)

/-- Left-to-right canonical forward ALS pass (`0 → 1 → ⋯ → d - 1`): at each core `k`, minimizes
`alsUnsquaredCoreObjective` via `alsUnsquaredStep` and shifts the orthogonality center right when
`k + 1 < d`. -/
noncomputable def alsCanonicalForwardPass
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  if hd : 0 < d then alsCanonicalForwardPassAux hrR Φ samples targets hδ 0 hd H else H

/-- `alsCanonicalForwardPass` moves site-`0` mixed-canonicality to site `d - 1` for `0 < d`. -/
theorem isMixedCanonicalAt_alsCanonicalForwardPass
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : IsMixedCanonicalAt
      (alsCanonicalForwardPass hrR Φ samples targets hδ H) ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
  rw [alsCanonicalForwardPass, dite_eq_left hd]
  exact isMixedCanonicalAt_alsCanonicalForwardPassAux hrR Φ samples targets hδ 0 hd H hcanon

/-- `alsCanonicalForwardPass` monotonically decreases `mixedH2RegularizedLoss` for all `d ≥ 1`. -/
theorem mixedH2RegularizedLoss_alsCanonicalForwardPass_le
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : mixedH2RegularizedLoss a b Φ samples targets δReg
      (alsCanonicalForwardPass hrR Φ samples targets hδ H) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  rw [alsCanonicalForwardPass, dite_eq_left hd]
  exact mixedH2RegularizedLoss_alsCanonicalForwardPassAux_le hrR hΦ samples targets hδ 0 hd H hcanon

/-- Full canonical forward ALS sweep: performs `alsCanonicalForwardPass` (`0 → ⋯ → d - 1`) and
recenters the orthogonality center back to site `0` via `recenterToZero`. -/
noncomputable def alsCanonicalForwardSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  if hd : 0 < d then recenterToZero hrL (alsCanonicalForwardPass hrR Φ samples targets hδ H)
    ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ else H

/-- `alsCanonicalForwardSweep` preserves site-`0` mixed-canonicality for all `d ≥ 1`. -/
theorem isMixedCanonicalAt_alsCanonicalForwardSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) :
    IsMixedCanonicalAt (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H) ⟨0, hd⟩ := by
  rw [alsCanonicalForwardSweep, dite_eq_left hd]
  exact isMixedCanonicalAt_recenterToZero hrL _ _
    (isMixedCanonicalAt_alsCanonicalForwardPass hrR Φ samples targets hδ hd H hcanon)

/-- Genuine `d ≥ 1` monotonicity of the exact unsquared `\eqref{eq:regularizer}` loss
`mixedH2RegularizedLoss` across a full canonical forward ALS sweep. -/
theorem mixedH2RegularizedLoss_alsCanonicalForwardSweep_le
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : mixedH2RegularizedLoss a b Φ samples targets δReg
      (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  rw [alsCanonicalForwardSweep, dite_eq_left hd,
    mixedH2RegularizedLoss_eq_of_eval_eq a b Φ samples targets δReg (eval_recenterToZero hrL _ _)]
  exact mixedH2RegularizedLoss_alsCanonicalForwardPass_le hrR hΦ samples targets hδ hd H hcanon

/-- Strict descent of `mixedH2RegularizedLoss` across `alsCanonicalForwardSweep` whenever step `0`
strictly decreases the loss. -/
theorem mixedH2RegularizedLoss_alsCanonicalForwardSweep_lt_of_step0_lt
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) (hlt : mixedH2RegularizedLoss a b Φ samples targets δReg
      (alsUnsquaredStep Φ samples targets hδ H ⟨0, hd⟩) <
      mixedH2RegularizedLoss a b Φ samples targets δReg H) : mixedH2RegularizedLoss a b Φ samples
      targets δReg (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H) <
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  rw [alsCanonicalForwardSweep, dite_eq_left hd, mixedH2RegularizedLoss_eq_of_eval_eq a b Φ samples
    targets δReg (eval_recenterToZero hrL _ _), alsCanonicalForwardPass, dite_eq_left hd]
  by_cases h1 : 1 < d
  · rw [alsCanonicalForwardPassAux, dite_eq_left h1]
    have hcanon1 := isMixedCanonicalAt_shiftCenterRight _ ⟨0, hd⟩ h1 (hrR _ h1)
      (isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨0, hd⟩ hcanon)
    have hrest := mixedH2RegularizedLoss_alsCanonicalForwardPassAux_le hrR hΦ samples targets hδ
      1 h1 _ hcanon1
    have hshift := mixedH2RegularizedLoss_eq_of_eval_eq a b Φ samples targets δReg
      (eval_shiftCenterRight (alsUnsquaredStep Φ samples targets hδ H ⟨0, hd⟩) ⟨0, hd⟩ h1
        (hrR _ h1))
    exact (hrest.trans_eq hshift).trans_lt hlt
  · rw [alsCanonicalForwardPassAux, dite_eq_right h1]; exact hlt

/-- Iterating `alsCanonicalForwardSweep` preserves site-`0` mixed-canonicality for all `t : ℕ`. -/
theorem isMixedCanonicalAt_iterate_alsCanonicalForwardSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) (t : ℕ) :
    IsMixedCanonicalAt ((alsCanonicalForwardSweep hrR hrL Φ samples targets hδ)^[t] H) ⟨0, hd⟩ :=
  iterate_preserves _ (IsMixedCanonicalAt · ⟨0, hd⟩)
    (fun _ ↦ isMixedCanonicalAt_alsCanonicalForwardSweep hrR hrL Φ samples targets hδ hd _) hcanon t

/-- Iterated `alsCanonicalForwardSweep` produces an `Antitone` sequence of exact unsquared
`\eqref{eq:regularizer}` losses for all `d ≥ 1`. -/
theorem antitone_mixedH2RegularizedLoss_iterate_alsCanonicalForwardSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : Antitone (fun t : ℕ ↦ mixedH2RegularizedLoss a b Φ
      samples targets δReg ((alsCanonicalForwardSweep hrR hrL Φ samples targets hδ)^[t] H)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact mixedH2RegularizedLoss_alsCanonicalForwardSweep_le hrR hrL hΦ samples targets hδ hd _
      (isMixedCanonicalAt_iterate_alsCanonicalForwardSweep hrR hrL _ _ _ hδ hd H hcanon t)

private noncomputable def alsCanonicalBackwardPassAux
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg) :
    (k : ℕ) → k < d → TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ →
      TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ
  | 0, hk, H => alsUnsquaredStep Φ samples targets hδ H ⟨0, hk⟩
  | k + 1, hk, H => alsCanonicalBackwardPassAux hrL Φ samples targets hδ k (Nat.lt_of_succ_lt hk)
      (shiftCenterLeft (alsUnsquaredStep Φ samples targets hδ H ⟨k + 1, hk⟩) ⟨k + 1, hk⟩
        (Nat.succ_pos k) (hrL ⟨k + 1, hk⟩ (Nat.succ_pos k)))

private lemma isMixedCanonicalAt_alsCanonicalBackwardPassAux
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg) :
    ∀ (k : ℕ) (hk : k < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ),
      IsMixedCanonicalAt H ⟨k, hk⟩ → IsMixedCanonicalAt
        (alsCanonicalBackwardPassAux hrL Φ samples targets hδ k hk H) ⟨0, Nat.zero_lt_of_lt hk⟩
  | 0, hk, H, hcanon => isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨0, hk⟩ hcanon
  | k + 1, hk, H, hcanon => by
    rw [alsCanonicalBackwardPassAux]
    exact isMixedCanonicalAt_alsCanonicalBackwardPassAux hrL Φ samples targets hδ k _ _
      (isMixedCanonicalAt_shiftCenterLeft _ _ (Nat.succ_pos k) (hrL _ (Nat.succ_pos k))
        (isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨k + 1, hk⟩ hcanon))

private lemma mixedH2RegularizedLoss_alsCanonicalBackwardPassAux_le
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) :
    ∀ (k : ℕ) (hk : k < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ),
      IsMixedCanonicalAt H ⟨k, hk⟩ → mixedH2RegularizedLoss a b Φ samples targets δReg
        (alsCanonicalBackwardPassAux hrL Φ samples targets hδ k hk H) ≤
        mixedH2RegularizedLoss a b Φ samples targets δReg H
  | 0, hk, H, hcanon => mixedH2RegularizedLoss_alsUnsquaredStep_le_of_isMixedCanonicalAt
      hΦ samples targets hδ H ⟨0, hk⟩ hcanon
  | k + 1, hk, H, hcanon => by
    rw [alsCanonicalBackwardPassAux]
    have hstep := mixedH2RegularizedLoss_alsUnsquaredStep_le_of_isMixedCanonicalAt hΦ samples
      targets hδ H ⟨k + 1, hk⟩ hcanon
    have hshift := mixedH2RegularizedLoss_eq_of_eval_eq a b Φ samples targets δReg
      (eval_shiftCenterLeft (alsUnsquaredStep Φ samples targets hδ H ⟨k + 1, hk⟩) ⟨k + 1, hk⟩
        (Nat.succ_pos k) (hrL _ (Nat.succ_pos k)))
    have hcanon' := isMixedCanonicalAt_shiftCenterLeft _ ⟨k + 1, hk⟩ (Nat.succ_pos k)
      (hrL _ (Nat.succ_pos k))
      (isMixedCanonicalAt_alsUnsquaredStep Φ samples targets hδ H ⟨k + 1, hk⟩ hcanon)
    exact (mixedH2RegularizedLoss_alsCanonicalBackwardPassAux_le hrL hΦ samples targets hδ k
      (Nat.lt_of_succ_lt hk) _ hcanon').trans (hshift.trans_le hstep)

/-- Right-to-left canonical backward ALS pass (`d - 1 → ⋯ → 0`): at each core `k`, minimizes
`alsUnsquaredCoreObjective` via `alsUnsquaredStep` and shifts the orthogonality center left when
`0 < k`. -/
noncomputable def alsCanonicalBackwardPass
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  if hd : 0 < d then
    alsCanonicalBackwardPassAux hrL Φ samples targets hδ (d - 1) (Nat.sub_lt hd zero_lt_one) H
  else H

/-- `alsCanonicalBackwardPass` moves site-`(d - 1)` mixed-canonicality back to site `0`. -/
theorem isMixedCanonicalAt_alsCanonicalBackwardPass
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    IsMixedCanonicalAt (alsCanonicalBackwardPass hrL Φ samples targets hδ H) ⟨0, hd⟩ := by
  rw [alsCanonicalBackwardPass, dite_eq_left hd]
  exact isMixedCanonicalAt_alsCanonicalBackwardPassAux hrL Φ samples targets hδ (d - 1) _ H hcanon

/-- `alsCanonicalBackwardPass` monotonically decreases `mixedH2RegularizedLoss` for all `d ≥ 1`.
-/
theorem mixedH2RegularizedLoss_alsCanonicalBackwardPass_le
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    mixedH2RegularizedLoss a b Φ samples targets δReg
      (alsCanonicalBackwardPass hrL Φ samples targets hδ H) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg H := by
  rw [alsCanonicalBackwardPass, dite_eq_left hd]
  exact mixedH2RegularizedLoss_alsCanonicalBackwardPassAux_le hrL hΦ samples targets hδ (d - 1) _
    H hcanon

/-- Symmetric bidirectional canonical ALS sweep: forward pass `0 → ⋯ → d - 1` followed by
backward pass `d - 1 → ⋯ → 0`. -/
noncomputable def alsCanonicalSymmetricSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ :=
  alsCanonicalBackwardPass hrL Φ samples targets hδ
    (alsCanonicalForwardPass hrR Φ samples targets hδ H)

/-- `alsCanonicalSymmetricSweep` preserves site-`0` mixed-canonicality for all `d ≥ 1`. -/
theorem isMixedCanonicalAt_alsCanonicalSymmetricSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) :
    IsMixedCanonicalAt (alsCanonicalSymmetricSweep hrR hrL Φ samples targets hδ H) ⟨0, hd⟩ :=
  isMixedCanonicalAt_alsCanonicalBackwardPass hrL Φ samples targets hδ hd _
    (isMixedCanonicalAt_alsCanonicalForwardPass hrR Φ samples targets hδ hd H hcanon)

/-- Genuine `d ≥ 1` monotonicity of `mixedH2RegularizedLoss` across `alsCanonicalSymmetricSweep`.
-/
theorem mixedH2RegularizedLoss_alsCanonicalSymmetricSweep_le
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : mixedH2RegularizedLoss a b Φ samples targets δReg
      (alsCanonicalSymmetricSweep hrR hrL Φ samples targets hδ H) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg H :=
  (mixedH2RegularizedLoss_alsCanonicalBackwardPass_le hrL hΦ samples targets hδ hd _
    (isMixedCanonicalAt_alsCanonicalForwardPass hrR Φ samples targets hδ hd H hcanon)).trans
    (mixedH2RegularizedLoss_alsCanonicalForwardPass_le hrR hΦ samples targets hδ hd H hcanon)

/-- Iterating `alsCanonicalSymmetricSweep` preserves site-`0` mixed-canonicality for all `t : ℕ`.
-/
theorem isMixedCanonicalAt_iterate_alsCanonicalSymmetricSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) (t : ℕ) : IsMixedCanonicalAt
      ((alsCanonicalSymmetricSweep hrR hrL Φ samples targets hδ)^[t] H) ⟨0, hd⟩ :=
  iterate_preserves _ (IsMixedCanonicalAt · ⟨0, hd⟩)
    (fun _ ↦ isMixedCanonicalAt_alsCanonicalSymmetricSweep hrR hrL Φ samples targets hδ hd _)
    hcanon t

/-- Iterated `alsCanonicalSymmetricSweep` yields an `Antitone` decay sequence of
`mixedH2RegularizedLoss` for all `d ≥ 1`. -/
theorem antitone_mixedH2RegularizedLoss_iterate_alsCanonicalSymmetricSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : Antitone (fun t : ℕ ↦ mixedH2RegularizedLoss a b Φ
      samples targets δReg ((alsCanonicalSymmetricSweep hrR hrL Φ samples targets hδ)^[t] H)) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact mixedH2RegularizedLoss_alsCanonicalSymmetricSweep_le hrR hrL hΦ samples targets hδ hd _
      (isMixedCanonicalAt_iterate_alsCanonicalSymmetricSweep hrR hrL _ _ _ hδ hd H hcanon t)

/-- Mean squared empirical regression residual `(1 / J) * ∑ j, (v(x_j) - \tilde v(x_j))^2`
associated with a tensor train `H`. -/
noncomputable def alsEmpiricalResidual (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) : ℝ :=
  (1 / (J : ℝ)) * (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2)

/-- Function-level unfolding of `alsEmpiricalResidual`. -/
theorem alsEmpiricalResidual_def (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) : alsEmpiricalResidual (r := r) Φ samples targets = fun H ↦
      (1 / (J : ℝ)) * (∑ j : Fin J,
        (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) := by rfl

@[simp, grind =]
theorem alsEmpiricalResidual_apply (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    alsEmpiricalResidual Φ samples targets H = (1 / (J : ℝ)) *
      (∑ j : Fin J, (TensorTrain.fttEval (fun _ ↦ Φ) H (samples j) - targets j) ^ 2) := by rfl

/-- Nonnegativity of `alsEmpiricalResidual`. -/
theorem alsEmpiricalResidual_nonneg (Φ : Fin m → ℝ → ℝ) (samples : Fin J → Fin d → ℝ)
    (targets : Fin J → ℝ) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    0 ≤ alsEmpiricalResidual Φ samples targets H :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg J)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Post-sweep adaptive regularization update rule (`main.tex:869`):
$\delta \leftarrow 10^{-3} \cdot \mathrm{residual}$. -/
def alsNextPenalty (residual : ℝ) : ℝ := (1e-3 : ℝ) * residual

/-- Function-level unfolding of `alsNextPenalty`. -/
theorem alsNextPenalty_def : alsNextPenalty = fun residual : ℝ ↦ (1e-3 : ℝ) * residual := by rfl

@[simp, grind =]
theorem alsNextPenalty_apply (residual : ℝ) :
    alsNextPenalty residual = (1e-3 : ℝ) * residual := by rfl

/-- Nonnegativity of `alsNextPenalty residual` whenever `0 ≤ residual`. -/
theorem alsNextPenalty_nonneg {residual : ℝ} (hres : 0 ≤ residual) :
    0 ≤ alsNextPenalty residual := mul_nonneg (by norm_num) hres

/-- Monotonicity of `alsNextPenalty` with respect to the residual. -/
theorem alsNextPenalty_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : alsNextPenalty r₁ ≤ alsNextPenalty r₂ :=
  mul_le_mul_of_nonneg_left h (by norm_num)

/-- Post-sweep adaptive regularization parameter computed directly from the empirical residual
after completing `alsCanonicalForwardSweep`. -/
noncomputable def alsNextPenaltyOfSweep
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) : ℝ :=
  (1e-3 : ℝ) * alsEmpiricalResidual Φ samples targets
    (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H)

/-- Function-level unfolding of `alsNextPenaltyOfSweep`. -/
theorem alsNextPenaltyOfSweep_def
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg) :
    alsNextPenaltyOfSweep hrR hrL Φ samples targets hδ = fun H ↦ alsNextPenalty
      (alsEmpiricalResidual Φ samples targets
        (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H)) := by rfl

@[simp, grind =]
theorem alsNextPenaltyOfSweep_apply
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) : alsNextPenaltyOfSweep hrR hrL Φ
      samples targets hδ H = alsNextPenalty (alsEmpiricalResidual Φ samples targets
      (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H)) := by rfl

/-- Nonnegativity of `alsNextPenaltyOfSweep`. -/
theorem alsNextPenaltyOfSweep_nonneg
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ) :
    0 ≤ alsNextPenaltyOfSweep hrR hrL Φ samples targets hδ H :=
  alsNextPenalty_nonneg (alsEmpiricalResidual_nonneg Φ samples targets _)

/-- Monotonicity of `alsNextPenaltyOfSweep` with respect to the post-sweep empirical residual. -/
theorem alsNextPenaltyOfSweep_mono
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) (Φ : Fin m → ℝ → ℝ)
    (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ) {δReg : ℝ} (hδ : 0 < δReg)
    {H₁ H₂ : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ}
    (hres : alsEmpiricalResidual Φ samples targets (alsCanonicalForwardSweep hrR hrL Φ samples
        targets hδ H₁) ≤ alsEmpiricalResidual Φ samples targets (alsCanonicalForwardSweep hrR hrL Φ
        samples targets hδ H₂)) : alsNextPenaltyOfSweep hrR hrL Φ samples targets hδ H₁ ≤
      alsNextPenaltyOfSweep hrR hrL Φ samples targets hδ H₂ := alsNextPenalty_mono hres

/-- The post-sweep adaptive penalty is bounded above by `10 ^ (-3)` times the pre-sweep
regularized loss whenever `H` is site-`0` mixed-canonical. -/
theorem alsNextPenaltyOfSweep_le_alsNextPenalty_mixedH2RegularizedLoss
    (hrR : ∀ q : Fin d, q.1 + 1 < d → r q.succ ≤ r q.castSucc * m)
    (hrL : ∀ q : Fin d, 0 < q.1 → r q.castSucc ≤ m * r q.succ) {a b : ℝ} {Φ : Fin m → ℝ → ℝ}
    (hΦ : MixedBox.IsH2OrthonormalOn a b Φ) (samples : Fin J → Fin d → ℝ) (targets : Fin J → ℝ)
    {δReg : ℝ} (hδ : 0 < δReg) (hd : 0 < d) (H : TensorTrain.TTDecomposition d (fun _ ↦ m) r ℝ)
    (hcanon : IsMixedCanonicalAt H ⟨0, hd⟩) : alsNextPenaltyOfSweep hrR hrL Φ samples targets
      hδ H ≤ alsNextPenalty (mixedH2RegularizedLoss a b Φ samples targets δReg H) := by
  have hres_le : alsEmpiricalResidual Φ samples targets
      (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H) ≤
      mixedH2RegularizedLoss a b Φ samples targets δReg
        (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H) := by
    rw [alsEmpiricalResidual_apply, mixedH2RegularizedLoss_apply]
    linarith [mul_nonneg hδ.le (Real.sqrt_nonneg (MixedBox.mixedH2NormSq a b
      (TensorTrain.fttEval (fun _ ↦ Φ) (alsCanonicalForwardSweep hrR hrL Φ samples targets hδ H))))]
  exact alsNextPenalty_mono (hres_le.trans
    (mixedH2RegularizedLoss_alsCanonicalForwardSweep_le hrR hrL hΦ samples targets hδ hd H hcanon))

end CanonicalALSSweeps

end CanonicalSweeps

end Papers.arxiv_2104_06108
