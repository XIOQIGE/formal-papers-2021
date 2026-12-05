module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmina Djordjevic, Sanja Konjik, Darko
   Mitrović, Andrej Novak, "Global Controllability for Quasilinear Non-negative Definite System
   of ODEs and SDEs", arXiv:2106.07585 (v1), https://arxiv.org/abs/2106.07585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07585.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Kalman Rank Condition, Weighted Controllability Gramians, and Porous-Medium Refutation

This module establishes the equivalence between the Kalman controllability rank condition and
positive definiteness of weighted matrix-exponential Gramians, specializes it to the perturbed
porous-medium Gramian and the nonvanishing unperturbed porous-medium Gramian, and provides a
formal refutation and standing-hypothesis non-vacuity witness for the unperturbed porous-medium
Gramian invertibility proposition.

## Main declarations

* `weightGramian_posSemidef`: positive semidefiniteness of `weightGramian` on `[0, T]` (`0 ≤ T`).
* `kalmanRank_iff_weightGramian_posDef` and `kalmanRank_iff_isUnit_weightGramian`: equivalence
  between `ConditionKalmanRank` and positive definiteness / invertibility of
  `weightGramian d k T φ A B` for nonconstant continuous weights `φ` on `[0, T]`.
* `kalmanRank_iff_perturbedPorousGramian_posDef`, `kalmanRank_iff_isUnit_perturbedPorousGramian`,
  and `isUnit_perturbedPorousGramian_of_kalmanRank`: equivalence and invertibility corollary for
  the perturbed porous-medium Gramian with `ε > 0` and `0 ≤ m`.
* `porousGramian_posDef_of_kalmanRank_of_nonvanishing`: positive definiteness of the unperturbed
  porous-medium Gramian under the Kalman rank condition when `v` does not vanish identically and
  `0 ≤ m`.
* `prop_p1_1_refuted`: refutation under standard Lean axioms showing that even with symmetric
  positive definite `A`, `ConditionKalmanRank`, and continuous `v`, `porousGramian` can fail to
  be invertible for any `T > 0` and `m > 0` (at `v = 0`).
* `prop_p1_1_nonvacuity`: explicit non-vacuity witness on a nondegenerate symmetric positive
  definite `2 × 2` system.

## Source correspondence

* `JOTA-Rev-Arxiv.tex` (`arXiv:2106.07585v1`):
  - Kalman rank condition `\eqref{kalman}` and porous-medium Gramian `\eqref{gram-d}`
  - Perturbed equation `\eqref{pert}` and Gramian `G_ε(0, T)` (`\eqref{eps1}`)
  - Proposition 2.3: refuted by `prop_p1_1_refuted`; its valid core (the
    perturbed-Gramian equivalence) is proved in `kalmanRank_iff_perturbedPorousGramian_posDef`.

## Formalization Notes

Proposition 2.3 (`\label{p1.1}`, `JOTA-Rev-Arxiv.tex:315-327`) claims that the Kalman rank
condition implies invertibility of the unperturbed porous-medium Gramian `\eqref{gram-d}` for
every continuous curve `v` on `[0, T]`. Taking `v ≡ 0` gives `|v|^m = 0` for every `m > 0`,
reducing `G_c(0, T)` to `T B Bᵀ`, which is singular whenever `rank B < d` (for example, `k < d`).
See `prop_p1_1_refuted` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2106_07585

section MatrixExpHelpers

private lemma hasDerivAt_matrixExp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) (NormedSpace.exp (s • A) * A) s :=
  open scoped Matrix.Norms.Operator in hasDerivAt_exp_smul_const A s

private lemma continuous_matrixExp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
  open scoped Matrix.Norms.Operator in (differentiable_exp_smul_const ℝ A).continuous

private lemma hasSum_matrixExp_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * r ^ m) • A ^ m)
      (NormedSpace.exp (r • A)) := by
  have h := open scoped Matrix.Norms.Operator in
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (r • A)
  refine h.congr fun m ↦ ?_
  simp [smul_pow, smul_smul]

private lemma continuous_matrixExp_smul_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) :=
  (continuous_matrixExp_smul A).matrix_elem i j

private lemma continuousOn_weightIntegrand_entry {d k : ℕ} {T : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 T)) (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (i j : Fin d) :
    ContinuousOn
      (fun t ↦ ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ) i j)
      (Set.Icc 0 T) := by
  have hexp : ∀ r c : Fin d,
      ContinuousOn (fun t ↦ NormedSpace.exp (φ t • A) r c) (Set.Icc 0 T) := fun r c ↦
    (continuous_matrixExp_smul_entry A r c).comp_continuousOn hφ
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine continuousOn_finsetSum _ fun c _ ↦ ContinuousOn.mul ?_ ?_
  · exact continuousOn_finsetSum _ fun r _ ↦ (hexp i r).mul continuousOn_const
  · exact continuousOn_finsetSum _ fun r _ ↦ (hexp j r).mul continuousOn_const

private lemma dotProduct_mulVec_weightGramian {d k : ℕ} {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 T)) (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (w : Fin d → ℝ) :
    w ⬝ᵥ (weightGramian d k T φ A B *ᵥ w) =
      ∫ t in (0 : ℝ)..T, ∑ j : Fin k, (w ᵥ* (NormedSpace.exp (φ t • A) * B)) j ^ 2 := by
  let f : Fin d → Fin d → ℝ → ℝ := fun i j t ↦
    ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ) i j
  have hMint : ∀ i j : Fin d, IntervalIntegrable (f i j) MeasureTheory.volume 0 T :=
    fun i j ↦ (continuousOn_weightIntegrand_entry hφ A B i j).intervalIntegrable_of_Icc hT
  have h1 : w ⬝ᵥ (weightGramian d k T φ A B *ᵥ w) =
      ∑ i : Fin d, ∫ t in (0 : ℝ)..T, ∑ j : Fin d, w i * (f i j t * w j) := by
    simp only [dotProduct, Matrix.mulVec, weightGramian_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        (∑ j : Fin d, w i * ((∫ t in (0 : ℝ)..T, f i j t) * w j)) =
          ∑ j : Fin d, ∫ t in (0 : ℝ)..T, w i * (f i j t * w j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    rw [hinner, ← intervalIntegral.integral_finsetSum]
    intro j _
    exact ((hMint i j).mul_const (w j)).const_mul (w i)
  have h2 : (∑ i : Fin d, ∫ t in (0 : ℝ)..T, ∑ j : Fin d, w i * (f i j t * w j)) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin d, ∑ j : Fin d, w i * (f i j t * w j) := by
    rw [← intervalIntegral.integral_finsetSum]
    intro i _
    have hsum_eq : (fun t ↦ ∑ j : Fin d, w i * (f i j t * w j)) =
        ∑ j : Fin d, fun t ↦ w i * (f i j t * w j) := by
      ext t
      simp
    rw [hsum_eq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦
      ((hMint i j).mul_const (w j)).const_mul (w i)
  rw [h1, h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let C := NormedSpace.exp (φ t • A) * B
  calc
    (∑ i : Fin d, ∑ j : Fin d, w i * (f i j t * w j)) =
        w ⬝ᵥ ((C * Cᵀ) *ᵥ w) := by
      simp [f, C, dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ j : Fin k, (w ᵥ* C) j ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ (sq _).symm

end MatrixExpHelpers

/-- For `0 ≤ T` and continuous weight `φ` on `[0, T]`, `weightGramian d k T φ A B` is positive
semidefinite. -/
theorem weightGramian_posSemidef {d k : ℕ} {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc 0 T)) (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) : (weightGramian d k T φ A B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    simp only [Matrix.transpose_apply, weightGramian_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsymm :
        ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ)ᵀ =
          (NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    exact congrFun (congrFun hsymm i) j
  · simpa only [star_trivial, dotProduct_mulVec_weightGramian hT hφ A B w] using
      intervalIntegral.integral_nonneg hT fun t _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _

section KalmanGramianProofHelpers

private lemma exists_ne_zero_orthogonal_of_reachableSubmodule_ne_top {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    (hS : Matrix.reachableSubmodule A B ≠ ⊤) :
    ∃ w : Fin d → ℝ, w ≠ 0 ∧ ∀ m : ℕ, w ᵥ* (A ^ m * B) = 0 := by
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (Matrix.reachableSubmodule A B).map e.toLinearMap
  have hS'_ne : S' ≠ ⊤ := by
    intro htop
    apply hS
    rw [Submodule.eq_top_iff']
    intro x
    have hx : e x ∈ S' := htop ▸ Submodule.mem_top
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy
  let _ : CompleteSpace S' := S'.isClosed_of_finiteDimensional.completeSpace_coe
  have horth_ne : S'ᗮ ≠ ⊥ := by
    intro hbot
    exact hS'_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨u, hu_mem, hu_ne⟩
  let w : Fin d → ℝ := u.ofLp
  have hw_ne : w ≠ 0 := fun hw0 ↦ hu_ne (WithLp.ofLp_injective 2 hw0)
  refine ⟨w, hw_ne, fun m ↦ ?_⟩
  ext j
  have hmem : (A ^ m * B) *ᵥ (Pi.single j 1) ∈ Matrix.reachableSubmodule A B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule A B m (Pi.single j 1)
  have hemem : e ((A ^ m * B) *ᵥ (Pi.single j 1)) ∈ S' :=
    Submodule.mem_map_of_mem hmem
  have hinner : @inner ℝ _ _ u (e ((A ^ m * B) *ᵥ (Pi.single j 1))) = 0 :=
    (Submodule.mem_orthogonal' S' u).mp hu_mem _ hemem
  have hdot : w ⬝ᵥ ((A ^ m * B) *ᵥ (Pi.single j 1)) = 0 := by
    simpa [e, w, PiLp.inner_apply, dotProduct, mul_comm] using hinner
  rw [Matrix.dotProduct_mulVec] at hdot
  simpa [dotProduct_single] using hdot

private lemma vecMul_exp_mul_eq_zero_of_forall_pow {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    {w : Fin d → ℝ} (hw : ∀ m : ℕ, w ᵥ* (A ^ m * B) = 0) (r : ℝ) :
    w ᵥ* (NormedSpace.exp (r • A) * B) = 0 := by
  let L : Matrix (Fin d) (Fin d) ℝ →+ (Fin k → ℝ) :=
    { toFun := fun X ↦ w ᵥ* (X * B)
      map_zero' := by simp
      map_add' := fun X Y ↦ by
        ext j
        simp [Matrix.add_mul, Matrix.vecMul_add] }
  have hL_cont : Continuous L := by
    refine continuous_pi fun j ↦ ?_
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Finset.mul_sum]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact continuous_finsetSum Finset.univ fun c _ ↦
      continuous_const.mul (((continuous_apply_apply i c).comp continuous_id).mul continuous_const)
  have hsum := (hasSum_matrixExp_smul A r).map L hL_cont
  have hzero : (fun m : ℕ ↦ L (((m.factorial : ℝ)⁻¹ * r ^ m) • A ^ m)) = 0 := by
    ext m j
    simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.smul_mul, Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hmj := congrFun (hw m) j
    simp only [Pi.zero_apply] at hmj
    rw [hmj, mul_zero]
  change HasSum (L ∘ fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * r ^ m) • A ^ m)
    (w ᵥ* (NormedSpace.exp (r • A) * B)) at hsum
  have hsum0 : HasSum (fun _ : ℕ ↦ (0 : Fin k → ℝ)) 0 := hasSum_zero
  have heq : (L ∘ fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹ * r ^ m) • A ^ m) = fun _ ↦ 0 := hzero
  rw [heq] at hsum
  exact hsum.unique hsum0

private lemma hasDerivAt_vecMul_exp_mul {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin d) (Fin k) ℝ)
    (w : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ w ᵥ* (NormedSpace.exp (t • A) * C))
      (w ᵥ* ((NormedSpace.exp (s • A) * A) * C)) s := by
  rw [hasDerivAt_pi]
  intro j
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun r _ ↦ ?_
  have hEntry : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i r)
      ((NormedSpace.exp (s • A) * A) i r) s := by
    have hMat := hasDerivAt_matrixExp_smul A s
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hMat i) r
  simpa [Matrix.mul_apply, mul_assoc, mul_left_comm, mul_comm] using
    (hEntry.const_mul (w i)).mul_const (C r j)

private lemma vecMul_exp_pow_mul_eq_zero_of_Icc {d k : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    {w : Fin d → ℝ} {a b : ℝ} (hab : a < b)
    (h0 : ∀ s ∈ Set.Icc a b, w ᵥ* (NormedSpace.exp (s • A) * B) = 0) :
    ∀ m : ℕ, ∀ s ∈ Set.Icc a b, w ᵥ* (NormedSpace.exp (s • A) * (A ^ m * B)) = 0 := by
  intro m
  induction m with
  | zero =>
    simpa using h0
  | succ m ih =>
    have hIoo : ∀ s ∈ Set.Ioo a b,
        w ᵥ* (NormedSpace.exp (s • A) * (A ^ (m + 1) * B)) = 0 := by
      intro s hs
      have hderiv := hasDerivAt_vecMul_exp_mul A (A ^ m * B) w s
      have hconst : HasDerivAt (fun t : ℝ ↦ w ᵥ* (NormedSpace.exp (t • A) * (A ^ m * B))) 0 s :=
        (hasDerivAt_const s (0 : Fin k → ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun t ht ↦ ih t ht)
      have hu := hderiv.unique hconst
      simpa [pow_succ', Matrix.mul_assoc] using hu
    have hExp : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A) * (A ^ (m + 1) * B)) :=
      (continuous_matrixExp_smul A).matrix_mul continuous_const
    have hcont : Continuous (fun s : ℝ ↦ w ᵥ* (NormedSpace.exp (s • A) * (A ^ (m + 1) * B))) := by
      refine continuous_pi fun j ↦ ?_
      simp only [Matrix.vecMul, dotProduct]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (hExp.matrix_elem i j)
    intro s hs
    have hsub : Set.Ioo a b ⊆ {t : ℝ | w ᵥ* (NormedSpace.exp (t • A) * (A ^ (m + 1) * B)) = 0} :=
      fun t ht ↦ hIoo t ht
    have hclosed : IsClosed {t : ℝ | w ᵥ* (NormedSpace.exp (t • A) * (A ^ (m + 1) * B)) = 0} :=
      isClosed_eq hcont continuous_const
    have hcl := closure_minimal hsub hclosed
    rw [closure_Ioo hab.ne] at hcl
    exact hcl hs

private lemma eq_zero_of_forall_vecMul_pow_eq_zero {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    (htop : Matrix.reachableSubmodule A B = ⊤)
    {w' : Fin d → ℝ} (hw'_pow : ∀ m : ℕ, w' ᵥ* (A ^ m * B) = 0) :
    w' = 0 := by
  have hw'_mem : w' ∈ Matrix.reachableSubmodule A B := htop ▸ Submodule.mem_top
  obtain ⟨N, u, hu⟩ := (Matrix.mem_reachableSubmodule_iff_exists_control).mp hw'_mem
  rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add] at hu
  have hdot : w' ⬝ᵥ w' = 0 := by
    calc
      w' ⬝ᵥ w' = w' ⬝ᵥ ∑ j ∈ Finset.range N, (A ^ (N - 1 - j) * B) *ᵥ u j := by
        rw [← hu]
      _ = ∑ j ∈ Finset.range N, w' ⬝ᵥ ((A ^ (N - 1 - j) * B) *ᵥ u j) := by
        simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      _ = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.dotProduct_mulVec, hw'_pow (N - 1 - j), zero_dotProduct]
  exact dotProduct_self_eq_zero.mp hdot

end KalmanGramianProofHelpers

/-- For `T > 0` and any continuous nonconstant scalar weight `φ` on `[0, T]`, the pair `(A, B)`
satisfies the Kalman controllability rank condition if and only if `weightGramian d k T φ A B` is
positive definite. -/
theorem kalmanRank_iff_weightGramian_posDef {d k : ℕ} {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nc : ∃ t₁ ∈ Set.Icc 0 T, ∃ t₂ ∈ Set.Icc 0 T, φ t₁ ≠ φ t₂)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    ConditionKalmanRank d k A B ↔ (weightGramian d k T φ A B).PosDef := by
  have hpsd := weightGramian_posSemidef hT.le hφ A B
  constructor
  · intro hK
    rw [conditionKalmanRank_iff] at hK
    have htop : Matrix.reachableSubmodule A B = ⊤ :=
      Matrix.isControllable_iff.mp
        ((Matrix.controllabilityRank_eq_card_iff_isControllable A B).mp (by simpa using hK))
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun w hw ↦ ?_
    have hnonneg : 0 ≤ w ⬝ᵥ (weightGramian d k T φ A B *ᵥ w) := by
      simpa using hpsd.dotProduct_mulVec_nonneg w
    by_contra hnot
    have hzero : w ⬝ᵥ (weightGramian d k T φ A B *ᵥ w) = 0 :=
      le_antisymm (le_of_not_gt hnot) hnonneg
    have h_vanish : ∀ t ∈ Set.Icc 0 T, w ᵥ* (NormedSpace.exp (φ t • A) * B) = 0 := by
      intro t₀ ht₀
      by_contra hne
      have hpos_pt : 0 < ∑ j : Fin k, (w ᵥ* (NormedSpace.exp (φ t₀ • A) * B)) j ^ 2 := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
      have hcont_fn :
          ContinuousOn (fun t ↦ ∑ j : Fin k, (w ᵥ* (NormedSpace.exp (φ t • A) * B)) j ^ 2)
            (Set.Icc 0 T) := by
        refine continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.pow ?_ 2
        simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum]
        refine continuousOn_finsetSum Finset.univ fun i _ ↦
          continuousOn_finsetSum Finset.univ fun r _ ↦ ?_
        exact continuousOn_const.mul
          (((continuous_matrixExp_smul_entry A i r).comp_continuousOn hφ).mul continuousOn_const)
      have hpos_int : 0 < ∫ t in (0 : ℝ)..T,
          ∑ j : Fin k, (w ᵥ* (NormedSpace.exp (φ t • A) * B)) j ^ 2 :=
        intervalIntegral.integral_pos hT hcont_fn
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨t₀, ht₀, hpos_pt⟩
      rw [← dotProduct_mulVec_weightGramian hT.le hφ A B w, hzero] at hpos_int
      exact lt_irrefl 0 hpos_int
    rcases hφ_nc with ⟨t₁, ht₁, t₂, ht₂, hne12⟩
    have hconn : IsConnected (φ '' Set.Icc 0 T) :=
      (isConnected_Icc hT.le).image φ hφ
    have ha_mem : min (φ t₁) (φ t₂) ∈ φ '' Set.Icc 0 T := by
      rcases le_total (φ t₁) (φ t₂) with h | h
      · rw [min_eq_left h]
        exact ⟨t₁, ht₁, rfl⟩
      · rw [min_eq_right h]
        exact ⟨t₂, ht₂, rfl⟩
    have hb_mem : max (φ t₁) (φ t₂) ∈ φ '' Set.Icc 0 T := by
      rcases le_total (φ t₁) (φ t₂) with h | h
      · rw [max_eq_right h]
        exact ⟨t₂, ht₂, rfl⟩
      · rw [max_eq_left h]
        exact ⟨t₁, ht₁, rfl⟩
    have hIcc_sub : Set.Icc (min (φ t₁) (φ t₂)) (max (φ t₁) (φ t₂)) ⊆ φ '' Set.Icc 0 T :=
      hconn.isPreconnected.ordConnected.out ha_mem hb_mem
    have hab : min (φ t₁) (φ t₂) < max (φ t₁) (φ t₂) := by
      rcases lt_or_gt_of_ne hne12 with hlt | hgt
      · simp [min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [min_eq_right hgt.le, max_eq_left hgt.le, hgt]
    have h_ab : ∀ s ∈ Set.Icc (min (φ t₁) (φ t₂)) (max (φ t₁) (φ t₂)),
        w ᵥ* (NormedSpace.exp (s • A) * B) = 0 := by
      intro s hs
      rcases hIcc_sub hs with ⟨t, ht, rfl⟩
      exact h_vanish t ht
    have h_all := vecMul_exp_pow_mul_eq_zero_of_Icc A B hab h_ab
    set a := min (φ t₁) (φ t₂)
    have ha_ab : a ∈ Set.Icc a (max (φ t₁) (φ t₂)) := ⟨le_rfl, hab.le⟩
    have hw'_eq0 : w ᵥ* NormedSpace.exp (a • A) = 0 :=
      eq_zero_of_forall_vecMul_pow_eq_zero htop fun m ↦ by
        simpa [Matrix.vecMul_vecMul] using h_all m a ha_ab
    have hinj : Function.Injective (NormedSpace.exp (a • A)).vecMul :=
      Matrix.vecMul_injective_iff_isUnit.mpr (Matrix.isUnit_exp (a • A))
    exact hw (hinj (by simpa using hw'_eq0))
  · intro hpd
    by_contra hnotK
    have hne_top : Matrix.reachableSubmodule A B ≠ ⊤ := by
      intro htop
      apply hnotK
      rw [conditionKalmanRank_iff]
      exact (Matrix.controllabilityRank_eq_card_iff_isControllable A B).mpr
        (Matrix.isControllable_iff.mpr htop) |>.trans (Fintype.card_fin d)
    rcases exists_ne_zero_orthogonal_of_reachableSubmodule_ne_top hne_top with ⟨w, hw_ne, hw_pow⟩
    have hpos := hpd.dotProduct_mulVec_pos hw_ne
    rw [star_trivial, dotProduct_mulVec_weightGramian hT.le hφ A B w] at hpos
    have hzero :
        ∫ t in (0 : ℝ)..T, ∑ j : Fin k, (w ᵥ* (NormedSpace.exp (φ t • A) * B)) j ^ 2 = 0 := by
      simp [vecMul_exp_mul_eq_zero_of_forall_pow A B hw_pow]
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos

/-- For `T > 0` and any continuous nonconstant scalar weight `φ` on `[0, T]`, the pair `(A, B)`
satisfies the Kalman controllability rank condition if and only if `weightGramian d k T φ A B` is
invertible. -/
theorem kalmanRank_iff_isUnit_weightGramian {d k : ℕ} {T : ℝ} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nc : ∃ t₁ ∈ Set.Icc 0 T, ∃ t₂ ∈ Set.Icc 0 T, φ t₁ ≠ φ t₂)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    ConditionKalmanRank d k A B ↔ IsUnit (weightGramian d k T φ A B) := by
  constructor
  · intro hK
    exact ((kalmanRank_iff_weightGramian_posDef hT hφ hφ_nc A B).mp hK).isUnit
  · intro hunit
    by_contra hnotK
    have hne_top : Matrix.reachableSubmodule A B ≠ ⊤ := by
      intro htop
      apply hnotK
      rw [conditionKalmanRank_iff]
      exact (Matrix.controllabilityRank_eq_card_iff_isControllable A B).mpr
        (Matrix.isControllable_iff.mpr htop) |>.trans (Fintype.card_fin d)
    rcases exists_ne_zero_orthogonal_of_reachableSubmodule_ne_top hne_top with ⟨w, hw_ne, hw_pow⟩
    have hmul_zero : weightGramian d k T φ A B *ᵥ w = 0 := by
      ext i
      let f : Fin d → Fin d → ℝ → ℝ := fun r c t ↦
        ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ) r c
      have hMint :
          ∀ j : Fin d, IntervalIntegrable (fun t ↦ f i j t * w j) MeasureTheory.volume 0 T :=
        fun j ↦ ((continuousOn_weightIntegrand_entry hφ A B i j).intervalIntegrable_of_Icc
          hT.le).mul_const (w j)
      simp only [Matrix.mulVec, dotProduct, weightGramian_apply, Pi.zero_apply]
      have h1 : (∑ j : Fin d, (∫ t in (0 : ℝ)..T, f i j t) * w j) =
          ∑ j : Fin d, ∫ t in (0 : ℝ)..T, f i j t * w j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← intervalIntegral.integral_mul_const]
      rw [h1, ← intervalIntegral.integral_finsetSum]
      · have hzero :
            ∫ t in (0 : ℝ)..T, ∑ j : Fin d, f i j t * w j = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          let C := NormedSpace.exp (φ t • A) * B
          have hCt : Cᵀ *ᵥ w = 0 := by
            rw [Matrix.mulVec_transpose]
            exact vecMul_exp_mul_eq_zero_of_forall_pow A B hw_pow (φ t)
          calc
            ∑ j : Fin d, f i j t * w j = ((C * Cᵀ) *ᵥ w) i := by
              simp [f, C, Matrix.mulVec, dotProduct]
            _ = (C *ᵥ (Cᵀ *ᵥ w)) i := by
              rw [← Matrix.mulVec_mulVec]
            _ = 0 := by
              simp [hCt]
        rw [hzero, intervalIntegral.integral_zero]
      · exact fun j _ ↦ hMint j
    exact hw_ne (Matrix.mulVec_injective_of_isUnit hunit (by simpa using hmul_zero))

private lemma perturbedPorousWeight_props {d : ℕ} {T m ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hm : 0 ≤ m) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Set.Icc 0 T)) :
    let φ : ℝ → ℝ := fun t ↦ -(∫ s in (0 : ℝ)..t, (‖v s‖ ^ m + ε))
    ContinuousOn φ (Set.Icc 0 T) ∧ ∃ t₁ ∈ Set.Icc 0 T, ∃ t₂ ∈ Set.Icc 0 T, φ t₁ ≠ φ t₂ := by
  let ψ : ℝ → ℝ := fun s ↦ ‖v s‖ ^ m + ε
  let φ : ℝ → ℝ := fun t ↦ -(∫ s in (0 : ℝ)..t, ψ s)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    (hv.norm.rpow_const fun _ _ ↦ Or.inr hm).add continuousOn_const
  have hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 T :=
    hψ_cont.intervalIntegrable_of_Icc hT.le
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    refine ContinuousOn.neg ?_
    simpa [Set.uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval' hψ_int (Set.left_mem_uIcc)
  have hpos_int : 0 < ∫ s in (0 : ℝ)..T, ψ s :=
    intervalIntegral.integral_pos hT hψ_cont
      (fun s _ ↦ add_nonneg (Real.rpow_nonneg (norm_nonneg _) m) hε.le)
      ⟨0, ⟨le_rfl, hT.le⟩, add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) m) hε⟩
  refine ⟨hφ_cont, 0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, ?_⟩
  simp only [intervalIntegral.integral_same, neg_zero]
  exact ne_of_gt (neg_lt_zero.mpr hpos_int)

/-- For `T > 0`, `ε > 0`, `0 ≤ m`, and a continuous curve `v` on `[0, T]`, the Kalman rank
condition holds for `(A, B)` if and only if `perturbedPorousGramian d k T m ε A B v` is positive
definite. -/
theorem kalmanRank_iff_perturbedPorousGramian_posDef {d k : ℕ} {T m ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hm : 0 ≤ m) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Set.Icc 0 T))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    ConditionKalmanRank d k A B ↔ (perturbedPorousGramian d k T m ε A B v).PosDef := by
  obtain ⟨hφ_cont, hφ_nc⟩ := perturbedPorousWeight_props hT hε hm hv
  rw [perturbedPorousGramian_def]
  exact kalmanRank_iff_weightGramian_posDef hT hφ_cont hφ_nc A B

/-- For `T > 0`, `ε > 0`, `0 ≤ m`, and a continuous curve `v` on `[0, T]`, the Kalman rank
condition holds for `(A, B)` if and only if `perturbedPorousGramian d k T m ε A B v` is
invertible. -/
theorem kalmanRank_iff_isUnit_perturbedPorousGramian {d k : ℕ} {T m ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hm : 0 ≤ m) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Set.Icc 0 T))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    ConditionKalmanRank d k A B ↔ IsUnit (perturbedPorousGramian d k T m ε A B v) := by
  obtain ⟨hφ_cont, hφ_nc⟩ := perturbedPorousWeight_props hT hε hm hv
  rw [perturbedPorousGramian_def]
  exact kalmanRank_iff_isUnit_weightGramian hT hφ_cont hφ_nc A B

/-- If `ConditionKalmanRank d k A B` holds, then `perturbedPorousGramian d k T m ε A B v` is
invertible for every `T > 0`, `ε > 0`, `0 ≤ m`, and continuous `v` on `[0, T]`. -/
theorem isUnit_perturbedPorousGramian_of_kalmanRank {d k : ℕ} {T m ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hm : 0 ≤ m) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Set.Icc 0 T))
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (hK : ConditionKalmanRank d k A B) :
    IsUnit (perturbedPorousGramian d k T m ε A B v) :=
  (kalmanRank_iff_isUnit_perturbedPorousGramian hT hε hm hv A B).mp hK

private lemma porousGramian_eq_weightGramian {d k : ℕ} (T m : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    porousGramian d k T m A B v =
      weightGramian d k T (fun t ↦ -(∫ s in (0 : ℝ)..t, ‖v s‖ ^ m)) A B := by
  ext i j
  simp only [porousGramian_apply, detGramian_apply, detGramianIntegrand_apply,
    weightGramian_apply]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hmat :
      (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, -(‖v s‖ ^ m • A) r c) =
        (-(∫ s in (0 : ℝ)..t, ‖v s‖ ^ m)) • A := by
    ext r c
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const, neg_mul]
  rw [hmat]

/-- If `ConditionKalmanRank d k A B` holds, `T > 0`, `0 ≤ m`, and `v` is continuous on `[0, T]`
and nonvanishing at some point of `[0, T]`, then `porousGramian d k T m A B v` is positive
definite. -/
theorem porousGramian_posDef_of_kalmanRank_of_nonvanishing {d k : ℕ} {T m : ℝ}
    (hT : 0 < T) (hm : 0 ≤ m) {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (Set.Icc 0 T)) (hv_nz : ∃ t₀ ∈ Set.Icc 0 T, v t₀ ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (hK : ConditionKalmanRank d k A B) :
    (porousGramian d k T m A B v).PosDef := by
  let ψ : ℝ → ℝ := fun s ↦ ‖v s‖ ^ m
  let φ : ℝ → ℝ := fun t ↦ -(∫ s in (0 : ℝ)..t, ψ s)
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
    hv.norm.rpow_const fun _ _ ↦ Or.inr hm
  have hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 T :=
    hψ_cont.intervalIntegrable_of_Icc hT.le
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    refine ContinuousOn.neg ?_
    simpa [Set.uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval' hψ_int (Set.left_mem_uIcc)
  rcases hv_nz with ⟨t₀, ht₀, hv₀⟩
  have hpos_t₀ : 0 < ψ t₀ :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hv₀) m
  have hpos_int : 0 < ∫ s in (0 : ℝ)..T, ψ s :=
    intervalIntegral.integral_pos hT hψ_cont
      (fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) m) ⟨t₀, ht₀, hpos_t₀⟩
  have hφ_nc : ∃ t₁ ∈ Set.Icc 0 T, ∃ t₂ ∈ Set.Icc 0 T, φ t₁ ≠ φ t₂ := by
    refine ⟨0, ⟨le_rfl, hT.le⟩, T, ⟨hT.le, le_rfl⟩, ?_⟩
    simp only [φ, intervalIntegral.integral_same, neg_zero]
    exact ne_of_gt (neg_lt_zero.mpr hpos_int)
  rw [porousGramian_eq_weightGramian]
  exact (kalmanRank_iff_weightGramian_posDef hT hφ_cont hφ_nc A B).mp hK

section Proposition23Witnesses

private def prop23WitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1

private def prop23WitnessB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private lemma prop23WitnessA_isSymm : prop23WitnessA.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prop23WitnessA]

private lemma prop23WitnessA_posDef : prop23WitnessA.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr prop23WitnessA_isSymm) fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (prop23WitnessA *ᵥ x) = (x 0 + x 1) ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, prop23WitnessA,
      Matrix.of_apply]
    norm_num
    ring
  rw [hquad]
  have hsum_nonneg : 0 ≤ (x 0 + x 1) ^ 2 + x 1 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine lt_of_le_of_ne hsum_nonneg (fun heq ↦ hx ?_)
  have hx1_sq : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  have hx01_sq : (x 0 + x 1) ^ 2 = 0 := by linarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp hx1_sq
  have hx01 : x 0 + x 1 = 0 := sq_eq_zero_iff.mp hx01_sq
  have hx0 : x 0 = 0 := by linarith
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

private lemma prop23Witness_kalmanRank :
    ConditionKalmanRank 2 1 prop23WitnessA prop23WitnessB := by
  rw [conditionKalmanRank_iff]
  have htop : Matrix.reachableSubmodule prop23WitnessA prop23WitnessB = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    let c₀ : Fin 1 → ℝ := fun _ ↦ 1
    have hm0 := Matrix.pow_mul_mulVec_mem_reachableSubmodule prop23WitnessA prop23WitnessB 0 c₀
    have hm1 := Matrix.pow_mul_mulVec_mem_reachableSubmodule prop23WitnessA prop23WitnessB 1 c₀
    have hv_eq :
        v = (v 0 - v 1) • ((prop23WitnessA ^ 0 * prop23WitnessB) *ᵥ c₀) +
          v 1 • ((prop23WitnessA ^ 1 * prop23WitnessB) *ᵥ c₀) := by
      ext i
      fin_cases i <;>
        simp [prop23WitnessA, prop23WitnessB, c₀, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm0) (Submodule.smul_mem _ _ hm1)
  have hctrl := (Matrix.controllabilityRank_eq_card_iff_isControllable
    prop23WitnessA prop23WitnessB).mpr (Matrix.isControllable_iff.mpr htop)
  simpa using hctrl

end Proposition23Witnesses

/-- Refutation under standard Lean axioms showing that for every `T > 0` and `m > 0`, there
exist a symmetric positive definite `2 × 2` matrix `A`, a `2 × 1` matrix `B` satisfying the Kalman
rank condition, and a continuous curve `v` (specifically `v = 0`) on `[0, T]` such that
`porousGramian 2 1 T m A B v` is not invertible. -/
theorem prop_p1_1_refuted :
    ∀ {T m : ℝ}, 0 < T → 0 < m →
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
        (v : ℝ → EuclideanSpace ℝ (Fin 2)),
        A.IsSymm ∧ A.PosDef ∧ ConditionKalmanRank 2 1 A B ∧
          ContinuousOn v (Set.Icc 0 T) ∧
          ¬ IsUnit (porousGramian 2 1 T m A B v) := by
  intro T m _ hm
  refine ⟨prop23WitnessA, prop23WitnessB, 0, prop23WitnessA_isSymm, prop23WitnessA_posDef,
    prop23Witness_kalmanRank, continuousOn_const, fun hunit ↦ ?_⟩
  let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have hmul_zero : porousGramian 2 1 T m prop23WitnessA prop23WitnessB 0 *ᵥ e₁ = 0 := by
    ext i
    have hrow : ∀ j : Fin 2, porousGramian 2 1 T m prop23WitnessA prop23WitnessB 0 i j =
        if i = 0 ∧ j = 0 then T else 0 := by
      intro j
      rw [porousGramian_eq_weightGramian]
      simp only [weightGramian_apply, Pi.zero_apply, norm_zero, Real.zero_rpow hm.ne',
        intervalIntegral.integral_zero, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
      have hBBt : (prop23WitnessB * prop23WitnessBᵀ) i j = if i = 0 ∧ j = 0 then 1 else 0 := by
        fin_cases i <;> fin_cases j <;> simp [prop23WitnessB, Matrix.mul_apply]
      simp only [hBBt, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      split_ifs <;> ring
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow, e₁, Pi.zero_apply]
    fin_cases i <;> simp
  have hinj := Matrix.mulVec_injective_of_isUnit hunit
  exact he₁_ne (hinj (by simpa using hmul_zero))

/-- Standing-hypothesis non-vacuity witness: the nondegenerate symmetric positive definite `2 × 2`
pair `(A, B)` satisfies `DetConditionI`, the Kalman rank condition, and invertibility of both the
perturbed porous-medium Gramian at `v = 0` and the unperturbed porous-medium Gramian along a
nonvanishing continuous curve `v` on `[0, 1]`. -/
theorem prop_p1_1_nonvacuity :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (v : ℝ → EuclideanSpace ℝ (Fin 2)),
      A.IsSymm ∧ A.PosDef ∧
        DetConditionI 2 (fun _ y ↦ ‖y‖ ^ (2 : ℝ) • A) ∧
        ConditionKalmanRank 2 1 A B ∧
        ContinuousOn v (Set.Icc 0 1) ∧
        IsUnit (perturbedPorousGramian 2 1 1 2 1 A B 0) ∧
        IsUnit (porousGramian 2 1 1 2 A B v) := by
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  have hv_cont : ContinuousOn v (Set.Icc 0 1) := continuousOn_const
  have hdetI : DetConditionI 2 (fun _ y ↦ ‖y‖ ^ (2 : ℝ) • prop23WitnessA) := by
    rw [detConditionI_iff]
    refine ⟨fun i j ↦ ?_, fun _ y ↦ prop23WitnessA_isSymm.smul _,
      fun _ y ↦ prop23WitnessA_posDef.posSemidef.smul (Real.rpow_nonneg (norm_nonneg y) 2)⟩
    have hnorm :
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (‖p.2‖ ^ (2 : ℝ) • prop23WitnessA) i j) =
          fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖p.2‖ ^ (2 : ℕ) * prop23WitnessA i j := by
      ext p
      simp
    rw [hnorm]
    exact ((contDiff_norm_sq ℝ).comp contDiff_snd).mul contDiff_const
  have hv_nz : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, v t₀ ≠ 0 := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, fun h0 ↦ ?_⟩
    have h00 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h0
    simp [v] at h00
  exact ⟨prop23WitnessA, prop23WitnessB, v, prop23WitnessA_isSymm, prop23WitnessA_posDef,
    hdetI, prop23Witness_kalmanRank, hv_cont,
    isUnit_perturbedPorousGramian_of_kalmanRank one_pos one_pos zero_le_two
      continuousOn_const prop23WitnessA prop23WitnessB prop23Witness_kalmanRank,
    (porousGramian_posDef_of_kalmanRank_of_nonvanishing one_pos zero_le_two hv_cont hv_nz
      prop23WitnessA prop23WitnessB prop23Witness_kalmanRank).isUnit⟩

end Papers.arxiv_2106_07585
