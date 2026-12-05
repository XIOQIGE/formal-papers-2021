module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Besbes, Yuri Fonseca, Ilan Lobel,
   "Contextual Inverse Optimization: Offline and Online Learning", arXiv:2106.14015 (v1),
   https://arxiv.org/abs/2106.14015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14015.Defs
public import Papers.arxiv_2106_14015.PointedOnline
public import PaperLib.Optimization.Conic.EllipsoidalCone
public import PaperLib.Optimization.Conic.EllipsoidalConeUpdate
public import PaperLib.Analysis.Matrix.GramCondition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Appendix A Applications and Source Discrepancy Disproofs

Formalization of Appendix A (`\label{sec:appl}`, `Proof_Appendix.tex:30-59`) and compiling
genuine-carrier errata counterexamples for `README.md#formalization-notes` Items 2a, 3, and 4 (Item
1 is formalized in
`GreedyCounterexample.lean` and Item 2b is formalized in `ConeUpdateErrata.lean`):

1. **Five Appendix A problem classes** reduced faithfully to `(IsBoundedCompact,
   IsUnitLipschitz, forwardOptSet)`: linear/adversarial knapsack, sequential buy/no-buy,
   queue-scheduling imitation learning, finite-MDP IRL, and structured prediction.
2. **Errata disproofs**: `not_coneUpdate_denom_fin_two` (Erratum 2a),
   `not_lemma_stopping_rule_nonisotropic`, `not_lemma_cone_updates_per_subspace_dim_thresh`, &
   `not_lemma_cone_updates_per_subspace_nonisotropic` (Erratum 3), and
   `not_lemma_cond_number_skip_first` (Erratum 4).
-/

public section

namespace Papers.arxiv_2106_14015

open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Shared Normalization, Matrix, and Coordinate Helpers -/

section Helpers

/-- Frobenius norm `‖A‖_F = √(∑ i j, (A i j)^2)` of a real matrix. -/
noncomputable def matrixFrobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2)

theorem matrixFrobNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := (rfl)

theorem matrixFrobNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixFrobNorm A := Real.sqrt_nonneg _

theorem matrixFrobNorm_eq_zero_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    matrixFrobNorm A = 0 ↔ A = 0 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)
  rw [matrixFrobNorm_def, Real.sqrt_eq_zero hnn, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by subst h; simp⟩
  ext i j; exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    sq_nonneg (A i k)).1 (h i (Finset.mem_univ i)) j (Finset.mem_univ j))

private lemma norm_sq_eq_sum_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖x‖ ^ 2 = ∑ i : Fin k, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_dotProduct {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_transpose_mulVec_le_frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ‖WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)‖ ≤ matrixFrobNorm A * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matrixFrobNorm_nonneg A) (norm_nonneg x)),
    norm_sq_eq_sum_sq, mul_pow, matrixFrobNorm_def,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j))]
  calc ∑ j : Fin n, (WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp) j) ^ 2
      ≤ ∑ j : Fin n, (∑ i : Fin m, (A i j) ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun i ↦ A i j) (fun i ↦ x.ofLp i)
        have hmul : (Aᵀ *ᵥ x.ofLp) j = ∑ i : Fin m, A i j * x.ofLp i := by
          simp [Matrix.mulVec, dotProduct]
        rwa [← hmul, ← norm_sq_eq_sum_sq x] at hcs
    _ = (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * ‖x‖ ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm]

private lemma isUnitLipschitz_frob_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsUnitLipschitz (fun x : EuclideanSpace ℝ (Fin m) ↦
      (matrixFrobNorm A)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp)) := by
  rw [isUnitLipschitz_iff]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← smul_sub,
    show WithLp.toLp 2 (Aᵀ *ᵥ x.ofLp) - WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) =
      WithLp.toLp 2 (Aᵀ *ᵥ (x - y).ofLp) by ext j; simp [Matrix.mulVec_sub],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (matrixFrobNorm_nonneg A))]
  by_cases h0 : matrixFrobNorm A = 0
  · simp [h0]
  · exact (mul_le_mul_of_nonneg_left (norm_toLp_transpose_mulVec_le_frob A (x - y))
      (inv_nonneg.2 (matrixFrobNorm_nonneg A))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul])

private lemma inner_frob_transpose_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (cStar : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    ⟪(matrixFrobNorm A)⁻¹ • WithLp.toLp 2 (Aᵀ *ᵥ (s • u).ofLp), cStar⟫_ℝ =
      (matrixFrobNorm A)⁻¹ * s * (u.ofLp ⬝ᵥ (A *ᵥ cStar.ofLp)) := by
  rw [real_inner_smul_left, inner_eq_dotProduct]
  have hmul : (Aᵀ *ᵥ (s • u).ofLp) ⬝ᵥ cStar.ofLp = s * (u.ofLp ⬝ᵥ (A *ᵥ cStar.ofLp)) := by
    rw [show (s • u).ofLp = s • u.ofLp from rfl, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm _ cStar.ofLp, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm (A *ᵥ cStar.ofLp) u.ofLp]
  change (matrixFrobNorm A)⁻¹ * ((Aᵀ *ᵥ (s • u).ofLp) ⬝ᵥ cStar.ofLp) = _; rw [hmul]; ring

private lemma isBoundedCompact_scale_of_diam {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {D : ℝ} (hD : 0 < D) (hne : X.Nonempty) (hcomp : IsCompact X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) :
    IsBoundedCompact n ((fun x : EuclideanSpace ℝ (Fin n) ↦ D⁻¹ • x) '' X) := by
  rw [isBoundedCompact_iff]; refine ⟨hne.image _, hcomp.image (continuous_const_smul D⁻¹), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hD.le)]
  exact (mul_le_mul_of_nonneg_left (hdiam x hx y hy) (inv_nonneg.2 hD.le)).trans_eq
    (inv_mul_cancel₀ hD.ne')

private lemma forwardOptSet_smul_iff_of_inner {n d : ℕ} {D α : ℝ} (hα : 0 < α)
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {cStar : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ u, ⟪f (D⁻¹ • u), cStar⟫_ℝ = -α * g u) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    (∀ y ∈ X, g y ≤ g x) ↔ D⁻¹ • x ∈ forwardOptSet cStar ((fun u ↦ D⁻¹ • u) '' X) f := by
  rw [mem_forwardOptSet_iff, and_iff_right ⟨x, hx, rfl⟩]; refine ⟨?_, fun hopt y hy ↦ ?_⟩
  · rintro hmax _ ⟨y, hy, rfl⟩; rw [hg x, hg y]; nlinarith [hmax y hy]
  · have hle := hopt (D⁻¹ • y) ⟨y, hy, rfl⟩; rw [hg x, hg y] at hle; nlinarith [hle]

/-- Append scalar coordinate `s` to `v : EuclideanSpace ℝ (Fin m)` in `Fin (m + 1)`. -/
def appendCoord {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.snoc v.ofLp s)

theorem appendCoord_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    appendCoord v s = WithLp.toLp 2 (Fin.snoc v.ofLp s) := (rfl)

@[simp, grind =]
theorem inner_appendCoord {m : ℕ} (z θ : EuclideanSpace ℝ (Fin m)) (p s : ℝ) :
    ⟪appendCoord z p, appendCoord θ s⟫_ℝ = ⟪z, θ⟫_ℝ + p * s := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, appendCoord_def]
  change (Fin.snoc z.ofLp p) ⬝ᵥ (Fin.snoc θ.ofLp s) = z.ofLp ⬝ᵥ θ.ofLp + p * s
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem appendCoord_ne_zero_of_last_ne {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : s ≠ 0) : appendCoord v s ≠ 0 := fun h0 ↦ hs <| by
  simpa [appendCoord_def] using
    congrArg (fun u : EuclideanSpace ℝ (Fin (m + 1)) ↦ u (Fin.last m)) h0

private lemma diag_inv_fin2 {w : Fin 2 → ℝ} (hw : ∀ i, 0 < w i) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (hw i).ne'

end Helpers

/-! ### 2. Appendix A Problem Classes (`sec:appl`) -/

section AppendixA

/-! #### 2.1 Adversarial / Linear Knapsack -/

/-- Unnormalized binary knapsack set `{x ∈ {0, 1}^J | x ⬝ᵥ p ≤ b}`. -/
def knapsackRawSet (J : ℕ) (p : Fin J → ℝ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin J)) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ x.ofLp ⬝ᵥ p ≤ b}

@[simp, grind =]
theorem mem_knapsackRawSet_iff {J : ℕ} {p : Fin J → ℝ} {b : ℝ} {x : EuclideanSpace ℝ (Fin J)} :
    x ∈ knapsackRawSet J p b ↔ (∀ j, x j = 0 ∨ x j = 1) ∧ x.ofLp ⬝ᵥ p ≤ b := Iff.rfl

theorem knapsackRawSet_nonempty_of_nonneg {J : ℕ} {p : Fin J → ℝ} {b : ℝ} (hb : 0 ≤ b) :
    (knapsackRawSet J p b).Nonempty := ⟨0, fun _ ↦ Or.inl rfl, by simpa using hb⟩

/-- Normalized knapsack feasible set `((√J)⁻¹ • ·) '' knapsackRawSet J p b`. -/
noncomputable def knapsackSet (J : ℕ) (p : Fin J → ℝ) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin J)) :=
  (fun x : EuclideanSpace ℝ (Fin J) ↦ (Real.sqrt J)⁻¹ • x) '' knapsackRawSet J p b

/-- Frobenius-normalized linear knapsack context `x ↦ -‖Z‖_F⁻¹ • (Zᵀ *ᵥ x)`. -/
noncomputable def knapsackContext (J d : ℕ) (Z : Matrix (Fin J) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin d) :=
  (matrixFrobNorm Z)⁻¹ • WithLp.toLp 2 (-(Zᵀ *ᵥ x.ofLp))

theorem knapsackContext_def (J d : ℕ) (Z : Matrix (Fin J) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) :
    knapsackContext J d Z x = (matrixFrobNorm Z)⁻¹ • WithLp.toLp 2 (-(Zᵀ *ᵥ x.ofLp)) := (rfl)

private lemma isCompact_knapsackRawSet (J : ℕ) (p : Fin J → ℝ) (b : ℝ) :
    IsCompact (knapsackRawSet J p b) := by
  let g : (Fin J → Bool) → EuclideanSpace ℝ (Fin J) :=
    fun f ↦ WithLp.toLp 2 fun j ↦ if f j then (1 : ℝ) else 0
  refine ((Set.finite_univ.image g).subset ?_).isCompact
  rintro x ⟨hx01, _⟩; refine ⟨fun j ↦ decide (x j = 1), Set.mem_univ _, ?_⟩
  ext j; rcases hx01 j with h | h <;> simp [g, h]

theorem isBoundedCompact_knapsackSet {J : ℕ} {p : Fin J → ℝ} {b : ℝ}
    (hne : (knapsackRawSet J p b).Nonempty) : IsBoundedCompact J (knapsackSet J p b) := by
  by_cases hJ : J = 0
  · subst hJ; rw [isBoundedCompact_iff]
    refine ⟨hne.image _, (isCompact_knapsackRawSet 0 p b).image (continuous_const_smul _), ?_⟩
    rintro a _ b' _; rw [Subsingleton.elim a b', sub_self, norm_zero]; exact zero_le_one
  · refine isBoundedCompact_scale_of_diam (Real.sqrt_pos.2 (Nat.cast_pos.2
      (Nat.pos_of_ne_zero hJ))) hne (isCompact_knapsackRawSet J p b) fun x hx y hy ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), norm_sq_eq_sum_sq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin J, ((x - y) j) ^ 2 ≤ ∑ _ : Fin J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          change (x j - y j) ^ 2 ≤ 1
          rcases (mem_knapsackRawSet_iff.1 hx).1 j with h | h <;>
            rcases (mem_knapsackRawSet_iff.1 hy).1 j with h' | h' <;> rw [h, h'] <;> norm_num
      _ = (J : ℝ) := by simp

theorem isUnitLipschitz_knapsackContext (J d : ℕ) (Z : Matrix (Fin J) (Fin d) ℝ) :
    IsUnitLipschitz (knapsackContext J d Z) := by
  rw [isUnitLipschitz_iff]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    show knapsackContext J d Z x - knapsackContext J d Z y =
        -((matrixFrobNorm Z)⁻¹ • WithLp.toLp 2 (Zᵀ *ᵥ x.ofLp) -
          (matrixFrobNorm Z)⁻¹ • WithLp.toLp 2 (Zᵀ *ᵥ y.ofLp)) by
      ext j; simp [knapsackContext_def]; ring, norm_neg]
  simpa [dist_eq_norm] using
    (isUnitLipschitz_iff.1 (isUnitLipschitz_frob_transpose Z)).dist_le_mul x y

theorem knapsack_forwardOptSet_iff {J d : ℕ} {p : Fin J → ℝ} {b : ℝ}
    (Z : Matrix (Fin J) (Fin d) ℝ) (cStar : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin J)} (hx : x ∈ knapsackRawSet J p b) :
    (∀ y ∈ knapsackRawSet J p b, y.ofLp ⬝ᵥ (Z *ᵥ cStar.ofLp) ≤ x.ofLp ⬝ᵥ (Z *ᵥ cStar.ofLp)) ↔
      (Real.sqrt J)⁻¹ • x ∈ forwardOptSet cStar (knapsackSet J p b) (knapsackContext J d Z) := by
  have hinner : ∀ u : EuclideanSpace ℝ (Fin J),
      ⟪knapsackContext J d Z ((Real.sqrt J)⁻¹ • u), cStar⟫_ℝ =
        -((matrixFrobNorm Z)⁻¹ * (Real.sqrt J)⁻¹) * (u.ofLp ⬝ᵥ (Z *ᵥ cStar.ofLp)) := fun u ↦ by
    rw [show knapsackContext J d Z ((Real.sqrt J)⁻¹ • u) = -((matrixFrobNorm Z)⁻¹ •
        WithLp.toLp 2 (Zᵀ *ᵥ ((Real.sqrt J)⁻¹ • u).ofLp)) by ext j; simp [knapsackContext_def],
      inner_neg_left, inner_frob_transpose_smul]; ring
  by_cases hJ : J = 0
  · subst hJ; rw [mem_forwardOptSet_iff, and_iff_right ⟨x, hx, rfl⟩]
    exact ⟨fun _ _ ⟨y, _, hy⟩ ↦ by rw [← hy, Subsingleton.elim x y],
      fun _ y _ ↦ by rw [Subsingleton.elim x y]⟩
  · by_cases hZ : Z = 0
    · rw [mem_forwardOptSet_iff, and_iff_right ⟨x, hx, rfl⟩]; simp [hZ, knapsackContext_def]
    · exact forwardOptSet_smul_iff_of_inner (mul_pos (inv_pos.2 (lt_of_le_of_ne
        (matrixFrobNorm_nonneg Z) (Ne.symm (mt matrixFrobNorm_eq_zero_iff.1 hZ))))
        (inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hJ))))) hinner hx

/-! #### 2.2 Sequential Customer Buy / No-Buy -/

/-- Binary feasible decision set `{0, 1} ⊆ ℝ^1`. -/
noncomputable def buyNoBuySet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {0, EuclideanSpace.single 0 (1 : ℝ)}

theorem buyNoBuySet_def :
    buyNoBuySet = ({0, EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1))) := (rfl)

theorem isBoundedCompact_buyNoBuySet : IsBoundedCompact 1 buyNoBuySet := isBoundedCompact_pair <|
  by rw [zero_sub, norm_neg]; simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0]

/-- Normalized buy/no-buy context `x ↦ -(x 0 / ‖(z, p)‖) • (z, p)`. -/
noncomputable def buyNoBuyContext {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (-(x 0) * ‖appendCoord z p‖⁻¹) • appendCoord z p

theorem buyNoBuyContext_def {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    buyNoBuyContext z p x = (-(x 0) * ‖appendCoord z p‖⁻¹) • appendCoord z p := (rfl)

/-- Normalized buy/no-buy true cost vector `c⋆ ∝ (θ, -1)` on the unit sphere `S^m`. -/
noncomputable def buyNoBuyCost {m : ℕ} (θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) := ‖appendCoord θ (-1)‖⁻¹ • appendCoord θ (-1)

theorem buyNoBuyCost_def {m : ℕ} (θ : EuclideanSpace ℝ (Fin m)) :
    buyNoBuyCost θ = ‖appendCoord θ (-1)‖⁻¹ • appendCoord θ (-1) := (rfl)

theorem buyNoBuyCost_mem_sphere {m : ℕ} (θ : EuclideanSpace ℝ (Fin m)) :
    buyNoBuyCost θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
  have hpos : 0 < ‖appendCoord θ (-1)‖ :=
    norm_pos_iff.2 (appendCoord_ne_zero_of_last_ne θ (by norm_num))
  rw [mem_sphere_zero_iff_norm, buyNoBuyCost_def, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']

theorem isUnitLipschitz_buyNoBuyContext {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) (p : ℝ) :
    IsUnitLipschitz (buyNoBuyContext z p) := by
  rw [isUnitLipschitz_iff]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    show buyNoBuyContext z p x - buyNoBuyContext z p y =
        (-((x - y) 0) * ‖appendCoord z p‖⁻¹) • appendCoord z p by
      simp only [buyNoBuyContext_def, ← sub_smul, PiLp.sub_apply]; ring_nf,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  have hnorm : ‖appendCoord z p‖⁻¹ * ‖appendCoord z p‖ ≤ 1 := by
    by_cases h0 : ‖appendCoord z p‖ = 0 <;> simp [h0]
  calc |(x - y) 0| * ‖appendCoord z p‖⁻¹ * ‖appendCoord z p‖
      = |(x - y) 0| * (‖appendCoord z p‖⁻¹ * ‖appendCoord z p‖) := by ring
    _ ≤ |(x - y) 0| * 1 := mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
    _ ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0

private lemma inner_buyNoBuyContext_cost {m : ℕ} (z θ : EuclideanSpace ℝ (Fin m)) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    ⟪buyNoBuyContext z p x, buyNoBuyCost θ⟫_ℝ =
      -(‖appendCoord z p‖⁻¹ * ‖appendCoord θ (-1)‖⁻¹) * (x 0 * (⟪z, θ⟫_ℝ - p)) := by
  rw [buyNoBuyContext_def, buyNoBuyCost_def, real_inner_smul_left, real_inner_smul_right,
    inner_appendCoord]; ring

theorem buyNoBuy_forwardOptSet_iff {m : ℕ} (z θ : EuclideanSpace ℝ (Fin m)) (p : ℝ)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ buyNoBuySet) :
    (∀ y ∈ buyNoBuySet, y 0 * (⟪z, θ⟫_ℝ - p) ≤ x 0 * (⟪z, θ⟫_ℝ - p)) ↔
      x ∈ forwardOptSet (buyNoBuyCost θ) buyNoBuySet (buyNoBuyContext z p) := by
  rw [mem_forwardOptSet_iff, and_iff_right hx]
  by_cases hzp : appendCoord z p = 0
  · have hctx : ∀ u, buyNoBuyContext z p u = 0 := fun u ↦ by
      rw [buyNoBuyContext_def, hzp, norm_zero, inv_zero, mul_zero, zero_smul]
    have hz : z = 0 := by
      ext i; simpa [appendCoord_def] using congrFun (congrArg WithLp.ofLp hzp) i.castSucc
    have hp : p = 0 := by
      simpa [appendCoord_def] using congrFun (congrArg WithLp.ofLp hzp) (Fin.last m)
    simp only [hctx, inner_zero_left, le_refl, implies_true, iff_true]; simp [hz, hp]
  · have hpos : 0 < ‖appendCoord z p‖⁻¹ * ‖appendCoord θ (-1)‖⁻¹ := mul_pos
      (inv_pos.2 (norm_pos_iff.2 hzp))
      (inv_pos.2 (norm_pos_iff.2 (appendCoord_ne_zero_of_last_ne θ (by norm_num))))
    refine ⟨fun hmax y hy ↦ ?_, fun hopt y hy ↦ ?_⟩
    · rw [inner_buyNoBuyContext_cost, inner_buyNoBuyContext_cost]; nlinarith [hmax y hy]
    · have hle := hopt y hy; rw [inner_buyNoBuyContext_cost, inner_buyNoBuyContext_cost] at hle
      nlinarith [hle]

theorem buy_mem_forwardOptSet_iff {m : ℕ} (z θ : EuclideanSpace ℝ (Fin m)) (p : ℝ) :
    EuclideanSpace.single 0 (1 : ℝ) ∈
        forwardOptSet (buyNoBuyCost θ) buyNoBuySet (buyNoBuyContext z p) ↔ p ≤ ⟪z, θ⟫_ℝ := by
  have he : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ∈ buyNoBuySet := by
    simp [buyNoBuySet_def]
  have he0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
    simp [EuclideanSpace.single]
  rw [← buyNoBuy_forwardOptSet_iff z θ p he]; refine ⟨fun h ↦ ?_, fun hp y hy ↦ ?_⟩
  · have h0 := h 0 (by simp [buyNoBuySet_def]); rw [he0] at h0; simp at h0; linarith
  · rcases hy with rfl | rfl
    · simpa [he0] using hp
    · exact le_rfl

/-! #### 2.3 Imitation Learning in Queue Scheduling -/

/-- Kronecker product `x ⊗ z ∈ ℝ^(m * n)` indexed via `finProdFinEquiv`. -/
def kronVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (m * n)) :=
  WithLp.toLp 2 (fun k ↦ let p := finProdFinEquiv.symm k; x p.1 * z p.2)

theorem kronVec_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    kronVec x z = WithLp.toLp 2 (fun k ↦ let p := finProdFinEquiv.symm k; x p.1 * z p.2) := (rfl)

/-- Matrix vectorization `vec(B) ∈ ℝ^(m * n)` paired with `kronVec`. -/
def vecMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : EuclideanSpace ℝ (Fin (m * n)) :=
  WithLp.toLp 2 (fun k ↦ let p := finProdFinEquiv.symm k; B p.1 p.2)

theorem vecMatrix_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    vecMatrix B = WithLp.toLp 2 (fun k ↦ let p := finProdFinEquiv.symm k; B p.1 p.2) := (rfl)

/-- Normalized queue-scheduling context `x ↦ ‖z‖⁻¹ • (x ⊗ z)`. -/
noncomputable def queueContext {m n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m * n)) := ‖z‖⁻¹ • kronVec x z

theorem queueContext_def {m n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    queueContext z x = ‖z‖⁻¹ • kronVec x z := (rfl)

/-- Normalized queue-scheduling cost vector `‖vec(B)‖⁻¹ • (-vec(B))`. -/
noncomputable def queueCost {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin (m * n)) := ‖vecMatrix B‖⁻¹ • (-vecMatrix B)

theorem queueCost_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    queueCost B = ‖vecMatrix B‖⁻¹ • (-vecMatrix B) := (rfl)

theorem inner_kronVec_neg_vecMatrix {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪kronVec x z, -vecMatrix B⟫_ℝ = -∑ i : Fin m, ∑ j : Fin n, x i * B i j * z j := by
  rw [inner_neg_right, inner_eq_dotProduct, dotProduct, kronVec_def, vecMatrix_def]
  have hsum : ∑ k : Fin (m * n), (x (finProdFinEquiv.symm k).1 * z (finProdFinEquiv.symm k).2) *
        (B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      ∑ p : Fin m × Fin n, x p.1 * B p.1 p.2 * z p.2 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ by dsimp; ring
  change -(∑ k : Fin (m * n), _) = _; rw [hsum, Fintype.sum_prod_type]

private lemma norm_kronVec {m n : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) : ‖kronVec x z‖ = ‖x‖ * ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg z)), mul_pow,
    norm_sq_eq_sum_sq, norm_sq_eq_sum_sq x, norm_sq_eq_sum_sq z]
  have hsum : ∑ i : Fin (m * n), (kronVec x z i) ^ 2 =
      ∑ p : Fin m × Fin n, (x p.1 * z p.2) ^ 2 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ (fun p ↦ (x p.1 * z p.2) ^ 2) fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type]
  calc ∑ i : Fin m, ∑ j : Fin n, (x i * z j) ^ 2
      = ∑ i : Fin m, (x i) ^ 2 * ∑ j : Fin n, (z j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin m, (x i) ^ 2) * (∑ j : Fin n, (z j) ^ 2) := by rw [← Finset.sum_mul]

theorem isUnitLipschitz_queueContext {m n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    IsUnitLipschitz (queueContext (m := m) z) := by
  rw [isUnitLipschitz_iff]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    show queueContext z x - queueContext z y = ‖z‖⁻¹ • kronVec (x - y) z by
      ext k; simp only [queueContext_def, kronVec_def, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]; ring,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)), norm_kronVec]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · rw [show ‖z‖⁻¹ * (‖x - y‖ * ‖z‖) = (‖z‖⁻¹ * ‖z‖) * ‖x - y‖ by ring, inv_mul_cancel₀ hz,
      one_mul]

theorem queue_forwardOptSet_iff {m n : ℕ} {D : ℝ} (hD : 0 < D)
    (X : Set (EuclideanSpace ℝ (Fin m))) (B : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ X) :
    (∀ y ∈ X, y.ofLp ⬝ᵥ (B *ᵥ z.ofLp) ≤ x.ofLp ⬝ᵥ (B *ᵥ z.ofLp)) ↔
      D⁻¹ • x ∈ forwardOptSet (queueCost B) ((fun u ↦ D⁻¹ • u) '' X) (queueContext z) := by
  have hinner : ∀ u : EuclideanSpace ℝ (Fin m),
      ⟪queueContext z (D⁻¹ • u), queueCost B⟫_ℝ =
        -(D⁻¹ * ‖z‖⁻¹ * ‖vecMatrix B‖⁻¹) * (u.ofLp ⬝ᵥ (B *ᵥ z.ofLp)) := fun u ↦ by
    have hsmul : kronVec (D⁻¹ • u) z = D⁻¹ • kronVec u z := by ext k; simp [kronVec_def]; ring
    have hdot : ∑ i : Fin m, ∑ j : Fin n, u i * B i j * z j = u.ofLp ⬝ᵥ (B *ᵥ z.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [queueContext_def, queueCost_def, hsmul, smul_smul, real_inner_smul_left,
      real_inner_smul_right, inner_kronVec_neg_vecMatrix, hdot]; ring
  by_cases hzB : ‖z‖ = 0 ∨ ‖vecMatrix B‖ = 0
  · rw [mem_forwardOptSet_iff, and_iff_right ⟨x, hx, rfl⟩]
    rcases hzB with hz | hB
    · simp [norm_eq_zero.1 hz, queueContext_def]
    · have hB0 : vecMatrix B = 0 := norm_eq_zero.1 hB
      have hBm : B = 0 := by
        ext i j; change B i j = 0
        have hij : (vecMatrix B) (finProdFinEquiv (i, j)) = 0 := by rw [hB0]; rfl
        simpa only [vecMatrix_def, Equiv.symm_apply_apply] using hij
      have h0 : (WithLp.toLp 2 fun _ : Fin (m * n) ↦ (0 : ℝ)) = 0 := rfl
      simp [hBm, queueCost_def, vecMatrix_def, h0]
  · push Not at hzB
    exact forwardOptSet_smul_iff_of_inner (mul_pos (mul_pos (inv_pos.2 hD) (inv_pos.2
      (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzB.1)))) (inv_pos.2
      (lt_of_le_of_ne (norm_nonneg (vecMatrix B)) (Ne.symm hzB.2)))) hinner hx

/-! #### 2.4 Inverse Reinforcement Learning in Finite MDPs -/

/-- Nonnegative box `[0, M]^{S × A}` for state-action occupation measures. -/
def mdpBoxSet (S A : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin (S * A))) :=
  {x | ∀ k, x k ∈ Set.Icc 0 M}

/-- Discounted finite-MDP Bellman flow-conservation polytope for occupation measures. -/
def mdpBellmanSet (S A : ℕ) (γ : ℝ) (ν : Fin S → ℝ) (P : Fin S → Fin A → Fin S → ℝ) :
    Set (EuclideanSpace ℝ (Fin (S * A))) :=
  {x | (∀ k, 0 ≤ x k) ∧ ∀ s' : Fin S, ∑ a : Fin A, x (finProdFinEquiv (s', a)) =
    ν s' + γ * ∑ s : Fin S, ∑ a : Fin A, P s a s' * x (finProdFinEquiv (s, a))}

theorem isClosed_mdpBellmanSet (S A : ℕ) (γ : ℝ) (ν : Fin S → ℝ)
    (P : Fin S → Fin A → Fin S → ℝ) : IsClosed (mdpBellmanSet S A γ ν P) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin (S * A)) | ∀ k, 0 ≤ x k} := by
    rw [show {x : EuclideanSpace ℝ (Fin (S * A)) | ∀ k, 0 ≤ x k} =
        ⋂ k, {x : EuclideanSpace ℝ (Fin (S * A)) | 0 ≤ x k} by ext; simp]
    exact isClosed_iInter fun k ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (S * A) ↦ ℝ) k)
  let L : Fin S → EuclideanSpace ℝ (Fin (S * A)) →ₗ[ℝ] ℝ := fun s' ↦
    { toFun := fun x ↦ (∑ a : Fin A, x (finProdFinEquiv (s', a))) -
        γ * ∑ s : Fin S, ∑ a : Fin A, P s a s' * x (finProdFinEquiv (s, a))
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum1 : ∑ a : Fin A, r * x (finProdFinEquiv (s', a)) =
            r * ∑ a : Fin A, x (finProdFinEquiv (s', a)) := by rw [Finset.mul_sum]
        have hsum2 : ∑ s : Fin S, ∑ a : Fin A, P s a s' * (r * x (finProdFinEquiv (s, a))) =
            r * ∑ s : Fin S, ∑ a : Fin A, P s a s' * x (finProdFinEquiv (s, a)) := by
          simp_rw [mul_left_comm (P _ _ _) r, ← Finset.mul_sum]
        rw [hsum1, hsum2]; ring }
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin (S * A)) | ∀ s' : Fin S,
      ∑ a : Fin A, x (finProdFinEquiv (s', a)) =
        ν s' + γ * ∑ s : Fin S, ∑ a : Fin A, P s a s' * x (finProdFinEquiv (s, a))} := by
    rw [show {x : EuclideanSpace ℝ (Fin (S * A)) | ∀ s' : Fin S,
        ∑ a : Fin A, x (finProdFinEquiv (s', a)) =
          ν s' + γ * ∑ s : Fin S, ∑ a : Fin A, P s a s' * x (finProdFinEquiv (s, a))} =
        ⋂ s' : Fin S, (L s') ⁻¹' {ν s'} by
      ext x; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, L,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
    exact isClosed_iInter fun s' ↦
      isClosed_singleton.preimage (L s').continuous_of_finiteDimensional
  exact h1.inter h2

theorem mdpBellmanSet_subset_mdpBoxSet {S A : ℕ} {γ : ℝ}
    {ν : Fin S → ℝ} (hν : ∑ s : Fin S, ν s = 1) {P : Fin S → Fin A → Fin S → ℝ}
    (hP : ∀ s a, ∑ s' : Fin S, P s a s' = 1) :
    mdpBellmanSet S A γ ν P ⊆ mdpBoxSet S A (1 - γ)⁻¹ := by
  intro x ⟨hx0, hxbell⟩ k; refine ⟨hx0 k, ?_⟩
  have hsum_eq : ∑ s' : Fin S, ∑ a : Fin A, x (finProdFinEquiv (s', a)) =
      ∑ k' : Fin (S * A), x k' := by
    rw [← Fintype.sum_prod_type (fun p : Fin S × Fin A ↦ x (finProdFinEquiv p))]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl
  have hflow : ∑ k' : Fin (S * A), x k' = 1 + γ * ∑ k' : Fin (S * A), x k' := calc
    ∑ k' : Fin (S * A), x k' = ∑ s' : Fin S, ∑ a : Fin A, x (finProdFinEquiv (s', a)) :=
      hsum_eq.symm
    _ = ∑ s' : Fin S, (ν s' + γ * ∑ s : Fin S, ∑ a : Fin A,
          P s a s' * x (finProdFinEquiv (s, a))) := Finset.sum_congr rfl fun s' _ ↦ hxbell s'
    _ = 1 + γ * ∑ s : Fin S, ∑ a : Fin A,
          (∑ s' : Fin S, P s a s') * x (finProdFinEquiv (s, a)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν]; congr 2; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul]
    _ = 1 + γ * ∑ k' : Fin (S * A), x k' := by simp_rw [hP, one_mul]; rw [hsum_eq]
  have htot : ∑ k' : Fin (S * A), x k' = (1 - γ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linarith : (1 - γ) * ∑ k' : Fin (S * A), x k' = 1)
  exact (Finset.single_le_sum (fun k' _ ↦ hx0 k') (Finset.mem_univ k)).trans_eq htot

/-- Scale factor `max 1 (M * √(S * A))` normalizing `mdpBoxSet S A M` to diameter `≤ 1`. -/
noncomputable def mdpScale (S A : ℕ) (M : ℝ) : ℝ := max 1 (M * Real.sqrt (S * A))

/-- Normalized MDP occupation-measure set `((mdpScale S A M)⁻¹ • ·) '' X`. -/
noncomputable def mdpSet (S A : ℕ) (M : ℝ) (X : Set (EuclideanSpace ℝ (Fin (S * A)))) :
    Set (EuclideanSpace ℝ (Fin (S * A))) :=
  (fun x : EuclideanSpace ℝ (Fin (S * A)) ↦ (mdpScale S A M)⁻¹ • x) '' X

/-- Frobenius-normalized IRL feature map `x ↦ ‖Φ‖_F⁻¹ • (Φᵀ *ᵥ x)`. -/
noncomputable def mdpContext (S A d : ℕ) (Φ : Matrix (Fin (S * A)) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin (S * A))) : EuclideanSpace ℝ (Fin d) :=
  (matrixFrobNorm Φ)⁻¹ • WithLp.toLp 2 (Φᵀ *ᵥ x.ofLp)

theorem mdpContext_def (S A d : ℕ) (Φ : Matrix (Fin (S * A)) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin (S * A))) :
    mdpContext S A d Φ x = (matrixFrobNorm Φ)⁻¹ • WithLp.toLp 2 (Φᵀ *ᵥ x.ofLp) := (rfl)

private lemma norm_le_of_sq_le_mul {S A : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {v : EuclideanSpace ℝ (Fin (S * A))} (hv : ∀ k, (v k) ^ 2 ≤ M ^ 2) :
    ‖v‖ ≤ M * Real.sqrt (S * A) := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eq_sum_sq]
  have hsq : ∑ k : Fin (S * A), (v k) ^ 2 ≤ M ^ 2 * (S * A : ℝ) :=
    (Finset.sum_le_sum fun k _ ↦ hv k).trans_eq (by simp [mul_comm, Nat.cast_mul])
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM])

theorem isBoundedCompact_mdpSet {S A : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {X : Set (EuclideanSpace ℝ (Fin (S * A)))} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hsub : X ⊆ mdpBoxSet S A M) : IsBoundedCompact (S * A) (mdpSet S A M X) := by
  have hball : X ⊆ Metric.closedBall 0 (M * Real.sqrt (S * A)) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_sq_le_mul hM fun k ↦ by have hk := hsub hx k; nlinarith [hk.1, hk.2]
  exact isBoundedCompact_scale_of_diam (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hne
    (IsCompact.of_isClosed_subset (isCompact_closedBall _ _) hclosed hball) fun x hx y hy ↦
      (norm_le_of_sq_le_mul hM fun k ↦ by
        have hxk := hsub hx k; have hyk := hsub hy k
        change (x k - y k) ^ 2 ≤ M ^ 2; nlinarith [hxk.1, hxk.2, hyk.1, hyk.2]).trans
        (le_max_right _ _)

theorem isUnitLipschitz_mdpContext (S A d : ℕ) (Φ : Matrix (Fin (S * A)) (Fin d) ℝ) :
    IsUnitLipschitz (mdpContext S A d Φ) := isUnitLipschitz_frob_transpose Φ

theorem mdp_forwardOptSet_iff {S A d : ℕ} (M : ℝ) (X : Set (EuclideanSpace ℝ (Fin (S * A))))
    (Φ : Matrix (Fin (S * A)) (Fin d) ℝ) (cStar : EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin (S * A))} (hx : x ∈ X) :
    (∀ y ∈ X, x.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp) ≤ y.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp)) ↔
      (mdpScale S A M)⁻¹ • x ∈ forwardOptSet cStar (mdpSet S A M X) (mdpContext S A d Φ) := by
  have hD : 0 < mdpScale S A M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinner : ∀ u : EuclideanSpace ℝ (Fin (S * A)),
      ⟪mdpContext S A d Φ ((mdpScale S A M)⁻¹ • u), cStar⟫_ℝ =
        -((matrixFrobNorm Φ)⁻¹ * (mdpScale S A M)⁻¹) * (-(u.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp))) :=
    fun u ↦ by rw [mdpContext_def, inner_frob_transpose_smul]; ring
  by_cases hΦ : Φ = 0
  · rw [mem_forwardOptSet_iff, and_iff_right ⟨x, hx, rfl⟩]; simp [hΦ, mdpContext_def]
  · rw [show (∀ y ∈ X, x.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp) ≤ y.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp)) ↔
        ∀ y ∈ X, -(y.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp)) ≤ -(x.ofLp ⬝ᵥ (Φ *ᵥ cStar.ofLp)) from
      forall₂_congr fun _ _ ↦ neg_le_neg_iff.symm]
    exact forwardOptSet_smul_iff_of_inner (mul_pos (inv_pos.2 (lt_of_le_of_ne
      (matrixFrobNorm_nonneg Φ) (Ne.symm (mt matrixFrobNorm_eq_zero_iff.1 hΦ))))
      (inv_pos.2 hD)) hinner hx

/-! #### 2.5 Structured Prediction -/

/-- Parametric structured prediction score `g(x, z) = -⟪f z x, c⋆⟫`. -/
noncomputable def structuredScore {Z : Type*} {n d : ℕ}
    (f : Z → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (cStar : EuclideanSpace ℝ (Fin d)) (z : Z) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪f z x, cStar⟫_ℝ

theorem structuredScore_def {Z : Type*} {n d : ℕ}
    (f : Z → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (cStar : EuclideanSpace ℝ (Fin d)) (z : Z) (x : EuclideanSpace ℝ (Fin n)) :
    structuredScore f cStar z x = -⟪f z x, cStar⟫_ℝ := (rfl)

/-- Normalized output set `(D⁻¹ • ·) '' X` for structured prediction. -/
noncomputable def structuredNormalizedSet {n : ℕ} (D : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun x : EuclideanSpace ℝ (Fin n) ↦ D⁻¹ • x) '' X

/-- Normalized context map `u ↦ (L * D)⁻¹ • f (D • u)` for nonlinear structured prediction. -/
noncomputable def structuredNormalizedContext {n d : ℕ} (D L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) := (L * D)⁻¹ • f (D • u)

theorem isBoundedCompact_structuredNormalizedSet {n : ℕ} {D : ℝ} (hD : 0 < D)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty) (hcomp : IsCompact X)
    (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) :
    IsBoundedCompact n (structuredNormalizedSet D X) :=
  isBoundedCompact_scale_of_diam hD hne hcomp hdiam

theorem isUnitLipschitz_structuredNormalizedContext {n d : ℕ} {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) :
    IsUnitLipschitz (structuredNormalizedContext D L f) := by
  rw [isUnitLipschitz_iff]; refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  change ‖(L * D)⁻¹ • f (D • u) - (L * D)⁻¹ • f (D • v)‖ ≤ ‖u - v‖
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (mul_nonneg hL.le hD.le))]
  have hlip : ‖f (D • u) - f (D • v)‖ ≤ L * D * ‖u - v‖ := (hf (D • u) (D • v)).trans_eq
    (by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hD.le]; ring)
  exact (mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 (mul_nonneg hL.le hD.le))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hL hD).ne', one_mul])

theorem structured_forwardOptSet_iff {Z : Type*} {n d : ℕ} {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (X : Z → Set (EuclideanSpace ℝ (Fin n)))
    (f : Z → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (cStar : EuclideanSpace ℝ (Fin d)) (z : Z) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X z) :
    (∀ y ∈ X z, structuredScore f cStar z y ≤ structuredScore f cStar z x) ↔
      D⁻¹ • x ∈ forwardOptSet cStar (structuredNormalizedSet D (X z))
        (structuredNormalizedContext D L (f z)) := by
  have hinner : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪structuredNormalizedContext D L (f z) (D⁻¹ • u), cStar⟫_ℝ =
        -(L * D)⁻¹ * structuredScore f cStar z u := fun u ↦ by
    change ⟪(L * D)⁻¹ • f z (D • (D⁻¹ • u)), cStar⟫_ℝ = _
    rw [smul_smul, mul_inv_cancel₀ hD.ne', one_smul, real_inner_smul_left, structuredScore_def]
    ring
  exact forwardOptSet_smul_iff_of_inner (inv_pos.2 (mul_pos hL hD)) hinner hx

end AppendixA

/-! ### 3. Compiling Genuine-Carrier Errata Disproofs (`README.md#formalization-notes` Items 2–4) -/

section ErrataDisproofs

/-! #### 3.1 Erratum 2a: Rank-One Formula Division by Zero at `p = 2` -/

/-- **Erratum 2a (`ConeUpdate`, Algorithm 1)**: at `p = 2` (`d = 2`, `m = p - 1 = 1`), the
rank-one factor denominator `((p : ℝ) - 1) ^ 2 - 1` vanishes, sending the naive rank-one formula
to `0`, whereas `Optimization.ellipsoidCutMatrix 1 W u β = ((1 - β) ^ 2 / 4) • W`. -/
theorem not_coneUpdate_denom_fin_two (W : Matrix (Fin 1) (Fin 1) ℝ) (b u : Fin 1 → ℝ) (β : ℝ) :
    ((2 : ℝ) - 1) ^ 2 - 1 = 0 ∧
      ((((2 : ℝ) - 1) ^ 2 / (((2 : ℝ) - 1) ^ 2 - 1) * (1 - β ^ 2)) •
        (W - (2 * (1 + ((2 : ℝ) - 1) * β) / ((2 : ℝ) * (1 + β))) •
          Matrix.vecMulVec b b)) = 0 ∧
      Optimization.ellipsoidCutMatrix 1 W u β = ((1 - β) ^ 2 / 4) • W := by
  have hdenom : ((2 : ℝ) - 1) ^ 2 - 1 = 0 := by norm_num
  refine ⟨hdenom, ?_, Optimization.ellipsoidCutMatrix_one W u β⟩
  rw [hdenom, div_zero, zero_mul, zero_smul]

/-! #### 3.2 Erratum 3: Threshold Dimension and Isotropy in Lemmas 5 and 9 -/

/-- **Erratum 3b (`lemma:stopping_rule`, `OPL_Section_4.tex:208`)**: omitting the isotropy
assumption `W₁ = r₀ • I_{d-1}` invalidates the zero-update and `≤ ε` regret claims of Lemma 5:
at `n = 3, d = 3, T = 1, ε = 1/2`, `w = ![(1/50)^2, 2]` satisfies
`λ_1(diag w) ≤ (ε / (10 (d - 1)))^2`, `C₀ = {cStar}` satisfies closedness, weak geodesic
convexity, and `C₀ ⊆ E(diag w, I_3)`, yet `coneTrace` executes `1 ≠ 0` update and period-0
regret equals `33 / 50 > 1 / 2 = ε`. -/
theorem not_lemma_stopping_rule_nonisotropic :
    let d : ℕ := 3; let n : ℕ := 3; let T : ℕ := 1; let ε : ℝ := 1 / 2
    have hd : 2 ≤ d := by decide
    have hε : 0 < ε := by norm_num
    let w : Fin 2 → ℝ := ![(1 / 50 : ℝ) ^ 2, 2]
    have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
    let s₀ : PointedConeState 3 :=
      { weights := w, weights_pos := hw, basis := 1, basis_orth := by simp, updates := 0 }
    let cStar : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨!₂[3 / 5, 0, 4 / 5], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
    let C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := {cStar}
    let Xseq : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun _ ↦ {0, !₂[-1 / 10, 0, 9 / 10]}
    let fseq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ x ↦ x
    let xStarSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    s₀.updates = 0 ∧
      minDiagEig hd s₀.weights ≤ (ε / (10 * ((d : ℝ) - 1))) ^ 2 ∧
      cStar ∈ C₀ ∧ IsClosed C₀ ∧ InnerProductGeometry.IsWeaklyGeodesicallyConvex C₀ ∧
      (Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) '' C₀ ⊆
        ellipsoidalConeD hd (Matrix.diagonal s₀.weights) s₀.basis ∧
      (∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
        xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t)) ∧
      (coneTrace hd ε hε s₀ Xseq fseq xStarSeq T).updates ≠ 0 ∧
      ε < ⟪fseq 0 (playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq 0) -
        fseq 0 (xStarSeq 0), cStar.1⟫_ℝ := by
  intro d n T ε hd hε w hw s₀ cStar C₀ Xseq fseq xStarSeq
  have hmin : minDiagEig hd s₀.weights ≤ (ε / (10 * ((d : ℝ) - 1))) ^ 2 := by
    dsimp only [d]
    rw [minDiagEig_def]
    have hq := (Matrix.isHermitian_diagonal w).eigenvaluesInc_zero_le_rayleighQuotient
      (fun h0 ↦ by have h1 := congrFun h0 0; simp at h1 :
        (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ 0)
    have hrq : Matrix.rayleighQuotient (Matrix.diagonal w) (Pi.single 0 (1 : ℝ)) = w 0 := by
      simp [Matrix.rayleighQuotient_def]
    exact (hq.trans_eq hrq).trans (by norm_num [w, ε])
  have hconv : InnerProductGeometry.IsWeaklyGeodesicallyConvex C₀ := by
    rw [InnerProductGeometry.isWeaklyGeodesicallyConvex_iff]
    refine ⟨fun u hu w' hw' hne _ ↦ ?_, fun u hu hnu ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hu hw'; subst hu; subst hw'; exact absurd rfl hne
    · rw [Set.mem_singleton_iff] at hu hnu
      have h0 : (cStar : EuclideanSpace ℝ (Fin 3)) = 0 := by
        have heq : -(cStar : EuclideanSpace ℝ (Fin 3)) = (cStar : EuclideanSpace ℝ (Fin 3)) := by
          simpa [hu] using congrArg Subtype.val hnu
        have h2 : (2 : ℝ) • (cStar : EuclideanSpace ℝ (Fin 3)) = 0 := by
          calc (2 : ℝ) • (cStar : EuclideanSpace ℝ (Fin 3))
              = (cStar : EuclideanSpace ℝ (Fin 3)) + (cStar : EuclideanSpace ℝ (Fin 3)) :=
                two_smul ℝ _
            _ = (cStar : EuclideanSpace ℝ (Fin 3)) + (-(cStar : EuclideanSpace ℝ (Fin 3))) := by
                nth_rw 2 [← heq]
            _ = 0 := add_neg_cancel _
        exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
      exact absurd h0 (by simp [cStar])
  have hsub : (Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) '' C₀ ⊆
      ellipsoidalConeD hd (Matrix.diagonal s₀.weights) s₀.basis := by
    rintro _ ⟨c, hc, rfl⟩; rw [Set.mem_singleton_iff.1 hc, mem_ellipsoidalConeD_iff]
    dsimp only [d]
    simp only [s₀, Matrix.transpose_one, Matrix.one_mulVec, diag_inv_fin2 hw, dotProduct,
      Matrix.mulVec_diagonal]
    rw [Fin.sum_univ_two]
    have hc0 : (castSuccIso hd cStar.1).ofLp 0 = 3 / 5 := by simp [castSuccIso_apply, cStar]
    have htail_eq : Fin.tail (castSuccIso hd cStar.1).ofLp = ![0, 4 / 5] := by
      ext i; fin_cases i <;> simp [Fin.tail, castSuccIso_apply, cStar]
    rw [hc0, htail_eq]; norm_num [w]
  set x₁ : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 10, 0, 9 / 10]
  have hx₁_norm : ‖x₁‖ ^ 2 = 82 / 100 := by
    rw [norm_sq_eq_sum_sq, Fin.sum_univ_three]; simp [x₁]; norm_num
  have hx₁_le : ‖0 - x₁‖ ≤ 1 := by
    rw [zero_sub, norm_neg]; nlinarith [norm_nonneg x₁]
  have hvalid : ∀ t < T, IsBoundedCompact n (Xseq t) ∧ IsUnitLipschitz (fseq t) ∧
      xStarSeq t ∈ forwardOptSet cStar.1 (Xseq t) (fseq t) := fun t _ ↦ by
    refine ⟨isBoundedCompact_pair hx₁_le, isUnitLipschitz_iff.2 LipschitzWith.id,
      mem_forwardOptSet_iff.2 ⟨Or.inl rfl, fun y hy ↦ ?_⟩⟩
    rcases Set.mem_insert_iff.1 hy with rfl | hy'
    · exact le_rfl
    · rw [Set.mem_singleton_iff.1 hy']; simp [fseq, xStarSeq, cStar, PiLp.inner_apply,
        Fin.sum_univ_three]; norm_num
  have hact0 : playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq 0 = x₁ := by
    have hpi := playAction_coneUpdatePolicy_mem hd ε hε s₀ Xseq fseq xStarSeq (t := 0)
      (hvalid 0 zero_lt_one).1 (hvalid 0 zero_lt_one).2.1
    rw [coneTrace_zero, mem_forwardOptSet_iff] at hpi
    have hproxy : (pointedConeProxyCost hd s₀).1 = !₂[1, 0, 0] := by
      rw [pointedConeProxyCost_coe]; ext i; fin_cases i <;> simp [s₀, castSuccIso_symm_apply]
    rcases Set.mem_insert_iff.1 hpi.1 with h0 | hx
    · have hle := hpi.2 x₁ (Or.inr rfl)
      rw [h0, hproxy] at hle
      simp [fseq, x₁, PiLp.inner_apply, Fin.sum_univ_three] at hle
      linarith
    · exact Set.mem_singleton_iff.1 hx
  have hreg : ε < ⟪fseq 0 (playAction (coneUpdatePolicy n d hd ε hε s₀) Xseq fseq xStarSeq 0) -
      fseq 0 (xStarSeq 0), cStar.1⟫_ℝ := by
    rw [hact0]; simp [fseq, xStarSeq, x₁, cStar, ε, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  have hup : (coneTrace hd ε hε s₀ Xseq fseq xStarSeq T).updates ≠ 0 := by
    dsimp only [T]
    rw [coneTrace_succ, coneTrace_zero, hact0, pointedConeStep_def]
    set δ := effectiveDiff (fseq 0) x₁ (xStarSeq 0)
    have hδ_eq : δ = ‖x₁‖⁻¹ • x₁ := by simp [δ, fseq, xStarSeq, effectiveDiff_def]
    have hdir : Optimization.ellipsoidalConeUpdateDir s₀.basis (castSuccIso hd δ) =
        ![0, ‖x₁‖⁻¹ * (9 / 10)] := by
      ext i; fin_cases i <;>
        simp [Optimization.ellipsoidalConeUpdateDir_def, s₀, hδ_eq, castSuccIso_apply, x₁,
          Fin.tail]
    have hq_gt : ε ^ 2 < Optimization.ellipsoidalConeUpdateDir s₀.basis (castSuccIso hd δ) ⬝ᵥ
        (Matrix.diagonal s₀.weights *ᵥ
          Optimization.ellipsoidalConeUpdateDir s₀.basis (castSuccIso hd δ)) := by
      rw [hdir]
      simp only [dotProduct, Matrix.mulVec_diagonal, s₀, w]
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show 0 * ((1 / 50 : ℝ) ^ 2 * 0) + ‖x₁‖⁻¹ * (9 / 10) * (2 * (‖x₁‖⁻¹ * (9 / 10))) =
          ((9 / 10 : ℝ) ^ 2 * 2) / ‖x₁‖ ^ 2 by ring, hx₁_norm]
      norm_num [ε]
    rw [pointedConeStepDir_updates_of_lt hd ε hε s₀ hq_gt]
    simp [s₀]
  exact ⟨rfl, hmin, rfl, isClosed_singleton, hconv, hsub, hvalid, hup, hreg⟩

/-- **Erratum 3a (`lemma:cone_updates_per_subspace`, `OPL_Section_5.tex:60-66`)**: using `d - 1`
instead of `p` in the lower threshold allows `(ε / (10 * (d - 1)))^2 < λ_1(W)` while the
claimed upper bound `20 * (p - 1)^2 * log(10 * p * tan α(E(W, U)) / ε)` is strictly negative,
making the bound impossible for any update count `I : ℕ`. -/
theorem not_lemma_cone_updates_per_subspace_dim_thresh :
    let d : ℕ := 4; let p : ℕ := 2; let ε : ℝ := 1
    let w : Fin 1 → ℝ := ![(1 / 25 : ℝ) ^ 2]; let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    (ε / (10 * ((d : ℝ) - 1))) ^ 2 < w 0 ∧
      20 * ((p : ℝ) - 1) ^ 2 *
        Real.log (10 * (p : ℝ) * Real.tan (InnerProductGeometry.sphericalCircumradius
          (Optimization.ellipsoidalCone (Matrix.diagonal w) U)) / ε) < 0 := by
  intro d p ε w U
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i; norm_num [w]
  have htan : Real.tan (InnerProductGeometry.sphericalCircumradius
      (Optimization.ellipsoidalCone (Matrix.diagonal w) U)) = 1 / 25 := by
    rw [Optimization.ellipsoidalCone_one,
      Optimization.sphericalCircumradius_stdEllipsoidalCone_eq_sup' le_rfl hw,
      show Finset.univ.sup' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩ w = (1 / 25 : ℝ) ^ 2 from
        le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact le_rfl)
          (Finset.le_sup' w (Finset.mem_univ 0)),
      Real.sqrt_sq (by norm_num), Real.tan_arctan]
  refine ⟨by norm_num [d, ε, w], ?_⟩
  rw [htan]; exact mul_neg_of_pos_of_neg (by norm_num [p]) (Real.log_neg (by norm_num [p, ε])
    (by norm_num [p, ε]))

/-- **Erratum 3b (`lemma:cone_updates_per_subspace`, `OPL_Section_5.tex:65`)**: when `W` is not
isotropic (`λ_1(W) < λ_max(W)`), `λ_1(W) ≤ (ε / (10 * (d - 1)))^2` does not prevent a cone update:
at `p = 3, d = 4, ε = 1, w = ![(1 / 40)^2, 2]`, `u = ![0, 1]` satisfies `ε^2 < uᵀ (diag(w) *ᵥ u)`
with unit direction `‖u‖ = 1`. -/
theorem not_lemma_cone_updates_per_subspace_nonisotropic :
    let d : ℕ := 4; let ε : ℝ := 1; let w : Fin 2 → ℝ := ![(1 / 40 : ℝ) ^ 2, 2]
    let U : Matrix (Fin 3) (Fin 3) ℝ := 1; let δ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let u := Optimization.ellipsoidalConeUpdateDir U δ
    (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤
        (ε / (10 * ((d : ℝ) - 1))) ^ 2 ∧
      ‖WithLp.toLp 2 u‖ = 1 ∧ ε ^ 2 < u ⬝ᵥ (Matrix.diagonal w *ᵥ u) := by
  intro d ε w U δ u
  have hle : (Matrix.isHermitian_diagonal w).eigenvaluesInc ⟨0, by simp⟩ ≤ w 0 := by
    simpa [Matrix.rayleighQuotient_def, Matrix.diagonal_mulVec_single] using
      (Matrix.isHermitian_diagonal w).eigenvaluesInc_zero_le_rayleighQuotient
        (fun h0 ↦ by have h1 := congrFun h0 0; simp at h1 :
          (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ 0)
  have hu_eq : u = ![0, 1] := by
    ext i; fin_cases i <;> simp [u, Optimization.ellipsoidalConeUpdateDir_def, U, δ]
  have hnorm : ‖WithLp.toLp 2 u‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [hu_eq, EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hq : u ⬝ᵥ (Matrix.diagonal w *ᵥ u) = 2 := by
    rw [hu_eq]; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w]
  exact ⟨hle.trans (by norm_num [w, ε, d]), hnorm, by rw [hq]; norm_num [ε]⟩

/-! #### 3.4 Erratum 4: Omitting `i = 1` in Gram Condition Bound (`lemma:cond_number`) -/

/-- **Erratum 4 (`lemma:cond_number`, `Proof_Appendix.tex:823`)**: defining `φ` as the minimum
leave-one-out projection residual over `i ∈ {2, ..., p}` (skipping `i = 1`, i.e. index `0`)
breaks `(p / φ)^2` as an upper bound on `λ_max(Gᵀ G) / λ_min(Gᵀ G)`: for the pure-rational
`p = 3` unit-column matrix `g = ![!₂[9/41, 40/41, 0], !₂[0, 12/13, 5/13], !₂[0, 12/13, -5/13]]`,
`g` is linearly independent, `φ_{2,3}^2 ≥ 1166400 / 9073441` gives `(3 / φ_{2,3})^2 < 71`, while
`λ_max(Gᵀ G) / λ_min(Gᵀ G) > 86 > 71 > (3 / φ_{2,3})^2`. -/
theorem not_lemma_cond_number_skip_first :
    let g : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![!₂[9 / 41, 40 / 41, 0], !₂[0, 12 / 13, 5 / 13], !₂[0, 12 / 13, -5 / 13]]
    let S23 : Finset (Fin 3) := {1, 2}
    let φ23 := S23.inf' (by decide) fun i ↦
      ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖
    (∀ i, ‖g i‖ = 1) ∧ LinearIndependent ℝ g ∧
      (∀ hg : LinearIndependent ℝ g,
        let hG := (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
        ((3 : ℝ) / φ23) ^ 2 < 71 ∧
          86 < hG.eigenvaluesInc ⟨2, by simp⟩ / hG.eigenvaluesInc ⟨0, by simp⟩) := by
  intro g S23 φ23
  have hunit : ∀ i, ‖g i‖ = 1 := fun i ↦ by
    have hsq : ‖g i‖ ^ 2 = 1 := by
      fin_cases i <;>
        · simp only [g, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          norm_num
    nlinarith [norm_nonneg (g i)]
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hk : ∀ k : Fin 3, (∑ i : Fin 3, c i • g i) k = 0 := fun k ↦ by rw [hc]; rfl
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    change c 0 * (9 / 41) + c 1 * 0 + c 2 * 0 = 0 at h0
    change c 0 * (40 / 41) + c 1 * (12 / 13) + c 2 * (12 / 13) = 0 at h1
    change c 0 * 0 + c 1 * (5 / 13) + c 2 * (-5 / 13) = 0 at h2
    ring_nf at h0 h1 h2; intro i; fin_cases i <;> dsimp <;> linarith
  have hcheck : ∀ (n : EuclideanSpace ℝ (Fin 3)) {i : Fin 3},
      (∀ j ∈ Finset.univ.erase i, ⟪n, g j⟫_ℝ = 0) → ‖n‖ ^ 2 = 53689 → ⟪n, g i⟫_ℝ = 1080 / 13 →
      (1166400 : ℝ) / 9073441 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 :=
    fun n i hnj hn_norm hni ↦ by
      set r := Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)
      have hn_span : ⟪n, g i - r⟫_ℝ = 0 := by
        refine Submodule.span_induction (p := fun x _ ↦ ⟪n, x⟫_ℝ = 0) ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
          (fun _ _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero])
          (Matrix.sub_orthoProjResidual_mem_span g (Finset.univ.erase i) (g i))
        rintro _ ⟨j, hj, rfl⟩; exact hnj j (by simpa using hj)
      have hnr : ⟪n, r⟫_ℝ = 1080 / 13 := by
        have hsub : ⟪n, g i - r⟫_ℝ = ⟪n, g i⟫_ℝ - ⟪n, r⟫_ℝ := inner_sub_right _ _ _; linarith
      have hsq := pow_le_pow_left₀ (by norm_num) (hnr ▸ real_inner_le_norm n r) 2
      rw [mul_pow, hn_norm] at hsq; linarith
  have hφ_sq : (1166400 : ℝ) / 9073441 ≤ φ23 ^ 2 := by
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_mem_eq_inf' (by decide : S23.Nonempty)
      fun i ↦ ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖
    change (1166400 : ℝ) / 9073441 ≤ (S23.inf' (by decide) fun i ↦
      ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖) ^ 2
    rw [hmin]; simp only [S23, Finset.mem_insert, Finset.mem_singleton] at hi0
    rcases hi0 with rfl | rfl
    · refine hcheck !₂[-200, 45, 108] (fun j hj ↦ ?_)
        (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num)
        (by simp [g, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      fin_cases j <;> simp_all [g, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · refine hcheck !₂[-200, 45, -108] (fun j hj ↦ ?_)
        (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num)
        (by simp [g, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
      fin_cases j <;> simp_all [g, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨hunit, hli, fun hg ↦ ?_⟩
  set hG := (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
  have hbound1 : ((3 : ℝ) / φ23) ^ 2 < 71 := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9) (by norm_num) hφ_sq
    rw [div_pow, show (3 : ℝ) ^ 2 = 9 by norm_num]
    linarith [h1, show (9 : ℝ) / ((1166400 : ℝ) / 9073441) < 71 by norm_num]
  have hgram_quad : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ (Matrix.gram ℝ g *ᵥ x) = ‖∑ i : Fin 3, x i • g i‖ ^ 2 := fun x ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
      Matrix.gram_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let v : Fin 3 → ℝ := ![1, 1, 1]
  have hv_sum : ‖∑ i : Fin 3, v i • g i‖ ^ 2 = (9 / 41 : ℝ) ^ 2 + (1504 / 533 : ℝ) ^ 2 := by
    rw [show ∑ i : Fin 3, v i • g i = !₂[9 / 41, 1504 / 533, 0] by
      ext k; fin_cases k <;> simp [v, g, Fin.sum_univ_three] <;> norm_num,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]
  have hmax_ray := hG.rayleighQuotient_le_eigenvaluesInc_last
    (fun h ↦ by have h0 := congrFun h 0; simp [v] at h0 : v ≠ 0)
  rw [show (⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
      Fin (Fintype.card (Fin 3))) = ⟨2, by simp⟩ from Fin.ext rfl,
    Matrix.rayleighQuotient_def, hgram_quad, hv_sum,
    show v ⬝ᵥ v = 3 by simp [v, dotProduct, Fin.sum_univ_three]; norm_num] at hmax_ray
  let u : Fin 3 → ℝ := ![1, -65 / 123, -65 / 123]
  have hu_sum : ‖∑ i : Fin 3, u i • g i‖ ^ 2 = (9 / 41 : ℝ) ^ 2 := by
    rw [show ∑ i : Fin 3, u i • g i = !₂[9 / 41, 0, 0] by
      ext k; fin_cases k <;> simp [u, g, Fin.sum_univ_three] <;> norm_num,
      EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]
  have hmin_ray := hG.eigenvaluesInc_zero_le_rayleighQuotient
    (fun h ↦ by have h0 := congrFun h 0; simp [u] at h0 : u ≠ 0)
  rw [show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 3))) = ⟨0, by simp⟩ from Fin.ext rfl,
    Matrix.rayleighQuotient_def, hgram_quad, hu_sum,
    show u ⬝ᵥ u = 23579 / 15129 by
      simp [u, dotProduct, Fin.sum_univ_three]; norm_num] at hmin_ray
  have hmax_lb : (8.01 : ℝ) / 3 ≤ hG.eigenvaluesInc ⟨2, by simp⟩ := by
    linarith [hmax_ray, show (8.01 : ℝ) / 3 ≤ ((9 / 41 : ℝ) ^ 2 + (1504 / 533 : ℝ) ^ 2) / 3 by
      norm_num]
  have hmin_ub : hG.eigenvaluesInc ⟨0, by simp⟩ ≤ (729 : ℝ) / 23579 := by
    linarith [hmin_ray, show ((9 / 41 : ℝ) ^ 2) / (23579 / 15129) = 729 / 23579 by norm_num]
  refine ⟨hbound1, ?_⟩
  rw [lt_div_iff₀ (Matrix.gram_eigenvaluesInc_pos g hg ⟨0, by simp⟩)]; linarith

end ErrataDisproofs

end Papers.arxiv_2106_14015
