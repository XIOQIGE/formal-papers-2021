/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04599.Defs
public import Papers.arxiv_2102_04599.PlanarDesign
public import Papers.arxiv_2102_04599.LocalMinima

/-!
# Minimax Spherical Designs: Case 3 Non-Spanning Reduction, KKT Helpers, and Cube Branch

Planar non-spanning lower bound on $(S^2)^4$, discrete-energy sign-vector symmetries and KKT
matrix factoring helpers, and classification of the all-even / single-parity active-sign branch
of Case 3 ($n = 4, p = 3$) into cube-type configurations.

## Main declarations

- `Papers.«arxiv-2102.04599».inv_sin_pi_div_eight_sq_le_discreteEnergySq_of_not_span`,
  `Papers.«arxiv-2102.04599».five_lt_inv_sin_pi_div_eight_sq`,
  `Papers.«arxiv-2102.04599».five_lt_discreteEnergySq_of_not_span`: planar reduction when four
  vectors on $S^2$ do not span $\mathbb{R}^3$.
- `Papers.«arxiv-2102.04599».cube_of_three_even`,
  `Papers.«arxiv-2102.04599».cube_of_even_halfMaxSignSet`: classification of local minima whose
  active sign-maximizer set has single parity as cube-type configurations.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 2.3 (`\label{prop: case3}`, lines 767–845):
  `inv_sin_pi_div_eight_sq_le_discreteEnergySq_of_not_span`, `five_lt_inv_sin_pi_div_eight_sq`,
  `five_lt_discreteEnergySq_of_not_span`, `cube_of_three_even`, `cube_of_even_halfMaxSignSet`.

## Formalization notes

None.
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2102_04599

/-! ### Non-Spanning Reduction on $(S^2)^4$ -/

private def embedEuclideanFin {d : ℕ} (hd : d ≤ 2) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin 2 ↦ if hj : j.1 < d then x ⟨j.1, hj⟩ else 0
      map_add' := fun x y ↦ by ext j; dsimp only; by_cases hj : j.1 < d <;> simp [hj]
      map_smul' := fun c x ↦ by ext j; dsimp only; by_cases hj : j.1 < d <;> simp [hj] }
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs,
      sq_abs]
    rcases show d = 0 ∨ d = 1 ∨ d = 2 by omega with rfl | rfl | rfl
    · simp
    · simp
    · simp [Fin.sum_univ_two]

/-- If four unit vectors on $S^2$ fail to span $\mathbb{R}^3$, then their squared discrete energy
is bounded below by the planar optimum $(\sin(\pi / 8))^{-2}$. -/
theorem inv_sin_pi_div_eight_sq_le_discreteEnergySq_of_not_span {v : Fin 4 → UnitSphere 3}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) ≠ ⊤) :
    (Real.sin (Real.pi / 8))⁻¹ ^ 2 ≤ discreteEnergySq v := by
  set W := Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3)))
  have hlt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hspan)).trans_eq (finrank_top ℝ _)
  rw [finrank_euclideanSpace_fin] at hlt
  have hd : Module.finrank ℝ W ≤ 2 := Nat.lt_succ_iff.mp hlt
  let b := stdOrthonormalBasis ℝ W
  let f : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := (embedEuclideanFin hd).comp b.repr.toLinearIsometry
  let u : Fin 4 → UnitSphere 2 := fun i ↦
    ⟨f ⟨(v i).1, Submodule.subset_span (Set.mem_range_self i)⟩, by
      rw [mem_sphere_zero_iff_norm, f.norm_map]
      exact norm_eq_of_mem_sphere (v i)⟩
  have hsq : discreteEnergySq u = discreteEnergySq v := by
    rw [discreteEnergySq_def, discreteEnergySq_def]
    congr 1; ext δ
    have hmem : signedSum v δ ∈ W := by
      rw [signedSum_def]
      exact Submodule.sum_mem W fun i _ ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsum : signedSum u δ = f ⟨signedSum v δ, hmem⟩ := by
      rw [signedSum_def]
      have hsub : (∑ i : Fin 4, δ.1 i • (⟨(v i).1, Submodule.subset_span ⟨i, rfl⟩⟩ : W)) =
          ⟨signedSum v δ, hmem⟩ := Subtype.ext (by simp [signedSum_def])
      rw [← hsub, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    rw [hsum, f.norm_map]; rfl
  have h2 : (Real.sin (Real.pi / 8))⁻¹ ≤ maxEnergy u := by
    have h := inv_sin_le_maxEnergy_two (by decide : 1 ≤ 4) u
    rwa [show (Real.pi / (2 * ((4 : ℕ) : ℝ))) = Real.pi / 8 by ring] at h
  have hpos : 0 ≤ (Real.sin (Real.pi / 8))⁻¹ := by
    have hsin : 0 < Real.sin (Real.pi / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    exact (inv_pos.mpr hsin).le
  calc
    (Real.sin (Real.pi / 8))⁻¹ ^ 2 ≤ maxEnergy u ^ 2 := pow_le_pow_left₀ hpos h2 2
    _ = discreteEnergySq u := maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 2) u
    _ = discreteEnergySq v := hsq

/-- Elementary bound $5 < (\sin(\pi / 8))^{-2}$ (since
$\sin^2(\pi / 8) = (2 - \sqrt{2})/4 < 1/5$). -/
theorem five_lt_inv_sin_pi_div_eight_sq :
    (5 : ℝ) < (Real.sin (Real.pi / 8))⁻¹ ^ 2 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_sq_pos : 0 < Real.sin (Real.pi / 8) ^ 2 := sq_pos_of_pos hsin_pos
  have hcos : Real.cos (Real.pi / 4) = 1 - 2 * Real.sin (Real.pi / 8) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_sq'] at h
    linarith
  rw [Real.cos_pi_div_four] at hcos
  have hsqrt : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsin_sq_lt : Real.sin (Real.pi / 8) ^ 2 < 1 / 5 := by linarith
  have hlt : 5 < (Real.sin (Real.pi / 8) ^ 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hsin_sq_pos]
    linarith
  rwa [← inv_pow] at hlt

/-- If four vectors on $S^2$ do not span $\mathbb{R}^3$, then `5 < discreteEnergySq v`. -/
theorem five_lt_discreteEnergySq_of_not_span {v : Fin 4 → UnitSphere 3}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) ≠ ⊤) :
    5 < discreteEnergySq v :=
  five_lt_inv_sin_pi_div_eight_sq.trans_le
    (inv_sin_pi_div_eight_sq_le_discreteEnergySq_of_not_span hspan)

/-! ### Sign-Vector Helpers, Symmetries, and KKT Matrix Factoring -/

/-- Sign scalar associated with a boolean flag (`1` for `true`, `-1` for `false`). -/
@[expose] def sgn4 (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn4_true : sgn4 true = 1 := rfl
@[simp] lemma sgn4_false : sgn4 false = -1 := rfl

/-- Construct a length-4 `SignVec` from four booleans. -/
@[expose] def sign4 (b0 b1 b2 b3 : Bool) : SignVec 4 :=
  ⟨![sgn4 b0, sgn4 b1, sgn4 b2, sgn4 b3], fun i ↦ by
    fin_cases i
    · cases b0 <;> simp [sgn4]
    · cases b1 <;> simp [sgn4]
    · cases b2 <;> simp [sgn4]
    · cases b3 <;> simp [sgn4]⟩

@[simp] lemma sign4_zero (b0 b1 b2 b3 : Bool) : (sign4 b0 b1 b2 b3).1 0 = sgn4 b0 := rfl
@[simp] lemma sign4_one (b0 b1 b2 b3 : Bool) : (sign4 b0 b1 b2 b3).1 1 = sgn4 b1 := rfl
@[simp] lemma sign4_two (b0 b1 b2 b3 : Bool) : (sign4 b0 b1 b2 b3).1 2 = sgn4 b2 := rfl
@[simp] lemma sign4_three (b0 b1 b2 b3 : Bool) : (sign4 b0 b1 b2 b3).1 3 = sgn4 b3 := rfl
@[simp] lemma sign4_apply (b0 b1 b2 b3 : Bool) :
    (sign4 b0 b1 b2 b3).1 = ![sgn4 b0, sgn4 b1, sgn4 b2, sgn4 b3] := rfl

/-- Canonical 4-sign `(1, 1, 1, 1)`. -/
@[expose] def s1111 : SignVec 4 := sign4 true true true true
@[simp] lemma s1111_val : s1111.1 = ![1, 1, 1, 1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, 1, -1, -1)`. -/
@[expose] def s11mm : SignVec 4 := sign4 true true false false
@[simp] lemma s11mm_val : s11mm.1 = ![1, 1, -1, -1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, -1, 1, -1)`. -/
@[expose] def s1m1m : SignVec 4 := sign4 true false true false
@[simp] lemma s1m1m_val : s1m1m.1 = ![1, -1, 1, -1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, -1, -1, 1)`. -/
@[expose] def s1mm1 : SignVec 4 := sign4 true false false true
@[simp] lemma s1mm1_val : s1mm1.1 = ![1, -1, -1, 1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, -1, -1, -1)`. -/
@[expose] def s1mmm : SignVec 4 := sign4 true false false false
@[simp] lemma s1mmm_val : s1mmm.1 = ![1, -1, -1, -1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, -1, 1, 1)`. -/
@[expose] def s1m11 : SignVec 4 := sign4 true false true true
@[simp] lemma s1m11_val : s1m11.1 = ![1, -1, 1, 1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, 1, -1, 1)`. -/
@[expose] def s11m1 : SignVec 4 := sign4 true true false true
@[simp] lemma s11m1_val : s11m1.1 = ![1, 1, -1, 1] := by
  ext i; fin_cases i <;> rfl

/-- Canonical 4-sign `(1, 1, 1, -1)`. -/
@[expose] def s111m : SignVec 4 := sign4 true true true false
@[simp] lemma s111m_val : s111m.1 = ![1, 1, 1, -1] := by
  ext i; fin_cases i <;> rfl

/-- Every `α : SignVec 4` with `α 0 = 1` equals one of the four even or four odd vectors. -/
lemma sign4_cases (α : SignVec 4) (h0 : α.1 0 = 1) :
    (α = s1111 ∨ α = s11mm ∨ α = s1m1m ∨ α = s1mm1) ∨
      (α = s1mmm ∨ α = s1m11 ∨ α = s11m1 ∨ α = s111m) := by
  have heq : ∀ b0 b1 b2 b3 : Bool,
      α.1 0 = sgn4 b0 → α.1 1 = sgn4 b1 → α.1 2 = sgn4 b2 → α.1 3 = sgn4 b3 →
      α = sign4 b0 b1 b2 b3 := fun b0 b1 b2 b3 e0 e1 e2 e3 ↦ by
    ext i; fin_cases i <;> simp [sign4, e0, e1, e2, e3]
  rcases α.2 1 with h1 | h1 <;> rcases α.2 2 with h2 | h2 <;> rcases α.2 3 with h3 | h3
  · exact Or.inl (Or.inl (heq true true true true h0 h1 h2 h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (heq true true true false h0 h1 h2 h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (heq true true false true h0 h1 h2 h3))))
  · exact Or.inl (Or.inr (Or.inl (heq true true false false h0 h1 h2 h3)))
  · exact Or.inr (Or.inr (Or.inl (heq true false true true h0 h1 h2 h3)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (heq true false true false h0 h1 h2 h3))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (heq true false false true h0 h1 h2 h3))))
  · exact Or.inr (Or.inl (heq true false false false h0 h1 h2 h3))

/-- Span preservation under sign flips and index permutations on `(S^2)^4`. -/
lemma span_signFlip_comp_perm {v : Fin 4 → UnitSphere 3} (δ : SignVec 4)
    (σ : Equiv.Perm (Fin 4)) :
    Submodule.span ℝ (Set.range fun i ↦ (signFlip δ (v ∘ σ) i : EuclideanSpace ℝ (Fin 3))) =
      Submodule.span ℝ (Set.range fun i ↦ (v i : EuclideanSpace ℝ (Fin 3))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [coe_signFlip_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ i, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    have hmem := Submodule.smul_mem
      (Submodule.span ℝ (Set.range fun i ↦ (signFlip δ (v ∘ σ) i : EuclideanSpace ℝ (Fin 3))))
      (δ.1 (σ.symm j)) (Submodule.subset_span ⟨σ.symm j, rfl⟩)
    simpa [coe_signFlip_apply, smul_smul] using hmem

/-- Non-collinearity preservation under sign flips and index permutations on `(S^2)^4`. -/
lemma neq_signFlip_comp_perm {v : Fin 4 → UnitSphere 3}
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (δ : SignVec 4) (σ : Equiv.Perm (Fin 4)) :
    ∀ i j : Fin 4, i ≠ j →
      (signFlip δ (v ∘ σ) i).1 ≠ (signFlip δ (v ∘ σ) j).1 ∧
        (signFlip δ (v ∘ σ) i).1 ≠ -(signFlip δ (v ∘ σ) j).1 := by
  intro i j hij
  obtain ⟨hne1, hne2⟩ := hneq (σ i) (σ j) (σ.injective.ne hij)
  simp only [coe_signFlip_apply, Function.comp_apply]
  rcases δ.2 i with hi | hi <;> rcases δ.2 j with hj | hj
  · exact ⟨by simpa [hi, hj] using hne1, by simpa [hi, hj] using hne2⟩
  · exact ⟨by simpa [hi, hj] using hne2, by simpa [hi, hj] using hne1⟩
  · refine ⟨fun h ↦ hne2 ?_, fun h ↦ hne1 ?_⟩
    · simp only [hi, hj, neg_one_smul, one_smul] at h
      exact neg_eq_iff_eq_neg.mp h
    · simp only [hi, hj, neg_one_smul, one_smul] at h
      exact neg_inj.mp h
  · refine ⟨fun h ↦ hne1 ?_, fun h ↦ hne2 ?_⟩
    · simp only [hi, hj, neg_one_smul] at h
      exact neg_inj.mp h
    · simp only [hi, hj, neg_one_smul, neg_neg] at h
      exact neg_eq_iff_eq_neg.mp h

/-- Cube-type invariance under sign flips and index permutations. -/
lemma isCubeType_signFlip_comp_perm {v : Fin 4 → UnitSphere 3} (δ : SignVec 4)
    (σ : Equiv.Perm (Fin 4)) :
    IsCubeType (signFlip δ (v ∘ σ)) ↔ IsCubeType v := by
  rw [isCubeType_iff_gram, isCubeType_iff_gram]
  constructor
  · rintro ⟨τ, ε, hgram⟩
    refine ⟨τ.trans σ, ⟨fun i ↦ ε.1 i * δ.1 (τ i), fun i ↦ by
      rcases ε.2 i with h1 | h1 <;> rcases δ.2 (τ i) with h2 | h2 <;> norm_num [h1, h2]⟩, ?_⟩
    simpa [mul_smul, coe_signFlip_apply, Equiv.trans_apply] using hgram
  · rintro ⟨τ, ε, hgram⟩
    let ε' : SignVec 4 := ⟨fun i ↦ ε.1 i * δ.1 (σ.symm (τ i)), fun i ↦ by
      rcases ε.2 i with h1 | h1 <;> rcases δ.2 (σ.symm (τ i)) with h2 | h2 <;>
        norm_num [h1, h2]⟩
    refine ⟨τ.trans σ.symm, ε', ?_⟩
    have heq : (fun i : Fin 4 ↦ ε'.1 i • (signFlip δ (v ∘ σ) ((τ.trans σ.symm) i)).1) =
        fun i : Fin 4 ↦ ε.1 i • (v (τ i)).1 := by
      ext i : 1
      simp only [ε', coe_signFlip_apply, Function.comp_apply, Equiv.trans_apply,
        Equiv.apply_symm_apply, smul_smul, mul_assoc, signVec_mul_self, mul_one]
    exact (congrArg (Matrix.gram ℝ) heq).trans hgram

/-- Triangular-pyramid-type invariance under sign flips and index permutations. -/
lemma isTriangularPyramidType_signFlip_comp_perm {v : Fin 4 → UnitSphere 3}
    (δ : SignVec 4) (σ : Equiv.Perm (Fin 4)) :
    IsTriangularPyramidType (signFlip δ (v ∘ σ)) ↔ IsTriangularPyramidType v := by
  rw [isTriangularPyramidType_iff_gram, isTriangularPyramidType_iff_gram]
  constructor
  · rintro ⟨τ, ε, hgram⟩
    refine ⟨τ.trans σ, ⟨fun i ↦ ε.1 i * δ.1 (τ i), fun i ↦ by
      rcases ε.2 i with h1 | h1 <;> rcases δ.2 (τ i) with h2 | h2 <;> norm_num [h1, h2]⟩, ?_⟩
    simpa [mul_smul, coe_signFlip_apply, Equiv.trans_apply] using hgram
  · rintro ⟨τ, ε, hgram⟩
    let ε' : SignVec 4 := ⟨fun i ↦ ε.1 i * δ.1 (σ.symm (τ i)), fun i ↦ by
      rcases ε.2 i with h1 | h1 <;> rcases δ.2 (σ.symm (τ i)) with h2 | h2 <;>
        norm_num [h1, h2]⟩
    refine ⟨τ.trans σ.symm, ε', ?_⟩
    have heq : (fun i : Fin 4 ↦ ε'.1 i • (signFlip δ (v ∘ σ) ((τ.trans σ.symm) i)).1) =
        fun i : Fin 4 ↦ ε.1 i • (v (τ i)).1 := by
      ext i : 1
      simp only [ε', coe_signFlip_apply, Function.comp_apply, Equiv.trans_apply,
        Equiv.apply_symm_apply, smul_smul, mul_assoc, signVec_mul_self, mul_one]
    exact (congrArg (Matrix.gram ℝ) heq).trans hgram

/-- Unique up-to-scale linear dependence among four vectors spanning $\mathbb{R}^3$. -/
lemma unique_kernel_rel {v : Fin 4 → UnitSphere 3}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤) :
    ∃ p : Fin 4 → ℝ, p ≠ 0 ∧ (∑ i : Fin 4, p i • (v i).1 = 0) ∧
      ∀ q : Fin 4 → ℝ, ∑ i : Fin 4, q i • (v i).1 = 0 → ∃ t : ℝ, ∀ j : Fin 4, q j = t * p j := by
  let T := Fintype.linearCombination ℝ (fun i : Fin 4 ↦ (v i).1)
  have hrange : LinearMap.range T = ⊤ := (Fintype.range_linearCombination ℝ _).trans hspan
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, finrank_top ℝ _, finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hrk
  have hker : Module.finrank ℝ (LinearMap.ker T) = 1 := by omega
  obtain ⟨⟨p, hp_ker⟩, hp_ne, huniq⟩ :=
    (finrank_eq_one_iff' (K := ℝ) (V := LinearMap.ker T)).mp hker
  refine ⟨p, fun h0 ↦ hp_ne (Subtype.ext h0), ?_, fun q hq ↦ ?_⟩
  · simpa [T, Fintype.linearCombination_apply] using LinearMap.mem_ker.mp hp_ker
  · obtain ⟨t, ht⟩ := huniq ⟨q, by simpa [T, Fintype.linearCombination_apply] using hq⟩
    exact ⟨t, fun j ↦ (congrFun (congrArg Subtype.val ht) j).symm⟩

/-- Off-diagonal KKT matrix rows factor through the unique kernel relation `p`. -/
lemma kkt_row_factor {v : Fin 4 → UnitSphere 3} {p : Fin 4 → ℝ}
    (huniq : ∀ q : Fin 4 → ℝ,
      ∑ i : Fin 4, q i • (v i).1 = 0 → ∃ t : ℝ, ∀ j : Fin 4, q j = t * p j)
    {A : Fin 4 → Fin 4 → ℝ}
    (hA : ∀ i : Fin 4, ∃ μ : ℝ, ∑ j : Fin 4, A i j • (v j).1 = μ • (v i).1) :
    ∀ i : Fin 4, ∃ t : ℝ, ∀ j : Fin 4, j ≠ i → A i j = t * p j := by
  intro i
  obtain ⟨μ, hμ⟩ := hA i
  let q : Fin 4 → ℝ := fun j ↦ if j = i then A i i - μ else A i j
  have hq : ∑ j : Fin 4, q j • (v j).1 = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, q j • (v j).1 =
        ∑ j ∈ Finset.univ.erase i, A i j • (v j).1 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [q, (Finset.mem_erase.mp hj).1]
    have hA_split : A i i • (v i).1 + ∑ j ∈ Finset.univ.erase i, A i j • (v j).1 =
        μ • (v i).1 := by
      rw [Finset.add_sum_erase _ (fun j ↦ A i j • (v j).1) (Finset.mem_univ i)]
      exact hμ
    rw [hrest]
    have hq_i : q i = A i i - μ := by simp [q]
    rw [hq_i, sub_smul]
    have hsub : ∑ j ∈ Finset.univ.erase i, A i j • (v j).1 = μ • (v i).1 - A i i • (v i).1 :=
      eq_sub_of_add_eq' hA_split
    rw [hsub]
    abel
  obtain ⟨t, ht⟩ := huniq q hq
  exact ⟨t, fun j hji ↦ by simpa [q, hji] using ht j⟩

/-- Cross-ratio identity `A i j * A k l = A i l * A k j` for off-diagonal KKT entries. -/
lemma kkt_cross_ratio {A : Fin 4 → Fin 4 → ℝ} {p : Fin 4 → ℝ}
    (hfac : ∀ i : Fin 4, ∃ t : ℝ, ∀ j : Fin 4, j ≠ i → A i j = t * p j)
    {i k j l : Fin 4} (hji : j ≠ i) (hli : l ≠ i) (hjk : j ≠ k) (hlk : l ≠ k) :
    A i j * A k l = A i l * A k j := by
  obtain ⟨ti, hti⟩ := hfac i
  obtain ⟨tk, htk⟩ := hfac k
  rw [hti j hji, htk l hlk, hti l hli, htk j hjk]
  ring

/-- Rewriting the KKT linear combination `∑ γ, (c γ * γ i) • signedSum v γ` via the symmetric
multiplier matrix `A i j = ∑ γ, c γ * γ i * γ j`. -/
lemma kkt_sum_eq_matrix {v : Fin 4 → UnitSphere 3} {M : Finset (SignVec 4)}
    (c : M → ℝ) (i : Fin 4) :
    ∑ α : M, (c α * α.1.1 i) • signedSum v α.1 =
      ∑ j : Fin 4, (∑ α : M, c α * α.1.1 i * α.1.1 j) • (v j).1 := by
  simp_rw [signedSum_def, Finset.smul_sum, smul_smul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]

/-- Expansion of `‖signedSum v δ‖^2` in pairwise inner products on `(S^2)^4`. -/
lemma norm_signedSum_sq_eq_sum (v : Fin 4 → UnitSphere 3) (δ : SignVec 4) :
    ‖signedSum v δ‖ ^ 2 =
      4 + 2 * (δ.1 0 * δ.1 1 * ⟪(v 0).1, (v 1).1⟫_ℝ +
        δ.1 0 * δ.1 2 * ⟪(v 0).1, (v 2).1⟫_ℝ +
        δ.1 0 * δ.1 3 * ⟪(v 0).1, (v 3).1⟫_ℝ +
        δ.1 1 * δ.1 2 * ⟪(v 1).1, (v 2).1⟫_ℝ +
        δ.1 1 * δ.1 3 * ⟪(v 1).1, (v 3).1⟫_ℝ +
        δ.1 2 * δ.1 3 * ⟪(v 2).1, (v 3).1⟫_ℝ) := by
  rw [← real_inner_self_eq_norm_sq, signedSum_def, Fin.sum_univ_four]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
  rw [real_inner_comm (v 1).1 (v 0).1, real_inner_comm (v 2).1 (v 0).1,
    real_inner_comm (v 3).1 (v 0).1, real_inner_comm (v 2).1 (v 1).1,
    real_inner_comm (v 3).1 (v 1).1, real_inner_comm (v 3).1 (v 2).1]
  ring_nf
  rw [signVec_sq, signVec_sq, signVec_sq, signVec_sq]
  ring

/-- The four even sign vectors cannot simultaneously belong to `maxSignSet v` on `(S^2)^4`. -/
lemma not_all_four_even_maxSignSet (v : Fin 4 → UnitSphere 3) :
    ¬ (s1111 ∈ maxSignSet v ∧ s11mm ∈ maxSignSet v ∧
      s1m1m ∈ maxSignSet v ∧ s1mm1 ∈ maxSignSet v) := by
  rintro ⟨h1, h2, h3, h4⟩
  rw [mem_maxSignSet_iff] at h1 h2 h3 h4
  rw [norm_signedSum_sq_eq_sum] at h1 h2 h3 h4
  simp only [s1111, s11mm, s1m1m, s1mm1, sign4, sgn4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact not_discreteEnergySq_eq_four_fin_four_three v (by linarith)

/-- No configuration spanning $\mathbb{R}^3$ with distinct lines can satisfy a non-trivial
two-term KKT parallel relation for distinct, non-opposite `α, β ∈ maxSignSet v`. -/
lemma not_two_kkt {v : Fin 4 → UnitSphere 3}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    {α β : SignVec 4} (hα : α ∈ maxSignSet v) (hβ : β ∈ maxSignSet v)
    (hαβ : α ≠ β) (hneg : β ≠ -α) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hpar : ∀ i : Fin 4, ∃ μ : ℝ,
      (x * α.1 i) • signedSum v α + (y * β.1 i) • signedSum v β = μ • (v i).1) :
    False := by
  have hV_norm_ge : ∀ γ ∈ maxSignSet v, 4 ≤ ‖signedSum v γ‖ ^ 2 := fun γ hγ ↦ by
    rw [(mem_maxSignSet_iff v γ).mp hγ]; exact four_le_discreteEnergySq v
  have hV_ne : ∀ γ ∈ maxSignSet v, signedSum v γ ≠ 0 := fun γ hγ h0 ↦ by
    have h4 := hV_norm_ge γ hγ
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h4
    linarith
  by_cases hdep : ∃ k : ℝ, signedSum v β = k • signedSum v α
  · obtain ⟨k, hk⟩ := hdep
    have hk_abs : |k| = 1 := by
      have hna := (mem_maxSignSet_iff v α).mp hα
      have hnb := (mem_maxSignSet_iff v β).mp hβ
      have hpos : 0 < ‖signedSum v α‖ := norm_pos_iff.mpr (hV_ne α hα)
      have hsq_eq : ‖signedSum v β‖ = ‖signedSum v α‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnb.trans hna.symm)
      rw [hk, norm_smul, Real.norm_eq_abs] at hsq_eq
      exact mul_right_cancel₀ hpos.ne' (by simpa using hsq_eq)
    let β' : SignVec 4 := if k = 1 then β else -β
    have hV_eq : signedSum v β' = signedSum v α := by
      rcases (abs_eq (zero_le_one' ℝ)).mp hk_abs with rfl | rfl
      · simp [β', hk]
      · simp [β', show (-1 : ℝ) ≠ 1 by norm_num, hk]
    have hβ'_ne_α : β' ≠ α := by
      dsimp only [β']; split_ifs
      · exact hαβ.symm
      · exact fun h ↦ hneg (neg_eq_iff_eq_neg.mp h)
    have hβ'_ne_neg : β' ≠ -α := fun h ↦ by
      have h0 : (2 : ℝ) • signedSum v α = 0 := by
        have hsum : signedSum v α + signedSum v α = 0 := by
          calc
            signedSum v α + signedSum v α = signedSum v α + signedSum v β' := by rw [hV_eq]
            _ = signedSum v α + -signedSum v α := by rw [h, signedSum_neg]
            _ = 0 := add_neg_cancel _
        simpa [two_smul] using hsum
      exact hV_ne α hα ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
    let S : Finset (Fin 4) := Finset.univ.filter fun i ↦ α.1 i ≠ β'.1 i
    have hS_ne : S.Nonempty := by
      by_contra hSne; rw [Finset.not_nonempty_iff_eq_empty] at hSne
      apply hβ'_ne_α; ext i
      have hi : i ∉ S := hSne ▸ Finset.notMem_empty i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi.symm
    have hSc_ne : Sᶜ.Nonempty := by
      by_contra hSne; rw [Finset.not_nonempty_iff_eq_empty] at hSne
      apply hβ'_ne_neg; ext i
      have hi : i ∈ S := by
        by_contra hni; exact Finset.notMem_empty i (hSne ▸ Finset.mem_compl.mpr hni)
      have hne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi).2
      rcases α.2 i with ha | ha <;> rcases β'.2 i with hb | hb <;> simp [ha, hb] at hne ⊢
    have hS_card : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
      have h1 := hS_ne.card_pos
      have h2 : S.card + Sᶜ.card = 4 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have h3 := hSc_ne.card_pos
      omega
    have hdiff_zero : ∑ i ∈ S, (α.1 i - β'.1 i) • (v i).1 = 0 := by
      have h0 : signedSum v α - signedSum v β' = 0 := sub_eq_zero.mpr hV_eq.symm
      rw [signedSum_def, signedSum_def, ← Finset.sum_sub_distrib] at h0
      simp_rw [← sub_smul] at h0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ α.1 i ≠ β'.1 i)] at h0
      have hrest : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ α.1 i ≠ β'.1 i),
          (α.1 i - β'.1 i) • (v i).1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [not_not.mp (Finset.mem_filter.mp hi).2]
      rwa [hrest, add_zero] at h0
    rcases hS_card with hS1 | hS2 | hS3
    · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hS1
      have hi_mem : i ∈ S := hi_eq ▸ Finset.mem_singleton_self i
      have hne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi_mem).2
      rw [hi_eq, Finset.sum_singleton] at hdiff_zero
      have hvi := (smul_eq_zero.mp hdiff_zero).resolve_left (sub_ne_zero.mpr hne)
      have hn := norm_eq_of_mem_sphere (v i)
      rw [hvi, norm_zero] at hn; norm_num at hn
    · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hS2
      have hi_mem : i ∈ S := hij_eq ▸ Finset.mem_insert_self i {j}
      have hj_mem : j ∈ S := hij_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      have hi_ne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi_mem).2
      have hj_ne : α.1 j ≠ β'.1 j := (Finset.mem_filter.mp hj_mem).2
      rw [hij_eq, Finset.sum_pair hij] at hdiff_zero
      have hci : α.1 i - β'.1 i = 2 * α.1 i := by
        rcases α.2 i with ha | ha <;> rcases β'.2 i with hb | hb <;> simp_all <;> norm_num
      have hcj : α.1 j - β'.1 j = 2 * α.1 j := by
        rcases α.2 j with ha | ha <;> rcases β'.2 j with hb | hb <;> simp_all <;> norm_num
      rw [hci, hcj] at hdiff_zero
      have hv_eq : (v i).1 = (-(α.1 j * α.1 i)) • (v j).1 := by
        have h1 : (2 * α.1 i) • (v i).1 = (-(2 * α.1 j)) • (v j).1 := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hdiff_zero
        have h2 := congrArg ((2 * α.1 i)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero (signVec_ne_zero α i)),
          one_smul, smul_smul] at h2
        have hcoef : (2 * α.1 i)⁻¹ * -(2 * α.1 j) = -(α.1 j * α.1 i) := by
          have hα_sq : α.1 i ^ 2 = 1 := signVec_sq α i
          field_simp [signVec_ne_zero α i]; rw [hα_sq]; ring
        rwa [hcoef] at h2
      rcases (show -(α.1 j * α.1 i) = 1 ∨ -(α.1 j * α.1 i) = -1 by
        rcases α.2 i with ha | ha <;> rcases α.2 j with hb | hb <;> norm_num [ha, hb]) with hp | hp
      · exact (hneq i j hij).1 (by simpa [hp] using hv_eq)
      · exact (hneq i j hij).2 (by simpa [hp] using hv_eq)
    · have hSc_card : Sᶜ.card = 1 := by
        have h4 : S.card + Sᶜ.card = 4 := by rw [Finset.card_add_card_compl, Fintype.card_fin]
        omega
      obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hSc_card
      have hk_same : α.1 k = β'.1 k := by
        have hk_not : k ∉ S := Finset.mem_compl.mp (hk_eq ▸ Finset.mem_singleton_self k)
        simpa [S] using hk_not
      have hadd_sum : signedSum v α + signedSum v β' = (2 * α.1 k) • (v k).1 := by
        rw [signedSum_def, signedSum_def, ← Finset.sum_add_distrib]
        simp_rw [← add_smul]
        rw [Finset.sum_eq_single k]
        · rw [← hk_same, ← two_mul]
        · intro i _ hik
          have hi_in : i ∈ S := by
            by_contra hni
            have hi_c : i ∈ Sᶜ := Finset.mem_compl.mpr hni
            rw [hk_eq, Finset.mem_singleton] at hi_c; exact hik hi_c
          have hi_ne : α.1 i ≠ β'.1 i := (Finset.mem_filter.mp hi_in).2
          have hzero : α.1 i + β'.1 i = 0 := by
            rcases α.2 i with ha | ha <;> rcases β'.2 i with hb | hb <;> simp_all
          simp [hzero]
        · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
      rw [hV_eq, ← two_smul ℝ] at hadd_sum
      have hV_eq_vk : signedSum v α = α.1 k • (v k).1 := by
        have h := congrArg ((2 : ℝ)⁻¹ • ·) hadd_sum
        rw [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, ← mul_assoc,
          inv_mul_cancel₀ two_ne_zero, one_mul] at h
        exact h
      have hnorm_sq1 : ‖signedSum v α‖ ^ 2 = 1 := by
        rw [hV_eq_vk, norm_smul, Real.norm_eq_abs, abs_signVec, one_mul,
          norm_eq_of_mem_sphere (v k), one_pow]
      linarith [hV_norm_ge α hα]
  · have hlin : LinearIndependent ℝ ![signedSum v α, signedSum v β] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • signedSum v α + g 1 • signedSum v β = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hdep; refine ⟨-g 0 / g 1, ?_⟩
        have h := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg')
        rw [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg, smul_smul, ← neg_smul] at h
        rwa [neg_div, div_eq_inv_mul, neg_mul_eq_neg_mul, neg_mul]
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hg'
        exact (smul_eq_zero.mp hg').resolve_right (hV_ne α hα)
      intro i; fin_cases i <;> assumption
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      Submodule.span ℝ {signedSum v α, signedSum v β}
    have hvi_mem : ∀ i : Fin 4, (v i : EuclideanSpace ℝ (Fin 3)) ∈ W := fun i ↦ by
      obtain ⟨μ, hμ⟩ := hpar i
      have hμ_ne : μ ≠ 0 := by
        intro hμ0; rw [hμ0, zero_smul] at hμ
        have hc_zero := (Fintype.linearIndependent_iff.mp hlin) ![x * α.1 i, y * β.1 i]
          (by simpa [Fin.sum_univ_two] using hμ)
        have hx0 : x = 0 := (mul_eq_zero.mp (hc_zero 0)).resolve_right (signVec_ne_zero α i)
        have hy0 : y = 0 := (mul_eq_zero.mp (hc_zero 1)).resolve_right (signVec_ne_zero β i)
        exact hxy.elim (· hx0) (· hy0)
      have hlin_mem : μ • (v i : EuclideanSpace ℝ (Fin 3)) ∈ W := by
        rw [← hμ]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hinv := Submodule.smul_mem W μ⁻¹ hlin_mem
      rwa [smul_smul, inv_mul_cancel₀ hμ_ne, one_smul] at hinv
    have htop_le : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ W := by
      rw [← hspan, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hvi_mem i
    have hW_fin : Module.finrank ℝ W ≤ 2 := by
      classical
      let s : Set (EuclideanSpace ℝ (Fin 3)) := {signedSum v α, signedSum v β}
      have hle : Module.finrank ℝ (Submodule.span ℝ s) ≤ s.toFinset.card :=
        finrank_span_le_card (R := ℝ) s
      have hcard2 : s.toFinset.card ≤ 2 := by
        simpa [s] using (Finset.card_insert_le (signedSum v α) {signedSum v β})
      exact hle.trans hcard2
    have htop_fin := (Submodule.finrank_mono htop_le).trans hW_fin
    rw [finrank_top ℝ _, finrank_euclideanSpace_fin] at htop_fin
    omega

/-- Specialization of `not_two_kkt` when all KKT coefficients outside `{α, β}` vanish. -/
lemma not_kkt_of_coeff_zero_except {v : Fin 4 → UnitSphere 3}
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    {M : Finset (SignVec 4)} (hM : IsHalfMaxSignSet v M)
    {c : M → ℝ} (hc_ne : c ≠ 0)
    (hpar : ∀ i : Fin 4, ∃ μ : ℝ,
      ∑ γ : M, (c γ * γ.1.1 i) • signedSum v γ.1 = μ • (v i).1)
    {α β : SignVec 4} (hα : α ∈ M) (hβ : β ∈ M) (hαβ : α ≠ β)
    (hzero : ∀ γ : M, γ.1 ≠ α → γ.1 ≠ β → c γ = 0) :
    False := by
  obtain ⟨hM1, -, hM3⟩ := (isHalfMaxSignSet_def v M).mp hM
  have hxy : c ⟨α, hα⟩ ≠ 0 ∨ c ⟨β, hβ⟩ ≠ 0 := by
    by_contra h; push Not at h; apply hc_ne; ext γ
    by_cases h1 : γ.1 = α
    · exact (congrArg (fun x ↦ c x) (Subtype.ext h1)).trans h.1
    · by_cases h2 : γ.1 = β
      · exact (congrArg (fun x ↦ c x) (Subtype.ext h2)).trans h.2
      · exact hzero γ h1 h2
  refine not_two_kkt hspan hneq (hM1 α hα) (hM1 β hβ) hαβ
    (fun h ↦ hM3 α hα (h ▸ hβ)) hxy fun i ↦ ?_
  obtain ⟨μ, hμ⟩ := hpar i
  refine ⟨μ, ?_⟩
  rw [← hμ]
  have hsub : (∑ γ : M, (c γ * γ.1.1 i) • signedSum v γ.1) =
      ∑ γ ∈ ({⟨α, hα⟩, ⟨β, hβ⟩} : Finset M), (c γ * γ.1.1 i) • signedSum v γ.1 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hnot ↦ ?_).symm
    have h1 : γ.1 ≠ α := fun h ↦ hnot (by
      rw [show γ = ⟨α, hα⟩ from Subtype.ext h]; exact Finset.mem_insert_self _ _)
    have h2 : γ.1 ≠ β := fun h ↦ hnot (by
      rw [show γ = ⟨β, hβ⟩ from Subtype.ext h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp [hzero γ h1 h2]
  rw [hsub, Finset.sum_pair (fun h ↦ hαβ (congrArg Subtype.val h))]

/-- Case 1 (exact representative `{s1111, s11mm, s1m1m}`): a spanning local minimum with
`halfMaxSignSet v = {s1111, s11mm, s1m1m}` is of cube type. -/
theorem cube_of_three_even {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hM_eq : halfMaxSignSet (by decide) v = {s1111, s11mm, s1m1m}) :
    IsCubeType v := by
  have hM := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  obtain ⟨hM1, -, -⟩ := (isHalfMaxSignSet_def _ _).mp hM
  obtain ⟨c, hc_ne, hpar⟩ := exists_coeff_linearComb_parallel_of_isLocalMin
    (by decide : 1 ≤ 4) hv hM
  have h1 : s1111 ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h2 : s11mm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h3 : s1m1m ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  set x := c ⟨s1111, h1⟩
  set y := c ⟨s11mm, h2⟩
  set z := c ⟨s1m1m, h3⟩
  let A : Fin 4 → Fin 4 → ℝ := fun i j ↦ ∑ γ : halfMaxSignSet (by decide) v,
    c γ * γ.1.1 i * γ.1.1 j
  have hA : ∀ i : Fin 4, ∃ μ : ℝ, ∑ j : Fin 4, A i j • (v j).1 = μ • (v i).1 := fun i ↦ by
    obtain ⟨μ, hμ⟩ := hpar i
    exact ⟨μ, by simpa only [A, kkt_sum_eq_matrix] using hμ⟩
  obtain ⟨p, hp_ne, hp_sum, huniq⟩ := unique_kernel_rel hspan
  have hfac := kkt_row_factor huniq hA
  have hM_sum : ∀ i j : Fin 4,
      A i j = x * s1111.1 i * s1111.1 j + y * s11mm.1 i * s11mm.1 j +
        z * s1m1m.1 i * s1m1m.1 j := fun i j ↦ by
    have h12 : s1111 ≠ s11mm := by
      intro h; have h2 := congrArg (fun δ : SignVec 4 ↦ δ.1 2) h
      norm_num [s1111, s11mm, sign4, sgn4] at h2
    have h13 : s1111 ≠ s1m1m := by
      intro h; have h1' := congrArg (fun δ : SignVec 4 ↦ δ.1 1) h
      norm_num [s1111, s1m1m, sign4, sgn4] at h1'
    have h23 : s11mm ≠ s1m1m := by
      intro h; have h1' := congrArg (fun δ : SignVec 4 ↦ δ.1 1) h
      norm_num [s11mm, s1m1m, sign4, sgn4] at h1'
    have huniv : (Finset.univ : Finset (halfMaxSignSet (by decide) v)) =
        {⟨s1111, h1⟩, ⟨s11mm, h2⟩, ⟨s1m1m, h3⟩} := by
      ext ⟨γ, hγ⟩; rw [hM_eq] at hγ; simp at hγ ⊢; tauto
    dsimp only [A]
    rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, h12, h13]),
      Finset.sum_pair (by simp [Subtype.ext_iff, h23])]
    ring
  set a := x + y - z
  set b := x - y + z
  set cc := x - y - z
  have hA01 : A 0 1 = a := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, a]; ring
  have hA02 : A 0 2 = b := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, b]; ring
  have hA03 : A 0 3 = cc := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, cc]; ring
  have hA10 : A 1 0 = a := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, a]; ring
  have hA12 : A 1 2 = cc := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, cc]; ring
  have hA13 : A 1 3 = b := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, b]; ring
  have hA20 : A 2 0 = b := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, b]; ring
  have hA21 : A 2 1 = cc := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, cc]; ring
  have hA23 : A 2 3 = a := by
    rw [hM_sum]; norm_num [s1111, s11mm, s1m1m, sign4, sgn4, a]; ring
  have hcr1 : A 0 2 * A 1 3 = A 0 3 * A 1 2 :=
    kkt_cross_ratio hfac (by decide) (by decide) (by decide) (by decide)
  have hcr2 : A 0 1 * A 2 3 = A 0 3 * A 2 1 :=
    kkt_cross_ratio hfac (by decide) (by decide) (by decide) (by decide)
  rw [hA02, hA13, hA03, hA12] at hcr1
  rw [hA01, hA23, hA03, hA21] at hcr2
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hb0 : b = 0 := by nlinarith
    have hc0 : cc = 0 := by nlinarith
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    apply hc_ne; ext ⟨γ, hγ⟩; rw [hM_eq] at hγ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl | rfl <;> assumption
  have hb_cases : b = a ∨ b = -a := by
    have : (b - a) * (b + a) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  have hc_cases : cc = a ∨ cc = -a := by
    have : (cc - a) * (cc + a) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  obtain ⟨t0, ht0⟩ := hfac 0
  obtain ⟨t1, ht1⟩ := hfac 1
  have ht0_ne : t0 ≠ 0 := by
    intro h0; have h' := ht0 1 (by decide); rw [h0, zero_mul, hA01] at h'; exact ha_ne h'
  have hp2_ne : p 2 ≠ 0 := by
    intro h2; have h' := ht0 2 (by decide); rw [h2, mul_zero, hA02] at h'
    rcases hb_cases with h | h <;> exact ha_ne (by linarith)
  have ht1_ne : t1 ≠ 0 := by
    intro h0; have h' := ht1 0 (by decide); rw [h0, zero_mul, hA10] at h'; exact ha_ne h'
  have hp1_rel : t0 * p 1 = a := by rw [← ht0 1 (by decide), hA01]
  have hp2_rel : t0 * p 2 = b := by rw [← ht0 2 (by decide), hA02]
  have hp3_rel : t0 * p 3 = cc := by rw [← ht0 3 (by decide), hA03]
  have h10_rel : t1 * p 0 = a := by rw [← ht1 0 (by decide), hA10]
  have h12_rel : t1 * p 2 = cc := by rw [← ht1 2 (by decide), hA12]
  have h13_rel : t1 * p 3 = b := by rw [← ht1 3 (by decide), hA13]
  have hsum0 : p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1 = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hp_sum
  have hnot_signed : ∀ δ : SignVec 4, δ ∈ halfMaxSignSet (by decide) v →
      signedSum v δ ≠ 0 := fun δ hδ h0 ↦ by
    have h4 : 4 ≤ ‖signedSum v δ‖ ^ 2 := by
      rw [(mem_maxSignSet_iff v δ).mp (hM1 δ hδ)]; exact four_le_discreteEnergySq v
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h4; linarith
  have hv_rel : (v 0).1 - (v 1).1 - (v 2).1 + (v 3).1 = 0 := by
    rcases hb_cases with hb_pos | hb_neg <;> rcases hc_cases with hc_pos | hc_neg
    · have ht_eq : t1 = t0 := mul_right_cancel₀ hp2_ne (by linarith)
      have hp0_eq : p 0 = p 2 := mul_left_cancel₀ ht0_ne (by
        calc t0 * p 0 = t1 * p 0 := by rw [ht_eq]
        _ = a := h10_rel
        _ = b := hb_pos.symm
        _ = t0 * p 2 := hp2_rel.symm)
      have hp1_eq : p 1 = p 2 := mul_left_cancel₀ ht0_ne (by rw [hp1_rel, hp2_rel, hb_pos])
      have hp3_eq : p 3 = p 2 := mul_left_cancel₀ ht0_ne (by rw [hp3_rel, hp2_rel, hb_pos, hc_pos])
      exfalso; apply hnot_signed s1111 h1
      have h0 : p 2 • signedSum v s1111 = 0 := by
        rw [signedSum_def, Fin.sum_univ_four]
        simp only [s1111, sign4, sgn4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ite_true, one_smul]
        have h' : p 2 • ((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) =
            p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1 := by
          rw [hp0_eq, hp1_eq, hp3_eq]; module
        rw [h', hsum0]
      exact (smul_eq_zero.mp h0).resolve_left hp2_ne
    · have ht_eq : t1 = -t0 := mul_right_cancel₀ hp2_ne (by linarith)
      have hp0_eq : p 0 = -p 2 := mul_left_cancel₀ ht0_ne (by
        calc t0 * p 0 = -(t1 * p 0) := by rw [ht_eq]; ring
        _ = -a := by rw [h10_rel]
        _ = t0 * (-p 2) := by rw [mul_neg, hp2_rel, hb_pos])
      have hp1_eq : p 1 = p 2 := mul_left_cancel₀ ht0_ne (by rw [hp1_rel, hp2_rel, hb_pos])
      have hp3_eq : p 3 = -p 2 := mul_left_cancel₀ ht0_ne (by
        rw [mul_neg, hp3_rel, hp2_rel, hb_pos, hc_neg])
      have h0 : p 2 • ((v 0).1 - (v 1).1 - (v 2).1 + (v 3).1) = 0 := by
        have h' : p 2 • ((v 0).1 - (v 1).1 - (v 2).1 + (v 3).1) =
            -(p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1) := by
          rw [hp0_eq, hp1_eq, hp3_eq]; module
        rw [h', hsum0, neg_zero]
      exact (smul_eq_zero.mp h0).resolve_left hp2_ne
    · have ht_eq : t1 = -t0 := mul_right_cancel₀ hp2_ne (by linarith)
      have hp0_eq : p 0 = p 2 := mul_left_cancel₀ ht0_ne (by
        calc t0 * p 0 = -(t1 * p 0) := by rw [ht_eq]; ring
        _ = -a := by rw [h10_rel]
        _ = t0 * p 2 := by rw [hp2_rel, hb_neg])
      have hp1_eq : p 1 = -p 2 := mul_left_cancel₀ ht0_ne (by
        rw [mul_neg, hp1_rel, hp2_rel, hb_neg, neg_neg])
      have hp3_eq : p 3 = -p 2 := mul_left_cancel₀ ht0_ne (by
        calc t0 * p 3 = cc := hp3_rel
        _ = a := hc_pos
        _ = -b := by rw [hb_neg, neg_neg]
        _ = t0 * (-p 2) := by rw [mul_neg, hp2_rel])
      exfalso; apply hnot_signed s1m1m h3
      have h0 : p 2 • signedSum v s1m1m = 0 := by
        rw [signedSum_def, Fin.sum_univ_four]
        simp only [s1m1m, sign4, sgn4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
        have h' : p 2 • ((v 0).1 + -(v 1).1 + (v 2).1 + -(v 3).1) =
            p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1 := by
          rw [hp0_eq, hp1_eq, hp3_eq]; module
        rw [h', hsum0]
      exact (smul_eq_zero.mp h0).resolve_left hp2_ne
    · have ht_eq : t1 = t0 := mul_right_cancel₀ hp2_ne (by linarith)
      have hp0_eq : p 0 = -p 2 := mul_left_cancel₀ ht0_ne (by
        calc t0 * p 0 = t1 * p 0 := by rw [ht_eq]
        _ = a := h10_rel
        _ = t0 * (-p 2) := by rw [mul_neg, hp2_rel, hb_neg, neg_neg])
      have hp1_eq : p 1 = -p 2 := mul_left_cancel₀ ht0_ne (by
        rw [mul_neg, hp1_rel, hp2_rel, hb_neg, neg_neg])
      have hp3_eq : p 3 = p 2 := mul_left_cancel₀ ht0_ne (by rw [hp3_rel, hp2_rel, hb_neg, hc_neg])
      exfalso; apply hnot_signed s11mm h2
      have h0 : p 2 • signedSum v s11mm = 0 := by
        rw [signedSum_def, Fin.sum_univ_four]
        simp only [s11mm, sign4, sgn4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
        have h' : p 2 • ((v 0).1 + (v 1).1 + -(v 2).1 + -(v 3).1) =
            -(p 0 • (v 0).1 + p 1 • (v 1).1 + p 2 • (v 2).1 + p 3 • (v 3).1) := by
          rw [hp0_eq, hp1_eq, hp3_eq]; module
        rw [h', hsum0, neg_zero]
      exact (smul_eq_zero.mp h0).resolve_left hp2_ne
  have hv3 : (v 3).1 = -(v 0).1 + (v 1).1 + (v 2).1 := by
    have hsub : (v 3).1 - (-(v 0).1 + (v 1).1 + (v 2).1) =
        (v 0).1 - (v 1).1 - (v 2).1 + (v 3).1 := by abel
    exact sub_eq_zero.mp (hsub.trans hv_rel)
  have hg03 : ⟪(v 0).1, (v 3).1⟫_ℝ = -1 + ⟪(v 0).1, (v 1).1⟫_ℝ + ⟪(v 0).1, (v 2).1⟫_ℝ := by
    rw [hv3, inner_add_right, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (v 0), one_pow]
  have hg13 : ⟪(v 1).1, (v 3).1⟫_ℝ = -⟪(v 0).1, (v 1).1⟫_ℝ + 1 + ⟪(v 1).1, (v 2).1⟫_ℝ := by
    rw [hv3, inner_add_right, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (v 1), one_pow, real_inner_comm (v 1).1 (v 0).1]
  have hg23 : ⟪(v 2).1, (v 3).1⟫_ℝ = -⟪(v 0).1, (v 2).1⟫_ℝ + ⟪(v 1).1, (v 2).1⟫_ℝ + 1 := by
    rw [hv3, inner_add_right, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (v 2), one_pow, real_inner_comm (v 2).1 (v 0).1,
      real_inner_comm (v 2).1 (v 1).1]
  have hv3_norm : ‖(v 3).1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere (v 3), one_pow]
  have hv3_expand : ‖-(v 0).1 + (v 1).1 + (v 2).1‖ ^ 2 =
      3 - 2 * ⟪(v 0).1, (v 1).1⟫_ℝ - 2 * ⟪(v 0).1, (v 2).1⟫_ℝ + 2 * ⟪(v 1).1, (v 2).1⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    rw [real_inner_comm (v 1).1 (v 0).1, real_inner_comm (v 2).1 (v 0).1,
      real_inner_comm (v 2).1 (v 1).1]
    ring
  rw [← hv3] at hv3_expand
  have hs1 := (mem_maxSignSet_iff v s1111).mp (hM1 s1111 h1)
  have hs2 := (mem_maxSignSet_iff v s11mm).mp (hM1 s11mm h2)
  have hs3 := (mem_maxSignSet_iff v s1m1m).mp (hM1 s1m1m h3)
  rw [norm_signedSum_sq_eq_sum] at hs1 hs2 hs3
  simp only [s1111, s11mm, s1m1m, sign4, sgn4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hs1 hs2 hs3
  norm_num at hs1 hs2 hs3
  have hg01 : ⟪(v 0).1, (v 1).1⟫_ℝ = 1 / 3 := by linarith
  have hg02 : ⟪(v 0).1, (v 2).1⟫_ℝ = 1 / 3 := by linarith
  have hg12 : ⟪(v 1).1, (v 2).1⟫_ℝ = -1 / 3 := by linarith
  have hg03' : ⟪(v 0).1, (v 3).1⟫_ℝ = -1 / 3 := by linarith
  have hg13' : ⟪(v 1).1, (v 3).1⟫_ℝ = 1 / 3 := by linarith
  have hg23' : ⟪(v 2).1, (v 3).1⟫_ℝ = 1 / 3 := by linarith
  have hg10 : ⟪(v 1).1, (v 0).1⟫_ℝ = 1 / 3 := (real_inner_comm _ _).trans hg01
  have hg20 : ⟪(v 2).1, (v 0).1⟫_ℝ = 1 / 3 := (real_inner_comm _ _).trans hg02
  have hg21 : ⟪(v 2).1, (v 1).1⟫_ℝ = -1 / 3 := (real_inner_comm _ _).trans hg12
  have hg30 : ⟪(v 3).1, (v 0).1⟫_ℝ = -1 / 3 := (real_inner_comm _ _).trans hg03'
  have hg31 : ⟪(v 3).1, (v 1).1⟫_ℝ = 1 / 3 := (real_inner_comm _ _).trans hg13'
  have hg32 : ⟪(v 3).1, (v 2).1⟫_ℝ = 1 / 3 := (real_inner_comm _ _).trans hg23'
  refine (isCubeType_iff_gram v).mpr ⟨Equiv.refl _, default, ?_⟩
  ext i j
  rw [Matrix.gram_apply, cubeGramMatrix_def]
  have hdef : (default : SignVec 4).1 = fun _ ↦ 1 := rfl
  rw [hdef]
  simp only [one_smul, Equiv.refl_apply]
  fin_cases i <;> fin_cases j <;>
    simp [norm_eq_of_mem_sphere, hg01, hg02, hg03', hg12, hg13', hg23',
      hg10, hg20, hg21, hg30, hg31, hg32]

/-- Pointwise sign transformation induced by `signFlip δ (v ∘ σ)`. -/
@[expose] def transformSign (δ : SignVec 4) (σ : Equiv.Perm (Fin 4)) (γ : SignVec 4) :
    SignVec 4 :=
  ⟨fun i ↦ δ.1 (σ.symm i) * γ.1 (σ.symm i), fun i ↦ by
    rcases δ.2 (σ.symm i) with h1 | h1 <;> rcases γ.2 (σ.symm i) with h2 | h2 <;>
      norm_num [h1, h2]⟩

/-- Unfolding `transformSign`. -/
@[simp]
lemma transformSign_apply (δ : SignVec 4) (σ : Equiv.Perm (Fin 4)) (γ : SignVec 4) (i : Fin 4) :
    (transformSign δ σ γ).1 i = δ.1 (σ.symm i) * γ.1 (σ.symm i) :=
  rfl

/-- Behavior of `signedSum` under `signFlip δ (v ∘ σ)`. -/
lemma signedSum_signFlip_comp_perm (v : Fin 4 → UnitSphere 3) (δ : SignVec 4)
    (σ : Equiv.Perm (Fin 4)) (γ : SignVec 4) :
    signedSum (signFlip δ (v ∘ σ)) γ = signedSum v (transformSign δ σ γ) := by
  simp only [signedSum_def, coe_signFlip_apply, Function.comp_apply, smul_smul, mul_comm]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp σ fun j ↦ (transformSign δ σ γ).1 j • (v j).1)
  simp [transformSign, Equiv.symm_apply_apply]

/-- Transport of `maxSignSet` under `signFlip δ (v ∘ σ)`. -/
lemma mem_maxSignSet_signFlip_comp_perm {v : Fin 4 → UnitSphere 3} {δ : SignVec 4}
    {σ : Equiv.Perm (Fin 4)} {γ : SignVec 4} :
    γ ∈ maxSignSet (signFlip δ (v ∘ σ)) ↔ transformSign δ σ γ ∈ maxSignSet v := by
  simp [mem_maxSignSet_iff, signedSum_signFlip_comp_perm]

private lemma notMem_maxSignSet_of_notMem_halfMax {v : Fin 4 → UnitSphere 3} {α : SignVec 4}
    (h0 : α.1 0 = 1) (hnot : α ∉ halfMaxSignSet (by decide) v) :
    α ∉ maxSignSet v ∧ -α ∉ maxSignSet v := by
  refine ⟨fun h ↦ hnot ((mem_halfMaxSignSet_iff (by decide) v α).mpr ⟨h, h0⟩), fun h ↦ ?_⟩
  rw [neg_mem_maxSignSet_iff] at h
  exact hnot ((mem_halfMaxSignSet_iff (by decide) v α).mpr ⟨h, h0⟩)

private lemma halfMax_even_reduce {v : Fin 4 → UnitSphere 3}
    (heven : ∀ α ∈ halfMaxSignSet (by decide) v,
      α = s1111 ∨ α = s11mm ∨ α = s1m1m ∨ α = s1mm1)
    {δ : SignVec 4} {σ : Equiv.Perm (Fin 4)} {m : SignVec 4}
    (hm0 : m.1 0 = 1) (hm : m ∉ halfMaxSignSet (by decide) v)
    (h1 : transformSign δ σ s1111 ∈ maxSignSet v)
    (h2 : transformSign δ σ s11mm ∈ maxSignSet v)
    (h3 : transformSign δ σ s1m1m ∈ maxSignSet v)
    (hbad : ∀ γ : SignVec 4, γ.1 0 = 1 →
      γ ≠ s1111 → γ ≠ s11mm → γ ≠ s1m1m →
      (transformSign δ σ γ = m ∨ transformSign δ σ γ = -m) ∨
      ∃ β : SignVec 4, β.1 0 = 1 ∧
        (β = s1mmm ∨ β = s1m11 ∨ β = s11m1 ∨ β = s111m) ∧
        (transformSign δ σ γ = β ∨ transformSign δ σ γ = -β)) :
    halfMaxSignSet (by decide) (signFlip δ (v ∘ σ)) = {s1111, s11mm, s1m1m} := by
  ext γ
  rw [mem_halfMaxSignSet_iff, mem_maxSignSet_signFlip_comp_perm]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hγ, hγ0⟩
    by_contra hnot
    push Not at hnot
    rcases hbad γ hγ0 hnot.1 hnot.2.1 hnot.2.2 with (he | he) | ⟨β, hβ0, hβodd, he⟩
    · have hbad_m := notMem_maxSignSet_of_notMem_halfMax hm0 hm
      rw [he] at hγ; exact hbad_m.1 hγ
    · have hbad_m := notMem_maxSignSet_of_notMem_halfMax hm0 hm
      rw [he] at hγ; exact hbad_m.2 hγ
    · have hβ_not : β ∉ halfMaxSignSet (by decide) v := fun hmem ↦ by
        rcases heven β hmem with rfl | rfl | rfl | rfl <;>
          rcases hβodd with hq | hq | hq | hq
        all_goals
          exact absurd (congrArg (fun d : SignVec 4 ↦ (d.1 1, d.1 2, d.1 3)) hq) (by
            norm_num [s1111, s11mm, s1m1m, s1mm1, s1mmm, s1m11, s11m1, s111m, sign4, sgn4])
      have hbad_β := notMem_maxSignSet_of_notMem_halfMax hβ0 hβ_not
      rcases he with he | he <;> rw [he] at hγ
      · exact hbad_β.1 hγ
      · exact hbad_β.2 hγ
  · rintro (rfl | rfl | rfl)
    · exact ⟨h1, by norm_num [s1111, sign4, sgn4]⟩
    · exact ⟨h2, by norm_num [s11mm, sign4, sgn4]⟩
    · exact ⟨h3, by norm_num [s1m1m, sign4, sgn4]⟩

/-- Any spanning local minimum on `(S^2)^4` with distinct lines whose half-maximizer set is
contained in the four even sign vectors is of cube type. -/
theorem cube_of_even_halfMaxSignSet {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (heven : ∀ α ∈ halfMaxSignSet (by decide) v,
      α = s1111 ∨ α = s11mm ∨ α = s1m1m ∨ α = s1mm1) :
    IsCubeType v := by
  set M := halfMaxSignSet (by decide) v
  have hM := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  have hcard : 3 ≤ M.card := three_le_card_halfMaxSignSet_of_isLocalMin hv hspan hneq hM
  have hM1 : ∀ α ∈ M, α ∈ maxSignSet v := ((isHalfMaxSignSet_def _ _).mp hM).1
  have hnot4 := not_all_four_even_maxSignSet v
  have htr : ∀ (δ : SignVec 4) (σ : Equiv.Perm (Fin 4)),
      halfMaxSignSet (by decide) (signFlip δ (v ∘ σ)) = {s1111, s11mm, s1m1m} →
      IsCubeType v := fun δ σ hMeq ↦
    (isCubeType_signFlip_comp_perm δ σ).mp
      (cube_of_three_even (isLocalMin_discreteEnergySq_signFlip
        (isLocalMin_discreteEnergySq_comp_perm hv σ) δ)
        ((span_signFlip_comp_perm δ σ).trans hspan) hMeq)
  have hcard3 : ∀ a b c : SignVec 4, ({a, b, c} : Finset (SignVec 4)).card ≤ 3 := fun a b c ↦
    (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le b {c}
      simp only [Finset.card_singleton] at this
      omega)
  have hdefault : ∀ i : Fin 4, (default : SignVec 4).1 i = 1 := fun _ ↦ rfl
  by_cases hm4 : s1mm1 ∉ M
  · refine cube_of_three_even hv hspan ?_
    refine Finset.eq_of_subset_of_card_le (fun α hα ↦ ?_) ((hcard3 _ _ _).trans hcard)
    rcases heven α hα with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact absurd hα hm4
  · rw [not_not] at hm4
    by_cases hm3 : s1m1m ∉ M
    · have hM_eq : M = {s1111, s11mm, s1mm1} := by
        refine Finset.eq_of_subset_of_card_le (fun α hα ↦ ?_) ((hcard3 _ _ _).trans hcard)
        rcases heven α hα with rfl | rfl | rfl | rfl <;> [simp; simp; exact absurd hα hm3; simp]
      have hmem1 : s1111 ∈ M := by rw [hM_eq]; simp
      have hmem2 : s11mm ∈ M := by rw [hM_eq]; simp
      refine htr default (Equiv.swap 2 3) (halfMax_even_reduce heven
        (by norm_num [s1m1m, sign4, sgn4]) hm3 ?_ ?_ ?_ ?_)
      · convert hM1 s1111 hmem1 using 2
        ext i; fin_cases i <;>
          simp [transformSign, s1111, sign4, sgn4, hdefault, Equiv.symm_swap, Equiv.swap_apply_def]
      · convert hM1 s11mm hmem2 using 2
        ext i; fin_cases i <;>
          simp [transformSign, s11mm, sign4, sgn4, hdefault, Equiv.symm_swap, Equiv.swap_apply_def]
      · convert hM1 s1mm1 hm4 using 2
        ext i; fin_cases i <;>
          simp [transformSign, s1m1m, s1mm1, sign4, sgn4, hdefault,
            Equiv.symm_swap, Equiv.swap_apply_def]
      · intro γ hγ0 h1 h2 h3
        rcases sign4_cases γ hγ0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
        · exact absurd rfl h1
        · exact absurd rfl h2
        · exact absurd rfl h3
        · left; left; ext i; fin_cases i <;>
            simp [transformSign, s1mm1, s1m1m, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · right; refine ⟨s1mmm, by norm_num [s1mmm, sign4, sgn4], Or.inl rfl, Or.inl ?_⟩
          ext i; fin_cases i <;>
            simp [transformSign, s1mmm, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · right; refine ⟨s1m11, by norm_num [s1m11, sign4, sgn4], Or.inr (Or.inl rfl), Or.inl ?_⟩
          ext i; fin_cases i <;>
            simp [transformSign, s1m11, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · right; refine ⟨s111m, by norm_num [s111m, sign4, sgn4],
            Or.inr (Or.inr (Or.inr rfl)), Or.inl ?_⟩
          ext i; fin_cases i <;>
            simp [transformSign, s11m1, s111m, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · right; refine ⟨s11m1, by norm_num [s11m1, sign4, sgn4], Or.inr (Or.inr (Or.inl rfl)),
            Or.inl ?_⟩
          ext i; fin_cases i <;>
            simp [transformSign, s111m, s11m1, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
    · rw [not_not] at hm3
      by_cases hm2 : s11mm ∉ M
      · have hM_eq : M = {s1111, s1m1m, s1mm1} := by
          refine Finset.eq_of_subset_of_card_le (fun α hα ↦ ?_) ((hcard3 _ _ _).trans hcard)
          rcases heven α hα with rfl | rfl | rfl | rfl <;> [simp; exact absurd hα hm2; simp; simp]
        have hmem1 : s1111 ∈ M := by rw [hM_eq]; simp
        refine htr default (Equiv.swap 1 3) (halfMax_even_reduce heven
          (by norm_num [s11mm, sign4, sgn4]) hm2 ?_ ?_ ?_ ?_)
        · convert hM1 s1111 hmem1 using 2
          ext i; fin_cases i <;>
            simp [transformSign, s1111, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · convert hM1 s1mm1 hm4 using 2
          ext i; fin_cases i <;>
            simp [transformSign, s11mm, s1mm1, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · convert hM1 s1m1m hm3 using 2
          ext i; fin_cases i <;>
            simp [transformSign, s1m1m, sign4, sgn4, hdefault,
              Equiv.symm_swap, Equiv.swap_apply_def]
        · intro γ hγ0 h1 h2 h3
          rcases sign4_cases γ hγ0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact absurd rfl h3
          · left; left; ext i; fin_cases i <;>
              simp [transformSign, s1mm1, s11mm, sign4, sgn4, hdefault,
                Equiv.symm_swap, Equiv.swap_apply_def]
          · right; refine ⟨s1mmm, by norm_num [s1mmm, sign4, sgn4], Or.inl rfl, Or.inl ?_⟩
            ext i; fin_cases i <;>
              simp [transformSign, s1mmm, sign4, sgn4, hdefault,
                Equiv.symm_swap, Equiv.swap_apply_def]
          · right; refine ⟨s111m, by norm_num [s111m, sign4, sgn4],
              Or.inr (Or.inr (Or.inr rfl)), Or.inl ?_⟩
            ext i; fin_cases i <;>
              simp [transformSign, s1m11, s111m, sign4, sgn4, hdefault,
                Equiv.symm_swap, Equiv.swap_apply_def]
          · right; refine ⟨s11m1, by norm_num [s11m1, sign4, sgn4], Or.inr (Or.inr (Or.inl rfl)),
              Or.inl ?_⟩
            ext i; fin_cases i <;>
              simp [transformSign, s11m1, sign4, sgn4, hdefault,
                Equiv.symm_swap, Equiv.swap_apply_def]
          · right; refine ⟨s1m11, by norm_num [s1m11, sign4, sgn4], Or.inr (Or.inl rfl), Or.inl ?_⟩
            ext i; fin_cases i <;>
              simp [transformSign, s111m, s1m11, sign4, sgn4, hdefault,
                Equiv.symm_swap, Equiv.swap_apply_def]
      · rw [not_not] at hm2
        have hm1 : s1111 ∉ M := fun hmem1 ↦
          hnot4 ⟨hM1 s1111 hmem1, hM1 s11mm hm2, hM1 s1m1m hm3, hM1 s1mm1 hm4⟩
        refine htr s1mm1 (Equiv.refl _) (halfMax_even_reduce heven
          (by norm_num [s1111, sign4, sgn4]) hm1 ?_ ?_ ?_ ?_)
        · convert hM1 s1mm1 hm4 using 2
          ext i; fin_cases i <;> simp [transformSign, s1111, s1mm1, sign4, sgn4]
        · convert hM1 s1m1m hm3 using 2
          ext i; fin_cases i <;> simp [transformSign, s11mm, s1m1m, s1mm1, sign4, sgn4]
        · convert hM1 s11mm hm2 using 2
          ext i; fin_cases i <;> simp [transformSign, s1m1m, s11mm, s1mm1, sign4, sgn4]
        · intro γ hγ0 h1 h2 h3
          rcases sign4_cases γ hγ0 with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact absurd rfl h3
          · left; left; ext i; fin_cases i <;> simp [transformSign, s1mm1, s1111, sign4, sgn4]
          · right; refine ⟨s111m, by norm_num [s111m, sign4, sgn4],
              Or.inr (Or.inr (Or.inr rfl)), Or.inl ?_⟩
            ext i; fin_cases i <;> simp [transformSign, s1mmm, s111m, s1mm1, sign4, sgn4]
          · right; refine ⟨s11m1, by norm_num [s11m1, sign4, sgn4],
              Or.inr (Or.inr (Or.inl rfl)), Or.inl ?_⟩
            ext i; fin_cases i <;> simp [transformSign, s1m11, s11m1, s1mm1, sign4, sgn4]
          · right; refine ⟨s1m11, by norm_num [s1m11, sign4, sgn4], Or.inr (Or.inl rfl), Or.inl ?_⟩
            ext i; fin_cases i <;> simp [transformSign, s11m1, s1m11, s1mm1, sign4, sgn4]
          · right; refine ⟨s1mmm, by norm_num [s1mmm, sign4, sgn4], Or.inl rfl, Or.inl ?_⟩
            ext i; fin_cases i <;> simp [transformSign, s111m, s1mmm, s1mm1, sign4, sgn4]

/-! ### Exclusion of Cardinality-3 and `{s1111, s11mm, s1mmm, s111m}` Case-2 Branches -/

/-- Exclusion of the 3-element mixed-parity active set `{s1111, s11mm, s1mmm}`. -/
lemma not_card_three_case2 {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hM_eq : halfMaxSignSet (by decide) v = {s1111, s11mm, s1mmm}) :
    False := by
  have hM := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  obtain ⟨c, hc_ne, hpar⟩ := exists_coeff_linearComb_parallel_of_isLocalMin
    (by decide : 1 ≤ 4) hv hM
  have h1 : s1111 ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h2 : s11mm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h3 : s1mmm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  set x := c ⟨s1111, h1⟩
  set y := c ⟨s11mm, h2⟩
  set z := c ⟨s1mmm, h3⟩
  have hsum : ∀ i : Fin 4, ∑ γ : halfMaxSignSet (by decide) v,
      (c γ * γ.1.1 i) • signedSum v γ.1 =
      (x * s1111.1 i) • signedSum v s1111 + (y * s11mm.1 i) • signedSum v s11mm +
        (z * s1mmm.1 i) • signedSum v s1mmm := fun i ↦ by
    have h12 : s1111 ≠ s11mm := fun h ↦ by
      have h2' := congrArg (fun d : SignVec 4 ↦ d.1 2) h; norm_num at h2'
    have h13 : s1111 ≠ s1mmm := fun h ↦ by
      have h1' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h1'
    have h23 : s11mm ≠ s1mmm := fun h ↦ by
      have h1' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h1'
    have huniv : (Finset.univ : Finset (halfMaxSignSet (by decide) v)) =
        {⟨s1111, h1⟩, ⟨s11mm, h2⟩, ⟨s1mmm, h3⟩} := by
      ext ⟨γ, hγ⟩; rw [hM_eq] at hγ; simp at hγ ⊢; tauto
    rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, h12, h13]),
      Finset.sum_pair (by simp [Subtype.ext_iff, h23]), add_assoc]
  obtain ⟨μ0, hμ0⟩ := hpar 0
  obtain ⟨μ1, hμ1⟩ := hpar 1
  obtain ⟨μ2, hμ2⟩ := hpar 2
  obtain ⟨μ3, hμ3⟩ := hpar 3
  rw [hsum 0] at hμ0; rw [hsum 1] at hμ1; rw [hsum 2] at hμ2; rw [hsum 3] at hμ3
  rw [show s1111.1 0 = 1 from rfl, show s11mm.1 0 = 1 from rfl,
    show s1mmm.1 0 = 1 from rfl, mul_one, mul_one, mul_one] at hμ0
  rw [show s1111.1 1 = 1 from rfl, show s11mm.1 1 = 1 from rfl,
    show s1mmm.1 1 = -1 from rfl, mul_one, mul_one, mul_neg_one, neg_smul] at hμ1
  rw [show s1111.1 2 = 1 from rfl, show s11mm.1 2 = -1 from rfl,
    show s1mmm.1 2 = -1 from rfl, mul_one, mul_neg_one, neg_smul] at hμ2
  rw [show s1111.1 3 = 1 from rfl, show s11mm.1 3 = -1 from rfl,
    show s1mmm.1 3 = -1 from rfl, mul_one, mul_neg_one, neg_smul] at hμ3
  have hμ2_zero : μ2 = 0 := by
    by_contra hnz
    have hv23 : (v 2).1 = (μ3 / μ2) • (v 3).1 := by
      have h := congrArg (μ2⁻¹ • ·) (hμ2.symm.trans hμ3)
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hnz, one_smul, ← div_eq_inv_mul] at h
    have habs : |μ3 / μ2| = 1 := by
      have h0 := norm_eq_of_mem_sphere (v 2)
      rwa [hv23, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (v 3), mul_one] at h0
    rcases (abs_eq (zero_le_one' ℝ)).mp habs with hk | hk
    · exact (hneq 2 3 (by decide)).1 (by simpa [hk] using hv23)
    · exact (hneq 2 3 (by decide)).2 (by simpa [hk] using hv23)
  rw [hμ2_zero, zero_smul] at hμ2
  have hM1_par : (2 * x) • signedSum v s1111 = μ0 • (v 0).1 := by
    have hadd := congrArg₂ (· + ·) hμ0 hμ2
    convert hadd using 1 <;> module
  have hM2_par : (2 * y) • signedSum v s11mm = μ1 • (v 1).1 := by
    have hsub := congrArg₂ (· - ·) hμ1 hμ2
    convert hsub using 1 <;> module
  have h13_ne : s1111 ≠ s1mmm := fun h ↦ by
    have h1' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h1'
  have h23_ne : s11mm ≠ s1mmm := fun h ↦ by
    have h1' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h1'
  have hx_ne : x ≠ 0 := fun hx0 ↦
    not_kkt_of_coeff_zero_except hspan hneq hM hc_ne hpar h2 h3 h23_ne fun γ ha hb ↦ by
      rcases show γ.1 = s1111 ∨ γ.1 = s11mm ∨ γ.1 = s1mmm by
        have hmem : γ.1 ∈ ({s1111, s11mm, s1mmm} : Finset (SignVec 4)) := hM_eq ▸ γ.2
        simpa using hmem with hc | hc | hc
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hx0
      · exact absurd hc ha
      · exact absurd hc hb
  have hy_ne : y ≠ 0 := fun hy0 ↦
    not_kkt_of_coeff_zero_except hspan hneq hM hc_ne hpar h1 h3 h13_ne fun γ ha hb ↦ by
      rcases show γ.1 = s1111 ∨ γ.1 = s11mm ∨ γ.1 = s1mmm by
        have hmem : γ.1 ∈ ({s1111, s11mm, s1mmm} : Finset (SignVec 4)) := hM_eq ▸ γ.2
        simpa using hmem with hc | hc | hc
      · exact absurd hc ha
      · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hy0
      · exact absurd hc hb
  set lam0 := μ0 / (2 * x)
  set lam1 := μ1 / (2 * y)
  have hM1_eq : signedSum v s1111 = lam0 • (v 0).1 := by
    have h := congrArg ((2 * x)⁻¹ • ·) hM1_par
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hx_ne), one_smul,
      ← div_eq_inv_mul] at h
  have hM2_eq : signedSum v s11mm = lam1 • (v 1).1 := by
    have h := congrArg ((2 * y)⁻¹ • ·) hM2_par
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hy_ne), one_smul,
      ← div_eq_inv_mul] at h
  have hadd_M : signedSum v s1111 + signedSum v s11mm =
      (2 : ℝ) • (v 0).1 + (2 : ℝ) • (v 1).1 := by
    rw [signedSum_def, signedSum_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [s1111, s11mm, sign4_zero, sign4_one, sign4_two, sign4_three,
      sgn4_true, sgn4_false, one_smul, neg_one_smul]
    module
  have hcomb : (2 - lam0) • (v 0).1 + (2 - lam1) • (v 1).1 = 0 := by
    have : lam0 • (v 0).1 + lam1 • (v 1).1 = (2 : ℝ) • (v 0).1 + (2 : ℝ) • (v 1).1 := by
      rw [← hM1_eq, ← hM2_eq, hadd_M]
    calc
      (2 - lam0) • (v 0).1 + (2 - lam1) • (v 1).1
        = ((2 : ℝ) • (v 0).1 + (2 : ℝ) • (v 1).1) - (lam0 • (v 0).1 + lam1 • (v 1).1) := by
          module
      _ = 0 := by rw [this, sub_self]
  have hlam0 : lam0 = 2 := by
    by_contra hne
    have h20 : 2 - lam0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hv01 : (v 0).1 = (-((2 - lam1) / (2 - lam0))) • (v 1).1 := by
      have h := congrArg ((2 - lam0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hcomb)
      rw [smul_smul, inv_mul_cancel₀ h20, one_smul, smul_neg, smul_smul, ← neg_smul,
        ← div_eq_inv_mul] at h
      exact h
    have habs : |-((2 - lam1) / (2 - lam0))| = 1 := by
      have hn0 := norm_eq_of_mem_sphere (v 0)
      rwa [hv01, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (v 1), mul_one] at hn0
    rcases (abs_eq (zero_le_one' ℝ)).mp habs with hk | hk
    · exact (hneq 0 1 (by decide)).1 (by simpa [hk] using hv01)
    · exact (hneq 0 1 (by decide)).2 (by simpa [hk] using hv01)
  have hnorm_sq : ‖signedSum v s1111‖ ^ 2 = 4 := by
    rw [hM1_eq, hlam0, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (v 0), mul_one]
    norm_num
  have hE4 : discreteEnergySq v = 4 := by
    have hs1 : s1111 ∈ maxSignSet v := ((isHalfMaxSignSet_def v _).mp hM).1 s1111 h1
    rw [← (mem_maxSignSet_iff v s1111).mp hs1, hnorm_sq]
  exact not_discreteEnergySq_eq_four_fin_four_three v hE4

/-- Exclusion of the 4-element mixed-parity active set `{s1111, s11mm, s1mmm, s111m}`. -/
lemma not_card_four_s111m {v : Fin 4 → UnitSphere 3}
    (hv : IsLocalMin (discreteEnergySq (n := 4) (p := 3)) v)
    (hneq : ∀ i j : Fin 4, i ≠ j → (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ -(v j).1)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin 4 ↦ (v i : EuclideanSpace ℝ (Fin 3))) = ⊤)
    (hM_eq : halfMaxSignSet (by decide) v = {s1111, s11mm, s1mmm, s111m}) :
    False := by
  have hM := isHalfMaxSignSet_halfMaxSignSet (by decide : 1 ≤ 4) v
  obtain ⟨c, hc_ne, hpar⟩ := exists_coeff_linearComb_parallel_of_isLocalMin
    (by decide : 1 ≤ 4) hv hM
  have h1 : s1111 ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h2 : s11mm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h3 : s1mmm ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  have h4 : s111m ∈ halfMaxSignSet (by decide) v := by rw [hM_eq]; simp
  set x := c ⟨s1111, h1⟩
  set y := c ⟨s11mm, h2⟩
  set z := c ⟨s1mmm, h3⟩
  set w := c ⟨s111m, h4⟩
  let A : Fin 4 → Fin 4 → ℝ := fun i j ↦ ∑ γ : halfMaxSignSet (by decide) v,
    c γ * γ.1.1 i * γ.1.1 j
  have hA : ∀ i : Fin 4, ∃ μ : ℝ, ∑ j : Fin 4, A i j • (v j).1 = μ • (v i).1 := fun i ↦ by
    obtain ⟨μ, hμ⟩ := hpar i
    exact ⟨μ, by simpa only [A, kkt_sum_eq_matrix] using hμ⟩
  obtain ⟨p, -, -, huniq⟩ := unique_kernel_rel hspan
  have hfac := kkt_row_factor huniq hA
  have h12 : s1111 ≠ s11mm := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 2) h; norm_num at h'
  have h13 : s1111 ≠ s1mmm := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have h14 : s1111 ≠ s111m := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 3) h; norm_num at h'
  have h23 : s11mm ≠ s1mmm := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have h24 : s11mm ≠ s111m := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 2) h; norm_num at h'
  have h34 : s1mmm ≠ s111m := fun h ↦ by
    have h' := congrArg (fun d : SignVec 4 ↦ d.1 1) h; norm_num at h'
  have hM_sum : ∀ i j : Fin 4,
      A i j = x * s1111.1 i * s1111.1 j + y * s11mm.1 i * s11mm.1 j +
        z * s1mmm.1 i * s1mmm.1 j + w * s111m.1 i * s111m.1 j := fun i j ↦ by
    have huniv : (Finset.univ : Finset (halfMaxSignSet (by decide) v)) =
        {⟨s1111, h1⟩, ⟨s11mm, h2⟩, ⟨s1mmm, h3⟩, ⟨s111m, h4⟩} := by
      ext ⟨γ, hγ⟩; rw [hM_eq] at hγ; simp at hγ ⊢; tauto
    dsimp only [A]
    rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, h12, h13, h14]),
      Finset.sum_insert (by simp [Subtype.ext_iff, h23, h24]),
      Finset.sum_pair (by simp [Subtype.ext_iff, h34])]
    ring
  have hA01 : A 0 1 = x + y - z + w := by rw [hM_sum]; norm_num; ring
  have hA02 : A 0 2 = x - y - z + w := by rw [hM_sum]; norm_num; ring
  have hA03 : A 0 3 = x - y - z - w := by rw [hM_sum]; norm_num; ring
  have hA12 : A 1 2 = x - y + z + w := by rw [hM_sum]; norm_num; ring
  have hA13 : A 1 3 = x - y + z - w := by rw [hM_sum]; norm_num; ring
  have hA21 : A 2 1 = x - y + z + w := by rw [hM_sum]; norm_num; ring
  have hA23 : A 2 3 = x + y + z - w := by rw [hM_sum]; norm_num; ring
  have hcr1 := kkt_cross_ratio hfac (i := 0) (k := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) (by decide)
  have hcr2 := kkt_cross_ratio hfac (i := 0) (k := 2) (j := 1) (l := 3)
    (by decide) (by decide) (by decide) (by decide)
  rw [hA02, hA13, hA03, hA12] at hcr1
  rw [hA01, hA23, hA03, hA21] at hcr2
  have hwz : w * z = 0 := by linarith
  have hxy : x * y = 0 := by linarith
  have htwo : ∀ {α β : SignVec 4}, α ∈ halfMaxSignSet (by decide) v →
      β ∈ halfMaxSignSet (by decide) v → α ≠ β →
      (∀ γ : halfMaxSignSet (by decide) v, γ.1 ≠ α → γ.1 ≠ β → c γ = 0) → False :=
    fun ha hb hab hz ↦ not_kkt_of_coeff_zero_except hspan hneq hM hc_ne hpar ha hb hab hz
  have hall_mem : ∀ γ : halfMaxSignSet (by decide) v,
      γ.1 = s1111 ∨ γ.1 = s11mm ∨ γ.1 = s1mmm ∨ γ.1 = s111m := fun γ ↦ by
    have hmem : γ.1 ∈ ({s1111, s11mm, s1mmm, s111m} : Finset (SignVec 4)) := hM_eq ▸ γ.2
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases mul_eq_zero.mp hwz with hw0 | hz0 <;> rcases mul_eq_zero.mp hxy with hx0 | hy0
  · refine htwo h2 h3 h23 fun γ ha hb ↦ ?_
    rcases hall_mem γ with hc | hc | hc | hc
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hx0
    · exact absurd hc ha
    · exact absurd hc hb
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hw0
  · refine htwo h1 h3 h13 fun γ ha hb ↦ ?_
    rcases hall_mem γ with hc | hc | hc | hc
    · exact absurd hc ha
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hy0
    · exact absurd hc hb
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hw0
  · refine htwo h2 h4 h24 fun γ ha hb ↦ ?_
    rcases hall_mem γ with hc | hc | hc | hc
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hx0
    · exact absurd hc ha
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hz0
    · exact absurd hc hb
  · refine htwo h1 h4 h14 fun γ ha hb ↦ ?_
    rcases hall_mem γ with hc | hc | hc | hc
    · exact absurd hc ha
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hy0
    · exact (congrArg (fun u ↦ c u) (Subtype.ext hc)).trans hz0
    · exact absurd hc hb

end Papers.arxiv_2102_04599
