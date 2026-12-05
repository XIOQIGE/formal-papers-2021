module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pantea Haghighatkhah, Wouter Meulemans,
   Bettina Speckman, Jérôme Urhausen, Kevin Verbeek, "Obstructing Classification via
   Projection", arXiv:2105.09047, https://arxiv.org/abs/2105.09047. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09047.LinearSep

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Section 3: Generalized Separability & Theorem 3 (`arXiv:2105.09047`)

This module formalizes the well-behaved separation framework and Theorem 3 (`thm:Helly`) of
Section 3 of *Obstructing Classification via Projection* (`arXiv:2105.09047`):

## Main results

- `isBCSeparable_wellBehaved`, `isOneInftySeparable_wellBehaved`: `(b, c)`- and
  `(1, ∞)`-separability are well-behaved separation predicates.
- `isOneOneSeparable_iff_strictlyLinearlySeparable`: `(1, 1)`-separability equals strict linear
  separability for finite sets (`d ≥ 1`).
- `thm_helly_affine_counterexample`: non-injective affine maps violate Condition 3 even for
  `(1, 1)`- and `(1, ∞)`-separability.
- `thm_helly_general`, `thm_helly`: **Theorem 3** (`thm:Helly`), proving both the unconditional
  bound `min (sup_{j ≤ k - 1} (m_F j - j - 1)) (d - k + 1)` and the paper's stated bound
  `min (m_F (k - 1) - k) (d - k + 1)` under the sharp monotonicity hypothesis
  `∀ j ≤ k - 1, m_F j - j - 1 ≤ m_F (k - 1) - k`.
  (The sharpness counterexample `thm_helly_counterexample` is in `HellyCounterexample.lean`.)
-/

public section

namespace Papers.arxiv_2105_09047

open Set Finset

section WellBehaved

/-- Ordered `(b, c)`-separability pulls back along any affine map (not necessarily injective). -/
private lemma isOrderedBCSeparable_of_affineMap {d₁ d₂ b c : ℕ}
    (A : EuclideanSpace ℝ (Fin d₁) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d₂))
    {P Q : Set (EuclideanSpace ℝ (Fin d₁))}
    (h : IsOrderedBCSeparable b c (A '' P) (A '' Q)) :
    IsOrderedBCSeparable b c P Q := by
  rw [isOrderedBCSeparable_iff] at h ⊢
  obtain ⟨S, T, hS, hT, hP, hQ, hdisj⟩ := h
  refine ⟨fun i ↦ A ⁻¹' S i, fun j ↦ A ⁻¹' T j,
    fun i ↦ (hS i).affine_preimage A, fun j ↦ (hT j).affine_preimage A, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hP ⟨p, hp, rfl⟩)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · intro q hq
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hQ ⟨q, hq, rfl⟩)
    exact mem_iUnion.mpr ⟨j, hj⟩
  · rw [Set.disjoint_left] at hdisj ⊢
    intro x hxS hxT
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxS
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxT
    exact hdisj (mem_iUnion.mpr ⟨i, hi⟩) (mem_iUnion.mpr ⟨j, hj⟩)

/-- Ordered `(b, c)`-separability is invariant under injective affine maps. -/
private lemma isOrderedBCSeparable_affine_iff {d₁ d₂ b c : ℕ}
    (A : EuclideanSpace ℝ (Fin d₁) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (hA : Function.Injective A) (P Q : Set (EuclideanSpace ℝ (Fin d₁))) :
    IsOrderedBCSeparable b c P Q ↔ IsOrderedBCSeparable b c (A '' P) (A '' Q) := by
  refine ⟨fun h ↦ ?_, isOrderedBCSeparable_of_affineMap A⟩
  rw [isOrderedBCSeparable_iff] at h ⊢
  obtain ⟨S, T, hS, hT, hP, hQ, hdisj⟩ := h
  refine ⟨fun i ↦ A '' S i, fun j ↦ A '' T j,
    fun i ↦ (hS i).affine_image A, fun j ↦ (hT j).affine_image A, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hP hp)
    exact mem_iUnion.mpr ⟨i, ⟨p, hi, rfl⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hQ hq)
    exact mem_iUnion.mpr ⟨j, ⟨q, hj, rfl⟩⟩
  · rw [← image_iUnion, ← image_iUnion]
    exact Set.disjoint_image_of_injective hA hdisj

/-- Symmetric `(b, c)`-separability is a well-behaved separation predicate (Section 3). -/
theorem isBCSeparable_wellBehaved (b c : ℕ) : IsWellBehaved (IsBCSeparable b c) where
  proj_preserved := by
    intro d P Q w _ hnot hproj
    apply hnot
    have hEqP : projAlong w '' P = (projAlongLM w).toAffineMap '' P := by
      ext x; simp [projAlongLM_apply]
    have hEqQ : projAlong w '' Q = (projAlongLM w).toAffineMap '' Q := by
      ext x; simp [projAlongLM_apply]
    rw [hEqP, hEqQ, isBCSeparable_iff] at hproj
    rw [isBCSeparable_iff]
    exact hproj.imp (isOrderedBCSeparable_of_affineMap (projAlongLM w).toAffineMap)
      (isOrderedBCSeparable_of_affineMap (projAlongLM w).toAffineMap)
  mono := by
    intro d P P' Q Q' hP' hQ' h
    rw [isBCSeparable_iff, isOrderedBCSeparable_iff, isOrderedBCSeparable_iff] at h ⊢
    refine h.imp ?_ ?_
    · rintro ⟨S, T, hS, hT, hP, hQ, hdisj⟩
      exact ⟨S, T, hS, hT, hP'.trans hP, hQ'.trans hQ, hdisj⟩
    · rintro ⟨S, T, hS, hT, hP, hQ, hdisj⟩
      exact ⟨S, T, hS, hT, hP'.trans hP, hQ'.trans hQ, hdisj⟩
  affine_invariant := by
    intro d₁ d₂ A hA P Q
    rw [isBCSeparable_iff, isBCSeparable_iff,
      isOrderedBCSeparable_affine_iff A hA, isOrderedBCSeparable_affine_iff A hA]

/-- For finite point sets in `ℝ^d` (`d ≥ 1`), `(1, 1)`-separability is equivalent to strict linear
separability (Section 3). -/
theorem isOneOneSeparable_iff_strictlyLinearlySeparable {d : ℕ} (hd : 1 ≤ d)
    {P Q : Set (EuclideanSpace ℝ (Fin d))} (hP : P.Finite) (hQ : Q.Finite) :
    IsBCSeparable 1 1 P Q ↔ StrictlyLinearlySeparable P Q := by
  rw [fac_convexlinsep_strict (by omega) hP hQ, isBCSeparable_iff, or_self,
    isOrderedBCSeparable_iff]
  constructor
  · rintro ⟨S, T, hS, hT, hPs, hQt, hdisj⟩
    have hP0 : P ⊆ S 0 := by
      intro p hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hPs hp)
      rwa [Subsingleton.elim i 0] at hi
    have hQ0 : Q ⊆ T 0 := by
      intro q hq
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hQt hq)
      rwa [Subsingleton.elim j 0] at hj
    have hCH_P : convexHull ℝ P ⊆ S 0 := convexHull_min hP0 (hS 0)
    have hCH_Q : convexHull ℝ Q ⊆ T 0 := convexHull_min hQ0 (hT 0)
    have hdisj0 : Disjoint (S 0) (T 0) :=
      hdisj.mono (subset_iUnion S 0) (subset_iUnion T 0)
    exact hdisj0.mono hCH_P hCH_Q
  · intro hdisj
    refine ⟨fun _ ↦ convexHull ℝ P, fun _ ↦ convexHull ℝ Q,
      fun _ ↦ convex_convexHull ℝ P, fun _ ↦ convex_convexHull ℝ Q, ?_, ?_, ?_⟩
    · exact (subset_convexHull ℝ P).trans (subset_iUnion (fun _ : Fin 1 ↦ convexHull ℝ P) 0)
    · exact (subset_convexHull ℝ Q).trans (subset_iUnion (fun _ : Fin 1 ↦ convexHull ℝ Q) 0)
    · simpa [iUnion_const] using hdisj

/-- `(1, ∞)`-separability is a well-behaved separation predicate (Section 3). -/
theorem isOneInftySeparable_wellBehaved : IsWellBehaved IsOneInftySeparable where
  proj_preserved := by
    intro d P Q w _ hnot hproj
    apply hnot
    rw [isOneInftySeparable_iff] at hproj ⊢
    rw [← projAlong_image_convexHull, ← projAlong_image_convexHull] at hproj
    refine hproj.imp ?_ ?_
    · intro hd
      rw [Set.disjoint_left] at hd ⊢
      intro x hxP hxQ
      exact hd ⟨x, hxP, rfl⟩ ⟨x, hxQ, rfl⟩
    · intro hd
      rw [Set.disjoint_left] at hd ⊢
      intro x hxP hxQ
      exact hd ⟨x, hxP, rfl⟩ ⟨x, hxQ, rfl⟩
  mono := by
    intro d P P' Q Q' hP' hQ' h
    rw [isOneInftySeparable_iff] at h ⊢
    exact h.imp (fun hd ↦ hd.mono (convexHull_mono hP') hQ')
      (fun hd ↦ hd.mono hP' (convexHull_mono hQ'))
  affine_invariant := by
    intro d₁ d₂ A hA P Q
    rw [isOneInftySeparable_iff, isOneInftySeparable_iff,
      ← A.image_convexHull, ← A.image_convexHull,
      Set.disjoint_image_iff hA, Set.disjoint_image_iff hA]

/-- **Counterexample to unguarded Condition 3 of Section 3**: a non-injective (constant) affine map
breaks `F P Q ↔ F (A '' P) (A '' Q)` even for `(1, 1)`-separability and `(1, ∞)`-separability. -/
theorem thm_helly_affine_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1))
      (P Q : Set (EuclideanSpace ℝ (Fin 1))),
      IsBCSeparable 1 1 P Q ∧ ¬ IsBCSeparable 1 1 (A '' P) (A '' Q) ∧
      IsOneInftySeparable P Q ∧ ¬ IsOneInftySeparable (A '' P) (A '' Q) := by
  let A : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) 0
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have h1 : e0.ofLp 0 = 1 := by simp [e0]
    rw [h0] at h1
    simp at h1
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let Q : Set (EuclideanSpace ℝ (Fin 1)) := {e0}
  have hAP : A '' P = {0} := by simp [A, P]
  have hAQ : A '' Q = {0} := by simp [A, Q]
  have hdisj : Disjoint (convexHull ℝ P) (convexHull ℝ Q) := by
    simp [P, Q, convexHull_singleton, he0_ne.symm]
  have h11 : IsBCSeparable 1 1 P Q := by
    rw [isOneOneSeparable_iff_strictlyLinearlySeparable le_rfl (finite_singleton _)
      (finite_singleton _), fac_convexlinsep_strict zero_lt_one (finite_singleton _)
      (finite_singleton _)]
    exact hdisj
  have h11_not : ¬ IsBCSeparable 1 1 (A '' P) (A '' Q) := by
    rw [hAP, hAQ, isOneOneSeparable_iff_strictlyLinearlySeparable le_rfl (finite_singleton _)
      (finite_singleton _), fac_convexlinsep_strict zero_lt_one (finite_singleton _)
      (finite_singleton _)]
    simp [convexHull_singleton]
  have h1i : IsOneInftySeparable P Q := by
    rw [isOneInftySeparable_iff]
    left
    simpa [P, Q, convexHull_singleton] using he0_ne.symm
  have h1i_not : ¬ IsOneInftySeparable (A '' P) (A '' Q) := by
    rw [hAP, hAQ, isOneInftySeparable_iff]
    simp [convexHull_singleton]
  exact ⟨A, P, Q, h11, h11_not, h1i, h1i_not⟩

end WellBehaved

section HellyTheorem

/-- Given an orthonormal family `w` in `Aᗮ`, there exists a complementary orthonormal family `u`
such that `projAlongFamily u (projAlongFamily w x) = A.starProjection x` for all `x`. -/
private lemma exists_complementary_orthonormal {d r : ℕ}
    (A : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {w : Fin r → EuclideanSpace ℝ (Fin d)} (hw : Orthonormal ℝ w)
    (hwA : ∀ j : Fin r, w j ∈ Aᗮ) :
    ∃ (s : ℕ) (u : Fin s → EuclideanSpace ℝ (Fin d)),
      Orthonormal ℝ u ∧
      ∀ x : EuclideanSpace ℝ (Fin d), projAlongFamily u (projAlongFamily w x) =
        A.starProjection x := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (range w)
  have hWA : W ≤ Aᗮ := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hwA j)
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Aᗮ ⊓ Wᗮ
  let s : ℕ := Module.finrank ℝ U
  let bU := stdOrthonormalBasis ℝ U
  let u : Fin s → EuclideanSpace ℝ (Fin d) := fun l ↦ (bU l : EuclideanSpace ℝ (Fin d))
  have hu_on : Orthonormal ℝ u := by
    refine ⟨fun l ↦ ?_, fun l₁ l₂ hne ↦ ?_⟩
    · exact bU.orthonormal.1 l
    · exact bU.orthonormal.2 hne
  have hu_orth_w : ∀ (l : Fin s) (j : Fin r), inner ℝ (u l) (w j) = 0 := by
    intro l j
    have hl : u l ∈ Wᗮ := (bU l).2.2
    rw [Submodule.mem_orthogonal] at hl
    rw [real_inner_comm]
    exact hl (w j) (Submodule.subset_span ⟨j, rfl⟩)
  have hU_span : Submodule.span ℝ (range u) = U := by
    have hsub : Submodule.span ℝ (range u) ≤ U :=
      Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact (bU l).2)
    refine Submodule.eq_of_le_of_finrank_eq hsub ?_
    have hli : LinearIndependent ℝ u := hu_on.linearIndependent
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hsup : W ⊔ U = Aᗮ := by
    apply le_antisymm
    · exact sup_le hWA inf_le_left
    · intro x hx
      have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := W) x
      have hxW : W.starProjection x ∈ W := Submodule.starProjection_apply_mem W x
      have hxW_orth : Wᗮ.starProjection x ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ x
      have hx_in_Aorth : Wᗮ.starProjection x ∈ Aᗮ := by
        have hsub : Wᗮ.starProjection x = x - W.starProjection x :=
          eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hdecomp)
        rw [hsub]
        exact Submodule.sub_mem _ hx (hWA hxW)
      have hxU : Wᗮ.starProjection x ∈ U := ⟨hx_in_Aorth, hxW_orth⟩
      rw [← hdecomp]
      exact Submodule.add_mem_sup hxW hxU
  refine ⟨s, u, hu_on, fun x ↦ ?_⟩
  have hinner_proj : ∀ l : Fin s, inner ℝ (u l) (projAlongFamily w x) = inner ℝ (u l) x := by
    intro l
    rw [projAlongFamily_eq, inner_sub_right, inner_sum]
    have hzero : ∑ j : Fin r, inner ℝ (u l) (inner ℝ (w j) x • w j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_right, hu_orth_w l j, mul_zero]
    rw [hzero, sub_zero]
  have hproj_eq : projAlongFamily u (projAlongFamily w x) =
      x - (∑ j : Fin r, inner ℝ (w j) x • w j + ∑ l : Fin s, inner ℝ (u l) x • u l) := by
    rw [projAlongFamily_eq]
    simp only [hinner_proj]
    rw [projAlongFamily_eq]
    abel
  have hmemA : projAlongFamily u (projAlongFamily w x) ∈ A := by
    rw [← Submodule.orthogonal_orthogonal A, Submodule.mem_orthogonal]
    intro y hy
    rw [← hsup, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    rw [inner_add_left]
    have hy1_zero : inner ℝ y₁ (projAlongFamily u (projAlongFamily w x)) = 0 := by
      rw [Submodule.mem_span_range_iff_exists_fun] at hy₁
      obtain ⟨c, rfl⟩ := hy₁
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_left, hproj_eq, inner_sub_right, inner_add_right, inner_sum, inner_sum]
      have h1 : ∑ j' : Fin r, inner ℝ (w j) (inner ℝ (w j') x • w j') = inner ℝ (w j) x := by
        rw [Finset.sum_eq_single j]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw.1 j, one_pow, mul_one]
        · intro j' _ hne
          rw [real_inner_smul_right, hw.2 hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h2 : ∑ l : Fin s, inner ℝ (w j) (inner ℝ (u l) x • u l) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [real_inner_smul_right, real_inner_comm (u l) (w j), hu_orth_w l j, mul_zero]
      rw [h1, h2, add_zero, sub_self, mul_zero]
    have hy2_zero : inner ℝ y₂ (projAlongFamily u (projAlongFamily w x)) = 0 := by
      rw [← hU_span, Submodule.mem_span_range_iff_exists_fun] at hy₂
      obtain ⟨c, rfl⟩ := hy₂
      rw [sum_inner]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [real_inner_smul_left, hproj_eq, inner_sub_right, inner_add_right, inner_sum, inner_sum]
      have h1 : ∑ j : Fin r, inner ℝ (u l) (inner ℝ (w j) x • w j) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [real_inner_smul_right, hu_orth_w l j, mul_zero]
      have h2 : ∑ l' : Fin s, inner ℝ (u l) (inner ℝ (u l') x • u l') = inner ℝ (u l) x := by
        rw [Finset.sum_eq_single l]
        · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_on.1 l, one_pow, mul_one]
        · intro l' _ hne
          rw [real_inner_smul_right, hu_on.2 hne.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
      rw [h1, h2, zero_add, sub_self, mul_zero]
    rw [hy1_zero, hy2_zero, add_zero]
  have hdiff : x - projAlongFamily u (projAlongFamily w x) ∈ Aᗮ := by
    rw [hproj_eq, sub_sub_cancel]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hwA j)
    · exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (bU l).2.1
  symm
  have hstar : A.starProjection (projAlongFamily u (projAlongFamily w x)) =
      projAlongFamily u (projAlongFamily w x) :=
    Submodule.starProjection_eq_self_iff.mpr hmemA
  have hsub_zero : A.starProjection (x - projAlongFamily u (projAlongFamily w x)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff A).mpr hdiff
  have hlin : A.starProjection x -
      A.starProjection (projAlongFamily u (projAlongFamily w x)) = 0 := by
    rw [← map_sub]
    exact hsub_zero
  rw [sub_eq_zero.mp hlin, hstar]

/-- Dimension-minimal Helly witness inside a linear subspace `A`: by strong induction on
`j = finrank (vectorSpan (Q_- ∪ Q_+))`, find non-separable subsets `Q_-' ⊆ Q_-`, `Q_+' ⊆ Q_+`
whose own affine dimension `j'` satisfies `j' ≤ finrank A` and `|Q_-'| + |Q_+'| ≤ m j'`. -/
private lemma helly_dim_minimal {F : SepPred} (hF : IsWellBehaved F) {m : ℕ → ℕ}
    {d : ℕ} (A : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hm : ∀ j ≤ Module.finrank ℝ A, HasHellyBound F j (m j))
    (Qneg Qpos : Finset (EuclideanSpace ℝ (Fin d)))
    (hQneg : (Qneg : Set (EuclideanSpace ℝ (Fin d))) ⊆ A)
    (hQpos : (Qpos : Set (EuclideanSpace ℝ (Fin d))) ⊆ A)
    (hnot : ¬ F (Qneg : Set (EuclideanSpace ℝ (Fin d))) (Qpos : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (Qneg' Qpos' : Finset (EuclideanSpace ℝ (Fin d))),
      Qneg' ⊆ Qneg ∧ Qpos' ⊆ Qpos ∧
      ¬ F (Qneg' : Set (EuclideanSpace ℝ (Fin d))) (Qpos' : Set (EuclideanSpace ℝ (Fin d))) ∧
      let j' := Module.finrank ℝ
        (vectorSpan ℝ ((Qneg' : Set (EuclideanSpace ℝ (Fin d))) ∪ Qpos'))
      j' ≤ Module.finrank ℝ A ∧ Qneg'.card + Qpos'.card ≤ m j' := by
  classical
  have hmain : ∀ n : ℕ, ∀ (Rneg Rpos : Finset (EuclideanSpace ℝ (Fin d))),
      (Rneg : Set (EuclideanSpace ℝ (Fin d))) ⊆ A →
      (Rpos : Set (EuclideanSpace ℝ (Fin d))) ⊆ A →
      Module.finrank ℝ (vectorSpan ℝ ((Rneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Rpos)) = n →
      ¬ F (Rneg : Set (EuclideanSpace ℝ (Fin d))) (Rpos : Set (EuclideanSpace ℝ (Fin d))) →
      ∃ (Qneg' Qpos' : Finset (EuclideanSpace ℝ (Fin d))),
        Qneg' ⊆ Rneg ∧ Qpos' ⊆ Rpos ∧
        ¬ F (Qneg' : Set (EuclideanSpace ℝ (Fin d))) (Qpos' : Set (EuclideanSpace ℝ (Fin d))) ∧
        let j' := Module.finrank ℝ
          (vectorSpan ℝ ((Qneg' : Set (EuclideanSpace ℝ (Fin d))) ∪ Qpos'))
        j' ≤ Module.finrank ℝ A ∧ Qneg'.card + Qpos'.card ≤ m j' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Rneg Rpos hRneg hRpos hdim hRnot
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        vectorSpan ℝ ((Rneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Rpos)
      have hVA : V ≤ A := by
        dsimp only [V]
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have hxA : x ∈ A := hx.elim (fun h ↦ hRneg h) (fun h ↦ hRpos h)
        have hyA : y ∈ A := hy.elim (fun h ↦ hRneg h) (fun h ↦ hRpos h)
        exact Submodule.sub_mem _ hxA hyA
      have hn_le : n ≤ Module.finrank ℝ A := hdim ▸ Submodule.finrank_mono hVA
      by_cases hempty : (Rneg ∪ Rpos).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hempty
        have hx₀_mem : x₀ ∈ (Rneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Rpos := by
          simpa using hx₀
        let eIso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V :=
          ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr.symm
        let φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (V.subtype.comp eIso.toLinearEquiv.toLinearMap).toAffineMap +
            AffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) x₀
        have hφ_inj : Function.Injective φ := by
          intro a b hab
          have h1 : (eIso a : EuclideanSpace ℝ (Fin d)) + x₀ =
              (eIso b : EuclideanSpace ℝ (Fin d)) + x₀ := hab
          exact eIso.injective (Subtype.ext (add_right_cancel h1))
        have hmem_range : ∀ x ∈ (Rneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Rpos,
            ∃ z : EuclideanSpace ℝ (Fin n), φ z = x := by
          intro x hx
          have hsub : x - x₀ ∈ V := vsub_mem_vectorSpan ℝ hx hx₀_mem
          refine ⟨eIso.symm ⟨x - x₀, hsub⟩, ?_⟩
          change (eIso (eIso.symm ⟨x - x₀, hsub⟩) : EuclideanSpace ℝ (Fin d)) + x₀ = x
          rw [LinearIsometryEquiv.apply_symm_apply]
          exact sub_add_cancel x x₀
        let lift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) := fun x ↦
          if h : x ∈ (Rneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Rpos then
            (hmem_range x h).choose
          else 0
        have hφ_lift : ∀ x ∈ (Rneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Rpos, φ (lift x) = x := by
          intro x hx
          simp only [lift, hx, ↓reduceDIte]
          exact (hmem_range x hx).choose_spec
        let Sneg : Finset (EuclideanSpace ℝ (Fin n)) := Rneg.image lift
        let Spos : Finset (EuclideanSpace ℝ (Fin n)) := Rpos.image lift
        have hImgNeg : φ '' (Sneg : Set (EuclideanSpace ℝ (Fin n))) =
            (Rneg : Set (EuclideanSpace ℝ (Fin d))) := by
          ext x
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Sneg]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            rwa [hφ_lift y (Or.inl hy)]
          · intro hx
            exact ⟨lift x, ⟨x, hx, rfl⟩, hφ_lift x (Or.inl hx)⟩
        have hImgPos : φ '' (Spos : Set (EuclideanSpace ℝ (Fin n))) =
            (Rpos : Set (EuclideanSpace ℝ (Fin d))) := by
          ext x
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Spos]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            rwa [hφ_lift y (Or.inr hy)]
          · intro hx
            exact ⟨lift x, ⟨x, hx, rfl⟩, hφ_lift x (Or.inr hx)⟩
        have hSnot : ¬ F (Sneg : Set (EuclideanSpace ℝ (Fin n)))
            (Spos : Set (EuclideanSpace ℝ (Fin n))) := by
          intro hS
          apply hRnot
          rw [← hImgNeg, ← hImgPos]
          exact (hF.affine_invariant φ hφ_inj _ _).mp hS
        obtain ⟨Sneg', Spos', hSneg', hSpos', hSnot', hcard'⟩ :=
          (hasHellyBound_iff.mp (hm n hn_le)) Sneg Spos hSnot
        let Tneg : Finset (EuclideanSpace ℝ (Fin d)) := Sneg'.image φ
        let Tpos : Finset (EuclideanSpace ℝ (Fin d)) := Spos'.image φ
        have hTneg_sub : Tneg ⊆ Rneg := by
          intro x hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          have hzS : z ∈ Sneg := hSneg' hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzS
          rwa [hφ_lift y (Or.inl hy)]
        have hTpos_sub : Tpos ⊆ Rpos := by
          intro x hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
          have hzS : z ∈ Spos := hSpos' hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzS
          rwa [hφ_lift y (Or.inr hy)]
        have hTnot : ¬ F (Tneg : Set (EuclideanSpace ℝ (Fin d)))
            (Tpos : Set (EuclideanSpace ℝ (Fin d))) := by
          intro hT
          apply hSnot'
          have hT' : F (φ '' (Sneg' : Set _)) (φ '' (Spos' : Set _)) := by
            simpa [Tneg, Tpos, Finset.coe_image] using hT
          exact (hF.affine_invariant φ hφ_inj _ _).mpr hT'
        let n' := Module.finrank ℝ
          (vectorSpan ℝ ((Tneg : Set (EuclideanSpace ℝ (Fin d))) ∪ Tpos))
        have hn'_le : n' ≤ n := by
          rw [← hdim]
          refine Submodule.finrank_mono (vectorSpan_mono ℝ ?_)
          exact Set.union_subset_union (Finset.coe_subset.mpr hTneg_sub)
            (Finset.coe_subset.mpr hTpos_sub)
        by_cases hlt : n' < n
        · obtain ⟨Qneg', Qpos', hQ1, hQ2, hQnot, hj', hQcard⟩ :=
            ih n' hlt Tneg Tpos ((Finset.coe_subset.mpr hTneg_sub).trans hRneg)
              ((Finset.coe_subset.mpr hTpos_sub).trans hRpos) rfl hTnot
          exact ⟨Qneg', Qpos', hQ1.trans hTneg_sub, hQ2.trans hTpos_sub, hQnot, hj', hQcard⟩
        · have hEq : n' = n := le_antisymm hn'_le (not_lt.mp hlt)
          have hn'_eq : Module.finrank ℝ
              (vectorSpan ℝ ((Tneg : Set (EuclideanSpace ℝ (Fin d))) ∪
                (Tpos : Set (EuclideanSpace ℝ (Fin d))))) = n := hEq
          refine ⟨Tneg, Tpos, hTneg_sub, hTpos_sub, hTnot, hn'_eq.le.trans hn_le, ?_⟩
          rw [hn'_eq]
          exact (add_le_add Finset.card_image_le Finset.card_image_le).trans hcard'
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hempty
        rcases hempty with ⟨rfl, rfl⟩
        refine ⟨∅, ∅, Finset.Subset.refl _, Finset.Subset.refl _, hRnot, ?_, ?_⟩
        · rw [Finset.coe_empty, Set.union_self, vectorSpan_empty, finrank_bot]
          exact Nat.zero_le _
        · exact Nat.zero_le _
  exact hmain _ Qneg Qpos hQneg hQpos rfl hnot

/-- Upper bound on `finrank (vectorSpan S)` for a nonempty finite set `S`: `≤ |S| - 1`. -/
private lemma finrank_vectorSpan_le_card_sub_one {d : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) ≤ S.card - 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  have hle : vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ≤
      Submodule.span ℝ ((fun x ↦ x - x₀) '' ((S.erase x₀ : Finset _) : Set _)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hmem : ∀ z ∈ S, z - x₀ ∈
        Submodule.span ℝ ((fun t ↦ t - x₀) '' ((S.erase x₀ : Finset _) : Set _)) := by
      intro z hz
      by_cases hzx : z = x₀
      · subst hzx; simp
      · exact Submodule.subset_span ⟨z, by simp [hz, hzx], rfl⟩
    have heq : x -ᵥ y = (x - x₀) - (y - x₀) := by simp [vsub_eq_sub]
    change x -ᵥ y ∈ _
    rw [heq]
    exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
  let T : Finset (EuclideanSpace ℝ (Fin d)) := (S.erase x₀).image (fun x ↦ x - x₀)
  have hcoe : (fun x ↦ x - x₀) '' ((S.erase x₀ : Finset _) : Set _) = (T : Set _) := by
    simp [T]
  have hfin_T :
      Module.finrank ℝ (Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d)))) ≤ T.card := by
    have hrange : LinearMap.range (Fintype.linearCombination ℝ (fun x : T ↦ x.1)) =
        Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [Fintype.range_linearCombination]
      congr 1
      exact Subtype.range_coe
    rw [← hrange]
    calc Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ (fun x : T ↦ x.1)))
        ≤ Module.finrank ℝ (T → ℝ) := LinearMap.finrank_range_le _
      _ = T.card := by simp
  calc Module.finrank ℝ (vectorSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
      ≤ Module.finrank ℝ
          (Submodule.span ℝ ((fun x ↦ x - x₀) '' ((S.erase x₀ : Finset _) : Set _))) :=
        Submodule.finrank_mono hle
    _ ≤ T.card := by rw [hcoe]; exact hfin_T
    _ ≤ (S.erase x₀).card := Finset.card_image_le
    _ = S.card - 1 := Finset.card_erase_of_mem hx₀

/-- **Theorem 3 (sharp general form, `thm:Helly`)**: given a finite point set `P ⊆ ℝ^d` with
`k` properties (`1 ≤ k ≤ d`), hyperplanes `H` whose normals `(H i).normal` (`i ≠ 0`) are linearly
independent (spanning a `(k - 1)`-dimensional subspace `A`), and a well-behaved separation
predicate `F` with Helly bounds `m j` for `j ≤ k - 1`, either we can eliminate `F(P_-, P_+)` using
at most `min (sup_{j ≤ k - 1} (m j - j - 1)) (d - k + 1)` separation-preserving projections, or no
sequence of separation-preserving projections can eliminate `F(P_-, P_+)`. -/
theorem thm_helly_general {d k : ℕ} (hk : 1 ≤ k) (hdk : k ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool)
    (H : Fin k → Hyperplane d)
    (hli : LinearIndependent ℝ (fun i : {i : Fin k // i.1 ≠ 0} ↦ (H i.1).normal))
    {F : SepPred} (hF : IsWellBehaved F) {m : ℕ → ℕ}
    (hm : ∀ j ≤ k - 1, HasHellyBound F j (m j)) :
    let Pneg : Set (EuclideanSpace ℝ (Fin d)) := negSet (P : Set _) (a ⟨0, by omega⟩)
    let Ppos : Set (EuclideanSpace ℝ (Fin d)) := posSet (P : Set _) (a ⟨0, by omega⟩)
    let M : ℕ := Finset.sup' (Finset.Iic (k - 1)) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
      (fun j ↦ m j - j - 1)
    (∃ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
      r ≤ min M (d - k + 1) ∧
      IsMultiSeparationPreserving H w ∧
      ¬ F (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos)) ∨
    (∀ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
      IsMultiSeparationPreserving H w →
      F (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos)) := by
  classical
  intro Pneg Ppos M
  let A : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (range (fun i : {i : Fin k // i.1 ≠ 0} ↦ (H i.1).normal))
  have hdimA : Module.finrank ℝ A = k - 1 := by
    rw [finrank_span_eq_card hli]
    have hcard : Fintype.card {i : Fin k // i.1 ≠ 0} = k - 1 := by
      have h1 : Fintype.card {i : Fin k // i.1 ≠ 0} =
          (Finset.univ.filter fun i : Fin k ↦ i.1 ≠ 0).card := Fintype.card_subtype _
      rw [h1]
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ i.1 ≠ 0) =
          Finset.univ.erase (⟨0, by omega⟩ : Fin k) := by
        ext i; simp [Fin.ext_iff]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    exact hcard
  have hdimAorth : Module.finrank ℝ Aᗮ = d - k + 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal A
    rw [hdimA, finrank_euclideanSpace_fin] at hsum
    omega
  have hmemAorth_iff : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ Aᗮ ↔ ∀ i : Fin k, i.1 ≠ 0 → inner ℝ (H i).normal v = 0 := by
    intro v
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hv i hi
      exact hv (H i).normal (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · intro hv u hu
      rw [Submodule.mem_span_range_iff_exists_fun] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hv i.1 i.2, mul_zero]
  let Pneg_fin : Finset (EuclideanSpace ℝ (Fin d)) := P.filter (fun x ↦ a ⟨0, by omega⟩ x = false)
  let Ppos_fin : Finset (EuclideanSpace ℝ (Fin d)) := P.filter (fun x ↦ a ⟨0, by omega⟩ x = true)
  have hPneg_coe : (Pneg_fin : Set (EuclideanSpace ℝ (Fin d))) = Pneg := by
    ext x; simp [Pneg_fin, Pneg, mem_negSet]
  have hPpos_coe : (Ppos_fin : Set (EuclideanSpace ℝ (Fin d))) = Ppos := by
    ext x; simp [Ppos_fin, Ppos, mem_posSet]
  let Qneg : Finset (EuclideanSpace ℝ (Fin d)) := Pneg_fin.image (fun x ↦ A.starProjection x)
  let Qpos : Finset (EuclideanSpace ℝ (Fin d)) := Ppos_fin.image (fun x ↦ A.starProjection x)
  have hQneg_coe : (Qneg : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ A.starProjection x) '' Pneg := by
    rw [← hPneg_coe]; simp [Qneg]
  have hQpos_coe : (Qpos : Set (EuclideanSpace ℝ (Fin d))) =
      (fun x ↦ A.starProjection x) '' Ppos := by
    rw [← hPpos_coe]; simp [Qpos]
  by_cases hFQ : F (Qneg : Set (EuclideanSpace ℝ (Fin d)))
      (Qpos : Set (EuclideanSpace ℝ (Fin d)))
  · right
    intro r w hw
    rw [isMultiSeparationPreserving_iff] at hw
    obtain ⟨hw_on, hw_orth⟩ := hw
    have hwA : ∀ j : Fin r, w j ∈ Aᗮ := fun j ↦ (hmemAorth_iff (w j)).mpr (hw_orth j)
    obtain ⟨s, u, hu_on, hu_eq⟩ := exists_complementary_orthonormal A hw_on hwA
    by_contra hnot
    have hcomp := hF.projAlongFamily_preserved hu_on hnot
    have hEq1 : projAlongFamily u '' (projAlongFamily w '' Pneg) = (Qneg : Set _) := by
      rw [← Set.image_comp, hQneg_coe]
      congr 1; funext x; exact hu_eq x
    have hEq2 : projAlongFamily u '' (projAlongFamily w '' Ppos) = (Qpos : Set _) := by
      rw [← Set.image_comp, hQpos_coe]
      congr 1; funext x; exact hu_eq x
    rw [hEq1, hEq2] at hcomp
    exact hcomp hFQ
  · left
    have hfull : ∃ w : Fin (d - k + 1) → EuclideanSpace ℝ (Fin d),
        IsMultiSeparationPreserving H w ∧
        ¬ F (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos) := by
      let bA := (stdOrthonormalBasis ℝ Aᗮ).reindex (finCongr hdimAorth)
      let wAll : Fin (d - k + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ (bA j : _)
      have hwAll_on : Orthonormal ℝ wAll := ⟨fun j ↦ bA.orthonormal.1 j,
        fun _ _ hij ↦ bA.orthonormal.2 hij⟩
      have hwAll_sp : IsMultiSeparationPreserving H wAll := by
        rw [isMultiSeparationPreserving_iff]
        exact ⟨hwAll_on, fun j ↦ (hmemAorth_iff (wAll j)).mp (bA j).2⟩
      have hspan_wAll : Submodule.span ℝ (range wAll) = Aᗮ := by
        refine Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (bA j).2)) ?_
        rw [finrank_span_eq_card hwAll_on.linearIndependent, Fintype.card_fin, hdimAorth]
      have hproj_eq : ∀ x : EuclideanSpace ℝ (Fin d),
          projAlongFamily wAll x = A.starProjection x := by
        intro x
        have hmem : projAlongFamily wAll x ∈ A := by
          rw [← Submodule.orthogonal_orthogonal A, ← hspan_wAll,
            projAlongFamily_eq_starProjection hwAll_on]
          exact Submodule.starProjection_apply_mem _ x
        have hdiff : x - projAlongFamily wAll x ∈ Aᗮ := by
          rw [projAlongFamily_eq, sub_sub_cancel]
          exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bA j).2
        have hsub0 : A.starProjection (x - projAlongFamily wAll x) = 0 :=
          (Submodule.starProjection_apply_eq_zero_iff A).mpr hdiff
        rw [map_sub] at hsub0
        calc projAlongFamily wAll x
            = A.starProjection (projAlongFamily wAll x) :=
              (Submodule.starProjection_eq_self_iff.mpr hmem).symm
          _ = A.starProjection x := (sub_eq_zero.mp hsub0).symm
      refine ⟨wAll, hwAll_sp, ?_⟩
      have h1 : projAlongFamily wAll '' Pneg = (Qneg : Set _) := by
        rw [hQneg_coe]; congr 1; funext x; exact hproj_eq x
      have h2 : projAlongFamily wAll '' Ppos = (Qpos : Set _) := by
        rw [hQpos_coe]; congr 1; funext x; exact hproj_eq x
      rwa [h1, h2]
    have hhelly : ∃ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
        r ≤ M ∧ IsMultiSeparationPreserving H w ∧
        ¬ F (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos) := by
      have hQnegA : (Qneg : Set (EuclideanSpace ℝ (Fin d))) ⊆ (A : Set _) := by
        rw [hQneg_coe]; rintro _ ⟨p, _, rfl⟩; exact Submodule.starProjection_apply_mem A p
      have hQposA : (Qpos : Set (EuclideanSpace ℝ (Fin d))) ⊆ (A : Set _) := by
        rw [hQpos_coe]; rintro _ ⟨p, _, rfl⟩; exact Submodule.starProjection_apply_mem A p
      obtain ⟨Qneg', Qpos', hQneg'_sub, hQpos'_sub, hQnot', hj'_le, hQcard'⟩ :=
        helly_dim_minimal hF A (fun j hj ↦ hm j (hdimA ▸ hj)) Qneg Qpos hQnegA hQposA hFQ
      let j' : ℕ := Module.finrank ℝ
        (vectorSpan ℝ ((Qneg' : Set (EuclideanSpace ℝ (Fin d))) ∪ Qpos'))
      by_cases hQempty : (Qneg' ∪ Qpos').Nonempty
      · have hlift_neg : ∀ q ∈ Qneg', ∃ p ∈ Pneg_fin, A.starProjection p = q := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hQneg'_sub hq)
          exact ⟨p, hp, rfl⟩
        have hlift_pos : ∀ q ∈ Qpos', ∃ p ∈ Ppos_fin, A.starProjection p = q := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hQpos'_sub hq)
          exact ⟨p, hp, rfl⟩
        let liftNeg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun q ↦
          if h : q ∈ Qneg' then (hlift_neg q h).choose else 0
        let liftPos : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun q ↦
          if h : q ∈ Qpos' then (hlift_pos q h).choose else 0
        let PnegS : Finset (EuclideanSpace ℝ (Fin d)) := Qneg'.image liftNeg
        let PposS : Finset (EuclideanSpace ℝ (Fin d)) := Qpos'.image liftPos
        have hPnegS_sub : (PnegS : Set _) ⊆ Pneg := by
          rw [← hPneg_coe, Finset.coe_subset]
          intro p hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          simp only [liftNeg, hq, ↓reduceDIte]
          exact (hlift_neg q hq).choose_spec.1
        have hPposS_sub : (PposS : Set _) ⊆ Ppos := by
          rw [← hPpos_coe, Finset.coe_subset]
          intro p hp
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          simp only [liftPos, hq, ↓reduceDIte]
          exact (hlift_pos q hq).choose_spec.1
        have hImgNegS : (fun x ↦ A.starProjection x) '' (PnegS : Set _) = (Qneg' : Set _) := by
          ext q
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, PnegS]
          constructor
          · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
            simp only [liftNeg, hq', ↓reduceDIte]
            rwa [(hlift_neg q' hq').choose_spec.2]
          · intro hq
            refine ⟨liftNeg q, ⟨q, hq, rfl⟩, ?_⟩
            simp only [liftNeg, hq, ↓reduceDIte]
            exact (hlift_neg q hq).choose_spec.2
        have hImgPosS : (fun x ↦ A.starProjection x) '' (PposS : Set _) = (Qpos' : Set _) := by
          ext q
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, PposS]
          constructor
          · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
            simp only [liftPos, hq', ↓reduceDIte]
            rwa [(hlift_pos q' hq').choose_spec.2]
          · intro hq
            refine ⟨liftPos q, ⟨q, hq, rfl⟩, ?_⟩
            simp only [liftPos, hq, ↓reduceDIte]
            exact (hlift_pos q hq).choose_spec.2
        let Pstar : Finset (EuclideanSpace ℝ (Fin d)) := PnegS ∪ PposS
        have hPstar_ne : Pstar.Nonempty := by
          obtain ⟨q, hq⟩ := hQempty
          rcases Finset.mem_union.mp hq with hq | hq
          · exact ⟨liftNeg q, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)⟩
          · exact ⟨liftPos q, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)⟩
        have hPstar_card : Pstar.card ≤ m j' :=
          (Finset.card_union_le PnegS PposS).trans
            ((add_le_add Finset.card_image_le Finset.card_image_le).trans hQcard')
        let B : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
          vectorSpan ℝ (Pstar : Set (EuclideanSpace ℝ (Fin d)))
        have hdimB : Module.finrank ℝ B ≤ m j' - 1 :=
          (finrank_vectorSpan_le_card_sub_one Pstar hPstar_ne).trans
            (Nat.sub_le_sub_right hPstar_card 1)
        let fA : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          A.starProjection.toLinearMap
        let L : B →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := fA.domRestrict B
        have hrangeL : L.range =
            vectorSpan ℝ ((Qneg' : Set (EuclideanSpace ℝ (Fin d))) ∪ Qpos') := by
          have hPstar_img : fA '' (Pstar : Set (EuclideanSpace ℝ (Fin d))) =
              (Qneg' : Set _) ∪ Qpos' := by
            rw [show (Pstar : Set (EuclideanSpace ℝ (Fin d))) = (PnegS : Set _) ∪ PposS by
              simp [Pstar], Set.image_union]
            exact congrArg₂ (· ∪ ·) hImgNegS hImgPosS
          rw [← hPstar_img]
          have h1 : vectorSpan ℝ (fA '' (Pstar : Set (EuclideanSpace ℝ (Fin d)))) =
              Submodule.map fA (vectorSpan ℝ (Pstar : Set (EuclideanSpace ℝ (Fin d)))) := by
            rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
            congr 1
            ext v
            constructor
            · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
              exact ⟨p -ᵥ q, ⟨p, hp, q, hq, rfl⟩, by simp [vsub_eq_sub]⟩
            · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
              exact ⟨fA p, ⟨p, hp, rfl⟩, fA q, ⟨q, hq, rfl⟩, by simp [vsub_eq_sub]⟩
          rw [h1]
          ext y
          simp only [L, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
            Submodule.mem_map]
          exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩
        have hkerL : Module.finrank ℝ (LinearMap.ker L) =
            Module.finrank ℝ (B ⊓ Aᗮ : Submodule ℝ _) := by
          let eKer : LinearMap.ker L ≃ₗ[ℝ] (B ⊓ Aᗮ : Submodule ℝ _) :=
            { toFun := fun x ↦ ⟨x.1.1, x.1.2,
                (Submodule.starProjection_apply_eq_zero_iff A).mp x.2⟩
              invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩,
                (Submodule.starProjection_apply_eq_zero_iff A).mpr y.2.2⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          exact eKer.finrank_eq
        let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := B ⊓ Aᗮ
        let r : ℕ := Module.finrank ℝ W
        have hr_le : r ≤ m j' - j' - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L
          rw [hrangeL, hkerL] at hrn
          have h1 : j' + r = Module.finrank ℝ B := hrn
          omega
        have hj'_mem : j' ∈ Finset.Iic (k - 1) := Finset.mem_Iic.mpr (hdimA ▸ hj'_le)
        have hr_le_M : r ≤ M := hr_le.trans (Finset.le_sup' (fun j ↦ m j - j - 1) hj'_mem)
        let bW := stdOrthonormalBasis ℝ W
        let w : Fin r → EuclideanSpace ℝ (Fin d) := fun l ↦ (bW l : _)
        have hw_on : Orthonormal ℝ w := ⟨fun l ↦ bW.orthonormal.1 l,
          fun _ _ hne ↦ bW.orthonormal.2 hne⟩
        have hw_sp : IsMultiSeparationPreserving H w := by
          rw [isMultiSeparationPreserving_iff]
          exact ⟨hw_on, fun l ↦ (hmemAorth_iff (w l)).mp (bW l).2.2⟩
        have hspan_w : Submodule.span ℝ (range w) = W := by
          refine Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact (bW l).2)) ?_
          rw [finrank_span_eq_card hw_on.linearIndependent, Fintype.card_fin]
        let πw : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := projAlongFamilyLM w
        have hker_eq : ∀ b : B, fA b.1 = 0 ↔ πw b.1 = 0 := by
          intro b
          have h1 : fA b.1 = 0 ↔ b.1 ∈ Aᗮ := Submodule.starProjection_apply_eq_zero_iff A
          have h2 : πw b.1 = 0 ↔ b.1 ∈ W := by
            have hstar : πw b.1 = Wᗮ.starProjection b.1 := by
              rw [projAlongFamilyLM_apply, projAlongFamily_eq_starProjection hw_on, hspan_w]
            rw [hstar, Submodule.starProjection_apply_eq_zero_iff Wᗮ,
              Submodule.orthogonal_orthogonal]
          rw [h1, h2]
          exact ⟨fun hA ↦ ⟨b.2, hA⟩, fun hW ↦ hW.2⟩
        let QMap : (B ⧸ LinearMap.ker L) ≃ₗ[ℝ] L.range := L.quotKerEquivRange
        let M_lift : (B ⧸ LinearMap.ker L) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          Submodule.liftQ (LinearMap.ker L) (πw.domRestrict B) (by
            intro b hb
            rw [LinearMap.mem_ker] at hb ⊢
            exact (hker_eq b).mp hb)
        let ψ : L.range →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := M_lift.comp QMap.symm.toLinearMap
        have hψ_apply : ∀ b : B, ψ ⟨fA b.1, ⟨b, rfl⟩⟩ = πw b.1 := by
          intro b
          have hq : QMap (Submodule.Quotient.mk b) = ⟨fA b.1, ⟨b, rfl⟩⟩ := rfl
          rw [← hq]
          simp [ψ, M_lift]
        have hψ_inj : Function.Injective ψ := by
          rw [injective_iff_map_eq_zero]
          rintro ⟨y, ⟨b, rfl⟩⟩ hy
          have hb : (⟨L b, ⟨b, rfl⟩⟩ : L.range) = ⟨fA b.1, ⟨b, rfl⟩⟩ := rfl
          rw [hb, hψ_apply b] at hy
          exact Subtype.ext ((hker_eq b).mpr hy)
        obtain ⟨p₀, hp₀⟩ := hPstar_ne
        let eL : EuclideanSpace ℝ (Fin j') ≃ₗᵢ[ℝ] L.range :=
          ((stdOrthonormalBasis ℝ L.range).reindex (finCongr (by rw [hrangeL]))).repr.symm
        let φ : EuclideanSpace ℝ (Fin j') →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (L.range.subtype.comp eL.toLinearEquiv.toLinearMap).toAffineMap +
            AffineMap.const ℝ (EuclideanSpace ℝ (Fin j')) (fA p₀)
        let Φ : EuclideanSpace ℝ (Fin j') →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
          (ψ.comp eL.toLinearEquiv.toLinearMap).toAffineMap +
            AffineMap.const ℝ (EuclideanSpace ℝ (Fin j')) (πw p₀)
        have hφ_inj : Function.Injective φ := by
          intro x y hxy
          have h1 : (eL x : EuclideanSpace ℝ (Fin d)) = eL y := by simpa [φ] using hxy
          exact eL.injective (Subtype.ext h1)
        have hΦ_inj : Function.Injective Φ := by
          intro x y hxy
          have h1 : ψ (eL x) = ψ (eL y) := by simpa [Φ] using hxy
          exact eL.injective (hψ_inj h1)
        let coord : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin j') := fun p ↦
          if hp : p ∈ Pstar then
            eL.symm ⟨fA (p - p₀), ⟨⟨p - p₀, vsub_mem_vectorSpan ℝ hp hp₀⟩, rfl⟩⟩
          else 0
        have hφ_coord : ∀ p ∈ Pstar, φ (coord p) = fA p := by
          intro p hp
          have hmem : p - p₀ ∈ B := vsub_mem_vectorSpan ℝ hp hp₀
          have h1 : φ (coord p) =
              (eL (eL.symm ⟨fA (p - p₀), ⟨⟨p - p₀, hmem⟩, rfl⟩⟩) :
                EuclideanSpace ℝ (Fin d)) + fA p₀ := by
            simp only [coord, hp, ↓reduceDIte, φ]
            rfl
          rw [h1, eL.apply_symm_apply]
          change fA (p - p₀) + fA p₀ = fA p
          rw [map_sub, sub_add_cancel]
        have hΦ_coord : ∀ p ∈ Pstar, Φ (coord p) = πw p := by
          intro p hp
          have hmem : p - p₀ ∈ B := vsub_mem_vectorSpan ℝ hp hp₀
          have h1 : Φ (coord p) =
              ψ (eL (eL.symm ⟨fA (p - p₀), ⟨⟨p - p₀, hmem⟩, rfl⟩⟩)) + πw p₀ := by
            simp only [coord, hp, ↓reduceDIte, Φ]
            rfl
          rw [h1, eL.apply_symm_apply, hψ_apply ⟨p - p₀, hmem⟩, map_sub, sub_add_cancel]
        let Rneg : Set (EuclideanSpace ℝ (Fin j')) := coord '' (PnegS : Set _)
        let Rpos : Set (EuclideanSpace ℝ (Fin j')) := coord '' (PposS : Set _)
        have hφ_neg : φ '' Rneg = (Qneg' : Set _) := by
          rw [← hImgNegS, ← Set.image_comp]
          refine Set.image_congr fun p hp ↦ hφ_coord p (Finset.mem_union_left _ hp)
        have hφ_pos : φ '' Rpos = (Qpos' : Set _) := by
          rw [← hImgPosS, ← Set.image_comp]
          refine Set.image_congr fun p hp ↦ hφ_coord p (Finset.mem_union_right _ hp)
        have hΦ_neg : Φ '' Rneg = projAlongFamily w '' (PnegS : Set _) := by
          rw [← Set.image_comp]
          refine Set.image_congr fun p hp ↦ by
            simpa [πw, projAlongFamilyLM_apply] using hΦ_coord p (Finset.mem_union_left _ hp)
        have hΦ_pos : Φ '' Rpos = projAlongFamily w '' (PposS : Set _) := by
          rw [← Set.image_comp]
          refine Set.image_congr fun p hp ↦ by
            simpa [πw, projAlongFamilyLM_apply] using hΦ_coord p (Finset.mem_union_right _ hp)
        have hRnot : ¬ F Rneg Rpos := by
          intro hR
          exact hQnot' (hφ_neg ▸ hφ_pos ▸ (hF.affine_invariant φ hφ_inj Rneg Rpos).mp hR)
        have hPstar_not : ¬ F (projAlongFamily w '' (PnegS : Set _))
            (projAlongFamily w '' (PposS : Set _)) := by
          intro hP
          rw [← hΦ_neg, ← hΦ_pos] at hP
          exact hRnot ((hF.affine_invariant Φ hΦ_inj Rneg Rpos).mpr hP)
        refine ⟨r, w, hr_le_M, hw_sp, fun hFull ↦ hPstar_not ?_⟩
        exact hF.mono (Set.image_mono hPnegS_sub) (Set.image_mono hPposS_sub) hFull
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hQempty
        rcases hQempty with ⟨rfl, rfl⟩
        refine ⟨0, Fin.elim0, Nat.zero_le _, ?_, ?_⟩
        · rw [isMultiSeparationPreserving_iff]
          exact ⟨⟨fun j ↦ j.elim0, fun i ↦ i.elim0⟩, fun j ↦ j.elim0⟩
        · intro hFull
          apply hQnot'
          rw [Finset.coe_empty]
          exact hF.mono (Set.empty_subset _) (Set.empty_subset _) hFull
    obtain ⟨r, w, hr_le, hw_sp, hnot⟩ := hhelly
    by_cases hcmp : r ≤ d - k + 1
    · exact ⟨r, w, le_min hr_le hcmp, hw_sp, hnot⟩
    · obtain ⟨wAll, hwAll_sp, hnotAll⟩ := hfull
      have hdk_le : d - k + 1 ≤ M := le_trans (le_of_not_ge hcmp) hr_le
      exact ⟨d - k + 1, wAll, le_min hdk_le le_rfl, hwAll_sp, hnotAll⟩

/-- **Theorem 3** (`thm:Helly`, exact paper bound under the sharp monotonicity condition
`∀ j ≤ k - 1, m j - j - 1 ≤ m (k - 1) - k`). -/
theorem thm_helly {d k : ℕ} (hk : 1 ≤ k) (hdk : k ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (a : Fin k → EuclideanSpace ℝ (Fin d) → Bool)
    (H : Fin k → Hyperplane d)
    (hli : LinearIndependent ℝ (fun i : {i : Fin k // i.1 ≠ 0} ↦ (H i.1).normal))
    {F : SepPred} (hF : IsWellBehaved F) {m : ℕ → ℕ}
    (hm : ∀ j ≤ k - 1, HasHellyBound F j (m j))
    (hmono : ∀ j ≤ k - 1, m j - j - 1 ≤ m (k - 1) - k) :
    let Pneg : Set (EuclideanSpace ℝ (Fin d)) := negSet (P : Set _) (a ⟨0, by omega⟩)
    let Ppos : Set (EuclideanSpace ℝ (Fin d)) := posSet (P : Set _) (a ⟨0, by omega⟩)
    (∃ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
      r ≤ min (m (k - 1) - k) (d - k + 1) ∧
      IsMultiSeparationPreserving H w ∧
      ¬ F (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos)) ∨
    (∀ (r : ℕ) (w : Fin r → EuclideanSpace ℝ (Fin d)),
      IsMultiSeparationPreserving H w →
      F (projAlongFamily w '' Pneg) (projAlongFamily w '' Ppos)) := by
  intro Pneg Ppos
  have hgen := thm_helly_general hk hdk P a H hli hF hm
  refine hgen.imp (fun ⟨r, w, hr, hw, hnot⟩ ↦ ?_) id
  have hM_le : Finset.sup' (Finset.Iic (k - 1)) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
      (fun j ↦ m j - j - 1) ≤ m (k - 1) - k := by
    refine Finset.sup'_le _ _ fun j hj ↦ hmono j (Finset.mem_Iic.mp hj)
  exact ⟨r, w, hr.trans (min_le_min_right _ hM_le), hw, hnot⟩

end HellyTheorem

end Papers.arxiv_2105_09047

end
