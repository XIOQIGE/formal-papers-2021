module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Acute Tours in the Plane",
   arXiv:2112.00064, https://arxiv.org/abs/2112.00064. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00064.Quadruples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Lemma 2 and Origin Boundary Counterexample (`arXiv:2112.00064`)

This module records the formalization note for Lemma 2 (`main.tex:204-212`) of Ahmad Biniaz,
*Acute Tours in the Plane* (`arXiv:2112.00064`):

* Under Lemma 1's closed-quadrant partition (`main.tex:148`) and the non-strict concave-acute
  definition (`≤ π / 2`, `main.tex:135`), the quadruple
  `p₁ = (0, 1) ∈ Q₁`, `p₂ = (0, 0) ∈ Q₂`, `p₃ = (-1, 0) ∈ Q₃`, `p₄ = (1, -1) ∈ Q₄`
  has center `p₂ = (0, 0)` strictly inside `△ p₁ p₃ p₄` with `∠ p₁ p₂ p₃ = π / 2 ≤ π / 2`,
  yet `∠ p₁ p₂ p₄ = ∠ p₃ p₂ p₄ = 3π / 4 > π / 2`, refuting the literal statement of Lemma 2
  (`not_convex_acute_quadruple_lemma_literal`).
* Two sharp repaired versions hold unconditionally:
  - `convex_acute_quadruple_lemma_of_center_ne_zero`: excluding the origin `(0, 0) = ℓ₁ ∩ ℓ₂`,
  - `convex_acute_quadruple_lemma_strict`: requiring a strictly acute angle `< π / 2` at the
    center (even when `(0, 0) ∈ P`).
* Neither boundary subtlety affects Theorem 1, which holds unconditionally via
  `quadruple_dichotomy`.

## Main results

* `Papers.arxiv_2112_00064.convex_acute_quadruple_lemma_strict`
* `Papers.arxiv_2112_00064.convex_acute_quadruple_lemma_of_center_ne_zero`
* `Papers.arxiv_2112_00064.not_convex_acute_quadruple_lemma_literal`

## References

* Ahmad Biniaz, *Acute Tours in the Plane*, `arXiv:2112.00064` (2021), Lemma 2.
-/

public section

namespace Papers.arxiv_2112_00064

open scoped EuclideanGeometry RealInnerProductSpace

private lemma finset4_p1 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({b, c, d, a} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_p2 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, c, d, b} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_p3 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, d, c} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_pull3 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({c, a, b, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_rotl3 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({b, c, a, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset4_rev3 {α : Type*} [DecidableEq α] (a b c d : α) :
    ({c, b, a, d} : Finset α) = {a, b, c, d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma set3_pull3 {α : Type*} (a b c : α) :
    ({c, a, b} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set3_rotl {α : Type*} (a b c : α) :
    ({b, c, a} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set3_rev3 {α : Type*} (a b c : α) :
    ({c, b, a} : Set α) = {a, b, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma weakly_obtuse_center_unique {s₁ s₂ a₁ b₁ c₁ a₂ b₂ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hSet : ({a₁, b₁, c₁, s₁} : Finset _) = {a₂, b₂, c₂, s₂})
    (hw : IsWeaklyConcaveObtuseWithCenter s₁ a₁ b₁ c₁)
    (hc2 : IsCenterOfQuadruple s₂ a₂ b₂ c₂) : s₁ = s₂ := by
  by_contra hseq
  have hw' := (isWeaklyConcaveObtuseWithCenter_iff).mp hw
  have hne1 := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hw'.1).1
  have hs2_in : s₂ ∈ ({a₁, b₁, c₁} : Finset _) := by
    have hmem : s₂ ∈ ({a₁, b₁, c₁, s₁} : Finset _) := by rw [hSet]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact absurd rfl hseq
  have hcoll_false : ∀ {x y z : EuclideanSpace ℝ (Fin 2)},
      IsWeaklyConcaveObtuseWithCenter s₁ x y z →
      x ∈ convexHull ℝ ({s₁, y, z} : Set _) → False := by
    intro x y z hwx hxin
    have hwx' := (isWeaklyConcaveObtuseWithCenter_iff).mp hwx
    have hnex := card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hwx'.1).1
    obtain ⟨α, β, γ, hα, hβ, hγ, hs1, hEQ1⟩ :=
      mem_convexHull_triple_iff.mp ((isCenterOfQuadruple_iff).mp hwx'.1).2
    obtain ⟨u, v, w, hu, hv, hw0, hs2, hEQ2⟩ := mem_convexHull_triple_iff.mp hxin
    have hα_lt1 : α < 1 := by
      by_contra hge; push Not at hge
      have hα1 : α = 1 := le_antisymm (by linarith) hge
      exact hnex.2.2.1 (by rw [hEQ1, hα1, show β = 0 by linarith,
        show γ = 0 by linarith]; simp)
    have hden : 0 < 1 - u * α := by nlinarith
    let t₁ := (u * β + v) / (1 - u * α)
    let t₂ := (u * γ + w) / (1 - u * α)
    have ht_sum : t₁ + t₂ = 1 := by
      dsimp [t₁, t₂]; field_simp [hden.ne']
      calc u * β + v + (u * γ + w) = u * (β + γ) + (v + w) := by ring
        _ = u * (1 - α) + (1 - u) := by rw [show β + γ = 1 - α by linarith,
            show v + w = 1 - u by linarith]
        _ = 1 - u * α := by ring
    have hx_seg : x = t₁ • y + t₂ • z := by
      ext i
      have h1i : s₁ i = α * x i + β * y i + γ * z i := by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hEQ1; simpa using this
      have h2i : x i = u * s₁ i + v * y i + w * z i := by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hEQ2; simpa using this
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂]
      field_simp [hden.ne']
      calc x i * (1 - u * α) = x i - u * (α * x i) := by ring
        _ = (u * (α * x i + β * y i + γ * z i) + v * y i + w * z i) - u * (α * x i) := by
            rw [← h1i, ← h2i]
        _ = (u * β + v) * y i + (u * γ + w) * z i := by ring
    have hxy_s : s₁ = (α * t₁ + β) • y + (α * t₂ + γ) • z := by
      rw [hEQ1, hx_seg]; ext i; simp; ring
    have hsum_s : (α * t₁ + β) + (α * t₂ + γ) = 1 := by
      calc (α * t₁ + β) + (α * t₂ + γ) = α * (t₁ + t₂) + (β + γ) := by ring
        _ = α * 1 + (1 - α) := by rw [ht_sum, show β + γ = 1 - α by linarith]
        _ = 1 := by ring
    let cy := α * t₁ + β
    let cz := α * t₂ + γ
    have hsum_cyz : cy + cz = 1 := hsum_s
    have hdx : x - s₁ = (t₁ - cy) • (y - z) := by
      rw [hx_seg, hxy_s]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cy]
      rw [show t₂ = 1 - t₁ by linarith, show α * (1 - t₁) + γ = 1 - (α * t₁ + β) by
        calc α * (1 - t₁) + γ = α * t₂ + γ := by rw [show 1 - t₁ = t₂ by linarith]
          _ = 1 - (α * t₁ + β) := by linarith]
      ring
    have hdy : y - s₁ = cz • (y - z) := by
      rw [hxy_s]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cz]
      rw [show α * t₁ + β = 1 - (α * t₂ + γ) by linarith]; ring
    have hdz : z - s₁ = (-cy) • (y - z) := by
      rw [hxy_s]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cy]
      rw [show α * t₂ + γ = 1 - (α * t₁ + β) by linarith]; ring
    have hnorm_yz : 0 < inner ℝ (y - z) (y - z) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hnex.2.2.2.1))
    have hixy : inner ℝ (x - s₁) (y - s₁) ≤ 0 :=
      pi_div_two_le_angle_iff_inner_nonpos.mp hwx'.2.1
    have hizx : inner ℝ (z - s₁) (x - s₁) ≤ 0 :=
      pi_div_two_le_angle_iff_inner_nonpos.mp hwx'.2.2.2
    rw [hdx, hdy, inner_smul_left, inner_smul_right] at hixy
    rw [hdz, hdx, inner_smul_left, inner_smul_right] at hizx
    simp only [conj_trivial] at hixy hizx
    have ht1_nn : 0 ≤ t₁ := div_nonneg (by nlinarith) hden.le
    have ht2_nn : 0 ≤ t₂ := div_nonneg (by nlinarith) hden.le
    have hcy_nn : 0 ≤ cy := by dsimp [cy]; nlinarith
    have hcz_nn : 0 ≤ cz := by dsimp [cz]; nlinarith
    have hcz_pos : 0 < cz := by
      by_contra hle; push Not at hle
      have hz0 : cz = 0 := le_antisymm hle hcz_nn
      have hy1 : cy = 1 := by linarith
      exact hnex.2.2.2.2.1 (by
        have h : s₁ = cy • y + cz • z := hxy_s
        rw [h, hy1, hz0]; simp)
    have hcy_pos : 0 < cy := by
      by_contra hle; push Not at hle
      have hy0 : cy = 0 := le_antisymm hle hcy_nn
      have hz1 : cz = 1 := by linarith
      exact hnex.2.2.2.2.2 (by
        have h : s₁ = cy • y + cz • z := hxy_s
        rw [h, hy0, hz1]; simp)
    have hprod1 : (t₁ - cy) * cz ≤ 0 := by
      have : ((t₁ - cy) * cz) * inner ℝ (y - z) (y - z) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_left this hnorm_yz
    have hprod2 : (-cy) * (t₁ - cy) ≤ 0 := by
      have : ((-cy) * (t₁ - cy)) * inner ℝ (y - z) (y - z) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_left this hnorm_yz
    have h1_le : t₁ - cy ≤ 0 := nonpos_of_mul_nonpos_left hprod1 hcz_pos
    have h2_ge : 0 ≤ t₁ - cy := by nlinarith
    have hdiff0 : t₁ - cy = 0 := le_antisymm h1_le h2_ge
    exact hnex.2.2.1 (sub_eq_zero.mp (by rw [hdx, hdiff0, zero_smul]))
  rcases card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc2).1 with
    ⟨_, _, ha2s2, _, hb2s2, hc2s2⟩
  have herase2 : ({a₂, b₂, c₂} : Set _) =
      ((({a₁, b₁, c₁, s₁} : Finset _).erase s₂ : Finset _) : Set _) := by
    have h1' : ({a₂, b₂, c₂, s₂} : Finset _).erase s₂ = {a₂, b₂, c₂} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hx
      · rintro (rfl | rfl | rfl)
        · exact ⟨ha2s2, Or.inl rfl⟩
        · exact ⟨hb2s2, Or.inr (Or.inl rfl)⟩
        · exact ⟨hc2s2, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [hSet, h1']
    ext x; simp
  have hs2_hull : s₂ ∈ convexHull ℝ (((({a₁, b₁, c₁, s₁} : Finset _).erase s₂ : Finset _) :
      Set _)) := by
    rw [← herase2]; exact ((isCenterOfQuadruple_iff).mp hc2).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs2_in
  rcases hs2_in with h | h | h
  · rw [h] at hs2_hull
    have hsetE : ((({a₁, b₁, c₁, s₁} : Finset _).erase a₁ : Finset _) : Set _) =
        {s₁, b₁, c₁} := by
      ext x; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact absurd rfl hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨hne1.2.2.1.symm, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hne1.1.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hne1.2.1.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    exact hcoll_false hw (hsetE ▸ hs2_hull)
  · rw [h] at hs2_hull
    have hsetE : ((({a₁, b₁, c₁, s₁} : Finset _).erase b₁ : Finset _) : Set _) =
        {s₁, c₁, a₁} := by
      ext x; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨hne1.2.2.2.2.1.symm, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hne1.2.2.2.1.symm, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hne1.1, Or.inl rfl⟩
    exact hcoll_false (isWeaklyConcaveObtuseWithCenter_perm hw
      (set3_rotl _ _ _) (finset4_rotl3 _ _ _ _)
      hw'.2.2.1 hw'.2.2.2 hw'.2.1) (hsetE ▸ hs2_hull)
  · rw [h] at hs2_hull
    have hsetE : ((({a₁, b₁, c₁, s₁} : Finset _).erase c₁ : Finset _) : Set _) =
        {s₁, a₁, b₁} := by
      ext x; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hx
        · exact Or.inl rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨hne1.2.2.2.2.2.symm, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hne1.2.1, Or.inl rfl⟩
        · exact ⟨hne1.2.2.2.1, Or.inr (Or.inl rfl)⟩
    exact hcoll_false (isWeaklyConcaveObtuseWithCenter_perm hw
      (set3_pull3 _ _ _) (finset4_pull3 _ _ _ _)
      hw'.2.2.2 hw'.2.1 hw'.2.2.1) (hsetE ▸ hs2_hull)

private lemma erase_fourth_eq_triple {a b c s : EuclideanSpace ℝ (Fin 2)}
    (hcard : ({a, b, c, s} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4) :
    ({a, b, c, s} : Finset (EuclideanSpace ℝ (Fin 2))).erase s = {a, b, c} := by
  have hne := card_four_pairwise_ne hcard
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, rfl | rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hx
  · rintro (rfl | rfl | rfl)
    · exact ⟨hne.2.2.1, Or.inl rfl⟩
    · exact ⟨hne.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
    · exact ⟨hne.2.2.2.2.2, Or.inr (Or.inr (Or.inl rfl))⟩

/-- **Repaired Lemma 2 (strictly concave-acute form)** (`main.tex:204-212`):
If `P = {p₁, p₂, p₃, p₄}` (`pᵢ ∈ stdQuadrant (i - 1)`) is convex or strictly concave-acute
(at least one center angle strictly `< π / 2`), then `P` is both upward and downward or both
leftward and rightward. -/
theorem convex_acute_quadruple_lemma_strict {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (hP : IsConvexQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) ∨
      IsStrictlyConcaveAcuteQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
      (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) := by
  rcases hP with hconv | hstrict
  · exact convex_quadruple_lemma h1 h2 h3 h4 hconv
  · rcases (isStrictlyConcaveAcuteQuadruple_iff).mp hstrict with ⟨s, p, q, r, hEq, hs⟩
    rcases (isStrictlyConcaveAcuteWithCenter_iff).mp hs with ⟨hc, hlt⟩
    have hcard : ({p₁, p₂, p₃, p₄} : Finset _).card = 4 := by
      rw [hEq]; exact ((isCenterOfQuadruple_iff).mp hc).1
    rcases quadruple_dichotomy h1 h2 h3 h4 hcard with h | h | htc
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hcontrad : ∀ {s₁ a₁ b₁ c₁ : EuclideanSpace ℝ (Fin 2)},
          ({a₁, b₁, c₁, s₁} : Finset _) = {p, q, r, s} →
          IsWeaklyConcaveObtuseWithCenter s₁ a₁ b₁ c₁ → False := by
        intro s₁ a₁ b₁ c₁ hSet hw
        have hseq : s₁ = s := weakly_obtuse_center_unique hSet hw hc
        subst hseq
        have hw' := (isWeaklyConcaveObtuseWithCenter_iff).mp hw
        have hsub : ({p, q, r} : Finset _) = {a₁, b₁, c₁} := by
          rw [← erase_fourth_eq_triple ((isCenterOfQuadruple_iff).mp hc).1, ← hSet,
            erase_fourth_eq_triple ((isCenterOfQuadruple_iff).mp hw'.1).1]
        have hall : ∀ u v, u ∈ ({a₁, b₁, c₁} : Finset _) → v ∈ ({a₁, b₁, c₁} : Finset _) →
            u ≠ v → Real.pi / 2 ≤ ∠ u s₁ v := by
          intro u v hu hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hw'.2.1
          · rw [EuclideanGeometry.angle_comm]; exact hw'.2.2.2
          · rw [EuclideanGeometry.angle_comm]; exact hw'.2.1
          · exact absurd rfl huv
          · exact hw'.2.2.1
          · exact hw'.2.2.2
          · rw [EuclideanGeometry.angle_comm]; exact hw'.2.2.1
          · exact absurd rfl huv
        have hp' : p ∈ ({a₁, b₁, c₁} : Finset _) := hsub ▸ by simp
        have hq' : q ∈ ({a₁, b₁, c₁} : Finset _) := hsub ▸ by simp
        have hr' : r ∈ ({a₁, b₁, c₁} : Finset _) := hsub ▸ by simp
        rcases card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc).1 with
          ⟨hpq, hpr, _, hqr, _, _⟩
        rcases hlt with h | h | h
        · linarith [hall p q hp' hq' hpq]
        · linarith [hall q r hq' hr' hqr]
        · linarith [hall r p hr' hp' hpr.symm]
      rcases (isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mp htc with
        ⟨hw, _, _⟩ | ⟨hw, _, _⟩ | ⟨hw, _, _⟩ | ⟨hw, _, _⟩
      · exact hcontrad (by rw [← hEq]; exact finset4_p1 _ _ _ _) hw
      · exact hcontrad (by rw [← hEq]; exact finset4_p2 _ _ _ _) hw
      · exact hcontrad (by rw [← hEq]; exact finset4_p3 _ _ _ _) hw
      · exact hcontrad hEq hw

/-- **Repaired Lemma 2 (non-origin form)** (`main.tex:204-212`):
If `P = {p₁, p₂, p₃, p₄}` (`pᵢ ∈ stdQuadrant (i - 1)`) contains no point at the origin
`ℓ₁ ∩ ℓ₂ = (0, 0)` and is convex or concave-acute, then `P` is either both upward and downward
or both leftward and rightward. -/
theorem convex_acute_quadruple_lemma_of_center_ne_zero {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2)}
    (h1 : p₁ ∈ stdQuadrant 0) (h2 : p₂ ∈ stdQuadrant 1)
    (h3 : p₃ ∈ stdQuadrant 2) (h4 : p₄ ∈ stdQuadrant 3)
    (h1_ne : p₁ ≠ 0) (h2_ne : p₂ ≠ 0) (h3_ne : p₃ ≠ 0) (h4_ne : p₄ ≠ 0)
    (hP : IsConvexQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) ∨
      IsConcaveAcuteQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2)))) :
    (IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
      (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄) := by
  rcases hP with hconv | hacute
  · exact convex_quadruple_lemma h1 h2 h3 h4 hconv
  · rcases (isConcaveAcuteQuadruple_iff).mp hacute with ⟨s, p, q, r, hEq, hs⟩
    rcases (isConcaveAcuteWithCenter_iff).mp hs with ⟨hc, hle⟩
    have hcard : ({p₁, p₂, p₃, p₄} : Finset _).card = 4 := by
      rw [hEq]; exact ((isCenterOfQuadruple_iff).mp hc).1
    rcases quadruple_dichotomy h1 h2 h3 h4 hcard with h | h | htc
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hcontrad : ∀ {s₁ a₁ b₁ c₁ : EuclideanSpace ℝ (Fin 2)},
          ({a₁, b₁, c₁, s₁} : Finset _) = {p, q, r, s} →
          IsConcaveObtuseWithCenter s₁ a₁ b₁ c₁ → False := by
        intro s₁ a₁ b₁ c₁ hSet hobt
        have hseq : s₁ = s := weakly_obtuse_center_unique hSet hobt.weakly hc
        subst hseq
        have hobt' := (isConcaveObtuseWithCenter_iff).mp hobt
        have hsub : ({p, q, r} : Finset _) = {a₁, b₁, c₁} := by
          rw [← erase_fourth_eq_triple ((isCenterOfQuadruple_iff).mp hc).1, ← hSet,
            erase_fourth_eq_triple ((isCenterOfQuadruple_iff).mp hobt'.1).1]
        have hall : ∀ u v, u ∈ ({a₁, b₁, c₁} : Finset _) → v ∈ ({a₁, b₁, c₁} : Finset _) →
            u ≠ v → Real.pi / 2 < ∠ u s₁ v := by
          intro u v hu hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hobt'.2.1
          · rw [EuclideanGeometry.angle_comm]; exact hobt'.2.2.2
          · rw [EuclideanGeometry.angle_comm]; exact hobt'.2.1
          · exact absurd rfl huv
          · exact hobt'.2.2.1
          · exact hobt'.2.2.2
          · rw [EuclideanGeometry.angle_comm]; exact hobt'.2.2.1
          · exact absurd rfl huv
        have hp' : p ∈ ({a₁, b₁, c₁} : Finset _) := hsub ▸ by simp
        have hq' : q ∈ ({a₁, b₁, c₁} : Finset _) := hsub ▸ by simp
        have hr' : r ∈ ({a₁, b₁, c₁} : Finset _) := hsub ▸ by simp
        rcases card_four_pairwise_ne ((isCenterOfQuadruple_iff).mp hc).1 with
          ⟨hpq, hpr, _, hqr, _, _⟩
        rcases hle with h | h | h
        · linarith [hall p q hp' hq' hpq]
        · linarith [hall q r hq' hr' hqr]
        · linarith [hall r p hr' hp' hpr.symm]
      rcases (isTypeCQuadrantQuadruple_iff p₁ p₂ p₃ p₄).mp htc with
        ⟨hw, ha23, ha43⟩ | ⟨hw, ha14, ha34⟩ | ⟨hw, ha21, ha41⟩ | ⟨hw, ha12, ha32⟩
      · have hmap := isWeaklyConcaveObtuseWithCenter_map rot90 hw
        have hw' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hmap).2
        have hperm := isWeaklyConcaveObtuseWithCenter_perm hmap
          (set3_pull3 _ _ _) (finset4_pull3 _ _ _ _) hw'.2.2 hw'.1 hw'.2.1
        have hne_r : rot90 p₁ ≠ 0 := by
          intro h; apply h1_ne; exact rot90.injective (by
            have h0 : rot90 (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
              ext i; fin_cases i <;> simp
            rwa [h0])
        have hgt := center_q2_angle_gt_of_ne_zero (rot90_mem_stdQuadrant_zero h4)
          (rot90_mem_stdQuadrant_one h1) (rot90_mem_stdQuadrant_two h2)
          (rot90_mem_stdQuadrant_three h3) ((isWeaklyConcaveObtuseWithCenter_iff).mp hperm).1 hne_r
        rw [angle_map_equiv] at hgt
        exact hcontrad (by rw [← hEq]; exact finset4_p1 _ _ _ _)
          ((isConcaveObtuseWithCenter_iff).mpr ⟨((isWeaklyConcaveObtuseWithCenter_iff).mp hw).1,
            ha23, by rw [EuclideanGeometry.angle_comm]; exact ha43, hgt⟩)
      · have hgt := center_q2_angle_gt_of_ne_zero h1 h2 h3 h4
          ((isWeaklyConcaveObtuseWithCenter_iff).mp hw).1 h2_ne
        exact hcontrad (by rw [← hEq]; exact finset4_p2 _ _ _ _)
          ((isConcaveObtuseWithCenter_iff).mpr ⟨((isWeaklyConcaveObtuseWithCenter_iff).mp hw).1,
            hgt, ha34, by rw [EuclideanGeometry.angle_comm]; exact ha14⟩)
      · have hmap := isWeaklyConcaveObtuseWithCenter_map reflectX hw
        have hw' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hmap).2
        have hperm := isWeaklyConcaveObtuseWithCenter_perm hmap
          (set3_rev3 _ _ _) (finset4_rev3 _ _ _ _)
          (by rw [EuclideanGeometry.angle_comm]; exact hw'.2.1)
          (by rw [EuclideanGeometry.angle_comm]; exact hw'.1)
          (by rw [EuclideanGeometry.angle_comm]; exact hw'.2.2)
        have hne_r : reflectX p₃ ≠ 0 := by
          intro h; apply h3_ne; exact reflectX.injective (by
            have h0 : reflectX (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
              ext i; fin_cases i <;> simp
            rwa [h0])
        have hq0 : reflectX p₄ ∈ stdQuadrant 0 := by
          rw [mem_stdQuadrant_three] at h4
          exact (mem_stdQuadrant_zero).mpr ⟨by simp [h4.1], by simp [h4.2]⟩
        have hq1 : reflectX p₃ ∈ stdQuadrant 1 := by
          rw [mem_stdQuadrant_two] at h3
          exact (mem_stdQuadrant_one).mpr ⟨by simp [h3.1], by simp [h3.2]⟩
        have hq2 : reflectX p₂ ∈ stdQuadrant 2 := by
          rw [mem_stdQuadrant_one] at h2
          exact (mem_stdQuadrant_two).mpr ⟨by simp [h2.1], by simp [h2.2]⟩
        have hq3 : reflectX p₁ ∈ stdQuadrant 3 := by
          rw [mem_stdQuadrant_zero] at h1
          exact (mem_stdQuadrant_three).mpr ⟨by simp [h1.1], by simp [h1.2]⟩
        have hgt := center_q2_angle_gt_of_ne_zero hq0 hq1 hq2 hq3
          ((isWeaklyConcaveObtuseWithCenter_iff).mp hperm).1 hne_r
        rw [angle_map_equiv, EuclideanGeometry.angle_comm] at hgt
        exact hcontrad (by rw [← hEq]; exact finset4_p3 _ _ _ _)
          ((isConcaveObtuseWithCenter_iff).mpr ⟨((isWeaklyConcaveObtuseWithCenter_iff).mp hw).1,
            by rw [EuclideanGeometry.angle_comm]; exact ha21, hgt, ha41⟩)
      · let g := reflectX.trans reflectY
        have hmap := isWeaklyConcaveObtuseWithCenter_map g hw
        have hw' := ((isWeaklyConcaveObtuseWithCenter_iff).mp hmap).2
        have hperm := isWeaklyConcaveObtuseWithCenter_perm hmap
          (set3_pull3 _ _ _) (finset4_pull3 _ _ _ _)
          hw'.2.2 hw'.1 hw'.2.1
        have hne_r : g p₄ ≠ 0 := by
          intro h; apply h4_ne; exact g.injective (by
            have h0 : g (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
              ext i; fin_cases i <;> simp [g]
            rwa [h0])
        have hq0 : g p₃ ∈ stdQuadrant 0 := by
          rw [mem_stdQuadrant_two] at h3
          exact (mem_stdQuadrant_zero).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
            Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonneg]; exact h3.1,
            by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
            reflectY_apply_one, reflectX_apply_one, neg_nonneg]; exact h3.2⟩
        have hq1 : g p₄ ∈ stdQuadrant 1 := by
          rw [mem_stdQuadrant_three] at h4
          exact (mem_stdQuadrant_one).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
            Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonpos]; exact h4.1,
            by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
            reflectY_apply_one, reflectX_apply_one, neg_nonneg]; exact h4.2⟩
        have hq2 : g p₁ ∈ stdQuadrant 2 := by
          rw [mem_stdQuadrant_zero] at h1
          exact (mem_stdQuadrant_two).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
            Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonpos]; exact h1.1,
            by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
            reflectY_apply_one, reflectX_apply_one, neg_nonpos]; exact h1.2⟩
        have hq3 : g p₂ ∈ stdQuadrant 3 := by
          rw [mem_stdQuadrant_one] at h2
          exact (mem_stdQuadrant_three).mpr ⟨by simp only [g, AffineIsometryEquiv.coe_trans,
            Function.comp_apply, reflectY_apply_zero, reflectX_apply_zero, neg_nonneg]; exact h2.1,
            by simp only [g, AffineIsometryEquiv.coe_trans, Function.comp_apply,
            reflectY_apply_one, reflectX_apply_one, neg_nonpos]; exact h2.2⟩
        have hgt := center_q2_angle_gt_of_ne_zero hq0 hq1 hq2 hq3
          ((isWeaklyConcaveObtuseWithCenter_iff).mp hperm).1 hne_r
        rw [angle_map_equiv] at hgt
        exact hcontrad hEq
          ((isConcaveObtuseWithCenter_iff).mpr ⟨((isWeaklyConcaveObtuseWithCenter_iff).mp hw).1,
            ha12, by rw [EuclideanGeometry.angle_comm]; exact ha32, hgt⟩)

/-- Counterexample quadruple `{p₁, p₂, p₃, p₄}` showing that literal Lemma 2
(`main.tex:204-212`) fails on closed quadrants when the
center lies at the origin `(0, 0)`:
`p₁ = (0, 1) ∈ Q₁`, `p₂ = (0, 0) ∈ Q₂`, `p₃ = (-1, 0) ∈ Q₃`, `p₄ = (1, -1) ∈ Q₄`.
Here `p₂ = (1/3)p₁ + (1/3)p₃ + (1/3)p₄` is strictly in the interior of `△ p₁ p₃ p₄`,
`∠ p₁ p₂ p₃ = π / 2 ≤ π / 2` (so the quadruple is concave-acute per `main.tex:135`), yet
`∠ p₁ p₂ p₄ = ∠ p₃ p₂ p₄ = 3π / 4 > π / 2`, so it is neither downward nor rightward. -/
theorem not_convex_acute_quadruple_lemma_literal :
    ∃ p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ stdQuadrant 0 ∧ p₂ ∈ stdQuadrant 1 ∧ p₃ ∈ stdQuadrant 2 ∧ p₄ ∈ stdQuadrant 3 ∧
      IsConcaveAcuteQuadruple ({p₁, p₂, p₃, p₄} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ((IsUpward p₁ p₂ p₃ p₄ ∧ IsDownward p₁ p₂ p₃ p₄) ∨
        (IsLeftward p₁ p₂ p₃ p₄ ∧ IsRightward p₁ p₂ p₃ p₄)) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p₄ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have h12 : p₁ ≠ p₂ := by intro h; have := congrArg (fun v ↦ v 1) h; norm_num [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := by intro h; have := congrArg (fun v ↦ v 1) h; norm_num [p₁, p₃] at this
  have h14 : p₁ ≠ p₄ := by intro h; have := congrArg (fun v ↦ v 1) h; norm_num [p₁, p₄] at this
  have h23 : p₂ ≠ p₃ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₂, p₃] at this
  have h24 : p₂ ≠ p₄ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₂, p₄] at this
  have h34 : p₃ ≠ p₄ := by intro h; have := congrArg (fun v ↦ v 0) h; norm_num [p₃, p₄] at this
  have hcard : ({p₁, p₃, p₄, p₂} : Finset (EuclideanSpace ℝ (Fin 2))).card = 4 :=
    pairwise_ne_card_four h13 h14 h12 h34 h23.symm h24.symm
  have hcenter : IsCenterOfQuadruple p₂ p₁ p₃ p₄ := by
    rw [isCenterOfQuadruple_iff]
    refine ⟨hcard, mem_convexHull_triple_iff.mpr ⟨1 / 3, 1 / 3, 1 / 3,
      by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    ext i; fin_cases i <;> simp [p₁, p₂, p₃, p₄]
  have h123 : ∠ p₁ p₂ p₃ ≤ Real.pi / 2 := by
    apply angle_le_pi_div_two_of_coords_nonneg
    norm_num [p₁, p₂, p₃]
  have h124 : Real.pi / 2 < ∠ p₁ p₂ p₄ := by
    rw [pi_div_two_lt_angle_iff_inner_neg, inner_plane_eq]
    norm_num [p₁, p₂, p₄]
  have h324 : Real.pi / 2 < ∠ p₃ p₂ p₄ := by
    rw [pi_div_two_lt_angle_iff_inner_neg, inner_plane_eq]
    norm_num [p₃, p₂, p₄]
  refine ⟨p₁, p₂, p₃, p₄,
    (mem_stdQuadrant_zero).mpr ⟨by norm_num [p₁], by norm_num [p₁]⟩,
    (mem_stdQuadrant_one).mpr ⟨by norm_num [p₂], by norm_num [p₂]⟩,
    (mem_stdQuadrant_two).mpr ⟨by norm_num [p₃], by norm_num [p₃]⟩,
    (mem_stdQuadrant_three).mpr ⟨by norm_num [p₄], by norm_num [p₄]⟩,
    (isConcaveAcuteQuadruple_iff).mpr ⟨p₂, p₁, p₃, p₄, by ext x; simp; tauto,
      (isConcaveAcuteWithCenter_iff).mpr ⟨hcenter, Or.inl h123⟩⟩, ?_⟩
  rintro (⟨_, hd⟩ | ⟨_, hr⟩)
  · linarith [((isDownward_iff p₁ p₂ p₃ p₄).mp hd).2]
  · linarith [((isRightward_iff p₁ p₂ p₃ p₄).mp hr).2]

end Papers.arxiv_2112_00064
