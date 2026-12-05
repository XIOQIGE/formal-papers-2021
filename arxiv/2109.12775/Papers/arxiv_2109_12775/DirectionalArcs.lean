module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Roy, Satya Bagchi, Debmalya Sain,
   "Birkhoff-James orthogonality in complex Banach spaces and Bhatia-\v{S}emrl Theorem
   revisited", arXiv:2109.12775, https://arxiv.org/abs/2109.12775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_12775.Basic

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Circles and Arc Structure of Directional Orthogonality

This module formalizes Lemma 2.5 and Theorem 2.6 of Roy, Bagchi, and Sain,
*Birkhoff-James orthogonality in complex Banach spaces and Bhatia-Šemrl Theorem revisited*
(`arXiv:2109.12775`), proving that when $x \not\perp_B y$ in a complex Banach space, the set of
orthogonality directions $\{\gamma \in S^1 : x \perp_\gamma y\}$ is the union of two disjoint
diametrically opposite closed arcs of $S^1$.

## Main declarations

* `Papers.arxiv_2109_12775.neg_halfCircle` and `mem_halfCircle_iff_exists_angle`: basic
  geometric properties of the closed half-circle $U_\beta$.
* `Papers.arxiv_2109_12775.mem_dirNegPart_of_halfCircle` and
  `mem_dirPosPart_of_halfCircle`: Lemma 2.5 (both the negative-part and parenthetical
  positive-part statements).
* `Papers.arxiv_2109_12775.dirOrthogonal_set_eq_union_opposite_arcs`: Theorem 2.6.

## Source correspondence

* Definition 2.4 (`main.tex`, lines 206–209): half-circle $U_\beta$.
* Lemma 2.5 (`\label{y belongs to negative of all direction}`, `main.tex`, lines 213–215).
* Theorem 2.6 (`\label{Directions of orthogonality}`, `main.tex`, lines 269–271).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_12775

open Complex Metric Set Topology

section HalfCircleGeometry

/-- `-U_β = U_{-β}` for every `β : Circle`. -/
theorem neg_halfCircle (β : Circle) : Neg.neg '' halfCircle β = halfCircle (-β) := by
  ext γ
  simp only [mem_image, mem_halfCircle_iff, Circle.coe_neg]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    simpa [Circle.coe_neg, star_neg, neg_mul, mul_neg] using hδ
  · intro hγ
    refine ⟨-γ, ?_, neg_neg γ⟩
    simpa [Circle.coe_neg, star_neg, neg_mul, mul_neg] using hγ

private lemma star_circle_mul_self (β : Circle) : star (β : ℂ) * (β : ℂ) = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]
  norm_num

private lemma circle_mul_star_self (β : Circle) : (β : ℂ) * star (β : ℂ) = 1 := by
  rw [mul_comm, star_circle_mul_self]

/-- `γ ∈ halfCircle β` iff `γ = β * Circle.exp θ` for some `θ ∈ [0, π]`. -/
theorem mem_halfCircle_iff_exists_angle (β γ : Circle) :
    γ ∈ halfCircle β ↔ ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, γ = β * Circle.exp θ := by
  rw [mem_halfCircle_iff]
  constructor
  · intro him
    set w : Circle := β⁻¹ * γ
    have hw_coe : (w : ℂ) = star (β : ℂ) * (γ : ℂ) := by
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
    set θ : ℝ := Complex.arg (w : ℂ)
    have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg (w : ℂ)
    have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi (w : ℂ)
    have hexp : Circle.exp θ = w := Circle.exp_arg w
    have hsin : Real.sin θ = (w : ℂ).im := by
      have h1 : (Circle.exp θ : ℂ) = (w : ℂ) := congrArg Subtype.val hexp
      rw [Circle.coe_exp, Complex.exp_mul_I] at h1
      have h2 := congrArg Complex.im h1
      simpa [Complex.sin_ofReal_re] using h2
    have hθ_nonneg : 0 ≤ θ := by
      by_contra hlt
      push Not at hlt
      have hsin_neg : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hlt hθ_gt
      linarith [hw_coe ▸ him]
    refine ⟨θ, ⟨hθ_nonneg, hθ_le⟩, ?_⟩
    rw [hexp]
    simp [w]
  · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
    have hcoe :
        star (β : ℂ) * ((β * Circle.exp θ : Circle) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Circle.coe_mul, ← mul_assoc, star_circle_mul_self, one_mul, Circle.coe_exp]
    rw [hcoe, Complex.exp_mul_I]
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
    simpa [Complex.sin_ofReal_re] using hsin

/-- Every element of `Circle` lies in `halfCircle β ∪ halfCircle (-β)`. -/
theorem mem_halfCircle_or_mem_halfCircle_neg (β γ : Circle) :
    γ ∈ halfCircle β ∨ γ ∈ halfCircle (-β) := by
  simp only [mem_halfCircle_iff, Circle.coe_neg, star_neg, neg_mul, Complex.neg_im,
    Left.nonneg_neg_iff]
  exact le_total 0 (star (β : ℂ) * (γ : ℂ)).im

/-- `β` and `-β` both belong to `halfCircle β`. -/
theorem self_mem_halfCircle (β : Circle) : β ∈ halfCircle β := by
  rw [mem_halfCircle_iff, star_circle_mul_self]
  simp

theorem neg_self_mem_halfCircle (β : Circle) : -β ∈ halfCircle β := by
  rw [mem_halfCircle_iff, Circle.coe_neg, mul_neg, star_circle_mul_self]
  simp

private lemma im_star_mul_ne_zero_of_ne {β γ : Circle} (h1 : γ ≠ β) (h2 : γ ≠ -β) :
    (star (β : ℂ) * (γ : ℂ)).im ≠ 0 := by
  intro him
  set z : ℂ := star (β : ℂ) * (γ : ℂ)
  have hnorm : ‖z‖ = 1 := by
    simp [z]
  have hsq : z.re ^ 2 = 1 := by
    have hnsq : Complex.normSq z = 1 := by
      rw [← Complex.sq_norm, hnorm]
      norm_num
    rw [Complex.normSq_apply, him] at hnsq
    linarith
  have hre : z.re = 1 ∨ z.re = -1 := sq_eq_one_iff.mp hsq
  have hz_eq : z = 1 ∨ z = -1 := by
    rcases hre with h | h
    · left
      exact Complex.ext h him
    · right
      exact Complex.ext h (by simpa using him)
  have hmul : (β : ℂ) * z = (γ : ℂ) := by
    rw [show (β : ℂ) * z = ((β : ℂ) * star (β : ℂ)) * (γ : ℂ) by dsimp [z]; ring,
      circle_mul_star_self, one_mul]
  rcases hz_eq with hz | hz
  · apply h1
    apply Circle.ext
    rw [← hmul, hz, mul_one]
  · apply h2
    apply Circle.ext
    rw [← hmul, hz, mul_neg_one, Circle.coe_neg]

private lemma segment_intersects_line {β₀ γ₀ κ : Circle}
    (hγ₀ : γ₀ ∈ halfCircle β₀) (hγ₀_ne1 : γ₀ ≠ β₀) (hγ₀_ne2 : γ₀ ≠ -β₀)
    (hκ : κ ∈ halfCircle (-β₀)) (hκ_ne1 : κ ≠ β₀) (hκ_ne2 : κ ≠ -β₀)
    {t₁ ε : ℝ} (ht₁ : 0 < t₁) (hε : 0 < ε) :
    ∃ (μ₀ : ℝ) (r₀ : ℝ), 0 < μ₀ ∧ μ₀ < 1 ∧
      ((μ₀ : ℂ) * ((ε : ℂ) * (κ : ℂ)) + ((1 - μ₀ : ℝ) : ℂ) * ((t₁ : ℂ) * (γ₀ : ℂ))) =
        (r₀ : ℂ) * (β₀ : ℂ) := by
  set u₁ : ℝ := (star (β₀ : ℂ) * (γ₀ : ℂ)).im
  set u₂ : ℝ := (star (β₀ : ℂ) * (κ : ℂ)).im
  have hu₁ : 0 < u₁ :=
    lt_of_le_of_ne (mem_halfCircle_iff.mp hγ₀) (Ne.symm (im_star_mul_ne_zero_of_ne hγ₀_ne1 hγ₀_ne2))
  have hu₂_nonpos : u₂ ≤ 0 := by
    have hκ' := mem_halfCircle_iff.mp hκ
    simp only [Circle.coe_neg, star_neg, neg_mul, Complex.neg_im, Left.nonneg_neg_iff] at hκ'
    exact hκ'
  have hu₂ : u₂ < 0 := lt_of_le_of_ne hu₂_nonpos (im_star_mul_ne_zero_of_ne hκ_ne1 hκ_ne2)
  set a₁ : ℝ := t₁ * u₁
  set a₂ : ℝ := ε * (-u₂)
  have ha₁ : 0 < a₁ := mul_pos ht₁ hu₁
  have ha₂ : 0 < a₂ := mul_pos hε (neg_pos.mpr hu₂)
  have hden : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  set μ₀ : ℝ := a₁ / (a₁ + a₂)
  have hμ₀_pos : 0 < μ₀ := div_pos ha₁ hden
  have hμ₀_lt1 : μ₀ < 1 := (div_lt_one hden).mpr (lt_add_of_pos_right a₁ ha₂)
  set w : ℂ :=
    ((μ₀ * ε : ℝ) : ℂ) * (star (β₀ : ℂ) * (κ : ℂ)) +
      (((1 - μ₀) * t₁ : ℝ) : ℂ) * (star (β₀ : ℂ) * (γ₀ : ℂ))
  have hw_im : w.im = 0 := by
    have him1 : (((μ₀ * ε : ℝ) : ℂ) * (star (β₀ : ℂ) * (κ : ℂ))).im = μ₀ * ε * u₂ := by
      rw [Complex.im_ofReal_mul]
    have him2 : ((((1 - μ₀) * t₁ : ℝ) : ℂ) * (star (β₀ : ℂ) * (γ₀ : ℂ))).im =
        (1 - μ₀) * t₁ * u₁ := by
      rw [Complex.im_ofReal_mul]
    rw [show w.im = (((μ₀ * ε : ℝ) : ℂ) * (star (β₀ : ℂ) * (κ : ℂ)) +
      (((1 - μ₀) * t₁ : ℝ) : ℂ) * (star (β₀ : ℂ) * (γ₀ : ℂ))).im from rfl,
      Complex.add_im, him1, him2]
    dsimp [μ₀]
    have h1 : a₁ / (a₁ + a₂) * ε * u₂ + (1 - a₁ / (a₁ + a₂)) * t₁ * u₁ =
        (a₁ * ε * u₂ + a₂ * t₁ * u₁) / (a₁ + a₂) := by
      field_simp [ne_of_gt hden]
      ring
    rw [h1]
    dsimp [a₁, a₂]
    ring
  refine ⟨μ₀, w.re, hμ₀_pos, hμ₀_lt1, ?_⟩
  have hw_real : (w.re : ℂ) = w := Complex.ext rfl hw_im.symm
  rw [hw_real]
  dsimp [w]
  calc
    ((μ₀ : ℂ) * ((ε : ℂ) * (κ : ℂ)) + ((1 - μ₀ : ℝ) : ℂ) * ((t₁ : ℂ) * (γ₀ : ℂ)))
      = 1 * ((μ₀ : ℂ) * ((ε : ℂ) * (κ : ℂ)) + ((1 - μ₀ : ℝ) : ℂ) * ((t₁ : ℂ) * (γ₀ : ℂ))) := by
          rw [one_mul]
    _ = ((β₀ : ℂ) * star (β₀ : ℂ)) *
          ((μ₀ : ℂ) * ((ε : ℂ) * (κ : ℂ)) + ((1 - μ₀ : ℝ) : ℂ) * ((t₁ : ℂ) * (γ₀ : ℂ))) := by
          rw [circle_mul_star_self]
    _ = (((μ₀ * ε : ℝ) : ℂ) * (star (β₀ : ℂ) * (κ : ℂ)) +
          (((1 - μ₀) * t₁ : ℝ) : ℂ) * (star (β₀ : ℂ) * (γ₀ : ℂ))) * (β₀ : ℂ) := by
          push_cast
          ring

end HalfCircleGeometry

section Lemma2_5

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_add_smul_lt_of_lt {x y : X} {γ₀ : Circle} {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (hlt₀ : ‖x + ((t₀ : ℂ) * (γ₀ : ℂ)) • y‖ < ‖x‖)
    (ht₁ : 0 < t₁) (ht₁_lt : t₁ < t₀) :
    ‖x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y‖ < ‖x‖ := by
  set lam₀ : ℝ := t₁ / t₀
  have hlam₀_pos : 0 < lam₀ := div_pos ht₁ ht₀
  have hlam₀_lt1 : lam₀ < 1 := (div_lt_one ht₀).mpr ht₁_lt
  have hcoeff : ((t₁ : ℂ) * (γ₀ : ℂ)) = (lam₀ : ℂ) * ((t₀ : ℂ) * (γ₀ : ℂ)) := by
    dsimp [lam₀]
    push_cast
    field_simp [ne_of_gt ht₀]
  have hvec :
      x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y =
        (1 - lam₀) • x + lam₀ • (x + ((t₀ : ℂ) * (γ₀ : ℂ)) • y) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_add, smul_smul, ← add_assoc, ← add_smul,
      Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, one_smul, hcoeff]
  calc
    ‖x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y‖
      = ‖(1 - lam₀) • x + lam₀ • (x + ((t₀ : ℂ) * (γ₀ : ℂ)) • y)‖ := by rw [hvec]
    _ ≤ ‖(1 - lam₀) • x‖ + ‖lam₀ • (x + ((t₀ : ℂ) * (γ₀ : ℂ)) • y)‖ := norm_add_le _ _
    _ = (1 - lam₀) * ‖x‖ + lam₀ * ‖x + ((t₀ : ℂ) * (γ₀ : ℂ)) • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hlam₀_lt1)),
          Real.norm_of_nonneg (le_of_lt hlam₀_pos)]
    _ < (1 - lam₀) * ‖x‖ + lam₀ * ‖x‖ :=
        add_lt_add_right (mul_lt_mul_of_pos_left hlt₀ hlam₀_pos) ((1 - lam₀) * ‖x‖)
    _ = ‖x‖ := by ring

/-- **Lemma 2.5 (Primary statement)**:
if $x \perp_{\beta_0} y$ and $\gamma_0 \in U_{\beta_0}$ satisfies
$y \in (x)_{\gamma_0}^- \setminus (x)_{\gamma_0}^+$, then $y \in (x)_\gamma^-$ for all
$\gamma \in U_{\beta_0}$. -/
theorem mem_dirNegPart_of_halfCircle {β₀ γ₀ : Circle} {x y : X}
    (hβ₀ : DirOrthogonal β₀ x y) (hγ₀U : γ₀ ∈ halfCircle β₀)
    (_hγ₀_neg : y ∈ dirNegPart γ₀ x) (hγ₀_not_pos : y ∉ dirPosPart γ₀ x) :
    ∀ γ ∈ halfCircle β₀, y ∈ dirNegPart γ x := by
  have hγ₀_ne1 : γ₀ ≠ β₀ := by
    intro h
    rw [h] at hγ₀_not_pos
    exact hγ₀_not_pos ((dirOrthogonal_iff_mem_inter β₀ x y).mp hβ₀).1
  have hγ₀_ne2 : γ₀ ≠ -β₀ := by
    intro h
    rw [h] at hγ₀_not_pos
    have hneg := (dirOrthogonal_iff_neg β₀ x y).mp hβ₀
    exact hγ₀_not_pos ((dirOrthogonal_iff_mem_inter (-β₀) x y).mp hneg).1
  simp only [mem_dirPosPart_iff] at hγ₀_not_pos
  push Not at hγ₀_not_pos
  obtain ⟨t₀, ht₀_nonneg, hlt₀⟩ := hγ₀_not_pos
  have ht₀ : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (by
    rintro rfl
    simp at hlt₀)
  set t₁ : ℝ := t₀ / 2
  have ht₁ : 0 < t₁ := half_pos ht₀
  have hlt₁ : ‖x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y‖ < ‖x‖ :=
    norm_add_smul_lt_of_lt ht₀ hlt₀ ht₁ (half_lt_self ht₀)
  intro γ hγU
  rw [← neg_neg γ, ← dirPosPart_eq_dirNegPart_neg]
  set κ : Circle := -γ
  have hκU : κ ∈ halfCircle (-β₀) := by
    rw [← neg_halfCircle]
    exact ⟨γ, hγU, rfl⟩
  by_cases hκ1 : κ = β₀
  · rw [hκ1]
    exact ((dirOrthogonal_iff_mem_inter β₀ x y).mp hβ₀).1
  by_cases hκ2 : κ = -β₀
  · rw [hκ2]
    have hneg := (dirOrthogonal_iff_neg β₀ x y).mp hβ₀
    exact ((dirOrthogonal_iff_mem_inter (-β₀) x y).mp hneg).1
  rw [mem_dirPosPart_iff]
  intro ε hε_nonneg
  rcases eq_or_lt_of_le hε_nonneg with rfl | hε
  · simp
  obtain ⟨μ₀, r₀, hμ₀_pos, hμ₀_lt1, hseg⟩ :=
    segment_intersects_line hγ₀U hγ₀_ne1 hγ₀_ne2 hκU hκ1 hκ2 ht₁ hε
  have hvec :
      x + ((r₀ : ℂ) * (β₀ : ℂ)) • y =
        μ₀ • (x + ((ε : ℂ) * (κ : ℂ)) • y) +
          (1 - μ₀) • (x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, ← hseg]
    module
  have hline :
      ‖x‖ ≤ μ₀ * ‖x + ((ε : ℂ) * (κ : ℂ)) • y‖ +
        (1 - μ₀) * ‖x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y‖ := by
    calc
      ‖x‖ ≤ ‖x + ((r₀ : ℂ) * (β₀ : ℂ)) • y‖ := dirOrthogonal_iff.mp hβ₀ r₀
      _ = ‖μ₀ • (x + ((ε : ℂ) * (κ : ℂ)) • y) +
            (1 - μ₀) • (x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y)‖ := by rw [hvec]
      _ ≤ ‖μ₀ • (x + ((ε : ℂ) * (κ : ℂ)) • y)‖ +
            ‖(1 - μ₀) • (x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y)‖ := norm_add_le _ _
      _ = μ₀ * ‖x + ((ε : ℂ) * (κ : ℂ)) • y‖ +
            (1 - μ₀) * ‖x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hμ₀_pos),
            Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hμ₀_lt1))]
  have hstrict :
      μ₀ * ‖x + ((ε : ℂ) * (κ : ℂ)) • y‖ + (1 - μ₀) * ‖x + ((t₁ : ℂ) * (γ₀ : ℂ)) • y‖ <
        μ₀ * ‖x + ((ε : ℂ) * (κ : ℂ)) • y‖ + (1 - μ₀) * ‖x‖ :=
    add_lt_add_right (mul_lt_mul_of_pos_left hlt₁ (sub_pos.mpr hμ₀_lt1)) _
  have hmul : μ₀ * ‖x‖ < μ₀ * ‖x + ((ε : ℂ) * (κ : ℂ)) • y‖ := by linarith
  exact le_of_lt (lt_of_mul_lt_mul_left hmul (le_of_lt hμ₀_pos))

/-- **Lemma 2.5 (Parenthetical statement)**:
if $x \perp_{\beta_0} y$ and $\gamma_0 \in U_{\beta_0}$ satisfies
$y \in (x)_{\gamma_0}^+ \setminus (x)_{\gamma_0}^-$, then $y \in (x)_\gamma^+$ for all
$\gamma \in U_{\beta_0}$. -/
theorem mem_dirPosPart_of_halfCircle {β₀ γ₀ : Circle} {x y : X}
    (hβ₀ : DirOrthogonal β₀ x y) (hγ₀U : γ₀ ∈ halfCircle β₀)
    (hγ₀_pos : y ∈ dirPosPart γ₀ x) (hγ₀_not_neg : y ∉ dirNegPart γ₀ x) :
    ∀ γ ∈ halfCircle β₀, y ∈ dirPosPart γ x := by
  have h := mem_dirNegPart_of_halfCircle
    ((dirOrthogonal_neg_right_iff).mpr hβ₀) hγ₀U
    (mem_dirNegPart_neg_right_iff.mpr hγ₀_pos)
    (fun hn ↦ hγ₀_not_neg (mem_dirPosPart_neg_right_iff.mp hn))
  intro γ hγU
  exact mem_dirNegPart_neg_right_iff.mp (h γ hγU)

end Lemma2_5

section Theorem2_6

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma circle_exp_add_pi (θ : ℝ) :
    Circle.exp (θ + Real.pi) = -Circle.exp θ := by
  apply Circle.ext
  rw [Circle.coe_exp, Circle.coe_neg, Circle.coe_exp, Complex.ofReal_add, add_mul,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma circle_exp_sub_pi (θ : ℝ) :
    Circle.exp (θ - Real.pi) = -Circle.exp θ := by
  have h := circle_exp_add_pi (θ - Real.pi)
  rw [sub_add_cancel] at h
  exact neg_eq_iff_eq_neg.mp h.symm

private lemma isClosed_dirOrthogonal_set (x y : X) :
    IsClosed {γ : Circle | DirOrthogonal γ x y} := by
  have heq :
      {γ : Circle | DirOrthogonal γ x y} =
        ⋂ (t : ℝ), {γ : Circle | ‖x‖ ≤ ‖x + ((t : ℂ) * (γ : ℂ)) • y‖} := by
    ext γ
    simp [dirOrthogonal_iff]
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_le continuous_const ?_
  have hcont : Continuous fun γ : Circle ↦ x + ((t : ℂ) * (γ : ℂ)) • y := by
    fun_prop
  exact hcont.norm

private lemma exists_not_dirOrthogonal_in_halfCircle {x y : X} (hnotB : ¬ BirkhoffOrthogonal x y)
    (β₀ : Circle) : ∃ γ₀ ∈ halfCircle β₀, ¬ DirOrthogonal γ₀ x y := by
  simp only [birkhoffOrthogonal_iff] at hnotB
  push Not at hnotB
  obtain ⟨c, hc⟩ := hnotB
  have hc_ne : c ≠ 0 := by
    rintro rfl
    simp at hc
  set r : ℝ := ‖c‖
  have hr : 0 < r := norm_pos_iff.mpr hc_ne
  set γ₁ : Circle := ⟨c / (r : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
    exact div_self (ne_of_gt hr))⟩
  have hnot_γ₁ : ¬ DirOrthogonal γ₁ x y := by
    intro h
    have h1 := dirOrthogonal_iff.mp h r
    have hcr : ((r : ℂ) * (γ₁ : ℂ)) = c := by
      change (r : ℂ) * (c / (r : ℂ)) = c
      exact mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
    rw [hcr] at h1
    linarith
  rcases mem_halfCircle_or_mem_halfCircle_neg β₀ γ₁ with h1 | h2
  · exact ⟨γ₁, h1, hnot_γ₁⟩
  · refine ⟨-γ₁, ?_, ?_⟩
    · rw [← neg_halfCircle] at h2
      obtain ⟨δ, hδ, hδ_eq⟩ := h2
      have : -γ₁ = δ := neg_eq_iff_eq_neg.mpr hδ_eq.symm
      rwa [this]
    · rwa [← dirOrthogonal_iff_neg]

private lemma arc_structure_of_neg_part {β₀ γ₀ : Circle} {x y : X}
    (hβ₀ : DirOrthogonal β₀ x y) (hγ₀U : γ₀ ∈ halfCircle β₀)
    (hγ₀_neg : y ∈ dirNegPart γ₀ x) (hγ₀_not_pos : y ∉ dirPosPart γ₀ x) :
    ∃ (a b : ℝ), a ≤ b ∧ b - a < Real.pi ∧
      let E : Set Circle := Circle.exp '' Set.Icc a b
      {γ : Circle | DirOrthogonal γ x y} = E ∪ (Neg.neg '' E) := by
  obtain ⟨θ₀, ⟨hθ₀_0, hθ₀_pi⟩, hγ₀_eq⟩ := (mem_halfCircle_iff_exists_angle β₀ γ₀).mp hγ₀U
  have hθ₀_pos : 0 < θ₀ := by
    refine lt_of_le_of_ne hθ₀_0 ?_
    rintro rfl
    rw [Circle.exp_zero, mul_one] at hγ₀_eq
    rw [hγ₀_eq] at hγ₀_not_pos
    exact hγ₀_not_pos ((dirOrthogonal_iff_mem_inter β₀ x y).mp hβ₀).1
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    refine lt_of_le_of_ne hθ₀_pi ?_
    rintro rfl
    have hneg : γ₀ = -β₀ := by
      rw [hγ₀_eq]
      apply Circle.ext
      rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, mul_neg_one]
    rw [hneg] at hγ₀_not_pos
    have hdir_neg := (dirOrthogonal_iff_neg β₀ x y).mp hβ₀
    exact hγ₀_not_pos ((dirOrthogonal_iff_mem_inter (-β₀) x y).mp hdir_neg).1
  let φ : ℝ → Circle := fun θ ↦ β₀ * Circle.exp θ
  let A : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) Real.pi | DirOrthogonal (φ θ) x y}
  have hA_closed : IsClosed A :=
    isClosed_Icc.inter ((isClosed_dirOrthogonal_set x y).preimage (by fun_prop))
  have h0_mem : 0 ∈ A := ⟨⟨le_rfl, Real.pi_nonneg⟩, by simpa [φ] using hβ₀⟩
  have hpi_mem : Real.pi ∈ A := by
    refine ⟨⟨Real.pi_nonneg, le_rfl⟩, ?_⟩
    have hφpi : φ Real.pi = -β₀ := by
      apply Circle.ext
      simp [φ, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [hφpi, ← dirOrthogonal_iff_neg]
    exact hβ₀
  have hθ₀_not_mem : θ₀ ∉ A := by
    rintro ⟨-, hdir⟩
    have hφθ₀ : φ θ₀ = γ₀ := hγ₀_eq.symm
    rw [hφθ₀] at hdir
    exact hγ₀_not_pos ((dirOrthogonal_iff_mem_inter γ₀ x y).mp hdir).1
  have hγ₀_opp : y ∈ dirPosPart (-γ₀) x ∧ y ∉ dirNegPart (-γ₀) x := by
    refine ⟨?_, ?_⟩
    · rwa [dirPosPart_eq_dirNegPart_neg, neg_neg]
    · intro hn
      rw [← dirPosPart_eq_dirNegPart_neg] at hn
      exact hγ₀_not_pos hn
  have hA_between :
      ∀ {θ₁ θ θ₂ : ℝ}, θ₁ ∈ A → θ₂ ∈ A → θ₁ ≤ θ → θ ≤ θ₂ →
        (θ₂ ≤ θ₀ ∨ θ₀ ≤ θ₁) → θ ∈ A := by
    intro θ₁ θ θ₂ hθ₁ hθ₂ h1 h2 hside
    refine ⟨⟨le_trans hθ₁.1.1 h1, le_trans h2 hθ₂.1.2⟩, ?_⟩
    have hφθ_in_U1 : φ θ ∈ halfCircle (φ θ₁) := by
      rw [mem_halfCircle_iff_exists_angle]
      refine ⟨θ - θ₁, ⟨sub_nonneg.mpr h1, by linarith [hθ₁.1.1, hθ₂.1.2]⟩, ?_⟩
      dsimp [φ]
      rw [mul_assoc, ← Circle.exp_add, add_sub_cancel]
    rcases hside with hleθ₀ | hgeθ₀
    · have hγ₀_in_U1 : γ₀ ∈ halfCircle (φ θ₁) := by
        rw [mem_halfCircle_iff_exists_angle]
        refine ⟨θ₀ - θ₁, ⟨sub_nonneg.mpr (le_trans h1 (le_trans h2 hleθ₀)),
          by linarith [hθ₁.1.1]⟩, ?_⟩
        rw [hγ₀_eq]
        dsimp [φ]
        rw [mul_assoc, ← Circle.exp_add, add_sub_cancel]
      have hφθ_in_U2 : φ θ ∈ halfCircle (-φ θ₂) := by
        rw [mem_halfCircle_iff_exists_angle]
        refine ⟨θ + Real.pi - θ₂, ⟨by linarith [hθ₁.1.1, hθ₂.1.2], by linarith⟩, ?_⟩
        dsimp [φ]
        rw [← mul_neg, ← circle_exp_add_pi, mul_assoc, ← Circle.exp_add,
          show θ₂ + Real.pi + (θ + Real.pi - θ₂) = θ + 2 * Real.pi by ring,
          Circle.exp_add_two_pi]
      have hnegγ₀_in_U2 : -γ₀ ∈ halfCircle (-φ θ₂) := by
        rw [mem_halfCircle_iff_exists_angle]
        refine ⟨θ₀ - θ₂, ⟨sub_nonneg.mpr hleθ₀, by linarith [hθ₀_lt_pi, hθ₂.1.1]⟩, ?_⟩
        rw [hγ₀_eq]
        dsimp [φ]
        rw [← mul_neg, ← mul_neg, ← circle_exp_add_pi, ← circle_exp_add_pi, mul_assoc,
          ← Circle.exp_add]
        congr 2
        ring
      have hneg_part :=
        mem_dirNegPart_of_halfCircle hθ₁.2 hγ₀_in_U1 hγ₀_neg hγ₀_not_pos (φ θ) hφθ_in_U1
      have hpos_part :=
        mem_dirPosPart_of_halfCircle ((dirOrthogonal_iff_neg (φ θ₂) x y).mp hθ₂.2)
          hnegγ₀_in_U2 hγ₀_opp.1 hγ₀_opp.2 (φ θ) hφθ_in_U2
      exact (dirOrthogonal_iff_mem_inter (φ θ) x y).mpr ⟨hpos_part, hneg_part⟩
    · have hnegγ₀_in_U1 : -γ₀ ∈ halfCircle (φ θ₁) := by
        rw [mem_halfCircle_iff_exists_angle]
        refine ⟨θ₀ + Real.pi - θ₁, ⟨by linarith [hθ₁.1.2], by linarith [hgeθ₀]⟩, ?_⟩
        rw [hγ₀_eq]
        dsimp [φ]
        rw [← mul_neg, ← circle_exp_add_pi, mul_assoc, ← Circle.exp_add, add_sub_cancel]
      have hnegγ₀_in_U2 : -γ₀ ∈ halfCircle (φ θ₂) := by
        rw [mem_halfCircle_iff_exists_angle]
        refine ⟨θ₀ + Real.pi - θ₂, ⟨by linarith [hθ₂.1.2], by linarith [hgeθ₀]⟩, ?_⟩
        rw [hγ₀_eq]
        dsimp [φ]
        rw [← mul_neg, ← circle_exp_add_pi, mul_assoc, ← Circle.exp_add, add_sub_cancel]
      have hnegφθ_in_U2 : -φ θ ∈ halfCircle (φ θ₂) := by
        rw [mem_halfCircle_iff_exists_angle]
        refine ⟨θ + Real.pi - θ₂, ⟨by linarith [hθ₂.1.2], by linarith⟩, ?_⟩
        dsimp [φ]
        rw [← mul_neg, ← circle_exp_add_pi, mul_assoc, ← Circle.exp_add, add_sub_cancel]
      have hpos_part :=
        mem_dirPosPart_of_halfCircle hθ₁.2 hnegγ₀_in_U1 hγ₀_opp.1 hγ₀_opp.2 (φ θ) hφθ_in_U1
      have hneg_part :=
        mem_dirPosPart_of_halfCircle hθ₂.2 hnegγ₀_in_U2 hγ₀_opp.1 hγ₀_opp.2 (-φ θ) hnegφθ_in_U2
      rw [dirPosPart_eq_dirNegPart_neg, neg_neg] at hneg_part
      exact (dirOrthogonal_iff_mem_inter (φ θ) x y).mpr ⟨hpos_part, hneg_part⟩
  let A₁ : Set ℝ := A ∩ Set.Icc (0 : ℝ) θ₀
  let A₂ : Set ℝ := A ∩ Set.Icc θ₀ Real.pi
  have hA₁_cpt : IsCompact A₁ := isCompact_Icc.inter_left hA_closed
  have hA₂_cpt : IsCompact A₂ := isCompact_Icc.inter_left hA_closed
  have hA₁_ne : A₁.Nonempty := ⟨0, h0_mem, ⟨le_rfl, hθ₀_0⟩⟩
  have hA₂_ne : A₂.Nonempty := ⟨Real.pi, hpi_mem, ⟨hθ₀_pi, le_rfl⟩⟩
  set u : ℝ := sSup A₁
  set v : ℝ := sInf A₂
  have hu_mem : u ∈ A₁ := hA₁_cpt.sSup_mem hA₁_ne
  have hv_mem : v ∈ A₂ := hA₂_cpt.sInf_mem hA₂_ne
  have hu_lt : u < θ₀ := lt_of_le_of_ne hu_mem.2.2 (fun h ↦ hθ₀_not_mem (h ▸ hu_mem.1))
  have hv_gt : θ₀ < v := lt_of_le_of_ne hv_mem.2.1 (fun h ↦ hθ₀_not_mem (h.symm ▸ hv_mem.1))
  have hA₁_eq : A₁ = Set.Icc (0 : ℝ) u := by
    ext θ
    refine ⟨fun h ↦ ⟨h.2.1, le_csSup hA₁_cpt.bddAbove h⟩, fun h ↦ ?_⟩
    have hθA : θ ∈ A := hA_between h0_mem hu_mem.1 h.1 h.2 (Or.inl hu_mem.2.2)
    exact ⟨hθA, ⟨h.1, le_trans h.2 hu_mem.2.2⟩⟩
  have hA₂_eq : A₂ = Set.Icc v Real.pi := by
    ext θ
    refine ⟨fun h ↦ ⟨csInf_le hA₂_cpt.bddBelow h, h.2.2⟩, fun h ↦ ?_⟩
    have hθA : θ ∈ A := hA_between hv_mem.1 hpi_mem h.1 h.2 (Or.inr hv_mem.2.1)
    exact ⟨hθA, ⟨le_trans hv_mem.2.1 h.1, h.2⟩⟩
  have hA_eq : A = Set.Icc (0 : ℝ) u ∪ Set.Icc v Real.pi := by
    rw [← hA₁_eq, ← hA₂_eq]
    ext θ
    simp only [A₁, A₂, mem_inter_iff, mem_Icc, mem_union]
    constructor
    · intro h
      rcases le_total θ θ₀ with hle | hge
      · exact Or.inl ⟨h, ⟨h.1.1, hle⟩⟩
      · exact Or.inr ⟨h, ⟨hge, h.1.2⟩⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  set α₀ : ℝ := Complex.arg (β₀ : ℂ)
  have hβ₀_eq : β₀ = Circle.exp α₀ := (Circle.exp_arg β₀).symm
  have hφ_eq : ∀ θ : ℝ, φ θ = Circle.exp (α₀ + θ) := by
    intro θ
    simp [φ, hβ₀_eq, Circle.exp_add]
  refine ⟨α₀ + (v - Real.pi), α₀ + u, ?_, ?_, ?_⟩
  · linarith [hv_mem.2.2, hu_mem.2.1]
  · linarith [hu_lt, hv_gt]
  · dsimp only
    ext γ
    simp only [mem_ofPred_eq, mem_union, mem_image, mem_Icc]
    constructor
    · intro hdir
      have h_or : γ ∈ halfCircle β₀ ∨ (-γ) ∈ halfCircle β₀ := by
        rcases mem_halfCircle_or_mem_halfCircle_neg β₀ γ with h1 | h2
        · exact Or.inl h1
        · right
          rw [← neg_halfCircle] at h2
          obtain ⟨δ, hδ, hδ_eq⟩ := h2
          have : -γ = δ := neg_eq_iff_eq_neg.mpr hδ_eq.symm
          rwa [this]
      rcases h_or with hU | hnegU
      · obtain ⟨θ, hθI, hγ_eq⟩ := (mem_halfCircle_iff_exists_angle β₀ γ).mp hU
        have hθA : θ ∈ A := ⟨hθI, by simpa [φ, hγ_eq] using hdir⟩
        rw [hA_eq] at hθA
        rcases hθA with ⟨h0, hu⟩ | ⟨hv, hpi⟩
        · left
          refine ⟨α₀ + θ, ⟨by linarith [hv_mem.2.2], by linarith⟩, ?_⟩
          rw [← hφ_eq, hγ_eq]
        · right
          refine ⟨Circle.exp (α₀ + (θ - Real.pi)),
            ⟨α₀ + (θ - Real.pi), ⟨by linarith, by linarith [hu_mem.2.1]⟩, rfl⟩, ?_⟩
          rw [← hφ_eq]
          dsimp [φ]
          rw [circle_exp_sub_pi, mul_neg, neg_neg, ← hγ_eq]
      · obtain ⟨θ, hθI, hnegγ_eq⟩ := (mem_halfCircle_iff_exists_angle β₀ (-γ)).mp hnegU
        have hθA : θ ∈ A := ⟨hθI, by
          have hφθ : φ θ = -γ := hnegγ_eq.symm
          rw [hφθ, ← dirOrthogonal_iff_neg]
          exact hdir⟩
        rw [hA_eq] at hθA
        rcases hθA with ⟨h0, hu⟩ | ⟨hv, hpi⟩
        · right
          refine ⟨Circle.exp (α₀ + θ),
            ⟨α₀ + θ, ⟨by linarith [hv_mem.2.2], by linarith⟩, rfl⟩, ?_⟩
          rw [← hφ_eq]
          have hφθ : φ θ = -γ := hnegγ_eq.symm
          rw [hφθ, neg_neg]
        · left
          refine ⟨α₀ + (θ - Real.pi), ⟨by linarith, by linarith [hu_mem.2.1]⟩, ?_⟩
          rw [← hφ_eq]
          have hφθ : φ θ = -γ := hnegγ_eq.symm
          calc
            φ (θ - Real.pi) = β₀ * Circle.exp (θ - Real.pi) := rfl
            _ = β₀ * (-Circle.exp θ) := by rw [circle_exp_sub_pi]
            _ = -φ θ := by
              dsimp [φ]
              rw [mul_neg]
            _ = γ := by rw [hφθ, neg_neg]
    · rintro (⟨t, ⟨ht1, ht2⟩, rfl⟩ | ⟨δ, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩)
      · set θ : ℝ := t - α₀
        have ht_eq : Circle.exp t = φ θ := by
          rw [hφ_eq]
          simp [θ]
        rw [ht_eq]
        rcases le_total θ 0 with hle0 | hge0
        · have hθ' : θ + Real.pi ∈ A := by
            rw [hA_eq]
            exact Or.inr ⟨by linarith, by linarith⟩
          have hφ_neg : φ θ = -φ (θ + Real.pi) := by
            dsimp [φ]
            rw [circle_exp_add_pi, mul_neg, neg_neg]
          rw [hφ_neg, ← dirOrthogonal_iff_neg]
          exact hθ'.2
        · have hθ' : θ ∈ A := by
            rw [hA_eq]
            exact Or.inl ⟨hge0, by linarith⟩
          exact hθ'.2
      · rw [← dirOrthogonal_iff_neg]
        set θ : ℝ := t - α₀
        have ht_eq : Circle.exp t = φ θ := by
          rw [hφ_eq]
          simp [θ]
        rw [ht_eq]
        rcases le_total θ 0 with hle0 | hge0
        · have hθ' : θ + Real.pi ∈ A := by
            rw [hA_eq]
            exact Or.inr ⟨by linarith, by linarith⟩
          have hφ_neg : φ θ = -φ (θ + Real.pi) := by
            dsimp [φ]
            rw [circle_exp_add_pi, mul_neg, neg_neg]
          rw [hφ_neg, ← dirOrthogonal_iff_neg]
          exact hθ'.2
        · have hθ' : θ ∈ A := by
            rw [hA_eq]
            exact Or.inl ⟨hge0, by linarith⟩
          exact hθ'.2

/-- **Theorem 2.6**: let $X$ be a complex Banach space
and let $x, y \in X$ be nonzero with $x \not\perp_B y$. Then $\{\gamma \in S^1 : x \perp_\gamma y\}$
is the union of two disjoint diametrically opposite closed arcs of $S^1$. -/
theorem dirOrthogonal_set_eq_union_opposite_arcs {x y : X}
    (_hx : x ≠ 0) (_hy : y ≠ 0) (hnotB : ¬ BirkhoffOrthogonal x y) :
    ∃ (a b : ℝ), a ≤ b ∧ b - a < Real.pi ∧
      let E : Set Circle := Circle.exp '' Set.Icc a b
      {γ : Circle | DirOrthogonal γ x y} = E ∪ (Neg.neg '' E) := by
  obtain ⟨β₀, hβ₀⟩ := exists_dirOrthogonal x y
  obtain ⟨γ₀, hγ₀U, hnotγ₀⟩ := exists_not_dirOrthogonal_in_halfCircle hnotB β₀
  have hnot_inter : y ∉ dirPosPart γ₀ x ∩ dirNegPart γ₀ x := by
    rwa [← dirOrthogonal_iff_mem_inter]
  rcases mem_dirPosPart_or_mem_dirNegPart γ₀ x y with hpos | hneg
  · have hnot_neg : y ∉ dirNegPart γ₀ x := fun hn ↦ hnot_inter ⟨hpos, hn⟩
    obtain ⟨a, b, hab, hlt, heq⟩ := arc_structure_of_neg_part
      (dirOrthogonal_neg_right_iff.mpr hβ₀) hγ₀U
      (mem_dirNegPart_neg_right_iff.mpr hpos)
      (fun hp ↦ hnot_neg (mem_dirPosPart_neg_right_iff.mp hp))
    refine ⟨a, b, hab, hlt, ?_⟩
    simp only [dirOrthogonal_neg_right_iff] at heq
    exact heq
  · have hnot_pos : y ∉ dirPosPart γ₀ x := fun hp ↦ hnot_inter ⟨hp, hneg⟩
    exact arc_structure_of_neg_part hβ₀ hγ₀U hneg hnot_pos

end Theorem2_6

end Papers.arxiv_2109_12775
