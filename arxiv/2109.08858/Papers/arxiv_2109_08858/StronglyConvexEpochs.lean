module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.FundamentalLemmas

/-!
# Strongly Convex ARCS: Refined Descent, Parameter Schedules, and Initial/Large-`n` Epochs

Formalizes the strongly convex one-step descent inequalities (`Lemma 12`, ``), the
unified strongly convex `ARCS` parameter schedules (`Theorem 7`, ``), and the
supporting parameter/feasibility helpers for `Theorem 13`–`Theorem 15` (``–
``) from Appendix C (``) of `arXiv:2109.08858v1` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2109_08858.arcs_lemma9_fo`,
  `Papers.arxiv_2109_08858.arcs_lemma9_fo_strict`,
  `Papers.arxiv_2109_08858.arcs_lemma9_zo_sharp`,
  `Papers.arxiv_2109_08858.arcs_lemma9_zo`,
  `Papers.arxiv_2109_08858.arcs_lemma9_zo_strict_dim`:
  one-step strongly convex first-order and zeroth-order `ARCS` descent bounds (``).
* `Papers.arxiv_2109_08858.one_add_pow_le_one_add_two_mul`,
  `Papers.arxiv_2109_08858.scVarSigmaFO`, `Papers.arxiv_2109_08858.scVarSigmaZO`,
  `Papers.arxiv_2109_08858.scArcsT`, `Papers.arxiv_2109_08858.scArcsAlpha`,
  `Papers.arxiv_2109_08858.scGammaSeqFO`, `Papers.arxiv_2109_08858.scGammaSeqZO`,
  `Papers.arxiv_2109_08858.scTheta`, `Papers.arxiv_2109_08858.scEta`,
  `Papers.arxiv_2109_08858.scFOD0`, `Papers.arxiv_2109_08858.scZOD0`,
  `Papers.arxiv_2109_08858.stronglyConvexFOSchedule`,
  `Papers.arxiv_2109_08858.stronglyConvexZOSchedule`,
  `Papers.arxiv_2109_08858.stronglyConvexFOSchedule_valid`,
  `Papers.arxiv_2109_08858.stronglyConvexZOSchedule_valid`:
  elementary power bound, unified strongly convex schedules, and feasibility guarantees.

## Source correspondence

* `main.tex:404-444` (`Theorem 7`, ``): `scVarSigmaFO`, `scVarSigmaZO`, `scArcsT`,
  `scArcsAlpha`, `scGammaSeqFO`, `scGammaSeqZO`, `scTheta`, `scEta`, `scFOD0`, `scZOD0`,
  `stronglyConvexFOSchedule`, `stronglyConvexZOSchedule`.
* `main.tex:1182-1225` (`Lemma 12`, ``): `arcs_lemma9_fo`, `arcs_lemma9_fo_strict`,
  `arcs_lemma9_zo_sharp`, `arcs_lemma9_zo`, `arcs_lemma9_zo_strict_dim`.

## Formalization Notes

* `main.tex:430` (`Theorem 7`, ``, zeroth-order case): writes
  `\gamma_s = 1 / (12 d L α_s)` whereas `Theorem 13`–`Theorem 15` (`main.tex:1237, 1336, 1485`)
  use `\gamma_s = 1 / (5 L \alpha_s)`; `stronglyConvexZOSchedule` uses `1 / (5 * L * α_s)`
  consistently across all regimes.
* `main.tex:1194, 1198` (`Lemma 12`, ``, zeroth-order case): writes
  `p_s - 4 α_s γ_s d L / ... > 0` and `6 * γ_s^2 μ^2 L^2 d / ...`; we export the sharp `2`-factor
  bound `arcs_lemma9_zo_sharp` together with `arcs_lemma9_zo` and `arcs_lemma9_zo_strict_dim`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

/-! ### Appendix C One-Step Descent (`Lemma 12`, ``) -/

section Lemma9

/-- First-order one-step strongly convex descent inequality for `arcsInnerStep`. -/
theorem arcs_lemma9_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L τ γ α p η : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 ≤ p - L * α * γ / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : E) {xPrev x : E} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η :=
  arcs_lemma2_fo hC hfs.toIsConvexSmoothFiniteSum hfs.τ_pos.le hfs.strongConvex_obj hα0 hα1
    hγ hη hden h1αp hp_cond xBarPrev xTil hxPrev hx

/-- Strict-parameter variant of `arcs_lemma9_fo` under
`0 < p - L * α * γ / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma9_fo_strict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D)
    {n : ℕ} {L τ γ α p η : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 < p - L * α * γ / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : E) {xPrev x : E} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η g xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η :=
  arcs_lemma9_fo hC hfs hα0 hα1 hγ hη hden h1αp hp_cond.le xBarPrev xTil hxPrev hx

private lemma young_sub_c_tau_gamma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c τ γ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hγ : 0 < γ) (u v : E) :
    -γ * ⟪u, v⟫ - c * τ * γ / 2 * ‖v‖ ^ 2 ≤ γ / (2 * c * τ) * ‖u‖ ^ 2 := by
  set A : ℝ := c * τ * γ
  have hA : 0 < A := by positivity
  have hnn : 0 ≤ A / 2 * ‖v + (γ / A) • u‖ ^ 2 := by positivity
  have hnorm : ‖(γ / A) • u‖ ^ 2 = (γ / A) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [norm_add_sq_real v ((γ / A) • u), hnorm, real_inner_smul_right, real_inner_comm u v] at hnn
  have hexp : A / 2 * (‖v‖ ^ 2 + 2 * (γ / A * ⟪u, v⟫) + (γ / A) ^ 2 * ‖u‖ ^ 2) =
      A / 2 * ‖v‖ ^ 2 + γ * ⟪u, v⟫ + γ ^ 2 / (2 * A) * ‖u‖ ^ 2 := by field_simp [hA.ne']
  have hrhs : γ ^ 2 / (2 * A) = γ / (2 * c * τ) := by
    dsimp only [A]; field_simp [hτ.ne', hc.ne', hγ.ne']
  rw [hrhs] at hexp
  dsimp only [A] at hexp hnn
  linarith

/-- Sharp zeroth-order one-step strongly convex descent inequality on `EuclideanSpace ℝ (Fin d)`
for any damping parameter `0 < c`, under `0 ≤ p - 2 * α * γ * L / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma9_zo_sharp {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ γ α p η μ c : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hμ : 0 < μ) (hc : 0 < c)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 ≤ p - 2 * α * γ * L / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : EuclideanSpace ℝ (Fin d))
    {xPrev x : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f
          (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + (1 - c) * τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η +
        γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ) +
        γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hfs.n_pos
  have hτ : 0 < τ := hfs.τ_pos
  set xUnder := arcsUnder τ γ α p xBarPrev xPrev xTil
  set st := fun i : Fin n ↦
    arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev
  set u := centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder
  have hl2 := arcs_lemma2_zo_sharp hC hfs.toIsConvexSmoothFiniteSum hτ.le
    hfs.strongConvex_obj hα0 hα1 hγ hη hμ hden h1αp hp_cond xBarPrev xTil hxPrev hx
  have hyoung_i : ∀ i : Fin n,
      -γ * ⟪u, (st i).1 - x⟫ ≤
        c * τ * γ / 2 * ‖x - (st i).1‖ ^ 2 + γ / (2 * c * τ) * ‖u‖ ^ 2 := fun i ↦ by
    have hy := young_sub_c_tau_gamma hc hτ hγ u ((st i).1 - x)
    rw [norm_sub_rev] at hy
    linarith
  have havg_young :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (-γ * ⟪u, (st i).1 - x⟫) ≤
        c * τ * γ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) +
          γ / (2 * c * τ) * ‖u‖ ^ 2 := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hyoung_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    calc (n : ℝ)⁻¹ * ∑ i : Fin n, (-γ * ⟪u, (st i).1 - x⟫)
        = (n : ℝ)⁻¹ * (-γ * ∑ i : Fin n, ⟪u, (st i).1 - x⟫) := by rw [← Finset.mul_sum]
      _ ≤ (n : ℝ)⁻¹ * (c * τ * γ / 2 * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2 +
            γ / (2 * c * τ) * ((n : ℝ) * ‖u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
      _ = c * τ * γ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) +
            ((n : ℝ)⁻¹ * (n : ℝ)) * (γ / (2 * c * τ) * ‖u‖ ^ 2) := by ring
      _ = c * τ * γ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) +
            γ / (2 * c * τ) * ‖u‖ ^ 2 := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hbias := mul_le_mul_of_nonneg_left
    (norm_centralDiffGrad_sub_sq_le_quarter hfs.hasLipschitzGrad hμ xUnder)
    (by positivity : 0 ≤ γ / (2 * c * τ))
  have hbias_eq : γ / (2 * c * τ) * (μ ^ 2 * L ^ 2 * (d : ℝ) / 4) =
      γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ) := by ring
  have hcoef : (1 + (1 - c) * τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) =
      (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) -
        c * τ * γ / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x - (st i).1‖ ^ 2) := by ring
  change _ ≤ _ at hl2
  dsimp only [u, st] at havg_young hcoef
  rw [hcoef]
  linarith

/-- Zeroth-order one-step strongly convex descent inequality matching the looser constant factors
`1 / (2 * c * τ)` and `6 / (1 + τ * γ - L * α * γ)` under
`0 ≤ p - 4 * α * γ * L / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma9_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ γ α p η μ c : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hμ : 0 < μ) (hc : 0 < c)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 ≤ p - 4 * α * γ * L / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : EuclideanSpace ℝ (Fin d))
    {xPrev x : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f
          (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + (1 - c) * τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η +
        γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * c * τ) +
        6 * γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by
  have hL := hfs.L_pos; have hτ := hfs.τ_pos
  have hp2 : 0 ≤ p - 2 * α * γ * L / (1 + τ * γ - L * α * γ) := by
    have hpos : 0 ≤ α * γ * L / (1 + τ * γ - L * α * γ) := by positivity
    linarith [show 2 * α * γ * L / (1 + τ * γ - L * α * γ) =
      2 * (α * γ * L / (1 + τ * γ - L * α * γ)) by ring,
      show 4 * α * γ * L / (1 + τ * γ - L * α * γ) =
      4 * (α * γ * L / (1 + τ * γ - L * α * γ)) by ring]
  have hsharp := arcs_lemma9_zo_sharp hC hfs hα0 hα1 hγ hη hμ hc hden h1αp hp2 xBarPrev xTil
    hxPrev hx
  have ht1 : 0 ≤ γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ) := by positivity
  have ht2 : 0 ≤ γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by positivity
  have he1 : γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * c * τ) =
      4 * (γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ)) := by field_simp [hc.ne', hτ.ne']; ring
  have he2 : 6 * γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) =
      6 * (γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ)) := by ring
  linarith

/-- Dimension-scaled zeroth-order one-step strongly convex descent corollary under
`0 < p - 4 * α * γ * d * L / (1 + τ * γ - L * α * γ)`. -/
theorem arcs_lemma9_zo_strict_dim {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ γ α p η μ c : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hμ : 0 < μ) (hc : 0 < c)
    (hden : 0 < 1 + τ * γ - L * α * γ) (h1αp : 0 ≤ 1 - α - p)
    (hp_cond : 0 < p - 4 * α * γ * (d : ℝ) * L / (1 + τ * γ - L * α * γ))
    (xBarPrev xTil : EuclideanSpace ℝ (Fin d))
    {xPrev x : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrev ∈ C) (hx : x ∈ C) :
    γ / α * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        (finiteSumObj f
          (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).2 -
          finiteSumObj f x)) +
      (1 + (1 - c) * τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖x - (arcsInnerStep C D τ γ α p η (arcsZOGrad f μ) xTil i xPrev xBarPrev).1‖ ^ 2) ≤
      γ * (1 - α - p) / α * (finiteSumObj f xBarPrev - finiteSumObj f x) +
        γ * p / α * (finiteSumObj f xTil - finiteSumObj f x) +
        1 / 2 * ‖x - xPrev‖ ^ 2 + η +
        γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * c * τ) +
        6 * γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hx0 : ∀ u : EuclideanSpace ℝ (Fin 0), u = 0 := fun u ↦ by
      ext k; exact Fin.elim0 k
    simp [hx0]; linarith
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hL := hfs.L_pos
    have h4 : 4 * α * γ * L / (1 + τ * γ - L * α * γ) ≤
        4 * α * γ * (d : ℝ) * L / (1 + τ * γ - L * α * γ) := by
      refine div_le_div_of_nonneg_right ?_ hden.le
      nlinarith [mul_nonneg hα0.le (mul_nonneg hγ.le hL.le)]
    exact arcs_lemma9_zo hC hfs hα0 hα1 hγ hη hμ hc hden h1αp (by linarith) xBarPrev xTil
      hxPrev hx

end Lemma9

/-! ### Unified Strongly Convex Parameter Schedules -/

section StronglyConvexSchedules

/-- Elementary power bound `(1 + a) ^ b ≤ 1 + 2 * a * b` for `0 ≤ a` and `a * b ≤ 1`. -/
theorem one_add_pow_le_one_add_two_mul {a : ℝ} {b : ℕ} (ha : 0 ≤ a) (hab : a * (b : ℝ) ≤ 1) :
    (1 + a) ^ b ≤ 1 + 2 * a * (b : ℝ) := by
  have hquad : ∀ k : ℕ, k ≤ b → (1 + a) ^ k ≤ 1 + a * (k : ℝ) + (a * (k : ℝ)) ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : a * (k : ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_of_succ_le hk)) ha).trans hab
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep : (1 + a) ^ (k + 1) ≤ (1 + a * (k : ℝ) + (a * (k : ℝ)) ^ 2) * (1 + a) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right hprev (by linarith)
      have hdiff : 1 + a * ((k + 1 : ℕ) : ℝ) + (a * ((k + 1 : ℕ) : ℝ)) ^ 2 -
          (1 + a * (k : ℝ) + (a * (k : ℝ)) ^ 2) * (1 + a) =
          a ^ 2 + (k : ℝ) * a ^ 2 * (1 - a * (k : ℝ)) := by push_cast; ring
      have hnn : 0 ≤ a ^ 2 + (k : ℝ) * a ^ 2 * (1 - a * (k : ℝ)) := by
        have h1m : 0 ≤ 1 - a * (k : ℝ) := sub_nonneg.2 hk_le
        positivity
      linarith
  have hmain := hquad b le_rfl
  have hx_nn : 0 ≤ a * (b : ℝ) := mul_nonneg ha (Nat.cast_nonneg b)
  nlinarith

/-- First-order strongly convex threshold `ς = 3 * L / (4 * τ)`. -/
def scVarSigmaFO (L τ : ℝ) : ℝ := 3 * L / (4 * τ)

lemma scVarSigmaFO_def (L τ : ℝ) : scVarSigmaFO L τ = 3 * L / (4 * τ) := by rfl

@[simp]
lemma scVarSigmaFO_apply (L τ : ℝ) : scVarSigmaFO L τ = 3 * L / (4 * τ) := by rfl

/-- Zeroth-order strongly convex threshold `ς = 5 * L / (4 * τ)`. -/
def scVarSigmaZO (L τ : ℝ) : ℝ := 5 * L / (4 * τ)

lemma scVarSigmaZO_def (L τ : ℝ) : scVarSigmaZO L τ = 5 * L / (4 * τ) := by rfl

@[simp]
lemma scVarSigmaZO_apply (L τ : ℝ) : scVarSigmaZO L τ = 5 * L / (4 * τ) := by rfl

/-- Epoch inner-loop iteration count `T_s = 2 ^ (s - 1)` for `s ≤ s₀` and
`T_s = 2 ^ (s₀ - 1)` for `s > s₀`. -/
def scArcsT (n s : ℕ) : ℕ :=
  if s ≤ epochThreshold n then 2 ^ (s - 1) else 2 ^ (epochThreshold n - 1)

lemma scArcsT_def (n s : ℕ) :
    scArcsT n s = if s ≤ epochThreshold n then 2 ^ (s - 1) else 2 ^ (epochThreshold n - 1) := by
  rfl

/-- Evaluation of `scArcsT` in the warm-up regime `s ≤ epochThreshold n`. -/
theorem scArcsT_of_le {n s : ℕ} (hs : s ≤ epochThreshold n) : scArcsT n s = 2 ^ (s - 1) := by
  rw [scArcsT_def, ite_eq_left_iff.2 fun h ↦ (h hs).elim]

/-- Evaluation of `scArcsT` in the post-threshold regime `epochThreshold n < s`. -/
theorem scArcsT_of_gt {n s : ℕ} (hs : epochThreshold n < s) :
    scArcsT n s = 2 ^ (epochThreshold n - 1) := by
  rw [scArcsT_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim]

/-- `scArcsT n s` is always at least `1`. -/
theorem scArcsT_pos (n s : ℕ) : 1 ≤ scArcsT n s := by
  rw [scArcsT_def]; split_ifs <;> exact Nat.one_le_two_pow

/-- Upper bound `scArcsT n s ≤ n` for `0 < n` and `epochThreshold n < s`. -/
theorem scArcsT_le_of_gt {n s : ℕ} (hn : 0 < n) (hs : epochThreshold n < s) :
    scArcsT n s ≤ n := by
  rw [scArcsT_of_gt hs]; exact two_pow_epochThreshold_sub_one_le hn

/-- Real lower bound `(n : ℝ) / 2 < (scArcsT n s : ℝ)` for `epochThreshold n < s`. -/
theorem half_lt_scArcsT_of_gt {n s : ℕ} (hs : epochThreshold n < s) :
    (n : ℝ) / 2 < (scArcsT n s : ℝ) := by
  rw [scArcsT_of_gt hs]; simpa using half_lt_two_pow_epochThreshold_sub_one n

/-- Strongly convex momentum parameter `α_s`: equals `1 / 2` for `s ≤ s₀` and
`min √(n / (4 * ς)) (1 / 2)` for `s > s₀`. -/
def scArcsAlpha (n : ℕ) (ς : ℝ) (s : ℕ) : ℝ :=
  if s ≤ epochThreshold n then 1 / 2 else min (Real.sqrt ((n : ℝ) / (4 * ς))) (1 / 2)

lemma scArcsAlpha_def (n : ℕ) (ς : ℝ) (s : ℕ) :
    scArcsAlpha n ς s =
      if s ≤ epochThreshold n then 1 / 2 else min (Real.sqrt ((n : ℝ) / (4 * ς))) (1 / 2) := by
  rfl

/-- `scArcsAlpha n ς s = 1 / 2` in the warm-up phase `s ≤ epochThreshold n`. -/
theorem scArcsAlpha_of_le {n : ℕ} {ς : ℝ} {s : ℕ} (hs : s ≤ epochThreshold n) :
    scArcsAlpha n ς s = 1 / 2 := by
  rw [scArcsAlpha_def, ite_eq_left_iff.2 fun h ↦ (h hs).elim]

/-- `scArcsAlpha n ς s = 1 / 2` in the large-`n` regime `epochThreshold n < s` and `ς ≤ n`. -/
theorem scArcsAlpha_of_gt_ge {n : ℕ} {ς : ℝ} {s : ℕ} (hs : epochThreshold n < s) (hς : 0 < ς)
    (hn : ς ≤ (n : ℝ)) : scArcsAlpha n ς s = 1 / 2 := by
  rw [scArcsAlpha_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim, min_eq_right]
  have hq : (1 / 4 : ℝ) ≤ (n : ℝ) / (4 * ς) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt ((n : ℝ) / (4 * ς)) := Real.sqrt_le_sqrt hq

/-- `scArcsAlpha n ς s = √(n / (4 * ς))` in the small-`n` regime `epochThreshold n < s` and
`n < ς`. -/
theorem scArcsAlpha_of_gt_lt {n : ℕ} {ς : ℝ} {s : ℕ} (hs : epochThreshold n < s) (hς : 0 < ς)
    (hn : (n : ℝ) < ς) : scArcsAlpha n ς s = Real.sqrt ((n : ℝ) / (4 * ς)) := by
  rw [scArcsAlpha_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim, min_eq_left]
  have hq : (n : ℝ) / (4 * ς) ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc Real.sqrt ((n : ℝ) / (4 * ς)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hq
    _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Positivity `0 < scArcsAlpha n ς s` when `0 < n` and `0 < ς`. -/
theorem scArcsAlpha_pos {n : ℕ} (hn : 0 < n) {ς : ℝ} (hς : 0 < ς) (s : ℕ) :
    0 < scArcsAlpha n ς s := by
  rw [scArcsAlpha_def]; split_ifs
  · norm_num
  · exact lt_min (Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 hn) (by positivity))) (by norm_num)

/-- Upper bound `scArcsAlpha n ς s ≤ 1 / 2`. -/
theorem scArcsAlpha_le_half (n : ℕ) (ς : ℝ) (s : ℕ) : scArcsAlpha n ς s ≤ 1 / 2 := by
  rw [scArcsAlpha_def]; split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- First-order geometric weight sequence `Γ_t = (1 + τ * γ) ^ t`. -/
def scGammaSeqFO (γ τ : ℝ) (t : ℕ) : ℝ := (1 + τ * γ) ^ t

lemma scGammaSeqFO_def (γ τ : ℝ) (t : ℕ) : scGammaSeqFO γ τ t = (1 + τ * γ) ^ t := by rfl

@[simp]
lemma scGammaSeqFO_apply (γ τ : ℝ) (t : ℕ) : scGammaSeqFO γ τ t = (1 + τ * γ) ^ t := by rfl

/-- Zeroth-order geometric weight sequence `Γ_t = (1 + τ * γ / 2) ^ t`. -/
def scGammaSeqZO (γ τ : ℝ) (t : ℕ) : ℝ := (1 + τ * γ / 2) ^ t

lemma scGammaSeqZO_def (γ τ : ℝ) (t : ℕ) : scGammaSeqZO γ τ t = (1 + τ * γ / 2) ^ t := by rfl

@[simp]
lemma scGammaSeqZO_apply (γ τ : ℝ) (t : ℕ) : scGammaSeqZO γ τ t = (1 + τ * γ / 2) ^ t := by rfl

/-- Snapshot averaging weight `θ_t = Γ (t - 1) - (1 - α - p) * Γ t` for `t < Ts` and `Γ (t - 1)`
for `t ≥ Ts`. -/
def scTheta (Γ : ℕ → ℝ) (α p : ℝ) (Ts t : ℕ) : ℝ :=
  if t < Ts then Γ (t - 1) - (1 - α - p) * Γ t else Γ (t - 1)

lemma scTheta_def (Γ : ℕ → ℝ) (α p : ℝ) (Ts t : ℕ) :
    scTheta Γ α p Ts t = if t < Ts then Γ (t - 1) - (1 - α - p) * Γ t else Γ (t - 1) := by
  rfl

/-- Evaluation of `scTheta` for `t < Ts`. -/
theorem scTheta_of_lt {Γ : ℕ → ℝ} {α p : ℝ} {Ts t : ℕ} (ht : t < Ts) :
    scTheta Γ α p Ts t = Γ (t - 1) - (1 - α - p) * Γ t := by
  rw [scTheta_def, ite_eq_left_iff.2 fun h ↦ (h ht).elim]

/-- Evaluation of `scTheta` for `Ts ≤ t`. -/
theorem scTheta_of_ge {Γ : ℕ → ℝ} {α p : ℝ} {Ts t : ℕ} (ht : Ts ≤ t) :
    scTheta Γ α p Ts t = Γ (t - 1) := by
  rw [scTheta_def, ite_eq_right_iff.2 fun h ↦ (not_lt.2 ht h).elim]

/-- When `α + p = 1`, `scTheta Γ α p Ts t = Γ (t - 1)` for all `t`. -/
theorem scTheta_of_add_eq_one {Γ : ℕ → ℝ} {α p : ℝ} (h : α + p = 1) (Ts t : ℕ) :
    scTheta Γ α p Ts t = Γ (t - 1) := by
  have h0 : 1 - α - p = 0 := by linarith
  rw [scTheta_def, h0, zero_mul, sub_zero]
  split_ifs <;> rfl

/-- Strongly convex `CondG` duality-gap stopping tolerance `η_{s,t}`. -/
def scEta (n : ℕ) (ς D0 L ΓTs0 : ℝ) (s _t : ℕ) : ℝ :=
  if s ≤ epochThreshold n then D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L)
  else @ite _ (ς ≤ (n : ℝ)) (Classical.propDecidable _)
    ((4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
    ((1 / ΓTs0) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))

lemma scEta_def (n : ℕ) (ς D0 L ΓTs0 : ℝ) (s t : ℕ) :
    scEta n ς D0 L ΓTs0 s t =
      if s ≤ epochThreshold n then D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L)
      else @ite _ (ς ≤ (n : ℝ)) (Classical.propDecidable _)
        ((4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L))
        ((1 / ΓTs0) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)) := by
  rfl

/-- Evaluation of `scEta` for `s ≤ epochThreshold n`. -/
theorem scEta_of_le {n : ℕ} {ς D0 L ΓTs0 : ℝ} {s : ℕ} (hs : s ≤ epochThreshold n) (t : ℕ) :
    scEta n ς D0 L ΓTs0 s t = D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L) := by
  rw [scEta_def, ite_eq_left_iff.2 fun h ↦ (h hs).elim]

/-- Evaluation of `scEta` for `epochThreshold n < s` and `ς ≤ n`. -/
theorem scEta_of_gt_ge {n : ℕ} {ς D0 L ΓTs0 : ℝ} {s : ℕ} (hs : epochThreshold n < s)
    (hn : ς ≤ (n : ℝ)) (t : ℕ) :
    scEta n ς D0 L ΓTs0 s t =
      (4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L) := by
  rw [scEta_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim,
    ite_eq_left_iff.2 fun h ↦ (h hn).elim]

/-- Evaluation of `scEta` for `epochThreshold n < s` and `n < ς`. -/
theorem scEta_of_gt_lt {n : ℕ} {ς D0 L ΓTs0 : ℝ} {s : ℕ} (hs : epochThreshold n < s)
    (hn : (n : ℝ) < ς) (t : ℕ) :
    scEta n ς D0 L ΓTs0 s t =
      (1 / ΓTs0) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L) := by
  rw [scEta_def, ite_eq_right_iff.2 fun h ↦ (not_le.2 hs h).elim,
    ite_eq_right_iff.2 fun h ↦ (not_le.2 hn h).elim]

/-- Nonnegativity of `scEta` when `0 ≤ D0`, `0 ≤ L`, and `0 ≤ ΓTs0`. -/
theorem scEta_nonneg {n : ℕ} {ς D0 L ΓTs0 : ℝ} (hD0 : 0 ≤ D0) (hL : 0 ≤ L) (hΓ : 0 ≤ ΓTs0)
    (s t : ℕ) : 0 ≤ scEta n ς D0 L ΓTs0 s t := by
  rw [scEta_def]; split_ifs <;> positivity

/-- First-order initial potential scale `D_0 = 4 (f(xTil0) - f(xStar)) + 3 L ‖x0 - xStar‖^2`. -/
def scFOD0 {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ) (L : ℝ)
    (x0 xTil0 xStar : E) : ℝ :=
  4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 3 * L * ‖x0 - xStar‖ ^ 2

lemma scFOD0_def {E : Type*} [NormedAddCommGroup E] {n : ℕ} (f : Fin n → E → ℝ) (L : ℝ)
    (x0 xTil0 xStar : E) :
    scFOD0 f L x0 xTil0 xStar =
      4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 3 * L * ‖x0 - xStar‖ ^ 2 := by
  rfl

/-- Nonnegativity of `scFOD0` when `xStar` minimizes `finiteSumObj f` on `C` and `xTil0 ∈ C`. -/
theorem scFOD0_nonneg {E : Type*} [NormedAddCommGroup E] {C : Set E} {n : ℕ}
    {f : Fin n → E → ℝ} {L : ℝ} (hL : 0 ≤ L) {x0 xTil0 xStar : E} (hxTil0 : xTil0 ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) : 0 ≤ scFOD0 f L x0 xTil0 xStar := by
  have hf : 0 ≤ finiteSumObj f xTil0 - finiteSumObj f xStar := sub_nonneg.2 (hmin hxTil0)
  rw [scFOD0_def]; positivity

/-- Zeroth-order initial potential scale
`D_0 = 4 (f(xTil0) - f(xStar)) + 5 L ‖x0 - xStar‖^2`. -/
def scZOD0 {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 5 * L * ‖x0 - xStar‖ ^ 2

lemma scZOD0_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)) :
    scZOD0 f L x0 xTil0 xStar =
      4 * (finiteSumObj f xTil0 - finiteSumObj f xStar) + 5 * L * ‖x0 - xStar‖ ^ 2 := by
  rfl

/-- Nonnegativity of `scZOD0` when `xStar` minimizes `finiteSumObj f` on `C` and `xTil0 ∈ C`. -/
theorem scZOD0_nonneg {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hxTil0 : xTil0 ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) : 0 ≤ scZOD0 f L x0 xTil0 xStar := by
  have hf : 0 ≤ finiteSumObj f xTil0 - finiteSumObj f xStar := sub_nonneg.2 (hmin hxTil0)
  rw [scZOD0_def]; positivity

/-- Unified first-order strongly convex `ARCS` parameter schedule. -/
def stronglyConvexFOSchedule (n : ℕ) (L τ D0 : ℝ) : ArcsSchedule where
  T := scArcsT n
  α := scArcsAlpha n (scVarSigmaFO L τ)
  γ s := 1 / (3 * L * scArcsAlpha n (scVarSigmaFO L τ) s)
  p _ := 1 / 2
  θ s := scTheta
    (scGammaSeqFO (1 / (3 * L * scArcsAlpha n (scVarSigmaFO L τ) s)) τ)
    (scArcsAlpha n (scVarSigmaFO L τ) s) (1 / 2) (scArcsT n s)
  η := scEta n (scVarSigmaFO L τ) D0 L
    (scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
      (2 ^ (epochThreshold n - 1)))

@[simp]
lemma stronglyConvexFOSchedule_T (n : ℕ) (L τ D0 : ℝ) :
    (stronglyConvexFOSchedule n L τ D0).T = scArcsT n := by rfl

@[simp]
lemma stronglyConvexFOSchedule_α (n : ℕ) (L τ D0 : ℝ) :
    (stronglyConvexFOSchedule n L τ D0).α = scArcsAlpha n (scVarSigmaFO L τ) := by rfl

@[simp]
lemma stronglyConvexFOSchedule_γ (n : ℕ) (L τ D0 : ℝ) (s : ℕ) :
    (stronglyConvexFOSchedule n L τ D0).γ s =
      1 / (3 * L * scArcsAlpha n (scVarSigmaFO L τ) s) := by rfl

@[simp]
lemma stronglyConvexFOSchedule_p (n : ℕ) (L τ D0 : ℝ) (s : ℕ) :
    (stronglyConvexFOSchedule n L τ D0).p s = 1 / 2 := by rfl

@[simp]
lemma stronglyConvexFOSchedule_θ (n : ℕ) (L τ D0 : ℝ) (s t : ℕ) :
    (stronglyConvexFOSchedule n L τ D0).θ s t =
      scTheta (scGammaSeqFO (1 / (3 * L * scArcsAlpha n (scVarSigmaFO L τ) s)) τ)
        (scArcsAlpha n (scVarSigmaFO L τ) s) (1 / 2) (scArcsT n s) t := by rfl

@[simp]
lemma stronglyConvexFOSchedule_η (n : ℕ) (L τ D0 : ℝ) :
    (stronglyConvexFOSchedule n L τ D0).η =
      scEta n (scVarSigmaFO L τ) D0 L
        (scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
          (2 ^ (epochThreshold n - 1))) := by rfl

/-- Unified zeroth-order strongly convex `ARCS` parameter schedule. -/
def stronglyConvexZOSchedule (n : ℕ) (L τ D0 : ℝ) : ArcsSchedule where
  T := scArcsT n
  α := scArcsAlpha n (scVarSigmaZO L τ)
  γ s := 1 / (5 * L * scArcsAlpha n (scVarSigmaZO L τ) s)
  p _ := 1 / 2
  θ s := scTheta
    (scGammaSeqZO (1 / (5 * L * scArcsAlpha n (scVarSigmaZO L τ) s)) τ)
    (scArcsAlpha n (scVarSigmaZO L τ) s) (1 / 2) (scArcsT n s)
  η := scEta n (scVarSigmaZO L τ) D0 L
    (scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
      (2 ^ (epochThreshold n - 1)))

@[simp]
lemma stronglyConvexZOSchedule_T (n : ℕ) (L τ D0 : ℝ) :
    (stronglyConvexZOSchedule n L τ D0).T = scArcsT n := by rfl

@[simp]
lemma stronglyConvexZOSchedule_α (n : ℕ) (L τ D0 : ℝ) :
    (stronglyConvexZOSchedule n L τ D0).α = scArcsAlpha n (scVarSigmaZO L τ) := by rfl

@[simp]
lemma stronglyConvexZOSchedule_γ (n : ℕ) (L τ D0 : ℝ) (s : ℕ) :
    (stronglyConvexZOSchedule n L τ D0).γ s =
      1 / (5 * L * scArcsAlpha n (scVarSigmaZO L τ) s) := by rfl

@[simp]
lemma stronglyConvexZOSchedule_p (n : ℕ) (L τ D0 : ℝ) (s : ℕ) :
    (stronglyConvexZOSchedule n L τ D0).p s = 1 / 2 := by rfl

@[simp]
lemma stronglyConvexZOSchedule_θ (n : ℕ) (L τ D0 : ℝ) (s t : ℕ) :
    (stronglyConvexZOSchedule n L τ D0).θ s t =
      scTheta (scGammaSeqZO (1 / (5 * L * scArcsAlpha n (scVarSigmaZO L τ) s)) τ)
        (scArcsAlpha n (scVarSigmaZO L τ) s) (1 / 2) (scArcsT n s) t := by rfl

@[simp]
lemma stronglyConvexZOSchedule_η (n : ℕ) (L τ D0 : ℝ) :
    (stronglyConvexZOSchedule n L τ D0).η =
      scEta n (scVarSigmaZO L τ) D0 L
        (scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
          (2 ^ (epochThreshold n - 1))) := by rfl

/-- Feasibility and parameter admissibility for `stronglyConvexFOSchedule` whenever `0 < n`,
`0 < L`, `0 < τ`, and `0 ≤ D0`. -/
theorem stronglyConvexFOSchedule_valid {n : ℕ} (hn : 0 < n) {L τ D0 : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hD0 : 0 ≤ D0) (s : ℕ) :
    let sched := stronglyConvexFOSchedule n L τ D0
    1 ≤ sched.T s ∧ 0 < sched.α s ∧ sched.α s ≤ 1 / 2 ∧ 0 < sched.γ s ∧
      sched.p s = 1 / 2 ∧ 0 < 1 + τ * sched.γ s - L * sched.α s * sched.γ s ∧
      0 ≤ 1 - sched.α s - sched.p s ∧
      0 < sched.p s -
        L * sched.α s * sched.γ s / (1 + τ * sched.γ s - L * sched.α s * sched.γ s) ∧
      (∀ t : ℕ, 0 ≤ sched.η s t) ∧
      (∀ t : ℕ, 0 < sched.θ s t) ∧
      0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t := by
  dsimp only
  set ς : ℝ := scVarSigmaFO L τ
  have hς : 0 < ς := by dsimp [ς, scVarSigmaFO]; positivity
  have hT : 1 ≤ scArcsT n s := scArcsT_pos n s
  have hα_pos : 0 < scArcsAlpha n ς s := scArcsAlpha_pos hn hς s
  have hα_half : scArcsAlpha n ς s ≤ 1 / 2 := scArcsAlpha_le_half n ς s
  have hγ_pos : 0 < 1 / (3 * L * scArcsAlpha n ς s) :=
    div_pos one_pos (mul_pos (mul_pos (by norm_num) hL) hα_pos)
  have hLαγ : L * scArcsAlpha n ς s * (1 / (3 * L * scArcsAlpha n ς s)) = 1 / 3 := by
    field_simp [hL.ne', hα_pos.ne']
  have hden : 0 < 1 + τ * (1 / (3 * L * scArcsAlpha n ς s)) -
      L * scArcsAlpha n ς s * (1 / (3 * L * scArcsAlpha n ς s)) := by
    rw [hLαγ]
    have h1 : 0 < τ * (1 / (3 * L * scArcsAlpha n ς s)) := mul_pos hτ hγ_pos
    linarith
  have hp_cond : 0 < (1 / 2 : ℝ) -
      L * scArcsAlpha n ς s * (1 / (3 * L * scArcsAlpha n ς s)) /
        (1 + τ * (1 / (3 * L * scArcsAlpha n ς s)) -
          L * scArcsAlpha n ς s * (1 / (3 * L * scArcsAlpha n ς s))) := by
    rw [hLαγ]
    have hgt : (2 / 3 : ℝ) < 2 / 3 + τ * (1 / (3 * L * scArcsAlpha n ς s)) := by
      have : 0 < τ * (1 / (3 * L * scArcsAlpha n ς s)) := mul_pos hτ hγ_pos
      linarith
    have hdiv : (1 / 3 : ℝ) / (1 + τ * (1 / (3 * L * scArcsAlpha n ς s)) - 1 / 3) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hη : ∀ t : ℕ, 0 ≤ scEta n ς D0 L
      (scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * ς)))) τ (2 ^ (epochThreshold n - 1)))
      s t := by
    intro t
    refine scEta_nonneg hD0 hL.le ?_ s t
    rw [scGammaSeqFO_apply]; exact pow_nonneg (by positivity) _
  have hθ_pos : ∀ t : ℕ, 0 < scTheta (scGammaSeqFO (1 / (3 * L * scArcsAlpha n ς s)) τ)
      (scArcsAlpha n ς s) (1 / 2) (scArcsT n s) t := by
    intro t
    set α : ℝ := scArcsAlpha n ς s
    set γ : ℝ := 1 / (3 * L * α)
    have hΓ_pos : ∀ r : ℕ, 0 < scGammaSeqFO γ τ r := fun r ↦ by
      rw [scGammaSeqFO_apply]; positivity
    rw [scTheta_def]
    split_ifs
    · by_cases hαeq : α = 1 / 2
      · rw [hαeq]; ring_nf; exact hΓ_pos (t - 1)
      · have hs : epochThreshold n < s := lt_of_not_ge fun h ↦ hαeq (scArcsAlpha_of_le h)
        have hnς : (n : ℝ) < ς := lt_of_not_ge fun h ↦ hαeq (scArcsAlpha_of_gt_ge hs hς h)
        have hα_val : α = Real.sqrt ((n : ℝ) / (4 * ς)) := scArcsAlpha_of_gt_lt hs hς hnς
        have hα2 : α ^ 2 = (n : ℝ) * τ / (3 * L) := by
          rw [hα_val, Real.sq_sqrt (by positivity)]
          dsimp only [ς, scVarSigmaFO]
          field_simp [hτ.ne', hL.ne']
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
        have hτγ : τ * γ = α / (n : ℝ) := by
          calc τ * γ = (n : ℝ) * τ / (3 * L) / ((n : ℝ) * α) := by
                dsimp only [γ]; field_simp [hn_ne, hL.ne', hα_pos.ne']
            _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα2]
            _ = α / (n : ℝ) := by field_simp [hn_ne, hα_pos.ne']
        have hτγ_le : τ * γ ≤ 1 / 2 := by
          rw [hτγ]
          exact (div_le_self hα_pos.le (by exact_mod_cast (by omega : 1 ≤ n) :
            (1 : ℝ) ≤ (n : ℝ))).trans hα_half
        rcases t with _ | t
        · simp only [Nat.zero_sub, scGammaSeqFO_apply, pow_zero, mul_one]
          linarith
        · have hΓ_succ : scGammaSeqFO γ τ (t + 1) = scGammaSeqFO γ τ t * (1 + τ * γ) := by
            rw [scGammaSeqFO_apply, scGammaSeqFO_apply, pow_succ]
          rw [Nat.add_sub_cancel, hΓ_succ]
          have hfactor : 0 < 1 - (1 - α - 1 / 2) * (1 + τ * γ) := by
            have h1 : (1 - α - 1 / 2) * (1 + τ * γ) ≤ (1 / 2) * (3 / 2) :=
              mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
            linarith
          have heq : scGammaSeqFO γ τ t - (1 - α - 1 / 2) * (scGammaSeqFO γ τ t * (1 + τ * γ)) =
              scGammaSeqFO γ τ t * (1 - (1 - α - 1 / 2) * (1 + τ * γ)) := by ring
          rw [heq]
          exact mul_pos (hΓ_pos t) hfactor
    · exact hΓ_pos (t - 1)
  have hθ_sum : 0 < ∑ t ∈ Finset.Icc 1 (scArcsT n s),
      scTheta (scGammaSeqFO (1 / (3 * L * scArcsAlpha n ς s)) τ)
        (scArcsAlpha n ς s) (1 / 2) (scArcsT n s) t :=
    Finset.sum_pos (fun t _ ↦ hθ_pos t) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
  simp only [stronglyConvexFOSchedule_T, stronglyConvexFOSchedule_α, stronglyConvexFOSchedule_γ,
    stronglyConvexFOSchedule_p, stronglyConvexFOSchedule_θ, stronglyConvexFOSchedule_η]
  exact ⟨hT, hα_pos, hα_half, hγ_pos, trivial, hden, by linarith, hp_cond, hη, hθ_pos, hθ_sum⟩

/-- Feasibility and parameter admissibility for `stronglyConvexZOSchedule` whenever `0 < n`,
`0 < L`, `0 < τ`, and `0 ≤ D0`. -/
theorem stronglyConvexZOSchedule_valid {n : ℕ} (hn : 0 < n) {L τ D0 : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hD0 : 0 ≤ D0) (s : ℕ) :
    let sched := stronglyConvexZOSchedule n L τ D0
    1 ≤ sched.T s ∧ 0 < sched.α s ∧ sched.α s ≤ 1 / 2 ∧ 0 < sched.γ s ∧
      sched.p s = 1 / 2 ∧ 0 < 1 + τ * sched.γ s - L * sched.α s * sched.γ s ∧
      0 ≤ 1 - sched.α s - sched.p s ∧
      0 < sched.p s -
        2 * sched.α s * sched.γ s * L / (1 + τ * sched.γ s - L * sched.α s * sched.γ s) ∧
      (∀ t : ℕ, 0 ≤ sched.η s t) ∧
      (∀ t : ℕ, 0 < sched.θ s t) ∧
      0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t := by
  dsimp only
  set ς : ℝ := scVarSigmaZO L τ
  have hς : 0 < ς := by dsimp [ς, scVarSigmaZO]; positivity
  have hT : 1 ≤ scArcsT n s := scArcsT_pos n s
  have hα_pos : 0 < scArcsAlpha n ς s := scArcsAlpha_pos hn hς s
  have hα_half : scArcsAlpha n ς s ≤ 1 / 2 := scArcsAlpha_le_half n ς s
  have hγ_pos : 0 < 1 / (5 * L * scArcsAlpha n ς s) :=
    div_pos one_pos (mul_pos (mul_pos (by norm_num) hL) hα_pos)
  have hLαγ : L * scArcsAlpha n ς s * (1 / (5 * L * scArcsAlpha n ς s)) = 1 / 5 := by
    field_simp [hL.ne', hα_pos.ne']
  have hden : 0 < 1 + τ * (1 / (5 * L * scArcsAlpha n ς s)) -
      L * scArcsAlpha n ς s * (1 / (5 * L * scArcsAlpha n ς s)) := by
    rw [hLαγ]
    have h1 : 0 < τ * (1 / (5 * L * scArcsAlpha n ς s)) := mul_pos hτ hγ_pos
    linarith
  have hp_cond : 0 < (1 / 2 : ℝ) -
      2 * scArcsAlpha n ς s * (1 / (5 * L * scArcsAlpha n ς s)) * L /
        (1 + τ * (1 / (5 * L * scArcsAlpha n ς s)) -
          L * scArcsAlpha n ς s * (1 / (5 * L * scArcsAlpha n ς s))) := by
    have h2 : 2 * scArcsAlpha n ς s * (1 / (5 * L * scArcsAlpha n ς s)) * L = 2 / 5 := by
      field_simp [hL.ne', hα_pos.ne']
    rw [h2, hLαγ]
    have hgt : (4 / 5 : ℝ) < 1 + τ * (1 / (5 * L * scArcsAlpha n ς s)) - 1 / 5 := by
      have : 0 < τ * (1 / (5 * L * scArcsAlpha n ς s)) := mul_pos hτ hγ_pos
      linarith
    have hdiv : (2 / 5 : ℝ) / (1 + τ * (1 / (5 * L * scArcsAlpha n ς s)) - 1 / 5) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have hη : ∀ t : ℕ, 0 ≤ scEta n ς D0 L
      (scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * ς)))) τ (2 ^ (epochThreshold n - 1)))
      s t := by
    intro t
    refine scEta_nonneg hD0 hL.le ?_ s t
    rw [scGammaSeqZO_apply]; exact pow_nonneg (by positivity) _
  have hθ_pos : ∀ t : ℕ, 0 < scTheta (scGammaSeqZO (1 / (5 * L * scArcsAlpha n ς s)) τ)
      (scArcsAlpha n ς s) (1 / 2) (scArcsT n s) t := by
    intro t
    set α : ℝ := scArcsAlpha n ς s
    set γ : ℝ := 1 / (5 * L * α)
    have hΓ_pos : ∀ r : ℕ, 0 < scGammaSeqZO γ τ r := fun r ↦ by
      rw [scGammaSeqZO_apply]; positivity
    rw [scTheta_def]
    split_ifs
    · by_cases hαeq : α = 1 / 2
      · rw [hαeq]; ring_nf; exact hΓ_pos (t - 1)
      · have hs : epochThreshold n < s := lt_of_not_ge fun h ↦ hαeq (scArcsAlpha_of_le h)
        have hnς : (n : ℝ) < ς := lt_of_not_ge fun h ↦ hαeq (scArcsAlpha_of_gt_ge hs hς h)
        have hα_val : α = Real.sqrt ((n : ℝ) / (4 * ς)) := scArcsAlpha_of_gt_lt hs hς hnς
        have hα2 : α ^ 2 = (n : ℝ) * τ / (5 * L) := by
          rw [hα_val, Real.sq_sqrt (by positivity)]
          dsimp only [ς, scVarSigmaZO]
          field_simp [hτ.ne', hL.ne']
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
        have hτγ : τ * γ = α / (n : ℝ) := by
          calc τ * γ = (n : ℝ) * τ / (5 * L) / ((n : ℝ) * α) := by
                dsimp only [γ]; field_simp [hn_ne, hL.ne', hα_pos.ne']
            _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα2]
            _ = α / (n : ℝ) := by field_simp [hn_ne, hα_pos.ne']
        have hτγ_le : τ * γ / 2 ≤ 1 / 4 := by
          rw [hτγ]
          have hdiv := (div_le_self hα_pos.le (by exact_mod_cast (by omega : 1 ≤ n) :
            (1 : ℝ) ≤ (n : ℝ))).trans hα_half
          linarith
        rcases t with _ | t
        · simp only [Nat.zero_sub, scGammaSeqZO_apply, pow_zero, mul_one]
          linarith
        · have hΓ_succ : scGammaSeqZO γ τ (t + 1) = scGammaSeqZO γ τ t * (1 + τ * γ / 2) := by
            rw [scGammaSeqZO_apply, scGammaSeqZO_apply, pow_succ]
          rw [Nat.add_sub_cancel, hΓ_succ]
          have hfactor : 0 < 1 - (1 - α - 1 / 2) * (1 + τ * γ / 2) := by
            have h1 : (1 - α - 1 / 2) * (1 + τ * γ / 2) ≤ (1 / 2) * (5 / 4) :=
              mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
            linarith
          have heq :
              scGammaSeqZO γ τ t - (1 - α - 1 / 2) * (scGammaSeqZO γ τ t * (1 + τ * γ / 2)) =
                scGammaSeqZO γ τ t * (1 - (1 - α - 1 / 2) * (1 + τ * γ / 2)) := by ring
          rw [heq]
          exact mul_pos (hΓ_pos t) hfactor
    · exact hΓ_pos (t - 1)
  have hθ_sum : 0 < ∑ t ∈ Finset.Icc 1 (scArcsT n s),
      scTheta (scGammaSeqZO (1 / (5 * L * scArcsAlpha n ς s)) τ)
        (scArcsAlpha n ς s) (1 / 2) (scArcsT n s) t :=
    Finset.sum_pos (fun t _ ↦ hθ_pos t) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
  simp only [stronglyConvexZOSchedule_T, stronglyConvexZOSchedule_α, stronglyConvexZOSchedule_γ,
    stronglyConvexZOSchedule_p, stronglyConvexZOSchedule_θ, stronglyConvexZOSchedule_η]
  exact ⟨hT, hα_pos, hα_half, hγ_pos, trivial, hden, by linarith, hp_cond, hη, hθ_pos, hθ_sum⟩

end StronglyConvexSchedules

end Papers.arxiv_2109_08858
