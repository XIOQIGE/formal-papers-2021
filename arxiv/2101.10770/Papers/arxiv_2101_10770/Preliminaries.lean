module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabil Mlaiki, Nihal Özgür, and Nihal Taş,
   "New fixed-circle results related to $F_{c}$-contractive and $F_{c}$-expanding mappings on
   metric spaces", arXiv:2101.10770 (v1), https://arxiv.org/abs/2101.10770. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2101_10770.Defs
public import PaperLib.Topology.FixedPoint.FixedCircle
public import Mathlib.Analysis.Complex.Basic

/-!
# Fixed-Circle Preliminaries and Metric Space Example (`arXiv:2101.10770`, Section 1)

Formalization of the introductory fixed-circle material from Mlaiki–Özgür–Taş
(`Fixed_disc_first.tex`, Section 1, lines 91–269,
`arXiv:2101.10770v1`), building on `Function.IsFixedCircle` and `Function.IsFixedDisc` from
`PaperLib.Topology.FixedPoint.FixedCircle` and reusing `AbsAddComplex` and `phiRadius` from
`Papers.arxiv_2101_10770.Defs`.

## Main declarations

- `Papers.arxiv_2101_10770.introMapF1`, `Papers.arxiv_2101_10770.introMapF1_def`,
  `Papers.arxiv_2101_10770.introMapF1_of_nonpos_nonneg`,
  `Papers.arxiv_2101_10770.introMapF1_of_nonneg_nonpos`,
  `Papers.arxiv_2101_10770.introMapF1_of_pos_pos`,
  `Papers.arxiv_2101_10770.introMapF1_of_neg_neg`,
  `Papers.arxiv_2101_10770.isFixedCircle_introMapF1`,
  `Papers.arxiv_2101_10770.introMapF1_ne_id`: piecewise self-mapping on `AbsAddComplex` fixing
  the unit circle $C_{0, 1}$ while differing from the identity map.
- `Papers.arxiv_2101_10770.isFixedCircle_of_dist_le_sub`,
  `Papers.arxiv_2101_10770.isFixedCircle_of_dist_le_add_sub`,
  `Papers.arxiv_2101_10770.isFixedCircle_of_dist_le_sub_of_mul`: foundational fixed-circle
  criteria on metric spaces using radial displacement inequalities on `Metric.sphere u₀ ρ`.
- `Papers.arxiv_2101_10770.isFixedCircle_of_phiRadius`: sphere-preserving expansive
  fixed-circle criterion using `phiRadius`.

## Source correspondence

- `Fixed_disc_first.tex` (`arXiv:2101.10770v1`, Section 1, lines 91–269):
  - Fixed circle $C_{u_0, \rho}$ and fixed disc $D_{u_0, \rho}$ (lines 106–111):
    `Function.IsFixedCircle`, `Function.IsFixedDisc` (imported from
    `PaperLib.Topology.FixedPoint.FixedCircle`).
  - Eq. (1.1) (lines 118–131): `Papers.arxiv_2101_10770.AbsAddComplex`,
    `Papers.arxiv_2101_10770.absAddComplex_norm_eq`,
    `Papers.arxiv_2101_10770.absAddComplex_dist_eq` (imported from
    `Papers.arxiv_2101_10770.Defs`).
  - Piecewise self-mapping $f_1$ fixing $C_{0, 1}$ (lines 132–147):
    `introMapF1`, `isFixedCircle_introMapF1`, `introMapF1_ne_id`.
  - Theorem 1.1 and Eq. (1.2) (lines 170–187): `isFixedCircle_of_dist_le_sub`.
  - Theorem 1.2 (lines 189–201): `isFixedCircle_of_dist_le_add_sub`.
  - Theorem 1.3 (lines 203–215): `isFixedCircle_of_dist_le_sub_of_mul`.
  - Theorem 1.4 and Eq. (1.3) (lines 217–256):
    `Papers.arxiv_2101_10770.phiRadius` (imported from `Papers.arxiv_2101_10770.Defs`) and
    `isFixedCircle_of_phiRadius`.
-/

namespace Papers.arxiv_2101_10770

public section

/-- Piecewise self-mapping on `AbsAddComplex` that fixes the second and fourth quadrants
(including the coordinate axes) pointwise and reflects across the antidiagonals
$x + y = \pm \tfrac{1}{2}$ in the open first and third quadrants. -/
@[expose]
noncomputable def introMapF1 (z : AbsAddComplex) : AbsAddComplex :=
  if (z.toComplex.re ≤ 0 ∧ 0 ≤ z.toComplex.im) ∨
      (0 ≤ z.toComplex.re ∧ z.toComplex.im ≤ 0) then
    z
  else if 0 < z.toComplex.re ∧ 0 < z.toComplex.im then
    ⟨(-z.toComplex.im + 1 / 2) + (-z.toComplex.re + 1 / 2) * Complex.I⟩
  else
    ⟨(-z.toComplex.im - 1 / 2) + (-z.toComplex.re - 1 / 2) * Complex.I⟩

/-- Defining equation for `introMapF1`. -/
lemma introMapF1_def (z : AbsAddComplex) :
    introMapF1 z =
      if (z.toComplex.re ≤ 0 ∧ 0 ≤ z.toComplex.im) ∨
          (0 ≤ z.toComplex.re ∧ z.toComplex.im ≤ 0) then
        z
      else if 0 < z.toComplex.re ∧ 0 < z.toComplex.im then
        ⟨(-z.toComplex.im + 1 / 2) + (-z.toComplex.re + 1 / 2) * Complex.I⟩
      else
        ⟨(-z.toComplex.im - 1 / 2) + (-z.toComplex.re - 1 / 2) * Complex.I⟩ := rfl

@[simp, grind =]
lemma introMapF1_of_nonpos_nonneg {z : AbsAddComplex} (hx : z.toComplex.re ≤ 0)
    (hy : 0 ≤ z.toComplex.im) : introMapF1 z = z := by
  rw [introMapF1_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hx, hy⟩) h]

@[simp, grind =]
lemma introMapF1_of_nonneg_nonpos {z : AbsAddComplex} (hx : 0 ≤ z.toComplex.re)
    (hy : z.toComplex.im ≤ 0) : introMapF1 z = z := by
  rw [introMapF1_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hx, hy⟩) h]

@[simp, grind =]
lemma introMapF1_of_pos_pos {z : AbsAddComplex} (hx : 0 < z.toComplex.re)
    (hy : 0 < z.toComplex.im) :
    introMapF1 z = ⟨(-z.toComplex.im + 1 / 2) + (-z.toComplex.re + 1 / 2) * Complex.I⟩ := by
  have hnot : ¬ ((z.toComplex.re ≤ 0 ∧ 0 ≤ z.toComplex.im) ∨
      (0 ≤ z.toComplex.re ∧ z.toComplex.im ≤ 0)) := by
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
  rw [introMapF1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx, hy⟩ h]

@[simp, grind =]
lemma introMapF1_of_neg_neg {z : AbsAddComplex} (hx : z.toComplex.re < 0)
    (hy : z.toComplex.im < 0) :
    introMapF1 z = ⟨(-z.toComplex.im - 1 / 2) + (-z.toComplex.re - 1 / 2) * Complex.I⟩ := by
  have hnot1 : ¬ ((z.toComplex.re ≤ 0 ∧ 0 ≤ z.toComplex.im) ∨
      (0 ≤ z.toComplex.re ∧ z.toComplex.im ≤ 0)) := by
    rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> linarith
  have hnot2 : ¬ (0 < z.toComplex.re ∧ 0 < z.toComplex.im) := by
    rintro ⟨h1, _⟩; linarith
  rw [introMapF1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]

/-- The self-mapping `introMapF1` fixes the unit circle `Metric.sphere (0 : AbsAddComplex) 1`. -/
theorem isFixedCircle_introMapF1 : Function.IsFixedCircle introMapF1 0 1 := by
  rw [Function.isFixedCircle_iff]
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right, absAddComplex_norm_eq] at hz
  rcases le_or_gt z.toComplex.re 0 with hx | hx <;>
    rcases le_or_gt z.toComplex.im 0 with hy | hy
  · rcases eq_or_lt_of_le hx with hx0 | hxlt
    · exact introMapF1_of_nonneg_nonpos hx0.symm.le hy
    · rcases eq_or_lt_of_le hy with hy0 | hylt
      · exact introMapF1_of_nonpos_nonneg hx hy0.symm.le
      · rw [introMapF1_of_neg_neg hxlt hylt]
        have hsum : z.toComplex.re + z.toComplex.im = -1 / 2 := by
          rw [abs_of_neg hxlt, abs_of_neg hylt, abs_of_neg (by linarith)] at hz
          linarith
        apply AbsAddComplex.ext
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
            mul_one, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
            Complex.div_ofNat_re, Complex.one_re, Complex.sub_im, Complex.neg_im,
            Complex.ofReal_im, Complex.div_ofNat_im, Complex.one_im, neg_zero, zero_div,
            sub_zero, add_zero]
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one,
            mul_zero, add_zero, Complex.sub_im, Complex.neg_im, Complex.ofReal_im,
            Complex.div_ofNat_im, Complex.one_im, neg_zero, zero_div, sub_zero, zero_add,
            Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.div_ofNat_re,
            Complex.one_re]
          linarith
  · exact introMapF1_of_nonpos_nonneg hx hy.le
  · exact introMapF1_of_nonneg_nonpos hx.le hy
  · rw [introMapF1_of_pos_pos hx hy]
    have hsum : z.toComplex.re + z.toComplex.im = 1 / 2 := by
      rw [abs_of_pos hx, abs_of_pos hy, abs_of_pos (by linarith)] at hz
      linarith
    apply AbsAddComplex.ext
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
        mul_one, zero_sub, Complex.neg_re, Complex.ofReal_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
        Complex.div_ofNat_im, Complex.one_im, neg_zero, zero_div, add_zero]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re, mul_one,
        mul_zero, add_zero, Complex.neg_im, Complex.ofReal_im, Complex.div_ofNat_im,
        Complex.one_im, neg_zero, zero_div, zero_add, Complex.add_re, Complex.neg_re,
        Complex.ofReal_re, Complex.div_ofNat_re, Complex.one_re]
      linarith

/-- The self-mapping `introMapF1` is distinct from the identity map on `AbsAddComplex`. -/
theorem introMapF1_ne_id : introMapF1 ≠ id := by
  intro heq
  let z : AbsAddComplex := ⟨1 + Complex.I⟩
  have hzre : z.toComplex.re = 1 := by simp [z]
  have hzim : z.toComplex.im = 1 := by simp [z]
  have hval := congrArg (fun g : AbsAddComplex → AbsAddComplex ↦ (g z).toComplex.re) heq
  rw [introMapF1_of_pos_pos (by linarith) (by linarith)] at hval
  simp [z] at hval
  linarith

/-- Fixed-circle theorem on a metric space: if $d(u, fu) \le d(u, u_0) - d(fu, u_0)$ and
$\rho \le d(fu, u_0)$ for every $u \in \mathrm{sphere}(u_0, \rho)$, then
$\mathrm{sphere}(u_0, \rho)$ is a fixed circle of $f$. -/
theorem isFixedCircle_of_dist_le_sub {X : Type*} [MetricSpace X] (f : X → X) (u₀ : X) (ρ : ℝ)
    (h1 : ∀ u ∈ Metric.sphere u₀ ρ, dist u (f u) ≤ dist u u₀ - dist (f u) u₀)
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, ρ ≤ dist (f u) u₀) :
    Function.IsFixedCircle f u₀ ρ := by
  rw [Function.isFixedCircle_iff]
  intro u hu
  have hle : dist u (f u) ≤ 0 := by
    have h1' := h1 u hu
    have h2' := h2 u hu
    rw [Metric.mem_sphere.mp hu] at h1'
    linarith
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Fixed-circle theorem on a metric space: if $d(u, fu) \le d(u, u_0) + d(fu, u_0) - 2\rho$ and
$d(fu, u_0) \le \rho$ for every $u \in \mathrm{sphere}(u_0, \rho)$, then
$\mathrm{sphere}(u_0, \rho)$ is a fixed circle of $f$. -/
theorem isFixedCircle_of_dist_le_add_sub {X : Type*} [MetricSpace X] (f : X → X) (u₀ : X) (ρ : ℝ)
    (h1 : ∀ u ∈ Metric.sphere u₀ ρ, dist u (f u) ≤ dist u u₀ + dist (f u) u₀ - 2 * ρ)
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, dist (f u) u₀ ≤ ρ) :
    Function.IsFixedCircle f u₀ ρ := by
  rw [Function.isFixedCircle_iff]
  intro u hu
  have hle : dist u (f u) ≤ 0 := by
    have h1' := h1 u hu
    have h2' := h2 u hu
    rw [Metric.mem_sphere.mp hu] at h1'
    linarith
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Fixed-circle theorem on a metric space with parameter $h \in [0, 1)$: if
$d(u, fu) \le d(u, u_0) - d(fu, u_0)$ and $\rho \le h\,d(u, fu) + d(fu, u_0)$ for every
$u \in \mathrm{sphere}(u_0, \rho)$, then $\mathrm{sphere}(u_0, \rho)$ is a fixed circle of $f$.
-/
theorem isFixedCircle_of_dist_le_sub_of_mul {X : Type*} [MetricSpace X] (f : X → X) (u₀ : X)
    (ρ : ℝ) {h : ℝ} (hh : h ∈ Set.Ico 0 1)
    (h1 : ∀ u ∈ Metric.sphere u₀ ρ, dist u (f u) ≤ dist u u₀ - dist (f u) u₀)
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, ρ ≤ h * dist u (f u) + dist (f u) u₀) :
    Function.IsFixedCircle f u₀ ρ := by
  rw [Function.isFixedCircle_iff]
  intro u hu
  have hpos : 0 < 1 - h := sub_pos.mpr hh.2
  have hmul : (1 - h) * dist u (f u) ≤ 0 := by
    have h1' := h1 u hu
    have h2' := h2 u hu
    rw [Metric.mem_sphere.mp hu] at h1'
    linarith
  have hle : dist u (f u) ≤ 0 := nonpos_of_mul_nonpos_right hmul hpos
  exact (dist_eq_zero.mp (le_antisymm hle dist_nonneg)).symm

/-- Fixed-circle theorem on a metric space: if $f$ maps $\mathrm{sphere}(u_0, \rho)$ into itself,
satisfies $\rho < d(fu, fv)$ for distinct $u, v \in \mathrm{sphere}(u_0, \rho)$, and satisfies
$d(fu, fv) \le d(u, v) - \varphi_\rho(d(u, fu))$ for all $u, v \in \mathrm{sphere}(u_0, \rho)$,
then $\mathrm{sphere}(u_0, \rho)$ is a fixed circle of $f$. -/
theorem isFixedCircle_of_phiRadius {X : Type*} [MetricSpace X] (f : X → X) (u₀ : X) (ρ : ℝ)
    (h1 : ∀ u ∈ Metric.sphere u₀ ρ, dist (f u) u₀ = ρ)
    (h2 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ, u ≠ v → ρ < dist (f u) (f v))
    (h3 : ∀ u ∈ Metric.sphere u₀ ρ, ∀ v ∈ Metric.sphere u₀ ρ,
      dist (f u) (f v) ≤ dist u v - phiRadius ρ (dist u (f u))) :
    Function.IsFixedCircle f u₀ ρ := by
  rw [Function.isFixedCircle_iff]
  intro u hu
  by_contra hne
  have hfu : f u ∈ Metric.sphere u₀ ρ := Metric.mem_sphere.mpr (h1 u hu)
  have hlt : ρ < dist (f u) (f (f u)) := h2 u hu (f u) hfu (Ne.symm hne)
  have hpos : 0 < dist u (f u) := dist_pos.mpr (Ne.symm hne)
  have hle : dist (f u) (f (f u)) ≤ dist u (f u) - phiRadius ρ (dist u (f u)) :=
    h3 u hu (f u) hfu
  rw [phiRadius_pos hpos] at hle
  linarith

end

end Papers.arxiv_2101_10770
