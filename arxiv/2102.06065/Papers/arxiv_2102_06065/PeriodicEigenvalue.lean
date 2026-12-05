module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Normed.KreinRutman.Theorem
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Periodic Sturm–Liouville Principal Eigenpair, Picone Inequality, and 1D Sobolev Bounds

Establishes three analytic tools for `-φ'' - V φ = λ φ` on `[-a, a]` with periodic boundary
conditions `φ(-a) = φ(a) = 1`, `φ'(-a) = φ'(a)`, and `φ > 0`:
1. 1D Sobolev endpoint trace bounds on `[p, p + 1]`.
2. Picone's Rayleigh identity, `C¹` variational inequality, and `[a / 2, a]` tent-function bound.
3. Existence of the `C²` positive periodic principal eigenpair via the periodic resolvent
   `(-d²/dx² + q)⁻¹`, globally Lipschitz ODE flows, Arzelà–Ascoli, an exponential barrier, and
   Amann's strongly positive Krein–Rutman theorem.

## Main declarations

- `sq_le_two_mul_integral_sq_add_deriv_sq_left`,
  `sq_le_two_mul_integral_sq_add_deriv_sq_right`
- `picone_rayleigh_eq_self`, `picone_rayleigh_le_of_c1`
- `tentFun`, `tentFun_def`, `tentFun_of_mem_left`,
  `tentFun_of_mem_right`, `tentFun_nonneg`,
  `tentFun_sq_nonneg`, `continuousOn_tentFun`,
  `integral_tentFun_sq`, `picone_rayleigh_le_of_tent`,
  `picone_rayleigh_le_of_tent_bound`
- `exists_periodicPrincipalEigenpair`

## Source correspondence

- `negative_chemo.tex`: `\label{l:poincare}`
  (`sq_le_two_mul_integral_sq_add_deriv_sq_left`, `sq_le_two_mul_integral_sq_add_deriv_sq_right`),
  `\label{e:tw_eigenvalue}`, `\label{e:Rayleigh}` (`exists_periodicPrincipalEigenpair`,
  `picone_rayleigh_eq_self`, `picone_rayleigh_le_of_c1`), `\label{l:eigenvalue}` /
  `\label{e:lambda_above}` (`tentFun`, `integral_tentFun_sq`, `picone_rayleigh_le_of_tent`,
  `picone_rayleigh_le_of_tent_bound`).

## Formalization notes

None (line 1719 of `negative_chemo.tex` writes `48 / a` for `A^2 (a / 2)` with
`A = (96 / a^3)^(1/2)`; here we prove the exact value `48 / a ^ 2`).
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter intervalIntegral Metric Set Topology

section SobolevTrace

private lemma sq_integral_le_sub_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) : (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  set I : ℝ := ∫ x in a..b, g x; set c : ℝ := I / (b - a)
  have hg1 : IntervalIntegrable g MeasureTheory.volume a b := hg.intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) MeasureTheory.volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hnn : 0 ≤ ∫ x in a..b, (g x - c) ^ 2 := integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hexpand : ∫ x in a..b, (g x - c) ^ 2 =
      (∫ x in a..b, g x ^ 2) - 2 * c * I + c ^ 2 * (b - a) := by
    rw [show (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x ^ 2 - (2 * c) * g x) + c ^ 2 by ext; ring,
      integral_add (hg2.sub (hg1.const_mul (2 * c))) intervalIntegrable_const,
      integral_sub hg2 (hg1.const_mul (2 * c)), integral_const_mul, integral_const]
    simp only [smul_eq_mul, I]; ring
  rw [hexpand] at hnn
  have hident : 2 * c * I - c ^ 2 * (b - a) = I ^ 2 / (b - a) := by
    simp only [c]; field_simp [hba.ne']; ring
  linarith [(div_le_iff₀ hba).mp (show I ^ 2 / (b - a) ≤ ∫ x in a..b, g x ^ 2 by linarith)]

private lemma sq_le_two_mul_integral_sq_add_deriv_sq_of_mem {p q : ℝ} (hq : q ∈ Icc p (p + 1))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc p (p + 1)))
    (hf'_cont : ContinuousOn (deriv f) (Icc p (p + 1)))
    (hf_deriv : ∀ x ∈ Ioo p (p + 1), HasDerivAt f (deriv f x) x) :
    f q ^ 2 ≤ 2 * (∫ x in p..(p + 1), f x ^ 2) + 2 * (∫ x in p..(p + 1), deriv f x ^ 2) := by
  have hp : p ≤ p + 1 := by linarith
  have hpt : ∀ x ∈ Icc p (p + 1),
      f q ^ 2 ≤ 2 * f x ^ 2 + 2 * ∫ t in p..(p + 1), deriv f t ^ 2 := fun x hx ↦ by
    set l : ℝ := min q x; set r : ℝ := max q x
    have hlr : l ≤ r := min_le_max
    have hsub : Icc l r ⊆ Icc p (p + 1) := fun _ ht ↦
      ⟨(le_min hq.1 hx.1).trans ht.1, ht.2.trans (max_le hq.2 hx.2)⟩
    have hftc : ∫ t in l..r, deriv f t = f r - f l :=
      integral_eq_sub_of_hasDerivAt_of_le hlr (hf_cont.mono hsub)
        (fun t ht ↦ hf_deriv t ⟨lt_of_le_of_lt (le_min hq.1 hx.1) ht.1,
          lt_of_lt_of_le ht.2 (max_le hq.2 hx.2)⟩)
        ((hf'_cont.mono hsub).intervalIntegrable_of_Icc hlr)
    have hdiff_sq : (f q - f x) ^ 2 = (∫ t in l..r, deriv f t) ^ 2 := by
      rw [hftc]; rcases le_total q x with hqx | hxq
      · simp only [l, r, min_eq_left hqx, max_eq_right hqx]; ring
      · simp only [l, r, min_eq_right hxq, max_eq_left hxq]
    have hcs := sq_integral_le_sub_mul_integral_sq hlr (hf'_cont.mono hsub)
    have hrl_le : r - l ≤ 1 := by linarith [le_min hq.1 hx.1, max_le hq.2 hx.2]
    have h1 : 0 ≤ ∫ t in p..l, deriv f t ^ 2 :=
      integral_nonneg (le_min hq.1 hx.1) fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ t in r..(p + 1), deriv f t ^ 2 :=
      integral_nonneg (max_le hq.2 hx.2) fun _ _ ↦ sq_nonneg _
    have hI1 : IntervalIntegrable (fun t ↦ deriv f t ^ 2) MeasureTheory.volume p l :=
      ((hf'_cont.pow 2).mono (Icc_subset_Icc_right
        ((min_le_left q x).trans hq.2))).intervalIntegrable_of_Icc (le_min hq.1 hx.1)
    have hI2 : IntervalIntegrable (fun t ↦ deriv f t ^ 2) MeasureTheory.volume l r :=
      ((hf'_cont.pow 2).mono hsub).intervalIntegrable_of_Icc hlr
    have hI3 : IntervalIntegrable (fun t ↦ deriv f t ^ 2) MeasureTheory.volume r (p + 1) :=
      ((hf'_cont.pow 2).mono (Icc_subset_Icc_left
        (hq.1.trans (le_max_left q x)))).intervalIntegrable_of_Icc (max_le hq.2 hx.2)
    have hadd1 := integral_add_adjacent_intervals hI1 hI2
    have hadd2 := integral_add_adjacent_intervals (hI1.trans hI2) hI3
    have hint_nn : 0 ≤ ∫ t in l..r, deriv f t ^ 2 := integral_nonneg hlr fun _ _ ↦ sq_nonneg _
    nlinarith [sq_nonneg (f q - 2 * f x)]
  have hIf2 : IntervalIntegrable (fun x ↦ 2 * f x ^ 2) MeasureTheory.volume p (p + 1) :=
    ((hf_cont.pow 2).intervalIntegrable_of_Icc hp).const_mul 2
  have hint := integral_mono_on hp (intervalIntegrable_const (μ := MeasureTheory.volume))
    (hIf2.add (intervalIntegrable_const (μ := MeasureTheory.volume))) hpt
  rw [integral_const, integral_add hIf2 intervalIntegrable_const,
    integral_const_mul, integral_const] at hint
  simp only [smul_eq_mul] at hint; linarith

/-- Left-endpoint 1D Sobolev trace inequality on `[p, p + 1]`:
`f p ^ 2 ≤ 2 * ∫ x in p..(p + 1), f x ^ 2 + 2 * ∫ x in p..(p + 1), deriv f x ^ 2`. -/
theorem sq_le_two_mul_integral_sq_add_deriv_sq_left {p : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc p (p + 1))) (hf'_cont : ContinuousOn (deriv f) (Icc p (p + 1)))
    (hf_deriv : ∀ x ∈ Ioo p (p + 1), HasDerivAt f (deriv f x) x) :
    f p ^ 2 ≤ 2 * (∫ x in p..(p + 1), f x ^ 2) + 2 * (∫ x in p..(p + 1), deriv f x ^ 2) :=
  sq_le_two_mul_integral_sq_add_deriv_sq_of_mem ⟨le_rfl, by linarith⟩ hf_cont hf'_cont hf_deriv

/-- Right-endpoint 1D Sobolev trace inequality on `[p, p + 1]`:
`f (p + 1) ^ 2 ≤ 2 * ∫ x in p..(p + 1), f x ^ 2 + 2 * ∫ x in p..(p + 1), deriv f x ^ 2`. -/
theorem sq_le_two_mul_integral_sq_add_deriv_sq_right {p : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc p (p + 1))) (hf'_cont : ContinuousOn (deriv f) (Icc p (p + 1)))
    (hf_deriv : ∀ x ∈ Ioo p (p + 1), HasDerivAt f (deriv f x) x) :
    f (p + 1) ^ 2 ≤ 2 * (∫ x in p..(p + 1), f x ^ 2) + 2 * (∫ x in p..(p + 1), deriv f x ^ 2) :=
  sq_le_two_mul_integral_sq_add_deriv_sq_of_mem ⟨by linarith, le_rfl⟩ hf_cont hf'_cont hf_deriv

end SobolevTrace

section Picone

private lemma picone_integral_identity {a c d : ℝ} (hcd : c ≤ d)
    (hsub : Icc c d ⊆ Icc (-a) a) {V φ ψ : ℝ → ℝ} {lam : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x) (hV : ContinuousOn V (Icc (-a) a))
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x)
    (hψ_cont : ContinuousOn ψ (Icc c d)) (hψ'_cont : ContinuousOn (deriv ψ) (Icc c d))
    (hψ_deriv : ∀ x ∈ Ioo c d, HasDerivAt ψ (deriv ψ x) x) :
    (∫ x in c..d, (deriv ψ x ^ 2 - V x * ψ x ^ 2)) - lam * (∫ x in c..d, ψ x ^ 2) =
      ψ d ^ 2 * deriv φ d / φ d - ψ c ^ 2 * deriv φ c / φ c +
      ∫ x in c..d, (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2 := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hφ_ne : ∀ x ∈ Icc c d, φ x ≠ 0 := fun x hx ↦ (hφ_pos x (hsub hx)).ne'
  let F : ℝ → ℝ := fun x ↦ ψ x ^ 2 * deriv φ x / φ x
  let G : ℝ → ℝ := fun x ↦ (deriv ψ x ^ 2 - V x * ψ x ^ 2) - lam * ψ x ^ 2 -
    (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2
  have hE_c : ContinuousOn (fun x ↦ deriv ψ x ^ 2 - V x * ψ x ^ 2) (Icc c d) :=
    (hψ'_cont.pow 2).sub ((hV.mono hsub).mul (hψ_cont.pow 2))
  have hQ_c : ContinuousOn (fun x ↦ (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2) (Icc c d) :=
    (hψ'_cont.sub ((hψ_cont.mul hφ'_cont.continuousOn).div
      hφ.continuous.continuousOn hφ_ne)).pow 2
  have hF_deriv : ∀ x ∈ Ioo c d, HasDerivAt F (G x) x := fun x hx ↦ by
    have hx_mem : x ∈ Icc c d := Ioo_subset_Icc_self hx
    have hφx : φ x ≠ 0 := hφ_ne x hx_mem
    have hψ2 : HasDerivAt (fun t ↦ ψ t ^ 2) (2 * ψ x * deriv ψ x) x := by
      convert (hψ_deriv x hx).pow 2 using 1; ring
    have hdiv := (hψ2.mul (hφ'_diff x).hasDerivAt).div (hφ_diff x).hasDerivAt hφx
    have heq : deriv (deriv φ) x = -V x * φ x - lam * φ x := by linarith [heig x (hsub hx_mem)]
    convert hdiv using 1; simp only [G, Pi.mul_apply]; rw [heq]; field_simp [hφx]; ring
  have hG_c : ContinuousOn G (Icc c d) :=
    (hE_c.sub (continuousOn_const.mul (hψ_cont.pow 2))).sub hQ_c
  have hftc : ∫ x in c..d, G x = F d - F c :=
    integral_eq_sub_of_hasDerivAt_of_le hcd
      (((hψ_cont.pow 2).mul hφ'_cont.continuousOn).div hφ.continuous.continuousOn hφ_ne)
      hF_deriv (hG_c.intervalIntegrable_of_Icc hcd)
  have hI1 : IntervalIntegrable (fun x ↦ deriv ψ x ^ 2 - V x * ψ x ^ 2)
      MeasureTheory.volume c d := hE_c.intervalIntegrable_of_Icc hcd
  have hI2 : IntervalIntegrable (fun x ↦ lam * ψ x ^ 2) MeasureTheory.volume c d :=
    ((hψ_cont.pow 2).intervalIntegrable_of_Icc hcd).const_mul lam
  have hI3 : IntervalIntegrable (fun x ↦ (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2)
      MeasureTheory.volume c d := hQ_c.intervalIntegrable_of_Icc hcd
  have hsplit : ∫ x in c..d, G x = (∫ x in c..d, (deriv ψ x ^ 2 - V x * ψ x ^ 2)) -
      lam * (∫ x in c..d, ψ x ^ 2) - ∫ x in c..d, (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2 := by
    simp only [G]; rw [integral_sub (hI1.sub hI2) hI3, integral_sub hI1 hI2, integral_const_mul]
  linarith [hftc, hsplit]

/-- Rayleigh identity for a strictly positive periodic `C²` eigenfunction `φ` of
`-φ'' - V φ = lam φ` on `[-a, a]`. -/
theorem picone_rayleigh_eq_self {a : ℝ} (ha : 0 < a) {V φ : ℝ → ℝ} {lam : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x) (hφ_per : φ (-a) = φ a)
    (hφ'_per : deriv φ (-a) = deriv φ a) (hV : ContinuousOn V (Icc (-a) a))
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x) :
    lam * (∫ x in (-a)..a, φ x ^ 2) = ∫ x in (-a)..a, (deriv φ x ^ 2 - V x * φ x ^ 2) := by
  have hab : -a ≤ a := by linarith
  have hid := picone_integral_identity hab Subset.rfl hφ hφ_pos hV heig
    hφ.continuous.continuousOn (hφ.continuous_deriv (by norm_num)).continuousOn
    (fun x _ ↦ (hφ.differentiable (by norm_num) x).hasDerivAt)
  have hzero : ∫ x in (-a)..a, (deriv φ x - φ x * deriv φ x / φ x) ^ 2 = 0 := by
    rw [integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ ?_]
    · simp
    · rw [uIcc_of_le hab] at hx
      rw [mul_div_cancel_left₀ _ (hφ_pos x hx).ne', sub_self, sq, mul_zero]
  rw [hφ_per, hφ'_per, sub_self, hzero, add_zero] at hid; linarith

/-- Picone's Rayleigh inequality for any periodic `C¹` test function `ψ` on `[-a, a]`. -/
theorem picone_rayleigh_le_of_c1 {a : ℝ} (ha : 0 < a) {V φ : ℝ → ℝ} {lam : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x) (hφ_per : φ (-a) = φ a)
    (hφ'_per : deriv φ (-a) = deriv φ a) (hV : ContinuousOn V (Icc (-a) a))
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc (-a) a))
    (hψ'_cont : ContinuousOn (deriv ψ) (Icc (-a) a))
    (hψ_deriv : ∀ x ∈ Ioo (-a) a, HasDerivAt ψ (deriv ψ x) x) (hψ_per : ψ (-a) = ψ a) :
    lam * (∫ x in (-a)..a, ψ x ^ 2) ≤ ∫ x in (-a)..a, (deriv ψ x ^ 2 - V x * ψ x ^ 2) := by
  have hab : -a ≤ a := by linarith
  have hid := picone_integral_identity hab Subset.rfl hφ hφ_pos hV heig hψ_cont hψ'_cont hψ_deriv
  have hnn : 0 ≤ ∫ x in (-a)..a, (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2 :=
    integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rw [hψ_per, hφ_per, hφ'_per, sub_self, zero_add] at hid; linarith

/-- Piecewise-linear `L²`-normalized tent test function supported on `[a / 2, a]`. -/
noncomputable def tentFun (a x : ℝ) : ℝ :=
  if x ∈ Icc (a / 2) (3 * a / 4) then √(96 / a ^ 3) * (x - a / 2)
  else if x ∈ Icc (3 * a / 4) a then √(96 / a ^ 3) * (a - x)
  else 0

/-- Definitional unfolding of `tentFun`. -/
theorem tentFun_def (a x : ℝ) :
    tentFun a x =
      if x ∈ Icc (a / 2) (3 * a / 4) then √(96 / a ^ 3) * (x - a / 2)
      else if x ∈ Icc (3 * a / 4) a then √(96 / a ^ 3) * (a - x)
      else 0 := rfl

/-- Formula for `tentFun a` on the left half `[a / 2, 3 * a / 4]`. -/
theorem tentFun_of_mem_left {a x : ℝ} (hx : x ∈ Icc (a / 2) (3 * a / 4)) :
    tentFun a x = √(96 / a ^ 3) * (x - a / 2) := by rw [tentFun_def, ite_eq_left hx]
/-- Formula for `tentFun a` on the right half `[3 * a / 4, a]`. -/
theorem tentFun_of_mem_right {a x : ℝ} (hx : x ∈ Icc (3 * a / 4) a) :
    tentFun a x = √(96 / a ^ 3) * (a - x) := by
  rw [tentFun_def]; by_cases h1 : x ∈ Icc (a / 2) (3 * a / 4)
  · rw [ite_eq_left h1]; have hxeq : x = 3 * a / 4 := le_antisymm h1.2 hx.1; subst hxeq; ring
  · rw [ite_eq_right h1, ite_eq_left hx]
/-- `tentFun a x` is nonnegative for all `x ∈ ℝ`. -/
theorem tentFun_nonneg (a x : ℝ) : 0 ≤ tentFun a x := by
  rw [tentFun_def]; split_ifs with h1 h2
  · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h1.1)
  · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h2.2)
  · exact le_rfl
/-- `tentFun a x ^ 2` is nonnegative for all `x ∈ ℝ`. -/
theorem tentFun_sq_nonneg (a x : ℝ) : 0 ≤ tentFun a x ^ 2 := sq_nonneg _

/-- Continuity of `tentFun a` on `[a / 2, a]`. -/
theorem continuousOn_tentFun {a : ℝ} (ha : 0 < a) : ContinuousOn (tentFun a) (Icc (a / 2) a) := by
  have h1 : ContinuousOn (tentFun a) (Icc (a / 2) (3 * a / 4)) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn).congr
      fun _ hx ↦ tentFun_of_mem_left hx
  have h2 : ContinuousOn (tentFun a) (Icc (3 * a / 4) a) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).congr
      fun _ hx ↦ tentFun_of_mem_right hx
  rw [← Icc_union_Icc_eq_Icc (show a / 2 ≤ 3 * a / 4 by linarith) (show 3 * a / 4 ≤ a by linarith)]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- `L²` normalization of the tent function on `[a / 2, a]`:
`∫ x in (a / 2)..a, tentFun a x ^ 2 = 1`. -/
theorem integral_tentFun_sq {a : ℝ} (ha : 0 < a) : ∫ x in (a / 2)..a, tentFun a x ^ 2 = 1 := by
  set A : ℝ := √(96 / a ^ 3)
  have hA2 : A ^ 2 = 96 / a ^ 3 := Real.sq_sqrt (by positivity)
  have hle1 : a / 2 ≤ 3 * a / 4 := by linarith
  have hle2 : 3 * a / 4 ≤ a := by linarith
  have hcont : ContinuousOn (fun x ↦ tentFun a x ^ 2) (Icc (a / 2) a) :=
    (continuousOn_tentFun ha).pow 2
  rw [← integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hle2)).intervalIntegrable_of_Icc hle1)
    ((hcont.mono (Icc_subset_Icc_left hle1)).intervalIntegrable_of_Icc hle2)]
  have hpoly (c d s b : ℝ) (hs : s ^ 2 = 1) :
      ∫ x in c..d, (s * x + b) ^ 2 = s * ((s * d + b) ^ 3 - (s * c + b) ^ 3) / 3 := by
    have hftc := integral_eq_sub_of_hasDerivAt (a := c) (b := d)
      (f := fun x ↦ s * (s * x + b) ^ 3 / 3) (f' := fun x ↦ (s * x + b) ^ 2)
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun t ↦ s * t + b) s x := by
          simpa using ((hasDerivAt_id x).const_mul s).add_const b
        convert ((h1.pow 3).const_mul s).div_const 3 using 1
        norm_num
        rw [show s * (3 * (s * x + b) ^ 2 * s) / 3 = s ^ 2 * (s * x + b) ^ 2 by ring, hs, one_mul])
      ((by fun_prop : Continuous fun x : ℝ ↦ (s * x + b) ^ 2).intervalIntegrable _ _)
    linarith
  have hleft : ∫ x in (a / 2)..(3 * a / 4), tentFun a x ^ 2 = 1 / 2 := by
    rw [integral_congr (g := fun x ↦ A ^ 2 * (1 * x + -(a / 2)) ^ 2) fun x hx ↦ by
      rw [uIcc_of_le hle1] at hx; rw [tentFun_of_mem_left hx]; ring,
      integral_const_mul, hpoly _ _ 1 (-(a / 2)) (by norm_num), hA2]
    field_simp [ha.ne']; ring
  have hright : ∫ x in (3 * a / 4)..a, tentFun a x ^ 2 = 1 / 2 := by
    rw [integral_congr (g := fun x ↦ A ^ 2 * ((-1) * x + a) ^ 2) fun x hx ↦ by
      rw [uIcc_of_le hle2] at hx; rw [tentFun_of_mem_right hx]; ring,
      integral_const_mul, hpoly _ _ (-1) a (by norm_num), hA2]
    field_simp [ha.ne']; ring
  linarith

private lemma picone_linear_piece {a c d m b : ℝ} (ha : 0 < a) (hcd : c ≤ d)
    (hsub : Icc c d ⊆ Icc (-a) a) (hd_len : d - c = a / 4) (hm2 : m ^ 2 = 96 / a ^ 3)
    {V φ : ℝ → ℝ} {lam : ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x)
    (hV : ContinuousOn V (Icc (-a) a))
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x)
    (hmatch : ∀ x ∈ Icc c d, m * x + b = tentFun a x) :
    (m * d + b) ^ 2 * deriv φ d / φ d - (m * c + b) ^ 2 * deriv φ c / φ c ≤
      24 / a ^ 2 + (∫ x in c..d, (-V x) * tentFun a x ^ 2) -
        lam * (∫ x in c..d, tentFun a x ^ 2) := by
  let ψ : ℝ → ℝ := fun x ↦ m * x + b
  have hψ_d : ∀ x, HasDerivAt ψ m x := fun x ↦ by
    simpa [ψ] using ((hasDerivAt_id x).const_mul m).add_const b
  have hψ' : deriv ψ = fun _ ↦ m := funext fun x ↦ (hψ_d x).deriv
  have hψ_c : ContinuousOn ψ (Icc c d) := by fun_prop
  have hid := picone_integral_identity hcd hsub hφ hφ_pos hV heig hψ_c
    (by rw [hψ']; exact continuousOn_const) (fun x _ ↦ by rw [hψ']; exact hψ_d x)
  have hnn : 0 ≤ ∫ x in c..d, (deriv ψ x - ψ x * deriv φ x / φ x) ^ 2 :=
    integral_nonneg hcd fun _ _ ↦ sq_nonneg _
  have hVψ : IntervalIntegrable (fun x ↦ V x * ψ x ^ 2) MeasureTheory.volume c d :=
    ((hV.mono hsub).mul (hψ_c.pow 2)).intervalIntegrable_of_Icc hcd
  have hE : ∫ x in c..d, (deriv ψ x ^ 2 - V x * ψ x ^ 2) =
      24 / a ^ 2 + ∫ x in c..d, (-V x) * tentFun a x ^ 2 := by
    have hcongr : ∫ x in c..d, (-V x) * tentFun a x ^ 2 = -(∫ x in c..d, V x * ψ x ^ 2) := by
      rw [← integral_neg]; exact integral_congr fun x hx ↦ by
        rw [uIcc_of_le hcd] at hx; rw [← hmatch x hx]; simp only [ψ]; ring
    rw [hψ', integral_sub intervalIntegrable_const hVψ, integral_const, smul_eq_mul, hcongr,
      hd_len, hm2]
    have hc : a / 4 * (96 / a ^ 3) = 24 / a ^ 2 := by field_simp [ha.ne']; ring
    linarith
  have hL : ∫ x in c..d, ψ x ^ 2 = ∫ x in c..d, tentFun a x ^ 2 :=
    integral_congr fun x hx ↦ by rw [uIcc_of_le hcd] at hx; rw [← hmatch x hx]
  rw [hE, hL] at hid; linarith

/-- Picone's Rayleigh upper bound via the piecewise-linear tent function on `[a / 2, a]`:
`lam ≤ 48 / a ^ 2 + ∫ x in (a / 2)..a, (-V x) * tentFun a x ^ 2`. -/
theorem picone_rayleigh_le_of_tent {a : ℝ} (ha : 0 < a) {V φ : ℝ → ℝ} {lam : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x) (hV : ContinuousOn V (Icc (-a) a))
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x) :
    lam ≤ 48 / a ^ 2 + ∫ x in (a / 2)..a, (-V x) * tentFun a x ^ 2 := by
  set A : ℝ := √(96 / a ^ 3)
  have hA2 : A ^ 2 = 96 / a ^ 3 := Real.sq_sqrt (by positivity)
  have hle1 : a / 2 ≤ 3 * a / 4 := by linarith
  have hle2 : 3 * a / 4 ≤ a := by linarith
  have hp1 := picone_linear_piece (b := -(A * (a / 2))) ha hle1
    (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by ring) hA2 hφ hφ_pos hV heig
    (fun x hx ↦ by rw [tentFun_of_mem_left hx]; ring)
  have hp2 := picone_linear_piece (m := -A) (b := A * a) ha hle2
    (fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩) (by ring) (by rw [neg_sq, hA2]) hφ hφ_pos hV heig
    (fun x hx ↦ by rw [tentFun_of_mem_right hx]; ring)
  have hbdry : ((A * (3 * a / 4) + -(A * (a / 2))) ^ 2 * deriv φ (3 * a / 4) / φ (3 * a / 4) -
      (A * (a / 2) + -(A * (a / 2))) ^ 2 * deriv φ (a / 2) / φ (a / 2)) +
      ((-A * a + A * a) ^ 2 * deriv φ a / φ a -
      (-A * (3 * a / 4) + A * a) ^ 2 * deriv φ (3 * a / 4) / φ (3 * a / 4)) = 0 := by ring
  have hVtent : ContinuousOn (fun x ↦ (-V x) * tentFun a x ^ 2) (Icc (a / 2) a) :=
    ((hV.mono (Icc_subset_Icc_left (by linarith))).neg).mul ((continuousOn_tentFun ha).pow 2)
  have hTcont : ContinuousOn (fun x ↦ tentFun a x ^ 2) (Icc (a / 2) a) :=
    (continuousOn_tentFun ha).pow 2
  have hVadd := integral_add_adjacent_intervals
    ((hVtent.mono (Icc_subset_Icc_right hle2)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hle1)
    ((hVtent.mono (Icc_subset_Icc_left hle1)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hle2)
  have hTadd := integral_add_adjacent_intervals
    ((hTcont.mono (Icc_subset_Icc_right hle2)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hle1)
    ((hTcont.mono (Icc_subset_Icc_left hle1)).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hle2)
  rw [integral_tentFun_sq ha] at hTadd
  have hlam : lam * (∫ x in (a / 2)..(3 * a / 4), tentFun a x ^ 2) +
      lam * (∫ x in (3 * a / 4)..a, tentFun a x ^ 2) = lam := by rw [← mul_add, hTadd, mul_one]
  have h48 : (24 : ℝ) / a ^ 2 + 24 / a ^ 2 = 48 / a ^ 2 := by ring
  linarith

/-- Immediate corollary of `picone_rayleigh_le_of_tent`: if `-V ≤ M` on `[a / 2, a]`, then
`lam ≤ 48 / a ^ 2 + M`. -/
theorem picone_rayleigh_le_of_tent_bound {a M : ℝ} (ha : 0 < a) {V φ : ℝ → ℝ} {lam : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_pos : ∀ x ∈ Icc (-a) a, 0 < φ x) (hV : ContinuousOn V (Icc (-a) a))
    (heig : ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x)
    (hM : ∀ x ∈ Icc (a / 2) a, -V x ≤ M) : lam ≤ 48 / a ^ 2 + M := by
  have hle : a / 2 ≤ a := by linarith
  have hbase := picone_rayleigh_le_of_tent ha hφ hφ_pos hV heig
  have hcont_t2 : ContinuousOn (fun x ↦ tentFun a x ^ 2) (Icc (a / 2) a) :=
    (continuousOn_tentFun ha).pow 2
  have hVtent : ContinuousOn (fun x ↦ (-V x) * tentFun a x ^ 2) (Icc (a / 2) a) :=
    ((hV.mono (Icc_subset_Icc_left (by linarith))).neg).mul hcont_t2
  have hmono : ∫ x in (a / 2)..a, (-V x) * tentFun a x ^ 2 ≤
      ∫ x in (a / 2)..a, M * tentFun a x ^ 2 :=
    integral_mono_on hle (hVtent.intervalIntegrable_of_Icc hle)
      ((hcont_t2.intervalIntegrable_of_Icc hle).const_mul M)
      fun x hx ↦ mul_le_mul_of_nonneg_right (hM x hx) (sq_nonneg _)
  rw [integral_const_mul, integral_tentFun_sq ha, mul_one] at hmono; linarith

end Picone

section PeriodicEigenpair

private lemma deriv_nonneg_of_isMinOn_lt {u : ℝ → ℝ} {c d x₀ v : ℝ}
    (hmin : IsMinOn u (Icc c d) x₀) (hx₀ : x₀ ∈ Ico c d) (hdu : HasDerivAt u v x₀) : 0 ≤ v := by
  by_contra hlt; push Not at hlt
  have hlim : Tendsto (slope u x₀) (𝓝[>] x₀) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hdu).mono_left (nhdsWithin_mono x₀ fun _ ht ↦ ne_of_gt ht)
  obtain ⟨t, ht1, ht2⟩ := ((hlim.eventually (gt_mem_nhds hlt)).and (Ioo_mem_nhdsGT hx₀.2)).exists
  rw [slope_def_field] at ht1
  exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hmin ⟨hx₀.1.trans ht2.1.le, ht2.2.le⟩))
    (sub_pos.mpr ht2.1).le) ht1

private lemma deriv_nonpos_of_isMinOn_gt {u : ℝ → ℝ} {c d x₀ v : ℝ}
    (hmin : IsMinOn u (Icc c d) x₀) (hx₀ : x₀ ∈ Ioc c d) (hdu : HasDerivAt u v x₀) : v ≤ 0 := by
  by_contra hgt; push Not at hgt
  have hlim : Tendsto (slope u x₀) (𝓝[<] x₀) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hdu).mono_left (nhdsWithin_mono x₀ fun _ ht ↦ ne_of_lt ht)
  obtain ⟨t, ht1, ht2⟩ := ((hlim.eventually (lt_mem_nhds hgt)).and (Ioo_mem_nhdsLT hx₀.1)).exists
  rw [slope_def_field] at ht1
  exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin ⟨ht2.1.le, ht2.2.le.trans hx₀.2⟩)) (sub_neg.mpr ht2.2).le) ht1

private lemma second_deriv_nonneg_of_isMinOn_lt {u u' : ℝ → ℝ} {c d x₀ w : ℝ}
    (hmin : IsMinOn u (Icc c d) x₀) (hx₀ : x₀ ∈ Ico c d)
    (hdu : ∀ t ∈ Icc c d, HasDerivAt u (u' t) t) (hu'0 : u' x₀ = 0)
    (hdu' : HasDerivAt u' w x₀) : 0 ≤ w := by
  by_contra hlt; push Not at hlt
  have hlim : Tendsto (slope u' x₀) (𝓝[>] x₀) (𝓝 w) :=
    (hasDerivAt_iff_tendsto_slope.mp hdu').mono_left (nhdsWithin_mono x₀ fun _ ht ↦ ne_of_gt ht)
  have hev := hlim.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set δ : ℝ := min (ε / 2) ((d - x₀) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hx₀.2))
  have hsub : Icc x₀ (x₀ + δ) ⊆ Icc c d := fun _ ht ↦
    ⟨hx₀.1.trans ht.1, ht.2.trans (by linarith [min_le_right (ε / 2) ((d - x₀) / 2)])⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u u' (by linarith : x₀ < x₀ + δ)
    (fun t ht ↦ (hdu t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdu t (hsub (Ioo_subset_Icc_self ht)))
  have hξ_ball : dist ξ x₀ < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    linarith [hξ.2, min_le_left (ε / 2) ((d - x₀) / 2)]
  have hq := hball hξ_ball hξ.1
  rw [slope_def_field, hu'0, sub_zero, div_lt_iff₀ (sub_pos.mpr hξ.1), zero_mul] at hq
  have hslope_nn : 0 ≤ (u (x₀ + δ) - u x₀) / (x₀ + δ - x₀) :=
    div_nonneg (sub_nonneg.mpr (hmin (hsub ⟨by linarith, le_rfl⟩))) (by linarith)
  linarith

private lemma deriv_eq_zero_of_isMinOn_periodic {a : ℝ} (ha : 0 < a) {u u' : ℝ → ℝ}
    (hdu : ∀ t ∈ Icc (-a) a, HasDerivAt u (u' t) t) (hu_per : u (-a) = u a)
    (hu'_per : u' (-a) = u' a) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-a) a)
    (hmin : IsMinOn u (Icc (-a) a) x₀) : u' x₀ = 0 := by
  rcases eq_or_lt_of_le hx₀.1 with hxa | hgt
  · rw [← hxa] at hmin ⊢
    linarith [hu'_per, deriv_nonneg_of_isMinOn_lt hmin ⟨le_rfl, by linarith⟩
      (hdu (-a) ⟨le_rfl, by linarith⟩),
      deriv_nonpos_of_isMinOn_gt (fun _ ht ↦ by rw [← hu_per]; exact hmin ht)
        ⟨by linarith, le_rfl⟩ (hdu a ⟨by linarith, le_rfl⟩)]
  · rcases eq_or_lt_of_le hx₀.2 with hxa | hlt
    · rw [hxa] at hmin ⊢
      linarith [hu'_per,
        deriv_nonneg_of_isMinOn_lt (fun _ ht ↦ by rw [hu_per]; exact hmin ht)
          ⟨le_rfl, by linarith⟩ (hdu (-a) ⟨le_rfl, by linarith⟩),
        deriv_nonpos_of_isMinOn_gt hmin ⟨by linarith, le_rfl⟩ (hdu a ⟨by linarith, le_rfl⟩)]
    · linarith [deriv_nonneg_of_isMinOn_lt hmin ⟨hgt.le, hlt⟩ (hdu x₀ hx₀),
        deriv_nonpos_of_isMinOn_gt hmin ⟨hgt, hlt.le⟩ (hdu x₀ hx₀)]

private lemma periodic_min_principle {a : ℝ} (ha : 0 < a) (q : ℝ → ℝ) {u u' u'' : ℝ → ℝ}
    (hq : ∀ x ∈ Icc (-a) a, 0 < q x) (hdu : ∀ x ∈ Icc (-a) a, HasDerivAt u (u' x) x)
    (hdu' : ∀ x ∈ Icc (-a) a, HasDerivAt u' (u'' x) x) (hu_per : u (-a) = u a)
    (hu'_per : u' (-a) = u' a) (hdiff : ∀ x ∈ Icc (-a) a, 0 ≤ -(u'' x) + q x * u x) :
    ∀ x ∈ Icc (-a) a, 0 ≤ u x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by linarith, by linarith⟩
    (fun x hx ↦ (hdu x hx).continuousAt.continuousWithinAt)
  obtain ⟨y₀, hy₀, hminy⟩ : ∃ y₀ ∈ Ico (-a) a, IsMinOn u (Icc (-a) a) y₀ := by
    rcases eq_or_lt_of_le hx₀.2 with hxa | hlt
    · exact ⟨-a, ⟨le_rfl, by linarith⟩, fun _ ht ↦ by rw [hu_per, ← hxa]; exact hmin ht⟩
    · exact ⟨x₀, ⟨hx₀.1, hlt⟩, hmin⟩
  have hy₀_mem : y₀ ∈ Icc (-a) a := Ico_subset_Icc_self hy₀
  have hu''_nn := second_deriv_nonneg_of_isMinOn_lt hminy hy₀ hdu
    (deriv_eq_zero_of_isMinOn_periodic ha hdu hu_per hu'_per hy₀_mem hminy) (hdu' y₀ hy₀_mem)
  exact fun _ hx ↦ (nonneg_of_mul_nonneg_right
    (by linarith [hdiff y₀ hy₀_mem, hu''_nn]) (hq y₀ hy₀_mem)).trans (hminy hx)

private def periodicSubmodule (a : ℝ) (ha : 0 < a) : Submodule ℝ C(Icc (-a) a, ℝ) where
  carrier := {f | f ⟨-a, le_rfl, by linarith⟩ = f ⟨a, by linarith, le_rfl⟩}
  add_mem' := fun hf hg ↦ by
    simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at *; rw [hf, hg]
  zero_mem' := rfl
  smul_mem' := fun _ _ hf ↦ by
    simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply] at *; rw [hf]

private lemma isClosed_periodicSubmodule {a : ℝ} (ha : 0 < a) :
    IsClosed (periodicSubmodule a ha : Set C(Icc (-a) a, ℝ)) :=
  isClosed_eq (continuous_eval_const (⟨-a, le_rfl, by linarith⟩ : Icc (-a) a))
    (continuous_eval_const (⟨a, by linarith, le_rfl⟩ : Icc (-a) a))
private def periodicOne {a : ℝ} (ha : 0 < a) : periodicSubmodule a ha :=
  ⟨ContinuousMap.const _ 1, rfl⟩
private def periodicNonnegCone {a : ℝ} (ha : 0 < a) : Set (periodicSubmodule a ha) :=
  {f | ∀ x, 0 ≤ f.1 x}
private lemma mem_interior_periodicNonnegCone_of_pos {a : ℝ} (ha : 0 < a)
    {u : periodicSubmodule a ha} (hu : ∀ x, 0 < u.1 x) :
    u ∈ interior (periodicNonnegCone ha) := by
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (⟨⟨0, by linarith, by linarith⟩, trivial⟩ : (Set.univ : Set (Icc (-a) a)).Nonempty)
    u.1.continuous.continuousOn
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨u.1 x₀, hu x₀, fun g hg x ↦ ?_⟩
  rw [mem_ball, dist_eq_norm] at hg
  have hle : |g.1 x - u.1 x| ≤ ‖g - u‖ := by
    simpa [Real.norm_eq_abs] using (g.1 - u.1).norm_coe_le_norm x
  have hminx : u.1 x₀ ≤ u.1 x := hmin (mem_univ x)
  linarith [(abs_lt.mp (hle.trans_lt hg)).1]
private lemma pos_of_mem_interior_periodicNonnegCone {a : ℝ} (ha : 0 < a)
    {u : periodicSubmodule a ha} (hu : u ∈ interior (periodicNonnegCone ha)) (x : Icc (-a) a) :
    0 < u.1 x := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hu
  obtain ⟨δ, hδ, hball⟩ := hu
  let g : periodicSubmodule a ha := u - (δ / 2) • periodicOne ha
  have hnorm_one : ‖periodicOne ha‖ ≤ 1 :=
    (ContinuousMap.norm_le (periodicOne ha).1 zero_le_one).2 fun _ ↦ by simp [periodicOne]
  have hdist : g ∈ ball u δ := by
    rw [mem_ball, dist_eq_norm, show g - u = -((δ / 2) • periodicOne ha) by simp [g],
      norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hδ).le]
    nlinarith [half_pos hδ]
  have hgK : 0 ≤ g.1 x := hball hdist x; change 0 ≤ u.1 x - δ / 2 * 1 at hgK; linarith
private lemma isSolidCone_periodicNonnegCone {a : ℝ} (ha : 0 < a) :
    IsSolidCone (periodicNonnegCone ha) :=
  ⟨⟨(nonnegCone_continuousMap_isSolidCone (Icc (-a) a)).1.isClosed.preimage continuous_subtype_val,
    fun _ hf _ hg _ _ hc hd _ x ↦ add_nonneg (mul_nonneg hc (hf x)) (mul_nonneg hd (hg x)),
    fun _ ↦ le_rfl, fun _ hc _ hf x ↦ mul_nonneg hc (hf x),
    fun _ hf hnf ↦ Subtype.ext <| ContinuousMap.ext fun x ↦
      le_antisymm (neg_nonneg.mp (hnf x)) (hf x)⟩,
    ⟨periodicOne ha, mem_interior_periodicNonnegCone_of_pos ha fun _ ↦ zero_lt_one⟩⟩
private def slField (q g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.2, q t * p.1 - g t)
private lemma continuous_slField {q g : ℝ → ℝ} (hq : Continuous q) (hg : Continuous g) :
    Continuous (Function.uncurry (slField q g)) := by unfold Function.uncurry slField; fun_prop
private lemma lipschitz_slField {q g : ℝ → ℝ} {Q : ℝ} (hQ : 1 ≤ Q) (hq : ∀ t, |q t| ≤ Q)
    (t : ℝ) (p₁ p₂ : ℝ × ℝ) : ‖slField q g t p₁ - slField q g t p₂‖ ≤ Q * ‖p₁ - p₂‖ := by
  have hdiff : slField q g t p₁ - slField q g t p₂ = (p₁.2 - p₂.2, q t * (p₁.1 - p₂.1)) := by
    ext <;> simp [slField]; ring
  rw [hdiff, Prod.norm_def]
  have h1 : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := norm_fst_le (p₁ - p₂)
  have h2 : ‖p₁.2 - p₂.2‖ ≤ ‖p₁ - p₂‖ := norm_snd_le (p₁ - p₂)
  refine max_le (by nlinarith [norm_nonneg (p₁ - p₂)]) ?_
  calc ‖q t * (p₁.1 - p₂.1)‖ = |q t| * ‖p₁.1 - p₂.1‖ := by rw [norm_mul, Real.norm_eq_abs]
    _ ≤ Q * ‖p₁ - p₂‖ := mul_le_mul (hq t) h1 (norm_nonneg _) (by linarith)
private noncomputable def slFlow (q g : ℝ → ℝ) (t₀ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ODE.nonautFlowGlobal (slField q g) t₀ x₀ t
private lemma slFlow_init (q g : ℝ → ℝ) (t₀ : ℝ) (x₀ : ℝ × ℝ) : slFlow q g t₀ x₀ t₀ = x₀ :=
  ODE.nonautFlowGlobal_init _ t₀ x₀
private lemma hasDerivAt_slFlow {q g : ℝ → ℝ} {Q : ℝ} (hQ : 1 ≤ Q) (hq_cont : Continuous q)
    (hq_bd : ∀ t, |q t| ≤ Q) (hg_cont : Continuous g) (t₀ : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (slFlow q g t₀ x₀) (slField q g t (slFlow q g t₀ x₀ t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal (continuous_slField hq_cont hg_cont)
    (lipschitz_slField hQ hq_bd) t₀ x₀ t
private lemma slFlow_linear_comb {q g₁ g₂ : ℝ → ℝ} {Q : ℝ} (hQ : 1 ≤ Q) (hq_cont : Continuous q)
    (hq_bd : ∀ t, |q t| ≤ Q) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (c₁ c₂ t₀ t : ℝ) :
    slFlow q (fun s ↦ c₁ * g₁ s + c₂ * g₂ s) t₀ (0, 0) t =
      c₁ • slFlow q g₁ t₀ (0, 0) t + c₂ • slFlow q g₂ t₀ (0, 0) t := by
  symm
  refine ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (γ := fun s ↦ c₁ • slFlow q g₁ t₀ (0, 0) s + c₂ • slFlow q g₂ t₀ (0, 0) s)
    (continuous_slField hq_cont ((continuous_const.mul hg₁).add (continuous_const.mul hg₂)))
    (lipschitz_slField hQ hq_bd) (by simp [slFlow_init]) (fun s ↦ ?_) t
  convert ((hasDerivAt_slFlow hQ hq_cont hq_bd hg₁ t₀ (0, 0) s).const_smul c₁).add
    ((hasDerivAt_slFlow hQ hq_cont hq_bd hg₂ t₀ (0, 0) s).const_smul c₂) using 1
  ext; · simp [slField]
  · simp [slField]; ring
private noncomputable def extendPeriodic {a : ℝ} (ha : 0 < a) (f : periodicSubmodule a ha)
    (x : ℝ) : ℝ := f.1 (Set.projIcc (-a) a (by linarith) x)
private lemma continuous_extendPeriodic {a : ℝ} (ha : 0 < a) (f : periodicSubmodule a ha) :
    Continuous (extendPeriodic ha f) := f.1.continuous.comp continuous_projIcc
private noncomputable def slPeriodicDet (q : ℝ → ℝ) (a : ℝ) : ℝ :=
  ((slFlow q 0 (-a) (1, 0) a).1 - 1) * ((slFlow q 0 (-a) (0, 1) a).2 - 1) -
    (slFlow q 0 (-a) (0, 1) a).1 * (slFlow q 0 (-a) (1, 0) a).2

private lemma slPeriodicDet_ne_zero {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_lo : ∀ t, 1 ≤ q t) (hq_hi : ∀ t, q t ≤ Q) :
    slPeriodicDet q a ≠ 0 := by
  have hq_abs : ∀ t, |q t| ≤ Q := fun t ↦ by rw [abs_of_pos (by linarith [hq_lo t])]; exact hq_hi t
  intro hdet
  set a₁₁ : ℝ := (slFlow q 0 (-a) (1, 0) a).1 - 1; set a₁₂ : ℝ := (slFlow q 0 (-a) (0, 1) a).1
  set a₂₁ : ℝ := (slFlow q 0 (-a) (1, 0) a).2; set a₂₂ : ℝ := (slFlow q 0 (-a) (0, 1) a).2 - 1
  have hdet' : a₁₁ * a₂₂ - a₁₂ * a₂₁ = 0 := hdet
  obtain ⟨c₁, c₂, hne, hrow1, hrow2⟩ :
      ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ a₁₁ * c₁ + a₁₂ * c₂ = 0 ∧ a₂₁ * c₁ + a₂₂ * c₂ = 0 := by
    by_cases h1 : a₁₁ = 0 ∧ a₁₂ = 0
    · by_cases h2 : a₂₁ = 0 ∧ a₂₂ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1, h1.2], by simp [h2.1, h2.2]⟩
      · refine ⟨a₂₂, -a₂₁, ?_, by simp [h1.1, h1.2], by ring⟩
        by_contra h0; push Not at h0; exact h2 ⟨by linarith [h0.2], h0.1⟩
    · refine ⟨a₁₂, -a₁₁, ?_, by ring, by linarith⟩
      by_contra h0; push Not at h0; exact h1 ⟨by linarith [h0.2], h0.1⟩
  let p : ℝ → ℝ × ℝ := fun t ↦ c₁ • slFlow q 0 (-a) (1, 0) t + c₂ • slFlow q 0 (-a) (0, 1) t
  have hdp : ∀ t, HasDerivAt p (slField q 0 t (p t)) t := fun t ↦ by
    have h1 := hasDerivAt_slFlow (g := 0) hQ hq_cont hq_abs continuous_const (-a) (1, 0) t
    have h2 := hasDerivAt_slFlow (g := 0) hQ hq_cont hq_abs continuous_const (-a) (0, 1) t
    convert (h1.const_smul c₁).add (h2.const_smul c₂) using 1
    ext; · simp [p, slField]
    · simp [p, slField]; ring
  have hdu : ∀ t, HasDerivAt (fun s ↦ (p s).1) (p t).2 t := fun t ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hdp t)
  have hdu' : ∀ t, HasDerivAt (fun s ↦ (p s).2) (q t * (p t).1) t := fun t ↦ by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hdp t)
    exact (show (ContinuousLinearMap.snd ℝ ℝ ℝ) (slField q 0 t (p t)) = q t * (p t).1 by
      simp [slField]) ▸ h
  have hp_init : p (-a) = (c₁, c₂) := by ext <;> simp [p, slFlow]
  have hu_per : (p (-a)).1 = (p a).1 := by
    rw [hp_init]; simp only [p, Prod.fst_add, Prod.smul_fst, smul_eq_mul, a₁₁, a₁₂] at hrow1 ⊢
    linarith
  have hu'_per : (p (-a)).2 = (p a).2 := by
    rw [hp_init]; simp only [p, Prod.snd_add, Prod.smul_snd, smul_eq_mul, a₂₁, a₂₂] at hrow2 ⊢
    linarith
  have hu_nn : ∀ x ∈ Icc (-a) a, 0 ≤ (p x).1 :=
    periodic_min_principle ha q (fun x _ ↦ by linarith [hq_lo x])
      (fun x _ ↦ hdu x) (fun x _ ↦ hdu' x) hu_per hu'_per (fun _ _ ↦ by linarith)
  have hu_np : ∀ x ∈ Icc (-a) a, 0 ≤ -(p x).1 :=
    periodic_min_principle ha q (fun x _ ↦ by linarith [hq_lo x])
      (fun x _ ↦ (hdu x).neg) (fun x _ ↦ (hdu' x).neg)
      (by linarith [hu_per]) (by linarith [hu'_per]) (fun _ _ ↦ by linarith)
  have hu_zero : ∀ x ∈ Icc (-a) a, (p x).1 = 0 := fun x hx ↦
    le_antisymm (by linarith [hu_np x hx]) (hu_nn x hx)
  have hc₁ : c₁ = 0 := by have h := hu_zero (-a) ⟨le_rfl, by linarith⟩; rwa [hp_init] at h
  have hu'_zero_oo : Ioo (-a) a ⊆ {t : ℝ | (p t).2 = 0} := fun x hx ↦ by
    have hev : (fun s ↦ (p s).1) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun s hs ↦ hu_zero s hs
    have hdx := hev.deriv_eq; rw [(hdu x).deriv] at hdx; simpa using hdx
  have hc₂ : c₂ = 0 := by
    have hcont : Continuous (fun t ↦ (p t).2) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hdu' t).continuousAt
    have hmem : (-a : ℝ) ∈ closure (Ioo (-a) a) := by
      rw [closure_Ioo (by linarith : (-a : ℝ) ≠ a)]; exact ⟨le_rfl, by linarith⟩
    have h := closure_minimal hu'_zero_oo (isClosed_eq hcont continuous_const) hmem
    rwa [Set.mem_ofPred_eq, hp_init] at h
  exact hne.elim (fun h ↦ h hc₁) (fun h ↦ h hc₂)

private noncomputable def periodicResolventPair (q : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (f : periodicSubmodule a ha) (t : ℝ) : ℝ × ℝ :=
  ((-((slFlow q 0 (-a) (0, 1) a).2 - 1) * (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).1 +
      (slFlow q 0 (-a) (0, 1) a).1 * (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).2) /
    slPeriodicDet q a) • slFlow q 0 (-a) (1, 0) t +
  (((slFlow q 0 (-a) (1, 0) a).2 * (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).1 -
      ((slFlow q 0 (-a) (1, 0) a).1 - 1) * (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).2) /
    slPeriodicDet q a) • slFlow q 0 (-a) (0, 1) t +
  slFlow q (extendPeriodic ha f) (-a) (0, 0) t

private lemma hasDerivAt_periodicResolventPair {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_abs : ∀ t, |q t| ≤ Q) (f : periodicSubmodule a ha) (t : ℝ) :
    HasDerivAt (periodicResolventPair q ha f)
      (slField q (extendPeriodic ha f) t (periodicResolventPair q ha f t)) t := by
  unfold periodicResolventPair
  set c₁ : ℝ := (-((slFlow q 0 (-a) (0, 1) a).2 - 1) *
      (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).1 +
    (slFlow q 0 (-a) (0, 1) a).1 *
      (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).2) / slPeriodicDet q a
  set c₂ : ℝ := ((slFlow q 0 (-a) (1, 0) a).2 *
      (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).1 -
    ((slFlow q 0 (-a) (1, 0) a).1 - 1) *
      (slFlow q (extendPeriodic ha f) (-a) (0, 0) a).2) / slPeriodicDet q a
  have h1 := hasDerivAt_slFlow (g := 0) hQ hq_cont hq_abs continuous_const (-a) (1, 0) t
  have h2 := hasDerivAt_slFlow (g := 0) hQ hq_cont hq_abs continuous_const (-a) (0, 1) t
  have hf := hasDerivAt_slFlow hQ hq_cont hq_abs (continuous_extendPeriodic ha f) (-a) (0, 0) t
  convert ((h1.const_smul c₁).add (h2.const_smul c₂)).add hf using 1
  ext; · simp [slField]
  · simp [slField]; ring
private lemma hasDerivAt_periodicResolvent_components {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q)
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_abs : ∀ t, |q t| ≤ Q) (f : periodicSubmodule a ha) :
    (∀ t, HasDerivAt (fun s ↦ (periodicResolventPair q ha f s).1)
      (periodicResolventPair q ha f t).2 t) ∧
    (∀ t, HasDerivAt (fun s ↦ (periodicResolventPair q ha f s).2)
      (q t * (periodicResolventPair q ha f t).1 - extendPeriodic ha f t) t) := by
  have hdp := hasDerivAt_periodicResolventPair ha hQ hq_cont hq_abs f
  exact ⟨fun t ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hdp t),
    fun t ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hdp t)⟩
private lemma contDiff_periodicResolvent_fst {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_abs : ∀ t, |q t| ≤ Q) (f : periodicSubmodule a ha) :
    ContDiff ℝ 2 (fun t ↦ (periodicResolventPair q ha f t).1) := by
  obtain ⟨hdu, hdu'⟩ := hasDerivAt_periodicResolvent_components ha hQ hq_cont hq_abs f
  have hcd1 : ContDiff ℝ 1 (fun t ↦ (periodicResolventPair q ha f t).2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hdu' t).differentiableAt, ?_⟩
    rw [show deriv (fun t ↦ (periodicResolventPair q ha f t).2) =
        fun t ↦ q t * (periodicResolventPair q ha f t).1 - extendPeriodic ha f t from
      funext fun t ↦ (hdu' t).deriv]
    exact (hq_cont.mul (continuous_iff_continuousAt.mpr fun t ↦ (hdu t).continuousAt)).sub
      (continuous_extendPeriodic ha f)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun t ↦ (hdu t).differentiableAt, by simp, by
    rwa [show deriv (fun t ↦ (periodicResolventPair q ha f t).1) =
        fun t ↦ (periodicResolventPair q ha f t).2 from funext fun t ↦ (hdu t).deriv]⟩
private lemma periodicResolventPair_per {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_lo : ∀ t, 1 ≤ q t) (hq_hi : ∀ t, q t ≤ Q)
    (f : periodicSubmodule a ha) :
    periodicResolventPair q ha f (-a) = periodicResolventPair q ha f a := by
  have hD : slPeriodicDet q a ≠ 0 := slPeriodicDet_ne_zero ha hQ hq_cont hq_lo hq_hi
  have hD_eq : slPeriodicDet q a =
      ((slFlow q 0 (-a) (1, 0) a).1 - 1) * ((slFlow q 0 (-a) (0, 1) a).2 - 1) -
      (slFlow q 0 (-a) (0, 1) a).1 * (slFlow q 0 (-a) (1, 0) a).2 := rfl
  ext <;> (unfold periodicResolventPair; simp only [slFlow_init, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [hD]; rw [hD_eq]; ring)
private lemma periodicResolventPair_linear_comb {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_abs : ∀ t, |q t| ≤ Q)
    (c₁ c₂ : ℝ) (f g : periodicSubmodule a ha) (t : ℝ) :
    periodicResolventPair q ha (c₁ • f + c₂ • g) t =
      c₁ • periodicResolventPair q ha f t + c₂ • periodicResolventPair q ha g t := by
  have hext : extendPeriodic ha (c₁ • f + c₂ • g) =
      fun s ↦ c₁ * extendPeriodic ha f s + c₂ * extendPeriodic ha g s := funext fun _ ↦ rfl
  unfold periodicResolventPair
  rw [hext, slFlow_linear_comb hQ hq_cont hq_abs (continuous_extendPeriodic ha f)
    (continuous_extendPeriodic ha g) c₁ c₂ (-a) a,
    slFlow_linear_comb hQ hq_cont hq_abs (continuous_extendPeriodic ha f)
    (continuous_extendPeriodic ha g) c₁ c₂ (-a) t]
  ext <;> simp <;> ring

private lemma abs_periodicResolvent_le_norm {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_lo : ∀ t, 1 ≤ q t) (hq_hi : ∀ t, q t ≤ Q)
    (f : periodicSubmodule a ha) {x : ℝ} (hx : x ∈ Icc (-a) a) :
    |(periodicResolventPair q ha f x).1| ≤ ‖f‖ := by
  have hq_abs : ∀ t, |q t| ≤ Q := fun t ↦ by rw [abs_of_pos (by linarith [hq_lo t])]; exact hq_hi t
  obtain ⟨hdu, hdu'⟩ := hasDerivAt_periodicResolvent_components ha hQ hq_cont hq_abs f
  have hper := periodicResolventPair_per ha hQ hq_cont hq_lo hq_hi f
  have hf_le : ∀ t ∈ Icc (-a) a, |extendPeriodic ha f t| ≤ ‖f‖ := fun t ht ↦ by
    simp only [extendPeriodic, Set.projIcc_of_mem (by linarith : -a ≤ a) ht]
    simpa [Real.norm_eq_abs] using f.1.norm_coe_le_norm ⟨t, ht⟩
  have hupper : ∀ t ∈ Icc (-a) a, 0 ≤ ‖f‖ - (periodicResolventPair q ha f t).1 :=
    periodic_min_principle ha q (fun t _ ↦ by linarith [hq_lo t])
      (fun t _ ↦ by simpa using (hdu t).const_sub ‖f‖)
      (fun t _ ↦ (hdu' t).neg) (by rw [hper]) (by simp only [Pi.neg_apply, hper])
      (fun t ht ↦ by
        have hqnorm : ‖f‖ ≤ q t * ‖f‖ := by nlinarith [hq_lo t, norm_nonneg f]
        linarith [(abs_le.mp (hf_le t ht)).2])
  have hlower : ∀ t ∈ Icc (-a) a, 0 ≤ ‖f‖ + (periodicResolventPair q ha f t).1 :=
    periodic_min_principle ha q (fun t _ ↦ by linarith [hq_lo t])
      (fun t _ ↦ (hdu t).const_add ‖f‖) (fun t _ ↦ hdu' t) (by rw [hper]) (by rw [hper])
      (fun t ht ↦ by
        have hqnorm : ‖f‖ ≤ q t * ‖f‖ := by nlinarith [hq_lo t, norm_nonneg f]
        linarith [(abs_le.mp (hf_le t ht)).1])
  exact abs_le.mpr ⟨by linarith [hlower x hx], by linarith [hupper x hx]⟩

private noncomputable def periodicResolventOp {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q) {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_lo : ∀ t, 1 ≤ q t) (hq_hi : ∀ t, q t ≤ Q) :
    periodicSubmodule a ha →L[ℝ] periodicSubmodule a ha :=
  have hq_abs : ∀ t, |q t| ≤ Q := fun t ↦ by rw [abs_of_pos (by linarith [hq_lo t])]; exact hq_hi t
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨⟨fun x ↦ (periodicResolventPair q ha f x).1,
            (contDiff_periodicResolvent_fst ha hQ hq_cont hq_abs f).continuous.comp
              continuous_subtype_val⟩,
          congrArg Prod.fst (periodicResolventPair_per ha hQ hq_cont hq_lo hq_hi f)⟩
      map_add' := fun f g ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ by
        simpa using congrArg Prod.fst
          (periodicResolventPair_linear_comb ha hQ hq_cont hq_abs 1 1 f g x)
      map_smul' := fun c f ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ by
        simpa using congrArg Prod.fst
          (periodicResolventPair_linear_comb ha hQ hq_cont hq_abs c 0 f f x) }
    1 (fun f ↦ by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun x ↦ by
        simpa [Real.norm_eq_abs] using
          abs_periodicResolvent_le_norm ha hQ hq_cont hq_lo hq_hi f x.2)

private lemma isCompactOperator_periodicResolventOp {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q)
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_lo : ∀ t, 1 ≤ q t) (hq_hi : ∀ t, q t ≤ Q) :
    IsCompactOperator (periodicResolventOp ha hQ hq_cont hq_lo hq_hi) := by
  have hq_abs : ∀ t, |q t| ≤ Q := fun t ↦ by rw [abs_of_pos (by linarith [hq_lo t])]; exact hq_hi t
  set T := periodicResolventOp ha hQ hq_cont hq_lo hq_hi
  refine (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap zero_lt_one).mpr ?_
  set L : ℝ := (Q + 1) * (2 * a)
  have hlip : ∀ f : closedBall (0 : periodicSubmodule a ha) 1,
      ∀ x y : Icc (-a) a, dist ((T f.1).1 x) ((T f.1).1 y) ≤ L * dist x y := by
    intro ⟨f, hf⟩ x y
    have hf_norm : ‖f‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hf
    obtain ⟨hdu, hdu'⟩ := hasDerivAt_periodicResolvent_components ha hQ hq_cont hq_abs f
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (by linarith : (-a : ℝ) < a)
      (fun t _ ↦ (hdu t).continuousAt.continuousWithinAt)
      (congrArg Prod.fst (periodicResolventPair_per ha hQ hq_cont hq_lo hq_hi f))
      (fun t _ ↦ hdu t)
    have hderiv_bd : ∀ t ∈ Icc (-a) a, |(periodicResolventPair q ha f t).2| ≤ L := fun t ht ↦ by
      have hsec_bd : ∀ s ∈ Icc (-a) a,
          |q s * (periodicResolventPair q ha f s).1 - extendPeriodic ha f s| ≤ Q + 1 :=
        fun s hs ↦ by
          have hu_bd := (abs_periodicResolvent_le_norm ha hQ hq_cont hq_lo hq_hi f hs).trans hf_norm
          have hf_bd : |extendPeriodic ha f s| ≤ 1 := by
            simp only [extendPeriodic, Set.projIcc_of_mem (by linarith : -a ≤ a) hs]
            have h1 : |f.1 ⟨s, hs⟩| ≤ ‖f‖ := by
              simpa [Real.norm_eq_abs] using f.1.norm_coe_le_norm ⟨s, hs⟩
            exact h1.trans hf_norm
          calc |q s * (periodicResolventPair q ha f s).1 - extendPeriodic ha f s|
              ≤ |q s| * |(periodicResolventPair q ha f s).1| + |extendPeriodic ha f s| := by
                  rw [← abs_mul]; exact abs_sub _ _
            _ ≤ Q * 1 + 1 :=
                add_le_add (mul_le_mul (hq_abs s) hu_bd (abs_nonneg _) (by linarith)) hf_bd
            _ = Q + 1 := by ring
      have hdiff_le := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hdu' s).hasDerivWithinAt)
        (fun s hs ↦ by simpa [Real.norm_eq_abs] using hsec_bd s hs) (Ioo_subset_Icc_self hc) ht
      rw [hc0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdiff_le
      exact hdiff_le.trans (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [ht.1, hc.2], by linarith [ht.2, hc.1]⟩) (by linarith))
    have hmvt := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hdu s).hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hderiv_bd s hs) y.2 x.2
    simpa [T, periodicResolventOp, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs] using hmvt
  let fam : closedBall (0 : periodicSubmodule a ha) 1 → C(Icc (-a) a, ℝ) := fun f ↦ (T f.1).1
  have hequi : Equicontinuous fun i ↦ ⇑(fam i) :=
    Metric.equicontinuous_of_continuity_modulus (fun h ↦ L * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul L) _ fun x y i ↦ hlip i x y
  have hpt : ∀ x : Icc (-a) a, ∃ K : Set ℝ, IsCompact K ∧ ∀ i, fam i x ∈ K := fun x ↦
    ⟨Icc (-1) 1, isCompact_Icc, fun ⟨f, hf⟩ ↦
      abs_le.mp <| (abs_periodicResolvent_le_norm ha hQ hq_cont hq_lo hq_hi f x.2).trans
        (by simpa [mem_closedBall, dist_zero_right] using hf)⟩
  refine ⟨Subtype.val ⁻¹' closure (range fam),
    (isClosed_periodicSubmodule ha).isClosedEmbedding_subtypeVal.isCompact_preimage
      (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt),
    fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ subset_closure ⟨⟨f, hf⟩, rfl⟩⟩

private lemma zero_on_Icc_right_of_zero {a Q : ℝ} (hQ : 1 ≤ Q) {q f u u' : ℝ → ℝ}
    (hq_hi : ∀ x ∈ Icc (-a) a, q x ≤ Q) (hf_nn : ∀ x ∈ Icc (-a) a, 0 ≤ f x)
    (hu_nn : ∀ x ∈ Icc (-a) a, 0 ≤ u x) (hdu : ∀ x ∈ Icc (-a) a, HasDerivAt u (u' x) x)
    (hdu' : ∀ x ∈ Icc (-a) a, HasDerivAt u' (q x * u x - f x) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-a) a) (hu0 : u x₀ = 0) (hu'0 : u' x₀ = 0) :
    ∀ x ∈ Icc x₀ a, u x = 0 := by
  set μ : ℝ := √Q; have hμ2 : μ ^ 2 = Q := Real.sq_sqrt (by linarith)
  have hsub : Icc x₀ a ⊆ Icc (-a) a := Icc_subset_Icc_left hx₀.1
  let h : ℝ → ℝ := fun x ↦ Real.exp (-μ * x) * (u' x + μ * u x)
  have hexp_d (c x : ℝ) : HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x := by
    have hlin : HasDerivAt (fun t ↦ c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    convert hlin.exp using 1; ring
  have hdh : ∀ x ∈ Icc x₀ a, HasDerivAt h (Real.exp (-μ * x) * ((q x - Q) * u x - f x)) x :=
    fun x hx ↦ by
      have hsum : HasDerivAt (fun t ↦ u' t + μ * u t) ((q x * u x - f x) + μ * u' x) x :=
        (hdu' x (hsub hx)).add ((hdu x (hsub hx)).const_mul μ)
      convert (hexp_d (-μ) x).mul hsum using 1; rw [← hμ2]; ring
  have hh_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ a)
    (fun x hx ↦ (hdh x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdh x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      have hx' := hsub (interior_subset hx)
      have h1 := mul_nonpos_of_nonpos_of_nonneg (show q x - Q ≤ 0 by linarith [hq_hi x hx'])
        (hu_nn x hx')
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hf_nn x hx']))
  have hh_np : ∀ x ∈ Icc x₀ a, u' x + μ * u x ≤ 0 := fun x hx ↦ by
    have hle : h x ≤ h x₀ := hh_anti ⟨le_rfl, hx₀.2⟩ hx hx.1
    rw [show h x₀ = 0 by simp [h, hu0, hu'0]] at hle
    exact nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  let k : ℝ → ℝ := fun x ↦ Real.exp (μ * x) * u x
  have hdk : ∀ x ∈ Icc x₀ a, HasDerivAt k (Real.exp (μ * x) * (u' x + μ * u x)) x := fun x hx ↦ by
    convert (hexp_d μ x).mul (hdu x (hsub hx)) using 1; ring
  have hk_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ a)
    (fun x hx ↦ (hdk x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdk x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hh_np x (interior_subset hx)))
  intro x hx
  have hkle : k x ≤ k x₀ := hk_anti ⟨le_rfl, hx₀.2⟩ hx hx.1
  rw [show k x₀ = 0 by simp [k, hu0]] at hkle
  exact le_antisymm (nonpos_of_mul_nonpos_right hkle (Real.exp_pos _)) (hu_nn x (hsub hx))

private lemma isStronglyPositiveOp_periodicResolventOp {a Q : ℝ} (ha : 0 < a) (hQ : 1 ≤ Q)
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_lo : ∀ t, 1 ≤ q t) (hq_hi : ∀ t, q t ≤ Q) :
    IsStronglyPositiveOp (periodicNonnegCone ha)
      (periodicResolventOp ha hQ hq_cont hq_lo hq_hi) := by
  have hq_abs : ∀ t, |q t| ≤ Q := fun t ↦ by rw [abs_of_pos (by linarith [hq_lo t])]; exact hq_hi t
  intro f hfK hf0
  set u : ℝ → ℝ := fun t ↦ (periodicResolventPair q ha f t).1
  set u' : ℝ → ℝ := fun t ↦ (periodicResolventPair q ha f t).2
  obtain ⟨hdu, hdu'⟩ := hasDerivAt_periodicResolvent_components ha hQ hq_cont hq_abs f
  have hper_pair := periodicResolventPair_per ha hQ hq_cont hq_lo hq_hi f
  have hper : u (-a) = u a := congrArg Prod.fst hper_pair
  have hper' : u' (-a) = u' a := congrArg Prod.snd hper_pair
  have hf_nn : ∀ x ∈ Icc (-a) a, 0 ≤ extendPeriodic ha f x := fun x hx ↦ by
    simp only [extendPeriodic, Set.projIcc_of_mem (by linarith : -a ≤ a) hx]; exact hfK ⟨x, hx⟩
  have hu_nn : ∀ x ∈ Icc (-a) a, 0 ≤ u x :=
    periodic_min_principle ha q (fun x _ ↦ by linarith [hq_lo x])
      (fun x _ ↦ hdu x) (fun x _ ↦ hdu' x) hper hper' (fun x hx ↦ by linarith [hf_nn x hx])
  refine mem_interior_periodicNonnegCone_of_pos ha fun x ↦ ?_
  change 0 < u x.1; by_contra hle; push Not at hle
  have hux0 : u x.1 = 0 := le_antisymm hle (hu_nn x.1 x.2)
  have hu'x0 : u' x.1 = 0 := deriv_eq_zero_of_isMinOn_periodic ha (fun t _ ↦ hdu t) hper hper' x.2
    (fun t ht ↦ by change u x.1 ≤ u t; rw [hux0]; exact hu_nn t ht)
  have hright := zero_on_Icc_right_of_zero hQ (fun t _ ↦ hq_hi t) hf_nn hu_nn
    (fun t _ ↦ hdu t) (fun t _ ↦ hdu' t) x.2 hux0 hu'x0
  have huna0 : u (-a) = 0 := by rw [hper, hright a ⟨x.2.2, le_rfl⟩]
  have hu'na0 : u' (-a) = 0 :=
    deriv_eq_zero_of_isMinOn_periodic ha (fun t _ ↦ hdu t) hper hper' ⟨le_rfl, by linarith⟩
      (fun t ht ↦ by change u (-a) ≤ u t; rw [huna0]; exact hu_nn t ht)
  have hu_all0 : ∀ t ∈ Icc (-a) a, u t = 0 :=
    zero_on_Icc_right_of_zero hQ (fun t _ ↦ hq_hi t) hf_nn hu_nn
      (fun t _ ↦ hdu t) (fun t _ ↦ hdu' t) ⟨le_rfl, by linarith⟩ huna0 hu'na0
  have hf_oo : Ioo (-a) a ⊆ {t : ℝ | extendPeriodic ha f t = 0} := fun t ht ↦ by
    have hev_u' : u' =ᶠ[𝓝 t] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have h1 : u =ᶠ[𝓝 s] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr ↦ hu_all0 r hr
      have h2 := h1.deriv_eq; rw [(hdu s).deriv] at h2; simpa using h2
    have hdu'_t := hev_u'.deriv_eq
    rw [(hdu' t).deriv, deriv_const'] at hdu'_t
    have hut : (periodicResolventPair q ha f t).1 = 0 := hu_all0 t (Ioo_subset_Icc_self ht)
    rw [hut] at hdu'_t
    exact show extendPeriodic ha f t = 0 by linarith
  have hf_all0 : Icc (-a) a ⊆ {t : ℝ | extendPeriodic ha f t = 0} := by
    have hsub := closure_minimal hf_oo
      (isClosed_eq (f.1.continuous.comp continuous_projIcc) continuous_const)
    rwa [closure_Ioo (by linarith : (-a : ℝ) ≠ a)] at hsub
  apply hf0; refine Subtype.ext <| ContinuousMap.ext fun y ↦ ?_
  have hy : extendPeriodic ha f y.1 = 0 := hf_all0 y.2
  simpa [extendPeriodic, Set.projIcc_of_mem (by linarith : -a ≤ a) y.2] using hy

/-- **Existence of the 1D periodic Sturm–Liouville principal eigenpair**: for any `a > 0` and any
potential `V` continuous on `[-a, a]`, there exist `lam : ℝ` and `φ : ℝ → ℝ` such that `φ` is
`C²`, strictly positive on `[-a, a]`, normalized by `φ(-a) = φ(a) = 1`, periodic in its first
derivative `φ'(-a) = φ'(a)`, and satisfies `-φ'' - V φ = lam φ` on `[-a, a]`. -/
theorem exists_periodicPrincipalEigenpair {a : ℝ} (ha : 0 < a) {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc (-a) a)) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ),
      ContDiff ℝ 2 φ ∧ (∀ x ∈ Icc (-a) a, 0 < φ x) ∧ φ (-a) = 1 ∧ φ a = 1 ∧
      deriv φ (-a) = deriv φ a ∧
      ∀ x ∈ Icc (-a) a, -(deriv (deriv φ) x) - V x * φ x = lam * φ x := by
  have hab : -a ≤ a := by linarith
  let V_ext : ℝ → ℝ := fun x ↦ V (Set.projIcc (-a) a hab x)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  set M : ℝ := max M₀ 0 + 1; set Q : ℝ := 2 * M
  have hQ_ge : 1 ≤ Q := by linarith [le_max_right M₀ 0]
  let q : ℝ → ℝ := fun x ↦ M - V_ext x
  have hq_cont : Continuous q := continuous_const.sub
    (hV.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun x ↦ (Set.projIcc (-a) a hab x).2)
  have hV_ext_bd : ∀ x, |V_ext x| ≤ max M₀ 0 := fun x ↦ by
    have h := hM₀ (Set.projIcc (-a) a hab x) (Set.projIcc (-a) a hab x).2
    rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left M₀ 0)
  have hq_lo : ∀ x, 1 ≤ q x := fun x ↦ by linarith [(abs_le.mp (hV_ext_bd x)).2]
  have hq_hi : ∀ x, q x ≤ Q := fun x ↦ by linarith [(abs_le.mp (hV_ext_bd x)).1]
  have hq_abs : ∀ x, |q x| ≤ Q := fun x ↦ by rw [abs_of_pos (by linarith [hq_lo x])]; exact hq_hi x
  have _ : CompleteSpace (periodicSubmodule a ha) :=
    (isClosed_periodicSubmodule ha).completeSpace_coe
  have _ : Nontrivial (periodicSubmodule a ha) := ⟨⟨periodicOne ha, 0, fun h ↦ by
    have h0 := congrArg (fun f : periodicSubmodule a ha ↦ f.1 ⟨0, by linarith, by linarith⟩) h
    norm_num [periodicOne] at h0⟩⟩
  let T := periodicResolventOp ha hQ_ge hq_cont hq_lo hq_hi
  obtain ⟨hr, ⟨u_E, hu_int, hTu, -, -⟩, -, -, -, -⟩ :=
    ContinuousLinearMap.kreinRutman_stronglyPositive (isSolidCone_periodicNonnegCone ha)
      (isCompactOperator_periodicResolventOp ha hQ_ge hq_cont hq_lo hq_hi)
      (isStronglyPositiveOp_periodicResolventOp ha hQ_ge hq_cont hq_lo hq_hi)
  set r : ℝ := gelfandRadius T; let w : ℝ → ℝ := fun t ↦ (periodicResolventPair q ha u_E t).1
  have hw_eq : ∀ (x : ℝ) (hx : x ∈ Icc (-a) a), w x = r * u_E.1 ⟨x, hx⟩ := fun x hx ↦ by
    have hpt := congrArg (fun f : periodicSubmodule a ha ↦ f.1 ⟨x, hx⟩) hTu
    simpa [w, T, periodicResolventOp, ContinuousMap.smul_apply] using hpt
  have hw_pos : ∀ x ∈ Icc (-a) a, 0 < w x := fun x hx ↦ by
    rw [hw_eq x hx]; exact mul_pos hr (pos_of_mem_interior_periodicNonnegCone ha hu_int ⟨x, hx⟩)
  have hwa_pos : 0 < w a := hw_pos a ⟨by linarith, le_rfl⟩
  obtain ⟨hw_du, hw_du'⟩ := hasDerivAt_periodicResolvent_components ha hQ_ge hq_cont hq_abs u_E
  have hper_pair := periodicResolventPair_per ha hQ_ge hq_cont hq_lo hq_hi u_E
  have hw_per : w (-a) = w a := congrArg Prod.fst hper_pair
  have hw'_per : deriv w (-a) = deriv w a := by
    rw [(hw_du (-a)).deriv, (hw_du a).deriv]; exact congrArg Prod.snd hper_pair
  let φ : ℝ → ℝ := fun x ↦ (w a)⁻¹ * w x
  have hφ_cd : ContDiff ℝ 2 φ :=
    contDiff_const.mul (contDiff_periodicResolvent_fst ha hQ_ge hq_cont hq_abs u_E)
  refine ⟨r⁻¹ - M, φ, hφ_cd, fun x hx ↦ mul_pos (inv_pos.mpr hwa_pos) (hw_pos x hx),
    by simp [φ, hw_per, hwa_pos.ne'], by simp [φ, hwa_pos.ne'],
    by simp only [φ, deriv_const_mul_field, hw'_per], fun x hx ↦ ?_⟩
  have hddw : deriv (deriv w) x = q x * w x - extendPeriodic ha u_E x := by
    rw [show deriv w = fun t ↦ (periodicResolventPair q ha u_E t).2 from
      funext fun t ↦ (hw_du t).deriv, (hw_du' x).deriv]
  have huE_x : extendPeriodic ha u_E x = r⁻¹ * w x := by
    simp only [extendPeriodic, Set.projIcc_of_mem hab hx]
    rw [hw_eq x hx, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hddφ : deriv (deriv φ) x = (w a)⁻¹ * deriv (deriv w) x := by
    rw [show deriv φ = fun t ↦ (w a)⁻¹ * deriv w t from funext fun _ ↦ deriv_const_mul_field _,
      deriv_const_mul_field]
  rw [hddφ, hddw, huE_x]; simp only [φ, q, V_ext, Set.projIcc_of_mem hab hx]; ring

end PeriodicEigenpair

end Papers.arxiv_2102_06065
