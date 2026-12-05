module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.SeaIcePlantAndKernels
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Section 4 (Part 2): Sea-Ice Backstepping Kernels, Invertibility, and Target System

Formalizes the backstepping kernels, gain derivation identities, perturbation `f`, invertible
Volterra transforms, regularity on the moving domain, and target PDE-ODE reduction from Section 4
of Koga and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 4:
  `\eqref{Ch7:tarsys4}`–`\eqref{Ch7:rsol}`.

## Formalization Notes

* `root.tex:849` vs `961`: printed `p₄(t)` uses `1 - λ H(t)² / (8 Dᵢ)` instead of
  `1 - λ H(t)² / (4 Dᵢ)`, leaving a residual `(p₄(t) - seaIceGainP4Exact)` in the `H̃` ODE.
* `root.tex:987` vs `965`: printed `f(x, H) = r p₃ + φ_H` (`seaIcePerturbationFLit`) has the
  opposite sign on `r p₃`; the exact solution of `\eqref{Ch7:fcond}` is `-r p₃ + φ_H`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PDE.Backstepping

namespace Papers.arxiv_2111_11617

/-! ### 1. Private Analysis Helpers -/

private lemma continuousOn_integral_unit {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {F : X → ℝ → ℝ}
    (hF : ContinuousOn (fun q : X × ℝ ↦ F q.1 q.2) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p ↦ ∫ u in (0 : ℝ)..1, F p u) S := by
  intro p₀ hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  choose δ hδ_pos hδ_bd using (fun u hu ↦ by
    obtain ⟨δ, hδ, hb⟩ :=
      Metric.continuousWithinAt_iff.mp (hF (p₀, u) ⟨hp₀, hu⟩) (ε / 4) (by linarith)
    exact ⟨δ, hδ, fun p hp hdp v hv hdv ↦ by
      simpa only [Real.dist_eq] using
        hb (x := (p, v)) ⟨hp, hv⟩ (by rw [Prod.dist_eq]; exact max_lt hdp hdv)⟩ :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ p ∈ S, dist p p₀ < δ →
      ∀ v ∈ Set.Icc (0 : ℝ) 1, dist v u < δ → |F p v - F p₀ u| < ε / 4)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun u : Set.Icc (0 : ℝ) 1 ↦ Metric.ball u.1 (δ u.1 u.2)) (fun _ ↦ Metric.isOpen_ball)
    fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hδ_pos u hu)⟩
  have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    simpa [h] using ht (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  refine ⟨t.inf' ht_ne (fun u ↦ δ u.1 u.2),
    (Finset.lt_inf'_iff ht_ne).mpr fun u _ ↦ hδ_pos u.1 u.2, fun p hp hdp ↦ ?_⟩
  have hsl : ∀ q ∈ S, IntervalIntegrable (fun u ↦ F q u) volume 0 1 := fun q hq ↦
    (hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hu ↦ ⟨hq, hu⟩).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hsl p hp) (hsl p₀ hp₀)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u ↦ F p u - F p₀ u) (C := ε / 2) fun u hu ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hu
      obtain ⟨w, hw, hwb⟩ := Set.mem_iUnion₂.mp (ht ⟨hu.1.le, hu.2⟩)
      have h1 := hδ_bd w.1 w.2 p hp
        (lt_of_lt_of_le hdp (Finset.inf'_le _ hw)) u ⟨hu.1.le, hu.2⟩ hwb
      have h2 := hδ_bd w.1 w.2 p₀ hp₀ (by simp [hδ_pos w.1 w.2]) u ⟨hu.1.le, hu.2⟩ hwb
      rw [Real.norm_eq_abs]
      linarith [abs_sub_le (F p u) (F p₀ w.1) (F p₀ u), abs_sub_comm (F p₀ u) (F p₀ w.1)]
  rw [Real.norm_eq_abs, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hbd; linarith

private lemma continuousOn_integral_moving {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {a b : X → ℝ} {F : X → ℝ → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hF : ContinuousOn (fun q : X × ℝ ↦ F q.1 q.2)
      {q : X × ℝ | q.1 ∈ S ∧ q.2 ∈ Set.uIcc (a q.1) (b q.1)}) :
    ContinuousOn (fun p ↦ ∫ y in a p..b p, F p y) S := by
  have hfst : ContinuousOn (fun q : X × ℝ ↦ q.1) (S ×ˢ Set.Icc (0 : ℝ) 1) := continuousOn_fst
  have hG : ContinuousOn (fun q : X × ℝ ↦ F q.1 ((b q.1 - a q.1) * q.2 + a q.1))
      (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hF.comp (hfst.prodMk ((((hb.comp hfst fun _ hq ↦ hq.1).sub
      (ha.comp hfst fun _ hq ↦ hq.1)).mul continuousOn_snd).add
      (ha.comp hfst fun _ hq ↦ hq.1))) fun ⟨p, u⟩ ⟨hp, hu0, hu1⟩ ↦ ⟨hp, ?_⟩
    rcases le_total (a p) (b p) with hle | hle <;>
      [rw [Set.uIcc_of_le hle]; rw [Set.uIcc_of_ge hle]] <;>
      · change (b p - a p) * u + a p ∈ Set.Icc _ _; exact ⟨by nlinarith, by nlinarith⟩
  refine ((hb.sub ha).mul (continuousOn_integral_unit
    (F := fun p u ↦ F p ((b p - a p) * u + a p)) hG)).congr fun p _ ↦ ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  by_cases h : b p - a p = 0
  · rw [show a p = b p by linarith, sub_self, zero_mul, intervalIntegral.integral_same]
  · have ha' := intervalIntegral.integral_comp_mul_add (f := F p) h (a p) (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at ha'
    rw [ha', mul_inv_cancel_left₀ h]

private lemma ibp_twice_interval {a b : ℝ} (hab : a ≤ b) {k k' k'' u u' u'' : ℝ → ℝ}
    (hk : ContinuousOn k (Set.Icc a b)) (hk' : ContinuousOn k' (Set.Icc a b))
    (hk'' : ContinuousOn k'' (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b))
    (hu' : ContinuousOn u' (Set.Icc a b)) (hu'' : ContinuousOn u'' (Set.Icc a b))
    (hdk : ∀ y ∈ Set.Ioo a b, HasDerivAt k (k' y) y)
    (hdk' : ∀ y ∈ Set.Ioo a b, HasDerivAt k' (k'' y) y)
    (hdu : ∀ y ∈ Set.Ioo a b, HasDerivAt u (u' y) y)
    (hdu' : ∀ y ∈ Set.Ioo a b, HasDerivAt u' (u'' y) y) :
    ∫ y in a..b, k y * u'' y =
      (k b * u' b - k a * u' a) - (k' b * u b - k' a * u a) + ∫ y in a..b, k'' y * u y := by
  have hi : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Set.Icc a b) → ContinuousOn g (Set.Icc a b) →
      IntervalIntegrable (fun y ↦ f y * g y) volume a b := fun {f g} hf hg ↦
    ((hf.mul hg).congr fun _ _ ↦ rfl).intervalIntegrable_of_Icc hab
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hk.mul hu')
    (fun y hy ↦ (hdk y hy).mul (hdu' y hy)) ((hi hk' hu').add (hi hk hu''))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hk'.mul hu)
    (fun y hy ↦ (hdk' y hy).mul (hdu y hy)) ((hi hk'' hu).add (hi hk' hu'))
  rw [intervalIntegral.integral_add (hi hk' hu') (hi hk hu'')] at h1
  rw [intervalIntegral.integral_add (hi hk'' hu) (hi hk' hu')] at h2
  simp only [Pi.mul_apply] at h1 h2; linarith

private lemma cont_fst {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (a : ℝ) : Continuous (fun y ↦ K a y) := hK.comp (continuous_const.prodMk continuous_id)

private lemma cont_snd {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (b : ℝ) : Continuous (fun x ↦ K x b) := hK.comp (continuous_id.prodMk continuous_const)

private lemma cont_diag {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun x ↦ K x x) := hK.comp (continuous_id.prodMk continuous_id)

private lemma ibp_twice_goursat {σ a b : ℝ} (hab : a ≤ b) {u u' u'' : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hu' : ContinuousOn u' (Set.Icc a b))
    (hu'' : ContinuousOn u'' (Set.Icc a b))
    (hdu : ∀ y ∈ Set.Ioo a b, HasDerivAt u (u' y) y)
    (hdu' : ∀ y ∈ Set.Ioo a b, HasDerivAt u' (u'' y) y) :
    ∫ y in a..b, goursatKernel (-σ) a y * u'' y =
      (goursatKernel (-σ) a b * u' b - goursatKernel (-σ) a a * u' a) -
      (goursatKernelDv (-σ) a b * u b - goursatKernelDv (-σ) a a * u a) +
      ((∫ y in a..b, goursatKernelDuu (-σ) a y * u y) -
        σ * ∫ y in a..b, goursatKernel (-σ) a y * u y) := by
  have hibp := ibp_twice_interval hab
    (cont_fst (continuous_goursatKernel (-σ)) a).continuousOn
    (cont_fst (continuous_goursatKernelDv (-σ)) a).continuousOn
    (cont_fst (continuous_goursatKernelDvv (-σ)) a).continuousOn hu hu' hu''
    (fun y _ ↦ hasDerivAt_goursatKernel_snd (-σ) a y)
    (fun y _ ↦ hasDerivAt_goursatKernelDv_snd (-σ) a y) hdu hdu'
  have hi_duu : IntervalIntegrable (fun y ↦ goursatKernelDuu (-σ) a y * u y) volume a b :=
    ((cont_fst (continuous_goursatKernelDuu (-σ)) a).continuousOn.mul
      hu).intervalIntegrable_of_Icc hab
  have hi_k : IntervalIntegrable (fun y ↦ σ * (goursatKernel (-σ) a y * u y)) volume a b :=
    (continuousOn_const.mul ((cont_fst (continuous_goursatKernel (-σ)) a).continuousOn.mul
      hu)).intervalIntegrable_of_Icc hab
  have hp (y : ℝ) : goursatKernelDvv (-σ) a y * u y =
      goursatKernelDuu (-σ) a y * u y - σ * (goursatKernel (-σ) a y * u y) := by
    have h := goursatKernel_goursat_pde (-σ) a y; rw [neg_neg] at h; linear_combination -u y * h
  rw [intervalIntegral.integral_congr fun y _ ↦ hp y,
    intervalIntegral.integral_sub hi_duu hi_k, intervalIntegral.integral_const_mul] at hibp
  exact hibp

private lemma int_goursat_mul {K₁ K₂ : ℝ → ℝ → ℝ}
    (h₁ : Continuous (fun p : ℝ × ℝ ↦ K₁ p.1 p.2))
    (h₂ : Continuous (fun p : ℝ × ℝ ↦ K₂ p.1 p.2)) (c a x b : ℝ) :
    IntervalIntegrable (fun y ↦ c * (K₁ a y * K₂ y b)) volume x b :=
  (continuous_const.mul ((cont_fst h₁ a).mul (cont_snd h₂ b))).intervalIntegrable x b

private lemma int_neg_mul (K f : ℝ → ℝ) (x H : ℝ) :
    (∫ y in x..H, -K y * f y) = -(∫ y in x..H, K y * f y) := by
  rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma slice_cont {f : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {P : ℝ → Prop}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      {p : ℝ × ℝ | P p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2})
    {t : ℝ} (ht : P t) : ContinuousOn (fun x ↦ f x t) (Set.Icc 0 (H t)) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨ht, hy.1, hy.2⟩

private lemma neg_goursatKernel_pde (σ x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun u ↦ -goursatKernel σ u y) ξ) x -
      deriv (fun η ↦ deriv (fun v ↦ -goursatKernel σ x v) η) y =
      -σ * (-goursatKernel σ x y) := by
  rw [show (fun ξ ↦ deriv (fun u ↦ -goursatKernel σ u y) ξ) = fun ξ ↦ -goursatKernelDu σ ξ y
      from funext fun ξ ↦ (hasDerivAt_goursatKernel_fst σ ξ y).fun_neg.deriv,
    show (fun η ↦ deriv (fun v ↦ -goursatKernel σ x v) η) = fun η ↦ -goursatKernelDv σ x η
      from funext fun η ↦ (hasDerivAt_goursatKernel_snd σ x η).fun_neg.deriv,
    (hasDerivAt_goursatKernelDu_fst σ x y).fun_neg.deriv,
    (hasDerivAt_goursatKernelDv_snd σ x y).fun_neg.deriv]
  linarith [goursatKernel_goursat_pde σ x y]

/-! ### 2. Backstepping Kernels, Gain Conditions, and Perturbation `f` -/

/-- Inverse-transformation Volterra kernel `q(x, y) = -goursatKernel (lam / Di) x y`. -/
def seaIceKernelQ (Di lam x y : ℝ) : ℝ := -goursatKernel (lam / Di) x y

/-- Definitional unfolding of `seaIceKernelQ`. -/
theorem seaIceKernelQ_def (Di lam x y : ℝ) :
    seaIceKernelQ Di lam x y = -goursatKernel (lam / Di) x y := by rfl

/-- Inverse-transformation scalar coupling kernel `ψ(x, H) = (Di / β) q(x, H)`. -/
def seaIceKernelPsi (Di β lam x Ht : ℝ) : ℝ := (Di / β) * seaIceKernelQ Di lam x Ht

/-- Definitional unfolding of `seaIceKernelPsi`. -/
theorem seaIceKernelPsi_def (Di β lam x Ht : ℝ) :
    seaIceKernelPsi Di β lam x Ht = (Di / β) * seaIceKernelQ Di lam x Ht := by rfl

/-- Forward-transformation Volterra kernel `r(x, y) = -goursatKernel (-(lam / Di)) x y`. -/
def seaIceKernelR (Di lam x y : ℝ) : ℝ := -goursatKernel (-(lam / Di)) x y

/-- Definitional unfolding of `seaIceKernelR`. -/
theorem seaIceKernelR_def (Di lam x y : ℝ) :
    seaIceKernelR Di lam x y = -goursatKernel (-(lam / Di)) x y := by rfl

/-- Forward-transformation scalar coupling kernel `φ(x, H) = (Di / β) r(x, H)`. -/
def seaIceKernelPhi (Di β lam x Ht : ℝ) : ℝ := (Di / β) * seaIceKernelR Di lam x Ht

/-- Definitional unfolding of `seaIceKernelPhi`. -/
theorem seaIceKernelPhi_def (Di β lam x Ht : ℝ) :
    seaIceKernelPhi Di β lam x Ht = (Di / β) * seaIceKernelR Di lam x Ht := by rfl

/-- Joint continuity of `seaIceKernelQ` on `ℝ × ℝ`. -/
theorem continuous_seaIceKernelQ (Di lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ seaIceKernelQ Di lam p.1 p.2) :=
  (continuous_goursatKernel (lam / Di)).neg

/-- Joint continuity of `seaIceKernelPsi` on `ℝ × ℝ`. -/
theorem continuous_seaIceKernelPsi (Di β lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ seaIceKernelPsi Di β lam p.1 p.2) :=
  continuous_const.mul (continuous_seaIceKernelQ Di lam)

/-- Joint continuity of `seaIceKernelR` on `ℝ × ℝ`. -/
theorem continuous_seaIceKernelR (Di lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ seaIceKernelR Di lam p.1 p.2) :=
  (continuous_goursatKernel (-(lam / Di))).neg

/-- Joint continuity of `seaIceKernelPhi` on `ℝ × ℝ`. -/
theorem continuous_seaIceKernelPhi (Di β lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ seaIceKernelPhi Di β lam p.1 p.2) :=
  continuous_const.mul (continuous_seaIceKernelR Di lam)

/-- Modified Bessel formula for `q(x, y)` on `0 < (lam / Di) * (y ^ 2 - x ^ 2)`. -/
theorem seaIceKernelQ_eq_besselI {Di lam x y : ℝ} (hz : 0 < (lam / Di) * (y ^ 2 - x ^ 2)) :
    seaIceKernelQ Di lam x y =
      -(lam / Di) * x * (Real.besselI 1 (Real.sqrt ((lam / Di) * (y ^ 2 - x ^ 2))) /
        Real.sqrt ((lam / Di) * (y ^ 2 - x ^ 2))) := by
  rw [seaIceKernelQ_def, goursatKernel_eq_besselI hz]; ring

/-- Modified Bessel formula for `ψ(x, H)` on `0 < (lam / Di) * (Ht ^ 2 - x ^ 2)`. -/
theorem seaIceKernelPsi_eq_besselI {Di β lam x Ht : ℝ} (hDi : Di ≠ 0)
    (hz : 0 < (lam / Di) * (Ht ^ 2 - x ^ 2)) :
    seaIceKernelPsi Di β lam x Ht =
      -(lam / β) * x * (Real.besselI 1 (Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) /
        Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) := by
  rw [seaIceKernelPsi_def, seaIceKernelQ_eq_besselI hz]; field_simp [hDi]

/-- Bessel `J₁` formula for `r(x, y)` on `0 < (lam / Di) * (y ^ 2 - x ^ 2)`. -/
theorem seaIceKernelR_eq_besselJ {Di lam x y : ℝ} (hz : 0 < (lam / Di) * (y ^ 2 - x ^ 2)) :
    seaIceKernelR Di lam x y =
      (lam / Di) * x * (Real.besselJ 1 (Real.sqrt ((lam / Di) * (y ^ 2 - x ^ 2))) /
        Real.sqrt ((lam / Di) * (y ^ 2 - x ^ 2))) := by
  rw [seaIceKernelR_def, goursatKernel_eq_besselJ (by simpa only [neg_neg] using hz)]
  simp only [neg_neg]; ring

/-- Bessel `J₁` formula for `φ(x, H)` on `0 < (lam / Di) * (Ht ^ 2 - x ^ 2)`. -/
theorem seaIceKernelPhi_eq_besselJ {Di β lam x Ht : ℝ} (hDi : Di ≠ 0)
    (hz : 0 < (lam / Di) * (Ht ^ 2 - x ^ 2)) :
    seaIceKernelPhi Di β lam x Ht =
      (lam / β) * x * (Real.besselJ 1 (Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) /
        Real.sqrt ((lam / Di) * (Ht ^ 2 - x ^ 2))) := by
  rw [seaIceKernelPhi_def, seaIceKernelR_eq_besselJ hz]; field_simp [hDi]

/-- Boundary condition `q(0, y) = 0`. -/
@[simp] theorem seaIceKernelQ_zero_left (Di lam y : ℝ) : seaIceKernelQ Di lam 0 y = 0 := by
  rw [seaIceKernelQ_def, goursatKernel_zero_left, neg_zero]

/-- Diagonal value `q(x, x) = -(lam / (2 * Di)) * x`. -/
theorem seaIceKernelQ_diag (Di lam x : ℝ) : seaIceKernelQ Di lam x x = -(lam / (2 * Di)) * x := by
  rw [seaIceKernelQ_def, goursatKernel_diag]; ring

/-- Diagonal derivative condition `d/dx q(x, x) = -(lam / (2 * Di))`. -/
theorem hasDerivAt_seaIceKernelQ_diag (Di lam x : ℝ) :
    HasDerivAt (fun ξ ↦ seaIceKernelQ Di lam ξ ξ) (-(lam / (2 * Di))) x := by
  simpa only [seaIceKernelQ_diag, mul_one] using (hasDerivAt_id' x).const_mul (-(lam / (2 * Di)))

/-- Goursat PDE for `q`: `q_xx(x, y) - q_yy(x, y) = -(lam / Di) * q(x, y)`. -/
theorem seaIceKernelQ_pde (Di lam x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun u ↦ seaIceKernelQ Di lam u y) ξ) x -
      deriv (fun η ↦ deriv (fun v ↦ seaIceKernelQ Di lam x v) η) y =
      -(lam / Di) * seaIceKernelQ Di lam x y := by
  simpa only [seaIceKernelQ_def] using neg_goursatKernel_pde (lam / Di) x y

/-- Coupling condition `β * ψ(x, H) = Di * q(x, H)`. -/
theorem seaIceKernelPsi_coupling {Di β lam x Ht : ℝ} (hβ : β ≠ 0) :
    β * seaIceKernelPsi Di β lam x Ht = Di * seaIceKernelQ Di lam x Ht := by
  rw [seaIceKernelPsi_def]; field_simp [hβ]

/-- Boundary condition `r(0, y) = 0`. -/
@[simp] theorem seaIceKernelR_zero_left (Di lam y : ℝ) : seaIceKernelR Di lam 0 y = 0 := by
  rw [seaIceKernelR_def, goursatKernel_zero_left, neg_zero]

/-- Diagonal value `r(x, x) = (lam / (2 * Di)) * x`. -/
theorem seaIceKernelR_diag (Di lam x : ℝ) : seaIceKernelR Di lam x x = (lam / (2 * Di)) * x := by
  rw [seaIceKernelR_def, goursatKernel_diag]; ring

/-- Diagonal derivative condition `d/dx r(x, x) = lam / (2 * Di)`. -/
theorem hasDerivAt_seaIceKernelR_diag (Di lam x : ℝ) :
    HasDerivAt (fun ξ ↦ seaIceKernelR Di lam ξ ξ) (lam / (2 * Di)) x := by
  simpa only [seaIceKernelR_diag, mul_one] using (hasDerivAt_id' x).const_mul (lam / (2 * Di))

/-- Goursat PDE for `r`: `r_xx(x, y) - r_yy(x, y) = (lam / Di) * r(x, y)`. -/
theorem seaIceKernelR_pde (Di lam x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun u ↦ seaIceKernelR Di lam u y) ξ) x -
      deriv (fun η ↦ deriv (fun v ↦ seaIceKernelR Di lam x v) η) y =
      (lam / Di) * seaIceKernelR Di lam x y := by
  simp only [seaIceKernelR_def]; rw [neg_goursatKernel_pde (-(lam / Di)) x y]; ring

/-- Coupling condition `β * φ(x, H) = Di * r(x, H)`. -/
theorem seaIceKernelPhi_coupling {Di β lam x Ht : ℝ} (hβ : β ≠ 0) :
    β * seaIceKernelPhi Di β lam x Ht = Di * seaIceKernelR Di lam x Ht := by
  rw [seaIceKernelPhi_def]; field_simp [hβ]

/-- Gain derivation identity for `p₁`:
`p₁(x, H) = -Di (ε q_y(x, H) + ψ_xx(x, H)) - c ψ(x, H)`. -/
theorem seaIceGainP1_cond {Di β lam c ε x Ht : ℝ} (hDi : Di ≠ 0) (hβ : β ≠ 0) :
    seaIceGainP1 Di β lam c ε x Ht =
      -Di * (ε * deriv (fun y ↦ seaIceKernelQ Di lam x y) Ht +
          deriv (fun ξ ↦ deriv (fun u ↦ seaIceKernelPsi Di β lam u Ht) ξ) x) -
        c * seaIceKernelPsi Di β lam x Ht := by
  simp only [seaIceKernelPsi_def, seaIceKernelQ_def]
  rw [(hasDerivAt_goursatKernel_snd (lam / Di) x Ht).fun_neg.deriv,
    show (fun ξ ↦ deriv (fun u ↦ (Di / β) * -goursatKernel (lam / Di) u Ht) ξ) =
      fun ξ ↦ (Di / β) * -goursatKernelDu (lam / Di) ξ Ht from funext fun ξ ↦
      ((hasDerivAt_goursatKernel_fst (lam / Di) ξ Ht).fun_neg.const_mul (Di / β)).deriv,
    ((hasDerivAt_goursatKernelDu_fst (lam / Di) x Ht).fun_neg.const_mul (Di / β)).deriv,
    seaIceGainP1_def, goursatKernel_def, goursatKernelDv_def, goursatKernelDuu_def]
  field_simp [hDi, hβ]; ring

/-- Gain derivation identity for `p₂`: `p₂ = ψ(0, H)`. -/
theorem seaIceGainP2_cond (Di β lam Ht : ℝ) : seaIceGainP2 = seaIceKernelPsi Di β lam 0 Ht := by
  rw [seaIceGainP2_def, seaIceKernelPsi_def, seaIceKernelQ_zero_left, mul_zero]

/-- Gain derivation identity for `p₃`: `p₃(H) = ψ(H, H) - ε`. -/
theorem seaIceGainP3_cond {Di β lam ε Ht : ℝ} (hDi : Di ≠ 0) :
    seaIceGainP3 β lam ε Ht = seaIceKernelPsi Di β lam Ht Ht - ε := by
  rw [seaIceGainP3_def, seaIceKernelPsi_def, seaIceKernelQ_diag]; field_simp [hDi]

/-- Gain derivation identity for `p₄` (exact cancellation):
`p₄Exact(H) = c - β (ε q(H, H) - ψ_x(H, H))`. -/
theorem seaIceGainP4Exact_cond {Di β lam c ε Ht : ℝ} (hDi : Di ≠ 0) (hβ : β ≠ 0) :
    seaIceGainP4Exact Di β lam c ε Ht =
      c - β * (ε * seaIceKernelQ Di lam Ht Ht -
        deriv (fun ξ ↦ seaIceKernelPsi Di β lam ξ Ht) Ht) := by
  simp only [seaIceKernelPsi_def, seaIceKernelQ_def]
  rw [((hasDerivAt_goursatKernel_fst (lam / Di) Ht Ht).fun_neg.const_mul (Di / β)).deriv,
    seaIceGainP4Exact_def, goursatKernel_diag, goursatKernelDu_diag]
  field_simp [hDi, hβ]; ring

/-- Exact moving-boundary perturbation kernel `f(x, H) = -r(x, H) p₃(H) + φ_H(x, H)`. -/
def seaIcePerturbationF (Di β lam ε x Ht : ℝ) : ℝ :=
  -seaIceKernelR Di lam x Ht * seaIceGainP3 β lam ε Ht -
    (Di / β) * goursatKernelDv (-(lam / Di)) x Ht

/-- Definitional unfolding of `seaIcePerturbationF`. -/
theorem seaIcePerturbationF_def (Di β lam ε x Ht : ℝ) :
    seaIcePerturbationF Di β lam ε x Ht =
      -seaIceKernelR Di lam x Ht * seaIceGainP3 β lam ε Ht -
        (Di / β) * goursatKernelDv (-(lam / Di)) x Ht := by rfl

/-- Literal printed perturbation `r(x, H) p₃(H) + φ_H(x, H)` from `\eqref{Ch7:fsol}`. -/
def seaIcePerturbationFLit (Di β lam ε x Ht : ℝ) : ℝ :=
  seaIceKernelR Di lam x Ht * seaIceGainP3 β lam ε Ht -
    (Di / β) * goursatKernelDv (-(lam / Di)) x Ht

/-- Definitional unfolding of `seaIcePerturbationFLit`. -/
theorem seaIcePerturbationFLit_def (Di β lam ε x Ht : ℝ) :
    seaIcePerturbationFLit Di β lam ε x Ht =
      seaIceKernelR Di lam x Ht * seaIceGainP3 β lam ε Ht -
        (Di / β) * goursatKernelDv (-(lam / Di)) x Ht := by rfl

/-- Joint continuity of `seaIcePerturbationF` on `ℝ × ℝ`. -/
theorem continuous_seaIcePerturbationF (Di β lam ε : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ seaIcePerturbationF Di β lam ε p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ seaIcePerturbationF Di β lam ε p.1 p.2) =
      fun p ↦ -seaIceKernelR Di lam p.1 p.2 * (-(lam / (2 * β)) * p.2 - ε) -
        (Di / β) * goursatKernelDv (-(lam / Di)) p.1 p.2 from
      funext fun p ↦ by rw [seaIcePerturbationF_def, seaIceGainP3_def]]
  exact ((continuous_seaIceKernelR Di lam).neg.mul
    ((continuous_const.mul continuous_snd).sub continuous_const)).sub
    (continuous_const.mul (continuous_goursatKernelDv (-(lam / Di))))

/-- Derivative expression `f(x, H) = -r(x, H) p₃(H) + φ_H(x, H)`. -/
theorem seaIcePerturbationF_eq_deriv (Di β lam ε x Ht : ℝ) :
    seaIcePerturbationF Di β lam ε x Ht =
      -seaIceKernelR Di lam x Ht * seaIceGainP3 β lam ε Ht +
        deriv (fun h ↦ seaIceKernelPhi Di β lam x h) Ht := by
  simp only [seaIceKernelPhi_def, seaIceKernelR_def, seaIcePerturbationF_def]
  rw [((hasDerivAt_goursatKernel_snd (-(lam / Di)) x Ht).fun_neg.const_mul (Di / β)).deriv]; ring

/-- Derivative expression for the literal printed perturbation `r(x, H) p₃(H) + φ_H(x, H)`. -/
theorem seaIcePerturbationFLit_eq_deriv (Di β lam ε x Ht : ℝ) :
    seaIcePerturbationFLit Di β lam ε x Ht =
      seaIceKernelR Di lam x Ht * seaIceGainP3 β lam ε Ht +
        deriv (fun h ↦ seaIceKernelPhi Di β lam x h) Ht := by
  simp only [seaIceKernelPhi_def, seaIceKernelR_def, seaIcePerturbationFLit_def]
  rw [((hasDerivAt_goursatKernel_snd (-(lam / Di)) x Ht).fun_neg.const_mul (Di / β)).deriv]; ring

/-- Exact verification of the Volterra integral condition `\eqref{Ch7:fcond}`:
`f(x, H) + ε q(x, H) + ψ_H(x, H) = ∫ y in x..H, q(x, y) f(y, H)`. -/
theorem seaIcePerturbationF_cond {Di β lam ε x Ht : ℝ} (hDi : Di ≠ 0) (hβ : β ≠ 0)
    (hx : x ∈ Set.uIcc 0 Ht) :
    seaIcePerturbationF Di β lam ε x Ht + ε * seaIceKernelQ Di lam x Ht +
      deriv (fun h ↦ seaIceKernelPsi Di β lam x h) Ht =
      ∫ y in x..Ht, seaIceKernelQ Di lam x y * seaIcePerturbationF Di β lam ε y Ht := by
  set σ : ℝ := lam / Di
  let g : ℝ → ℝ := fun u ↦ ε * goursatKernel σ u Ht + (Di / β) * goursatKernelDv σ u Ht
  have hf_eq : ∀ u : ℝ, seaIcePerturbationF Di β lam ε u Ht =
      g u + ∫ z in u..Ht, goursatKernel (-σ) u z * g z := fun u ↦ by
    have hi : ∀ {K : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) → ∀ c,
        IntervalIntegrable (fun y ↦ c * (goursatKernel (-σ) u y * K y Ht)) volume u Ht :=
      fun hK c ↦ int_goursat_mul (continuous_goursatKernel (-σ)) hK c u u Ht
    rw [show (fun z ↦ goursatKernel (-σ) u z * g z) = fun z ↦ ε * (goursatKernel (-σ) u z *
          goursatKernel σ z Ht) + (Di / β) * (goursatKernel (-σ) u z * goursatKernelDv σ z Ht)
          from funext fun z ↦ by simp only [g]; ring,
      intervalIntegral.integral_add (hi (continuous_goursatKernel σ) ε)
        (hi (continuous_goursatKernelDv σ) (Di / β)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      eq_neg_of_add_eq_zero_right (goursatKernel_resolvent_symm σ u Ht),
      eq_neg_of_add_eq_zero_right (goursatKernel_resolvent_deriv_snd σ u Ht),
      seaIcePerturbationF_def, seaIceKernelR_def, seaIceGainP3_def, goursatKernel_diag]
    simp only [g, σ]; field_simp [hDi, hβ]; ring
  have hinv := volterra_upper_inv (σ := -σ) (H := Ht) (f := g)
    (((continuous_const.mul (cont_snd (continuous_goursatKernel σ) Ht)).add
      (continuous_const.mul (cont_snd (continuous_goursatKernelDv σ) Ht))).continuousOn) hx
  simp only [neg_neg] at hinv
  rw [show (fun y ↦ seaIceKernelQ Di lam x y * seaIcePerturbationF Di β lam ε y Ht) =
      fun y ↦ -(goursatKernel σ x y * (g y + ∫ z in y..Ht, goursatKernel (-σ) y z * g z)) from
        funext fun y ↦ by rw [seaIceKernelQ_def, hf_eq y]; ring,
    intervalIntegral.integral_neg, hf_eq x,
    show deriv (fun h ↦ seaIceKernelPsi Di β lam x h) Ht = -(Di / β) * goursatKernelDv σ x Ht from
      by simp only [seaIceKernelPsi_def, seaIceKernelQ_def, σ]
         rw [((hasDerivAt_goursatKernel_snd σ x Ht).fun_neg.const_mul (Di / β)).deriv]; ring]
  simp only [seaIceKernelQ_def, g, σ] at hinv ⊢; linarith

/-! ### 3. Forward/Inverse Transformations, Invertibility, and Continuity -/

/-- Forward Volterra backstepping transformation `\eqref{Ch7:trs2}` mapping `(Ttilde, Htilde)`
to the target temperature variable `w`. -/
def seaIceTargetW (Di β lam : ℝ) (H : ℝ → ℝ) (Ttilde : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  Ttilde x t - (∫ y in x..H t, seaIceKernelR Di lam x y * Ttilde y t) -
    seaIceKernelPhi Di β lam x (H t) * Htilde t

/-- Definitional unfolding of `seaIceTargetW`. -/
theorem seaIceTargetW_def (Di β lam : ℝ) (H : ℝ → ℝ) (Ttilde : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (x t : ℝ) :
    seaIceTargetW Di β lam H Ttilde Htilde x t =
      Ttilde x t - (∫ y in x..H t, seaIceKernelR Di lam x y * Ttilde y t) -
        seaIceKernelPhi Di β lam x (H t) * Htilde t := by rfl

/-- Inverse Volterra backstepping transformation `\eqref{Ch7:trs1}` mapping `(w, Htilde)`
back to the estimation error `Ttilde`. -/
def seaIceErrorFromTarget (Di β lam : ℝ) (H : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  w x t - (∫ y in x..H t, seaIceKernelQ Di lam x y * w y t) -
    seaIceKernelPsi Di β lam x (H t) * Htilde t

/-- Definitional unfolding of `seaIceErrorFromTarget`. -/
theorem seaIceErrorFromTarget_def (Di β lam : ℝ) (H : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ)
    (x t : ℝ) :
    seaIceErrorFromTarget Di β lam H w Htilde x t =
      w x t - (∫ y in x..H t, seaIceKernelQ Di lam x y * w y t) -
        seaIceKernelPsi Di β lam x (H t) * Htilde t := by rfl

private lemma volterra_signed_inv {σ Di β H c : ℝ} (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Set.uIcc 0 H)) {x : ℝ} (hx : x ∈ Set.uIcc 0 H)
    (hg : ∀ u, g u = f u - (∫ z in u..H, -goursatKernel σ u z * f z) -
      (Di / β) * (-goursatKernel σ u H) * c) :
    g x - (∫ y in x..H, -goursatKernel (-σ) x y * g y) -
      (Di / β) * (-goursatKernel (-σ) x H) * c = f x := by
  have hg' : ∀ u, g u = f u + (∫ z in u..H, goursatKernel σ u z * f z) +
      ((Di / β) * c) * goursatKernel σ u H := fun u ↦ by
    rw [hg u, int_neg_mul (goursatKernel σ u)]; ring
  have hf_sub := hf.mono (Set.uIcc_subset_uIcc hx Set.right_mem_uIcc)
  have hvol_cont : ContinuousOn
      (fun y ↦ f y + ∫ z in y..H, goursatKernel σ y z * f z) (Set.uIcc x H) :=
    hf_sub.add (continuousOn_integral_moving continuousOn_id continuousOn_const
      ((continuous_goursatKernel σ).continuousOn.mul (hf_sub.comp continuousOn_snd
        fun _ hq ↦ Set.uIcc_subset_uIcc hq.1 Set.right_mem_uIcc hq.2)))
  have hi1 : IntervalIntegrable
      (fun y ↦ goursatKernel (-σ) x y * (f y + ∫ z in y..H, goursatKernel σ y z * f z))
      volume x H :=
    ((cont_fst (continuous_goursatKernel (-σ)) x).continuousOn.mul hvol_cont).intervalIntegrable
  rw [hg' x, int_neg_mul (goursatKernel (-σ) x),
    show (fun y ↦ goursatKernel (-σ) x y * g y) = fun y ↦
        goursatKernel (-σ) x y * (f y + ∫ z in y..H, goursatKernel σ y z * f z) +
          ((Di / β) * c) * (goursatKernel (-σ) x y * goursatKernel σ y H) from
      funext fun y ↦ by rw [hg' y]; ring,
    intervalIntegral.integral_add hi1 (int_goursat_mul (continuous_goursatKernel (-σ))
      (continuous_goursatKernel σ) ((Di / β) * c) x x H),
    intervalIntegral.integral_const_mul,
    eq_neg_of_add_eq_zero_right (goursatKernel_resolvent_symm σ x H)]
  linarith [volterra_upper_inv (σ := σ) (H := H) hf hx]

/-- Exact left invertibility: applying `\eqref{Ch7:trs1}` to `w = seaIceTargetW ...`
recovers `Ttilde`. -/
theorem seaIceTarget_left_inv {Di β lam : ℝ} {H : ℝ → ℝ} {Ttilde : ℝ → ℝ → ℝ}
    {Htilde : ℝ → ℝ} {x t : ℝ} (hT : ContinuousOn (fun y ↦ Ttilde y t) (Set.uIcc 0 (H t)))
    (hx : x ∈ Set.uIcc 0 (H t)) :
    seaIceErrorFromTarget Di β lam H (seaIceTargetW Di β lam H Ttilde Htilde) Htilde x t =
      Ttilde x t := by
  simpa only [seaIceErrorFromTarget_def, seaIceKernelPsi_def, seaIceKernelQ_def, neg_neg] using
    volterra_signed_inv (σ := -(lam / Di)) (Di := Di) (β := β) (H := H t) (c := Htilde t)
      (fun u ↦ Ttilde u t) (fun u ↦ seaIceTargetW Di β lam H Ttilde Htilde u t) hT hx
      fun u ↦ by simp only [seaIceTargetW_def, seaIceKernelPhi_def, seaIceKernelR_def]

/-- Exact right invertibility: applying `\eqref{Ch7:trs2}` to `Ttilde = seaIceErrorFromTarget ...`
recovers `w`. -/
theorem seaIceTarget_right_inv {Di β lam : ℝ} {H : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    {Htilde : ℝ → ℝ} {x t : ℝ} (hw : ContinuousOn (fun y ↦ w y t) (Set.uIcc 0 (H t)))
    (hx : x ∈ Set.uIcc 0 (H t)) :
    seaIceTargetW Di β lam H (seaIceErrorFromTarget Di β lam H w Htilde) Htilde x t = w x t := by
  simpa only [seaIceTargetW_def, seaIceKernelPhi_def, seaIceKernelR_def] using
    volterra_signed_inv (σ := lam / Di) (Di := Di) (β := β) (H := H t) (c := Htilde t)
      (fun u ↦ w u t) (fun u ↦ seaIceErrorFromTarget Di β lam H w Htilde u t) hw hx
      fun u ↦ by simp only [seaIceErrorFromTarget_def, seaIceKernelPsi_def, seaIceKernelQ_def]

private lemma continuousOn_integral_to_H {T : Set ℝ} (hT_sub : T ⊆ Set.Ici 0)
    {H : ℝ → ℝ} (hH : ContinuousOn H (Set.Ici 0))
    {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    {u : ℝ → ℝ → ℝ} (hu : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in p.1..H p.2, K p.1 y * u y p.2)
      {p : ℝ × ℝ | p.2 ∈ T ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} := by
  refine continuousOn_integral_moving continuousOn_fst
    (hH.comp continuousOn_snd fun (p : ℝ × ℝ) hp ↦ hT_sub hp.1)
    ((hK.comp_continuousOn ((continuous_fst.comp continuous_fst).prodMk
      continuous_snd).continuousOn).mul (hu.comp (continuous_snd.prodMk
      (continuous_snd.comp continuous_fst)).continuousOn fun ⟨⟨_, _⟩, _⟩ ⟨⟨ht, hx0, hxH⟩, hy⟩ ↦
      by rw [Set.uIcc_of_le hxH] at hy; exact ⟨hT_sub ht, hx0.trans hy.1, hy.2⟩))

private lemma continuousOn_integral_to_upper {b : ℝ} {K : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) (hu : ContinuousOn u (Set.Icc 0 b)) :
    ContinuousOn (fun x ↦ ∫ y in x..b, K x y * u y) (Set.Icc 0 b) := by
  refine continuousOn_integral_moving continuousOn_id continuousOn_const
    (hK.continuousOn.mul (hu.comp continuousOn_snd fun (q : ℝ × ℝ) hq ↦ ?_))
  have hq2 := hq.2; rw [Set.uIcc_of_le hq.1.2] at hq2; exact ⟨hq.1.1.trans hq2.1, hq2.2⟩

/-- Continuity of the transformed target state `w = seaIceTargetW ...` on
`{(x, t) | 0 ≤ t, 0 ≤ x ≤ H(t)}`. -/
theorem continuousOn_seaIceTargetW {Di β lam : ℝ} {H : ℝ → ℝ}
    {Ttilde : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Set.Ici 0))
    (hT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ttilde p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2})
    (hHt_cont : ContinuousOn Htilde (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ seaIceTargetW Di β lam H Ttilde Htilde p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  have hPhi := ((continuous_seaIceKernelPhi Di β lam).comp_continuousOn (continuousOn_fst.prodMk
    (hH_cont.comp continuousOn_snd (fun _ hp ↦ hp.1 : ∀ p ∈ S, p.2 ∈ Set.Ici 0)))).mul
    (hHt_cont.comp continuousOn_snd fun _ hp ↦ hp.1)
  exact ((hT_cont.sub (continuousOn_integral_to_H (T := Set.Ici 0) Subset.rfl hH_cont
    (continuous_seaIceKernelR Di lam) hT_cont)).sub hPhi).congr fun _ _ ↦ rfl

/-- Spatial slice continuity of `w = seaIceTargetW ...` on `[0, H(t)]` for `t ≥ 0`. -/
theorem continuousOn_seaIceTargetW_slice {Di β lam c ε : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hsys : IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde)
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ seaIceTargetW Di β lam H Ttilde Htilde x t) (Set.Icc 0 (H t)) := by
  have hT := slice_cont hsys.Ttilde_cont ht
  exact ((hT.sub (continuousOn_integral_to_upper (continuous_seaIceKernelR Di lam) hT)).sub
    ((cont_snd (continuous_seaIceKernelPhi Di β lam) (H t)).continuousOn.mul
      continuousOn_const)).congr fun _ _ ↦ rfl

/-! ### 4. Derivatives of `w`, Regularity, and Target System Reduction -/

/-- First spatial derivative formula `w_x(x, t)` of the transformed target state. -/
def seaIceTargetWx (Di β lam : ℝ) (H : ℝ → ℝ) (Ttilde Ttilde_x : ℝ → ℝ → ℝ)
    (Htilde : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Ttilde_x x t + seaIceKernelR Di lam x x * Ttilde x t +
    (∫ y in x..H t, goursatKernelDu (-(lam / Di)) x y * Ttilde y t) +
    (Di / β) * goursatKernelDu (-(lam / Di)) x (H t) * Htilde t

/-- Definitional unfolding of `seaIceTargetWx`. -/
theorem seaIceTargetWx_def (Di β lam : ℝ) (H : ℝ → ℝ) (Ttilde Ttilde_x : ℝ → ℝ → ℝ)
    (Htilde : ℝ → ℝ) (x t : ℝ) :
    seaIceTargetWx Di β lam H Ttilde Ttilde_x Htilde x t =
      Ttilde_x x t + seaIceKernelR Di lam x x * Ttilde x t +
        (∫ y in x..H t, goursatKernelDu (-(lam / Di)) x y * Ttilde y t) +
        (Di / β) * goursatKernelDu (-(lam / Di)) x (H t) * Htilde t := by rfl

/-- Second spatial derivative formula `w_xx(x, t)` of the transformed target state. -/
def seaIceTargetWxx (Di β lam : ℝ) (H : ℝ → ℝ)
    (Ttilde Ttilde_x Ttilde_xx : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Ttilde_xx x t + seaIceKernelR Di lam x x * Ttilde_x x t +
    (lam / (2 * Di) - goursatKernelDu (-(lam / Di)) x x) * Ttilde x t +
    (∫ y in x..H t, goursatKernelDuu (-(lam / Di)) x y * Ttilde y t) +
    (Di / β) * goursatKernelDuu (-(lam / Di)) x (H t) * Htilde t

/-- Definitional unfolding of `seaIceTargetWxx`. -/
theorem seaIceTargetWxx_def (Di β lam : ℝ) (H : ℝ → ℝ)
    (Ttilde Ttilde_x Ttilde_xx : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) (x t : ℝ) :
    seaIceTargetWxx Di β lam H Ttilde Ttilde_x Ttilde_xx Htilde x t =
      Ttilde_xx x t + seaIceKernelR Di lam x x * Ttilde_x x t +
        (lam / (2 * Di) - goursatKernelDu (-(lam / Di)) x x) * Ttilde x t +
        (∫ y in x..H t, goursatKernelDuu (-(lam / Di)) x y * Ttilde y t) +
        (Di / β) * goursatKernelDuu (-(lam / Di)) x (H t) * Htilde t := by rfl

/-- Time derivative formula `w_t(x, t)` of the transformed target state. -/
def seaIceTargetWt (Di β lam c ε : ℝ) (p₄ H : ℝ → ℝ)
    (Ttilde Ttilde_x Ttilde_xx : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Di * seaIceTargetWxx Di β lam H Ttilde Ttilde_x Ttilde_xx Htilde x t -
    lam * seaIceTargetW Di β lam H Ttilde Htilde x t -
    deriv H t * seaIcePerturbationF Di β lam ε x (H t) * Htilde t +
    seaIceKernelPhi Di β lam x (H t) * (p₄ t - seaIceGainP4Exact Di β lam c ε (H t)) * Htilde t

/-- Definitional unfolding of `seaIceTargetWt`. -/
theorem seaIceTargetWt_def (Di β lam c ε : ℝ) (p₄ H : ℝ → ℝ)
    (Ttilde Ttilde_x Ttilde_xx : ℝ → ℝ → ℝ) (Htilde : ℝ → ℝ) (x t : ℝ) :
    seaIceTargetWt Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Htilde x t =
      Di * seaIceTargetWxx Di β lam H Ttilde Ttilde_x Ttilde_xx Htilde x t -
        lam * seaIceTargetW Di β lam H Ttilde Htilde x t -
        deriv H t * seaIcePerturbationF Di β lam ε x (H t) * Htilde t +
        seaIceKernelPhi Di β lam x (H t) *
          (p₄ t - seaIceGainP4Exact Di β lam c ε (H t)) * Htilde t := by rfl

/-- Spatial slice continuity of `w_x = seaIceTargetWx ...` on `[0, H(t)]` for `t > 0`. -/
theorem continuousOn_seaIceTargetWx_slice {Di β lam c ε : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hsys : IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde)
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ seaIceTargetWx Di β lam H Ttilde Ttilde_x Htilde x t)
      (Set.Icc 0 (H t)) := by
  have hT := slice_cont hsys.Ttilde_cont ht.le
  exact ((((slice_cont hsys.Ttilde_x_cont ht).add ((cont_diag (continuous_seaIceKernelR
    Di lam)).continuousOn.mul hT)).add (continuousOn_integral_to_upper
    (continuous_goursatKernelDu (-(lam / Di))) hT)).add ((continuous_const.mul (cont_snd
    (continuous_goursatKernelDu (-(lam / Di))) (H t))).mul
    continuous_const).continuousOn).congr fun _ _ ↦ rfl

/-- Spatial slice continuity of `w_xx = seaIceTargetWxx ...` on `[0, H(t)]` for `t > 0`. -/
theorem continuousOn_seaIceTargetWxx_slice {Di β lam c ε : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hsys : IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde)
    {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ seaIceTargetWxx Di β lam H Ttilde Ttilde_x Ttilde_xx Htilde x t)
      (Set.Icc 0 (H t)) := by
  have hT := slice_cont hsys.Ttilde_cont ht.le
  exact (((((slice_cont hsys.Ttilde_xx_cont ht).add ((cont_diag (continuous_seaIceKernelR
    Di lam)).continuousOn.mul (slice_cont hsys.Ttilde_x_cont ht))).add ((continuousOn_const.sub
    (cont_diag (continuous_goursatKernelDu (-(lam / Di)))).continuousOn).mul hT)).add
    (continuousOn_integral_to_upper (continuous_goursatKernelDuu (-(lam / Di))) hT)).add
    ((continuous_const.mul (cont_snd (continuous_goursatKernelDuu (-(lam / Di)))
      (H t))).mul continuous_const).continuousOn).congr fun _ _ ↦ rfl

/-- Joint continuity of `w_t = seaIceTargetWt ...` on `{(x, t) | 0 < t, 0 ≤ x ≤ H(t)}`. -/
theorem continuousOn_seaIceTargetWt {Di β lam c ε M : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hp₄ : ContinuousOn p₄ (Set.Ioi 0)) (hdH : IsBoundedIceVelocity M H)
    (hsys : IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde) :
    ContinuousOn (fun p : ℝ × ℝ ↦
        seaIceTargetWt Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Htilde p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2} := by
  obtain ⟨_, hH_cont, hdH_cont, _⟩ := isBoundedIceVelocity_iff.mp hdH
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ H p.2}
  have hS : ∀ {f : ℝ → ℝ} {U}, ContinuousOn f U → (∀ p ∈ S, p.2 ∈ U) →
      ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) S := fun hf hU ↦ hf.comp continuousOn_snd hU
  have hH_snd : ContinuousOn (fun p : ℝ × ℝ ↦ H p.2) S := hS hH_cont fun _ hp ↦ hp.1.le
  have hHt_snd := hS hsys.Htilde_cont fun _ hp ↦ hp.1.le
  have hWxx : ContinuousOn (fun p : ℝ × ℝ ↦
      seaIceTargetWxx Di β lam H Ttilde Ttilde_x Ttilde_xx Htilde p.1 p.2) S :=
    ((((hsys.Ttilde_xx_cont.add (((cont_diag (continuous_seaIceKernelR Di lam)).comp
      continuous_fst).continuousOn.mul hsys.Ttilde_x_cont)).add (((continuousOn_const
      (c := lam / (2 * Di))).sub ((cont_diag (continuous_goursatKernelDu (-(lam / Di)))).comp
      continuous_fst).continuousOn).mul (hsys.Ttilde_cont.mono fun (p : ℝ × ℝ) hp ↦
      ⟨hp.1.le, hp.2⟩))).add (continuousOn_integral_to_H (T := Set.Ioi 0) (fun _ ht ↦ ht.le)
      hH_cont (continuous_goursatKernelDuu (-(lam / Di))) hsys.Ttilde_cont)).add
      (((continuousOn_const (c := Di / β)).mul ((continuous_goursatKernelDuu
        (-(lam / Di))).comp_continuousOn (continuousOn_fst.prodMk hH_snd))).mul
      hHt_snd)).congr fun _ _ ↦ rfl
  have hW : ContinuousOn (fun p : ℝ × ℝ ↦ seaIceTargetW Di β lam H Ttilde Htilde p.1 p.2) S :=
    (continuousOn_seaIceTargetW hH_cont hsys.Ttilde_cont hsys.Htilde_cont).mono
      fun (p : ℝ × ℝ) hp ↦ ⟨hp.1.le, hp.2⟩
  have hP4 : Continuous (seaIceGainP4Exact Di β lam c ε) := by
    rw [funext (seaIceGainP4Exact_def Di β lam c ε)]; fun_prop
  exact (((((continuousOn_const (c := Di)).mul hWxx).sub ((continuousOn_const (c := lam)).mul
    hW)).sub (((hS hdH_cont fun _ hp ↦ hp.1).mul ((continuous_seaIcePerturbationF Di β lam
    ε).comp_continuousOn (continuousOn_fst.prodMk hH_snd))).mul hHt_snd)).add
    ((((continuous_seaIceKernelPhi Di β lam).comp_continuousOn (continuousOn_fst.prodMk
    hH_snd)).mul ((hS hp₄ fun _ hp ↦ hp.1).sub (hP4.comp_continuousOn hH_snd))).mul
    hHt_snd)).congr fun _ _ ↦ rfl

private lemma hasDerivAt_lower_kernel_Ttilde {A H : ℝ} {T : ℝ → ℝ}
    (hT : ContinuousOn T (Set.Icc A H)) {K Kx : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKx : Continuous (fun p : ℝ × ℝ ↦ Kx p.1 p.2))
    (hd : ∀ ξ y, HasDerivAt (fun u ↦ K u y) (Kx ξ y) ξ) {x : ℝ} (hx : x ∈ Set.Ioo A H) :
    HasDerivAt (fun ξ ↦ ∫ y in ξ..H, K ξ y * T y)
      (-(K x x * T x) + ∫ y in x..H, Kx x y * T y) x := by
  set δ : ℝ := min (x - A) (H - x) / 2
  have hδ_le : δ ≤ (x - A) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have mul_cont : ∀ {M : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2) →
      ContinuousOn (fun p : ℝ × ℝ ↦ M p.1 p.2 * T p.2)
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (x - δ) (x + δ) ∧ p.1 ≤ p.2 ∧ p.2 ≤ H} := fun hM ↦
    hM.continuousOn.mul (hT.comp continuousOn_snd
      fun ⟨v, y⟩ ⟨⟨hv1, _⟩, hvy, hyH⟩ ↦ ⟨(by linarith : A ≤ v).trans hvy, hyH⟩)
  exact hasDerivAt_integral_lower_self (by positivity [sub_pos.mpr hx.1, sub_pos.mpr hx.2]) hx.2
    (mul_cont hK) (mul_cont hKx) fun ξ y _ _ _ ↦ (hd ξ y).mul_const _

private lemma goursatKernel_resolvent_duu {σ x H : ℝ} (hxH : x < H) :
    goursatKernelDuu σ x H + ∫ y in x..H, goursatKernel (-σ) x y * goursatKernelDuu σ y H =
      -goursatKernelDuu (-σ) x H + goursatKernel (-σ) x H * goursatKernelDu σ H H -
        goursatKernelDv (-σ) x H * goursatKernel σ H H + σ * goursatKernel (-σ) x H := by
  have hk_snd := cont_snd (continuous_goursatKernel σ) H
  let F₁ : ℝ → ℝ := fun u ↦ goursatKernelDu σ u H + goursatKernelDu (-σ) u H -
    goursatKernel (-σ) u u * goursatKernel σ u H +
    ∫ y in u..H, goursatKernelDu (-σ) u y * goursatKernel σ y H
  have hF₁_zero : ∀ u < H, F₁ u = 0 := fun u hu ↦
    ((((hasDerivAt_goursatKernel_fst σ u H).add (hasDerivAt_goursatKernel_fst (-σ) u H)).add
      (hasDerivAt_lower_kernel_Ttilde hk_snd.continuousOn (continuous_goursatKernel (-σ))
        (continuous_goursatKernelDu (-σ)) (hasDerivAt_goursatKernel_fst (-σ))
        ⟨sub_one_lt u, hu⟩)).congr_deriv (by simp only [F₁]; ring)).unique
      ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
        simpa only [Pi.add_apply] using goursatKernel_resolvent_symm σ v H))
  have hdiag : HasDerivAt (fun u ↦ goursatKernel (-σ) u u) (-σ / 2) x := by
    simpa only [goursatKernel_diag, mul_one] using (hasDerivAt_id' x).const_mul (-σ / 2)
  have hF₂_zero :=
    ((((hasDerivAt_goursatKernelDu_fst σ x H).add (hasDerivAt_goursatKernelDu_fst (-σ) x H)).sub
      (hdiag.mul (hasDerivAt_goursatKernel_fst σ x H))).add
      (hasDerivAt_lower_kernel_Ttilde hk_snd.continuousOn (continuous_goursatKernelDu (-σ))
        (continuous_goursatKernelDuu (-σ)) (hasDerivAt_goursatKernelDu_fst (-σ))
        ⟨sub_one_lt x, hxH⟩)).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hxH) hF₁_zero))
  have hibp := ibp_twice_goursat (σ := σ) hxH.le hk_snd.continuousOn
    (cont_snd (continuous_goursatKernelDu σ) H).continuousOn
    (cont_snd (continuous_goursatKernelDuu σ) H).continuousOn
    (fun y _ ↦ hasDerivAt_goursatKernel_fst σ y H)
    (fun y _ ↦ hasDerivAt_goursatKernelDu_fst σ y H)
  linarith [congrArg (σ * ·) (goursatKernel_resolvent_symm σ x H),
    congrArg (· * goursatKernel σ x H) (goursatKernelDu_add_Dv_diag (-σ) x)]

private lemma seaIceGainP1_volterra_identity {Di β lam c ε x H : ℝ}
    (hDi : Di ≠ 0) (hβ : β ≠ 0) (hxH : x < H) :
    seaIceGainP1 Di β lam c ε x H =
      (∫ y in x..H, seaIceKernelR Di lam x y * seaIceGainP1 Di β lam c ε y H) +
      Di * goursatKernelDv (-(lam / Di)) x H * seaIceGainP3 β lam ε H +
      seaIceKernelPhi Di β lam x H * seaIceGainP4Exact Di β lam c ε H -
      (Di ^ 2 / β) * goursatKernelDuu (-(lam / Di)) x H -
      lam * seaIceKernelPhi Di β lam x H := by
  set σ : ℝ := lam / Di
  have hp1_form : ∀ u, seaIceGainP1 Di β lam c ε u H = Di * ε * goursatKernelDv σ u H +
      (Di ^ 2 / β) * goursatKernelDuu σ u H + (c * Di / β) * goursatKernel σ u H := fun u ↦ by
    rw [seaIceGainP1_def, goursatKernel_def, goursatKernelDv_def, goursatKernelDuu_def]
    simp only [σ]; field_simp [hDi, hβ]; ring
  have hi : ∀ {K : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) → ∀ a : ℝ,
      IntervalIntegrable (fun y ↦ a * (goursatKernel (-σ) x y * K y H)) volume x H := fun hK a ↦
    int_goursat_mul (continuous_goursatKernel (-σ)) hK a x x H
  rw [show (fun y ↦ seaIceKernelR Di lam x y * seaIceGainP1 Di β lam c ε y H) =
      fun y ↦ -goursatKernel (-σ) x y * seaIceGainP1 Di β lam c ε y H from rfl, int_neg_mul,
    show (fun y ↦ goursatKernel (-σ) x y * seaIceGainP1 Di β lam c ε y H) = fun y ↦
      ((Di * ε) * (goursatKernel (-σ) x y * goursatKernelDv σ y H) + (Di ^ 2 / β) *
        (goursatKernel (-σ) x y * goursatKernelDuu σ y H)) + (c * Di / β) *
        (goursatKernel (-σ) x y * goursatKernel σ y H) from funext fun y ↦ by
      rw [hp1_form y]; ring,
    intervalIntegral.integral_add ((hi (continuous_goursatKernelDv σ) _).add
      (hi (continuous_goursatKernelDuu σ) _)) (hi (continuous_goursatKernel σ) _),
    intervalIntegral.integral_add (hi (continuous_goursatKernelDv σ) _)
      (hi (continuous_goursatKernelDuu σ) _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [hp1_form x, eq_neg_of_add_eq_zero_right (goursatKernel_resolvent_deriv_snd σ x H),
    eq_sub_of_add_eq' (goursatKernel_resolvent_duu (σ := σ) hxH),
    eq_neg_of_add_eq_zero_right (goursatKernel_resolvent_symm σ x H), goursatKernel_diag,
    goursatKernelDu_diag, seaIceKernelPhi_def, seaIceKernelR_def, seaIceGainP3_def,
    seaIceGainP4Exact_def]
  simp only [σ]; field_simp [hDi, hβ]; ring

private lemma continuous_seaIceGainP1_fst (Di β lam c ε Ht : ℝ) :
    Continuous (fun y ↦ seaIceGainP1 Di β lam c ε y Ht) := by
  simp only [seaIceGainP1_def]
  exact (((by fun_prop : Continuous fun y : ℝ ↦ c * lam * y / β).mul
    ((continuous_normalizedBesselI 1).comp (by fun_prop))).add
    ((by fun_prop : Continuous fun y : ℝ ↦ (ε * Ht / Di - 3 / β) * lam ^ 2 * y).mul
    ((continuous_normalizedBesselI 2).comp (by fun_prop)))).add
    ((by fun_prop : Continuous fun y : ℝ ↦ lam ^ 3 * y ^ 3 / (Di * β)).mul
    ((continuous_normalizedBesselI 3).comp (by fun_prop)))

private lemma target_wt_identity {Di β lam c ε x t : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hDi : Di ≠ 0) (hβ : β ≠ 0) (hx : x ∈ Set.Ioo 0 (H t))
    (hT_slice : ContinuousOn (fun y ↦ Ttilde y t) (Set.Icc 0 (H t)))
    (hTx_slice : ContinuousOn (fun y ↦ Ttilde_x y t) (Set.Icc 0 (H t)))
    (hTxx_slice : ContinuousOn (fun y ↦ Ttilde_xx y t) (Set.Icc 0 (H t)))
    (hTt_sub : ContinuousOn (fun y ↦ Ttilde_t y t) (Set.Icc x (H t)))
    (hdT_x : ∀ y ∈ Set.Ioo 0 (H t), HasDerivAt (fun ξ ↦ Ttilde ξ t) (Ttilde_x y t) y)
    (hdTx_x : ∀ y ∈ Set.Ioo 0 (H t), HasDerivAt (fun ξ ↦ Ttilde_x ξ t) (Ttilde_xx y t) y)
    (hpde : ∀ y ∈ Set.Ioo 0 (H t),
      Ttilde_t y t = Di * Ttilde_xx y t - seaIceGainP1 Di β lam c ε y (H t) * Htilde t)
    (hbcH : Ttilde (H t) t = -seaIceGainP3 β lam ε (H t) * Htilde t) :
    Ttilde_t x t - (deriv H t * (seaIceKernelR Di lam x (H t) * Ttilde (H t) t) +
        ∫ y in x..H t, seaIceKernelR Di lam x y * Ttilde_t y t) -
      (-(Di / β) * goursatKernelDv (-(lam / Di)) x (H t) * deriv H t * Htilde t +
        seaIceKernelPhi Di β lam x (H t) * (-p₄ t * Htilde t - β * Ttilde_x (H t) t)) =
      seaIceTargetWt Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Htilde x t := by
  set σ : ℝ := lam / Di
  have hK_r := cont_fst (continuous_seaIceKernelR Di lam) x
  have hTxx_sub := hTxx_slice.mono (Set.Icc_subset_Icc_left hx.1.le)
  have hpde_Icc : ∀ y ∈ Set.Icc x (H t),
      Ttilde_t y t = Di * Ttilde_xx y t - seaIceGainP1 Di β lam c ε y (H t) * Htilde t :=
    Set.EqOn.of_subset_closure (fun y (hy : y ∈ Set.Ioo x (H t)) ↦ hpde y ⟨hx.1.trans hy.1, hy.2⟩)
      hTt_sub ((continuousOn_const.mul hTxx_sub).sub ((continuous_seaIceGainP1_fst Di β lam c ε
        (H t)).continuousOn.mul continuousOn_const))
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo hx.2.ne])
  have hi_xx : IntervalIntegrable (fun y ↦ Di * (seaIceKernelR Di lam x y * Ttilde_xx y t))
      volume x (H t) :=
    (continuousOn_const.mul (hK_r.continuousOn.mul hTxx_sub)).intervalIntegrable_of_Icc hx.2.le
  have hi_p1 : IntervalIntegrable (fun y ↦ Htilde t * (seaIceKernelR Di lam x y *
      seaIceGainP1 Di β lam c ε y (H t))) volume x (H t) := (continuous_const.mul
    (hK_r.mul (continuous_seaIceGainP1_fst Di β lam c ε (H t)))).intervalIntegrable x (H t)
  have hibp := ibp_twice_goursat (σ := σ) hx.2.le
    (hT_slice.mono (Set.Icc_subset_Icc_left hx.1.le))
    (hTx_slice.mono (Set.Icc_subset_Icc_left hx.1.le)) hTxx_sub
    (fun y hy ↦ hdT_x y ⟨hx.1.trans hy.1, hy.2⟩) (fun y hy ↦ hdTx_x y ⟨hx.1.trans hy.1, hy.2⟩)
  have hr_int (u : ℝ → ℝ) : (∫ y in x..H t, seaIceKernelR Di lam x y * u y) =
      -(∫ y in x..H t, goursatKernel (-σ) x y * u y) := int_neg_mul _ _ _ _
  rw [seaIceTargetWt_def, seaIceTargetWxx_def, seaIceTargetW_def, seaIcePerturbationF_def,
    hpde x hx, show (∫ y in x..H t, seaIceKernelR Di lam x y * Ttilde_t y t) =
      Di * (∫ y in x..H t, seaIceKernelR Di lam x y * Ttilde_xx y t) - Htilde t *
        (∫ y in x..H t, seaIceKernelR Di lam x y * seaIceGainP1 Di β lam c ε y (H t)) from by
      rw [intervalIntegral.integral_congr (f := fun y ↦ seaIceKernelR Di lam x y * Ttilde_t y t)
          (g := fun y ↦ Di * (seaIceKernelR Di lam x y * Ttilde_xx y t) - Htilde t *
            (seaIceKernelR Di lam x y * seaIceGainP1 Di β lam c ε y (H t))) fun y hy ↦ by
          rw [Set.uIcc_of_le hx.2.le] at hy; dsimp only; rw [hpde_Icc y hy]; ring,
        intervalIntegral.integral_sub hi_xx hi_p1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul],
    hr_int (fun y ↦ Ttilde_xx y t), hr_int (fun y ↦ Ttilde y t), hibp, hbcH,
    seaIceGainP1_volterra_identity hDi hβ hx.2,
    eq_sub_of_add_eq' (goursatKernelDu_add_Dv_diag (-(lam / Di)) x), seaIceKernelPhi_def]
  simp only [seaIceKernelR_def, σ]; field_simp [hDi, hβ]; ring

/-- Target-system reduction theorem: given any classical solution of `IsSeaIceErrorSystem`
under Assumptions 2 and 3, the transformed state `w = seaIceTargetW ...` satisfies the target
PDE with exact perturbation `seaIcePerturbationF`, boundary conditions `w(0, t) = 0` and
`w(H(t), t) = ε H̃(t)`, and coupled thickness-error ODE (with exact residual `p₄ - p₄Exact`
vanishing identically for `p₄ = seaIceGainP4Exact`). -/
theorem target_system_of_error_system
    {Di β lam c ε Hbar M : ℝ} {p₄ H : ℝ → ℝ}
    {Ttilde Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ} {Htilde : ℝ → ℝ}
    (hDi : 0 < Di) (hβ : 0 < β)
    (hH : IsBoundedIceThickness Hbar H) (hdH : IsBoundedIceVelocity M H)
    (hsys : IsSeaIceErrorSystem Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde) :
    let w := seaIceTargetW Di β lam H Ttilde Htilde
    let wx := seaIceTargetWx Di β lam H Ttilde Ttilde_x Htilde
    let wxx := seaIceTargetWxx Di β lam H Ttilde Ttilde_x Ttilde_xx Htilde
    let wt := seaIceTargetWt Di β lam c ε p₄ H Ttilde Ttilde_x Ttilde_xx Htilde
    ∀ t > 0,
      (∀ x ∈ Set.Ioo 0 (H t), HasDerivAt (fun ξ ↦ w ξ t) (wx x t) x) ∧
      (∀ x ∈ Set.Ioo 0 (H t), HasDerivAt (fun ξ ↦ wx ξ t) (wxx x t) x) ∧
      (∀ x ∈ Set.Ioo 0 (H t), HasDerivAt (fun τ ↦ w x τ) (wt x t) t) ∧
      w 0 t = 0 ∧
      w (H t) t = ε * Htilde t ∧
      HasDerivAt Htilde
        (-(c + (p₄ t - seaIceGainP4Exact Di β lam c ε (H t))) * Htilde t - β * wx (H t) t) t := by
  obtain ⟨_, _⟩ := isBoundedIceThickness_iff.mp hH
  obtain ⟨_, hH_cont, _, hH_diff⟩ := isBoundedIceVelocity_iff.mp hdH
  obtain ⟨hT_cont, hTx_cont, hTxx_cont, hTt_cont, _,
    hdT_x, hdTx_x, hdT_t, hpde, hbc0, hbcH, hode⟩ := isSeaIceErrorSystem_iff.mp hsys
  intro w wx wxx wt t ht; dsimp only [w, wx, wxx, wt]
  set σ : ℝ := lam / Di
  have hT_slice := slice_cont hT_cont ht.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine (((hdT_x t ht x hx).sub (hasDerivAt_lower_kernel_Ttilde hT_slice
      (continuous_seaIceKernelR Di lam) (continuous_goursatKernelDu (-σ)).neg
      (fun ξ y ↦ (hasDerivAt_goursatKernel_fst (-σ) ξ y).fun_neg) hx)).sub
      (((hasDerivAt_goursatKernel_fst (-σ) x (H t)).fun_neg.const_mul (Di / β)).mul_const
        (Htilde t))).congr_deriv ?_
    rw [seaIceTargetWx_def, int_neg_mul (goursatKernelDu (-σ) x) (fun y ↦ Ttilde y t)]; ring
  · intro x hx
    refine ((((hdTx_x t ht x hx).add
      ((hasDerivAt_seaIceKernelR_diag Di lam x).mul (hdT_x t ht x hx))).add
      (hasDerivAt_lower_kernel_Ttilde hT_slice (continuous_goursatKernelDu (-σ))
        (continuous_goursatKernelDuu (-σ)) (hasDerivAt_goursatKernelDu_fst (-σ)) hx)).add
      (((hasDerivAt_goursatKernelDu_fst (-σ) x (H t)).const_mul (Di / β)).mul_const
        (Htilde t))).congr_deriv (by rw [seaIceTargetWxx_def]; ring)
  · intro x hx
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ioi_mem_nhds ht)
      ((hH_cont.continuousAt (Ici_mem_nhds ht)).preimage_mem_nhds (Ioi_mem_nhds hx.2)))
    have hIcc_sub : ∀ τ ∈ Set.Icc (t - δ / 2) (t + δ / 2), 0 < τ ∧ x < H τ := fun τ hτ ↦
      hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
    have hH_deriv_t : HasDerivAt H (deriv H t) t := (hH_diff t ht).1.hasDerivAt
    let U : Set (ℝ × ℝ) :=
      {p : ℝ × ℝ | p.2 ∈ Set.Icc (t - δ / 2) (t + δ / 2) ∧ x ≤ p.1 ∧ p.1 ≤ H p.2}
    let hKr : ContinuousOn (fun p : ℝ × ℝ ↦ seaIceKernelR Di lam x p.1) U :=
      ((cont_fst (continuous_seaIceKernelR Di lam) x).comp continuous_fst).continuousOn
    have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ seaIceKernelR Di lam x p.1 * Ttilde p.1 p.2) U :=
      hKr.mul (hT_cont.mono fun p hp ↦ ⟨(hIcc_sub p.2 hp.1).1.le, hx.1.le.trans hp.2.1, hp.2.2⟩)
    have hFt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ seaIceKernelR Di lam x p.1 * Ttilde_t p.1 p.2)
        U := hKr.mul (hTt_cont.mono fun p hp ↦ ⟨(hIcc_sub p.2 hp.1).1, hx.1.le.trans hp.2.1,
      hp.2.2⟩)
    have hint := hasDerivAt_integral_moving_upper (div_pos hδ two_pos)
      (fun τ hτ ↦ (hIcc_sub τ hτ).2.le) (hH_cont.mono fun τ hτ ↦ (hIcc_sub τ hτ).1.le)
      hH_deriv_t hF_cont hFt_cont fun y τ hτ hxy hyH ↦
        (hdT_t τ (hIcc_sub τ ⟨hτ.1.le, hτ.2.le⟩).1 y ⟨lt_of_lt_of_le hx.1 hxy, hyH⟩).const_mul _
    have hphi_t : HasDerivAt (fun τ ↦ seaIceKernelPhi Di β lam x (H τ))
        (-(Di / β) * goursatKernelDv (-σ) x (H t) * deriv H t) t :=
      (((hasDerivAt_goursatKernel_snd (-σ) x (H t)).fun_neg.const_mul
        (Di / β)).congr_deriv (by ring)).comp t hH_deriv_t
    exact (((hdT_t t ht x hx).sub hint).sub (hphi_t.mul (hode t ht))).congr_deriv
      (target_wt_identity hDi.ne' hβ.ne' hx hT_slice (slice_cont hTx_cont ht)
        (slice_cont hTxx_cont ht) (hTt_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨ht, hx.1.le.trans hy.1, hy.2⟩)
        (hdT_x t ht) (hdTx_x t ht) (hpde t ht) (hbcH t ht))
  · simp [seaIceTargetW_def, hbc0 t ht, seaIceKernelPhi_def, seaIceKernelR_zero_left]
  · rw [seaIceTargetW_def, hbcH t ht, intervalIntegral.integral_same, seaIceKernelPhi_def,
      seaIceKernelR_diag, seaIceGainP3_def]; field_simp [hDi.ne', hβ.ne']; ring
  · have hcoef : β * (seaIceKernelR Di lam (H t) (H t) * (-seaIceGainP3 β lam ε (H t)) +
        (Di / β) * goursatKernelDu (-σ) (H t) (H t)) =
        seaIceGainP4Exact Di β lam c ε (H t) - c := by
      rw [seaIceKernelR_diag, seaIceGainP3_def, goursatKernelDu_diag, seaIceGainP4Exact_def]
      simp only [σ]; field_simp [hDi.ne', hβ.ne']; ring
    rw [seaIceTargetWx_def, intervalIntegral.integral_same, hbcH t ht]
    refine (hode t ht).congr_deriv ?_
    linear_combination Htilde t * hcoef

end Papers.arxiv_2111_11617

end

end
