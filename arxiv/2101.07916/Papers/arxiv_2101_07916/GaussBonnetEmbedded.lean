module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_07916.UpperHalfPlaneModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Winding.Number.Scale

/-!
# Hyperbolic Gauss–Bonnet Non-Vanishing on Simple 1-Corner Loops

Proves the Gauss–Bonnet area contradiction in the embeddedness proof of `arXiv:2101.07916v2`
(`soliton_v2.tex`, Section 3, L879–L886): along any simple `C²` unit-speed loop on `Hyp2` with at
most one non-cusp corner (tangents not anti-parallel), `π < |∫ s in s₁..s₂, geodesicCurv X s|`.

## Proof architecture

1. **Secant cone & truncated-triangle homotopy**: lifts the normalized secant map of a `C²` simple
   1-corner planar loop on `Δ \ {(s_c, s_c)}` onto a rectangle avoiding the corner, bounding the
   bridge angle jump via a tangent bisector to prove `(jordanSign γ₀ 0 L : ℝ) * ∫ angleDeriv > π`.
2. **Hyperbolic Gauss–Bonnet contradiction**: combines the 1-corner Hopf lower bound with the upper
   half-plane chart and Green-area non-negativity from `UpperHalfPlaneModel` in
   `integral_geodesicCurv_ne_zero_of_simple_corner_loop`.

## Main declarations

- `Papers.«arxiv-2101.07916».integral_geodesicCurv_ne_zero_of_simple_corner_loop`: strict `> π`
  bound and non-vanishing for the total geodesic curvature around a simple `C²` 1-corner loop.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 3 (L879–L886).
-/

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

private def segClamp (a b t : ℝ) : ℝ := max a (min b t)

private lemma continuous_segClamp (a b : ℝ) : Continuous (segClamp a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma segClamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : segClamp a b t ∈ Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b t)⟩

private lemma segClamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : segClamp a b t = t := by
  dsimp only [segClamp]; rw [min_eq_right ht.2, max_eq_right ht.1]

private def segQuot (η : ℝ → ℂ) (a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..1, deriv η (segClamp a b (p.1 + τ * (p.2 - p.1)))

private lemma continuous_segQuot {η : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ContinuousOn (deriv η) (Icc a b)) : Continuous (segQuot η a b) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (Function.uncurry fun (p : ℝ × ℝ) (τ : ℝ) ↦
        deriv η (segClamp a b (p.1 + τ * (p.2 - p.1)))) from
      hd.comp_continuous ((continuous_segClamp a b).comp (by fun_prop))
        fun _ ↦ segClamp_mem hab _) 0 1

private lemma sub_eq_mul_segQuot {η : ℝ → ℂ} {J : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : IsOpen J) (hsub : Icc a b ⊆ J) (hη : ContDiffOn ℝ 1 η J)
    (hd_cont : ContinuousOn (deriv η) (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    η t - η s = ((t - s : ℝ) : ℂ) * segQuot η a b (s, t) := by
  have hmem_seg : ∀ τ ∈ uIcc (0 : ℝ) 1, s + τ * (t - s) ∈ Icc a b := fun τ hτ ↦ by
    rw [uIcc_of_le zero_le_one] at hτ; rw [show s + τ * (t - s) = (1 - τ) * s + τ * t by ring]
    exact ⟨by nlinarith [hτ.1, hτ.2, hs.1, ht.1], by nlinarith [hτ.1, hτ.2, hs.2, ht.2]⟩
  have hd : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ η (s + x * (t - s)))
      (((t - s : ℝ) : ℂ) * deriv η (segClamp a b (s + τ * (t - s)))) τ := fun τ hτ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ s + x * (t - s)) (t - s) τ := by
      simpa only [one_mul] using ((hasDerivAt_id' τ).mul_const (t - s)).const_add s
    have hc := ((hη.differentiableOn one_ne_zero).differentiableAt
      (hJ.mem_nhds (hsub (hmem_seg τ hτ)))).hasDerivAt.scomp τ hlin
    rw [Complex.real_smul] at hc; rwa [segClamp_eq (hmem_seg τ hτ)]
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ ((t - s : ℝ) : ℂ) * deriv η (segClamp a b (s + τ * (t - s)))) volume 0 1 :=
    (continuous_const.mul (hd_cont.comp_continuous ((continuous_segClamp a b).comp (by fun_prop))
      fun _ ↦ segClamp_mem hab _)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at hftc; simpa [segQuot] using hftc.symm

private lemma segQuot_diag {η : ℝ → ℂ} {a b s : ℝ} (hs : s ∈ Icc a b) :
    segQuot η a b (s, s) = deriv η s := by simp [segQuot, segClamp_eq hs]

private lemma segQuot_norm_sub_le {η : ℝ → ℂ} {a b a' b' s₀ ε : ℝ} (hab : a ≤ b)
    (hsub' : Icc a' b' ⊆ Icc a b) (hd : ContinuousOn (deriv η) (Icc a b))
    (hε : ∀ x ∈ Icc a' b', ‖deriv η x - deriv η s₀‖ ≤ ε)
    {s t : ℝ} (hs : s ∈ Icc a' b') (ht : t ∈ Icc a' b') :
    ‖segQuot η a b (s, t) - deriv η s₀‖ ≤ ε := by
  have hint :
      IntervalIntegrable (fun τ : ℝ ↦ deriv η (segClamp a b (s + τ * (t - s)))) volume 0 1 :=
    (hd.comp_continuous ((continuous_segClamp a b).comp (by fun_prop))
      fun _ ↦ segClamp_mem hab _).intervalIntegrable 0 1
  rw [show segQuot η a b (s, t) - deriv η s₀ =
      ∫ τ in (0 : ℝ)..1, (deriv η (segClamp a b (s + τ * (t - s))) - deriv η s₀) by
    dsimp only [segQuot]
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
    (C := ε) (f := fun τ : ℝ ↦ deriv η (segClamp a b (s + τ * (t - s))) - deriv η s₀)
    fun τ hτ ↦ by
      rw [uIoc_of_le zero_le_one] at hτ
      have hseg : s + τ * (t - s) ∈ Icc a' b' := by
        rw [show s + τ * (t - s) = (1 - τ) * s + τ * t by ring]
        exact ⟨by nlinarith [hτ.1, hτ.2, hs.1, ht.1], by nlinarith [hτ.1, hτ.2, hs.2, ht.2]⟩
      rw [segClamp_eq (hsub' hseg)]; exact hε _ hseg

private def hopfSecant (η η₁ η₂ : ℝ → ℂ) (L s_c : ℝ) (p : ℝ × ℝ) : ℂ :=
  if p.1 = p.2 then
    if p.1 ≤ s_c then (‖deriv η₁ p.1‖⁻¹ : ℝ) • deriv η₁ p.1
    else (‖deriv η₂ p.1‖⁻¹ : ℝ) • deriv η₂ p.1
  else if p.1 = 0 ∧ p.2 = L then -((‖deriv η₁ 0‖⁻¹ : ℝ) • deriv η₁ 0)
  else (‖η p.2 - η p.1‖⁻¹ : ℝ) • (η p.2 - η p.1)

private lemma hopfSecant_sec_ne {η : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hclosed : η 0 = η L) (hinj : InjOn η (Ico 0 L))
    {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ L)
    (hne : p.1 ≠ p.2) (hnot : ¬(p.1 = 0 ∧ p.2 = L)) : η p.2 - η p.1 ≠ 0 := fun h0 ↦ by
  have heq : η p.2 = η p.1 := sub_eq_zero.mp h0
  rcases hp.2.2.eq_or_lt with h2L | h2lt
  · have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp.1 fun h ↦ hnot ⟨h.symm, h2L⟩
    have hp1_lt : p.1 < L := lt_of_le_of_ne (h2L ▸ hp.2.1) (h2L ▸ hne)
    rw [h2L, ← hclosed] at heq; exact hp1_pos.ne (hinj ⟨le_rfl, hL⟩ ⟨hp1_pos.le, hp1_lt⟩ heq)
  · exact hne (hinj ⟨hp.1, hp.2.1.trans_lt h2lt⟩ ⟨hp.1.trans hp.2.1, h2lt⟩ heq.symm)

private lemma hopfSecant_unit {η η₁ η₂ : ℝ → ℂ} {L s_c : ℝ}
    (hL : 0 < L) (hs_c_pos : 0 < s_c) (hclosed : η 0 = η L) (hinj : InjOn η (Ico 0 L))
    (hreg₁ : ∀ t ∈ Icc 0 s_c, deriv η₁ t ≠ 0) (hreg₂ : ∀ t ∈ Icc s_c L, deriv η₂ t ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ L} \ {(s_c, s_c)}) :
    ‖hopfSecant η η₁ η₂ L s_c p‖ = 1 := by
  dsimp only [hopfSecant]; split_ifs with h1 h2 h3
  · exact unit_smul_norm (hreg₁ p.1 ⟨hp.1.1, h2⟩)
  · exact unit_smul_norm (hreg₂ p.1 ⟨le_of_not_ge h2, hp.1.2.1.trans hp.1.2.2⟩)
  · rw [norm_neg]; exact unit_smul_norm (hreg₁ 0 (left_mem_Icc.mpr hs_c_pos.le))
  · exact unit_smul_norm (hopfSecant_sec_ne hL hclosed hinj hp.1 h1 h3)

private lemma hopfSecant_diag_le {η η₁ η₂ : ℝ → ℂ} {L s_c s : ℝ} (hs : s ≤ s_c) :
    hopfSecant η η₁ η₂ L s_c (s, s) = (‖deriv η₁ s‖⁻¹ : ℝ) • deriv η₁ s := by
  simp only [hopfSecant, ↓reduceIte, hs]

private lemma hopfSecant_diag_gt {η η₁ η₂ : ℝ → ℂ} {L s_c s : ℝ} (hs : s_c < s) :
    hopfSecant η η₁ η₂ L s_c (s, s) = (‖deriv η₂ s‖⁻¹ : ℝ) • deriv η₂ s := by
  simp only [hopfSecant, ↓reduceIte, not_le.mpr hs]

private lemma hopfSecant_offdiag {η η₁ η₂ : ℝ → ℂ} {L s_c s t : ℝ} (hst : s ≠ t)
    (hnot : ¬(s = 0 ∧ t = L)) :
    hopfSecant η η₁ η₂ L s_c (s, t) = (‖η t - η s‖⁻¹ : ℝ) • (η t - η s) := by
  simp only [hopfSecant, hst, hnot, ↓reduceIte]

private lemma hopfSecant_zero_L {η η₁ η₂ : ℝ → ℂ} {L s_c : ℝ} (hL : 0 < L) :
    hopfSecant η η₁ η₂ L s_c (0, L) = -((‖deriv η₁ 0‖⁻¹ : ℝ) • deriv η₁ 0) := by
  simp only [hopfSecant, hL.ne, and_self, ↓reduceIte]

private lemma hopfSecant_continuousOn {η η₁ η₂ : ℝ → ℂ} {L s_c : ℝ} {J₁ J₂ : Set ℝ}
    (hL : 0 < L) (hs_c : s_c ∈ Ioo 0 L)
    (hJ₁ : IsOpen J₁) (hsub₁ : Icc 0 s_c ⊆ J₁) (hη₁_cd1 : ContDiffOn ℝ 1 η₁ J₁)
    (hJ₂ : IsOpen J₂) (hsub₂ : Icc s_c L ⊆ J₂) (hη₂_cd1 : ContDiffOn ℝ 1 η₂ J₂)
    (hη_cont : ContinuousOn η (Icc 0 L)) (hclosed : η 0 = η L) (hinj : InjOn η (Ico 0 L))
    (hEq₁ : EqOn η η₁ (Icc 0 s_c)) (hEq₂ : EqOn η η₂ (Icc s_c L)) (hseam : deriv η₁ 0 = deriv η₂ L)
    (hreg₁ : ∀ t ∈ Icc 0 s_c, deriv η₁ t ≠ 0) (hreg₂ : ∀ t ∈ Icc s_c L, deriv η₂ t ≠ 0) :
    ContinuousOn (hopfSecant η η₁ η₂ L s_c)
      ({p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ L} \ {(s_c, s_c)}) := by
  set Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ L}
  have hd₁ := (hη₁_cd1.continuousOn_deriv_of_isOpen hJ₁ le_rfl).mono hsub₁
  have hd₂ := (hη₂_cd1.continuousOn_deriv_of_isOpen hJ₂ le_rfl).mono hsub₂
  let q₁ := segQuot η₁ 0 s_c; let q₂ := segQuot η₂ s_c L
  have hq₁_c : Continuous q₁ := continuous_segQuot hs_c.1.le hd₁
  have hq₂_c : Continuous q₂ := continuous_segQuot hs_c.2.le hd₂
  have hq₁_d {s : ℝ} (hs : s ∈ Icc 0 s_c) : q₁ (s, s) = deriv η₁ s := segQuot_diag hs
  have hq₂_d {s : ℝ} (hs : s ∈ Icc s_c L) : q₂ (s, s) = deriv η₂ s := segQuot_diag hs
  have hq₁_eq {s t : ℝ} (hs : s ∈ Icc 0 s_c) (ht : t ∈ Icc 0 s_c) :
      η₁ t - η₁ s = ((t - s : ℝ) : ℂ) * q₁ (s, t) :=
    sub_eq_mul_segQuot hs_c.1.le hJ₁ hsub₁ hη₁_cd1 hd₁ hs ht
  have hq₂_eq {s t : ℝ} (hs : s ∈ Icc s_c L) (ht : t ∈ Icc s_c L) :
      η₂ t - η₂ s = ((t - s : ℝ) : ℂ) * q₂ (s, t) :=
    sub_eq_mul_segQuot hs_c.2.le hJ₂ hsub₂ hη₂_cd1 hd₂ hs ht
  have hnc {d : ℝ} (q : ℂ) (hd : 0 < d) :
      (‖((d : ℝ) : ℂ) * q‖⁻¹ : ℝ) • (((d : ℝ) : ℂ) * q) = (‖q‖⁻¹ : ℝ) • q := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, mul_inv, Complex.real_smul,
      Complex.real_smul, Complex.ofReal_mul]
    calc ((d⁻¹ : ℝ) : ℂ) * ((‖q‖⁻¹ : ℝ) : ℂ) * ((d : ℂ) * q)
        = (((d⁻¹ * d : ℝ) : ℂ) * ((‖q‖⁻¹ : ℝ) : ℂ)) * q := by push_cast; ring
      _ = (‖q‖⁻¹ : ℝ) • q := by rw [inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_mul]; rfl
  rintro p₀ ⟨hp₀, hp₀_ne⟩
  by_cases h1 : p₀.1 = p₀.2
  · have hp_eq0 : p₀ = (p₀.1, p₀.1) := Prod.ext rfl h1.symm
    rcases lt_or_gt_of_ne (fun h ↦ hp₀_ne (Prod.ext h (by rw [← h1, h]))) with hlt | hgt
    · have hp1_m : p₀.1 ∈ Icc 0 s_c := ⟨hp₀.1, hlt.le⟩
      have hq0 : q₁ p₀ ≠ 0 := by rw [hp_eq0, hq₁_d hp1_m]; exact hreg₁ p₀.1 hp1_m
      have hU : {p : ℝ × ℝ | p.1 < s_c ∧ p.2 < s_c} ∈ 𝓝 p₀ :=
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_snd continuous_const)).mem_nhds
            ⟨hlt, by change p₀.2 < s_c; linarith⟩
      refine ((hq₁_c.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq0)).smul
        hq₁_c.continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_ (by
        rw [hp_eq0, hopfSecant_diag_le hlt.le]
        exact congrArg (fun z ↦ ‖z‖⁻¹ • z) (hq₁_d hp1_m).symm)
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hpU hpΔ
      have hp1m : p.1 ∈ Icc 0 s_c := ⟨hpΔ.1.1, hpU.1.le⟩
      have hp2m : p.2 ∈ Icc 0 s_c := ⟨hpΔ.1.1.trans hpΔ.1.2.1, hpU.2.le⟩
      by_cases heq : p.1 = p.2
      · rw [show p = (p.1, p.1) from Prod.ext rfl heq.symm, hopfSecant_diag_le hpU.1.le]
        exact congrArg (fun z ↦ ‖z‖⁻¹ • z) (hq₁_d hp1m).symm
      · rw [hopfSecant_offdiag heq (fun ⟨_, hb⟩ ↦ by linarith [hpU.2, hs_c.2]),
          hEq₁ hp2m, hEq₁ hp1m, hq₁_eq hp1m hp2m]
        exact hnc (q₁ p) (sub_pos.mpr (lt_of_le_of_ne hpΔ.1.2.1 heq))
    · have hp1_m : p₀.1 ∈ Icc s_c L := ⟨hgt.le, hp₀.2.1.trans hp₀.2.2⟩
      have hq0 : q₂ p₀ ≠ 0 := by rw [hp_eq0, hq₂_d hp1_m]; exact hreg₂ p₀.1 hp1_m
      have hU : {p : ℝ × ℝ | s_c < p.1 ∧ s_c < p.2} ∈ 𝓝 p₀ :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds
            ⟨hgt, by change s_c < p₀.2; linarith⟩
      refine ((hq₂_c.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hq0)).smul
        hq₂_c.continuousAt).continuousWithinAt.congr_of_eventuallyEq ?_ (by
        rw [hp_eq0, hopfSecant_diag_gt hgt]
        exact congrArg (fun z ↦ ‖z‖⁻¹ • z) (hq₂_d hp1_m).symm)
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with p hpU hpΔ
      have hp1m : p.1 ∈ Icc s_c L := ⟨hpU.1.le, hpΔ.1.2.1.trans hpΔ.1.2.2⟩
      have hp2m : p.2 ∈ Icc s_c L := ⟨hpU.2.le, hpΔ.1.2.2⟩
      by_cases heq : p.1 = p.2
      · rw [show p = (p.1, p.1) from Prod.ext rfl heq.symm, hopfSecant_diag_gt hpU.1]
        exact congrArg (fun z ↦ ‖z‖⁻¹ • z) (hq₂_d hp1m).symm
      · rw [hopfSecant_offdiag heq (fun ⟨ha, _⟩ ↦ by linarith [hpU.1, hs_c.1]),
          hEq₂ hp2m, hEq₂ hp1m, hq₂_eq hp1m hp2m]
        exact hnc (q₂ p) (sub_pos.mpr (lt_of_le_of_ne hpΔ.1.2.1 heq))
  · by_cases h2 : p₀.1 = 0 ∧ p₀.2 = L
    · have hp₀_eq : p₀ = (0, L) := Prod.ext h2.1 h2.2
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      have hv0_ne : deriv η₁ 0 ≠ 0 := hreg₁ 0 (left_mem_Icc.mpr hs_c.1.le)
      let C : ℝ := ‖deriv η₁ 0‖; have hC : 0 < C := norm_pos_iff.mpr hv0_ne
      let ε' : ℝ := min (C / 2) (ε * C / 4)
      have hε' : 0 < ε' := lt_min (by positivity) (by positivity)
      obtain ⟨δ₁', hδ₁', hq₁_at⟩ := Metric.continuousAt_iff.mp
        (hq₁_c.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).continuousAt ε' hε'
      obtain ⟨δ₂', hδ₂', hq₂_at⟩ := Metric.continuousAt_iff.mp
        (hq₂_c.comp (continuous_id.prodMk (continuous_const (y := L)))).continuousAt ε' hε'
      refine ⟨min (min s_c (L - s_c)) (min δ₁' δ₂'),
        lt_min (lt_min hs_c.1 (by linarith [hs_c.2])) (lt_min hδ₁' hδ₂'), fun p hpΔ hdist ↦ ?_⟩
      have hd1 : dist p.1 0 < min s_c δ₁' :=
        ((hp₀_eq ▸ le_max_left _ _ : dist p.1 0 ≤ dist p p₀).trans_lt hdist).trans_le
          (le_min ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_left _ _)))
      have hd2 : dist p.2 L < min (L - s_c) δ₂' :=
        ((hp₀_eq ▸ le_max_right _ _ : dist p.2 L ≤ dist p p₀).trans_lt hdist).trans_le
          (le_min ((min_le_left _ _).trans (min_le_right _ _))
            ((min_le_right _ _).trans (min_le_right _ _)))
      have hp1_lt : p.1 < s_c := by
        have h := lt_of_lt_of_le hd1 (min_le_left _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpΔ.1.1] at h
      have hsc_lt : s_c < p.2 := by
        have h := lt_of_lt_of_le hd2 (min_le_left _ _)
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hpΔ.1.2.2)] at h; linarith
      have hg0 : hopfSecant η η₁ η₂ L s_c p₀ = -((C⁻¹ : ℝ) • deriv η₁ 0) := by
        rw [hp₀_eq, hopfSecant_zero_L hL]
      rw [hg0]
      by_cases hcor : p.1 = 0 ∧ p.2 = L
      · rw [show p = p₀ from Prod.ext (hcor.1.trans h2.1.symm) (hcor.2.trans h2.2.symm), hg0,
          dist_self]; exact hε
      · have hsum : 0 < p.1 + (L - p.2) := by_contra fun _ ↦
          hcor ⟨by linarith [hpΔ.1.1, hpΔ.1.2.2], by linarith [hpΔ.1.1, hpΔ.1.2.2]⟩
        let w : ℂ := ((L - p.2 : ℝ) : ℂ) * q₂ (p.2, L) + ((p.1 : ℝ) : ℂ) * q₁ (0, p.1)
        let avg : ℂ := ((p.1 + (L - p.2))⁻¹ : ℝ) • w
        have hsplit : η p.2 - η p.1 = -w := by
          have ha : η p.1 - η 0 = ((p.1 : ℝ) : ℂ) * q₁ (0, p.1) := by
            rw [hEq₁ ⟨hpΔ.1.1, hp1_lt.le⟩, hEq₁ (left_mem_Icc.mpr hs_c.1.le)]
            simpa using hq₁_eq (left_mem_Icc.mpr hs_c.1.le) ⟨hpΔ.1.1, hp1_lt.le⟩
          have hb : η L - η p.2 = ((L - p.2 : ℝ) : ℂ) * q₂ (p.2, L) := by
            rw [hEq₂ (right_mem_Icc.mpr hs_c.2.le), hEq₂ ⟨hsc_lt.le, hpΔ.1.2.2⟩]
            exact hq₂_eq ⟨hsc_lt.le, hpΔ.1.2.2⟩ (right_mem_Icc.mpr hs_c.2.le)
          calc η p.2 - η p.1 = -((η L - η p.2) + (η p.1 - η 0)) := by rw [hclosed]; ring
            _ = -w := by rw [ha, hb]
        have hq1e : ‖q₁ (0, p.1) - deriv η₁ 0‖ < ε' := by
          have h := hq₁_at (lt_of_lt_of_le hd1 (min_le_right _ _)); dsimp at h
          rwa [dist_eq_norm, hq₁_d (left_mem_Icc.mpr hs_c.1.le)] at h
        have hq2e : ‖q₂ (p.2, L) - deriv η₁ 0‖ < ε' := by
          have h := hq₂_at (lt_of_lt_of_le hd2 (min_le_right _ _)); dsimp at h
          rwa [dist_eq_norm, hq₂_d (right_mem_Icc.mpr hs_c.2.le), ← hseam] at h
        have have_err : ‖avg - deriv η₁ 0‖ < ε' := by
          have hsum_c : (↑p.1 + (↑L - ↑p.2) : ℂ) ≠ 0 := by exact_mod_cast hsum.ne'
          rw [show avg - deriv η₁ 0 =
              (((L - p.2) / (p.1 + (L - p.2)) : ℝ) : ℂ) * (q₂ (p.2, L) - deriv η₁ 0) +
                ((p.1 / (p.1 + (L - p.2)) : ℝ) : ℂ) * (q₁ (0, p.1) - deriv η₁ 0) by
            dsimp only [avg, w]; rw [Complex.real_smul]; push_cast; field_simp [hsum_c]; ring]
          refine (norm_add_le _ _).trans_lt ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hpΔ.1.2.2) hsum.le),
            Real.norm_of_nonneg (div_nonneg hpΔ.1.1 hsum.le)]
          have hwt : (L - p.2) / (p.1 + (L - p.2)) * ε' + p.1 / (p.1 + (L - p.2)) * ε' = ε' := by
            field_simp [hsum.ne']; ring
          rcases (sub_nonneg.mpr hpΔ.1.2.2).eq_or_lt with hL0 | hLp
          · rw [← hL0, zero_div, zero_mul, zero_add, add_zero, div_self (by linarith : p.1 ≠ 0),
              one_mul]; exact hq1e
          · linarith [mul_lt_mul_of_pos_left hq2e (div_pos hLp hsum),
              mul_le_mul_of_nonneg_left hq1e.le (div_nonneg hpΔ.1.1 hsum.le)]
        have havg_ne : avg ≠ 0 := fun h0 ↦ by
          rw [h0, zero_sub, norm_neg] at have_err
          linarith [lt_of_lt_of_le have_err (min_le_left _ _), hC]
        have hgp_eq : hopfSecant η η₁ η₂ L s_c p = -((‖avg‖⁻¹ : ℝ) • avg) := by
          rw [hopfSecant_offdiag (by linarith) hcor, hsplit, norm_neg, smul_neg]; congr 1; symm
          dsimp only [avg]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum), mul_inv,
            inv_inv, smul_smul, show (p.1 + (L - p.2)) * ‖w‖⁻¹ * (p.1 + (L - p.2))⁻¹ = ‖w‖⁻¹ by
              field_simp [hsum.ne']]
        rw [hgp_eq, dist_neg_neg, dist_eq_norm]
        refine (unit_smul_sub_le hv0_ne havg_ne).trans_lt ?_
        have h1 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left have_err zero_lt_two) hC
        have h2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right (C / 2) (ε * C / 4)) zero_le_two) hC.le
        have h3 : 2 * (ε * C / 4) / C = ε / 2 := by field_simp [hC.ne']; norm_num
        linarith
    · have hne0 := hopfSecant_sec_ne hL hclosed hinj hp₀ h1 h2
      have hO : IsOpen {p : ℝ × ℝ | ¬(p.1 = 0 ∧ p.2 = L)} := by
        rw [show {p : ℝ × ℝ | ¬(p.1 = 0 ∧ p.2 = L)} = ({(0, L)} : Set (ℝ × ℝ))ᶜ from by
          ext p; simp [Prod.ext_iff]]
        exact isClosed_singleton.isOpen_compl
      have hU := ((isOpen_ne_fun continuous_fst continuous_snd).inter hO).mem_nhds ⟨h1, h2⟩
      have hcs := ((hη_cont.comp continuous_snd.continuousOn fun p (hp : p ∈ Δ) ↦
          ⟨hp.1.trans hp.2.1, hp.2.2⟩).sub (hη_cont.comp continuous_fst.continuousOn
            fun p (hp : p ∈ Δ) ↦ ⟨hp.1, hp.2.1.trans hp.2.2⟩)).mono Set.sdiff_subset
              |>.continuousWithinAt ⟨hp₀, hp₀_ne⟩
      refine ((hcs.norm.inv₀ (norm_ne_zero_iff.mpr hne0)).smul hcs).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds hU] with p hpU; exact hopfSecant_offdiag hpU.1 hpU.2)
        (hopfSecant_offdiag h1 h2)

/-- Universal cone bound on the corner square `[s_c - r, s_c + r]² ∩ Δ \ {(s_c, s_c)}`. -/
private lemma hopfBridge_cos_le {η η₁ η₂ : ℝ → ℂ} {L s_c r : ℝ} {J₁ J₂ : Set ℝ} {b : ℂ}
    {c₀ : ℝ} (hL : 0 < L) (hs_c : s_c ∈ Ioo 0 L)
    (hJ₁ : IsOpen J₁) (hsub₁ : Icc 0 s_c ⊆ J₁) (hη₁_cd1 : ContDiffOn ℝ 1 η₁ J₁)
    (hJ₂ : IsOpen J₂) (hsub₂ : Icc s_c L ⊆ J₂) (hη₂_cd1 : ContDiffOn ℝ 1 η₂ J₂)
    (hclosed : η 0 = η L) (hinj : InjOn η (Ico 0 L))
    (hEq₁ : EqOn η η₁ (Icc 0 s_c)) (hEq₂ : EqOn η η₂ (Icc s_c L))
    (hreg₁ : ∀ t ∈ Icc 0 s_c, deriv η₁ t ≠ 0) (hreg₂ : ∀ t ∈ Icc s_c L, deriv η₂ t ≠ 0)
    (hb_norm : ‖b‖ = 1) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (hb₁ : (starRingEnd ℂ b * ((‖deriv η₁ s_c‖⁻¹ : ℝ) • deriv η₁ s_c)).re = c₀)
    (hb₂ : (starRingEnd ℂ b * ((‖deriv η₂ s_c‖⁻¹ : ℝ) • deriv η₂ s_c)).re = c₀)
    (hr_lt_sc : r < s_c) (hr_lt_Lsc : r < L - s_c)
    (hδ₁ : ∀ x ∈ Icc (s_c - r) s_c, ‖deriv η₁ x - deriv η₁ s_c‖ ≤ ‖deriv η₁ s_c‖ * c₀ / 4)
    (hδ₂ : ∀ x ∈ Icc s_c (s_c + r), ‖deriv η₂ x - deriv η₂ s_c‖ ≤ ‖deriv η₂ s_c‖ * c₀ / 4)
    {s t : ℝ} (hs : s_c - r ≤ s) (hst : s ≤ t) (ht : t ≤ s_c + r) (hne_sc : (s, t) ≠ (s_c, s_c)) :
    c₀ / 2 ≤ (starRingEnd ℂ b * hopfSecant η η₁ η₂ L s_c (s, t)).re := by
  have hd₁ := (hη₁_cd1.continuousOn_deriv_of_isOpen hJ₁ le_rfl).mono hsub₁
  have hd₂ := (hη₂_cd1.continuousOn_deriv_of_isOpen hJ₂ le_rfl).mono hsub₂
  have hre_smul (d : ℝ) (q : ℂ) :
      (starRingEnd ℂ b * (((d : ℝ) : ℂ) * q)).re = d * (starRingEnd ℂ b * q).re := by
    rw [show starRingEnd ℂ b * (((d : ℝ) : ℂ) * q) = (starRingEnd ℂ b * q) * (d : ℂ) by ring,
      Complex.re_mul_ofReal, mul_comm]
  have hfrom (w : ℂ) (hw : w ≠ 0) (h : c₀ / 2 * ‖w‖ ≤ (starRingEnd ℂ b * w).re) :
      c₀ / 2 ≤ (starRingEnd ℂ b * ((‖w‖⁻¹ : ℝ) • w)).re := by
    rw [Complex.real_smul, hre_smul]; have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    calc c₀ / 2 = ‖w‖⁻¹ * (c₀ / 2 * ‖w‖) := by field_simp [hp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
  have hcone (v w : ℂ) (hv : v ≠ 0) (hdot : (starRingEnd ℂ b * ((‖v‖⁻¹ : ℝ) • v)).re = c₀)
      (herr : ‖w - v‖ ≤ ‖v‖ * c₀ / 4) : c₀ / 2 * ‖w‖ ≤ (starRingEnd ℂ b * w).re := by
    have hre_v : (starRingEnd ℂ b * v).re = c₀ * ‖v‖ := by
      have hsm : v = ((‖v‖ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) • v) := by
        rw [← Complex.real_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      conv_lhs => rw [hsm, hre_smul]; rw [hdot, mul_comm]
    have hre_err : |(starRingEnd ℂ b * (w - v)).re| ≤ c₀ * ‖v‖ / 4 :=
      (Complex.abs_re_le_norm _).trans
        (by rw [norm_mul, RCLike.norm_conj, hb_norm, one_mul, mul_comm c₀]; exact herr)
    have hre_w : c₀ * ‖v‖ - c₀ * ‖v‖ / 4 ≤ (starRingEnd ℂ b * w).re := by
      rw [show starRingEnd ℂ b * w = starRingEnd ℂ b * v + starRingEnd ℂ b * (w - v) by ring,
        Complex.add_re, hre_v]; linarith [(abs_le.mp hre_err).1]
    have hnorm_w : ‖w‖ ≤ ‖v‖ + c₀ * ‖v‖ / 4 := by
      have h := norm_add_le v (w - v); rw [add_sub_cancel] at h; linarith [mul_comm c₀ ‖v‖]
    have hle := mul_le_mul_of_nonneg_left hnorm_w (by positivity : 0 ≤ c₀ / 2)
    have hsq : c₀ ^ 2 * ‖v‖ ≤ c₀ * ‖v‖ := mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg v)
    linarith [show c₀ / 2 * (‖v‖ + c₀ * ‖v‖ / 4) = c₀ * ‖v‖ / 2 + c₀ ^ 2 * ‖v‖ / 8 by ring,
      mul_nonneg hc₀_pos.le (norm_nonneg v)]
  have hscale (d : ℝ) (hd : 0 ≤ d) (q : ℂ) (hq : c₀ / 2 * ‖q‖ ≤ (starRingEnd ℂ b * q).re) :
      c₀ / 2 * ‖((d : ℝ) : ℂ) * q‖ ≤ (starRingEnd ℂ b * (((d : ℝ) : ℂ) * q)).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd, hre_smul]
    calc c₀ / 2 * (d * ‖q‖) = d * (c₀ / 2 * ‖q‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hd
  let q₁ := segQuot η₁ 0 s_c; let q₂ := segQuot η₂ s_c L
  have hsub₁' : Icc (s_c - r) s_c ⊆ Icc 0 s_c := Icc_subset_Icc (by linarith) le_rfl
  have hsub₂' : Icc s_c (s_c + r) ⊆ Icc s_c L := Icc_subset_Icc le_rfl (by linarith)
  have hc₁ {a c} (ha : a ∈ Icc (s_c - r) s_c) (hc : c ∈ Icc (s_c - r) s_c) :
      c₀ / 2 * ‖q₁ (a, c)‖ ≤ (starRingEnd ℂ b * q₁ (a, c)).re :=
    hcone _ _ (hreg₁ s_c (right_mem_Icc.mpr hs_c.1.le)) hb₁
      (segQuot_norm_sub_le hs_c.1.le hsub₁' hd₁ hδ₁ ha hc)
  have hc₂ {a c} (ha : a ∈ Icc s_c (s_c + r)) (hc : c ∈ Icc s_c (s_c + r)) :
      c₀ / 2 * ‖q₂ (a, c)‖ ≤ (starRingEnd ℂ b * q₂ (a, c)).re :=
    hcone _ _ (hreg₂ s_c (left_mem_Icc.mpr hs_c.2.le)) hb₂
      (segQuot_norm_sub_le hs_c.2.le hsub₂' hd₂ hδ₂ ha hc)
  have hseg₁ {a c} (ha : a ∈ Icc (s_c - r) s_c) (hc : c ∈ Icc (s_c - r) s_c) :
      η c - η a = ((c - a : ℝ) : ℂ) * q₁ (a, c) := by
    rw [hEq₁ (hsub₁' hc), hEq₁ (hsub₁' ha)]
    exact sub_eq_mul_segQuot hs_c.1.le hJ₁ hsub₁ hη₁_cd1 hd₁ (hsub₁' ha) (hsub₁' hc)
  have hseg₂ {a c} (ha : a ∈ Icc s_c (s_c + r)) (hc : c ∈ Icc s_c (s_c + r)) :
      η c - η a = ((c - a : ℝ) : ℂ) * q₂ (a, c) := by
    rw [hEq₂ (hsub₂' hc), hEq₂ (hsub₂' ha)]
    exact sub_eq_mul_segQuot hs_c.2.le hJ₂ hsub₂ hη₂_cd1 hd₂ (hsub₂' ha) (hsub₂' hc)
  have hnot : ¬(s = 0 ∧ t = L) := fun ⟨hs0, _⟩ ↦ by linarith
  rcases hst.eq_or_lt with rfl | hst_lt
  · rcases lt_or_gt_of_ne (fun h ↦ hne_sc (Prod.ext h h)) with hlt | hgt
    · rw [hopfSecant_diag_le hlt.le]
      exact hfrom _ (hreg₁ s (hsub₁' ⟨hs, hlt.le⟩))
        (by rw [← segQuot_diag (a := 0) (b := s_c) (hsub₁' ⟨hs, hlt.le⟩)]
            exact hc₁ ⟨hs, hlt.le⟩ ⟨hs, hlt.le⟩)
    · rw [hopfSecant_diag_gt hgt]
      exact hfrom _ (hreg₂ s (hsub₂' ⟨hgt.le, ht⟩))
        (by rw [← segQuot_diag (a := s_c) (b := L) (hsub₂' ⟨hgt.le, ht⟩)]
            exact hc₂ ⟨hgt.le, ht⟩ ⟨hgt.le, ht⟩)
  · rw [hopfSecant_offdiag hst_lt.ne hnot]
    refine hfrom _ (hopfSecant_sec_ne (p := (s, t)) hL hclosed hinj
      ⟨by linarith, hst_lt.le, by linarith⟩ hst_lt.ne hnot) ?_
    by_cases ht_le : t ≤ s_c
    · rw [hseg₁ ⟨hs, hst_lt.le.trans ht_le⟩ ⟨by linarith, ht_le⟩]
      exact hscale _ (sub_pos.mpr hst_lt).le _
        (hc₁ ⟨hs, hst_lt.le.trans ht_le⟩ ⟨by linarith, ht_le⟩)
    · by_cases hs_ge : s_c ≤ s
      · rw [hseg₂ ⟨hs_ge, by linarith⟩ ⟨hs_ge.trans hst_lt.le, ht⟩]
        exact hscale _ (sub_pos.mpr hst_lt).le _
          (hc₂ ⟨hs_ge, by linarith⟩ ⟨hs_ge.trans hst_lt.le, ht⟩)
      · have hs_lt : s < s_c := not_le.mp hs_ge; have ht_gt : s_c < t := not_le.mp ht_le
        rw [show η t - η s =
            ((s_c - s : ℝ) : ℂ) * q₁ (s, s_c) + ((t - s_c : ℝ) : ℂ) * q₂ (s_c, t) by
          rw [← hseg₁ ⟨hs, hs_lt.le⟩ ⟨by linarith, le_rfl⟩,
            ← hseg₂ ⟨le_rfl, by linarith⟩ ⟨ht_gt.le, ht⟩]; ring,
          mul_add, Complex.add_re]
        calc c₀ / 2 * ‖_ + _‖ ≤ c₀ / 2 * (‖((s_c - s : ℝ) : ℂ) * q₁ (s, s_c)‖ +
              ‖((t - s_c : ℝ) : ℂ) * q₂ (s_c, t)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
          _ = c₀ / 2 * ‖((s_c - s : ℝ) : ℂ) * q₁ (s, s_c)‖ +
              c₀ / 2 * ‖((t - s_c : ℝ) : ℂ) * q₂ (s_c, t)‖ := by ring
          _ ≤ _ := add_le_add
              (hscale _ (sub_nonneg.mpr hs_lt.le) _ (hc₁ ⟨hs, hs_lt.le⟩ ⟨by linarith, le_rfl⟩))
              (hscale _ (sub_nonneg.mpr ht_gt.le) _ (hc₂ ⟨le_rfl, by linarith⟩ ⟨ht_gt.le, ht⟩))

private lemma angleDeriv_comp_add_const {f : ℝ → ℂ} {J : Set ℝ} {a b d : ℝ}
    (hab : a ≤ b) (hJ : IsOpen J) (hsub : ∀ t ∈ Icc a b, t + d ∈ J) (hf : ContDiffOn ℝ 2 f J) :
    ∫ t in a..b, TauCeti.angleDeriv (deriv (fun x ↦ f (x + d))) t =
      ∫ t in (a + d)..(b + d), TauCeti.angleDeriv (deriv f) t := by
  have hf1 : ContDiffOn ℝ 1 f J := hf.of_le (by norm_num)
  have hdf : ContDiffOn ℝ 1 (deriv f) J := hf.deriv_of_isOpen hJ (by norm_num)
  rw [← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have hev : deriv (fun x ↦ f (x + d)) =ᶠ[𝓝 t] fun r ↦ deriv f (r + d) :=
    Filter.mem_of_superset ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (hJ.mem_nhds (hsub t ht))) fun _ hr ↦ deriv_comp_add_const hJ hf1 hr
  rw [TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply, hev.self_of_nhds, hev.deriv_eq,
    deriv_comp_add_const hJ hdf (hsub t ht)]

private lemma angleDeriv_continuousOn {f : ℝ → ℂ} {J : Set ℝ} {a b : ℝ}
    (hJ : IsOpen J) (hsub : Icc a b ⊆ J) (hf : ContDiffOn ℝ 2 f J)
    (hreg : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    ContinuousOn (TauCeti.angleDeriv (deriv f)) (Icc a b) := by
  have hd := ((hf.of_le (by norm_num)).continuousOn_deriv_of_isOpen hJ le_rfl).mono hsub
  have hdd :=
    ((hf.deriv_of_isOpen hJ (by norm_num)).continuousOn_deriv_of_isOpen hJ le_rfl).mono hsub
  rw [show TauCeti.angleDeriv (deriv f) = fun t ↦
      ((starRingEnd ℂ (deriv f t)) * deriv (deriv f) t).im / ‖deriv f t‖ ^ 2 from
    funext (TauCeti.angleDeriv_apply _)]
  exact (Complex.continuous_im.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn hd).mul hdd)).div
    (hd.norm.pow 2) fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg t ht))

private def hopfBeta₁ (L s_c r u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then (s_c - r) * (4 * u) else if u ≤ 1 / 2 then s_c - r
  else if u ≤ 3 / 4 then s_c - r + 2 * r * (4 * u - 2) else s_c + r + (L - s_c - r) * (4 * u - 3)

private def hopfBeta₂ (L s_c r u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then (s_c - r) * (4 * u) else if u ≤ 1 / 2 then s_c - r + 2 * r * (4 * u - 1)
  else if u ≤ 3 / 4 then s_c + r else s_c + r + (L - s_c - r) * (4 * u - 3)

private def hopfLam (L u : ℝ) : ℝ × ℝ :=
  (if u ≤ 1 / 2 then 0 else 2 * L * (u - 1 / 2), if u ≤ 1 / 2 then 2 * L * u else L)

private def hopfPhi (L s_c r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - p.2) * hopfBeta₁ L s_c r p.1 + p.2 * (hopfLam L p.1).1,
   (1 - p.2) * hopfBeta₂ L s_c r p.1 + p.2 * (hopfLam L p.1).2)

private lemma hopfPhi_continuous (L s_c r : ℝ) : Continuous (hopfPhi L s_c r) := by
  have hb1 : Continuous (hopfBeta₁ L s_c r) :=
    (by fun_prop : Continuous fun u : ℝ ↦ (s_c - r) * (4 * u)).if_le
      ((continuous_const (y := s_c - r)).if_le
        ((by fun_prop : Continuous fun u : ℝ ↦ s_c - r + 2 * r * (4 * u - 2)).if_le
          (by fun_prop : Continuous fun u : ℝ ↦ s_c + r + (L - s_c - r) * (4 * u - 3))
          continuous_id continuous_const fun u hu ↦ by rw [show u = 3 / 4 from hu]; ring)
        continuous_id continuous_const fun u hu ↦ by rw [show u = 1 / 2 from hu]; norm_num)
      continuous_id continuous_const fun u hu ↦ by rw [show u = 1 / 4 from hu]; norm_num
  have hb2 : Continuous (hopfBeta₂ L s_c r) :=
    (by fun_prop : Continuous fun u : ℝ ↦ (s_c - r) * (4 * u)).if_le
      ((by fun_prop : Continuous fun u : ℝ ↦ s_c - r + 2 * r * (4 * u - 1)).if_le
        ((continuous_const (y := s_c + r)).if_le
          (by fun_prop : Continuous fun u : ℝ ↦ s_c + r + (L - s_c - r) * (4 * u - 3))
          continuous_id continuous_const fun u hu ↦ by rw [show u = 3 / 4 from hu]; ring)
        continuous_id continuous_const fun u hu ↦ by rw [show u = 1 / 2 from hu]; norm_num; ring)
      continuous_id continuous_const fun u hu ↦ by rw [show u = 1 / 4 from hu]; norm_num
  have hlam : Continuous (hopfLam L) :=
    (continuous_const.if_le (by fun_prop) continuous_id continuous_const fun u hu ↦ by
      rw [show u = 1 / 2 from hu]; ring).prodMk
    ((by fun_prop : Continuous fun u : ℝ ↦ 2 * L * u).if_le continuous_const continuous_id
      continuous_const fun u hu ↦ by rw [show u = 1 / 2 from hu]; ring)
  unfold hopfPhi; fun_prop

private lemma hopfPhi_mem {L s_c r : ℝ} (hr_pos : 0 < r) (hr_lt_sc : r < s_c)
    (hr_lt_Lsc : r < L - s_c) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    hopfPhi L s_c r p ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ L} \ {(s_c, s_c)} := by
  rcases p with ⟨u, v⟩; rcases hp with ⟨hu, hv⟩; have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hβΔ : 0 ≤ hopfBeta₁ L s_c r u ∧ hopfBeta₁ L s_c r u ≤ hopfBeta₂ L s_c r u ∧
      hopfBeta₂ L s_c r u ≤ L := by
    dsimp only [hopfBeta₁, hopfBeta₂]; split_ifs <;>
      exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hlamΔ : 0 ≤ (hopfLam L u).1 ∧ (hopfLam L u).1 ≤ (hopfLam L u).2 ∧ (hopfLam L u).2 ≤ L := by
    dsimp only [hopfLam]; split_ifs <;>
      exact ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  dsimp only [hopfPhi]
  refine ⟨⟨add_nonneg (mul_nonneg hv1 hβΔ.1) (mul_nonneg hv.1 hlamΔ.1),
    by linarith [mul_le_mul_of_nonneg_left hβΔ.2.1 hv1, mul_le_mul_of_nonneg_left hlamΔ.2.1 hv.1],
    by linarith [mul_le_mul_of_nonneg_left hβΔ.2.2 hv1, mul_le_mul_of_nonneg_left hlamΔ.2.2 hv.1]⟩,
    fun heq ↦ ?_⟩
  by_cases hu12 : u ≤ 1 / 2
  · have hb1_le : hopfBeta₁ L s_c r u ≤ s_c - r := by
      dsimp only [hopfBeta₁]; split_ifs <;> nlinarith [hu.1]
    have hfst := congrArg Prod.fst heq
    rw [show (hopfLam L u).1 = 0 by dsimp only [hopfLam]; simp only [hu12, ↓reduceIte],
      mul_zero, add_zero] at hfst
    linarith [mul_le_of_le_one_left hβΔ.1 (by linarith [hv.1] : 1 - v ≤ 1)]
  · have hb2_ge : s_c + r ≤ hopfBeta₂ L s_c r u := by
      dsimp only [hopfBeta₂]
      simp only [show ¬(u ≤ 1 / 4) from fun h ↦ hu12 (h.trans (by norm_num)), hu12, ↓reduceIte]
      split_ifs <;> nlinarith
    have hsnd := congrArg Prod.snd heq
    rw [show (hopfLam L u).2 = L by dsimp only [hopfLam]; simp only [hu12, ↓reduceIte]] at hsnd
    linarith [mul_le_mul_of_nonneg_left hb2_ge hv1,
      mul_le_mul_of_nonneg_left (by linarith : s_c + r ≤ L) hv.1]

private lemma hopfBeta_bridge_mem {L s_c r u : ℝ} (hr_pos : 0 < r)
    (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    s_c - r ≤ hopfBeta₁ L s_c r u ∧ hopfBeta₁ L s_c r u ≤ hopfBeta₂ L s_c r u ∧
      hopfBeta₂ L s_c r u ≤ s_c + r ∧ (hopfBeta₁ L s_c r u, hopfBeta₂ L s_c r u) ≠ (s_c, s_c) := by
  dsimp only [hopfBeta₁, hopfBeta₂]; rcases hu.1.eq_or_lt with rfl | h14
  · simp only [show (1 / 4 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte]
    exact ⟨by linarith, le_rfl, by linarith, fun h ↦ by have := congrArg Prod.fst h; linarith⟩
  · by_cases h12 : u ≤ 1 / 2
    · simp only [not_le.mpr h14, h12, ↓reduceIte]
      exact ⟨le_rfl, by nlinarith, by nlinarith, fun h ↦ by have := congrArg Prod.fst h; linarith⟩
    · simp only [not_le.mpr h14, h12, hu.2, ↓reduceIte]
      exact ⟨by nlinarith [not_le.mp h12], by nlinarith [hu.2], le_rfl,
        fun h ↦ by have := congrArg Prod.snd h; linarith⟩

private theorem turning_corner_base_case {η η₁ η₂ : ℝ → ℂ} {L s_c : ℝ} {J₁ J₂ : Set ℝ}
    (hL : 0 < L) (hs_c : s_c ∈ Ioo 0 L)
    (hJ₁ : IsOpen J₁) (hsub₁ : Icc 0 s_c ⊆ J₁) (hη₁_cd : ContDiffOn ℝ 2 η₁ J₁)
    (hJ₂ : IsOpen J₂) (hsub₂ : Icc s_c L ⊆ J₂) (hη₂_cd : ContDiffOn ℝ 2 η₂ J₂)
    (hη_cont : ContinuousOn η (Icc 0 L)) (hclosed : η 0 = η L) (hinj : InjOn η (Ico 0 L))
    (hmin : ∀ t ∈ Icc 0 L, (η 0).im ≤ (η t).im)
    (hEq₁ : EqOn η η₁ (Icc 0 s_c)) (hEq₂ : EqOn η η₂ (Icc s_c L))
    (hseam : deriv η₁ 0 = deriv η₂ L)
    (hreg₁ : ∀ t ∈ Icc 0 s_c, deriv η₁ t ≠ 0) (hreg₂ : ∀ t ∈ Icc s_c L, deriv η₂ t ≠ 0)
    (hd0_re : 0 < (deriv η₁ 0).re) (hd0_im : (deriv η₁ 0).im = 0)
    (hcorner : ∀ c : ℝ, c ≤ 0 → deriv η₂ s_c ≠ c • deriv η₁ s_c) :
    Real.pi <
      (∫ t in (0 : ℝ)..s_c, TauCeti.angleDeriv (deriv η₁) t) +
        ∫ t in s_c..L, TauCeti.angleDeriv (deriv η₂) t := by
  have he0 : (‖deriv η₁ 0‖⁻¹ : ℝ) • deriv η₁ 0 = 1 := by
    have hnorm : ‖deriv η₁ 0‖ = (deriv η₁ 0).re := by
      rw [Complex.norm_def, Complex.normSq_apply, hd0_im, mul_zero, add_zero, ← sq,
        Real.sqrt_sq hd0_re.le]
    exact Complex.ext (by simp [Complex.real_smul, hnorm, inv_mul_cancel₀ hd0_re.ne'])
      (by simp [Complex.real_smul, hd0_im])
  obtain ⟨b, hb_norm, hb_e₁_pos, hc₀_le, hb_e₂_eq⟩ := bisector_exists
    (hreg₁ s_c (right_mem_Icc.mpr hs_c.1.le)) (hreg₂ s_c (left_mem_Icc.mpr hs_c.2.le)) hcorner
  set c₀ : ℝ := (starRingEnd ℂ b * ((‖deriv η₁ s_c‖⁻¹ : ℝ) • deriv η₁ s_c)).re
  set δ₀ : ℝ := c₀ / 2; set ηgap : ℝ := Real.arcsin δ₀
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 := by dsimp only [δ₀]; linarith
  have hηgap_pos : 0 < ηgap := Real.arcsin_pos.mpr hδ₀_pos
  have hη₁_cd1 : ContDiffOn ℝ 1 η₁ J₁ := hη₁_cd.of_le (by norm_num)
  have hη₂_cd1 : ContDiffOn ℝ 1 η₂ J₂ := hη₂_cd.of_le (by norm_num)
  have hdη₁_cd : ContDiffOn ℝ 1 (deriv η₁) J₁ := hη₁_cd.deriv_of_isOpen hJ₁ (by norm_num)
  have hdη₂_cd : ContDiffOn ℝ 1 (deriv η₂) J₂ := hη₂_cd.deriv_of_isOpen hJ₂ (by norm_num)
  have hang₁ := angleDeriv_continuousOn hJ₁ hsub₁ hη₁_cd hreg₁
  have hang₂ := angleDeriv_continuousOn hJ₂ hsub₂ hη₂_cd hreg₂
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hang₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hang₂
  let M : ℝ := max (max M₁ M₂) 1; have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp
    ((hη₁_cd1.continuousOn_deriv_of_isOpen hJ₁ le_rfl).mono hsub₁) s_c
    (right_mem_Icc.mpr hs_c.1.le) (‖deriv η₁ s_c‖ * c₀ / 4)
    (by have := norm_pos_iff.mpr (hreg₁ s_c (right_mem_Icc.mpr hs_c.1.le)); positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp
    ((hη₂_cd1.continuousOn_deriv_of_isOpen hJ₂ le_rfl).mono hsub₂) s_c
    (left_mem_Icc.mpr hs_c.2.le) (‖deriv η₂ s_c‖ * c₀ / 4)
    (by have := norm_pos_iff.mpr (hreg₂ s_c (left_mem_Icc.mpr hs_c.2.le)); positivity)
  let r : ℝ := min (min (s_c / 2) ((L - s_c) / 2)) (min (min δ₁ δ₂ / 2) (ηgap / (2 * M)))
  have hr_pos : 0 < r := lt_min (lt_min (by linarith [hs_c.1]) (by linarith [hs_c.2]))
    (lt_min (by positivity) (by positivity))
  have hr_lt_sc : r < s_c :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith [hs_c.1])
  have hr_lt_Lsc : r < L - s_c :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith [hs_c.2])
  have hr_δ : r ≤ min δ₁ δ₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_M : M * r ≤ ηgap / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hM_pos.le).trans_eq
      (by field_simp [hM_pos.ne'])
  have hΦ_mem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      hopfPhi L s_c r p ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ L} \ {(s_c, s_c)} :=
    fun _ hp ↦ hopfPhi_mem hr_pos hr_lt_sc hr_lt_Lsc hp
  have hΦ0v (v : ℝ) : hopfPhi L s_c r (0, v) = (0, 0) := by
    ext <;> simp [hopfPhi, hopfBeta₁, hopfBeta₂, hopfLam]
  have hΦ1v (v : ℝ) : hopfPhi L s_c r (1, v) = (L, L) := by
    ext <;> dsimp only [hopfPhi, hopfBeta₁, hopfBeta₂, hopfLam] <;> norm_num <;> ring
  have hΦ_top (u : ℝ) : hopfPhi L s_c r (u, 1) = hopfLam L u := by ext <;> simp [hopfPhi]
  have hΦ_bot (u : ℝ) : hopfPhi L s_c r (u, 0) = (hopfBeta₁ L s_c r u, hopfBeta₂ L s_c r u) := by
    ext <;> simp [hopfPhi]
  have hlam_half : hopfLam L (1 / 2) = (0, L) := by
    ext <;> dsimp only [hopfLam] <;> norm_num; ring
  have hg00 : hopfSecant η η₁ η₂ L s_c (0, 0) = 1 := by rw [hopfSecant_diag_le hs_c.1.le, he0]
  have hgLL : hopfSecant η η₁ η₂ L s_c (L, L) = 1 := by rw [hopfSecant_diag_gt hs_c.2, ← hseam, he0]
  have hg0L : hopfSecant η η₁ η₂ L s_c (0, L) = -1 := by rw [hopfSecant_zero_L hL, he0]
  obtain ⟨α, hα_cont, hα0, hα_exp⟩ := exists_angleLift_rect
    ((hopfSecant_continuousOn hL hs_c hJ₁ hsub₁ hη₁_cd1 hJ₂ hsub₂ hη₂_cd1 hη_cont hclosed hinj
      hEq₁ hEq₂ hseam hreg₁ hreg₂).comp (hopfPhi_continuous L s_c r).continuousOn hΦ_mem)
    (fun _ hp ↦ hopfSecant_unit hL hs_c.1 hclosed hinj hreg₁ hreg₂ (hΦ_mem _ hp))
    (by change hopfSecant η η₁ η₂ L s_c (hopfPhi L s_c r (0, 0)) = 1; rw [hΦ0v, hg00])
  have hα_sin {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      Real.sin (α (u, v)) = (hopfSecant η η₁ η₂ L s_c (hopfPhi L s_c r (u, v))).im := by
    have h := congrArg Complex.im (hα_exp (u, v) ⟨hu, hv⟩); rwa [exp_I_im_eq_sin] at h
  have hα_cos {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      Real.cos (α (u, v)) = (hopfSecant η η₁ η₂ L s_c (hopfPhi L s_c r (u, v))).re := by
    have h := congrArg Complex.re (hα_exp (u, v) ⟨hu, hv⟩); rwa [exp_I_re_eq_cos] at h
  have hα01 : α (0, 1) = 0 := eq_zero_of_exp_I_eq_one (f := fun t ↦ α (0, t))
    (hα_cont.comp (f := fun t ↦ (0, t)) (by fun_prop) fun _ ht ↦ ⟨⟨le_rfl, zero_le_one⟩, ht⟩) hα0
    (fun t ht ↦ by
      have h := hα_exp (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩
      dsimp only [Function.comp_apply] at h; rw [h, hΦ0v, hg00]) 1 ⟨zero_le_one, le_rfl⟩
  have hα_left : ∀ u ∈ Icc (0 : ℝ) (1 / 2), α (u, 1) ∈ Icc 0 Real.pi :=
    mem_Icc_zero_pi_of_sin_nonneg' (f := fun u ↦ α (u, 1))
      (hα_cont.comp (f := fun u ↦ (u, 1)) (by fun_prop)
        fun _ hu ↦ ⟨⟨hu.1, hu.2.trans (by norm_num)⟩, ⟨zero_le_one, le_rfl⟩⟩) hα01 fun u hu ↦ by
        rw [hα_sin ⟨hu.1, hu.2.trans (by norm_num)⟩ ⟨zero_le_one, le_rfl⟩, hΦ_top,
          show hopfLam L u = (0, 2 * L * u) by dsimp only [hopfLam]; simp only [hu.2, ↓reduceIte]]
        rcases hu.1.eq_or_lt with rfl | hu_pos; · rw [mul_zero, hg00]; simp
        rcases hu.2.eq_or_lt with rfl | hu_lt; · rw [show 2 * L * (1 / 2) = L by ring, hg0L]; simp
        rw [hopfSecant_offdiag (by positivity : (0 : ℝ) ≠ 2 * L * u) fun ⟨_, h⟩ ↦ by nlinarith]
        simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.sub_im]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
          (sub_nonneg.mpr (hmin _ ⟨by positivity, by nlinarith⟩))
  have hα_half : α (1 / 2, 1) = Real.pi :=
    Real.injOn_cos (hα_left (1 / 2) ⟨by norm_num, le_rfl⟩) ⟨Real.pi_pos.le, le_rfl⟩
      (by rw [hα_cos ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩, hΦ_top, hlam_half, hg0L]
          simp)
  have hα_top : ∀ t ∈ Icc (0 : ℝ) (1 / 2), α (1 / 2 + t, 1) - Real.pi ∈ Icc 0 Real.pi :=
    mem_Icc_zero_pi_of_sin_nonneg' (f := fun t ↦ α (1 / 2 + t, 1) - Real.pi)
      ((hα_cont.comp (f := fun t ↦ (1 / 2 + t, 1)) (by fun_prop) fun _ ht ↦
          ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨zero_le_one, le_rfl⟩⟩).sub
        continuousOn_const) (by rw [add_zero, hα_half, sub_self]) fun t ht ↦ by
        rw [Real.sin_sub_pi, hα_sin ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨zero_le_one, le_rfl⟩,
          hΦ_top]
        suffices h : (hopfSecant η η₁ η₂ L s_c (hopfLam L (1 / 2 + t))).im ≤ 0 by linarith
        rcases ht.1.eq_or_lt with rfl | ht_pos; · rw [add_zero, hlam_half, hg0L]; simp
        rw [show hopfLam L (1 / 2 + t) = (2 * L * t, L) by
          dsimp only [hopfLam]; simp only [show ¬(1 / 2 + t ≤ 1 / 2) by linarith, ↓reduceIte]
          ext <;> ring]
        rcases ht.2.eq_or_lt with rfl | ht_lt; · rw [show 2 * L * (1 / 2) = L by ring, hgLL]; simp
        rw [hopfSecant_offdiag (by nlinarith) fun ⟨h, _⟩ ↦ by nlinarith]
        simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.sub_im, ← hclosed]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (sub_nonpos.mpr (hmin _ ⟨by positivity, by nlinarith⟩))
  have hα11 : α (1, 1) = 2 * Real.pi := by
    have hmem := hα_top (1 / 2) ⟨by norm_num, le_rfl⟩
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring] at hmem
    linarith [Real.injOn_cos hmem ⟨Real.pi_pos.le, le_rfl⟩ (by
      rw [Real.cos_sub_pi, Real.cos_pi, hα_cos ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩,
        hΦ1v, hgLL]; simp)]
  have hα10 : α (1, 0) = 2 * Real.pi := by
    have h0 := eq_zero_of_exp_I_eq_one (f := fun t ↦ α (1, 1 - t) - 2 * Real.pi)
      ((hα_cont.comp (f := fun t ↦ (1, 1 - t)) (by fun_prop) fun _ ht ↦
        ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩).sub
        continuousOn_const) (by rw [sub_zero, hα11, sub_self]) (fun t ht ↦ by
        have hexp := hα_exp (1, 1 - t)
          ⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
        dsimp only [Function.comp_apply] at hexp; rw [hΦ1v, hgLL] at hexp
        rw [show Complex.I * ((α (1, 1 - t) - 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (α (1, 1 - t) : ℂ) + -((2 * (Real.pi : ℂ)) * Complex.I) by
          push_cast; ring, Complex.exp_add, hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I,
          inv_one, mul_one]) 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_self] at h0; linarith
  have hdiag_lift {a₀ b₀ a b : ℝ} {f : ℝ → ℂ} {Jf : Set ℝ} {um : ℝ → ℝ}
      (hab : a ≤ b) (hsub_ab : Icc a b ⊆ Icc a₀ b₀)
      (hJf : IsOpen Jf) (hsub_f : Icc a₀ b₀ ⊆ Jf) (hf_cd : ContDiffOn ℝ 1 (deriv f) Jf)
      (hreg_f : ∀ t ∈ Icc a₀ b₀, deriv f t ≠ 0) (hum_c : Continuous um)
      (hum_m : ∀ t ∈ Icc a b, um t ∈ Icc (0 : ℝ) 1)
      (hexp_f : ∀ t ∈ Icc a b, Complex.exp (Complex.I * (α (um t, 0) : ℂ)) =
        (‖deriv f t‖⁻¹ : ℝ) • deriv f t) :
      ∫ t in a..b, TauCeti.angleDeriv (deriv f) t = α (um b, 0) - α (um a, 0) :=
    TauCeti.integral_angleDeriv_eq_sub_of_exp_lift hab
      (fun _ ht ↦ (hf_cd.differentiableOn one_ne_zero).differentiableAt
        (hJf.mem_nhds (hsub_f (hsub_ab ht))))
      (((hf_cd.continuousOn_deriv_of_isOpen hJf le_rfl).mono hsub_f).mono hsub_ab)
      (fun t ht ↦ hreg_f t (hsub_ab ht))
      (hα_cont.comp (f := fun t ↦ (um t, 0)) (by fun_prop)
        fun t ht ↦ ⟨hum_m t ht, ⟨le_rfl, zero_le_one⟩⟩)
      fun t ht ↦ (hexp_f t ht).symm
  have hdiag_L : ∫ t in (0 : ℝ)..s_c - r, TauCeti.angleDeriv (deriv η₁) t =
      α (1 / 4, 0) - α (0, 0) := by
    let um₁ : ℝ → ℝ := fun t ↦ t / (4 * (s_c - r))
    have hum₁ : ∀ t ∈ Icc 0 (s_c - r), um₁ t ∈ Icc (0 : ℝ) (1 / 4) := fun _ ht ↦
      ⟨div_nonneg ht.1 (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith [ht.2])⟩
    have h := hdiag_lift (by linarith) (Icc_subset_Icc le_rfl (by linarith)) hJ₁ hsub₁
      hdη₁_cd hreg₁ (by fun_prop)
      (fun t ht ↦ ⟨(hum₁ t ht).1, (hum₁ t ht).2.trans (by norm_num)⟩) fun t ht ↦ by
        have hexp := hα_exp (um₁ t, 0) ⟨⟨(hum₁ t ht).1, (hum₁ t ht).2.trans (by norm_num)⟩,
          ⟨le_rfl, zero_le_one⟩⟩
        dsimp only [Function.comp_apply] at hexp; rw [hΦ_bot] at hexp
        have hb : (hopfBeta₁ L s_c r (um₁ t), hopfBeta₂ L s_c r (um₁ t)) = (t, t) := by
          dsimp only [hopfBeta₁, hopfBeta₂]; simp only [(hum₁ t ht).2, ↓reduceIte]
          ext <;> (dsimp only [um₁]; field_simp [(by linarith : s_c - r ≠ 0)])
        rwa [hb, hopfSecant_diag_le (by linarith [ht.2])] at hexp
    rwa [show um₁ (s_c - r) = 1 / 4 by dsimp only [um₁]; field_simp [(by linarith : s_c - r ≠ 0)],
      show um₁ 0 = 0 by simp [um₁]] at h
  have hdiag_R : ∫ t in (s_c + r)..L, TauCeti.angleDeriv (deriv η₂) t =
      α (1, 0) - α (3 / 4, 0) := by
    let um₂ : ℝ → ℝ := fun t ↦ 3 / 4 + (t - (s_c + r)) / (4 * (L - s_c - r))
    have hum₂ : ∀ t ∈ Icc (s_c + r) L, um₂ t ∈ Icc (3 / 4) 1 := fun t ht ↦ by
      have hpos : 0 < 4 * (L - s_c - r) := by linarith
      have hle : (t - (s_c + r)) / (4 * (L - s_c - r)) ≤ 1 / 4 :=
        (div_le_iff₀ hpos).mpr (by linarith [ht.2])
      exact ⟨by dsimp only [um₂]; linarith [div_nonneg (sub_nonneg.mpr ht.1) hpos.le],
        by dsimp only [um₂]; linarith⟩
    have h := hdiag_lift (by linarith) (Icc_subset_Icc (by linarith) le_rfl) hJ₂ hsub₂
      hdη₂_cd hreg₂ (by fun_prop)
      (fun t ht ↦ ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans (hum₂ t ht).1, (hum₂ t ht).2⟩)
      fun t ht ↦ by
        have hm := hum₂ t ht
        have hexp := hα_exp (um₂ t, 0)
          ⟨⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans hm.1, hm.2⟩, ⟨le_rfl, zero_le_one⟩⟩
        dsimp only [Function.comp_apply] at hexp; rw [hΦ_bot] at hexp
        have hb : (hopfBeta₁ L s_c r (um₂ t), hopfBeta₂ L s_c r (um₂ t)) = (t, t) := by
          rcases hm.1.eq_or_lt with h34 | h34_lt
          · have ht0 : t = s_c + r := by
              dsimp only [um₂] at h34
              rcases div_eq_zero_iff.mp
                (by linarith : (t - (s_c + r)) / (4 * (L - s_c - r)) = 0) with h | h <;> linarith
            rw [← h34, ht0]; dsimp only [hopfBeta₁, hopfBeta₂]; ext <;> norm_num; ring
          · dsimp only [hopfBeta₁, hopfBeta₂]
            simp only [show ¬(um₂ t ≤ 1 / 4) by linarith, show ¬(um₂ t ≤ 1 / 2) by linarith,
              not_le.mpr h34_lt, ↓reduceIte]
            have heq : s_c + r + (L - s_c - r) * (4 * um₂ t - 3) = t := by
              dsimp only [um₂]; field_simp [(by linarith : L - s_c - r ≠ 0)]; ring
            exact Prod.ext heq heq
        rwa [hb, hopfSecant_diag_gt (by linarith [ht.1])] at hexp
    rwa [show um₂ L = 1 by dsimp only [um₂]; field_simp [(by linarith : L - s_c - r ≠ 0)]; ring,
      show um₂ (s_c + r) = 3 / 4 by simp [um₂]] at h
  have hbridge_gap : |α (3 / 4, 0) - α (1 / 4, 0)| ≤ Real.pi - 2 * ηgap :=
    abs_sub_le_of_cos_ge (f := fun u ↦ α (u, 0)) (by norm_num)
      (hα_cont.comp (f := fun u ↦ (u, 0)) (by fun_prop) fun _ hu ↦
        ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hu.1,
          hu.2.trans (by norm_num : (3 / 4 : ℝ) ≤ 1)⟩, ⟨le_rfl, zero_le_one⟩⟩)
      hδ₀_pos hδ₀_le fun u hu ↦ by
        have hexp := hα_exp (u, 0) ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans hu.1,
          hu.2.trans (by norm_num : (3 / 4 : ℝ) ≤ 1)⟩, ⟨le_rfl, zero_le_one⟩⟩
        dsimp only [Function.comp_apply] at hexp; rw [hΦ_bot] at hexp
        have hconj_b : starRingEnd ℂ b = Complex.exp (-Complex.I * (Complex.arg b : ℂ)) := by
          have h := Complex.norm_mul_exp_arg_mul_I b
          rw [hb_norm, Complex.ofReal_one, one_mul, mul_comm] at h
          conv_lhs => rw [← h]
          rw [← Complex.exp_conj]; simp [mul_comm]
        have hmul : Complex.exp (Complex.I * ((α (u, 0) - Complex.arg b : ℝ) : ℂ)) =
            starRingEnd ℂ b *
              hopfSecant η η₁ η₂ L s_c (hopfBeta₁ L s_c r u, hopfBeta₂ L s_c r u) := by
          rw [hconj_b, ← hexp, ← Complex.exp_add]; congr 1; push_cast; ring
        have hre := congrArg Complex.re hmul; rw [exp_I_re_eq_cos] at hre; rw [hre]
        obtain ⟨h1, h2, h3, h4⟩ := hopfBeta_bridge_mem (L := L) hr_pos hu
        exact hopfBridge_cos_le hL hs_c hJ₁ hsub₁ hη₁_cd1 hJ₂ hsub₂ hη₂_cd1 hclosed hinj hEq₁ hEq₂
          hreg₁ hreg₂ hb_norm hb_e₁_pos hc₀_le rfl hb_e₂_eq hr_lt_sc hr_lt_Lsc
          (fun x hx ↦ by
            rw [← dist_eq_norm]
            exact (hδ₁ x ⟨by linarith [hx.1], hx.2⟩ (by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
              linarith [hx.1, min_le_left δ₁ δ₂])).le)
          (fun x hx ↦ by
            rw [← dist_eq_norm]
            exact (hδ₂ x ⟨hx.1, by linarith [hx.2]⟩ (by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
              linarith [hx.2, min_le_right δ₁ δ₂])).le) h1 h2 h3 h4
  have hadd1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := 0)
    (b := s_c - r) (c := s_c)
    ((hang₁.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
    ((hang₁.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
      (by linarith))).symm
  have hadd2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := s_c)
    (b := s_c + r) (c := L)
    ((hang₂.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
    ((hang₂.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
      (by linarith))).symm
  have htail {a b Mf : ℝ} {f : ℝ → ℂ} (hab : a ≤ b) (hb_len : b - a = r)
      (hMf : ∀ x ∈ Icc a b, ‖TauCeti.angleDeriv (deriv f) x‖ ≤ Mf) (hMfM : Mf ≤ M) :
      |∫ t in a..b, TauCeti.angleDeriv (deriv f) t| ≤ M * r := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := TauCeti.angleDeriv (deriv f)) fun t ht ↦ by
        rw [uIoc_of_le hab] at ht; exact (hMf t ⟨ht.1.le, ht.2⟩).trans hMfM
    rwa [Real.norm_eq_abs, hb_len, abs_of_nonneg hr_pos.le] at hle
  have herr1 := htail (by linarith : s_c - r ≤ s_c) (sub_sub_cancel s_c r)
    (fun t ht ↦ hM₁ t ⟨by linarith [ht.1], ht.2⟩) ((le_max_left M₁ M₂).trans (le_max_left _ 1))
  have herr2 := htail (by linarith : s_c ≤ s_c + r) (add_sub_cancel_left s_c r)
    (fun t ht ↦ hM₂ t ⟨ht.1, by linarith [ht.2]⟩) ((le_max_right M₁ M₂).trans (le_max_left _ 1))
  rw [hadd1, hadd2, hdiag_L, hdiag_R, hα0, hα10, sub_zero]
  linarith [(abs_le.mp hbridge_gap).2, (abs_le.mp herr1).1, (abs_le.mp herr2).1]

private lemma nonantiparallel_symm {v w : ℂ} (hv : v ≠ 0)
    (h : ∀ c : ℝ, c ≤ 0 → w ≠ c • v) : ∀ c : ℝ, c ≤ 0 → (-v) ≠ c • (-w) := fun c hc heq ↦ by
  rcases hc.eq_or_lt with rfl | hneg
  · exact hv (neg_eq_zero.mp (by simpa using heq))
  · refine h c⁻¹ (inv_nonpos.mpr hneg.le) ?_
    have hinv := congrArg (c⁻¹ • ·) (neg_inj.mp (smul_neg c w ▸ heq))
    rw [smul_smul, inv_mul_cancel₀ hneg.ne, one_smul] at hinv; exact hinv.symm

private lemma isMinOn_im_ne_zero {w : ℝ → ℂ} {J : Set ℝ} {L : ℝ}
    (hL : 0 < L) (hJ : IsOpen J) (hsub : Icc 0 L ⊆ J) (hw_cd1 : ContDiffOn ℝ 1 w J)
    (hmin0 : IsMinOn (fun t ↦ (w t).im) (Icc 0 L) 0) (hdim : (deriv w 0).im < 0) : False := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hw_cd1.differentiableOn one_ne_zero).differentiableAt
      (hJ.mem_nhds (hsub (left_mem_Icc.mpr hL.le)))).hasDerivAt
  have hIoc : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioc 0 L :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨L, hL, fun _ hh ↦ ⟨hh.1, hh.2.le⟩⟩
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • ((w (0 + h)).im - (w 0).im)) (𝓝[>] 0)
      (𝓝 (deriv w 0).im) := by simpa using hd.tendsto_slope_zero_right
  obtain ⟨h, hh_ioc, hh_neg⟩ := (hIoc.and (hslope (Iio_mem_nhds hdim))).exists
  have h0 := mul_nonneg (inv_nonneg.mpr hh_ioc.1.le)
    (sub_nonneg.mpr (hmin0 ⟨hh_ioc.1.le, hh_ioc.2⟩))
  linarith [show h⁻¹ * ((w h).im - (w 0).im) < 0 by simpa [smul_eq_mul, zero_add] using hh_neg]

private lemma turning_corner_pos_case {v : ℝ → ℂ} {Jv : Set ℝ} {L s₀ : ℝ}
    (hL : 0 < L) (hJv : IsOpen Jv) (hsub_v : Icc 0 L ⊆ Jv) (hv_cd : ContDiffOn ℝ 2 v Jv)
    (hv_cl : v 0 = v L) (hv_inj : InjOn v (Ico 0 L))
    (hv_reg : ∀ t ∈ Icc 0 L, deriv v t ≠ 0) (hv_cor : ∀ c : ℝ, c ≤ 0 → deriv v L ≠ c • deriv v 0)
    (hs₀_ioo : s₀ ∈ Ioo 0 L) (hv_min : ∀ t ∈ Icc 0 L, (v s₀).im ≤ (v t).im)
    (hv_re : 0 < (deriv v s₀).re) (hv_im : (deriv v s₀).im = 0) :
    Real.pi < (TauCeti.Contour.jordanSign v 0 L : ℝ) *
      ∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv v) t := by
  have hv_cd1 : ContDiffOn ℝ 1 v Jv := hv_cd.of_le (by norm_num)
  have hv_ac := contDiffOn_ac hL.le hJv hsub_v hv_cd1
  have hjs : TauCeti.Contour.jordanSign v 0 L = 1 := by
    rcases hv_ac.jordanSign_eq_one_or_neg_one hL hv_cl hv_inj with h1 | hn1
    · exact h1
    · exfalso
      have hev := hv_ac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hv_cl hv_inj
        hs₀_ioo ((hv_cd1.differentiableOn one_ne_zero).differentiableAt
          (hJv.mem_nhds (hsub_v (Ioo_subset_Icc_self hs₀_ioo)))).hasDerivAt
        (hv_reg s₀ (Ioo_subset_Icc_self hs₀_ioo))
      rw [hn1] at hev; obtain ⟨h, hh_mem, hh_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hmem_im : (v s₀).im ≤ _ := filledHull_im_ge hL.le hv_min hh_mem.1.1
      simp only [Int.cast_neg, Int.cast_one, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        add_zero, zero_add] at hmem_im
      nlinarith [hh_pos, hv_re]
  rw [hjs, Int.cast_one, one_mul]; set s_c : ℝ := L - s₀
  have hs_c : s_c ∈ Ioo 0 L := ⟨by linarith [hs₀_ioo.2], by linarith [hs₀_ioo.1]⟩
  let η₁ : ℝ → ℂ := fun s ↦ v (s + s₀); let η₂ : ℝ → ℂ := fun s ↦ v (s + -s_c)
  let η : ℝ → ℂ := fun s ↦ if s ≤ s_c then η₁ s else η₂ s
  let J₁ : Set ℝ := (· + s₀) ⁻¹' Jv; let J₂ : Set ℝ := (· + -s_c) ⁻¹' Jv
  have hJ₁ : IsOpen J₁ := hJv.preimage (continuous_id.add continuous_const)
  have hJ₂ : IsOpen J₂ := hJv.preimage (continuous_id.add continuous_const)
  have hsub₁ : Icc 0 s_c ⊆ J₁ :=
    fun _ hs ↦ hsub_v ⟨by linarith [hs.1, hs₀_ioo.1], by linarith [hs.2]⟩
  have hsub₂ : Icc s_c L ⊆ J₂ :=
    fun _ hs ↦ hsub_v ⟨by linarith [hs.1], by linarith [hs.2, hs_c.1]⟩
  have hη₁_cd : ContDiffOn ℝ 2 η₁ J₁ :=
    hv_cd.comp (contDiff_id.add contDiff_const).contDiffOn fun _ h ↦ h
  have hη₂_cd : ContDiffOn ℝ 2 η₂ J₂ :=
    hv_cd.comp (contDiff_id.add contDiff_const).contDiffOn fun _ h ↦ h
  have hEq₂ : EqOn η η₂ (Icc s_c L) := fun s hs ↦ by
    dsimp only [η]; rcases hs.1.eq_or_lt with rfl | hgt
    · simp only [le_rfl, ↓reduceIte, η₁, η₂, add_neg_cancel, show s_c + s₀ = L by ring, hv_cl]
    · simp [not_le.mpr hgt]
  have hη_cont : ContinuousOn η (Icc 0 L) := by
    rw [← Set.Icc_union_Icc_eq_Icc hs_c.1.le hs_c.2.le]
    exact ((hη₁_cd.continuousOn.mono hsub₁).congr fun _ hs ↦ by dsimp only [η]; simp [hs.2]
      ).union_of_isClosed ((hη₂_cd.continuousOn.mono hsub₂).congr hEq₂) isClosed_Icc isClosed_Icc
  have hη_cl : η 0 = η L := by
    simp only [η, η₁, η₂, hs_c.1.le, not_le.mpr hs_c.2, ↓reduceIte, zero_add]; congr 1; ring
  have hη_inj : InjOn η (Ico 0 L) := by
    let φ : ℝ → ℝ := fun s ↦ if s < s_c then s + s₀ else s - s_c
    have hφ_mem : ∀ s ∈ Ico 0 L, φ s ∈ Ico 0 L := fun s hs ↦ by
      dsimp only [φ]; split_ifs <;>
        exact ⟨by linarith [hs.1, hs₀_ioo.1], by linarith [hs.2, hs_c.1]⟩
    have hη_eq : ∀ s ∈ Ico 0 L, η s = v (φ s) := fun s _ ↦ by
      dsimp only [η, η₁, η₂, φ]; rcases lt_trichotomy s s_c with hlt | heq | hgt
      · simp [hlt.le, hlt]
      · simp [heq, show s_c + s₀ = L by ring, hv_cl]
      · simp [not_le.mpr hgt, not_lt.mpr hgt.le, sub_eq_add_neg]
    intro x hx y hy hxy
    have hφ_eq := hv_inj (hφ_mem x hx) (hφ_mem y hy) (by rwa [← hη_eq x hx, ← hη_eq y hy])
    dsimp only [φ] at hφ_eq; split_ifs at hφ_eq <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hη_d₁ {s} (hs : s ∈ J₁) : deriv η₁ s = deriv v (s + s₀) := deriv_comp_add_const hJv hv_cd1 hs
  have hη_d₂ {s} (hs : s ∈ J₂) : deriv η₂ s = deriv v (s + -s_c) :=
    deriv_comp_add_const hJv hv_cd1 hs
  have hbase := turning_corner_base_case (η := η) (η₁ := η₁) (η₂ := η₂)
    hL hs_c hJ₁ hsub₁ hη₁_cd hJ₂ hsub₂ hη₂_cd hη_cont hη_cl hη_inj
    (fun t ht ↦ by
      rw [show η 0 = v s₀ by simp [η, η₁, hs_c.1.le]]
      dsimp only [η, η₁, η₂]; split_ifs <;>
        exact hv_min _ ⟨by linarith [ht.1, hs₀_ioo.1], by linarith [ht.2, hs_c.1]⟩)
    (fun _ hs ↦ by dsimp only [η]; simp [hs.2]) hEq₂
    (by rw [hη_d₁ (hsub₁ (left_mem_Icc.mpr hs_c.1.le)),
      hη_d₂ (hsub₂ (right_mem_Icc.mpr hs_c.2.le))]; congr 1; ring)
    (fun t ht ↦ by
      rw [hη_d₁ (hsub₁ ht)]; exact hv_reg _ ⟨by linarith [ht.1, hs₀_ioo.1], by linarith [ht.2]⟩)
    (fun t ht ↦ by
      rw [hη_d₂ (hsub₂ ht)]; exact hv_reg _ ⟨by linarith [ht.1], by linarith [ht.2, hs_c.1]⟩)
    (by rw [hη_d₁ (hsub₁ (left_mem_Icc.mpr hs_c.1.le)), zero_add]; exact hv_re)
    (by rw [hη_d₁ (hsub₁ (left_mem_Icc.mpr hs_c.1.le)), zero_add]; exact hv_im)
    (by rw [hη_d₂ (hsub₂ (left_mem_Icc.mpr hs_c.2.le)), hη_d₁ (hsub₁ (right_mem_Icc.mpr hs_c.1.le)),
          add_neg_cancel, show s_c + s₀ = L by ring]
        intro c hc heq; rcases hc.eq_or_lt with rfl | hneg
        · exact hv_reg 0 (left_mem_Icc.mpr hL.le) (by simpa using heq)
        · refine hv_cor c⁻¹ (inv_nonpos.mpr hneg.le) ?_
          have hinv := congrArg (c⁻¹ • ·) heq
          rw [smul_smul, inv_mul_cancel₀ hneg.ne, one_smul] at hinv; exact hinv.symm)
  have hI_1 : (∫ t in (0 : ℝ)..s_c, TauCeti.angleDeriv (deriv η₁) t) =
      ∫ t in s₀..L, TauCeti.angleDeriv (deriv v) t := by
    have h := angleDeriv_comp_add_const hs_c.1.le hJv
      (fun _ ht ↦ hsub_v ⟨by linarith [ht.1, hs₀_ioo.1], by linarith [ht.2]⟩) hv_cd (d := s₀)
    rwa [zero_add, show s_c + s₀ = L by ring] at h
  have hI_2 : (∫ t in s_c..L, TauCeti.angleDeriv (deriv η₂) t) =
      ∫ t in (0 : ℝ)..s₀, TauCeti.angleDeriv (deriv v) t := by
    have h := angleDeriv_comp_add_const hs_c.2.le hJv
      (fun _ ht ↦ hsub_v ⟨by linarith [ht.1], by linarith [ht.2, hs_c.1]⟩) hv_cd (d := -s_c)
    rwa [add_neg_cancel, show L + -s_c = s₀ by ring] at h
  have hang := angleDeriv_continuousOn hJv hsub_v hv_cd hv_reg
  rw [hI_1, hI_2, add_comm] at hbase
  rwa [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hang.mono (Icc_subset_Icc le_rfl hs₀_ioo.2.le)).intervalIntegrable_of_Icc hs₀_ioo.1.le)
    ((hang.mono (Icc_subset_Icc hs₀_ioo.1.le le_rfl)).intervalIntegrable_of_Icc hs₀_ioo.2.le)]
    at hbase

private lemma abs_turning_corner_gt_pi {γ₀ : ℝ → ℂ} {J : Set ℝ} {L : ℝ}
    (hL : 0 < L) (hJ : IsOpen J) (hsub : Icc 0 L ⊆ J) (hγ₀ : ContDiffOn ℝ 2 γ₀ J)
    (hclosed : γ₀ 0 = γ₀ L) (hinj : InjOn γ₀ (Ico 0 L))
    (hreg : ∀ t ∈ Icc 0 L, deriv γ₀ t ≠ 0)
    (hcorner : ∀ c : ℝ, c ≤ 0 → deriv γ₀ L ≠ c • deriv γ₀ 0) :
    Real.pi <
      (TauCeti.Contour.jordanSign γ₀ 0 L : ℝ) *
        ∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv γ₀) t := by
  have hd0_ne : deriv γ₀ 0 ≠ 0 := hreg 0 (left_mem_Icc.mpr hL.le)
  let u : ℂ := -Complex.I * starRingEnd ℂ ((‖deriv γ₀ 0‖⁻¹ : ℝ) • deriv γ₀ 0)
  have hu_ne : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    ((map_ne_zero _).mpr (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hd0_ne)) hd0_ne))
  let w : ℝ → ℂ := fun t ↦ u * γ₀ t
  have hw_cd : ContDiffOn ℝ 2 w J := contDiffOn_const.mul hγ₀
  have hw_cd1 : ContDiffOn ℝ 1 w J := hw_cd.of_le (by norm_num)
  have hw_d {t} (ht : t ∈ J) : deriv w t = u * deriv γ₀ t :=
    ((ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt.comp_hasDerivAt t
      (((hγ₀.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        (hJ.mem_nhds ht)).hasDerivAt).deriv
  have hw_closed : w 0 = w L := by dsimp only [w]; rw [hclosed]
  have hw_inj : InjOn w (Ico 0 L) := fun _ hx _ hy hxy ↦ hinj hx hy (mul_left_cancel₀ hu_ne hxy)
  have hw_reg : ∀ t ∈ Icc 0 L, deriv w t ≠ 0 := fun t ht ↦ by
    rw [hw_d (hsub ht)]; exact mul_ne_zero hu_ne (hreg t ht)
  have hw_corner : ∀ c : ℝ, c ≤ 0 → deriv w L ≠ c • deriv w 0 := fun c hc heq ↦ by
    rw [hw_d (hsub (right_mem_Icc.mpr hL.le)), hw_d (hsub (left_mem_Icc.mpr hL.le)),
      Complex.real_smul, mul_comm (c : ℂ), mul_assoc u, mul_comm (deriv γ₀ 0) (c : ℂ)] at heq
    exact hcorner c hc (by simpa [Complex.real_smul] using mul_left_cancel₀ hu_ne heq)
  have hw_ang : (∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv w) t) =
      ∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv γ₀) t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have hev : deriv w =ᶠ[𝓝 t] fun r ↦ u * deriv γ₀ r :=
        Filter.mem_of_superset (hJ.mem_nhds (hsub (uIcc_of_le hL.le ▸ ht))) fun _ hr ↦ hw_d hr
      rw [← angleDeriv_const_mul hu_ne (deriv γ₀) t, TauCeti.angleDeriv_apply,
        TauCeti.angleDeriv_apply, hev.self_of_nhds, hev.deriv_eq]
  have hw_d0_neg : (deriv w 0).im < 0 := by
    rw [hw_d (hsub (left_mem_Icc.mpr hL.le))]
    have he : u * deriv γ₀ 0 = ((-‖deriv γ₀ 0‖ : ℝ) : ℂ) * Complex.I := by
      have hconj : deriv γ₀ 0 * starRingEnd ℂ (deriv γ₀ 0) = ((‖deriv γ₀ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      dsimp only [u]; rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
      calc (-Complex.I * (((‖deriv γ₀ 0‖⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (deriv γ₀ 0))) * deriv γ₀ 0
          = -Complex.I * ((‖deriv γ₀ 0‖⁻¹ : ℝ) : ℂ) *
              (deriv γ₀ 0 * starRingEnd ℂ (deriv γ₀ 0)) := by ring
        _ = ((-‖deriv γ₀ 0‖ : ℝ) : ℂ) * Complex.I := by
            rw [hconj]; push_cast; field_simp [norm_ne_zero_iff.mpr hd0_ne]
    rw [he]; simpa using neg_lt_zero.mpr (norm_pos_iff.mpr hd0_ne)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩
    (Complex.continuous_im.comp_continuousOn (hw_cd1.continuousOn.mono hsub))
  have ht₀_ioo : t₀ ∈ Ioo 0 L :=
    ⟨lt_of_le_of_ne ht₀_mem.1 (fun ht0 ↦ isMinOn_im_ne_zero hL hJ hsub hw_cd1
      (ht0.symm ▸ ht₀_min) hw_d0_neg),
     lt_of_le_of_ne ht₀_mem.2 (fun htL ↦ isMinOn_im_ne_zero hL hJ hsub hw_cd1
      (fun _ ht ↦ by change (w 0).im ≤ _; rw [hw_closed, ← htL]; exact ht₀_min ht) hw_d0_neg)⟩
  have hwt₀_im : (deriv w t₀).im = 0 := by
    have hloc : IsLocalMin (fun t ↦ (w t).im) t₀ :=
      Filter.mem_of_superset (Icc_mem_nhds ht₀_ioo.1 ht₀_ioo.2) fun _ ht ↦ ht₀_min ht
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀
      ((hw_cd1.differentiableOn one_ne_zero).differentiableAt
        (hJ.mem_nhds (hsub (Ioo_subset_Icc_self ht₀_ioo)))).hasDerivAt).deriv
    change deriv (fun t ↦ (w t).im) t₀ = (deriv w t₀).im at hd; linarith [hloc.deriv_eq_zero]
  have hwt₀_re_ne : (deriv w t₀).re ≠ 0 := fun hre ↦
    hw_reg t₀ (Ioo_subset_Icc_self ht₀_ioo) (Complex.ext hre hwt₀_im)
  rw [← hw_ang, ← jordanSign_const_mul hu_ne γ₀ 0 L]
  rcases lt_or_gt_of_ne hwt₀_re_ne with hneg | hpos
  · let v : ℝ → ℂ := fun t ↦ w (L - t); let Jv : Set ℝ := (L - ·) ⁻¹' J
    have hJv : IsOpen Jv := hJ.preimage (continuous_const.sub continuous_id)
    have hsub_v : Icc 0 L ⊆ Jv := fun _ ht ↦ hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hv_cd : ContDiffOn ℝ 2 v Jv :=
      hw_cd.comp (contDiff_const.sub contDiff_id).contDiffOn fun _ h ↦ h
    have hv_d {t} (ht : t ∈ Jv) : deriv v t = -deriv w (L - t) := by
      have hc := ((hw_cd1.differentiableOn one_ne_zero).differentiableAt
        (hJ.mem_nhds ht)).hasDerivAt.scomp t (by simpa using (hasDerivAt_id' t).const_sub L)
      rw [neg_one_smul] at hc; exact hc.deriv
    have hv_reg : ∀ t ∈ Icc 0 L, deriv v t ≠ 0 := fun t ht ↦ by
      rw [hv_d (hsub_v ht)]
      exact neg_ne_zero.mpr (hw_reg _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have hpos_v := turning_corner_pos_case hL hJv hsub_v hv_cd (by dsimp only [v]; simp [hw_closed])
      (fun x hx y hy hxy ↦ by
        rcases hx.1.eq_or_lt with hx0 | _ <;> rcases hy.1.eq_or_lt with hy0 | _
        · linarith
        · have h0 : w 0 = w (L - y) := by
            dsimp only [v] at hxy; rwa [← hx0, sub_zero, ← hw_closed] at hxy
          linarith [hw_inj ⟨le_rfl, hL⟩ ⟨by linarith [hy.2], by linarith⟩ h0, hy.2]
        · have h0 : w (L - x) = w 0 := by
            dsimp only [v] at hxy; rwa [← hy0, sub_zero, ← hw_closed] at hxy
          linarith [hw_inj ⟨by linarith [hx.2], by linarith⟩ ⟨le_rfl, hL⟩ h0, hx.2]
        · linarith [hw_inj ⟨by linarith [hx.2], by linarith⟩ ⟨by linarith [hy.2], by linarith⟩ hxy])
      hv_reg
      (by rw [hv_d (hsub_v (right_mem_Icc.mpr hL.le)), hv_d (hsub_v (left_mem_Icc.mpr hL.le)),
            sub_self, sub_zero]
          exact nonantiparallel_symm (hw_reg 0 (left_mem_Icc.mpr hL.le)) hw_corner)
      (s₀ := L - t₀) ⟨by linarith [ht₀_ioo.2], by linarith [ht₀_ioo.1]⟩
      (fun _ ht ↦ by
        dsimp only [v]; rw [sub_sub_cancel]; exact ht₀_min ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (by rw [hv_d (hsub_v ⟨by linarith [ht₀_ioo.2], by linarith [ht₀_ioo.1]⟩), sub_sub_cancel]
          simp [hneg])
      (by rw [hv_d (hsub_v ⟨by linarith [ht₀_ioo.2], by linarith [ht₀_ioo.1]⟩), sub_sub_cancel]
          simp [hwt₀_im])
    have hv_js : TauCeti.Contour.jordanSign v 0 L = -TauCeti.Contour.jordanSign w 0 L := by
      simpa [v, zero_add] using (contDiffOn_ac hL.le hJ hsub hw_cd1).jordanSign_comp_sub
    have hdw_cd : ContDiffOn ℝ 1 (deriv w) J := hw_cd.deriv_of_isOpen hJ (by norm_num)
    have hv_ang : (∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv v) t) =
        -∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv w) t := by
      have hcongr : (∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv v) t) =
          ∫ t in (0 : ℝ)..L, -TauCeti.angleDeriv (deriv w) (L - t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hL.le] at ht
          have hev : deriv v =ᶠ[𝓝 t] fun r ↦ -deriv w (L - r) :=
            Filter.mem_of_superset (hJv.mem_nhds (hsub_v ht)) fun _ hr ↦ hv_d hr
          have hc := ((hdw_cd.differentiableOn one_ne_zero).differentiableAt
            (hJ.mem_nhds (hsub_v ht : L - t ∈ J))).hasDerivAt.scomp
            t (by simpa using (hasDerivAt_id' t).const_sub L) |>.neg
          rw [neg_one_smul, neg_neg] at hc
          rw [TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply, hev.self_of_nhds,
            (hc.congr_of_eventuallyEq hev).deriv]
          simp only [map_neg, neg_mul, Complex.neg_im, norm_neg, neg_div]
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]; simp
    rw [hv_js, hv_ang, Int.cast_neg] at hpos_v; linarith
  · exact turning_corner_pos_case hL hJ hsub hw_cd hw_closed hw_inj hw_reg hw_corner
      ht₀_ioo ht₀_min hpos hwt₀_im

/-- **Hyperbolic Gauss–Bonnet Non-Vanishing on Simple 1-Corner Loops**:
if `X : ℝ → Hyp2` is an arc-length `C²` curve on an open convex interval `I` containing
`[s₁, s₂]` (`s₁ < s₂`) such that `X s₁ = X s₂`, `InjOn X (Ico s₁ s₂)`, and the corner tangents are
not anti-parallel (`∀ c : ℝ, c ≤ 0 → tangentVec X s₂ ≠ c • tangentVec X s₁`), then
`π < |∫ s in s₁..s₂, geodesicCurv X s|`, and in particular `∫ s in s₁..s₂, geodesicCurv X s ≠ 0`. -/
theorem integral_geodesicCurv_ne_zero_of_simple_corner_loop
    {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) (hlt : s₁ < s₂)
    (hclosed : X s₁ = X s₂) (hinj : InjOn X (Ico s₁ s₂))
    (hcorner : ∀ c : ℝ, c ≤ 0 → tangentVec X s₂ ≠ c • tangentVec X s₁) :
    Real.pi < |∫ s in s₁..s₂, geodesicCurv X s| ∧
      ∫ s in s₁..s₂, geodesicCurv X s ≠ 0 := by
  let L : ℝ := s₂ - s₁; have hL : 0 < L := sub_pos.mpr hlt
  let z : ℝ → ℂ := fun s ↦ hyp2ToUHP (X s : Minkowski3)
  let γ₀ : ℝ → ℂ := fun t ↦ z (t + s₁); let J : Set ℝ := (· + s₁) ⁻¹' I
  have hJ : IsOpen J := hX.isOpen.preimage (continuous_id.add continuous_const)
  have hsub : Icc 0 L ⊆ J := fun _ ht ↦
    (convex_iff_ordConnected.mp hX.convex).out hs₁ hs₂ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz_cd : ContDiffOn ℝ 2 z I := contDiffOn_uhp_of_arcLength hX
  have hγ₀_cd : ContDiffOn ℝ 2 γ₀ J :=
    hz_cd.comp (contDiff_id.add contDiff_const).contDiffOn fun _ h ↦ h
  have hγ₀_cd1 : ContDiffOn ℝ 1 γ₀ J := hγ₀_cd.of_le (by norm_num)
  have hγ₀_d {t} (ht : t ∈ J) : deriv γ₀ t = deriv z (t + s₁) :=
    deriv_comp_add_const hX.isOpen (hz_cd.of_le (by norm_num)) ht
  have hγ₀_cl : γ₀ 0 = γ₀ L := by
    dsimp only [γ₀, z]; rw [zero_add, show L + s₁ = s₂ by ring, hclosed]
  have hγ₀_inj : InjOn γ₀ (Ico 0 L) := fun _ hx _ hy hxy ↦ by
    linarith [hinj ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (hyp2ToUHP_injOn_hyp2 hxy)]
  have hγ₀_im_pos : ∀ t ∈ Icc 0 L, 0 < (γ₀ t).im := fun t _ ↦ hyp2ToUHP_im_pos (X (t + s₁))
  have hγ₀_reg : ∀ t ∈ Icc 0 L, deriv γ₀ t ≠ 0 := fun t ht ↦ by
    rw [hγ₀_d (hsub ht)]; exact norm_ne_zero_iff.mp
      (by rw [norm_deriv_uhp_eq_im hX (hsub ht)]; exact (hyp2ToUHP_im_pos _).ne')
  have harea :=
    jordanSign_mul_integral_re_deriv_div_im_nonneg hL hJ hsub hγ₀_cd hγ₀_cl hγ₀_inj hγ₀_im_pos
  have hturn := abs_turning_corner_gt_pi hL hJ hsub hγ₀_cd hγ₀_cl hγ₀_inj hγ₀_reg (by
    rw [hγ₀_d (hsub (right_mem_Icc.mpr hL.le)), hγ₀_d (hsub (left_mem_Icc.mpr hL.le)),
      zero_add, show L + s₁ = s₂ by ring,
      (hasDerivAt_hyp2ToUHP (hX.hasDerivAt_val hs₁) (hyp2_fst_add_snd_zero_pos (X s₁)).ne').deriv,
      (hasDerivAt_hyp2ToUHP (hX.hasDerivAt_val hs₂) (hyp2_fst_add_snd_zero_pos (X s₂)).ne').deriv,
      hclosed]
    exact fun c hc heq ↦ hcorner c hc (uhpTangent_injective_on_tangent (X s₂)
      (hclosed ▸ hX.lorentzForm_self_tangentVec hs₂)
      (hclosed ▸ hX.lorentzForm_self_tangentVec hs₁) heq))
  have hint_circ : IntervalIntegrable (fun t ↦ (deriv γ₀ t).re / (γ₀ t).im) volume 0 L :=
    ((Complex.continuous_re.comp_continuousOn
        ((hγ₀_cd1.continuousOn_deriv_of_isOpen hJ le_rfl).mono hsub)).div
      (Complex.continuous_im.comp_continuousOn (hγ₀_cd1.continuousOn.mono hsub))
      fun t ht ↦ (hγ₀_im_pos t ht).ne').intervalIntegrable_of_Icc hL.le
  have hgeod_eq : (∫ s in s₁..s₂, geodesicCurv X s) =
      (∫ t in (0 : ℝ)..L, TauCeti.angleDeriv (deriv γ₀) t) +
        ∫ t in (0 : ℝ)..L, (deriv γ₀ t).re / (γ₀ t).im := by
    have hshift :
        (∫ s in s₁..s₂, geodesicCurv X s) = ∫ t in (0 : ℝ)..L, geodesicCurv X (t + s₁) := by
      rw [intervalIntegral.integral_comp_add_right (f := geodesicCurv X) (a := 0) (b := L) s₁]
      simp [L]
    have hdz_cd : ContDiffOn ℝ 1 (deriv z) I := hz_cd.deriv_of_isOpen hX.isOpen (by norm_num)
    have hcongr : (∫ t in (0 : ℝ)..L, geodesicCurv X (t + s₁)) =
        ∫ t in (0 : ℝ)..L, (TauCeti.angleDeriv (deriv γ₀) t + (deriv γ₀ t).re / (γ₀ t).im) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hL.le] at ht; rw [geodesicCurv_eq_uhp hX (hsub ht)]
        have hev : deriv γ₀ =ᶠ[𝓝 t] fun r ↦ deriv z (r + s₁) :=
          Filter.mem_of_superset (hJ.mem_nhds (hsub ht)) fun _ hr ↦ hγ₀_d hr
        rw [show TauCeti.angleDeriv (deriv z) (t + s₁) = TauCeti.angleDeriv (deriv γ₀) t by
          rw [TauCeti.angleDeriv_apply, TauCeti.angleDeriv_apply, hev.self_of_nhds, hev.deriv_eq,
            deriv_comp_add_const hX.isOpen hdz_cd (hsub ht)], hγ₀_d (hsub ht)]
    rw [hshift, hcongr, intervalIntegral.integral_add
      ((angleDeriv_continuousOn hJ hsub hγ₀_cd hγ₀_reg).intervalIntegrable_of_Icc hL.le)
      hint_circ]
  set σ : ℝ := (TauCeti.Contour.jordanSign γ₀ 0 L : ℝ)
  have hσ_gt : Real.pi < σ * ∫ s in s₁..s₂, geodesicCurv X s := by rw [hgeod_eq, mul_add]; linarith
  have hσ_abs : |σ| = 1 := by
    rcases (contDiffOn_ac hL.le hJ hsub hγ₀_cd1).jordanSign_eq_one_or_neg_one hL hγ₀_cl hγ₀_inj with
      h | h <;> simp [σ, h]
  have hpi_lt : Real.pi < |∫ s in s₁..s₂, geodesicCurv X s| := by
    rw [← one_mul |∫ s in s₁..s₂, geodesicCurv X s|, ← hσ_abs, ← abs_mul]
    exact hσ_gt.trans_le (le_abs_self _)
  exact ⟨hpi_lt, fun h0 ↦ by rw [h0, abs_zero] at hpi_lt; linarith [Real.pi_pos]⟩

end

end Papers.arxiv_2101_07916
