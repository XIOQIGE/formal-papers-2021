module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moyan Qin, Huoxiong Wu, Qingying Xue, "The
   limiting weak type behaviors and The lower bound for a new weak $L\log L$ type norm of strong
   maximal operators", arXiv:2104.03497 (v1), https://arxiv.org/abs/2104.03497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.StrongMaximal.WeakOrlicz
public import PaperLib.Analysis.StrongMaximal.Centered
public import PaperLib.Analysis.StrongMaximal.Multilinear

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Orlicz and Weak $L\log L$-Type Spaces for Strong Maximal Operators

This module formalizes the Orlicz profile `phiN`, the space `MemLPhi`, the weak-type Orlicz
weight `weakLPhiWeight`, the weak $L_{\Phi_n}^{1,\infty}$ quasinorm `weakLPhiNorm`, the weak
endpoint boundedness of `strongMaximal` and `centeredStrongMaximal`, and the operator best
constants `operatorNormStrongMaximal` and `operatorNormCenteredStrongMaximal`.
-/

public section

namespace Papers.arxiv_2104_03497

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Orlicz Profile `phiN` -/

section PhiN

/-- The Jessen–Marcinkiewicz–Zygmund Orlicz function `Φ_n(t) = t (1 + (log^+ t)^{n - 1})`
extended by `0` for `t ≤ 0`. -/
noncomputable def phiN (n : ℕ) (t : ℝ) : ℝ :=
  max t 0 * (1 + (max (Real.log t) 0) ^ (n - 1))

theorem phiN_def :
    phiN = fun (n : ℕ) (t : ℝ) ↦ max t 0 * (1 + (max (Real.log t) 0) ^ (n - 1)) := by rfl

@[simp]
theorem phiN_apply (n : ℕ) (t : ℝ) :
    phiN n t = max t 0 * (1 + (max (Real.log t) 0) ^ (n - 1)) := by rfl

theorem phiN_nonneg (n : ℕ) (t : ℝ) : 0 ≤ phiN n t := by
  rw [phiN_apply]; exact mul_nonneg (le_max_right t 0) (by positivity)

theorem phiN_mono (n : ℕ) : Monotone (phiN n) := by
  intro a b hab
  rw [phiN_apply, phiN_apply]
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, zero_mul]; exact mul_nonneg (le_max_right b 0) (by positivity)
  · have hb : 0 < b := ha.trans_le hab
    have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
    refine mul_le_mul (max_le_max_right 0 hab) ?_ (by positivity) (le_max_right b 0)
    exact add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hlog) _)

theorem phiN_eq_self_of_le_one {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    phiN n t = t := by
  rw [phiN_apply, max_eq_left ht0]
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simp
  · rw [max_eq_right (Real.log_nonpos ht0 ht1), zero_pow (by omega), add_zero, mul_one]

theorem phiN_dim_one (t : ℝ) : phiN 1 t = 2 * max t 0 := by
  rw [phiN_apply, Nat.sub_self, pow_zero]; ring

private lemma one_add_pow_add_le_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    1 + (a + b) ^ k ≤ 2 ^ k * (1 + a ^ k) * (1 + b ^ k) := by
  have hsum : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hmax : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha k)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb k)
  have hpow : (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) :=
    (pow_le_pow_left₀ (add_nonneg ha hb) hsum k).trans
      ((mul_pow 2 (max a b) k).symm ▸ mul_le_mul_of_nonneg_left hmax (by positivity))
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hprod : 1 + a ^ k + b ^ k ≤ (1 + a ^ k) * (1 + b ^ k) := by
    nlinarith [pow_nonneg ha k, pow_nonneg hb k]
  calc 1 + (a + b) ^ k ≤ 2 ^ k + 2 ^ k * (a ^ k + b ^ k) := add_le_add h2k hpow
    _ = 2 ^ k * (1 + a ^ k + b ^ k) := by ring
    _ ≤ 2 ^ k * ((1 + a ^ k) * (1 + b ^ k)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 ^ k * (1 + a ^ k) * (1 + b ^ k) := by ring

theorem phiN_mul_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phiN n (a * b) ≤ 2 ^ (n - 1) * phiN n a * phiN n b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rw [phiN_apply, phiN_apply, phiN_apply, max_eq_left (mul_nonneg ha hb), max_eq_left ha,
    max_eq_left hb]
  have hlog : max (Real.log (a * b)) 0 ≤ max (Real.log a) 0 + max (Real.log b) 0 := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    rw [Real.log_mul ha_pos.ne' hb_pos.ne']
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  have h1 := (add_le_add le_rfl (pow_le_pow_left₀ (le_max_right _ _) hlog (n - 1))).trans
    (one_add_pow_add_le_real (le_max_right (Real.log a) 0) (le_max_right (Real.log b) 0) (n - 1))
  calc a * b * (1 + max (Real.log (a * b)) 0 ^ (n - 1))
      ≤ a * b * (2 ^ (n - 1) * (1 + max (Real.log a) 0 ^ (n - 1)) *
          (1 + max (Real.log b) 0 ^ (n - 1))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg ha hb)
    _ = 2 ^ (n - 1) * (a * (1 + max (Real.log a) 0 ^ (n - 1))) *
          (b * (1 + max (Real.log b) 0 ^ (n - 1))) := by ring

theorem phiN_three_mul_le (n : ℕ) (t : ℝ) :
    phiN n (3 * t) ≤ 3 * 2 ^ (n - 1) * (1 + (Real.log 3) ^ (n - 1)) * phiN n t := by
  rcases le_or_gt t 0 with ht | ht
  · have h3t : 3 * t ≤ 0 := by linarith
    rw [phiN_apply, max_eq_right h3t, zero_mul, phiN_apply, max_eq_right ht, zero_mul, mul_zero]
  · have h := phiN_mul_le n (by norm_num : (0 : ℝ) ≤ 3) ht.le
    have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
    have hphi3 : phiN n 3 = 3 * (1 + (Real.log 3) ^ (n - 1)) := by
      rw [phiN_apply, max_eq_left (by norm_num), max_eq_left hlog3]
    rw [hphi3] at h; linarith [h]

theorem ofReal_phiN_eq_jmzPhi (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (phiN n t) = jmzPhi (n - 1) (ENNReal.ofReal t) := by
  rw [phiN_apply, max_eq_left ht, jmzPhi_ofReal ht]

private lemma abs_le_phiN_abs (n : ℕ) (t : ℝ) : |t| ≤ phiN n |t| := by
  rw [phiN_apply, max_eq_left (abs_nonneg t)]
  exact le_mul_of_one_le_right (abs_nonneg t) (le_add_of_nonneg_right (by positivity))

end PhiN

/-! ### 2. The Orlicz Space `MemLPhi` and `lPhiNorm` -/

section LPhiSpace

/-- The $L_{\Phi_n}(\mathbb{R}^n)$ modular `∫ x, Φ_n(|f(x)|) dx`. -/
noncomputable def lPhiNorm (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, phiN n |f x|

/-- The extended-nonnegative-real $L_{\Phi_n}(\mathbb{R}^n)$ modular
`∫⁻ x, jmzPhi (n - 1) ‖f(x)‖ₑ dx`. -/
noncomputable def elPhiNorm (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, jmzPhi (n - 1) ‖f x‖ₑ ∂volume

/-- Membership in the Orlicz class $L_{\Phi_n}(\mathbb{R}^n)$: `f` is a.e. strongly measurable
and `Φ_n(|f|)` is integrable. -/
def MemLPhi (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ Integrable (fun x ↦ phiN n |f x|) volume

theorem lPhiNorm_def (n : ℕ) (f : (Fin n → ℝ) → ℝ) : lPhiNorm n f = ∫ x, phiN n |f x| := by rfl

theorem elPhiNorm_def (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    elPhiNorm n f = ∫⁻ x, jmzPhi (n - 1) ‖f x‖ₑ ∂volume := by rfl

theorem memLPhi_iff (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    MemLPhi n f ↔ AEStronglyMeasurable f volume ∧ Integrable (fun x ↦ phiN n |f x|) volume := by
  rfl

theorem MemLPhi.aestronglyMeasurable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    AEStronglyMeasurable f volume := ((memLPhi_iff n f).mp hf).1

theorem MemLPhi.integrable_phiN {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Integrable (fun x ↦ phiN n |f x|) volume := ((memLPhi_iff n f).mp hf).2

theorem lPhiNorm_nonneg (n : ℕ) (f : (Fin n → ℝ) → ℝ) : 0 ≤ lPhiNorm n f := by
  rw [lPhiNorm_def]; exact integral_nonneg fun x ↦ phiN_nonneg n |f x|

private lemma elPhiNorm_eq_lintegral_ofReal (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    elPhiNorm n f = ∫⁻ x, ENNReal.ofReal (phiN n |f x|) ∂volume := by
  rw [elPhiNorm_def]
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ofReal_phiN_eq_jmzPhi n (abs_nonneg (f x))]

private lemma aestronglyMeasurable_phiN_abs {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (fun x ↦ phiN n |f x|) volume :=
  ((phiN_mono n).measurable.comp_aemeasurable hf.norm.aemeasurable).aestronglyMeasurable

theorem memLPhi_iff_elPhiNorm_lt_top {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f volume) : MemLPhi n f ↔ elPhiNorm n f < ∞ := by
  rw [memLPhi_iff, elPhiNorm_eq_lintegral_ofReal]
  have hm := aestronglyMeasurable_phiN_abs hf
  have hnn : 0 ≤ᵐ[volume] fun x ↦ phiN n |f x| := .of_forall fun x ↦ phiN_nonneg n |f x|
  exact ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal hnn).mp h.2.hasFiniteIntegral,
    fun hlt ↦ ⟨hf, ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hlt⟩⟩⟩

theorem MemLPhi.elPhiNorm_lt_top {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    elPhiNorm n f < ∞ := (memLPhi_iff_elPhiNorm_lt_top hf.aestronglyMeasurable).mp hf

theorem elPhiNorm_eq_ofReal_lPhiNorm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    elPhiNorm n f = ENNReal.ofReal (lPhiNorm n f) := by
  rw [elPhiNorm_eq_lintegral_ofReal, lPhiNorm_def]
  exact (ofReal_integral_eq_lintegral_ofReal hf.integrable_phiN
    (.of_forall fun x ↦ phiN_nonneg n |f x|)).symm

theorem MemLPhi.integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    Integrable f volume := by
  refine hf.integrable_phiN.mono' hf.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_le_phiN_abs n (f x)

theorem l1Norm_le_lPhiNorm {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    ∫ x, |f x| ≤ lPhiNorm n f := by
  rw [lPhiNorm_def]
  exact integral_mono hf.integrable.abs hf.integrable_phiN fun x ↦ abs_le_phiN_abs n (f x)

theorem lPhiNorm_eq_l1Norm_of_ae_abs_le_one {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ᵐ x ∂volume, |f x| ≤ 1) : lPhiNorm n f = ∫ x, |f x| := by
  rw [lPhiNorm_def]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  exact phiN_eq_self_of_le_one hn (abs_nonneg (f x)) hx

theorem MemLPhi.mono_ae {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hg : MemLPhi n g)
    (hf : AEStronglyMeasurable f volume) (h : ∀ᵐ x ∂volume, |f x| ≤ |g x|) : MemLPhi n f := by
  rw [memLPhi_iff]
  refine ⟨hf, hg.integrable_phiN.mono' (aestronglyMeasurable_phiN_abs hf) (h.mono fun x hx ↦ ?_)⟩
  rw [Real.norm_of_nonneg (phiN_nonneg n |f x|)]; exact phiN_mono n hx

theorem MemLPhi.add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) (hg : MemLPhi n g) :
    MemLPhi n (f + g) := by
  rw [memLPhi_iff]
  have hmeas := hf.aestronglyMeasurable.add hg.aestronglyMeasurable
  set C : ℝ := 2 ^ (n - 1) * phiN n 2
  refine ⟨hmeas, ((hf.integrable_phiN.add hg.integrable_phiN).const_mul C).mono'
    (aestronglyMeasurable_phiN_abs hmeas) (.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (phiN_nonneg n |(f + g) x|)]
  have h1 : |(f + g) x| ≤ 2 * max |f x| |g x| := by
    have htri : |(f + g) x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
    linarith [le_max_left |f x| |g x|, le_max_right |f x| |g x|]
  have h2 : phiN n (max |f x| |g x|) ≤ phiN n |f x| + phiN n |g x| := by
    rcases le_total |f x| |g x| with hfg | hgf
    · rw [max_eq_right hfg]; exact le_add_of_nonneg_left (phiN_nonneg n |f x|)
    · rw [max_eq_left hgf]; exact le_add_of_nonneg_right (phiN_nonneg n |g x|)
  calc phiN n |(f + g) x|
      ≤ phiN n (2 * max |f x| |g x|) := phiN_mono n h1
    _ ≤ C * phiN n (max |f x| |g x|) :=
        phiN_mul_le n (by norm_num) (le_max_of_le_left (abs_nonneg (f x)))
    _ ≤ C * (phiN n |f x| + phiN n |g x|) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (phiN_nonneg n 2))

theorem MemLPhi.const_smul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    MemLPhi n (c • f) := by
  rw [memLPhi_iff]
  have hmeas := hf.aestronglyMeasurable.const_smul c
  refine ⟨hmeas, (hf.integrable_phiN.const_mul (2 ^ (n - 1) * phiN n |c|)).mono'
    (aestronglyMeasurable_phiN_abs hmeas) (.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (phiN_nonneg n |(c • f) x|), Pi.smul_apply, smul_eq_mul, abs_mul]
  exact phiN_mul_le n (abs_nonneg c) (abs_nonneg (f x))

theorem MemLPhi.neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) : MemLPhi n (-f) :=
  hf.mono_ae hf.aestronglyMeasurable.neg (.of_forall fun x ↦ by simp)

theorem MemLPhi.sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) (hg : MemLPhi n g) :
    MemLPhi n (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem MemLPhi.abs {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) :
    MemLPhi n (fun x ↦ |f x|) :=
  hf.mono_ae hf.aestronglyMeasurable.norm (.of_forall fun x ↦ by simp)

theorem memLPhi_of_bounded_finiteMeasureSupport {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : volume s < ∞) {f : (Fin n → ℝ) → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : ∀ᵐ x ∂volume, |f x| ≤ C) (hsupp : ∀ᵐ x ∂volume, x ∉ s → f x = 0) :
    MemLPhi n f := by
  rw [memLPhi_iff_elPhiNorm_lt_top hf, elPhiNorm_eq_lintegral_ofReal]
  let S : Set (Fin n → ℝ) := toMeasurable volume s
  have hle : ∀ᵐ x ∂volume,
      ENNReal.ofReal (phiN n |f x|) ≤ S.indicator (fun _ ↦ ENNReal.ofReal (phiN n C)) x := by
    filter_upwards [hC, hsupp] with x hxC hxsupp
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]; exact ENNReal.ofReal_le_ofReal (phiN_mono n hxC)
    · have hxs : x ∉ s := fun h ↦ hxS (subset_toMeasurable volume s h)
      rw [Set.indicator_of_notMem hxS, hxsupp hxs, abs_zero]; simp
  calc ∫⁻ x, ENNReal.ofReal (phiN n |f x|) ∂volume
      ≤ ∫⁻ x, S.indicator (fun _ ↦ ENNReal.ofReal (phiN n C)) x ∂volume := lintegral_mono_ae hle
    _ = ENNReal.ofReal (phiN n C) * volume S :=
        lintegral_indicator_const (measurableSet_toMeasurable volume s) _
    _ = ENNReal.ofReal (phiN n C) * volume s := by rw [measure_toMeasurable s]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs

theorem MemLPhi.indicator {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) : MemLPhi n (s.indicator f) :=
  hf.mono_ae (hf.aestronglyMeasurable.indicator hs) (.of_forall fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx])

private lemma memLPhi_indicator_const {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs_meas : MeasurableSet s) (hs_lt : volume s < ∞) (c : ℝ) :
    MemLPhi n (s.indicator fun _ ↦ c) := by
  refine memLPhi_of_bounded_finiteMeasureSupport (C := |c|) hs_lt
    (measurable_const.indicator hs_meas).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    (.of_forall fun x hx ↦ Set.indicator_of_notMem hx _)
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg c

theorem MemLPhi.indicator_box {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) :
    MemLPhi n ((Set.univ.pi fun i ↦ Icc (a i) (b i)).indicator fun _ ↦ c) := by
  refine memLPhi_indicator_const (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) ?_ c
  rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top

theorem MemLPhi.indicator_openBox {n : ℕ} (a b : Fin n → ℝ) (c : ℝ) :
    MemLPhi n ((Set.univ.pi fun i ↦ Ioo (a i) (b i)).indicator fun _ ↦ c) := by
  refine memLPhi_indicator_const (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) ?_ c
  rw [Real.volume_pi_Ioo]
  exact ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top

end LPhiSpace

/-! ### 3. Weak Orlicz Weight and Weak $L_{\Phi_n}^{1,\infty}$ Space -/

section WeakLPhi

/-- The weak $L_{\Phi_n}^{1,\infty}$ level weight `λ / (1 + (log^+(1/λ))^{n - 1})`. -/
noncomputable def weakLPhiWeight (n : ℕ) (r : ℝ) : ℝ :=
  r / (1 + (max (Real.log (1 / r)) 0) ^ (n - 1))

theorem weakLPhiWeight_def (n : ℕ) (r : ℝ) :
    weakLPhiWeight n r = r / (1 + (max (Real.log (1 / r)) 0) ^ (n - 1)) := by rfl

theorem weakLPhiWeight_pos {n : ℕ} {r : ℝ} (hr : 0 < r) : 0 < weakLPhiWeight n r := by
  rw [weakLPhiWeight_def]; exact div_pos hr (by positivity)

theorem weakLPhiWeight_dim_one (r : ℝ) : weakLPhiWeight 1 r = r / 2 := by
  rw [weakLPhiWeight_def, Nat.sub_self, pow_zero]; norm_num

theorem weakLPhiWeight_eq_of_ge_one {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 1 ≤ r) :
    weakLPhiWeight n r = r := by
  rw [weakLPhiWeight_def]
  have hlog : Real.log (1 / r) ≤ 0 := by
    rw [one_div, Real.log_inv]; exact neg_nonpos.mpr (Real.log_nonneg hr)
  rw [max_eq_right hlog, zero_pow (by omega), add_zero, div_one]

theorem weakLPhiWeight_le_self (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : weakLPhiWeight n r ≤ r := by
  rw [weakLPhiWeight_def]; exact div_le_self hr (le_add_of_nonneg_right (by positivity))

private lemma weakLPhiWeight_mul_phiN_inv {n : ℕ} {r : ℝ} (hr : 0 < r) :
    weakLPhiWeight n r * phiN n (1 / r) = 1 := by
  rw [weakLPhiWeight_def, phiN_apply, max_eq_left (one_div_nonneg.mpr hr.le)]
  have hden : 1 + (max (Real.log (1 / r)) 0) ^ (n - 1) ≠ 0 := by positivity
  field_simp [hr.ne', hden]

theorem weakLPhiWeight_tendsto_one_left {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (weakLPhiWeight n) (𝓝[<] 1) (𝓝 1) := by
  have hdiv : ContinuousAt (fun r : ℝ ↦ 1 / r) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  have hlog : ContinuousAt (fun r : ℝ ↦ Real.log (1 / r)) 1 :=
    (Real.continuousAt_log (by norm_num)).comp hdiv
  have hmax : ContinuousAt (fun r : ℝ ↦ max (Real.log (1 / r)) 0) 1 :=
    (continuous_id.max continuous_const).continuousAt.comp hlog
  have hden : ContinuousAt (fun r : ℝ ↦ 1 + (max (Real.log (1 / r)) 0) ^ (n - 1)) 1 :=
    continuousAt_const.add (hmax.pow (n - 1))
  have hden1 : 1 + (max (Real.log (1 / (1 : ℝ))) 0) ^ (n - 1) = 1 := by
    simp [Nat.sub_ne_zero_iff_lt.mpr (by omega : 1 < n)]
  have hfn : weakLPhiWeight n =
      fun r ↦ r / (1 + (max (Real.log (1 / r)) 0) ^ (n - 1)) := funext (weakLPhiWeight_def n)
  have hcont : ContinuousAt (weakLPhiWeight n) 1 := by
    rw [hfn]; exact continuousAt_id.div hden (by rw [hden1]; exact one_ne_zero)
  have htend : Tendsto (weakLPhiWeight n) (𝓝 1) (𝓝 1) := by
    simpa only [weakLPhiWeight_eq_of_ge_one hn le_rfl] using hcont.tendsto
  exact htend.mono_left nhdsWithin_le_nhds

theorem weakLPhiWeight_dim_one_tendsto_half_left :
    Tendsto (weakLPhiWeight 1) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have hfn : weakLPhiWeight 1 = fun r : ℝ ↦ r / 2 := funext weakLPhiWeight_dim_one
  rw [hfn]
  exact ((continuous_id.div_const 2).tendsto 1).mono_left nhdsWithin_le_nhds

/-- The extended-nonnegative-real weak $L_{\Phi_n}^{1,\infty}$ quasinorm of `f`. -/
noncomputable def eWeakLPhiNorm {n : ℕ} {F : Type*} [ENorm F] (f : (Fin n → ℝ) → F) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < ‖f x‖ₑ}

/-- The real-valued weak $L_{\Phi_n}^{1,\infty}$ quasinorm of `f`. -/
noncomputable def weakLPhiNorm {n : ℕ} {F : Type*} [ENorm F] (f : (Fin n → ℝ) → F) : ℝ :=
  (eWeakLPhiNorm f).toReal

/-- Membership in the weak Orlicz space $L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)$. -/
def MemWeakLPhi {n : ℕ} {F : Type*} [TopologicalSpace F] [ENorm F]
    (f : (Fin n → ℝ) → F) : Prop :=
  AEStronglyMeasurable f volume ∧ eWeakLPhiNorm f < ∞

theorem eWeakLPhiNorm_def {n : ℕ} {F : Type*} [ENorm F] (f : (Fin n → ℝ) → F) :
    eWeakLPhiNorm f = ⨆ (r : ℝ) (_ : 0 < r),
      ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < ‖f x‖ₑ} := by rfl

theorem weakLPhiNorm_def {n : ℕ} {F : Type*} [ENorm F] (f : (Fin n → ℝ) → F) :
    weakLPhiNorm f = (eWeakLPhiNorm f).toReal := by rfl

theorem memWeakLPhi_iff {n : ℕ} {F : Type*} [TopologicalSpace F] [ENorm F]
    (f : (Fin n → ℝ) → F) :
    MemWeakLPhi f ↔ AEStronglyMeasurable f volume ∧ eWeakLPhiNorm f < ∞ := by rfl

theorem MemWeakLPhi.aestronglyMeasurable {n : ℕ} {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : (Fin n → ℝ) → F} (hf : MemWeakLPhi f) : AEStronglyMeasurable f volume :=
  ((memWeakLPhi_iff f).mp hf).1

theorem MemWeakLPhi.eWeakLPhiNorm_lt_top {n : ℕ} {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : (Fin n → ℝ) → F} (hf : MemWeakLPhi f) : eWeakLPhiNorm f < ∞ :=
  ((memWeakLPhi_iff f).mp hf).2

theorem eWeakLPhiNorm_le_of_forall {n : ℕ} {F : Type*} [ENorm F] {f : (Fin n → ℝ) → F}
    {b : ℝ≥0∞}
    (h : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < ‖f x‖ₑ} ≤ b) :
    eWeakLPhiNorm f ≤ b := by
  rw [eWeakLPhiNorm_def]; exact iSup₂_le h

theorem mul_measure_le_eWeakLPhiNorm {n : ℕ} {F : Type*} [ENorm F] (f : (Fin n → ℝ) → F)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < ‖f x‖ₑ} ≤
      eWeakLPhiNorm f := by
  rw [eWeakLPhiNorm_def]; exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)

theorem weakLPhiNorm_nonneg {n : ℕ} {F : Type*} [ENorm F] (f : (Fin n → ℝ) → F) :
    0 ≤ weakLPhiNorm f := by
  rw [weakLPhiNorm_def]; exact ENNReal.toReal_nonneg

theorem mul_measure_toReal_le_weakLPhiNorm {n : ℕ} {F : Type*} [ENorm F]
    {f : (Fin n → ℝ) → F} (hf : eWeakLPhiNorm f < ∞) {r : ℝ} (hr : 0 < r) :
    weakLPhiWeight n r * (volume {x | ENNReal.ofReal r < ‖f x‖ₑ}).toReal ≤ weakLPhiNorm f := by
  rw [weakLPhiNorm_def]
  have hle := ENNReal.toReal_mono hf.ne (mul_measure_le_eWeakLPhiNorm f hr)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (weakLPhiWeight_pos hr).le] at hle

theorem weakLPhiNorm_le_of_bound {n : ℕ} {F : Type*} [ENorm F] {f : (Fin n → ℝ) → F}
    {C : ℝ} (hC : 0 ≤ C) (h : eWeakLPhiNorm f ≤ ENNReal.ofReal C) : weakLPhiNorm f ≤ C := by
  rw [weakLPhiNorm_def]; exact ENNReal.toReal_le_of_le_ofReal hC h

theorem weakLPhiNorm_le_of_forall {n : ℕ} {F : Type*} [ENorm F] {f : (Fin n → ℝ) → F}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < ‖f x‖ₑ} ≤
        ENNReal.ofReal C) :
    weakLPhiNorm f ≤ C :=
  weakLPhiNorm_le_of_bound hC (eWeakLPhiNorm_le_of_forall h)

theorem eWeakLPhiNorm_mono_ae {n : ℕ} {F F' : Type*} [ENorm F] [ENorm F']
    {f : (Fin n → ℝ) → F} {g : (Fin n → ℝ) → F'} (h : ∀ᵐ x ∂volume, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eWeakLPhiNorm f ≤ eWeakLPhiNorm g := by
  refine eWeakLPhiNorm_le_of_forall fun r hr ↦ ?_
  have hsub : ∀ᵐ x ∂volume, x ∈ {x | ENNReal.ofReal r < ‖f x‖ₑ} →
      x ∈ {x | ENNReal.ofReal r < ‖g x‖ₑ} := h.mono fun x hx hfx ↦ hfx.trans_le hx
  exact (mul_le_mul_right (measure_mono_ae hsub) _).trans (mul_measure_le_eWeakLPhiNorm g hr)

theorem eWeakLPhiNorm_congr_ae {n : ℕ} {F F' : Type*} [ENorm F] [ENorm F']
    {f : (Fin n → ℝ) → F} {g : (Fin n → ℝ) → F'}
    (h : (fun x ↦ ‖f x‖ₑ) =ᵐ[volume] fun x ↦ ‖g x‖ₑ) :
    eWeakLPhiNorm f = eWeakLPhiNorm g :=
  le_antisymm (eWeakLPhiNorm_mono_ae (h.mono fun _ hx ↦ hx.le))
    (eWeakLPhiNorm_mono_ae (h.mono fun _ hx ↦ hx.ge))

end WeakLPhi

/-! ### 4. Weak Type $(L_{\Phi_n}, L_{\Phi_n}^{1,\infty})$ Bounds for Strong Maximal Operators -/

section WeakTypeBounds

/-- The uncentered strong maximal operator maps $L_{\Phi_n}(\mathbb{R}^n)$ boundedly into
$L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)$ for every `1 ≤ n`. -/
theorem strongMaximal_weak_lPhi_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin n → ℝ) → ℝ), MemLPhi n f →
      eWeakLPhiNorm (strongMaximal f) ≤ ENNReal.ofReal C * elPhiNorm n f := by
  obtain ⟨C₀, hC₀, hweak⟩ := strongMaximal_weak_logPow hn
  refine ⟨C₀ * 2 ^ (n - 1), by positivity, fun f hf ↦ eWeakLPhiNorm_le_of_forall fun r hr ↦ ?_⟩
  have hlevel : volume {x | ENNReal.ofReal r < ‖strongMaximal f x‖ₑ} ≤
      ENNReal.ofReal C₀ * ∫⁻ x, jmzPhi (n - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume := by
    simpa only [eNorm_eq_self] using hweak f hf.aestronglyMeasurable.eNorm r hr
  have hpt : ∀ x, ENNReal.ofReal (weakLPhiWeight n r) *
        jmzPhi (n - 1) (‖f x‖ₑ / ENNReal.ofReal r) ≤
      ENNReal.ofReal (2 ^ (n - 1)) * jmzPhi (n - 1) ‖f x‖ₑ := by
    intro x
    have hw_nn : 0 ≤ weakLPhiWeight n r := (weakLPhiWeight_pos hr).le
    have hdiv_eq : ‖f x‖ₑ / ENNReal.ofReal r = ENNReal.ofReal (|f x| * (1 / r)) := by
      rw [Real.eNorm_eq_ofReal_abs, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hr,
        ← ENNReal.ofReal_mul (abs_nonneg _), one_div]
    rw [hdiv_eq, ← ofReal_phiN_eq_jmzPhi n (mul_nonneg (abs_nonneg _) (one_div_nonneg.mpr hr.le)),
      ← ENNReal.ofReal_mul hw_nn, Real.eNorm_eq_ofReal_abs,
      ← ofReal_phiN_eq_jmzPhi n (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc weakLPhiWeight n r * phiN n (|f x| * (1 / r))
        ≤ weakLPhiWeight n r * (2 ^ (n - 1) * phiN n |f x| * phiN n (1 / r)) :=
          mul_le_mul_of_nonneg_left
            (phiN_mul_le n (abs_nonneg _) (one_div_nonneg.mpr hr.le)) hw_nn
      _ = 2 ^ (n - 1) * phiN n |f x| * (weakLPhiWeight n r * phiN n (1 / r)) := by ring
      _ = 2 ^ (n - 1) * phiN n |f x| := by rw [weakLPhiWeight_mul_phiN_inv hr, mul_one]
  calc ENNReal.ofReal (weakLPhiWeight n r) * volume {x | ENNReal.ofReal r < ‖strongMaximal f x‖ₑ}
      ≤ ENNReal.ofReal (weakLPhiWeight n r) *
          (ENNReal.ofReal C₀ * ∫⁻ x, jmzPhi (n - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume) :=
        mul_le_mul_right hlevel _
    _ = ENNReal.ofReal C₀ *
          (ENNReal.ofReal (weakLPhiWeight n r) *
            ∫⁻ x, jmzPhi (n - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume) := by ring
    _ = ENNReal.ofReal C₀ *
          ∫⁻ x, ENNReal.ofReal (weakLPhiWeight n r) *
            jmzPhi (n - 1) (‖f x‖ₑ / ENNReal.ofReal r) ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal C₀ *
          ∫⁻ x, ENNReal.ofReal (2 ^ (n - 1)) * jmzPhi (n - 1) ‖f x‖ₑ ∂volume :=
        mul_le_mul_right (lintegral_mono hpt) _
    _ = ENNReal.ofReal C₀ * (ENNReal.ofReal (2 ^ (n - 1)) * elPhiNorm n f) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, elPhiNorm_def]
    _ = ENNReal.ofReal (C₀ * 2 ^ (n - 1)) * elPhiNorm n f := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀.le]

theorem strongMaximal_memWeakLPhi {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) : MemWeakLPhi (strongMaximal f) := by
  obtain ⟨C, _, hbound⟩ := strongMaximal_weak_lPhi_bound hn
  rw [memWeakLPhi_iff]
  exact ⟨(measurable_strongMaximal f).aestronglyMeasurable,
    (hbound f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.elPhiNorm_lt_top)⟩

theorem centeredStrongMaximal_weak_lPhi_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin n → ℝ) → ℝ), MemLPhi n f →
      eWeakLPhiNorm (centeredStrongMaximal f) ≤ ENNReal.ofReal C * elPhiNorm n f := by
  obtain ⟨C, hC, hbound⟩ := strongMaximal_weak_lPhi_bound hn
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hmono : eWeakLPhiNorm (centeredStrongMaximal f) ≤ eWeakLPhiNorm (strongMaximal f) :=
    eWeakLPhiNorm_mono_ae (.of_forall fun x ↦ by
      simpa only [eNorm_eq_self] using centeredStrongMaximal_le_strongMaximal f x)
  exact hmono.trans (hbound f hf)

theorem centeredStrongMaximal_memWeakLPhi {n : ℕ} (hn : 1 ≤ n) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLPhi n f) : MemWeakLPhi (centeredStrongMaximal f) := by
  obtain ⟨C, _, hbound⟩ := centeredStrongMaximal_weak_lPhi_bound hn
  rw [memWeakLPhi_iff]
  exact ⟨(measurable_centeredStrongMaximal f).aestronglyMeasurable,
    (hbound f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.elPhiNorm_lt_top)⟩

end WeakTypeBounds

/-! ### 5. Operator Best Constants -/

section OperatorNorm

/-- The best constant (operator quasinorm) of `strongMaximal` from $L_{\Phi_n}(\mathbb{R}^n)$ to
$L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)$. -/
noncomputable def operatorNormStrongMaximal (n : ℕ) : ℝ :=
  sSup {weakLPhiNorm (strongMaximal f) / lPhiNorm n f |
    (f : (Fin n → ℝ) → ℝ) (_ : MemLPhi n f) (_ : 0 < lPhiNorm n f)}

/-- The best constant (operator quasinorm) of `centeredStrongMaximal` from
$L_{\Phi_n}(\mathbb{R}^n)$ to $L_{\Phi_n}^{1,\infty}(\mathbb{R}^n)$. -/
noncomputable def operatorNormCenteredStrongMaximal (n : ℕ) : ℝ :=
  sSup {weakLPhiNorm (centeredStrongMaximal f) / lPhiNorm n f |
    (f : (Fin n → ℝ) → ℝ) (_ : MemLPhi n f) (_ : 0 < lPhiNorm n f)}

theorem operatorNormStrongMaximal_def (n : ℕ) :
    operatorNormStrongMaximal n = sSup {weakLPhiNorm (strongMaximal f) / lPhiNorm n f |
      (f : (Fin n → ℝ) → ℝ) (_ : MemLPhi n f) (_ : 0 < lPhiNorm n f)} := by rfl

theorem operatorNormCenteredStrongMaximal_def (n : ℕ) :
    operatorNormCenteredStrongMaximal n =
      sSup {weakLPhiNorm (centeredStrongMaximal f) / lPhiNorm n f |
        (f : (Fin n → ℝ) → ℝ) (_ : MemLPhi n f) (_ : 0 < lPhiNorm n f)} := by rfl

theorem bddAbove_operatorRatio_strongMaximal {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {weakLPhiNorm (strongMaximal f) / lPhiNorm n f |
      (f : (Fin n → ℝ) → ℝ) (_ : MemLPhi n f) (_ : 0 < lPhiNorm n f)} := by
  obtain ⟨C, hC, hbound⟩ := strongMaximal_weak_lPhi_bound hn
  refine ⟨C, ?_⟩
  rintro _ ⟨f, hf, hpos, rfl⟩
  rw [div_le_iff₀ hpos]
  refine weakLPhiNorm_le_of_bound (mul_nonneg hC.le hpos.le) ?_
  rw [ENNReal.ofReal_mul hC.le, ← elPhiNorm_eq_ofReal_lPhiNorm hf]
  exact hbound f hf

theorem bddAbove_operatorRatio_centeredStrongMaximal {n : ℕ} (hn : 1 ≤ n) :
    BddAbove {weakLPhiNorm (centeredStrongMaximal f) / lPhiNorm n f |
      (f : (Fin n → ℝ) → ℝ) (_ : MemLPhi n f) (_ : 0 < lPhiNorm n f)} := by
  obtain ⟨C, hC, hbound⟩ := centeredStrongMaximal_weak_lPhi_bound hn
  refine ⟨C, ?_⟩
  rintro _ ⟨f, hf, hpos, rfl⟩
  rw [div_le_iff₀ hpos]
  refine weakLPhiNorm_le_of_bound (mul_nonneg hC.le hpos.le) ?_
  rw [ENNReal.ofReal_mul hC.le, ← elPhiNorm_eq_ofReal_lPhiNorm hf]
  exact hbound f hf

theorem le_operatorNormStrongMaximal_of_witness {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) (hpos : 0 < lPhiNorm n f) :
    weakLPhiNorm (strongMaximal f) / lPhiNorm n f ≤ operatorNormStrongMaximal n := by
  rw [operatorNormStrongMaximal_def]
  exact le_csSup (bddAbove_operatorRatio_strongMaximal hn) ⟨f, hf, hpos, rfl⟩

theorem le_operatorNormCenteredStrongMaximal_of_witness {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLPhi n f) (hpos : 0 < lPhiNorm n f) :
    weakLPhiNorm (centeredStrongMaximal f) / lPhiNorm n f ≤
      operatorNormCenteredStrongMaximal n := by
  rw [operatorNormCenteredStrongMaximal_def]
  exact le_csSup (bddAbove_operatorRatio_centeredStrongMaximal hn) ⟨f, hf, hpos, rfl⟩

theorem operatorNormStrongMaximal_le_of_bound {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : (Fin n → ℝ) → ℝ, MemLPhi n f → 0 < lPhiNorm n f →
      weakLPhiNorm (strongMaximal f) ≤ C * lPhiNorm n f) :
    operatorNormStrongMaximal n ≤ C := by
  rw [operatorNormStrongMaximal_def]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨f, hf, hpos, rfl⟩
  exact (div_le_iff₀ hpos).mpr (h f hf hpos)

theorem operatorNormCenteredStrongMaximal_le_of_bound {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : (Fin n → ℝ) → ℝ, MemLPhi n f → 0 < lPhiNorm n f →
      weakLPhiNorm (centeredStrongMaximal f) ≤ C * lPhiNorm n f) :
    operatorNormCenteredStrongMaximal n ≤ C := by
  rw [operatorNormCenteredStrongMaximal_def]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨f, hf, hpos, rfl⟩
  exact (div_le_iff₀ hpos).mpr (h f hf hpos)

end OperatorNorm

end Papers.arxiv_2104_03497
