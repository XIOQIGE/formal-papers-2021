module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.DualInfimum
public import Papers.arxiv_2112_13799.DualNormEquality

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Formalization Notes Counterexamples and Repaired Identities

Documents and formalizes compiling counterexamples on genuine `AddCircle T` carriers together
with the sharp repaired identities for two statement/proof-step discrepancies in
John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"*
(`arXiv:2112.13799`, 2021-12-24):

1. **Proof of Lemma `\ref{th:norm}` (`main.tex` L1717–1755)**: the rescaling step divides `c` by
   `K_p(c)` while multiplying `h` by `K_p(c)` and asserts `K_p(c / K_p(c)) = 1`,
   `\|K_p(c) h\|_{p'} = 1`, `F = K_p(c)^{p'} J`, and `G = K_p(c)^p h`. Because
   `K_p(r \cdot c) = r^{-1} K_p(c)`, the unit-infimum rescaling is instead `c'' = K_p(c) \cdot c`
   with `h'' = K_p(c)^{-1} h`, giving `F = K_p(c)^{-p'} J` and `G = K_p(c)^{-p} h`.
2. **Section 5 converse norm display (`main.tex` L3677)**: the display writes
   `(\|f\|_{2j})^{2j} = \sum_n \hat f(n)\overline{\hat k(n)}` for $f = (\overline k)^{j-1} k^j$.
   Even for trigonometric polynomials, the left-hand side should be `(\|f\|_p)^p` ($p = 2j/(2j-1)$),
   matching `(\|k\|_{2j})^{2j}`.

## Source correspondence

* Section 2 (`main.tex` L1717–1755)
* Section 5 (`main.tex` L3673–3678)

## Formalization Notes

All results in this module formalize the counterexamples and repaired statements recorded in
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section Erratum1Rescaling

variable {T : ℝ} [Fact (0 < T)]

/-- Exact scaling law for `RSet` under positive scalar multiplication of `c`. -/
theorem mem_rset_smul_iff {r : ℝ} (hr : 0 < r) {c : ℤ → ℂ} {g : AddCircle T → ℂ} :
    g ∈ RSet T (fun n ↦ (r : ℂ) * c n) ↔
      (fun x ↦ (r : ℂ) * g x) ∈ RSet T c := by
  have hrc : ∀ n : ℤ, ((r : ℂ) * c n = 0 ↔ c n = 0) := fun n ↦ by
    simp [hr.ne']
  have hcoeff : ∀ n : ℤ, fourierCoeff (fun x ↦ (r : ℂ) * g x) n =
      (r : ℂ) * fourierCoeff g n := fun n ↦ by
    change fourierCoeff ((r : ℂ) • g) n = _
    exact fourierCoeff.const_mul g (r : ℂ) n
  have htrig_iff : IsTrigPoly g ↔ IsTrigPoly (fun x ↦ (r : ℂ) * g x) := by
    constructor
    · rintro ⟨S, d, rfl⟩
      refine ⟨S, fun n ↦ (r : ℂ) * d n, funext fun x ↦ ?_⟩
      simp only [AddCircle.trigExpSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    · rintro ⟨S, d, hd⟩
      refine ⟨S, fun n ↦ ((r⁻¹ : ℝ) : ℂ) * d n, funext fun x ↦ ?_⟩
      calc g x = ((r⁻¹ : ℝ) : ℂ) * ((r : ℂ) * g x) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
              one_mul]
        _ = ((r⁻¹ : ℝ) : ℂ) * AddCircle.trigExpSum S d x := by rw [congrFun hd x]
        _ = AddCircle.trigExpSum S (fun n ↦ ((r⁻¹ : ℝ) : ℂ) * d n) x := by
            simp only [AddCircle.trigExpSum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
  constructor
  · rintro ⟨hg_trig, hg_nn, hg_supp, hg_sum⟩
    refine ⟨htrig_iff.mp hg_trig, fun n ↦ ?_, fun n hcn ↦ ?_, ?_⟩
    · simp only [hcoeff n, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        (hg_nn n).1, mul_zero, zero_mul, add_zero, sub_zero]
      exact ⟨trivial, mul_nonneg hr.le (hg_nn n).2⟩
    · rw [hcoeff n, hg_supp n ((hrc n).mpr hcn), mul_zero]
    · have heq : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff (fun x ↦ (r : ℂ) * g x) n).re) =
          fun n : ℤ ↦ ‖(r : ℂ) * c n‖ * (fourierCoeff g n).re := by
        ext n
        rw [hcoeff n, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [heq, hg_sum]
  · rintro ⟨hrg_trig, hrg_nn, hrg_supp, hrg_sum⟩
    refine ⟨htrig_iff.mpr hrg_trig, fun n ↦ ?_, fun n hrcn ↦ ?_, ?_⟩
    · have hc := hrg_nn n
      simp only [hcoeff n, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero] at hc
      have him : (fourierCoeff g n).im = 0 := (mul_eq_zero.mp hc.1).resolve_left hr.ne'
      have hre : 0 ≤ (fourierCoeff g n).re := nonneg_of_mul_nonneg_right hc.2 hr
      exact ⟨him, hre⟩
    · have h0 := hrg_supp n ((hrc n).mp hrcn)
      rw [hcoeff n] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
    · have heq : (fun n : ℤ ↦ ‖(r : ℂ) * c n‖ * (fourierCoeff g n).re) =
          fun n : ℤ ↦ ‖c n‖ * (fourierCoeff (fun x ↦ (r : ℂ) * g x) n).re := by
        ext n
        rw [hcoeff n, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [heq, hrg_sum]

/-- Exact scaling law `Kp T p (r • c) = r⁻¹ * Kp T p c` for `0 < r`. -/
theorem Kp_smul_pos (p : ℝ) {r : ℝ} (hr : 0 < r) (c : ℤ → ℂ) :
    Kp T p (fun n ↦ (r : ℂ) * c n) = r⁻¹ * Kp T p c := by
  let q := p / (p - 1)
  let S₁ : Set ℝ := (fun g : AddCircle T → ℂ ↦
    (eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal) ''
      RSet T (fun n ↦ (r : ℂ) * c n)
  let S₀ : Set ℝ := (fun g : AddCircle T → ℂ ↦
    (eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal) '' RSet T c
  have hS_eq : S₁ = (fun y : ℝ ↦ r⁻¹ * y) '' S₀ := by
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨(eLpNorm (fun x ↦ (r : ℂ) * g x) (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal,
        ⟨fun x ↦ (r : ℂ) * g x, (mem_rset_smul_iff hr).mp hg, rfl⟩, ?_⟩
      dsimp only
      have hsm : (fun x ↦ (r : ℂ) * g x) = (r : ℂ) • g := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel_left₀ hr.ne']
    · rintro ⟨z, ⟨g', hg', rfl⟩, rfl⟩
      let g : AddCircle T → ℂ := fun x ↦ ((r⁻¹ : ℝ) : ℂ) * g' x
      have hrg : (fun x ↦ (r : ℂ) * g x) = g' := by
        ext x
        dsimp only [g]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
          one_mul]
      refine ⟨g, (mem_rset_smul_iff hr).mpr (hrg ▸ hg'), ?_⟩
      dsimp only
      have hsm : g = ((r⁻¹ : ℝ) : ℂ) • g' := rfl
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  change sInf S₁ = r⁻¹ * sInf S₀
  rw [hS_eq]
  rcases Set.eq_empty_or_nonempty S₀ with h0 | hne
  · simp [h0]
  · have hbdd0 : BddBelow S₀ := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hbdd1 : BddBelow ((fun y : ℝ ↦ r⁻¹ * y) '' S₀) :=
      ⟨0, by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩
             exact mul_nonneg (inv_nonneg.mpr hr.le) ENNReal.toReal_nonneg⟩
    refine le_antisymm ?_ ?_
    · have hle : r * sInf ((fun y : ℝ ↦ r⁻¹ * y) '' S₀) ≤ sInf S₀ := by
        refine le_csInf hne fun y hy ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left (csInf_le hbdd1 ⟨y, hy, rfl⟩) hr.le
        rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h1
      calc sInf ((fun y : ℝ ↦ r⁻¹ * y) '' S₀)
          = r⁻¹ * (r * sInf ((fun y : ℝ ↦ r⁻¹ * y) '' S₀)) := by
              rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ ≤ r⁻¹ * sInf S₀ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd0 hy) (inv_nonneg.mpr hr.le)

/-- Repaired scaling identities for positive `Kp`: setting `c'' = Kp(c) • c` yields
`Kp(c'') = 1`, whereas `c' = Kp(c)⁻¹ • c` yields `Kp(c') = Kp(c)^2`. -/
theorem norm_rescaling_repaired (p : ℝ) {c : ℤ → ℂ} (hKp : 0 < Kp T p c) :
    let r := Kp T p c
    Kp T p (fun n ↦ (r : ℂ) * c n) = 1 ∧
      Kp T p (fun n ↦ ((r⁻¹ : ℝ) : ℂ) * c n) = r ^ 2 := by
  intro r
  refine ⟨?_, ?_⟩
  · rw [Kp_smul_pos p hKp c, inv_mul_cancel₀ hKp.ne']
  · rw [Kp_smul_pos p (inv_pos.mpr hKp) c, inv_inv, sq]

private lemma eLpNorm_const_complex {a : ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ a) p AddCircle.haarAddCircle = ‖a‖ₑ := by
  rw [eLpNorm_const a hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow,
    mul_one]

private lemma norm_fourierCoeff_zero_le_eLpNorm {p : ℝ} (hp : 1 ≤ p)
    {u : AddCircle (1 : ℝ) → ℂ} (hu : MemLp u (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    ‖fourierCoeff u 0‖ ≤ (eLpNorm u (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
  have hnorm : ‖fourierCoeff u 0‖ ≤ ∫ x, ‖u x‖ ∂AddCircle.haarAddCircle := by
    rw [fourierCoeff]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1 with x
    rw [neg_zero, fourier_zero, one_smul]
  have h1 : (eLpNorm u 1 AddCircle.haarAddCircle).toReal =
      ∫ x, ‖u x‖ ∂AddCircle.haarAddCircle := by
    have hint := integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm, hint]
    exact hu.aestronglyMeasurable
  have h1_le_p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hmono := ENNReal.toReal_mono hu.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := AddCircle.haarAddCircle (T := 1)) (f := u) h1_le_p)
  exact hnorm.trans (h1.symm.le.trans hmono)

/-- Explicit constant-function counterexample to the rescaling exponent claims:
on `T = 1`, `j = 2` (`p = 4/3`, `q = 4`), `c n = if n = 0 then 2 else 0`, we have
`Kp 1 p c = 1/2 > 0`, minimal $L^p$ partial majorant `F ≡ 2`, minimizer `h ≡ 1/2` in `RSet`,
`J = LpPowDual 4 h ≡ 1/8`, and `G = LpPowDual (4/3) F ≡ 2^(1/3)`, falsifying the uninverted
`K_p(c)` scaling claims. -/
theorem erratum_rescaling_counterexample :
    let p : ℝ := specialExponent 2
    let q : ℝ := p / (p - 1)
    let c : ℤ → ℂ := fun n ↦ if n = 0 then 2 else 0
    let F : AddCircle (1 : ℝ) → ℂ := fun _ ↦ 2
    let h : AddCircle (1 : ℝ) → ℂ := fun _ ↦ (2⁻¹ : ℂ)
    let c' : ℤ → ℂ := fun n ↦ ((Kp 1 p c)⁻¹ : ℂ) * c n
    let h' : AddCircle (1 : ℝ) → ℂ := fun x ↦ (Kp 1 p c : ℂ) * h x
    let J : AddCircle (1 : ℝ) → ℂ := LpPowDual q h
    let G : AddCircle (1 : ℝ) → ℂ := LpPowDual p F
    Kp 1 p c = 1 / 2 ∧
      IsMinimalPartialMajorant p c F ∧
      h ∈ RSet 1 c ∧
      (eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal = Kp 1 p c ∧
      Kp 1 p c' ≠ 1 ∧
      (eLpNorm h' (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ≠ 1 ∧
      ¬ ((fun x ↦ ((Kp 1 p c ^ q : ℝ) : ℂ) * J x) =ᵐ[AddCircle.haarAddCircle] F) ∧
      ¬ ((fun x ↦ ((Kp 1 p c ^ p : ℝ) : ℂ) * h x) =ᵐ[AddCircle.haarAddCircle] G) := by
  intro p q c F h c' h' J G
  have hp_val : p = 4 / 3 := by
    dsimp only [p]; rw [specialExponent_def]; norm_num
  have hq_val : q = 4 := by
    dsimp only [q]; rw [hp_val]; norm_num
  have hp1 : 1 < p := by rw [hp_val]; norm_num
  have hq_pos : 0 < q := by rw [hq_val]; norm_num
  have hp_pos : 0 < p := by rw [hp_val]; norm_num
  have hc0 : c 0 = 2 := by simp [c]
  have hc_ne : ∃ n : ℤ, c n ≠ 0 := ⟨0, by simp [c]⟩
  have hF_part : IsPartialMajorant c F := by
    refine ⟨integrable_const _, fun n hn ↦ ?_⟩
    have hn0 : n = 0 := by by_contra hne; exact hn (by simp [c, hne])
    subst hn0
    have hF0 : fourierCoeff F 0 = 2 := by
      dsimp only [F]; rw [fourierCoeff_const]; simp
    rw [hF0, hc0]
    norm_num
  have hF_mem : MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle := memLp_const _
  have hF_norm : (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal = 2 := by
    dsimp only [F]
    rw [eLpNorm_const_complex (ENNReal.ofReal_pos.mpr hp_pos).ne']
    norm_num
  have hF_min : IsMinimalPartialMajorant p c F := by
    refine ⟨hF_part, hF_mem, fun E hE hmE ↦ ?_⟩
    have hE0 := (hE.2 0 (by simp [c])).2
    rw [hc0, Complex.norm_ofNat] at hE0
    have h0_le : (2 : ℝ) ≤ ‖fourierCoeff E 0‖ :=
      hE0.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have h2_le_E : (2 : ℝ) ≤ (eLpNorm E (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal :=
      h0_le.trans (norm_fourierCoeff_zero_le_eLpNorm hp1.le hmE)
    rw [← ENNReal.ofReal_toReal hF_mem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hmE.eLpNorm_ne_top,
      hF_norm]
    exact ENNReal.ofReal_le_ofReal h2_le_E
  have hKp_val : Kp 1 p c = 1 / 2 := by
    have ⟨hEx, hStr⟩ := lemma_th_norm (T := 1) hp1 hc_ne
    have hKp_pos : 0 < Kp 1 p c := hEx.mp ⟨F, hF_part, hF_mem⟩
    obtain ⟨F₀, _, hF₀_min, hF₀_norm, _, _, _, _, _, _, _, _⟩ := hStr hKp_pos
    have hae := (existsUnique_minimalPartialMajorant hp1 hF_part hF_mem).choose_spec.2 F hF_min
      |>.trans
        ((existsUnique_minimalPartialMajorant hp1 hF_part hF_mem).choose_spec.2 F₀ hF₀_min).symm
    have hnorm_eq : (eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal =
        (eLpNorm F₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
      rw [eLpNorm_congr_ae hae]
    rw [hF_norm, hF₀_norm, one_div] at hnorm_eq
    have : Kp 1 p c = (2 : ℝ)⁻¹ := inv_eq_iff_eq_inv.mp hnorm_eq.symm
    simpa [one_div] using this
  have hh_trig : IsTrigPoly h := ⟨{0}, fun _ ↦ (2⁻¹ : ℂ), funext fun x ↦ by
    simp [h, AddCircle.trigExpSum_apply]⟩
  have hh_coeff : ∀ n : ℤ, fourierCoeff h n = if n = 0 then (2⁻¹ : ℂ) else 0 := fun n ↦ by
    dsimp only [h]
    rw [fourierCoeff_const, Pi.single_apply]
  have hh_in : h ∈ RSet 1 c := by
    refine ⟨hh_trig, fun n ↦ ?_, fun n hcn ↦ ?_, ?_⟩
    · rw [hh_coeff n]; split_ifs <;> simp
    · have hn0 : n ≠ 0 := fun h0 ↦ by subst h0; simp [c] at hcn
      rw [hh_coeff n, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn0]
    · have heq : (fun n : ℤ ↦ ‖c n‖ * (fourierCoeff h n).re) =
          fun n : ℤ ↦ if n = 0 then 1 else 0 := by
        ext n
        by_cases hn0 : n = 0
        · subst hn0; simp [c, hh_coeff 0]
        · simp [c, hn0, hh_coeff n]
      rw [heq, tsum_ite_eq]
  have hh_norm : (eLpNorm h (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal = Kp 1 p c := by
    dsimp only [h]
    rw [eLpNorm_const_complex (ENNReal.ofReal_pos.mpr hq_pos).ne', hKp_val]
    norm_num
  have hc'_kp : Kp 1 p c' = 1 / 4 := by
    have heq_c' : c' = fun n ↦ (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * c n := by
      ext n; dsimp only [c']; rw [hKp_val]; simp
    rw [heq_c', Kp_smul_pos p (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)⁻¹) c, inv_inv, hKp_val]
    norm_num
  have hh'_norm : (eLpNorm h' (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal = 1 / 4 := by
    have hh'_eq : h' = fun _ ↦ ((1 / 4 : ℝ) : ℂ) := by
      ext x; dsimp only [h', h]; rw [hKp_val]; norm_num
    rw [hh'_eq, eLpNorm_const_complex (ENNReal.ofReal_pos.mpr hq_pos).ne']
    norm_num
  have hnot_F : ¬ ((fun x ↦ ((Kp 1 p c ^ q : ℝ) : ℂ) * J x) =ᵐ[AddCircle.haarAddCircle] F) := by
    intro hae
    obtain ⟨x, hx⟩ := hae.exists
    have hJ : J x = ((2⁻¹ ^ (3 : ℕ) : ℝ) : ℂ) := by
      dsimp only [J, h, LpPowDual_apply]
      rw [powSign_of_ne_zero (by norm_num), hq_val]
      norm_num
    dsimp only at hx
    rw [hJ, hKp_val, hq_val] at hx
    have hre := congrArg Complex.re hx
    dsimp only [F] at hre
    norm_num at hre
  have hnot_G : ¬ ((fun x ↦ ((Kp 1 p c ^ p : ℝ) : ℂ) * h x) =ᵐ[AddCircle.haarAddCircle] G) := by
    intro hae
    obtain ⟨x, hx⟩ := hae.exists
    have hG_re : (1 : ℝ) < (G x).re := by
      dsimp only [G, F, LpPowDual_apply]
      rw [powSign_of_ne_zero (by norm_num), hp_val, Complex.norm_ofNat, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, Complex.ofReal_re,
        (Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0) _).symm,
        show (4 : ℝ) / 3 - 1 - 1 + 1 = 1 / 3 by norm_num]
      exact Real.one_lt_rpow (by norm_num) (by norm_num)
    have hlhs_lt : (((Kp 1 p c ^ p : ℝ) : ℂ) * h x).re < 1 := by
      dsimp only [h]
      rw [hKp_val, hp_val, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hhre : ((2 : ℂ)⁻¹).re = 1 / 2 := by norm_num
      rw [hhre]
      have hpow_le : (1 / 2 : ℝ) ^ (4 / 3 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hre := congrArg Complex.re hx
    linarith
  refine ⟨hKp_val, hF_min, hh_in, hh_norm, by rw [hc'_kp]; norm_num, by rw [hh'_norm]; norm_num,
    hnot_F, hnot_G⟩

end Erratum1Rescaling

section Erratum2DualNormExponent

variable {T : ℝ} [Fact (0 < T)]

/-- Repaired dual norm identity for `conjPowFactor`: for `1 < j`, `p = specialExponent j`, and
any `k ∈ L^{2j}`, letting `f = conjPowFactor j k`, `(‖f‖_p)^p = (‖k‖_{2j})^{2j}`, and when `k`
admits a Fourier majorant `g ∈ L^{2j}` with `HasNonnegFourierCoeff g`, both equal
`(∑' n, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re`. -/
theorem eLpNorm_pow_conjPowFactor_eq {j : ℕ} (hj : 1 < j) {k : AddCircle T → ℂ}
    (hk : MemLp k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    let p := specialExponent j
    let f := conjPowFactor j k
    (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p =
        (eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) ∧
      ∀ g : AddCircle T → ℂ, MemLp g (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle →
        HasNonnegFourierCoeff g → AddCircle.IsFourierMajorant k g →
        (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)).re =
          (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p := by
  intro p f
  have hpq := holderConjugate_specialExponent hj
  have hf_mem : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle := memLp_conjPowFactor hj hk
  have hp_eq : (eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal ^ p =
      (eLpNorm k (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) := by
    rw [toReal_eLpNorm_conjPowFactor hj hk, ← Real.rpow_natCast _ (2 * j - 1),
      ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_natCast _ (2 * j)]
    congr 1
    have h2j1 : ((2 * j - 1 : ℕ) : ℝ) * p = ((2 * j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      dsimp only [p]
      rw [specialExponent_def]
      have hden : 2 * (j : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj
        linarith
      field_simp [hden]
    exact h2j1
  refine ⟨hp_eq, fun g hg hg_nn hkg ↦ ?_⟩
  have hpars := tsum_fourierCoeff_mul_conj_eq_integral hj hf_mem hk hg hg_nn
    (fun n ↦ hkg.norm_fourierCoeff_le_re n)
  rw [hpars.2, integral_conjPowFactor_mul_conj_self hj.le k, Complex.ofReal_re,
    integral_norm_rpow_two_mul_eq hj.le hk, hp_eq]

/-- Counterexample showing `(‖f‖_{2j})^{2j} ≠ ∑_n \hat f(n) \overline{\hat k(n)}`:
on `T = 1`, `j = 2`, `k x = 2 + fourier 1 x` (so `k` is a trigonometric polynomial that is its
own exact majorant), `f = conjPowFactor 2 k` satisfies
`∑' n, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n) = 33`, whereas
`(eLpNorm f (ENNReal.ofReal 4)).toReal ^ 4 ≠ 33` (in fact `≥ 12^4 = 20736`). -/
theorem erratum_dualNormExponent_counterexample :
    let k : AddCircle (1 : ℝ) → ℂ := fun x ↦ 2 + fourier 1 x
    let f : AddCircle (1 : ℝ) → ℂ := conjPowFactor 2 k
    IsTrigPoly k ∧
      IsExactMajorant k k ∧
      IsTrigPoly f ∧
      (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) = 33 ∧
      ((eLpNorm f (ENNReal.ofReal (2 * (2 : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * 2) : ℂ) ≠
        ∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n) := by
  intro k f
  have hk_trig : IsTrigPoly k := by
    refine ⟨{0, 1}, fun n ↦ if n = 0 then 2 else 1, funext fun x ↦ ?_⟩
    simp [k, AddCircle.trigExpSum_apply]
  have hk_coeff : ∀ n : ℤ, fourierCoeff k n = if n = 0 then 2 else if n = 1 then 1 else 0 := by
    intro n
    have hk_eq : k = AddCircle.trigExpSum {0, 1} (fun m ↦ if m = 0 then 2 else 1) := by
      ext x; simp [k, AddCircle.trigExpSum_apply]
    rw [hk_eq, AddCircle.fourierCoeff_trigExpSum]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hn1 : n = 1
      · subst hn1; simp
      · simp [hn0, hn1]
  have hk_ex : IsExactMajorant k k := by
    refine ⟨hk_trig.integrable, hk_trig.integrable, fun n ↦ ?_⟩
    rw [hk_coeff n]
    split_ifs <;> norm_num
  have hf_trig : IsTrigPoly f := isTrigPoly_conjPowFactor 2 hk_trig
  have hf_eq : f = AddCircle.trigExpSum {-1, 0, 1, 2}
      (fun n ↦ if n = -1 then 4 else if n = 0 then 12 else if n = 1 then 9 else 2) := by
    ext x
    dsimp only [f, k, conjPowFactor_apply]
    simp only [Nat.reduceSub, pow_one, map_add, map_ofNat, ← fourier_neg,
      AddCircle.trigExpSum_apply]
    have h0 : (Finset.sum {-1, 0, 1, 2} fun m : ℤ ↦
        (if m = -1 then (4 : ℂ) else if m = 0 then 12 else if m = 1 then 9 else 2) *
          fourier (T := 1) m x) =
        4 * fourier (-1) x + 12 * fourier 0 x + 9 * fourier 1 x + 2 * fourier 2 x := by
      norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]
      ring
    rw [h0, fourier_zero]
    have hmul : (fourier (-1 : ℤ) x : ℂ) * (fourier (1 : ℤ) x : ℂ) = 1 := by
      rw [← fourier_add, neg_add_cancel, fourier_zero]
    have hm2 : (fourier (-1 : ℤ) x : ℂ) * (fourier (2 : ℤ) x : ℂ) = fourier (1 : ℤ) x := by
      rw [← fourier_add]; norm_num
    have h2 : (fourier (1 : ℤ) x : ℂ) * (fourier (1 : ℤ) x : ℂ) = fourier (2 : ℤ) x := by
      rw [← fourier_add]; norm_num
    calc (2 + (fourier (-1 : ℤ) x : ℂ)) * (2 + fourier 1 x) ^ 2
        = 4 * fourier (-1) x + 8 + 2 * (fourier 1 x * fourier 1 x) + 8 * fourier 1 x +
            4 * (fourier (-1) x * fourier 1 x) +
            fourier (-1) x * (fourier 1 x * fourier 1 x) := by ring
      _ = 4 * fourier (-1) x + 8 + 2 * fourier 2 x + 8 * fourier 1 x + 4 * 1 +
            fourier (-1) x * fourier 2 x := by rw [h2, hmul]
      _ = 4 * fourier (-1) x + 12 * 1 + 9 * fourier 1 x + 2 * fourier 2 x := by rw [hm2]; ring
  have hf_coeff : ∀ n : ℤ, fourierCoeff f n =
      if n = -1 then 4 else if n = 0 then 12 else if n = 1 then 9 else if n = 2 then 2 else 0 := by
    intro n
    rw [hf_eq, AddCircle.fourierCoeff_trigExpSum]
    by_cases h1 : n = -1
    · subst h1; simp
    · by_cases h0 : n = 0
      · subst h0; simp
      · by_cases hp1 : n = 1
        · subst hp1; simp
        · by_cases h2 : n = 2
          · subst h2; simp
          · simp [h1, h0, hp1, h2]
  have hsum_33 : (∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) = 33 := by
    have heq : (fun n : ℤ ↦ fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n)) =
        fun n ↦ (if n = 0 then (24 : ℂ) else 0) + (if n = 1 then (9 : ℂ) else 0) := by
      ext n
      rw [hf_coeff n, hk_coeff n]
      by_cases hn0 : n = 0
      · subst hn0; simp only [↓reduceIte, map_ofNat]; norm_num
      · by_cases hn1 : n = 1
        · subst hn1; simp
        · by_cases hnm1 : n = -1
          · subst hnm1; norm_num
          · by_cases hn2 : n = 2
            · subst hn2; norm_num
            · simp [hn0, hn1, hnm1, hn2]
    have hs0 : Summable fun n : ℤ ↦ if n = 0 then (24 : ℂ) else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ by simp [h] at hn
    have hs1 : Summable fun n : ℤ ↦ if n = 1 then (9 : ℂ) else 0 :=
      summable_of_ne_finset_zero (s := {1}) fun n hn ↦
        ite_eq_right_iff.mpr fun h ↦ by simp [h] at hn
    rw [heq, hs0.tsum_add hs1, tsum_ite_eq, tsum_ite_eq]
    norm_num
  have hf_norm_ge : (12 : ℝ) ≤ (eLpNorm f (ENNReal.ofReal 4) AddCircle.haarAddCircle).toReal := by
    have hf0 : ‖fourierCoeff f 0‖ = 12 := by rw [hf_coeff 0]; norm_num
    have hf_mem4 : MemLp f (ENNReal.ofReal 4) AddCircle.haarAddCircle := hf_trig.memLp _
    exact hf0.symm.le.trans (norm_fourierCoeff_zero_le_eLpNorm (by norm_num) hf_mem4)
  have hne : ((eLpNorm f (ENNReal.ofReal (2 * (2 : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * 2) :
        ℂ) ≠
      ∑' n : ℤ, fourierCoeff f n * starRingEnd ℂ (fourierCoeff k n) := by
    rw [hsum_33]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    have h4 : (ENNReal.ofReal 4) = 4 := by norm_num
    have hpow : (12 : ℝ) ^ 4 ≤
        (eLpNorm f 4 AddCircle.haarAddCircle).toReal ^ 4 := by
      rw [← h4]
      exact pow_le_pow_left₀ (by norm_num) hf_norm_ge 4
    rw [hre] at hpow
    norm_num at hpow
  exact ⟨hk_trig, hk_ex, hf_trig, hsum_33, hne⟩

end Erratum2DualNormExponent

end Papers.arxiv_2112_13799
