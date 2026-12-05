module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06112.BenchmarkGenerators
public import Papers.arxiv_2104_06112.CauchyKL
public import Papers.arxiv_2104_06112.Defs
public import Papers.arxiv_2104_06112.ShiftedLogVariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Asymptotic Variance of Benchmark Quasi-Arithmetic Estimators for the Cauchy Distribution

This module completes the unconditional verification of Eq. (4.5) (`\label{main-var-ass}`) and
eventual `L²` integrability of `quasiArithEstimator` (`Y_n`) across all benchmark generator
families of Section 1.1 and Section 4 of `arXiv:2104.06112v2` under standard Lean axioms,
re-exporting `ShiftedLogVariance` and proving the Cayley and shifted-reciprocal cases:

* Establishes a uniform fourth-moment bound for the Cayley family `cayleyGen β` (`β : ℍ`) via
  the Möbius defect inequality `‖Y_n - β‖ ≤ 2 Im(β) / (1 - Re w̄_n)`, cubic Laplace inversion,
  and Poisson/Cauchy density comparison `φ(s)² (1 + κ s) ≤ 1` for `s ≥ 0`.
* Deduces `integrable_norm_sq_cayleyGen`, `eventually_memLp_quasiArithEstimator_cayleyGen`,
  `tendsto_mul_complexVariance_cayleyGen`, and transfers them via
  `quasiArithTuple_shiftedInvGen_eq_cayleyGen` to `shiftedInvGen γ` (`γ : ℍ`).

## Main declarations

* `Papers.«arxiv-2104.06112».integrable_norm_sq_cayleyGen`
* `Papers.«arxiv-2104.06112».eventually_memLp_quasiArithEstimator_cayleyGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_cayleyGen`
* `Papers.«arxiv-2104.06112».integrable_norm_sq_shiftedInvGen`
* `Papers.«arxiv-2104.06112».eventually_memLp_quasiArithEstimator_shiftedInvGen`
* `Papers.«arxiv-2104.06112».tendsto_mul_complexVariance_shiftedInvGen`

## Source correspondence

* Section 4 (`2-LDP-GM-revision.tex`, lines 386–395, Eq. (4.5) `\label{main-var-ass}`):
  unconditional verification of the asymptotic variance assumption of Theorem 4.2 for the
  Cayley and shifted-reciprocal benchmark generator families (`cayleyGen`, `shiftedInvGen`),
  together with re-export of the shifted-logarithm family (`shiftedLogGen`).
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### Cayley family `cayleyGen β` and shifted reciprocal `shiftedInvGen γ` -/

private noncomputable def uCayley (β : ℍ) (x : ℝ) : ℝ := 1 - (cayleyGen β (x : ℂ)).re

private theorem uCayley_eq (β : ℍ) (x : ℝ) :
    uCayley β x = 2 * β.im ^ 2 / ((x - β.re) ^ 2 + β.im ^ 2) := by
  dsimp [uCayley]
  rw [cayleyGen_apply, cayleyKernel_apply, Complex.div_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    sub_neg_eq_add, zero_sub]
  have hpos : 0 < (x - β.re) * (x - β.re) + β.im * β.im := by
    nlinarith [β.im_pos, sq_nonneg (x - β.re)]
  field_simp [hpos.ne']; ring

private theorem uCayley_pos (β : ℍ) (x : ℝ) : 0 < uCayley β x := by
  rw [uCayley_eq]; have := β.im_pos; positivity

private theorem uCayley_le_two (β : ℍ) (x : ℝ) : uCayley β x ≤ 2 := by
  rw [uCayley_eq]; have hb := β.im_pos; rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x - β.re)]

private theorem continuous_uCayley (β : ℍ) : Continuous (uCayley β) := by
  rw [funext (uCayley_eq β)]
  exact continuous_const.div (by fun_prop) fun _ ↦ by have := β.im_pos; positivity

private theorem ae_ne_first_two_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᵐ ω ∂P, X 0 ω ≠ X 1 ω := by
  have htuple : HasLaw (fun ω (j : Fin 2) ↦ X j.1 ω)
      (Measure.pi fun _ : Fin 2 ↦ cauchyUHP θ) P :=
    (hIndep.precomp Fin.val_injective).hasLaw_pi fun j ↦ hLaw j.1
  have hpair : HasLaw (fun ω ↦ (X 0 ω, X 1 ω)) ((cauchyUHP θ).prod (cauchyUHP θ)) P := by
    simpa [Function.comp_def] using
      (MeasureTheory.measurePreserving_finTwoArrow (cauchyUHP θ)).fun_comp_hasLaw htuple
  have hdiag_meas : MeasurableSet {u : ℝ × ℝ | u.1 = u.2} := isClosed_diagonal.measurableSet
  have hmeq := hpair.measure_eq (p := fun u : ℝ × ℝ ↦ u.1 = u.2) hdiag_meas
  rw [ae_iff, show {ω : Ω | ¬ X 0 ω ≠ X 1 ω} = {ω : Ω | (X 0 ω, X 1 ω).1 = (X 0 ω, X 1 ω).2} by
    ext ω; simp, hmeq, Measure.prod_apply hdiag_meas]
  have hsec : ∀ x : ℝ, cauchyUHP θ (Prod.mk x ⁻¹' {u : ℝ × ℝ | u.1 = u.2}) = 0 := fun x ↦ by
    rw [show Prod.mk x ⁻¹' {u : ℝ × ℝ | u.1 = u.2} = {x} by ext y; simp [eq_comm]]
    exact cauchyUHP_singleton θ x
  simp_rw [hsec]; simp

private theorem norm_quasiArithEstimator_cayleyGen_sub_le {Ω : Type*}
    (β : ℍ) (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n) {ω : Ω} (hne : X 0 ω ≠ X 1 ω) :
    ‖quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n ω - (β : ℂ)‖ ≤
      2 * β.im / ((n : ℝ)⁻¹ * ∑ j : Fin n, uCayley β (X j.1 ω)) := by
  let U_dom : Set ℂ := {z : ℂ | -(3 * β.im / 4) < z.im}
  have hf := isQuasiArithmeticGenerator_cayleyGen β
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  let w : Fin n → ℂ := fun j ↦ cayleyGen β (X j.1 ω : ℂ)
  have hw_norm : ∀ j : Fin n, ‖w j‖ = 1 := fun j ↦ by
    dsimp [w]; rw [cayleyGen_apply]; exact norm_cayleyKernel_ofReal _ β
  have hw01_ne : w j₀ ≠ w j₁ := fun hEq ↦
    hne (Complex.ofReal_injective (hf.injOn (by dsimp [U_dom]; simp [β.im_pos])
      (by dsimp [U_dom]; simp [β.im_pos]) hEq))
  have hw01_lt : ‖w j₀ + w j₁‖ < 2 := by
    have hpar : ‖w j₀ + w j₁‖ ^ 2 + ‖w j₀ - w j₁‖ ^ 2 = 2 * (‖w j₀‖ ^ 2 + ‖w j₁‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]; ring
    rw [hw_norm j₀, hw_norm j₁] at hpar
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw01_ne)),
      norm_nonneg (w j₀ + w j₁)]
  let wbar : ℂ := sampleGenMean (cayleyGen β) (fun j : Fin n ↦ X j ω)
  have hwbar_lt : ‖wbar‖ < 1 := by
    let rest : Finset (Fin n) := (Finset.univ.erase j₀).erase j₁
    have hj1_mem : j₁ ∈ Finset.univ.erase j₀ :=
      Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ _⟩
    have hsplit : ∑ j : Fin n, w j = (w j₀ + w j₁) + ∑ j ∈ rest, w j := by
      rw [(Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)).symm,
        (Finset.add_sum_erase (Finset.univ.erase j₀) w hj1_mem).symm, add_assoc]
    have hcard_rest : rest.card = n - 2 := by
      rw [Finset.card_erase_of_mem hj1_mem, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin]; omega
    have hrest_norm : ‖∑ j ∈ rest, w j‖ ≤ ((n - 2 : ℕ) : ℝ) :=
      (norm_sum_le rest w).trans_eq
        ((Finset.sum_congr rfl fun j _ ↦ hw_norm j).trans (by simp [hcard_rest]))
    have hsum_lt : ‖∑ j : Fin n, w j‖ < (n : ℝ) := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub hn, Nat.cast_ofNat]
      rw [hsplit]
      linarith [hcast, norm_add_le (w j₀ + w j₁) (∑ j ∈ rest, w j)]
    dsimp [wbar]; rw [sampleGenMean_apply, norm_mul, norm_inv, Complex.norm_natCast]
    exact (inv_mul_lt_iff₀ hn_pos).mpr (by simpa [w] using hsum_lt)
  have hwbar_ne1 : wbar ≠ 1 := fun h1 ↦ by
    rw [h1, norm_one] at hwbar_lt; exact lt_irrefl _ hwbar_lt
  have hY_eq : quasiArithEstimator U_dom (cayleyGen β) X n ω = mobiusFromDisc β wbar := by
    have him_pos : 0 < (mobiusFromDisc β wbar).im := by
      rw [im_mobiusFromDisc β hwbar_ne1]
      exact div_pos (mul_pos β.im_pos (by nlinarith [norm_nonneg wbar]))
        (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwbar_ne1.symm)))
    have hz_dom : mobiusFromDisc β wbar ∈ U_dom := by
      simp only [U_dom, mem_ofPred_eq]; linarith [β.im_pos]
    rw [quasiArithEstimator_apply, ← sampleGenMean_apply]
    change genInv U_dom (cayleyGen β) wbar = _
    conv_lhs => rw [← cayleyGen_mobiusFromDisc (β := β) hwbar_ne1]
    exact genInv_apply_image hf.injOn hz_dom
  rw [hY_eq]
  have hmob_sub : mobiusFromDisc β wbar - (β : ℂ) =
      wbar * (2 * (β.im : ℂ) * Complex.I) / (1 - wbar) := by
    have h1 : 1 - wbar ≠ 0 := sub_ne_zero.mpr hwbar_ne1.symm
    rw [mobiusFromDisc_apply,
      show ((β : ℂ) - starRingEnd ℂ (β : ℂ) * wbar) / (1 - wbar) - (β : ℂ) =
        wbar * ((β : ℂ) - starRingEnd ℂ (β : ℂ)) / (1 - wbar) by field_simp [h1]; ring,
      show (β : ℂ) - starRingEnd ℂ (β : ℂ) = 2 * (β.im : ℂ) * Complex.I by
        apply Complex.ext <;> simp; ring]
  have hre_mean : 1 - wbar.re = (n : ℝ)⁻¹ * ∑ j : Fin n, uCayley β (X j.1 ω) := by
    dsimp [wbar, uCayley]
    rw [sampleGenMean_apply, show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; field_simp [hn_pos.ne']
  have h1_sub_pos : 0 < 1 - wbar.re := by linarith [Complex.re_le_norm wbar]
  have h1_sub_le : 1 - wbar.re ≤ ‖1 - wbar‖ :=
    (by simp [le_abs_self] : 1 - wbar.re ≤ |(1 - wbar).re|).trans (Complex.abs_re_le_norm _)
  rw [hmob_sub, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg β.im_pos.le, Complex.norm_I, mul_one, ← hre_mean]
  calc
    ‖wbar‖ * (2 * β.im) / ‖1 - wbar‖
      ≤ 1 * (2 * β.im) / ‖1 - wbar‖ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hwbar_lt.le (by linarith [β.im_pos])) (norm_nonneg _)
    _ = (2 * β.im) / ‖1 - wbar‖ := by rw [one_mul]
    _ ≤ (2 * β.im) / (1 - wbar.re) :=
        div_le_div_of_nonneg_left (by linarith [β.im_pos]) h1_sub_pos h1_sub_le

private theorem integral_Ioi_cube_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-a * s) = 6 / a ^ 4 := by
  let F : ℝ → ℝ := fun s ↦
    -((a ^ 3 * s ^ 3 + 3 * a ^ 2 * s ^ 2 + 6 * a * s + 6) / a ^ 4) * Real.exp (-a * s)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt F (s ^ 3 * Real.exp (-a * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_pow 3 s).const_mul (a ^ 3)).congr_deriv
      (by ring : a ^ 3 * (3 * s ^ 2) = 3 * a ^ 3 * s ^ 2)
    have h2 := ((hasDerivAt_pow 2 s).const_mul (3 * a ^ 2)).congr_deriv
      (by ring : 3 * a ^ 2 * (2 * s ^ 1) = 6 * a ^ 2 * s)
    have h3 : HasDerivAt (fun t : ℝ ↦ 6 * a * t) (6 * a) s := by
      simpa using (hasDerivAt_id s).const_mul (6 * a)
    have hp : HasDerivAt
        (fun t : ℝ ↦ -((a ^ 3 * t ^ 3 + 3 * a ^ 2 * t ^ 2 + 6 * a * t + 6) / a ^ 4))
        (-((3 * a ^ 3 * s ^ 2 + 6 * a ^ 2 * s + 6 * a) / a ^ 4)) s := by
      simpa [Pi.add_def, Pi.neg_def] using
        ((((h1.add h2).add h3).add_const 6).div_const (a ^ 4)).neg
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * s)) s :=
      (((hasDerivAt_id s).const_mul (-a)).exp).congr_deriv (by dsimp; ring)
    exact (hp.mul he).congr_deriv (by field_simp [ha.ne']; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hmul_top := Filter.Tendsto.const_mul_atTop ha tendsto_id
    have hk : ∀ k : ℕ, Tendsto (fun s : ℝ ↦ (a * s) ^ k * Real.exp (-a * s)) atTop (𝓝 0) :=
      fun k ↦ by
        simpa [Function.comp_def, neg_mul] using
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hmul_top
    rw [show F = fun s : ℝ ↦ -(a ^ 4)⁻¹ *
        (((a * s) ^ 3 * Real.exp (-a * s) + 3 * ((a * s) ^ 2 * Real.exp (-a * s))) +
          6 * ((a * s) ^ 1 * Real.exp (-a * s)) + 6 * ((a * s) ^ 0 * Real.exp (-a * s))) by
      ext s; dsimp [F]; field_simp [ha.ne']]
    simpa using ((((hk 3).add ((hk 2).const_mul 3)).add ((hk 1).const_mul 6)).add
      ((hk 0).const_mul 6)).const_mul (-(a ^ 4)⁻¹)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun s hs ↦ mul_nonneg (pow_nonneg hs.le 3) (Real.exp_pos _).le) htend]
  dsimp [F]; simp

private theorem integral_Ioi_cube_mul_one_add_rpow_neg {κ a : ℝ} (hκ : 0 < κ) (ha : 5 ≤ a) :
    ∫ s in Ioi (0 : ℝ), s ^ 3 * (1 + κ * s) ^ (-a) =
      6 / (κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4)) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have ha2 : a - 2 ≠ 0 := by linarith
  have ha3 : a - 3 ≠ 0 := by linarith
  have ha4 : a - 4 ≠ 0 := by linarith
  let G : ℝ → ℝ := fun s ↦ (κ ^ 4)⁻¹ *
    ((1 + κ * s) ^ (4 - a) / (4 - a) - 3 * (1 + κ * s) ^ (3 - a) / (3 - a) +
      3 * (1 + κ * s) ^ (2 - a) / (2 - a) - (1 + κ * s) ^ (1 - a) / (1 - a))
  have hterm_deriv : ∀ (q : ℝ), q ≠ 0 → ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 + κ * t) ^ q / q) (κ * (1 + κ * s) ^ (q - 1)) s :=
    fun q hq s hs ↦ by
      have hpos : 0 < 1 + κ * s := by nlinarith [mem_Ici.mp hs]
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + κ * t) κ s := by
        simpa using ((hasDerivAt_id s).const_mul κ).const_add 1
      refine ((hlin.rpow_const (Or.inl hpos.ne')).div_const q).congr_deriv ?_
      rw [div_eq_iff hq]; ring
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt G (s ^ 3 * (1 + κ * s) ^ (-a)) s := fun s hs ↦ by
    have hpos : 0 < 1 + κ * s := by nlinarith [mem_Ici.mp hs]
    have hd4 := hterm_deriv (4 - a) (by linarith) s hs
    have hd3 : HasDerivAt (fun t : ℝ ↦ 3 * (1 + κ * t) ^ (3 - a) / (3 - a))
        (3 * (κ * (1 + κ * s) ^ (3 - a - 1))) s := by
      simpa [mul_div_assoc] using (hterm_deriv (3 - a) (by linarith) s hs).const_mul 3
    have hd2 : HasDerivAt (fun t : ℝ ↦ 3 * (1 + κ * t) ^ (2 - a) / (2 - a))
        (3 * (κ * (1 + κ * s) ^ (2 - a - 1))) s := by
      simpa [mul_div_assoc] using (hterm_deriv (2 - a) (by linarith) s hs).const_mul 3
    have hd1 := hterm_deriv (1 - a) (by linarith) s hs
    have hcomb : HasDerivAt G
        ((κ ^ 4)⁻¹ * (κ * (1 + κ * s) ^ (4 - a - 1) - 3 * (κ * (1 + κ * s) ^ (3 - a - 1)) +
          3 * (κ * (1 + κ * s) ^ (2 - a - 1)) - κ * (1 + κ * s) ^ (1 - a - 1))) s := by
      simpa [G, Pi.add_def, Pi.sub_def] using
        ((((hd4.sub hd3).add hd2).sub hd1).const_mul (κ ^ 4)⁻¹)
    refine hcomb.congr_deriv ?_
    have hrp_split : ∀ k : ℕ, (1 + κ * s) ^ ((k : ℝ) - a) =
        (1 + κ * s) ^ k * (1 + κ * s) ^ (-a) := fun k ↦ by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_natCast]
    rw [show 4 - a - 1 = (3 : ℕ) - a by norm_num; ring,
      show 3 - a - 1 = (2 : ℕ) - a by norm_num; ring,
      show 2 - a - 1 = (1 : ℕ) - a by norm_num; ring,
      show 1 - a - 1 = -a by ring, hrp_split 3, hrp_split 2, hrp_split 1]
    field_simp [hκ.ne']; ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have haff_top : Tendsto (fun s : ℝ ↦ 1 + κ * s) atTop atTop :=
      tendsto_atTop_mono (fun s ↦ by dsimp; linarith)
        (Filter.Tendsto.const_mul_atTop hκ tendsto_id)
    have hrp0 : ∀ y : ℝ, 0 < y → Tendsto (fun s : ℝ ↦ (1 + κ * s) ^ (-y)) atTop (𝓝 0) :=
      fun y hy ↦ (tendsto_rpow_neg_atTop hy).comp haff_top
    have ht4 : Tendsto (fun s : ℝ ↦ (1 + κ * s) ^ (4 - a) / (4 - a)) atTop (𝓝 0) := by
      rw [show (4 - a : ℝ) = -(a - 4) by ring]
      simpa using (hrp0 (a - 4) (by linarith)).div_const (-(a - 4))
    have ht3 : Tendsto (fun s : ℝ ↦ 3 * (1 + κ * s) ^ (3 - a) / (3 - a)) atTop (𝓝 0) := by
      rw [show (3 - a : ℝ) = -(a - 3) by ring]
      simpa [mul_div_assoc] using ((hrp0 (a - 3) (by linarith)).div_const (-(a - 3))).const_mul 3
    have ht2 : Tendsto (fun s : ℝ ↦ 3 * (1 + κ * s) ^ (2 - a) / (2 - a)) atTop (𝓝 0) := by
      rw [show (2 - a : ℝ) = -(a - 2) by ring]
      simpa [mul_div_assoc] using ((hrp0 (a - 2) (by linarith)).div_const (-(a - 2))).const_mul 3
    have ht1 : Tendsto (fun s : ℝ ↦ (1 + κ * s) ^ (1 - a) / (1 - a)) atTop (𝓝 0) := by
      rw [show (1 - a : ℝ) = -(a - 1) by ring]
      simpa using (hrp0 (a - 1) (by linarith)).div_const (-(a - 1))
    simpa [G] using (((ht4.sub ht3).add ht2).sub ht1).const_mul (κ ^ 4)⁻¹
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s ^ 3 * (1 + κ * s) ^ (-a) :=
    fun s hs ↦ mul_nonneg (pow_nonneg hs.le 3) (Real.rpow_nonneg (by nlinarith [hs.le]) _)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend]
  dsimp [G]; simp only [mul_zero, add_zero, Real.one_rpow]
  have h4' : 4 - a ≠ 0 := by linarith
  have h3' : 3 - a ≠ 0 := by linarith
  have h2' : 2 - a ≠ 0 := by linarith
  have h1' : 1 - a ≠ 0 := by linarith
  field_simp [hκ.ne', ha1, ha2, ha3, ha4, h4', h3', h2', h1']; ring

private theorem exists_mgf_uCayley_sq_bound (β θ : ℍ) :
    ∃ κ > 0, ∀ s : ℝ, 0 ≤ s →
      (∫ x : ℝ, Real.exp (-s * uCayley β x) ∂cauchyUHP θ) ^ 2 * (1 + κ * s) ≤ 1 := by
  let b : ℝ := β.im
  have hb : 0 < b := β.im_pos
  let M₀ : ℝ := max 2 ((2 * (θ.re - β.re) ^ 2 + b ^ 2) / θ.im ^ 2)
  let K_θ : ℝ := max 1 (M₀ * θ.im / b)
  have hK1 : 1 ≤ K_θ := le_max_left _ _
  have hK_pos : 0 < K_θ := lt_of_lt_of_le zero_lt_one hK1
  have hpdf_dom : ∀ x : ℝ, cauchyUHPPDFReal θ x ≤
      K_θ * (b / (Real.pi * ((x - β.re) ^ 2 + b ^ 2))) := fun x ↦ by
    rw [cauchyUHPPDFReal_apply]
    have hM2 : 2 ≤ M₀ := le_max_left _ _
    have hM_const : 2 * (θ.re - β.re) ^ 2 + b ^ 2 ≤ M₀ * θ.im ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos θ.im_pos)).mp (le_max_right _ _)
    have hsq_split : (x - β.re) ^ 2 ≤ 2 * (x - θ.re) ^ 2 + 2 * (θ.re - β.re) ^ 2 := by
      rw [show x - β.re = (x - θ.re) + (θ.re - β.re) by ring]
      nlinarith [sq_nonneg ((x - θ.re) - (θ.re - β.re))]
    have hden_le : (x - β.re) ^ 2 + b ^ 2 ≤ M₀ * ((x - θ.re) ^ 2 + θ.im ^ 2) := by
      nlinarith [sq_nonneg (x - θ.re)]
    have hMK : M₀ * θ.im ≤ K_θ * b := (div_le_iff₀ hb).mp (le_max_right _ _)
    have hden1_pos : 0 < (x - θ.re) ^ 2 + θ.im ^ 2 := by have := θ.im_pos; positivity
    have hden2_pos : 0 < (x - β.re) ^ 2 + b ^ 2 := by positivity
    have hrew1 : Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ =
        θ.im / (Real.pi * ((x - θ.re) ^ 2 + θ.im ^ 2)) := by
      field_simp [Real.pi_pos.ne', hden1_pos.ne']
    rw [hrew1, show K_θ * (b / (Real.pi * ((x - β.re) ^ 2 + b ^ 2))) =
        (K_θ * b) / (Real.pi * ((x - β.re) ^ 2 + b ^ 2)) by ring,
      div_le_div_iff₀ (mul_pos Real.pi_pos hden1_pos) (mul_pos Real.pi_pos hden2_pos)]
    have hstep1 := mul_le_mul_of_nonneg_left hden_le θ.im_pos.le
    have hstep2 := mul_le_mul_of_nonneg_right hMK hden1_pos.le
    have hcomb : θ.im * ((x - β.re) ^ 2 + b ^ 2) ≤ (K_θ * b) * ((x - θ.re) ^ 2 + θ.im ^ 2) := by
      linarith
    have hpi := mul_le_mul_of_nonneg_left hcomb Real.pi_pos.le
    linarith
  let φ : ℝ → ℝ := fun s ↦ ∫ x : ℝ, Real.exp (-s * uCayley β x) ∂cauchyUHP θ
  have hφ_int : ∀ s : ℝ, 0 ≤ s →
      Integrable (fun x : ℝ ↦ Real.exp (-s * uCayley β x)) (cauchyUHP θ) := fun s hs ↦ by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-s * uCayley β x)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_uCayley β))
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [uCayley_pos β x])
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ φ s := fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hφ_large : ∀ s : ℝ, 0 ≤ s → φ s ≤ K_θ / Real.sqrt (1 + 2 * s) := fun s hs ↦ by
    have h12_pos : 0 < 1 + 2 * s := by linarith
    have hsq_pos : 0 < Real.sqrt (1 + 2 * s) := Real.sqrt_pos.mpr h12_pos
    let σ_s : ℝ := b * Real.sqrt (1 + 2 * s)
    let θ_s : ℍ := ⟨(β.re : ℂ) + (σ_s : ℂ) * Complex.I, by simp [σ_s, mul_pos hb hsq_pos]⟩
    have hθs_re : θ_s.re = β.re := by rw [← UpperHalfPlane.coe_re]; simp [θ_s]
    have hθs_im : θ_s.im = σ_s := by rw [← UpperHalfPlane.coe_im]; simp [θ_s]
    have hvol_eq : φ s = ∫ x : ℝ, cauchyUHPPDFReal θ x * Real.exp (-s * uCayley β x) ∂volume := by
      dsimp [φ]; rw [cauchyUHP_def, TauCeti.Probability.integral_cauchyMeasure_eq θ.re
        (cauchyScale_ne_zero θ)]; simp_rw [← cauchyUHPPDFReal_def, smul_eq_mul]
    have hθs_int_one : ∫ x : ℝ, cauchyUHPPDFReal θ_s x ∂volume = 1 := by
      have h1 : ∫ _x : ℝ, (1 : ℝ) ∂cauchyUHP θ_s = 1 := by simp
      rw [cauchyUHP_def, TauCeti.Probability.integral_cauchyMeasure_eq θ_s.re
        (cauchyScale_ne_zero θ_s)] at h1; simpa [← cauchyUHPPDFReal_def] using h1
    have hθs_int : Integrable (cauchyUHPPDFReal θ_s) volume := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (cauchyUHP θ_s) := integrable_const (1 : ℝ)
      rw [cauchyUHP_def, TauCeti.Probability.integrable_cauchyMeasure_iff θ_s.re
        (cauchyScale_ne_zero θ_s)] at h1; simpa [← cauchyUHPPDFReal_def] using h1
    have hprod_int : Integrable
        (fun x : ℝ ↦ cauchyUHPPDFReal θ x * Real.exp (-s * uCayley β x)) volume := by
      have h := hφ_int s hs
      rw [cauchyUHP_def, TauCeti.Probability.integrable_cauchyMeasure_iff θ.re
        (cauchyScale_ne_zero θ)] at h; simpa [← cauchyUHPPDFReal_def] using h
    have hpt : ∀ x : ℝ, cauchyUHPPDFReal θ x * Real.exp (-s * uCayley β x) ≤
        (K_θ / Real.sqrt (1 + 2 * s)) * cauchyUHPPDFReal θ_s x := fun x ↦ by
      have hu_nn : 0 ≤ s * uCayley β x := mul_nonneg hs (uCayley_pos β x).le
      have hexp_inv : Real.exp (-s * uCayley β x) ≤ (1 + s * uCayley β x)⁻¹ := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (s * uCayley β x)])
      refine (mul_le_mul (hpdf_dom x) hexp_inv (Real.exp_pos _).le (by positivity)).trans_eq ?_
      rw [uCayley_eq, cauchyUHPPDFReal_apply θ_s x, hθs_re, hθs_im]
      dsimp [σ_s]; rw [mul_pow, Real.sq_sqrt h12_pos.le]
      have hden_pos : 0 < (x - β.re) ^ 2 + b ^ 2 := by positivity
      have hden_s_pos : 0 < (x - β.re) ^ 2 + b ^ 2 * (1 + 2 * s) := by
        nlinarith [sq_nonneg (x - β.re), sq_pos_of_pos hb]
      field_simp [Real.pi_pos.ne', hsq_pos.ne', hden_pos.ne', hden_s_pos.ne']; ring
    rw [hvol_eq]
    exact (integral_mono hprod_int (hθs_int.const_mul _) hpt).trans_eq
      (by rw [integral_const_mul, hθs_int_one, mul_one])
  let μ_u : ℝ := ∫ x : ℝ, uCayley β x ∂cauchyUHP θ
  have hu_int : Integrable (uCayley β) (cauchyUHP θ) :=
    (integrable_const (2 : ℝ)).mono' (continuous_uCayley β).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (uCayley_pos β x).le]; exact uCayley_le_two β x)
  have hμ_le_two : μ_u ≤ 2 :=
    (integral_mono hu_int (integrable_const (2 : ℝ)) (uCayley_le_two β)).trans_eq (by simp)
  have hμ_pos : 0 < μ_u := by
    let c₀ : ℝ := 2 * b ^ 2 / ((1 + |β.re|) ^ 2 + b ^ 2)
    have hc0_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hIoo_pos : 0 < (cauchyUHP θ).real (Ioo (-1 : ℝ) 1) := by
      rw [cauchyUHP_eq_withDensity θ, measureReal_def]
      have hfin : (volume.withDensity (cauchyUHPPDF θ)) (Ioo (-1 : ℝ) 1) ≠ ⊤ := by
        rw [← cauchyUHP_eq_withDensity θ]; exact measure_ne_top _ _
      rw [ENNReal.toReal_pos_iff]
      refine ⟨?_, hfin.lt_top⟩
      rw [withDensity_apply _ measurableSet_Ioo]
      let c_p : ℝ := Real.pi⁻¹ * θ.im * ((1 + |θ.re|) ^ 2 + θ.im ^ 2)⁻¹
      have hcp_pos : 0 < c_p := by have := θ.im_pos; dsimp [c_p]; positivity
      have hlbd : ∀ x ∈ Ioo (-1 : ℝ) 1, ENNReal.ofReal c_p ≤ cauchyUHPPDF θ x := fun x hx ↦ by
        rw [cauchyUHPPDF_apply]; refine ENNReal.ofReal_le_ofReal ?_
        rw [cauchyUHPPDFReal_apply]; dsimp [c_p]
        have habs : |x - θ.re| ≤ 1 + |θ.re| := by
          linarith [abs_le.mpr ⟨hx.1.le, hx.2.le⟩, abs_sub (x : ℝ) θ.re]
        have hsq : (x - θ.re) ^ 2 ≤ (1 + |θ.re|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have := θ.im_pos
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by positivity)
      have hvol : 0 < volume (Ioo (-1 : ℝ) 1) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num)
      calc
        0 < ENNReal.ofReal c_p * volume (Ioo (-1 : ℝ) 1) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hcp_pos).ne' hvol.ne'
        _ = ∫⁻ _x in Ioo (-1 : ℝ) 1, ENNReal.ofReal c_p ∂volume := by simp
        _ ≤ ∫⁻ x in Ioo (-1 : ℝ) 1, cauchyUHPPDF θ x ∂volume :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hlbd)
    have hind_le : ∀ x : ℝ, (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ c₀) x ≤ uCayley β x := fun x ↦ by
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hx, uCayley_eq]
        have habs : |x - β.re| ≤ 1 + |β.re| := by
          linarith [abs_le.mpr ⟨hx.1.le, hx.2.le⟩, abs_sub x β.re]
        have hsq : (x - β.re) ^ 2 ≤ (1 + |β.re|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      · rw [Set.indicator_of_notMem hx]; exact (uCayley_pos β x).le
    exact (mul_pos hIoo_pos hc0_pos).trans_le (by
      rw [← smul_eq_mul, ← MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
      exact integral_mono ((integrable_const c₀).indicator measurableSet_Ioo) hu_int hind_le)
  have hφ_small : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → φ s ≤ 1 - (μ_u / 2) * s := fun s hs hs_half ↦ by
    have hpt : ∀ x : ℝ, Real.exp (-s * uCayley β x) ≤ 1 - (s / 2) * uCayley β x := fun x ↦ by
      let v : ℝ := s * uCayley β x
      have hv0 : 0 ≤ v := mul_nonneg hs (uCayley_pos β x).le
      have hv1 : v ≤ 1 := by dsimp [v]; nlinarith [uCayley_le_two β x]
      have hq := exp_neg_le_one_sub_add_half_sq hv0
      have hexp_v : Real.exp (-v) ≤ 1 - v / 2 := by nlinarith
      simpa [v, neg_mul, div_mul_eq_mul_div, mul_div_assoc] using hexp_v
    refine (integral_mono (hφ_int s hs)
      ((integrable_const (1 : ℝ)).sub (hu_int.const_mul (s / 2))) hpt).trans_eq ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const (1 : ℝ)) (hu_int.const_mul (s / 2)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    dsimp [μ_u]; ring
  let κ : ℝ := (μ_u / 4) / K_θ ^ 2
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ, hκ_pos, fun s hs ↦ ?_⟩
  by_cases hs_half : s ≤ 1 / 2
  · have h1 := hφ_small s hs hs_half
    have hrhs_nn : 0 ≤ 1 - (μ_u / 2) * s := by nlinarith
    have hle1 : 1 - (μ_u / 2) * s ≤ 1 := by nlinarith
    have hsq : φ s ^ 2 ≤ 1 - (μ_u / 2) * s := by
      nlinarith [pow_le_pow_left₀ (hφ_nonneg s) h1 2, mul_nonneg hrhs_nn (sub_nonneg.mpr hle1)]
    have hκ_le : κ ≤ μ_u / 2 := by
      dsimp [κ]; rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]; nlinarith [sq_nonneg (K_θ - 1)]
    refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans ?_
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hκ_le),
      mul_nonneg (mul_nonneg hμ_pos.le hκ_pos.le) (sq_nonneg s)]
  · push Not at hs_half
    by_cases hs_K : s ≤ K_θ ^ 2
    · have hmono_φ : φ s ≤ φ (1 / 2) :=
        integral_mono (hφ_int s hs) (hφ_int (1 / 2) (by norm_num)) fun x ↦
          Real.exp_le_exp.mpr (by nlinarith [uCayley_pos β x])
      have hφ_le : φ s ≤ 1 - μ_u / 4 := by linarith [hφ_small (1 / 2) (by norm_num) le_rfl]
      have hsq : φ s ^ 2 ≤ 1 - μ_u / 4 := by nlinarith [pow_le_pow_left₀ (hφ_nonneg s) hφ_le 2]
      have hκs : κ * s ≤ μ_u / 4 := by
        dsimp [κ]; rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hK_pos)]; nlinarith
      refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans ?_
      nlinarith [mul_nonneg hκ_pos.le hs]
    · push Not at hs_K
      have h12_pos : 0 < 1 + 2 * s := by linarith
      have hsq : φ s ^ 2 ≤ K_θ ^ 2 / (1 + 2 * s) := by
        have h1 := pow_le_pow_left₀ (hφ_nonneg s) (hφ_large s hs) 2
        rwa [div_pow, Real.sq_sqrt h12_pos.le] at h1
      have hκ_K : K_θ ^ 2 * κ ≤ 1 := by
        dsimp [κ]; rw [mul_div_cancel₀ _ (sq_pos_of_pos hK_pos).ne']; linarith
      refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_one h12_pos]; nlinarith

private theorem uniform_fourth_moment_cayleyGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (β θ : ℍ)
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n ω -
          (θ : ℂ)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal C := by
  let U_dom : Set ℂ := {z : ℂ | -(3 * β.im / 4) < z.im}
  obtain ⟨κ, hκ_pos, hmgf_sq⟩ := exists_mgf_uCayley_sq_bound β θ
  let C_β : ℝ := (2 * β.im) ^ 4 * (10000 / κ ^ 4)
  let C : ℝ := 8 * (C_β + ‖(β : ℂ) - (θ : ℂ)‖ ^ 4) + 1
  refine ⟨C, by have := β.im_pos; dsimp [C, C_β]; positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 10] with n hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let sumU : Ω → ℝ := fun ω ↦ ∑ j : Fin n, uCayley β (X j.1 ω)
  have hsum_pos : ∀ ω : Ω, 0 < sumU ω := fun _ ↦
    Finset.sum_pos (fun _ _ ↦ uCayley_pos β _) Finset.univ_nonempty
  let μIoi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Kprod : ℝ × Ω → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (p.1 ^ 3) *
      ∏ j : Fin n, ENNReal.ofReal (Real.exp (-p.1 * uCayley β (X j.1 p.2)))
  have hK_aemeas : AEMeasurable Kprod (μIoi.prod P) := by
    have hs3 : AEMeasurable (fun p : ℝ × Ω ↦ ENNReal.ofReal (p.1 ^ 3)) (μIoi.prod P) :=
      (((continuous_pow 3).measurable.ennreal_ofReal).comp measurable_fst).aemeasurable
    have hfac : ∀ j : Fin n, AEMeasurable
        (fun p : ℝ × Ω ↦ ENNReal.ofReal (Real.exp (-p.1 * uCayley β (X j.1 p.2))))
        (μIoi.prod P) := fun j ↦ by
      have hm_pair : AEMeasurable (fun p : ℝ × Ω ↦ (p.1, X j.1 p.2)) (μIoi.prod P) :=
        measurable_fst.aemeasurable.prodMk
          ((hLaw j.1).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      exact (Real.continuous_exp.comp (continuous_fst.neg.mul
        ((continuous_uCayley β).comp continuous_snd))).measurable.ennreal_ofReal.comp_aemeasurable
          hm_pair
    have hprod_ae := Finset.univ.aemeasurable_prod fun j _ ↦ hfac j
    have hEq : Kprod = (fun p : ℝ × Ω ↦ ENNReal.ofReal (p.1 ^ 3)) *
        ∏ j ∈ (Finset.univ : Finset (Fin n)),
          fun p : ℝ × Ω ↦ ENNReal.ofReal (Real.exp (-p.1 * uCayley β (X j.1 p.2))) := by
      ext p; simp [Kprod, Finset.prod_apply]
    rw [hEq]; exact hs3.mul hprod_ae
  have hlaplace_pt : ∀ ω : Ω,
      ENNReal.ofReal (((n : ℝ)⁻¹ * sumU ω)⁻¹ ^ 4) =
        ENNReal.ofReal ((n : ℝ) ^ 4 / 6) * ∫⁻ s, Kprod (s, ω) ∂μIoi := fun ω ↦ by
    have ha : 0 < sumU ω := hsum_pos ω
    have hlap := integral_Ioi_cube_mul_exp_neg ha
    have hint_s : IntegrableOn (fun s : ℝ ↦ s ^ 3 * Real.exp (-sumU ω * s)) (Ioi 0) volume := by
      by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hlap
      linarith [show (0 : ℝ) < 6 / sumU ω ^ 4 by positivity]
    have hlint_eq := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_s
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
        mul_nonneg (pow_nonneg hs.le 3) (Real.exp_pos _).le)
    rw [hlap] at hlint_eq
    have hsec_eq : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3 * Real.exp (-sumU ω * s)) ∂volume =
        ∫⁻ s, Kprod (s, ω) ∂μIoi := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      dsimp [Kprod, sumU]
      rw [ENNReal.ofReal_mul (pow_nonneg hs.le 3),
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
      congr 3
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hsec_eq, ← hlint_eq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne', ha.ne']
  let φ : ℝ → ℝ := fun s ↦ ∫ x : ℝ, Real.exp (-s * uCayley β x) ∂cauchyUHP θ
  have htonelli : ∫⁻ ω, ENNReal.ofReal (((n : ℝ)⁻¹ * sumU ω)⁻¹ ^ 4) ∂P ≤
      ENNReal.ofReal (10000 / κ ^ 4) := by
    simp_rw [hlaplace_pt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← MeasureTheory.lintegral_prod_symm Kprod hK_aemeas,
      MeasureTheory.lintegral_prod Kprod hK_aemeas]
    have hinner_s : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ ω, Kprod (s, ω) ∂P ≤
        ENNReal.ofReal (s ^ 3 * (1 + κ * s) ^ (-(n : ℝ) / 2)) := fun s hs ↦ by
      have hs_pos : 0 < s := hs
      let gs : ℝ → ℝ := fun x ↦ Real.exp (-s * uCayley β x)
      have hgs_meas : Measurable gs :=
        Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_uCayley β).measurable)
      have hgs_int : Integrable gs (cauchyUHP θ) :=
        (integrable_const (1 : ℝ)).mono' hgs_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by nlinarith [uCayley_pos β x]))
      dsimp [Kprod]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_prod_fin_of_iIndepFun hIndep (fun k ↦ (hLaw k).aemeasurable)
          hgs_meas.ennreal_ofReal]
      have hfac : ∀ j : Fin n, ∫⁻ ω, ENNReal.ofReal (gs (X j.1 ω)) ∂P =
          ENNReal.ofReal (φ s) := fun j ↦ by
        rw [(hLaw j.1).lintegral_comp hgs_meas.ennreal_ofReal.aemeasurable,
          ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgs_int
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      have hφ_nn : 0 ≤ φ s := integral_nonneg fun _ ↦ (Real.exp_pos _).le
      simp_rw [hfac]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow hφ_nn n, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le 3)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs_pos.le 3))
      have hsq_le : φ s ^ 2 ≤ (1 + κ * s)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]; exact hmgf_sq s hs_pos.le
      have hφ_rpow : φ s ≤ (1 + κ * s) ^ (-1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hlhs : (φ s ^ 2) ^ (1 / 2 : ℝ) = φ s := by
          rw [← Real.rpow_natCast (φ s) 2, ← Real.rpow_mul hφ_nn]; norm_num
        have hrhs : ((1 + κ * s)⁻¹) ^ (1 / 2 : ℝ) = (1 + κ * s) ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]; norm_num
        rwa [hlhs, hrhs] at h1
      exact (pow_le_pow_left₀ hφ_nn hφ_rpow n).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring)
    let a : ℝ := (n : ℝ) / 2
    have ha5 : 5 ≤ a := by dsimp [a]; linarith [show (10 : ℝ) ≤ n from Nat.cast_le.mpr hn]
    have hrational := integral_Ioi_cube_mul_one_add_rpow_neg hκ_pos ha5
    have hrat_int : IntegrableOn (fun s : ℝ ↦ s ^ 3 * (1 + κ * s) ^ (-a)) (Ioi 0) volume := by
      by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hrational
      have h1 : 0 < a - 1 := by linarith
      have h2 : 0 < a - 2 := by linarith
      have h3 : 0 < a - 3 := by linarith
      have h4 : 0 < a - 4 := by linarith
      linarith [show (0 : ℝ) < 6 / (κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4)) by positivity]
    have hrat_lint := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrat_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
        mul_nonneg (pow_nonneg hs.le 3) (Real.rpow_nonneg (by nlinarith [hs.le]) _))
    rw [hrational] at hrat_lint
    have hmono_s : ∫⁻ s, (∫⁻ ω, Kprod (s, ω) ∂P) ∂μIoi ≤
        ENNReal.ofReal (6 / (κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4))) := by
      rw [hrat_lint]
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        simpa [a, neg_div] using hinner_s s hs)
    refine ((mul_le_mul_right hmono_s _).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm).trans (ENNReal.ofReal_le_ofReal ?_)
    have hn10 : (10 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have ha_lbd : (n : ℝ) / 10 ≤ a - 4 := by dsimp [a]; linarith
    have hp12 : ((n : ℝ) / 10) ^ 2 ≤ (a - 1) * (a - 2) := by
      simpa [sq] using mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have hp34 : ((n : ℝ) / 10) ^ 2 ≤ (a - 3) * (a - 4) := by
      simpa [sq] using mul_le_mul (by linarith) ha_lbd (by positivity) (by linarith)
    have hf4 : ((n : ℝ) / 10) ^ 4 ≤ (a - 1) * (a - 2) * (a - 3) * (a - 4) := by
      calc
        ((n : ℝ) / 10) ^ 4 = ((n : ℝ) / 10) ^ 2 * ((n : ℝ) / 10) ^ 2 := by ring
        _ ≤ ((a - 1) * (a - 2)) * ((a - 3) * (a - 4)) :=
            mul_le_mul hp12 hp34 (by positivity) (by nlinarith)
        _ = (a - 1) * (a - 2) * (a - 3) * (a - 4) := by ring
    have hden_pos : 0 < κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4) := by
      have h1 : 0 < a - 1 := by linarith
      have h2 : 0 < a - 2 := by linarith
      have h3 : 0 < a - 3 := by linarith
      have h4 : 0 < a - 4 := by linarith
      positivity
    have hmul_f4 : κ ^ 4 * ((n : ℝ) / 10) ^ 4 ≤
        κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4) := by
      have h := mul_le_mul_of_nonneg_left hf4 (pow_pos hκ_pos 4).le
      linarith [show κ ^ 4 * ((a - 1) * (a - 2) * (a - 3) * (a - 4)) =
        κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4) by ring]
    rw [show ((n : ℝ) ^ 4 / 6) * (6 / (κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4))) =
        (n : ℝ) ^ 4 / (κ ^ 4 * (a - 1) * (a - 2) * (a - 3) * (a - 4)) by
          field_simp [hden_pos.ne'],
      div_le_div_iff₀ hden_pos (pow_pos hκ_pos 4)]
    have hid : (n : ℝ) ^ 4 * κ ^ 4 = 10000 * (κ ^ 4 * ((n : ℝ) / 10) ^ 4) := by ring
    linarith [mul_le_mul_of_nonneg_left hmul_f4 (show (0 : ℝ) ≤ 10000 by norm_num)]
  have hae_β : ∀ᵐ ω ∂P,
      ‖quasiArithEstimator U_dom (cayleyGen β) X n ω - (β : ℂ)‖ₑ ^ 4 ≤
        ENNReal.ofReal ((2 * β.im) ^ 4) * ENNReal.ofReal (((n : ℝ)⁻¹ * sumU ω)⁻¹ ^ 4) := by
    filter_upwards [ae_ne_first_two_of_iIndepFun hIndep hLaw] with ω hne
    have hpow := pow_le_pow_left₀ (norm_nonneg _)
      (norm_quasiArithEstimator_cayleyGen_sub_le β X hn2 hne) 4
    rw [enorm_pow_four_eq_ofReal, ← ENNReal.ofReal_mul (by have := β.im_pos; positivity)]
    exact ENNReal.ofReal_le_ofReal
      (hpow.trans_eq (by dsimp [sumU]; rw [div_eq_mul_inv, mul_pow]))
  have hβ_lint : ∫⁻ ω, ‖quasiArithEstimator U_dom (cayleyGen β) X n ω - (β : ℂ)‖ₑ ^ 4 ∂P ≤
      ENNReal.ofReal C_β :=
    ((lintegral_mono_ae hae_β).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)).trans
      ((mul_le_mul_right htonelli _).trans_eq
        (ENNReal.ofReal_mul (by have := β.im_pos; positivity)).symm)
  exact lintegral_enorm_sub_pow_four_shift (β : ℂ) (θ : ℂ)
    (by have := β.im_pos; dsimp [C_β]; positivity) hβ_lint

/-- Square-integrability of the Cayley generator `cayleyGen β` (`β : ℍ`) under every Cauchy
distribution `cauchyUHP θ`. -/
theorem integrable_norm_sq_cayleyGen (β θ : ℍ) :
    Integrable (fun x : ℝ ↦ ‖cayleyGen β (x : ℂ)‖ ^ 2) (cauchyUHP θ) := by
  have hmem := (hasExpMoment_cayleyGen β θ).memLp (p := 2)
    (isQuasiArithmeticGenerator_cayleyGen β).measurable_ofReal.aestronglyMeasurable
    ENNReal.ofNat_ne_top
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- Eventual `L²` integrability of the quasi-arithmetic mean estimator generated by
`cayleyGen β` (`β : ℍ`) for i.i.d. `cauchyUHP θ` samples. -/
theorem eventually_memLp_quasiArithEstimator_cayleyGen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℍ) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᶠ n : ℕ in atTop,
      MemLp (quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n) 2 P := by
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  exact eventually_memLp_of_uniform_fourth_moment (isQuasiArithmeticGenerator_cayleyGen β)
    hLaw (uniform_fourth_moment_cayleyGen β θ hIndep hLaw)

/-- Unconditional verification of Eq. (4.5) (`\label{main-var-ass}`) for the Cayley generator
family `cayleyGen β` (`β : ℍ`). -/
theorem tendsto_mul_complexVariance_cayleyGen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (β : ℍ) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator {z : ℂ | -(3 * β.im / 4) < z.im} (cayleyGen β) X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ cayleyGen β (x : ℂ)) (cauchyUHP θ) /
        ‖deriv (cayleyGen β) (θ : ℂ)‖ ^ 2)) := by
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  exact tendsto_mul_complexVariance_of_uniform_fourth_moment
    (isQuasiArithmeticGenerator_cayleyGen β) (hasExpMoment_cayleyGen β θ) hIndep hLaw
    (uniform_fourth_moment_cayleyGen β θ hIndep hLaw)

/-- Square-integrability of the shifted reciprocal generator `shiftedInvGen γ` (`γ : ℍ`) under
every Cauchy distribution `cauchyUHP θ`. -/
theorem integrable_norm_sq_shiftedInvGen (γ θ : ℍ) :
    Integrable (fun x : ℝ ↦ ‖shiftedInvGen γ (x : ℂ)‖ ^ 2) (cauchyUHP θ) := by
  have hmem := (hasExpMoment_shiftedInvGen γ θ).memLp (p := 2)
    (isQuasiArithmeticGenerator_shiftedInvGen γ).measurable_ofReal.aestronglyMeasurable
    ENNReal.ofNat_ne_top
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

private theorem uniform_fourth_moment_shiftedInvGen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (γ θ : ℍ)
    {X : ℕ → Ω → ℝ} (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, ‖quasiArithEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X n ω -
          (θ : ℂ)‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hev⟩ := uniform_fourth_moment_cayleyGen (negConjUHP γ) θ hIndep hLaw
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn_bnd hn1
  have hEq : quasiArithEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X n =
      quasiArithEstimator {z : ℂ | -(3 * (negConjUHP γ).im / 4) < z.im}
        (cayleyGen (negConjUHP γ)) X n := by
    ext ω
    rw [quasiArithEstimator_apply, quasiArithEstimator_apply, ← sampleGenMean_apply,
      ← sampleGenMean_apply, ← quasiArithTuple_apply, ← quasiArithTuple_apply]
    exact quasiArithTuple_shiftedInvGen_eq_cayleyGen γ (by omega) (fun j : Fin n ↦ X j ω)
  rwa [hEq]

/-- Eventual `L²` integrability of the quasi-arithmetic mean estimator generated by
`shiftedInvGen γ` (`γ : ℍ`) for i.i.d. `cauchyUHP θ` samples. -/
theorem eventually_memLp_quasiArithEstimator_shiftedInvGen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ : ℍ) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    ∀ᶠ n : ℕ in atTop,
      MemLp (quasiArithEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X n) 2 P := by
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  exact eventually_memLp_of_uniform_fourth_moment (isQuasiArithmeticGenerator_shiftedInvGen γ)
    hLaw (uniform_fourth_moment_shiftedInvGen γ θ hIndep hLaw)

/-- Unconditional verification of Eq. (4.5) (`\label{main-var-ass}`) for the shifted reciprocal
generator family `shiftedInvGen γ` (`γ : ℍ`). -/
theorem tendsto_mul_complexVariance_shiftedInvGen
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ : ℍ) {θ : ℍ} {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X P) (hLaw : ∀ j : ℕ, HasLaw (X j) (cauchyUHP θ) P) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * complexVariance
        (quasiArithEstimator {z : ℂ | -(3 * γ.im / 4) < z.im} (shiftedInvGen γ) X n) P)
      atTop
      (𝓝 (complexVariance (fun x : ℝ ↦ shiftedInvGen γ (x : ℂ)) (cauchyUHP θ) /
        ‖deriv (shiftedInvGen γ) (θ : ℂ)‖ ^ 2)) := by
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  exact tendsto_mul_complexVariance_of_uniform_fourth_moment
    (isQuasiArithmeticGenerator_shiftedInvGen γ) (hasExpMoment_shiftedInvGen γ θ) hIndep hLaw
    (uniform_fourth_moment_shiftedInvGen γ θ hIndep hLaw)

end Papers.arxiv_2104_06112
