module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.GeneratingForms
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.NumberTheory.ModularForms.CuspComplementDescent
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Polynomial Vanishing, Weight-1 Identities, and Necessity of `S` and `\widetilde{S}`

This module proves under standard Lean axioms that any modular form of positive weight `1 ≤ k` on
`Γ₁(L)` equal to a finite exponential sum in `q = e^{2πiz}` vanishes identically, establishes the
elementary parity and Eisenstein-integer identities for `(4, 0)`, `(1, 1)`, `(0, 4)`, `(2, 0)`, and
`(0, 2)`, proves the `(a, 0)` classification results, and deduces both necessity (`⇒`) directions
classifying `(a, b) ∈ S` and `(a, b) ∈ \widetilde{S}` in Akbary and Aygin (`arXiv:2107.00787`).

## Main declarations

* `Papers.arxiv_2107_00787.eq_zero_of_eq_finset_sum_qParam`: a modular form of weight `1 ≤ k`
  on `Γ₁(L)` (`L ≥ 1`) equal to `∑_{m < R} c_m q^m` vanishes identically (`F = 0` and `c_m = 0`).
* `Papers.arxiv_2107_00787.lemma_identities_ii`, `NStar_zero_four_eq_NTilde`: exact equality
  `N*(a, b; 8n + a + 3b) = \widetilde{N}(a, b; 8n + a + 3b)` for `a + 3b = 4` and `(a, b) = (0, 4)`.
* `Papers.arxiv_2107_00787.NStar_two_zero_eq_N`, `NStar_zero_two_eq_N`,
  `NStar_one_one_eq_two_thirds_N`: elementary weight-`1` exact proportionality identities.
* `Papers.arxiv_2107_00787.lemma_eight_i`, `lemma_eight_ii`: classification of even `a ≥ 2`
  (resp. `4 ∣ a`, `a ≥ 4`) admitting rational proportionality at `b = 0`.
* `Papers.arxiv_2107_00787.mem_S_of_exists_rat_mul_N`,
  `Papers.arxiv_2107_00787.mem_STilde_of_exists_rat_mul_NTilde`: necessity of `(a, b) ∈ S` and
  `(a, b) ∈ \widetilde{S}` for rational proportionality.

## Source correspondence

* Section 3 (`` part (ii), ``, and the `⇒` proofs of
  `` using `\cite[Lemma 3]{C12}`); additionally verifies
  `N*(0, 4; 8n + 12) = \widetilde{N}(0, 4; 8n + 12)` (`main.tex:1034`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup
open scoped BigOperators MatrixGroups ModularForm Pointwise Topology UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Non-polynomial modular form vanishing -/

private lemma sum_cusp_limit_eq_zero {L R : ℕ} [NeZero L] {k : ℤ} (hk : 1 ≤ k)
    (F : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) (c : ℕ → ℂ)
    (hF : ∀ z : ℍ, F z = ∑ m ∈ Finset.range R, c m * Function.Periodic.qParam 1 (z : ℂ) ^ m)
    (a' : ℤ) {q : ℕ} (hq : 0 < q) (hcop : IsCoprime a' (q : ℤ)) :
    ∑ m ∈ Finset.range R, c m * cexp (2 * π * I * (m : ℂ) * a' / q) = 0 := by
  obtain ⟨v, u, huv⟩ := hcop
  have hdet : (Matrix.of ![![a', -u], ![(q : ℤ), v]]).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  let γ : SL(2, ℤ) := ⟨Matrix.of ![![a', -u], ![(q : ℤ), v]], hdet⟩
  let F₀ : ModularForm ((CongruenceSubgroup.Gamma L).map (mapGL ℝ)) k :=
    F.restrict (Subgroup.map_mono (Gamma_le_Gamma1 L))
  let g : ModularForm ((CongruenceSubgroup.Gamma L).map (mapGL ℝ)) k := ModularForm.gammaSlashₗ γ F₀
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_per : (L : ℝ) ∈ ((CongruenceSubgroup.Gamma L).map (mapGL ℝ)).strictPeriods := by
    simp [CongruenceSubgroup.strictPeriods_Gamma]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let w : ℝ → ℍ := fun y ↦
    ⟨-((v : ℝ) / q) + I * (max y 1 : ℝ), by
      simp [lt_of_lt_of_le zero_lt_one (le_max_right y 1)]⟩
  have hw_infty : Tendsto w atTop atImInfty := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem U).mp hU
    filter_upwards [Filter.eventually_ge_atTop A] with y hy
    refine hA (w y) ?_
    have him : (w y).im = max y 1 := by simp [w]
    rw [him]
    exact le_max_of_le_left hy
  have hw_coe {y : ℝ} (hy : 1 ≤ y) : (w y : ℂ) = -(v : ℂ) / q + I * y := by
    have hcoe : (w y : ℂ) = (-((v : ℝ) / q) : ℂ) + I * (max y 1 : ℝ) := by simp [w]
    rw [hcoe, max_eq_left hy]
    push_cast
    ring
  have hdenom {y : ℝ} (hy : 1 ≤ y) :
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) (w y) = I * q * y := by
    rw [ModularGroup.denom_apply, hw_coe hy]
    have hγ10 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) = q := by
      simp [γ]
    have hγ11 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ) = v := by
      simp [γ]
    change (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) * (-(v : ℂ) / q + I * y) +
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ) = I * q * y
    rw [hγ10, hγ11]
    field_simp
    ring
  have hsmul_coe {y : ℝ} (hy : 1 ≤ y) :
      ((γ • w y : ℍ) : ℂ) = (a' : ℂ) / q + I / ((q : ℂ) ^ 2 * y) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, hw_coe hy]
    have h00 : (algebraMap ℤ ℝ (γ 0 0) : ℂ) = a' := by simp [γ]
    have h01 : (algebraMap ℤ ℝ (γ 0 1) : ℂ) = -u := by simp [γ]
    have h10 : (algebraMap ℤ ℝ (γ 1 0) : ℂ) = q := by simp [γ]
    have h11 : (algebraMap ℤ ℝ (γ 1 1) : ℂ) = v := by simp [γ]
    rw [h00, h01, h10, h11]
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have huvC : (v : ℂ) * a' + u * q = 1 := by exact_mod_cast huv
    have hnum : (a' : ℂ) * (-(v : ℂ) / q + I * y) + -(u : ℂ) =
        ((a' : ℂ) * q * y + I) * I / q := by
      field_simp [hqC]
      calc (a' : ℂ) * (-(v : ℂ) + q * I * y) + -(q * u)
          = -((v : ℂ) * a' + u * q) + (a' : ℂ) * I * q * y := by ring
        _ = -1 + (a' : ℂ) * I * q * y := by rw [huvC]
        _ = I ^ 2 + (a' : ℂ) * I * q * y := by rw [Complex.I_sq]
        _ = I * ((a' : ℂ) * q * y + I) := by ring
    have hden : (q : ℂ) * (-(v : ℂ) / q + I * y) + v = I * q * y := by
      field_simp [hqC]
      ring
    rw [hnum, hden, div_div]
    have hq2 : ((q : ℂ) ^ 2 * y) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hqC) hyC
    calc ((a' : ℂ) * q * y + I) * I / (q * (I * q * y))
        = (((a' : ℂ) * q * y + I) / ((q : ℂ) ^ 2 * y)) * (I / I) := by ring
      _ = ((a' : ℂ) * q * y + I) / ((q : ℂ) ^ 2 * y) := by
          rw [div_self Complex.I_ne_zero, mul_one]
      _ = (a' : ℂ) / q + I / ((q : ℂ) ^ 2 * y) := by field_simp [hqC, hyC]
  have hg_eq {y : ℝ} (hy : 1 ≤ y) : g (w y) = F (γ • w y) * (I * q * y) ^ (-k) := by
    have hslash : ⇑g = ⇑F₀ ∣[k] γ := by
      rw [ModularForm.coe_gammaSlashₗ]
      rfl
    change (⇑g) (w y) = _
    rw [hslash, ModularForm.SL_slash_apply, ModularForm.coe_restrict,
      UpperHalfPlane.specialLinearGroup_apply, hdenom hy]
  let S₀ : ℂ := ∑ m ∈ Finset.range R, c m * cexp (2 * π * I * (m : ℂ) * a' / q)
  have hF_tendsto : Tendsto (fun y : ℝ ↦ F (γ • w y)) atTop (𝓝 S₀) := by
    have hinv : Tendsto (fun y : ℝ ↦ ((q : ℝ) ^ 2 * y)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.Tendsto.const_mul_atTop (sq_pos_of_ne_zero hqR) tendsto_id)
    have hz : Tendsto (fun y : ℝ ↦ (a' : ℂ) / q + I * (((q : ℝ) ^ 2 * y)⁻¹ : ℝ)) atTop
        (𝓝 ((a' : ℂ) / q)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv))
    let P : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range R, c m * cexp (2 * π * I * (m : ℂ) * z)
    have hP_cont : Continuous P := by fun_prop
    have hP_val : P ((a' : ℂ) / q) = S₀ := by
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (c m * ·) (congrArg Complex.exp ?_)
      ring
    have hP_lim : Tendsto (fun y : ℝ ↦ P ((a' : ℂ) / q + I * (((q : ℝ) ^ 2 * y)⁻¹ : ℝ)))
        atTop (𝓝 S₀) := by
      rw [← hP_val]
      exact hP_cont.continuousAt.tendsto.comp hz
    refine hP_lim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    rw [hF (γ • w y), hsmul_coe hy]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (c m * ·) ?_
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hk_pos : 0 < k.toNat := by omega
  have hzpow_neg : Tendsto (fun y : ℝ ↦ (I * (q : ℂ) * y) ^ (-k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun y : ℝ ↦ ((q : ℝ) ^ k.toNat)⁻¹ * (y ^ k.toNat)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((q : ℝ) ^ k.toNat)⁻¹)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk_pos.ne'))
    refine hnorm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    rw [← hk_nat, _root_.zpow_neg, zpow_natCast, norm_inv, norm_pow, norm_mul, norm_mul, norm_I,
      one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow,
      mul_inv, Int.toNat_natCast]
  have hg_zero : Tendsto (fun y : ℝ ↦ g (w y)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun y : ℝ ↦ F (γ • w y) * (I * (q : ℂ) * y) ^ (-k)) atTop (𝓝 0) := by
      simpa using hF_tendsto.mul hzpow_neg
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    exact (hg_eq hy).symm
  have hg_c0 : Tendsto (fun y : ℝ ↦ g (w y)) atTop (𝓝 ((qExpansion (L : ℝ) g).coeff 0)) :=
    (ModularFormClass.tendsto_atImInfty g hL_pos hL_per).comp hw_infty
  have hc0 : (qExpansion (L : ℝ) g).coeff 0 = 0 := tendsto_nhds_unique hg_c0 hg_zero
  have hg_div : Tendsto (fun y : ℝ ↦ g (w y) / Function.Periodic.qParam (L : ℝ) (w y)) atTop
      (𝓝 ((qExpansion (L : ℝ) g).coeff 1)) :=
    (TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty hL_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex (k := k) g hL_per)
      (_root_.ModularFormClass.analyticAt_cuspFunction_zero (f := g) hL_pos hL_per).differentiableAt
      hc0).comp hw_infty
  have hpow_q : Tendsto (fun y : ℝ ↦
      (I * (q : ℂ) * y) ^ k * Function.Periodic.qParam (L : ℝ) (w y)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let α : ℝ := 2 * π / L
    have hα : 0 < α := div_pos (mul_pos two_pos Real.pi_pos) hL_pos
    have hexp : Tendsto (fun y : ℝ ↦
        (q : ℝ) ^ k.toNat * α⁻¹ ^ k.toNat * ((α * y) ^ k.toNat * Real.exp (-(α * y))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (q : ℝ) ^ k.toNat * α⁻¹ ^ k.toNat)).mul
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k.toNat).comp
          (Filter.Tendsto.const_mul_atTop hα tendsto_id))
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    rw [← hk_nat, zpow_natCast, norm_mul, norm_pow, norm_mul, norm_mul, norm_I, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_pow,
      Function.Periodic.qParam, Complex.norm_exp, Int.toNat_natCast]
    have hre : (2 * ↑π * I * ↑(w y) / ↑(L : ℝ)).re = -(α * y) := by
      rw [hw_coe hy]
      have hsub : (2 * ↑π * I * (-(v : ℂ) / ↑q + I * ↑y) / ↑(L : ℝ)) =
          (-(2 * π * y / L) : ℝ) + (-(2 * π * v / (q * L)) : ℝ) * I := by
        push_cast
        have hLC : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
        field_simp [hqC, hLC]
        calc I * (-(v : ℂ) + I * q * y)
            = -(I * v) + (q : ℂ) * y * I ^ 2 := by ring
          _ = -(I * v) + (q : ℂ) * y * (-1) := by rw [Complex.I_sq]
          _ = -((q : ℂ) * y) + -(I * v) := by ring
      rw [hsub, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      dsimp [α]
      ring
    rw [hre, mul_pow]
    have hα_ne : α ≠ 0 := hα.ne'
    have hmul_inv : α⁻¹ ^ k.toNat * α ^ k.toNat = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hα_ne, one_pow]
    calc (q : ℝ) ^ k.toNat * α⁻¹ ^ k.toNat * (α ^ k.toNat * y ^ k.toNat * Real.exp (-(α * y)))
        = (q : ℝ) ^ k.toNat * y ^ k.toNat *
            (α⁻¹ ^ k.toNat * α ^ k.toNat) * Real.exp (-(α * y)) := by ring
      _ = (q : ℝ) ^ k.toNat * y ^ k.toNat * 1 * Real.exp (-(α * y)) := by rw [hmul_inv]
      _ = (q : ℝ) ^ k.toNat * y ^ k.toNat * Real.exp (-(α * y)) := by ring
  have hF_zero : Tendsto (fun y : ℝ ↦ F (γ • w y)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun y : ℝ ↦
        (g (w y) / Function.Periodic.qParam (L : ℝ) (w y)) *
          ((I * (q : ℂ) * y) ^ k * Function.Periodic.qParam (L : ℝ) (w y))) atTop (𝓝 0) := by
      simpa using hg_div.mul hpow_q
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hq_ne : Function.Periodic.qParam (L : ℝ) (w y) ≠ 0 :=
      Function.Periodic.qParam_ne_zero _
    have hd_ne : I * (q : ℂ) * y ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero hqC) (Complex.ofReal_ne_zero.mpr (by linarith))
    rw [hg_eq hy, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq_ne, mul_assoc,
      ← zpow_add₀ hd_ne, neg_add_cancel, zpow_zero, mul_one]
  exact tendsto_nhds_unique hF_tendsto hF_zero

/-- A modular form of positive weight `1 ≤ k` on `Γ₁(L)` (`L ≥ 1`) that equals a finite exponential
sum `∑ m ∈ Finset.range R, c m * q^m` must vanish identically (`F = 0` and `∀ m < R, c m = 0`). -/
theorem eq_zero_of_eq_finset_sum_qParam {L R : ℕ} [NeZero L] {k : ℤ} (hk : 1 ≤ k)
    (F : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) (c : ℕ → ℂ)
    (hF : ∀ z : ℍ, F z = ∑ m ∈ Finset.range R, c m * Function.Periodic.qParam 1 (z : ℂ) ^ m) :
    F = 0 ∧ ∀ m < R, c m = 0 := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (R + 1)
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let Φ : ZMod p → ℂ := fun j ↦ if j.val < R then c j.val else 0
  have hdft_zero : ZMod.dft Φ = 0 := by
    ext k_idx
    rw [Pi.zero_apply, ZMod.dft_apply]
    have hsum_eq : ∑ j : ZMod p, ZMod.stdAddChar (-(j * k_idx)) • Φ j =
        ∑ m ∈ Finset.range R, c m * ZMod.stdAddChar ((m : ZMod p) * (-k_idx)) := by
      calc ∑ j : ZMod p, ZMod.stdAddChar (-(j * k_idx)) • Φ j
          = ∑ j ∈ Finset.univ.filter (fun j : ZMod p ↦ j.val < R),
              c j.val * ZMod.stdAddChar (j * (-k_idx)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [Φ]
            split_ifs <;> simp [mul_comm]
        _ = ∑ m ∈ Finset.range R, c m * ZMod.stdAddChar ((m : ZMod p) * (-k_idx)) := by
            symm
            refine Finset.sum_bij (fun m _ ↦ (m : ZMod p)) ?_ ?_ ?_ ?_
            · intro m hm
              rw [Finset.mem_filter]
              have hmR : m < R := Finset.mem_range.mp hm
              rw [ZMod.val_natCast_of_lt (by omega : m < p)]
              exact ⟨Finset.mem_univ _, hmR⟩
            · intro m₁ hm₁ m₂ hm₂ h
              have h1 : m₁ < p := by linarith [Finset.mem_range.mp hm₁]
              have h2 : m₂ < p := by linarith [Finset.mem_range.mp hm₂]
              have hv := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
            · intro j hj
              exact ⟨j.val, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2,
                ZMod.natCast_zmod_val j⟩
            · intro m hm
              have hmp : m < p := by linarith [Finset.mem_range.mp hm]
              rw [ZMod.val_natCast_of_lt hmp]
    rw [hsum_eq]
    set x : ZMod p := -k_idx
    by_cases hx : x = 0
    · rw [hx]
      have h0 := sum_cusp_limit_eq_zero hk F c hF 0 one_pos (isCoprime_zero_left.mpr isUnit_one)
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans h0
      simp
    · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0)
      have hx_lt : x.val < p := ZMod.val_lt x
      have hcop_nat : Nat.Coprime x.val p :=
        (hp_prime.coprime_iff_not_dvd.mpr fun hd ↦
          absurd (Nat.le_of_dvd hx_pos hd) (by omega)).symm
      have h0 := sum_cusp_limit_eq_zero hk F c hF (x.val : ℤ) hp_prime.pos hcop_nat.isCoprime
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans h0
      have hcast : (m : ZMod p) * x = ((m * x.val : ℤ) : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val x]
      rw [hcast, ZMod.stdAddChar_coe]
      congr 2
      push_cast
      ring
  have hΦ : Φ = 0 := ZMod.dft.injective (hdft_zero.trans (map_zero ZMod.dft).symm)
  have hc : ∀ m < R, c m = 0 := by
    intro m hm
    have hmp : m < p := by omega
    have hval := congrFun hΦ (m : ZMod p)
    dsimp [Φ] at hval
    rw [ZMod.val_natCast_of_lt hmp, ite_eq_left_iff.mpr fun h ↦ absurd hm h] at hval
    exact hval
  refine ⟨?_, hc⟩
  ext z
  rw [zero_apply, hF z]
  exact Finset.sum_eq_zero fun m hm ↦ by rw [hc m (Finset.mem_range.mp hm), zero_mul]

/-! ### Parity mod `4` and exact elementary identities -/

private lemma sq_zmod4_of_odd {x : ℤ} (hx : Odd x) : (x : ZMod 4) ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have h : ∀ z : ZMod 4, (2 * z + 1) ^ 2 = 1 := by decide
  simpa using h (k : ZMod 4)

private lemma sq_zmod4_of_not_odd {x : ℤ} (hx : ¬ Odd x) : (x : ZMod 4) ^ 2 = 0 := by
  obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.mp hx
  have h : ∀ z : ZMod 4, (2 * z) ^ 2 = 0 := by decide
  simpa [two_mul] using h (k : ZMod 4)

/-- For all `n : ℕ`, every representation of `8n + 2` as a sum of two squares consists of two odd
squares, so `N*(2, 0; 8n + 2) = N(2, 0; 8n + 2)`. -/
theorem NStar_two_zero_eq_N (n : ℕ) : NStar 2 0 (8 * n + 2) = N 2 0 (8 * n + 2) := by
  rw [NStar_def, N_def]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.1, p.2.2.2⟩
      invFun := fun q ↦ ⟨q.1, ?_, fun j ↦ j.elim0, q.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hmod := congrArg (Int.cast : ℤ → ZMod 4) q.2
  rw [Fin.sum_univ_two] at hmod
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at hmod
  have hrhs : (((8 * n + 2 : ℕ) : ℤ) : ZMod 4) = 2 := by
    push_cast
    have h8 : (8 : ZMod 4) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  rw [hrhs] at hmod
  push_cast at hmod
  have h0 : Odd (q.1.1 0) := by
    by_contra hno
    rw [sq_zmod4_of_not_odd hno, zero_add] at hmod
    by_cases h1 : Odd (q.1.1 1)
    · rw [sq_zmod4_of_odd h1] at hmod; exact absurd hmod (by decide)
    · rw [sq_zmod4_of_not_odd h1] at hmod; exact absurd hmod (by decide)
  have h1 : Odd (q.1.1 1) := by
    by_contra hno
    rw [sq_zmod4_of_odd h0, sq_zmod4_of_not_odd hno, add_zero] at hmod
    exact absurd hmod (by decide)
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- For all `n : ℕ`, `N*(0, 2; 8n + 6) = N(0, 2; 8n + 6)`. -/
theorem NStar_zero_two_eq_N (n : ℕ) : NStar 0 2 (8 * n + 6) = N 0 2 (8 * n + 6) := by
  by_cases h3 : 3 ∣ 8 * n + 6
  · have hn3 : 3 ∣ n := by omega
    obtain ⟨m, rfl⟩ := hn3
    rw [show 8 * (3 * m) + 6 = 3 * (8 * m + 2) by ring,
      NStar_zero_left_mul_three, N_zero_left_mul_three, NStar_two_zero_eq_N]
  · rw [NStar_zero_left_of_not_dvd h3, N_zero_left_of_not_dvd h3]

private lemma all_odd_of_four_sq_sum_zero_mod_four {x : Fin 4 → ℤ}
    (hex : ∃ i : Fin 4, Odd (x i))
    (hsum : ∑ i : Fin 4, (x i : ZMod 4) ^ 2 = 0) : ∀ i : Fin 4, Odd (x i) := by
  classical
  rw [Fin.sum_univ_four] at hsum
  have hsq (i : Fin 4) : (x i : ZMod 4) ^ 2 = if Odd (x i) then 1 else 0 := by
    split_ifs with hi
    · exact sq_zmod4_of_odd hi
    · exact sq_zmod4_of_not_odd hi
  rw [hsq 0, hsq 1, hsq 2, hsq 3] at hsum
  by_cases h0 : Odd (x 0) <;> by_cases h1 : Odd (x 1) <;>
    by_cases h2 : Odd (x 2) <;> by_cases h3 : Odd (x 3)
  all_goals simp only [h0, h1, h2, h3, ↓reduceIte] at hsum
  · intro i; fin_cases i <;> assumption
  · exfalso; exact (by decide : (1 : ZMod 4) + 1 + 1 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (1 : ZMod 4) + 1 + 0 + 1 ≠ 0) hsum
  · exfalso; exact (by decide : (1 : ZMod 4) + 1 + 0 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (1 : ZMod 4) + 0 + 1 + 1 ≠ 0) hsum
  · exfalso; exact (by decide : (1 : ZMod 4) + 0 + 1 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (1 : ZMod 4) + 0 + 0 + 1 ≠ 0) hsum
  · exfalso; exact (by decide : (1 : ZMod 4) + 0 + 0 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 1 + 1 + 1 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 1 + 1 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 1 + 0 + 1 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 1 + 0 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 0 + 1 + 1 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 0 + 1 + 0 ≠ 0) hsum
  · exfalso; exact (by decide : (0 : ZMod 4) + 0 + 0 + 1 ≠ 0) hsum
  · exfalso
    rcases hex with ⟨i, hi⟩
    fin_cases i
    · exact h0 hi
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi

/-- Whenever `a + 3b = 4`, every representation of `8n + a + 3b` with at least one odd coordinate
has all coordinates odd, so `N*(a, b; 8n + a + 3b) = \widetilde{N}(a, b; 8n + a + 3b)`. -/
theorem lemma_identities_ii {a b : ℕ} (h : a + 3 * b = 4) (n : ℕ) :
    NStar a b (8 * n + a + 3 * b) = NTilde a b (8 * n + a + 3 * b) := by
  have hcases : (a = 4 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [NStar_def, NTilde_def]
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨p.1, Or.inl ⟨0, p.2.1 0⟩, p.2.2.2⟩
        invFun := fun q ↦ ⟨q.1, ?_, fun j ↦ j.elim0, q.2.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hmod := congrArg (Int.cast : ℤ → ZMod 4) q.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at hmod
    have hrhs : (((8 * n + 4 + 3 * 0 : ℕ) : ℤ) : ZMod 4) = 0 := by
      push_cast
      have h8 : (8 : ZMod 4) = 0 := by decide
      have h4 : (4 : ZMod 4) = 0 := by decide
      simp [h8, h4]
    rw [hrhs] at hmod
    push_cast at hmod
    have hex : ∃ i : Fin 4, Odd (q.1.1 i) :=
      q.2.1.elim id fun ⟨j, _⟩ ↦ j.elim0
    exact all_odd_of_four_sq_sum_zero_mod_four hex hmod
  · rw [NStar_def, NTilde_def]
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨p.1, Or.inl ⟨0, p.2.1 0⟩, p.2.2.2⟩
        invFun := fun q ↦ ⟨q.1, ?_, ?_, q.2.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    all_goals
      have hmod := congrArg (Int.cast : ℤ → ZMod 4) q.2.2
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hmod
      have hrhs : (((8 * n + 1 + 3 * 1 : ℕ) : ℤ) : ZMod 4) = 0 := by
        push_cast
        have h8 : (8 : ZMod 4) = 0 := by decide
        have h13 : (1 + 3 * 1 : ZMod 4) = 0 := by decide
        rw [add_assoc, h8, zero_mul, zero_add]
        exact h13
      rw [hrhs] at hmod
      push_cast at hmod
      have hex : Odd (q.1.1 0) ∨ Odd (q.1.2 0) := by
        rcases q.2.1 with ⟨i, hi⟩ | ⟨j, hj⟩
        · fin_cases i; exact Or.inl hi
        · fin_cases j; exact Or.inr hj
      have h0 : Odd (q.1.1 0) := by
        by_contra hno
        have h1 : Odd (q.1.2 0) := hex.resolve_left hno
        rw [sq_zmod4_of_not_odd hno, sq_zmod4_of_odd h1] at hmod
        exact absurd hmod (by decide)
      have h1 : Odd (q.1.2 0) := by
        by_contra hno
        rw [sq_zmod4_of_odd h0, sq_zmod4_of_not_odd hno] at hmod
        exact absurd hmod (by decide)
      intro i
      fin_cases i
      assumption

/-- For all `n : ℕ`, `N*(0, 4; 8n + 12) = \widetilde{N}(0, 4; 8n + 12)`. -/
theorem NStar_zero_four_eq_NTilde (n : ℕ) :
    NStar 0 4 (8 * n + 12) = NTilde 0 4 (8 * n + 12) := by
  by_cases h3 : 3 ∣ 8 * n + 12
  · have hn3 : 3 ∣ n := by omega
    obtain ⟨m, rfl⟩ := hn3
    rw [show 8 * (3 * m) + 12 = 3 * (8 * m + 4 + 3 * 0) by ring,
      NStar_zero_left_mul_three, NTilde_zero_left_mul_three]
    exact lemma_identities_ii rfl m
  · rw [NStar_zero_left_of_not_dvd h3, NTilde_zero_left_of_not_dvd h3]

private lemma odd_add_of_sq_add_three_sq_odd {x y : ℤ} {n : ℕ}
    (hsum : x ^ 2 + 3 * y ^ 2 = ((2 * n + 1 : ℕ) : ℤ)) : Odd (x + y) := by
  refine Int.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ ?_
  have hsq : x ^ 2 + 3 * y ^ 2 = 4 * (k ^ 2 - k * y + y ^ 2) := by
    have hx : x = 2 * k - y := by omega
    rw [hx]; ring
  push_cast at hsum
  omega

private lemma NStar_one_one_fwd_odd {x y : ℤ} {n : ℕ}
    (hsum : x ^ 2 + 3 * y ^ 2 = ((2 * n + 1 : ℕ) : ℤ)) (b : Bool) :
    Odd (if b then x - 3 * y else x + 3 * y) ∧
      Odd (if b then x + y else y - x) := by
  obtain ⟨m, hm⟩ := odd_add_of_sq_add_three_sq_odd hsum
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨m + y, by linarith⟩, ⟨y - m - 1, by linarith⟩⟩
  · simp only [↓reduceIte]
    exact ⟨⟨m - 2 * y, by linarith⟩, ⟨m, hm⟩⟩

private lemma NStar_one_one_fwd_sum {x y : ℤ} {n : ℕ}
    (hsum : x ^ 2 + 3 * y ^ 2 = ((2 * n + 1 : ℕ) : ℤ)) (b : Bool) :
    (if b then x - 3 * y else x + 3 * y) ^ 2 +
      3 * (if b then x + y else y - x) ^ 2 = ((8 * n + 4 : ℕ) : ℤ) := by
  push_cast at hsum ⊢
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte]; linarith

private lemma NStar_one_one_bwd_true_sum {X Y : ℤ} {n : ℕ}
    (hsum : X ^ 2 + 3 * Y ^ 2 = ((8 * n + 4 : ℕ) : ℤ)) (h4 : (4 : ℤ) ∣ Y - X) :
    ((X + 3 * Y) / 4) ^ 2 + 3 * ((Y - X) / 4) ^ 2 = ((2 * n + 1 : ℕ) : ℤ) := by
  obtain ⟨t, ht⟩ := h4
  obtain ⟨s, hs⟩ : (4 : ℤ) ∣ X + 3 * Y := ⟨Y - t, by linarith⟩
  rw [show (X + 3 * Y) / 4 = s by rw [hs]; exact Int.mul_ediv_cancel_left _ (by decide),
    show (Y - X) / 4 = t by rw [ht]; exact Int.mul_ediv_cancel_left _ (by decide)]
  have h16 : 16 * (s ^ 2 + 3 * t ^ 2) = 4 * (X ^ 2 + 3 * Y ^ 2) := by
    have hs' : 4 * s = X + 3 * Y := hs.symm
    have ht' : 4 * t = Y - X := ht.symm
    calc 16 * (s ^ 2 + 3 * t ^ 2) = (4 * s) ^ 2 + 3 * (4 * t) ^ 2 := by ring
      _ = (X + 3 * Y) ^ 2 + 3 * (Y - X) ^ 2 := by rw [hs', ht']
      _ = 4 * (X ^ 2 + 3 * Y ^ 2) := by ring
  push_cast at hsum ⊢
  linarith

private lemma NStar_one_one_bwd_false_dvd {X Y : ℤ} (hX : Odd X) (hY : Odd Y)
    (h4 : ¬ (4 : ℤ) ∣ Y - X) : (4 : ℤ) ∣ X + Y := by
  obtain ⟨kX, hkX⟩ := hX
  obtain ⟨kY, hkY⟩ := hY
  rcases Int.even_or_odd (kY - kX) with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact absurd ⟨u, by linarith⟩ h4
  · exact ⟨kX + u + 1, by linarith⟩

private lemma NStar_one_one_bwd_false_sum {X Y : ℤ} {n : ℕ}
    (hX : Odd X) (hY : Odd Y) (hsum : X ^ 2 + 3 * Y ^ 2 = ((8 * n + 4 : ℕ) : ℤ))
    (h4 : ¬ (4 : ℤ) ∣ Y - X) :
    ((X - 3 * Y) / 4) ^ 2 + 3 * ((X + Y) / 4) ^ 2 = ((2 * n + 1 : ℕ) : ℤ) := by
  obtain ⟨t, ht⟩ := NStar_one_one_bwd_false_dvd hX hY h4
  obtain ⟨s, hs⟩ : (4 : ℤ) ∣ X - 3 * Y := ⟨t - Y, by linarith⟩
  rw [show (X - 3 * Y) / 4 = s by rw [hs]; exact Int.mul_ediv_cancel_left _ (by decide),
    show (X + Y) / 4 = t by rw [ht]; exact Int.mul_ediv_cancel_left _ (by decide)]
  have h16 : 16 * (s ^ 2 + 3 * t ^ 2) = 4 * (X ^ 2 + 3 * Y ^ 2) := by
    have hs' : 4 * s = X - 3 * Y := hs.symm
    have ht' : 4 * t = X + Y := ht.symm
    calc 16 * (s ^ 2 + 3 * t ^ 2) = (4 * s) ^ 2 + 3 * (4 * t) ^ 2 := by ring
      _ = (X - 3 * Y) ^ 2 + 3 * (X + Y) ^ 2 := by rw [hs', ht']
      _ = 4 * (X ^ 2 + 3 * Y ^ 2) := by ring
  push_cast at hsum ⊢
  linarith

private abbrev Rep11 (m : ℕ) :=
  { p : (Fin 1 → ℤ) × (Fin 1 → ℤ) // ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) }

private abbrev OddRep11 (m : ℕ) :=
  { p : (Fin 1 → ℤ) × (Fin 1 → ℤ) //
      (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) }

private def NStar_one_one_fwd {n : ℕ} (bp : Bool × Rep11 (2 * n + 1)) : OddRep11 (8 * n + 4) :=
  let x := bp.2.1.1 0
  let y := bp.2.1.2 0
  have hsum : x ^ 2 + 3 * y ^ 2 = ((2 * n + 1 : ℕ) : ℤ) := by
    simpa [Fin.sum_univ_one] using bp.2.2
  ⟨(fun _ ↦ if bp.1 then x - 3 * y else x + 3 * y, fun _ ↦ if bp.1 then x + y else y - x),
    fun _ ↦ (NStar_one_one_fwd_odd hsum bp.1).1,
    fun _ ↦ (NStar_one_one_fwd_odd hsum bp.1).2,
    by simpa [Fin.sum_univ_one] using NStar_one_one_fwd_sum hsum bp.1⟩

private def NStar_one_one_bwd {n : ℕ} (q : OddRep11 (8 * n + 4)) :
    Bool × Rep11 (2 * n + 1) :=
  if h4 : (4 : ℤ) ∣ q.1.2 0 - q.1.1 0 then
    (true, ⟨(fun _ ↦ (q.1.1 0 + 3 * q.1.2 0) / 4, fun _ ↦ (q.1.2 0 - q.1.1 0) / 4), by
      have hsum : q.1.1 0 ^ 2 + 3 * q.1.2 0 ^ 2 = ((8 * n + 4 : ℕ) : ℤ) := by
        simpa [Fin.sum_univ_one] using q.2.2.2
      simpa [Fin.sum_univ_one] using NStar_one_one_bwd_true_sum hsum h4⟩)
  else
    (false, ⟨(fun _ ↦ (q.1.1 0 - 3 * q.1.2 0) / 4, fun _ ↦ (q.1.1 0 + q.1.2 0) / 4), by
      have hsum : q.1.1 0 ^ 2 + 3 * q.1.2 0 ^ 2 = ((8 * n + 4 : ℕ) : ℤ) := by
        simpa [Fin.sum_univ_one] using q.2.2.2
      simpa [Fin.sum_univ_one] using NStar_one_one_bwd_false_sum (q.2.1 0) (q.2.2.1 0) hsum h4⟩)

private lemma NStar_one_one_bwd_pos {n : ℕ} (q : OddRep11 (8 * n + 4))
    (h4 : (4 : ℤ) ∣ q.1.2 0 - q.1.1 0) :
    (NStar_one_one_bwd q).1 = true ∧
      (NStar_one_one_bwd q).2.1.1 0 = (q.1.1 0 + 3 * q.1.2 0) / 4 ∧
      (NStar_one_one_bwd q).2.1.2 0 = (q.1.2 0 - q.1.1 0) / 4 := by
  simp only [NStar_one_one_bwd, dite_eq_left h4, and_self]

private lemma NStar_one_one_bwd_neg {n : ℕ} (q : OddRep11 (8 * n + 4))
    (h4 : ¬ (4 : ℤ) ∣ q.1.2 0 - q.1.1 0) :
    (NStar_one_one_bwd q).1 = false ∧
      (NStar_one_one_bwd q).2.1.1 0 = (q.1.1 0 - 3 * q.1.2 0) / 4 ∧
      (NStar_one_one_bwd q).2.1.2 0 = (q.1.1 0 + q.1.2 0) / 4 := by
  simp only [NStar_one_one_bwd, dite_eq_right h4, and_self]

private lemma NStar_one_one_left_inv {n : ℕ} (bp : Bool × Rep11 (2 * n + 1)) :
    NStar_one_one_bwd (NStar_one_one_fwd bp) = bp := by
  rcases bp with ⟨b, ⟨⟨x, y⟩, hsum⟩⟩
  have hsum0 : x 0 ^ 2 + 3 * y 0 ^ 2 = ((2 * n + 1 : ℕ) : ℤ) := by
    simpa [Fin.sum_univ_one] using hsum
  cases b
  · have hfwd1 : (NStar_one_one_fwd (false, ⟨(x, y), hsum⟩)).1.1 0 = x 0 + 3 * y 0 := by
      simp [NStar_one_one_fwd]
    have hfwd2 : (NStar_one_one_fwd (false, ⟨(x, y), hsum⟩)).1.2 0 = y 0 - x 0 := by
      simp [NStar_one_one_fwd]
    have hnot4 : ¬ (4 : ℤ) ∣ (NStar_one_one_fwd (false, ⟨(x, y), hsum⟩)).1.2 0 -
        (NStar_one_one_fwd (false, ⟨(x, y), hsum⟩)).1.1 0 := by
      rw [hfwd1, hfwd2]
      rintro ⟨k, hk⟩
      have hsq : x 0 ^ 2 + 3 * y 0 ^ 2 = 4 * (k ^ 2 + k * y 0 + y 0 ^ 2) := by
        have hx : x 0 = -2 * k - y 0 := by omega
        rw [hx]; ring
      push_cast at hsum0
      omega
    obtain ⟨hb, hx0, hy0⟩ := NStar_one_one_bwd_neg (NStar_one_one_fwd (false, ⟨(x, y), hsum⟩)) hnot4
    rw [hfwd1, hfwd2] at hx0 hy0
    refine Prod.ext hb (Subtype.ext (Prod.ext ?_ ?_)) <;> ext i
    · rw [Fin.eq_zero i, hx0]
      rw [show x 0 + 3 * y 0 - 3 * (y 0 - x 0) = 4 * x 0 by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    · rw [Fin.eq_zero i, hy0]
      rw [show x 0 + 3 * y 0 + (y 0 - x 0) = 4 * y 0 by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
  · have hfwd1 : (NStar_one_one_fwd (true, ⟨(x, y), hsum⟩)).1.1 0 = x 0 - 3 * y 0 := by
      simp [NStar_one_one_fwd]
    have hfwd2 : (NStar_one_one_fwd (true, ⟨(x, y), hsum⟩)).1.2 0 = x 0 + y 0 := by
      simp [NStar_one_one_fwd]
    have hd4 : (4 : ℤ) ∣ (NStar_one_one_fwd (true, ⟨(x, y), hsum⟩)).1.2 0 -
        (NStar_one_one_fwd (true, ⟨(x, y), hsum⟩)).1.1 0 := by
      rw [hfwd1, hfwd2]
      exact ⟨y 0, by ring⟩
    obtain ⟨hb, hx0, hy0⟩ := NStar_one_one_bwd_pos (NStar_one_one_fwd (true, ⟨(x, y), hsum⟩)) hd4
    rw [hfwd1, hfwd2] at hx0 hy0
    refine Prod.ext hb (Subtype.ext (Prod.ext ?_ ?_)) <;> ext i
    · rw [Fin.eq_zero i, hx0]
      rw [show x 0 - 3 * y 0 + 3 * (x 0 + y 0) = 4 * x 0 by ring,
        Int.mul_ediv_cancel_left _ (by decide)]
    · rw [Fin.eq_zero i, hy0]
      rw [show x 0 + y 0 - (x 0 - 3 * y 0) = 4 * y 0 by ring,
        Int.mul_ediv_cancel_left _ (by decide)]

private lemma NStar_one_one_right_inv {n : ℕ} (q : OddRep11 (8 * n + 4)) :
    NStar_one_one_fwd (NStar_one_one_bwd q) = q := by
  by_cases h4 : (4 : ℤ) ∣ q.1.2 0 - q.1.1 0
  · obtain ⟨t, ht⟩ := h4
    have h4' : (4 : ℤ) ∣ q.1.2 0 - q.1.1 0 := ⟨t, ht⟩
    obtain ⟨s, hs⟩ : (4 : ℤ) ∣ q.1.1 0 + 3 * q.1.2 0 := ⟨q.1.2 0 - t, by linarith⟩
    obtain ⟨hb, hx0, hy0⟩ := NStar_one_one_bwd_pos q h4'
    have hd1 : (NStar_one_one_bwd q).2.1.1 0 = s := by
      rw [hx0, hs]; exact Int.mul_ediv_cancel_left _ (by decide)
    have hd2 : (NStar_one_one_bwd q).2.1.2 0 = t := by
      rw [hy0, ht]; exact Int.mul_ediv_cancel_left _ (by decide)
    refine Subtype.ext (Prod.ext ?_ ?_) <;> ext i
    · rw [Fin.eq_zero i]
      change (if (NStar_one_one_bwd q).1 then
          (NStar_one_one_bwd q).2.1.1 0 - 3 * (NStar_one_one_bwd q).2.1.2 0
        else (NStar_one_one_bwd q).2.1.1 0 + 3 * (NStar_one_one_bwd q).2.1.2 0) = q.1.1 0
      rw [hb, hd1, hd2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      linarith
    · rw [Fin.eq_zero i]
      change (if (NStar_one_one_bwd q).1 then
          (NStar_one_one_bwd q).2.1.1 0 + (NStar_one_one_bwd q).2.1.2 0
        else (NStar_one_one_bwd q).2.1.2 0 - (NStar_one_one_bwd q).2.1.1 0) = q.1.2 0
      rw [hb, hd1, hd2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      linarith
  · obtain ⟨t, ht⟩ := NStar_one_one_bwd_false_dvd (q.2.1 0) (q.2.2.1 0) h4
    obtain ⟨s, hs⟩ : (4 : ℤ) ∣ q.1.1 0 - 3 * q.1.2 0 := ⟨t - q.1.2 0, by linarith⟩
    obtain ⟨hb, hx0, hy0⟩ := NStar_one_one_bwd_neg q h4
    have hd1 : (NStar_one_one_bwd q).2.1.1 0 = s := by
      rw [hx0, hs]; exact Int.mul_ediv_cancel_left _ (by decide)
    have hd2 : (NStar_one_one_bwd q).2.1.2 0 = t := by
      rw [hy0, ht]; exact Int.mul_ediv_cancel_left _ (by decide)
    refine Subtype.ext (Prod.ext ?_ ?_) <;> ext i
    · rw [Fin.eq_zero i]
      change (if (NStar_one_one_bwd q).1 then
          (NStar_one_one_bwd q).2.1.1 0 - 3 * (NStar_one_one_bwd q).2.1.2 0
        else (NStar_one_one_bwd q).2.1.1 0 + 3 * (NStar_one_one_bwd q).2.1.2 0) = q.1.1 0
      rw [hb, hd1, hd2, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true]
      linarith
    · rw [Fin.eq_zero i]
      change (if (NStar_one_one_bwd q).1 then
          (NStar_one_one_bwd q).2.1.1 0 + (NStar_one_one_bwd q).2.1.2 0
        else (NStar_one_one_bwd q).2.1.2 0 - (NStar_one_one_bwd q).2.1.1 0) = q.1.2 0
      rw [hb, hd1, hd2, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true]
      linarith

private lemma NStar_one_one_eq_two_mul_N (n : ℕ) :
    NStar 1 1 (8 * n + 4) = 2 * N 1 1 (2 * n + 1) := by
  rw [NStar_def, N_def]
  have htwo : 2 * Nat.card (Rep11 (2 * n + 1)) = Nat.card (Bool × Rep11 (2 * n + 1)) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rw [htwo]
  symm
  exact Nat.card_congr
    { toFun := NStar_one_one_fwd
      invFun := NStar_one_one_bwd
      left_inv := NStar_one_one_left_inv
      right_inv := NStar_one_one_right_inv }

/-- For all `n : ℕ`, `N*(1, 1; 8n + 4) = (2 / 3) N(1, 1; 8n + 4)`. -/
theorem NStar_one_one_eq_two_thirds_N (n : ℕ) :
    (NStar 1 1 (8 * n + 4) : ℚ) = (2 / 3 : ℚ) * (N 1 1 (8 * n + 4) : ℚ) := by
  have htilde : NStar 1 1 (8 * n + 4) = NTilde 1 1 (8 * n + 4) := by
    simpa only [show 8 * n + 1 + 3 * 1 = 8 * n + 4 by ring] using
      lemma_identities_ii (a := 1) (b := 1) rfl n
  have hsub := NTilde_eight_mul_add 1 1 n (by decide : 4 ∣ 1 + 3 * 1)
  have hle : N 1 1 (2 * n + 1) ≤ N 1 1 (8 * n + 4) := by
    simpa [show (8 * n + 4) / 4 = 2 * n + 1 by omega] using
      N_div_four_le 1 1 (n := 8 * n + 4) ⟨2 * n + 1, by ring⟩
  have hsub' : NTilde 1 1 (8 * n + 4) = N 1 1 (8 * n + 4) - N 1 1 (2 * n + 1) := by
    simpa only [show 8 * n + 1 + 3 * 1 = 8 * n + 4 by ring,
      show (1 + 3 * 1) / 4 = 1 by decide] using hsub
  have htwo := NStar_one_one_eq_two_mul_N n
  have hN : N 1 1 (8 * n + 4) = 3 * N 1 1 (2 * n + 1) := by omega
  rw [htwo, hN]
  push_cast
  ring

/-! ### Finite-support representation witnesses and modular tail vanishing -/

private lemma sum_sq_padVec {k' k : ℕ} (hk : k' ≤ k) (v : Fin k' → ℤ) :
    ∑ i : Fin k, (if hi : (i : ℕ) < k' then v ⟨i, hi⟩ else 0) ^ 2 = ∑ j : Fin k', v j ^ 2 := by
  calc ∑ i : Fin k, (if hi : (i : ℕ) < k' then v ⟨i, hi⟩ else 0) ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) < k'),
          (if hi : (i : ℕ) < k' then v ⟨i, hi⟩ else 0) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hni : ¬ (i : ℕ) < k' := fun h ↦ hi ⟨Finset.mem_univ _, h⟩
        simp [hni]
    _ = ∑ j : Fin k', v j ^ 2 := by
        symm
        refine Finset.sum_bij (fun j _ ↦ Fin.castLE hk j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.castLE_inj.mp h
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i, hlt⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          simp [j.isLt]

private lemma N_pos_of_witness {a' a b' b m : ℕ} (ha : a' ≤ a) (hb : b' ≤ b)
    (x : Fin a' → ℤ) (y : Fin b' → ℤ)
    (hsum : ∑ i, x i ^ 2 + 3 * ∑ j, y j ^ 2 = (m : ℤ)) : 0 < N a b m := by
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) } := finite_N_set a b m
  rw [N_def]
  refine Nat.card_pos_iff.mpr ⟨⟨⟨(fun i ↦ if hi : (i : ℕ) < a' then x ⟨i, hi⟩ else 0,
      fun j ↦ if hj : (j : ℕ) < b' then y ⟨j, hj⟩ else 0), ?_⟩⟩, inferInstance⟩
  dsimp only
  rw [sum_sq_padVec ha x, sum_sq_padVec hb y, hsum]

private lemma NTilde_pos_of_witness {a' a b' b m : ℕ} (ha : a' ≤ a) (hb : b' ≤ b)
    (x : Fin a' → ℤ) (y : Fin b' → ℤ)
    (hodd : (∃ i, Odd (x i)) ∨ (∃ j, Odd (y j)))
    (hsum : ∑ i, x i ^ 2 + 3 * ∑ j, y j ^ 2 = (m : ℤ)) : 0 < NTilde a b m := by
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ((∃ i, Odd (p.1 i)) ∨ (∃ j, Odd (p.2 j))) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (m : ℤ) } := finite_NTilde_set a b m
  rw [NTilde_def]
  refine Nat.card_pos_iff.mpr ⟨⟨⟨(fun i ↦ if hi : (i : ℕ) < a' then x ⟨i, hi⟩ else 0,
      fun j ↦ if hj : (j : ℕ) < b' then y ⟨j, hj⟩ else 0), ?_, ?_⟩⟩, inferInstance⟩
  · dsimp only
    rcases hodd with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨Fin.castLE ha i, ?_⟩
      simp [i.isLt, hi]
    · refine Or.inr ⟨Fin.castLE hb j, ?_⟩
      simp [j.isLt, hj]
  · dsimp only
    rw [sum_sq_padVec ha x, sum_sq_padVec hb y, hsum]

private lemma N_lt_eq_zero_of_exists_rat_mul {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b))
    (h : ∃ C : ℚ, ∀ n : ℕ,
      (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (N a b (8 * n + a + 3 * b) : ℚ))
    {m : ℕ} (hm_lt : m < a + 3 * b) (hm_mod : m ≡ a + 3 * b [MOD 8]) : N a b m = 0 := by
  obtain ⟨C, hC⟩ := h
  have hC_ne : C ≠ 0 := by
    intro hC0
    have h0 := hC 0
    rw [hC0, zero_mul] at h0
    simp only [mul_zero, zero_add] at h0
    have hpos : (0 : ℚ) < NStar a b (a + 3 * b) := Nat.cast_pos.mpr (NStar_add_pos a b)
    linarith
  obtain ⟨hk_pos, -, hsum_star⟩ := prop_gen_i hab_pos hab
  obtain ⟨-, -, hsum_N⟩ := prop_gen_ii hab_pos hab
  let F : ModularForm ((Gamma1 768).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
    (fNStarModForm a b hab).restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 48 ∣ 768)) -
      (C : ℂ) • fNModForm a b hab
  let coeff : ℕ → ℂ := fun j ↦ if j ≡ a + 3 * b [MOD 8] then -(C : ℂ) * (N a b j : ℂ) else 0
  have hF_sum (z : ℍ) :
      F z = ∑ j ∈ Finset.range (a + 3 * b), coeff j * Function.Periodic.qParam 1 (z : ℂ) ^ j := by
    have hs1 := hsum_star z
    have hs2 := (hsum_N z).const_smul (C : ℂ)
    have hcongr : (fun n : ℕ ↦ (NStar a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b)) =
        fun n : ℕ ↦ (C : ℂ) • ((N a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b)) := by
      ext n
      have hCn := congrArg (Rat.cast : ℚ → ℂ) (hC n)
      push_cast at hCn
      simp [smul_eq_mul, hCn, mul_assoc]
    rw [← hcongr] at hs2
    have heq := hs1.unique hs2
    have hFz : F z = fNStarModForm a b hab z - (C : ℂ) * fNModForm a b hab z := by
      simp [F, ModularForm.coe_restrict, smul_eq_mul]
    have hfilt : ∑ j ∈ (Finset.range (a + 3 * b)).filter (fun j ↦ j ≡ a + 3 * b [MOD 8]),
          (N a b j : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ j =
        ∑ j ∈ Finset.range (a + 3 * b),
          (if j ≡ a + 3 * b [MOD 8] then (N a b j : ℂ) else 0) *
            Function.Periodic.qParam 1 (z : ℂ) ^ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hsum_neg : (C : ℂ) • (fNModForm a b hab z -
          ∑ m ∈ (Finset.range (a + 3 * b)).filter (fun m ↦ m ≡ a + 3 * b [MOD 8]),
            (N a b m : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ m) =
        (C : ℂ) * fNModForm a b hab z +
          ∑ j ∈ Finset.range (a + 3 * b), coeff j * Function.Periodic.qParam 1 (z : ℂ) ^ j := by
      rw [smul_eq_mul, mul_sub, hfilt, Finset.mul_sum]
      have hneg : -(∑ j ∈ Finset.range (a + 3 * b), (C : ℂ) *
            ((if j ≡ a + 3 * b [MOD 8] then (N a b j : ℂ) else 0) *
              Function.Periodic.qParam 1 (z : ℂ) ^ j)) =
          ∑ j ∈ Finset.range (a + 3 * b), coeff j * Function.Periodic.qParam 1 (z : ℂ) ^ j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [coeff]
        split_ifs <;> ring
      rw [sub_eq_add_neg, hneg]
    rw [heq, hsum_neg] at hFz
    change F z = _
    rw [hFz]
    ring
  have ⟨_, hcoeff_zero⟩ := eq_zero_of_eq_finset_sum_qParam (by omega : 1 ≤ (a + b : ℤ) / 2)
    F coeff hF_sum
  have hm0 := hcoeff_zero m hm_lt
  dsimp [coeff] at hm0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mod h] at hm0
  have hC_neC : -(C : ℂ) ≠ 0 := neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hC_ne)
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_left hC_neC)

private lemma NTilde_lt_eq_zero_of_exists_rat_mul {a b : ℕ} (hab_pos : 0 < a + b)
    (hab : Even (a + b))
    (h : ∃ C : ℚ, ∀ n : ℕ,
      (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (NTilde a b (8 * n + a + 3 * b) : ℚ))
    {m : ℕ} (hm_lt : m < a + 3 * b) (hm_mod : m ≡ a + 3 * b [MOD 8]) : NTilde a b m = 0 := by
  obtain ⟨C, hC⟩ := h
  have hC_ne : C ≠ 0 := by
    intro hC0
    have h0 := hC 0
    rw [hC0, zero_mul] at h0
    simp only [mul_zero, zero_add] at h0
    have hpos : (0 : ℚ) < NStar a b (a + 3 * b) := Nat.cast_pos.mpr (NStar_add_pos a b)
    linarith
  obtain ⟨hk_pos, -, hsum_star⟩ := prop_gen_i hab_pos hab
  obtain ⟨-, -, hsum_NT⟩ := prop_gen_iii hab_pos hab
  let F : ModularForm ((Gamma1 3072).map (mapGL ℝ)) ((a + b : ℤ) / 2) :=
    (fNStarModForm a b hab).restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 48 ∣ 3072)) -
      (C : ℂ) • fNTildeModForm a b hab
  let coeff : ℕ → ℂ := fun j ↦ if j ≡ a + 3 * b [MOD 8] then -(C : ℂ) * (NTilde a b j : ℂ) else 0
  have hF_sum (z : ℍ) :
      F z = ∑ j ∈ Finset.range (a + 3 * b), coeff j * Function.Periodic.qParam 1 (z : ℂ) ^ j := by
    have hs1 := hsum_star z
    have hs2 := (hsum_NT z).const_smul (C : ℂ)
    have hcongr : (fun n : ℕ ↦ (NStar a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b)) =
        fun n : ℕ ↦ (C : ℂ) • ((NTilde a b (8 * n + a + 3 * b) : ℂ) *
          Function.Periodic.qParam 1 (z : ℂ) ^ (8 * n + a + 3 * b)) := by
      ext n
      have hCn := congrArg (Rat.cast : ℚ → ℂ) (hC n)
      push_cast at hCn
      simp [smul_eq_mul, hCn, mul_assoc]
    rw [← hcongr] at hs2
    have heq := hs1.unique hs2
    have hFz : F z = fNStarModForm a b hab z - (C : ℂ) * fNTildeModForm a b hab z := by
      simp [F, ModularForm.coe_restrict, smul_eq_mul]
    have hfilt : ∑ j ∈ (Finset.range (a + 3 * b)).filter (fun j ↦ j ≡ a + 3 * b [MOD 8]),
          (NTilde a b j : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ j =
        ∑ j ∈ Finset.range (a + 3 * b),
          (if j ≡ a + 3 * b [MOD 8] then (NTilde a b j : ℂ) else 0) *
            Function.Periodic.qParam 1 (z : ℂ) ^ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have hsum_neg : (C : ℂ) • (fNTildeModForm a b hab z -
          ∑ m ∈ (Finset.range (a + 3 * b)).filter (fun m ↦ m ≡ a + 3 * b [MOD 8]),
            (NTilde a b m : ℂ) * Function.Periodic.qParam 1 (z : ℂ) ^ m) =
        (C : ℂ) * fNTildeModForm a b hab z +
          ∑ j ∈ Finset.range (a + 3 * b), coeff j * Function.Periodic.qParam 1 (z : ℂ) ^ j := by
      rw [smul_eq_mul, mul_sub, hfilt, Finset.mul_sum]
      have hneg : -(∑ j ∈ Finset.range (a + 3 * b), (C : ℂ) *
            ((if j ≡ a + 3 * b [MOD 8] then (NTilde a b j : ℂ) else 0) *
              Function.Periodic.qParam 1 (z : ℂ) ^ j)) =
          ∑ j ∈ Finset.range (a + 3 * b), coeff j * Function.Periodic.qParam 1 (z : ℂ) ^ j := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [coeff]
        split_ifs <;> ring
      rw [sub_eq_add_neg, hneg]
    rw [heq, hsum_neg] at hFz
    change F z = _
    rw [hFz]
    ring
  have ⟨_, hcoeff_zero⟩ := eq_zero_of_eq_finset_sum_qParam (by omega : 1 ≤ (a + b : ℤ) / 2)
    F coeff hF_sum
  have hm0 := hcoeff_zero m hm_lt
  dsimp [coeff] at hm0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mod h] at hm0
  have hC_neC : -(C : ℂ) ≠ 0 := neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hC_ne)
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_left hC_neC)

/-! ### Classification at `b = 0` and necessity of `(a, b) ∈ S` and `(a, b) ∈ \widetilde{S}` -/

/-- If `a ≥ 2` is even and `N*(a, 0; 8n + a) = C · N(a, 0; 8n + a)` holds for all `n : ℕ` with a
rational constant `C`, then `a ∈ {2, 4, 6}`. -/
theorem lemma_eight_i {a : ℕ} (ha : 2 ≤ a) (heven : Even a)
    (h : ∃ C : ℚ, ∀ n : ℕ, (NStar a 0 (8 * n + a) : ℚ) = C * (N a 0 (8 * n + a) : ℚ)) :
    a = 2 ∨ a = 4 ∨ a = 6 := by
  by_contra hnot
  obtain ⟨u, hu⟩ := heven
  have ha8 : 8 ≤ a := by omega
  have h' : ∃ C : ℚ, ∀ n : ℕ,
      (NStar a 0 (8 * n + a + 3 * 0) : ℚ) = C * (N a 0 (8 * n + a + 3 * 0) : ℚ) := by
    simpa using h
  have hab : Even (a + 0) := ⟨u, by omega⟩
  have hs0 := N_lt_eq_zero_of_exists_rat_mul (a := a) (b := 0) (by omega) hab h'
    (m := a % 8) (by omega) (by simpa using Nat.mod_modEq a 8)
  have hs_cases : a % 8 = 0 ∨ a % 8 = 2 ∨ a % 8 = 4 ∨ a % 8 = 6 := by omega
  rcases hs_cases with hs | hs | hs | hs <;> rw [hs] at hs0
  · exact (N_pos_of_witness (Nat.zero_le a) (Nat.zero_le 0) (a' := 0) (b' := 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (by simp)).ne' hs0
  · exact (N_pos_of_witness (by omega : 2 ≤ a) (Nat.zero_le 0) (b' := 0)
      (fun _ ↦ 1) (fun _ ↦ 0) (by simp)).ne' hs0
  · exact (N_pos_of_witness (by omega : 1 ≤ a) (Nat.zero_le 0) (b' := 0)
      (fun _ ↦ 2) (fun _ ↦ 0) (by simp)).ne' hs0
  · exact (N_pos_of_witness (by omega : 3 ≤ a) (Nat.zero_le 0) (b' := 0)
      ![2, 1, 1] (fun _ ↦ 0) (by simp [Fin.sum_univ_three])).ne' hs0

/-- If `a ≥ 4` is divisible by `4` and `N*(a, 0; 8n + a) = C · \widetilde{N}(a, 0; 8n + a)` holds
for all `n : ℕ` with a rational constant `C`, then `a ∈ {4, 8}`. -/
theorem lemma_eight_ii {a : ℕ} (ha : 4 ≤ a) (h4 : 4 ∣ a)
    (h : ∃ C : ℚ, ∀ n : ℕ, (NStar a 0 (8 * n + a) : ℚ) = C * (NTilde a 0 (8 * n + a) : ℚ)) :
    a = 4 ∨ a = 8 := by
  by_contra hnot
  have ha12 : 12 ≤ a := by omega
  have h' : ∃ C : ℚ, ∀ n : ℕ,
      (NStar a 0 (8 * n + a + 3 * 0) : ℚ) = C * (NTilde a 0 (8 * n + a + 3 * 0) : ℚ) := by
    simpa using h
  have hab : Even (a + 0) := ⟨a / 2, by omega⟩
  have hs_cases : a % 8 = 4 ∨ a % 8 = 0 := by omega
  rcases hs_cases with hs | hs
  · have h0 := NTilde_lt_eq_zero_of_exists_rat_mul (a := a) (b := 0) (by omega) hab h'
      (m := 4) (by omega) (by rw [Nat.ModEq]; omega)
    have hpos := NTilde_pos_of_witness (a' := 4) (b' := 0) (m := 4) (by omega : 4 ≤ a)
      (Nat.zero_le 0) (fun _ : Fin 4 ↦ (1 : ℤ)) (fun _ ↦ 0) (Or.inl ⟨0, odd_one⟩) (by simp)
    exact hpos.ne' h0
  · have h0 := NTilde_lt_eq_zero_of_exists_rat_mul (a := a) (b := 0) (by omega) hab h'
      (m := 8) (by omega) (by rw [Nat.ModEq]; omega)
    have hpos := NTilde_pos_of_witness (a' := 8) (b' := 0) (m := 8) (by omega : 8 ≤ a)
      (Nat.zero_le 0) (fun _ : Fin 8 ↦ (1 : ℤ)) (fun _ ↦ 0) (Or.inl ⟨0, odd_one⟩) (by simp)
    exact hpos.ne' h0

/-- For `a, b : ℕ` with `0 < a + b` and `a + b` even, if `N*(a, b; 8n + a + 3b)` is a rational
multiple of `N(a, b; 8n + a + 3b)` for all `n : ℕ`, then `(a, b) ∈ S`. -/
theorem mem_S_of_exists_rat_mul_N {a b : ℕ} (hab_pos : 0 < a + b) (hab : Even (a + b))
    (h : ∃ C : ℚ, ∀ n : ℕ,
      (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (N a b (8 * n + a + 3 * b) : ℚ)) :
    (a, b) ∈ S := by
  by_contra hnotS
  have hnotS' : (a, b) ∉ ({(0, 2), (0, 4), (0, 6), (1, 1), (1, 3), (2, 0),
      (3, 1), (4, 0), (6, 0)} : Finset (ℕ × ℕ)) := by
    simpa only [S_def] using hnotS
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnotS'
  obtain ⟨u, hu⟩ := hab
  have hab' : Even (a + b) := ⟨u, hu⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · obtain ⟨C, hC⟩ := h
    have hb_red : ∃ C' : ℚ, ∀ n₁ : ℕ,
        (NStar b 0 (8 * n₁ + b) : ℚ) = C' * (N b 0 (8 * n₁ + b) : ℚ) := by
      refine ⟨C, fun n₁ ↦ ?_⟩
      have h3 := hC (3 * n₁)
      rw [show 8 * (3 * n₁) + 0 + 3 * b = 3 * (8 * n₁ + b) by ring,
        NStar_zero_left_mul_three, N_zero_left_mul_three] at h3
      exact h3
    have hb_cases := lemma_eight_i (by omega : 2 ≤ b) ⟨u, by omega⟩ hb_red
    rcases hb_cases with rfl | rfl | rfl <;> tauto
  · have h8_le : 8 ≤ a + 3 * b := by
      rcases eq_or_ne b 0 with rfl | hb_ne0
      · have : a ≠ 2 ∧ a ≠ 4 ∧ a ≠ 6 := ⟨fun h ↦ hnotS' (by aesop),
          fun h ↦ hnotS' (by aesop), fun h ↦ hnotS' (by aesop)⟩
        omega
      · rcases eq_or_ne b 1 with rfl | hb_ne1
        · have : a ≠ 1 ∧ a ≠ 3 := ⟨fun h ↦ hnotS' (by aesop), fun h ↦ hnotS' (by aesop)⟩
          omega
        · omega
    have hs_cases : (a + 3 * b) % 8 = 0 ∨ (a + 3 * b) % 8 = 2 ∨
        (a + 3 * b) % 8 = 4 ∨ (a + 3 * b) % 8 = 6 := by omega
    rcases hs_cases with hs | hs | hs | hs
    · have h0 := N_lt_eq_zero_of_exists_rat_mul hab_pos hab' h
        (m := 0) (by omega) (by rw [Nat.ModEq]; omega)
      exact (N_pos_of_witness (Nat.zero_le a) (Nat.zero_le b) (a' := 0) (b' := 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (by simp)).ne' h0
    · rcases eq_or_ne a 1 with rfl | ha_ne1
      · have hb11 : 11 ≤ b := by
          have hb3 : b ≠ 3 := fun h ↦ hnotS' (by aesop)
          have hb1 : b ≠ 1 := fun h ↦ hnotS' (by aesop)
          omega
        have h0 := N_lt_eq_zero_of_exists_rat_mul hab_pos hab' h
          (m := 10) (by omega) (by rw [Nat.ModEq]; omega)
        exact (N_pos_of_witness (le_refl 1) (by omega : 3 ≤ b)
          (fun _ ↦ 1) (fun _ ↦ 1) (by simp)).ne' h0
      · have h0 := N_lt_eq_zero_of_exists_rat_mul hab_pos hab' h
          (m := 2) (by omega) (by rw [Nat.ModEq]; omega)
        exact (N_pos_of_witness (by omega : 2 ≤ a) (Nat.zero_le b) (b' := 0)
          (fun _ ↦ 1) (fun _ ↦ 0) (by simp)).ne' h0
    · have h0 := N_lt_eq_zero_of_exists_rat_mul hab_pos hab' h
        (m := 4) (by omega) (by rw [Nat.ModEq]; omega)
      exact (N_pos_of_witness ha_pos (Nat.zero_le b) (b' := 0)
        (fun _ : Fin 1 ↦ (2 : ℤ)) (fun _ ↦ 0) (by simp)).ne' h0
    · have h0 := N_lt_eq_zero_of_exists_rat_mul hab_pos hab' h
        (m := 6) (by omega) (by rw [Nat.ModEq]; omega)
      have hab6 : 3 ≤ a ∨ 2 ≤ b := by omega
      rcases hab6 with ha3 | hb2
      · exact (N_pos_of_witness ha3 (Nat.zero_le b) (b' := 0)
          ![2, 1, 1] (fun _ ↦ 0) (by simp [Fin.sum_univ_three])).ne' h0
      · exact (N_pos_of_witness (Nat.zero_le a) hb2 (a' := 0)
          (fun _ ↦ 0) (fun _ ↦ 1) (by simp)).ne' h0

/-- For `a, b : ℕ` with `a + b` even and `4 ∣ a + 3b`, if `N*(a, b; 8n + a + 3b)` is a rational
multiple of `\widetilde{N}(a, b; 8n + a + 3b)` for all `n : ℕ`, then `(a, b) ∈ \widetilde{S}`. -/
theorem mem_STilde_of_exists_rat_mul_NTilde {a b : ℕ} (hab : Even (a + b))
    (h4 : 4 ∣ a + 3 * b)
    (h : ∃ C : ℚ, ∀ n : ℕ,
      (NStar a b (8 * n + a + 3 * b) : ℚ) = C * (NTilde a b (8 * n + a + 3 * b) : ℚ)) :
    (a, b) ∈ STilde := by
  by_contra hnotS
  have hnotS' : (a, b) ∉ ({(0, 4), (0, 8), (1, 1), (1, 5), (2, 2), (4, 0),
      (5, 1), (8, 0)} : Finset (ℕ × ℕ)) := by
    simpa only [STilde_def] using hnotS
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnotS'
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
    · obtain ⟨C, hC⟩ := h
      have h0 := hC 0
      have hnt0 : NTilde 0 0 0 = 0 := by
        rw [NTilde_def]
        have hempty : IsEmpty { p : (Fin 0 → ℤ) × (Fin 0 → ℤ) //
            ((∃ i, Odd (p.1 i)) ∨ (∃ j, Odd (p.2 j))) ∧
              ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (0 : ℤ) } :=
          ⟨fun p ↦ p.2.1.elim (fun ⟨i, _⟩ ↦ i.elim0) (fun ⟨j, _⟩ ↦ j.elim0)⟩
        exact Nat.card_of_isEmpty
      simp only [mul_zero, add_zero, hnt0, Nat.cast_zero] at h0
      have hpos : (0 : ℚ) < NStar 0 0 0 := Nat.cast_pos.mpr (NStar_add_pos 0 0)
      linarith
    · obtain ⟨C, hC⟩ := h
      have hb4 : 4 ∣ b := by omega
      have hb_red : ∃ C' : ℚ, ∀ n₁ : ℕ,
          (NStar b 0 (8 * n₁ + b) : ℚ) = C' * (NTilde b 0 (8 * n₁ + b) : ℚ) := by
        refine ⟨C, fun n₁ ↦ ?_⟩
        have h3 := hC (3 * n₁)
        rw [show 8 * (3 * n₁) + 0 + 3 * b = 3 * (8 * n₁ + b) by ring,
          NStar_zero_left_mul_three, NTilde_zero_left_mul_three] at h3
        exact h3
      have hb_cases := lemma_eight_ii (by omega : 4 ≤ b) hb4 hb_red
      rcases hb_cases with rfl | rfl <;> tauto
  · have hab_pos : 0 < a + b := by omega
    have hs_cases : (a + 3 * b) % 8 = 4 ∨ (a + 3 * b) % 8 = 0 := by omega
    rcases hs_cases with hs | hs
    · have h12 : 12 ≤ a + 3 * b := by
        rcases eq_or_ne b 0 with rfl | hb_ne0
        · have : a ≠ 4 := fun h ↦ hnotS' (by aesop)
          omega
        · rcases eq_or_ne b 1 with rfl | hb_ne1
          · have : a ≠ 1 := fun h ↦ hnotS' (by aesop)
            omega
          · omega
      have h0 := NTilde_lt_eq_zero_of_exists_rat_mul hab_pos hab h
        (m := 4) (by omega) (by rw [Nat.ModEq]; omega)
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · have hpos := NTilde_pos_of_witness (a' := 4) (b' := 0) (m := 4) (by omega : 4 ≤ a)
          (le_refl 0) (fun _ : Fin 4 ↦ (1 : ℤ)) (fun _ ↦ 0) (Or.inl ⟨0, odd_one⟩) (by simp)
        exact hpos.ne' h0
      · have hpos := NTilde_pos_of_witness (a' := 1) (b' := 1) (m := 4) ha_pos hb_pos
          (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ (1 : ℤ)) (Or.inl ⟨0, odd_one⟩) (by simp)
        exact hpos.ne' h0
    · have h16 : 16 ≤ a + 3 * b := by
        rcases eq_or_ne b 0 with rfl | hb_ne0
        · have : a ≠ 8 := fun h ↦ hnotS' (by aesop)
          omega
        · rcases eq_or_ne b 1 with rfl | hb_ne1
          · have : a ≠ 5 := fun h ↦ hnotS' (by aesop)
            omega
          · rcases eq_or_ne b 2 with rfl | hb_ne2
            · have : a ≠ 2 := fun h ↦ hnotS' (by aesop)
              omega
            · omega
      rcases eq_or_ne b 0 with rfl | hb_ne0
      · have h0 := NTilde_lt_eq_zero_of_exists_rat_mul hab_pos hab h
          (m := 8) (by omega) (by rw [Nat.ModEq]; omega)
        have hpos := NTilde_pos_of_witness (a' := 8) (b' := 0) (m := 8) (by omega : 8 ≤ a)
          (le_refl 0) (fun _ : Fin 8 ↦ (1 : ℤ)) (fun _ ↦ 0) (Or.inl ⟨0, odd_one⟩) (by simp)
        exact hpos.ne' h0
      · rcases eq_or_ne b 1 with rfl | hb_ne1
        · have h0 := NTilde_lt_eq_zero_of_exists_rat_mul hab_pos hab h
            (m := 8) (by omega) (by rw [Nat.ModEq]; omega)
          have hpos := NTilde_pos_of_witness (a' := 5) (b' := 1) (m := 8) (by omega : 5 ≤ a)
            (le_refl 1) (fun _ : Fin 5 ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ (1 : ℤ))
            (Or.inl ⟨0, odd_one⟩) (by simp)
          exact hpos.ne' h0
        · rcases eq_or_ne a 1 with rfl | ha_ne1
          · have hb13 : 13 ≤ b := by
              have hb5 : b ≠ 5 := fun h ↦ hnotS' (by aesop)
              omega
            have h0 := NTilde_lt_eq_zero_of_exists_rat_mul hab_pos hab h
              (m := 16) (by omega) (by rw [Nat.ModEq]; omega)
            have hpos := NTilde_pos_of_witness (a' := 1) (b' := 5) (m := 16) (le_refl 1)
              (by omega : 5 ≤ b) (fun _ : Fin 1 ↦ (1 : ℤ)) (fun _ : Fin 5 ↦ (1 : ℤ))
              (Or.inl ⟨0, odd_one⟩) (by simp)
            exact hpos.ne' h0
          · have h0 := NTilde_lt_eq_zero_of_exists_rat_mul hab_pos hab h
              (m := 8) (by omega) (by rw [Nat.ModEq]; omega)
            have hpos := NTilde_pos_of_witness (a' := 2) (b' := 2) (m := 8) (by omega : 2 ≤ a)
              (by omega : 2 ≤ b) (fun _ : Fin 2 ↦ (1 : ℤ)) (fun _ : Fin 2 ↦ (1 : ℤ))
              (Or.inl ⟨0, odd_one⟩) (by simp)
            exact hpos.ne' h0

end Papers.arxiv_2107_00787
