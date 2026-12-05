module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.PolyBounds

/-!
# Decay of Two-Point Correlation Functions for the SK Model ($t < \log 2$)

High-temperature $L^{2+\varepsilon}$ correlation decay estimates for the finite-volume
Sherrington–Kirkpatrick (SK) spin-glass model at $0 \le t < \log 2$, together with $L^2$ and $L^4$
moment consequences used in proving the hierarchical and classical TAP equations and overlap
concentration.

## Main declarations

- **Uniform-in-$t$ and fixed-$t$ $L^{2+\varepsilon}$ decay (`lm:L2bndmij`, `eq:L2bnddimjA`)**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skDelta_skMag_rpow_integral_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_rpow_integral_uniform_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_rpow_integral_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_rpow_integral_le_of_hasLaw`.
- **Uniform $L^2$ and $L^4$ correlation decay bounds**:
  `Papers.arxiv_2102_10178.skDelta_skMag_sq_integral_le`,
  `Papers.arxiv_2102_10178.skTwoPt_sq_integral_le`,
  `Papers.arxiv_2102_10178.skDelta_skMag_pow_four_integral_rpow_le`,
  `Papers.arxiv_2102_10178.skTwoPt_pow_four_integral_rpow_le`,
  `Papers.arxiv_2102_10178.skDelta_skMag_pow_four_integral_le`,
  `Papers.arxiv_2102_10178.skTwoPt_pow_four_integral_le`.

## Source correspondence

In `main.tex`:
- Section 3 (`lm:L2bndmij`, lines 367–407):
  `exists_eps_forall_skDelta_skMag_rpow_integral_le`,
  `exists_eps_forall_skTwoPt_rpow_integral_le`,
  `exists_eps_forall_skTwoPt_rpow_integral_le_of_hasLaw`.
- Section 3, Remark 1 & Remark 2 (`eq:L2bnddimjA`, lines 409–420):
  uniformity in $t \in [0, \log 2)$, arbitrary time profiles $s_e \in [0, t]$, and
  removed-spin subsets $B$ in
  `exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le` and
  `exists_eps_forall_skTwoPt_rpow_integral_uniform_le`, plus `L²` and `L⁴` consequences.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset Filter
open scoped Topology

section AlgebraicAndCalculusHelpers

private lemma two_le_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)

private lemma abs_skDelta_skMag_le_one {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) :
    |skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ| ≤ 1 :=
  abs_skDelta_le i τ (abs_skMag_le_one g h (insert i A) B (Function.update τ i true) j)
    (abs_skMag_le_one g h (insert i A) B (Function.update τ i false) j)

private lemma integrable_of_cont_bounded {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma rpow_two_add_le_sq {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε : 0 ≤ ε) :
    x ^ (2 + ε) ≤ x ^ 2 := by
  simpa [Real.rpow_two] using (Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 zero_le_two (by linarith) :
    x ^ (2 + ε) ≤ x ^ (2 : ℝ))

private lemma skZeroRow_of_zero {N : ℕ} (s : SKBond N → ℝ) (hs : ∀ e, s e = 0)
    (w : SKBond N → ℝ) (i : Fin N) : skZeroRow (skScaledMatrix s w) i = skScaledMatrix s w := by
  have hzero : skScaledMatrix s w = 0 := by
    ext x y; rw [skScaledMatrix_def, skSymMatrix_def]; split_ifs <;> simp [hs]
  ext a b; rw [hzero, skZeroRow_def]; split_ifs <;> rfl

private lemma skReducedHam_zeroRow_insert_left {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (σ : Fin N → Bool) :
    skReducedHam (skZeroRow g i) h (insert i A) B (Function.update σ i false) =
      skReducedHam (skZeroRow g i) h (insert i A) B σ := by
  classical
  simp only [skReducedHam_def]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hc : a < b ∧ a ∉ insert i A ∪ B ∧ b ∉ insert i A ∪ B
    · have ha : a ≠ i := by rintro rfl; exact hc.2.1 (mem_union_left B (mem_insert_self a A))
      have hb : b ≠ i := by rintro rfl; exact hc.2.2 (mem_union_left B (mem_insert_self b A))
      rw [ite_eq_left hc, ite_eq_left hc, Function.update_of_ne ha, Function.update_of_ne hb]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∉ insert i A ∪ B
    · have hai : a ≠ i := by rintro rfl; exact ha (mem_union_left B (mem_insert_self a A))
      rw [ite_eq_left ha, ite_eq_left ha, Function.update_of_ne hai]; congr 2
      exact Finset.sum_congr rfl fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hkA
        · simp
        · have hki : k ≠ i := fun he ↦ hiA (he ▸ hkA); rw [Function.update_of_ne hki]
    · rw [ite_eq_right ha, ite_eq_right ha]

private lemma skMag_zeroRow_insert_left_eq {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i j : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (hij : j ≠ i)
    (τ : Fin N → Bool) :
    skDelta i (fun τ' ↦ skMag (skZeroRow g i) h (insert i A) B τ' j) τ = 0 := by
  classical
  let τp := Function.update τ i true; let τm := Function.update τ i false
  have hmem (b₁ b₂ : Bool) {σ : Fin N → Bool}
      (hσ : σ ∈ skConfigSet (insert i A) B (Function.update τ i b₁)) :
      Function.update σ i b₂ ∈ skConfigSet (insert i A) B (Function.update τ i b₂) := by
    rw [mem_skConfigSet] at hσ ⊢
    refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp
      · have hxi : x ≠ i := fun he ↦ hiA (he ▸ hxA)
        simpa [Function.update_of_ne hxi] using hσ.1 x (mem_insert_of_mem hxA)
    · have hxi : x ≠ i := fun he ↦ hiB (he ▸ hxB)
      rw [Function.update_of_ne hxi]; exact hσ.2 x hxB hxA
  have hsum_eq (F : (Fin N → Bool) → ℝ) (hF : ∀ σ, F (Function.update σ i false) = F σ) :
      (∑ σ ∈ skConfigSet (insert i A) B τp, F σ) = ∑ σ ∈ skConfigSet (insert i A) B τm, F σ := by
    refine Finset.sum_bij (fun σ _ ↦ Function.update σ i false) (fun σ hσ ↦ hmem true false hσ)
      (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_)
      (fun σ' hσ' ↦ ⟨Function.update σ' i true, hmem false true hσ', ?_⟩)
      (fun σ _ ↦ (hF σ).symm)
    · have h1 := (mem_skConfigSet (insert i A) B τp _).mp hσ₁ |>.1 i (mem_insert_self i A)
      have h2 := (mem_skConfigSet (insert i A) B τp _).mp hσ₂ |>.1 i (mem_insert_self i A)
      simp only [τp, Function.update_self] at h1 h2; ext x; by_cases hx : x = i
      · subst hx; exact h1.trans h2.symm
      · simpa [Function.update_of_ne hx] using congrFun heq x
    · have hs := (mem_skConfigSet (insert i A) B τm _).mp hσ' |>.1 i (mem_insert_self i A)
      simp only [τm, Function.update_self] at hs; ext x; by_cases hx : x = i <;> simp [hx, hs]
  have hpart : skPartition (skZeroRow g i) h (insert i A) B τp =
      skPartition (skZeroRow g i) h (insert i A) B τm := by
    simp only [skPartition_def]
    exact hsum_eq _ fun σ ↦ by simp only [skWeight_def, skReducedHam_zeroRow_insert_left g h hiA σ]
  have hnum : (∑ σ ∈ skConfigSet (insert i A) B τp,
        skWeight (skZeroRow g i) h (insert i A) B σ * isingSpin (σ j)) =
      ∑ σ ∈ skConfigSet (insert i A) B τm,
        skWeight (skZeroRow g i) h (insert i A) B σ * isingSpin (σ j) :=
    hsum_eq _ fun σ ↦ by
      simp only [skWeight_def, skReducedHam_zeroRow_insert_left g h hiA σ,
        Function.update_of_ne hij]
  rw [skDelta_def]; change (1 / 2 : ℝ) * (skMag (skZeroRow g i) h (insert i A) B τp j -
    skMag (skZeroRow g i) h (insert i A) B τm j) = 0
  simp only [skMag_def, skExpect_def, hnum, hpart, sub_self, mul_zero]

private lemma skMag_bondUpdate_insert_inactive {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hk : k ∈ A ∪ B)
    (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    skMag (skBondUpdate g i k y) h (insert i A) B τ j =
      skMag (skBondUpdate g i k 0) h (insert i A) B τ j := by
  by_cases hkA : k ∈ A
  · rw [skMag_def, skMag_def,
      skExpect_bondUpdate_of_mem_left g h hik (mem_insert_self i A) (mem_insert_of_mem hkA)]
  · have hkB : k ∈ B := (Finset.mem_union.mp hk).resolve_left hkA
    have hkBA : k ∈ B \ insert i A := Finset.mem_sdiff.mpr ⟨hkB, fun hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hkA' <;> [exact hik rfl; exact hkA hkA']⟩
    exact skMag_bondUpdate_of_mem_right g h hik (Or.inr hkBA) τ j y

private lemma hasDerivAt_skPowSurrogate {η : ℝ} (hη : 0 < η) (ε y : ℝ) :
    HasDerivAt (skPowSurrogate η ε) ((2 + ε) * y * (y ^ 2 + η) ^ (ε / 2)) y := by
  have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).add_const η
  refine (hbase.rpow_const (p := 1 + ε / 2) (Or.inl (by positivity))).congr_deriv ?_
  rw [show (1 + ε / 2 : ℝ) - 1 = ε / 2 by ring]; ring

private lemma hasDerivAt_deriv_skPowSurrogate {η : ℝ} (hη : 0 < η) (ε y : ℝ) :
    HasDerivAt (deriv (skPowSurrogate η ε))
      ((2 + ε) * (y ^ 2 + η) ^ (ε / 2) + (2 + ε) * ε * y ^ 2 * (y ^ 2 + η) ^ (ε / 2 - 1)) y := by
  rw [show deriv (skPowSurrogate η ε) = fun t ↦ (2 + ε) * t * (t ^ 2 + η) ^ (ε / 2) from
    funext fun t ↦ (hasDerivAt_skPowSurrogate hη ε t).deriv]
  have hA : HasDerivAt (fun t : ℝ ↦ (2 + ε) * t) (2 + ε) y := by
    simpa using (hasDerivAt_id y).const_mul (2 + ε)
  have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).add_const η
  refine (hA.mul (hbase.rpow_const (p := ε / 2) (Or.inl (by positivity)))).congr_deriv ?_; ring

private lemma abs_deriv_skPowSurrogate_le {η ε : ℝ} (hη : 0 < η) (y : ℝ) :
    |deriv (skPowSurrogate η ε) y| ≤ |2 + ε| * (y ^ 2 + η) ^ ((1 + ε) / 2) := by
  rw [(hasDerivAt_skPowSurrogate hη ε y).deriv, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  have hy : |y| ≤ (y ^ 2 + η) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hη.le)
  calc |2 + ε| * |y| * (y ^ 2 + η) ^ (ε / 2)
      ≤ |2 + ε| * (y ^ 2 + η) ^ (1 / 2 : ℝ) * (y ^ 2 + η) ^ (ε / 2) := by gcongr
    _ = |2 + ε| * (y ^ 2 + η) ^ ((1 + ε) / 2) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring

private lemma deriv_deriv_skPowSurrogate_le {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) (y : ℝ) :
    0 ≤ deriv (deriv (skPowSurrogate η ε)) y ∧
      deriv (deriv (skPowSurrogate η ε)) y ≤ (2 + ε) * (1 + ε) * (y ^ 2 + η) ^ (ε / 2) := by
  rw [(hasDerivAt_deriv_skPowSurrogate hη ε y).deriv]
  have hy_pos : 0 < y ^ 2 + η := by positivity
  refine ⟨by positivity, ?_⟩
  have hx_le : y ^ 2 * (y ^ 2 + η) ^ (ε / 2 - 1) ≤ (y ^ 2 + η) ^ (ε / 2) :=
    (mul_le_mul_of_nonneg_right (by linarith : y ^ 2 ≤ y ^ 2 + η) (by positivity)).trans_eq
      (by nth_rw 1 [← Real.rpow_one (y ^ 2 + η)]; rw [← Real.rpow_add hy_pos]; congr 1; ring)
  calc (2 + ε) * (y ^ 2 + η) ^ (ε / 2) + (2 + ε) * ε * y ^ 2 * (y ^ 2 + η) ^ (ε / 2 - 1)
      = (2 + ε) * (y ^ 2 + η) ^ (ε / 2) + (2 + ε) * ε * (y ^ 2 * (y ^ 2 + η) ^ (ε / 2 - 1)) := by
        ring
    _ ≤ (2 + ε) * (y ^ 2 + η) ^ (ε / 2) + (2 + ε) * ε * (y ^ 2 + η) ^ (ε / 2) := by gcongr
    _ = (2 + ε) * (1 + ε) * (y ^ 2 + η) ^ (ε / 2) := by ring

private lemma young_U_div_N {ε U N c A p q α : ℝ} (hU : 0 < U) (hN : 1 ≤ N)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hA : 0 ≤ A) (hpq : Real.HolderConjugate p q)
    (hp1 : 1 ≤ p) (hq_ge : 1 + ε / 2 ≤ q) (hUp : (U ^ α) ^ p = U ^ (1 + ε / 2)) :
    A * U ^ α / N ≤ (c / p) * U ^ (1 + ε / 2) + ((A / c) ^ q / q) / N ^ (1 + ε / 2) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hq0 : 0 ≤ q := hpq.symm.nonneg
  have hy := Real.young_inequality_of_nonneg (a := c * U ^ α) (b := A / (c * N))
    (mul_nonneg hc0.le (Real.rpow_nonneg hU.le _)) (by positivity) hpq
  have hcp : c ^ p ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hc0.le hc1 zero_le_one hp1
  have hap : (c * U ^ α) ^ p = c ^ p * U ^ (1 + ε / 2) := by
    rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hU.le _), hUp]
  have hbq : (A / (c * N)) ^ q = (A / c) ^ q / N ^ q := by
    rw [show A / (c * N) = (A / c) / N by ring, Real.div_rpow (by positivity) hNpos.le]
  have hNq : N ^ (1 + ε / 2) ≤ N ^ q := Real.rpow_le_rpow_of_exponent_le hN hq_ge
  rw [hap, hbq] at hy
  calc A * U ^ α / N = (c * U ^ α) * (A / (c * N)) := by field_simp [hc0.ne', hNpos.ne']
    _ ≤ (c ^ p * U ^ (1 + ε / 2)) / p + ((A / c) ^ q / N ^ q) / q := hy
    _ ≤ (c * U ^ (1 + ε / 2)) / p + ((A / c) ^ q / N ^ (1 + ε / 2)) / q := by gcongr
    _ = (c / p) * U ^ (1 + ε / 2) + ((A / c) ^ q / q) / N ^ (1 + ε / 2) := by ring

private lemma young_branch_main_le {ε Y m D : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hY : 0 ≤ Y)
    (hm : |m| ≤ 1) :
    (1 + ε / 2) * (1 + ε) * Y ^ (ε / 2) * ((1 - m ^ 2) ^ 2 * D ^ 2) +
      (2 + ε) * Y ^ ((1 + ε) / 2) * (|m| * (1 - m ^ 2) * |D|) ≤
      0.54 * Y ^ (1 + ε / 2) + 1.04 * |D| ^ (2 + ε) := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm]
  have h1m : 0 ≤ 1 - m ^ 2 := sub_nonneg.mpr hm2
  have h1m1 : 1 - m ^ 2 ≤ 1 := by linarith [sq_nonneg m]
  let B : ℝ := (1 - m ^ 2) * |D|
  have hB : 0 ≤ B := mul_nonneg h1m (abs_nonneg D)
  have hB_rpow : B ^ (2 + ε) = (1 - m ^ 2) ^ (2 + ε) * |D| ^ (2 + ε) :=
    Real.mul_rpow h1m (abs_nonneg D)
  have hTerm1 : (1 + ε / 2) * (1 + ε) * Y ^ (ε / 2) * ((1 - m ^ 2) ^ 2 * D ^ 2) ≤
      ε * (1 + ε) / 2 * Y ^ (1 + ε / 2) + (1 + ε) * B ^ (2 + ε) := by
    have hp1 : Real.HolderConjugate ((2 + ε) / ε) ((2 + ε) / 2) :=
      ⟨by rw [inv_one]; field_simp; ring, by positivity, by positivity⟩
    have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hY (ε / 2)) (sq_nonneg B) hp1
    rw [show (Y ^ (ε / 2)) ^ ((2 + ε) / ε) = Y ^ (1 + ε / 2) by
        rw [← Real.rpow_mul hY]; congr 1; field_simp,
      show (B ^ 2) ^ ((2 + ε) / 2) = B ^ (2 + ε) by
        rw [← Real.rpow_two B, ← Real.rpow_mul hB]; congr 1; ring] at hy
    rw [show (1 - m ^ 2) ^ 2 * D ^ 2 = B ^ 2 by dsimp [B]; rw [mul_pow, sq_abs],
      mul_assoc ((1 + ε / 2) * (1 + ε))]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by field_simp)
  let c : ℝ := (√2)⁻¹
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have hc_inv : c⁻¹ = √2 := inv_inv √2
  have hc_sq : c ^ (2 : ℝ) = 1 / 2 := by
    dsimp [c]; rw [Real.rpow_two, inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hTerm2 : (2 + ε) * Y ^ ((1 + ε) / 2) * (|m| * (1 - m ^ 2) * |D|) ≤
      (1 + ε) * c ^ ((2 + ε) / (1 + ε)) * Y ^ (1 + ε / 2) +
        (c⁻¹) ^ (2 + ε) * |m| ^ (2 + ε) * B ^ (2 + ε) := by
    have hp2 : Real.HolderConjugate ((2 + ε) / (1 + ε)) (2 + ε) :=
      ⟨by rw [inv_one]; field_simp; ring, by positivity, by positivity⟩
    have hy := Real.young_inequality_of_nonneg
      (mul_nonneg hc_pos.le (Real.rpow_nonneg hY ((1 + ε) / 2)))
      (mul_nonneg (inv_nonneg.mpr hc_pos.le) (mul_nonneg (abs_nonneg m) hB)) hp2
    rw [show (c * Y ^ ((1 + ε) / 2)) * (c⁻¹ * (|m| * B)) = Y ^ ((1 + ε) / 2) * (|m| * B) by
        field_simp [hc_pos.ne'],
      show (c * Y ^ ((1 + ε) / 2)) ^ ((2 + ε) / (1 + ε)) =
        c ^ ((2 + ε) / (1 + ε)) * Y ^ (1 + ε / 2) by
        rw [Real.mul_rpow hc_pos.le (Real.rpow_nonneg hY _), ← Real.rpow_mul hY]
        congr 2; field_simp,
      show (c⁻¹ * (|m| * B)) ^ (2 + ε) = (c⁻¹) ^ (2 + ε) * (|m| ^ (2 + ε) * B ^ (2 + ε)) by
        rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (mul_nonneg (abs_nonneg m) hB),
          Real.mul_rpow (abs_nonneg m) hB]] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 + ε)
    rw [show (2 + ε) * (Y ^ ((1 + ε) / 2) * (|m| * B)) =
      (2 + ε) * Y ^ ((1 + ε) / 2) * (|m| * (1 - m ^ 2) * |D|) by dsimp [B]; ring] at hmul
    exact hmul.trans_eq (by field_simp)
  have hc_inv_eps : (c⁻¹) ^ ε = (2 : ℝ) ^ (ε / 2) := by
    rw [hc_inv, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have h2pow_le : (2 : ℝ) ^ (ε / 2) ≤ 1.02 := by
    have hle1 : (2 : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (1 / 128 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlt2 : (2 : ℝ) ^ (1 / 128 : ℝ) ≤ (1.02 : ℝ) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 128),
        ← Real.rpow_mul zero_le_two]; norm_num
    exact hle1.trans hlt2
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hc_pow_le : c ^ ((2 + ε) / (1 + ε)) ≤ 0.51 := by
    have hexp_ge : 2 - ε ≤ (2 + ε) / (1 + ε) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ε]
    calc c ^ ((2 + ε) / (1 + ε))
        ≤ c ^ (2 - ε) := Real.rpow_le_rpow_of_exponent_ge' hc_pos.le hc_le (by linarith) hexp_ge
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (ε / 2) := by
          rw [sub_eq_add_neg, Real.rpow_add hc_pos, Real.rpow_neg hc_pos.le,
            ← Real.inv_rpow hc_pos.le, hc_sq, hc_inv_eps]
      _ ≤ (1 / 2 : ℝ) * 1.02 := by gcongr
      _ = 0.51 := by norm_num
  have hY_coeff : ε * (1 + ε) / 2 + (1 + ε) * c ^ ((2 + ε) / (1 + ε)) ≤ 0.54 := by
    have h1 : ε * (1 + ε) / 2 ≤ (1 / 64) * (1 + 1 / 64) / 2 := by gcongr
    have h2 : (1 + ε) * c ^ ((2 + ε) / (1 + ε)) ≤ (1 + 1 / 64) * 0.51 := by gcongr
    linarith only [h1, h2]
  have hc_inv_pow : (c⁻¹) ^ (2 + ε) = 2 * (2 : ℝ) ^ (ε / 2) := by
    rw [Real.rpow_add (by positivity), hc_inv, Real.rpow_two, Real.sq_sqrt zero_le_two,
      ← hc_inv, hc_inv_eps]
  have hm_pow : |m| ^ (2 + ε) ≤ m ^ 2 := by
    simpa [sq_abs] using rpow_two_add_le_sq (abs_nonneg m) hm hε0.le
  have h1m_pow : (1 - m ^ 2) ^ (2 + ε) ≤ (1 - m ^ 2) ^ 2 := rpow_two_add_le_sq h1m h1m1 hε0.le
  have h1m_le1 : (1 - m ^ 2) ^ (2 + ε) ≤ 1 := Real.rpow_le_one h1m h1m1 (by positivity)
  have hpoly_m : (1 + 2 * m ^ 2) * (1 - m ^ 2) ^ 2 ≤ 1 := by
    have hfac : 1 - (1 + 2 * m ^ 2) * (1 - m ^ 2) ^ 2 = m ^ 4 * (3 - 2 * m ^ 2) := by ring
    have hnn : 0 ≤ m ^ 4 * (3 - 2 * m ^ 2) := mul_nonneg (by positivity) (by linarith only [hm2])
    linarith only [hfac, hnn]
  have hD_coeff : (1 + ε + (c⁻¹) ^ (2 + ε) * |m| ^ (2 + ε)) * (1 - m ^ 2) ^ (2 + ε) ≤ 1.04 := by
    calc (1 + ε + (c⁻¹) ^ (2 + ε) * |m| ^ (2 + ε)) * (1 - m ^ 2) ^ (2 + ε)
        = ε * (1 - m ^ 2) ^ (2 + ε) +
            (1 + 2 * (2 : ℝ) ^ (ε / 2) * |m| ^ (2 + ε)) * (1 - m ^ 2) ^ (2 + ε) := by
          rw [hc_inv_pow]; ring
      _ ≤ ε * 1 + ((2 : ℝ) ^ (ε / 2) + 2 * (2 : ℝ) ^ (ε / 2) * m ^ 2) * (1 - m ^ 2) ^ 2 := by
          gcongr
      _ = ε + (2 : ℝ) ^ (ε / 2) * ((1 + 2 * m ^ 2) * (1 - m ^ 2) ^ 2) := by ring
      _ ≤ 1 / 64 + 1.02 * 1 := by gcongr
      _ ≤ 1.04 := by norm_num
  calc (1 + ε / 2) * (1 + ε) * Y ^ (ε / 2) * ((1 - m ^ 2) ^ 2 * D ^ 2) +
        (2 + ε) * Y ^ ((1 + ε) / 2) * (|m| * (1 - m ^ 2) * |D|)
      ≤ (ε * (1 + ε) / 2 * Y ^ (1 + ε / 2) + (1 + ε) * B ^ (2 + ε)) +
          ((1 + ε) * c ^ ((2 + ε) / (1 + ε)) * Y ^ (1 + ε / 2) +
            (c⁻¹) ^ (2 + ε) * |m| ^ (2 + ε) * B ^ (2 + ε)) := add_le_add hTerm1 hTerm2
    _ = (ε * (1 + ε) / 2 + (1 + ε) * c ^ ((2 + ε) / (1 + ε))) * Y ^ (1 + ε / 2) +
          (1 + ε + (c⁻¹) ^ (2 + ε) * |m| ^ (2 + ε)) * (1 - m ^ 2) ^ (2 + ε) *
            |D| ^ (2 + ε) := by rw [hB_rpow]; ring
    _ ≤ 0.54 * Y ^ (1 + ε / 2) + 1.04 * |D| ^ (2 + ε) := by gcongr

end AlgebraicAndCalculusHelpers

section RowInterpolationAndInduction

private lemma deriv_deriv_skPowSurrogate_skDelta_cond {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i k : Fin N}
    (hik : i ≠ k) (hkAB : k ∉ insert i A ∪ B) (τ : Fin N → Bool) (j : Fin N)
    {η ε : ℝ} (hη : 0 < η) :
    deriv (deriv (fun y ↦ skPowSurrogate η ε
        (skDelta i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' j) τ)))
      (g i k) =
      deriv (deriv (skPowSurrogate η ε))
          (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ) *
          (skEps i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ) ^ 2 +
        deriv (skPowSurrogate η ε)
          (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ) *
          (-2 * skDelta i (fun τ' ↦
            skMag g h (insert i A) B τ' k * skTwoPt g h (insert i A) B τ' j k) τ) := by
  let τp := Function.update τ i true; let τm := Function.update τ i false
  let f : ℝ → ℝ := fun y ↦ skDelta i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' j) τ
  let f' : ℝ → ℝ := fun y ↦
    skEps i (fun τ' ↦ skTwoPt (skBondUpdate g i k y) h (insert i A) B τ' j k) τ
  let f'' : ℝ → ℝ := fun y ↦ -2 * skDelta i (fun τ' ↦
    skMag (skBondUpdate g i k y) h (insert i A) B τ' k *
      skTwoPt (skBondUpdate g i k y) h (insert i A) B τ' j k) τ
  have hψ₁ (x : ℝ) : HasDerivAt (skPowSurrogate η ε) (deriv (skPowSurrogate η ε) x) x := by
    rw [(hasDerivAt_skPowSurrogate hη ε x).deriv]; exact hasDerivAt_skPowSurrogate hη ε x
  have hψ₂ (x : ℝ) :
      HasDerivAt (deriv (skPowSurrogate η ε)) (deriv (deriv (skPowSurrogate η ε)) x) x := by
    rw [(hasDerivAt_deriv_skPowSurrogate hη ε x).deriv]
    exact hasDerivAt_deriv_skPowSurrogate hη ε x
  have hf₁ (y : ℝ) : HasDerivAt f (f' y) y := by
    have hp := hasDerivAt_skMag_bondUpdate_cond g h hik (mem_insert_self i A) hkAB τp j y
    have hm := hasDerivAt_skMag_bondUpdate_cond g h hik (mem_insert_self i A) hkAB τm j y
    rw [show isingSpin (τp i) = 1 by simp [τp], one_mul] at hp
    rw [show isingSpin (τm i) = -1 by simp [τm], neg_one_mul] at hm
    simp_rw [f, skDelta_def]
    refine ((hp.sub hm).const_mul (1 / 2 : ℝ)).congr_deriv ?_; simp only [f', skEps_def]; ring
  have hf₂ (y : ℝ) : HasDerivAt f' (f'' y) y := by
    have hp := hasDerivAt_skTwoPt_bondUpdate_cond g h hik (mem_insert_self i A) hkAB τp j k y
    have hm := hasDerivAt_skTwoPt_bondUpdate_cond g h hik (mem_insert_self i A) hkAB τm j k y
    rw [show isingSpin (τp i) = 1 by simp [τp], one_mul, skThreePt_self_snd_thd] at hp
    rw [show isingSpin (τm i) = -1 by simp [τm], neg_one_mul, skThreePt_self_snd_thd] at hm
    simp_rw [f', skEps_def]
    refine ((hp.add hm).const_mul (1 / 2 : ℝ)).congr_deriv ?_; simp only [f'', skDelta_def]; ring
  simpa only [f, f', f'', skBondUpdate_apply_self hsym i k] using
    deriv_deriv_comp_of_hasDerivAt hψ₁ hψ₂ hf₁ hf₂ (g i k)

private lemma diag_branch_bound {N : ℕ} (hN : 1 ≤ (N : ℝ)) {η ε Y dY ddY : ℝ}
    (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (hdY : |dY| ≤ 1) (hddY : |ddY| ≤ 2) :
    (1 / (N : ℝ)) *
        (deriv (deriv (skPowSurrogate η ε)) Y * dY ^ 2 + deriv (skPowSurrogate η ε) Y * ddY) ≤
      2 * (0.01 * skPowSurrogate η ε Y + (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2)) := by
  let U : ℝ := Y ^ 2 + η
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hdd := deriv_deriv_skPowSurrogate_le hη hε0.le Y
  have hd := abs_deriv_skPowSurrogate_le hη (ε := ε) Y
  rw [abs_of_pos (by positivity : 0 < 2 + ε)] at hd
  have hdY2 : dY ^ 2 ≤ 1 := by nlinarith [abs_le.mp hdY]
  have htermA : deriv (deriv (skPowSurrogate η ε)) Y * dY ^ 2 ≤ (2 + ε) * (1 + ε) * U ^ (ε / 2) :=
    (mul_le_mul_of_nonneg_left hdY2 hdd.1).trans (by simpa using hdd.2)
  have htermB : deriv (skPowSurrogate η ε) Y * ddY ≤ 2 * (2 + ε) * U ^ ((1 + ε) / 2) := by
    calc deriv (skPowSurrogate η ε) Y * ddY
        ≤ |deriv (skPowSurrogate η ε) Y * ddY| := le_abs_self _
      _ = |deriv (skPowSurrogate η ε) Y| * |ddY| := abs_mul _ _
      _ ≤ (2 + ε) * U ^ ((1 + ε) / 2) * 2 := mul_le_mul hd hddY (abs_nonneg _) (by positivity)
      _ = 2 * (2 + ε) * U ^ ((1 + ε) / 2) := by ring
  have hY1 : ((1 + ε / 2) * (1 + ε) * U ^ (ε / 2)) / (N : ℝ) ≤
      (1 / 256 : ℝ) * U ^ (1 + ε / 2) + 36 / (N : ℝ) ^ (1 + ε / 2) := by
    have hp1 : Real.HolderConjugate ((2 + ε) / ε) ((2 + ε) / 2) :=
      ⟨by rw [inv_one]; field_simp; ring, by positivity, by positivity⟩
    have hy := young_U_div_N (ε := ε) (α := ε / 2) hU_pos hN (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (by positivity : 0 ≤ (1 + ε / 2) * (1 + ε)) hp1
      (by rw [one_le_div hε0]; linarith) (by linarith)
      (by rw [← Real.rpow_mul hU_pos.le]; congr 1; field_simp)
    have hcU : (1 / 2 : ℝ) / ((2 + ε) / ε) ≤ 1 / 256 := by
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have hcN : (((1 + ε / 2) * (1 + ε)) / (1 / 2 : ℝ)) ^ ((2 + ε) / 2) / ((2 + ε) / 2) ≤ 36 := by
      have h6 : (2 + ε) * (1 + ε) ≤ (6 : ℝ) := by nlinarith
      have hb : ((1 + ε / 2) * (1 + ε) / (1 / 2 : ℝ)) ^ ((2 + ε) / 2) ≤ 36 := by
        calc ((1 + ε / 2) * (1 + ε) / (1 / 2 : ℝ)) ^ ((2 + ε) / 2)
            = ((2 + ε) * (1 + ε)) ^ (1 + ε / 2) := by congr 1 <;> ring
          _ ≤ (6 : ℝ) ^ (1 + ε / 2) := Real.rpow_le_rpow (by nlinarith) h6 (by positivity)
          _ ≤ (6 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 36 := by norm_num
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (hb.trans (le_mul_of_one_le_right (by norm_num) (by linarith)))
    exact hy.trans (add_le_add (mul_le_mul_of_nonneg_right hcU (by positivity))
      (div_le_div_of_nonneg_right hcN (by positivity)))
  have hY2 : ((2 + ε) * U ^ ((1 + ε) / 2)) / (N : ℝ) ≤
      (1 / 1000 : ℝ) * U ^ (1 + ε / 2) + 3000 ^ 3 / (N : ℝ) ^ (1 + ε / 2) := by
    have hp2 : Real.HolderConjugate ((2 + ε) / (1 + ε)) (2 + ε) :=
      ⟨by rw [inv_one]; field_simp; ring, by positivity, by positivity⟩
    have hy := young_U_div_N (ε := ε) (α := (1 + ε) / 2) hU_pos hN
      (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) (by positivity : 0 ≤ 2 + ε) hp2
      (by rw [one_le_div (by positivity)]; linarith) (by linarith)
      (by rw [← Real.rpow_mul hU_pos.le]; congr 1; field_simp)
    have hcU : (1 / 1000 : ℝ) / ((2 + ε) / (1 + ε)) ≤ 1 / 1000 :=
      div_le_self (by norm_num) (by rw [one_le_div (by positivity)]; linarith)
    have hcN : ((2 + ε) / (1 / 1000 : ℝ)) ^ (2 + ε) / (2 + ε) ≤ 3000 ^ 3 := by
      have hb : ((2 + ε) / (1 / 1000 : ℝ)) ^ (2 + ε) ≤ 3000 ^ 3 := by
        calc ((2 + ε) / (1 / 1000 : ℝ)) ^ (2 + ε)
            = (1000 * (2 + ε)) ^ (2 + ε) := by congr 1; ring
          _ ≤ (3000 : ℝ) ^ (2 + ε) :=
              Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          _ ≤ (3000 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3000 ^ 3 := by norm_num
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (hb.trans (le_mul_of_one_le_right (by norm_num) (by linarith)))
    exact hy.trans (add_le_add (mul_le_mul_of_nonneg_right hcU (by positivity))
      (div_le_div_of_nonneg_right hcN (by positivity)))
  have hsum : ((1 + ε / 2) * (1 + ε) * U ^ (ε / 2)) / (N : ℝ) +
      ((2 + ε) * U ^ ((1 + ε) / 2)) / (N : ℝ) ≤
      0.01 * U ^ (1 + ε / 2) + (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2) := by
    have h001 : (1 / 256 : ℝ) + 1 / 1000 ≤ 0.01 := by norm_num
    calc ((1 + ε / 2) * (1 + ε) * U ^ (ε / 2)) / (N : ℝ) +
          ((2 + ε) * U ^ ((1 + ε) / 2)) / (N : ℝ)
        ≤ ((1 / 256 : ℝ) * U ^ (1 + ε / 2) + 36 / (N : ℝ) ^ (1 + ε / 2)) +
            ((1 / 1000 : ℝ) * U ^ (1 + ε / 2) + 3000 ^ 3 / (N : ℝ) ^ (1 + ε / 2)) :=
          add_le_add hY1 hY2
      _ = (1 / 256 + 1 / 1000 : ℝ) * U ^ (1 + ε / 2) +
            (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2) := by ring
      _ ≤ 0.01 * U ^ (1 + ε / 2) + (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2) := by gcongr
  calc (1 / (N : ℝ)) *
        (deriv (deriv (skPowSurrogate η ε)) Y * dY ^ 2 + deriv (skPowSurrogate η ε) Y * ddY)
      ≤ (1 / (N : ℝ)) * ((2 + ε) * (1 + ε) * U ^ (ε / 2) + 2 * (2 + ε) * U ^ ((1 + ε) / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add htermA htermB) (by positivity)
    _ = 2 * (((1 + ε / 2) * (1 + ε) * U ^ (ε / 2)) / (N : ℝ) +
          ((2 + ε) * U ^ ((1 + ε) / 2)) / (N : ℝ)) := by ring
    _ ≤ 2 * (0.01 * skPowSurrogate η ε Y + (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2)) := by
        rw [skPowSurrogate_def]; exact mul_le_mul_of_nonneg_left hsum zero_le_two

private lemma offdiag_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i k j : Fin N}
    (hik : i ≠ k) (hkAB : k ∉ insert i A ∪ B) (τ : Fin N → Bool)
    {η ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    deriv (deriv (fun y ↦ skPowSurrogate η ε
        (skDelta i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' j) τ)))
      (g i k) ≤
      2 * (0.54 * skPowSurrogate η ε
          (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ) +
        0.52 * (skPowSurrogate η ε (skDelta k (fun τ' ↦
            skMag g h (insert k (insert i A)) B τ' j) (Function.update τ i true)) +
          skPowSurrogate η ε (skDelta k (fun τ' ↦
            skMag g h (insert k (insert i A)) B τ' j) (Function.update τ i false)))) := by
  have hkA : k ∉ insert i A := fun hm ↦ hkAB (mem_union_left B hm)
  have hkB : k ∉ B := fun hm ↦ hkAB (mem_union_right (insert i A) hm)
  let τp := Function.update τ i true; let τm := Function.update τ i false
  let Y := skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ
  let mp := skMag g h (insert i A) B τp k; let mm := skMag g h (insert i A) B τm k
  let Dp := skDelta k (fun τ' ↦ skMag g h (insert k (insert i A)) B τ' j) τp
  let Dm := skDelta k (fun τ' ↦ skMag g h (insert k (insert i A)) B τ' j) τm
  let U := Y ^ 2 + η
  have h2p : skTwoPt g h (insert i A) B τp j k = (1 - mp ^ 2) * Dp := by
    rw [skTwoPt_symm, skTwoPt_eq_var_mul_delta hsym h hkA hkB τp j]
  have h2m : skTwoPt g h (insert i A) B τm j k = (1 - mm ^ 2) * Dm := by
    rw [skTwoPt_symm, skTwoPt_eq_var_mul_delta hsym h hkA hkB τm j]
  let dY := skEps i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ
  let ddY := -2 * skDelta i (fun τ' ↦
    skMag g h (insert i A) B τ' k * skTwoPt g h (insert i A) B τ' j k) τ
  have hdY_sq : dY ^ 2 ≤ (1 / 2 : ℝ) * ((1 - mp ^ 2) ^ 2 * Dp ^ 2 + (1 - mm ^ 2) ^ 2 * Dm ^ 2) := by
    rw [show dY = (1 / 2 : ℝ) * ((1 - mp ^ 2) * Dp + (1 - mm ^ 2) * Dm) by
      simp only [dY, skEps_def, τp, τm] at h2p h2m ⊢; rw [h2p, h2m]]
    nlinarith [sq_nonneg ((1 - mp ^ 2) * Dp - (1 - mm ^ 2) * Dm)]
  have hmp_bd : |mp| ≤ 1 := abs_skMag_le_one g h (insert i A) B τp k
  have hmm_bd : |mm| ≤ 1 := abs_skMag_le_one g h (insert i A) B τm k
  have hddY_abs : |ddY| ≤ |mp| * (1 - mp ^ 2) * |Dp| + |mm| * (1 - mm ^ 2) * |Dm| := by
    have h1mp : 0 ≤ 1 - mp ^ 2 := by nlinarith [abs_le.mp hmp_bd]
    have h1mm : 0 ≤ 1 - mm ^ 2 := by nlinarith [abs_le.mp hmm_bd]
    rw [show ddY = -(mp * ((1 - mp ^ 2) * Dp) - mm * ((1 - mm ^ 2) * Dm)) by
      simp only [ddY, skDelta_def, τp, τm, mp, mm] at h2p h2m ⊢; rw [h2p, h2m]; ring, abs_neg]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1mp, abs_of_nonneg h1mm]; ring
  have hdd := deriv_deriv_skPowSurrogate_le hη hε0.le Y
  have hd := abs_deriv_skPowSurrogate_le hη (ε := ε) Y
  rw [abs_of_pos (by positivity : 0 < 2 + ε)] at hd
  have hA : deriv (deriv (skPowSurrogate η ε)) Y * dY ^ 2 ≤
      (1 + ε / 2) * (1 + ε) * U ^ (ε / 2) * ((1 - mp ^ 2) ^ 2 * Dp ^ 2) +
        (1 + ε / 2) * (1 + ε) * U ^ (ε / 2) * ((1 - mm ^ 2) ^ 2 * Dm ^ 2) :=
    ((mul_le_mul_of_nonneg_left hdY_sq hdd.1).trans
      (mul_le_mul_of_nonneg_right hdd.2 (by positivity))).trans_eq (by dsimp [U]; ring)
  have hB : deriv (skPowSurrogate η ε) Y * ddY ≤
      (2 + ε) * U ^ ((1 + ε) / 2) * (|mp| * (1 - mp ^ 2) * |Dp|) +
        (2 + ε) * U ^ ((1 + ε) / 2) * (|mm| * (1 - mm ^ 2) * |Dm|) := by
    calc deriv (skPowSurrogate η ε) Y * ddY ≤ |deriv (skPowSurrogate η ε) Y * ddY| := le_abs_self _
      _ = |deriv (skPowSurrogate η ε) Y| * |ddY| := abs_mul _ _
      _ ≤ (2 + ε) * U ^ ((1 + ε) / 2) *
            (|mp| * (1 - mp ^ 2) * |Dp| + |mm| * (1 - mm ^ 2) * |Dm|) :=
          mul_le_mul hd hddY_abs (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hy_p := young_branch_main_le hε0 hε1 (by dsimp [U]; positivity : 0 ≤ U) hmp_bd (D := Dp)
  have hy_m := young_branch_main_le hε0 hε1 (by dsimp [U]; positivity : 0 ≤ U) hmm_bd (D := Dm)
  have hs_p := abs_rpow_le_skPowSurrogate hη hε0.le Dp
  have hs_m := abs_rpow_le_skPowSurrogate hη hε0.le Dm
  rw [deriv_deriv_skPowSurrogate_skDelta_cond hsym h hik hkAB τ j hη]
  change deriv (deriv (skPowSurrogate η ε)) Y * dY ^ 2 + deriv (skPowSurrogate η ε) Y * ddY ≤ _
  calc deriv (deriv (skPowSurrogate η ε)) Y * dY ^ 2 + deriv (skPowSurrogate η ε) Y * ddY
      ≤ ((1 + ε / 2) * (1 + ε) * U ^ (ε / 2) * ((1 - mp ^ 2) ^ 2 * Dp ^ 2) +
            (2 + ε) * U ^ ((1 + ε) / 2) * (|mp| * (1 - mp ^ 2) * |Dp|)) +
          ((1 + ε / 2) * (1 + ε) * U ^ (ε / 2) * ((1 - mm ^ 2) ^ 2 * Dm ^ 2) +
            (2 + ε) * U ^ ((1 + ε) / 2) * (|mm| * (1 - mm ^ 2) * |Dm|)) := by
        have hsum := add_le_add hA hB; linarith only [hsum]
    _ ≤ (0.54 * U ^ (1 + ε / 2) + 1.04 * |Dp| ^ (2 + ε)) +
          (0.54 * U ^ (1 + ε / 2) + 1.04 * |Dm| ^ (2 + ε)) := add_le_add hy_p hy_m
    _ ≤ (0.54 * U ^ (1 + ε / 2) + 1.04 * skPowSurrogate η ε Dp) +
          (0.54 * U ^ (1 + ε / 2) + 1.04 * skPowSurrogate η ε Dm) := by gcongr
    _ = 2 * (0.54 * skPowSurrogate η ε Y +
          0.52 * (skPowSurrogate η ε Dp + skPowSurrogate η ε Dm)) := by
        rw [skPowSurrogate_def η ε Y]; ring

private lemma integrable_deriv_deriv_skPowSurrogate_skDelta {N : ℕ} (h : ℝ)
    {s : SKBond N → ℝ} {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (j : Fin N)
    (τ : Fin N → Bool) {η ε : ℝ} (hη : 0 < η) (hε0 : 0 ≤ ε) (r : ℝ) :
    Integrable (fun w ↦ deriv (deriv (fun y ↦ skPowSurrogate η ε
        (skDelta i (fun τ' ↦ skMag (skBondUpdate (skRowScaledMatrix i s r w) i k y)
          h (insert i A) B τ' j) τ)))
      (skRowScaledMatrix i s r w i k)) (skStdMeasure N) := by
  by_cases hkAB : k ∈ A ∪ B
  · have hzero (w : SKBond N → ℝ) : deriv (deriv (fun y ↦ skPowSurrogate η ε
        (skDelta i (fun τ' ↦ skMag (skBondUpdate (skRowScaledMatrix i s r w) i k y)
          h (insert i A) B τ' j) τ))) (skRowScaledMatrix i s r w i k) = 0 := by
      have hconst : (fun y ↦ skPowSurrogate η ε
          (skDelta i (fun τ' ↦ skMag (skBondUpdate (skRowScaledMatrix i s r w) i k y)
            h (insert i A) B τ' j) τ)) = fun _ ↦ skPowSurrogate η ε
          (skDelta i (fun τ' ↦ skMag (skBondUpdate (skRowScaledMatrix i s r w) i k 0)
            h (insert i A) B τ' j) τ) := by
        ext y; congr 2; ext τ'
        exact skMag_bondUpdate_insert_inactive (skRowScaledMatrix i s r w) h hik hkAB τ' j y
      simp [hconst]
    simp_rw [hzero]; exact integrable_zero _ _ _
  · have hk_ins : k ∉ insert i A ∪ B := by
      simp only [mem_union, mem_insert, not_or] at hkAB ⊢; exact ⟨⟨hik.symm, hkAB.1⟩, hkAB.2⟩
    simp_rw [fun w ↦ deriv_deriv_skPowSurrogate_skDelta_cond (ε := ε)
      (skRowScaledMatrix_symm i s r w) h hik hk_ins τ j hη]
    have hcont_Y : Continuous (fun w ↦
        skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' j) τ) :=
      (contDiff_skDelta (n := 0) i (fun τ' ↦ contDiff_skMag h (insert i A) B τ' j)
        τ).continuous.comp (continuous_skRowScaledMatrix i s r)
    have hcont_dY : Continuous (fun w ↦
        skEps i (fun τ' ↦ skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) :=
      (contDiff_skEps (n := 0) i (fun τ' ↦ contDiff_skTwoPt h (insert i A) B τ' j k)
        τ).continuous.comp (continuous_skRowScaledMatrix i s r)
    have hcont_ddY : Continuous (fun w ↦ -2 * skDelta i (fun τ' ↦
        skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' k *
          skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) :=
      continuous_const.mul ((contDiff_skDelta (n := 0) i (fun τ' ↦
        (contDiff_skMag h (insert i A) B τ' k).mul (contDiff_skTwoPt h (insert i A) B τ' j k))
        τ).continuous.comp (continuous_skRowScaledMatrix i s r))
    have hcont_sq : Continuous (fun t : ℝ ↦ t ^ 2 + η) := (continuous_id.pow 2).add continuous_const
    have hsq_ne : ∀ t : ℝ, t ^ 2 + η ≠ 0 := fun t ↦ ne_of_gt (by positivity)
    have hcont_d1 : Continuous (deriv (skPowSurrogate η ε)) := by
      rw [show deriv (skPowSurrogate η ε) = fun t ↦ (2 + ε) * t * (t ^ 2 + η) ^ (ε / 2) from
        funext fun t ↦ (hasDerivAt_skPowSurrogate hη ε t).deriv]
      exact (continuous_const.mul continuous_id).mul (hcont_sq.rpow_const fun t ↦ Or.inl (hsq_ne t))
    have hcont_d2 : Continuous (deriv (deriv (skPowSurrogate η ε))) := by
      rw [show deriv (deriv (skPowSurrogate η ε)) = fun t ↦ (2 + ε) * (t ^ 2 + η) ^ (ε / 2) +
          (2 + ε) * ε * t ^ 2 * (t ^ 2 + η) ^ (ε / 2 - 1) from
        funext fun t ↦ (hasDerivAt_deriv_skPowSurrogate hη ε t).deriv]
      exact (continuous_const.mul (hcont_sq.rpow_const fun t ↦ Or.inl (hsq_ne t))).add
        ((continuous_const.mul (continuous_id.pow 2)).mul
          (hcont_sq.rpow_const fun t ↦ Or.inl (hsq_ne t)))
    refine integrable_of_cont_bounded
      (((hcont_d2.comp hcont_Y).mul (hcont_dY.pow 2)).add ((hcont_d1.comp hcont_Y).mul hcont_ddY))
      (M := (2 + ε) * (1 + ε) * (1 + η) ^ (ε / 2) * 4 + (2 + ε) * (1 + η) ^ ((1 + ε) / 2) * 4)
      fun w ↦ ?_
    let Y := skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' j) τ
    have hY2_bd : Y ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_skDelta_skMag_le_one (skRowScaledMatrix i s r w) h A B i j τ)]
    have hm2 (τ' : Fin N → Bool) : |skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' k *
        skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k| ≤ 2 := by
      rw [abs_mul]; simpa using mul_le_mul (abs_skMag_le_one _ h (insert i A) B τ' k)
        (abs_skTwoPt_le _ h (insert i A) B τ' j k) (abs_nonneg _) zero_le_one
    have hddY_bd : |-2 * skDelta i (fun τ' ↦
        skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' k *
          skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ| ≤ 4 := by
      have hdl : |skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' k *
          skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ| ≤ 2 :=
        abs_skDelta_le i τ (hm2 (Function.update τ i true)) (hm2 (Function.update τ i false))
      rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]; linarith only [hdl]
    have hd1_bd : |deriv (skPowSurrogate η ε) Y| ≤ (2 + ε) * (1 + η) ^ ((1 + ε) / 2) := by
      refine (abs_deriv_skPowSurrogate_le hη Y).trans ?_
      rw [abs_of_pos (by positivity : 0 < 2 + ε)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith only [hY2_bd]) (by positivity)) (by positivity)
    have hd2_bd : |deriv (deriv (skPowSurrogate η ε)) Y| ≤
        (2 + ε) * (1 + ε) * (1 + η) ^ (ε / 2) := by
      have hdd := deriv_deriv_skPowSurrogate_le hη hε0 Y; rw [abs_of_nonneg hdd.1]
      exact hdd.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by linarith only [hY2_bd]) (by positivity)) (by positivity))
    have hdY_bd : |skEps i (fun τ' ↦
        skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ| ≤ 2 :=
      abs_skEps_le i τ (abs_skTwoPt_le _ h (insert i A) B _ j k)
        (abs_skTwoPt_le _ h (insert i A) B _ j k)
    have hdY2_bd : |(skEps i (fun τ' ↦
        skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j k) τ) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_le.mp hdY_bd]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr

private lemma skDelta_skMag_diag_row_term_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {A B : Finset (Fin N)} {i j : Fin N} (hij : i ≠ j) (hjAB : j ∉ A ∪ B)
    (τ : Fin N → Bool) {η ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) {r : ℝ}
    (hr : 0 ≤ r) :
    let Φ : (Fin N → Fin N → ℝ) → ℝ :=
      fun g ↦ skPowSurrogate η ε (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ)
    (skSymMatrix s i j / N) * ∫ w, deriv (deriv (fun y ↦
        Φ (skBondUpdate (skRowScaledMatrix i s r w) i j y)))
      (skRowScaledMatrix i s r w i j) ∂skStdMeasure N ≤
      2 * t * (0.01 * ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N +
        (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2)) := by
  intro Φ
  have hk_ins : j ∉ insert i A ∪ B := by
    simp only [mem_union, mem_insert, not_or] at hjAB ⊢; exact ⟨⟨hij.symm, hjAB.1⟩, hjAB.2⟩
  have hPhi_int : Integrable (fun w ↦ Φ (skRowScaledMatrix i s r w)) (skStdMeasure N) := by
    simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r)
      ((polyDerivBounded_skPowSurrogate hη hε0.le (by linarith)).scalar_comp
        (polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skMag h (insert i A) B τ' j) τ))
  have hint_dd := integrable_deriv_deriv_skPowSurrogate_skDelta (s := s) (A := A) (B := B)
    h hij j τ hη hε0.le r
  have hpt (w : SKBond N → ℝ) :
      (1 / (N : ℝ)) * deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i j y)))
          (skRowScaledMatrix i s r w i j) ≤
        2 * (0.01 * Φ (skRowScaledMatrix i s r w) + (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2)) := by
    rw [deriv_deriv_skPowSurrogate_skDelta_cond (skRowScaledMatrix_symm i s r w) h hij hk_ins
      τ j hη]
    have hdY : |skEps i (fun τ' ↦
        skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j j) τ| ≤ 1 :=
      abs_skEps_le i τ (abs_skTwoPt_self_le_one _ h (insert i A) B _ j)
        (abs_skTwoPt_self_le_one _ h (insert i A) B _ j)
    have hm1 (τ' : Fin N → Bool) : |skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' j *
        skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j j| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul (abs_skMag_le_one _ h (insert i A) B τ' j)
        (abs_skTwoPt_self_le_one _ h (insert i A) B τ' j) (abs_nonneg _) zero_le_one
    have hddY : |-2 * skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' j *
        skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j j) τ| ≤ 2 := by
      have hdl : |skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s r w) h (insert i A) B τ' j *
          skTwoPt (skRowScaledMatrix i s r w) h (insert i A) B τ' j j) τ| ≤ 1 :=
        abs_skDelta_le i τ (hm1 (Function.update τ i true)) (hm1 (Function.update τ i false))
      rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]; linarith only [hdl]
    exact diag_branch_bound hN hη hε0 hε1 hdY hddY
  have hint_rhs : Integrable (fun w ↦ 2 * (0.01 * Φ (skRowScaledMatrix i s r w) +
      (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2))) (skStdMeasure N) :=
    ((hPhi_int.const_mul 0.01).add (integrable_const _)).const_mul 2
  have himono := integral_mono (hint_dd.const_mul (1 / (N : ℝ))) hint_rhs hpt
  rw [integral_const_mul, integral_const_mul, integral_add (hPhi_int.const_mul 0.01)
    (integrable_const _), integral_const_mul, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at himono
  have hs_nn : 0 ≤ skSymMatrix s i j := by rw [skSymMatrix_skBondOfNe s hij.symm]; exact (hs _).1
  have hs_le : skSymMatrix s i j ≤ t := by rw [skSymMatrix_skBondOfNe s hij.symm]; exact (hs _).2
  have hphi_nn : 0 ≤ ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N :=
    integral_nonneg fun w ↦ (skPowSurrogate_pos hη ε _).le
  calc (skSymMatrix s i j / N) * ∫ w, deriv (deriv (fun y ↦
        Φ (skBondUpdate (skRowScaledMatrix i s r w) i j y)))
          (skRowScaledMatrix i s r w i j) ∂skStdMeasure N
      = skSymMatrix s i j * ((1 / (N : ℝ)) * ∫ w, deriv (deriv (fun y ↦
          Φ (skBondUpdate (skRowScaledMatrix i s r w) i j y)))
            (skRowScaledMatrix i s r w i j) ∂skStdMeasure N) := by ring
    _ ≤ skSymMatrix s i j * (2 * (0.01 * ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N +
          (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2))) := mul_le_mul_of_nonneg_left himono hs_nn
    _ ≤ t * (2 * (0.01 * ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N +
          (36 + 3000 ^ 3) / (N : ℝ) ^ (1 + ε / 2))) :=
        mul_le_mul_of_nonneg_right hs_le (by positivity)
    _ = _ := by ring

private lemma skDelta_skMag_offdiag_row_term_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {A B : Finset (Fin N)} {i k j : Fin N} (hki : k ≠ i) (hkAB : k ∉ A ∪ B)
    (τ : Fin N → Bool) {η ε C₀ : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64)
    (hC₀ : 0 ≤ C₀) {r : ℝ} (hr : 0 ≤ r)
    (hIH : ∀ b : Bool, ∫ w, skPowSurrogate η ε (skDelta k (fun τ' ↦
      skMag (skRowScaledMatrix i s r w) h (insert k (insert i A)) B τ' j)
        (Function.update τ i b)) ∂skStdMeasure N ≤ C₀ / (N : ℝ) ^ (1 + ε / 2)) :
    let Φ : (Fin N → Fin N → ℝ) → ℝ :=
      fun g ↦ skPowSurrogate η ε (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ)
    (skSymMatrix s i k / N) * ∫ w, deriv (deriv (fun y ↦
        Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
      (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤
      (t / N) * 2 * (0.54 * ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N +
        1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2)) := by
  intro Φ
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hk_ins : k ∉ insert i A ∪ B := by
    simp only [mem_union, mem_insert, not_or] at hkAB ⊢; exact ⟨⟨hki, hkAB.1⟩, hkAB.2⟩
  have hPhi_int : Integrable (fun w ↦ Φ (skRowScaledMatrix i s r w)) (skStdMeasure N) := by
    simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r)
      ((polyDerivBounded_skPowSurrogate hη hε0.le (by linarith)).scalar_comp
        (polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skMag h (insert i A) B τ' j) τ))
  have hint_dd := integrable_deriv_deriv_skPowSurrogate_skDelta (s := s) (A := A) (B := B)
    h hki.symm j τ hη hε0.le r
  let Φ_b (b : Bool) : (Fin N → Fin N → ℝ) → ℝ := fun g ↦ skPowSurrogate η ε (skDelta k
    (fun τ' ↦ skMag g h (insert k (insert i A)) B τ' j) (Function.update τ i b))
  have hb_int (b : Bool) : Integrable (fun w ↦ Φ_b b (skRowScaledMatrix i s r w))
      (skStdMeasure N) := by
    simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr]
    exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r)
      ((polyDerivBounded_skPowSurrogate hη hε0.le (by linarith)).scalar_comp
        (polyDerivBounded_skDelta k (fun τ' ↦ polyDerivBounded_skMag h
          (insert k (insert i A)) B τ' j) (Function.update τ i b)))
  have hP052_int : Integrable (fun w ↦ 0.52 * (Φ_b true (skRowScaledMatrix i s r w) +
      Φ_b false (skRowScaledMatrix i s r w))) (skStdMeasure N) :=
    ((hb_int true).add (hb_int false)).const_mul 0.52
  have hPhi054_int : Integrable (fun w ↦ 0.54 * Φ (skRowScaledMatrix i s r w)) (skStdMeasure N) :=
    hPhi_int.const_mul 0.54
  have htot_int : Integrable (fun w ↦ 0.54 * Φ (skRowScaledMatrix i s r w) +
      0.52 * (Φ_b true (skRowScaledMatrix i s r w) + Φ_b false (skRowScaledMatrix i s r w)))
      (skStdMeasure N) := hPhi054_int.add hP052_int
  have himono := integral_mono hint_dd (htot_int.const_mul 2) fun w ↦
    offdiag_branch_bound (skRowScaledMatrix_symm i s r w) h hki.symm hk_ins τ hη hε0 hε1
  rw [integral_const_mul, integral_add hPhi054_int hP052_int, integral_const_mul,
    integral_const_mul, integral_add (hb_int true) (hb_int false)] at himono
  have hpm := add_le_add (hIH true) (hIH false)
  have himono2 : ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
        (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤
      2 * (0.54 * ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N +
        1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2)) := by
    calc _ ≤ 2 * (0.54 * ∫ a, Φ (skRowScaledMatrix i s r a) ∂skStdMeasure N +
            0.52 * (∫ a, Φ_b true (skRowScaledMatrix i s r a) ∂skStdMeasure N +
              ∫ a, Φ_b false (skRowScaledMatrix i s r a) ∂skStdMeasure N)) := himono
      _ ≤ 2 * (0.54 * ∫ a, Φ (skRowScaledMatrix i s r a) ∂skStdMeasure N +
            0.52 * (C₀ / (N : ℝ) ^ (1 + ε / 2) + C₀ / (N : ℝ) ^ (1 + ε / 2))) := by gcongr
      _ = _ := by ring
  have hsik_nonneg : 0 ≤ skSymMatrix s i k / N := by
    rw [skSymMatrix_skBondOfNe s hki]; exact div_nonneg (hs _).1 hNpos.le
  have hsik_le : skSymMatrix s i k / N ≤ t / N := by
    rw [skSymMatrix_skBondOfNe s hki]; exact div_le_div_of_nonneg_right (hs _).2 hNpos.le
  have hphi_nn : 0 ≤ ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N :=
    integral_nonneg fun w ↦ (skPowSurrogate_pos hη ε _).le
  exact ((mul_le_mul_of_nonneg_left himono2 hsik_nonneg).trans
    (mul_le_mul_of_nonneg_right hsik_le (by positivity))).trans_eq (by ring)

private lemma skDelta_skMag_row_deriv_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : ℝ)
    {s : SKBond N → ℝ} {t : ℝ} (hs : ∀ e, s e ∈ Set.Icc (0 : ℝ) t)
    {A B : Finset (Fin N)} {i j : Fin N} (hij : i ≠ j) (τ : Fin N → Bool)
    {η ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) {r : ℝ} (hr : 0 ≤ r)
    (hIH : ∀ k ∉ insert i A ∪ B, k ≠ j → ∀ b : Bool,
      ∫ w, skPowSurrogate η ε (skDelta k (fun τ' ↦
        skMag (skRowScaledMatrix i s r w) h (insert k (insert i A)) B τ' j)
          (Function.update τ i b)) ∂skStdMeasure N ≤
        (10 * (2 + (36 + 3000 ^ 3))) / (N : ℝ) ^ (1 + ε / 2)) :
    let K_diag : ℝ := 36 + 3000 ^ 3
    let C₀ : ℝ := 10 * (2 + K_diag)
    let Φ : (Fin N → Fin N → ℝ) → ℝ :=
      fun g ↦ skPowSurrogate η ε (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ)
    r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤
      2 * r * (0.55 * t * ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N +
        t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) := by
  classical
  intro K_diag C₀ Φ
  let φ_r : ℝ := ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hphi_nn : 0 ≤ φ_r := integral_nonneg fun w ↦ (skPowSurrogate_pos hη ε _).le
  have ht_nn : 0 ≤ t := (hs (skBondOfNe hij.symm)).1.trans (hs (skBondOfNe hij.symm)).2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, K_diag]; positivity
  have hsum_term (k : Fin N) (hk : k ∈ Finset.univ.erase i) :
      (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤
        (if k = j then 2 * t * (0.01 * φ_r + K_diag / (N : ℝ) ^ (1 + ε / 2)) else 0) +
          (if k ∉ A ∪ B ∧ k ≠ j then
            (t / N) * 2 * (0.54 * φ_r + 1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2)) else 0) := by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    by_cases hkAB : k ∈ A ∪ B
    · have hzero (w : SKBond N → ℝ) : deriv (deriv (fun y ↦
          Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
            (skRowScaledMatrix i s r w i k) = 0 := by
        have hconst : (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)) =
            fun _ ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k 0) := by
          ext y; dsimp [Φ]; congr 2; ext τ'
          exact skMag_bondUpdate_insert_inactive (skRowScaledMatrix i s r w) h hki.symm hkAB τ' j y
        simp [hconst]
      simp_rw [hzero, integral_zero, mul_zero]; split_ifs <;> positivity
    · have hk_ins : k ∉ insert i A ∪ B := by
        simp only [mem_union, mem_insert, not_or] at hkAB ⊢; exact ⟨⟨hki, hkAB.1⟩, hkAB.2⟩
      by_cases hkj : k = j
      · subst hkj; simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        exact skDelta_skMag_diag_row_term_le hN h hs hij hkAB τ hη hε0 hε1 hr
      · simp only [hkj, ↓reduceIte, hkAB, not_false_eq_true, ne_eq, and_self, zero_add]
        exact skDelta_skMag_offdiag_row_term_le hN h hs hki hkAB τ hη hε0 hε1 hC₀ hr
          (hIH k hk_ins hkj)
  have hsum_tot := Finset.sum_le_sum hsum_term
  rw [Finset.sum_add_distrib] at hsum_tot
  let c1 : ℝ := 2 * t * (0.01 * φ_r + K_diag / (N : ℝ) ^ (1 + ε / 2))
  let c2 : ℝ := (t / N) * 2 * (0.54 * φ_r + 1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2))
  have hc1_nn : 0 ≤ c1 := by dsimp [c1, K_diag]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp [c2, C₀, K_diag]; positivity
  have hsum1 : (∑ k ∈ Finset.univ.erase i, if k = j then c1 else 0) ≤ c1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hc1_nn]
  have hsum2 : (∑ k ∈ Finset.univ.erase i, if k ∉ A ∪ B ∧ k ≠ j then c2 else 0) ≤
      2 * t * (0.54 * φ_r + 1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2)) := by
    have hle_c2 : (∑ k ∈ Finset.univ.erase i, if k ∉ A ∪ B ∧ k ≠ j then c2 else 0) ≤
        ∑ _ ∈ Finset.univ.erase i, c2 :=
      Finset.sum_le_sum fun k _ ↦ by split_ifs <;> [exact le_rfl; exact hc2_nn]
    have hcard_le : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
    calc (∑ k ∈ Finset.univ.erase i, if k ∉ A ∪ B ∧ k ≠ j then c2 else 0)
        ≤ ((Finset.univ.erase i).card : ℝ) * c2 := by simpa using hle_c2
      _ ≤ (N : ℝ) * c2 := mul_le_mul_of_nonneg_right hcard_le hc2_nn
      _ = 2 * t * (0.54 * φ_r + 1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2)) := by
          dsimp [c2]; field_simp [hNpos.ne']
  have hsum_all : ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N ≤
        2 * (0.55 * t * φ_r + t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) := by
    calc _ ≤ (∑ k ∈ Finset.univ.erase i, if k = j then c1 else 0) +
          ∑ k ∈ Finset.univ.erase i, if k ∉ A ∪ B ∧ k ≠ j then c2 else 0 := hsum_tot
      _ ≤ c1 + 2 * t * (0.54 * φ_r + 1.04 * C₀ / (N : ℝ) ^ (1 + ε / 2)) :=
          add_le_add hsum1 hsum2
      _ = 2 * (0.55 * t * φ_r + t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) := by
          dsimp [c1]; ring
  calc r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N
      ≤ r * (2 * (0.55 * t * φ_r + t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2))) :=
        mul_le_mul_of_nonneg_left hsum_all hr
    _ = 2 * r * (0.55 * t * φ_r + t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) := by ring

private lemma skDelta_skMag_powSurrogate_integral_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    ∀ (n : ℕ) (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
      ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)), (Finset.univ \ A).card ≤ n →
          ∀ {i j : Fin N}, i ≠ j → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
            ∫ w, skPowSurrogate ((N : ℝ)⁻¹ ^ 2) ε
                (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ)
              ∂skStdMeasure N ≤ (10 * (2 + (36 + 3000 ^ 3))) / (N : ℝ) ^ (1 + ε / 2) := by
  classical
  let K_diag : ℝ := 36 + 3000 ^ 3; let C₀ : ℝ := 10 * (2 + K_diag)
  intro n; induction n with
  | zero =>
    intro N h t ht s hs A B hcard i j hij hiA hiB τ
    have hpos : 0 < (Finset.univ \ A).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩⟩
    omega
  | succ m ih =>
    intro N h t ht s hs A B hcard i j hij hiA hiB τ
    have hN2 : 2 ≤ N := two_le_of_ne hij
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hNpos : (0 : ℝ) < N := by positivity
    let η : ℝ := (N : ℝ)⁻¹ ^ 2
    have hη : 0 < η := by dsimp [η]; positivity
    have heta_eq : η ^ (1 + ε / 2) = 1 / (N : ℝ) ^ (2 + ε) := by
      dsimp [η]; rw [inv_pow, one_div, Real.inv_rpow (by positivity),
        ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le]; congr 2; ring
    have hNpow : (N : ℝ) ^ (1 + ε / 2) ≤ (N : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hsz : ∀ e, s e = 0 := fun e ↦ le_antisymm (hs e).2 (hs e).1
      have hzero (w : SKBond N → ℝ) :
          skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ = 0 := by
        rw [← skZeroRow_of_zero s hsz w i]
        exact skMag_zeroRow_insert_left_eq (skScaledMatrix s w) h hiA hiB hij.symm τ
      simp_rw [hzero, skPowSurrogate_zero, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      rw [heta_eq]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hNpow).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · let Φ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
        skPowSurrogate η ε (skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ)
      have hΦ : PolyDerivBounded Φ :=
        (polyDerivBounded_skPowSurrogate hη hε0.le (by linarith)).scalar_comp
          (polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skMag h (insert i A) B τ' j) τ)
      let φ : ℝ → ℝ := fun r ↦ ∫ w, Φ (skRowScaledMatrix i s r w) ∂skStdMeasure N
      let φ' : ℝ → ℝ := fun r ↦ r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N
      have hderiv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' r) r := fun r _ ↦
        integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i (fun e ↦ (hs e).1) hΦ r
      have hbd : ∀ r ∈ Set.Icc (0 : ℝ) 1,
          φ' r ≤ 2 * r * (0.55 * t * φ r + t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) := by
        intro r hr
        have hcard_ins : (Finset.univ \ insert i A).card ≤ m := by
          have him : i ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩
          have heq_sd : Finset.univ \ insert i A = (Finset.univ \ A).erase i := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_insert, not_or]
          rw [heq_sd, Finset.card_erase_of_mem him]; omega
        refine skDelta_skMag_row_deriv_le hN1 h hs hij τ hη hε0 hε1 hr.1
          fun k hk_ins hkj b ↦ ?_
        simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr.1]
        exact ih N h ht (skRowMulScale_mem_Icc i hs hr) (insert i A) B hcard_ins hkj
          (fun hm ↦ hk_ins (mem_union_left B hm))
          (fun hm ↦ hk_ins (mem_union_right _ hm)) (Function.update τ i b)
      have hgron := gronwall_sq_Icc_zero_one (by positivity : 0 < 0.55 * t) hderiv hbd
      have hphi0 : φ 0 ≤ 1 / (N : ℝ) ^ (1 + ε / 2) := by
        have hzero (w : SKBond N → ℝ) :
            skDelta i (fun τ' ↦ skMag (skRowScaledMatrix i s 0 w) h (insert i A) B τ' j) τ = 0 := by
          rw [skRowScaledMatrix_zero]
          exact skMag_zeroRow_insert_left_eq (skScaledMatrix s w) h hiA hiB hij.symm τ
        have hphi0_eq : φ 0 = η ^ (1 + ε / 2) := by
          dsimp [φ, Φ]; simp_rw [hzero, skPowSurrogate_zero, integral_const, measureReal_def,
            measure_univ, ENNReal.toReal_one, one_smul]
        rw [hphi0_eq, heta_eq]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) hNpow
      have hexp_le : Real.exp (0.55 * t) ≤ 1.47 := by
        have hlt_exp := Real.exp_lt_exp.mpr (by linarith [ht.2] : 0.55 * t < 0.55 * Real.log 2)
        have hpow_eq : Real.exp (0.55 * Real.log 2) = (2 : ℝ) ^ (11 / 20 : ℝ) := by
          rw [show (0.55 : ℝ) = 11 / 20 by norm_num, Real.rpow_def_of_pos zero_lt_two, mul_comm]
        have hpow_lt : (2 : ℝ) ^ (11 / 20 : ℝ) < (1.47 : ℝ) := by
          rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 20),
            ← Real.rpow_mul zero_le_two]; norm_num
        exact (hlt_exp.trans_eq hpow_eq).le.trans hpow_lt.le
      have hexp_sub_le : Real.exp (0.55 * t) - 1 ≤ 0.47 := by linarith only [hexp_le]
      have hbeta_eq :
          (t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) / (0.55 * t) =
            ((K_diag + 1.04 * C₀) / 0.55) / (N : ℝ) ^ (1 + ε / 2) := by field_simp [ht_pos.ne']
      have hbeta_nn : 0 ≤ ((K_diag + 1.04 * C₀) / 0.55) / (N : ℝ) ^ (1 + ε / 2) := by
        dsimp [C₀, K_diag]; positivity
      have hphi0_nn : 0 ≤ φ 0 := integral_nonneg fun w ↦ (skPowSurrogate_pos hη ε _).le
      rw [show ∫ w, Φ (skScaledMatrix s w) ∂skStdMeasure N = φ 1 by
        dsimp [φ]; simp_rw [skRowScaledMatrix_one]]
      calc φ 1 ≤ Real.exp (0.55 * t) * φ 0 + (Real.exp (0.55 * t) - 1) *
              ((t * (K_diag + 1.04 * C₀) / (N : ℝ) ^ (1 + ε / 2)) / (0.55 * t)) := hgron
        _ ≤ 1.47 * (1 / (N : ℝ) ^ (1 + ε / 2)) +
              0.47 * (((K_diag + 1.04 * C₀) / 0.55) / (N : ℝ) ^ (1 + ε / 2)) := by
            rw [hbeta_eq]; exact add_le_add (mul_le_mul hexp_le hphi0 hphi0_nn (by norm_num))
              (mul_le_mul_of_nonneg_right hexp_sub_le hbeta_nn)
        _ = (1.47 + (0.47 / 0.55) * (K_diag + 1.04 * C₀)) / (N : ℝ) ^ (1 + ε / 2) := by ring
        _ ≤ C₀ / (N : ℝ) ^ (1 + ε / 2) := by gcongr; dsimp [C₀, K_diag]; norm_num

end RowInterpolationAndInduction

section CorrelationDecayBounds

private lemma integrable_skDelta_skMag_rpow {N : ℕ} (s : SKBond N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun w ↦ |skDelta i (fun τ' ↦
      skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ| ^ (2 + ε)) (skStdMeasure N) := by
  refine integrable_of_cont_bounded
    ((((contDiff_skDelta (n := 0) i (fun τ' ↦ contDiff_skMag h (insert i A) B τ' j)
      τ).continuous.comp (continuous_skScaledMatrix s)).abs).rpow_const
      fun _ ↦ Or.inr (by linarith)) (M := 1) fun w ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_one (abs_nonneg _) (abs_skDelta_skMag_le_one _ h A B i j τ) (by linarith)

private lemma integrable_skTwoPt_rpow {N : ℕ} (s : SKBond N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun w ↦ |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε)) (skStdMeasure N) := by
  refine integrable_of_cont_bounded
    ((((contDiff_skTwoPt (n := 0) h A B τ i j).continuous.comp
      (continuous_skScaledMatrix s)).abs).rpow_const fun _ ↦ Or.inr (by linarith))
    (M := (2 : ℝ) ^ (2 + ε)) fun w ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_skTwoPt_le _ h A B τ i j) (by linarith)

private lemma integrable_skDelta_skMag_pow {N : ℕ} (s : SKBond N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) (p : ℕ) :
    Integrable (fun w ↦ (skDelta i (fun τ' ↦
      skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ) ^ p) (skStdMeasure N) := by
  refine integrable_of_cont_bounded
    (((contDiff_skDelta (n := 0) i (fun τ' ↦ contDiff_skMag h (insert i A) B τ' j)
      τ).continuous.comp (continuous_skScaledMatrix s)).pow p) (M := 1) fun w ↦ ?_
  rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_skDelta_skMag_le_one _ h A B i j τ)

private lemma integrable_skTwoPt_pow {N : ℕ} (s : SKBond N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i j : Fin N) (τ : Fin N → Bool) (p : ℕ) :
    Integrable (fun w ↦ (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ p) (skStdMeasure N) := by
  refine integrable_of_cont_bounded
    (((contDiff_skTwoPt (n := 0) h A B τ i j).continuous.comp
      (continuous_skScaledMatrix s)).pow p) (M := (2 : ℝ) ^ p) fun w ↦ ?_
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_skTwoPt_le _ h A B τ i j) p

private lemma skTwoPt_eq_zero_of_mem_union {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hi : i ∈ A ∪ B) (τ : Fin N → Bool) (j : Fin N) :
    skTwoPt g h A B τ i j = 0 := by
  by_cases hiA : i ∈ A
  · have hmag : skMag g h A B τ i = isingSpin (τ i) := by
      rw [skMag_def, ← skExpect_const g h A B τ (isingSpin (τ i))]
      exact skExpect_congr_fun g h A B τ fun σ hσ ↦ by
        rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]
    have hexp : skExpect g h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) =
        isingSpin (τ i) * skMag g h A B τ j := by
      rw [skMag_def, ← skExpect_smul]
      exact skExpect_congr_fun g h A B τ fun σ hσ ↦ by
        rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]
    rw [skTwoPt_def, hexp, hmag, sub_self]
  · have hiB : i ∈ B := (Finset.mem_union.mp hi).resolve_left hiA
    have hmag : skMag g h A B τ i = 1 := by
      rw [skMag_def, ← skExpect_const g h A B τ 1]
      exact skExpect_congr_fun g h A B τ fun σ hσ ↦ by
        rw [(mem_skConfigSet A B τ σ).mp hσ |>.2 i hiB hiA, isingSpin_true]
    have hexp : skExpect g h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) =
        skMag g h A B τ j := by
      rw [skMag_def]
      exact skExpect_congr_fun g h A B τ fun σ hσ ↦ by
        rw [(mem_skConfigSet A B τ σ).mp hσ |>.2 i hiB hiA, isingSpin_true, one_mul]
    rw [skTwoPt_def, hexp, hmag, one_mul, sub_self]

private lemma sq_integral_le_of_rpow_integral_le {N : ℕ} (hN : 0 < (N : ℝ)) {ε C : ℝ}
    (hε : 0 < ε) {X : (SKBond N → ℝ) → ℝ}
    (hX2 : Integrable (fun w ↦ (X w) ^ 2) (skStdMeasure N))
    (hXp : Integrable (fun w ↦ |X w| ^ (2 + ε)) (skStdMeasure N))
    (hbd : ∫ w, |X w| ^ (2 + ε) ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, (X w) ^ 2 ∂skStdMeasure N ≤ ((2 / (2 + ε)) * C + ε / (2 + ε)) / (N : ℝ) := by
  have hpt (w : SKBond N → ℝ) : (X w) ^ 2 ≤
      (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * |X w| ^ (2 + ε) + (ε / (2 + ε)) / (N : ℝ) := by
    have hp : Real.HolderConjugate ((2 + ε) / 2) ((2 + ε) / ε) :=
      ⟨by rw [inv_one]; field_simp, by positivity, by positivity⟩
    have hy := Real.young_inequality_of_nonneg (mul_nonneg hN.le (sq_nonneg (X w))) zero_le_one hp
    have hpow :
        ((N : ℝ) * (X w) ^ 2) ^ ((2 + ε) / 2) = (N : ℝ) ^ (1 + ε / 2) * |X w| ^ (2 + ε) := by
      rw [Real.mul_rpow hN.le (sq_nonneg (X w))]
      congr 1; · congr 1; ring
      · rw [show (X w) ^ 2 = |X w| ^ (2 : ℝ) by rw [Real.rpow_two, sq_abs],
          ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    rw [hpow, Real.one_rpow, mul_one] at hy
    have hNmul : (N : ℝ) ^ (1 + ε / 2) = (N : ℝ) * (N : ℝ) ^ (ε / 2) := by
      rw [Real.rpow_add hN, Real.rpow_one]
    calc (X w) ^ 2 = ((N : ℝ) * (X w) ^ 2) / (N : ℝ) := by field_simp [hN.ne']
      _ ≤ ((N : ℝ) ^ (1 + ε / 2) * |X w| ^ (2 + ε) / ((2 + ε) / 2) +
            1 / ((2 + ε) / ε)) / (N : ℝ) := div_le_div_of_nonneg_right hy hN.le
      _ = (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * |X w| ^ (2 + ε) + (ε / (2 + ε)) / (N : ℝ) := by
          rw [hNmul]; field_simp [hN.ne']
  have hint_rhs : Integrable (fun w ↦ (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * |X w| ^ (2 + ε) +
      (ε / (2 + ε)) / (N : ℝ)) (skStdMeasure N) := (hXp.const_mul _).add (integrable_const _)
  have himono := integral_mono hX2 hint_rhs hpt
  rw [integral_add (hXp.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at himono
  have hNp_ne : (N : ℝ) ^ (1 + ε / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  have hN_mul : (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * (C / (N : ℝ) ^ (1 + ε / 2)) =
      ((2 / (2 + ε)) * C) / (N : ℝ) := by
    rw [show (1 + ε / 2 : ℝ) = 1 + ε / 2 from rfl, Real.rpow_add hN, Real.rpow_one]
    field_simp [hN.ne']
  have hmul_bd : (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * ∫ w, |X w| ^ (2 + ε) ∂skStdMeasure N ≤
      (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * (C / (N : ℝ) ^ (1 + ε / 2)) :=
    mul_le_mul_of_nonneg_left hbd (by positivity)
  calc ∫ w, (X w) ^ 2 ∂skStdMeasure N
      ≤ (2 / (2 + ε)) * (N : ℝ) ^ (ε / 2) * (C / (N : ℝ) ^ (1 + ε / 2)) +
          (ε / (2 + ε)) / (N : ℝ) := himono.trans (add_le_add hmul_bd le_rfl)
    _ = ((2 / (2 + ε)) * C + ε / (2 + ε)) / (N : ℝ) := by rw [hN_mul, add_div]

private lemma pow_four_integral_rpow_le_of_rpow_integral_le {N : ℕ} {ε C M : ℝ}
    (hε2 : ε ≤ 2) (hM : 0 ≤ M) {X : (SKBond N → ℝ) → ℝ}
    (hX4 : Integrable (fun w ↦ (X w) ^ 4) (skStdMeasure N))
    (hXp : Integrable (fun w ↦ |X w| ^ (2 + ε)) (skStdMeasure N)) (hX_bd : ∀ w, |X w| ≤ M)
    (hbd : ∫ w, |X w| ^ (2 + ε) ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2)) :
    ∫ w, (X w) ^ 4 ∂skStdMeasure N ≤ (M ^ (2 - ε) * C) / (N : ℝ) ^ (1 + ε / 2) := by
  have hpt (w : SKBond N → ℝ) : (X w) ^ 4 ≤ M ^ (2 - ε) * |X w| ^ (2 + ε) := by
    rcases eq_or_ne (X w) 0 with hw | hw
    · rw [hw]; norm_num; positivity
    · have hpos : 0 < |X w| := abs_pos.mpr hw
      have h4 : (X w) ^ 4 = |X w| ^ (4 : ℝ) := by
        rw [show (X w) ^ 4 = |X w| ^ (4 : ℕ) by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs], ← Real.rpow_natCast]
        norm_num
      have hadd : |X w| ^ (4 : ℝ) = |X w| ^ (2 - ε) * |X w| ^ (2 + ε) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      rw [h4, hadd]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (hX_bd w) (by linarith)) (Real.rpow_nonneg hpos.le _)
  have himono := integral_mono hX4 (hXp.const_mul _) hpt
  rw [integral_const_mul] at himono
  calc ∫ w, (X w) ^ 4 ∂skStdMeasure N
      ≤ M ^ (2 - ε) * ∫ w, |X w| ^ (2 + ε) ∂skStdMeasure N := himono
    _ ≤ M ^ (2 - ε) * (C / (N : ℝ) ^ (1 + ε / 2)) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hM _)
    _ = (M ^ (2 - ε) * C) / (N : ℝ) ^ (1 + ε / 2) := by ring

private lemma div_rpow_le_div {N : ℕ} {i j : Fin N} (hij : i ≠ j) {ε C : ℝ} (hε : 0 < ε)
    (hC : 0 ≤ C) {x : ℝ} (hx : x ≤ C / (N : ℝ) ^ (1 + ε / 2)) : x ≤ C / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by have := two_le_of_ne hij; exact_mod_cast (by omega : 1 ≤ N)
  have hNpow : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ (1 + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [Real.rpow_one] at hNpow
  exact hx.trans (div_le_div_of_nonneg_left hC (by positivity) hNpow)

/-- Uniform-in-time $L^{2+\varepsilon}$ decay bound for conditioned magnetization differences
$\delta_i m_j^{[A \cup \{i\}, B]}$ (`eq:L2bnddimjA`): there exists $\varepsilon_0 > 0$ such that
for all $\varepsilon \in (0, \varepsilon_0)$, there is $C > 0$ independent of $N$, $h$,
$t \in [0, \log 2)$, $s_e \in [0, t]$, $A$, $B$, $i \neq j$ ($i \notin A \cup B$), and $\tau$ with
$\mathbb{E}\bigl|\delta_i m_j^{[A \cup \{i\}, B]}\bigr|^{2+\varepsilon} \le
C / N^{1 + \varepsilon/2}$. -/
theorem exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
        ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
          ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → i ∉ A → i ∉ B →
            ∀ (τ : Fin N → Bool),
              ∫ w, |skDelta i (fun τ' ↦
                skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ| ^ (2 + ε)
                ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  refine ⟨1 / 64, by norm_num, fun ε hε ↦ ⟨10 * (2 + (36 + 3000 ^ 3)), by norm_num, ?_⟩⟩
  intro N h t ht s hs A B i j hij hiA hiB τ
  have hη : 0 < (N : ℝ)⁻¹ ^ 2 := by
    have := two_le_of_ne hij; have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have himono := integral_mono (integrable_skDelta_skMag_rpow s h A B i j τ hε.1)
    (integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((polyDerivBounded_skPowSurrogate hη hε.1.le (by linarith [hε.2])).scalar_comp
        (polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skMag h (insert i A) B τ' j) τ)))
    fun w ↦ abs_rpow_le_skPowSurrogate hη hε.1.le _
  exact himono.trans (skDelta_skMag_powSurrogate_integral_le hε.1 hε.2.le
    (Finset.univ \ A).card N h ht hs A B le_rfl hij hiA hiB τ)

/-- Fixed-$t$ $L^{2+\varepsilon}$ decay bound for conditioned magnetization differences
$\delta_i m_j^{[A \cup \{i\}, B]}$ (`eq:L2bnddimjA`) for any $0 \le t < \log 2$. -/
theorem exists_eps_forall_skDelta_skMag_rpow_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → i ∉ A → i ∉ B →
          ∀ (τ : Fin N → Bool),
            ∫ w, |skDelta i (fun τ' ↦
              skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ| ^ (2 + ε)
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j hij hiA hiB τ ↦ hbdC N h ⟨ht0, ht1⟩ hs A B hij hiA hiB τ⟩

/-- Uniform-in-time $L^{2+\varepsilon}$ decay bound for two-point correlations $m_{ij}^{[A, B]}$
(`lm:L2bndmij`, Remark 2): there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0)$, there is $C > 0$ independent of $N$, $h$,
$t \in [0, \log 2)$, $s_e \in [0, t]$, $A$, $B$, $i \neq j$, and $\tau$ with
$\mathbb{E}|m_{ij}^{[A, B]}|^{2+\varepsilon} \le C / N^{1 + \varepsilon/2}$. -/
theorem exists_eps_forall_skTwoPt_rpow_integral_uniform_le :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {t : ℝ}, t ∈ Set.Ico (0 : ℝ) (Real.log 2) →
        ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
          ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
            ∫ w, |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε) ∂skStdMeasure N ≤
              C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skDelta_skMag_rpow_integral_uniform_le
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun N h t ht s hs A B i j hij τ ↦ ?_⟩
  by_cases hi : i ∈ A ∪ B
  · have hz (w : SKBond N → ℝ) :
        |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε) = 0 := by
      rw [skTwoPt_eq_zero_of_mem_union _ h hi τ j, abs_zero, Real.zero_rpow (by linarith [hε.1])]
    simp_rw [hz, integral_zero]; positivity
  · have hiA : i ∉ A := fun hm ↦ hi (mem_union_left B hm)
    have hiB : i ∉ B := fun hm ↦ hi (mem_union_right A hm)
    have hpt (w : SKBond N → ℝ) :
        |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε) ≤
          |skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ| ^ (2 + ε) := by
      have hid := skTwoPt_eq_var_mul_delta (skScaledMatrix_symm s w) h hiA hiB τ j
      have hm1 : |1 - (skMag (skScaledMatrix s w) h A B τ i) ^ 2| ≤ 1 := by
        have hm := abs_le.mp (abs_skMag_le_one (skScaledMatrix s w) h A B τ i)
        rw [abs_le]; constructor <;> nlinarith
      have habs : |skTwoPt (skScaledMatrix s w) h A B τ i j| ≤
          |skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ| := by
        rw [hid, abs_mul]; simpa using mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
      exact Real.rpow_le_rpow (abs_nonneg _) habs (by linarith [hε.1])
    exact (integral_mono (integrable_skTwoPt_rpow s h A B i j τ hε.1)
      (integrable_skDelta_skMag_rpow s h A B i j τ hε.1) hpt).trans
      (hbdC N h ht hs A B hij hiA hiB τ)

/-- Fixed-$t$ $L^{2+\varepsilon}$ decay bound for two-point correlations $m_{ij}^{[A, B]}$
(`lm:L2bndmij`) for any $0 \le t < \log 2$. -/
theorem exists_eps_forall_skTwoPt_rpow_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
          ∫ w, |skTwoPt (skScaledMatrix s w) h A B τ i j| ^ (2 + ε) ∂skStdMeasure N ≤
            C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_rpow_integral_uniform_le
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j hij τ ↦ hbdC N h ⟨ht0, ht1⟩ hs A B hij τ⟩

/-- Arbitrary-probability-space $L^{2+\varepsilon}$ decay bound for two-point correlations
$m_{ij}^{[A, B]}$ (`lm:L2bndmij`), transferred from `skStdMeasure` via `integral_sk_eq_std`. -/
theorem exists_eps_forall_skTwoPt_rpow_integral_le_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
        {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) →
        (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N,
          HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
            (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
          ∫ ω, |skTwoPt (g ω) h A B τ i j| ^ (2 + ε) ∂P ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_rpow_integral_le ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h A B i j hij τ ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦ |skTwoPt M h A B τ i j| ^ (2 + ε)) :=
    ((contDiff_skTwoPt (n := 0) h A B τ i j).continuous.abs).rpow_const
      fun _ ↦ Or.inr (by linarith [hε.1])
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbdC N h (fun _ ↦ ⟨ht0, le_rfl⟩) A B hij τ

/-- Uniform $L^2$ decay bound $\mathbb{E}[(\delta_i m_j^{[A \cup \{i\}, B]})^2] \le C / N$ for
$0 \le t < \log 2$. -/
theorem skDelta_skMag_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
        ∫ w, (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skDelta_skMag_rpow_integral_le ht0 ht1
  let ε : ℝ := ε₀ / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨(2 / (2 + ε)) * C + ε / (2 + ε), by positivity, fun N h s hs A B i j hij hiA hiB τ ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by have := two_le_of_ne hij; exact_mod_cast (by omega : 0 < N)
  exact sq_integral_le_of_rpow_integral_le hNpos hε.1
    (integrable_skDelta_skMag_pow s h A B i j τ 2)
    (integrable_skDelta_skMag_rpow s h A B i j τ hε.1) (hbdC N h hs A B hij hiA hiB τ)

/-- Uniform $L^2$ decay bound $\mathbb{E}[(m_{ij}^{[A, B]})^2] \le C / N$ for $0 \le t < \log 2$.
-/
theorem skTwoPt_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
        ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 2 ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_rpow_integral_le ht0 ht1
  let ε : ℝ := ε₀ / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨(2 / (2 + ε)) * C + ε / (2 + ε), by positivity, fun N h s hs A B i j hij τ ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by have := two_le_of_ne hij; exact_mod_cast (by omega : 0 < N)
  exact sq_integral_le_of_rpow_integral_le hNpos hε.1
    (integrable_skTwoPt_pow s h A B i j τ 2) (integrable_skTwoPt_rpow s h A B i j τ hε.1)
    (hbdC N h hs A B hij τ)

/-- Uniform $L^4$ decay bound $\mathbb{E}[(\delta_i m_j^{[A \cup \{i\}, B]})^4] \le
C / N^{1 + \varepsilon/2}$ for $0 \le t < \log 2$. -/
theorem skDelta_skMag_pow_four_integral_rpow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → i ∉ A → i ∉ B →
          ∀ (τ : Fin N → Bool),
            ∫ w, (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ) ^ 4
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd⟩ := exists_eps_forall_skDelta_skMag_rpow_integral_le ht0 ht1
  refine ⟨min ε₁ 2, lt_min hε₁ zero_lt_two, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  refine ⟨C, hC, fun N h s hs A B i j hij hiA hiB τ ↦ ?_⟩
  have hbound := pow_four_integral_rpow_le_of_rpow_integral_le
    (le_trans hε.2.le (min_le_right _ _)) zero_le_one
    (integrable_skDelta_skMag_pow s h A B i j τ 4)
    (integrable_skDelta_skMag_rpow s h A B i j τ hε.1)
    (fun w ↦ abs_skDelta_skMag_le_one _ h A B i j τ) (hbdC N h hs A B hij hiA hiB τ)
  simpa only [Real.one_rpow, one_mul] using hbound

/-- Uniform $L^4$ decay bound $\mathbb{E}[(m_{ij}^{[A, B]})^4] \le C / N^{1 + \varepsilon/2}$
for $0 \le t < \log 2$. -/
theorem skTwoPt_pow_four_integral_rpow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
          ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 4 ∂skStdMeasure N ≤
            C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd⟩ := exists_eps_forall_skTwoPt_rpow_integral_le ht0 ht1
  refine ⟨min ε₁ 2, lt_min hε₁ zero_lt_two, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  refine ⟨(2 : ℝ) ^ (2 - ε) * C, mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hC,
    fun N h s hs A B i j hij τ ↦ ?_⟩
  exact pow_four_integral_rpow_le_of_rpow_integral_le
    (le_trans hε.2.le (min_le_right _ _)) zero_le_two
    (integrable_skTwoPt_pow s h A B i j τ 4) (integrable_skTwoPt_rpow s h A B i j τ hε.1)
    (fun w ↦ abs_skTwoPt_le _ h A B τ i j) (hbdC N h hs A B hij τ)

/-- Uniform $L^4$ decay bound $\mathbb{E}[(\delta_i m_j^{[A \cup \{i\}, B]})^4] \le C / N$ for
$0 \le t < \log 2$. -/
theorem skDelta_skMag_pow_four_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → i ∉ A → i ∉ B → ∀ (τ : Fin N → Bool),
        ∫ w, (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h (insert i A) B τ' j) τ) ^ 4
          ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := skDelta_skMag_pow_four_integral_rpow_le ht0 ht1
  let ε : ℝ := ε₀ / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j hij hiA hiB τ ↦
    div_rpow_le_div hij hε.1 hC.le (hbdC N h hs A B hij hiA hiB τ)⟩

/-- Uniform $L^4$ decay bound $\mathbb{E}[(m_{ij}^{[A, B]})^4] \le C / N$ for $0 \le t < \log 2$.
-/
theorem skTwoPt_pow_four_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
      ∀ (A B : Finset (Fin N)) {i j : Fin N}, i ≠ j → ∀ (τ : Fin N → Bool),
        ∫ w, (skTwoPt (skScaledMatrix s w) h A B τ i j) ^ 4 ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  let ε : ℝ := ε₀ / 2
  have hε : ε ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨by positivity, half_lt_self hε₀⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  exact ⟨C, hC, fun N h s hs A B i j hij τ ↦ div_rpow_le_div hij hε.1 hC.le (hbdC N h hs A B hij τ)⟩

end CorrelationDecayBounds

end Papers.arxiv_2102_10178
