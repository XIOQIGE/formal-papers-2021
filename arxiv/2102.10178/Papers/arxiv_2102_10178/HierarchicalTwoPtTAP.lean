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

public import Papers.arxiv_2102_10178.GaussianSK

import Papers.arxiv_2102_10178.CavityBounds
import Papers.arxiv_2102_10178.CavityRemovalTwoPt
import Papers.arxiv_2102_10178.ConditionalIdentities
import Papers.arxiv_2102_10178.Derivatives
import Papers.arxiv_2102_10178.PolyBounds

/-!
# Hierarchical Two-Point TAP Equations (`lm:hTAP2`)

The hierarchical two-point Thouless–Anderson–Palmer (TAP) equations (`lm:hTAP2`) at
$0 \le t < \log 2$ for the Sherrington–Kirkpatrick (SK) spin-glass model.

## Main declarations

- **Hierarchical two-point TAP equation (`lm:hTAP2`, repaired with `i ≠ j`)**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le_of_hasLaw`.

## Source correspondence

In `main.tex`:
- Section 4 (`lm:hTAP2`, `eq:TAP2bnd0`, `eq:TAP2bnd1`, lines 517–561):
  `exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le`,
  `exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le_of_hasLaw`.

## Formalization Notes

Lemma `lm:hTAP2` (`main.tex:517`) omits the off-diagonal condition `i ≠ j`, which is false at
`i = j`, `t = 0`, `h = 0` (`Papers.arxiv_2102_10178.errata_lm_hTAP2_false_without_ne` in
`Errata.lean`); the repaired statements `exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le`
and `exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le_of_hasLaw` include `i ≠ j`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset Filter
open scoped Topology

section Helpers

private lemma two_le_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)

private lemma div_pow_two_le_div_rpow {N : ℕ} (hN : 1 ≤ (N : ℝ)) {ε : ℝ} (hε : ε ≤ 2)
    {C : ℝ} (hC : 0 ≤ C) {x : ℝ} (hx : x ≤ C / (N : ℝ) ^ 2) :
    x ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
  have hpow : (N : ℝ) ^ (1 + ε / 2) ≤ (N : ℝ) ^ 2 := by
    simpa [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hN (by linarith : 1 + ε / 2 ≤ 2)
  exact hx.trans (div_le_div_of_nonneg_left hC (by positivity) hpow)

private lemma abs_sq_sub_sq_le_two_mul_abs_sub {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a ^ 2 - b ^ 2| ≤ 2 * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_add_le a b).trans (by linarith)) (abs_nonneg _)

private lemma skSymmetrize_skBondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (i l : Fin N) (y : ℝ) :
    skSymmetrize (skBondUpdate g i l y) = skBondUpdate g i l y :=
  skSymmetrize_eq_self (skBondUpdate_symm hsym i l y)

private lemma skTwoPt_update_not_mem {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (τ : Fin N → Bool) (b : Bool)
    (k j : Fin N) :
    skTwoPt g h A B (Function.update τ i b) k j = skTwoPt g h A B τ k j := by
  rw [skTwoPt_def, skTwoPt_def, skExpect_update_not_mem g h hiA,
    skMag_update_not_mem g h hiA, skMag_update_not_mem g h hiA]

private lemma int_rowScaled {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {F : (Fin N → Fin N → ℝ) → ℝ} (hF : PolyDerivBounded F) :
    Integrable (fun w ↦ F (skRowScaledMatrix i s r w)) (skStdMeasure N) := by
  simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hr]
  exact integrable_comp_skScaledMatrix_of_polyDerivBounded (skRowMulScale i s r) hF

private lemma skMag_rowScaled_eq_scaled {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) (h : ℝ) (τ' : Fin N → Bool) (k : Fin N) :
    skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' k =
      skMag (skScaledMatrix s w) h ∅ {i} τ' k := by
  have h0 := skMag_zeroRow_of_mem_right (skScaledMatrix s w) h
    (notMem_empty i) (mem_singleton_self i) τ' k
  have h0' := skMag_zeroRow_of_mem_right (skRowScaledMatrix i s r w) h
    (notMem_empty i) (mem_singleton_self i) τ' k
  have hzr : skZeroRow (skRowScaledMatrix i s r w) i = skZeroRow (skScaledMatrix s w) i := by
    ext a b; rw [skZeroRow_def, skZeroRow_def, skRowScaledMatrix_def, skScaledMatrix_def]
    split_ifs with h1
    · rfl
    · rcases lt_trichotomy a b with hab | rfl | hba
      · rw [skSymMatrix_lt _ hab, skSymMatrix_lt _ hab, skRowScale_def, ite_eq_right h1]
      · simp
      · rw [skSymMatrix_gt _ hba, skSymMatrix_gt _ hba, skRowScale_def, ite_eq_right (by tauto)]
  rw [← h0', hzr, h0]

private lemma skTwoPt_rowScaled_eq_scaled {N : ℕ} (i : Fin N) (s : SKBond N → ℝ) (r : ℝ)
    (w : SKBond N → ℝ) (h : ℝ) (τ' : Fin N → Bool) (k j : Fin N) :
    skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' k j =
      skTwoPt (skScaledMatrix s w) h ∅ {i} τ' k j := by
  have h0 := skTwoPt_zeroRow_of_mem_right (skScaledMatrix s w) h
    (notMem_empty i) (mem_singleton_self i) τ' k j
  have h0' := skTwoPt_zeroRow_of_mem_right (skRowScaledMatrix i s r w) h
    (notMem_empty i) (mem_singleton_self i) τ' k j
  have hzr : skZeroRow (skRowScaledMatrix i s r w) i = skZeroRow (skScaledMatrix s w) i := by
    ext a b; rw [skZeroRow_def, skZeroRow_def, skRowScaledMatrix_def, skScaledMatrix_def]
    split_ifs with h1
    · rfl
    · rcases lt_trichotomy a b with hab | rfl | hba
      · rw [skSymMatrix_lt _ hab, skSymMatrix_lt _ hab, skRowScale_def, ite_eq_right h1]
      · simp
      · rw [skSymMatrix_gt _ hba, skSymMatrix_gt _ hba, skRowScale_def, ite_eq_right (by tauto)]
  rw [← h0', hzr, h0]

private lemma skTwoPt_sub_linear_cavity_eq_delta {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i j : Fin N} (τ : Fin N → Bool) :
    let τp := Function.update τ i true
    let τm := Function.update τ i false
    let R (τ' : Fin N → Bool) (t : ℝ) : ℝ :=
      skMag g h {i} ∅ τ' j - skMag g h ∅ {i} τ' j -
        isingSpin (τ' i) * ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ' k j +
        (t / N) * ∑ k ∈ Finset.univ.erase i,
          skMag g h ∅ {i} τ' k * skTwoPt g h ∅ {i} τ' k j
    ∀ t : ℝ,
      skTwoPt g h ∅ ∅ τ i j - (1 - (skMag g h ∅ ∅ τ i) ^ 2) *
        ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j =
      (1 - (skMag g h ∅ ∅ τ i) ^ 2) * ((1 / 2 : ℝ) * (R τp t - R τm t)) := by
  intro τp τm R t
  have h2 := skTwoPt_eq_var_mul_delta hsym h (notMem_empty i) (notMem_empty i) τ j
  simp only [insert_empty_eq] at h2
  have hmp_m := (skMag_update_not_mem g h (B := {i}) (notMem_empty i) τ true j).symm
  have hmm_m := (skMag_update_not_mem g h (B := {i}) (notMem_empty i) τ false j).symm
  have hmkp (k : Fin N) := (skMag_update_not_mem g h (B := {i}) (notMem_empty i) τ true k).symm
  have hmkm (k : Fin N) := (skMag_update_not_mem g h (B := {i}) (notMem_empty i) τ false k).symm
  have htkp (k : Fin N) := (skTwoPt_update_not_mem g h (B := {i}) (notMem_empty i) τ true k j).symm
  have htkm (k : Fin N) := (skTwoPt_update_not_mem g h (B := {i}) (notMem_empty i) τ false k j).symm
  have hsp : isingSpin (τp i) = 1 := by simp [τp]
  have hsm : isingSpin (τm i) = -1 := by simp [τm]
  have hRdiff : (1 / 2 : ℝ) * (R τp t - R τm t) =
      skDelta i (fun τ' ↦ skMag g h {i} ∅ τ' j) τ -
        ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j := by
    dsimp [R]
    rw [hsp, hsm, one_mul, neg_one_mul, ← hmp_m, ← hmm_m, skDelta_def]
    have hs1 : ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τp k j =
        ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← htkp k]
    have hs2 : ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τm k j =
        ∑ k ∈ Finset.univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← htkm k]
    have hs3 : ∑ k ∈ Finset.univ.erase i, skMag g h ∅ {i} τp k * skTwoPt g h ∅ {i} τp k j =
        ∑ k ∈ Finset.univ.erase i, skMag g h ∅ {i} τ k * skTwoPt g h ∅ {i} τ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← hmkp k, ← htkp k]
    have hs4 : ∑ k ∈ Finset.univ.erase i, skMag g h ∅ {i} τm k * skTwoPt g h ∅ {i} τm k j =
        ∑ k ∈ Finset.univ.erase i, skMag g h ∅ {i} τ k * skTwoPt g h ∅ {i} τ k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← hmkm k, ← htkm k]
    rw [hs1, hs2, hs3, hs4]
    ring
  rw [h2, hRdiff, mul_sub]

private lemma skMag_cond_sub_removed_sq_integral_rowScale_eq {N : ℕ} (h : ℝ)
    {t : ℝ} {i k j : Fin N} (hkj : k = j) (τ' : Fin N → Bool) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {C_mag : ℝ}
    (hMag_bd : ∫ w, (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' j -
      skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' j) ^ 2 ∂skStdMeasure N ≤
      C_mag / (N : ℝ)) :
    ∫ w, (skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k j -
      skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k j) ^ 2 ∂skStdMeasure N ≤
      4 * C_mag / (N : ℝ) := by
  subst hkj
  have h_int := int_rowScaled i (fun _ ↦ t) hr.1 (((polyDerivBounded_skTwoPt h {i} ∅ τ' k k).sub
    (polyDerivBounded_skTwoPt h ∅ {i} τ' k k)).sq)
  have hm_int := int_rowScaled i (fun _ ↦ t) hr.1 (((polyDerivBounded_skMag h {i} ∅ τ' k).sub
    (polyDerivBounded_skMag h ∅ {i} τ' k)).sq)
  have hpt (w : SKBond N → ℝ) :
      (skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k k -
        skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k k) ^ 2 ≤
      4 * (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k -
        skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k) ^ 2 := by
    let g := skRowScaledMatrix i (fun _ ↦ t) r w
    rw [skTwoPt_self, skTwoPt_self]
    have habs := abs_sq_sub_sq_le_two_mul_abs_sub
      (abs_skMag_le_one g h {i} ∅ τ' k) (abs_skMag_le_one g h ∅ {i} τ' k)
    rw [show (1 - skMag g h {i} ∅ τ' k ^ 2) - (1 - skMag g h ∅ {i} τ' k ^ 2) =
      -(skMag g h {i} ∅ τ' k ^ 2 - skMag g h ∅ {i} τ' k ^ 2) by ring, neg_sq,
      ← sq_abs (skMag g h {i} ∅ τ' k ^ 2 - skMag g h ∅ {i} τ' k ^ 2),
      ← sq_abs (skMag g h {i} ∅ τ' k - skMag g h ∅ {i} τ' k)]
    nlinarith [abs_nonneg (skMag g h {i} ∅ τ' k ^ 2 - skMag g h ∅ {i} τ' k ^ 2),
      abs_nonneg (skMag g h {i} ∅ τ' k - skMag g h ∅ {i} τ' k)]
  have him := integral_mono h_int (hm_int.const_mul 4) hpt
  rw [integral_const_mul] at him
  exact him.trans ((mul_le_mul_of_nonneg_left hMag_bd (by norm_num)).trans_eq (by ring))

private lemma skMag_mul_skTwoPt_cond_sub_removed_self_sq_integral_rowScale_le
    {N : ℕ} (h : ℝ) {t : ℝ} {i k : Fin N} (τ' : Fin N → Bool) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) {C_mag : ℝ}
    (hMag_bd : ∫ w, (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k -
      skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k) ^ 2 ∂skStdMeasure N ≤
      C_mag / (N : ℝ)) :
    ∫ w, (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k *
        skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k k -
      skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k *
        skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k k) ^ 2
      ∂skStdMeasure N ≤ 9 * C_mag / (N : ℝ) := by
  have h_int := int_rowScaled i (fun _ ↦ t) hr.1 ((((polyDerivBounded_skMag h {i} ∅ τ' k).mul
    (polyDerivBounded_skTwoPt h {i} ∅ τ' k k)).sub
    ((polyDerivBounded_skMag h ∅ {i} τ' k).mul (polyDerivBounded_skTwoPt h ∅ {i} τ' k k))).sq)
  have hm_int := int_rowScaled i (fun _ ↦ t) hr.1 (((polyDerivBounded_skMag h {i} ∅ τ' k).sub
    (polyDerivBounded_skMag h ∅ {i} τ' k)).sq)
  have hpt (w : SKBond N → ℝ) :
      (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k *
        skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k k -
      skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k *
        skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k k) ^ 2 ≤
      9 * (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ' k -
        skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ' k) ^ 2 := by
    let g := skRowScaledMatrix i (fun _ ↦ t) r w
    let a := skMag g h {i} ∅ τ' k; let b := skMag g h ∅ {i} τ' k
    have ha : |a| ≤ 1 := abs_skMag_le_one g h {i} ∅ τ' k
    have hb : |b| ≤ 1 := abs_skMag_le_one g h ∅ {i} τ' k
    have hdiff : a * skTwoPt g h {i} ∅ τ' k k - b * skTwoPt g h ∅ {i} τ' k k =
        (a - b) * (1 - (a ^ 2 + a * b + b ^ 2)) := by rw [skTwoPt_self, skTwoPt_self]; ring
    have hpoly : |1 - (a ^ 2 + a * b + b ^ 2)| ≤ 3 := by
      have h1 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
      have h2 : b ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb]
      have h3 : |a * b| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h4 := abs_le.mp h3
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    have habs : |a * skTwoPt g h {i} ∅ τ' k k - b * skTwoPt g h ∅ {i} τ' k k| ≤ 3 * |a - b| := by
      rw [hdiff, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpoly (abs_nonneg _)
    rw [← sq_abs (a * skTwoPt g h {i} ∅ τ' k k - b * skTwoPt g h ∅ {i} τ' k k), ← sq_abs (a - b)]
    nlinarith [abs_nonneg (a * skTwoPt g h {i} ∅ τ' k k - b * skTwoPt g h ∅ {i} τ' k k),
      abs_nonneg (a - b)]
  have him := integral_mono h_int (hm_int.const_mul 9) hpt
  rw [integral_const_mul] at him
  exact him.trans ((mul_le_mul_of_nonneg_left hMag_bd (by norm_num)).trans_eq (by ring))

end Helpers

section HierarchicalTwoPtTAP

private lemma htap2_row_drift_sq_integral_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < Real.log 2) (h : ℝ) {i j : Fin N} (hij : i ≠ j) (τ' : Fin N → Bool)
    {ε C_mag C_two C_magTwo : ℝ} (hε2 : ε ≤ 2) (hC_mag : 0 ≤ C_mag) (hC_two : 0 ≤ C_two)
    (hC_magTwo : 0 ≤ C_magTwo)
    (hMag_bd : ∀ (k : Fin N), k ≠ i → ∀ (τ₀ : Fin N → Bool) (r : ℝ), r ∈ Set.Icc 0 1 →
      ∫ w, (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ₀ k -
        skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ₀ k) ^ 2 ∂skStdMeasure N ≤
        C_mag / (N : ℝ))
    (hTwo_bd : ∀ (k : Fin N), k ≠ i → k ≠ j → ∀ (τ₀ : Fin N → Bool) (r : ℝ), r ∈ Set.Icc 0 1 →
      ∫ w, (skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ₀ k j -
        skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ₀ k j) ^ 2 ∂skStdMeasure N ≤
        C_two / (N : ℝ) ^ (1 + ε / 2))
    (hMagTwo_bd : ∀ (k : Fin N), k ≠ i → k ≠ j → ∀ (τ₀ : Fin N → Bool) (r : ℝ),
      r ∈ Set.Icc 0 1 →
      ∫ w, (skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ₀ k *
          skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h {i} ∅ τ₀ k j -
        skMag (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ₀ k *
          skTwoPt (skRowScaledMatrix i (fun _ ↦ t) r w) h ∅ {i} τ₀ k j) ^ 2 ∂skStdMeasure N ≤
        C_magTwo / (N : ℝ) ^ (1 + ε / 2)) :
    let K_tap : ℝ :=
      Real.exp (Real.log 2 + 1 / 2) * (Real.log 2 * (26 * C_mag + 2 * C_two + 2 * C_magTwo))
    ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h {i} ∅ τ' j -
        skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' j -
        isingSpin (τ' i) * ∑ k ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i k *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' k j +
        (t / N) * ∑ k ∈ Finset.univ.erase i,
          skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' k *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' k j) ^ 2 ∂skStdMeasure N ≤
      K_tap / (N : ℝ) ^ (1 + ε / 2) := by
  intro K_tap
  let s : SKBond N → ℝ := fun _ ↦ t
  have hs : ∀ e, s e ∈ Set.Icc 0 t := fun _ ↦ ⟨ht0, le_rfl⟩
  let R : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    skMag (skSymmetrize g) h {i} ∅ τ' j - skMag (skSymmetrize g) h ∅ {i} τ' j -
      isingSpin (τ' i) * ∑ k ∈ Finset.univ.erase i,
        g i k * skTwoPt (skSymmetrize g) h ∅ {i} τ' k j
  let Bfn : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    (t / N) * ∑ k ∈ Finset.univ.erase i,
      skMag (skSymmetrize g) h ∅ {i} τ' k * skTwoPt (skSymmetrize g) h ∅ {i} τ' k j
  have hR_pdb : PolyDerivBounded R :=
    ((polyDerivBounded_skMag h {i} ∅ τ' j).comp_clm (skSymmetrizeCLM N)).sub
      ((polyDerivBounded_skMag h ∅ {i} τ' j).comp_clm (skSymmetrizeCLM N)) |>.sub
      ((polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦
        (polyDerivBounded_entry i k).mul
          ((polyDerivBounded_skTwoPt h ∅ {i} τ' k j).comp_clm (skSymmetrizeCLM N))).smul
        (isingSpin (τ' i)))
  have hB_pdb : PolyDerivBounded Bfn :=
    (polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦
      ((polyDerivBounded_skMag h ∅ {i} τ' k).comp_clm (skSymmetrizeCLM N)).mul
        ((polyDerivBounded_skTwoPt h ∅ {i} τ' k j).comp_clm (skSymmetrizeCLM N))).smul (t / N)
  let Φ₁ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦ R g ^ 2
  let Φ₂ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦ R g * Bfn g
  let ψ₁ : ℝ → ℝ := fun r ↦ ∫ w, Φ₁ (skRowScaledMatrix i s r w) ∂skStdMeasure N
  let ψ₂ : ℝ → ℝ := fun r ↦ ∫ w, Φ₂ (skRowScaledMatrix i s r w) ∂skStdMeasure N
  let ψ₁' : ℝ → ℝ := fun r ↦ r * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
    ∫ w, deriv (deriv (fun y ↦ Φ₁ (skBondUpdate (skRowScaledMatrix i s r w) i l y)))
      (skRowScaledMatrix i s r w i l) ∂skStdMeasure N
  let ψ₂' : ℝ → ℝ := fun r ↦ r * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
    ∫ w, deriv (deriv (fun y ↦ Φ₂ (skBondUpdate (skRowScaledMatrix i s r w) i l y)))
      (skRowScaledMatrix i s r w i l) ∂skStdMeasure N
  have hψ₁_deriv (r : ℝ) : HasDerivAt ψ₁ (ψ₁' r) r :=
    integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i (fun _ ↦ ht0) hR_pdb.sq r
  have hψ₂_deriv (r : ℝ) : HasDerivAt ψ₂ (ψ₂' r) r :=
    integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i (fun _ ↦ ht0) (hR_pdb.mul hB_pdb) r
  let C_B : ℝ := ∫ w, Bfn (skScaledMatrix s w) ^ 2 ∂skStdMeasure N
  have hB_row (r : ℝ) (w : SKBond N → ℝ) :
      Bfn (skRowScaledMatrix i s r w) = Bfn (skScaledMatrix s w) := by
    dsimp [Bfn]; rw [skSymmetrize_skRowScaledMatrix, skSymmetrize_skScaledMatrix]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [skMag_rowScaled_eq_scaled, skTwoPt_rowScaled_eq_scaled]
  let φ : ℝ → ℝ := fun r ↦ ψ₁ r + 2 * r ^ 2 * ψ₂ r + r ^ 4 * C_B
  have hφ_eq (r : ℝ) (hr : 0 ≤ r) : φ r = ∫ w, (R (skRowScaledMatrix i s r w) +
      r ^ 2 * Bfn (skRowScaledMatrix i s r w)) ^ 2 ∂skStdMeasure N := by
    have int1 := int_rowScaled i s hr hR_pdb.sq
    have int2 := int_rowScaled i s hr (hR_pdb.mul hB_pdb)
    have intB := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB_pdb.sq
    have hpt (w : SKBond N → ℝ) :
        (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) ^ 2 =
        Φ₁ (skRowScaledMatrix i s r w) + 2 * r ^ 2 * Φ₂ (skRowScaledMatrix i s r w) +
          r ^ 4 * Bfn (skScaledMatrix s w) ^ 2 := by
      dsimp [Φ₁, Φ₂]; rw [hB_row r w]; ring
    simp_rw [hpt]
    rw [integral_add (int1.fun_add (int2.const_mul (2 * r ^ 2))) (intB.const_mul (r ^ 4)),
      integral_add int1 (int2.const_mul (2 * r ^ 2)), integral_const_mul, integral_const_mul]
  have hB_bond (g : Fin N → Fin N → ℝ) {l : Fin N} (hl : l ≠ i) (y : ℝ) :
      Bfn (skBondUpdate g i l y) = Bfn (skBondUpdate g i l 0) := by
    dsimp [Bfn]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym_comm (z : ℝ) : skSymmetrize (skBondUpdate g i l z) =
        skBondUpdate (skSymmetrize g) i l z := by
      ext a b; simp only [skSymmetrize_def, skBondUpdate_def]
      by_cases ha : (a = i ∧ b = l) ∨ (a = l ∧ b = i)
      · have hb : (b = i ∧ a = l) ∨ (b = l ∧ a = i) := by tauto
        simp [ha, hb]; ring
      · have hb : ¬((b = i ∧ a = l) ∨ (b = l ∧ a = i)) := by tauto
        simp [ha, hb]
    rw [hsym_comm y, hsym_comm 0,
      skMag_bondUpdate_of_mem_right (skSymmetrize g) h hl.symm
        (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ' k y,
      skTwoPt_bondUpdate_of_mem_right (skSymmetrize g) h hl.symm
        (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ' k j y]
  have hR_deriv (g : Fin N → Fin N → ℝ) (hsym : ∀ a b, g b a = g a b) {l : Fin N}
      (hl : l ≠ i) (y : ℝ) :
      HasDerivAt (fun y' ↦ R (skBondUpdate g i l y'))
        (isingSpin (τ' i) * (skTwoPt (skBondUpdate g i l y) h {i} ∅ τ' l j -
          skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j)) y := by
    have hl_not : l ∉ ({i} : Finset (Fin N)) ∪ ∅ := by simp [hl]
    have hconst_mr (y' : ℝ) := skMag_bondUpdate_of_mem_right g h hl.symm
      (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ' j y'
    have hconst_tr (k : Fin N) (y' : ℝ) := skTwoPt_bondUpdate_of_mem_right g h hl.symm
      (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ' k j y'
    have hsum_upd (y' : ℝ) :
        (∑ k ∈ Finset.univ.erase i, skBondUpdate g i l y' i k *
          skTwoPt (skBondUpdate g i l y') h ∅ {i} τ' k j) =
        (∑ k ∈ Finset.univ.erase i, if k = l then y' * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j
          else g i k * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' k j) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [hconst_tr k y']
      by_cases hkl : k = l
      · subst hkl; simp
      · simp only [hkl, ↓reduceIte]; congr 1
        exact skBondUpdate_of_ne g y' (fun h0 ↦ hkl h0.2) (fun h0 ↦ hki h0.2)
    have hfn : (fun y' ↦ R (skBondUpdate g i l y')) = fun y' ↦
        skMag (skBondUpdate g i l y') h {i} ∅ τ' j -
        skMag (skBondUpdate g i l 0) h ∅ {i} τ' j -
        isingSpin (τ' i) * ∑ k ∈ Finset.univ.erase i,
          if k = l then y' * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j
          else g i k * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' k j := funext fun y' ↦ by
      simp only [R, skSymmetrize_skBondUpdate hsym, hconst_mr, hsum_upd]
    rw [hfn]
    have hm := hasDerivAt_skMag_bondUpdate_cond g h hl.symm (mem_singleton_self i) hl_not τ' j y
    have hsum_d : HasDerivAt (fun y' ↦ ∑ k ∈ Finset.univ.erase i,
          if k = l then y' * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j
          else g i k * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' k j)
        (skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j) y := by
      have hmem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩
      have hsum_eq : (fun y' ↦ ∑ k ∈ Finset.univ.erase i,
            if k = l then y' * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j
            else g i k * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' k j) =
          fun y' ↦ y' * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j +
            ∑ k ∈ (Finset.univ.erase i).erase l,
              g i k * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' k j := funext fun y' ↦ by
        rw [← Finset.add_sum_erase _ _ hmem]
        simp only [↓reduceIte]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        exact ite_eq_right (Finset.ne_of_mem_erase hk)
      rw [hsum_eq]
      simpa using
        ((hasDerivAt_id y).mul_const (skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j)).add_const
          (∑ k ∈ (Finset.univ.erase i).erase l,
            g i k * skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' k j)
    refine ((hm.sub_const _).sub (hsum_d.const_mul (isingSpin (τ' i)))).congr_deriv ?_
    rw [skTwoPt_symm (skBondUpdate g i l y) h {i} ∅ τ' j l]; ring
  have hR_dd (g : Fin N → Fin N → ℝ) (hsym : ∀ a b, g b a = g a b) {l : Fin N}
      (hl : l ≠ i) (y : ℝ) :
      HasDerivAt (fun y' ↦ isingSpin (τ' i) * (skTwoPt (skBondUpdate g i l y') h {i} ∅ τ' l j -
          skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j))
        (-2 * skMag (skBondUpdate g i l y) h {i} ∅ τ' l *
          skTwoPt (skBondUpdate g i l y) h {i} ∅ τ' l j) y := by
    have hl_not : l ∉ ({i} : Finset (Fin N)) ∪ ∅ := by simp [hl]
    have h2 := hasDerivAt_skTwoPt_bondUpdate_cond g h hl.symm (mem_singleton_self i) hl_not τ' l j y
    rw [skThreePt_self_fst_thd] at h2
    refine ((h2.sub_const _).const_mul (isingSpin (τ' i))).congr_deriv ?_
    have hsq : isingSpin (τ' i) * isingSpin (τ' i) = 1 := by rw [← sq, isingSpin_sq]
    linear_combination (-2 * skMag (skBondUpdate g i l y) h {i} ∅ τ' l *
      skTwoPt (skBondUpdate g i l y) h {i} ∅ τ' l j) * hsq
  have hdd_Φ₁ (g : Fin N → Fin N → ℝ) (hsym : ∀ a b, g b a = g a b) {l : Fin N} (hl : l ≠ i) :
      deriv (deriv (fun y ↦ Φ₁ (skBondUpdate g i l y))) (g i l) =
        2 * (skTwoPt g h {i} ∅ τ' l j - skTwoPt g h ∅ {i} τ' l j) ^ 2 +
        2 * R g * (-2 * skMag g h {i} ∅ τ' l * skTwoPt g h {i} ∅ τ' l j) := by
    have hcomp := deriv_deriv_comp_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
      (fun x ↦ by simpa using (hasDerivAt_id x).const_mul 2)
      (hR_deriv g hsym hl) (hR_dd g hsym hl) (g i l)
    have htr_self := skTwoPt_bondUpdate_of_mem_right g h hl.symm
      (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ' l j (g i l)
    rw [skBondUpdate_apply_self hsym i l] at hcomp htr_self
    dsimp [Φ₁]; rw [hcomp, ← htr_self, mul_pow, isingSpin_sq, one_mul]
  have hdd_Φ₂ (g : Fin N → Fin N → ℝ) (hsym : ∀ a b, g b a = g a b) {l : Fin N} (hl : l ≠ i) :
      deriv (deriv (fun y ↦ Φ₂ (skBondUpdate g i l y))) (g i l) =
        Bfn g * (-2 * skMag g h {i} ∅ τ' l * skTwoPt g h {i} ∅ τ' l j) := by
    have hfn : (fun y ↦ Φ₂ (skBondUpdate g i l y)) = fun y ↦
        Bfn (skBondUpdate g i l 0) * R (skBondUpdate g i l y) := funext fun y ↦ by
      dsimp [Φ₂]; rw [hB_bond g hl y, mul_comm]
    rw [hfn]
    have h1 (y : ℝ) : HasDerivAt (fun y' ↦ Bfn (skBondUpdate g i l 0) * R (skBondUpdate g i l y'))
        (Bfn (skBondUpdate g i l 0) * (isingSpin (τ' i) *
          (skTwoPt (skBondUpdate g i l y) h {i} ∅ τ' l j -
            skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j))) y :=
      (hR_deriv g hsym hl y).const_mul _
    have h2 : HasDerivAt (fun y' ↦ Bfn (skBondUpdate g i l 0) * (isingSpin (τ' i) *
          (skTwoPt (skBondUpdate g i l y') h {i} ∅ τ' l j -
            skTwoPt (skBondUpdate g i l 0) h ∅ {i} τ' l j)))
        (Bfn (skBondUpdate g i l 0) * (-2 * skMag (skBondUpdate g i l (g i l)) h {i} ∅ τ' l *
          skTwoPt (skBondUpdate g i l (g i l)) h {i} ∅ τ' l j)) (g i l) :=
      (hR_dd g hsym hl (g i l)).const_mul _
    rw [deriv_deriv_of_hasDerivAt_global h1 h2, ← hB_bond g hl (g i l),
      skBondUpdate_apply_self hsym i l]
  let φ' : ℝ → ℝ := fun r ↦ ψ₁' r + (4 * r * ψ₂ r + 2 * r ^ 2 * ψ₂' r) + 4 * r ^ 3 * C_B
  have hφ_deriv (r : ℝ) : HasDerivAt φ (φ' r) r := by
    have h2r : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul 2).congr_deriv (by ring)
    have h4r : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * r ^ 3) r := by
      simpa using hasDerivAt_pow 4 r
    exact (hψ₁_deriv r).add ((h2r.mul (hψ₂_deriv r)).congr_deriv (by ring)) |>.add
      ((h4r.mul_const C_B).congr_deriv (by ring))
  let α : ℝ := t + 1 / 2
  let K_err : ℝ := 26 * C_mag + 2 * C_two + 2 * C_magTwo
  let β : ℝ := (t * K_err / (N : ℝ) ^ (1 + ε / 2)) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hφ_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, φ' r ≤ 2 * r * (α * φ r + β) := fun r hr ↦ by
    have hint_diff2 (l : Fin N) := int_rowScaled i s hr.1
      (((polyDerivBounded_skTwoPt h {i} ∅ τ' l j).sub
        (polyDerivBounded_skTwoPt h ∅ {i} τ' l j)).sq)
    have hint_Z := int_rowScaled i s hr.1 ((hR_pdb.add (hB_pdb.smul (r ^ 2))).sq)
    have hint_diff_mt (l : Fin N) := int_rowScaled i s hr.1
      ((((polyDerivBounded_skMag h {i} ∅ τ' l).mul (polyDerivBounded_skTwoPt h {i} ∅ τ' l j)).sub
        ((polyDerivBounded_skMag h ∅ {i} τ' l).mul
          (polyDerivBounded_skTwoPt h ∅ {i} τ' l j))).sq)
    have hint_RB := int_rowScaled i s hr.1 (hR_pdb.mul hB_pdb)
    have hint_B2 := integrable_comp_skScaledMatrix_of_polyDerivBounded s hB_pdb.sq
    have hψ₁'_eq : ψ₁' r = 2 * r * ∑ l ∈ Finset.univ.erase i, (t / N) *
        ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
            skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N +
        r * ∑ l ∈ Finset.univ.erase i, (t / N) *
          ∫ w, 2 * R (skRowScaledMatrix i s r w) *
            (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N := by
      dsimp [ψ₁']
      have hterm (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
          (skSymMatrix s i l / N) *
            ∫ w, deriv (deriv (fun y ↦ Φ₁ (skBondUpdate (skRowScaledMatrix i s r w) i l y)))
              (skRowScaledMatrix i s r w i l) ∂skStdMeasure N =
          2 * (t / N) * ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
              skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N +
          (t / N) * ∫ w, 2 * R (skRowScaledMatrix i s r w) *
              (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N := by
        have hli : l ≠ i := Finset.ne_of_mem_erase hl
        rw [skSymMatrix_skBondOfNe s hli]
        simp_rw [fun w ↦ hdd_Φ₁ (skRowScaledMatrix i s r w) (skRowScaledMatrix_symm i s r w) hli]
        have hint_b : Integrable (fun w ↦ 2 * R (skRowScaledMatrix i s r w) *
            (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j)) (skStdMeasure N) :=
          (int_rowScaled i s hr.1 ((hR_pdb.smul 2).mul
            (((polyDerivBounded_skMag h {i} ∅ τ' l).mul
              (polyDerivBounded_skTwoPt h {i} ∅ τ' l j)).smul (-2)))).congr
            (ae_of_all _ fun w ↦ by ring)
        rw [integral_add ((hint_diff2 l).const_mul 2) hint_b, integral_const_mul]
        dsimp [s]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, mul_add]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hψ₂'_eq : ψ₂' r = r * ∑ l ∈ Finset.univ.erase i, (t / N) *
        ∫ w, Bfn (skRowScaledMatrix i s r w) *
          (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
            skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N := by
      dsimp [ψ₂']; congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      rw [skSymMatrix_skBondOfNe s hli]
      simp_rw [fun w ↦ hdd_Φ₂ (skRowScaledMatrix i s r w) (skRowScaledMatrix_symm i s r w) hli]
      dsimp [s]
    have hφ'_eq : φ' r = 2 * r * (∑ l ∈ Finset.univ.erase i, (t / N) *
        ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
            skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N -
        2 * ∑ l ∈ Finset.univ.erase i, (t / N) *
          ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
              skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N) := by
      have hB_int_eq : (4 * r * ψ₂ r + 4 * r ^ 3 * C_B) = 4 * r *
          ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            Bfn (skRowScaledMatrix i s r w) ∂skStdMeasure N := by
        have hpt (w : SKBond N → ℝ) :
            (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              Bfn (skRowScaledMatrix i s r w) =
            Φ₂ (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skScaledMatrix s w) ^ 2 := by
          dsimp [Φ₂]; rw [hB_row r w]; ring
        simp_rw [hpt]
        rw [integral_add hint_RB (hint_B2.const_mul (r ^ 2)), integral_const_mul]
        dsimp [ψ₂, C_B]; ring
      have hB_split (w : SKBond N → ℝ) :
          (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            Bfn (skRowScaledMatrix i s r w) =
          ∑ l ∈ Finset.univ.erase i, (t / N) *
            ((R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j)) := by
        dsimp [Bfn]; rw [skSymmetrize_skRowScaledMatrix, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hint_Bsum (l : Fin N) (_ : l ∈ Finset.univ.erase i) :=
        int_rowScaled i s hr.1 (((hR_pdb.add (hB_pdb.smul (r ^ 2))).mul
          ((polyDerivBounded_skMag h ∅ {i} τ' l).mul
            (polyDerivBounded_skTwoPt h ∅ {i} τ' l j))).smul (t / N))
      simp_rw [hB_split] at hB_int_eq
      rw [integral_finsetSum _ hint_Bsum] at hB_int_eq
      have hcross_combine :
          r * ∑ l ∈ Finset.univ.erase i, (t / N) *
            ∫ w, 2 * R (skRowScaledMatrix i s r w) *
              (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N +
          2 * r ^ 2 * ψ₂' r =
          -4 * r * ∑ l ∈ Finset.univ.erase i, (t / N) *
            ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N := by
        rw [hψ₂'_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hstep (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
            r * (t / N * ∫ w, 2 * R (skRowScaledMatrix i s r w) *
                (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N) +
              2 * r ^ 2 * (r * (t / N * ∫ w, Bfn (skRowScaledMatrix i s r w) *
                (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N)) =
            -4 * r * (t / N * ∫ w, (R (skRowScaledMatrix i s r w) +
                r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N) := by
          have int_a : Integrable (fun w ↦ 2 * R (skRowScaledMatrix i s r w) *
              (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j)) (skStdMeasure N) :=
            (int_rowScaled i s hr.1 ((hR_pdb.smul 2).mul
              (((polyDerivBounded_skMag h {i} ∅ τ' l).mul
                (polyDerivBounded_skTwoPt h {i} ∅ τ' l j)).smul (-2)))).congr
              (ae_of_all _ fun w ↦ by ring)
          have int_b : Integrable (fun w ↦ Bfn (skRowScaledMatrix i s r w) *
              (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j)) (skStdMeasure N) :=
            (int_rowScaled i s hr.1 (hB_pdb.mul
              (((polyDerivBounded_skMag h {i} ∅ τ' l).mul
                (polyDerivBounded_skTwoPt h {i} ∅ τ' l j)).smul (-2)))).congr
              (ae_of_all _ fun w ↦ by ring)
          have heq_l : ∫ w, 2 * R (skRowScaledMatrix i s r w) *
                (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N +
              2 * r ^ 2 * ∫ w, Bfn (skRowScaledMatrix i s r w) *
                (-2 * skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N =
              -4 * ∫ w, (R (skRowScaledMatrix i s r w) +
                  r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
                (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N := by
            rw [← integral_const_mul, ← integral_add int_a (int_b.const_mul (2 * r ^ 2)),
              ← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun w ↦ by ring)
          linear_combination r * (t / N) * heq_l
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hstep
      have h4r : (-4 * r * ∑ l ∈ Finset.univ.erase i, (t / N) *
            ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N +
          4 * r * ∑ l ∈ Finset.univ.erase i,
            ∫ w, (t / N) *
              ((R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
                (skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j)) ∂skStdMeasure N) =
          -4 * r * ∑ l ∈ Finset.univ.erase i, (t / N) *
            ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
                skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N := by
        have hsub_sum : (∑ l ∈ Finset.univ.erase i,
              ∫ w, (t / N) * ((R (skRowScaledMatrix i s r w) +
                  r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
                (skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j)) ∂skStdMeasure N) =
            ∑ l ∈ Finset.univ.erase i, (t / N) *
              ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
                (skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N :=
          Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
        rw [hsub_sum]
        set S₁ := ∑ l ∈ Finset.univ.erase i, (t / N) *
          ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N
        set S₂ := ∑ l ∈ Finset.univ.erase i, (t / N) *
          ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            (skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N
        rw [show -4 * r * S₁ + 4 * r * S₂ = -4 * r * (S₁ - S₂) by ring]
        refine congrArg (-4 * r * ·) ?_
        dsimp [S₁, S₂]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have ha := int_rowScaled i s hr.1 ((hR_pdb.add (hB_pdb.smul (r ^ 2))).mul
          ((polyDerivBounded_skMag h {i} ∅ τ' l).mul
            (polyDerivBounded_skTwoPt h {i} ∅ τ' l j)))
        have hb := int_rowScaled i s hr.1 ((hR_pdb.add (hB_pdb.smul (r ^ 2))).mul
          ((polyDerivBounded_skMag h ∅ {i} τ' l).mul
            (polyDerivBounded_skTwoPt h ∅ {i} τ' l j)))
        rw [← mul_sub, ← integral_sub ha hb]
        congr 1; exact integral_congr_ae (ae_of_all _ fun w ↦ by ring)
      calc φ' r = (ψ₁' r + 2 * r ^ 2 * ψ₂' r) + (4 * r * ψ₂ r + 4 * r ^ 3 * C_B) := by
            dsimp [φ']; ring
        _ = 2 * r * ∑ l ∈ Finset.univ.erase i, (t / N) *
              ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N +
            (-4 * r * ∑ l ∈ Finset.univ.erase i, (t / N) *
              ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
                (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j) ∂skStdMeasure N +
            4 * r * ∑ l ∈ Finset.univ.erase i,
              ∫ w, (t / N) * ((R (skRowScaledMatrix i s r w) +
                  r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
                (skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j)) ∂skStdMeasure N) := by
            rw [hψ₁'_eq, add_assoc]
            linear_combination hcross_combine + hB_int_eq
        _ = _ := by rw [h4r]; ring
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN
    have hsum1 : (∑ l ∈ Finset.univ.erase i, (t / N) *
        ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
            skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N) ≤
        t * (4 * C_mag + C_two) / (N : ℝ) ^ (1 + ε / 2) := by
      have hterm1 (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
          (t / N) * ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
              skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N ≤
            (if l = j then (t / N) * (4 * C_mag / N) else 0) +
              (if l ≠ j then (t / N) * (C_two / (N : ℝ) ^ (1 + ε / 2)) else 0) := by
        have hli : l ≠ i := Finset.ne_of_mem_erase hl
        by_cases hlj : l = j
        · subst hlj
          simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero]
          have h4 := skMag_cond_sub_removed_sq_integral_rowScale_eq h rfl τ' hr
            (hMag_bd l hli τ' r hr)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
        · simp only [hlj, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]
          exact mul_le_mul_of_nonneg_left (hTwo_bd l hli hlj τ' r hr) (by positivity)
      have hs1 := (Finset.sum_le_sum hterm1).trans_eq Finset.sum_add_distrib
      have ha1 : (∑ l ∈ Finset.univ.erase i, if l = j then (t / N) * (4 * C_mag / N) else 0) ≤
          4 * t * C_mag / (N : ℝ) ^ (1 + ε / 2) := by
        rw [Finset.sum_ite_eq']
        have hle : (if j ∈ Finset.univ.erase i then (t / N) * (4 * C_mag / N) else 0) ≤
            4 * t * C_mag / (N : ℝ) ^ 2 := by
          split_ifs <;> [exact le_of_eq (by ring); positivity]
        exact div_pow_two_le_div_rpow hN hε2 (by positivity) hle
      have hb1 : (∑ l ∈ Finset.univ.erase i,
            if l ≠ j then (t / N) * (C_two / (N : ℝ) ^ (1 + ε / 2)) else 0) ≤
          t * C_two / (N : ℝ) ^ (1 + ε / 2) := by
        have hc : 0 ≤ (t / N) * (C_two / (N : ℝ) ^ (1 + ε / 2)) := by positivity
        calc _ ≤ ∑ _ ∈ Finset.univ.erase i, (t / N) * (C_two / (N : ℝ) ^ (1 + ε / 2)) :=
              Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hc]
          _ ≤ (N : ℝ) * ((t / N) * (C_two / (N : ℝ) ^ (1 + ε / 2))) := by
              simpa using mul_le_mul_of_nonneg_right hcard hc
          _ = t * C_two / (N : ℝ) ^ (1 + ε / 2) := by field_simp [hNpos.ne']
      calc _ ≤ _ := hs1
        _ ≤ 4 * t * C_mag / (N : ℝ) ^ (1 + ε / 2) + t * C_two / (N : ℝ) ^ (1 + ε / 2) :=
              add_le_add ha1 hb1
        _ = t * (4 * C_mag + C_two) / (N : ℝ) ^ (1 + ε / 2) := by ring
    have hsum2 : -2 * ∑ l ∈ Finset.univ.erase i, (t / N) *
        ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
          (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
            skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
            skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N ≤
        t * φ r + t * (9 * C_mag + C_magTwo) / (N : ℝ) ^ (1 + ε / 2) := by
      have hterm2 (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
          -2 * ((t / N) * ∫ w, (R (skRowScaledMatrix i s r w) +
              r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
              skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N) ≤
          (t / N) * φ r +
            (if l = j then (t / N) * (9 * C_mag / N) else 0) +
            (if l ≠ j then (t / N) * (C_magTwo / (N : ℝ) ^ (1 + ε / 2)) else 0) := by
        have hli : l ≠ i := Finset.ne_of_mem_erase hl
        have hpt (w : SKBond N → ℝ) :
            -2 * ((t / N) * ((R (skRowScaledMatrix i s r w) +
                r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
                skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j))) ≤
            (t / N) * (R (skRowScaledMatrix i s r w) +
                r ^ 2 * Bfn (skRowScaledMatrix i s r w)) ^ 2 +
              (t / N) * (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
                skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 := by
          let z := R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)
          let d := skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
            skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j
          have hsq : 0 ≤ (t / N) * (z + d) ^ 2 := mul_nonneg (div_nonneg ht0 hNpos.le) (sq_nonneg _)
          nlinarith
        have hint_lhs := int_rowScaled i s hr.1 ((((hR_pdb.add (hB_pdb.smul (r ^ 2))).mul
          (((polyDerivBounded_skMag h {i} ∅ τ' l).mul (polyDerivBounded_skTwoPt h {i} ∅ τ' l j)).sub
            ((polyDerivBounded_skMag h ∅ {i} τ' l).mul
              (polyDerivBounded_skTwoPt h ∅ {i} τ' l j)))).smul (t / N)).smul (-2))
        have him := integral_mono hint_lhs
          ((hint_Z.const_mul (t / N)).fun_add ((hint_diff_mt l).const_mul (t / N))) hpt
        rw [integral_const_mul, integral_const_mul,
          integral_add (hint_Z.const_mul (t / N)) ((hint_diff_mt l).const_mul (t / N)),
          integral_const_mul, integral_const_mul, ← hφ_eq r hr.1] at him
        by_cases hlj : l = j
        · subst hlj; simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero]
          have h9 := skMag_mul_skTwoPt_cond_sub_removed_self_sq_integral_rowScale_le h τ' hr
            (hMag_bd l hli τ' r hr)
          have h9' := mul_le_mul_of_nonneg_left h9 (div_nonneg ht0 hNpos.le)
          linarith
        · simp only [hlj, ↓reduceIte, add_zero, ne_eq, not_false_eq_true]
          have hm2 := mul_le_mul_of_nonneg_left (hMagTwo_bd l hli hlj τ' r hr)
            (div_nonneg ht0 hNpos.le)
          linarith
      have hs2 : -2 * ∑ l ∈ Finset.univ.erase i, (t / N) *
          ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
            (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
              skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N ≤
          (∑ _ ∈ Finset.univ.erase i, (t / N) * φ r) +
            (∑ l ∈ Finset.univ.erase i, if l = j then (t / N) * (9 * C_mag / N) else 0) +
            (∑ l ∈ Finset.univ.erase i,
              if l ≠ j then (t / N) * (C_magTwo / (N : ℝ) ^ (1 + ε / 2)) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hterm2
      have hφ_nn : 0 ≤ φ r := by rw [hφ_eq r hr.1]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have ha2 : (∑ _ ∈ Finset.univ.erase i, (t / N) * φ r) ≤ t * φ r := by
        calc _ ≤ (N : ℝ) * ((t / N) * φ r) := by
              simpa using mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = t * φ r := by field_simp [hNpos.ne']
      have hb2 : (∑ l ∈ Finset.univ.erase i, if l = j then (t / N) * (9 * C_mag / N) else 0) ≤
          9 * t * C_mag / (N : ℝ) ^ (1 + ε / 2) := by
        rw [Finset.sum_ite_eq']
        have hle : (if j ∈ Finset.univ.erase i then (t / N) * (9 * C_mag / N) else 0) ≤
            9 * t * C_mag / (N : ℝ) ^ 2 := by
          split_ifs <;> [exact le_of_eq (by ring); positivity]
        exact div_pow_two_le_div_rpow hN hε2 (by positivity) hle
      have hc2 : (∑ l ∈ Finset.univ.erase i,
            if l ≠ j then (t / N) * (C_magTwo / (N : ℝ) ^ (1 + ε / 2)) else 0) ≤
          t * C_magTwo / (N : ℝ) ^ (1 + ε / 2) := by
        have hc : 0 ≤ (t / N) * (C_magTwo / (N : ℝ) ^ (1 + ε / 2)) := by positivity
        calc _ ≤ ∑ _ ∈ Finset.univ.erase i, (t / N) * (C_magTwo / (N : ℝ) ^ (1 + ε / 2)) :=
              Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact hc]
          _ ≤ (N : ℝ) * ((t / N) * (C_magTwo / (N : ℝ) ^ (1 + ε / 2))) := by
              simpa using mul_le_mul_of_nonneg_right hcard hc
          _ = t * C_magTwo / (N : ℝ) ^ (1 + ε / 2) := by field_simp [hNpos.ne']
      calc _ ≤ _ := hs2
        _ ≤ t * φ r + 9 * t * C_mag / (N : ℝ) ^ (1 + ε / 2) +
              t * C_magTwo / (N : ℝ) ^ (1 + ε / 2) := add_le_add (add_le_add ha2 hb2) hc2
        _ = t * φ r + t * (9 * C_mag + C_magTwo) / (N : ℝ) ^ (1 + ε / 2) := by ring
    have hcombine : (∑ l ∈ Finset.univ.erase i, (t / N) *
          ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
              skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ^ 2 ∂skStdMeasure N -
          2 * ∑ l ∈ Finset.univ.erase i, (t / N) *
            ∫ w, (R (skRowScaledMatrix i s r w) + r ^ 2 * Bfn (skRowScaledMatrix i s r w)) *
              (skMag (skRowScaledMatrix i s r w) h {i} ∅ τ' l *
                skTwoPt (skRowScaledMatrix i s r w) h {i} ∅ τ' l j -
                skMag (skRowScaledMatrix i s r w) h ∅ {i} τ' l *
                  skTwoPt (skRowScaledMatrix i s r w) h ∅ {i} τ' l j) ∂skStdMeasure N) ≤
        α * φ r + β := by
      have hφ_nn : 0 ≤ φ r := by rw [hφ_eq r hr.1]; exact integral_nonneg fun _ ↦ sq_nonneg _
      have h12 : t * (4 * C_mag + C_two) / (N : ℝ) ^ (1 + ε / 2) +
          (t * φ r + t * (9 * C_mag + C_magTwo) / (N : ℝ) ^ (1 + ε / 2)) = t * φ r + β := by
        dsimp [β, K_err]; ring
      have hle : t * φ r ≤ α * φ r := by dsimp [α]; nlinarith
      linarith [hsum1, hsum2, h12, hle]
    rw [hφ'_eq]
    exact mul_le_mul_of_nonneg_left hcombine (by linarith [hr.1])
  have hφ0 : φ 0 = 0 := by
    rw [hφ_eq 0 le_rfl]
    have hzero (w : SKBond N → ℝ) :
        (R (skRowScaledMatrix i s 0 w) + 0 ^ 2 * Bfn (skRowScaledMatrix i s 0 w)) ^ 2 = 0 := by
      rw [zero_pow two_ne_zero, zero_mul, add_zero]
      dsimp [R]
      rw [skRowScaledMatrix_zero, skSymmetrize_eq_self (skZeroRow_symm (skScaledMatrix_symm s w) i)]
      have hm := skMag_zeroRow_insert_left (skScaledMatrix s w) h
        (notMem_empty i) (notMem_empty i) hij.symm τ'
      have hmr := skMag_zeroRow_of_mem_right (skScaledMatrix s w) h
        (notMem_empty i) (mem_singleton_self i) τ' j
      simp only [insert_empty_eq] at hm
      have hsum0 : ∑ k ∈ Finset.univ.erase i, skZeroRow (skScaledMatrix s w) i i k *
          skTwoPt (skZeroRow (skScaledMatrix s w) i) h ∅ {i} τ' k j = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [skZeroRow_left, zero_mul]
      rw [hm, hmr, hsum0, sub_self, mul_zero, sub_zero, sq, zero_mul]
    simp_rw [hzero, integral_zero]
  have hexp_le : Real.exp α - 1 ≤ Real.exp (Real.log 2 + 1 / 2) := by
    have h1 := Real.exp_le_exp.mpr (show α ≤ Real.log 2 + 1 / 2 by dsimp [α]; linarith)
    linarith
  have hba_le : β / α ≤ (Real.log 2 * K_err) / (N : ℝ) ^ (1 + ε / 2) := by
    dsimp [α, β]
    rw [show ((t * K_err / (N : ℝ) ^ (1 + ε / 2)) / 2) / (t + 1 / 2) =
        (t / (2 * t + 1)) * (K_err / (N : ℝ) ^ (1 + ε / 2)) from by
      have ht1p : t + 1 / 2 ≠ 0 := by linarith
      field_simp [ht1p]]
    have hfrac : t / (2 * t + 1) ≤ Real.log 2 :=
      (div_le_div_of_nonneg_left ht0 zero_lt_one (by linarith)).trans ((div_one t).symm ▸ ht1.le)
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (by ring)
  have hφ1 : φ 1 ≤ K_tap / (N : ℝ) ^ (1 + ε / 2) :=
    calc φ 1 ≤ Real.exp α * φ 0 + (Real.exp α - 1) * (β / α) :=
          gronwall_sq_Icc_zero_one hα (fun r _ ↦ hφ_deriv r) hφ_bd
      _ = (Real.exp α - 1) * (β / α) := by rw [hφ0, mul_zero, zero_add]
      _ ≤ Real.exp (Real.log 2 + 1 / 2) * ((Real.log 2 * K_err) / (N : ℝ) ^ (1 + ε / 2)) :=
            mul_le_mul hexp_le hba_le (by dsimp [α, β]; positivity) (Real.exp_pos _).le
      _ = K_tap / (N : ℝ) ^ (1 + ε / 2) := by dsimp [K_tap, K_err]; ring
  have hφ1_eq : φ 1 = ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h {i} ∅ τ' j -
        skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' j -
        isingSpin (τ' i) * ∑ k ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i k *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' k j +
        (t / N) * ∑ k ∈ Finset.univ.erase i,
          skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' k *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ' k j) ^ 2 ∂skStdMeasure N := by
    rw [hφ_eq 1 zero_le_one]
    simp only [one_pow, one_mul, skRowScaledMatrix_one]
    dsimp [R, Bfn]
    simp only [skSymmetrize_skScaledMatrix]
    rfl
  rwa [← hφ1_eq]

/-- **Hierarchical two-point TAP equation (`lm:hTAP2`, repaired with `hij : i ≠ j`)**:
for $0 \le t < \log 2$, there exists $\varepsilon_0 > 0$ such that for every
$\varepsilon \in (0, \varepsilon_0)$ there is $C > 0$ (independent of $N, h, \tau, i, j$) with
$$\mathbb{E}\Bigl[\Bigl(m_{ij} - (1 - m_i^2) \sum_{k \ne i} g_{ik} m_{kj}^{(i)}\Bigr)^2\Bigr]
\le \frac{C}{N^{1 + \varepsilon/2}}.$$ -/
theorem exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
          (1 - (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i) ^ 2) *
            ∑ k ∈ Finset.univ.erase i,
              skScaledMatrix (fun _ ↦ t) w i k *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ k j) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨C_mag, hC_mag, hMag_bd⟩ := skMag_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  obtain ⟨ε₂, hε₂, hTwo_bd⟩ := skTwoPt_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  obtain ⟨ε₃, hε₃, hMagTwo_bd⟩ := skMag_mul_skTwoPt_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  refine ⟨min (min ε₂ ε₃) 2, lt_min (lt_min hε₂ hε₃) zero_lt_two, fun ε hε ↦ ?_⟩
  have hε₂' : ε ∈ Set.Ioo (0 : ℝ) ε₂ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε₃' : ε ∈ Set.Ioo (0 : ℝ) ε₃ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε2 : ε ≤ 2 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C_two, hC_two, hTwo⟩ := hTwo_bd ε hε₂'
  obtain ⟨C_magTwo, hC_magTwo, hMagTwo⟩ := hMagTwo_bd ε hε₃'
  let K_tap : ℝ := Real.exp (Real.log 2 + 1 / 2) * (Real.log 2 *
    (26 * C_mag + 2 * C_two + 2 * C_magTwo))
  refine ⟨K_tap + 1, by positivity, fun N h τ i j hij ↦ ?_⟩
  have hN2 : 2 ≤ N := two_le_of_ne hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let s : SKBond N → ℝ := fun _ ↦ t
  let τp := Function.update τ i true; let τm := Function.update τ i false
  let R (w : SKBond N → ℝ) (τ' : Fin N → Bool) : ℝ :=
    skMag (skScaledMatrix s w) h {i} ∅ τ' j - skMag (skScaledMatrix s w) h ∅ {i} τ' j -
      isingSpin (τ' i) * ∑ k ∈ Finset.univ.erase i,
        skScaledMatrix s w i k * skTwoPt (skScaledMatrix s w) h ∅ {i} τ' k j +
      (t / N) * ∑ k ∈ Finset.univ.erase i,
        skMag (skScaledMatrix s w) h ∅ {i} τ' k * skTwoPt (skScaledMatrix s w) h ∅ {i} τ' k j
  have hR_bd (τ' : Fin N → Bool) :
      ∫ w, (R w τ') ^ 2 ∂skStdMeasure N ≤ K_tap / (N : ℝ) ^ (1 + ε / 2) :=
    htap2_row_drift_sq_integral_le hN1 ht0 ht1 h hij τ' hε2 hC_mag.le hC_two.le hC_magTwo.le
      (fun k hk τ₀ r hr ↦ hMag_bd N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅
        (notMem_empty i) hk (notMem_empty k) τ₀ hr)
      (fun k hk hkj τ₀ r hr ↦ hTwo N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅
        hk.symm hij hkj (notMem_empty i) (notMem_empty k) (notMem_empty j) τ₀ hr)
      (fun k hk hkj τ₀ r hr ↦ hMagTwo N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅
        hk.symm hij hkj (notMem_empty i) (notMem_empty k) (notMem_empty j) τ₀ hr)
  have hint_lhs : Integrable (fun w ↦ (skTwoPt (skScaledMatrix s w) h ∅ ∅ τ i j -
      (1 - (skMag (skScaledMatrix s w) h ∅ ∅ τ i) ^ 2) *
        ∑ k ∈ Finset.univ.erase i,
          skScaledMatrix s w i k * skTwoPt (skScaledMatrix s w) h ∅ {i} τ k j) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_skTwoPt h ∅ ∅ τ i j).sub
        (((polyDerivBounded_const 1).sub ((polyDerivBounded_skMag h ∅ ∅ τ i).sq)).mul
          (polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦
            (polyDerivBounded_entry i k).mul (polyDerivBounded_skTwoPt h ∅ {i} τ k j)))).sq)
  have hint_R (τ' : Fin N → Bool) : Integrable (fun w ↦ (R w τ') ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((((((polyDerivBounded_skMag h {i} ∅ τ' j).sub (polyDerivBounded_skMag h ∅ {i} τ' j)).sub
        ((polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦
          (polyDerivBounded_entry i k).mul (polyDerivBounded_skTwoPt h ∅ {i} τ' k j)).smul
          (isingSpin (τ' i)))).add
        ((polyDerivBounded_sum (Finset.univ.erase i) fun k _ ↦
          (polyDerivBounded_skMag h ∅ {i} τ' k).mul
            (polyDerivBounded_skTwoPt h ∅ {i} τ' k j)).smul (t / N)))).sq)
  have hpt (w : SKBond N → ℝ) :
      (skTwoPt (skScaledMatrix s w) h ∅ ∅ τ i j -
        (1 - (skMag (skScaledMatrix s w) h ∅ ∅ τ i) ^ 2) *
          ∑ k ∈ Finset.univ.erase i,
            skScaledMatrix s w i k * skTwoPt (skScaledMatrix s w) h ∅ {i} τ k j) ^ 2 ≤
      (1 / 2 : ℝ) * ((R w τp) ^ 2 + (R w τm) ^ 2) := by
    have heq := skTwoPt_sub_linear_cavity_eq_delta (skScaledMatrix_symm s w) h τ (i := i) (j := j) t
    have hm := abs_le.mp (abs_skMag_le_one (skScaledMatrix s w) h ∅ ∅ τ i)
    have hvar : (1 - (skMag (skScaledMatrix s w) h ∅ ∅ τ i) ^ 2) ^ 2 ≤ 1 := by
      have hm2 : (skMag (skScaledMatrix s w) h ∅ ∅ τ i) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (skMag (skScaledMatrix s w) h ∅ ∅ τ i)]
    change _ = (1 - (skMag (skScaledMatrix s w) h ∅ ∅ τ i) ^ 2) *
      ((1 / 2 : ℝ) * (R w τp - R w τm)) at heq
    rw [heq, mul_pow]
    have hsq1 : ((1 / 2 : ℝ) * (R w τp - R w τm)) ^ 2 ≤
        (1 / 2 : ℝ) * ((R w τp) ^ 2 + (R w τm) ^ 2) := by nlinarith [sq_nonneg (R w τp + R w τm)]
    have hsq2 : (1 - (skMag (skScaledMatrix s w) h ∅ ∅ τ i) ^ 2) ^ 2 *
        ((1 / 2 : ℝ) * (R w τp - R w τm)) ^ 2 ≤
        1 * ((1 / 2 : ℝ) * (R w τp - R w τm)) ^ 2 :=
      mul_le_mul_of_nonneg_right hvar (sq_nonneg _)
    linarith
  have him := integral_mono hint_lhs (((hint_R τp).fun_add (hint_R τm)).const_mul (1 / 2 : ℝ)) hpt
  rw [integral_const_mul, integral_add (hint_R τp) (hint_R τm)] at him
  have hle_K : (1 / 2 : ℝ) * (∫ w, (R w τp) ^ 2 ∂skStdMeasure N +
      ∫ w, (R w τm) ^ 2 ∂skStdMeasure N) ≤ K_tap / (N : ℝ) ^ (1 + ε / 2) := by
    have := add_le_add (hR_bd τp) (hR_bd τm); linarith
  have hK_le : K_tap / (N : ℝ) ^ (1 + ε / 2) ≤ (K_tap + 1) / (N : ℝ) ^ (1 + ε / 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact him.trans (hle_K.trans hK_le)

/-- Arbitrary-probability-space version of the hierarchical two-point TAP equation (`lm:hTAP2`),
transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le_of_hasLaw.{u}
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
        ∀ (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
          ∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j -
            (1 - (skMag (g ω) h ∅ ∅ τ i) ^ 2) *
              ∑ k ∈ Finset.univ.erase i, g ω i k * skTwoPt (g ω) h ∅ {i} τ k j) ^ 2 ∂P ≤
            C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ i j hij ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦
      (skTwoPt M h ∅ ∅ τ i j -
        (1 - (skMag M h ∅ ∅ τ i) ^ 2) *
          ∑ k ∈ Finset.univ.erase i, M i k * skTwoPt M h ∅ {i} τ k j) ^ 2) := by
    have h1 := (contDiff_skTwoPt (n := 0) h ∅ ∅ τ i j).continuous
    have h2 : Continuous (fun M : Fin N → Fin N → ℝ ↦ 1 - (skMag M h ∅ ∅ τ i) ^ 2) :=
      continuous_const.sub ((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.pow 2)
    have h3 : Continuous (fun M : Fin N → Fin N → ℝ ↦
        ∑ k ∈ Finset.univ.erase i, M i k * skTwoPt M h ∅ {i} τ k j) :=
      continuous_finsetSum _ fun k _ ↦
        (((continuous_apply k).comp (continuous_apply i) :
          Continuous fun M : Fin N → Fin N → ℝ ↦ M i k).mul
          (contDiff_skTwoPt (n := 0) h ∅ {i} τ k j).continuous)
    exact (h1.sub (h2.mul h3)).pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbdC N h τ hij

end HierarchicalTwoPtTAP

end Papers.arxiv_2102_10178
