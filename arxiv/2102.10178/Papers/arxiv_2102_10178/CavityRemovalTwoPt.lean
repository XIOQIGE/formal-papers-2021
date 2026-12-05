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
import Papers.arxiv_2102_10178.ConditionalIdentities
import Papers.arxiv_2102_10178.CorrelationDecayThreePt
import Papers.arxiv_2102_10178.CorrelationDecayTwoPt
import Papers.arxiv_2102_10178.Derivatives
import Papers.arxiv_2102_10178.PolyBounds

/-!
# Two-Point and Mixed-Moment Cavity Removal Estimates

Cavity removal $L^2$ estimates for conditioned and unconditioned two-point correlations
$m_{kj}$ and products $m_k m_{kj}$ at $0 \le t < \log 2$ for the Sherrington–Kirkpatrick (SK)
spin-glass model.

## Main declarations

- **Conditioned two-point cavity removal (`eq:ito2pt`, `eq:ito2pt2`)**:
  `Papers.arxiv_2102_10178.skTwoPt_cond_sub_removed_sq_integral_rowScale_le`,
  `Papers.arxiv_2102_10178.skMag_mul_skTwoPt_cond_sub_removed_sq_integral_rowScale_le`.
- **Unconditioned two-point and mixed-product cavity removal (`eq:app2`)**:
  `Papers.arxiv_2102_10178.skTwoPt_sub_removed_sq_integral_le`,
  `Papers.arxiv_2102_10178.skMag_mul_skTwoPt_sub_removed_sq_integral_le`.

## Source correspondence

In `main.tex`:
- Section 4 (`eq:ito2pt`, `eq:ito2pt2`, lines 555–561):
  `skTwoPt_cond_sub_removed_sq_integral_rowScale_le`,
  `skMag_mul_skTwoPt_cond_sub_removed_sq_integral_rowScale_le`.
- Section 6 (`eq:app2`, line 847):
  `skTwoPt_sub_removed_sq_integral_le`,
  `skMag_mul_skTwoPt_sub_removed_sq_integral_le`.

## Formalization Notes

None.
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

private lemma skSymmetrize_skBondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (i l : Fin N) (y : ℝ) :
    skSymmetrize (skBondUpdate g i l y) = skBondUpdate g i l y :=
  skSymmetrize_eq_self (skBondUpdate_symm hsym i l y)

private lemma skSymmetrize_bondUpdate_comm {N : ℕ} (g : Fin N → Fin N → ℝ) (i l : Fin N)
    (y : ℝ) : skSymmetrize (skBondUpdate g i l y) = skBondUpdate (skSymmetrize g) i l y := by
  ext a b; simp only [skSymmetrize_def, skBondUpdate_def]
  by_cases ha : (a = i ∧ b = l) ∨ (a = l ∧ b = i)
  · have hb : (b = i ∧ a = l) ∨ (b = l ∧ a = i) := by tauto
    simp [ha, hb]; ring
  · have hb : ¬((b = i ∧ a = l) ∨ (b = l ∧ a = i)) := by tauto
    simp [ha, hb]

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

private lemma gronwall_rowScaled_sq {N : ℕ} (i : Fin N) {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {D : (Fin N → Fin N → ℝ) → ℝ} (hD : PolyDerivBounded D)
    (h0 : ∀ w, D (skRowScaledMatrix i s 0 w) = 0) {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hstep : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
          (skRowScaledMatrix i s r w i l) ∂skStdMeasure N) ≤
      2 * α * (∫ w, (D (skRowScaledMatrix i s r w)) ^ 2 ∂skStdMeasure N) + 2 * K)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∫ w, (D (skRowScaledMatrix i s r w)) ^ 2 ∂skStdMeasure N ≤
      (Real.exp α - 1) * (K / α) := by
  let φ : ℝ → ℝ := fun x ↦ ∫ w, (D (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N
  let φ' : ℝ → ℝ := fun x ↦ x * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
    ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
      (skRowScaledMatrix i s x w i l) ∂skStdMeasure N
  have hφ_deriv (x : ℝ) : HasDerivAt φ (φ' x) x :=
    integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded i hs hD.sq x
  let ψ : ℝ → ℝ := fun u ↦ φ (r * u)
  let ψ' : ℝ → ℝ := fun u ↦ φ' (r * u) * r
  have hψ_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ' u ≤ 2 * u * (α * ψ u + K) := fun u hu ↦ by
    have hru : r * u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hu.1, (mul_le_of_le_one_left hu.1 hr.2).trans hu.2⟩
    have hrow := hstep (r * u) hru
    have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hφ_nn : 0 ≤ ψ u := integral_nonneg fun _ ↦ sq_nonneg _
    have hrhs_nn : 0 ≤ 2 * α * ψ u + 2 * K := by positivity
    calc ψ' u = r ^ 2 * u * ∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
          ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate
              (skRowScaledMatrix i s (r * u) w) i l y)) ^ 2))
            (skRowScaledMatrix i s (r * u) w i l) ∂skStdMeasure N := by dsimp [ψ', φ']; ring
      _ ≤ r ^ 2 * u * (2 * α * ψ u + 2 * K) :=
            mul_le_mul_of_nonneg_left hrow (mul_nonneg (sq_nonneg r) hu.1)
      _ ≤ 1 * u * (2 * α * ψ u + 2 * K) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr2 hu.1) hrhs_nn
      _ = 2 * u * (α * ψ u + K) := by ring
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, mul_zero, φ, h0, zero_pow two_ne_zero, integral_zero]
  have hgr := gronwall_sq_Icc_zero_one hα
    (fun u _ ↦ (hφ_deriv (r * u)).comp u (by simpa using (hasDerivAt_id u).const_mul r)) hψ_bd
  change ψ 1 ≤ Real.exp α * ψ 0 + (Real.exp α - 1) * (K / α) at hgr
  rw [hψ0, mul_zero, zero_add] at hgr
  simpa only [ψ, mul_one, φ] using hgr

private lemma sum_diag_two_le {N : ℕ} {i k j : Fin N} {a : ℝ} (ha : 0 ≤ a) :
    (∑ l ∈ Finset.univ.erase i, if l = k ∨ l = j then a else 0) ≤ 2 * a := by
  calc ∑ l ∈ Finset.univ.erase i, (if l = k ∨ l = j then a else 0)
      ≤ ∑ l ∈ Finset.univ.erase i, ((if l = k then a else 0) + (if l = j then a else 0)) :=
        Finset.sum_le_sum fun l _ ↦ by
          split_ifs with h0 h1 h2 <;> first | linarith [ha] | exact absurd h0 (by tauto)
    _ = (∑ l ∈ Finset.univ.erase i, if l = k then a else 0) +
        (∑ l ∈ Finset.univ.erase i, if l = j then a else 0) := Finset.sum_add_distrib
    _ ≤ a + a := by
        rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
        apply add_le_add <;> split_ifs <;> linarith
    _ = 2 * a := by ring

private lemma sum_offdiag_card_le {N : ℕ} (hN : 0 < (N : ℝ)) (i : Fin N) (p : Fin N → Prop)
    [DecidablePred p] {c : ℝ} (hc : 0 ≤ c) :
    (∑ l ∈ Finset.univ.erase i, if p l then c / (N : ℝ) else 0) ≤ c := by
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
  calc ∑ l ∈ Finset.univ.erase i, (if p l then c / (N : ℝ) else 0)
      ≤ ∑ _ ∈ Finset.univ.erase i, c / (N : ℝ) :=
        Finset.sum_le_sum fun l _ ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg hc hN.le]
    _ ≤ (N : ℝ) * (c / (N : ℝ)) := by simpa using mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = c := by field_simp [hN.ne']

end Helpers

section EqIto2Pt

private lemma deriv_deriv_sq_twoPtDiff_inactive {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (B : Finset (Fin N)) {i k j l : Fin N} (hil : i ≠ l) (hlB : l ∈ B) (τ' : Fin N → Bool) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (D (skBondUpdate g i l y)) ^ 2)) (g i l) = 0 := by
  intro D
  have hconst : (fun y ↦ (D (skBondUpdate g i l y)) ^ 2) =
      fun _ ↦ (D (skBondUpdate g i l 0)) ^ 2 := funext fun y ↦ by
    dsimp only [D]
    have h1 := skTwoPt_bondUpdate_of_mem_right (skSymmetrize g) h hil
      (Or.inr (mem_sdiff.mpr ⟨hlB, fun hm ↦ hil (mem_singleton.mp hm).symm⟩)) τ' k j y
    have h2 := skTwoPt_bondUpdate_of_mem_right (skSymmetrize g) h hil
      (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k j y
    rw [skSymmetrize_bondUpdate_comm, skSymmetrize_bondUpdate_comm, h1, h2]
  simp [hconst]

private lemma deriv_deriv_sq_twoPtDiff_cond {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k j l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (τ' : Fin N → Bool) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (D (skBondUpdate g i l y)) ^ 2)) (g i l) =
      2 * (isingSpin (τ' i) * skThreePt g h {i} B τ' k j l) ^ 2 +
        2 * D g * (-2 * (skMag g h {i} B τ' l * skThreePt g h {i} B τ' k j l +
          skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l)) := by
  intro D
  have hl_not : l ∉ ({i} : Finset (Fin N)) ∪ B := by simp [hil.symm, hlB]
  have hconst_rem (y : ℝ) := skTwoPt_bondUpdate_of_mem_right g h hil
    (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k j y
  let f : ℝ → ℝ := fun y ↦ D (skBondUpdate g i l y)
  let f' : ℝ → ℝ := fun y ↦
    isingSpin (τ' i) * skThreePt (skBondUpdate g i l y) h {i} B τ' k j l
  let f'' : ℝ → ℝ := fun y ↦ -2 * (skMag (skBondUpdate g i l y) h {i} B τ' l *
      skThreePt (skBondUpdate g i l y) h {i} B τ' k j l +
    skTwoPt (skBondUpdate g i l y) h {i} B τ' k l * skTwoPt (skBondUpdate g i l y) h {i} B τ' j l)
  have hf₁ (y : ℝ) : HasDerivAt f (f' y) y := by
    have hf_eq : f = fun y ↦ skTwoPt (skBondUpdate g i l y) h {i} B τ' k j -
        skTwoPt (skBondUpdate g i l 0) h ∅ (insert i B) τ' k j := funext fun y ↦ by
      simp only [f, D, skSymmetrize_skBondUpdate hsym, hconst_rem]
    rw [hf_eq]
    exact (hasDerivAt_skTwoPt_bondUpdate_cond g h hil
      (mem_singleton_self i) hl_not τ' k j y).sub_const _
  have hf₂ (y : ℝ) : HasDerivAt f' (f'' y) y := by
    refine ((hasDerivAt_skThreePt_bondUpdate_cond g h hil
      (mem_singleton_self i) hl_not τ' k j y).const_mul (isingSpin (τ' i))).congr_deriv ?_
    have hsq : isingSpin (τ' i) * isingSpin (τ' i) = 1 := by rw [← sq, isingSpin_sq]
    linear_combination (-2 * (skMag (skBondUpdate g i l y) h {i} B τ' l *
      skThreePt (skBondUpdate g i l y) h {i} B τ' k j l +
      skTwoPt (skBondUpdate g i l y) h {i} B τ' k l *
      skTwoPt (skBondUpdate g i l y) h {i} B τ' j l)) * hsq
  have hcomp := deriv_deriv_comp_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul 2) hf₁ hf₂ (g i l)
  simp only [f, f', f'', skBondUpdate_apply_self hsym i l] at hcomp
  exact hcomp

private lemma twoPtDiff_diag_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k j l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (hlkj : l = k ∨ l = j) (τ' : Fin N → Bool) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (D (skBondUpdate g i l y)) ^ 2)) (g i l) ≤
      26 * ((skTwoPt g h {i} B τ' k j) ^ 2 + (skTwoPt g h ∅ (insert i B) τ' k j) ^ 2) := by
  intro D
  rw [deriv_deriv_sq_twoPtDiff_cond hsym h hil hlB τ']
  let mkj := skTwoPt g h {i} B τ' k j; let mkj_rem := skTwoPt g h ∅ (insert i B) τ' k j
  let ml := skMag g h {i} B τ' l
  have hm_bd : |ml| ≤ 1 := abs_skMag_le_one g h {i} B τ' l
  have h3_eq : skThreePt g h {i} B τ' k j l = -2 * ml * mkj := by
    rcases hlkj with rfl | rfl
    · exact skThreePt_self_fst_thd g h {i} B τ' l j
    · exact skThreePt_self_snd_thd g h {i} B τ' k l
  have hprod_eq : skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l = (1 - ml ^ 2) * mkj := by
    rcases hlkj with rfl | rfl
    · rw [skTwoPt_self, skTwoPt_symm g h {i} B τ' l j]
    · rw [skTwoPt_self]; dsimp [ml, mkj]; ring
  have hd1 : 2 * (isingSpin (τ' i) * skThreePt g h {i} B τ' k j l) ^ 2 ≤ 8 * mkj ^ 2 := by
    rw [mul_pow, isingSpin_sq, one_mul, h3_eq]
    have hml2 : ml ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm_bd]
    rw [show 2 * (-2 * ml * mkj) ^ 2 = 8 * ml ^ 2 * mkj ^ 2 by ring]
    nlinarith [sq_nonneg mkj]
  have hd2_abs : |-2 * (ml * skThreePt g h {i} B τ' k j l +
      skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l)| ≤ 6 * |mkj| := by
    rw [h3_eq, hprod_eq, show -2 * (ml * (-2 * ml * mkj) + (1 - ml ^ 2) * mkj) =
      (-2 * (1 - 3 * ml ^ 2)) * mkj by ring, abs_mul]
    have hml2 : ml ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm_bd]
    have hpoly : |-2 * (1 - 3 * ml ^ 2)| ≤ 6 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ml]
    exact mul_le_mul_of_nonneg_right hpoly (abs_nonneg _)
  have hD_eq : D g = mkj - mkj_rem := by dsimp [D]; rw [skSymmetrize_eq_self hsym]
  have hcross : 2 * D g * (-2 * (ml * skThreePt g h {i} B τ' k j l +
      skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l)) ≤
      12 * mkj ^ 2 + 12 * |mkj| * |mkj_rem| := by
    calc 2 * D g * (-2 * (ml * skThreePt g h {i} B τ' k j l +
          skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l))
        ≤ |2 * D g * (-2 * (ml * skThreePt g h {i} B τ' k j l +
            skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l))| := le_abs_self _
      _ = 2 * |D g| * |-2 * (ml * skThreePt g h {i} B τ' k j l +
            skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * (|mkj| + |mkj_rem|) * (6 * |mkj|) := by gcongr; rw [hD_eq]; exact abs_sub _ _
      _ = 12 * mkj ^ 2 + 12 * |mkj| * |mkj_rem| := by rw [← sq_abs mkj]; ring
  have ham : 12 * |mkj| * |mkj_rem| ≤ 6 * mkj ^ 2 + 6 * mkj_rem ^ 2 := by
    rw [← sq_abs mkj, ← sq_abs mkj_rem]; nlinarith [sq_nonneg (|mkj| - |mkj_rem|)]
  change 2 * (isingSpin (τ' i) * skThreePt g h {i} B τ' k j l) ^ 2 +
      2 * D g * (-2 * (ml * skThreePt g h {i} B τ' k j l +
        skTwoPt g h {i} B τ' k l * skTwoPt g h {i} B τ' j l)) ≤
      26 * (mkj ^ 2 + mkj_rem ^ 2)
  linarith [hd1, hcross, ham, sq_nonneg mkj, sq_nonneg mkj_rem]

private lemma twoPtDiff_offdiag_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k j l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (τ' : Fin N → Bool) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (D (skBondUpdate g i l y)) ^ 2)) (g i l) ≤
      2 * (D g) ^ 2 + 6 * (skThreePt g h {i} B τ' k j l) ^ 2 +
        2 * (skTwoPt g h {i} B τ' k l) ^ 4 + 2 * (skTwoPt g h {i} B τ' j l) ^ 4 := by
  intro D
  rw [deriv_deriv_sq_twoPtDiff_cond hsym h hil hlB τ']
  let T3 := skThreePt g h {i} B τ' k j l; let ml := skMag g h {i} B τ' l
  let mkl := skTwoPt g h {i} B τ' k l; let mjl := skTwoPt g h {i} B τ' j l
  have hm_bd : |ml| ≤ 1 := abs_skMag_le_one g h {i} B τ' l
  have h1 : 2 * (isingSpin (τ' i) * T3) ^ 2 = 2 * T3 ^ 2 := by
    rw [mul_pow, isingSpin_sq, one_mul]
  have h2 : 2 * D g * (-2 * (ml * T3)) ≤ (D g) ^ 2 + 4 * T3 ^ 2 := by
    have hml2 : ml ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm_bd]
    have ha : -4 * D g * ml * T3 ≤ (D g) ^ 2 + 4 * ml ^ 2 * T3 ^ 2 := by
      nlinarith [sq_nonneg (D g + 2 * ml * T3)]
    have hb : 4 * ml ^ 2 * T3 ^ 2 ≤ 4 * T3 ^ 2 := by nlinarith [sq_nonneg T3]
    linarith
  have h3 : 2 * D g * (-2 * (mkl * mjl)) ≤ (D g) ^ 2 + 2 * mkl ^ 4 + 2 * mjl ^ 4 := by
    have ha : -4 * D g * mkl * mjl ≤ (D g) ^ 2 + 4 * mkl ^ 2 * mjl ^ 2 := by
      nlinarith [sq_nonneg (D g + 2 * mkl * mjl)]
    have hb : 4 * mkl ^ 2 * mjl ^ 2 ≤ 2 * mkl ^ 4 + 2 * mjl ^ 4 := by
      nlinarith [sq_nonneg (mkl ^ 2 - mjl ^ 2)]
    linarith
  change 2 * (isingSpin (τ' i) * T3) ^ 2 + 2 * D g * (-2 * (ml * T3 + mkl * mjl)) ≤ _
  linarith [h1, h2, h3]

private lemma integrable_deriv_deriv_sq_twoPtDiff {N : ℕ} (h : ℝ)
    {s : SKBond N → ℝ} (B : Finset (Fin N)) {i k j l : Fin N} (hil : i ≠ l)
    (τ' : Fin N → Bool) {r : ℝ} (hr : 0 ≤ r) :
    let D : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    Integrable (fun w ↦ deriv (deriv (fun y ↦
        (D (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
      (skRowScaledMatrix i s r w i l)) (skStdMeasure N) := by
  intro D
  by_cases hlB : l ∈ B
  · have hz (w : SKBond N → ℝ) : deriv (deriv (fun y ↦
        (D (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
        (skRowScaledMatrix i s r w i l) = 0 :=
      deriv_deriv_sq_twoPtDiff_inactive (skRowScaledMatrix i s r w) h B hil hlB τ'
    simp_rw [hz]; exact integrable_zero _ _ _
  · have hD_pdb : PolyDerivBounded D :=
      ((polyDerivBounded_skTwoPt h {i} B τ' k j).comp_clm (skSymmetrizeCLM N)).sub
        ((polyDerivBounded_skTwoPt h ∅ (insert i B) τ' k j).comp_clm (skSymmetrizeCLM N))
    have hT3_pdb := polyDerivBounded_skThreePt h {i} B τ' k j l
    have hdd_pdb := ((polyDerivBounded_skMag h {i} B τ' l).mul hT3_pdb).add
      ((polyDerivBounded_skTwoPt h {i} B τ' k l).mul (polyDerivBounded_skTwoPt h {i} B τ' j l))
    have heq (w : SKBond N → ℝ) :
        deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
          (skRowScaledMatrix i s r w i l) =
        2 * (isingSpin (τ' i) * skThreePt (skRowScaledMatrix i s r w) h {i} B τ' k j l) ^ 2 +
          2 * D (skRowScaledMatrix i s r w) *
            (-2 * (skMag (skRowScaledMatrix i s r w) h {i} B τ' l *
              skThreePt (skRowScaledMatrix i s r w) h {i} B τ' k j l +
              skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' j l)) :=
      deriv_deriv_sq_twoPtDiff_cond (skRowScaledMatrix_symm i s r w) h hil hlB τ'
    simp_rw [heq]
    exact int_rowScaled i s hr (((hT3_pdb.smul (isingSpin (τ' i))).sq.smul 2).add
      ((hD_pdb.smul 2).mul (hdd_pdb.smul (-2))))

/-- Conditioned two-point cavity removal $L^2$ bound (`eq:ito2pt`) along the row-scaled
interpolation matrix `skRowScaledMatrix i s r w` for `0 ≤ t < Real.log 2` and `r ∈ [0, 1]`. -/
theorem skTwoPt_cond_sub_removed_sq_integral_rowScale_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (B : Finset (Fin N)) {i k j : Fin N},
          i ≠ k → i ≠ j → k ≠ j → i ∉ B → k ∉ B → j ∉ B →
          ∀ (τ' : Fin N → Bool) {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 →
            ∫ w, (skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k j -
              skTwoPt (skRowScaledMatrix i s r w) h ∅ (insert i B) τ' k j) ^ 2
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_sq_integral_uniform_le
  obtain ⟨ε₃, hε₃, hbd₃⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  obtain ⟨ε₄, hε₄, hbd₄⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  refine ⟨min (min ε₃ ε₄) 2, lt_min (lt_min hε₃ hε₄) zero_lt_two, fun ε hε ↦ ?_⟩
  have hε₃' : ε ∈ Set.Ioo (0 : ℝ) ε₃ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε₄' : ε ∈ Set.Ioo (0 : ℝ) ε₄ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε2 : ε ≤ 2 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C₃, hC₃, h₃⟩ := hbd₃ ε hε₃'
  obtain ⟨C₄, hC₄, h₄⟩ := hbd₄ ε hε₄'
  let K : ℝ := 104 * C₂ + 6 * C₃ + 4 * C₄
  have hK : 0 < K := by dsimp [K]; positivity
  let C : ℝ := Real.exp (Real.log 2 + 1 / 2) * (Real.log 2 * K)
  refine ⟨C, by have : 0 < Real.log 2 := Real.log_pos one_lt_two; dsimp [C]; positivity,
    fun N h s hs B i k j hik hij hkj hiB hkB hjB τ' r hr ↦ ?_⟩
  have hN2 : 2 ≤ N := two_le_of_ne hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  let D : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    skTwoPt (skSymmetrize g) h {i} B τ' k j - skTwoPt (skSymmetrize g) h ∅ (insert i B) τ' k j
  have hD_pdb : PolyDerivBounded D :=
    ((polyDerivBounded_skTwoPt h {i} B τ' k j).comp_clm (skSymmetrizeCLM N)).sub
      ((polyDerivBounded_skTwoPt h ∅ (insert i B) τ' k j).comp_clm (skSymmetrizeCLM N))
  have h0 (w : SKBond N → ℝ) : D (skRowScaledMatrix i s 0 w) = 0 := by
    dsimp [D]
    rw [skRowScaledMatrix_zero, skSymmetrize_eq_self (skZeroRow_symm (skScaledMatrix_symm s w) i)]
    have h1 := skTwoPt_zeroRow_insert_left (skScaledMatrix s w) h (notMem_empty i) hiB
      hik.symm hij.symm τ'
    have h2 := skTwoPt_zeroRow_of_mem_right (skScaledMatrix s w) h
      (notMem_empty i) (mem_insert_self i B) τ' k j
    simp only [insert_empty_eq] at h1; rw [h1, h2, sub_self]
  let α : ℝ := t + 1 / 2
  let K_err : ℝ := (t * K / (N : ℝ) ^ (1 + ε / 2)) / 2
  have hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ∂skStdMeasure N) ≤
      2 * α * (∫ w, (D (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N) + 2 * K_err := by
    intro x hx
    have hs_x : ∀ e, skRowMulScale i s x e ∈ Set.Icc (0 : ℝ) t := skRowMulScale_mem_Icc i hs hx
    let φx := ∫ w, (D (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N
    have hφ_nn : 0 ≤ φx := integral_nonneg fun _ ↦ sq_nonneg _
    have hterm_le (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
        (skSymMatrix s i l / N) *
          ∫ w, deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
            (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
          (if l = k ∨ l = j then (t / N) * (52 * C₂ / N) else 0) +
            (if l ∉ B ∧ l ≠ k ∧ l ≠ j then
              (2 * t * φx + t * (6 * C₃ + 4 * C₄) / (N : ℝ) ^ (1 + ε / 2)) / N else 0) := by
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      have hsl_nn : 0 ≤ skSymMatrix s i l / N := by
        rw [skSymMatrix_skBondOfNe s hli]; exact div_nonneg (hs _).1 hNpos.le
      have hsl_le : skSymMatrix s i l / N ≤ t / N := by
        rw [skSymMatrix_skBondOfNe s hli]; exact div_le_div_of_nonneg_right (hs _).2 hNpos.le
      by_cases hlB : l ∈ B
      · have hz (w : SKBond N → ℝ) :
            deriv (deriv (fun y ↦ (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
              (skRowScaledMatrix i s x w i l) = 0 :=
          deriv_deriv_sq_twoPtDiff_inactive (skRowScaledMatrix i s x w) h B hli.symm hlB τ'
        simp_rw [hz, integral_zero, mul_zero]; split_ifs <;> positivity
      · have hint_dd := integrable_deriv_deriv_sq_twoPtDiff h B (k := k) (j := j) hli.symm τ' hx.1
          (s := s) (r := x)
        by_cases hlkj : l = k ∨ l = j
        · have hnot : ¬(l ∉ B ∧ l ≠ k ∧ l ≠ j) := fun h0 ↦ hlkj.elim h0.2.1 h0.2.2
          simp only [hlkj, ↓reduceIte, hnot, add_zero]
          have g_int (A₁ B₁ : Finset (Fin N)) := int_rowScaled i s hx.1
            ((polyDerivBounded_skTwoPt h A₁ B₁ τ' k j).sq)
          have gSum := ((g_int {i} B).fun_add (g_int ∅ (insert i B))).const_mul 26
          have himono := integral_mono hint_dd gSum fun w ↦
            twoPtDiff_diag_branch_bound (skRowScaledMatrix_symm i s x w) h hli.symm hlB hlkj τ'
          rw [integral_const_mul, integral_add (g_int {i} B) (g_int ∅ (insert i B))] at himono
          simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hx.1] at himono
          have hb1 := hbd₂ N h ⟨ht0, ht1⟩ hs_x {i} B hkj τ'
          have hb2 := hbd₂ N h ⟨ht0, ht1⟩ hs_x ∅ (insert i B) hkj τ'
          have hI : ∫ w, deriv (deriv (fun y ↦
                (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
              (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤ 52 * C₂ / (N : ℝ) := by
            have h0' : ∫ w, deriv (deriv (fun y ↦
                  (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
                (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
                26 * (∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h {i} B τ' k j ^ 2
                    ∂skStdMeasure N +
                  ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h ∅ (insert i B) τ' k j ^ 2
                    ∂skStdMeasure N) := by
              simpa only [← skRowScaledMatrix_eq_skScaledMatrix i s hx.1] using himono
            exact h0'.trans ((mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by norm_num)).trans_eq
              (by ring))
          exact (mul_le_mul_of_nonneg_left hI hsl_nn).trans
            (mul_le_mul_of_nonneg_right hsl_le (by positivity))
        · push Not at hlkj
          have hoff_if : (if l = k ∨ l = j then (t / N) * (52 * C₂ / N) else 0) +
              (if l ∉ B ∧ l ≠ k ∧ l ≠ j then
                (2 * t * φx + t * (6 * C₃ + 4 * C₄) / (N : ℝ) ^ (1 + ε / 2)) / N else 0) =
              (2 * t * φx + t * (6 * C₃ + 4 * C₄) / (N : ℝ) ^ (1 + ε / 2)) / N := by
            simp [hlB, hlkj.1, hlkj.2]
          rw [hoff_if]
          have hD_int := int_rowScaled i s hx.1 hD_pdb.sq
          have hT3_int := int_rowScaled i s hx.1 ((polyDerivBounded_skThreePt h {i} B τ' k j l).sq)
          have hT4_int (a : Fin N) := int_rowScaled i s hx.1
            ((polyDerivBounded_skTwoPt h {i} B τ' a l).pow 4)
          have hSum := (((hD_int.const_mul 2).fun_add (hT3_int.const_mul 6)).fun_add
            ((hT4_int k).const_mul 2)).fun_add ((hT4_int j).const_mul 2)
          have himono := integral_mono hint_dd hSum fun w ↦
            twoPtDiff_offdiag_branch_bound (skRowScaledMatrix_symm i s x w) h hli.symm hlB τ'
          rw [integral_add (((hD_int.const_mul 2).fun_add (hT3_int.const_mul 6)).fun_add
              ((hT4_int k).const_mul 2)) ((hT4_int j).const_mul 2),
            integral_add ((hD_int.const_mul 2).fun_add (hT3_int.const_mul 6))
              ((hT4_int k).const_mul 2),
            integral_add (hD_int.const_mul 2) (hT3_int.const_mul 6),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
            at himono
          simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hx.1] at himono
          have hb3 := h₃ N h hs_x {i} B hkj hlkj.1.symm hlkj.2.symm τ'
          have hb4k := h₄ N h hs_x {i} B hlkj.1.symm τ'
          have hb4j := h₄ N h hs_x {i} B hlkj.2.symm τ'
          have hI : ∫ w, deriv (deriv (fun y ↦
                (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
              (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
              2 * φx + (6 * C₃ + 4 * C₄) / (N : ℝ) ^ (1 + ε / 2) := by
            have h0' : ∫ w, deriv (deriv (fun y ↦
                  (D (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
                (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
                2 * φx + 6 * ∫ a, skThreePt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' k j l ^ 2 ∂skStdMeasure N +
                  2 * ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' k l ^ 4 ∂skStdMeasure N +
                  2 * ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' j l ^ 4 ∂skStdMeasure N := by
              simpa only [φx, ← skRowScaledMatrix_eq_skScaledMatrix i s hx.1] using himono
            exact h0'.trans ((add_le_add (add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hb3 (by norm_num)))
              (mul_le_mul_of_nonneg_left hb4k (by norm_num)))
              (mul_le_mul_of_nonneg_left hb4j (by norm_num))).trans_eq (by ring))
          have hm := (mul_le_mul_of_nonneg_left hI hsl_nn).trans
            (mul_le_mul_of_nonneg_right hsl_le (by positivity))
          exact hm.trans_eq (by ring)
    have hsum := (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_add_distrib
    have hdiag := sum_diag_two_le (i := i) (k := k) (j := j) (a := (t / N) * (52 * C₂ / N))
      (by positivity)
    have hdiag_rpow : 2 * ((t / N) * (52 * C₂ / N)) ≤
        t * (104 * C₂) / (N : ℝ) ^ (1 + ε / 2) := by
      rw [show 2 * ((t / N) * (52 * C₂ / N)) = (t * (104 * C₂)) / (N : ℝ) ^ 2 by ring]
      exact div_pow_two_le_div_rpow hN1 hε2 (by positivity) le_rfl
    have hoff := sum_offdiag_card_le hNpos i (fun l ↦ l ∉ B ∧ l ≠ k ∧ l ≠ j)
      (c := 2 * t * φx + t * (6 * C₃ + 4 * C₄) / (N : ℝ) ^ (1 + ε / 2)) (by positivity)
    have hle : 2 * t * φx ≤ 2 * α * φx := by dsimp [α]; nlinarith
    have hk_eq : t * (104 * C₂) / (N : ℝ) ^ (1 + ε / 2) +
        t * (6 * C₃ + 4 * C₄) / (N : ℝ) ^ (1 + ε / 2) = 2 * K_err := by
      dsimp [K_err, K]; ring
    linarith
  have hgr := gronwall_rowScaled_sq i (fun e ↦ (hs e).1) hD_pdb h0
    (by dsimp [α]; linarith) (by dsimp [K_err]; positivity) hstep hr
  have hexp_le : Real.exp α - 1 ≤ Real.exp (Real.log 2 + 1 / 2) := by
    have h1 := Real.exp_le_exp.mpr (show α ≤ Real.log 2 + 1 / 2 by dsimp [α]; linarith)
    linarith
  have hba_le : K_err / α ≤ (Real.log 2 * K) / (N : ℝ) ^ (1 + ε / 2) := by
    dsimp [α, K_err]
    rw [show ((t * K / (N : ℝ) ^ (1 + ε / 2)) / 2) / (t + 1 / 2) =
        (t / (2 * t + 1)) * (K / (N : ℝ) ^ (1 + ε / 2)) from by
      have ht1p : t + 1 / 2 ≠ 0 := by linarith
      field_simp [ht1p]]
    have hfrac : t / (2 * t + 1) ≤ Real.log 2 :=
      (div_le_div_of_nonneg_left ht0 zero_lt_one (by linarith)).trans ((div_one t).symm ▸ ht1.le)
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (by ring)
  have hfin : (Real.exp α - 1) * (K_err / α) ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
    calc (Real.exp α - 1) * (K_err / α)
        ≤ Real.exp (Real.log 2 + 1 / 2) * ((Real.log 2 * K) / (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul hexp_le hba_le (by dsimp [α, K_err]; positivity) (Real.exp_pos _).le
      _ = C / (N : ℝ) ^ (1 + ε / 2) := by dsimp [C]; ring
  simpa only [D, skSymmetrize_skRowScaledMatrix] using hgr.trans hfin

end EqIto2Pt

section EqIto2Pt2

private lemma deriv_deriv_sq_magTwoPtDiff_inactive {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (B : Finset (Fin N)) {i k j l : Fin N} (hil : i ≠ l) (hlB : l ∈ B) (τ' : Fin N → Bool) :
    let E : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k * skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skMag (skSymmetrize g') h ∅ (insert i B) τ' k *
          skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (E (skBondUpdate g i l y)) ^ 2)) (g i l) = 0 := by
  intro E
  have hconst : (fun y ↦ (E (skBondUpdate g i l y)) ^ 2) =
      fun _ ↦ (E (skBondUpdate g i l 0)) ^ 2 := funext fun y ↦ by
    dsimp only [E]
    have h1 := skMag_bondUpdate_of_mem_right (skSymmetrize g) h hil
      (Or.inr (mem_sdiff.mpr ⟨hlB, fun hm ↦ hil (mem_singleton.mp hm).symm⟩)) τ' k y
    have h2 := skTwoPt_bondUpdate_of_mem_right (skSymmetrize g) h hil
      (Or.inr (mem_sdiff.mpr ⟨hlB, fun hm ↦ hil (mem_singleton.mp hm).symm⟩)) τ' k j y
    have h3 := skMag_bondUpdate_of_mem_right (skSymmetrize g) h hil
      (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k y
    have h4 := skTwoPt_bondUpdate_of_mem_right (skSymmetrize g) h hil
      (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k j y
    rw [skSymmetrize_bondUpdate_comm, skSymmetrize_bondUpdate_comm, h1, h2, h3, h4]
  simp [hconst]

private lemma deriv_deriv_sq_magTwoPtDiff_cond {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k j l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (τ' : Fin N → Bool) :
    let E : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k * skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skMag (skSymmetrize g') h ∅ (insert i B) τ' k *
          skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    let mk := skMag g h {i} B τ' k; let ml := skMag g h {i} B τ' l
    let mkj := skTwoPt g h {i} B τ' k j; let mkl := skTwoPt g h {i} B τ' k l
    let mjl := skTwoPt g h {i} B τ' j l; let mkjl := skThreePt g h {i} B τ' k j l
    deriv (deriv (fun y ↦ (E (skBondUpdate g i l y)) ^ 2)) (g i l) =
      2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 +
        2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)) := by
  intro E mk ml mkj mkl mjl mkjl
  have hl_not : l ∉ ({i} : Finset (Fin N)) ∪ B := by simp [hil.symm, hlB]
  have hconst_m (y : ℝ) := skMag_bondUpdate_of_mem_right g h hil
    (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k y
  have hconst_t (y : ℝ) := skTwoPt_bondUpdate_of_mem_right g h hil
    (Or.inl (mem_sdiff.mpr ⟨mem_insert_self i B, notMem_empty i⟩)) τ' k j y
  let f : ℝ → ℝ := fun y ↦ E (skBondUpdate g i l y)
  let f' : ℝ → ℝ := fun y ↦ isingSpin (τ' i) * (
    skTwoPt (skBondUpdate g i l y) h {i} B τ' k j * skTwoPt (skBondUpdate g i l y) h {i} B τ' k l +
    skMag (skBondUpdate g i l y) h {i} B τ' k * skThreePt (skBondUpdate g i l y) h {i} B τ' k j l)
  let f'' : ℝ → ℝ := fun y ↦ -2 * (
    skMag (skBondUpdate g i l y) h {i} B τ' l *
      skTwoPt (skBondUpdate g i l y) h {i} B τ' k j *
      skTwoPt (skBondUpdate g i l y) h {i} B τ' k l +
    skMag (skBondUpdate g i l y) h {i} B τ' k * (
      skMag (skBondUpdate g i l y) h {i} B τ' l *
        skThreePt (skBondUpdate g i l y) h {i} B τ' k j l +
      skTwoPt (skBondUpdate g i l y) h {i} B τ' j l *
        skTwoPt (skBondUpdate g i l y) h {i} B τ' k l) -
    skTwoPt (skBondUpdate g i l y) h {i} B τ' k l *
      skThreePt (skBondUpdate g i l y) h {i} B τ' k j l)
  have hf₁ (y : ℝ) : HasDerivAt f (f' y) y := by
    have hf_eq : f = fun y ↦
        skMag (skBondUpdate g i l y) h {i} B τ' k *
          skTwoPt (skBondUpdate g i l y) h {i} B τ' k j -
        skMag (skBondUpdate g i l 0) h ∅ (insert i B) τ' k *
          skTwoPt (skBondUpdate g i l 0) h ∅ (insert i B) τ' k j := funext fun y ↦ by
      simp only [f, E, skSymmetrize_skBondUpdate hsym, hconst_m, hconst_t]
    rw [hf_eq]
    have hm := hasDerivAt_skMag_bondUpdate_cond g h hil (mem_singleton_self i) hl_not τ' k y
    have ht := hasDerivAt_skTwoPt_bondUpdate_cond g h hil (mem_singleton_self i) hl_not τ' k j y
    refine ((hm.mul ht).sub_const _).congr_deriv ?_; dsimp [f']; ring
  have hf₂ (y : ℝ) : HasDerivAt f' (f'' y) y := by
    have hm := hasDerivAt_skMag_bondUpdate_cond g h hil (mem_singleton_self i) hl_not τ' k y
    have hkj := hasDerivAt_skTwoPt_bondUpdate_cond g h hil (mem_singleton_self i) hl_not τ' k j y
    have hkl := hasDerivAt_skTwoPt_bondUpdate_cond g h hil (mem_singleton_self i) hl_not τ' k l y
    have h3 := hasDerivAt_skThreePt_bondUpdate_cond g h hil (mem_singleton_self i) hl_not τ' k j y
    rw [skThreePt_self_snd_thd] at hkl
    refine (((hkj.mul hkl).add (hm.mul h3)).const_mul (isingSpin (τ' i))).congr_deriv ?_
    have hsq : isingSpin (τ' i) * isingSpin (τ' i) = 1 := by rw [← sq, isingSpin_sq]
    dsimp [f'']
    linear_combination (-2 * (
      skMag (skBondUpdate g i l y) h {i} B τ' l *
        skTwoPt (skBondUpdate g i l y) h {i} B τ' k j *
        skTwoPt (skBondUpdate g i l y) h {i} B τ' k l +
      skMag (skBondUpdate g i l y) h {i} B τ' k * (
        skMag (skBondUpdate g i l y) h {i} B τ' l *
          skThreePt (skBondUpdate g i l y) h {i} B τ' k j l +
        skTwoPt (skBondUpdate g i l y) h {i} B τ' j l *
          skTwoPt (skBondUpdate g i l y) h {i} B τ' k l) -
      skTwoPt (skBondUpdate g i l y) h {i} B τ' k l *
        skThreePt (skBondUpdate g i l y) h {i} B τ' k j l)) * hsq
  have hcomp := deriv_deriv_comp_of_hasDerivAt (fun x ↦ by simpa using hasDerivAt_pow 2 x)
    (fun x ↦ by simpa using (hasDerivAt_id x).const_mul 2) hf₁ hf₂ (g i l)
  simp only [f, f', f'', skBondUpdate_apply_self hsym i l] at hcomp
  exact hcomp

private lemma magTwoPtDiff_diag_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k j l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (hlkj : l = k ∨ l = j) (τ' : Fin N → Bool) :
    let E : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k * skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skMag (skSymmetrize g') h ∅ (insert i B) τ' k *
          skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (E (skBondUpdate g i l y)) ^ 2)) (g i l) ≤
      128 * ((skTwoPt g h {i} B τ' k j) ^ 2 + (skTwoPt g h ∅ (insert i B) τ' k j) ^ 2) := by
  intro E
  rw [deriv_deriv_sq_magTwoPtDiff_cond hsym h hil hlB τ']
  let mk := skMag g h {i} B τ' k; let ml := skMag g h {i} B τ' l
  let mkj := skTwoPt g h {i} B τ' k j; let mkl := skTwoPt g h {i} B τ' k l
  let mjl := skTwoPt g h {i} B τ' j l; let mkjl := skThreePt g h {i} B τ' k j l
  let mk_rem := skMag g h ∅ (insert i B) τ' k; let mkj_rem := skTwoPt g h ∅ (insert i B) τ' k j
  have hmk_bd : |mk| ≤ 1 := abs_skMag_le_one g h {i} B τ' k
  have hml_bd : |ml| ≤ 1 := abs_skMag_le_one g h {i} B τ' l
  have hmkr_bd : |mk_rem| ≤ 1 := abs_skMag_le_one g h ∅ (insert i B) τ' k
  have hmkl_bd : |mkl| ≤ 2 := abs_skTwoPt_le g h {i} B τ' k l
  have hmkjl_eq : mkjl = -2 * ml * mkj := by
    rcases hlkj with rfl | rfl
    · exact skThreePt_self_fst_thd g h {i} B τ' l j
    · exact skThreePt_self_snd_thd g h {i} B τ' k l
  have hmjl_mkl_bd : |mjl * mkl| ≤ 2 * |mkj| := by
    have h1m : |1 - ml ^ 2| ≤ 1 := by
      have hm2 : ml ^ 2 ≤ 1 := by nlinarith [abs_le.mp hml_bd]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ml]
    rcases hlkj with rfl | rfl
    · rw [show mkl = 1 - ml ^ 2 from skTwoPt_self g h {i} B τ' l,
        show mjl = mkj from (skTwoPt_symm g h {i} B τ' j l).symm, abs_mul]
      exact (mul_le_mul_of_nonneg_left h1m (abs_nonneg _)).trans (by linarith [abs_nonneg mkj])
    · rw [show mjl = 1 - ml ^ 2 from skTwoPt_self g h {i} B τ' l,
        show mkl = mkj from rfl, abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left h1m (abs_nonneg _)).trans (by linarith [abs_nonneg mkj])
  have hmkl_kj_bd : |mkj * mkl| ≤ 2 * |mkj| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hmkl_bd (abs_nonneg _)
  have hmkjl_bd : |mkjl| ≤ 2 * |mkj| := by
    rw [hmkjl_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    nlinarith [hml_bd, abs_nonneg mkj]
  have hd1_abs : |isingSpin (τ' i) * (mkj * mkl + mk * mkjl)| ≤ 4 * |mkj| := by
    rw [abs_mul, abs_isingSpin, one_mul]
    have hmk_mkjl : |mk * mkjl| ≤ 2 * |mkj| := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hmk_bd (abs_nonneg _)).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have hd1_sq : 2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 ≤ 32 * mkj ^ 2 := by
    rw [← sq_abs (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)), ← sq_abs mkj]
    nlinarith [hd1_abs, abs_nonneg (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)), abs_nonneg mkj]
  have hd2_abs : |-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)| ≤
      20 * |mkj| := by
    rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    have ha : |ml * mkj * mkl| ≤ 2 * |mkj| := by
      rw [mul_assoc, abs_mul]
      exact (mul_le_mul hml_bd hmkl_kj_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hb : |mk * (ml * mkjl + mjl * mkl)| ≤ 4 * |mkj| := by
      rw [abs_mul]
      have hml_mkjl : |ml * mkjl| ≤ 2 * |mkj| := by
        rw [abs_mul]
        exact (mul_le_mul hml_bd hmkjl_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hin : |ml * mkjl + mjl * mkl| ≤ 4 * |mkj| :=
        (abs_add_le (ml * mkjl) (mjl * mkl)).trans (by linarith [hml_mkjl, hmjl_mkl_bd])
      exact (mul_le_mul hmk_bd hin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hc : |mkl * mkjl| ≤ 4 * |mkj| := by
      rw [abs_mul]
      exact (mul_le_mul hmkl_bd hmkjl_bd (abs_nonneg _) zero_le_two).trans_eq (by ring)
    have h1 := abs_sub (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl)) (mkl * mkjl)
    have h2 := abs_add_le (ml * mkj * mkl) (mk * (ml * mkjl + mjl * mkl))
    linarith
  have hE_abs : |E g| ≤ |mkj| + |mkj_rem| := by
    dsimp [E]; rw [skSymmetrize_eq_self hsym]
    have ha : |mk * mkj| ≤ |mkj| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right hmk_bd (abs_nonneg mkj)
    have hb : |mk_rem * mkj_rem| ≤ |mkj_rem| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right hmkr_bd (abs_nonneg mkj_rem)
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have hcross : 2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)) ≤
      40 * mkj ^ 2 + 40 * |mkj| * |mkj_rem| := by
    calc 2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl))
        ≤ |2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl))| :=
          le_abs_self _
      _ = 2 * |E g| * |-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      _ ≤ 2 * (|mkj| + |mkj_rem|) * (20 * |mkj|) := by gcongr
      _ = 40 * mkj ^ 2 + 40 * |mkj| * |mkj_rem| := by rw [← sq_abs mkj]; ring
  have ham : 40 * |mkj| * |mkj_rem| ≤ 20 * mkj ^ 2 + 20 * mkj_rem ^ 2 := by
    rw [← sq_abs mkj, ← sq_abs mkj_rem]; nlinarith [sq_nonneg (|mkj| - |mkj_rem|)]
  change 2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 +
      2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)) ≤
      128 * (mkj ^ 2 + mkj_rem ^ 2)
  linarith [hd1_sq, hcross, ham, sq_nonneg mkj, sq_nonneg mkj_rem]

private lemma magTwoPtDiff_offdiag_branch_bound {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {B : Finset (Fin N)} {i k j l : Fin N}
    (hil : i ≠ l) (hlB : l ∉ B) (τ' : Fin N → Bool) :
    let E : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k * skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skMag (skSymmetrize g') h ∅ (insert i B) τ' k *
          skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    deriv (deriv (fun y ↦ (E (skBondUpdate g i l y)) ^ 2)) (g i l) ≤
      4 * (E g) ^ 2 + 24 * (skThreePt g h {i} B τ' k j l) ^ 2 +
        6 * (skTwoPt g h {i} B τ' k l) ^ 4 + 2 * (skTwoPt g h {i} B τ' j l) ^ 4 +
        4 * (skTwoPt g h {i} B τ' k j) ^ 4 := by
  intro E
  rw [deriv_deriv_sq_magTwoPtDiff_cond hsym h hil hlB τ']
  let mk := skMag g h {i} B τ' k; let ml := skMag g h {i} B τ' l
  let mkj := skTwoPt g h {i} B τ' k j; let mkl := skTwoPt g h {i} B τ' k l
  let mjl := skTwoPt g h {i} B τ' j l; let mkjl := skThreePt g h {i} B τ' k j l
  have hmk2 : mk ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_skMag_le_one g h {i} B τ' k)]
  have hml2 : ml ^ 2 ≤ 1 := by nlinarith [abs_le.mp (abs_skMag_le_one g h {i} B τ' l)]
  have hmkl2 : mkl ^ 2 ≤ 4 := by nlinarith [abs_le.mp (abs_skTwoPt_le g h {i} B τ' k l)]
  have hd1 : 2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 ≤
      4 * mkj ^ 2 * mkl ^ 2 + 4 * mk ^ 2 * mkjl ^ 2 := by
    rw [mul_pow, isingSpin_sq, one_mul]; nlinarith [sq_nonneg (mkj * mkl - mk * mkjl)]
  have hd1' : 4 * mkj ^ 2 * mkl ^ 2 + 4 * mk ^ 2 * mkjl ^ 2 ≤
      2 * mkj ^ 4 + 2 * mkl ^ 4 + 4 * mkjl ^ 2 := by
    have ha : 4 * mkj ^ 2 * mkl ^ 2 ≤ 2 * mkj ^ 4 + 2 * mkl ^ 4 := by
      nlinarith [sq_nonneg (mkj ^ 2 - mkl ^ 2)]
    have hb : 4 * mk ^ 2 * mkjl ^ 2 ≤ 4 * mkjl ^ 2 := by nlinarith [sq_nonneg mkjl]
    linarith
  have hc1 : -4 * E g * (ml * mkj * mkl) ≤ (E g) ^ 2 + 2 * mkj ^ 4 + 2 * mkl ^ 4 := by
    have ha : -4 * E g * (ml * mkj * mkl) ≤ (E g) ^ 2 + 4 * ml ^ 2 * (mkj ^ 2 * mkl ^ 2) := by
      nlinarith [sq_nonneg (E g + 2 * ml * mkj * mkl)]
    have hb : 4 * ml ^ 2 * (mkj ^ 2 * mkl ^ 2) ≤ 4 * (mkj ^ 2 * mkl ^ 2) := by
      nlinarith [sq_nonneg (mkj * mkl)]
    have hc : 4 * (mkj ^ 2 * mkl ^ 2) ≤ 2 * mkj ^ 4 + 2 * mkl ^ 4 := by
      nlinarith [sq_nonneg (mkj ^ 2 - mkl ^ 2)]
    linarith
  have hc2 : -4 * E g * (mk * (ml * mkjl)) ≤ (E g) ^ 2 + 4 * mkjl ^ 2 := by
    have ha : -4 * E g * (mk * (ml * mkjl)) ≤ (E g) ^ 2 + 4 * (mk ^ 2 * ml ^ 2) * mkjl ^ 2 := by
      nlinarith [sq_nonneg (E g + 2 * mk * ml * mkjl)]
    have hb : mk ^ 2 * ml ^ 2 ≤ 1 := by nlinarith [sq_nonneg mk, sq_nonneg ml]
    have hc : 4 * (mk ^ 2 * ml ^ 2) * mkjl ^ 2 ≤ 4 * mkjl ^ 2 := by nlinarith [sq_nonneg mkjl]
    linarith
  have hc3 : -4 * E g * (mk * (mjl * mkl)) ≤ (E g) ^ 2 + 2 * mjl ^ 4 + 2 * mkl ^ 4 := by
    have ha : -4 * E g * (mk * (mjl * mkl)) ≤ (E g) ^ 2 + 4 * mk ^ 2 * (mjl ^ 2 * mkl ^ 2) := by
      nlinarith [sq_nonneg (E g + 2 * mk * mjl * mkl)]
    have hb : 4 * mk ^ 2 * (mjl ^ 2 * mkl ^ 2) ≤ 4 * (mjl ^ 2 * mkl ^ 2) := by
      nlinarith [sq_nonneg (mjl * mkl)]
    have hc : 4 * (mjl ^ 2 * mkl ^ 2) ≤ 2 * mjl ^ 4 + 2 * mkl ^ 4 := by
      nlinarith [sq_nonneg (mjl ^ 2 - mkl ^ 2)]
    linarith
  have hc4 : 4 * E g * (mkl * mkjl) ≤ (E g) ^ 2 + 16 * mkjl ^ 2 := by
    have ha : 4 * E g * (mkl * mkjl) ≤ (E g) ^ 2 + 4 * mkl ^ 2 * mkjl ^ 2 := by
      nlinarith [sq_nonneg (E g - 2 * mkl * mkjl)]
    have hb : 4 * mkl ^ 2 * mkjl ^ 2 ≤ 16 * mkjl ^ 2 := by nlinarith [sq_nonneg mkjl]
    linarith
  have hsum_eq : 2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 +
      2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)) =
      2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 +
        (-4 * E g * (ml * mkj * mkl)) + (-4 * E g * (mk * (ml * mkjl))) +
        (-4 * E g * (mk * (mjl * mkl))) + 4 * E g * (mkl * mkjl) := by ring
  change 2 * (isingSpin (τ' i) * (mkj * mkl + mk * mkjl)) ^ 2 +
      2 * E g * (-2 * (ml * mkj * mkl + mk * (ml * mkjl + mjl * mkl) - mkl * mkjl)) ≤ _
  linarith [hd1, hd1', hc1, hc2, hc3, hc4, hsum_eq]

private lemma integrable_deriv_deriv_sq_magTwoPtDiff {N : ℕ} (h : ℝ)
    {s : SKBond N → ℝ} (B : Finset (Fin N)) {i k j l : Fin N} (hil : i ≠ l)
    (τ' : Fin N → Bool) {r : ℝ} (hr : 0 ≤ r) :
    let E : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦
      skMag (skSymmetrize g') h {i} B τ' k * skTwoPt (skSymmetrize g') h {i} B τ' k j -
        skMag (skSymmetrize g') h ∅ (insert i B) τ' k *
          skTwoPt (skSymmetrize g') h ∅ (insert i B) τ' k j
    Integrable (fun w ↦ deriv (deriv (fun y ↦
        (E (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
      (skRowScaledMatrix i s r w i l)) (skStdMeasure N) := by
  intro E
  by_cases hlB : l ∈ B
  · have hz (w : SKBond N → ℝ) : deriv (deriv (fun y ↦
        (E (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
        (skRowScaledMatrix i s r w i l) = 0 :=
      deriv_deriv_sq_magTwoPtDiff_inactive (skRowScaledMatrix i s r w) h B hil hlB τ'
    simp_rw [hz]; exact integrable_zero _ _ _
  · have hE_pdb : PolyDerivBounded E :=
      (((polyDerivBounded_skMag h {i} B τ' k).comp_clm (skSymmetrizeCLM N)).mul
        ((polyDerivBounded_skTwoPt h {i} B τ' k j).comp_clm (skSymmetrizeCLM N))).sub
        (((polyDerivBounded_skMag h ∅ (insert i B) τ' k).comp_clm (skSymmetrizeCLM N)).mul
        ((polyDerivBounded_skTwoPt h ∅ (insert i B) τ' k j).comp_clm (skSymmetrizeCLM N)))
    have hmk := polyDerivBounded_skMag h {i} B τ' k
    have hml := polyDerivBounded_skMag h {i} B τ' l
    have hmkj := polyDerivBounded_skTwoPt h {i} B τ' k j
    have hmkl := polyDerivBounded_skTwoPt h {i} B τ' k l
    have hmjl := polyDerivBounded_skTwoPt h {i} B τ' j l
    have hmkjl := polyDerivBounded_skThreePt h {i} B τ' k j l
    have hd1_pdb := ((hmkj.mul hmkl).add (hmk.mul hmkjl)).smul (isingSpin (τ' i))
    have hd2_pdb := (((((hml.mul hmkj).mul hmkl).add
      (hmk.mul ((hml.mul hmkjl).add (hmjl.mul hmkl)))).sub (hmkl.mul hmkjl))).smul (-2)
    have heq (w : SKBond N → ℝ) :
        deriv (deriv (fun y ↦ (E (skBondUpdate (skRowScaledMatrix i s r w) i l y)) ^ 2))
          (skRowScaledMatrix i s r w i l) =
        2 * (isingSpin (τ' i) * (skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k j *
            skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k l +
            skMag (skRowScaledMatrix i s r w) h {i} B τ' k *
            skThreePt (skRowScaledMatrix i s r w) h {i} B τ' k j l)) ^ 2 +
          2 * E (skRowScaledMatrix i s r w) *
            (-2 * (skMag (skRowScaledMatrix i s r w) h {i} B τ' l *
              skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k j *
              skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k l +
              skMag (skRowScaledMatrix i s r w) h {i} B τ' k *
                (skMag (skRowScaledMatrix i s r w) h {i} B τ' l *
                  skThreePt (skRowScaledMatrix i s r w) h {i} B τ' k j l +
                skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' j l *
                  skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k l) -
              skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k l *
                skThreePt (skRowScaledMatrix i s r w) h {i} B τ' k j l)) :=
      deriv_deriv_sq_magTwoPtDiff_cond (skRowScaledMatrix_symm i s r w) h hil hlB τ'
    simp_rw [heq]
    exact int_rowScaled i s hr ((hd1_pdb.sq.smul 2).add ((hE_pdb.smul 2).mul hd2_pdb))

/-- Conditioned magnetization-times-two-point cavity removal $L^2$ bound (`eq:ito2pt2`) along the
row-scaled interpolation matrix `skRowScaledMatrix i s r w` for `0 ≤ t < Real.log 2` and
`r ∈ [0, 1]`. -/
theorem skMag_mul_skTwoPt_cond_sub_removed_sq_integral_rowScale_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (B : Finset (Fin N)) {i k j : Fin N},
          i ≠ k → i ≠ j → k ≠ j → i ∉ B → k ∉ B → j ∉ B →
          ∀ (τ' : Fin N → Bool) {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 →
            ∫ w, (skMag (skRowScaledMatrix i s r w) h {i} B τ' k *
                skTwoPt (skRowScaledMatrix i s r w) h {i} B τ' k j -
              skMag (skRowScaledMatrix i s r w) h ∅ (insert i B) τ' k *
                skTwoPt (skRowScaledMatrix i s r w) h ∅ (insert i B) τ' k j) ^ 2
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_sq_integral_uniform_le
  obtain ⟨ε₃, hε₃, hbd₃⟩ := exists_eps_forall_skThreePt_sq_integral_le ht0 ht1
  obtain ⟨ε₄, hε₄, hbd₄⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  refine ⟨min (min ε₃ ε₄) 2, lt_min (lt_min hε₃ hε₄) zero_lt_two, fun ε hε ↦ ?_⟩
  have hε₃' : ε ∈ Set.Ioo (0 : ℝ) ε₃ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε₄' : ε ∈ Set.Ioo (0 : ℝ) ε₄ :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hε2 : ε ≤ 2 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C₃, hC₃, h₃⟩ := hbd₃ ε hε₃'
  obtain ⟨C₄, hC₄, h₄⟩ := hbd₄ ε hε₄'
  let K : ℝ := 512 * C₂ + 24 * C₃ + 12 * C₄
  have hK : 0 < K := by dsimp [K]; positivity
  let C : ℝ := Real.exp (2 * Real.log 2 + 1 / 2) * (Real.log 2 * K)
  refine ⟨C, by have : 0 < Real.log 2 := Real.log_pos one_lt_two; dsimp [C]; positivity,
    fun N h s hs B i k j hik hij hkj hiB hkB hjB τ' r hr ↦ ?_⟩
  have hN2 : 2 ≤ N := two_le_of_ne hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  let E : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    skMag (skSymmetrize g) h {i} B τ' k * skTwoPt (skSymmetrize g) h {i} B τ' k j -
      skMag (skSymmetrize g) h ∅ (insert i B) τ' k *
        skTwoPt (skSymmetrize g) h ∅ (insert i B) τ' k j
  have hE_pdb : PolyDerivBounded E :=
    (((polyDerivBounded_skMag h {i} B τ' k).comp_clm (skSymmetrizeCLM N)).mul
      ((polyDerivBounded_skTwoPt h {i} B τ' k j).comp_clm (skSymmetrizeCLM N))).sub
      (((polyDerivBounded_skMag h ∅ (insert i B) τ' k).comp_clm (skSymmetrizeCLM N)).mul
      ((polyDerivBounded_skTwoPt h ∅ (insert i B) τ' k j).comp_clm (skSymmetrizeCLM N)))
  have h0 (w : SKBond N → ℝ) : E (skRowScaledMatrix i s 0 w) = 0 := by
    dsimp [E]
    rw [skRowScaledMatrix_zero, skSymmetrize_eq_self (skZeroRow_symm (skScaledMatrix_symm s w) i)]
    have hm := skMag_zeroRow_insert_left (skScaledMatrix s w) h (notMem_empty i) hiB hik.symm τ'
    have ht := skTwoPt_zeroRow_insert_left (skScaledMatrix s w) h (notMem_empty i) hiB
      hik.symm hij.symm τ'
    have hmr := skMag_zeroRow_of_mem_right (skScaledMatrix s w) h
      (notMem_empty i) (mem_insert_self i B) τ' k
    have htr := skTwoPt_zeroRow_of_mem_right (skScaledMatrix s w) h
      (notMem_empty i) (mem_insert_self i B) τ' k j
    simp only [insert_empty_eq] at hm ht; rw [hm, ht, hmr, htr, sub_self]
  let α : ℝ := 2 * t + 1 / 2
  let K_err : ℝ := (t * K / (N : ℝ) ^ (1 + ε / 2)) / 2
  have hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (∑ l ∈ Finset.univ.erase i, (skSymMatrix s i l / N) *
        ∫ w, deriv (deriv (fun y ↦ (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
          (skRowScaledMatrix i s x w i l) ∂skStdMeasure N) ≤
      2 * α * (∫ w, (E (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N) + 2 * K_err := by
    intro x hx
    have hs_x : ∀ e, skRowMulScale i s x e ∈ Set.Icc (0 : ℝ) t := skRowMulScale_mem_Icc i hs hx
    let φx := ∫ w, (E (skRowScaledMatrix i s x w)) ^ 2 ∂skStdMeasure N
    have hφ_nn : 0 ≤ φx := integral_nonneg fun _ ↦ sq_nonneg _
    have hterm_le (l : Fin N) (hl : l ∈ Finset.univ.erase i) :
        (skSymMatrix s i l / N) *
          ∫ w, deriv (deriv (fun y ↦ (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
            (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
          (if l = k ∨ l = j then (t / N) * (256 * C₂ / N) else 0) +
            (if l ∉ B ∧ l ≠ k ∧ l ≠ j then
              (4 * t * φx + t * (24 * C₃ + 12 * C₄) / (N : ℝ) ^ (1 + ε / 2)) / N else 0) := by
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      have hsl_nn : 0 ≤ skSymMatrix s i l / N := by
        rw [skSymMatrix_skBondOfNe s hli]; exact div_nonneg (hs _).1 hNpos.le
      have hsl_le : skSymMatrix s i l / N ≤ t / N := by
        rw [skSymMatrix_skBondOfNe s hli]; exact div_le_div_of_nonneg_right (hs _).2 hNpos.le
      by_cases hlB : l ∈ B
      · have hz (w : SKBond N → ℝ) :
            deriv (deriv (fun y ↦ (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
              (skRowScaledMatrix i s x w i l) = 0 :=
          deriv_deriv_sq_magTwoPtDiff_inactive (skRowScaledMatrix i s x w) h B hli.symm hlB τ'
        simp_rw [hz, integral_zero, mul_zero]; split_ifs <;> positivity
      · have hint_dd := integrable_deriv_deriv_sq_magTwoPtDiff h B (k := k) (j := j) hli.symm τ'
          hx.1 (s := s) (r := x)
        by_cases hlkj : l = k ∨ l = j
        · have hnot : ¬(l ∉ B ∧ l ≠ k ∧ l ≠ j) := fun h0 ↦ hlkj.elim h0.2.1 h0.2.2
          simp only [hlkj, ↓reduceIte, hnot, add_zero]
          have g_int (A₁ B₁ : Finset (Fin N)) := int_rowScaled i s hx.1
            ((polyDerivBounded_skTwoPt h A₁ B₁ τ' k j).sq)
          have gSum := ((g_int {i} B).fun_add (g_int ∅ (insert i B))).const_mul 128
          have himono := integral_mono hint_dd gSum fun w ↦
            magTwoPtDiff_diag_branch_bound (skRowScaledMatrix_symm i s x w) h hli.symm hlB hlkj τ'
          rw [integral_const_mul, integral_add (g_int {i} B) (g_int ∅ (insert i B))] at himono
          simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hx.1] at himono
          have hb1 := hbd₂ N h ⟨ht0, ht1⟩ hs_x {i} B hkj τ'
          have hb2 := hbd₂ N h ⟨ht0, ht1⟩ hs_x ∅ (insert i B) hkj τ'
          have hI : ∫ w, deriv (deriv (fun y ↦
                (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
              (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤ 256 * C₂ / (N : ℝ) := by
            have h0' : ∫ w, deriv (deriv (fun y ↦
                  (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
                (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
                128 * (∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h {i} B τ' k j ^ 2
                    ∂skStdMeasure N +
                  ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h ∅ (insert i B) τ' k j ^ 2
                    ∂skStdMeasure N) := by
              simpa only [← skRowScaledMatrix_eq_skScaledMatrix i s hx.1] using himono
            exact h0'.trans ((mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by norm_num)).trans_eq
              (by ring))
          exact (mul_le_mul_of_nonneg_left hI hsl_nn).trans
            (mul_le_mul_of_nonneg_right hsl_le (by positivity))
        · push Not at hlkj
          have hoff_if : (if l = k ∨ l = j then (t / N) * (256 * C₂ / N) else 0) +
              (if l ∉ B ∧ l ≠ k ∧ l ≠ j then
                (4 * t * φx + t * (24 * C₃ + 12 * C₄) / (N : ℝ) ^ (1 + ε / 2)) / N else 0) =
              (4 * t * φx + t * (24 * C₃ + 12 * C₄) / (N : ℝ) ^ (1 + ε / 2)) / N := by
            simp [hlB, hlkj.1, hlkj.2]
          rw [hoff_if]
          have hE_int := int_rowScaled i s hx.1 hE_pdb.sq
          have hT3_int := int_rowScaled i s hx.1 ((polyDerivBounded_skThreePt h {i} B τ' k j l).sq)
          have hT4_int (a b : Fin N) := int_rowScaled i s hx.1
            ((polyDerivBounded_skTwoPt h {i} B τ' a b).pow 4)
          have hSum := ((((hE_int.const_mul 4).fun_add (hT3_int.const_mul 24)).fun_add
            ((hT4_int k l).const_mul 6)).fun_add ((hT4_int j l).const_mul 2)).fun_add
            ((hT4_int k j).const_mul 4)
          have himono := integral_mono hint_dd hSum fun w ↦
            magTwoPtDiff_offdiag_branch_bound (skRowScaledMatrix_symm i s x w)
              h hli.symm hlB τ'
          rw [integral_add ((((hE_int.const_mul 4).fun_add (hT3_int.const_mul 24)).fun_add
              ((hT4_int k l).const_mul 6)).fun_add ((hT4_int j l).const_mul 2))
              ((hT4_int k j).const_mul 4),
            integral_add (((hE_int.const_mul 4).fun_add (hT3_int.const_mul 24)).fun_add
              ((hT4_int k l).const_mul 6)) ((hT4_int j l).const_mul 2),
            integral_add ((hE_int.const_mul 4).fun_add (hT3_int.const_mul 24))
              ((hT4_int k l).const_mul 6),
            integral_add (hE_int.const_mul 4) (hT3_int.const_mul 24),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul] at himono
          simp_rw [skRowScaledMatrix_eq_skScaledMatrix i s hx.1] at himono
          have hb3 := h₃ N h hs_x {i} B hkj hlkj.1.symm hlkj.2.symm τ'
          have hb4kl := h₄ N h hs_x {i} B hlkj.1.symm τ'
          have hb4jl := h₄ N h hs_x {i} B hlkj.2.symm τ'
          have hb4kj := h₄ N h hs_x {i} B hkj τ'
          have hI : ∫ w, deriv (deriv (fun y ↦
                (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
              (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
              4 * φx + (24 * C₃ + 12 * C₄) / (N : ℝ) ^ (1 + ε / 2) := by
            have h0' : ∫ w, deriv (deriv (fun y ↦
                  (E (skBondUpdate (skRowScaledMatrix i s x w) i l y)) ^ 2))
                (skRowScaledMatrix i s x w i l) ∂skStdMeasure N ≤
                4 * φx + 24 * ∫ a, skThreePt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' k j l ^ 2 ∂skStdMeasure N +
                  6 * ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' k l ^ 4 ∂skStdMeasure N +
                  2 * ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' j l ^ 4 ∂skStdMeasure N +
                  4 * ∫ a, skTwoPt (skScaledMatrix (skRowMulScale i s x) a) h
                    {i} B τ' k j ^ 4 ∂skStdMeasure N := by
              simpa only [φx, ← skRowScaledMatrix_eq_skScaledMatrix i s hx.1] using himono
            exact h0'.trans ((add_le_add (add_le_add (add_le_add (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hb3 (by norm_num)))
              (mul_le_mul_of_nonneg_left hb4kl (by norm_num)))
              (mul_le_mul_of_nonneg_left hb4jl (by norm_num)))
              (mul_le_mul_of_nonneg_left hb4kj (by norm_num))).trans_eq (by ring))
          have hm := (mul_le_mul_of_nonneg_left hI hsl_nn).trans
            (mul_le_mul_of_nonneg_right hsl_le (by positivity))
          exact hm.trans_eq (by ring)
    have hsum := (Finset.sum_le_sum hterm_le).trans_eq Finset.sum_add_distrib
    have hdiag := sum_diag_two_le (i := i) (k := k) (j := j) (a := (t / N) * (256 * C₂ / N))
      (by positivity)
    have hdiag_rpow : 2 * ((t / N) * (256 * C₂ / N)) ≤
        t * (512 * C₂) / (N : ℝ) ^ (1 + ε / 2) := by
      rw [show 2 * ((t / N) * (256 * C₂ / N)) = (t * (512 * C₂)) / (N : ℝ) ^ 2 by ring]
      exact div_pow_two_le_div_rpow hN1 hε2 (by positivity) le_rfl
    have hoff := sum_offdiag_card_le hNpos i (fun l ↦ l ∉ B ∧ l ≠ k ∧ l ≠ j)
      (c := 4 * t * φx + t * (24 * C₃ + 12 * C₄) / (N : ℝ) ^ (1 + ε / 2)) (by positivity)
    have hle : 4 * t * φx ≤ 2 * α * φx := by dsimp [α]; nlinarith
    have hk_eq : t * (512 * C₂) / (N : ℝ) ^ (1 + ε / 2) +
        t * (24 * C₃ + 12 * C₄) / (N : ℝ) ^ (1 + ε / 2) = 2 * K_err := by
      dsimp [K_err, K]; ring
    linarith
  have hgr := gronwall_rowScaled_sq i (fun e ↦ (hs e).1) hE_pdb h0
    (by dsimp [α]; linarith) (by dsimp [K_err]; positivity) hstep hr
  have hexp_le : Real.exp α - 1 ≤ Real.exp (2 * Real.log 2 + 1 / 2) := by
    have h1 := Real.exp_le_exp.mpr (show α ≤ 2 * Real.log 2 + 1 / 2 by dsimp [α]; linarith)
    linarith
  have hba_le : K_err / α ≤ (Real.log 2 * K) / (N : ℝ) ^ (1 + ε / 2) := by
    dsimp [α, K_err]
    rw [show ((t * K / (N : ℝ) ^ (1 + ε / 2)) / 2) / (2 * t + 1 / 2) =
        (t / (4 * t + 1)) * (K / (N : ℝ) ^ (1 + ε / 2)) from by
      have ht1p : 2 * t + 1 / 2 ≠ 0 := by linarith
      field_simp [ht1p]; ring]
    have hfrac : t / (4 * t + 1) ≤ Real.log 2 :=
      (div_le_div_of_nonneg_left ht0 zero_lt_one (by linarith)).trans ((div_one t).symm ▸ ht1.le)
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq (by ring)
  have hfin : (Real.exp α - 1) * (K_err / α) ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
    calc (Real.exp α - 1) * (K_err / α)
        ≤ Real.exp (2 * Real.log 2 + 1 / 2) * ((Real.log 2 * K) / (N : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul hexp_le hba_le (by dsimp [α, K_err]; positivity) (Real.exp_pos _).le
      _ = C / (N : ℝ) ^ (1 + ε / 2) := by dsimp [C]; ring
  simpa only [E, skSymmetrize_skRowScaledMatrix] using hgr.trans hfin

end EqIto2Pt2

private lemma conv_sq_le_sum_sq {p q a b : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p + q = 1) :
    (p * a + q * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hid : p * a ^ 2 + q * b ^ 2 - (p * a + q * b) ^ 2 =
      (1 - (p + q)) * (p * a ^ 2 + q * b ^ 2) + p * q * (a - b) ^ 2 := by ring
  rw [hpq, sub_self, zero_mul, zero_add] at hid
  have h1 : (p * a + q * b) ^ 2 ≤ p * a ^ 2 + q * b ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hp0 hq0) (sq_nonneg (a - b))]
  have h2 : p * a ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a]
  have h3 : q * b ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
  linarith

private lemma prod_var_sq_le {v dk dj : ℝ} (hv : v ^ 2 ≤ 1) :
    (v * dk * dj) ^ 2 ≤ (dk ^ 4 + dj ^ 4) / 2 := by
  have h2 : (v * dk * dj) ^ 2 ≤ dk ^ 2 * dj ^ 2 := by
    rw [show (v * dk * dj) ^ 2 = v ^ 2 * (dk ^ 2 * dj ^ 2) by ring]
    nlinarith [sq_nonneg (dk * dj)]
  have h3 : 2 * (dk ^ 2 * dj ^ 2) ≤ dk ^ 4 + dj ^ 4 := by nlinarith [sq_nonneg (dk ^ 2 - dj ^ 2)]
  linarith

private lemma abs_sq_mul_le_four {v dk dkj : ℝ} (hv : v ^ 2 ≤ 1) (hdk : dk ^ 2 ≤ 1) :
    (v * dk * dkj) ^ 2 ≤ 4 * dkj ^ 2 := by
  have hmul : v ^ 2 * dk ^ 2 ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg dk]
  rw [show (v * dk * dkj) ^ 2 = (v ^ 2 * dk ^ 2) * dkj ^ 2 by ring]
  nlinarith [sq_nonneg dkj]

section UnconditionedCavityRemoval

/-- Unconditioned two-point cavity removal $L^2$ bound: for $0 \le t < \log 2$ and
$i \notin B$ distinct from $k, j$ ($k \ne j$, $k, j \notin B$),
$\mathbb{E}\bigl[(m_{kj}^{(B)} - m_{kj}^{(B \cup \{i\})})^2\bigr] \le C / N^{1 + \varepsilon/2}$. -/
theorem skTwoPt_sub_removed_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (B : Finset (Fin N)) {i k j : Fin N},
          i ≠ k → i ≠ j → k ≠ j → i ∉ B → k ∉ B → j ∉ B → ∀ (τ : Fin N → Bool),
            ∫ w, (skTwoPt (skScaledMatrix s w) h ∅ B τ k j -
              skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τ k j) ^ 2
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd₁⟩ := skTwoPt_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd₂⟩ := skDelta_skMag_pow_four_integral_rpow_le ht0 ht1
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hbd₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C₂, hC₂, h₂⟩ := hbd₂ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  refine ⟨4 * C₁ + 2 * C₂, by positivity, fun N h s hs B i k j hik hij hkj hiB hkB hjB τ ↦ ?_⟩
  let τp := Function.update τ i true; let τm := Function.update τ i false
  have h_int (A₁ B₁ : Finset (Fin N)) (τ₁ : Fin N → Bool) :
      Integrable (fun w ↦ (skTwoPt (skScaledMatrix s w) h A₁ B₁ τ₁ k j -
        skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τ₁ k j) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_skTwoPt h A₁ B₁ τ₁ k j).sub
        (polyDerivBounded_skTwoPt h ∅ (insert i B) τ₁ k j)).sq)
  have hdm_int (a : Fin N) := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skMag h {i} B τ' a) τ).pow 4)
  have hSum := ((((h_int {i} B τp).const_mul 2).fun_add ((h_int {i} B τm).const_mul 2)).fun_add
    (hdm_int k)).fun_add (hdm_int j)
  have hpt (w : SKBond N → ℝ) :
      (skTwoPt (skScaledMatrix s w) h ∅ B τ k j -
        skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τ k j) ^ 2 ≤
        2 * (skTwoPt (skScaledMatrix s w) h {i} B τp k j -
          skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τp k j) ^ 2 +
        2 * (skTwoPt (skScaledMatrix s w) h {i} B τm k j -
          skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τm k j) ^ 2 +
        (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h {i} B τ' k) τ) ^ 4 +
        (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h {i} B τ' j) τ) ^ 4 := by
    let g := skScaledMatrix s w
    have hcond := skTwoPt_eq_cond_add (skScaledMatrix_symm s w) h (notMem_empty i) hiB τ k j
    simp only [insert_empty_eq] at hcond
    have hrp :=
      (skTwoPt_update_not_mem g h (B := insert i B) (notMem_empty i) τ true k j).symm
    have hrm :=
      (skTwoPt_update_not_mem g h (B := insert i B) (notMem_empty i) τ false k j).symm
    let p := (1 + skMag g h ∅ B τ i) / 2; let q := (1 - skMag g h ∅ B τ i) / 2
    let dp := skTwoPt g h {i} B τp k j - skTwoPt g h ∅ (insert i B) τp k j
    let dm := skTwoPt g h {i} B τm k j - skTwoPt g h ∅ (insert i B) τm k j
    let dk := skDelta i (fun τ' ↦ skMag g h {i} B τ' k) τ
    let dj := skDelta i (fun τ' ↦ skMag g h {i} B τ' j) τ
    have hmi := abs_le.mp (abs_skMag_le_one g h ∅ B τ i)
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hpq : p + q = 1 := by dsimp [p, q]; ring
    have hrem : p * skTwoPt g h ∅ (insert i B) τp k j +
        q * skTwoPt g h ∅ (insert i B) τm k j = skTwoPt g h ∅ (insert i B) τ k j := by
      rw [← hrp, ← hrm]; linear_combination skTwoPt g h ∅ (insert i B) τ k j * hpq
    have hvar : (1 - skMag g h ∅ B τ i ^ 2) ^ 2 ≤ 1 := by
      have hm2 : skMag g h ∅ B τ i ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (skMag g h ∅ B τ i)]
    have hdiff : skTwoPt g h ∅ B τ k j - skTwoPt g h ∅ (insert i B) τ k j =
        (p * dp + q * dm) + (1 - skMag g h ∅ B τ i ^ 2) * dk * dj := by
      dsimp [g, p, q, dp, dm, dk, dj, τp, τm] at hrem ⊢; rw [hcond, ← hrem]; ring
    have hconv := conv_sq_le_sum_sq (a := dp) (b := dm) hp0 hq0 hpq
    have hcross := prod_var_sq_le (dk := dk) (dj := dj) hvar
    have hsq2 : ((p * dp + q * dm) + (1 - skMag g h ∅ B τ i ^ 2) * dk * dj) ^ 2 ≤
        2 * (p * dp + q * dm) ^ 2 + 2 * ((1 - skMag g h ∅ B τ i ^ 2) * dk * dj) ^ 2 := by
      nlinarith [sq_nonneg ((p * dp + q * dm) - (1 - skMag g h ∅ B τ i ^ 2) * dk * dj)]
    change (skTwoPt g h ∅ B τ k j - skTwoPt g h ∅ (insert i B) τ k j) ^ 2 ≤
      2 * dp ^ 2 + 2 * dm ^ 2 + dk ^ 4 + dj ^ 4
    rw [hdiff]
    exact hsq2.trans (by linarith [hconv, hcross])
  have himono := integral_mono (h_int ∅ B τ) hSum hpt
  rw [integral_add (((h_int {i} B τp).const_mul 2).fun_add ((h_int {i} B τm).const_mul 2)
      |>.fun_add (hdm_int k)) (hdm_int j),
    integral_add (((h_int {i} B τp).const_mul 2).fun_add ((h_int {i} B τm).const_mul 2))
      (hdm_int k),
    integral_add ((h_int {i} B τp).const_mul 2) ((h_int {i} B τm).const_mul 2),
    integral_const_mul, integral_const_mul] at himono
  have hb1p := h₁ N h hs B hik hij hkj hiB hkB hjB τp ⟨zero_le_one, le_rfl⟩
  have hb1m := h₁ N h hs B hik hij hkj hiB hkB hjB τm ⟨zero_le_one, le_rfl⟩
  simp_rw [skRowScaledMatrix_one] at hb1p hb1m
  have hb2k := h₂ N h hs ∅ B (i := i) (j := k) hik (notMem_empty i) hiB τ
  have hb2j := h₂ N h hs ∅ B (i := i) (j := j) hij (notMem_empty i) hiB τ
  simp only [insert_empty_eq] at hb2k hb2j
  exact himono.trans ((add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb1p
    zero_le_two) (mul_le_mul_of_nonneg_left hb1m zero_le_two)) hb2k) hb2j).trans_eq (by ring))

private lemma magTwoPt_sub_removed_sq_bound {mi mk ep em dk dj dkj : ℝ}
    (hmi : -1 ≤ mi ∧ mi ≤ 1) (hmk : -1 ≤ mk ∧ mk ≤ 1) (hdk : -1 ≤ dk ∧ dk ≤ 1) :
    (((1 + mi) / 2 * ep + (1 - mi) / 2 * em) - (1 - mi ^ 2) * dk * dkj +
      mk * ((1 - mi ^ 2) * dk * dj)) ^ 2 ≤
      3 * ep ^ 2 + 3 * em ^ 2 + 3 * dk ^ 4 + 3 * dj ^ 4 + 12 * dkj ^ 2 := by
  let p := (1 + mi) / 2; let q := (1 - mi) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have h1 := conv_sq_le_sum_sq (a := ep) (b := em) hp0 hq0 hpq
  have hvar : (1 - mi ^ 2) ^ 2 ≤ 1 := by
    have hm2 : mi ^ 2 ≤ 1 := by nlinarith [hmi.1, hmi.2]
    nlinarith [sq_nonneg mi]
  have h2 : (-(1 - mi ^ 2) * dk * dkj) ^ 2 ≤ 4 * dkj ^ 2 := by
    have hdk1 : dk ^ 2 ≤ 1 := by nlinarith [hdk.1, hdk.2]
    have hvar_neg : (-(1 - mi ^ 2)) ^ 2 ≤ 1 := by rw [neg_sq]; exact hvar
    rw [show (-(1 - mi ^ 2) * dk * dkj) ^ 2 = ((-(1 - mi ^ 2)) * dk * dkj) ^ 2 by ring]
    exact abs_sq_mul_le_four hvar_neg hdk1
  have h3 : (mk * ((1 - mi ^ 2) * dk * dj)) ^ 2 ≤ (dk ^ 4 + dj ^ 4) / 2 := by
    have hmk1 : mk ^ 2 ≤ 1 := by nlinarith [hmk.1, hmk.2]
    have hvar' : (mk * (1 - mi ^ 2)) ^ 2 ≤ 1 := by
      rw [mul_pow]; nlinarith [sq_nonneg mk, sq_nonneg (1 - mi ^ 2)]
    rw [show mk * ((1 - mi ^ 2) * dk * dj) = (mk * (1 - mi ^ 2)) * dk * dj by ring]
    exact prod_var_sq_le hvar'
  have htri (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have ht := htri (p * ep + q * em) (-(1 - mi ^ 2) * dk * dkj) (mk * ((1 - mi ^ 2) * dk * dj))
  rw [show (p * ep + q * em) + (-(1 - mi ^ 2) * dk * dkj) + (mk * ((1 - mi ^ 2) * dk * dj)) =
    ((1 + mi) / 2 * ep + (1 - mi) / 2 * em) - (1 - mi ^ 2) * dk * dkj +
      mk * ((1 - mi ^ 2) * dk * dj) by dsimp [p, q]; ring] at ht
  linarith [ht, h1, h2, h3, show 0 ≤ dk ^ 4 by positivity, show 0 ≤ dj ^ 4 by positivity]

/-- Pointwise unconditioned mixed-moment cavity removal $L^2$ bound (`eq:app2` building block):
for $0 \le t < \log 2$ and $i \notin B$ distinct from $k, j$ ($k \ne j$, $k, j \notin B$),
$\mathbb{E}\bigl[(m_k^{(B)} m_{kj}^{(B)} - m_k^{(B \cup \{i\})} m_{kj}^{(B \cup \{i\})})^2\bigr]
\le C / N^{1 + \varepsilon/2}$. -/
theorem skMag_mul_skTwoPt_sub_removed_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) →
        ∀ (B : Finset (Fin N)) {i k j : Fin N},
          i ≠ k → i ≠ j → k ≠ j → i ∉ B → k ∉ B → j ∉ B → ∀ (τ : Fin N → Bool),
            ∫ w, (skMag (skScaledMatrix s w) h ∅ B τ k *
                skTwoPt (skScaledMatrix s w) h ∅ B τ k j -
              skMag (skScaledMatrix s w) h ∅ (insert i B) τ k *
                skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τ k j) ^ 2
              ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨ε₁, hε₁, hbd₁⟩ := skMag_mul_skTwoPt_cond_sub_removed_sq_integral_rowScale_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd₂⟩ := skDelta_skMag_pow_four_integral_rpow_le ht0 ht1
  obtain ⟨ε₃, hε₃, hbd₃⟩ := exists_eps_forall_skDelta_skTwoPt_sq_integral_le ht0 ht1
  refine ⟨min (min ε₁ ε₂) ε₃, lt_min (lt_min hε₁ hε₂) hε₃, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hbd₁ ε ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨C₂, hC₂, h₂⟩ := hbd₂ ε ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨C₃, hC₃, h₃⟩ := hbd₃ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  refine ⟨6 * C₁ + 6 * C₂ + 12 * C₃, by positivity,
    fun N h s hs B i k j hik hij hkj hiB hkB hjB τ ↦ ?_⟩
  let τp := Function.update τ i true; let τm := Function.update τ i false
  have h_int (A₁ B₁ : Finset (Fin N)) (τ₁ : Fin N → Bool) :
      Integrable (fun w ↦ (skMag (skScaledMatrix s w) h A₁ B₁ τ₁ k *
          skTwoPt (skScaledMatrix s w) h A₁ B₁ τ₁ k j -
        skMag (skScaledMatrix s w) h ∅ (insert i B) τ₁ k *
          skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τ₁ k j) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_skMag h A₁ B₁ τ₁ k).mul
        (polyDerivBounded_skTwoPt h A₁ B₁ τ₁ k j)).sub
        ((polyDerivBounded_skMag h ∅ (insert i B) τ₁ k).mul
          (polyDerivBounded_skTwoPt h ∅ (insert i B) τ₁ k j)) |>.sq)
  have hdm_int (a : Fin N) := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skMag h {i} B τ' a) τ).pow 4)
  have hdt_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_skDelta i (fun τ' ↦ polyDerivBounded_skTwoPt h {i} B τ' k j) τ).sq)
  have hSum := (((((h_int {i} B τp).const_mul 3).fun_add ((h_int {i} B τm).const_mul 3)).fun_add
    ((hdm_int k).const_mul 3)).fun_add ((hdm_int j).const_mul 3)).fun_add (hdt_int.const_mul 12)
  have hpt (w : SKBond N → ℝ) :
      (skMag (skScaledMatrix s w) h ∅ B τ k * skTwoPt (skScaledMatrix s w) h ∅ B τ k j -
        skMag (skScaledMatrix s w) h ∅ (insert i B) τ k *
          skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τ k j) ^ 2 ≤
        3 * (skMag (skScaledMatrix s w) h {i} B τp k * skTwoPt (skScaledMatrix s w) h {i} B τp k j -
          skMag (skScaledMatrix s w) h ∅ (insert i B) τp k *
            skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τp k j) ^ 2 +
        3 * (skMag (skScaledMatrix s w) h {i} B τm k * skTwoPt (skScaledMatrix s w) h {i} B τm k j -
          skMag (skScaledMatrix s w) h ∅ (insert i B) τm k *
            skTwoPt (skScaledMatrix s w) h ∅ (insert i B) τm k j) ^ 2 +
        3 * (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h {i} B τ' k) τ) ^ 4 +
        3 * (skDelta i (fun τ' ↦ skMag (skScaledMatrix s w) h {i} B τ' j) τ) ^ 4 +
        12 * (skDelta i (fun τ' ↦ skTwoPt (skScaledMatrix s w) h {i} B τ' k j) τ) ^ 2 := by
    let g := skScaledMatrix s w
    have hcond_m := skExpect_eq_cond_avg (skScaledMatrix_symm s w) h
      (notMem_empty i) hiB τ (fun σ ↦ isingSpin (σ k))
    simp only [← skMag_def, insert_empty_eq] at hcond_m
    have hcond_t := skTwoPt_eq_cond_add (skScaledMatrix_symm s w) h (notMem_empty i) hiB τ k j
    simp only [insert_empty_eq] at hcond_t
    have hrmp := (skMag_update_not_mem g h (B := insert i B) (notMem_empty i) τ true k).symm
    have hrmm := (skMag_update_not_mem g h (B := insert i B) (notMem_empty i) τ false k).symm
    have hrtp := (skTwoPt_update_not_mem g h (B := insert i B) (notMem_empty i) τ true k j).symm
    have hrtm := (skTwoPt_update_not_mem g h (B := insert i B) (notMem_empty i) τ false k j).symm
    let p := (1 + skMag g h ∅ B τ i) / 2; let q := (1 - skMag g h ∅ B τ i) / 2
    let mp := skMag g h {i} B τp k; let mm := skMag g h {i} B τm k
    let tp := skTwoPt g h {i} B τp k j; let tm := skTwoPt g h {i} B τm k j
    let ep := mp * tp - skMag g h ∅ (insert i B) τp k * skTwoPt g h ∅ (insert i B) τp k j
    let em := mm * tm - skMag g h ∅ (insert i B) τm k * skTwoPt g h ∅ (insert i B) τm k j
    let dk := skDelta i (fun τ' ↦ skMag g h {i} B τ' k) τ
    let dj := skDelta i (fun τ' ↦ skMag g h {i} B τ' j) τ
    let dkj := skDelta i (fun τ' ↦ skTwoPt g h {i} B τ' k j) τ
    have hpq : p + q = 1 := by dsimp [p, q]; ring
    have hrem : p * (skMag g h ∅ (insert i B) τp k * skTwoPt g h ∅ (insert i B) τp k j) +
        q * (skMag g h ∅ (insert i B) τm k * skTwoPt g h ∅ (insert i B) τm k j) =
        skMag g h ∅ (insert i B) τ k * skTwoPt g h ∅ (insert i B) τ k j := by
      rw [← hrmp, ← hrmm, ← hrtp, ← hrtm]
      linear_combination (skMag g h ∅ (insert i B) τ k * skTwoPt g h ∅ (insert i B) τ k j) * hpq
    have hcross_id : (p * mp + q * mm) * (p * tp + q * tm) - (p * (mp * tp) + q * (mm * tm)) =
        -(1 - skMag g h ∅ B τ i ^ 2) * dk * dkj := by
      have hdk_eq : mp - mm = 2 * dk := by dsimp [dk, mp, mm, skDelta_def, τp, τm]; ring
      have hdkj_eq : tp - tm = 2 * dkj := by dsimp [dkj, tp, tm, skDelta_def, τp, τm]; ring
      have hpq_mul : p * q = (1 - skMag g h ∅ B τ i ^ 2) / 4 := by dsimp [p, q]; ring
      calc (p * mp + q * mm) * (p * tp + q * tm) - (p * (mp * tp) + q * (mm * tm))
          = p * (p - 1) * mp * tp + q * (q - 1) * mm * tm + p * q * (mp * tm + mm * tp) := by
              ring
        _ = p * (-q) * mp * tp + q * (-p) * mm * tm + p * q * (mp * tm + mm * tp) := by
              rw [show p - 1 = -q by linarith, show q - 1 = -p by linarith]
        _ = -p * q * (mp - mm) * (tp - tm) := by ring
        _ = -(1 - skMag g h ∅ B τ i ^ 2) * dk * dkj := by
              rw [show -p * q = -(p * q) by ring, hpq_mul, hdk_eq, hdkj_eq]; ring
    have hdiff : skMag g h ∅ B τ k * skTwoPt g h ∅ B τ k j -
        skMag g h ∅ (insert i B) τ k * skTwoPt g h ∅ (insert i B) τ k j =
        (p * ep + q * em) - (1 - skMag g h ∅ B τ i ^ 2) * dk * dkj +
          skMag g h ∅ B τ k * ((1 - skMag g h ∅ B τ i ^ 2) * dk * dj) := by
      dsimp [g, p, q, ep, em, mp, mm, tp, tm, dk, dj, dkj, τp, τm] at hrem hcross_id ⊢
      rw [hcond_m, hcond_t, ← hrem]; linear_combination hcross_id
    change (skMag g h ∅ B τ k * skTwoPt g h ∅ B τ k j -
        skMag g h ∅ (insert i B) τ k * skTwoPt g h ∅ (insert i B) τ k j) ^ 2 ≤
      3 * ep ^ 2 + 3 * em ^ 2 + 3 * dk ^ 4 + 3 * dj ^ 4 + 12 * dkj ^ 2
    rw [hdiff]
    exact magTwoPt_sub_removed_sq_bound (abs_le.mp (abs_skMag_le_one g h ∅ B τ i))
      (abs_le.mp (abs_skMag_le_one g h ∅ B τ k))
      (abs_le.mp (abs_skDelta_le i τ (F := fun τ' ↦ skMag g h {i} B τ' k)
        (abs_skMag_le_one g h {i} B τp k) (abs_skMag_le_one g h {i} B τm k)))
  have himono := integral_mono (h_int ∅ B τ) hSum hpt
  rw [integral_add (((((h_int {i} B τp).const_mul 3).fun_add ((h_int {i} B τm).const_mul 3)).fun_add
      ((hdm_int k).const_mul 3)).fun_add ((hdm_int j).const_mul 3)) (hdt_int.const_mul 12),
    integral_add ((((h_int {i} B τp).const_mul 3).fun_add ((h_int {i} B τm).const_mul 3)).fun_add
      ((hdm_int k).const_mul 3)) ((hdm_int j).const_mul 3),
    integral_add (((h_int {i} B τp).const_mul 3).fun_add ((h_int {i} B τm).const_mul 3))
      ((hdm_int k).const_mul 3),
    integral_add ((h_int {i} B τp).const_mul 3) ((h_int {i} B τm).const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at himono
  have hb1p := h₁ N h hs B hik hij hkj hiB hkB hjB τp ⟨zero_le_one, le_rfl⟩
  have hb1m := h₁ N h hs B hik hij hkj hiB hkB hjB τm ⟨zero_le_one, le_rfl⟩
  simp_rw [skRowScaledMatrix_one] at hb1p hb1m
  have hb2k := h₂ N h hs ∅ B (i := i) (j := k) hik (notMem_empty i) hiB τ
  have hb2j := h₂ N h hs ∅ B (i := i) (j := j) hij (notMem_empty i) hiB τ
  have hb3 := h₃ N h hs ∅ B (i := i) (j := k) (k := j) hik hij hkj (notMem_empty i) hiB τ
  simp only [insert_empty_eq] at hb2k hb2j hb3
  exact himono.trans ((add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hb1p (by norm_num))
    (mul_le_mul_of_nonneg_left hb1m (by norm_num)))
    (mul_le_mul_of_nonneg_left hb2k (by norm_num)))
    (mul_le_mul_of_nonneg_left hb2j (by norm_num)))
    (mul_le_mul_of_nonneg_left hb3 (by norm_num))).trans_eq (by ring))

end UnconditionedCavityRemoval

end Papers.arxiv_2102_10178
