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

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2102_10178.CavityBounds
import Papers.arxiv_2102_10178.CavityRemovalTwoPt
import Papers.arxiv_2102_10178.ConditionalIdentities
import Papers.arxiv_2102_10178.CorrelationDecayThreePt
import Papers.arxiv_2102_10178.CorrelationDecayTwoPt
import Papers.arxiv_2102_10178.Derivatives
import Papers.arxiv_2102_10178.HierarchicalTwoPtTAP
import Papers.arxiv_2102_10178.PermutationSymmetry
import Papers.arxiv_2102_10178.PolyBounds
import Papers.arxiv_2102_10178.TwoPtContractionDeriv

/-!
# High-Temperature Mixed-Moment Contraction for SK Two-Point Correlations

High-temperature ($0 \le t < \log 2$) contraction bounds for the averaged mixed moment
$\mathbb{E}[(N^{-1}\sum_{l\neq i,j} m_l m_{lj})^2]$ and its single-site cavity counterpart
$\mathbb{E}[(N^{-1}\sum_{l\neq i} m_l^{(i)} m_{lj}^{(i)})^2]$ in the Sherrington–Kirkpatrick (SK)
spin-glass model, proved under standard Lean axioms via double Gaussian integration by parts and
the hierarchical two-point TAP equation.

## Main declarations

- **Unconditioned mixed-moment contraction**:
  `Papers.arxiv_2102_10178.skMag_mul_skTwoPt_avg_sq_integral_le`.
- **Single-site cavity mixed-moment contraction**:
  `Papers.arxiv_2102_10178.skMag_mul_skTwoPt_cavity_avg_sq_integral_le`.

## Source correspondence

In `main.tex`:
- Section 6 (mixed-moment contraction via `lm:hTAP2` and double Gaussian integration by parts,
  lines 849–872): `skMag_mul_skTwoPt_avg_sq_integral_le`,
  `skMag_mul_skTwoPt_cavity_avg_sq_integral_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section BasicHelpers

private noncomputable abbrev skUnif {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) : Fin N → Fin N → ℝ :=
  skScaledMatrix (fun _ ↦ t) w

private lemma two_le_of_ne_tc {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)

private lemma log_two_lt_one_tc : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])

private lemma young_sq_add_le {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 := by
  have h0 : 0 ≤ (η * a - b) ^ 2 := sq_nonneg _
  have hmul : η * ((1 + η) * a ^ 2 + (1 + η⁻¹) * b ^ 2 - (a + b) ^ 2) = (η * a - b) ^ 2 := by
    field_simp [hη.ne']; ring
  nlinarith

private lemma integral_mul_le_sqrt_of_sq_le_tc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIf : ∫ x, f x ^ 2 ∂μ ≤ A) (hIg : ∫ x, g x ^ 2 ∂μ ≤ B) :
    ∫ x, f x * g x ∂μ ≤ √(A * B) := by
  let sA := √A; let sB := √B
  have hsA : 0 < sA := Real.sqrt_pos.mpr hA
  have hsB : 0 < sB := Real.sqrt_pos.mpr hB
  let c := sB / sA
  have hpt (x : α) : f x * g x ≤ (1 / 2 : ℝ) * (c * f x ^ 2 + c⁻¹ * g x ^ 2) := by
    have hnn : 0 ≤ (sB * f x - sA * g x) ^ 2 / (sA * sB) :=
      div_nonneg (sq_nonneg _) (mul_pos hsA hsB).le
    have hid : c * f x ^ 2 + c⁻¹ * g x ^ 2 - 2 * (f x * g x) =
        (sB * f x - sA * g x) ^ 2 / (sA * sB) := by dsimp [c]; field_simp [hsA.ne', hsB.ne']; ring
    linarith
  have him := integral_mono hfg
    (((hf2.const_mul c).fun_add (hg2.const_mul c⁻¹)).const_mul (1 / 2)) hpt
  rw [integral_const_mul, integral_add (hf2.const_mul c) (hg2.const_mul c⁻¹),
    integral_const_mul, integral_const_mul] at him
  have hcA : c * A = √(A * B) := by
    rw [Real.sqrt_mul hA.le]; dsimp [c, sA, sB]
    calc (√B / √A) * A = (√B / √A) * (√A * √A) := by rw [Real.mul_self_sqrt hA.le]
      _ = √A * √B := by field_simp [hsA.ne']
  have hciB : c⁻¹ * B = √(A * B) := by
    rw [Real.sqrt_mul hA.le]; dsimp [c, sA, sB]; rw [inv_div]
    calc (√A / √B) * B = (√A / √B) * (√B * √B) := by rw [Real.mul_self_sqrt hB.le]
      _ = √A * √B := by field_simp [hsB.ne']
  have hc0 : 0 ≤ c := div_nonneg hsB.le hsA.le
  nlinarith [him, inv_nonneg.mpr hc0]

private lemma div_pow_two_le_div_rpow_tc {N : ℕ} {i j : Fin N} (hij : i ≠ j) {ε C : ℝ}
    (hε : ε ≤ 1) (hC : 0 ≤ C) : C / (N : ℝ) ^ 2 ≤ C / (N : ℝ) ^ (1 + ε) := by
  have hN2 := two_le_of_ne_tc hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  have hp : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
  exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hNpos _) hp

private lemma div_mul_sqrt_le_div_rpow_tc {N : ℕ} {i j : Fin N} (hij : i ≠ j) {ε C : ℝ}
    (hε : ε ≤ 1 / 2) (hC : 0 ≤ C) : C / ((N : ℝ) * √(N : ℝ)) ≤ C / (N : ℝ) ^ (1 + ε) := by
  have hN2 := two_le_of_ne_tc hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  have hprod : (N : ℝ) * √(N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hNpos]; norm_num
  rw [hprod]
  exact div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos hNpos _)
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))

private lemma skTwoPt_zero_of_ne {N : ℕ} (h : ℝ) (τ : Fin N → Bool) {l j : Fin N}
    (hlj : l ≠ j) : skTwoPt (0 : Fin N → Fin N → ℝ) h ∅ ∅ τ l j = 0 := by
  have hid := skTwoPt_eq_var_mul_delta (g := (0 : Fin N → Fin N → ℝ)) (fun _ _ ↦ rfl) h
    (Finset.notMem_empty l) (Finset.notMem_empty l) τ j
  have h0 : (0 : Fin N → Fin N → ℝ) = skZeroRow 0 l := by ext a b; simp [skZeroRow_def]
  have hbr (b : Bool) : skMag (0 : Fin N → Fin N → ℝ) h {l} ∅ (Function.update τ l b) j =
      skMag (0 : Fin N → Fin N → ℝ) h ∅ {l} τ j := by
    conv_lhs => rw [h0, ← Finset.insert_empty (a := l)]
    rw [skMag_zeroRow_insert_left 0 h (Finset.notMem_empty l) (Finset.notMem_empty l) hlj.symm,
      Finset.insert_empty, skMag_update_not_mem 0 h (Finset.notMem_empty l)]
  rw [hid, skDelta_def, Finset.insert_empty, hbr true, hbr false, sub_self, mul_zero, mul_zero]

end BasicHelpers

section ContractionMainBounds

private lemma skTwoPt_cavity_bondUpdate_const {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {j k : Fin N} (hjk : j ≠ k) (τ : Fin N → Bool) (a b : Fin N) (y : ℝ) :
    skTwoPt (skBondUpdate g j k y) h ∅ {j} τ a b = skTwoPt (skBondUpdate g j k 0) h ∅ {j} τ a b :=
  skTwoPt_bondUpdate_of_mem_right g h hjk
    (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_singleton_self j, Finset.notMem_empty j⟩)) τ a b y

private lemma skTwoPt_cavity_bondUpdate_eq_self {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {j k : Fin N} (hjk : j ≠ k)
    (τ : Fin N → Bool) (a b : Fin N) (y : ℝ) :
    skTwoPt (skBondUpdate g j k y) h ∅ {j} τ a b = skTwoPt g h ∅ {j} τ a b := by
  rw [skTwoPt_cavity_bondUpdate_const g h hjk τ a b y,
    ← skTwoPt_cavity_bondUpdate_const g h hjk τ a b (g j k), skBondUpdate_apply_self hsym j k]

private lemma skMag_mul_skTwoPt_cavity_ibp_eq {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : ℝ)
    (τ : Fin N → Bool) {i j : Fin N} (hij : i ≠ j) :
    let S : Finset (Fin N) := (Finset.univ.erase i).erase j
    let J : Finset (Fin N) := Finset.univ.erase j
    let D2 := fun (k₁ k₂ l₁ l₂ : Fin N) (w : SKBond N → ℝ) ↦
      deriv (fun y ↦ skDMag h τ j k₁ l₁ (skBondUpdate (skUnif t w) j k₂ y) *
        skMag (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ l₂) (skUnif t w j k₂)
    ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
        ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2 ∂skStdMeasure N =
      (t / (N : ℝ) ^ 3) * ∑ k ∈ J, ∫ w, (∑ l ∈ S,
          skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2 ∂skStdMeasure N +
        (t ^ 2 / (N : ℝ) ^ 4) * ∑ k₁ ∈ J, ∑ k₂ ∈ J, ∑ l₁ ∈ S, ∑ l₂ ∈ S,
          ∫ w, skTwoPt (skUnif t w) h ∅ {j} τ k₁ l₁ * skTwoPt (skUnif t w) h ∅ {j} τ k₂ l₂ *
            (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) ∂skStdMeasure N := by
  intro S J D2
  have hN2 := two_le_of_ne_tc hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let c (k l : Fin N) (g : Fin N → Fin N → ℝ) : ℝ := skTwoPt g h ∅ {j} τ k l
  let m (l : Fin N) (g : Fin N → Fin N → ℝ) : ℝ := skMag g h ∅ ∅ τ l
  have hc_pdb (k l : Fin N) : PolyDerivBounded (c k l) := polyDerivBounded_skTwoPt h ∅ {j} τ k l
  have hm_pdb (l : Fin N) : PolyDerivBounded (m l) := polyDerivBounded_skMag h ∅ ∅ τ l
  let F₁ (k₁ l₁ : Fin N) (g : Fin N → Fin N → ℝ) : ℝ :=
    c k₁ l₁ g * m l₁ g * ∑ k₂ ∈ J, g j k₂ * ∑ l₂ ∈ S, m l₂ g * c k₂ l₂ g
  have hF₁_pdb (k₁ l₁ : Fin N) : PolyDerivBounded (F₁ k₁ l₁) :=
    ((hc_pdb k₁ l₁).mul (hm_pdb l₁)).mul (polyDerivBounded_sum J fun k₂ _ ↦
      (polyDerivBounded_entry j k₂).mul (polyDerivBounded_sum S fun l₂ _ ↦
        (hm_pdb l₂).mul (hc_pdb k₂ l₂)))
  have hsq_pt (w : SKBond N → ℝ) :
      ((N : ℝ)⁻¹ * ∑ l ∈ S, m l (skUnif t w) * ∑ k ∈ J, skUnif t w j k * c k l (skUnif t w)) ^ 2 =
        (N : ℝ)⁻¹ ^ 2 * ∑ k₁ ∈ J, ∑ l₁ ∈ S,
          skUnif t w j k₁ * F₁ k₁ l₁ (skUnif t w) := by
    let g := skUnif t w
    let S₂ := ∑ k₂ ∈ J, g j k₂ * ∑ l₂ ∈ S, m l₂ g * c k₂ l₂ g
    have h1 : (∑ l ∈ S, m l g * ∑ k ∈ J, g j k * c k l g) = S₂ := by
      dsimp only [S₂]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring
    have h2 : S₂ = ∑ k₁ ∈ J, ∑ l₁ ∈ S, g j k₁ * (c k₁ l₁ g * m l₁ g) := by
      dsimp only [S₂]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l₁ _ ↦ by ring
    dsimp only [F₁, g]; change ((N : ℝ)⁻¹ * ∑ l ∈ S, m l g * ∑ k ∈ J, g j k * c k l g) ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ k₁ ∈ J, ∑ l₁ ∈ S, g j k₁ * (c k₁ l₁ g * m l₁ g * S₂)
    rw [mul_pow, h1]; congr 1; rw [sq]; nth_rw 1 [h2]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l₁ _ ↦ by ring
  have hint_prod (k₁ l₁ : Fin N) :
      Integrable (fun w ↦ skUnif t w j k₁ * F₁ k₁ l₁ (skUnif t w)) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
      ((polyDerivBounded_entry j k₁).mul (hF₁_pdb k₁ l₁))
  have hstep1 :
      ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S, m l (skUnif t w) *
        ∑ k ∈ J, skUnif t w j k * c k l (skUnif t w)) ^ 2 ∂skStdMeasure N =
      (N : ℝ)⁻¹ ^ 2 * ∑ k₁ ∈ J, ∑ l₁ ∈ S,
        ∫ w, skUnif t w j k₁ * F₁ k₁ l₁ (skUnif t w) ∂skStdMeasure N := by
    simp_rw [hsq_pt]; rw [integral_const_mul, integral_finsetSum J fun k₁ _ ↦
      integrable_finsetSum S fun l₁ _ ↦ hint_prod k₁ l₁]
    congr 1; exact Finset.sum_congr rfl fun k₁ _ ↦ integral_finsetSum S fun l₁ _ ↦ hint_prod k₁ l₁
  have hderiv1 (k₁ : Fin N) (hk₁ : k₁ ∈ J) (l₁ : Fin N) (w : SKBond N → ℝ) :
      deriv (fun y ↦ F₁ k₁ l₁ (skBondUpdate (skUnif t w) j k₁ y)) (skUnif t w j k₁) =
        c k₁ l₁ (skUnif t w) * m l₁ (skUnif t w) *
          ∑ l₂ ∈ S, m l₂ (skUnif t w) * c k₁ l₂ (skUnif t w) +
        ∑ k₂ ∈ J, ∑ l₂ ∈ S, skUnif t w j k₂ * (c k₁ l₁ (skUnif t w) * c k₂ l₂ (skUnif t w) *
          (skDMag h τ j k₁ l₁ (skUnif t w) * m l₂ (skUnif t w) +
            m l₁ (skUnif t w) * skDMag h τ j k₁ l₂ (skUnif t w))) := by
    let g := skUnif t w
    have hjk₁ : j ≠ k₁ := (Finset.ne_of_mem_erase hk₁).symm
    have hsym : ∀ a b, g b a = g a b := skScaledMatrix_symm (fun _ ↦ t) w
    have hd_m (l : Fin N) :
        HasDerivAt (fun y ↦ m l (skBondUpdate g j k₁ y)) (skDMag h τ j k₁ l g) (g j k₁) := by
      have hb := hasDerivAt_skMag_bondUpdate g h hjk₁
        (by simp : j ∉ (∅ : Finset (Fin N)) ∪ ∅) (by simp : k₁ ∉ (∅ : Finset (Fin N)) ∪ ∅)
        τ l (g j k₁)
      dsimp only [m]; rwa [skBondUpdate_apply_self hsym j k₁] at hb
    let Q (y : ℝ) : ℝ := ∑ l₂ ∈ S, m l₂ (skBondUpdate g j k₁ y) * c k₁ l₂ g
    have hd_Q : HasDerivAt Q (∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₁ l₂ g) (g j k₁) :=
      HasDerivAt.fun_sum fun l₂ _ ↦ (hd_m l₂).mul_const (c k₁ l₂ g)
    let R (y : ℝ) : ℝ :=
      ∑ k₂ ∈ J.erase k₁, g j k₂ * ∑ l₂ ∈ S, m l₂ (skBondUpdate g j k₁ y) * c k₂ l₂ g
    have hd_R : HasDerivAt R (∑ k₂ ∈ J.erase k₁, g j k₂ *
        ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₂ l₂ g) (g j k₁) :=
      HasDerivAt.fun_sum fun k₂ _ ↦
        (HasDerivAt.fun_sum fun l₂ _ ↦ (hd_m l₂).mul_const _).const_mul _
    have hsplit_J (y : ℝ) :
        (∑ k₂ ∈ J, skBondUpdate g j k₁ y j k₂ *
          ∑ l₂ ∈ S, m l₂ (skBondUpdate g j k₁ y) * c k₂ l₂ (skBondUpdate g j k₁ y)) =
        y * Q y + R y := by
      rw [← Finset.add_sum_erase J _ hk₁]; congr 1
      · have hself : skBondUpdate g j k₁ y j k₁ = y := by simp
        rw [hself]; congr 1; exact Finset.sum_congr rfl fun l₂ _ ↦ by
          dsimp only [c]; rw [skTwoPt_cavity_bondUpdate_eq_self hsym h hjk₁ τ k₁ l₂ y]
      · refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
        have hk₂_ne : k₂ ≠ k₁ := Finset.ne_of_mem_erase hk₂
        have hent : skBondUpdate g j k₁ y j k₂ = g j k₂ := by
          simp [skBondUpdate_def, hk₂_ne, hjk₁]
        rw [hent]; congr 1; exact Finset.sum_congr rfl fun l₂ _ ↦ by
          dsimp only [c]; rw [skTwoPt_cavity_bondUpdate_eq_self hsym h hjk₁ τ k₂ l₂ y]
    have hF₁_eq (y : ℝ) : F₁ k₁ l₁ (skBondUpdate g j k₁ y) =
        c k₁ l₁ g * (m l₁ (skBondUpdate g j k₁ y) * (y * Q y + R y)) := by
      dsimp only [F₁, c]
      rw [skTwoPt_cavity_bondUpdate_eq_self hsym h hjk₁ τ k₁ l₁ y, hsplit_J, mul_assoc]
    have hd_tot : HasDerivAt (fun y ↦ F₁ k₁ l₁ (skBondUpdate g j k₁ y))
        (c k₁ l₁ g * (skDMag h τ j k₁ l₁ g * (g j k₁ * Q (g j k₁) + R (g j k₁)) +
          m l₁ g * ((1 * Q (g j k₁) + g j k₁ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₁ l₂ g) +
            ∑ k₂ ∈ J.erase k₁, g j k₂ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₂ l₂ g)))
        (g j k₁) := by
      simp_rw [hF₁_eq]
      have h0 := ((hd_m l₁).fun_mul
        (((hasDerivAt_id (g j k₁)).fun_mul hd_Q).fun_add hd_R)).const_mul (c k₁ l₁ g)
      simpa only [id_eq, skBondUpdate_apply_self hsym j k₁] using h0
    change deriv (fun y ↦ F₁ k₁ l₁ (skBondUpdate g j k₁ y)) (g j k₁) = _
    rw [hd_tot.deriv]
    have hQR_eq : g j k₁ * Q (g j k₁) + R (g j k₁) =
        ∑ k₂ ∈ J, g j k₂ * ∑ l₂ ∈ S, m l₂ g * c k₂ l₂ g := by
      rw [← Finset.add_sum_erase J _ hk₁]; congr 1
      · dsimp [Q]; congr 1; exact Finset.sum_congr rfl fun l₂ _ ↦ by
          rw [skBondUpdate_apply_self hsym j k₁]
      · dsimp [R]; exact Finset.sum_congr rfl fun k₂ _ ↦ by
          congr 1; exact Finset.sum_congr rfl fun l₂ _ ↦ by rw [skBondUpdate_apply_self hsym j k₁]
    have hdQR_eq : (g j k₁ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₁ l₂ g) +
        ∑ k₂ ∈ J.erase k₁, g j k₂ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₂ l₂ g =
        ∑ k₂ ∈ J, g j k₂ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₂ l₂ g :=
      Finset.add_sum_erase J (fun k₂ ↦ g j k₂ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₂ l₂ g) hk₁
    have hQ0 : Q (g j k₁) = ∑ l₂ ∈ S, m l₂ g * c k₁ l₂ g := by
      dsimp [Q]; exact Finset.sum_congr rfl fun l₂ _ ↦ by rw [skBondUpdate_apply_self hsym j k₁]
    rw [one_mul, add_assoc (Q (g j k₁)), hQR_eq, hdQR_eq, hQ0]
    have hs1 : c k₁ l₁ g * (skDMag h τ j k₁ l₁ g *
        ∑ k₂ ∈ J, g j k₂ * ∑ l₂ ∈ S, m l₂ g * c k₂ l₂ g) =
        ∑ k₂ ∈ J, ∑ l₂ ∈ S, g j k₂ * (c k₁ l₁ g * c k₂ l₂ g *
          (skDMag h τ j k₁ l₁ g * m l₂ g)) := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun l₂ _ ↦ by ring
    have hs2 : c k₁ l₁ g * (m l₁ g *
        ∑ k₂ ∈ J, g j k₂ * ∑ l₂ ∈ S, skDMag h τ j k₁ l₂ g * c k₂ l₂ g) =
        ∑ k₂ ∈ J, ∑ l₂ ∈ S, g j k₂ * (c k₁ l₁ g * c k₂ l₂ g *
          (m l₁ g * skDMag h τ j k₁ l₂ g)) := by
      rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun l₂ _ ↦ by ring
    rw [mul_add, mul_add, mul_add (c k₁ l₁ g), hs1, hs2]
    have hs3 : (∑ k₂ ∈ J, ∑ l₂ ∈ S, g j k₂ * (c k₁ l₁ g * c k₂ l₂ g *
          (skDMag h τ j k₁ l₁ g * m l₂ g))) +
        (∑ k₂ ∈ J, ∑ l₂ ∈ S, g j k₂ * (c k₁ l₁ g * c k₂ l₂ g *
          (m l₁ g * skDMag h τ j k₁ l₂ g))) =
        ∑ k₂ ∈ J, ∑ l₂ ∈ S, g j k₂ * (c k₁ l₁ g * c k₂ l₂ g *
          (skDMag h τ j k₁ l₁ g * m l₂ g + m l₁ g * skDMag h τ j k₁ l₂ g)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l₂ _ ↦ by ring
    dsimp only [g] at hs3 ⊢
    linear_combination hs3
  let G₂ (k₁ k₂ l₁ l₂ : Fin N) (g : Fin N → Fin N → ℝ) : ℝ :=
    c k₁ l₁ g * c k₂ l₂ g * (skDMag h τ j k₁ l₁ g * m l₂ g + m l₁ g * skDMag h τ j k₁ l₂ g)
  have hG₂_pdb (k₁ k₂ l₁ l₂ : Fin N) : PolyDerivBounded (G₂ k₁ k₂ l₁ l₂) :=
    ((hc_pdb k₁ l₁).mul (hc_pdb k₂ l₂)).mul
      (((polyDerivBounded_skDMag h τ j k₁ l₁).mul (hm_pdb l₂)).add
        ((hm_pdb l₁).mul (polyDerivBounded_skDMag h τ j k₁ l₂)))
  have hderiv2 (k₁ k₂ : Fin N) (hk₂ : k₂ ∈ J) (l₁ l₂ : Fin N) (w : SKBond N → ℝ) :
      deriv (fun y ↦ G₂ k₁ k₂ l₁ l₂ (skBondUpdate (skUnif t w) j k₂ y)) (skUnif t w j k₂) =
        c k₁ l₁ (skUnif t w) * c k₂ l₂ (skUnif t w) * (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) := by
    let g := skUnif t w
    have hjk₂ : j ≠ k₂ := (Finset.ne_of_mem_erase hk₂).symm
    have hsym : ∀ a b, g b a = g a b := skScaledMatrix_symm (fun _ ↦ t) w
    let P₁ := fun y ↦ skDMag h τ j k₁ l₁ (skBondUpdate g j k₂ y) * m l₂ (skBondUpdate g j k₂ y)
    let P₂ := fun y ↦ skDMag h τ j k₁ l₂ (skBondUpdate g j k₂ y) * m l₁ (skBondUpdate g j k₂ y)
    have hcP₁ : ContDiff ℝ 2 P₁ :=
      ((polyDerivBounded_skDMag h τ j k₁ l₁).1.comp (contDiff_skBondUpdate g j k₂)).mul
        ((hm_pdb l₂).1.comp (contDiff_skBondUpdate g j k₂))
    have hcP₂ : ContDiff ℝ 2 P₂ :=
      ((polyDerivBounded_skDMag h τ j k₁ l₂).1.comp (contDiff_skBondUpdate g j k₂)).mul
        ((hm_pdb l₁).1.comp (contDiff_skBondUpdate g j k₂))
    have hG₂_eq : (fun y ↦ G₂ k₁ k₂ l₁ l₂ (skBondUpdate g j k₂ y)) =
        fun y ↦ (c k₁ l₁ g * c k₂ l₂ g) * (P₁ y + P₂ y) := funext fun y ↦ by
      dsimp only [G₂, P₁, P₂, c]
      rw [skTwoPt_cavity_bondUpdate_eq_self hsym h hjk₂ τ k₁ l₁ y,
        skTwoPt_cavity_bondUpdate_eq_self hsym h hjk₂ τ k₂ l₂ y]; ring
    change deriv (fun y ↦ G₂ k₁ k₂ l₁ l₂ (skBondUpdate g j k₂ y)) (g j k₂) = _
    rw [hG₂_eq]
    have hd := (((hcP₁.differentiable two_ne_zero (g j k₂)).hasDerivAt.fun_add
      (hcP₂.differentiable two_ne_zero (g j k₂)).hasDerivAt).const_mul
      (c k₁ l₁ g * c k₂ l₂ g)).deriv
    exact hd
  have hibp_k₁l₁ (k₁ : Fin N) (hk₁ : k₁ ∈ J) (l₁ : Fin N) :
      ∫ w, skUnif t w j k₁ * F₁ k₁ l₁ (skUnif t w) ∂skStdMeasure N =
        (t / (N : ℝ)) * ∫ w, c k₁ l₁ (skUnif t w) * m l₁ (skUnif t w) *
            ∑ l₂ ∈ S, m l₂ (skUnif t w) * c k₁ l₂ (skUnif t w) ∂skStdMeasure N +
          (t / (N : ℝ)) ^ 2 * ∑ k₂ ∈ J, ∑ l₂ ∈ S,
            ∫ w, c k₁ l₁ (skUnif t w) * c k₂ l₂ (skUnif t w) *
              (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) ∂skStdMeasure N := by
    have hk₁_ne : k₁ ≠ j := Finset.ne_of_mem_erase hk₁
    rw [integral_skScaledMatrix_entry_mul_of_polyDerivBounded (fun _ ↦ ht) hk₁_ne (hF₁_pdb k₁ l₁),
      skSymMatrix_skBondOfNe (fun _ ↦ t) hk₁_ne]
    simp_rw [hderiv1 k₁ hk₁ l₁]
    have hiA : Integrable (fun w ↦ c k₁ l₁ (skUnif t w) * m l₁ (skUnif t w) *
        ∑ l₂ ∈ S, m l₂ (skUnif t w) * c k₁ l₂ (skUnif t w)) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        (((hc_pdb k₁ l₁).mul (hm_pdb l₁)).mul (polyDerivBounded_sum S fun l₂ _ ↦
          (hm_pdb l₂).mul (hc_pdb k₁ l₂)))
    have hiB (k₂ : Fin N) (l₂ : Fin N) :
        Integrable (fun w ↦ skUnif t w j k₂ * G₂ k₁ k₂ l₁ l₂ (skUnif t w)) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_entry j k₂).mul (hG₂_pdb k₁ k₂ l₁ l₂))
    rw [integral_add hiA (integrable_finsetSum J fun k₂ _ ↦
      integrable_finsetSum S fun l₂ _ ↦ hiB k₂ l₂), mul_add]
    congr 1; rw [sq, mul_assoc]; congr 1
    rw [integral_finsetSum J fun k₂ _ ↦ integrable_finsetSum S fun l₂ _ ↦ hiB k₂ l₂,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    rw [integral_finsetSum S fun l₂ _ ↦ hiB k₂ l₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    have hk₂_ne : k₂ ≠ j := Finset.ne_of_mem_erase hk₂
    rw [integral_skScaledMatrix_entry_mul_of_polyDerivBounded (fun _ ↦ ht) hk₂_ne
      (hG₂_pdb k₁ k₂ l₁ l₂), skSymMatrix_skBondOfNe (fun _ ↦ t) hk₂_ne]
    simp_rw [hderiv2 k₁ k₂ hk₂ l₁ l₂]
  rw [hstep1]
  have hsum_split :
      (∑ k₁ ∈ J, ∑ l₁ ∈ S, ∫ w, skUnif t w j k₁ * F₁ k₁ l₁ (skUnif t w) ∂skStdMeasure N) =
      (t / (N : ℝ)) * ∑ k₁ ∈ J, ∫ w, (∑ l ∈ S, m l (skUnif t w) * c k₁ l (skUnif t w)) ^ 2
        ∂skStdMeasure N +
      (t / (N : ℝ)) ^ 2 * ∑ k₁ ∈ J, ∑ k₂ ∈ J, ∑ l₁ ∈ S, ∑ l₂ ∈ S,
        ∫ w, c k₁ l₁ (skUnif t w) * c k₂ l₂ (skUnif t w) *
          (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) ∂skStdMeasure N := by
    have h1 : (∑ k₁ ∈ J, ∑ l₁ ∈ S, ∫ w, skUnif t w j k₁ * F₁ k₁ l₁ (skUnif t w) ∂skStdMeasure N) =
        (∑ k₁ ∈ J, (t / (N : ℝ)) * ∑ l₁ ∈ S, ∫ w, c k₁ l₁ (skUnif t w) * m l₁ (skUnif t w) *
          ∑ l₂ ∈ S, m l₂ (skUnif t w) * c k₁ l₂ (skUnif t w) ∂skStdMeasure N) +
        (∑ k₁ ∈ J, (t / (N : ℝ)) ^ 2 * ∑ l₁ ∈ S, ∑ k₂ ∈ J, ∑ l₂ ∈ S,
          ∫ w, c k₁ l₁ (skUnif t w) * c k₂ l₂ (skUnif t w) *
            (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) ∂skStdMeasure N) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
      simp_rw [hibp_k₁l₁ k₁ hk₁, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1]; congr 1
    · rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      have hi_l₁ (l₁ : Fin N) : Integrable (fun w ↦ c k₁ l₁ (skUnif t w) * m l₁ (skUnif t w) *
          ∑ l₂ ∈ S, m l₂ (skUnif t w) * c k₁ l₂ (skUnif t w)) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          (((hc_pdb k₁ l₁).mul (hm_pdb l₁)).mul (polyDerivBounded_sum S fun l₂ _ ↦
            (hm_pdb l₂).mul (hc_pdb k₁ l₂)))
      rw [← integral_finsetSum S fun l₁ _ ↦ hi_l₁ l₁]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ ↦ by ring
    · rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_comm]
  rw [hsum_split, mul_add]
  congr 1 <;> ring

private lemma skMag_mul_skTwoPt_diag_sum_le {N : ℕ} {t C_rem C_2 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) {ε : ℝ} (hε1 : ε ≤ 1)
    (hCrem : 0 ≤ C_rem)
    (h : ℝ) (τ : Fin N → Bool) {i j : Fin N} (hij : i ≠ j)
    (hrem : ∀ {k l : Fin N}, k ≠ j → l ≠ j → k ≠ l →
      ∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ k l - skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2
        ∂skStdMeasure N ≤ C_rem / (N : ℝ) ^ (1 + ε))
    (h2 : ∀ {a b : Fin N}, a ≠ b →
      ∫ w, (skTwoPt (skUnif t w) h ∅ {j} τ a b) ^ 2 ∂skStdMeasure N ≤ C_2 / (N : ℝ)) :
    let S : Finset (Fin N) := (Finset.univ.erase i).erase j
    let X_N := ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S,
      skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l j) ^ 2 ∂skStdMeasure N
    (t / (N : ℝ) ^ 3) * ∑ k ∈ Finset.univ.erase j, ∫ w, (∑ l ∈ S,
        skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2 ∂skStdMeasure N ≤
      ((1 + t) / 2) * X_N + (C_2 + (2 / (1 - t)) * (24 + 3 * C_rem)) / (N : ℝ) ^ (1 + ε) := by
  intro S X_N
  have hN2 := two_le_of_ne_tc hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht_lt1 : t < 1 := lt_trans ht1 log_two_lt_one_tc
  have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
  have hC2_nn : 0 ≤ C_2 / (N : ℝ) :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (h2 hij)
  have hC2 : 0 ≤ C_2 :=
    (div_nonneg_iff.mp hC2_nn).resolve_right (fun ⟨_, hNle⟩ ↦ by linarith) |>.1
  have hCrem_nn : 0 ≤ C_rem / (N : ℝ) ^ (1 + ε) := by positivity
  have hXN_nn : 0 ≤ X_N := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_div, zero_mul, add_zero, one_div]
    have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) * X_N := by positivity
    have h2' : (0 : ℝ) ≤ (C_2 + 2 * (1 - 0)⁻¹ * (24 + 3 * C_rem)) / (N : ℝ) ^ (1 + ε) := by
      have : (1 : ℝ) - 0 = 1 := sub_zero 1; rw [this]; positivity
    linarith
  · let η : ℝ := (1 - t) / (2 * t)
    have hη : 0 < η := by dsimp [η]; positivity
    have h1pη : t * (1 + η) = (1 + t) / 2 := by dsimp [η]; field_simp [ht_pos.ne']; ring
    have h1pηi : 1 + η⁻¹ ≤ 2 / (1 - t) := by
      have heq : 1 + η⁻¹ = (1 + t) / (1 - t) := by dsimp [η]; field_simp [h1mt.ne']; ring
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith) h1mt.le
    have hcardS : (S.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    let U (k : Fin N) (w : SKBond N → ℝ) : ℝ :=
      ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ {j} τ k l
    have hU_int (k : Fin N) : Integrable (fun w ↦ (U k w) ^ 2) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        ((polyDerivBounded_sum S fun l _ ↦
          (polyDerivBounded_skMag h ∅ ∅ τ l).mul (polyDerivBounded_skTwoPt h ∅ {j} τ k l)).sq)
    have hi_term : (t / (N : ℝ) ^ 3) * ∫ w, (U i w) ^ 2 ∂skStdMeasure N ≤
        C_2 / (N : ℝ) ^ (1 + ε) := by
      have hterm_int (l : Fin N) :
          Integrable (fun w ↦ (skTwoPt (skUnif t w) h ∅ {j} τ i l) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          ((polyDerivBounded_skTwoPt h ∅ {j} τ i l).sq)
      have him := integral_mono (hU_int i)
        ((integrable_finsetSum S fun l _ ↦ hterm_int l).const_mul (S.card : ℝ)) fun w ↦ by
          refine sq_sum_le_card_mul_sum_sq.trans ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg _)
          rw [mul_pow]
          have hm2 : (skMag (skUnif t w) h ∅ ∅ τ l) ^ 2 ≤ 1 := by
            have := abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ l); nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) hm2
      rw [integral_const_mul, integral_finsetSum S fun l _ ↦ hterm_int l] at him
      have hsum_le : (∑ l ∈ S, ∫ w, (skTwoPt (skUnif t w) h ∅ {j} τ i l) ^ 2 ∂skStdMeasure N) ≤
          (S.card : ℝ) * (C_2 / (N : ℝ)) := by
        have hconst : ∑ _ ∈ S, C_2 / (N : ℝ) = (S.card : ℝ) * (C_2 / (N : ℝ)) := by simp
        refine (Finset.sum_le_sum fun l hl ↦ ?_).trans_eq hconst
        rw [Finset.mem_erase, Finset.mem_erase] at hl
        exact h2 hl.2.1.symm
      have hUi_le : ∫ w, (U i w) ^ 2 ∂skStdMeasure N ≤ (N : ℝ) * C_2 := by
        calc ∫ w, (U i w) ^ 2 ∂skStdMeasure N
            ≤ (S.card : ℝ) * ((S.card : ℝ) * (C_2 / (N : ℝ))) := him.trans (by gcongr)
          _ ≤ (N : ℝ) * ((N : ℝ) * (C_2 / (N : ℝ))) := by gcongr
          _ = (N : ℝ) * C_2 := by field_simp [hNpos.ne']
      calc (t / (N : ℝ) ^ 3) * ∫ w, (U i w) ^ 2 ∂skStdMeasure N
          ≤ (t / (N : ℝ) ^ 3) * ((N : ℝ) * C_2) := by gcongr
        _ ≤ (1 / (N : ℝ) ^ 3) * ((N : ℝ) * C_2) := by gcongr
        _ = C_2 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
        _ ≤ C_2 / (N : ℝ) ^ (1 + ε) := div_pow_two_le_div_rpow_tc hij hε1 hC2
    have hk_term (k : Fin N) (hkj : k ≠ j) (hki : k ≠ i) :
        (t / (N : ℝ) ^ 3) * ∫ w, (U k w) ^ 2 ∂skStdMeasure N ≤
          (((1 + t) / 2) * X_N +
            (2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε)) / (N : ℝ) := by
      have hkS : k ∈ S :=
        Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
      let A (w : SKBond N → ℝ) : ℝ := ∑ l ∈ (Finset.univ.erase i).erase k,
        skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l k
      let R (w : SKBond N → ℝ) : ℝ := ∑ l ∈ S.erase k,
        skMag (skUnif t w) h ∅ ∅ τ l *
          (skTwoPt (skUnif t w) h ∅ {j} τ k l - skTwoPt (skUnif t w) h ∅ ∅ τ k l)
      let B (w : SKBond N → ℝ) : ℝ :=
        skMag (skUnif t w) h ∅ ∅ τ k * skTwoPt (skUnif t w) h ∅ {j} τ k k -
          skMag (skUnif t w) h ∅ ∅ τ j * skTwoPt (skUnif t w) h ∅ ∅ τ k j + R w
      have hdecomp (w : SKBond N → ℝ) : U k w = A w + B w := by
        let g := skUnif t w
        have hS_split := Finset.add_sum_erase S
          (fun l ↦ skMag g h ∅ ∅ τ l * skTwoPt g h ∅ {j} τ k l) hkS
        have hj_mem : j ∈ (Finset.univ.erase i).erase k :=
          Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩
        have hA_split := Finset.add_sum_erase ((Finset.univ.erase i).erase k)
          (fun l ↦ skMag g h ∅ ∅ τ l * skTwoPt g h ∅ ∅ τ l k) hj_mem
        have herase_eq : ((Finset.univ.erase i).erase k).erase j = S.erase k := by
          ext l; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
        rw [herase_eq, skTwoPt_symm g h ∅ ∅ τ k j] at hA_split
        have hsum_eq : (∑ l ∈ S.erase k, skMag g h ∅ ∅ τ l * skTwoPt g h ∅ {j} τ k l) =
            (∑ l ∈ S.erase k, skMag g h ∅ ∅ τ l * skTwoPt g h ∅ ∅ τ l k) + R w := by
          dsimp [R]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ by
            rw [skTwoPt_symm g h ∅ ∅ τ l k]; ring
        dsimp only [U, A, B, g] at hS_split hA_split hsum_eq ⊢
        linarith
      have hA_int : Integrable (fun w ↦ (A w) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          ((polyDerivBounded_sum ((Finset.univ.erase i).erase k) fun l _ ↦
            (polyDerivBounded_skMag h ∅ ∅ τ l).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ l k)).sq)
      have hB_int : Integrable (fun w ↦ (B w) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          ((((polyDerivBounded_skMag h ∅ ∅ τ k).mul (polyDerivBounded_skTwoPt h ∅ {j} τ k k)).sub
            ((polyDerivBounded_skMag h ∅ ∅ τ j).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ k j))).add
            (polyDerivBounded_sum (S.erase k) fun l _ ↦ (polyDerivBounded_skMag h ∅ ∅ τ l).mul
              ((polyDerivBounded_skTwoPt h ∅ {j} τ k l).sub
                (polyDerivBounded_skTwoPt h ∅ ∅ τ k l))) |>.sq)
      have him_U := integral_mono (hU_int k) ((hA_int.const_mul (1 + η)).fun_add
        (hB_int.const_mul (1 + η⁻¹))) fun w ↦ by rw [hdecomp w]; exact young_sq_add_le hη _ _
      rw [integral_add (hA_int.const_mul (1 + η)) (hB_int.const_mul (1 + η⁻¹)),
        integral_const_mul, integral_const_mul] at him_U
      have hA_eq : ∫ w, (A w) ^ 2 ∂skStdMeasure N = (N : ℝ) ^ 2 * X_N := by
        have hp := skMag_mul_skTwoPt_avg_sq_integral_perm_eq t h τ hij hki.symm
        have heq (w : SKBond N → ℝ) : (A w) ^ 2 =
            (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * A w) ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hNpos.ne', one_pow, one_mul]
        simp_rw [heq, integral_const_mul]; dsimp only [A, X_N, S, skUnif]; rw [hp]
      have hdiff_int (l : Fin N) : Integrable (fun w ↦ (skTwoPt (skUnif t w) h ∅ ∅ τ k l -
          skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          (((polyDerivBounded_skTwoPt h ∅ ∅ τ k l).sub
            (polyDerivBounded_skTwoPt h ∅ {j} τ k l)).sq)
      have him_B := integral_mono hB_int
        ((integrable_const (24 : ℝ)).fun_add
          ((integrable_finsetSum (S.erase k) fun l _ ↦ hdiff_int l).const_mul (3 * (N : ℝ))))
        fun w ↦ by
          let g := skUnif t w
          have htri (a b c' : ℝ) : (a + b + c') ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c' ^ 2 := by
            nlinarith [sq_nonneg (a - b), sq_nonneg (b - c'), sq_nonneg (c' - a)]
          have h1 : (skMag g h ∅ ∅ τ k * skTwoPt g h ∅ {j} τ k k) ^ 2 ≤ 4 := by
            rw [mul_pow]
            have hm2 : (skMag g h ∅ ∅ τ k) ^ 2 ≤ 1 := by
              have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ k); nlinarith
            have ht2 : (skTwoPt g h ∅ {j} τ k k) ^ 2 ≤ 4 := by
              have := abs_le.mp (abs_skTwoPt_le g h ∅ {j} τ k k); nlinarith
            exact (mul_le_mul hm2 ht2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 4)
          have h2' : (-(skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k j)) ^ 2 ≤ 4 := by
            rw [neg_sq, mul_pow]
            have hm2 : (skMag g h ∅ ∅ τ j) ^ 2 ≤ 1 := by
              have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ j); nlinarith
            have ht2 : (skTwoPt g h ∅ ∅ τ k j) ^ 2 ≤ 4 := by
              have := abs_le.mp (abs_skTwoPt_le g h ∅ ∅ τ k j); nlinarith
            exact (mul_le_mul hm2 ht2 (sq_nonneg _) zero_le_one).trans_eq (one_mul 4)
          have hR2 : (R w) ^ 2 ≤ (N : ℝ) * ∑ l ∈ S.erase k,
              (skTwoPt g h ∅ ∅ τ k l - skTwoPt g h ∅ {j} τ k l) ^ 2 := by
            have hcs := sq_sum_le_card_mul_sum_sq (s := S.erase k)
              (f := fun l ↦ skMag g h ∅ ∅ τ l *
                (skTwoPt g h ∅ {j} τ k l - skTwoPt g h ∅ ∅ τ k l))
            have hc_le : ((S.erase k).card : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (Finset.card_le_univ (S.erase k)).trans_eq (Fintype.card_fin N)
            refine hcs.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
              (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hc_le
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
            rw [mul_pow, ← sq_abs (skTwoPt g h ∅ {j} τ k l - skTwoPt g h ∅ ∅ τ k l),
              abs_sub_comm, sq_abs]
            have hm2 : (skMag g h ∅ ∅ τ l) ^ 2 ≤ 1 := by
              have := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ l); nlinarith
            exact mul_le_of_le_one_left (sq_nonneg _) hm2
          have ht := htri (skMag g h ∅ ∅ τ k * skTwoPt g h ∅ {j} τ k k)
            (-(skMag g h ∅ ∅ τ j * skTwoPt g h ∅ ∅ τ k j)) (R w)
          dsimp [B, g] at ht ⊢; linarith
      rw [integral_add (integrable_const (24 : ℝ))
        ((integrable_finsetSum (S.erase k) fun l _ ↦ hdiff_int l).const_mul (3 * (N : ℝ))),
        integral_const, integral_const_mul,
        integral_finsetSum (S.erase k) fun l _ ↦ hdiff_int l] at him_B
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at him_B
      have hR_sum : (∑ l ∈ S.erase k, ∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ k l -
          skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2 ∂skStdMeasure N) ≤
          (N : ℝ) * (C_rem / (N : ℝ) ^ (1 + ε)) := by
        have hle : (∑ l ∈ S.erase k, ∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ k l -
            skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2 ∂skStdMeasure N) ≤
            ∑ _ ∈ S.erase k, C_rem / (N : ℝ) ^ (1 + ε) :=
          Finset.sum_le_sum fun l hl ↦ by
            rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hl
            exact hrem hkj hl.2.1 hl.1.symm
        have hc : ((S.erase k).card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (S.erase k)).trans_eq (Fintype.card_fin N)
        have hconst : (∑ _ ∈ S.erase k, C_rem / (N : ℝ) ^ (1 + ε)) =
            ((S.erase k).card : ℝ) * (C_rem / (N : ℝ) ^ (1 + ε)) := by simp
        exact hle.trans (hconst.trans_le (mul_le_mul_of_nonneg_right hc hCrem_nn))
      have hB_le : ∫ w, (B w) ^ 2 ∂skStdMeasure N ≤
          24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε)) := by
        nlinarith [him_B, hR_sum]
      have hterm1 : (t / (N : ℝ) ^ 3) * ((1 + η) * ((N : ℝ) ^ 2 * X_N)) =
          (((1 + t) / 2) * X_N) / (N : ℝ) := by
        calc (t / (N : ℝ) ^ 3) * ((1 + η) * ((N : ℝ) ^ 2 * X_N))
            = (t * (1 + η)) * X_N * ((N : ℝ) ^ 2 / (N : ℝ) ^ 3) := by ring
          _ = ((1 + t) / 2) * X_N * (1 / (N : ℝ)) := by rw [h1pη]; field_simp [hNpos.ne']
          _ = (((1 + t) / 2) * X_N) / (N : ℝ) := by ring
      have hterm2 : (t / (N : ℝ) ^ 3) * ((1 + η⁻¹) *
          (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε)))) ≤
          ((2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε)) / (N : ℝ) := by
        have hstep : (t / (N : ℝ) ^ 3) * (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε))) ≤
            (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε) / (N : ℝ) := by
          have ha : (t / (N : ℝ) ^ 3) * 24 ≤ (24 / (N : ℝ) ^ (1 + ε)) / (N : ℝ) := by
            calc (t / (N : ℝ) ^ 3) * 24 ≤ (1 / (N : ℝ) ^ 3) * 24 := by gcongr
              _ = (24 / (N : ℝ) ^ 2) / (N : ℝ) := by ring
              _ ≤ (24 / (N : ℝ) ^ (1 + ε)) / (N : ℝ) :=
                    div_le_div_of_nonneg_right (div_pow_two_le_div_rpow_tc hij hε1 (by norm_num))
                      hNpos.le
          have hb : (t / (N : ℝ) ^ 3) * (3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε))) ≤
              (3 * C_rem / (N : ℝ) ^ (1 + ε)) / (N : ℝ) := by
            calc (t / (N : ℝ) ^ 3) * (3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε)))
                ≤ (1 / (N : ℝ) ^ 3) * (3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε))) := by gcongr
              _ = (3 * C_rem / (N : ℝ) ^ (1 + ε)) / (N : ℝ) := by field_simp [hNpos.ne']
          linarith [show (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε) / (N : ℝ) =
            (24 / (N : ℝ) ^ (1 + ε)) / (N : ℝ) +
              (3 * C_rem / (N : ℝ) ^ (1 + ε)) / (N : ℝ) by ring]
        calc (t / (N : ℝ) ^ 3) * ((1 + η⁻¹) *
              (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε))))
            = (1 + η⁻¹) * ((t / (N : ℝ) ^ 3) *
                (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε)))) := by ring
          _ ≤ (2 / (1 - t)) * ((24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε) / (N : ℝ)) :=
                mul_le_mul h1pηi hstep (by positivity) (by positivity)
          _ = ((2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε)) / (N : ℝ) := by ring
      have hU_comb : ∫ w, (U k w) ^ 2 ∂skStdMeasure N ≤
          (1 + η) * ((N : ℝ) ^ 2 * X_N) +
            (1 + η⁻¹) * (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε))) := by
        rw [hA_eq] at him_U
        exact him_U.trans (add_le_add (mul_le_mul_of_nonneg_left le_rfl (by positivity))
          (mul_le_mul_of_nonneg_left hB_le (by positivity)))
      calc (t / (N : ℝ) ^ 3) * ∫ w, (U k w) ^ 2 ∂skStdMeasure N
          ≤ (t / (N : ℝ) ^ 3) * ((1 + η) * ((N : ℝ) ^ 2 * X_N) +
              (1 + η⁻¹) * (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε)))) :=
                mul_le_mul_of_nonneg_left hU_comb (by positivity)
        _ = (t / (N : ℝ) ^ 3) * ((1 + η) * ((N : ℝ) ^ 2 * X_N)) +
              (t / (N : ℝ) ^ 3) * ((1 + η⁻¹) *
                (24 + 3 * (N : ℝ) ^ 2 * (C_rem / (N : ℝ) ^ (1 + ε)))) := by ring
        _ ≤ (((1 + t) / 2) * X_N) / (N : ℝ) +
              ((2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε)) / (N : ℝ) :=
                add_le_add hterm1.le hterm2
        _ = (((1 + t) / 2) * X_N + (2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε)) /
              (N : ℝ) := by ring
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    change (t / (N : ℝ) ^ 3) * ∑ k ∈ Finset.univ.erase j, ∫ w, (U k w) ^ 2 ∂skStdMeasure N ≤ _
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem, mul_add]
    let M_k := (((1 + t) / 2) * X_N +
      (2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε)) / (N : ℝ)
    have hM_nn : 0 ≤ M_k := by dsimp [M_k]; positivity
    have hrest : (t / (N : ℝ) ^ 3) * ∑ k ∈ (Finset.univ.erase j).erase i,
        ∫ w, (U k w) ^ 2 ∂skStdMeasure N ≤
        ((1 + t) / 2) * X_N + (2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε) := by
      rw [Finset.mul_sum]
      have h1 : (∑ k ∈ (Finset.univ.erase j).erase i,
          (t / (N : ℝ) ^ 3) * ∫ w, (U k w) ^ 2 ∂skStdMeasure N) ≤
          ∑ _ ∈ (Finset.univ.erase j).erase i, M_k :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          exact hk_term k hk.2.1 hk.1
      have hc : (((Finset.univ.erase j).erase i).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      calc _ ≤ ∑ _ ∈ (Finset.univ.erase j).erase i, M_k := h1
        _ ≤ (N : ℝ) * M_k := by simpa using mul_le_mul_of_nonneg_right hc hM_nn
        _ = ((1 + t) / 2) * X_N + (2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε) := by
              dsimp [M_k]; field_simp [hNpos.ne']
    have hsplit_rhs : (C_2 + (2 / (1 - t)) * (24 + 3 * C_rem)) / (N : ℝ) ^ (1 + ε) =
        C_2 / (N : ℝ) ^ (1 + ε) + (2 / (1 - t)) * (24 + 3 * C_rem) / (N : ℝ) ^ (1 + ε) := by ring
    linarith [hi_term, hrest, hsplit_rhs]

private lemma skMag_mul_skTwoPt_offdiag_sum_le {N : ℕ} {t C_base C_2 C_4 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) {ε : ℝ} (hε1 : ε ≤ 1 / 2)
    (h : ℝ) (τ : Fin N → Bool) {i j : Fin N} (hij : i ≠ j)
    (hbd : ContractionBaseBd N t h C_base)
    (h2 : ∀ {a b : Fin N}, a ≠ b →
      ∫ w, (skTwoPt (skUnif t w) h ∅ {j} τ a b) ^ 2 ∂skStdMeasure N ≤ C_2 / (N : ℝ))
    (h4 : ∀ {a b : Fin N}, a ≠ b →
      ∫ w, (skTwoPt (skUnif t w) h ∅ {j} τ a b) ^ 4 ∂skStdMeasure N ≤
        C_4 / (N : ℝ) ^ (1 + 2 * ε)) :
    let S : Finset (Fin N) := (Finset.univ.erase i).erase j
    let J : Finset (Fin N) := Finset.univ.erase j
    let D2 := fun (k₁ k₂ l₁ l₂ : Fin N) (w : SKBond N → ℝ) ↦
      deriv (fun y ↦ skDMag h τ j k₁ l₁ (skBondUpdate (skUnif t w) j k₂ y) *
        skMag (skBondUpdate (skUnif t w) j k₂ y) h ∅ ∅ τ l₂) (skUnif t w j k₂)
    (t ^ 2 / (N : ℝ) ^ 4) * ∑ k₁ ∈ J, ∑ k₂ ∈ J, ∑ l₁ ∈ S, ∑ l₂ ∈ S,
        ∫ w, skTwoPt (skUnif t w) h ∅ {j} τ k₁ l₁ * skTwoPt (skUnif t w) h ∅ {j} τ k₂ l₂ *
          (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) ∂skStdMeasure N ≤
      (656 + 1968 * √(C_2 + 1) + √((C_4 + 1) * (6527577000 * max C_base 1))) /
        (N : ℝ) ^ (1 + ε) := by
  intro S J D2
  classical
  have hN2 := two_le_of_ne_tc hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have ht_le1 : t ≤ 1 := (lt_trans ht1 log_two_lt_one_tc).le
  have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
  have hbd' : ContractionBaseBd N t h (max C_base 1) :=
    ⟨fun A B τ' {a b} hab ↦ (hbd.1 A B τ' hab).trans
       (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le),
     fun A B τ' {a b c} hab hac hbc ↦ (hbd.2.1 A B τ' hab hac hbc).trans
       (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le),
     fun A B τ' {a b} hab haA haB ↦ (hbd.2.2 A B τ' hab haA haB).trans
       (div_le_div_of_nonneg_right (le_max_left _ _) hNpos.le)⟩
  let Cb := max C_base 1
  have hCb_pos : 0 < Cb := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC2_1 : 0 < C_2 + 1 := by
    have h0 := (integral_nonneg fun _ ↦ sq_nonneg _).trans (h2 hij)
    have : 0 ≤ C_2 := (div_nonneg_iff.mp h0).resolve_right (fun ⟨_, hle⟩ ↦ by linarith) |>.1
    linarith
  have hC4_1 : 0 < C_4 + 1 := by
    have h0 := (integral_nonneg fun _ ↦ by positivity).trans (h4 hij)
    have : 0 ≤ C_4 := (div_nonneg_iff.mp h0).resolve_right
      (fun ⟨_, hle⟩ ↦ by linarith [Real.rpow_pos_of_pos hNpos (1 + 2 * ε)]) |>.1
    linarith
  let Ω : Finset ((Fin N × Fin N) × (Fin N × Fin N)) := (J ×ˢ J) ×ˢ (S ×ˢ S)
  let f (q : (Fin N × Fin N) × (Fin N × Fin N)) : ℝ :=
    ∫ w, skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 * skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2 *
      (D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w) ∂skStdMeasure N
  have hsum_Ω : (∑ k₁ ∈ J, ∑ k₂ ∈ J, ∑ l₁ ∈ S, ∑ l₂ ∈ S,
      ∫ w, skTwoPt (skUnif t w) h ∅ {j} τ k₁ l₁ * skTwoPt (skUnif t w) h ∅ {j} τ k₂ l₂ *
        (D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w) ∂skStdMeasure N) = ∑ q ∈ Ω, f q := by
    simp only [Ω, Finset.sum_product]; rfl
  let P_diag (q : (Fin N × Fin N) × (Fin N × Fin N)) : Prop := q.1.1 = q.2.1 ∧ q.1.2 = q.2.2
  let P_dist (q : (Fin N × Fin N) × (Fin N × Fin N)) : Prop :=
    q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
    q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2
  have hpart : ∑ q ∈ Ω, f q =
      ∑ q ∈ Ω.filter P_diag, f q +
      ∑ q ∈ (Ω.filter (fun q ↦ ¬ P_diag q)).filter (fun q ↦ ¬ P_dist q), f q +
      ∑ q ∈ (Ω.filter (fun q ↦ ¬ P_diag q)).filter P_dist, f q := by
    have hp1 := Finset.sum_filter_add_sum_filter_not Ω P_diag f
    have hp2 := Finset.sum_filter_add_sum_filter_not (Ω.filter (fun q ↦ ¬ P_diag q)) P_dist f
    linarith
  have hD2_pt (k₁ k₂ l₁ l₂ : Fin N) (w : SKBond N → ℝ) :
      |D2 k₁ k₂ l₁ l₂ w + D2 k₁ k₂ l₂ l₁ w| ≤ 164 := by
    dsimp only [D2]
    exact (abs_add_le _ _).trans ((add_le_add
      (abs_deriv_skDMag_mul_skMag_le (skUnif t w) h τ j k₁ k₂ l₁ l₂ (skUnif t w j k₂))
      (abs_deriv_skDMag_mul_skMag_le (skUnif t w) h τ j k₁ k₂ l₂ l₁ (skUnif t w j k₂))).trans_eq
      (by norm_num))
  have hprod_pt (q : (Fin N × Fin N) × (Fin N × Fin N)) (w : SKBond N → ℝ) :
      |skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 *
        skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2 *
        (D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w)| ≤ 656 := by
    rw [abs_mul, abs_mul]
    have ha := abs_skTwoPt_le (skUnif t w) h ∅ {j} τ q.1.1 q.2.1
    have hb := abs_skTwoPt_le (skUnif t w) h ∅ {j} τ q.1.2 q.2.2
    have hc := hD2_pt q.1.1 q.1.2 q.2.1 q.2.2 w
    exact (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) zero_le_two) hc
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hf_int (q : (Fin N × Fin N) × (Fin N × Fin N)) (hq : q ∈ Ω) :
      Integrable (fun w ↦ skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 *
        skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2 *
        (D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w)) (skStdMeasure N) := by
    have hk₂j : q.1.2 ≠ j :=
      Finset.ne_of_mem_erase (Finset.mem_product.mp (Finset.mem_product.mp hq).1).2
    have hcont_c : Continuous (fun w ↦ skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 *
        skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2) :=
      ((contDiff_skTwoPt (n := 0) h ∅ {j} τ q.1.1 q.2.1).continuous.comp
        (continuous_skScaledMatrix _)).mul
        ((contDiff_skTwoPt (n := 0) h ∅ {j} τ q.1.2 q.2.2).continuous.comp
          (continuous_skScaledMatrix _))
    have hcont_d :
        Continuous (fun w ↦ D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w) :=
      (continuous_deriv_bondUpdate (fun _ ↦ t) hk₂j
        ((polyDerivBounded_skDMag h τ j q.1.1 q.2.1).mul
          (polyDerivBounded_skMag h ∅ ∅ τ q.2.2)).1).add
        (continuous_deriv_bondUpdate (fun _ ↦ t) hk₂j
          ((polyDerivBounded_skDMag h τ j q.1.1 q.2.2).mul
            (polyDerivBounded_skMag h ∅ ∅ τ q.2.1)).1)
    exact integrable_of_cont_bounded_tc (hcont_c.mul hcont_d) (M := 656) (hprod_pt q)
  have hpartA :
      (t ^ 2 / (N : ℝ) ^ 4) * ∑ q ∈ Ω.filter P_diag, f q ≤ 656 / (N : ℝ) ^ (1 + ε) := by
    have hcard : ((Ω.filter P_diag).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hinj :
          Set.InjOn (fun q : (Fin N × Fin N) × (Fin N × Fin N) ↦ q.1) (Ω.filter P_diag) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Finset.mem_filter.mp hq₁).2; have h2' := (Finset.mem_filter.mp hq₂).2
        ext <;> simp_all [P_diag]
      have hle := Finset.card_le_card_of_injOn (s := Ω.filter P_diag)
        (t := (Finset.univ : Finset (Fin N × Fin N)))
        (fun q : (Fin N × Fin N) × (Fin N × Fin N) ↦ q.1)
        (fun q _ ↦ Finset.mem_univ q.1) hinj
      simpa [Fintype.card_prod, sq] using (Nat.cast_le.mpr hle : ((Ω.filter P_diag).card : ℝ) ≤ _)
    have hterm (q : (Fin N × Fin N) × (Fin N × Fin N)) (hq : q ∈ Ω.filter P_diag) : f q ≤ 656 := by
      have him := integral_mono (hf_int q (Finset.mem_filter.mp hq).1) (integrable_const (656 : ℝ))
        fun w ↦ (le_abs_self _).trans (hprod_pt q w)
      simpa [measureReal_def, measure_univ] using him
    have hconst : ∑ _ ∈ Ω.filter P_diag, (656 : ℝ) = ((Ω.filter P_diag).card : ℝ) * 656 := by simp
    have hsum_le : ∑ q ∈ Ω.filter P_diag, f q ≤ (N : ℝ) ^ 2 * 656 :=
      (Finset.sum_le_sum hterm).trans
        (hconst.trans_le (mul_le_mul_of_nonneg_right hcard (by norm_num)))
    calc (t ^ 2 / (N : ℝ) ^ 4) * ∑ q ∈ Ω.filter P_diag, f q
        ≤ (t ^ 2 / (N : ℝ) ^ 4) * ((N : ℝ) ^ 2 * 656) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (N : ℝ) ^ 4) * ((N : ℝ) ^ 2 * 656) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2_le1 (by positivity))
              (by positivity)
      _ = 656 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
      _ ≤ 656 / (N : ℝ) ^ (1 + ε) := div_pow_two_le_div_rpow_tc hij (by linarith) (by norm_num)
  let Ω_coinc := (Ω.filter (fun q ↦ ¬ P_diag q)).filter (fun q ↦ ¬ P_dist q)
  have hpartB : (t ^ 2 / (N : ℝ) ^ 4) * ∑ q ∈ Ω_coinc, f q ≤
      (1968 * √(C_2 + 1)) / (N : ℝ) ^ (1 + ε) := by
    let T3 := (Finset.univ : Finset (Fin N)) ×ˢ ((Finset.univ : Finset (Fin N)) ×ˢ
      (Finset.univ : Finset (Fin N)))
    let I₁ := T3.image fun x ↦ ((x.1, x.1), (x.2.1, x.2.2))
    let I₂ := T3.image fun x ↦ ((x.1, x.2.1), (x.1, x.2.2))
    let I₃ := T3.image fun x ↦ ((x.1, x.2.1), (x.2.2, x.1))
    let I₄ := T3.image fun x ↦ ((x.1, x.2.1), (x.2.1, x.2.2))
    let I₅ := T3.image fun x ↦ ((x.1, x.2.1), (x.2.2, x.2.1))
    let I₆ := T3.image fun x ↦ ((x.1, x.2.1), (x.2.2, x.2.2))
    let img := I₁ ∪ (I₂ ∪ (I₃ ∪ (I₄ ∪ (I₅ ∪ I₆))))
    have hsub : Ω_coinc ⊆ img := by
      intro q hq
      have h2' := (Finset.mem_filter.mp hq).2
      simp only [P_dist, not_and_or, ne_eq, not_not] at h2'
      simp only [img, I₁, I₂, I₃, I₄, I₅, I₆, Finset.mem_union, Finset.mem_image, T3,
        Finset.mem_product, Finset.mem_univ, and_self, true_and]
      rcases h2' with h | h | h | h | h | h
      · exact Or.inl ⟨(q.1.1, q.2.1, q.2.2), by ext <;> simp [h]⟩
      · exact Or.inr (Or.inl ⟨(q.1.1, q.1.2, q.2.2), by ext <;> simp [h]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(q.1.1, q.1.2, q.2.1), by ext <;> simp [h]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(q.1.1, q.1.2, q.2.2), by ext <;> simp [h]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨(q.1.1, q.1.2, q.2.1), by ext <;> simp [h]⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨(q.1.1, q.1.2, q.2.1), by ext <;> simp [h]⟩))))
    have hcard : (Ω_coinc.card : ℝ) ≤ 6 * (N : ℝ) ^ 3 := by
      have hT3 : T3.card = N ^ 3 := by simp [T3]; ring
      have hc1 : Ω_coinc.card ≤ img.card := Finset.card_le_card hsub
      have u1 := Finset.card_union_le I₁ (I₂ ∪ (I₃ ∪ (I₄ ∪ (I₅ ∪ I₆))))
      have u2 := Finset.card_union_le I₂ (I₃ ∪ (I₄ ∪ (I₅ ∪ I₆)))
      have u3 := Finset.card_union_le I₃ (I₄ ∪ (I₅ ∪ I₆))
      have u4 := Finset.card_union_le I₄ (I₅ ∪ I₆)
      have u5 := Finset.card_union_le I₅ I₆
      have hi1 : I₁.card ≤ T3.card := Finset.card_image_le
      have hi2 : I₂.card ≤ T3.card := Finset.card_image_le
      have hi3 : I₃.card ≤ T3.card := Finset.card_image_le
      have hi4 : I₄.card ≤ T3.card := Finset.card_image_le
      have hi5 : I₅.card ≤ T3.card := Finset.card_image_le
      have hi6 : I₆.card ≤ T3.card := Finset.card_image_le
      dsimp only [img] at hc1
      have htot : Ω_coinc.card ≤ 6 * N ^ 3 := by omega
      exact (Nat.cast_le.mpr htot).trans_eq (by push_cast; rfl)
    have habs_int (a b : Fin N) (hab : a ≠ b) :
        ∫ w, |skTwoPt (skUnif t w) h ∅ {j} τ a b| ∂skStdMeasure N ≤ √(C_2 + 1) / √(N : ℝ) := by
      have hi1 :
          Integrable (fun w ↦ |skTwoPt (skUnif t w) h ∅ {j} τ a b| ^ 2) (skStdMeasure N) := by
        simp_rw [sq_abs]
        exact integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          ((polyDerivBounded_skTwoPt h ∅ {j} τ a b).sq)
      have hi2 : Integrable (fun _ : SKBond N → ℝ ↦ (1 : ℝ) ^ 2) (skStdMeasure N) :=
        integrable_const _
      have hi12 :
          Integrable (fun w ↦ |skTwoPt (skUnif t w) h ∅ {j} τ a b| * (1 : ℝ)) (skStdMeasure N) :=
        integrable_of_cont_bounded_tc
          (((contDiff_skTwoPt (n := 0) h ∅ {j} τ a b).continuous.comp
            (continuous_skScaledMatrix _)).abs.mul_const 1)
          (M := 2) fun w ↦ by
            rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) zero_le_one), mul_one]
            exact abs_skTwoPt_le (skUnif t w) h ∅ {j} τ a b
      have hsq_le : ∫ w, |skTwoPt (skUnif t w) h ∅ {j} τ a b| ^ 2 ∂skStdMeasure N ≤
          (C_2 + 1) / (N : ℝ) := by
        simp_rw [sq_abs]
        exact (h2 hab).trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
      have hm := integral_mul_le_sqrt_of_sq_le_tc hi1 hi2 hi12 (div_pos hC2_1 hNpos)
        zero_lt_one hsq_le (by simp [measureReal_def, measure_univ])
      simp only [mul_one, Real.sqrt_div hC2_1.le] at hm
      exact hm
    have hterm (q : (Fin N × Fin N) × (Fin N × Fin N)) (hq : q ∈ Ω_coinc) :
        f q ≤ 328 * √(C_2 + 1) / √(N : ℝ) := by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      simp only [P_diag, not_and_or] at h1
      have hone (a b : Fin N) (hab : a ≠ b)
          (hpt : ∀ w, skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 *
            skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2 *
            (D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w) ≤
            328 * |skTwoPt (skUnif t w) h ∅ {j} τ a b|) :
          f q ≤ 328 * √(C_2 + 1) / √(N : ℝ) := by
        have hint_a :
            Integrable (fun w ↦ 328 * |skTwoPt (skUnif t w) h ∅ {j} τ a b|) (skStdMeasure N) :=
          (integrable_of_cont_bounded_tc
            (((contDiff_skTwoPt (n := 0) h ∅ {j} τ a b).continuous.comp
              (continuous_skScaledMatrix _)).abs)
            (M := 2) fun w ↦ by
              rw [abs_abs]; exact abs_skTwoPt_le (skUnif t w) h ∅ {j} τ a b).const_mul 328
        have him := integral_mono (hf_int q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
          hint_a hpt
        rw [integral_const_mul] at him
        exact him.trans
          ((mul_le_mul_of_nonneg_left (habs_int a b hab) (by norm_num)).trans_eq (by ring))
      rcases h1 with hne1 | hne2
      · refine hone q.1.1 q.2.1 hne1 fun w ↦ (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        have hb := abs_skTwoPt_le (skUnif t w) h ∅ {j} τ q.1.2 q.2.2
        have hc := hD2_pt q.1.1 q.1.2 q.2.1 q.2.2 w
        calc |skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1| *
              |skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2| *
              |D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w|
            = |skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1| *
                (|skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2| *
                  |D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w|) := by ring
          _ ≤ |skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1| * (2 * 164) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hb hc (abs_nonneg _) zero_le_two)
                  (abs_nonneg _)
          _ = 328 * |skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1| := by ring
      · refine hone q.1.2 q.2.2 hne2 fun w ↦ (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        have ha := abs_skTwoPt_le (skUnif t w) h ∅ {j} τ q.1.1 q.2.1
        have hc := hD2_pt q.1.1 q.1.2 q.2.1 q.2.2 w
        calc |skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1| *
              |skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2| *
              |D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w|
            = |skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2| *
                (|skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1| *
                  |D2 q.1.1 q.1.2 q.2.1 q.2.2 w + D2 q.1.1 q.1.2 q.2.2 q.2.1 w|) := by ring
          _ ≤ |skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2| * (2 * 164) :=
                mul_le_mul_of_nonneg_left (mul_le_mul ha hc (abs_nonneg _) zero_le_two)
                  (abs_nonneg _)
          _ = 328 * |skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2| := by ring
    have hconst : (∑ _ ∈ Ω_coinc, 328 * √(C_2 + 1) / √(N : ℝ)) =
        (Ω_coinc.card : ℝ) * (328 * √(C_2 + 1) / √(N : ℝ)) := by simp
    have hsum_le : ∑ q ∈ Ω_coinc, f q ≤ 6 * (N : ℝ) ^ 3 * (328 * √(C_2 + 1) / √(N : ℝ)) :=
      (Finset.sum_le_sum hterm).trans
        (hconst.trans_le (mul_le_mul_of_nonneg_right hcard (by positivity)))
    calc (t ^ 2 / (N : ℝ) ^ 4) * ∑ q ∈ Ω_coinc, f q
        ≤ (t ^ 2 / (N : ℝ) ^ 4) * (6 * (N : ℝ) ^ 3 * (328 * √(C_2 + 1) / √(N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (N : ℝ) ^ 4) * (6 * (N : ℝ) ^ 3 * (328 * √(C_2 + 1) / √(N : ℝ))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2_le1 (by positivity))
              (by positivity)
      _ = (1968 * √(C_2 + 1)) / ((N : ℝ) * √(N : ℝ)) := by field_simp [hNpos.ne']; ring
      _ ≤ (1968 * √(C_2 + 1)) / (N : ℝ) ^ (1 + ε) :=
            div_mul_sqrt_le_div_rpow_tc hij hε1 (by positivity)
  let Ω_dist := (Ω.filter (fun q ↦ ¬ P_diag q)).filter P_dist
  have hpartC : (t ^ 2 / (N : ℝ) ^ 4) * ∑ q ∈ Ω_dist, f q ≤
      √((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε) := by
    have hcard : (Ω_dist.card : ℝ) ≤ (N : ℝ) ^ 4 := by
      have hle := Finset.card_le_univ Ω_dist
      simpa [Fintype.card_prod, pow_succ, mul_assoc, mul_left_comm] using
        (Nat.cast_le.mpr hle : (Ω_dist.card : ℝ) ≤ _)
    have hterm (q : (Fin N × Fin N) × (Fin N × Fin N)) (hq : q ∈ Ω_dist) :
        f q ≤ √((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε) := by
      have hqΩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hdist := (Finset.mem_filter.mp hq).2
      rcases hdist with ⟨hk1k2, hk1l1, hk1l2, hk2l1, hk2l2, _⟩
      have hk1J := (Finset.mem_product.mp (Finset.mem_product.mp hqΩ).1).1
      have hk2J := (Finset.mem_product.mp (Finset.mem_product.mp hqΩ).1).2
      have hl1S := (Finset.mem_product.mp (Finset.mem_product.mp hqΩ).2).1
      have hl2S := (Finset.mem_product.mp (Finset.mem_product.mp hqΩ).2).2
      have hjk1 : j ≠ q.1.1 := (Finset.ne_of_mem_erase hk1J).symm
      have hjk2 : j ≠ q.1.2 := (Finset.ne_of_mem_erase hk2J).symm
      have hjl1 : j ≠ q.2.1 := (Finset.ne_of_mem_erase hl1S).symm
      have hjl2 : j ≠ q.2.2 := (Finset.ne_of_mem_erase hl2S).symm
      have hd1 := skDMag_mul_skMag_deriv_sq_integral_le h τ q.2.2 hjk1 hjk2 hjl1 hk1k2
        hk1l1 hk2l1 hbd'
      have hd2 := skDMag_mul_skMag_deriv_sq_integral_le h τ q.2.1 hjk1 hjk2 hjl2 hk1k2
        hk1l2 hk2l2 hbd'
      have hint_d1 := integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
        ((polyDerivBounded_skDMag h τ j q.1.1 q.2.1).mul (polyDerivBounded_skMag h ∅ ∅ τ q.2.2)).1
        (M := 82) (fun g y ↦ abs_deriv_skDMag_mul_skMag_le g h τ j q.1.1 q.1.2 q.2.1 q.2.2 y)
      have hint_d2 := integrable_deriv_bondUpdate_sq (fun _ ↦ t) hjk2.symm
        ((polyDerivBounded_skDMag h τ j q.1.1 q.2.2).mul (polyDerivBounded_skMag h ∅ ∅ τ q.2.1)).1
        (M := 82) (fun g y ↦ abs_deriv_skDMag_mul_skMag_le g h τ j q.1.1 q.1.2 q.2.2 q.2.1 y)
      have hint_dsum : Integrable (fun w ↦ (D2 q.1.1 q.1.2 q.2.1 q.2.2 w +
          D2 q.1.1 q.1.2 q.2.2 q.2.1 w) ^ 2) (skStdMeasure N) :=
        integrable_of_cont_bounded_tc
          (((continuous_deriv_bondUpdate (fun _ ↦ t) hjk2.symm
            ((polyDerivBounded_skDMag h τ j q.1.1 q.2.1).mul
              (polyDerivBounded_skMag h ∅ ∅ τ q.2.2)).1).add
            (continuous_deriv_bondUpdate (fun _ ↦ t) hjk2.symm
              ((polyDerivBounded_skDMag h τ j q.1.1 q.2.2).mul
                (polyDerivBounded_skMag h ∅ ∅ τ q.2.1)).1)).pow 2)
          (M := 164 ^ 2) fun w ↦ by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hD2_pt q.1.1 q.1.2 q.2.1 q.2.2 w) 2
      have hdsum_le : ∫ w, (D2 q.1.1 q.1.2 q.2.1 q.2.2 w +
          D2 q.1.1 q.1.2 q.2.2 q.2.1 w) ^ 2 ∂skStdMeasure N ≤ (6527577000 * Cb) / (N : ℝ) := by
        have him := integral_mono hint_dsum ((hint_d1.const_mul 2).fun_add (hint_d2.const_mul 2))
          fun w ↦ by nlinarith [sq_nonneg (D2 q.1.1 q.1.2 q.2.1 q.2.2 w -
            D2 q.1.1 q.1.2 q.2.2 q.2.1 w)]
        rw [integral_add (hint_d1.const_mul 2) (hint_d2.const_mul 2),
          integral_const_mul, integral_const_mul] at him
        have hcomb : 2 * (1631894250 * Cb / (N : ℝ)) + 2 * (1631894250 * Cb / (N : ℝ)) =
            (6527577000 * Cb) / (N : ℝ) := by ring
        dsimp only [D2, skUnif, Cb] at him hd1 hd2 hcomb ⊢
        linarith [him, hd1, hd2, hcomb]
      have hc4_int (a b : Fin N) :
          Integrable (fun w ↦ ((skTwoPt (skUnif t w) h ∅ {j} τ a b) ^ 2) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          ((polyDerivBounded_skTwoPt h ∅ {j} τ a b).sq.sq)
      have hc22_int : Integrable (fun w ↦ (skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 *
          skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          (((polyDerivBounded_skTwoPt h ∅ {j} τ q.1.1 q.2.1).mul
            (polyDerivBounded_skTwoPt h ∅ {j} τ q.1.2 q.2.2)).sq)
      have hc4_bd (a b : Fin N) (hab : a ≠ b) :
          ∫ w, ((skTwoPt (skUnif t w) h ∅ {j} τ a b) ^ 2) ^ 2 ∂skStdMeasure N ≤
            (C_4 + 1) / (N : ℝ) ^ (1 + 2 * ε) := by
        simp_rw [← pow_mul]
        exact (h4 hab).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      have hcs1 := integral_mul_le_sqrt_of_sq_le_tc (hc4_int q.1.1 q.2.1) (hc4_int q.1.2 q.2.2)
        (by simp_rw [mul_pow] at hc22_int; exact hc22_int)
        (div_pos hC4_1 (by positivity)) (div_pos hC4_1 (by positivity))
        (hc4_bd q.1.1 q.2.1 hk1l1) (hc4_bd q.1.2 q.2.2 hk2l2)
      have hsq_same : √(((C_4 + 1) / (N : ℝ) ^ (1 + 2 * ε)) *
          ((C_4 + 1) / (N : ℝ) ^ (1 + 2 * ε))) = (C_4 + 1) / (N : ℝ) ^ (1 + 2 * ε) :=
        Real.sqrt_mul_self (div_nonneg hC4_1.le (by positivity))
      rw [hsq_same] at hcs1
      have hcs1' : ∫ w, (skTwoPt (skUnif t w) h ∅ {j} τ q.1.1 q.2.1 *
          skTwoPt (skUnif t w) h ∅ {j} τ q.1.2 q.2.2) ^ 2 ∂skStdMeasure N ≤
          (C_4 + 1) / (N : ℝ) ^ (1 + 2 * ε) := by
        simpa only [mul_pow] using hcs1
      have hcs2 := integral_mul_le_sqrt_of_sq_le_tc hc22_int hint_dsum (hf_int q hqΩ)
        (div_pos hC4_1 (by positivity)) (div_pos (by positivity) hNpos) hcs1' hdsum_le
      have hrad : √(((C_4 + 1) / (N : ℝ) ^ (1 + 2 * ε)) * ((6527577000 * Cb) / (N : ℝ))) =
          √((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε) := by
        have hden : (N : ℝ) ^ (1 + 2 * ε) * (N : ℝ) = ((N : ℝ) ^ (1 + ε)) ^ 2 := by
          rw [sq, ← Real.rpow_add hNpos]; nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]; congr 1; ring
        rw [div_mul_div_comm, hden, Real.sqrt_div (by positivity),
          Real.sqrt_sq (Real.rpow_nonneg hNpos.le _)]
      exact hcs2.trans_eq hrad
    have hconst :
        (∑ _ ∈ Ω_dist, √((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε)) =
          (Ω_dist.card : ℝ) * (√((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε)) := by simp
    have hsum_le : ∑ q ∈ Ω_dist, f q ≤
        (N : ℝ) ^ 4 * (√((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε)) :=
      (Finset.sum_le_sum hterm).trans
        (hconst.trans_le (mul_le_mul_of_nonneg_right hcard (by positivity)))
    calc (t ^ 2 / (N : ℝ) ^ 4) * ∑ q ∈ Ω_dist, f q
        ≤ (t ^ 2 / (N : ℝ) ^ 4) *
            ((N : ℝ) ^ 4 * (√((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (N : ℝ) ^ 4) *
            ((N : ℝ) ^ 4 * (√((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε))) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2_le1 (by positivity))
              (by positivity)
      _ = √((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε) := by field_simp [hNpos.ne']
  rw [hsum_Ω, hpart, mul_add, mul_add]
  have hsum_num : (656 + 1968 * √(C_2 + 1) + √((C_4 + 1) * (6527577000 * Cb))) /
      (N : ℝ) ^ (1 + ε) =
      656 / (N : ℝ) ^ (1 + ε) + (1968 * √(C_2 + 1)) / (N : ℝ) ^ (1 + ε) +
        √((C_4 + 1) * (6527577000 * Cb)) / (N : ℝ) ^ (1 + ε) := by ring
  linarith [hpartA, hpartB, hpartC]

/-- High-temperature mixed-moment contraction bound: for $0 \le t < \log 2$ and distinct sites
$i \ne j$,
$$\mathbb{E}\Bigl[\Bigl(\frac{1}{N} \sum_{l \neq i, j} m_l m_{lj}\Bigr)^2\Bigr]
  \le \frac{C}{N^{1 + \varepsilon}}.$$ -/
theorem skMag_mul_skTwoPt_avg_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ (Finset.univ.erase i).erase j,
          skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ l j) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₁, hε₁, htap⟩ := exists_eps_forall_skTwoPt_sub_linear_cavity_sq_integral_le ht0 ht1
  obtain ⟨ε₂, hε₂, hrem⟩ := skTwoPt_sub_removed_sq_integral_le ht0 ht1
  obtain ⟨ε₃, hε₃, h4⟩ := skTwoPt_pow_four_integral_rpow_le ht0 ht1
  obtain ⟨C_2, hC2, h2⟩ := skTwoPt_sq_integral_uniform_le
  obtain ⟨C_3, hC3, h3⟩ := skThreePt_sq_integral_le ht0 ht1
  obtain ⟨C_d, hCd, hd⟩ := skDelta_skMag_sq_integral_le ht0 ht1
  let ε₀ : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (ε₃ / 4) (1 / 2))
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have h2ε1 : 2 * ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨by linarith [hε.1],
    by have := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _)); linarith⟩
  have h2ε2 : 2 * ε ∈ Set.Ioo (0 : ℝ) ε₂ := ⟨by linarith [hε.1],
    by have := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _)); linarith⟩
  have h4ε3 : 4 * ε ∈ Set.Ioo (0 : ℝ) ε₃ := ⟨by linarith [hε.1],
    by have := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _)); linarith⟩
  have hε_half : ε ≤ 1 / 2 := le_trans hε.2.le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C_tap, hCtap, hbd_tap⟩ := htap (2 * ε) h2ε1
  obtain ⟨C_rem, hCrem, hbd_rem⟩ := hrem (2 * ε) h2ε2
  obtain ⟨C_4, hC4, hbd_4⟩ := h4 (4 * ε) h4ε3
  let C_base := max (max C_2 C_3) C_d
  let C_diag := C_2 + (2 / (1 - t)) * (24 + 3 * C_rem)
  let C_off := 656 + 1968 * √(C_2 + 1) + √((C_4 + 1) * (6527577000 * max C_base 1))
  let t' := (1 + t) / 2
  have ht_lt1 : t < 1 := lt_trans ht1 log_two_lt_one_tc
  have ht'_pos : 0 < t' := by dsimp [t']; linarith
  have ht'_lt1 : t' < 1 := by dsimp [t']; linarith
  let η₁ := (1 - t') / (2 * t')
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  let C := max 1 ((4 / (1 - t)) * ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N h τ i j hij ↦ ?_⟩
  have hN2 := two_le_of_ne_tc hij
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hzero (w : SKBond N → ℝ) :
        ((N : ℝ)⁻¹ * ∑ l ∈ (Finset.univ.erase i).erase j,
          skMag (skUnif 0 w) h ∅ ∅ τ l * skTwoPt (skUnif 0 w) h ∅ ∅ τ l j) ^ 2 = 0 := by
      have hm0 : skUnif 0 w = 0 := by ext a b; simp [skUnif, skScaledMatrix_def, skSymMatrix_def]
      rw [hm0]; have hsum0 : (∑ l ∈ (Finset.univ.erase i).erase j,
          skMag (0 : Fin N → Fin N → ℝ) h ∅ ∅ τ l *
            skTwoPt (0 : Fin N → Fin N → ℝ) h ∅ ∅ τ l j) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rw [skTwoPt_zero_of_ne h τ (Finset.ne_of_mem_erase hl), mul_zero]
      rw [hsum0, mul_zero, sq, zero_mul]
    simp_rw [hzero, integral_zero]
    exact div_nonneg (zero_le_one.trans (le_max_left _ _)) (by positivity)
  · let S : Finset (Fin N) := (Finset.univ.erase i).erase j
    let J : Finset (Fin N) := Finset.univ.erase j
    let X_N := ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S,
      skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l j) ^ 2 ∂skStdMeasure N
    let Y_N := ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
      ((1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
        ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) ^ 2 ∂skStdMeasure N
    let Z_N := ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
      (skTwoPt (skUnif t w) h ∅ ∅ τ j l - (1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
        ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) ^ 2 ∂skStdMeasure N
    have hrow_pdb (l : Fin N) : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦
        ∑ k ∈ J, g j k * skTwoPt g h ∅ {j} τ k l) :=
      polyDerivBounded_sum J fun k _ ↦
        (polyDerivBounded_entry j k).mul (polyDerivBounded_skTwoPt h ∅ {j} τ k l)
    have hlin_pdb (l : Fin N) : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦
        (1 - (skMag g h ∅ ∅ τ j) ^ 2) * ∑ k ∈ J, g j k * skTwoPt g h ∅ {j} τ k l) :=
      ((polyDerivBounded_const (c := (1 : ℝ))).sub (polyDerivBounded_skMag h ∅ ∅ τ j).sq).mul
        (hrow_pdb l)
    have hX_int : Integrable (fun w ↦ ((N : ℝ)⁻¹ * ∑ l ∈ S,
        skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l j) ^ 2) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        (((polyDerivBounded_sum S fun l _ ↦
          (polyDerivBounded_skMag h ∅ ∅ τ l).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ l j)).smul
          (N : ℝ)⁻¹).sq)
    have hY_int : Integrable (fun w ↦ ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
        ((1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
          ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) ^ 2) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        (((polyDerivBounded_sum S fun l _ ↦
          (polyDerivBounded_skMag h ∅ ∅ τ l).mul (hlin_pdb l)).smul (N : ℝ)⁻¹).sq)
    have hZ_int : Integrable (fun w ↦ ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
        (skTwoPt (skUnif t w) h ∅ ∅ τ j l - (1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
          ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) ^ 2) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        (((polyDerivBounded_sum S fun l _ ↦ (polyDerivBounded_skMag h ∅ ∅ τ l).mul
          ((polyDerivBounded_skTwoPt h ∅ ∅ τ j l).sub (hlin_pdb l))).smul (N : ℝ)⁻¹).sq)
    have hXY : X_N ≤ (1 + η₁) * Y_N + (1 + η₁⁻¹) * Z_N := by
      have him := integral_mono hX_int ((hY_int.const_mul (1 + η₁)).fun_add
        (hZ_int.const_mul (1 + η₁⁻¹))) fun w ↦ by
          have heq : (N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
              skTwoPt (skUnif t w) h ∅ ∅ τ l j =
              ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
                ((1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
                  ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) +
              ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
                (skTwoPt (skUnif t w) h ∅ ∅ τ j l - (1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
                  ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) := by
            rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [skTwoPt_symm (skUnif t w) h ∅ ∅ τ j l]; ring
          rw [heq]; exact young_sq_add_le hη₁ _ _
      rwa [integral_add (hY_int.const_mul (1 + η₁)) (hZ_int.const_mul (1 + η₁⁻¹)),
        integral_const_mul, integral_const_mul] at him
    have hZ_bd : Z_N ≤ C_tap / (N : ℝ) ^ (1 + ε) := by
      let d (l : Fin N) (w : SKBond N → ℝ) : ℝ :=
        skTwoPt (skUnif t w) h ∅ ∅ τ j l - (1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
          ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l
      have hd_int (l : Fin N) : Integrable (fun w ↦ (d l w) ^ 2) (skStdMeasure N) :=
        integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
          (((polyDerivBounded_skTwoPt h ∅ ∅ τ j l).sub (hlin_pdb l)).sq)
      have him := integral_mono hZ_int
        ((integrable_finsetSum S fun l _ ↦ hd_int l).const_mul ((N : ℝ)⁻¹ ^ 2 * (S.card : ℝ)))
        fun w ↦ by
          rw [mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans ?_) (sq_nonneg _)
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (Nat.cast_nonneg _)
          rw [mul_pow]
          have hm2 : (skMag (skUnif t w) h ∅ ∅ τ l) ^ 2 ≤ 1 := by
            have := abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ l); nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) hm2
      rw [integral_const_mul, integral_finsetSum S fun l _ ↦ hd_int l] at him
      have hcardS : (S.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
      have hsum_le : ∑ l ∈ S, ∫ w, (d l w) ^ 2 ∂skStdMeasure N ≤
          (S.card : ℝ) * (C_tap / (N : ℝ) ^ (1 + ε)) := by
        have hconst :
            ∑ _ ∈ S, C_tap / (N : ℝ) ^ (1 + ε) = (S.card : ℝ) * (C_tap / (N : ℝ) ^ (1 + ε)) := by
          simp
        refine (Finset.sum_le_sum fun l hl ↦ ?_).trans_eq hconst
        have hlj : j ≠ l := (Finset.ne_of_mem_erase hl).symm
        have hb := hbd_tap N h τ hlj
        have hexp : 1 + 2 * ε / 2 = 1 + ε := by ring
        rw [hexp] at hb; exact hb
      have hcoeff : (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * (S.card : ℝ) ≤ 1 := by
        calc (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * (S.card : ℝ)
            ≤ (N : ℝ)⁻¹ ^ 2 * (N : ℝ) * (N : ℝ) := by gcongr
          _ = 1 := by field_simp [hNpos.ne']
      calc Z_N ≤ (N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) *
            ((S.card : ℝ) * (C_tap / (N : ℝ) ^ (1 + ε))) := him.trans (by gcongr)
        _ = ((N : ℝ)⁻¹ ^ 2 * (S.card : ℝ) * (S.card : ℝ)) *
            (C_tap / (N : ℝ) ^ (1 + ε)) := by ring
        _ ≤ 1 * (C_tap / (N : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = C_tap / (N : ℝ) ^ (1 + ε) := one_mul _
    let W_N := ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
      ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2 ∂skStdMeasure N
    have hW_int : Integrable (fun w ↦ ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
        ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l) ^ 2) (skStdMeasure N) :=
      integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
        (((polyDerivBounded_sum S fun l _ ↦
          (polyDerivBounded_skMag h ∅ ∅ τ l).mul (hrow_pdb l)).smul (N : ℝ)⁻¹).sq)
    have hYW : Y_N ≤ W_N := integral_mono hY_int hW_int fun w ↦ by
      have hfac : ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
          ((1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
            ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l)) =
          (1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) *
            ((N : ℝ)⁻¹ * ∑ l ∈ S, skMag (skUnif t w) h ∅ ∅ τ l *
              ∑ k ∈ J, skUnif t w j k * skTwoPt (skUnif t w) h ∅ {j} τ k l) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hfac, mul_pow]
      have hvar : (1 - (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2) ^ 2 ≤ 1 := by
        have := abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ j)
        have hm2 : (skMag (skUnif t w) h ∅ ∅ τ j) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (skMag (skUnif t w) h ∅ ∅ τ j)]
      exact mul_le_of_le_one_left (sq_nonneg _) hvar
    have hbd_base : ContractionBaseBd N t h C_base :=
      ⟨fun A B τ' {a b} hab ↦
          (h2 N h (t := t) ⟨ht0, ht1⟩ (fun _ ↦ ⟨ht0, le_rfl⟩) A B hab τ').trans
            (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hNpos.le),
       fun A B τ' {a b c} hab hac hbc ↦
          (h3 N h (fun _ ↦ ⟨ht0, le_rfl⟩) A B hab hac hbc τ').trans
            (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hNpos.le),
       fun A B τ' {a b} hab haA haB ↦
          (hd N h (fun _ ↦ ⟨ht0, le_rfl⟩) A B hab haA haB τ').trans
            (div_le_div_of_nonneg_right (le_max_right _ _) hNpos.le)⟩
    have hdiag := skMag_mul_skTwoPt_diag_sum_le ht0 ht1 (hε_half.trans (by norm_num)) hCrem.le h τ
      hij
      (fun {k l} hkj hlj hkl ↦ by
        have hb := hbd_rem N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ hkj.symm hlj.symm hkl
          (Finset.notMem_empty j) (Finset.notMem_empty k) (Finset.notMem_empty l) τ
        simp only [Finset.insert_empty] at hb
        have hexp : 1 + 2 * ε / 2 = 1 + ε := by ring
        rw [hexp] at hb; exact hb)
      (fun {a b} hab ↦ h2 N h (t := t) ⟨ht0, ht1⟩ (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {j} hab τ)
    have hoff := skMag_mul_skTwoPt_offdiag_sum_le ht0 ht1 hε_half h τ hij hbd_base
      (fun {a b} hab ↦ h2 N h (t := t) ⟨ht0, ht1⟩ (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {j} hab τ)
      (fun {a b} hab ↦ by
        have hb := hbd_4 N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {j} hab τ
        have hexp : 1 + 4 * ε / 2 = 1 + 2 * ε := by ring
        rw [hexp] at hb; exact hb)
    have hW_bd : W_N ≤ t' * X_N + (C_diag + C_off) / (N : ℝ) ^ (1 + ε) := by
      have hibp := skMag_mul_skTwoPt_cavity_ibp_eq ht0 h τ hij
      rw [add_div]
      dsimp only [W_N, X_N, S, J, t', C_diag, C_off] at hibp hdiag hoff ⊢
      linarith
    have h1pη1 : (1 + η₁) * t' = (3 + t) / 4 := by
      dsimp [η₁, t']; field_simp [ht'_pos.ne']; ring
    have hX_rec : X_N ≤ ((3 + t) / 4) * X_N +
        ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap) / (N : ℝ) ^ (1 + ε) := by
      have h1 : X_N ≤ (1 + η₁) * (t' * X_N + (C_diag + C_off) / (N : ℝ) ^ (1 + ε)) +
          (1 + η₁⁻¹) * (C_tap / (N : ℝ) ^ (1 + ε)) := by
        nlinarith [hXY, hYW, hW_bd, hZ_bd, show (0 : ℝ) < 1 + η₁ by positivity,
          show (0 : ℝ) < 1 + η₁⁻¹ by positivity]
      calc X_N ≤ (1 + η₁) * (t' * X_N + (C_diag + C_off) / (N : ℝ) ^ (1 + ε)) +
            (1 + η₁⁻¹) * (C_tap / (N : ℝ) ^ (1 + ε)) := h1
        _ = ((1 + η₁) * t') * X_N +
            ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap) / (N : ℝ) ^ (1 + ε) := by ring
        _ = ((3 + t) / 4) * X_N +
            ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap) / (N : ℝ) ^ (1 + ε) := by
              rw [h1pη1]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hX_final : X_N ≤ ((4 / (1 - t)) * ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap)) /
        (N : ℝ) ^ (1 + ε) := by
      have hsub : ((1 - t) / 4) * X_N ≤
          ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap) / (N : ℝ) ^ (1 + ε) := by linarith
      calc X_N = (4 / (1 - t)) * (((1 - t) / 4) * X_N) := by field_simp [h1mt.ne']
        _ ≤ (4 / (1 - t)) * (((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap) /
              (N : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = ((4 / (1 - t)) * ((1 + η₁) * (C_diag + C_off) + (1 + η₁⁻¹) * C_tap)) /
              (N : ℝ) ^ (1 + ε) := by ring
    exact hX_final.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- High-temperature single-site cavity mixed-moment contraction bound: for $0 \le t < \log 2$
and distinct sites $i \ne j$,
$$\mathbb{E}\Bigl[\Bigl(\frac{1}{N} \sum_{l \neq i} m_l^{(i)} m_{lj}^{(i)}\Bigr)^2\Bigr]
  \le \frac{C}{N^{1 + \varepsilon}}.$$ -/
theorem skMag_mul_skTwoPt_cavity_avg_sq_integral_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
          skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l *
            skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j) ^ 2
          ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₁, hε₁, hmain⟩ := skMag_mul_skTwoPt_avg_sq_integral_le ht0 ht1
  obtain ⟨ε₂, hε₂, hrem⟩ := skMag_mul_skTwoPt_avg_sub_removed_sq_integral_le ht0 ht1
  refine ⟨min ε₁ (min (ε₂ / 2) 1), lt_min hε₁ (lt_min (by positivity) zero_lt_one), fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, hbd₁⟩ := hmain ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h2ε₂ : 2 * ε ∈ Set.Ioo (0 : ℝ) ε₂ := ⟨by linarith [hε.1],
    by have := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _)); linarith⟩
  obtain ⟨C₂, hC₂, hbd₂⟩ := hrem (2 * ε) h2ε₂
  have hε1 : ε ≤ 1 := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨2 * C₁ + 4 * C₂ + 16, by positivity, fun N h τ i j hij ↦ ?_⟩
  let S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  let f (w : SKBond N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ l ∈ S,
    skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l j
  let g₁ (w : SKBond N → ℝ) : ℝ := (N : ℝ)⁻¹ *
    (skMag (skUnif t w) h ∅ {i} τ j * skTwoPt (skUnif t w) h ∅ {i} τ j j)
  let g₂ (w : SKBond N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ l ∈ S,
    (skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j -
      skMag (skUnif t w) h ∅ ∅ τ l * skTwoPt (skUnif t w) h ∅ ∅ τ l j)
  have hf_int : Integrable (fun w ↦ (f w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
      (((polyDerivBounded_sum S fun l _ ↦
        (polyDerivBounded_skMag h ∅ ∅ τ l).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ l j)).smul
        (N : ℝ)⁻¹).sq)
  have hg1_int : Integrable (fun w ↦ (g₁ w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
      ((((polyDerivBounded_skMag h ∅ {i} τ j).mul (polyDerivBounded_skTwoPt h ∅ {i} τ j j)).smul
        (N : ℝ)⁻¹).sq)
  have hg2_int : Integrable (fun w ↦ (g₂ w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
      (((polyDerivBounded_sum S fun l _ ↦
        ((polyDerivBounded_skMag h ∅ {i} τ l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j)).sub
          ((polyDerivBounded_skMag h ∅ ∅ τ l).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ l j))).smul
        (N : ℝ)⁻¹).sq)
  have hlhs_int : Integrable (fun w ↦ ((N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
      skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2)
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
      (((polyDerivBounded_sum (Finset.univ.erase i) fun l _ ↦
        (polyDerivBounded_skMag h ∅ {i} τ l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j)).smul
        (N : ℝ)⁻¹).sq)
  have him := integral_mono hlhs_int
    (((hf_int.const_mul 2).fun_add (hg1_int.const_mul 4)).fun_add (hg2_int.const_mul 4)) fun w ↦ by
      have hsplit := Finset.add_sum_erase (Finset.univ.erase i)
        (fun l ↦ skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j) hj_mem
      have heq : (N : ℝ)⁻¹ * ∑ l ∈ Finset.univ.erase i,
          skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j =
          f w + (g₁ w + g₂ w) := by
        dsimp [f, g₁, g₂, S]; rw [← hsplit, Finset.sum_sub_distrib]; ring
      rw [heq]
      nlinarith [sq_nonneg (f w - (g₁ w + g₂ w)), sq_nonneg (g₁ w - g₂ w)]
  rw [integral_add ((hf_int.const_mul 2).fun_add (hg1_int.const_mul 4)) (hg2_int.const_mul 4),
    integral_add (hf_int.const_mul 2) (hg1_int.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul] at him
  have hg1_bd : ∫ w, (g₁ w) ^ 2 ∂skStdMeasure N ≤ 4 / (N : ℝ) ^ (1 + ε) := by
    have him1 := integral_mono hg1_int (integrable_const (4 / (N : ℝ) ^ 2)) fun w ↦ by
      dsimp [g₁]; rw [mul_pow, mul_pow]
      have ha := abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ {i} τ j)
      have hb := abs_le.mp (abs_skTwoPt_le (skUnif t w) h ∅ {i} τ j j)
      have h1 : (skMag (skUnif t w) h ∅ {i} τ j) ^ 2 ≤ 1 := by nlinarith
      have h2 : (skTwoPt (skUnif t w) h ∅ {i} τ j j) ^ 2 ≤ 4 := by nlinarith
      have hprod : (skMag (skUnif t w) h ∅ {i} τ j) ^ 2 *
          (skTwoPt (skUnif t w) h ∅ {i} τ j j) ^ 2 ≤ 4 := by
        nlinarith [sq_nonneg (skMag (skUnif t w) h ∅ {i} τ j)]
      calc (N : ℝ)⁻¹ ^ 2 * ((skMag (skUnif t w) h ∅ {i} τ j) ^ 2 *
            (skTwoPt (skUnif t w) h ∅ {i} τ j j) ^ 2)
          ≤ (N : ℝ)⁻¹ ^ 2 * 4 := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
        _ = 4 / (N : ℝ) ^ 2 := by ring
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul] at him1
    exact him1.trans (div_pow_two_le_div_rpow_tc hij hε1 (by norm_num))
  have hg2_bd : ∫ w, (g₂ w) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ) ^ (1 + ε) := by
    have hb := hbd₂ N h τ hij
    have hexp : 1 + 2 * ε / 2 = 1 + ε := by ring
    rw [hexp] at hb
    refine (integral_congr_ae (ae_of_all _ fun w ↦ ?_)).le.trans hb
    dsimp [g₂, S]; rw [← neg_sq]; congr 1
    rw [← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hf_bd : ∫ w, (f w) ^ 2 ∂skStdMeasure N ≤ C₁ / (N : ℝ) ^ (1 + ε) := hbd₁ N h τ hij
  have hcomb : 2 * (C₁ / (N : ℝ) ^ (1 + ε)) + 4 * (4 / (N : ℝ) ^ (1 + ε)) +
      4 * (C₂ / (N : ℝ) ^ (1 + ε)) = (2 * C₁ + 4 * C₂ + 16) / (N : ℝ) ^ (1 + ε) := by ring
  linarith [him, hf_bd, hg1_bd, hg2_bd]

end ContractionMainBounds

end Papers.arxiv_2102_10178
