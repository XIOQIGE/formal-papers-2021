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

public import Papers.arxiv_2102_10178.ConditionalIdentities
public import Papers.arxiv_2102_10178.GaussianSK
public import TauCeti.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Smoothness, Bond Derivatives, and Derivative Bounds for SK Observables

Calculus and differentiation infrastructure for finite-volume Sherrington–Kirkpatrick (SK)
Gibbs expectations, magnetizations, two-point and three-point correlation functions, and the
inverse hyperbolic tangent $\mathrm{artanh}(m_i^{[A, B]})$.

## Main declarations

- **Self-index three-point reductions & symmetrizer**:
  `Papers.arxiv_2102_10178.skThreePt_self_fst_snd`,
  `Papers.arxiv_2102_10178.skThreePt_self_fst_thd`,
  `Papers.arxiv_2102_10178.skThreePt_self_snd_thd`, `Papers.arxiv_2102_10178.skMag_eq_cond_add`,
  `Papers.arxiv_2102_10178.skSymmetrize`, `Papers.arxiv_2102_10178.skSymmetrize_symm`,
  `Papers.arxiv_2102_10178.skSymmetrize_eq_self`, `Papers.arxiv_2102_10178.abs_artanh_skMag_le`.
- **Global $C^\infty$ regularity**:
  `Papers.arxiv_2102_10178.contDiff_skSymmetrize`,
  `Papers.arxiv_2102_10178.contDiff_skBondUpdate`,
  `Papers.arxiv_2102_10178.contDiff_skExpect`, `Papers.arxiv_2102_10178.contDiff_skMag`,
  `Papers.arxiv_2102_10178.contDiff_skTwoPt`, `Papers.arxiv_2102_10178.contDiff_skThreePt`,
  `Papers.arxiv_2102_10178.contDiff_skDelta`, `Papers.arxiv_2102_10178.contDiff_skEps`,
  `Papers.arxiv_2102_10178.contDiff_artanh_skMag`.
- **Single-bond constancy and first/second derivatives**:
  `Papers.arxiv_2102_10178.skExpect_bondUpdate_of_mem_right`,
  `Papers.arxiv_2102_10178.skMag_bondUpdate_of_mem_right`,
  `Papers.arxiv_2102_10178.skTwoPt_bondUpdate_of_mem_right`,
  `Papers.arxiv_2102_10178.skThreePt_bondUpdate_of_mem_right`,
  `Papers.arxiv_2102_10178.hasDerivAt_skExpect_bondUpdate_active`,
  `Papers.arxiv_2102_10178.hasDerivAt_skMag_bondUpdate`,
  `Papers.arxiv_2102_10178.hasDerivAt_artanh_skMag_bondUpdate`,
  `Papers.arxiv_2102_10178.hasDerivAt_skMag_bondUpdate_cond`,
  `Papers.arxiv_2102_10178.hasDerivAt_skTwoPt_bondUpdate_cond`,
  `Papers.arxiv_2102_10178.hasDerivAt_skThreePt_bondUpdate_cond`,
  `Papers.arxiv_2102_10178.deriv_deriv_artanh_skMag_bondUpdate`,
  `Papers.arxiv_2102_10178.deriv_deriv_skMag_bondUpdate_cond`,
  `Papers.arxiv_2102_10178.deriv_deriv_skTwoPt_bondUpdate_cond`,
  `Papers.arxiv_2102_10178.hasDerivAt_skTwoPt_bondUpdate_self`,
  `Papers.arxiv_2102_10178.deriv_deriv_skMag_bondUpdate_pair`,
  `Papers.arxiv_2102_10178.hasDerivAt_skTwoPt_bondUpdate_uncond`,
  `Papers.arxiv_2102_10178.hasDerivAt_skTwoPt_bondUpdate_of_ne_pair`.

## Source correspondence

In `main.tex`:
- Section 3 (`eq:dynid`, `lm:L2bndmij`, `lm:L2bndmijk`): `hasDerivAt_skMag_bondUpdate_cond`,
  `deriv_deriv_skMag_bondUpdate_cond`, `hasDerivAt_skTwoPt_bondUpdate_cond`,
  `deriv_deriv_skTwoPt_bondUpdate_cond`.
- Section 4 (`lm:hTAP1`): `hasDerivAt_artanh_skMag_bondUpdate`,
  `deriv_deriv_artanh_skMag_bondUpdate`, `abs_artanh_skMag_le`.
- Sections 5–6 (`eq:TAP1pf2`, `eq:TAPpf2`): `hasDerivAt_skMag_bondUpdate`,
  `hasDerivAt_skTwoPt_bondUpdate_uncond`, `hasDerivAt_skTwoPt_bondUpdate_of_ne_pair`,
  `deriv_deriv_skMag_bondUpdate_pair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory Finset MeasureTheory

section ThreePtAndSymmetrize

/-- Self-index reduction in the first two coordinates of the three-point correlation:
$m_{jjk}^{[A, B]} = -2 m_j^{[A, B]} m_{jk}^{[A, B]}$. -/
theorem skThreePt_self_fst_snd {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (j k : Fin N) :
    skThreePt g h A B τ j j k =
      -2 * skMag g h A B τ j * skTwoPt g h A B τ j k := by
  let mj := skMag g h A B τ j
  let mk := skMag g h A B τ k
  have hexp :
      (fun σ : Fin N → Bool ↦
        (isingSpin (σ j) - mj) * (isingSpin (σ j) - mj) * (isingSpin (σ k) - mk)) =
      fun σ ↦
        (1 - mj ^ 2) * (isingSpin (σ k) - mk) -
          2 * mj * ((isingSpin (σ j) - mj) * (isingSpin (σ k) - mk)) := by
    ext σ
    have hsq : isingSpin (σ j) * isingSpin (σ j) = 1 := by rw [← sq, isingSpin_sq]
    linear_combination (isingSpin (σ k) - mk) * hsq
  rw [skThreePt_def]
  change skExpect g h A B τ (fun σ ↦
    (isingSpin (σ j) - mj) * (isingSpin (σ j) - mj) * (isingSpin (σ k) - mk)) = _
  rw [hexp, skExpect_sub, skExpect_smul, skExpect_smul, skExpect_sub, skExpect_const,
    ← skMag_def, ← skTwoPt_eq_centered]
  change (1 - mj ^ 2) * (mk - mk) - 2 * mj * skTwoPt g h A B τ j k = _
  ring

/-- Self-index reduction in the first and third coordinates of the three-point correlation:
$m_{jkj}^{[A, B]} = -2 m_j^{[A, B]} m_{jk}^{[A, B]}$. -/
theorem skThreePt_self_fst_thd {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (j k : Fin N) :
    skThreePt g h A B τ j k j =
      -2 * skMag g h A B τ j * skTwoPt g h A B τ j k := by
  rw [skThreePt_symm_snd_thd, skThreePt_self_fst_snd]

/-- Self-index reduction in the last two coordinates of the three-point correlation:
$m_{jkk}^{[A, B]} = -2 m_k^{[A, B]} m_{jk}^{[A, B]}$. -/
theorem skThreePt_self_snd_thd {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (j k : Fin N) :
    skThreePt g h A B τ j k k =
      -2 * skMag g h A B τ k * skTwoPt g h A B τ j k := by
  rw [skThreePt_symm_fst_snd, skThreePt_self_fst_thd, skTwoPt_symm]

/-- Conditioning identity decomposing a magnetization into its antisymmetric and symmetric parts
over $\sigma_i = \pm 1$:
$m_k^{[A, B]} = m_i^{[A, B]}\, \delta_i m_k^{[A \cup \{i\}, B]} +
\varepsilon_i m_k^{[A \cup \{i\}, B]}$. -/
theorem skMag_eq_cond_add {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (k : Fin N) :
    skMag g h A B τ k =
      skMag g h A B τ i * skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' k) τ +
        skEps i (fun τ' ↦ skMag g h (insert i A) B τ' k) τ := by
  rw [skMag_def, skExpect_eq_cond_avg hsym h hiA hiB τ (fun σ ↦ isingSpin (σ k)),
    ← skMag_def, ← skMag_def, skDelta_def, skEps_def]
  ring

/-- Symmetrization of an $N \times N$ real coupling matrix:
`(skSymmetrize g) a b = (g a b + g b a) / 2`.
Leaves symmetric coupling matrices (`skScaledMatrix`, `skRowScaledMatrix`, `skSymMatrix`)
invariant while ensuring symmetry everywhere on `Fin N → Fin N → ℝ`. -/
noncomputable def skSymmetrize {N : ℕ} (g : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun a b ↦ (1 / 2 : ℝ) * (g a b + g b a)

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skSymmetrize`. -/
theorem skSymmetrize_def {N : ℕ} (g : Fin N → Fin N → ℝ) (a b : Fin N) :
    skSymmetrize g a b = (1 / 2 : ℝ) * (g a b + g b a) := rfl

/-- `skSymmetrize g` is symmetric for every `g`. -/
theorem skSymmetrize_symm {N : ℕ} (g : Fin N → Fin N → ℝ) (a b : Fin N) :
    skSymmetrize g b a = skSymmetrize g a b := by
  simp only [skSymmetrize_def, add_comm]

/-- `skSymmetrize g` equals `g` whenever `g` is already symmetric. -/
theorem skSymmetrize_eq_self {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) :
    skSymmetrize g = g := by
  ext a b; simp only [skSymmetrize_def, hsym a b]; ring

/-- Additivity of `skSymmetrize`. -/
theorem skSymmetrize_add {N : ℕ} (g₁ g₂ : Fin N → Fin N → ℝ) :
    skSymmetrize (g₁ + g₂) = skSymmetrize g₁ + skSymmetrize g₂ := by
  ext a b; simp only [skSymmetrize_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `skSymmetrize`. -/
theorem skSymmetrize_smul {N : ℕ} (c : ℝ) (g : Fin N → Fin N → ℝ) :
    skSymmetrize (c • g) = c • skSymmetrize g := by
  ext a b; simp only [skSymmetrize_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Entrywise sup-norm nonexpansiveness of `skSymmetrize`: `‖skSymmetrize g‖ ≤ ‖g‖`. -/
theorem norm_skSymmetrize_le {N : ℕ} (g : Fin N → Fin N → ℝ) :
    ‖skSymmetrize g‖ ≤ ‖g‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun a ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun b ↦ ?_
  rw [Real.norm_eq_abs, skSymmetrize_def, abs_mul, abs_of_nonneg (by positivity)]
  have ha : |g a b| ≤ ‖g‖ :=
    (norm_le_pi_norm (g a) b).trans (norm_le_pi_norm g a)
  have hb : |g b a| ≤ ‖g‖ :=
    (norm_le_pi_norm (g b) a).trans (norm_le_pi_norm g b)
  linarith [abs_add_le (g a b) (g b a)]

/-- Additivity in the coupling matrix of `skReducedHam`. -/
theorem skReducedHam_add_right {N : ℕ} (g₁ g₂ : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (σ : Fin N → Bool) :
    skReducedHam (g₁ + g₂) h A B σ =
      skReducedHam g₁ h A B σ + skReducedHam g₂ 0 A B σ := by
  simp only [skReducedHam_def, Pi.add_apply]
  have h1 :
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
        then (g₁ i j + g₂ i j) * isingSpin (σ i) * isingSpin (σ j) else 0) =
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
        then g₁ i j * isingSpin (σ i) * isingSpin (σ j) else 0) +
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
        then g₂ i j * isingSpin (σ i) * isingSpin (σ j) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2 :
      (∑ i : Fin N,
        if i ∉ A ∪ B then (h + ∑ j ∈ A, (g₁ i j + g₂ i j) * isingSpin (σ j)) * isingSpin (σ i)
        else 0) =
      (∑ i : Fin N,
        if i ∉ A ∪ B then (h + ∑ j ∈ A, g₁ i j * isingSpin (σ j)) * isingSpin (σ i) else 0) +
      (∑ i : Fin N,
        if i ∉ A ∪ B then (0 + ∑ j ∈ A, g₂ i j * isingSpin (σ j)) * isingSpin (σ i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∉ A ∪ B
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
      simp_rw [add_mul, Finset.sum_add_distrib]
      ring
    · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, add_zero]
  rw [h1, h2]; ring

/-- Homogeneity of `skReducedHam` at zero external field. -/
theorem skReducedHam_smul_zero {N : ℕ} (c : ℝ) (g : Fin N → Fin N → ℝ)
    (A B : Finset (Fin N)) (σ : Fin N → Bool) :
    skReducedHam (c • g) 0 A B σ = c * skReducedHam g 0 A B σ := by
  simp only [skReducedHam_def, Pi.smul_apply, smul_eq_mul, zero_add]
  have h1 :
      (∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
        then (c * g i j) * isingSpin (σ i) * isingSpin (σ j) else 0) =
      c * ∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
        then g i j * isingSpin (σ i) * isingSpin (σ j) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2 :
      (∑ i : Fin N,
        if i ∉ A ∪ B then (∑ j ∈ A, (c * g i j) * isingSpin (σ j)) * isingSpin (σ i) else 0) =
      c * ∑ i : Fin N,
        if i ∉ A ∪ B then (∑ j ∈ A, g i j * isingSpin (σ j)) * isingSpin (σ i) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∉ A ∪ B
    · rw [ite_eq_left hi, ite_eq_left hi]
      calc (∑ j ∈ A, c * g i j * isingSpin (σ j)) * isingSpin (σ i)
          = (∑ j ∈ A, c * (g i j * isingSpin (σ j))) * isingSpin (σ i) := by
            simp_rw [mul_assoc]
        _ = c * (∑ j ∈ A, g i j * isingSpin (σ j)) * isingSpin (σ i) := by
            rw [← Finset.mul_sum]
        _ = c * ((∑ j ∈ A, g i j * isingSpin (σ j)) * isingSpin (σ i)) := by ring
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
  rw [h1, h2, mul_add]

/-- Uniform entrywise sup-norm bound on the reduced Hamiltonian:
$|H_N^{[A, B]}(\sigma)| \le N |h| + 2 N^2 \|g\|$. -/
theorem abs_skReducedHam_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (σ : Fin N → Bool) :
    |skReducedHam g h A B σ| ≤ (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖g‖ := by
  have hg_entry (a b : Fin N) : |g a b| ≤ ‖g‖ :=
    (norm_le_pi_norm (g a) b).trans (norm_le_pi_norm g a)
  have hq :
      |∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B then g i j * isingSpin (σ i) * isingSpin (σ j)
        else 0| ≤ (N : ℝ) ^ 2 * ‖g‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |∑ j : Fin N, if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
            then g i j * isingSpin (σ i) * isingSpin (σ j) else 0|
        ≤ ∑ i : Fin N, ∑ j : Fin N, |if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
            then g i j * isingSpin (σ i) * isingSpin (σ j) else 0| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ∑ _ : Fin N, ‖g‖ := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            split_ifs
            · rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
              exact hg_entry i j
            · rw [abs_zero]; exact norm_nonneg g
      _ = (N : ℝ) ^ 2 * ‖g‖ := by simp [sq, mul_assoc]
  have hl :
      |∑ i : Fin N,
        if i ∉ A ∪ B then (h + ∑ j ∈ A, g i j * isingSpin (σ j)) * isingSpin (σ i) else 0| ≤
      (N : ℝ) * (|h| + (N : ℝ) * ‖g‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin N, |if i ∉ A ∪ B
            then (h + ∑ j ∈ A, g i j * isingSpin (σ j)) * isingSpin (σ i) else 0|
        ≤ ∑ _ : Fin N, (|h| + (N : ℝ) * ‖g‖) := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : i ∉ A ∪ B
          · rw [ite_eq_left hi, abs_mul, abs_isingSpin, mul_one]
            refine (abs_add_le h _).trans (add_le_add le_rfl ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j ∈ A, |g i j * isingSpin (σ j)|
                ≤ ∑ _ ∈ A, ‖g‖ := Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul, abs_isingSpin, mul_one]; exact hg_entry i j
              _ = (A.card : ℝ) * ‖g‖ := by simp
              _ ≤ (N : ℝ) * ‖g‖ := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin N))
                  (norm_nonneg g)
          · rw [ite_eq_right hi, abs_zero]
            exact add_nonneg (abs_nonneg h) (mul_nonneg (Nat.cast_nonneg N) (norm_nonneg g))
      _ = (N : ℝ) * (|h| + (N : ℝ) * ‖g‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [skReducedHam_def]
  refine (abs_add_le _ _).trans ?_
  calc |∑ i : Fin N, ∑ j : Fin N,
        if i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B then g i j * isingSpin (σ i) * isingSpin (σ j)
        else 0| +
      |∑ i : Fin N,
        if i ∉ A ∪ B then (h + ∑ j ∈ A, g i j * isingSpin (σ j)) * isingSpin (σ i) else 0|
      ≤ (N : ℝ) ^ 2 * ‖g‖ + (N : ℝ) * (|h| + (N : ℝ) * ‖g‖) := add_le_add hq hl
    _ = (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖g‖ := by ring

private lemma sum_skConfigSet_insert_left_card {N : ℕ} {A B : Finset (Fin N)} {i : Fin N}
    (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool) :
    (skConfigSet (insert i A) B (Function.update τ i false)).card =
      (skConfigSet (insert i A) B (Function.update τ i true)).card := by
  classical
  refine Finset.card_bij (fun σ _ ↦ Function.update σ i true) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_skConfigSet] at hσ ⊢
    refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxA
      · simp
      · have hxi : x ≠ i := fun he ↦ hiA (he ▸ hxA)
        simpa [Function.update_of_ne hxi] using hσ.1 x (mem_insert_of_mem hxA)
    · have hxi : x ≠ i := fun he ↦ hiB (he ▸ hxB)
      rw [Function.update_of_ne hxi]
      exact hσ.2 x hxB hxA
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h1 := (mem_skConfigSet (insert i A) B _ _).mp hσ₁ |>.1 i (mem_insert_self i A)
    have h2 := (mem_skConfigSet (insert i A) B _ _).mp hσ₂ |>.1 i (mem_insert_self i A)
    simp only [Function.update_self] at h1 h2
    ext x
    by_cases hx : x = i
    · subst hx; exact h1.trans h2.symm
    · have hx' := congrFun heq x
      simpa [Function.update_of_ne hx] using hx'
  · intro σ hσ
    refine ⟨Function.update σ i false, ?_, ?_⟩
    · rw [mem_skConfigSet] at hσ ⊢
      refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxA
        · simp
        · have hxi : x ≠ i := fun he ↦ hiA (he ▸ hxA)
          simpa [Function.update_of_ne hxi] using hσ.1 x (mem_insert_of_mem hxA)
      · have hxi : x ≠ i := fun he ↦ hiB (he ▸ hxB)
        rw [Function.update_of_ne hxi]
        exact hσ.2 x hxB hxA
    · have ht := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
      simp only [Function.update_self] at ht
      ext x
      by_cases hx : x = i
      · subst hx; simp [ht]
      · simp [Function.update_of_ne hx]

/-- Uniform linear-in-`‖g‖` bound on $\mathrm{artanh}(m_i^{[A, B]}(\tau))$ for
$i \notin A \cup B$: $|\mathrm{artanh}(m_i^{[A, B]}(\tau))| \le N |h| + 2 N^2 \|g\|$.
Crucially avoids any exponential $(1 - m_i^2)^{-1}$ factor. -/
theorem abs_artanh_skMag_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool) :
    |Real.artanh (skMag g h A B τ i)| ≤ (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖g‖ := by
  let S₁ := skConfigSet (insert i A) B (Function.update τ i true)
  let S₂ := skConfigSet (insert i A) B (Function.update τ i false)
  let Z₁ := ∑ σ ∈ S₁, skWeight g h A B σ
  let Z₂ := ∑ σ ∈ S₂, skWeight g h A B σ
  let M : ℝ := (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖g‖
  have hS₁ne : S₁.Nonempty := skConfigSet_nonempty _ _ _
  have hcard_pos : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr hS₁ne.card_pos
  have hcard_eq : (S₂.card : ℝ) = S₁.card :=
    congrArg Nat.cast (sum_skConfigSet_insert_left_card hiA hiB τ)
  have hw_lo (σ : Fin N → Bool) : Real.exp (-M) ≤ skWeight g h A B σ := by
    rw [skWeight_def, Real.exp_le_exp]
    exact (abs_le.mp (abs_skReducedHam_le g h A B σ)).1
  have hw_hi (σ : Fin N → Bool) : skWeight g h A B σ ≤ Real.exp M := by
    rw [skWeight_def, Real.exp_le_exp]
    exact (abs_le.mp (abs_skReducedHam_le g h A B σ)).2
  have hZ₁_lo : (S₁.card : ℝ) * Real.exp (-M) ≤ Z₁ := by
    calc (S₁.card : ℝ) * Real.exp (-M)
        = ∑ _ ∈ S₁, Real.exp (-M) := by simp
      _ ≤ Z₁ := Finset.sum_le_sum fun σ _ ↦ hw_lo σ
  have hZ₁_hi : Z₁ ≤ (S₁.card : ℝ) * Real.exp M := by
    calc Z₁ ≤ ∑ _ ∈ S₁, Real.exp M := Finset.sum_le_sum fun σ _ ↦ hw_hi σ
      _ = (S₁.card : ℝ) * Real.exp M := by simp
  have hZ₂_lo : (S₁.card : ℝ) * Real.exp (-M) ≤ Z₂ := by
    rw [← hcard_eq]
    calc (S₂.card : ℝ) * Real.exp (-M)
        = ∑ _ ∈ S₂, Real.exp (-M) := by simp
      _ ≤ Z₂ := Finset.sum_le_sum fun σ _ ↦ hw_lo σ
  have hZ₂_hi : Z₂ ≤ (S₁.card : ℝ) * Real.exp M := by
    rw [← hcard_eq]
    calc Z₂ ≤ ∑ _ ∈ S₂, Real.exp M := Finset.sum_le_sum fun σ _ ↦ hw_hi σ
      _ = (S₂.card : ℝ) * Real.exp M := by simp
  have hZ₁pos : 0 < Z₁ := lt_of_lt_of_le (mul_pos hcard_pos (Real.exp_pos _)) hZ₁_lo
  have hZ₂pos : 0 < Z₂ := lt_of_lt_of_le (mul_pos hcard_pos (Real.exp_pos _)) hZ₂_lo
  have hpart : skPartition g h A B τ = Z₁ + Z₂ := by
    rw [skPartition_def, sum_skConfigSet_insert_left hiA hiB τ]
  have hnum : (∑ σ ∈ skConfigSet A B τ, skWeight g h A B σ * isingSpin (σ i)) = Z₁ - Z₂ := by
    rw [sum_skConfigSet_insert_left hiA hiB τ]
    have h1 : (∑ σ ∈ S₁, skWeight g h A B σ * isingSpin (σ i)) = Z₁ :=
      Finset.sum_congr rfl fun σ hσ ↦ by
        have ht := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
        simp only [Function.update_self] at ht
        rw [ht, isingSpin_true, mul_one]
    have h2 : (∑ σ ∈ S₂, skWeight g h A B σ * isingSpin (σ i)) = -Z₂ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ hσ ↦ by
        have hf := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
        simp only [Function.update_self] at hf
        rw [hf, isingSpin_false, mul_neg_one]
    rw [h1, h2, sub_eq_add_neg]
  have hmag_eq : skMag g h A B τ i = (Z₁ - Z₂) / (Z₁ + Z₂) := by
    rw [skMag_def, skExpect_def, hnum, hpart]
  have hratio :
      (1 + skMag g h A B τ i) / (1 - skMag g h A B τ i) = Z₁ / Z₂ := by
    rw [hmag_eq]
    have hZpos : 0 < Z₁ + Z₂ := add_pos hZ₁pos hZ₂pos
    field_simp [hZpos.ne', hZ₂pos.ne']
    ring
  have hlt1 := abs_skMag_lt_one g h hiA hiB τ
  have hlog : Real.artanh (skMag g h A B τ i) = (1 / 2 : ℝ) * Real.log (Z₁ / Z₂) := by
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self (abs_lt.mp hlt1)), hratio, one_div]
  have hquot_hi : Z₁ / Z₂ ≤ Real.exp (2 * M) := by
    calc Z₁ / Z₂ ≤ ((S₁.card : ℝ) * Real.exp M) / ((S₁.card : ℝ) * Real.exp (-M)) :=
          div_le_div₀ (by positivity) hZ₁_hi (by positivity) hZ₂_lo
      _ = Real.exp (2 * M) := by
          rw [mul_div_mul_left _ _ hcard_pos.ne', ← Real.exp_sub]
          congr 1; ring
  have hquot_lo : Real.exp (-(2 * M)) ≤ Z₁ / Z₂ := by
    calc Real.exp (-(2 * M)) = ((S₁.card : ℝ) * Real.exp (-M)) / ((S₁.card : ℝ) * Real.exp M) := by
          rw [mul_div_mul_left _ _ hcard_pos.ne', ← Real.exp_sub]
          congr 1; ring
      _ ≤ Z₁ / Z₂ := div_le_div₀ (by positivity) hZ₁_lo (by positivity) hZ₂_hi
  have habs_log : |Real.log (Z₁ / Z₂)| ≤ 2 * M := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := Real.log_le_log (Real.exp_pos _) hquot_lo
      rwa [Real.log_exp] at this
    · have := Real.log_le_log (div_pos hZ₁pos hZ₂pos) hquot_hi
      rwa [Real.log_exp] at this
  rw [hlog, abs_mul, abs_of_nonneg (by positivity)]
  linarith

end ThreePtAndSymmetrize

section RegularityAndSymmetrize

private lemma contDiffOn_artanh {n : WithTop ℕ∞} :
    ContDiffOn ℝ n Real.artanh (Set.Ioo (-1 : ℝ) 1) := by
  have hlog : ContDiffOn ℝ n (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)))
      (Set.Ioo (-1 : ℝ) 1) := by
    refine contDiffOn_const.mul (ContDiffOn.log ?_ fun x hx ↦ ?_)
    · exact (contDiffOn_const.add contDiffOn_id).div (contDiffOn_const.sub contDiffOn_id)
        fun x hx ↦ (sub_pos.mpr hx.2).ne'
    · exact (div_pos (by linarith [hx.1]) (by linarith [hx.2])).ne'
  exact hlog.congr fun x hx ↦ by
    simpa [one_div] using Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)

/-- `skSymmetrize` is `C^∞` on `Fin N → Fin N → ℝ`. -/
@[fun_prop]
theorem contDiff_skSymmetrize {n : WithTop ℕ∞} (N : ℕ) :
    ContDiff ℝ n (skSymmetrize : (Fin N → Fin N → ℝ) → Fin N → Fin N → ℝ) :=
  contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) b).comp (contDiff_apply ℝ _ a) |>.add
      ((contDiff_apply ℝ (fun _ ↦ ℝ) a).comp (contDiff_apply ℝ _ b)))

/-- Updating a single bond `(i, k)` gives a `C^∞` map `ℝ → Fin N → Fin N → ℝ`. -/
@[fun_prop]
theorem contDiff_skBondUpdate {n : WithTop ℕ∞} {N : ℕ} (g : Fin N → Fin N → ℝ) (i k : Fin N) :
    ContDiff ℝ n (skBondUpdate g i k) := by
  refine contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun b ↦ ?_
  simp_rw [funext fun y ↦ skBondUpdate_def g i k y a b]
  split_ifs <;> [exact contDiff_id; exact contDiff_const]

/-- `skReducedHam · h A B σ` is `C^∞` as a function of `g : Fin N → Fin N → ℝ`. -/
@[fun_prop]
theorem contDiff_skReducedHam {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (σ : Fin N → Bool) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skReducedHam g h A B σ) := by
  simp_rw [funext fun g ↦ skReducedHam_def g h A B σ]
  refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add
    (ContDiff.sum fun i _ ↦ ?_)
  · by_cases hcond : i < j ∧ i ∉ A ∪ B ∧ j ∉ A ∪ B
    · simp_rw [ite_eq_left hcond]
      exact (((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp (contDiff_apply ℝ _ i)).mul
        contDiff_const).mul contDiff_const
    · simp_rw [ite_eq_right hcond]
      exact contDiff_const
  · by_cases hi : i ∉ A ∪ B
    · simp_rw [ite_eq_left hi]
      refine ContDiff.mul (ContDiff.add (contDiff_const (E := Fin N → Fin N → ℝ))
        (ContDiff.sum fun j _ ↦ ?_)) contDiff_const
      exact ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp (contDiff_apply ℝ _ i)).mul contDiff_const
    · simp_rw [ite_eq_right hi]
      exact contDiff_const

/-- `skWeight · h A B σ` is `C^∞` as a function of `g`. -/
@[fun_prop]
theorem contDiff_skWeight {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (σ : Fin N → Bool) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skWeight g h A B σ) := by
  simp_rw [funext fun g ↦ skWeight_def g h A B σ]
  exact (contDiff_skReducedHam h A B σ).exp

/-- `skPartition · h A B τ` is `C^∞` as a function of `g`. -/
@[fun_prop]
theorem contDiff_skPartition {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skPartition g h A B τ) := by
  simp_rw [funext fun g ↦ skPartition_def g h A B τ]
  exact ContDiff.sum fun σ _ ↦ contDiff_skWeight h A B σ

/-- `skExpect · h A B τ f` is `C^∞` as a function of `g`. -/
@[fun_prop]
theorem contDiff_skExpect {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skExpect g h A B τ f) := by
  simp_rw [funext fun g ↦ skExpect_def g h A B τ f]
  exact (ContDiff.sum fun σ _ ↦ (contDiff_skWeight h A B σ).mul contDiff_const).div
    (contDiff_skPartition h A B τ) fun g ↦ (skPartition_pos g h A B τ).ne'

/-- `skMag · h A B τ i` is `C^∞` as a function of `g`. -/
@[fun_prop]
theorem contDiff_skMag {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (i : Fin N) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skMag g h A B τ i) := by
  simp_rw [funext fun g ↦ skMag_def g h A B τ i]
  exact contDiff_skExpect h A B τ _

/-- `skTwoPt · h A B τ i j` is `C^∞` as a function of `g`. -/
@[fun_prop]
theorem contDiff_skTwoPt {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (i j : Fin N) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skTwoPt g h A B τ i j) := by
  simp_rw [funext fun g ↦ skTwoPt_def g h A B τ i j]
  exact (contDiff_skExpect h A B τ _).sub
    ((contDiff_skMag h A B τ i).mul (contDiff_skMag h A B τ j))

/-- `skThreePt · h A B τ i j k` is `C^∞` as a function of `g`. -/
@[fun_prop]
theorem contDiff_skThreePt {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (i j k : Fin N) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ skThreePt g h A B τ i j k) := by
  have hfn : (fun g : Fin N → Fin N → ℝ ↦ skThreePt g h A B τ i j k) = fun g ↦
      skExpect g h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k)) -
        skMag g h A B τ i * skTwoPt g h A B τ j k -
        skMag g h A B τ j * skTwoPt g h A B τ i k -
        skMag g h A B τ k * skTwoPt g h A B τ i j -
        skMag g h A B τ i * skMag g h A B τ j * skMag g h A B τ k := by
    ext g
    rw [skThreePt_def, skTwoPt_def, skTwoPt_def, skTwoPt_def]
    have hexp :
        (fun σ : Fin N → Bool ↦
          (isingSpin (σ i) - skMag g h A B τ i) *
          (isingSpin (σ j) - skMag g h A B τ j) *
          (isingSpin (σ k) - skMag g h A B τ k)) =
        fun σ ↦ isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k) -
          skMag g h A B τ i * (isingSpin (σ j) * isingSpin (σ k)) -
          skMag g h A B τ j * (isingSpin (σ i) * isingSpin (σ k)) -
          skMag g h A B τ k * (isingSpin (σ i) * isingSpin (σ j)) +
          skMag g h A B τ j * skMag g h A B τ k * isingSpin (σ i) +
          skMag g h A B τ i * skMag g h A B τ k * isingSpin (σ j) +
          skMag g h A B τ i * skMag g h A B τ j * isingSpin (σ k) -
          skMag g h A B τ i * skMag g h A B τ j * skMag g h A B τ k := by
      ext σ; ring
    rw [hexp, skExpect_sub, skExpect_add, skExpect_add, skExpect_add, skExpect_sub, skExpect_sub,
      skExpect_sub, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul,
      skExpect_smul, skExpect_const, ← skMag_def, ← skMag_def, ← skMag_def]
    ring
  rw [hfn]
  exact (((((contDiff_skExpect h A B τ _).sub
      ((contDiff_skMag h A B τ i).mul (contDiff_skTwoPt h A B τ j k))).sub
      ((contDiff_skMag h A B τ j).mul (contDiff_skTwoPt h A B τ i k))).sub
      ((contDiff_skMag h A B τ k).mul (contDiff_skTwoPt h A B τ i j))).sub
      (((contDiff_skMag h A B τ i).mul (contDiff_skMag h A B τ j)).mul
        (contDiff_skMag h A B τ k)))

/-- `skDelta` preserves `ContDiff`. -/
@[fun_prop]
theorem contDiff_skDelta {n : WithTop ℕ∞} {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin N) {F : E → (Fin N → Bool) → ℝ}
    (hF : ∀ τ', ContDiff ℝ n (fun x ↦ F x τ')) (τ : Fin N → Bool) :
    ContDiff ℝ n (fun x ↦ skDelta i (F x) τ) := by
  simp_rw [funext fun x ↦ skDelta_def i (F x) τ]
  exact contDiff_const.mul ((hF _).sub (hF _))

/-- `skEps` preserves `ContDiff`. -/
@[fun_prop]
theorem contDiff_skEps {n : WithTop ℕ∞} {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (i : Fin N) {F : E → (Fin N → Bool) → ℝ}
    (hF : ∀ τ', ContDiff ℝ n (fun x ↦ F x τ')) (τ : Fin N → Bool) :
    ContDiff ℝ n (fun x ↦ skEps i (F x) τ) := by
  simp_rw [funext fun x ↦ skEps_def i (F x) τ]
  exact contDiff_const.mul ((hF _).add (hF _))

/-- Globally `C^∞` composition `Real.artanh (skMag g h A B τ i)` for `i ∉ A ∪ B`. -/
theorem contDiff_artanh_skMag {n : WithTop ℕ∞} {N : ℕ} (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool) :
    ContDiff ℝ n (fun g : Fin N → Fin N → ℝ ↦ Real.artanh (skMag g h A B τ i)) :=
  contDiffOn_artanh.comp_contDiff (contDiff_skMag h A B τ i) fun g ↦
    Set.mem_Ioo.mpr (abs_lt.mp (abs_skMag_lt_one g h hiA hiB τ))

end RegularityAndSymmetrize

section LineAndBondDerivatives

private lemma hasDerivAt_skWeight_line {N : ℕ} (g v : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (σ : Fin N → Bool) (s : ℝ) :
    HasDerivAt (fun s' ↦ skWeight (g + s' • v) h A B σ)
      (skWeight (g + s • v) h A B σ * skReducedHam v 0 A B σ) s := by
  have hham (s' : ℝ) :
      skReducedHam (g + s' • v) h A B σ =
        skReducedHam g h A B σ + s' * skReducedHam v 0 A B σ := by
    rw [skReducedHam_add_right, skReducedHam_smul_zero]
  have hwt (s' : ℝ) :
      skWeight (g + s' • v) h A B σ =
        skWeight g h A B σ * Real.exp (s' * skReducedHam v 0 A B σ) := by
    rw [skWeight_def, hham s', Real.exp_add, ← skWeight_def]
  rw [funext hwt]
  refine (((hasDerivAt_id s).mul_const (skReducedHam v 0 A B σ)).exp.const_mul
    (skWeight g h A B σ)).congr_deriv ?_
  rw [hwt s]; simp only [id_eq, one_mul, mul_assoc]

/-- Directional derivative of `skExpect` along any affine line `s' ↦ g + s' • v`. -/
theorem hasDerivAt_skExpect_line {N : ℕ} (g v : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (s : ℝ) :
    HasDerivAt (fun s' ↦ skExpect (g + s' • v) h A B τ f)
      (skExpect (g + s • v) h A B τ (fun σ ↦ f σ * skReducedHam v 0 A B σ) -
        skExpect (g + s • v) h A B τ f *
          skExpect (g + s • v) h A B τ (fun σ ↦ skReducedHam v 0 A B σ)) s := by
  let L : (Fin N → Bool) → ℝ := fun σ ↦ skReducedHam v 0 A B σ
  have hnum :
      HasDerivAt (fun s' ↦ ∑ σ ∈ skConfigSet A B τ, skWeight (g + s' • v) h A B σ * f σ)
        (∑ σ ∈ skConfigSet A B τ, skWeight (g + s • v) h A B σ * L σ * f σ) s :=
    HasDerivAt.fun_sum fun σ _ ↦ (hasDerivAt_skWeight_line g v h A B σ s).mul_const (f σ)
  have hpart :
      HasDerivAt (fun s' ↦ skPartition (g + s' • v) h A B τ)
        (∑ σ ∈ skConfigSet A B τ, skWeight (g + s • v) h A B σ * L σ) s := by
    simp_rw [funext fun s' ↦ skPartition_def (g + s' • v) h A B τ]
    exact HasDerivAt.fun_sum fun σ _ ↦ hasDerivAt_skWeight_line g v h A B σ s
  have hZpos := skPartition_pos (g + s • v) h A B τ
  simp_rw [funext fun s' ↦ skExpect_def (g + s' • v) h A B τ f]
  refine (hnum.div hpart hZpos.ne').congr_deriv ?_
  rw [skExpect_def, skExpect_def, skExpect_def, skPartition_def]
  have hsum_comm :
      (∑ σ ∈ skConfigSet A B τ, skWeight (g + s • v) h A B σ * L σ * f σ) =
      ∑ σ ∈ skConfigSet A B τ, skWeight (g + s • v) h A B σ * (f σ * L σ) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_comm]
  dsimp only [L]
  field_simp [hZpos.ne']

/-- Constancy of `skExpect` when updating a bond touching removed spins `B \ A`. -/
theorem skExpect_bondUpdate_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hB : i ∈ B \ A ∨ k ∈ B \ A)
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (y : ℝ) :
    skExpect (skBondUpdate g i k y) h A B τ f = skExpect (skBondUpdate g i k 0) h A B τ f := by
  have hneg : ¬((i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨ (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B)) := by
    intro h0
    rcases hB with hi | hk
    · have hiB : i ∈ A ∪ B := mem_union_right A (mem_sdiff.mp hi).1
      have hiA : i ∉ A := (mem_sdiff.mp hi).2
      rcases h0 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 hiB
      · exact hiA h1
      · exact h2 hiB
    · have hkB : k ∈ A ∪ B := mem_union_right A (mem_sdiff.mp hk).1
      have hkA : k ∉ A := (mem_sdiff.mp hk).2
      rcases h0 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 hkB
      · exact h2 hkB
      · exact hkA h1
  have hham (σ : Fin N → Bool) :
      skReducedHam (skBondUpdate g i k y) h A B σ =
        skReducedHam (skBondUpdate g i k 0) h A B σ := by
    rw [skReducedHam_bondUpdate_eq_add g h hik y σ, ite_eq_right hneg, add_zero]
  simp only [skExpect_def, skPartition_def, skWeight_def, hham]

/-- Constancy of `skMag` under updating a bond touching `B \ A`. -/
theorem skMag_bondUpdate_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hB : i ∈ B \ A ∨ k ∈ B \ A)
    (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    skMag (skBondUpdate g i k y) h A B τ j = skMag (skBondUpdate g i k 0) h A B τ j := by
  rw [skMag_def, skMag_def, skExpect_bondUpdate_of_mem_right g h hik hB τ _ y]

/-- Constancy of `skTwoPt` under updating a bond touching `B \ A`. -/
theorem skTwoPt_bondUpdate_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hB : i ∈ B \ A ∨ k ∈ B \ A)
    (τ : Fin N → Bool) (j l : Fin N) (y : ℝ) :
    skTwoPt (skBondUpdate g i k y) h A B τ j l = skTwoPt (skBondUpdate g i k 0) h A B τ j l := by
  rw [skTwoPt_def, skTwoPt_def, skExpect_bondUpdate_of_mem_right g h hik hB τ _ y,
    skMag_bondUpdate_of_mem_right g h hik hB τ j y,
    skMag_bondUpdate_of_mem_right g h hik hB τ l y]

/-- Constancy of `skThreePt` under updating a bond touching `B \ A`. -/
theorem skThreePt_bondUpdate_of_mem_right {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hB : i ∈ B \ A ∨ k ∈ B \ A)
    (τ : Fin N → Bool) (j l m : Fin N) (y : ℝ) :
    skThreePt (skBondUpdate g i k y) h A B τ j l m =
      skThreePt (skBondUpdate g i k 0) h A B τ j l m := by
  rw [skThreePt_def, skThreePt_def,
    skMag_bondUpdate_of_mem_right g h hik hB τ j y,
    skMag_bondUpdate_of_mem_right g h hik hB τ l y,
    skMag_bondUpdate_of_mem_right g h hik hB τ m y,
    skExpect_bondUpdate_of_mem_right g h hik hB τ _ y]

/-- Constancy of `skExpect` when both bond endpoints are already conditioned in `A`. -/
theorem skExpect_bondUpdate_of_mem_left {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hiA : i ∈ A) (hkA : k ∈ A)
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (y : ℝ) :
    skExpect (skBondUpdate g i k y) h A B τ f = skExpect (skBondUpdate g i k 0) h A B τ f := by
  have hiAB : i ∈ A ∪ B := mem_union_left B hiA
  have hkAB : k ∈ A ∪ B := mem_union_left B hkA
  have hneg : ¬((i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨ (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B)) := by
    tauto
  have hham (σ : Fin N → Bool) :
      skReducedHam (skBondUpdate g i k y) h A B σ =
        skReducedHam (skBondUpdate g i k 0) h A B σ := by
    rw [skReducedHam_bondUpdate_eq_add g h hik y σ, ite_eq_right hneg, add_zero]
  simp only [skExpect_def, skPartition_def, skWeight_def, hham]

/-- Single-bond derivative of `skExpect` whenever bond `{i, k}` (`i ≠ k`) is active in `(A, B)`:
$(i, k \notin A \cup B)$, $(i \in A, k \notin A \cup B)$, or $(k \in A, i \notin A \cup B)$. -/
theorem hasDerivAt_skExpect_bondUpdate_active {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k)
    (hact : (i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨ (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B))
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (y : ℝ) :
    HasDerivAt (fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ f)
      (skExpect (skBondUpdate g i k y) h A B τ
          (fun σ ↦ f σ * isingSpin (σ i) * isingSpin (σ k)) -
        skExpect (skBondUpdate g i k y) h A B τ f *
          skExpect (skBondUpdate g i k y) h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ k)))
      y := by
  let g₀ := skBondUpdate g i k 0
  have hwt (y' : ℝ) (σ : Fin N → Bool) :
      skWeight (skBondUpdate g i k y') h A B σ =
        skWeight g₀ h A B σ * Real.exp (y' * (isingSpin (σ i) * isingSpin (σ k))) := by
    rw [skWeight_def, skReducedHam_bondUpdate_eq_add g h hik y' σ, ite_eq_left hact, mul_assoc,
      Real.exp_add, ← skWeight_def]
  have hwt_deriv (σ : Fin N → Bool) :
      HasDerivAt (fun y' ↦ skWeight (skBondUpdate g i k y') h A B σ)
        (skWeight (skBondUpdate g i k y) h A B σ * (isingSpin (σ i) * isingSpin (σ k))) y := by
    rw [funext fun y' ↦ hwt y' σ]
    refine (((hasDerivAt_id y).mul_const (isingSpin (σ i) * isingSpin (σ k))).exp.const_mul
      (skWeight g₀ h A B σ)).congr_deriv ?_
    rw [hwt y σ]; simp only [id_eq, one_mul, mul_assoc]
  have hnum :
      HasDerivAt (fun y' ↦ ∑ σ ∈ skConfigSet A B τ, skWeight (skBondUpdate g i k y') h A B σ * f σ)
        (∑ σ ∈ skConfigSet A B τ,
          skWeight (skBondUpdate g i k y) h A B σ * (isingSpin (σ i) * isingSpin (σ k)) * f σ)
        y :=
    HasDerivAt.fun_sum fun σ _ ↦ (hwt_deriv σ).mul_const (f σ)
  have hpart :
      HasDerivAt (fun y' ↦ skPartition (skBondUpdate g i k y') h A B τ)
        (∑ σ ∈ skConfigSet A B τ,
          skWeight (skBondUpdate g i k y) h A B σ * (isingSpin (σ i) * isingSpin (σ k))) y := by
    simp_rw [funext fun y' ↦ skPartition_def (skBondUpdate g i k y') h A B τ]
    exact HasDerivAt.fun_sum fun σ _ ↦ hwt_deriv σ
  have hZpos := skPartition_pos (skBondUpdate g i k y) h A B τ
  simp_rw [funext fun y' ↦ skExpect_def (skBondUpdate g i k y') h A B τ f]
  refine (hnum.div hpart hZpos.ne').congr_deriv ?_
  rw [skExpect_def, skExpect_def, skExpect_def, skPartition_def]
  have hcomm :
      (∑ σ ∈ skConfigSet A B τ,
        skWeight (skBondUpdate g i k y) h A B σ * (isingSpin (σ i) * isingSpin (σ k)) * f σ) =
      ∑ σ ∈ skConfigSet A B τ,
        skWeight (skBondUpdate g i k y) h A B σ * (f σ * isingSpin (σ i) * isingSpin (σ k)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm]
  field_simp [hZpos.ne']

/-- Unconditioned single-bond derivative of any magnetization (`eq:TAP1pf2` first formula):
for $i, k \notin A \cup B$ with $i \neq k$ and any site $a$,
$$\partial_{ik} m_a^{[A, B]} = m_i^{[A, B]} m_{ka}^{[A, B]} + m_k^{[A, B]} m_{ia}^{[A, B]} +
m_{ika}^{[A, B]}.$$ -/
theorem hasDerivAt_skMag_bondUpdate {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k)
    (hiAB : i ∉ A ∪ B) (hkAB : k ∉ A ∪ B) (τ : Fin N → Bool) (a : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ a)
      (skMag (skBondUpdate g i k y) h A B τ i * skTwoPt (skBondUpdate g i k y) h A B τ k a +
        skMag (skBondUpdate g i k y) h A B τ k * skTwoPt (skBondUpdate g i k y) h A B τ i a +
        skThreePt (skBondUpdate g i k y) h A B τ i k a) y := by
  let gy := skBondUpdate g i k y
  have hd := hasDerivAt_skExpect_bondUpdate_active g h hik (Or.inl ⟨hiAB, hkAB⟩) τ
    (fun σ ↦ isingSpin (σ a)) y
  simp_rw [← funext fun y' ↦ skMag_def (skBondUpdate g i k y') h A B τ a] at hd
  refine hd.congr_deriv ?_
  rw [skThreePt_def]
  let mi := skMag gy h A B τ i
  let mk := skMag gy h A B τ k
  let ma := skMag gy h A B τ a
  have hexp :
      (fun σ : Fin N → Bool ↦
        (isingSpin (σ i) - mi) * (isingSpin (σ k) - mk) * (isingSpin (σ a) - ma)) =
      fun σ ↦
        isingSpin (σ a) * isingSpin (σ i) * isingSpin (σ k) -
          ma * (isingSpin (σ i) * isingSpin (σ k)) -
          mi * (isingSpin (σ k) * isingSpin (σ a)) -
          mk * (isingSpin (σ i) * isingSpin (σ a)) +
          (mi * mk) * isingSpin (σ a) + (mi * ma) * isingSpin (σ k) +
          (mk * ma) * isingSpin (σ i) - mi * mk * ma := by
    ext σ; ring
  change skExpect gy h A B τ (fun σ ↦ isingSpin (σ a) * isingSpin (σ i) * isingSpin (σ k)) -
      skExpect gy h A B τ (fun σ ↦ isingSpin (σ a)) *
        skExpect gy h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ k)) =
    mi * skTwoPt gy h A B τ k a + mk * skTwoPt gy h A B τ i a +
      skExpect gy h A B τ (fun σ ↦
        (isingSpin (σ i) - mi) * (isingSpin (σ k) - mk) * (isingSpin (σ a) - ma))
  rw [hexp, skExpect_sub, skExpect_add, skExpect_add, skExpect_add, skExpect_sub, skExpect_sub,
    skExpect_sub, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul,
    skExpect_smul, skExpect_const, ← skMag_def, ← skMag_def, ← skMag_def,
    skTwoPt_def, skTwoPt_def]
  change _ = mi * (_ - mk * ma) + mk * (_ - mi * ma) + _
  ring

/-- Single-bond derivative of $m_i^{[A, B]}$ in direction $(i, k)$
($i, k \notin A \cup B$, $i \neq k$) for symmetric `g`:
$\partial_{ik} m_i^{[A, B]} = (1 - (m_i^{[A, B]})^2)\, \varepsilon_i m_k^{[A \cup \{i\}, B]}$. -/
theorem hasDerivAt_skMag_bondUpdate_self {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i k : Fin N}
    (hik : i ≠ k) (hiA : i ∉ A) (hiB : i ∉ B) (hkA : k ∉ A) (hkB : k ∉ B)
    (τ : Fin N → Bool) (y : ℝ) :
    HasDerivAt (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ i)
      ((1 - (skMag (skBondUpdate g i k y) h A B τ i) ^ 2) *
        skEps i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' k) τ) y := by
  have hiAB : i ∉ A ∪ B := by simp [hiA, hiB]
  have hkAB : k ∉ A ∪ B := by simp [hkA, hkB]
  have hsym_y : ∀ a b, skBondUpdate g i k y b a = skBondUpdate g i k y a b :=
    skBondUpdate_symm hsym i k y
  refine (hasDerivAt_skMag_bondUpdate g h hik hiAB hkAB τ i y).congr_deriv ?_
  rw [skTwoPt_self, skTwoPt_symm _ _ _ _ _ i k,
    skThreePt_self_fst_thd _ _ _ _ _ i k,
    skTwoPt_eq_var_mul_delta hsym_y h hiA hiB τ k,
    skMag_eq_cond_add hsym_y h hiA hiB τ k]
  ring

/-- Exact single-bond derivative of $\mathrm{artanh}(m_i^{[A, B]})$ for symmetric `g` and
$i, k \notin A \cup B$ with $i \neq k$:
$$\partial_{ik} \mathrm{artanh}(m_i^{[A, B]}) = \varepsilon_i m_k^{[A \cup \{i\}, B]}.$$ -/
theorem hasDerivAt_artanh_skMag_bondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i k : Fin N}
    (hik : i ≠ k) (hiA : i ∉ A) (hiB : i ∉ B) (hkA : k ∉ A) (hkB : k ∉ B)
    (τ : Fin N → Bool) (y : ℝ) :
    HasDerivAt (fun y' ↦ Real.artanh (skMag (skBondUpdate g i k y') h A B τ i))
      (skEps i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' k) τ) y := by
  have hlt1 := abs_skMag_lt_one (skBondUpdate g i k y) h hiA hiB τ
  have hne : 1 - (skMag (skBondUpdate g i k y) h A B τ i) ^ 2 ≠ 0 := by
    have := abs_lt.mp hlt1
    nlinarith
  have hd := (hasDerivAt_skMag_bondUpdate_self hsym h hik hiA hiB hkA hkB τ y).artanh
    (Set.mem_Ioo.mpr (abs_lt.mp hlt1))
  refine hd.congr_deriv ?_
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma skExpect_spin_mul_spin_of_mem {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∈ A) (τ : Fin N → Bool) (k : Fin N) :
    skExpect g h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ k)) =
      isingSpin (τ i) * skMag g h A B τ k := by
  rw [skMag_def, ← skExpect_smul]
  exact skExpect_congr_fun g h A B τ fun σ hσ ↦ by
    rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]

/-- Conditioned single-bond derivative of $m_j^{[A, B]}$ when $i \in A$ and $k \notin A \cup B$:
$$\partial_{ik} m_j^{[A, B]}(\tau) = \tau_i\, m_{jk}^{[A, B]}(\tau).$$ -/
theorem hasDerivAt_skMag_bondUpdate_cond {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hiA : i ∈ A) (hkAB : k ∉ A ∪ B)
    (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ j)
      (isingSpin (τ i) * skTwoPt (skBondUpdate g i k y) h A B τ j k) y := by
  let gy := skBondUpdate g i k y
  have hd := hasDerivAt_skExpect_bondUpdate_active g h hik (Or.inr (Or.inl ⟨hiA, hkAB⟩)) τ
    (fun σ ↦ isingSpin (σ j)) y
  simp_rw [← funext fun y' ↦ skMag_def (skBondUpdate g i k y') h A B τ j] at hd
  refine hd.congr_deriv ?_
  have h1 :
      skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ i) * isingSpin (σ k)) =
      isingSpin (τ i) * skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ k)) := by
    rw [← skExpect_smul]
    refine skExpect_congr_fun gy h A B τ fun σ hσ ↦ ?_
    rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]
    ring
  rw [h1, skExpect_spin_mul_spin_of_mem gy h hiA τ k, ← skMag_def, skTwoPt_def]
  ring

/-- Conditioned single-bond derivative of $m_{jl}^{[A, B]}$ when $i \in A$ and $k \notin A \cup B$:
$$\partial_{ik} m_{jl}^{[A, B]}(\tau) = \tau_i\, m_{jlk}^{[A, B]}(\tau).$$ -/
theorem hasDerivAt_skTwoPt_bondUpdate_cond {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hiA : i ∈ A) (hkAB : k ∉ A ∪ B)
    (τ : Fin N → Bool) (j l : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ j l)
      (isingSpin (τ i) * skThreePt (skBondUpdate g i k y) h A B τ j l k) y := by
  let gy := skBondUpdate g i k y
  have hd_prod := hasDerivAt_skExpect_bondUpdate_active g h hik (Or.inr (Or.inl ⟨hiA, hkAB⟩)) τ
    (fun σ ↦ isingSpin (σ j) * isingSpin (σ l)) y
  have hdj := hasDerivAt_skMag_bondUpdate_cond g h hik hiA hkAB τ j y
  have hdl := hasDerivAt_skMag_bondUpdate_cond g h hik hiA hkAB τ l y
  have hd : HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ j l) _ y :=
    (hd_prod.sub (hdj.mul hdl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ by dsimp; exact skTwoPt_def _ h A B τ j l)
  refine hd.congr_deriv ?_
  have h1 :
      skExpect gy h A B τ
          (fun σ ↦ isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ i) * isingSpin (σ k)) =
      isingSpin (τ i) *
        skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k)) := by
    rw [← skExpect_smul]
    exact skExpect_congr_fun gy h A B τ fun σ hσ ↦ by
      rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]; ring
  rw [h1, skExpect_spin_mul_spin_of_mem gy h hiA τ k, skThreePt_def]
  let mj := skMag gy h A B τ j
  let ml := skMag gy h A B τ l
  let mk := skMag gy h A B τ k
  have hexp :
      (fun σ : Fin N → Bool ↦
        (isingSpin (σ j) - mj) * (isingSpin (σ l) - ml) * (isingSpin (σ k) - mk)) =
      fun σ ↦
        isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k) -
          mk * (isingSpin (σ j) * isingSpin (σ l)) -
          mj * (isingSpin (σ l) * isingSpin (σ k)) -
          ml * (isingSpin (σ j) * isingSpin (σ k)) +
          (mj * ml) * isingSpin (σ k) + (mj * mk) * isingSpin (σ l) +
          (ml * mk) * isingSpin (σ j) - mj * ml * mk := by
    ext σ; ring
  change isingSpin (τ i) * skExpect gy h A B τ
        (fun σ ↦ isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k)) -
      skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ l)) *
        (isingSpin (τ i) * mk) -
      (isingSpin (τ i) * skTwoPt gy h A B τ j k * ml +
        mj * (isingSpin (τ i) * skTwoPt gy h A B τ l k)) =
    isingSpin (τ i) * skExpect gy h A B τ (fun σ ↦
      (isingSpin (σ j) - mj) * (isingSpin (σ l) - ml) * (isingSpin (σ k) - mk))
  rw [hexp, skExpect_sub, skExpect_add, skExpect_add, skExpect_add, skExpect_sub, skExpect_sub,
    skExpect_sub, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul,
    skExpect_smul, skExpect_const, ← skMag_def, ← skMag_def, ← skMag_def,
    skTwoPt_def, skTwoPt_def]
  dsimp only [mj, ml, mk]
  ring

/-- Conditioned single-bond derivative of $m_{jlk}^{[A, B]}$ when $i \in A$ and $k \notin A \cup B$:
$$\partial_{ik} m_{jlk}^{[A, B]}(\tau) = -2 \tau_i \bigl(m_k^{[A, B]} m_{jlk}^{[A, B]} +
m_{jk}^{[A, B]} m_{lk}^{[A, B]}\bigr).$$ -/
theorem hasDerivAt_skThreePt_bondUpdate_cond {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hiA : i ∈ A) (hkAB : k ∉ A ∪ B)
    (τ : Fin N → Bool) (j l : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦ skThreePt (skBondUpdate g i k y') h A B τ j l k)
      (-2 * isingSpin (τ i) *
        (skMag (skBondUpdate g i k y) h A B τ k *
          skThreePt (skBondUpdate g i k y) h A B τ j l k +
          skTwoPt (skBondUpdate g i k y) h A B τ j k *
          skTwoPt (skBondUpdate g i k y) h A B τ l k)) y := by
  let gy := skBondUpdate g i k y
  have hfn :
      (fun y' ↦ skThreePt (skBondUpdate g i k y') h A B τ j l k) =
      fun y' ↦
        skExpect (skBondUpdate g i k y') h A B τ
            (fun σ ↦ isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k)) -
          skMag (skBondUpdate g i k y') h A B τ j *
            skTwoPt (skBondUpdate g i k y') h A B τ l k -
          skMag (skBondUpdate g i k y') h A B τ l *
            skTwoPt (skBondUpdate g i k y') h A B τ j k -
          skMag (skBondUpdate g i k y') h A B τ k *
            skTwoPt (skBondUpdate g i k y') h A B τ j l -
          skMag (skBondUpdate g i k y') h A B τ j *
            skMag (skBondUpdate g i k y') h A B τ l *
            skMag (skBondUpdate g i k y') h A B τ k := by
    ext y'
    rw [skThreePt_def, skTwoPt_def, skTwoPt_def, skTwoPt_def]
    let g' := skBondUpdate g i k y'
    let mj := skMag g' h A B τ j
    let ml := skMag g' h A B τ l
    let mk := skMag g' h A B τ k
    have hexp :
        (fun σ : Fin N → Bool ↦
          (isingSpin (σ j) - mj) * (isingSpin (σ l) - ml) * (isingSpin (σ k) - mk)) =
        fun σ ↦
          isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k) -
            mj * (isingSpin (σ l) * isingSpin (σ k)) -
            ml * (isingSpin (σ j) * isingSpin (σ k)) -
            mk * (isingSpin (σ j) * isingSpin (σ l)) +
            (ml * mk) * isingSpin (σ j) + (mj * mk) * isingSpin (σ l) +
            (mj * ml) * isingSpin (σ k) - mj * ml * mk := by
      ext σ; ring
    rw [hexp, skExpect_sub, skExpect_add, skExpect_add, skExpect_add, skExpect_sub, skExpect_sub,
      skExpect_sub, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul,
      skExpect_smul, skExpect_const, ← skMag_def, ← skMag_def, ← skMag_def]
    ring
  rw [hfn]
  have hd_prod := hasDerivAt_skExpect_bondUpdate_active g h hik (Or.inr (Or.inl ⟨hiA, hkAB⟩)) τ
    (fun σ ↦ isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k)) y
  have hdj := hasDerivAt_skMag_bondUpdate_cond g h hik hiA hkAB τ j y
  have hdl := hasDerivAt_skMag_bondUpdate_cond g h hik hiA hkAB τ l y
  have hdk := hasDerivAt_skMag_bondUpdate_cond g h hik hiA hkAB τ k y
  have hdlk := hasDerivAt_skTwoPt_bondUpdate_cond g h hik hiA hkAB τ l k y
  have hdjk := hasDerivAt_skTwoPt_bondUpdate_cond g h hik hiA hkAB τ j k y
  have hdjl := hasDerivAt_skTwoPt_bondUpdate_cond g h hik hiA hkAB τ j l y
  have hd := (((hd_prod.sub (hdj.mul hdlk)).sub (hdl.mul hdjk)).sub (hdk.mul hdjl)).sub
    ((hdj.mul hdl).mul hdk)
  refine hd.congr_deriv ?_
  have h1 :
      skExpect gy h A B τ (fun σ ↦
          isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k) * isingSpin (σ i) *
            isingSpin (σ k)) =
      isingSpin (τ i) * skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ l)) := by
    rw [← skExpect_smul]
    exact skExpect_congr_fun gy h A B τ fun σ hσ ↦ by
      have hsq : isingSpin (σ k) * isingSpin (σ k) = 1 := by rw [← sq, isingSpin_sq]
      rw [(mem_skConfigSet A B τ σ).mp hσ |>.1 i hiA]
      linear_combination isingSpin (τ i) * isingSpin (σ j) * isingSpin (σ l) * hsq
  have hE3 :
      skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ l) * isingSpin (σ k)) =
      skThreePt gy h A B τ j l k +
        skMag gy h A B τ j * skTwoPt gy h A B τ l k +
        skMag gy h A B τ l * skTwoPt gy h A B τ j k +
        skMag gy h A B τ k * skTwoPt gy h A B τ j l +
        skMag gy h A B τ j * skMag gy h A B τ l * skMag gy h A B τ k := by
    have := congrFun hfn y
    dsimp only [gy] at this ⊢
    linarith
  have hE2 :
      skExpect gy h A B τ (fun σ ↦ isingSpin (σ j) * isingSpin (σ l)) =
      skTwoPt gy h A B τ j l + skMag gy h A B τ j * skMag gy h A B τ l := by
    rw [skTwoPt_def]; ring
  rw [h1, skExpect_spin_mul_spin_of_mem gy h hiA τ k, hE3, hE2,
    skThreePt_self_snd_thd gy h A B τ l k,
    skThreePt_self_snd_thd gy h A B τ j k,
    skTwoPt_self gy h A B τ k]
  dsimp only [gy, Pi.mul_apply]
  ring

/-- Helper to evaluate `deriv (deriv (ψ ∘ f)) y` from global first-derivative witnesses. -/
theorem deriv_deriv_of_hasDerivAt_global {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) {y₀ D : ℝ} (hf' : HasDerivAt f' D y₀) :
    deriv (deriv f) y₀ = D := by
  have hfun : deriv f = f' := funext fun y ↦ (hf y).deriv
  rw [hfun, hf'.deriv]

/-- Helper to evaluate `deriv (deriv (ψ ∘ f)) y₀` from global first/second derivatives. -/
theorem deriv_deriv_comp_of_hasDerivAt {ψ ψ' ψ'' f f' f'' : ℝ → ℝ}
    (hψ₁ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ₂ : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hf₁ : ∀ y, HasDerivAt f (f' y) y) (hf₂ : ∀ y, HasDerivAt f' (f'' y) y) (y₀ : ℝ) :
    deriv (deriv (fun y ↦ ψ (f y))) y₀ =
      ψ'' (f y₀) * f' y₀ ^ 2 + ψ' (f y₀) * f'' y₀ := by
  have h1 : ∀ y, HasDerivAt (fun y' ↦ ψ (f y')) (ψ' (f y) * f' y) y := fun y ↦
    (hψ₁ (f y)).comp y (hf₁ y)
  have h2 : HasDerivAt (fun y' ↦ ψ' (f y') * f' y')
      (ψ'' (f y₀) * f' y₀ ^ 2 + ψ' (f y₀) * f'' y₀) y₀ := by
    have hcomp := (hψ₂ (f y₀)).comp y₀ (hf₁ y₀)
    dsimp only [Function.comp_def] at hcomp
    exact (hcomp.mul (hf₂ y₀)).congr_deriv (by ring)
  exact deriv_deriv_of_hasDerivAt_global h1 h2

/-- Second derivative of $\mathrm{artanh}(m_i^{[A, B]})$ with respect to $g_{ik}$ for
symmetric `g` and $i, k \notin A \cup B$ with $i \neq k$:
$$\partial_{ik}^2 \mathrm{artanh}(m_i^{[A, B]}) =
-2\, \varepsilon_i m_k^{[A \cup \{i\}, B]}\, \delta_i m_k^{[A \cup \{i\}, B]}.$$ -/
theorem deriv_deriv_artanh_skMag_bondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {A B : Finset (Fin N)} {i k : Fin N}
    (hik : i ≠ k) (hiA : i ∉ A) (hiB : i ∉ B) (hkA : k ∉ A) (hkB : k ∉ B)
    (τ : Fin N → Bool) (y : ℝ) :
    deriv (deriv (fun y' ↦ Real.artanh (skMag (skBondUpdate g i k y') h A B τ i))) y =
      -2 * skEps i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' k) τ *
        skDelta i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' k) τ := by
  have hkAB' : k ∉ insert i A ∪ B := by simp [hkA, hkB, hik.symm]
  have hd_eps :
      HasDerivAt (fun y' ↦ skEps i (fun τ' ↦ skMag (skBondUpdate g i k y') h (insert i A) B τ' k) τ)
        (-2 * skEps i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' k) τ *
          skDelta i (fun τ' ↦ skMag (skBondUpdate g i k y) h (insert i A) B τ' k) τ) y := by
    let τp := Function.update τ i true
    let τm := Function.update τ i false
    have hp := hasDerivAt_skMag_bondUpdate_cond g h hik (mem_insert_self i A) hkAB' τp k y
    have hm := hasDerivAt_skMag_bondUpdate_cond g h hik (mem_insert_self i A) hkAB' τm k y
    have hsp : isingSpin (τp i) = 1 := by simp [τp]
    have hsm : isingSpin (τm i) = -1 := by simp [τm]
    rw [hsp, one_mul, skTwoPt_self] at hp
    rw [hsm, neg_one_mul, skTwoPt_self] at hm
    simp_rw [funext fun y' ↦ skEps_def i _ τ]
    refine ((hp.add hm).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [skEps_def, skDelta_def]
    ring
  exact deriv_deriv_of_hasDerivAt_global
    (fun y' ↦ hasDerivAt_artanh_skMag_bondUpdate hsym h hik hiA hiB hkA hkB τ y') hd_eps

/-- Conditioned second bond derivative of $m_j^{[A, B]}$ when $i \in A$ and $k \notin A \cup B$:
$$\partial_{ik}^2 m_j^{[A, B]}(\tau) = -2 m_k^{[A, B]}(\tau)\, m_{jk}^{[A, B]}(\tau).$$ -/
theorem deriv_deriv_skMag_bondUpdate_cond {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hiA : i ∈ A) (hkAB : k ∉ A ∪ B)
    (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    deriv (deriv (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ j)) y =
      -2 * skMag (skBondUpdate g i k y) h A B τ k *
        skTwoPt (skBondUpdate g i k y) h A B τ j k := by
  have hd₂ :
      HasDerivAt (fun y' ↦ isingSpin (τ i) * skTwoPt (skBondUpdate g i k y') h A B τ j k)
        (-2 * skMag (skBondUpdate g i k y) h A B τ k *
          skTwoPt (skBondUpdate g i k y) h A B τ j k) y := by
    refine ((hasDerivAt_skTwoPt_bondUpdate_cond g h hik hiA hkAB τ j k y).const_mul
      (isingSpin (τ i))).congr_deriv ?_
    have hsq : isingSpin (τ i) * isingSpin (τ i) = 1 := by rw [← sq, isingSpin_sq]
    rw [skThreePt_self_snd_thd]
    linear_combination (-2 * skMag (skBondUpdate g i k y) h A B τ k *
      skTwoPt (skBondUpdate g i k y) h A B τ j k) * hsq
  exact deriv_deriv_of_hasDerivAt_global (hasDerivAt_skMag_bondUpdate_cond g h hik hiA hkAB τ j) hd₂

/-- Conditioned second bond derivative of $m_{jl}^{[A, B]}$ when $i \in A$ and $k \notin A \cup B$:
$$\partial_{ik}^2 m_{jl}^{[A, B]}(\tau) = -2 \bigl(m_k^{[A, B]} m_{jlk}^{[A, B]} +
m_{jk}^{[A, B]} m_{lk}^{[A, B]}\bigr).$$ -/
theorem deriv_deriv_skTwoPt_bondUpdate_cond {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k) (hiA : i ∈ A) (hkAB : k ∉ A ∪ B)
    (τ : Fin N → Bool) (j l : Fin N) (y : ℝ) :
    deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ j l)) y =
      -2 * (skMag (skBondUpdate g i k y) h A B τ k *
          skThreePt (skBondUpdate g i k y) h A B τ j l k +
          skTwoPt (skBondUpdate g i k y) h A B τ j k *
          skTwoPt (skBondUpdate g i k y) h A B τ l k) := by
  have hd₂ :
      HasDerivAt (fun y' ↦ isingSpin (τ i) * skThreePt (skBondUpdate g i k y') h A B τ j l k)
        (-2 * (skMag (skBondUpdate g i k y) h A B τ k *
            skThreePt (skBondUpdate g i k y) h A B τ j l k +
            skTwoPt (skBondUpdate g i k y) h A B τ j k *
            skTwoPt (skBondUpdate g i k y) h A B τ l k)) y := by
    refine ((hasDerivAt_skThreePt_bondUpdate_cond g h hik hiA hkAB τ j l y).const_mul
      (isingSpin (τ i))).congr_deriv ?_
    have hsq : isingSpin (τ i) * isingSpin (τ i) = 1 := by rw [← sq, isingSpin_sq]
    linear_combination (-2 * (skMag (skBondUpdate g i k y) h A B τ k *
      skThreePt (skBondUpdate g i k y) h A B τ j l k +
      skTwoPt (skBondUpdate g i k y) h A B τ j k *
      skTwoPt (skBondUpdate g i k y) h A B τ l k)) * hsq
  exact deriv_deriv_of_hasDerivAt_global
    (hasDerivAt_skTwoPt_bondUpdate_cond g h hik hiA hkAB τ j l) hd₂

/-- Exact single-bond derivative of the self pair correlation $m_{ik}^{[A, B]}$ for
$i, k \notin A \cup B$ with $i \neq k$:
$$\partial_{ik} m_{ik}^{[A, B]} = (1 - (m_i^{[A, B]})^2)(1 - (m_k^{[A, B]})^2) -
(m_{ik}^{[A, B]})^2.$$ -/
theorem hasDerivAt_skTwoPt_bondUpdate_self {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k)
    (hiAB : i ∉ A ∪ B) (hkAB : k ∉ A ∪ B) (τ : Fin N → Bool) (y : ℝ) :
    HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ i k)
      ((1 - (skMag (skBondUpdate g i k y) h A B τ i) ^ 2) *
          (1 - (skMag (skBondUpdate g i k y) h A B τ k) ^ 2) -
        (skTwoPt (skBondUpdate g i k y) h A B τ i k) ^ 2) y := by
  let gy := skBondUpdate g i k y
  have hd_prod := hasDerivAt_skExpect_bondUpdate_active g h hik (Or.inl ⟨hiAB, hkAB⟩) τ
    (fun σ ↦ isingSpin (σ i) * isingSpin (σ k)) y
  have hdi := hasDerivAt_skMag_bondUpdate g h hik hiAB hkAB τ i y
  have hdk := hasDerivAt_skMag_bondUpdate g h hik hiAB hkAB τ k y
  have hd : HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ i k) _ y :=
    (hd_prod.sub (hdi.mul hdk)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ skTwoPt_def _ h A B τ i k)
  refine hd.congr_deriv ?_
  have hone :
      skExpect gy h A B τ
          (fun σ ↦ isingSpin (σ i) * isingSpin (σ k) * isingSpin (σ i) * isingSpin (σ k)) = 1 := by
    rw [← skExpect_const gy h A B τ 1]
    refine skExpect_congr_fun gy h A B τ fun σ _ ↦ ?_
    have hi2 : isingSpin (σ i) ^ 2 = 1 := isingSpin_sq _
    have hk2 : isingSpin (σ k) ^ 2 = 1 := isingSpin_sq _
    linear_combination isingSpin (σ k) ^ 2 * hi2 + hk2
  rw [hone, skTwoPt_self, skTwoPt_self, skTwoPt_symm _ _ _ _ _ i k,
    skThreePt_self_fst_thd _ _ _ _ _ i k,
    skThreePt_self_snd_thd _ _ _ _ _ i k]
  have hE : skExpect gy h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ k)) =
      skTwoPt gy h A B τ i k + skMag gy h A B τ i * skMag gy h A B τ k := by
    rw [skTwoPt_def]; ring
  rw [hE]
  dsimp only [gy]
  ring

/-- Second bond derivative of $m_k^{[A, B]}$ with respect to $g_{ik}$ for
$i, k \notin A \cup B$ with $i \neq k$:
$$\partial_{ik}^2 m_k^{[A, B]} = -2 m_k (1 - m_k^2) m_i^2 +
2 m_{ik} \bigl((2 m_k^2 - 1) m_i + m_k m_{ik}\bigr).$$ -/
theorem deriv_deriv_skMag_bondUpdate_pair {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N} (hik : i ≠ k)
    (hiAB : i ∉ A ∪ B) (hkAB : k ∉ A ∪ B) (τ : Fin N → Bool) (y : ℝ) :
    deriv (deriv (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ k)) y =
      -2 * skMag (skBondUpdate g i k y) h A B τ k *
          (1 - (skMag (skBondUpdate g i k y) h A B τ k) ^ 2) *
          (skMag (skBondUpdate g i k y) h A B τ i) ^ 2 +
        2 * skTwoPt (skBondUpdate g i k y) h A B τ i k *
          ((2 * (skMag (skBondUpdate g i k y) h A B τ k) ^ 2 - 1) *
              skMag (skBondUpdate g i k y) h A B τ i +
            skMag (skBondUpdate g i k y) h A B τ k *
              skTwoPt (skBondUpdate g i k y) h A B τ i k) := by
  have hd₁ (y' : ℝ) :
      HasDerivAt (fun z ↦ skMag (skBondUpdate g i k z) h A B τ k)
        (skMag (skBondUpdate g i k y') h A B τ i *
            (1 - (skMag (skBondUpdate g i k y') h A B τ k) ^ 2) -
          skMag (skBondUpdate g i k y') h A B τ k *
            skTwoPt (skBondUpdate g i k y') h A B τ i k) y' := by
    refine (hasDerivAt_skMag_bondUpdate g h hik hiAB hkAB τ k y').congr_deriv ?_
    rw [skTwoPt_self, skThreePt_self_snd_thd]; ring
  have hdi := hd₁ y
  have hdm_i :
      HasDerivAt (fun z ↦ skMag (skBondUpdate g i k z) h A B τ i)
        (skMag (skBondUpdate g i k y) h A B τ k *
            (1 - (skMag (skBondUpdate g i k y) h A B τ i) ^ 2) -
          skMag (skBondUpdate g i k y) h A B τ i *
            skTwoPt (skBondUpdate g i k y) h A B τ i k) y := by
    refine (hasDerivAt_skMag_bondUpdate g h hik hiAB hkAB τ i y).congr_deriv ?_
    rw [skTwoPt_self, skTwoPt_symm _ _ _ _ _ i k, skThreePt_self_fst_thd]; ring
  have hd_one_sub :
      HasDerivAt (fun z ↦ 1 - (skMag (skBondUpdate g i k z) h A B τ k) ^ 2)
        (-(2 * skMag (skBondUpdate g i k y) h A B τ k *
          (skMag (skBondUpdate g i k y) h A B τ i *
              (1 - (skMag (skBondUpdate g i k y) h A B τ k) ^ 2) -
            skMag (skBondUpdate g i k y) h A B τ k *
              skTwoPt (skBondUpdate g i k y) h A B τ i k))) y :=
    ((hdi.pow 2).const_sub 1).congr_deriv (by ring)
  have hd_two := hasDerivAt_skTwoPt_bondUpdate_self g h hik hiAB hkAB τ y
  have hd₂ := (hdm_i.mul hd_one_sub).sub (hdi.mul hd_two)
  refine (deriv_deriv_of_hasDerivAt_global hd₁ hd₂).trans ?_
  ring

/-- Exact derivative of $m_{lj}$ (`l ≠ i, k`) with respect to bond $g_{ik}$ (`eq:TAPpf3`):
$$\partial_{ik} m_{lj} = -2 m_l (m_i m_{kl} + m_k m_{il} + m_{ikl}) \delta_l m_j^{[l]} +
(1 - m_l^2) \delta_l (m_i^{[l]} m_{kj}^{[l]} + m_k^{[l]} m_{ij}^{[l]} + m_{ikj}^{[l]}).$$ -/
theorem hasDerivAt_skTwoPt_bondUpdate_uncond {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k l : Fin N}
    (hik : i ≠ k) (hli : l ≠ i) (hlk : l ≠ k) (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ l j)
      (-2 * skMag (skBondUpdate g i k y) h ∅ ∅ τ l *
          (skMag (skBondUpdate g i k y) h ∅ ∅ τ i *
              skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ k l +
            skMag (skBondUpdate g i k y) h ∅ ∅ τ k *
              skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ i l +
            skThreePt (skBondUpdate g i k y) h ∅ ∅ τ i k l) *
          skDelta l (fun τ' ↦ skMag (skBondUpdate g i k y) h {l} ∅ τ' j) τ +
        (1 - (skMag (skBondUpdate g i k y) h ∅ ∅ τ l) ^ 2) *
          skDelta l (fun τ' ↦
            skMag (skBondUpdate g i k y) h {l} ∅ τ' i *
              skTwoPt (skBondUpdate g i k y) h {l} ∅ τ' k j +
            skMag (skBondUpdate g i k y) h {l} ∅ τ' k *
              skTwoPt (skBondUpdate g i k y) h {l} ∅ τ' i j +
            skThreePt (skBondUpdate g i k y) h {l} ∅ τ' i k j) τ) y := by
  have hi_not : i ∉ ({l} : Finset (Fin N)) ∪ ∅ := by simp [hli.symm]
  have hk_not : k ∉ ({l} : Finset (Fin N)) ∪ ∅ := by simp [hlk.symm]
  have heq (y' : ℝ) :
      skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ l j =
        (1 - (skMag (skBondUpdate g i k y') h ∅ ∅ τ l) ^ 2) *
          skDelta l (fun τ' ↦ skMag (skBondUpdate g i k y') h {l} ∅ τ' j) τ :=
    skTwoPt_eq_var_mul_delta (skBondUpdate_symm hsym i k y') h
      (Finset.notMem_empty l) (Finset.notMem_empty l) τ j
  simp_rw [funext heq]
  have hd_ml := hasDerivAt_skMag_bondUpdate g h hik (A := ∅) (B := ∅) (by simp) (by simp) τ l y
  have hd_var := (hd_ml.pow 2).const_sub 1
  have hd_branch (τ' : Fin N → Bool) :=
    hasDerivAt_skMag_bondUpdate g h hik hi_not hk_not τ' j y
  have hd_delta :
      HasDerivAt (fun y' ↦ skDelta l (fun τ' ↦ skMag (skBondUpdate g i k y') h {l} ∅ τ' j) τ)
        (skDelta l (fun τ' ↦
          skMag (skBondUpdate g i k y) h {l} ∅ τ' i *
            skTwoPt (skBondUpdate g i k y) h {l} ∅ τ' k j +
          skMag (skBondUpdate g i k y) h {l} ∅ τ' k *
            skTwoPt (skBondUpdate g i k y) h {l} ∅ τ' i j +
          skThreePt (skBondUpdate g i k y) h {l} ∅ τ' i k j) τ) y := by
    simp_rw [funext fun y' ↦ skDelta_def l _ τ]
    exact ((hd_branch _).sub (hd_branch _)).const_mul (1 / 2 : ℝ)
  exact (hd_var.mul hd_delta).congr_deriv (by
    rw [skDelta_def]
    simp only [Pi.pow_apply]
    ring)

/-- Exact derivative of $m_{kj}$ (`j ≠ i, k`) with respect to bond $g_{ik}$ (`eq:TAPpf2`):
$$\partial_{ik} m_{kj} = -2 m_j (m_i m_{jk} + m_k m_{ij} + m_{ijk}) \delta_j m_k^{[j]} +
(1 - m_j^2) \delta_j\bigl((1 - (m_k^{[j]})^2) m_i^{[j]} - m_k^{[j]} m_{ik}^{[j]}\bigr).$$ -/
theorem hasDerivAt_skTwoPt_bondUpdate_of_ne_pair {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k j : Fin N}
    (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) (τ : Fin N → Bool) (y : ℝ) :
    HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ k j)
      (-2 * skMag (skBondUpdate g i k y) h ∅ ∅ τ j *
          (skMag (skBondUpdate g i k y) h ∅ ∅ τ i *
              skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ j k +
            skMag (skBondUpdate g i k y) h ∅ ∅ τ k *
              skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ i j +
            skThreePt (skBondUpdate g i k y) h ∅ ∅ τ i j k) *
          skDelta j (fun τ' ↦ skMag (skBondUpdate g i k y) h {j} ∅ τ' k) τ +
        (1 - (skMag (skBondUpdate g i k y) h ∅ ∅ τ j) ^ 2) *
          skDelta j (fun τ' ↦
            (1 - (skMag (skBondUpdate g i k y) h {j} ∅ τ' k) ^ 2) *
              skMag (skBondUpdate g i k y) h {j} ∅ τ' i -
            skMag (skBondUpdate g i k y) h {j} ∅ τ' k *
              skTwoPt (skBondUpdate g i k y) h {j} ∅ τ' i k) τ) y := by
  have hd0 := hasDerivAt_skTwoPt_bondUpdate_uncond hsym h hik hji hjk τ k y
  have hd := hd0.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y' ↦ skTwoPt_symm (skBondUpdate g i k y') h ∅ ∅ τ j k)
  refine hd.congr_deriv ?_
  have h3 :
      skThreePt (skBondUpdate g i k y) h ∅ ∅ τ i k j =
      skThreePt (skBondUpdate g i k y) h ∅ ∅ τ i j k := skThreePt_symm_snd_thd _ _ _ _ _ _ _ _
  have hd_eq :
      skDelta j (fun τ' ↦
        skMag (skBondUpdate g i k y) h {j} ∅ τ' i * skTwoPt (skBondUpdate g i k y) h {j} ∅ τ' k k +
        skMag (skBondUpdate g i k y) h {j} ∅ τ' k * skTwoPt (skBondUpdate g i k y) h {j} ∅ τ' i k +
        skThreePt (skBondUpdate g i k y) h {j} ∅ τ' i k k) τ =
      skDelta j (fun τ' ↦
        (1 - (skMag (skBondUpdate g i k y) h {j} ∅ τ' k) ^ 2) *
          skMag (skBondUpdate g i k y) h {j} ∅ τ' i -
        skMag (skBondUpdate g i k y) h {j} ∅ τ' k *
          skTwoPt (skBondUpdate g i k y) h {j} ∅ τ' i k) τ := by
    simp only [skDelta_def, skTwoPt_self, skThreePt_self_snd_thd]
    congr 1; ring
  rw [skTwoPt_symm _ _ _ _ _ k j, h3, hd_eq]

end LineAndBondDerivatives

end Papers.arxiv_2102_10178
