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

public import Papers.arxiv_2102_10178.Model

/-!
# Conditional Identities and Zero-Row Decoupling for the SK Gibbs Measure

Exact finite-volume spin-conditioning identities (`eq:condid`, `eq:condid2`) and zero-row
decoupling identities for the Sherrington–Kirkpatrick Gibbs expectations, magnetizations,
two-point correlation functions, and three-point correlation functions.

## Main declarations

- **Conditional identities**: `Papers.arxiv_2102_10178.skExpect_eq_cond_avg`,
  `Papers.arxiv_2102_10178.skExpect_mul_spin_eq_cond`,
  `Papers.arxiv_2102_10178.skExpect_centered_mul_eq`,
  `Papers.arxiv_2102_10178.skTwoPt_eq_var_mul_delta`,
  `Papers.arxiv_2102_10178.skTwoPt_eq_cond_add`,
  `Papers.arxiv_2102_10178.skThreePt_eq_cond`.
- **Zero-row decoupling**: `Papers.arxiv_2102_10178.skExpect_zeroRow`,
  `Papers.arxiv_2102_10178.skMag_zeroRow`, `Papers.arxiv_2102_10178.skMag_zeroRow_self`,
  `Papers.arxiv_2102_10178.skTwoPt_zeroRow`, `Papers.arxiv_2102_10178.skThreePt_zeroRow`.

## Source correspondence

In `main.tex`:
- Section 3 (`eq:condid`, `eq:condid2`): `skTwoPt_eq_var_mul_delta`, `skThreePt_eq_cond`,
  `skTwoPt_eq_cond_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory Finset

section ConditionalIdentities

private lemma skConfigSet_mem_of_insert_left {N : ℕ} {A B : Finset (Fin N)} {i : Fin N}
    (hiA : i ∉ A) (hiB : i ∉ B) {τ σ : Fin N → Bool} {b : Bool}
    (hσ : σ ∈ skConfigSet (insert i A) B (Function.update τ i b)) :
    σ ∈ skConfigSet A B τ := by
  classical
  rw [mem_skConfigSet] at hσ ⊢
  refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ hσ.2 x hxB fun hm ↦ ?_⟩
  · have hxi : x ≠ i := fun he ↦ hiA (he ▸ hx)
    simpa [Function.update_of_ne hxi] using hσ.1 x (mem_insert_of_mem hx)
  · rcases mem_insert.mp hm with rfl | hx'
    · exact hiB hxB
    · exact hxA hx'

private lemma skConfigSet_update_insert_left_mem {N : ℕ} {A B : Finset (Fin N)} {i : Fin N}
    (hiA : i ∉ A) (hiB : i ∉ B) {τ σ : Fin N → Bool} {b₁ : Bool} (b₂ : Bool)
    (hσ : σ ∈ skConfigSet (insert i A) B (Function.update τ i b₁)) :
    Function.update σ i b₂ ∈ skConfigSet (insert i A) B (Function.update τ i b₂) := by
  classical
  rw [mem_skConfigSet] at hσ ⊢
  refine ⟨fun x hx ↦ ?_, fun x hxB hxA ↦ ?_⟩
  · rcases mem_insert.mp hx with rfl | hxA
    · simp
    · have hxi : x ≠ i := fun he ↦ hiA (he ▸ hxA)
      simpa [Function.update_of_ne hxi] using hσ.1 x (mem_insert_of_mem hxA)
  · have hxi : x ≠ i := fun he ↦ hiB (he ▸ hxB)
    rw [Function.update_of_ne hxi]
    exact hσ.2 x hxB hxA

/-- Conditional decomposition of $\langle f \rangle^{[A, B]}$ given spin $i \notin A \cup B$
in terms of $\langle f \rangle^{[A \cup \{i\}, B]}(\tau_i = \pm 1)$ and $m_i^{[A, B]}$. -/
theorem skExpect_eq_cond_avg {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) :
    skExpect g h A B τ f =
      ((1 + skMag g h A B τ i) / 2) *
        skExpect g h (insert i A) B (Function.update τ i true) f +
      ((1 - skMag g h A B τ i) / 2) *
        skExpect g h (insert i A) B (Function.update τ i false) f := by
  let F := skCavityField g h A τ i
  let S₁ := skConfigSet (insert i A) B (Function.update τ i true)
  let S₂ := skConfigSet (insert i A) B (Function.update τ i false)
  let Z₁ := skPartition g h (insert i A) B (Function.update τ i true)
  let Z₂ := skPartition g h (insert i A) B (Function.update τ i false)
  let Z := skPartition g h A B τ
  have hZpos : 0 < Z := skPartition_pos g h A B τ
  have hZ₁pos : 0 < Z₁ := skPartition_pos g h (insert i A) B (Function.update τ i true)
  have hZ₂pos : 0 < Z₂ := skPartition_pos g h (insert i A) B (Function.update τ i false)
  have hwt_pos {σ : Fin N → Bool} (hσ : σ ∈ S₁) :
      skWeight g h A B σ = Real.exp F * skWeight g h (insert i A) B σ := by
    have hsi : isingSpin (σ i) = 1 := by
      have ht := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
      simp only [Function.update_self] at ht
      simp [ht]
    simp only [skWeight_def, skReducedHam_insert_left hsym h hiA hiB
      (skConfigSet_mem_of_insert_left hiA hiB hσ), hsi, mul_one, Real.exp_add, F]
    ring
  have hwt_neg {σ : Fin N → Bool} (hσ : σ ∈ S₂) :
      skWeight g h A B σ = Real.exp (-F) * skWeight g h (insert i A) B σ := by
    have hsi : isingSpin (σ i) = -1 := by
      have hf := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
      simp only [Function.update_self] at hf
      simp [hf]
    simp only [skWeight_def, skReducedHam_insert_left hsym h hiA hiB
      (skConfigSet_mem_of_insert_left hiA hiB hσ), hsi, mul_neg_one, Real.exp_add, F]
    ring
  have hpart : Z = Real.exp F * Z₁ + Real.exp (-F) * Z₂ := by
    simp only [Z, skPartition_def]
    rw [sum_skConfigSet_insert_left hiA hiB τ (skWeight g h A B)]
    congr 1
    · rw [show Z₁ = ∑ σ ∈ S₁, skWeight g h (insert i A) B σ from skPartition_def _ _ _ _ _,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ ↦ hwt_pos hσ
    · rw [show Z₂ = ∑ σ ∈ S₂, skWeight g h (insert i A) B σ from skPartition_def _ _ _ _ _,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ ↦ hwt_neg hσ
  have hmag : skMag g h A B τ i = (Real.exp F * Z₁ - Real.exp (-F) * Z₂) / Z := by
    simp only [skMag_def, skExpect_def]
    congr 1
    rw [sum_skConfigSet_insert_left hiA hiB τ (fun σ ↦ skWeight g h A B σ * isingSpin (σ i))]
    have h1 : (∑ σ ∈ S₁, skWeight g h A B σ * isingSpin (σ i)) = Real.exp F * Z₁ := by
      rw [show Z₁ = ∑ σ ∈ S₁, skWeight g h (insert i A) B σ from skPartition_def _ _ _ _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have ht := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
      simp only [Function.update_self] at ht
      rw [hwt_pos hσ, ht, isingSpin_true, mul_one]
    have h2 : (∑ σ ∈ S₂, skWeight g h A B σ * isingSpin (σ i)) = -(Real.exp (-F) * Z₂) := by
      have hpos_sum : (∑ σ ∈ S₂, skWeight g h A B σ * (-isingSpin (σ i))) = Real.exp (-F) * Z₂ := by
        rw [show Z₂ = ∑ σ ∈ S₂, skWeight g h (insert i A) B σ from skPartition_def _ _ _ _ _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hf := (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
        simp only [Function.update_self] at hf
        rw [hwt_neg hσ, hf, isingSpin_false, neg_neg, mul_one]
      have hneg_eq : (∑ σ ∈ S₂, skWeight g h A B σ * isingSpin (σ i)) =
          -(∑ σ ∈ S₂, skWeight g h A B σ * (-isingSpin (σ i))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ by ring
      rw [hneg_eq, hpos_sum]
    rw [h1, h2, sub_eq_add_neg]
  have hp : (1 + skMag g h A B τ i) / 2 = (Real.exp F * Z₁) / Z := by
    rw [hmag]; field_simp [hZpos.ne']; linarith [hpart]
  have hm : (1 - skMag g h A B τ i) / 2 = (Real.exp (-F) * Z₂) / Z := by
    rw [hmag]; field_simp [hZpos.ne']; linarith [hpart]
  rw [hp, hm, skExpect_def, skExpect_def, skExpect_def]
  rw [sum_skConfigSet_insert_left hiA hiB τ (fun σ ↦ skWeight g h A B σ * f σ)]
  have hs1 :
      (∑ σ ∈ S₁, skWeight g h A B σ * f σ) =
      Real.exp F * ∑ σ ∈ S₁, skWeight g h (insert i A) B σ * f σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hwt_pos hσ, mul_assoc]
  have hs2 :
      (∑ σ ∈ S₂, skWeight g h A B σ * f σ) =
      Real.exp (-F) * ∑ σ ∈ S₂, skWeight g h (insert i A) B σ * f σ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hwt_neg hσ, mul_assoc]
  rw [hs1, hs2]
  change (Real.exp F * ∑ σ ∈ S₁, skWeight g h (insert i A) B σ * f σ +
      Real.exp (-F) * ∑ σ ∈ S₂, skWeight g h (insert i A) B σ * f σ) / Z =
    Real.exp F * Z₁ / Z * ((∑ σ ∈ S₁, skWeight g h (insert i A) B σ * f σ) / Z₁) +
    Real.exp (-F) * Z₂ / Z * ((∑ σ ∈ S₂, skWeight g h (insert i A) B σ * f σ) / Z₂)
  field_simp [hZpos.ne', hZ₁pos.ne', hZ₂pos.ne']

/-- Conditional decomposition of $\langle \sigma_i f \rangle^{[A, B]}$ given $i \notin A \cup B$.
-/
theorem skExpect_mul_spin_eq_cond {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) :
    skExpect g h A B τ (fun σ ↦ isingSpin (σ i) * f σ) =
      ((1 + skMag g h A B τ i) / 2) *
        skExpect g h (insert i A) B (Function.update τ i true) f -
      ((1 - skMag g h A B τ i) / 2) *
        skExpect g h (insert i A) B (Function.update τ i false) f := by
  have hf_eq := skExpect_eq_cond_avg hsym h hiA hiB τ (fun σ ↦ isingSpin (σ i) * f σ)
  have h1 :
      skExpect g h (insert i A) B (Function.update τ i true) (fun σ ↦ isingSpin (σ i) * f σ) =
      skExpect g h (insert i A) B (Function.update τ i true) f := by
    refine skExpect_congr_fun g h (insert i A) B (Function.update τ i true) fun σ hσ ↦ ?_
    have hsi : σ i = true := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
    simp [hsi]
  have h2 :
      skExpect g h (insert i A) B (Function.update τ i false) (fun σ ↦ isingSpin (σ i) * f σ) =
      -skExpect g h (insert i A) B (Function.update τ i false) f := by
    rw [← skExpect_neg]
    refine skExpect_congr_fun g h (insert i A) B (Function.update τ i false) fun σ hσ ↦ ?_
    have hsi : σ i = false := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
    simp [hsi]
  rw [hf_eq, h1, h2]
  ring

/-- Centered covariance conditioning identity: for any observable `f` and `i ∉ A ∪ B`,
$$\langle (\sigma_i - m_i^{[A, B]}) f \rangle^{[A, B]} =
(1 - (m_i^{[A, B]})^2)\, \delta_i \langle f \rangle^{[A \cup \{i\}, B]}.$$ -/
theorem skExpect_centered_mul_eq {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) :
    skExpect g h A B τ (fun σ ↦ (isingSpin (σ i) - skMag g h A B τ i) * f σ) =
      (1 - (skMag g h A B τ i) ^ 2) *
        skDelta i (fun τ' ↦ skExpect g h (insert i A) B τ' f) τ := by
  have hsub :
      (fun σ : Fin N → Bool ↦ (isingSpin (σ i) - skMag g h A B τ i) * f σ) =
      fun σ ↦ isingSpin (σ i) * f σ - skMag g h A B τ i * f σ := by
    ext σ; ring
  rw [hsub, skExpect_sub, skExpect_smul, skExpect_mul_spin_eq_cond hsym h hiA hiB τ f,
    skExpect_eq_cond_avg hsym h hiA hiB τ f, skDelta_def]
  ring

/-- **Key two-point conditional identity (`eq:condid`)**: for symmetric `g` and `i ∉ A ∪ B`,
$$m_{ij}^{[A, B]} = \bigl(1 - (m_i^{[A, B]})^2\bigr)\, \delta_i m_j^{[A \cup \{i\}, B]}.$$ -/
theorem skTwoPt_eq_var_mul_delta {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (j : Fin N) :
    skTwoPt g h A B τ i j =
      (1 - (skMag g h A B τ i) ^ 2) *
        skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ := by
  rw [skTwoPt_eq_centered]
  have hcongr :
      skExpect g h A B τ (fun σ ↦ (isingSpin (σ i) - skMag g h A B τ i) *
        (isingSpin (σ j) - skMag g h A B τ j)) =
      skExpect g h A B τ (fun σ ↦ (isingSpin (σ i) - skMag g h A B τ i) * isingSpin (σ j)) := by
    have hsplit :
        (fun σ : Fin N → Bool ↦
          (isingSpin (σ i) - skMag g h A B τ i) * (isingSpin (σ j) - skMag g h A B τ j)) =
        fun σ ↦ (isingSpin (σ i) - skMag g h A B τ i) * isingSpin (σ j) -
          skMag g h A B τ j * (isingSpin (σ i) - skMag g h A B τ i) := by
      ext σ; ring
    rw [hsplit, skExpect_sub, skExpect_smul, skExpect_sub, skExpect_const, ← skMag_def]
    ring
  rw [hcongr]
  simpa only [skMag_def] using
    skExpect_centered_mul_eq hsym h hiA hiB τ (fun σ ↦ isingSpin (σ j))

private lemma skExpect_centered_mul_shift {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ' : Fin N → Bool) (a b : Fin N) (ca cb : ℝ) :
    skExpect g h A B τ' (fun σ ↦ (isingSpin (σ a) - ca) * (isingSpin (σ b) - cb)) =
      skTwoPt g h A B τ' a b + (skMag g h A B τ' a - ca) * (skMag g h A B τ' b - cb) := by
  have hdecomp :
      (fun σ : Fin N → Bool ↦ (isingSpin (σ a) - ca) * (isingSpin (σ b) - cb)) =
      fun σ ↦ (isingSpin (σ a) * isingSpin (σ b) - ca * isingSpin (σ b) - cb * isingSpin (σ a)) +
        ca * cb := by
    ext σ; ring
  rw [hdecomp, skExpect_add, skExpect_sub, skExpect_sub, skExpect_smul, skExpect_smul,
    skExpect_const, ← skMag_def, ← skMag_def, skTwoPt_def]
  ring

/-- Conditional variance-decomposition identity for two-point correlations:
$$m_{lj}^{[A, B]} = \frac{1 + m_i}{2} m_{lj}^{[A \cup \{i\}, B]}(\tau_i = 1) +
\frac{1 - m_i}{2} m_{lj}^{[A \cup \{i\}, B]}(\tau_i = -1) +
(1 - m_i^2)(\delta_i m_l^{[A \cup \{i\}, B]})(\delta_i m_j^{[A \cup \{i\}, B]}).$$ -/
theorem skTwoPt_eq_cond_add {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (l j : Fin N) :
    skTwoPt g h A B τ l j =
      ((1 + skMag g h A B τ i) / 2) *
        skTwoPt g h (insert i A) B (Function.update τ i true) l j +
      ((1 - skMag g h A B τ i) / 2) *
        skTwoPt g h (insert i A) B (Function.update τ i false) l j +
      (1 - (skMag g h A B τ i) ^ 2) *
        skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' l) τ *
        skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ := by
  let ml := skMag g h A B τ l
  let mj := skMag g h A B τ j
  let mi := skMag g h A B τ i
  let τp := Function.update τ i true
  let τm := Function.update τ i false
  have hdl : ml = ((1 + mi) / 2) * skMag g h (insert i A) B τp l +
      ((1 - mi) / 2) * skMag g h (insert i A) B τm l :=
    skExpect_eq_cond_avg hsym h hiA hiB τ (fun σ ↦ isingSpin (σ l))
  have hdj : mj = ((1 + mi) / 2) * skMag g h (insert i A) B τp j +
      ((1 - mi) / 2) * skMag g h (insert i A) B τm j :=
    skExpect_eq_cond_avg hsym h hiA hiB τ (fun σ ↦ isingSpin (σ j))
  rw [skTwoPt_eq_centered,
    skExpect_eq_cond_avg hsym h hiA hiB τ
      (fun σ ↦ (isingSpin (σ l) - ml) * (isingSpin (σ j) - mj)),
    skExpect_centered_mul_shift g h (insert i A) B τp l j ml mj,
    skExpect_centered_mul_shift g h (insert i A) B τm l j ml mj]
  change _ = ((1 + mi) / 2) * skTwoPt g h (insert i A) B τp l j +
    ((1 - mi) / 2) * skTwoPt g h (insert i A) B τm l j +
    (1 - mi ^ 2) * skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' l) τ *
      skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ
  rw [hdl, hdj, skDelta_def, skDelta_def]
  change ((1 + mi) / 2) * (skTwoPt g h (insert i A) B τp l j + _ * _) +
      ((1 - mi) / 2) * (skTwoPt g h (insert i A) B τm l j + _ * _) = _
  ring

/-- **Key three-point conditional identity (`eq:condid2`)**: for symmetric `g` and `i ∉ A ∪ B`,
$$m_{ijk}^{[A, B]} = (1 - (m_i^{[A, B]})^2)\, \delta_i m_{jk}^{[A \cup \{i\}, B]} -
2 m_i^{[A, B]} m_{ik}^{[A, B]}\, \delta_i m_j^{[A \cup \{i\}, B]}.$$ -/
theorem skThreePt_eq_cond {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (τ : Fin N → Bool) (j k : Fin N) :
    skThreePt g h A B τ i j k =
      (1 - (skMag g h A B τ i) ^ 2) *
        skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ -
      2 * skMag g h A B τ i * skTwoPt g h A B τ i k *
        skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ := by
  let mj := skMag g h A B τ j
  let mk := skMag g h A B τ k
  let mi := skMag g h A B τ i
  let τp := Function.update τ i true
  let τm := Function.update τ i false
  have hdj : mj = ((1 + mi) / 2) * skMag g h (insert i A) B τp j +
      ((1 - mi) / 2) * skMag g h (insert i A) B τm j :=
    skExpect_eq_cond_avg hsym h hiA hiB τ (fun σ ↦ isingSpin (σ j))
  have hdk : mk = ((1 + mi) / 2) * skMag g h (insert i A) B τp k +
      ((1 - mi) / 2) * skMag g h (insert i A) B τm k :=
    skExpect_eq_cond_avg hsym h hiA hiB τ (fun σ ↦ isingSpin (σ k))
  have hassoc :
      (fun σ : Fin N → Bool ↦
        (isingSpin (σ i) - mi) * (isingSpin (σ j) - mj) * (isingSpin (σ k) - mk)) =
      fun σ ↦ (isingSpin (σ i) - mi) * ((isingSpin (σ j) - mj) * (isingSpin (σ k) - mk)) := by
    ext σ; ring
  rw [skThreePt_def]
  change skExpect g h A B τ (fun σ ↦ (isingSpin (σ i) - mi) * (isingSpin (σ j) - mj) *
    (isingSpin (σ k) - mk)) = _
  rw [hassoc, skExpect_centered_mul_eq hsym h hiA hiB τ
      (fun σ ↦ (isingSpin (σ j) - mj) * (isingSpin (σ k) - mk)),
    skDelta_def,
    skExpect_centered_mul_shift g h (insert i A) B τp j k mj mk,
    skExpect_centered_mul_shift g h (insert i A) B τm j k mj mk,
    skTwoPt_eq_var_mul_delta hsym h hiA hiB τ k]
  change (1 - mi ^ 2) * ((1 / 2 : ℝ) * (_ - _)) =
    (1 - mi ^ 2) * skDelta i (fun τ' ↦ skTwoPt g h (insert i A) B τ' j k) τ -
    2 * mi * ((1 - mi ^ 2) * skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' k) τ) *
      skDelta i (fun τ' ↦ skMag g h (insert i A) B τ' j) τ
  rw [hdj, hdk, skDelta_def, skDelta_def, skDelta_def]
  ring

end ConditionalIdentities

section ZeroRowDecoupling

private lemma skReducedHam_remove_update {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A : Finset (Fin N)} (B : Finset (Fin N)) {i : Fin N} (hiA : i ∉ A) (σ : Fin N → Bool) :
    skReducedHam g h A (insert i B) (Function.update σ i true) =
      skReducedHam g h A (insert i B) σ := by
  classical
  simp only [skReducedHam_def]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hcond : a < b ∧ a ∉ A ∪ insert i B ∧ b ∉ A ∪ insert i B
    · have ha : a ≠ i := by
        rintro rfl
        exact hcond.2.1 (mem_union_right A (mem_insert_self a B))
      have hb : b ≠ i := by
        rintro rfl
        exact hcond.2.2 (mem_union_right A (mem_insert_self b B))
      rw [ite_eq_left hcond, ite_eq_left hcond, Function.update_of_ne ha, Function.update_of_ne hb]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha_not : a ∉ A ∪ insert i B
    · have ha : a ≠ i := by
        rintro rfl
        exact ha_not (mem_union_right A (mem_insert_self a B))
      have hsum :
          (∑ j ∈ A, g a j * isingSpin (Function.update σ i true j)) =
          ∑ j ∈ A, g a j * isingSpin (σ j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjne : j ≠ i := fun he ↦ hiA (he ▸ hj)
          rw [Function.update_of_ne hjne]
      rw [ite_eq_left ha_not, ite_eq_left ha_not, Function.update_of_ne ha, hsum]
    · rw [ite_eq_right ha_not, ite_eq_right ha_not]

private lemma skWeight_remove_update {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (σ : Fin N → Bool) :
    skWeight g h A (insert i B) (Function.update σ i false) =
      skWeight g h A (insert i B) σ := by
  simp only [skWeight_def]; congr 1
  have hup : Function.update (Function.update σ i false) i true = Function.update σ i true := by
    ext x; by_cases hx : x = i <;> simp [hx]
  have ht1 := skReducedHam_remove_update g h B hiA (Function.update σ i false)
  have ht2 := skReducedHam_remove_update g h B hiA σ
  rw [hup] at ht1
  exact ht1.symm.trans ht2

private lemma sum_skConfigSet_insert_left_flip {N : ℕ} {A B : Finset (Fin N)} {i : Fin N}
    (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool) (G : (Fin N → Bool) → ℝ) :
    (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i false), G σ) =
      ∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i true),
        G (Function.update σ i false) := by
  classical
  refine Finset.sum_bij (fun σ _ ↦ Function.update σ i true)
    (fun σ hσ ↦ skConfigSet_update_insert_left_mem hiA hiB true hσ)
    (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_)
    (fun σ' hσ' ↦ ⟨Function.update σ' i false,
      skConfigSet_update_insert_left_mem hiA hiB false hσ', ?_⟩)
    (fun σ hσ ↦ ?_)
  · have h1i : σ₁ i = false := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ₁ |>.1 i (mem_insert_self i A)
    have h2i : σ₂ i = false := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ₂ |>.1 i (mem_insert_self i A)
    ext x; by_cases hx : x = i
    · subst hx; rw [h1i, h2i]
    · simpa [Function.update_of_ne hx] using congrFun heq x
  · have hsi : σ' i = true := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ' |>.1 i (mem_insert_self i A)
    ext x; by_cases hx : x = i
    · subst hx; simp [hsi]
    · simp [Function.update_of_ne hx]
  · have hsi : σ i = false := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
    congr 1; ext x; by_cases hx : x = i
    · subst hx; simp [hsi]
    · simp [Function.update_of_ne hx]

private lemma sum_skConfigSet_zeroRow_split {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ b, f (Function.update σ i b) = f σ) :
    (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i true),
        skWeight (skZeroRow g i) h A B σ * f σ) =
      Real.exp h * ∑ σ ∈ skConfigSet A (insert i B) τ, skWeight g h A (insert i B) σ * f σ ∧
    (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i false),
        skWeight (skZeroRow g i) h A B σ * f σ) =
      Real.exp (-h) * ∑ σ ∈ skConfigSet A (insert i B) τ, skWeight g h A (insert i B) σ * f σ := by
  let S₁ := skConfigSet (insert i A) B (Function.update τ i true)
  let S₀ := skConfigSet A (insert i B) τ
  have hS₁ : S₁ = S₀ := (skConfigSet_insert_right_eq hiA hiB τ).symm
  have hw₁ (σ : Fin N → Bool) (hσ : σ ∈ S₁) :
      skWeight (skZeroRow g i) h A B σ = Real.exp h * skWeight g h A (insert i B) σ := by
    have hsi : σ i = true := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
    simp only [skWeight_def, skReducedHam_zeroRow g h hiA hiB σ, hsi, isingSpin_true, mul_one,
      Real.exp_add]
    ring
  have hw₂ (σ : Fin N → Bool)
      (hσ : σ ∈ skConfigSet (insert i A) B (Function.update τ i false)) :
      skWeight (skZeroRow g i) h A B σ = Real.exp (-h) * skWeight g h A (insert i B) σ := by
    have hsi : σ i = false := by
      simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
    simp only [skWeight_def, skReducedHam_zeroRow g h hiA hiB σ, hsi, isingSpin_false,
      mul_neg_one, Real.exp_add]
    ring
  refine ⟨?_, ?_⟩
  · change (∑ σ ∈ S₁, skWeight (skZeroRow g i) h A B σ * f σ) =
      Real.exp h * ∑ σ ∈ S₀, skWeight g h A (insert i B) σ * f σ
    rw [Finset.mul_sum, ← hS₁]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [hw₁ σ hσ, mul_assoc]
  · rw [sum_skConfigSet_insert_left_flip hiA hiB τ
        (fun σ ↦ skWeight (skZeroRow g i) h A B σ * f σ)]
    change (∑ σ ∈ S₁, skWeight (skZeroRow g i) h A B (Function.update σ i false) *
        f (Function.update σ i false)) =
      Real.exp (-h) * ∑ σ ∈ S₀, skWeight g h A (insert i B) σ * f σ
    rw [Finset.mul_sum, ← hS₁]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [hw₂ _ (skConfigSet_update_insert_left_mem hiA hiB false hσ),
      skWeight_remove_update g h hiA σ, hf σ false, mul_assoc]

/-- Decoupling identity when row and column `i ∉ A ∪ B` of `g` vanish: for any observable `f`
independent of coordinate `i`, $\langle f \rangle^{[A, B]}(\mathrm{skZeroRow}\, g\, i) =
\langle f \rangle^{[A, B \cup \{i\}]}(g)$. -/
theorem skExpect_zeroRow {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) {A B : Finset (Fin N)}
    {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ σ b, f (Function.update σ i b) = f σ) :
    skExpect (skZeroRow g i) h A B τ f = skExpect g h A (insert i B) τ f := by
  let Z₀ := skPartition g h A (insert i B) τ
  let N₀ := ∑ σ ∈ skConfigSet A (insert i B) τ, skWeight g h A (insert i B) σ * f σ
  have hZ₀pos : 0 < Z₀ := skPartition_pos g h A (insert i B) τ
  have hcpos : 0 < Real.exp h + Real.exp (-h) := by positivity
  have hpart_split := sum_skConfigSet_zeroRow_split g h hiA hiB τ (f := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl)
  have hnum_split := sum_skConfigSet_zeroRow_split g h hiA hiB τ hf
  have hpart : skPartition (skZeroRow g i) h A B τ = (Real.exp h + Real.exp (-h)) * Z₀ := by
    rw [skPartition_def, sum_skConfigSet_insert_left hiA hiB τ (skWeight (skZeroRow g i) h A B)]
    have h1 := hpart_split.1
    have h2 := hpart_split.2
    simp only [mul_one, ← skPartition_def] at h1 h2
    rw [h1, h2, add_mul]
  have hnum : (∑ σ ∈ skConfigSet A B τ, skWeight (skZeroRow g i) h A B σ * f σ) =
      (Real.exp h + Real.exp (-h)) * N₀ := by
    rw [sum_skConfigSet_insert_left hiA hiB τ (fun σ ↦ skWeight (skZeroRow g i) h A B σ * f σ),
      hnum_split.1, hnum_split.2, add_mul]
  rw [skExpect_def, hnum, hpart, skExpect_def]
  change (Real.exp h + Real.exp (-h)) * N₀ / ((Real.exp h + Real.exp (-h)) * Z₀) = N₀ / Z₀
  field_simp [hcpos.ne', hZ₀pos.ne']

/-- Evaluating `skMag (skZeroRow g i) h A B τ j` for `j ≠ i` yields
`skMag g h A (insert i B) τ j`. -/
theorem skMag_zeroRow {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) {A B : Finset (Fin N)}
    {i j : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (hij : j ≠ i) (τ : Fin N → Bool) :
    skMag (skZeroRow g i) h A B τ j = skMag g h A (insert i B) τ j := by
  rw [skMag_def, skMag_def]
  exact skExpect_zeroRow g h hiA hiB τ fun σ b ↦ by rw [Function.update_of_ne hij]

/-- Evaluating `skMag (skZeroRow g i) h A B τ i` for `i ∉ A ∪ B` yields `Real.tanh h`. -/
theorem skMag_zeroRow_self {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) {A B : Finset (Fin N)}
    {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool) :
    skMag (skZeroRow g i) h A B τ i = Real.tanh h := by
  let Z₀ := skPartition g h A (insert i B) τ
  have hZ₀pos : 0 < Z₀ := skPartition_pos g h A (insert i B) τ
  have hcpos : 0 < Real.exp h + Real.exp (-h) := by positivity
  have hsplit := sum_skConfigSet_zeroRow_split g h hiA hiB τ (f := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl)
  simp only [mul_one, ← skPartition_def] at hsplit
  have hsum1 :
      (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i true),
        skWeight (skZeroRow g i) h A B σ) = Real.exp h * Z₀ := hsplit.1
  have hsum2 :
      (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i false),
        skWeight (skZeroRow g i) h A B σ) = Real.exp (-h) * Z₀ := hsplit.2
  have hnum :
      (∑ σ ∈ skConfigSet A B τ, skWeight (skZeroRow g i) h A B σ * isingSpin (σ i)) =
      (Real.exp h - Real.exp (-h)) * Z₀ := by
    rw [sum_skConfigSet_insert_left hiA hiB τ
      (fun σ ↦ skWeight (skZeroRow g i) h A B σ * isingSpin (σ i))]
    have hs1 :
        (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i true),
          skWeight (skZeroRow g i) h A B σ * isingSpin (σ i)) = Real.exp h * Z₀ := by
      have heq :
          (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i true),
            skWeight (skZeroRow g i) h A B σ * isingSpin (σ i)) =
          ∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i true),
            skWeight (skZeroRow g i) h A B σ :=
        Finset.sum_congr rfl fun σ hσ ↦ by
          have hsi : σ i = true := by
            simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
          simp [hsi]
      rw [heq, hsum1]
    have hs2 :
        (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i false),
          skWeight (skZeroRow g i) h A B σ * isingSpin (σ i)) = -(Real.exp (-h) * Z₀) := by
      have heq :
          (∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i false),
            skWeight (skZeroRow g i) h A B σ * isingSpin (σ i)) =
          -∑ σ ∈ skConfigSet (insert i A) B (Function.update τ i false),
            skWeight (skZeroRow g i) h A B σ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun σ hσ ↦ by
          have hsi : σ i = false := by
            simpa using (mem_skConfigSet (insert i A) B _ _).mp hσ |>.1 i (mem_insert_self i A)
          simp [hsi]
      rw [heq, hsum2]
    rw [hs1, hs2]; ring
  have hpart : skPartition (skZeroRow g i) h A B τ = (Real.exp h + Real.exp (-h)) * Z₀ := by
    rw [skPartition_def, sum_skConfigSet_insert_left hiA hiB τ (skWeight (skZeroRow g i) h A B),
      hsum1, hsum2]
    ring
  rw [skMag_def, skExpect_def, hnum, hpart, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp [hcpos.ne', hZ₀pos.ne']

/-- Evaluating `skTwoPt (skZeroRow g i) h A B τ j k` for `j ≠ i, k ≠ i` yields
`skTwoPt g h A (insert i B) τ j k`. -/
theorem skTwoPt_zeroRow {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) {A B : Finset (Fin N)}
    {i j k : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (hij : j ≠ i) (hik : k ≠ i)
    (τ : Fin N → Bool) :
    skTwoPt (skZeroRow g i) h A B τ j k = skTwoPt g h A (insert i B) τ j k := by
  rw [skTwoPt_def, skTwoPt_def, skMag_zeroRow g h hiA hiB hij, skMag_zeroRow g h hiA hiB hik]
  congr 1
  exact skExpect_zeroRow g h hiA hiB τ fun σ b ↦ by
    rw [Function.update_of_ne hij, Function.update_of_ne hik]

/-- Evaluating `skThreePt (skZeroRow g i) h A B τ j k l` for `j, k, l ≠ i` yields
`skThreePt g h A (insert i B) τ j k l`. -/
theorem skThreePt_zeroRow {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) {A B : Finset (Fin N)}
    {i j k l : Fin N} (hiA : i ∉ A) (hiB : i ∉ B)
    (hij : j ≠ i) (hik : k ≠ i) (hil : l ≠ i) (τ : Fin N → Bool) :
    skThreePt (skZeroRow g i) h A B τ j k l = skThreePt g h A (insert i B) τ j k l := by
  rw [skThreePt_def, skThreePt_def, skMag_zeroRow g h hiA hiB hij,
    skMag_zeroRow g h hiA hiB hik, skMag_zeroRow g h hiA hiB hil]
  exact skExpect_zeroRow g h hiA hiB τ fun σ b ↦ by
    rw [Function.update_of_ne hij, Function.update_of_ne hik, Function.update_of_ne hil]

end ZeroRowDecoupling

end Papers.arxiv_2102_10178
