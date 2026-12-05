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
public import Papers.arxiv_2102_10178.OverlapFixedPoint

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2102_10178.CavityBounds
import Papers.arxiv_2102_10178.CorrelationDecayThreePt
import Papers.arxiv_2102_10178.DerivBounds
import Papers.arxiv_2102_10178.HierarchicalMagTAP
import Papers.arxiv_2102_10178.OverlapConcentration

/-!
# Classical TAP Equations for SK Magnetizations ($t < \log 2$)

Two-replica representation of the empirical overlap $q_N = \langle R_{1,2} \rangle^{\otimes 2}$
and high-temperature $L^2$ classical Thouless–Anderson–Palmer (TAP) equations for finite-volume
Sherrington–Kirkpatrick (SK) magnetizations at $0 \le t < \log 2$, both with the empirical overlap
$q_N$ (`skOverlapMean`) at rate $O(N^{-1})$ and with `skTapOverlap t h` at rate $O(N^{-1/2})$,
together with their `HasLaw` transfers under standard Lean axioms.

## Main declarations

- **Two-replica overlap identity**:
  `Papers.arxiv_2102_10178.skReplicaOverlap`,
  `Papers.arxiv_2102_10178.skReplicaOverlap_def`,
  `Papers.arxiv_2102_10178.skOverlapMean_eq_replica_expect`.
- **Classical magnetization TAP equations**:
  `Papers.arxiv_2102_10178.sk_tap_mag_equation`,
  `Papers.arxiv_2102_10178.sk_tap_mag_equation_of_hasLaw`,
  `Papers.arxiv_2102_10178.sk_tap_mag_equation_fixedPt`,
  `Papers.arxiv_2102_10178.sk_tap_mag_equation_fixedPt_of_hasLaw`.

## Source correspondence

In `main.tex`:
- Section 1 (lines 159 and 197, $R_{1,2}(\sigma^1, \sigma^2)$ and
  $q_N = \langle R_{1,2} \rangle$): `skReplicaOverlap`, `skOverlapMean_eq_replica_expect`.
- Section 1 & Section 5 (`cor:main`, `eq:TAP1`, lines 228–231, 240, 585–656):
  `sk_tap_mag_equation`, `sk_tap_mag_equation_of_hasLaw`, `sk_tap_mag_equation_fixedPt`,
  `sk_tap_mag_equation_fixedPt_of_hasLaw`.

To bound $\mathbb{E}[(\sum_{k \ne i} g_{ik}^2 (m_k m_{ik})(g_{ik} = 0))^2]$ (`main.tex` lines
636–637), we apply Cauchy–Schwarz across $k \ne i$ first and decouple $g_{ik}^4$ from
$m_{ik}^2(g_{ik} = 0)$ separately for each $k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section ReplicaOverlap

private lemma skExpect_sum_tm {N : ℕ} {ι : Type*} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (s : Finset ι)
    (F : ι → (Fin N → Bool) → ℝ) :
    skExpect g h A B τ (fun σ ↦ ∑ i ∈ s, F i σ) =
      ∑ i ∈ s, skExpect g h A B τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [skExpect_add, ih]

/-- Two-replica spin overlap
$R_{1,2}(\sigma^1, \sigma^2) = N^{-1} \sum_{i=1}^N \sigma_i^1 \sigma_i^2$ on Boolean spin
configurations $\sigma_1, \sigma_2 \in \{\mathrm{false}, \mathrm{true}\}^N$. -/
noncomputable def skReplicaOverlap {N : ℕ} (σ₁ σ₂ : Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i)

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skReplicaOverlap`. -/
theorem skReplicaOverlap_def {N : ℕ} (σ₁ σ₂ : Fin N → Bool) :
    skReplicaOverlap σ₁ σ₂ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ₁ i) * isingSpin (σ₂ i) := rfl

/-- Exact two-replica Gibbs expectation identity
$q_N = N^{-1} \sum_{i=1}^N m_i^2 = \langle R_{1,2}(\sigma^1, \sigma^2) \rangle^{\otimes 2}$
expressing `skOverlapMean` as the iterated Gibbs expectation of `skReplicaOverlap`. -/
theorem skOverlapMean_eq_replica_expect {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ) :
    skOverlapMean g h =
      skExpect g h ∅ ∅ (fun _ ↦ true) (fun σ₁ ↦
        skExpect g h ∅ ∅ (fun _ ↦ true) (fun σ₂ ↦ skReplicaOverlap σ₁ σ₂)) := by
  have hinner (σ₁ : Fin N → Bool) :
      skExpect g h ∅ ∅ (fun _ ↦ true) (fun σ₂ ↦ skReplicaOverlap σ₁ σ₂) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ₁ i) * skMag g h ∅ ∅ (fun _ ↦ true) i := by
    simp_rw [skReplicaOverlap_def]
    rw [skExpect_smul, skExpect_sum_tm]
    simp_rw [skExpect_smul, ← skMag_def]
  simp_rw [hinner]
  rw [skExpect_smul, skExpect_sum_tm, skOverlapMean_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun σ₁ : Fin N → Bool ↦ isingSpin (σ₁ i) * skMag g h ∅ ∅ (fun _ ↦ true) i) =
      fun σ₁ ↦ skMag g h ∅ ∅ (fun _ ↦ true) i * isingSpin (σ₁ i) from
        funext fun _ ↦ mul_comm _ _,
    skExpect_smul, ← skMag_def, sq]

end ReplicaOverlap

section Helpers

private noncomputable abbrev skUnif {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) :
    Fin N → Fin N → ℝ :=
  skScaledMatrix (fun _ ↦ t) w

private lemma int_pdb {N : ℕ} (s : SKBond N → ℝ) {Φ : (Fin N → Fin N → ℝ) → ℝ}
    (hΦ : PolyDerivBounded Φ) : Integrable (fun w ↦ Φ (skScaledMatrix s w)) (skStdMeasure N) :=
  integrable_comp_skScaledMatrix_of_polyDerivBounded s hΦ

private lemma integrable_of_cont_bd_tm {N : ℕ} {f : (SKBond N → ℝ) → ℝ} (hf : Continuous f)
    {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma log_two_lt_one_tm : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])

private lemma abs_sub_le_of_deriv1 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M : ℝ}
    (hM : ∀ y, |deriv f y| ≤ M) (a b : ℝ) : |f b - f a| ≤ M * |b - a| := by
  have hlt {u v : ℝ} (huv : u < v) : |f v - f u| ≤ M * |v - u| := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (deriv f) huv hf.continuous.continuousOn
      fun z _ ↦ (hf.differentiable one_ne_zero z).hasDerivAt
    rw [show f v - f u = deriv f c * (v - u) by
      rw [hc, div_mul_cancel₀ _ (sub_pos.mpr huv).ne'], abs_mul]
    exact mul_le_mul_of_nonneg_right (hM c) (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt hab
  · simp
  · rw [abs_sub_comm (f b), abs_sub_comm b]; exact hlt hba

private lemma abs_tanh_sub_tanh_le_tm (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  simpa only [one_mul] using abs_sub_le_of_deriv1 Real.contDiff_tanh (M := 1) (fun z ↦ by
    rw [(Real.hasDerivAt_tanh z).deriv, abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh z]) (by positivity)) y x

private lemma abs_sub_linear_le_of_deriv2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M : ℝ}
    (hM : ∀ y, |deriv (deriv f) y| ≤ M) (y₀ : ℝ) : |f y₀ - f 0 - y₀ * deriv f 0| ≤ M * y₀ ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hstep {c : ℝ} (hc : |c| ≤ |y₀|) (heq : f y₀ - f 0 = y₀ * deriv f c) :
      |f y₀ - f 0 - y₀ * deriv f 0| ≤ M * y₀ ^ 2 := by
    rw [show f y₀ - f 0 - y₀ * deriv f 0 = y₀ * (deriv f c - deriv f 0) by linarith, abs_mul]
    have h1 := abs_sub_le_of_deriv1 (hf.deriv' (n := 1)) hM 0 c; rw [sub_zero] at h1
    calc |y₀| * |deriv f c - deriv f 0| ≤ |y₀| * (M * |c|) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |y₀| * (M * |y₀|) := by gcongr
      _ = M * y₀ ^ 2 := by rw [← sq_abs y₀]; ring
  rcases lt_trichotomy y₀ 0 with hy | rfl | hy
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f (deriv f) hy hf.continuous.continuousOn
      fun z _ ↦ (hf.differentiable two_ne_zero z).hasDerivAt
    have hd : f 0 - f y₀ = deriv f c * (0 - y₀) := by
      rw [hs, div_mul_cancel₀ _ (sub_pos.mpr hy).ne']
    exact hstep (by rw [abs_of_neg hc.2, abs_of_neg hy]; linarith [hc.1]) (by linarith)
  · simp
  · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope f (deriv f) hy hf.continuous.continuousOn
      fun z _ ↦ (hf.differentiable two_ne_zero z).hasDerivAt
    have hd : f y₀ - f 0 = deriv f c * y₀ := by rw [hs, sub_zero, div_mul_cancel₀ _ hy.ne']
    exact hstep (by rw [abs_of_pos hc.1, abs_of_pos hy]; exact hc.2.le) (by linarith)

private lemma continuous_skOverlapMean_tm {N : ℕ} (h : ℝ) :
    Continuous (fun M : Fin N → Fin N → ℝ ↦ skOverlapMean M h) := by
  simp_rw [funext fun M ↦ skOverlapMean_def M h]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    (contDiff_skMag (n := 0) h ∅ ∅ (fun _ ↦ true) k).continuous.pow 2)

private lemma continuous_skTapField {N : ℕ} (t h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    {q : (Fin N → Fin N → ℝ) → ℝ} (hq : Continuous q) :
    Continuous (fun M : Fin N → Fin N → ℝ ↦ h + ∑ j ∈ Finset.univ.erase i,
      M i j * skMag M h ∅ ∅ τ j - t * (1 - q M) * skMag M h ∅ ∅ τ i) :=
  (continuous_const.add (continuous_finsetSum _ fun j _ ↦
    (by fun_prop : Continuous fun M : Fin N → Fin N → ℝ ↦ M i j).mul
      (contDiff_skMag (n := 0) h ∅ ∅ τ j).continuous)).sub
    ((continuous_const.mul (continuous_const.sub hq)).mul
      (contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous)

private lemma skBondUpdate_comm {N : ℕ} (g : Fin N → Fin N → ℝ) {i k l : Fin N}
    (hkl : k ≠ l) (y z : ℝ) :
    skBondUpdate (skBondUpdate g i k y) i l z = skBondUpdate (skBondUpdate g i l z) i k y := by
  ext a b; simp only [skBondUpdate_def]; split_ifs with h1 h2 h2 <;> try rfl
  exfalso; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hkl h4.symm
  · exact hkl (h4.trans h3).symm
  · exact hkl (h3.trans h4).symm
  · exact hkl h3.symm

private lemma integral_skUnif_pow_mul_zeroUpdate {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    {i k : Fin N} (hki : k ≠ i) (m : ℕ) {Φ : (Fin N → Fin N → ℝ) → ℝ}
    (hΦ : PolyDerivBounded Φ) :
    ∫ w, skUnif t w i k ^ (2 * m) * Φ (skBondUpdate (skUnif t w) i k 0) ∂skStdMeasure N =
      ((t / N) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ)) *
        ∫ w, Φ (skBondUpdate (skUnif t w) i k 0) ∂skStdMeasure N := by
  let e := skBondOfNe hki; let A : ℝ → ℝ := fun x ↦ (√(t / N) * x) ^ (2 * m)
  let B : (SKBond N → ℝ) → ℝ := fun w ↦ Φ (skBondUpdate (skUnif t w) i k 0)
  have heq : (fun w ↦ skUnif t w i k ^ (2 * m) * Φ (skBondUpdate (skUnif t w) i k 0)) =
      fun w ↦ A (w e) * B w := funext fun w ↦ by
    dsimp only [A, B, e]; rw [skUnif, skScaledMatrix_def, skSymMatrix_skBondOfNe _ hki]
  have hAB : Integrable (fun w ↦ A (w e) * B w) (skStdMeasure N) := by
    rw [← heq]
    exact int_pdb _ (((polyDerivBounded_entry i k).pow (2 * m)).mul
      (hΦ.comp_clm (skBondUpdateZeroCLM i k)))
  have hB_ind (w : SKBond N → ℝ) (y : ℝ) : B (Function.update w e y) = B w := by
    dsimp [B, skUnif]; rw [skScaledMatrix_def, skScaledMatrix_def]
    have hfn : (fun e' : SKBond N ↦ √(t / N) * Function.update w e y e') =
        Function.update (fun e' ↦ √(t / N) * w e') e (√(t / N) * y) := by
      ext e'; by_cases he : e' = e <;> simp [he]
    rw [hfn, skSymMatrix_update, skBondUpdate_skBondOfNe, skBondUpdate_idem]
  have hsplit : ∫ w, A (w e) * B w ∂skStdMeasure N =
      (∫ w, A (w e) ∂skStdMeasure N) * ∫ w, B w ∂skStdMeasure N := by
    rw [skStdMeasure_def, ← TauCeti.integral_integral_update_pi (fun _ ↦ gaussianReal 0 1) e hAB]
    simp_rw [Function.update_self, hB_ind, integral_mul_const]
    rw [integral_const_mul, ← skStdMeasure_def]; congr 1
    exact ((hasLaw_eval_skStdMeasure e).integral_comp
      (by fun_prop : Measurable A).aestronglyMeasurable).symm
  have hsq : √(t / N) ^ (2 * m) = (t / N) ^ m := by
    rw [pow_mul, Real.sq_sqrt (div_nonneg ht0 (Nat.cast_nonneg N))]
  rw [heq, hsplit]; simp_rw [A, mul_pow, hsq, integral_const_mul,
    integral_eval_pow_two_mul_skStdMeasure e m]; rfl

private lemma integral_skUnif_entry_pow {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) {i k : Fin N}
    (hki : k ≠ i) (m : ℕ) :
    ∫ w, skUnif t w i k ^ (2 * m) ∂skStdMeasure N =
      (t / N) ^ m * (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
  simpa [measureReal_def] using
    integral_skUnif_pow_mul_zeroUpdate ht0 hki m (polyDerivBounded_const (1 : ℝ))

private lemma integral_sum_erase_sq_le {N : ℕ} (i : Fin N) {f g : Fin N → (SKBond N → ℝ) → ℝ}
    (hf : Integrable (fun w ↦ (∑ k ∈ Finset.univ.erase i, f k w) ^ 2) (skStdMeasure N))
    (hg : ∀ k ∈ Finset.univ.erase i, Integrable (g k) (skStdMeasure N))
    (hpt : ∀ w, ∀ k ∈ Finset.univ.erase i, f k w ^ 2 ≤ g k w) :
    ∫ w, (∑ k ∈ Finset.univ.erase i, f k w) ^ 2 ∂skStdMeasure N ≤
      (N : ℝ) * ∑ k ∈ Finset.univ.erase i, ∫ w, g k w ∂skStdMeasure N := by
  let s := Finset.univ.erase i
  have hcard : (s.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
  have him := integral_mono hf ((integrable_finsetSum s hg).const_mul (N : ℝ)) fun w ↦
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun k ↦ f k w)).trans
      (mul_le_mul hcard (Finset.sum_le_sum (hpt w))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N))
  rwa [integral_const_mul, integral_finsetSum s hg] at him

private lemma integral_sum_sq_le_of_diag_off {N : ℕ} (hN : 0 < N) (s : Finset (Fin N))
    (f : Fin N → (SKBond N → ℝ) → ℝ)
    (hf2 : ∀ k ∈ s, Integrable (fun w ↦ f k w ^ 2) (skStdMeasure N))
    (hff : ∀ k ∈ s, ∀ l ∈ s.erase k, Integrable (fun w ↦ f k w * f l w) (skStdMeasure N))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdiag : ∀ k ∈ s, ∫ w, f k w ^ 2 ∂skStdMeasure N ≤ A / (N : ℝ) ^ 2)
    (hoff : ∀ k ∈ s, ∀ l ∈ s.erase k,
      ∫ w, f k w * f l w ∂skStdMeasure N ≤ B / (N : ℝ) ^ 3) :
    ∫ w, (∑ k ∈ s, f k w) ^ 2 ∂skStdMeasure N ≤ (A + B) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard (u : Finset (Fin N)) : (u.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ u).trans_eq (Fintype.card_fin N)
  have hsplit (w : SKBond N → ℝ) :
      (∑ k ∈ s, f k w) ^ 2 = (∑ k ∈ s, f k w ^ 2) + ∑ k ∈ s, ∑ l ∈ s.erase k, f k w * f l w := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k hk ↦ by
      rw [← Finset.add_sum_erase s (fun l ↦ f k w * f l w) hk, ← sq], Finset.sum_add_distrib]
  simp_rw [hsplit]
  rw [integral_add (integrable_finsetSum s hf2)
      (integrable_finsetSum s fun k hk ↦ integrable_finsetSum (s.erase k) (hff k hk)),
    integral_finsetSum s hf2,
    integral_finsetSum s fun k hk ↦ integrable_finsetSum (s.erase k) (hff k hk)]
  have hd : (∑ k ∈ s, ∫ w, f k w ^ 2 ∂skStdMeasure N) ≤ A / (N : ℝ) :=
    ((Finset.sum_le_sum hdiag).trans (by
      simpa using mul_le_mul_of_nonneg_right (hcard s) (by positivity))).trans_eq
      (by field_simp [hNpos.ne'])
  have ho : (∑ k ∈ s, ∫ w, ∑ l ∈ s.erase k, f k w * f l w ∂skStdMeasure N) ≤ B / (N : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ integral_finsetSum (s.erase k) (hff k hk)]
    calc ∑ k ∈ s, ∑ l ∈ s.erase k, ∫ w, f k w * f l w ∂skStdMeasure N
        ≤ ∑ _ ∈ s, (N : ℝ) * (B / (N : ℝ) ^ 3) := Finset.sum_le_sum fun k hk ↦
          (Finset.sum_le_sum (hoff k hk)).trans
            (by simpa using mul_le_mul_of_nonneg_right (hcard (s.erase k)) (by positivity))
      _ ≤ (N : ℝ) * ((N : ℝ) * (B / (N : ℝ) ^ 3)) := by
          simpa using mul_le_mul_of_nonneg_right (hcard s) (by positivity)
      _ = B / (N : ℝ) := by field_simp [hNpos.ne']
  exact (add_le_add hd ho).trans_eq (by ring)

private lemma deriv_bondUpdate_unif_eq_fderiv {N : ℕ} (t : ℝ) (w : SKBond N → ℝ)
    {i l : Fin N} (hli : l ≠ i) {Φ : (Fin N → Fin N → ℝ) → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    deriv (fun y ↦ Φ (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l) =
      fderiv ℝ Φ (skUnif t w) (skBasisSym (skBondOfNe hli)) := by
  let e := skBondOfNe hli; let u : SKBond N → ℝ := fun e' ↦ √(t / N) * w e'; let g := skUnif t w
  have hline (y : ℝ) : skBondUpdate g i l y = (g - g i l • skBasisSym e) + y • skBasisSym e := by
    have h1 := skBondUpdate_skSymMatrix_eq_add_smul u e (y - u e)
    have hug : u e = g i l := (skSymMatrix_skBondOfNe u hli).symm
    rw [skBondUpdate_skBondOfNe, hug, show g i l + (y - g i l) = y by ring, sub_smul] at h1
    change skBondUpdate g i l y = g + (y • skBasisSym e - g i l • skBasisSym e) at h1
    rw [h1]; abel
  have hd : HasDerivAt (fun y : ℝ ↦ skBondUpdate g i l y) (skBasisSym e) (g i l) := by
    simp_rw [hline]
    simpa using ((hasDerivAt_id (g i l)).smul_const (skBasisSym e)).const_add
      (g - g i l • skBasisSym e)
  have h := (((hΦ.differentiable one_ne_zero
    (skBondUpdate g i l (g i l))).hasFDerivAt).comp_hasDerivAt (g i l) hd).deriv
  rwa [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) i l] at h

private lemma integral_entry_sq_sub_mul_eq {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) {i k : Fin N}
    (hki : k ≠ i) {F : (Fin N → Fin N → ℝ) → ℝ} (hF : PolyDerivBounded F)
    (hd_int : Integrable (fun w ↦ skUnif t w i k *
      deriv (fun y ↦ F (skBondUpdate (skUnif t w) i k y)) (skUnif t w i k)) (skStdMeasure N)) :
    ∫ w, (skUnif t w i k ^ 2 - t / N) * F (skUnif t w) ∂skStdMeasure N =
      (t / N) * ∫ w, skUnif t w i k *
        deriv (fun y ↦ F (skBondUpdate (skUnif t w) i k y)) (skUnif t w i k) ∂skStdMeasure N := by
  let H (g : Fin N → Fin N → ℝ) : ℝ := g i k * F g
  have hH : PolyDerivBounded H := (polyDerivBounded_entry i k).mul hF
  have hH_d (w : SKBond N → ℝ) :
      deriv (fun y ↦ H (skBondUpdate (skUnif t w) i k y)) (skUnif t w i k) =
        F (skUnif t w) + skUnif t w i k *
          deriv (fun y ↦ F (skBondUpdate (skUnif t w) i k y)) (skUnif t w i k) := by
    let g := skUnif t w
    have hsym := skScaledMatrix_symm (fun _ ↦ t) w
    have hFd := ((hF.contDiff_one.comp (contDiff_skBondUpdate g i k)).differentiable
      one_ne_zero (g i k)).hasDerivAt
    have hfn : (fun y ↦ H (skBondUpdate g i k y)) = fun y ↦ id y * (F ∘ skBondUpdate g i k) y :=
      funext fun y ↦ by dsimp only [H, id_eq, Function.comp_def]; rw [skBondUpdate_self_entry]
    rw [hfn, ((hasDerivAt_id (g i k)).fun_mul hFd).deriv]
    simp only [g, skUnif, one_mul, id_eq, Function.comp_def, skBondUpdate_apply_self hsym i k]
  have hHI := int_pdb (fun _ ↦ t) ((polyDerivBounded_entry i k).mul hH)
  have hFI := int_pdb (fun _ ↦ t) hF
  rw [show (fun w ↦ (skUnif t w i k ^ 2 - t / N) * F (skUnif t w)) =
      fun w ↦ skUnif t w i k * H (skUnif t w) - (t / N) * F (skUnif t w) from
        funext fun w ↦ by dsimp [H]; ring,
    integral_sub hHI (hFI.const_mul _),
    integral_skScaledMatrix_entry_mul_of_polyDerivBounded (fun _ ↦ ht0) hki hH,
    skSymMatrix_skBondOfNe _ hki]
  simp_rw [hH_d]; rw [integral_add hFI hd_int, integral_const_mul]; ring

private lemma sum_one_sub_skMag_sq {N : ℕ} (hN : 0 < N) (g : Fin N → Fin N → ℝ) (h : ℝ)
    (τ : Fin N → Bool) :
    (∑ k : Fin N, (1 - skMag g h ∅ ∅ τ k ^ 2)) = (N : ℝ) * (1 - skOverlapMean g h) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq : (∑ k : Fin N, skMag g h ∅ ∅ τ k ^ 2) =
      ∑ k : Fin N, skMag g h ∅ ∅ (fun _ ↦ true) k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [skMag_def, skMag_def, skExpect_empty_left]
  rw [skOverlapMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, heq]; field_simp [hNpos.ne']

end Helpers

section RemainderAndCrossTerms

private noncomputable def tapCavDiff {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (k i : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  skMag g h ∅ ∅ τ k - skMag g h ∅ {i} τ k

private noncomputable def tapRem {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  tapCavDiff h τ k i g - g i k * skMag g h ∅ ∅ τ i * (1 - skMag g h ∅ ∅ τ k ^ 2) -
    tapCavDiff h τ k i (skBondUpdate g i k 0) +
    g i k * skMag (skBondUpdate g i k 0) h ∅ ∅ τ k * skTwoPt (skBondUpdate g i k 0) h ∅ ∅ τ i k

private noncomputable def skDerivMag {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k a : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  skMag g h ∅ ∅ τ i * skTwoPt g h ∅ ∅ τ k a +
    skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ i a + skThreePt g h ∅ ∅ τ i k a

private lemma pdb_tapCavDiff {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (k i : Fin N) :
    PolyDerivBounded (tapCavDiff h τ k i) :=
  (polyDerivBounded_skMag h ∅ ∅ τ k).sub (polyDerivBounded_skMag h ∅ {i} τ k)

private lemma pdb_tapRem {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k : Fin N) :
    PolyDerivBounded (tapRem h τ i k) :=
  (((pdb_tapCavDiff h τ k i).sub
    (((polyDerivBounded_entry i k).mul (polyDerivBounded_skMag h ∅ ∅ τ i)).mul
      ((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ k).sq))).sub
    ((pdb_tapCavDiff h τ k i).comp_clm (skBondUpdateZeroCLM i k))).add
    (((polyDerivBounded_entry i k).mul
      ((polyDerivBounded_skMag h ∅ ∅ τ k).comp_clm (skBondUpdateZeroCLM i k))).mul
      ((polyDerivBounded_skTwoPt h ∅ ∅ τ i k).comp_clm (skBondUpdateZeroCLM i k)))

private lemma pdb_skDerivMag {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k a : Fin N) :
    PolyDerivBounded (skDerivMag h τ i k a) :=
  (((polyDerivBounded_skMag h ∅ ∅ τ i).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ k a)).add
    ((polyDerivBounded_skMag h ∅ ∅ τ k).mul (polyDerivBounded_skTwoPt h ∅ ∅ τ i a))).add
    (polyDerivBounded_skThreePt h ∅ ∅ τ i k a)

private lemma skMag_cav_bondUpdate_const {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k : Fin N} (hki : k ≠ i)
    (τ : Fin N → Bool) (a : Fin N) (y : ℝ) :
    skMag (skBondUpdate g i k y) h ∅ {i} τ a = skMag g h ∅ {i} τ a := by
  have hiB : i ∈ ({i} : Finset (Fin N)) \ ∅ := mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩
  have h1 := skMag_bondUpdate_of_mem_right g h hki.symm (Or.inl hiB) τ a (g i k)
  rw [skBondUpdate_apply_self hsym i k] at h1
  exact (skMag_bondUpdate_of_mem_right g h hki.symm (Or.inl hiB) τ a y).trans h1.symm

private lemma abs_tapRem_le {N : ℕ} {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b)
    (h : ℝ) {i k : Fin N} (hki : k ≠ i) (τ : Fin N → Bool) :
    |tapRem h τ i k g| ≤ 12 * g i k ^ 2 := by
  let φ (y : ℝ) := skMag (skBondUpdate g i k y) h ∅ ∅ τ k
  let μ (y : ℝ) := skMag (skBondUpdate g i k y) h ∅ ∅ τ i
  let ψ (y : ℝ) := μ y * (1 - φ y ^ 2)
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_skMag h ∅ ∅ τ k).comp (contDiff_skBondUpdate g i k)
  have hμ_cd : ContDiff ℝ 1 μ := (contDiff_skMag h ∅ ∅ τ i).comp (contDiff_skBondUpdate g i k)
  have hφ_d0 : HasDerivAt φ (ψ 0 - φ 0 * skTwoPt (skBondUpdate g i k 0) h ∅ ∅ τ i k) 0 := by
    refine (hasDerivAt_skMag_bondUpdate g h hki.symm (by simp : i ∉ (∅ : Finset (Fin N)) ∪ ∅)
      (by simp : k ∉ (∅ : Finset (Fin N)) ∪ ∅) τ k 0).congr_deriv ?_
    dsimp [ψ, μ, φ]; rw [skTwoPt_self, skThreePt_self_snd_thd]; ring
  have hψ_d (y : ℝ) : |deriv ψ y| ≤ 6 := by
    rw [((hμ_cd.differentiable one_ne_zero y).hasDerivAt.fun_mul
      (((hφ_cd.differentiable two_ne_zero y).hasDerivAt.fun_pow 2).const_sub 1)).deriv]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hμ1 : |μ y| ≤ 1 := abs_skMag_le_one _ h ∅ ∅ τ i
    have hφ1 : |φ y| ≤ 1 := abs_skMag_le_one _ h ∅ ∅ τ k
    have hdμ : |deriv μ y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h ∅ ∅ i k τ i y
    have hdφ : |deriv φ y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h ∅ ∅ i k τ k y
    have h1φ : |1 - φ y ^ 2| ≤ 1 := by
      have := abs_le.mp hφ1; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (φ y)]
    have ha : |deriv μ y * (1 - φ y ^ 2)| ≤ 2 := by
      rw [abs_mul]; exact (mul_le_mul hdμ h1φ (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
    have hb : |μ y * -(2 * φ y * deriv φ y)| ≤ 4 := by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two]
      exact (mul_le_mul hμ1 (mul_le_mul (mul_le_mul_of_nonneg_left hφ1 zero_le_two) hdφ
        (abs_nonneg _) (by positivity)) (by positivity) zero_le_one).trans_eq (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hrem : tapRem h τ i k g = (φ (g i k) - φ 0 - g i k * deriv φ 0) -
      g i k * (ψ (g i k) - ψ 0) := by
    dsimp only [tapRem, tapCavDiff, φ, ψ, μ]
    rw [skBondUpdate_apply_self hsym i k, skMag_cav_bondUpdate_const hsym h hki τ k 0,
      hφ_d0.deriv]; dsimp only [ψ, μ, φ]; ring
  have h1 := abs_sub_linear_le_of_deriv2 hφ_cd
    (fun y ↦ abs_deriv_deriv_skMag_bondUpdate_le g h ∅ ∅ i k τ k y) (g i k)
  have h2 := abs_sub_le_of_deriv1 (hμ_cd.mul (contDiff_const.sub ((hφ_cd.of_le one_le_two).pow 2)))
    hψ_d 0 (g i k)
  rw [sub_zero] at h2
  have hm : |g i k| * |ψ (g i k) - ψ 0| ≤ 6 * g i k ^ 2 :=
    (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by rw [← sq_abs (g i k)]; ring)
  rw [hrem]; exact (abs_sub _ _).trans (by rw [abs_mul]; linarith)

private lemma integral_tapRem_sum_sq_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    (h : ℝ) (τ : Fin N → Bool) (i : Fin N) :
    ∫ w, (∑ k ∈ Finset.univ.erase i, skUnif t w i k * tapRem h τ i k (skUnif t w)) ^ 2
      ∂skStdMeasure N ≤ 2160 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_tm
  let s := Finset.univ.erase i
  have him := integral_sum_erase_sq_le i
    (f := fun k w ↦ skUnif t w i k * tapRem h τ i k (skUnif t w))
    (g := fun k w ↦ 144 * skUnif t w i k ^ 6)
    (int_pdb _ (polyDerivBounded_sum s fun k _ ↦
      (polyDerivBounded_entry i k).mul (pdb_tapRem h τ i k)).sq)
    (fun k _ ↦ (int_pdb _ ((polyDerivBounded_entry i k).pow 6)).const_mul 144)
    fun w k hk ↦ by
      have hr := abs_tapRem_le (skScaledMatrix_symm (fun _ ↦ t) w) h (Finset.ne_of_mem_erase hk) τ
      have hsq : tapRem h τ i k (skUnif t w) ^ 2 ≤ 144 * skUnif t w i k ^ 4 := by
        rw [← sq_abs (tapRem h τ i k (skUnif t w))]
        exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans_eq (by ring)
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)
  have hcard : (s.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
  have hsum : (∑ k ∈ s, ∫ w, 144 * skUnif t w i k ^ 6 ∂skStdMeasure N) ≤
      (N : ℝ) * (2160 * (t / N) ^ 3) := by
    have ht (k : Fin N) (hk : k ∈ s) :
        ∫ w, 144 * skUnif t w i k ^ 6 ∂skStdMeasure N = 2160 * (t / N) ^ 3 := by
      have h6 := integral_skUnif_entry_pow ht0 (Finset.ne_of_mem_erase hk) 3
      have hdf : (Nat.doubleFactorial (2 * 3 - 1) : ℝ) = 15 := by norm_num
      rw [integral_const_mul, show (6 : ℕ) = 2 * 3 from rfl, h6, hdf]; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have ht3 : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
  calc _ ≤ (N : ℝ) * ((N : ℝ) * (2160 * (t / N) ^ 3)) :=
        him.trans (mul_le_mul_of_nonneg_left hsum hNpos.le)
    _ = 2160 * t ^ 3 / (N : ℝ) := by field_simp [hNpos.ne']
    _ ≤ 2160 * 1 / (N : ℝ) := by gcongr
    _ = 2160 / (N : ℝ) := by ring

private lemma integral_twoPt_zero_sum_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (∑ k ∈ Finset.univ.erase i, skUnif t w i k ^ 2 *
        skMag (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ k *
        skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k) ^ 2 ∂skStdMeasure N ≤
        C / (N : ℝ) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_sq_integral_le ht0 ht1
  refine ⟨3 * C₂, by positivity, fun N h τ i ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_tm
  let s := Finset.univ.erase i
  have him := integral_sum_erase_sq_le i
    (f := fun k w ↦ skUnif t w i k ^ 2 * skMag (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ k *
      skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k)
    (g := fun k w ↦ skUnif t w i k ^ 4 * skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k ^ 2)
    (int_pdb _ (polyDerivBounded_sum s fun k _ ↦ ((polyDerivBounded_entry i k).sq.mul
      ((polyDerivBounded_skMag h ∅ ∅ τ k).comp_clm (skBondUpdateZeroCLM i k))).mul
      ((polyDerivBounded_skTwoPt h ∅ ∅ τ i k).comp_clm (skBondUpdateZeroCLM i k))).sq)
    (fun k _ ↦ int_pdb _ (((polyDerivBounded_entry i k).pow 4).mul
      ((polyDerivBounded_skTwoPt h ∅ ∅ τ i k).comp_clm (skBondUpdateZeroCLM i k)).sq))
    fun w k _ ↦ by
      have hm1 : skMag (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ k ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp (abs_skMag_le_one (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ k)]
      calc _ = skUnif t w i k ^ 4 * skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k ^ 2 *
              skMag (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ k ^ 2 := by ring
        _ ≤ skUnif t w i k ^ 4 * skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ = _ := mul_one _
  have hterm (k : Fin N) (hk : k ∈ s) :
      ∫ w, skUnif t w i k ^ 4 * skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k ^ 2
        ∂skStdMeasure N ≤ 3 * (t / N) ^ 2 * (C₂ / N) := by
    have hki := Finset.ne_of_mem_erase hk
    have hsp := integral_skUnif_pow_mul_zeroUpdate ht0 hki 2
      (polyDerivBounded_skTwoPt h ∅ ∅ τ i k).sq
    have hdf : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num
    rw [show 2 * 2 = 4 from rfl, hdf] at hsp
    have hs : ∀ e', Function.update (fun _ : SKBond N ↦ t) (skBondOfNe hki) 0 e' ∈
        Set.Icc (0 : ℝ) t := fun e' ↦ by by_cases he : e' = skBondOfNe hki <;> simp [he, ht0]
    have hB : ∫ w, skTwoPt (skBondUpdate (skUnif t w) i k 0) h ∅ ∅ τ i k ^ 2 ∂skStdMeasure N ≤
        C₂ / N := by
      simp_rw [skBondUpdate_zero_skScaledMatrix_eq (fun _ ↦ t) _ hki]
      exact hbd₂ N h hs ∅ ∅ hki.symm τ
    rw [hsp]; exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
  have hcard : (s.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  calc _ ≤ (N : ℝ) * ∑ _ ∈ s, (3 * (t / N) ^ 2 * (C₂ / N)) :=
        him.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hNpos.le)
    _ ≤ (N : ℝ) * ((N : ℝ) * (3 * (t / N) ^ 2 * (C₂ / N))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hNpos.le
    _ = 3 * C₂ * t ^ 2 / (N : ℝ) := by field_simp [hNpos.ne']
    _ ≤ 3 * C₂ * 1 / (N : ℝ) := by gcongr
    _ = 3 * C₂ / (N : ℝ) := by ring

private lemma hasDerivAt_tapCavDiff_zero_bondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i a b : Fin N}
    (hai : a ≠ i) (hab : a ≠ b) (τ : Fin N → Bool) :
    HasDerivAt (fun y ↦ tapCavDiff h τ b i (skBondUpdate (skBondUpdate g i a y) i b 0))
      (skDerivMag h τ i a b (skBondUpdate g i b 0)) (g i a) := by
  let gb := skBondUpdate g i b 0
  have hgb_ia : gb i a = g i a := skBondUpdate_of_ne g 0 (fun hc ↦ hab hc.2) (fun hc ↦ hai hc.2)
  rw [show (fun y ↦ tapCavDiff h τ b i (skBondUpdate (skBondUpdate g i a y) i b 0)) =
      fun y ↦ skMag (skBondUpdate gb i a y) h ∅ ∅ τ b - skMag gb h ∅ {i} τ b from
    funext fun y ↦ by
      dsimp [tapCavDiff, gb]
      rw [skBondUpdate_comm g hab y 0,
        skMag_cav_bondUpdate_const (skBondUpdate_symm hsym i b 0) h hai τ b y]]
  have hm1 := hasDerivAt_skMag_bondUpdate gb h hai.symm
    (by simp : i ∉ (∅ : Finset (Fin N)) ∪ ∅) (by simp : a ∉ (∅ : Finset (Fin N)) ∪ ∅) τ b (gb i a)
  rw [skBondUpdate_apply_self (skBondUpdate_symm hsym i b 0) i a, hgb_ia] at hm1
  exact hm1.sub_const _

private lemma integral_skDerivMag_zero_sq_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (h : ℝ)
    (τ : Fin N → Bool) {i a b : Fin N} (hai : a ≠ i) (hbi : b ≠ i) (hab : a ≠ b)
    {C₂ C₃ : ℝ} (hC₂ : ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) → ∀ {u v : Fin N},
      u ≠ v → ∫ w, (skTwoPt (skScaledMatrix s w) h ∅ ∅ τ u v) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ))
    (hC₃ : ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) → ∀ {u v w' : Fin N},
      u ≠ v → u ≠ w' → v ≠ w' →
      ∫ w, (skThreePt (skScaledMatrix s w) h ∅ ∅ τ u v w') ^ 2 ∂skStdMeasure N ≤ C₃ / (N : ℝ)) :
    ∫ w, skDerivMag h τ i b a (skBondUpdate (skUnif t w) i a 0) ^ 2 ∂skStdMeasure N ≤
      3 * (2 * C₂ + C₃) / (N : ℝ) := by
  let s' : SKBond N → ℝ := Function.update (fun _ ↦ t) (skBondOfNe hai) 0
  have hs' : ∀ e', s' e' ∈ Set.Icc (0 : ℝ) t := fun e' ↦ by
    dsimp [s']; by_cases he : e' = skBondOfNe hai <;> simp [he, ht0]
  simp_rw [skBondUpdate_zero_skScaledMatrix_eq (fun _ ↦ t) _ hai]
  have hL := int_pdb s' (pdb_skDerivMag h τ i b a).sq
  have hR1 := int_pdb s' (polyDerivBounded_skTwoPt h ∅ ∅ τ b a).sq
  have hR2 := int_pdb s' (polyDerivBounded_skTwoPt h ∅ ∅ τ i a).sq
  have hR3 := int_pdb s' (polyDerivBounded_skThreePt h ∅ ∅ τ i b a).sq
  have him := integral_mono hL (((hR1.fun_add hR2).fun_add hR3).const_mul 3) fun w ↦ by
    let g' := skScaledMatrix s' w
    have hi1 : skMag g' h ∅ ∅ τ i ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_skMag_le_one g' h ∅ ∅ τ i)]
    have hb1 : skMag g' h ∅ ∅ τ b ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_skMag_le_one g' h ∅ ∅ τ b)]
    dsimp [skDerivMag]
    nlinarith [sq_nonneg (skMag g' h ∅ ∅ τ i * skTwoPt g' h ∅ ∅ τ b a -
        skMag g' h ∅ ∅ τ b * skTwoPt g' h ∅ ∅ τ i a),
      sq_nonneg (skMag g' h ∅ ∅ τ i * skTwoPt g' h ∅ ∅ τ b a - skThreePt g' h ∅ ∅ τ i b a),
      sq_nonneg (skMag g' h ∅ ∅ τ b * skTwoPt g' h ∅ ∅ τ i a - skThreePt g' h ∅ ∅ τ i b a),
      sq_nonneg (skTwoPt g' h ∅ ∅ τ b a), sq_nonneg (skTwoPt g' h ∅ ∅ τ i a)]
  rw [integral_const_mul, integral_add (hR1.fun_add hR2) hR3, integral_add hR1 hR2] at him
  have hsum := add_le_add (add_le_add (hC₂ hs' hab.symm) (hC₂ hs' hai.symm))
    (hC₃ hs' hbi.symm hai.symm hab.symm)
  exact him.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring))

private lemma integral_zeroCavDiff_off_diag_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (h : ℝ)
    (τ : Fin N → Bool) {i k l : Fin N} (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k)
    {C₂ C₃ : ℝ} (hC₂ : ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) → ∀ {a b : Fin N},
      a ≠ b → ∫ w, (skTwoPt (skScaledMatrix s w) h ∅ ∅ τ a b) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ))
    (hC₃ : ∀ {s : SKBond N → ℝ}, (∀ e, s e ∈ Set.Icc (0 : ℝ) t) → ∀ {a b c : Fin N},
      a ≠ b → a ≠ c → b ≠ c →
      ∫ w, (skThreePt (skScaledMatrix s w) h ∅ ∅ τ a b c) ^ 2 ∂skStdMeasure N ≤ C₃ / (N : ℝ)) :
    ∫ w, skUnif t w i k * skUnif t w i l *
        tapCavDiff h τ k i (skBondUpdate (skUnif t w) i k 0) *
        tapCavDiff h τ l i (skBondUpdate (skUnif t w) i l 0) ∂skStdMeasure N ≤
      3 * t ^ 2 * (2 * C₂ + C₃) / (N : ℝ) ^ 3 := by
  let Vk (g : Fin N → Fin N → ℝ) := tapCavDiff h τ k i (skBondUpdate g i k 0)
  let Vl (g : Fin N → Fin N → ℝ) := tapCavDiff h τ l i (skBondUpdate g i l 0)
  have hVk_p : PolyDerivBounded Vk := (pdb_tapCavDiff h τ k i).comp_clm (skBondUpdateZeroCLM i k)
  have hVl_p : PolyDerivBounded Vl := (pdb_tapCavDiff h τ l i).comp_clm (skBondUpdateZeroCLM i l)
  let F₁ (g : Fin N → Fin N → ℝ) := g i l * Vk g * Vl g
  have hF₁_p : PolyDerivBounded F₁ := ((polyDerivBounded_entry i l).mul hVk_p).mul hVl_p
  have hF₁_eq (w : SKBond N → ℝ) :
      deriv (fun y ↦ F₁ (skBondUpdate (skUnif t w) i k y)) (skUnif t w i k) =
        skUnif t w i l * (Vk (skUnif t w) * skDerivMag h τ i k l
          (skBondUpdate (skUnif t w) i l 0)) := by
    let g := skUnif t w
    have hc (y : ℝ) : (skBondUpdate g i k y) i l * Vk (skBondUpdate g i k y) = g i l * Vk g := by
      rw [skBondUpdate_of_ne g y (fun hc ↦ hlk hc.2) (fun hc ↦ hli hc.2)]
      dsimp [Vk]; rw [skBondUpdate_idem]
    exact ((hasDerivAt_const (g i k) (g i l * Vk g)).fun_mul
      (hasDerivAt_tapCavDiff_zero_bondUpdate (skScaledMatrix_symm (fun _ ↦ t) w) h hki hlk.symm τ)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        dsimp [F₁]; rw [hc y])).deriv.trans (by simp only [zero_mul, zero_add]; ring)
  let F₂ (g : Fin N → Fin N → ℝ) := Vk g * skDerivMag h τ i k l (skBondUpdate g i l 0)
  have hF₂_p : PolyDerivBounded F₂ :=
    hVk_p.mul ((pdb_skDerivMag h τ i k l).comp_clm (skBondUpdateZeroCLM i l))
  have hF₂_eq (w : SKBond N → ℝ) :
      deriv (fun y ↦ F₂ (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l) =
        skDerivMag h τ i l k (skBondUpdate (skUnif t w) i k 0) *
          skDerivMag h τ i k l (skBondUpdate (skUnif t w) i l 0) :=
    (((hasDerivAt_tapCavDiff_zero_bondUpdate (skScaledMatrix_symm (fun _ ↦ t) w) h hli hlk τ)
      |>.mul_const _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        dsimp [F₂]; rw [skBondUpdate_idem])).deriv
  have hexact :
      (∫ w, skUnif t w i k * skUnif t w i l * Vk (skUnif t w) * Vl (skUnif t w) ∂skStdMeasure N) =
        (t / N) ^ 2 * ∫ w, skDerivMag h τ i l k (skBondUpdate (skUnif t w) i k 0) *
          skDerivMag h τ i k l (skBondUpdate (skUnif t w) i l 0) ∂skStdMeasure N := by
    rw [show (fun w ↦ skUnif t w i k * skUnif t w i l * Vk (skUnif t w) * Vl (skUnif t w)) =
        fun w ↦ skUnif t w i k * F₁ (skUnif t w) from funext fun w ↦ by dsimp [F₁]; ring,
      integral_skScaledMatrix_entry_mul_of_polyDerivBounded (fun _ ↦ ht0) hki hF₁_p,
      skSymMatrix_skBondOfNe _ hki]
    simp_rw [hF₁_eq]
    change (t / N) * ∫ w, skUnif t w i l * F₂ (skUnif t w) ∂skStdMeasure N = _
    rw [integral_skScaledMatrix_entry_mul_of_polyDerivBounded (fun _ ↦ ht0) hli hF₂_p,
      skSymMatrix_skBondOfNe _ hli]
    simp_rw [hF₂_eq]; ring
  have hD₁ : Integrable (fun w ↦ skDerivMag h τ i l k (skBondUpdate (skUnif t w) i k 0) ^ 2)
      (skStdMeasure N) :=
    int_pdb _ ((pdb_skDerivMag h τ i l k).comp_clm (skBondUpdateZeroCLM i k)).sq
  have hD₂ : Integrable (fun w ↦ skDerivMag h τ i k l (skBondUpdate (skUnif t w) i l 0) ^ 2)
      (skStdMeasure N) :=
    int_pdb _ ((pdb_skDerivMag h τ i k l).comp_clm (skBondUpdateZeroCLM i l)).sq
  have hD₁₂ : Integrable (fun w ↦ skDerivMag h τ i l k (skBondUpdate (skUnif t w) i k 0) *
      skDerivMag h τ i k l (skBondUpdate (skUnif t w) i l 0)) (skStdMeasure N) :=
    int_pdb _ (((pdb_skDerivMag h τ i l k).comp_clm (skBondUpdateZeroCLM i k)).mul
      ((pdb_skDerivMag h τ i k l).comp_clm (skBondUpdateZeroCLM i l)))
  have ham := integral_mono hD₁₂ ((hD₁.fun_add hD₂).const_mul (1 / 2 : ℝ)) fun w ↦ by
    nlinarith [sq_nonneg (skDerivMag h τ i l k (skBondUpdate (skUnif t w) i k 0) -
      skDerivMag h τ i k l (skBondUpdate (skUnif t w) i l 0))]
  rw [integral_const_mul, integral_add hD₁ hD₂] at ham
  have h1 := integral_skDerivMag_zero_sq_le ht0 h τ hki hli hlk.symm hC₂ hC₃
  have h2 := integral_skDerivMag_zero_sq_le ht0 h τ hli hki hlk hC₂ hC₃
  rw [hexact]; exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans_eq (by ring)

private lemma integral_zeroCavDiff_sum_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (∑ k ∈ Finset.univ.erase i, skUnif t w i k *
        tapCavDiff h τ k i (skBondUpdate (skUnif t w) i k 0)) ^ 2 ∂skStdMeasure N ≤
        C / (N : ℝ) := by
  obtain ⟨C_rem, hC_rem, hbd_rem⟩ := skMag_sub_removed_sq_integral_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_sq_integral_le ht0 ht1
  obtain ⟨C₃, hC₃, hbd₃⟩ := skThreePt_sq_integral_le ht0 ht1
  refine ⟨C_rem + 3 * (2 * C₂ + C₃), by positivity, fun N h τ i ↦ ?_⟩
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_tm
  let f (k : Fin N) (w : SKBond N → ℝ) :=
    skUnif t w i k * tapCavDiff h τ k i (skBondUpdate (skUnif t w) i k 0)
  have hf_p (k : Fin N) : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦
      g i k * tapCavDiff h τ k i (skBondUpdate g i k 0)) :=
    (polyDerivBounded_entry i k).mul ((pdb_tapCavDiff h τ k i).comp_clm (skBondUpdateZeroCLM i k))
  refine integral_sum_sq_le_of_diag_off (Fin.pos i) (Finset.univ.erase i) f
    (fun k _ ↦ int_pdb _ (hf_p k).sq) (fun k _ l _ ↦ int_pdb _ ((hf_p k).mul (hf_p l)))
    hC_rem.le (by positivity) (fun k hk ↦ ?_) (fun k hk l hl ↦ ?_)
  · have hki := Finset.ne_of_mem_erase hk
    have hsp := integral_skUnif_pow_mul_zeroUpdate ht0 hki 1 (pdb_tapCavDiff h τ k i).sq
    have hdf : (Nat.doubleFactorial (2 * 1 - 1) : ℝ) = 1 := by norm_num
    simp only [mul_one, pow_one, hdf] at hsp
    have hs : ∀ e', Function.update (fun _ : SKBond N ↦ t) (skBondOfNe hki) 0 e' ∈
        Set.Icc (0 : ℝ) t := fun e' ↦ by by_cases he : e' = skBondOfNe hki <;> simp [he, ht0]
    have hB : ∫ w, tapCavDiff h τ k i (skBondUpdate (skUnif t w) i k 0) ^ 2 ∂skStdMeasure N ≤
        C_rem / N := by
      simp_rw [tapCavDiff, skBondUpdate_zero_skScaledMatrix_eq (fun _ ↦ t) _ hki]
      simpa only [insert_empty_eq] using hbd_rem N h hs ∅ (notMem_empty i) hki (notMem_empty k) τ
    rw [show (fun w ↦ f k w ^ 2) = fun w ↦
        skUnif t w i k ^ 2 * tapCavDiff h τ k i (skBondUpdate (skUnif t w) i k 0) ^ 2 from
      funext fun w ↦ by dsimp [f]; ring, hsp]
    calc (t / N) * ∫ w, _ ∂skStdMeasure N ≤ (t / N) * (C_rem / N) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ (1 / N) * (C_rem / N) := by gcongr
      _ = C_rem / (N : ℝ) ^ 2 := by ring
  · have hki := Finset.ne_of_mem_erase hk; have hlk := Finset.ne_of_mem_erase hl
    have hli := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    rw [show (fun w ↦ f k w * f l w) = fun w ↦ skUnif t w i k * skUnif t w i l *
        tapCavDiff h τ k i (skBondUpdate (skUnif t w) i k 0) *
        tapCavDiff h τ l i (skBondUpdate (skUnif t w) i l 0) from funext fun w ↦ by dsimp [f]; ring]
    calc _ ≤ 3 * t ^ 2 * (2 * C₂ + C₃) / (N : ℝ) ^ 3 :=
          integral_zeroCavDiff_off_diag_le ht0 h τ hki hli hlk
            (fun {_} hs {_ _} hne ↦ hbd₂ N h hs ∅ ∅ hne τ)
            (fun {_} hs {_ _ _} h1 h2 h3 ↦ hbd₃ N h hs ∅ ∅ h1 h2 h3 τ)
      _ ≤ 3 * 1 * (2 * C₂ + C₃) / (N : ℝ) ^ 3 := by gcongr
      _ = 3 * (2 * C₂ + C₃) / (N : ℝ) ^ 3 := by ring

end RemainderAndCrossTerms

section FluctuationTerm

private noncomputable def tapFlucQuad {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k l : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  (1 - skMag g h ∅ ∅ τ k ^ 2) * (1 - skMag g h ∅ ∅ τ l ^ 2) * skMag g h ∅ ∅ τ i ^ 2

private noncomputable def tapDExpect {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k a : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  skExpect g h ∅ ∅ τ (fun σ ↦ isingSpin (σ a) * isingSpin (σ i) * isingSpin (σ k)) -
    skMag g h ∅ ∅ τ a * skExpect g h ∅ ∅ τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ k))

private noncomputable def tapDFlucQuad {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k l : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ :=
  (-2 * skMag g h ∅ ∅ τ k * tapDExpect h τ i k k g) *
      (1 - skMag g h ∅ ∅ τ l ^ 2) * skMag g h ∅ ∅ τ i ^ 2 +
    (1 - skMag g h ∅ ∅ τ k ^ 2) *
      (-2 * skMag g h ∅ ∅ τ l * tapDExpect h τ i k l g) * skMag g h ∅ ∅ τ i ^ 2 +
    (1 - skMag g h ∅ ∅ τ k ^ 2) * (1 - skMag g h ∅ ∅ τ l ^ 2) *
      (2 * skMag g h ∅ ∅ τ i * tapDExpect h τ i k i g)

private lemma pdb_tapDFlucQuad {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i k l : Fin N) :
    PolyDerivBounded (tapDFlucQuad h τ i k l) :=
  let dE (a : Fin N) : PolyDerivBounded (tapDExpect h τ i k a) :=
    (polyDerivBounded_skExpect h ∅ ∅ τ _).sub
      ((polyDerivBounded_skMag h ∅ ∅ τ a).mul (polyDerivBounded_skExpect h ∅ ∅ τ _))
  let uk := (polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ k).sq
  let ul := (polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ l).sq
  let ui := (polyDerivBounded_skMag h ∅ ∅ τ i).sq
  ((((((polyDerivBounded_skMag h ∅ ∅ τ k).smul (-2)).mul (dE k)).mul ul).mul ui).add
    ((uk.mul (((polyDerivBounded_skMag h ∅ ∅ τ l).smul (-2)).mul (dE l))).mul ui)).add
    ((uk.mul ul).mul (((polyDerivBounded_skMag h ∅ ∅ τ i).smul 2).mul (dE i)))

private lemma hasDerivAt_tapFlucQuad_bondUpdate {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {i k : Fin N} (l : Fin N) (hik : i ≠ k) (τ : Fin N → Bool) (y : ℝ) :
    HasDerivAt (fun y' ↦ tapFlucQuad h τ i k l (skBondUpdate g i k y'))
      (tapDFlucQuad h τ i k l (skBondUpdate g i k y)) y := by
  have hm (a : Fin N) : HasDerivAt (fun y' ↦ skMag (skBondUpdate g i k y') h ∅ ∅ τ a)
      (tapDExpect h τ i k a (skBondUpdate g i k y)) y := by
    simpa only [← skMag_def, tapDExpect] using hasDerivAt_skExpect_bondUpdate_active g h hik
      (Or.inl ⟨notMem_empty i, notMem_empty k⟩) τ (fun σ ↦ isingSpin (σ a)) y
  refine ((((hm k).fun_pow 2).const_sub 1).fun_mul (((hm l).fun_pow 2).const_sub 1)).fun_mul
    ((hm i).fun_pow 2) |>.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, tapDFlucQuad]; ring

private lemma abs_deriv_tapDFlucQuad_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (τ : Fin N → Bool) (i k l : Fin N) (y : ℝ) :
    |deriv (fun y' ↦ tapDFlucQuad h τ i k l (skBondUpdate g i l y')) y| ≤ 156 := by
  let m (a : Fin N) (y' : ℝ) := skMag (skBondUpdate g i l y') h ∅ ∅ τ a
  let e3 (a : Fin N) (y' : ℝ) := skExpect (skBondUpdate g i l y') h ∅ ∅ τ
    (fun σ ↦ isingSpin (σ a) * isingSpin (σ i) * isingSpin (σ k))
  let e2 (y' : ℝ) := skExpect (skBondUpdate g i l y') h ∅ ∅ τ
    (fun σ ↦ isingSpin (σ i) * isingSpin (σ k))
  let dE (a : Fin N) (y' : ℝ) := e3 a y' - m a y' * e2 y'
  have hm_d (a : Fin N) : HasDerivAt (m a) (deriv (m a) y) y :=
    (((contDiff_skMag h ∅ ∅ τ a).comp (contDiff_skBondUpdate g i l)).differentiable
      one_ne_zero y).hasDerivAt
  have he3_d (a : Fin N) : HasDerivAt (e3 a) (deriv (e3 a) y) y :=
    (((contDiff_skExpect h ∅ ∅ τ _).comp (contDiff_skBondUpdate g i l)).differentiable
      one_ne_zero y).hasDerivAt
  have he2_d : HasDerivAt e2 (deriv e2 y) y :=
    (((contDiff_skExpect h ∅ ∅ τ _).comp (contDiff_skBondUpdate g i l)).differentiable
      one_ne_zero y).hasDerivAt
  have hdE_d (a : Fin N) := (he3_d a).fun_sub ((hm_d a).fun_mul he2_d)
  have h1m (a : Fin N) := ((hm_d a).fun_pow 2).const_sub 1
  have htot := ((((((hm_d k).const_mul (-2)).fun_mul (hdE_d k)).fun_mul (h1m l)).fun_mul
      ((hm_d i).fun_pow 2)).fun_add (((h1m k).fun_mul
        (((hm_d l).const_mul (-2)).fun_mul (hdE_d l))).fun_mul ((hm_d i).fun_pow 2))).fun_add
      (((h1m k).fun_mul (h1m l)).fun_mul (((hm_d i).const_mul 2).fun_mul (hdE_d i)))
  have hfn : (fun y' ↦ tapDFlucQuad h τ i k l (skBondUpdate g i l y')) = fun y' ↦
      -2 * m k y' * (e3 k y' - m k y' * e2 y') * (1 - m l y' ^ 2) * m i y' ^ 2 +
        (1 - m k y' ^ 2) * (-2 * m l y' * (e3 l y' - m l y' * e2 y')) * m i y' ^ 2 +
      (1 - m k y' ^ 2) * (1 - m l y' ^ 2) * (2 * m i y' * (e3 i y' - m i y' * e2 y')) := rfl
  rw [hfn, htot.deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hbm (a : Fin N) : |m a y| ≤ 1 := abs_skMag_le_one _ h ∅ ∅ τ a
  have hdm (a : Fin N) : |deriv (m a) y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h ∅ ∅ i l τ a y
  have hbe2 : |e2 y| ≤ 1 := abs_skExpect_le _ h ∅ ∅ τ fun σ _ ↦ by
    rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
  have hde2 : |deriv e2 y| ≤ 2 := by
    simpa using abs_deriv_skExpect_bondUpdate_le g h ∅ ∅ i l τ zero_le_one
      (fun σ ↦ by rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]) y
  have hbe3 (a : Fin N) : |e3 a y| ≤ 1 := abs_skExpect_le _ h ∅ ∅ τ fun σ _ ↦ by
    rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
  have hde3 (a : Fin N) : |deriv (e3 a) y| ≤ 2 := by
    simpa using abs_deriv_skExpect_bondUpdate_le g h ∅ ∅ i l τ zero_le_one
      (fun σ ↦ by
        rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, abs_isingSpin, mul_one, mul_one]) y
  have hmul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hadd {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
    (abs_add_le a b).trans (add_le_add ha hb)
  have hbdE (a : Fin N) : |dE a y| ≤ 2 := by
    have h1 := abs_le.mp (hbe3 a); have h2 := abs_le.mp (hbm a); have h3 := abs_le.mp hbe2
    rw [abs_le]; constructor <;> nlinarith
  have hddE (a : Fin N) : |deriv (e3 a) y - (deriv (m a) y * e2 y + m a y * deriv e2 y)| ≤ 6 := by
    have h1 := abs_le.mp (hde3 a); have h2 := abs_le.mp (hdm a); have h3 := abs_le.mp hbe2
    have h4 := abs_le.mp (hbm a); have h5 := abs_le.mp hde2
    rw [abs_le]; constructor <;> nlinarith
  have h1mb (a : Fin N) : |1 - m a y ^ 2| ≤ 1 := by
    have := abs_le.mp (hbm a); rw [abs_le]; constructor <;> nlinarith [sq_nonneg (m a y)]
  have hsqb (a : Fin N) : |m a y ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hbm a)
  have h2m (a : Fin N) : |2 * m a y * deriv (m a) y| ≤ 4 := by
    have h1 := abs_le.mp (hbm a); have h2 := abs_le.mp (hdm a)
    rw [abs_le]; constructor <;> nlinarith
  have h2mn (a : Fin N) : |-(2 * m a y * deriv (m a) y)| ≤ 4 := by rw [abs_neg]; exact h2m a
  have h2md (a : Fin N) (s : ℝ) (hs : |s| = 2) :
      |s * m a y * dE a y| ≤ 4 ∧
      |s * deriv (m a) y * dE a y + s * m a y *
        (deriv (e3 a) y - (deriv (m a) y * e2 y + m a y * deriv e2 y))| ≤ 20 :=
    ⟨(hmul (hmul hs.le (hbm a)) (hbdE a)).trans_eq (by norm_num),
      (hadd (hmul (hmul hs.le (hdm a)) (hbdE a))
        (hmul (hmul hs.le (hbm a)) (hddE a))).trans_eq (by norm_num)⟩
  have hk := h2md k (-2) (by norm_num); have hl := h2md l (-2) (by norm_num)
  have hi := h2md i 2 (by norm_num)
  have ht1 : |(((-2 * deriv (m k) y * dE k y + -2 * m k y *
      (deriv (e3 k) y - (deriv (m k) y * e2 y + m k y * deriv e2 y))) * (1 - m l y ^ 2) +
      -2 * m k y * dE k y * -(2 * m l y * deriv (m l) y)) * m i y ^ 2 +
      -2 * m k y * dE k y * (1 - m l y ^ 2) * (2 * m i y * deriv (m i) y))| ≤ 52 :=
    (hadd (hmul (hadd (hmul hk.2 (h1mb l)) (hmul hk.1 (h2mn l))) (hsqb i))
      (hmul (hmul hk.1 (h1mb l)) (h2m i))).trans_eq (by norm_num)
  have ht2 : |(((-(2 * m k y * deriv (m k) y) * (-2 * m l y * dE l y) +
      (1 - m k y ^ 2) * (-2 * deriv (m l) y * dE l y + -2 * m l y *
      (deriv (e3 l) y - (deriv (m l) y * e2 y + m l y * deriv e2 y)))) * m i y ^ 2 +
      (1 - m k y ^ 2) * (-2 * m l y * dE l y) * (2 * m i y * deriv (m i) y)))| ≤ 52 :=
    (hadd (hmul (hadd (hmul (h2mn k) hl.1) (hmul (h1mb k) hl.2)) (hsqb i))
      (hmul (hmul (h1mb k) hl.1) (h2m i))).trans_eq (by norm_num)
  have ht3 : |(((-(2 * m k y * deriv (m k) y) * (1 - m l y ^ 2) +
      (1 - m k y ^ 2) * -(2 * m l y * deriv (m l) y)) * (2 * m i y * dE i y) +
      (1 - m k y ^ 2) * (1 - m l y ^ 2) * (2 * deriv (m i) y * dE i y + 2 * m i y *
      (deriv (e3 i) y - (deriv (m i) y * e2 y + m i y * deriv e2 y)))))| ≤ 52 :=
    (hadd (hmul (hadd (hmul (h2mn k) (h1mb l))
      (hmul (h1mb k) (h2mn l))) hi.1)
      (hmul (hmul (h1mb k) (h1mb l)) hi.2)).trans_eq (by norm_num)
  exact (hadd (hadd ht1 ht2) ht3).trans_eq (by norm_num)

private lemma abs_integral_fluc_off_diag_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (h : ℝ)
    (τ : Fin N → Bool) {i k l : Fin N} (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k) :
    |∫ w, (skUnif t w i k ^ 2 - t / N) * (skUnif t w i l ^ 2 - t / N) *
        tapFlucQuad h τ i k l (skUnif t w) ∂skStdMeasure N| ≤ 156 * t ^ 3 / (N : ℝ) ^ 3 := by
  let G := tapFlucQuad h τ i k l; let DG := tapDFlucQuad h τ i k l
  have hG_p : PolyDerivBounded G :=
    (((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ k).sq).mul
      ((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ l).sq)).mul
      (polyDerivBounded_skMag h ∅ ∅ τ i).sq
  have hDG_p : PolyDerivBounded DG := pdb_tapDFlucQuad h τ i k l
  let F₁ (g : Fin N → Fin N → ℝ) := (g i l ^ 2 - t / N) * G g
  have hF₁_p : PolyDerivBounded F₁ :=
    ((polyDerivBounded_entry i l).sq.sub (polyDerivBounded_const (t / N))).mul hG_p
  have hF₁_d (w : SKBond N → ℝ) :
      deriv (fun y ↦ F₁ (skBondUpdate (skUnif t w) i k y)) (skUnif t w i k) =
        (skUnif t w i l ^ 2 - t / N) * DG (skUnif t w) := by
    let g := skUnif t w
    have hconst (y : ℝ) : (skBondUpdate g i k y) i l ^ 2 - t / N = g i l ^ 2 - t / N := by
      rw [skBondUpdate_of_ne g y (fun hc ↦ hlk hc.2) (fun hc ↦ hli hc.2)]
    have hG_d := hasDerivAt_tapFlucQuad_bondUpdate g h l hki.symm τ (g i k)
    rw [skBondUpdate_apply_self (skScaledMatrix_symm (fun _ ↦ t) w) i k] at hG_d
    exact (((hasDerivAt_const (g i k) (g i l ^ 2 - t / N)).fun_mul hG_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp [F₁]; rw [hconst y])).deriv.trans (by
        simp only [zero_mul, zero_add]; rfl)
  have hstep1 := integral_entry_sq_sub_mul_eq ht0 hki hF₁_p (by
    simp_rw [hF₁_d]
    exact int_pdb _ ((polyDerivBounded_entry i k).mul
      (((polyDerivBounded_entry i l).sq.sub (polyDerivBounded_const (t / N))).mul hDG_p)))
  simp_rw [hF₁_d] at hstep1
  let F₂ (g : Fin N → Fin N → ℝ) := g i k * DG g
  have hF₂_p : PolyDerivBounded F₂ := (polyDerivBounded_entry i k).mul hDG_p
  have hF₂_d (w : SKBond N → ℝ) :
      deriv (fun y ↦ F₂ (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l) =
        skUnif t w i k * deriv (fun y ↦ DG (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l) := by
    let g := skUnif t w
    have hconst (y : ℝ) : (skBondUpdate g i l y) i k = g i k :=
      skBondUpdate_of_ne g y (fun hc ↦ hlk hc.2.symm) (fun hc ↦ hki hc.2)
    have hDG_d := ((hDG_p.1.comp (contDiff_skBondUpdate g i l)).differentiable two_ne_zero
      (g i l)).hasDerivAt
    simpa only [zero_mul, zero_add, Function.comp_def] using
      (((hasDerivAt_const (g i l) (g i k)).fun_mul hDG_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp [F₂]; rw [hconst y])).deriv
  have hd_cont : Continuous (fun w ↦
      deriv (fun y ↦ DG (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l)) := by
    simp_rw [funext fun w ↦ deriv_bondUpdate_unif_eq_fderiv t w hli hDG_p.contDiff_one]
    exact ((hDG_p.contDiff_one.continuous_fderiv one_ne_zero).comp
      (continuous_skScaledMatrix _)).clm_apply continuous_const
  have hK2_bd : Integrable (fun w ↦ 78 * (skUnif t w i k ^ 2 + skUnif t w i l ^ 2))
      (skStdMeasure N) :=
    ((int_pdb _ (polyDerivBounded_entry i k).sq).fun_add
      (int_pdb _ (polyDerivBounded_entry i l).sq)).const_mul _
  have hK2_pt (w : SKBond N → ℝ) :
      |skUnif t w i l * (skUnif t w i k *
        deriv (fun y ↦ DG (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l))| ≤
        78 * (skUnif t w i k ^ 2 + skUnif t w i l ^ 2) := by
    rw [abs_mul, abs_mul]
    have hd := abs_deriv_tapDFlucQuad_le (skUnif t w) h τ i k l (skUnif t w i l)
    have ham : |skUnif t w i l| * |skUnif t w i k| ≤
        (1 / 2 : ℝ) * (skUnif t w i k ^ 2 + skUnif t w i l ^ 2) := by
      nlinarith [sq_nonneg (|skUnif t w i l| - |skUnif t w i k|),
        sq_abs (skUnif t w i l), sq_abs (skUnif t w i k)]
    nlinarith [abs_nonneg (skUnif t w i l), abs_nonneg (skUnif t w i k),
      abs_nonneg (deriv (fun y ↦ DG (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l))]
  have h_entry (a : Fin N) : Continuous (fun w ↦ skUnif t w i a) :=
    (continuous_apply a).comp ((continuous_apply i).comp (continuous_skScaledMatrix (fun _ ↦ t)))
  have hK2_cont : Continuous (fun w ↦ skUnif t w i l * (skUnif t w i k *
      deriv (fun y ↦ DG (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l))) :=
    (h_entry l).mul ((h_entry k).mul hd_cont)
  have hK2 : Integrable (fun w ↦ skUnif t w i l * (skUnif t w i k *
      deriv (fun y ↦ DG (skBondUpdate (skUnif t w) i l y)) (skUnif t w i l))) (skStdMeasure N) :=
    hK2_bd.mono' hK2_cont.measurable.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hK2_pt w)
  have hstep2 := integral_entry_sq_sub_mul_eq ht0 hli hF₂_p (by simp_rw [hF₂_d]; exact hK2)
  simp_rw [hF₂_d] at hstep2
  rw [show (fun w ↦ (skUnif t w i k ^ 2 - t / N) * (skUnif t w i l ^ 2 - t / N) *
        tapFlucQuad h τ i k l (skUnif t w)) =
      fun w ↦ (skUnif t w i k ^ 2 - t / N) * F₁ (skUnif t w) from
        funext fun w ↦ by dsimp [F₁, G]; ring,
    hstep1, show (fun w ↦ skUnif t w i k * ((skUnif t w i l ^ 2 - t / N) * DG (skUnif t w))) =
      fun w ↦ (skUnif t w i l ^ 2 - t / N) * F₂ (skUnif t w) from
        funext fun w ↦ by dsimp [F₂]; ring,
    hstep2, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hmono := abs_integral_le_integral_abs.trans (integral_mono hK2.abs hK2_bd hK2_pt)
  have hbd_int : ∫ w, 78 * (skUnif t w i k ^ 2 + skUnif t w i l ^ 2) ∂skStdMeasure N =
      156 * (t / N) := by
    rw [integral_const_mul, integral_add (int_pdb _ (polyDerivBounded_entry i k).sq)
        (int_pdb _ (polyDerivBounded_entry i l).sq),
      show (∫ w, skUnif t w i k ^ 2 ∂skStdMeasure N) = t / N by
        simpa using integral_skUnif_entry_pow ht0 hki 1,
      show (∫ w, skUnif t w i l ^ 2 ∂skStdMeasure N) = t / N by
        simpa using integral_skUnif_entry_pow ht0 hli 1]; ring
  exact (mul_le_mul_of_nonneg_left (hmono.trans_eq hbd_int) (sq_nonneg _)).trans_eq (by ring)

private lemma integral_fluc_sum_sq_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    (h : ℝ) (τ : Fin N → Bool) (i : Fin N) :
    ∫ w, (∑ k ∈ Finset.univ.erase i, (skUnif t w i k ^ 2 - t / N) *
      (1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2) * skMag (skUnif t w) h ∅ ∅ τ i) ^ 2
      ∂skStdMeasure N ≤ 158 / (N : ℝ) := by
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_tm
  let f (k : Fin N) (w : SKBond N → ℝ) := (skUnif t w i k ^ 2 - t / N) *
    (1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2) * skMag (skUnif t w) h ∅ ∅ τ i
  have hf_pdb (k : Fin N) : PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦
      (g i k ^ 2 - t / N) * (1 - skMag g h ∅ ∅ τ k ^ 2) * skMag g h ∅ ∅ τ i) :=
    (((polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))).mul
      ((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ k).sq)).mul
      (polyDerivBounded_skMag h ∅ ∅ τ i)
  refine (integral_sum_sq_le_of_diag_off (Fin.pos i) (Finset.univ.erase i) f
    (fun k _ ↦ int_pdb _ (hf_pdb k).sq) (fun k _ l _ ↦ int_pdb _ ((hf_pdb k).mul (hf_pdb l)))
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 156)
    (fun k hk ↦ ?_) (fun k hk l hl ↦ ?_)).trans_eq (by norm_num)
  · have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hd_int := int_pdb (fun _ ↦ t)
      ((polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))).sq
    have him := integral_mono (int_pdb _ (hf_pdb k).sq) hd_int fun w ↦ by
      have hm1 : (1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2) ^ 2 ≤ 1 := by
        have h0 := abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ k)
        have h1 : 0 ≤ 1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2 := by nlinarith
        have h2 : 1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hm2 : skMag (skUnif t w) h ∅ ∅ τ i ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ i)]
      have h12 : (1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2) ^ 2 *
          skMag (skUnif t w) h ∅ ∅ τ i ^ 2 ≤ 1 :=
        (mul_le_of_le_one_right (sq_nonneg _) hm2).trans hm1
      calc _ = (skUnif t w i k ^ 2 - t / N) ^ 2 *
            ((1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2) ^ 2 * skMag (skUnif t w) h ∅ ∅ τ i ^ 2) := by
            ring
        _ ≤ (skUnif t w i k ^ 2 - t / N) ^ 2 * 1 := mul_le_mul_of_nonneg_left h12 (sq_nonneg _)
        _ = _ := mul_one _
    have hi4 : Integrable (fun w ↦ skUnif t w i k ^ 4) (skStdMeasure N) :=
      int_pdb (fun _ ↦ t) ((polyDerivBounded_entry i k).pow 4)
    have hi2c : Integrable (fun w ↦ 2 * (t / N) * skUnif t w i k ^ 2) (skStdMeasure N) :=
      (int_pdb (fun _ ↦ t) (polyDerivBounded_entry i k).sq).const_mul _
    have hi42 : Integrable (fun w ↦ skUnif t w i k ^ 4 - 2 * (t / N) * skUnif t w i k ^ 2)
        (skStdMeasure N) := hi4.sub hi2c
    have h4 : ∫ w, skUnif t w i k ^ 4 ∂skStdMeasure N = 3 * (t / N) ^ 2 := by
      have hv := integral_skUnif_entry_pow ht0 hki 2
      have hdf : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num
      simpa only [hdf, mul_comm _ (3 : ℝ)] using hv
    have h2 : ∫ w, skUnif t w i k ^ 2 ∂skStdMeasure N = t / N := by
      simpa using integral_skUnif_entry_pow ht0 hki 1
    rw [show (fun w ↦ (skUnif t w i k ^ 2 - t / N) ^ 2) =
        fun w ↦ skUnif t w i k ^ 4 - 2 * (t / N) * skUnif t w i k ^ 2 + (t / N) ^ 2 from
      funext fun w ↦ by ring,
      integral_add hi42 (integrable_const _),
      integral_sub hi4 hi2c, integral_const_mul, integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, h4, h2] at him
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ 2 * t ^ 2 / (N : ℝ) ^ 2 := him.trans_eq (by ring)
      _ ≤ 2 * 1 / (N : ℝ) ^ 2 := by gcongr
      _ = 2 / (N : ℝ) ^ 2 := by ring
  · have hki := Finset.ne_of_mem_erase hk; have hlk := Finset.ne_of_mem_erase hl
    have hli := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    have ht3 : t ^ 3 ≤ 1 := by nlinarith [sq_nonneg t]
    rw [show (fun w ↦ f k w * f l w) = fun w ↦ (skUnif t w i k ^ 2 - t / N) *
        (skUnif t w i l ^ 2 - t / N) * tapFlucQuad h τ i k l (skUnif t w) from
      funext fun w ↦ by dsimp [f, tapFlucQuad]; ring]
    calc _ ≤ 156 * t ^ 3 / (N : ℝ) ^ 3 :=
          (le_abs_self _).trans (abs_integral_fluc_off_diag_le ht0 h τ hki hli hlk)
      _ ≤ 156 * 1 / (N : ℝ) ^ 3 := by gcongr
      _ = 156 / (N : ℝ) ^ 3 := by ring

end FluctuationTerm

section ClassicalMagTAP

private lemma sk_tap_field_diff_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, ((h + ∑ j ∈ Finset.univ.erase i,
          skUnif t w i j * skMag (skUnif t w) h ∅ {i} τ j) -
        (h + ∑ j ∈ Finset.univ.erase i,
          skUnif t w i j * skMag (skUnif t w) h ∅ ∅ τ j -
          t * (1 - skOverlapMean (skUnif t w) h) * skMag (skUnif t w) h ∅ ∅ τ i)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := integral_zeroCavDiff_sum_sq_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := integral_twoPt_zero_sum_sq_le ht0 ht1
  refine ⟨5 * (C₁ + C₂ + 2160 + 158 + 1), by positivity, fun N h τ i ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_tm
  let s := Finset.univ.erase i
  let E₁ (g : Fin N → Fin N → ℝ) := ∑ k ∈ s, g i k * tapCavDiff h τ k i (skBondUpdate g i k 0)
  let E₂ (g : Fin N → Fin N → ℝ) := ∑ k ∈ s, g i k ^ 2 *
    skMag (skBondUpdate g i k 0) h ∅ ∅ τ k * skTwoPt (skBondUpdate g i k 0) h ∅ ∅ τ i k
  let E₃ (g : Fin N → Fin N → ℝ) := ∑ k ∈ s, g i k * tapRem h τ i k g
  let E₄ (g : Fin N → Fin N → ℝ) :=
    ∑ k ∈ s, (g i k ^ 2 - t / N) * (1 - skMag g h ∅ ∅ τ k ^ 2) * skMag g h ∅ ∅ τ i
  let E₅ (g : Fin N → Fin N → ℝ) := (t / N) * (1 - skMag g h ∅ ∅ τ i ^ 2) * skMag g h ∅ ∅ τ i
  have hE (E : (Fin N → Fin N → ℝ) → ℝ) (hE : PolyDerivBounded E) :
      Integrable (fun w ↦ E (skUnif t w) ^ 2) (skStdMeasure N) := int_pdb _ hE.sq
  have hE₁_p : PolyDerivBounded E₁ := polyDerivBounded_sum s fun k _ ↦
    (polyDerivBounded_entry i k).mul ((pdb_tapCavDiff h τ k i).comp_clm (skBondUpdateZeroCLM i k))
  have hE₂_p : PolyDerivBounded E₂ := polyDerivBounded_sum s fun k _ ↦
    ((polyDerivBounded_entry i k).sq.mul
      ((polyDerivBounded_skMag h ∅ ∅ τ k).comp_clm (skBondUpdateZeroCLM i k))).mul
      ((polyDerivBounded_skTwoPt h ∅ ∅ τ i k).comp_clm (skBondUpdateZeroCLM i k))
  have hE₃_p : PolyDerivBounded E₃ := polyDerivBounded_sum s fun k _ ↦
    (polyDerivBounded_entry i k).mul (pdb_tapRem h τ i k)
  have hE₄_p : PolyDerivBounded E₄ := polyDerivBounded_sum s fun k _ ↦
    (((polyDerivBounded_entry i k).sq.sub (polyDerivBounded_const (t / N))).mul
      ((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ k).sq)).mul
      (polyDerivBounded_skMag h ∅ ∅ τ i)
  have hE₅_p : PolyDerivBounded E₅ :=
    (((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ i).sq).smul (t / N)).mul
      (polyDerivBounded_skMag h ∅ ∅ τ i)
  have hdecomp (g : Fin N → Fin N → ℝ) :
      (h + ∑ j ∈ s, g i j * skMag g h ∅ {i} τ j) -
        (h + ∑ j ∈ s, g i j * skMag g h ∅ ∅ τ j - t * (1 - skOverlapMean g h) * skMag g h ∅ ∅ τ i) =
      -(E₁ g - E₂ g + E₃ g + E₄ g - E₅ g) := by
    have hqN : t * (1 - skOverlapMean g h) * skMag g h ∅ ∅ τ i =
        E₅ g + ∑ k ∈ s, (t / N) * (1 - skMag g h ∅ ∅ τ k ^ 2) * skMag g h ∅ ∅ τ i := by
      calc _ = ∑ k : Fin N, (t / N) * (1 - skMag g h ∅ ∅ τ k ^ 2) * skMag g h ∅ ∅ τ i := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, sum_one_sub_skMag_sq (Fin.pos i)]
            field_simp [hNpos.ne']
        _ = _ := (Finset.add_sum_erase Finset.univ (fun k ↦
            (t / N) * (1 - skMag g h ∅ ∅ τ k ^ 2) * skMag g h ∅ ∅ τ i) (Finset.mem_univ i)).symm
    have hsum_id : (∑ k ∈ s, g i k * (skMag g h ∅ ∅ τ k - skMag g h ∅ {i} τ k)) -
        (∑ k ∈ s, (t / N) * (1 - skMag g h ∅ ∅ τ k ^ 2) * skMag g h ∅ ∅ τ i) =
        E₁ g - E₂ g + E₃ g + E₄ g := by
      dsimp [E₁, E₂, E₃, E₄, tapRem, tapCavDiff]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hqN, ← hsum_id]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [show (fun w ↦ ((h + ∑ j ∈ s, skUnif t w i j * skMag (skUnif t w) h ∅ {i} τ j) -
        (h + ∑ j ∈ s, skUnif t w i j * skMag (skUnif t w) h ∅ ∅ τ j -
          t * (1 - skOverlapMean (skUnif t w) h) * skMag (skUnif t w) h ∅ ∅ τ i)) ^ 2) =
      fun w ↦ (E₁ (skUnif t w) - E₂ (skUnif t w) + E₃ (skUnif t w) +
        E₄ (skUnif t w) - E₅ (skUnif t w)) ^ 2 from funext fun w ↦ by rw [hdecomp, neg_sq]]
  have hL_int : Integrable (fun w ↦ (E₁ (skUnif t w) - E₂ (skUnif t w) + E₃ (skUnif t w) +
      E₄ (skUnif t w) - E₅ (skUnif t w)) ^ 2) (skStdMeasure N) :=
    int_pdb _ ((((hE₁_p.sub hE₂_p).add hE₃_p).add hE₄_p).sub hE₅_p).sq
  have him := integral_mono hL_int
    (((((hE E₁ hE₁_p).fun_add (hE E₂ hE₂_p)).fun_add (hE E₃ hE₃_p)).fun_add
      (hE E₄ hE₄_p)).fun_add (hE E₅ hE₅_p) |>.const_mul 5)
    fun w ↦ by
      have h5 (a b c d e : ℝ) : (a - b + c + d - e) ^ 2 ≤
          5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
        nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a + e),
          sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (b - e), sq_nonneg (c - d),
          sq_nonneg (c + e), sq_nonneg (d + e)]
      exact h5 _ _ _ _ _
  rw [integral_const_mul,
    integral_add ((((hE E₁ hE₁_p).fun_add (hE E₂ hE₂_p)).fun_add (hE E₃ hE₃_p)).fun_add
      (hE E₄ hE₄_p)) (hE E₅ hE₅_p),
    integral_add (((hE E₁ hE₁_p).fun_add (hE E₂ hE₂_p)).fun_add (hE E₃ hE₃_p)) (hE E₄ hE₄_p),
    integral_add ((hE E₁ hE₁_p).fun_add (hE E₂ hE₂_p)) (hE E₃ hE₃_p),
    integral_add (hE E₁ hE₁_p) (hE E₂ hE₂_p)] at him
  have h5_bd : ∫ w, E₅ (skUnif t w) ^ 2 ∂skStdMeasure N ≤ 1 / (N : ℝ) := by
    refine (integral_mono (hE E₅ hE₅_p) (integrable_const (1 / (N : ℝ))) fun w ↦ ?_).trans_eq
      (by simp [measureReal_def])
    have hm_i : skMag (skUnif t w) h ∅ ∅ τ i ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ i)]
    have h1m : (1 - skMag (skUnif t w) h ∅ ∅ τ i ^ 2) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - skMag (skUnif t w) h ∅ ∅ τ i ^ 2 := by linarith
      have h1 : 1 - skMag (skUnif t w) h ∅ ∅ τ i ^ 2 ≤ 1 := by
        linarith [sq_nonneg (skMag (skUnif t w) h ∅ ∅ τ i)]
      nlinarith
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos i
    calc E₅ (skUnif t w) ^ 2 = (t / N) ^ 2 * ((1 - skMag (skUnif t w) h ∅ ∅ τ i ^ 2) ^ 2 *
            skMag (skUnif t w) h ∅ ∅ τ i ^ 2) := by dsimp [E₅]; ring
      _ ≤ (t / N) ^ 2 * 1 := mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_right (sq_nonneg _) hm_i).trans h1m) (sq_nonneg _)
      _ = t ^ 2 / (N : ℝ) ^ 2 := by ring
      _ ≤ 1 / (N : ℝ) := div_le_div₀ zero_le_one (by nlinarith) hNpos (by nlinarith)
  have h1 : ∫ w, E₁ (skUnif t w) ^ 2 ∂skStdMeasure N ≤ C₁ / (N : ℝ) := hbd₁ N h τ i
  have h2 : ∫ w, E₂ (skUnif t w) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ) := hbd₂ N h τ i
  have h3 : ∫ w, E₃ (skUnif t w) ^ 2 ∂skStdMeasure N ≤ 2160 / (N : ℝ) :=
    integral_tapRem_sum_sq_le ht0 ht1 h τ i
  have h4 : ∫ w, E₄ (skUnif t w) ^ 2 ∂skStdMeasure N ≤ 158 / (N : ℝ) :=
    integral_fluc_sum_sq_le ht0 ht1 h τ i
  linarith [show 5 * (C₁ / (N : ℝ) + C₂ / N + 2160 / N + 158 / N + 1 / N) =
    5 * (C₁ + C₂ + 2160 + 158 + 1) / N by ring]

private lemma integrable_skMag_sub_tanh_sq {N : ℕ} (t h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    {Y : (Fin N → Fin N → ℝ) → ℝ} (hY : Continuous Y) :
    Integrable (fun w ↦ (skMag (skUnif t w) h ∅ ∅ τ i - Real.tanh (Y (skUnif t w))) ^ 2)
      (skStdMeasure N) :=
  integrable_of_cont_bd_tm
    ((((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.sub
      (Real.continuous_tanh.comp hY)).pow 2).comp (continuous_skScaledMatrix _)) (M := 4) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := abs_le.mp (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ i)
      have h2 := abs_le.mp (show |Real.tanh (Y (skUnif t w))| ≤ 1 from
        (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le)
      nlinarith

private lemma integral_sub_tanh_sq_le {N : ℕ} {A X Y : (SKBond N → ℝ) → ℝ}
    (hL_int : Integrable (fun w ↦ (A w - Real.tanh (Y w)) ^ 2) (skStdMeasure N))
    (h1_int : Integrable (fun w ↦ (A w - Real.tanh (X w)) ^ 2) (skStdMeasure N))
    (h2_int : Integrable (fun w ↦ (X w - Y w) ^ 2) (skStdMeasure N))
    {B₁ B₂ : ℝ} (h1 : ∫ w, (A w - Real.tanh (X w)) ^ 2 ∂skStdMeasure N ≤ B₁)
    (h2 : ∫ w, (X w - Y w) ^ 2 ∂skStdMeasure N ≤ B₂) :
    ∫ w, (A w - Real.tanh (Y w)) ^ 2 ∂skStdMeasure N ≤ 2 * B₁ + 2 * B₂ := by
  have him := integral_mono hL_int ((h1_int.const_mul 2).fun_add (h2_int.const_mul 2)) fun w ↦ by
    have hsq : (Real.tanh (X w) - Real.tanh (Y w)) ^ 2 ≤ (X w - Y w) ^ 2 := by
      rw [← sq_abs (Real.tanh (X w) - Real.tanh (Y w)), ← sq_abs (X w - Y w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_sub_tanh_le_tm _ _) 2
    nlinarith [sq_nonneg ((A w - Real.tanh (X w)) - (Real.tanh (X w) - Real.tanh (Y w)))]
  rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
    integral_const_mul, integral_const_mul] at him
  linarith

/-- Classical magnetization TAP equation on `skStdMeasure N` for $0 \le t < \log 2$ with empirical
overlap $q_N = \mathrm{skOverlapMean}$:
$$\mathbb{E}\Bigl[\Bigl(m_i - \tanh\Bigl(h + \sum_{j \ne i} g_{ij} m_j -
t(1 - q_N) m_i\Bigr)\Bigr)^2\Bigr] \le \frac{C}{N}.$$ -/
theorem sk_tap_mag_equation {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
        Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i j *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j -
          t * (1 - skOverlapMean (skScaledMatrix (fun _ ↦ t) w) h) *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := skMag_sub_tanh_cavity_sq_integral_le ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := sk_tap_field_diff_sq_integral_le ht0 ht1
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun N h τ i ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  let X (g : Fin N → Fin N → ℝ) := h + ∑ j ∈ Finset.univ.erase i, g i j * skMag g h ∅ {i} τ j
  let Y (g : Fin N → Fin N → ℝ) := h + ∑ j ∈ Finset.univ.erase i, g i j * skMag g h ∅ ∅ τ j -
    t * (1 - skOverlapMean g h) * skMag g h ∅ ∅ τ i
  have hX_cont : Continuous X := continuous_const.add (continuous_finsetSum _ fun j _ ↦
    (by fun_prop : Continuous fun g : Fin N → Fin N → ℝ ↦ g i j).mul
      (contDiff_skMag (n := 0) h ∅ {i} τ j).continuous)
  have hY_cont : Continuous Y := continuous_skTapField t h τ i (continuous_skOverlapMean_tm h)
  have h2_int : Integrable (fun w ↦ (X (skUnif t w) - Y (skUnif t w)) ^ 2) (skStdMeasure N) :=
    (int_pdb (fun _ ↦ t) (((polyDerivBounded_const h).add
      (polyDerivBounded_sum (Finset.univ.erase i) fun j _ ↦
        (polyDerivBounded_entry i j).mul (polyDerivBounded_skMag h ∅ {i} τ j))).sub
      (((polyDerivBounded_const h).add (polyDerivBounded_sum (Finset.univ.erase i) fun j _ ↦
        (polyDerivBounded_entry i j).mul (polyDerivBounded_skMag h ∅ ∅ τ j))).sub
        (((polyDerivBounded_sum Finset.univ fun k _ ↦
          ((polyDerivBounded_const 1).sub (polyDerivBounded_skMag h ∅ ∅ τ k).sq)).smul
          (t / N)).mul (polyDerivBounded_skMag h ∅ ∅ τ i)))).sq).congr
      (ae_of_all _ fun w ↦ by
        have hqN : t * (1 - skOverlapMean (skUnif t w) h) =
            (t / N) * ∑ k : Fin N, (1 - skMag (skUnif t w) h ∅ ∅ τ k ^ 2) := by
          rw [sum_one_sub_skMag_sq (Fin.pos i)]; field_simp [hNpos.ne']
        dsimp only [X, Y]; rw [hqN])
  exact (integral_sub_tanh_sq_le (integrable_skMag_sub_tanh_sq t h τ i hY_cont)
    (integrable_skMag_sub_tanh_sq t h τ i hX_cont) h2_int
    (hbd₁ N h τ i) (hbd₂ N h τ i)).trans_eq (by ring)

/-- Arbitrary-probability-space classical magnetization TAP equation with empirical overlap
`skOverlapMean`, transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem sk_tap_mag_equation_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
      {g : Ω → Fin N → Fin N → ℝ},
      (∀ ω a b, g ω b a = g ω a b) →
      (∀ ω a, g ω a a = 0) →
      iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
      (∀ e : SKBond N,
        HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
          (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
      ∀ (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
        ∫ ω, (skMag (g ω) h ∅ ∅ τ i -
          Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
            g ω i j * skMag (g ω) h ∅ ∅ τ j -
            t * (1 - skOverlapMean (g ω) h) * skMag (g ω) h ∅ ∅ τ i)) ^ 2 ∂P ≤
          C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := sk_tap_mag_equation ht0 ht1
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ i ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦ (skMag M h ∅ ∅ τ i -
      Real.tanh (h + ∑ j ∈ Finset.univ.erase i, M i j * skMag M h ∅ ∅ τ j -
        t * (1 - skOverlapMean M h) * skMag M h ∅ ∅ τ i)) ^ 2) :=
    ((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.sub
      (Real.continuous_tanh.comp (continuous_skTapField t h τ i
        (continuous_skOverlapMean_tm h)))).pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbd N h τ i

/-- Classical magnetization TAP equation with fixed-point overlap on `skStdMeasure N` for
$0 \le t < \log 2$, replacing the empirical overlap $q_N$ by `q = skTapOverlap t h`:
$$\mathbb{E}\Bigl[\Bigl(m_i - \tanh\Bigl(h + \sum_{j \ne i} g_{ij} m_j -
t(1 - q) m_i\Bigr)\Bigr)^2\Bigr] \le \frac{C}{N^{1/2}}.$$ -/
theorem sk_tap_mag_equation_fixedPt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
      ∫ w, (skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i -
        Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i j *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j -
          t * (1 - skTapOverlap t h) *
            skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i)) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := sk_tap_mag_equation ht0 ht1
  obtain ⟨C₂, hC₂, hbd₂⟩ := skOverlapMean_sub_skTapOverlap_sq_integral_le ht0 ht1
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun N h τ i ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fin.pos i
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_tm
  let X (g : Fin N → Fin N → ℝ) := h + ∑ j ∈ Finset.univ.erase i, g i j * skMag g h ∅ ∅ τ j -
    t * (1 - skOverlapMean g h) * skMag g h ∅ ∅ τ i
  let Y (g : Fin N → Fin N → ℝ) := h + ∑ j ∈ Finset.univ.erase i, g i j * skMag g h ∅ ∅ τ j -
    t * (1 - skTapOverlap t h) * skMag g h ∅ ∅ τ i
  have hX_cont : Continuous X := continuous_skTapField t h τ i (continuous_skOverlapMean_tm h)
  have hY_cont : Continuous Y := continuous_skTapField t h τ i continuous_const
  have hpt (w : SKBond N → ℝ) : (X (skUnif t w) - Y (skUnif t w)) ^ 2 ≤
      |skTapOverlap t h - skOverlapMean (skUnif t w) h| ^ 2 := by
    have hd : X (skUnif t w) - Y (skUnif t w) = t * (skOverlapMean (skUnif t w) h -
        skTapOverlap t h) * skMag (skUnif t w) h ∅ ∅ τ i := by dsimp [X, Y]; ring
    have habs : |X (skUnif t w) - Y (skUnif t w)| ≤
        |skTapOverlap t h - skOverlapMean (skUnif t w) h| := by
      rw [hd, abs_mul, abs_mul, abs_of_nonneg ht0, abs_sub_comm (skOverlapMean (skUnif t w) h)]
      calc t * |skTapOverlap t h - skOverlapMean (skUnif t w) h| *
            |skMag (skUnif t w) h ∅ ∅ τ i|
          ≤ 1 * |skTapOverlap t h - skOverlapMean (skUnif t w) h| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right ht_lt1.le (abs_nonneg _))
              (abs_skMag_le_one (skUnif t w) h ∅ ∅ τ i) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [← sq_abs (X (skUnif t w) - Y (skUnif t w))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hq_int : Integrable (fun w ↦ |skTapOverlap t h - skOverlapMean (skUnif t w) h| ^ 2)
      (skStdMeasure N) :=
    integrable_of_cont_bd_tm (((continuous_const.sub ((continuous_skOverlapMean_tm h).comp
      (continuous_skScaledMatrix _))).abs).pow 2) (M := 1) fun w ↦ by
      rw [abs_of_nonneg (sq_nonneg _), sq_abs]
      have hq := skTapOverlap_mem_Icc ht0 ht_lt1 h
      have hqm := skOverlapMean_mem_Icc (skUnif t w) h
      nlinarith [hq.1, hq.2, hqm.1, hqm.2]
  have hdiff_cont : Continuous (fun w ↦ (X (skUnif t w) - Y (skUnif t w)) ^ 2) :=
    ((hX_cont.sub hY_cont).pow 2).comp (continuous_skScaledMatrix _)
  have hdiff_int : Integrable (fun w ↦ (X (skUnif t w) - Y (skUnif t w)) ^ 2) (skStdMeasure N) :=
    hq_int.mono' hdiff_cont.measurable.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt w)
  have h1 : ∫ w, (skMag (skUnif t w) h ∅ ∅ τ i - Real.tanh (X (skUnif t w))) ^ 2 ∂skStdMeasure N ≤
      C₁ / (N : ℝ) ^ (1 / 2 : ℝ) :=
    (hbd₁ N h τ i).trans (div_le_div_of_nonneg_left hC₁.le (by positivity)
      (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  exact (integral_sub_tanh_sq_le (integrable_skMag_sub_tanh_sq t h τ i hY_cont)
    (integrable_skMag_sub_tanh_sq t h τ i hX_cont) hdiff_int h1
    ((integral_mono hdiff_int hq_int hpt).trans (hbd₂ N h (Fin.pos i)))).trans_eq (by ring)

/-- Arbitrary-probability-space classical magnetization TAP equation with fixed-point overlap
`skTapOverlap t h`, transferred from `skStdMeasure` via `integral_sk_eq_std_of_continuous`. -/
theorem sk_tap_mag_equation_fixedPt_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
      {g : Ω → Fin N → Fin N → ℝ},
      (∀ ω a b, g ω b a = g ω a b) →
      (∀ ω a, g ω a a = 0) →
      iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
      (∀ e : SKBond N,
        HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
          (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
      ∀ (h : ℝ) (τ : Fin N → Bool) (i : Fin N),
        ∫ ω, (skMag (g ω) h ∅ ∅ τ i -
          Real.tanh (h + ∑ j ∈ Finset.univ.erase i,
            g ω i j * skMag (g ω) h ∅ ∅ τ j -
            t * (1 - skTapOverlap t h) * skMag (g ω) h ∅ ∅ τ i)) ^ 2 ∂P ≤
          C / (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := sk_tap_mag_equation_fixedPt ht0 ht1
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ i ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦ (skMag M h ∅ ∅ τ i -
      Real.tanh (h + ∑ j ∈ Finset.univ.erase i, M i j * skMag M h ∅ ∅ τ j -
        t * (1 - skTapOverlap t h) * skMag M h ∅ ∅ τ i)) ^ 2) :=
    ((contDiff_skMag (n := 0) h ∅ ∅ τ i).continuous.sub
      (Real.continuous_tanh.comp (continuous_skTapField t h τ i continuous_const))).pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbd N h τ i

end ClassicalMagTAP

end Papers.arxiv_2102_10178
