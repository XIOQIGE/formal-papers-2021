module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.AndoCompactness

public import Papers.arxiv_2109_10612.AndoSlidingHump

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Necessity Direction of Ando's Weak* Compactness Criterion

This module completes the proof of Theorem 2 (`lines 276–280`, Ando 1962) in Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* **Necessity (`satisfiesAndoCondition_of_isWeakStarRelSeqCompact`)**: On a finite measure space,
  every $\sigma(L^\Phi, L^\Psi)$-relatively sequentially compact subset $A \subset L^\Phi$ is
  bounded in Luxemburg norm and satisfies Ando's modular decay condition
  $\lim_{\lambda \to \infty} \sup_{h \in A} \lambda \mathbb{E}[\Phi(h / \lambda)] = 0$.
* **Full characterization (`isWeakStarRelSeqCompact_iff_satisfiesAndoCondition`)**: On a finite
  measure space, a subset $A \subset L^\Phi$ is $\sigma(L^\Phi, L^\Psi)$-relatively sequentially
  compact if and only if $A$ satisfies Ando's condition.

## Main declarations

* `Papers.arxiv_2109_10612.satisfiesAndoCondition_of_isWeakStarRelSeqCompact`
* `Papers.arxiv_2109_10612.isWeakStarRelSeqCompact_iff_satisfiesAndoCondition`

## Source correspondence

* `main.tex`, Section 3 (`lines 276–280`): Theorem 2 (Ando's
  weak* compactness theorem, necessity and equivalence).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section AndoNecessity

private lemma exists_luxemburgNorm_le_of_isWeakStarRelSeqCompact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {A : Set (Ω → ℝ)} (hcomp : IsWeakStarRelSeqCompact P Φ A) :
    ∃ R : ℝ, 0 < R ∧ ∀ h ∈ A,
      MemOrlicz (toYoungFunction Φ) h P ∧ luxemburgNorm Φ h P ≤ R := by
  rw [isWeakStarRelSeqCompact_def] at hcomp
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ h ∈ A, (n : ℝ) < luxemburgNorm Φ h P := by
    intro n
    rcases le_or_gt (n : ℝ) 0 with hn0 | hn0
    · obtain ⟨h, hh, hgt⟩ := hnot 1 zero_lt_one
      exact ⟨h, hh, lt_of_le_of_lt hn0 (lt_trans zero_lt_one (hgt (hcomp.1 h hh)))⟩
    · obtain ⟨h, hh, hgt⟩ := hnot (n : ℝ) hn0
      exact ⟨h, hh, hgt (hcomp.1 h hh)⟩
  choose seq hseq_mem hseq_norm using hex
  obtain ⟨φ, h₀, hφ_mono, _, hh₀_weak⟩ := hcomp.2 seq hseq_mem
  have : Fact (IsNFunction Φ) := ⟨hΦ⟩
  have : CompleteSpace (orliczClosure ℝ (nComplement Φ) P) :=
    isClosed_orliczClosure.completeSpace_coe
  let u : ℕ → OrliczSpace ℝ Φ P := fun n ↦
    (hcomp.1 (seq (φ n)) (hseq_mem (φ n))).toOrliczSpace (seq (φ n))
  let T : ℕ → StrongDual ℝ (orliczClosure ℝ (nComplement Φ) P) :=
    fun n ↦ OrliczSpace.orliczClosurePairing (u n)
  have hT_bdd : ∀ v : orliczClosure ℝ (nComplement Φ) P, ∃ C : ℝ, ∀ n : ℕ, ‖T n v‖ ≤ C := by
    intro v
    have htend : Tendsto (fun n ↦ T n v) atTop (𝓝 (∫ ω, h₀ ω * v.1 ω ∂P)) := by
      have hcongr : (fun n ↦ T n v) = fun n ↦ ∫ ω, seq (φ n) ω * v.1 ω ∂P := by
        ext n
        dsimp only [T]
        rw [OrliczSpace.orliczClosurePairing_apply]
        refine integral_congr_ae ?_
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hcomp.1 (seq (φ n)) (hseq_mem (φ n)))]
          with ω hω
        simp [u, hω, RCLike.inner_apply, mul_comm]
      rw [hcongr]
      exact hh₀_weak v.1 (OrliczSpace.memOrlicz v.1)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    refine ⟨|∫ ω, h₀ ω * v.1 ω ∂P| + 1 + ∑ n ∈ Finset.range N₀, ‖T n v‖, fun n ↦ ?_⟩
    by_cases hn : n < N₀
    · have hle : ‖T n v‖ ≤ ∑ m ∈ Finset.range N₀, ‖T m v‖ :=
        Finset.single_le_sum (fun m _ ↦ norm_nonneg (T m v)) (Finset.mem_range.mpr hn)
      linarith [abs_nonneg (∫ ω, h₀ ω * v.1 ω ∂P)]
    · have h1 := (hN₀ n (not_lt.mp hn)).le
      rw [Real.dist_eq] at h1
      rw [Real.norm_eq_abs]
      have htri : |T n v| ≤ |T n v - ∫ ω, h₀ ω * v.1 ω ∂P| + |∫ ω, h₀ ω * v.1 ω ∂P| := by
        simpa using abs_add_le (T n v - ∫ ω, h₀ ω * v.1 ω ∂P) (∫ ω, h₀ ω * v.1 ω ∂P)
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N₀, ‖T m v‖ :=
        Finset.sum_nonneg fun m _ ↦ norm_nonneg (T m v)
      linarith
  obtain ⟨C, hC⟩ := banach_steinhaus hT_bdd
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hT_eq := OrliczSpace.exists_orliczClosurePairing_eq (T N)
  obtain ⟨w, hw_eq, hw_norm⟩ := hT_eq
  have hwu : w = u N := OrliczSpace.orliczClosurePairing_injective hw_eq
  have hnorm_le : luxemburgNorm Φ (seq (φ N)) P ≤ C := by
    rw [← OrliczSpace.norm_toOrliczSpace (hcomp.1 (seq (φ N)) (hseq_mem (φ N)))]
    change ‖u N‖ ≤ C
    rw [← hwu]
    exact hw_norm.trans (hC N)
  have hN_le_phi : (N : ℝ) ≤ (φ N : ℝ) := by exact_mod_cast hφ_mono.id_le N
  have hlt : (N : ℝ) < luxemburgNorm Φ (seq (φ N)) P :=
    lt_of_le_of_lt hN_le_phi (hseq_norm (φ N))
  linarith

/-- **Delbaen Section 3, Theorem 2 (`lines 276–280`, necessity direction, Ando 1962)**:
On a finite measure space, if a subset $A \subset L^\Phi$ is $\sigma(L^\Phi, L^\Psi)$-relatively
sequentially compact, then $A$ satisfies Ando's condition
$\lim_{\lambda \to \infty} \sup_{h \in A} \lambda \mathbb{E}[\Phi(h / \lambda)] = 0$. -/
theorem satisfiesAndoCondition_of_isWeakStarRelSeqCompact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {A : Set (Ω → ℝ)} (hcomp : IsWeakStarRelSeqCompact P Φ A) :
    SatisfiesAndoCondition P Φ A := by
  obtain ⟨R, hR, hR_bdd⟩ := exists_luxemburgNorm_le_of_isWeakStarRelSeqCompact hΦ hcomp
  rw [satisfiesAndoCondition_def]
  rw [isWeakStarRelSeqCompact_def] at hcomp
  refine ⟨hcomp.1, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq⟩ := hnot
  have hseq_ex : ∀ n : ℕ, ∃ (lam : ℝ) (h : Ω → ℝ),
      2 * R ≤ lam ∧ (n + 1 : ℝ) ≤ lam ∧ h ∈ A ∧
      ε₀ / 2 ≤ lam * ∫ ω, Φ (h ω / lam) ∂P := by
    intro n
    let Λ : ℝ := max (2 * R) ((n + 1 : ℝ))
    obtain ⟨lam, hlam_ge, h, hh, hbad⟩ := hfreq Λ (by positivity)
    have h2R_le : 2 * R ≤ lam := (le_max_left _ _).trans hlam_ge
    have hn_le : (n + 1 : ℝ) ≤ lam := (le_max_right _ _).trans hlam_ge
    have hint := (integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd h hh).1 hR
      (hR_bdd h hh).2 h2R_le).1
    have hgt : ε₀ < lam * ∫ ω, Φ (h ω / lam) ∂P := hbad hint
    exact ⟨lam, h, h2R_le, hn_le, hh, (half_lt_self hε₀).le.trans hgt.le⟩
  choose lam_seq h_seq hlam_2R hlam_nat hh_mem hlam_lower using hseq_ex
  obtain ⟨φ, h₀, hφ_mono, hh₀_mem, hh₀_weak⟩ := hcomp.2 h_seq hh_mem
  let μ₀ : ℝ := max (2 * R) (max (2 * (luxemburgNorm Φ h₀ P + 1)) 2)
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hμ₀_2R : 2 * R ≤ μ₀ := le_max_left _ _
  have hμ₀_h₀ : 2 * (luxemburgNorm Φ h₀ P + 1) ≤ μ₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  let B₀ : ℝ := 2 * R + 2 * (luxemburgNorm Φ h₀ P + 1)
  have hB₀ : 0 < B₀ := by linarith [luxemburgNorm_nonneg Φ h₀ P]
  have h_h₀_decay := tendsto_mul_integral_div_of_memOrlicz hΦ hh₀_mem
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (h_h₀_decay.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₀ / 4)))
  have hφ_lam_tend : Tendsto (fun k ↦ lam_seq (φ k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ hlam_nat (φ k)) ?_
    exact (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hφ_lam_tend.eventually (eventually_ge_atTop (max (2 * M₀) (4 * μ₀))))
  let g : ℕ → Ω → ℝ := fun k ω ↦ (h_seq (φ (k + K)) ω - h₀ ω) / (2 * μ₀)
  let μ : ℕ → ℝ := fun k ↦ lam_seq (φ (k + K)) / (4 * μ₀)
  have hν_ge_M₀ : ∀ k, M₀ ≤ lam_seq (φ (k + K)) / 2 := fun k ↦ by
    have h1 := hK (k + K) (Nat.le_add_left K k)
    linarith [le_max_left (2 * M₀) (4 * μ₀)]
  have hμ_ge1 : ∀ k, 1 ≤ μ k := fun k ↦ by
    have h1 := hK (k + K) (Nat.le_add_left K k)
    have h2 : 4 * μ₀ ≤ lam_seq (φ (k + K)) := (le_max_right (2 * M₀) (4 * μ₀)).trans h1
    dsimp only [μ]
    rw [le_div_iff₀ (by positivity : 0 < 4 * μ₀)]
    linarith
  have hμ_tend : Tendsto μ atTop atTop :=
    (hφ_lam_tend.comp (tendsto_add_atTop_nat K)).atTop_div_const (by positivity)
  have hg_mem : ∀ k, MemOrlicz (toYoungFunction Φ) (g k) P := fun k ↦ by
    have hdiff : MemOrlicz (toYoungFunction Φ) (fun ω ↦ h_seq (φ (k + K)) ω - h₀ ω) P :=
      (hR_bdd _ (hh_mem _)).1.sub hΦ.isYoungFunction hh₀_mem
    exact (hdiff.const_smul hΦ.isYoungFunction (2 * μ₀)⁻¹).congr_ae
      (Eventually.of_forall fun ω ↦ by
        simp only [g, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul])
  have hmod_g : ∀ (k : ℕ) (lam : ℝ), 1 ≤ lam →
      Integrable (fun ω ↦ Φ (g k ω / lam)) P ∧ lam * ∫ ω, Φ (g k ω / lam) ∂P ≤ B₀ := by
    intro k lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hhi_h := integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd _ (hh_mem (φ (k + K)))).1
      hR (hR_bdd _ (hh_mem _)).2 hμ₀_2R
    have hR_h₀ : 0 < luxemburgNorm Φ h₀ P + 1 := by linarith [luxemburgNorm_nonneg Φ h₀ P]
    have hhi_h₀ := integrable_and_le_of_luxemburgNorm_le hΦ hh₀_mem
      hR_h₀ (by linarith) hμ₀_h₀
    have hpt_conv : ∀ ω, Φ (g k ω / 1) ≤
        (1 / 2 : ℝ) * Φ (h_seq (φ (k + K)) ω / μ₀) + (1 / 2 : ℝ) * Φ (h₀ ω / μ₀) := by
      intro ω
      have hconv := hΦ.convexOn.2 (mem_univ (h_seq (φ (k + K)) ω / μ₀))
        (mem_univ (-h₀ ω / μ₀)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, neg_div, hΦ.map_neg] at hconv
      have heq : (1 / 2 : ℝ) * (h_seq (φ (k + K)) ω / μ₀) +
          (1 / 2 : ℝ) * -(h₀ ω / μ₀) = g k ω / 1 := by
        dsimp only [g]; ring
      rwa [heq] at hconv
    have hint_1 : Integrable (fun ω ↦ Φ (g k ω / 1)) P := by
      refine ((hhi_h.1.const_mul (1 / 2 : ℝ)).add (hhi_h₀.1.const_mul (1 / 2 : ℝ))).mono'
        ((hΦ.continuous.comp (continuous_id.div_const 1)).comp_aestronglyMeasurable
          (hg_mem k).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hΦ.nonneg _)]; exact hpt_conv ω)
    have hmod_1 : (1 : ℝ) * ∫ ω, Φ (g k ω / 1) ∂P ≤ B₀ := by
      have hμ₀_ge_one : 1 ≤ 2 * μ₀ := by
        have h2 : (2 : ℝ) ≤ μ₀ := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      calc (1 : ℝ) * ∫ ω, Φ (g k ω / 1) ∂P
          ≤ (2 * μ₀) * ∫ ω, Φ (g k ω / 1) ∂P :=
            mul_le_mul_of_nonneg_right hμ₀_ge_one (integral_nonneg fun _ ↦ hΦ.nonneg _)
        _ ≤ (2 * μ₀) * ∫ ω, ((1 / 2 : ℝ) * Φ (h_seq (φ (k + K)) ω / μ₀) +
              (1 / 2 : ℝ) * Φ (h₀ ω / μ₀)) ∂P :=
            mul_le_mul_of_nonneg_left
              (integral_mono hint_1 ((hhi_h.1.const_mul _).add (hhi_h₀.1.const_mul _)) hpt_conv)
              (by positivity)
        _ = μ₀ * ∫ ω, Φ (h_seq (φ (k + K)) ω / μ₀) ∂P + μ₀ * ∫ ω, Φ (h₀ ω / μ₀) ∂P := by
            rw [integral_add (hhi_h.1.const_mul _) (hhi_h₀.1.const_mul _),
              integral_const_mul, integral_const_mul]
            ring
        _ ≤ B₀ := add_le_add hhi_h.2 hhi_h₀.2
    have hpt_anti : ∀ ω, lam * Φ (g k ω / lam) ≤ 1 * Φ (g k ω / 1) :=
      fun ω ↦ mul_phi_div_antitone hΦ zero_lt_one hlam (g k ω)
    have hint_lam : Integrable (fun ω ↦ Φ (g k ω / lam)) P := by
      refine (hint_1.const_mul (1 / lam)).mono'
        ((hΦ.continuous.comp (continuous_id.div_const lam)).comp_aestronglyMeasurable
          (hg_mem k).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hΦ.nonneg _), div_mul_eq_mul_div, le_div_iff₀' hlam_pos]
      exact hpt_anti ω
    refine ⟨hint_lam, ?_⟩
    calc lam * ∫ ω, Φ (g k ω / lam) ∂P
        = ∫ ω, lam * Φ (g k ω / lam) ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, 1 * Φ (g k ω / 1) ∂P :=
          integral_mono (hint_lam.const_mul lam) (hint_1.const_mul 1) hpt_anti
      _ = 1 * ∫ ω, Φ (g k ω / 1) ∂P := integral_const_mul _ _
      _ ≤ B₀ := hmod_1
  have hlower_g : ∀ k, ε₀ / (8 * μ₀) ≤ μ k * ∫ ω, Φ (g k ω / μ k) ∂P := by
    intro k
    let n := φ (k + K)
    let ν := lam_seq n / 2
    have hμ_pos : 0 < μ k := lt_of_lt_of_le zero_lt_one (hμ_ge1 k)
    have hν_eq : ν = 2 * μ₀ * μ k := by
      dsimp only [ν, μ, n]; field_simp [hμ₀_pos.ne']; norm_num
    have hν_pos : 0 < ν := by rw [hν_eq]; positivity
    have hpt_conv : ∀ ω, Φ (h_seq n ω / lam_seq n) ≤
        (1 / 2 : ℝ) * Φ (g k ω / μ k) + (1 / 2 : ℝ) * Φ (h₀ ω / ν) := by
      intro ω
      have hconv := hΦ.convexOn.2 (mem_univ (g k ω / μ k)) (mem_univ (h₀ ω / ν))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have heq : (1 / 2 : ℝ) * (g k ω / μ k) + (1 / 2 : ℝ) * (h₀ ω / ν) =
          h_seq n ω / lam_seq n := by
        dsimp only [g, μ, ν, n]; field_simp [hμ₀_pos.ne', hμ_pos.ne']; ring
      rwa [heq] at hconv
    have hint_h := (integrable_and_le_of_luxemburgNorm_le hΦ (hR_bdd _ (hh_mem n)).1
      hR (hR_bdd _ (hh_mem n)).2 (hlam_2R n)).1
    have hint_g := (hmod_g k (μ k) (hμ_ge1 k)).1
    have hR_h₀ : 0 < luxemburgNorm Φ h₀ P + 1 := by linarith [luxemburgNorm_nonneg Φ h₀ P]
    have hν_h₀ : 2 * (luxemburgNorm Φ h₀ P + 1) ≤ ν := by
      have h1 := hK (k + K) (Nat.le_add_left K k)
      have h2 : 4 * μ₀ ≤ lam_seq n := (le_max_right (2 * M₀) (4 * μ₀)).trans h1
      have h3 : 2 * μ₀ ≤ ν := by dsimp only [ν]; linarith
      linarith
    have hint_h₀ := (integrable_and_le_of_luxemburgNorm_le hΦ hh₀_mem
      hR_h₀ (by linarith) hν_h₀).1
    have hint_lam_h : lam_seq n * ∫ ω, Φ (h_seq n ω / lam_seq n) ∂P ≤
        ν * ∫ ω, Φ (g k ω / μ k) ∂P + ν * ∫ ω, Φ (h₀ ω / ν) ∂P := by
      have hlam_eq : lam_seq n = 2 * ν := by dsimp only [ν, n]; ring
      have hpt_conv' : ∀ ω, Φ (h_seq n ω / (2 * ν)) ≤
          (1 / 2 : ℝ) * Φ (g k ω / μ k) + (1 / 2 : ℝ) * Φ (h₀ ω / ν) := by
        simpa only [← hlam_eq] using hpt_conv
      have hint_h' : Integrable (fun ω ↦ Φ (h_seq n ω / (2 * ν))) P := by
        simpa only [← hlam_eq] using hint_h
      calc lam_seq n * ∫ ω, Φ (h_seq n ω / lam_seq n) ∂P
          = (2 * ν) * ∫ ω, Φ (h_seq n ω / (2 * ν)) ∂P := by rw [← hlam_eq]
        _ ≤ (2 * ν) *
              ∫ ω, ((1 / 2 : ℝ) * Φ (g k ω / μ k) + (1 / 2 : ℝ) * Φ (h₀ ω / ν)) ∂P :=
            mul_le_mul_of_nonneg_left
              (integral_mono hint_h' ((hint_g.const_mul _).add (hint_h₀.const_mul _)) hpt_conv')
              (by positivity)
        _ = ν * ∫ ω, Φ (g k ω / μ k) ∂P + ν * ∫ ω, Φ (h₀ ω / ν) ∂P := by
            rw [integral_add (hint_g.const_mul _) (hint_h₀.const_mul _),
              integral_const_mul, integral_const_mul]
            ring
    have hh₀_small : ν * ∫ ω, Φ (h₀ ω / ν) ∂P ≤ ε₀ / 4 := (hM₀ ν (hν_ge_M₀ k)).le
    have hprod_ge : ε₀ / 4 ≤ (2 * μ₀) * (μ k * ∫ ω, Φ (g k ω / μ k) ∂P) := by
      have hmul_eq : (2 * μ₀) * (μ k * ∫ ω, Φ (g k ω / μ k) ∂P) = ν * ∫ ω, Φ (g k ω / μ k) ∂P := by
        rw [hν_eq]; ring
      linarith [hlam_lower n]
    rw [div_le_iff₀' (by positivity : 0 < 8 * μ₀)]
    linarith
  have hweak_g : ∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P →
      Tendsto (fun k ↦ ∫ ω, g k ω * η ω ∂P) atTop (𝓝 0) := by
    intro η hη
    have hw := (hh₀_weak η hη).comp (tendsto_add_atTop_nat K)
    have hsub := (hw.sub_const (∫ ω, h₀ ω * η ω ∂P)).const_mul (2 * μ₀)⁻¹
    rw [sub_self, mul_zero] at hsub
    refine hsub.congr fun k ↦ ?_
    have hi1 := (integrable_mul_of_memOrlicz_nComplement hΦ
      (hR_bdd _ (hh_mem (φ (k + K)))).1 hη).1
    have hi2 := (integrable_mul_of_memOrlicz_nComplement hΦ hh₀_mem hη).1
    dsimp only [Function.comp_apply]
    rw [← integral_sub hi1 hi2, ← integral_const_mul]
    congr 1 with ω
    dsimp only [g]
    ring
  exact exists_sliding_hump_contradiction hΦ (by positivity : 0 < ε₀ / (8 * μ₀)) hB₀
    hg_mem hμ_ge1 hμ_tend hmod_g hlower_g hweak_g

/-- **Delbaen Section 3, Theorem 2 (`lines 276–280`, Ando 1962, full equivalence)**:
On a finite measure space, a subset $A \subset L^\Phi$ is $\sigma(L^\Phi, L^\Psi)$-relatively
sequentially compact if and only if $A$ satisfies Ando's condition
$\lim_{\lambda \to \infty} \sup_{h \in A} \lambda \mathbb{E}[\Phi(h / \lambda)] = 0$. -/
theorem isWeakStarRelSeqCompact_iff_satisfiesAndoCondition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {A : Set (Ω → ℝ)} :
    IsWeakStarRelSeqCompact P Φ A ↔ SatisfiesAndoCondition P Φ A :=
  ⟨satisfiesAndoCondition_of_isWeakStarRelSeqCompact hΦ,
   isWeakStarRelSeqCompact_of_satisfiesAndoCondition hΦ⟩

end AndoNecessity

end Papers.arxiv_2109_10612
