module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamshad Husain, Uqba Rafat, "Inertial
   Modified S-Iteration Process for Split Monotone Inclusion and Fixed Point Problem In Real
   Hilbert Space", arXiv:2110.03910, https://arxiv.org/abs/2110.03910. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03910.Preliminaries
public import Papers.arxiv_2110_03910.Algorithm

import Papers.arxiv_2110_03910.WeakConvergence

/-!
# Strong Convergence Theorems for the Inertial Modified S-Iteration

Section 3 strong convergence theorems under Condition (B) and semicompactness for the inertial
modified S-iteration process in real Hilbert spaces (`arXiv:2110.03910`, Husain and Rafat,
2021).

## Main declarations

- `Papers.arxiv_2110_03910.theorem_3_3_general`, `Papers.arxiv_2110_03910.theorem_3_3`,
  `Papers.arxiv_2110_03910.theorem_3_3_of_cocoercive`: strong convergence to a common fixed
  point of $\mathcal{S}$ and $\mathfrak{J}'$ under Condition (B).
- `Papers.arxiv_2110_03910.theorem_3_4_general`, `Papers.arxiv_2110_03910.theorem_3_4`,
  `Papers.arxiv_2110_03910.theorem_3_4_of_cocoercive`: strong convergence to a common fixed
  point of $\mathcal{S}$ and $\mathfrak{J}'$ when $\mathcal{S}$ is semicompact.

## Source correspondence

- `ASVAO-Template.tex` (`arXiv:2110.03910`), Section 3:
  - Theorem 3.3 (lines 434–436): `theorem_3_3_general`, `theorem_3_3`,
    `theorem_3_3_of_cocoercive`.
  - Theorem 3.4 (lines 480–482): `theorem_3_4_general`, `theorem_3_4`,
    `theorem_3_4_of_cocoercive`.

## Formalization Notes

- None for theorem statements covered in this file. The proof of Theorem 3.3 is formalized
  rigorously via uniform Cauchy tail bounds on `Metric.infDist` without the invalid infimum
  splitting (`ASVAO-Template.tex:441-446, 472-473`) or closedness of $\Sigma$
  (`ASVAO-Template.tex:478`).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2110_03910

section SectionThreeStrong

private lemma posPart_sub_sum_bound {p δ : ℕ → ℝ} {a C₀ : ℝ}
    (hp_nn : ∀ k, 0 ≤ p k) (ha0 : 0 ≤ a)
    (hp0 : p 0 ≤ C₀) (hstep : ∀ k ≥ 1, p k ≤ a * p (k - 1) + δ k) :
    (∀ k, p k ≤ a ^ k * C₀ + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * δ (j + 1)) ∧
      ∀ m n, m ≤ n →
        (1 - a) * ∑ k ∈ Finset.Ico m n, p k ≤ p m + ∑ k ∈ Finset.Ico m n, δ (k + 1) := by
  have hpoint : ∀ k, p k ≤ a ^ k * C₀ + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * δ (j + 1) := by
    intro k
    induction k with
    | zero => simpa using hp0
    | succ k ih =>
      have hk := hstep (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hk
      have hmul := mul_le_mul_of_nonneg_left ih ha0
      have hsum_eq : a * (a ^ k * C₀ + ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * δ (j + 1)) +
          δ (k + 1) = a ^ (k + 1) * C₀ +
            ∑ j ∈ Finset.range (k + 1), a ^ (k - j) * δ (j + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum]
        have hidx : ∀ j ∈ Finset.range k,
            a * (a ^ (k - 1 - j) * δ (j + 1)) = a ^ (k - j) * δ (j + 1) := by
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hpow : k - j = (k - 1 - j) + 1 := by omega
          rw [hpow, pow_succ']
          ring
        rw [Finset.sum_congr rfl hidx]
        ring
      have hcomb : p (k + 1) ≤ a * (a ^ k * C₀ +
          ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * δ (j + 1)) + δ (k + 1) := by linarith
      simpa only [Nat.add_sub_cancel] using hcomb.trans_eq hsum_eq
  refine ⟨hpoint, fun m n hmn ↦ ?_⟩
  have hsum_step : ∑ k ∈ Finset.Ico m n, p (k + 1) ≤
      a * ∑ k ∈ Finset.Ico m n, p k + ∑ k ∈ Finset.Ico m n, δ (k + 1) := by
    calc ∑ k ∈ Finset.Ico m n, p (k + 1)
        ≤ ∑ k ∈ Finset.Ico m n, (a * p k + δ (k + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simpa only [Nat.add_sub_cancel] using hstep (k + 1) (by omega)
      _ = a * ∑ k ∈ Finset.Ico m n, p k + ∑ k ∈ Finset.Ico m n, δ (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hshift : ∑ k ∈ Finset.Ico m n, p (k + 1) + p m = ∑ k ∈ Finset.Ico m n, p k + p n := by
    have h1 : ∑ k ∈ Finset.Ico m n, p (k + 1) = ∑ k ∈ Finset.Ico (m + 1) (n + 1), p k := by
      simpa [add_comm] using Finset.sum_Ico_add p m n 1
    rw [h1]
    have hsplit1 : p m + ∑ k ∈ Finset.Ico (m + 1) (n + 1), p k =
        ∑ k ∈ Finset.Ico m (n + 1), p k :=
      (Finset.sum_eq_sum_Ico_succ_bot (by omega : m < n + 1) p).symm
    have hsplit2 : ∑ k ∈ Finset.Ico m (n + 1), p k =
        ∑ k ∈ Finset.Ico m n, p k + p n :=
      Finset.sum_Ico_succ_top hmn p
    linarith
  have hpn : 0 ≤ p n := hp_nn n
  linarith

/-- General strong convergence of the inertial modified S-iteration of two nonexpansive maps
$S, J' : H \to H$ under Condition (B) relative to a nonempty subset $\Sigma$ of common fixed
points. -/
theorem theorem_3_3_general {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S J' : H → H} (hS : LipschitzWith 1 S) (hJ' : LipschitzWith 1 J')
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    {Sigma : Set H} (hSigma_ne : Sigma.Nonempty)
    (hSigma_sub : Sigma ⊆ Function.fixedPoints S ∩ Function.fixedPoints J')
    (hCondB : SatisfiesConditionB Set.univ Sigma S J') :
    ∃ q ∈ Function.fixedPoints S ∩ Function.fixedPoints J',
      Tendsto (inertialModSSeq S J' θ α β x₀ x₁) atTop (𝓝 q) := by
  let x := inertialModSSeq S J' θ α β x₀ x₁
  have ⟨xStar, hxStar_mem⟩ := hSigma_ne
  have hxStar : xStar ∈ Function.fixedPoints S ∩ Function.fixedPoints J' := hSigma_sub hxStar_mem
  have h31 := theorem_3_1_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hxStar
  have hIcc : Set.Icc δ (1 - δ) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨hδ.1.le.trans hz.1, hz.2.trans (by linarith [hδ.1])⟩
  obtain ⟨K, _, hK⟩ := inertialModS_bounded_sub hS hJ' x₀ x₁ hθ_sum
    (fun n hn ↦ (hθ_bnd n hn).1) (fun n hn ↦ hIcc (hα n hn)) (fun n hn ↦ hIcc (hβ n hn))
    hxStar.1 hxStar.2
  have hdiff_bdd : ∀ n, ‖x (n + 1) - x n‖ ≤ 2 * K := fun n ↦ by
    calc ‖x (n + 1) - x n‖
        = ‖(x (n + 1) - xStar) - (x n - xStar)‖ := by congr 1; abel
      _ ≤ ‖x (n + 1) - xStar‖ + ‖x n - xStar‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add (hK (n + 1)) (hK n)
      _ = 2 * K := by ring
  let d : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else θ n * (1 + θ n) * ‖x n - x (n - 1)‖ ^ 2
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ by
    cases n with
    | zero => simp [d]
    | succ m =>
      simp only [d, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hθm := (hθ_bnd (m + 1) (by omega)).1
      positivity
  have hd_sum : Summable d :=
    inertialModS_delta_summable x₀ x₁ hθ_sum hθ_bnd hθBar.1 hdiff_bdd
  let θ' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else θ n
  have hθ'_bnd : ∀ n ≥ 1, 0 ≤ θ' n ∧ θ' n ≤ θBar := fun n hn ↦ by
    have hne : n ≠ 0 := by omega
    simpa [θ', hne] using hθ_bnd n hn
  let Psi : ℕ → ℝ := fun n ↦ (Metric.infDist (x n) Sigma) ^ 2
  have hPsi_rec : ∀ n ≥ 1, Psi (n + 1) ≤ Psi n + θ' n * (Psi n - Psi (n - 1)) + d n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [Psi, θ', d, hne, ↓reduceIte, Nat.add_sub_cancel]
    have hθm : 0 ≤ θ (m + 1) := (hθ_bnd (m + 1) (by omega)).1
    have hle_eps : ∀ ε > 0, (Metric.infDist (x (m + 2)) Sigma) ^ 2 ≤
        (1 + θ (m + 1)) * (Metric.infDist (x (m + 1)) Sigma + ε) ^ 2 -
          θ (m + 1) * (Metric.infDist (x m) Sigma) ^ 2 +
          θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2 := by
      intro ε hε
      obtain ⟨y, hy_mem, hy_lt⟩ := (Metric.infDist_lt_iff hSigma_ne).mp
        (lt_add_of_pos_right _ hε)
      have hy_fix := hSigma_sub hy_mem
      have hstep := norm_inertialModSSeq_sq_step hS hJ' θ α β x₀ x₁ hy_fix.1 hy_fix.2 m
        (hIcc (hα (m + 1) (by omega))) (hIcc (hβ (m + 1) (by omega)))
      have h1 : (Metric.infDist (x (m + 2)) Sigma) ^ 2 ≤ ‖x (m + 2) - y‖ ^ 2 := by
        refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hy_mem
      have h2 : (Metric.infDist (x m) Sigma) ^ 2 ≤ ‖x m - y‖ ^ 2 := by
        refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hy_mem
      have h3 : ‖x (m + 1) - y‖ ^ 2 ≤ (Metric.infDist (x (m + 1)) Sigma + ε) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa [dist_eq_norm] using hy_lt.le
      nlinarith
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    have hlim_eps : Tendsto (fun ε : ℝ ↦
        (1 + θ (m + 1)) * (Metric.infDist (x (m + 1)) Sigma + ε) ^ 2 -
          θ (m + 1) * (Metric.infDist (x m) Sigma) ^ 2 +
          θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2)
        (𝓝[>] 0) (𝓝 ((1 + θ (m + 1)) * (Metric.infDist (x (m + 1)) Sigma) ^ 2 -
          θ (m + 1) * (Metric.infDist (x m) Sigma) ^ 2 +
          θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2)) := by
      have h1 : Tendsto (fun ε : ℝ ↦
          (1 + θ (m + 1)) * (Metric.infDist (x (m + 1)) Sigma + ε) ^ 2) (𝓝[>] 0)
          (𝓝 ((1 + θ (m + 1)) * (Metric.infDist (x (m + 1)) Sigma) ^ 2)) := by
        simpa using ((tendsto_const_nhds.add hid).pow 2).const_mul (1 + θ (m + 1))
      exact (h1.sub tendsto_const_nhds).add tendsto_const_nhds
    have hmain : (Metric.infDist (x (m + 2)) Sigma) ^ 2 ≤
        (1 + θ (m + 1)) * (Metric.infDist (x (m + 1)) Sigma) ^ 2 -
          θ (m + 1) * (Metric.infDist (x m) Sigma) ^ 2 +
          θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2 :=
      ge_of_tendsto hlim_eps (eventually_nhdsWithin_of_forall fun ε hε ↦ hle_eps ε hε)
    rw [show m + 1 + 1 = m + 2 from rfl]
    linarith
  obtain ⟨_, l₂, _, hl₂⟩ := lemma_2_3 (ψ := Psi) (fun _ ↦ sq_nonneg _) hd_nn hd_sum
    hθBar.2 hθ'_bnd hPsi_rec
  let r₀ : ℝ := Real.sqrt l₂
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg l₂
  have hdist_lim : Tendsto (fun n ↦ Metric.infDist (x n) Sigma) atTop (𝓝 r₀) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (Psi n)) atTop (𝓝 r₀) :=
      (Continuous.tendsto Real.continuous_sqrt l₂).comp hl₂
    simpa [Psi, Real.sqrt_sq Metric.infDist_nonneg] using hsqrt
  have hr₀_zero : r₀ = 0 := by
    by_contra hr₀_ne
    have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_nn (Ne.symm hr₀_ne)
    obtain ⟨f, _, hf_mono, _, hf_pos, hf_ineq⟩ := hCondB
    have hhalf_pos : 0 < r₀ / 2 := half_pos hr₀_pos
    have hlt_ev : ∀ᶠ n in atTop, r₀ / 2 < Metric.infDist (x n) Sigma :=
      hdist_lim.eventually (lt_mem_nhds (by linarith))
    have hle_max : ∀ᶠ n in atTop, f (r₀ / 2) ≤ max ‖x n - S (x n)‖ ‖x n - J' (x n)‖ := by
      filter_upwards [hlt_ev] with n hn
      have h1 : f (r₀ / 2) ≤ f (Metric.infDist (x n) Sigma) :=
        hf_mono hhalf_pos.le Metric.infDist_nonneg hn.le
      exact h1.trans (hf_ineq (x n) (Set.mem_univ _))
    have hmax_lim : Tendsto (fun n ↦ max ‖x n - S (x n)‖ ‖x n - J' (x n)‖) atTop (𝓝 0) := by
      simpa using h31.2.1.max h31.2.2
    have hle_zero : f (r₀ / 2) ≤ 0 := ge_of_tendsto hmax_lim hle_max
    linarith [hf_pos (r₀ / 2) hhalf_pos]
  have hdist_zero : Tendsto (fun n ↦ Metric.infDist (x n) Sigma) atTop (𝓝 0) :=
    hr₀_zero ▸ hdist_lim
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let ε' : ℝ := min (ε / 4) (1 / 2)
    have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
    have hε'_lt : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h4ε' : 4 * ε' ≤ ε := by
      have h1 : ε' ≤ ε / 4 := min_le_left _ _
      linarith
    let C₀ : ℝ := (2 * K + 1) ^ 2
    let ε₂ : ℝ := (1 - θBar) * ε' ^ 2 / 5
    have h1θ : 0 < 1 - θBar := sub_pos.mpr hθBar.2
    have hε₂_pos : 0 < ε₂ := by positivity
    have hd_shift_sum : Summable (fun k ↦ d (k + 1)) := (summable_nat_add_iff 1).mpr hd_sum
    have hcs_d : CauchySeq (fun N ↦ ∑ k ∈ Finset.range N, d (k + 1)) :=
      hd_shift_sum.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨r, hr⟩ := Metric.cauchySeq_iff.mp hcs_d ε₂ hε₂_pos
    have htail_d : ∀ a b, r ≤ a → a ≤ b → ∑ k ∈ Finset.Ico a b, d (k + 1) < ε₂ := by
      intro a b ha hab
      have hdist := hr b (ha.trans hab) a ha
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hab,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hd_nn (k + 1))] at hdist
      exact hdist
    have hpow_lim : Tendsto (fun m ↦ θBar ^ m * C₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθBar.1 hθBar.2).mul_const C₀
    have hpow_shift_lim : Tendsto (fun m ↦ θBar ^ (m - r) * ∑' k, d (k + 1)) atTop (𝓝 0) := by
      have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθBar.1 hθBar.2).comp
        (tendsto_sub_atTop_nat r)).mul_const (∑' k, d (k + 1))
      simpa using hlim
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds hε₂_pos))
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hpow_shift_lim.eventually (gt_mem_nhds hε₂_pos))
    obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp (hdist_zero.eventually (gt_mem_nhds hε'_pos))
    let m : ℕ := max (max M₁ M₂) (max (r + 1) M₃)
    have hm_M1 : M₁ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm_M2 : M₂ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm_r1 : r + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm_M3 : M₃ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have hinf_m : Metric.infDist (x m) Sigma < ε' := hM₃ m hm_M3
    obtain ⟨y, hy_mem, hy_dist⟩ := (Metric.infDist_lt_iff hSigma_ne).mp hinf_m
    rw [dist_eq_norm] at hy_dist
    have hy_fix := hSigma_sub hy_mem
    have hy_xStar : ‖y - xStar‖ ≤ K + 1 := by
      calc ‖y - xStar‖ = ‖(y - x m) + (x m - xStar)‖ := by congr 1; abel
        _ ≤ ‖y - x m‖ + ‖x m - xStar‖ := norm_add_le _ _
        _ ≤ ε' + K := add_le_add (by rw [norm_sub_rev]; exact hy_dist.le) (hK m)
        _ ≤ K + 1 := by linarith [hε'_lt]
    let ψ_y : ℕ → ℝ := fun k ↦ ‖x k - y‖ ^ 2
    let p_y : ℕ → ℝ := fun k ↦ max (ψ_y (k + 1) - ψ_y k) 0
    have hp_y_0 : p_y 0 ≤ C₀ := by
      refine max_le ?_ (by positivity)
      have h1 : ‖x 1 - y‖ ≤ 2 * K + 1 := by
        calc ‖x 1 - y‖ = ‖(x 1 - xStar) - (y - xStar)‖ := by congr 1; abel
          _ ≤ ‖x 1 - xStar‖ + ‖y - xStar‖ := norm_sub_le _ _
          _ ≤ K + (K + 1) := add_le_add (hK 1) hy_xStar
          _ = 2 * K + 1 := by ring
      have hsq : ψ_y 1 ≤ C₀ := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [show 0 ≤ ψ_y 0 from sq_nonneg _]
    have hp_y_step : ∀ k ≥ 1, p_y k ≤ θBar * p_y (k - 1) + d k := fun k hk ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel, p_y]
      refine max_le ?_ (add_nonneg (mul_nonneg hθBar.1 (le_max_right _ _)) (hd_nn (j + 1)))
      have hsq := norm_inertialModSSeq_sq_step hS hJ' θ α β x₀ x₁ hy_fix.1 hy_fix.2 j
        (hIcc (hα (j + 1) (by omega))) (hIcc (hβ (j + 1) (by omega)))
      have hd_eq : d (j + 1) =
          θ (j + 1) * (1 + θ (j + 1)) * ‖x (j + 1) - x j‖ ^ 2 := by
        simp [d, x]
      change ψ_y (j + 2) ≤
        (1 + θ (j + 1)) * ψ_y (j + 1) - θ (j + 1) * ψ_y j + d (j + 1) at hsq
      have hθj := hθ_bnd (j + 1) (by omega)
      have h1 : ψ_y (j + 1) - ψ_y j ≤ max (ψ_y (j + 1) - ψ_y j) 0 := le_max_left _ _
      have h2 : θ (j + 1) * (ψ_y (j + 1) - ψ_y j) ≤
          θ (j + 1) * max (ψ_y (j + 1) - ψ_y j) 0 :=
        mul_le_mul_of_nonneg_left h1 hθj.1
      have h3 : θ (j + 1) * max (ψ_y (j + 1) - ψ_y j) 0 ≤
          θBar * max (ψ_y (j + 1) - ψ_y j) 0 :=
        mul_le_mul_of_nonneg_right hθj.2 (le_max_right _ _)
      linarith
    have hp_bound := posPart_sub_sum_bound (p := p_y) (δ := d)
      (fun _ ↦ le_max_right _ _) hθBar.1 hp_y_0 hp_y_step
    have hp_m_lt : p_y m < 3 * ε₂ := by
      have hpt := hp_bound.1 m
      have hpart1 : θBar ^ m * C₀ < ε₂ := hM₁ m hm_M1
      have hsplit : ∑ j ∈ Finset.range m, θBar ^ (m - 1 - j) * d (j + 1) =
          (∑ j ∈ Finset.Ico 0 r, θBar ^ (m - 1 - j) * d (j + 1)) +
            (∑ j ∈ Finset.Ico r m, θBar ^ (m - 1 - j) * d (j + 1)) := by
        rw [← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive _ (Nat.zero_le r) (by omega : r ≤ m)).symm
      have hlow : ∑ j ∈ Finset.Ico 0 r, θBar ^ (m - 1 - j) * d (j + 1) < ε₂ := by
        have hle1 : ∑ j ∈ Finset.Ico 0 r, θBar ^ (m - 1 - j) * d (j + 1) ≤
            ∑ j ∈ Finset.Ico 0 r, θBar ^ (m - r) * d (j + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjr : j < r := (Finset.mem_Ico.mp hj).2
          have hexp : m - r ≤ m - 1 - j := by omega
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hθBar.1 hθBar.2.le hexp) (hd_nn (j + 1))
        have hle2 : ∑ j ∈ Finset.Ico 0 r, θBar ^ (m - r) * d (j + 1) ≤
            θBar ^ (m - r) * ∑' k, d (k + 1) := by
          rw [← Finset.mul_sum, Nat.Ico_zero_eq_range]
          exact mul_le_mul_of_nonneg_left
            (hd_shift_sum.sum_le_tsum (Finset.range r) fun k _ ↦ hd_nn (k + 1))
            (pow_nonneg hθBar.1 _)
        exact (hle1.trans hle2).trans_lt (hM₂ m hm_M2)
      have hhigh : ∑ j ∈ Finset.Ico r m, θBar ^ (m - 1 - j) * d (j + 1) < ε₂ := by
        have hle1 : ∑ j ∈ Finset.Ico r m, θBar ^ (m - 1 - j) * d (j + 1) ≤
            ∑ j ∈ Finset.Ico r m, d (j + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hpow1 : θBar ^ (m - 1 - j) ≤ 1 := pow_le_one₀ hθBar.1 hθBar.2.le
          calc θBar ^ (m - 1 - j) * d (j + 1)
              ≤ 1 * d (j + 1) := mul_le_mul_of_nonneg_right hpow1 (hd_nn (j + 1))
            _ = d (j + 1) := one_mul _
        exact hle1.trans_lt (htail_d r m le_rfl (by omega))
      linarith
    have htail_y : ∀ n ≥ m, ‖x n - y‖ < 2 * ε' := fun n hn ↦ by
      have htel : ψ_y n - ψ_y m ≤ ∑ k ∈ Finset.Ico m n, p_y k := by
        calc ψ_y n - ψ_y m
            = ∑ k ∈ Finset.Ico m n, (ψ_y (k + 1) - ψ_y k) := by
              rw [Finset.sum_Ico_eq_sub _ hn, Finset.sum_range_sub, Finset.sum_range_sub]
              ring
          _ ≤ ∑ k ∈ Finset.Ico m n, p_y k :=
              Finset.sum_le_sum fun k _ ↦ le_max_left _ _
      have hd_tail : ∑ k ∈ Finset.Ico m n, d (k + 1) < ε₂ :=
        htail_d m n (by omega) hn
      have hsum_bnd := hp_bound.2 m n hn
      have hsum_lt : (1 - θBar) * ∑ k ∈ Finset.Ico m n, p_y k < 4 * ε₂ := by linarith
      have hdiff_lt : ψ_y n - ψ_y m < (4 * ε₂) / (1 - θBar) := by
        have := (lt_div_iff₀' h1θ).mpr hsum_lt
        linarith
      have hdiv_eq : 4 * ε₂ / (1 - θBar) = 4 / 5 * ε' ^ 2 := by
        dsimp only [ε₂]
        field_simp [h1θ.ne']
      have hxm_sq : ψ_y m < ε' ^ 2 := pow_lt_pow_left₀ hy_dist (norm_nonneg _) two_ne_zero
      have hxn_sq : ‖x n - y‖ ^ 2 < (2 * ε') ^ 2 := by
        change ψ_y n < (2 * ε') ^ 2
        have : ψ_y n < ε' ^ 2 + 4 / 5 * ε' ^ 2 := by linarith
        linarith [show ε' ^ 2 + 4 / 5 * ε' ^ 2 ≤ (2 * ε') ^ 2 by nlinarith [sq_nonneg ε']]
      by_contra! hge
      have : (2 * ε') ^ 2 ≤ ‖x n - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      linarith
    refine ⟨m, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖x n₁ - x n₂‖ = ‖(x n₁ - y) - (x n₂ - y)‖ := by congr 1; abel
      _ ≤ ‖x n₁ - y‖ + ‖x n₂ - y‖ := norm_sub_le _ _
      _ < 2 * ε' + 2 * ε' := add_lt_add (htail_y n₁ hn₁) (htail_y n₂ hn₂)
      _ ≤ ε := by linarith
  obtain ⟨q, hq_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfixS : S q = q := by
    have hS_lim : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 (q - S q)) :=
      hq_lim.sub ((hS.continuous.tendsto q).comp hq_lim)
    have h0_lim : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h31.2.1
    exact sub_eq_zero.mp (tendsto_nhds_unique hS_lim h0_lim) |>.symm
  have hfixJ' : J' q = q := by
    have hJ_lim : Tendsto (fun n ↦ x n - J' (x n)) atTop (𝓝 (q - J' q)) :=
      hq_lim.sub ((hJ'.continuous.tendsto q).comp hq_lim)
    have h0_lim : Tendsto (fun n ↦ x n - J' (x n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h31.2.2
    exact sub_eq_zero.mp (tendsto_nhds_unique hJ_lim h0_lim) |>.symm
  exact ⟨q, ⟨hfixS, hfixJ'⟩, hq_lim⟩

/-- Strong convergence under Condition (B) relative to $\Sigma = \mathcal{F}(S) \cap \Omega$
when $\mathfrak{J}' = \mathrm{splitResolventOp}\;g_1\;B_1\;g_2\;B_2\;A\;\lambda\;\gamma$. -/
theorem theorem_3_3 {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) {lam γ : ℝ} (hlam : 0 < lam)
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    (hJ' : LipschitzWith 1 (splitResolventOp g₁ B₁ g₂ B₂ A lam γ))
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A).Nonempty)
    (hCondB : SatisfiesConditionB Set.univ (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A)
      S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)) :
    ∃ q ∈ Function.fixedPoints S ∩
        Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ),
      Tendsto (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) θ α β x₀ x₁)
        atTop (𝓝 q) :=
  theorem_3_3_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hne
    (fun _ hx ↦ ⟨hx.1, smipSolSet_subset_fixedPoints_splitResolventOp hB₁ hB₂ A hlam γ hx.2⟩)
    hCondB

/-- Specialization of `theorem_3_3` under $\mu$- and $\nu$-cocoercivity and step-size
bounds. -/
theorem theorem_3_3_of_cocoercive {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    {μ ν lam γ : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hg₁ : IsCocoercive μ g₁) (hg₂ : IsCocoercive ν g₂)
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) (hlam0 : 0 < lam) (hlam1 : lam ≤ 2 * μ) (hlam2 : lam ≤ 2 * ν)
    (hγ0 : 0 ≤ γ) (hγ_le : γ * ‖A‖ ^ 2 ≤ 2 - lam / (2 * ν))
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A).Nonempty)
    (hCondB : SatisfiesConditionB Set.univ (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A)
      S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)) :
    ∃ q ∈ Function.fixedPoints S ∩
        Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ),
      Tendsto (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) θ α β x₀ x₁)
        atTop (𝓝 q) :=
  theorem_3_3 hB₁ hB₂ A hlam0 hS
    (lipschitzWith_one_splitResolventOp hμ hν hg₁ hg₂ hB₁ hB₂ A hlam0 hlam1 hlam2 hγ0 hγ_le)
    x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hne hCondB

/-- General strong convergence of the inertial modified S-iteration when $S$ is semicompact
on $H$. -/
theorem theorem_3_4_general {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S J' : H → H} (hS : LipschitzWith 1 S) (hJ' : LipschitzWith 1 J')
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ Function.fixedPoints J').Nonempty)
    (hS_semi : IsSemicompactOn Set.univ S) :
    ∃ q ∈ Function.fixedPoints S ∩ Function.fixedPoints J',
      Tendsto (inertialModSSeq S J' θ α β x₀ x₁) atTop (𝓝 q) := by
  let x := inertialModSSeq S J' θ α β x₀ x₁
  obtain ⟨xStar, hxStar⟩ := hne
  have h31 := theorem_3_1_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hxStar
  have hIcc : Set.Icc δ (1 - δ) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨hδ.1.le.trans hz.1, hz.2.trans (by linarith [hδ.1])⟩
  obtain ⟨K, _, hK⟩ := inertialModS_bounded_sub hS hJ' x₀ x₁ hθ_sum
    (fun n hn ↦ (hθ_bnd n hn).1) (fun n hn ↦ hIcc (hα n hn)) (fun n hn ↦ hIcc (hβ n hn))
    hxStar.1 hxStar.2
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    refine (isBounded_iff_forall_norm_le.mpr ⟨‖xStar‖ + K, ?_⟩)
    rintro _ ⟨n, rfl⟩
    calc ‖x n‖ = ‖(x n - xStar) + xStar‖ := by congr 1; abel
      _ ≤ ‖x n - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ K + ‖xStar‖ := add_le_add (hK n) le_rfl
      _ = ‖xStar‖ + K := by ring
  have hdist_res : Tendsto (fun n ↦ dist (x n) (S (x n))) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using h31.2.1
  obtain ⟨q, _, φ, hφ, hq_sub⟩ := hS_semi x (fun _ ↦ Set.mem_univ _) hx_bdd hdist_res
  have hfixS : S q = q := by
    have hS_lim : Tendsto (fun k ↦ x (φ k) - S (x (φ k))) atTop (𝓝 (q - S q)) :=
      hq_sub.sub ((hS.continuous.tendsto q).comp hq_sub)
    have h0_lim : Tendsto (fun k ↦ x (φ k) - S (x (φ k))) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mpr h31.2.1).comp hφ.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique hS_lim h0_lim) |>.symm
  have hfixJ' : J' q = q := by
    have hJ_lim : Tendsto (fun k ↦ x (φ k) - J' (x (φ k))) atTop (𝓝 (q - J' q)) :=
      hq_sub.sub ((hJ'.continuous.tendsto q).comp hq_sub)
    have h0_lim : Tendsto (fun k ↦ x (φ k) - J' (x (φ k))) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mpr h31.2.2).comp hφ.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique hJ_lim h0_lim) |>.symm
  obtain ⟨l, hl⟩ := (theorem_3_1_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ
    ⟨hfixS, hfixJ'⟩).1
  have hl_sub : Tendsto (fun k ↦ ‖x (φ k) - q‖) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ x (φ k) - q) atTop (𝓝 0) := by
      simpa using hq_sub.sub (tendsto_const_nhds (x := q))
    exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hl_eq : l = 0 := tendsto_nhds_unique (hl.comp hφ.tendsto_atTop) hl_sub
  refine ⟨q, ⟨hfixS, hfixJ'⟩, tendsto_iff_norm_sub_tendsto_zero.mpr (hl_eq ▸ hl)⟩

/-- Strong convergence when $S$ is semicompact and
$\mathfrak{J}' = \mathrm{splitResolventOp}\;g_1\;B_1\;g_2\;B_2\;A\;\lambda\;\gamma$. -/
theorem theorem_3_4 {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) {lam γ : ℝ} (hlam : 0 < lam)
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    (hJ' : LipschitzWith 1 (splitResolventOp g₁ B₁ g₂ B₂ A lam γ))
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A).Nonempty)
    (hS_semi : IsSemicompactOn Set.univ S) :
    ∃ q ∈ Function.fixedPoints S ∩
        Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ),
      Tendsto (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) θ α β x₀ x₁)
        atTop (𝓝 q) :=
  let ⟨xStar, hxStar⟩ := hne
  theorem_3_4_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ
    ⟨xStar, hxStar.1, smipSolSet_subset_fixedPoints_splitResolventOp hB₁ hB₂ A hlam γ hxStar.2⟩
    hS_semi

/-- Specialization of `theorem_3_4` under $\mu$- and $\nu$-cocoercivity and step-size
bounds. -/
theorem theorem_3_4_of_cocoercive {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    {μ ν lam γ : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hg₁ : IsCocoercive μ g₁) (hg₂ : IsCocoercive ν g₂)
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) (hlam0 : 0 < lam) (hlam1 : lam ≤ 2 * μ) (hlam2 : lam ≤ 2 * ν)
    (hγ0 : 0 ≤ γ) (hγ_le : γ * ‖A‖ ^ 2 ≤ 2 - lam / (2 * ν))
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A).Nonempty)
    (hS_semi : IsSemicompactOn Set.univ S) :
    ∃ q ∈ Function.fixedPoints S ∩
        Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ),
      Tendsto (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) θ α β x₀ x₁)
        atTop (𝓝 q) :=
  theorem_3_4 hB₁ hB₂ A hlam0 hS
    (lipschitzWith_one_splitResolventOp hμ hν hg₁ hg₂ hB₁ hB₂ A hlam0 hlam1 hlam2 hγ0 hγ_le)
    x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hne hS_semi

end SectionThreeStrong

end Papers.arxiv_2110_03910
