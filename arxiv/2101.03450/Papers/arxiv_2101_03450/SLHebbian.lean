module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.BasicProperties
import Papers.arxiv_2101_03450.Existence
import Papers.arxiv_2101_03450.ODETools

/-!
# Stuart–Landau Emergent Dynamics under the Hebbian Coupling Law

Exponential state-diameter decay, strict coupling-gain lower bounds, and complete state
aggregation for the Stuart–Landau coupling-gain reduced system (`IsSLSol`) under the Hebbian
coupling law `\Gamma_0(w, z) = 1 - \|w - z\|^2 / 2`, together with a concrete non-degenerate
global trajectory witness, proved under standard Lean axioms.

## Main declarations

- `sl_hebbian_stateDiamSqHalf_le_exp`: quantitative exponential decay of `\mathcal{D}(Z(t))` and
  strict lower bound `\kappa_m < \kappa_{ij}(t)` on `[0, \infty)` under a priori gain boundedness
  (`P4.1`).
- `sl_hebbian_diameter_exp_decay_of_bdd`: existential exponential state-diameter decay under
  parameter regime `(4.21)` and uniform gain upper bound `\kappa_M` (`P4.1`).
- `sl_hebbian_diameter_exp_decay`: exponential decay of `\mathcal{D}(Z(t))` and
  `CompleteAggregation` from initial-data conditions alone (`T3.2`).
- `exists_sl_hebbian_witness`: non-degenerate `N = 2, d = 1` global classical trajectory
  satisfying all hypotheses of `sl_hebbian_diameter_exp_decay` with distinct complex states and
  asymmetric initial coupling gains.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 3.1.2 (`C-1-4`, `C-2-0`, `C-2-4`, `T3.2`)
  - Section 4.2 (`C-2-2`, `P4.1`, `C-2-3`, `C-2-3-1`, `D-2-1`, `D-2-2`, `D-3`–`D-5`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Set Topology
open scoped ComplexConjugate InnerProductSpace

section HebbianRiccatiEstimates

variable {N d : ℕ}

private lemma continuousOn_pairDistSqHalf
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {S : Set ℝ}
    (hz : ∀ j, ContinuousOn (z j) S) (i j : Fin N) :
    ContinuousOn (fun t ↦ pairDistSqHalf (fun l ↦ z l t) i j) S := by
  have heq : (fun t ↦ pairDistSqHalf (fun l ↦ z l t) i j) =
      fun t ↦ ‖z i t - z j t‖ ^ 2 / 2 := by
    ext t
    rw [pairDistSqHalf_apply]
  rw [heq]
  exact (((continuous_pow 2).comp_continuousOn ((hz i).sub (hz j)).norm)).div_const 2

private lemma pairDistSqHalf_deriv_riccati_at_max [NeZero N] {κm κM : ℝ}
    (hκm : 0 < κm)
    {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ}
    (hκ_ge : ∀ a b : Fin N, κm ≤ κ a b)
    (hκ_le : ∀ a b : Fin N, κ a b ≤ κM)
    {i j : Fin N}
    (hmax : pairDistSqHalf z i j = stateDiamSqHalf z) :
    -(N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ i k * pairDistSqHalf z i k + κ j k * pairDistSqHalf z j k) * pairDistSqHalf z i j +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ i k - κ j k) * (pairDistSqHalf z j k - pairDistSqHalf z i k) ≤
      -(2 * (2 * κm - κM)) * stateDiamSqHalf z + (2 * κM) * stateDiamSqHalf z ^ 2 := by
  set D : ℝ := stateDiamSqHalf z
  have hD_nn : 0 ≤ D := stateDiamSqHalf_nonneg z
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hκm_le_M : κm ≤ κM := (hκ_ge 0 0).trans (hκ_le 0 0)
  have hJ11 : 2 * κm * D ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j := by
    have hsum : (N : ℝ) * (2 * κm * D) ≤ ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j := by
      calc (N : ℝ) * (2 * κm * D)
          = ∑ _k : Fin N, (2 * κm * D) := by simp
        _ ≤ ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [hmax]
            have h1 := hκ_ge i k
            have h2 := hκ_ge j k
            exact mul_le_mul_of_nonneg_right (by linarith) hD_nn
    calc 2 * κm * D
        = (N : ℝ)⁻¹ * ((N : ℝ) * (2 * κm * D)) := by field_simp
      _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
  have hJ12 : (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k * pairDistSqHalf z i k + κ j k * pairDistSqHalf z j k) * pairDistSqHalf z i j ≤
      2 * κM * D ^ 2 := by
    have hsum : ∑ k : Fin N,
        (κ i k * pairDistSqHalf z i k + κ j k * pairDistSqHalf z j k) * pairDistSqHalf z i j ≤
        (N : ℝ) * (2 * κM * D ^ 2) := by
      calc ∑ k : Fin N, _
          ≤ ∑ _k : Fin N, (2 * κM * D ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [hmax]
            have hκik_nn : 0 ≤ κ i k := hκm.le.trans (hκ_ge i k)
            have hκjk_nn : 0 ≤ κ j k := hκm.le.trans (hκ_ge j k)
            have hDik_nn : 0 ≤ pairDistSqHalf z i k := pairDistSqHalf_nonneg z i k
            have hDjk_nn : 0 ≤ pairDistSqHalf z j k := pairDistSqHalf_nonneg z j k
            have hDik_le : pairDistSqHalf z i k ≤ D := pairDistSqHalf_le_stateDiamSqHalf z i k
            have hDjk_le : pairDistSqHalf z j k ≤ D := pairDistSqHalf_le_stateDiamSqHalf z j k
            have hm1 : κ i k * pairDistSqHalf z i k ≤ κM * D :=
              mul_le_mul (hκ_le i k) hDik_le hDik_nn (hκik_nn.trans (hκ_le i k))
            have hm2 : κ j k * pairDistSqHalf z j k ≤ κM * D :=
              mul_le_mul (hκ_le j k) hDjk_le hDjk_nn (hκjk_nn.trans (hκ_le j k))
            have hsum_m : κ i k * pairDistSqHalf z i k + κ j k * pairDistSqHalf z j k ≤
                2 * κM * D := by linarith
            calc (κ i k * pairDistSqHalf z i k + κ j k * pairDistSqHalf z j k) * D
                ≤ (2 * κM * D) * D := mul_le_mul_of_nonneg_right hsum_m hD_nn
              _ = 2 * κM * D ^ 2 := by ring
        _ = (N : ℝ) * (2 * κM * D ^ 2) := by simp
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, _
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * κM * D ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * κM * D ^ 2 := by field_simp
  have hJ13 : (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k - κ j k) * (pairDistSqHalf z j k - pairDistSqHalf z i k) ≤
      2 * (κM - κm) * D := by
    have hsum : ∑ k : Fin N, (κ i k - κ j k) * (pairDistSqHalf z j k - pairDistSqHalf z i k) ≤
        (N : ℝ) * (2 * (κM - κm) * D) := by
      calc ∑ k : Fin N, _
          ≤ ∑ _k : Fin N, (2 * (κM - κm) * D) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hDik_nn : 0 ≤ pairDistSqHalf z i k := pairDistSqHalf_nonneg z i k
            have hDjk_nn : 0 ≤ pairDistSqHalf z j k := pairDistSqHalf_nonneg z j k
            have hDik_le : pairDistSqHalf z i k ≤ D := pairDistSqHalf_le_stateDiamSqHalf z i k
            have hDjk_le : pairDistSqHalf z j k ≤ D := pairDistSqHalf_le_stateDiamSqHalf z j k
            have habs_κ : |κ i k - κ j k| ≤ κM - κm :=
              abs_le.mpr ⟨by linarith [hκ_ge i k, hκ_le j k], by linarith [hκ_le i k, hκ_ge j k]⟩
            have habs_D : |pairDistSqHalf z j k - pairDistSqHalf z i k| ≤ 2 * D :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            calc (κ i k - κ j k) * (pairDistSqHalf z j k - pairDistSqHalf z i k)
                ≤ |(κ i k - κ j k) * (pairDistSqHalf z j k - pairDistSqHalf z i k)| :=
                  le_abs_self _
              _ = |κ i k - κ j k| * |pairDistSqHalf z j k - pairDistSqHalf z i k| :=
                  abs_mul _ _
              _ ≤ (κM - κm) * (2 * D) :=
                  mul_le_mul habs_κ habs_D (abs_nonneg _) (by linarith)
              _ = 2 * (κM - κm) * D := by ring
        _ = (N : ℝ) * (2 * (κM - κm) * D) := by simp
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, _
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (2 * (κM - κm) * D)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * (κM - κm) * D := by field_simp
  have hneg : -(N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j =
      -((N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k + κ j k) * pairDistSqHalf z i j) := neg_mul _ _
  rw [hneg]
  linarith

private lemma stateDiamSqHalf_le_exp_on_Icc [NeZero N] {γ μ κm κM b : ℝ}
    (hb : 0 ≤ b) (hκm : 0 < κm) (hκM : 0 < κM)
    (hparam1 : κM / 2 < κm)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ hebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < 2 * κm / κM - 1)
    (hκ_ge : ∀ s ∈ Icc 0 b, ∀ i j : Fin N, κm ≤ κ i j s)
    (hκ_le : ∀ s ∈ Icc 0 b, ∀ i j : Fin N, κ i j s ≤ κM) :
    ∀ t ∈ Icc 0 b,
      stateDiamSqHalf (fun j ↦ z j t) ≤
        stateDiamSqHalf (fun j ↦ z j 0) *
          Real.exp (-(2 * (2 * κm - κM) - 2 * κM * stateDiamSqHalf (fun j ↦ z j 0)) * t) := by
  have hsol' := hsol
  rw [isSLSol_iff] at hsol'
  obtain ⟨hz_cont, _, _, _⟩ := hsol'
  have hα : 0 < 2 * (2 * κm - κM) := by linarith
  have hβ : 0 < 2 * κM := by positivity
  have hratio : (2 * (2 * κm - κM)) / (2 * κM) = 2 * κm / κM - 1 := by
    have hM_ne : κM ≠ 0 := hκM.ne'
    field_simp
  have hF0_lt : Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin N × Fin N ↦ pairDistSqHalf (fun l ↦ z l 0) p.1 p.2) <
      (2 * (2 * κm - κM)) / (2 * κM) := by
    rw [← stateDiamSqHalf_def, hratio]
    exact hD0
  have hbar := finset_sup_riccati_le_exp (ι := Fin N × Fin N)
    (f := fun p s ↦ pairDistSqHalf (fun l ↦ z l s) p.1 p.2)
    (f' := fun p s ↦
      -(N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ p.1 k s + κ p.2 k s) * pairDistSqHalf (fun l ↦ z l s) p.1 p.2 +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ p.1 k s * pairDistSqHalf (fun l ↦ z l s) p.1 k +
            κ p.2 k s * pairDistSqHalf (fun l ↦ z l s) p.2 k) *
            pairDistSqHalf (fun l ↦ z l s) p.1 p.2 +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ p.1 k s - κ p.2 k s) *
            (pairDistSqHalf (fun l ↦ z l s) p.2 k - pairDistSqHalf (fun l ↦ z l s) p.1 k))
    hb hα hβ
    (fun p ↦ (continuousOn_pairDistSqHalf hz_cont p.1 p.2).mono Icc_subset_Ici_self)
    (fun p t ht ↦ hasDerivAt_pairDistSqHalf_sl hsol hz0 p.1 p.2 ht.1)
    (by rw [← stateDiamSqHalf_def]; exact stateDiamSqHalf_nonneg _)
    hF0_lt
    (fun t ht p hp_max ↦ by
      rw [← stateDiamSqHalf_def] at hp_max ⊢
      exact pairDistSqHalf_deriv_riccati_at_max hκm
        (hκ_ge t (Ioc_subset_Icc_self ht))
        (hκ_le t (Ioc_subset_Icc_self ht)) hp_max)
  intro t ht
  simpa only [← stateDiamSqHalf_def] using hbar t ht

end HebbianRiccatiEstimates

section HebbianConditionalDecay

variable {N d : ℕ}

/-- Quantitative exponential decay of the half squared state diameter `\mathcal{D}(Z(t))` and
strict preservation of `\kappa_m < \kappa_{ij}(t)` on `[0, \infty)` along unit-sphere solutions of
the Hebbian Stuart–Landau system satisfying a priori upper bound `\kappa_{ij}(t) \le \kappa_M`. -/
theorem sl_hebbian_stateDiamSqHalf_le_exp [NeZero N] {γ μ κm κM : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hκm : 0 < κm) (hκM : 0 < κM)
    (hparam1 : κM / 2 < κm)
    (hparam2 : κm ≤ (2 * μ / γ) * (1 - κm / κM))
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ hebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < 2 * κm / κM - 1)
    (hκ0_gt : ∀ i j : Fin N, κm < κ i j 0)
    (hκ_bdd : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κM) :
    (∀ t ≥ 0,
      stateDiamSqHalf (fun j ↦ z j t) ≤
        stateDiamSqHalf (fun j ↦ z j 0) *
          Real.exp (-(2 * (2 * κm - κM) - 2 * κM * stateDiamSqHalf (fun j ↦ z j 0)) * t)) ∧
      (∀ t ≥ 0, ∀ i j : Fin N, κm < κ i j t) := by
  have hsol' := hsol
  rw [isSLSol_iff] at hsol'
  obtain ⟨_, hκ_cont, _, hκ_deriv⟩ := hsol'
  set D0 : ℝ := stateDiamSqHalf (fun j ↦ z j 0)
  have hD0_nn : 0 ≤ D0 := stateDiamSqHalf_nonneg _
  set rate : ℝ := 2 * (2 * κm - κM) - 2 * κM * D0
  have hrate_pos : 0 < rate := by
    have h1 : D0 * κM < (2 * κm / κM - 1) * κM := mul_lt_mul_of_pos_right hD0 hκM
    have h2 : (2 * κm / κM - 1) * κM = 2 * κm - κM := by
      have hM_ne : κM ≠ 0 := hκM.ne'
      field_simp
    rw [h2] at h1
    dsimp [rate]
    linarith
  have hκ_gt_all : ∀ t ≥ 0, ∀ i j : Fin N, κm < κ i j t := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, i_bad, j_bad, hbad⟩ := hnot
    let S : Set ℝ := ⋃ p : Fin N × Fin N, (Ici 0 ∩ {t | κ p.1 p.2 t ≤ κm})
    have hS_ne : S.Nonempty := ⟨t₀, mem_iUnion.mpr ⟨(i_bad, j_bad), ht₀, hbad⟩⟩
    have hS_closed : IsClosed S :=
      isClosed_iUnion_of_finite fun p ↦
        (hκ_cont p.1 p.2).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ by
      obtain ⟨p, hp⟩ := mem_iUnion.mp ht
      exact hp.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    obtain ⟨⟨i₀, j₀⟩, ht₁_ge, ht₁_le⟩ := mem_iUnion.mp ht₁_mem
    have ht₁_le' : κ i₀ j₀ t₁ ≤ κm := ht₁_le
    have h0_not : (0 : ℝ) ∉ S := by
      intro h0S
      obtain ⟨p, _, hp0⟩ := mem_iUnion.mp h0S
      exact (hκ0_gt p.1 p.2).not_ge hp0
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_ge (fun h ↦ h0_not (h ▸ ht₁_mem))
    have hbefore : ∀ s ∈ Ico 0 t₁, ∀ a b : Fin N, κm < κ a b s := by
      intro s hs a b
      by_contra hle
      push Not at hle
      have hsS : s ∈ S := mem_iUnion.mpr ⟨(a, b), hs.1, hle⟩
      linarith [csInf_le hS_bdd hsS, hs.2]
    have hκ_ge_Icc : ∀ s ∈ Icc 0 t₁, ∀ a b : Fin N, κm ≤ κ a b s := by
      intro s hs a b
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hwithin : ContinuousWithinAt (κ a b) (Ici 0) t₁ := hκ_cont a b t₁ ht₁_pos.le
        have hlim : Tendsto (κ a b) (𝓝[<] t₁) (𝓝 (κ a b t₁)) :=
          hwithin.mono_of_mem_nhdsWithin (by
            filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr using hr.1.le)
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with r hr
        exact (hbefore r ⟨hr.1.le, hr.2⟩ a b).le
      · exact (hbefore s ⟨hs.1, hlt⟩ a b).le
    have hD_Icc := stateDiamSqHalf_le_exp_on_Icc ht₁_pos.le hκm hκM hparam1 hsol hz0 hD0
      hκ_ge_Icc (fun s hs a b ↦ hκ_bdd s hs.1 a b)
    have hD_le_D0 : ∀ s ∈ Icc 0 t₁, stateDiamSqHalf (fun j ↦ z j s) ≤ D0 := by
      intro s hs
      have hexp_le : Real.exp (-rate * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      calc stateDiamSqHalf (fun j ↦ z j s)
          ≤ D0 * Real.exp (-rate * s) := hD_Icc s hs
        _ ≤ D0 * 1 := mul_le_mul_of_nonneg_left hexp_le hD0_nn
        _ = D0 := mul_one _
    set c : ℝ := 2 * μ * (1 - κm / κM)
    have hlo := linear_ode_const_lower_Icc hγ.ne'
      ((hκ_cont i₀ j₀).mono Icc_subset_Ici_self)
      (fun s hs ↦ hκ_deriv i₀ j₀ s hs.1)
      (c := c)
      (fun s hs ↦ by
        have hDs : pairDistSqHalf (fun l ↦ z l s) i₀ j₀ ≤ D0 :=
          (pairDistSqHalf_le_stateDiamSqHalf (fun l ↦ z l s) i₀ j₀).trans
            (hD_le_D0 s (Ioo_subset_Icc_self hs))
        have hlaw : 2 * (1 - κm / κM) ≤ hebbianLaw (z i₀ s) (z j₀ s) := by
          rw [hebbianLaw_apply]
          rw [pairDistSqHalf_apply] at hDs
          have hmul_div : 2 * κm / κM = 2 * (κm / κM) := mul_div_assoc 2 κm κM
          linarith [hD0]
        have hm := mul_le_mul_of_nonneg_left hlaw hμ.le
        dsimp [c]
        linarith)
      t₁ (right_mem_Icc.mpr ht₁_pos.le)
    rw [sub_zero] at hlo
    have hcγ : κm ≤ c / γ := by
      have heq : c / γ = (2 * μ / γ) * (1 - κm / κM) := by
        dsimp [c]
        ring
      rw [heq]
      exact hparam2
    have hexp_pos : 0 < Real.exp (-γ * t₁) := Real.exp_pos _
    have hexp_lt : Real.exp (-γ * t₁) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hstep1 : (κ i₀ j₀ 0 - κm) * Real.exp (-γ * t₁) + κm ≤
        (κ i₀ j₀ 0 - c / γ) * Real.exp (-γ * t₁) + c / γ := by
      have hm : κm * (1 - Real.exp (-γ * t₁)) ≤ (c / γ) * (1 - Real.exp (-γ * t₁)) :=
        mul_le_mul_of_nonneg_right hcγ (by linarith)
      linarith
    have hstep2 : 0 < (κ i₀ j₀ 0 - κm) * Real.exp (-γ * t₁) :=
      mul_pos (sub_pos.mpr (hκ0_gt i₀ j₀)) hexp_pos
    linarith
  refine ⟨fun t ht ↦ ?_, hκ_gt_all⟩
  exact stateDiamSqHalf_le_exp_on_Icc ht hκm hκM hparam1 hsol hz0 hD0
    (fun s hs a b ↦ (hκ_gt_all s hs.1 a b).le)
    (fun s hs a b ↦ hκ_bdd s hs.1 a b) t (right_mem_Icc.mpr ht)

/-- Existential exponential decay `\mathcal{D}(Z(t)) \le D_0 e^{-D_1 t}` with `D_0, D_1 > 0`
along unit-sphere solutions of the Hebbian Stuart–Landau system under the parameter conditions
`\kappa_M / 2 < \kappa_m \le (2 \mu / \gamma) (1 - \kappa_m / \kappa_M)` and a priori upper bound
`\kappa_{ij}(t) \le \kappa_M`. -/
theorem sl_hebbian_diameter_exp_decay_of_bdd [NeZero N] {γ μ κm κM : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hκm : 0 < κm) (hκM : 0 < κM)
    (hparam1 : κM / 2 < κm)
    (hparam2 : κm ≤ (2 * μ / γ) * (1 - κm / κM))
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ hebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < 2 * κm / κM - 1)
    (hκ0_gt : ∀ i j : Fin N, κm < κ i j 0)
    (hκ_bdd : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κM) :
    ∃ D₀ > 0, ∃ D₁ > 0, ∀ t > 0,
      stateDiamSqHalf (fun j ↦ z j t) ≤ D₀ * Real.exp (-D₁ * t) := by
  have hexp := (sl_hebbian_stateDiamSqHalf_le_exp hγ hμ hκm hκM hparam1 hparam2 hsol hz0
    hD0 hκ0_gt hκ_bdd).1
  set D0 : ℝ := stateDiamSqHalf (fun j ↦ z j 0)
  set D₁ : ℝ := 2 * (2 * κm - κM) - 2 * κM * D0
  have hD₁_pos : 0 < D₁ := by
    have h1 : D0 * κM < (2 * κm / κM - 1) * κM := mul_lt_mul_of_pos_right hD0 hκM
    have h2 : (2 * κm / κM - 1) * κM = 2 * κm - κM := by
      have hM_ne : κM ≠ 0 := hκM.ne'
      field_simp
    rw [h2] at h1
    dsimp [D₁]
    linarith
  refine ⟨max D0 1, lt_of_lt_of_le one_pos (le_max_right D0 1), D₁, hD₁_pos, fun t ht ↦ ?_⟩
  calc stateDiamSqHalf (fun j ↦ z j t)
      ≤ D0 * Real.exp (-D₁ * t) := hexp t ht.le
    _ ≤ max D0 1 * Real.exp (-D₁ * t) :=
        mul_le_mul_of_nonneg_right (le_max_left D0 1) (Real.exp_pos _).le

end HebbianConditionalDecay

section HebbianMainTheorem

variable {N d : ℕ}

/-- Exponential state-diameter decay and asymptotic `CompleteAggregation` for classical
unit-sphere solutions of the Stuart–Landau reduced system under the Hebbian coupling law when
there exists a positive threshold `\kappa_{\mathrm{const}}` separating initial gain bounds and
initial state diameter. -/
theorem sl_hebbian_diameter_exp_decay [NeZero N] {γ μ κ_const : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ)
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ hebbianLaw z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hκ_pos : 0 < κ_const)
    (hκ_lt : κ_const < min (μ / γ)
      (Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0))
    (hκ_max : max (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0)
      (μ / γ) ≤ 2 * μ * κ_const / (2 * μ - γ * κ_const))
    (hD0 : stateDiamSqHalf (fun j ↦ z j 0) < 1 - (γ / μ) * κ_const) :
    (∃ C₀ > 0, ∃ C₁ > 0, ∀ t > 0,
      stateDiamSqHalf (fun j ↦ z j t) ≤ C₀ * Real.exp (-C₁ * t)) ∧
      CompleteAggregation z := by
  have hκ_lt_ratio : κ_const < μ / γ := (lt_min_iff.mp hκ_lt).1
  have hκ_lt_inf : κ_const <
      Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0 :=
    (lt_min_iff.mp hκ_lt).2
  have hγκ_lt_μ : γ * κ_const < μ := by
    have h1 := (lt_div_iff₀ hγ).mp hκ_lt_ratio
    linarith
  have hdenom_pos : 0 < 2 * μ - γ * κ_const := by linarith
  set κm : ℝ := κ_const
  set κM : ℝ := 2 * μ * κ_const / (2 * μ - γ * κ_const)
  have hκM_pos : 0 < κM := div_pos (by positivity) hdenom_pos
  have hparam1 : κM / 2 < κm := by
    dsimp [κm, κM]
    have h1 : 2 * μ * κ_const / (2 * μ - γ * κ_const) / 2 =
        μ * κ_const / (2 * μ - γ * κ_const) := by ring
    rw [h1, div_lt_iff₀ hdenom_pos]
    nlinarith
  have hparam2 : κm ≤ (2 * μ / γ) * (1 - κm / κM) := by
    dsimp [κm, κM]
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hκ_ne : κ_const ≠ 0 := hκ_pos.ne'
    have hd_ne : 2 * μ - γ * κ_const ≠ 0 := hdenom_pos.ne'
    have heq : (2 * μ / γ) * (1 - κ_const / (2 * μ * κ_const / (2 * μ - γ * κ_const))) =
        κ_const := by
      field_simp
      ring
    exact heq.symm.le
  have hD0' : stateDiamSqHalf (fun j ↦ z j 0) < 2 * κm / κM - 1 := by
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hκ_ne : κ_const ≠ 0 := hκ_pos.ne'
    have hd_ne : 2 * μ - γ * κ_const ≠ 0 := hdenom_pos.ne'
    have heq : 2 * κm / κM - 1 = 1 - (γ / μ) * κ_const := by
      dsimp [κm, κM]
      field_simp
      ring
    rw [heq]
    exact hD0
  have hκ0_gt : ∀ i j : Fin N, κm < κ i j 0 := fun i j ↦
    lt_of_lt_of_le hκ_lt_inf
      (Finset.inf'_le (fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (Finset.mem_univ (i, j)))
  have hκ_bdd : ∀ t ≥ 0, ∀ i j : Fin N, κ i j t ≤ κM := by
    have hsol' := hsol
    rw [isSLSol_iff] at hsol'
    obtain ⟨_, hκ_cont, _, hκ_deriv⟩ := hsol'
    intro t ht i j
    have hup := linear_ode_const_upper hγ.ne' (hκ_cont i j) (fun s hs ↦ hκ_deriv i j s hs)
      (C := μ) (fun s _ ↦ by
        rw [hebbianLaw_apply]
        have hsq : 0 ≤ ‖z i s - z j s‖ ^ 2 := sq_nonneg _
        nlinarith) t ht
    set M0 : ℝ := max (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0)
      (μ / γ)
    have hκ0_le_M0 : κ i j 0 ≤ M0 :=
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (Finset.mem_univ (i, j))).trans
        (le_max_left _ _)
    have hμγ_le_M0 : μ / γ ≤ M0 := le_max_right _ _
    have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hconv : (κ i j 0 - μ / γ) * Real.exp (-γ * t) + μ / γ ≤ M0 := by
      have hm1 : κ i j 0 * Real.exp (-γ * t) ≤ M0 * Real.exp (-γ * t) :=
        mul_le_mul_of_nonneg_right hκ0_le_M0 hexp_pos.le
      have hm2 : (μ / γ) * (1 - Real.exp (-γ * t)) ≤ M0 * (1 - Real.exp (-γ * t)) :=
        mul_le_mul_of_nonneg_right hμγ_le_M0 (by linarith)
      linarith
    exact (hup.trans hconv).trans hκ_max
  obtain ⟨C₀, hC₀, C₁, hC₁, hdecay⟩ := sl_hebbian_diameter_exp_decay_of_bdd
    hγ hμ hκ_pos hκM_pos hparam1 hparam2 hsol hz0 hD0' hκ0_gt hκ_bdd
  refine ⟨⟨C₀, hC₀, C₁, hC₁, hdecay⟩, completeAggregation_of_tendsto_stateDiamSqHalf ?_⟩
  have hexp0 : Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-C₁ * t)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hC₁))
    simpa using h0.const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    exact stateDiamSqHalf_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hdecay t ht

end HebbianMainTheorem

section HebbianNonVacuity

private noncomputable def hebbianWitnessVec0 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℂ), 0]

private noncomputable def hebbianWitnessVec1 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(4 / 5 : ℂ), (3 / 5 : ℂ) * Complex.I]

private lemma norm_hebbianWitnessVec0 : ‖hebbianWitnessVec0‖ = 1 := by
  have hsq : ‖hebbianWitnessVec0‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [hebbianWitnessVec0]
  nlinarith [norm_nonneg hebbianWitnessVec0]

private lemma norm_hebbianWitnessVec1 : ‖hebbianWitnessVec1‖ = 1 := by
  have hsq : ‖hebbianWitnessVec1‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [hebbianWitnessVec1, Complex.norm_I]
    norm_num
  nlinarith [norm_nonneg hebbianWitnessVec1]

private lemma rePair_hebbianWitness :
    let z0 : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![hebbianWitnessVec0, hebbianWitnessVec1]
    rePair z0 0 1 = 4 / 5 := by
  intro z0
  rw [rePair_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [z0, hebbianWitnessVec0, hebbianWitnessVec1]

/-- Non-degenerate `N = 2, d = 1` global classical trajectory of the Hebbian Stuart–Landau system
with distinct complex initial states (`z 0 0 \ne z 1 0`, nonzero imaginary coordinate) and
asymmetric initial coupling gains (`\kappa 0 1 0 \ne \kappa 1 0 0`) satisfying all hypotheses and
conclusions of `sl_hebbian_diameter_exp_decay` with `\gamma = 1, \mu = 1, \kappa_{\mathrm{const}}
= 3 / 4`. -/
theorem exists_sl_hebbian_witness :
    ∃ (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin 2)) (κ : Fin 2 → Fin 2 → ℝ → ℝ),
      IsSLSol 1 1 hebbianLaw z κ ∧
      (∀ j : Fin 2, ‖z j 0‖ = 1) ∧
      z 0 0 ≠ z 1 0 ∧
      (z 1 0 1).im ≠ 0 ∧
      κ 0 1 0 ≠ κ 1 0 0 ∧
      (3 / 4 : ℝ) < min (1 / 1)
        (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) ∧
      max (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0)
        (1 / 1) ≤ 2 * 1 * (3 / 4) / (2 * 1 - 1 * (3 / 4)) ∧
      stateDiamSqHalf (fun j ↦ z j 0) < 1 - (1 / 1) * (3 / 4) ∧
      (∃ C₀ > 0, ∃ C₁ > 0, ∀ t > 0,
        stateDiamSqHalf (fun j ↦ z j t) ≤ C₀ * Real.exp (-C₁ * t)) ∧
      CompleteAggregation z := by
  let z0 : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![hebbianWitnessVec0, hebbianWitnessVec1]
  let κ0 : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 11 / 10 else 1
  have hz0_norm : ∀ j : Fin 2, ‖z0 j‖ = 1 := by
    intro j
    fin_cases j
    · exact norm_hebbianWitnessVec0
    · exact norm_hebbianWitnessVec1
  obtain ⟨z, κ, hsol, hz_init, hκ_init⟩ :=
    exists_isSLSol_hebbian (N := 2) (d := 1) one_pos one_pos z0 hz0_norm κ0
  have hz0_eq : (fun l ↦ z l 0) = z0 := funext hz_init
  have hz_unit : ∀ j : Fin 2, ‖z j 0‖ = 1 := fun j ↦ by rw [hz_init j]; exact hz0_norm j
  have hκ_lt : (3 / 4 : ℝ) < min (1 / 1)
      (Finset.univ.inf' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0) := by
    simp_rw [hκ_init]
    rw [lt_min_iff]
    refine ⟨by norm_num, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr ?_⟩
    rintro ⟨i, j⟩ _
    dsimp [κ0]
    split_ifs <;> norm_num
  have hκ_max : max (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦ κ p.1 p.2 0)
      (1 / 1) ≤ 2 * 1 * (3 / 4) / (2 * 1 - 1 * (3 / 4)) := by
    simp_rw [hκ_init]
    rw [max_le_iff]
    refine ⟨(Finset.sup'_le_iff Finset.univ_nonempty _).mpr ?_, by norm_num⟩
    rintro ⟨i, j⟩ _
    dsimp [κ0]
    split_ifs <;> norm_num
  have hD0 : stateDiamSqHalf (fun j ↦ z j 0) < 1 - (1 / 1) * (3 / 4) := by
    rw [hz0_eq, stateDiamSqHalf_lt_iff]
    intro i j
    rw [pairDistSqHalf_eq_one_sub_rePair (z := z0) (hz0_norm i) (hz0_norm j)]
    have hR00 : rePair z0 0 0 = 1 := rePair_self_of_norm_eq_one (z := z0) (hz0_norm 0)
    have hR11 : rePair z0 1 1 = 1 := rePair_self_of_norm_eq_one (z := z0) (hz0_norm 1)
    have hR01 : rePair z0 0 1 = 4 / 5 := rePair_hebbianWitness
    have hR10 : rePair z0 1 0 = 4 / 5 := (rePair_symm z0 1 0).trans hR01
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, hR00, hR11, hR01, hR10] <;> norm_num
  have hmain := sl_hebbian_diameter_exp_decay one_pos one_pos hsol hz_unit
    (by norm_num : (0 : ℝ) < 3 / 4) hκ_lt hκ_max hD0
  refine ⟨z, κ, hsol, hz_unit, ?_, ?_, ?_, hκ_lt, hκ_max, hD0, hmain.1, hmain.2⟩
  · rw [hz_init 0, hz_init 1]
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v 0).re) heq
    dsimp [z0, hebbianWitnessVec0, hebbianWitnessVec1] at h0
    norm_num at h0
  · rw [hz_init 1]
    simp [z0, hebbianWitnessVec1]
  · rw [hκ_init 0 1, hκ_init 1 0]
    dsimp [κ0]
    norm_num

end HebbianNonVacuity

end Papers.arxiv_2101_03450
