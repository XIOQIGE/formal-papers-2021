module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2102_00857.PropertyK
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.BanachUniversality.SeparableUniversal
import PaperLib.Analysis.Normed.WeaklyCompactGenerated.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Papers.arxiv_2102_00857.BourgainPfitzner
import Papers.arxiv_2102_00857.JamesDistortion
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Examples Where `K₂(X) = 1`

Formalizes the Section 3 examples of Chen, Kania, and Ruan (`main.tex:316-336`):
1. Example 3.9(a) (`K2_eq_one_of_isSeqCompact_weakStar_or_not_embedsIso_l1`,
   `K2_eq_one_of_separableSpace_of_embedsIso_c0`): if a Banach space `X` contains a copy of `c₀`
   and either `B_{X*}` is weak* sequentially compact or `ℓ₁` does not embed into `X`, then
   `K₂(X) = 1`.
2. Concrete applications of Example 3.9(a) (`K2_zeroAtInfty`, `K2_convergentSeq`,
   `K2_continuousMap_unitInterval`): `K₂(c₀) = K₂(c) = K₂(C[0, 1]) = 1`.
3. Example 3.9(b) (`K2_congr`, `LambdaIndex`, `nonempty_lambdaIndex_equiv_real`,
   `K2_lp_one_lambda_L1`, `K2_lp_one_real_L1`): `K₂(ℓ₁(ℝ, L₁[0, 1])) = 1`.

## Source correspondence
- `main.tex:318` (Example 3.9(a)): `K2_eq_one_of_isSeqCompact_weakStar_or_not_embedsIso_l1`,
  `K2_eq_one_of_separableSpace_of_embedsIso_c0`, `K2_zeroAtInfty`, `K2_convergentSeq`,
  `K2_continuousMap_unitInterval`.
- `main.tex:319, 331-335` (Example 3.9(b)): `LambdaIndex`,
  `nonempty_lambdaIndex_equiv_real`, `K2_lp_one_lambda_L1`, `K2_lp_one_real_L1`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped BigOperators Cardinal ENNReal InnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2102_00857

section ExampleA

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma embedsIso_c0_dual_seq {T : C₀(ℕ, 𝕜) →L[𝕜] X} {δ : ℝ} (hδ1 : δ < 1)
    (hT : ∀ z : C₀(ℕ, 𝕜), (1 - δ) * ‖z‖ ≤ ‖T z‖) :
    ∃ h : ℕ → StrongDual 𝕜 X,
      (∀ k, ‖h k‖ ≤ 1) ∧ ∀ k (z : C₀(ℕ, 𝕜)), h k (T z) = ((1 - δ : ℝ) : 𝕜) * z k := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hT_inj : Function.Injective T.toLinearMap := by
    intro z₁ z₂ hz
    rw [← sub_eq_zero]
    by_contra hne
    have hnorm : 0 < (1 - δ) * ‖z₁ - z₂‖ := mul_pos h1δ (norm_pos_iff.mpr hne)
    have hle := hT (z₁ - z₂)
    have h0 : T (z₁ - z₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hz
    rw [h0, norm_zero] at hle
    linarith
  let eLin : T.range ≃ₗ[𝕜] C₀(ℕ, 𝕜) := (LinearEquiv.ofInjective T.toLinearMap hT_inj).symm
  have heLin_apply (z : C₀(ℕ, 𝕜)) : eLin ⟨T.toLinearMap z, z, rfl⟩ = z :=
    (LinearEquiv.ofInjective T.toLinearMap hT_inj).left_inv z
  have hstep (k : ℕ) : ∃ hk : StrongDual 𝕜 X, ‖hk‖ ≤ 1 ∧
      ∀ z : C₀(ℕ, 𝕜), hk (T z) = ((1 - δ : ℝ) : 𝕜) * z k := by
    let ψ_lm : T.range →ₗ[𝕜] 𝕜 :=
      (ZeroAtInftyContinuousMap.evalCLM 𝕜 k).toLinearMap.comp eLin.toLinearMap
    have hψ_bd (y : T.range) : ‖ψ_lm y‖ ≤ (1 - δ)⁻¹ * ‖y‖ := by
      rcases y with ⟨_, z, rfl⟩
      have heval : ψ_lm ⟨T.toLinearMap z, z, rfl⟩ = z k := by
        simp only [ψ_lm, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          ZeroAtInftyContinuousMap.evalCLM_apply]
        exact congrArg (fun f : C₀(ℕ, 𝕜) ↦ f k) (heLin_apply z)
      rw [heval]
      exact (z.norm_coe_le_norm k).trans ((le_inv_mul_iff₀ h1δ).mpr (hT z))
    let ψ : StrongDual 𝕜 T.range := ψ_lm.mkContinuous (1 - δ)⁻¹ hψ_bd
    have hψ_norm : ‖ψ‖ ≤ (1 - δ)⁻¹ :=
      LinearMap.mkContinuous_norm_le ψ_lm (inv_nonneg.mpr h1δ.le) hψ_bd
    obtain ⟨h₀, hh₀_eq, hh₀_norm⟩ := exists_extension_norm_eq T.range ψ
    refine ⟨((1 - δ : ℝ) : 𝕜) • h₀, ?_, fun z ↦ ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg h1δ.le, hh₀_norm]
      exact (mul_le_mul_of_nonneg_left hψ_norm h1δ.le).trans_eq (mul_inv_cancel₀ h1δ.ne')
    · rw [smul_apply, smul_eq_mul]
      have hz_mem : T z ∈ T.range := ⟨z, rfl⟩
      rw [hh₀_eq ⟨T z, hz_mem⟩]
      have hψ_val : ψ ⟨T z, hz_mem⟩ = z k := by
        change ψ_lm ⟨T.toLinearMap z, z, rfl⟩ = z k
        simp only [ψ_lm, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          ZeroAtInftyContinuousMap.evalCLM_apply]
        exact congrArg (fun f : C₀(ℕ, 𝕜) ↦ f k) (heLin_apply z)
      rw [hψ_val]
  choose h hh_norm hh_eval using hstep
  exact ⟨h, hh_norm, hh_eval⟩

private def c0BlockUnit (m : ℕ → ℕ) (n : ℕ) : C₀(ℕ, 𝕜) :=
  (∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)), ZeroAtInftyContinuousMap.single i (1 : 𝕜)) -
    ∑ i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)), ZeroAtInftyContinuousMap.single i (1 : 𝕜)

private lemma c0BlockUnit_apply (m : ℕ → ℕ) (n j : ℕ) :
    c0BlockUnit (𝕜 := 𝕜) m n j =
      (if j ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)) then (1 : 𝕜) else 0) -
        (if j ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)) then (1 : 𝕜) else 0) := by
  simp only [c0BlockUnit, FunLike.coe_sub, Pi.sub_apply,
    ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, ZeroAtInftyContinuousMap.single_apply]
  congr 1 <;> simp

private lemma c0BlockUnit_zero_of_notMem {m : ℕ → ℕ}
    (hm_strict : StrictMono m) (n j : ℕ) (hj : j ∉ Finset.Ico (m (2 * n)) (m (2 * n + 2))) :
    c0BlockUnit (𝕜 := 𝕜) m n j = 0 := by
  rw [c0BlockUnit_apply]
  simp only [Finset.mem_Ico, not_and, not_lt] at hj
  have h1 : j ∉ Finset.Ico (m (2 * n)) (m (2 * n + 1)) := fun h ↦ by
    rw [Finset.mem_Ico] at h
    have hle := hm_strict.monotone (show 2 * n + 1 ≤ 2 * n + 2 by omega)
    omega
  have h2 : j ∉ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)) := fun h ↦ by
    rw [Finset.mem_Ico] at h
    have hle := hm_strict.monotone (show 2 * n ≤ 2 * n + 1 by omega)
    omega
  simp [h1, h2]

private lemma c0BlockUnit_disjoint {m : ℕ → ℕ} (hm_strict : StrictMono m)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) :
    Disjoint (Finset.Ico (m (2 * n₁)) (m (2 * n₁ + 2)))
      (Finset.Ico (m (2 * n₂)) (m (2 * n₂ + 2))) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_Ico] at hj₁ hj₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle := hm_strict.monotone (show 2 * n₁ + 2 ≤ 2 * n₂ by omega); omega
  · have hle := hm_strict.monotone (show 2 * n₂ + 2 ≤ 2 * n₁ by omega); omega

private lemma c0_block_diff_eval {p m : ℕ → ℕ}
    (hm_strict : StrictMono m) {r n i : ℕ} (hn : n ∈ Finset.Ico (p r) (p (r + 1)))
    (hi : i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 2))) :
    (∑ q ∈ Finset.Ico (p r) (p (r + 1)), c0BlockUnit (𝕜 := 𝕜) m q) i =
      if i < m (2 * n + 1) then 1 else -1 := by
  rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single n]
  · rw [c0BlockUnit_apply]
    rw [Finset.mem_Ico] at hi
    by_cases hlt : i < m (2 * n + 1)
    · have h1 : i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)) := Finset.mem_Ico.mpr ⟨hi.1, hlt⟩
      have h2 : i ∉ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)) := fun h ↦ by
        rw [Finset.mem_Ico] at h; omega
      simp [hlt, h1, h2]
    · have h1 : i ∉ Finset.Ico (m (2 * n)) (m (2 * n + 1)) := fun h ↦ by
        rw [Finset.mem_Ico] at h; omega
      have h2 : i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)) :=
        Finset.mem_Ico.mpr ⟨not_lt.mp hlt, hi.2⟩
      simp [hlt, h1, h2]
  · intro q _ hne
    exact c0BlockUnit_zero_of_notMem hm_strict q i fun hj ↦
      Finset.disjoint_left.mp (c0BlockUnit_disjoint hm_strict hne.symm) hi hj
  · intro hnot; exact (hnot hn).elim

private lemma c0_block_diff_weakNull {p m : ℕ → ℕ} (hp_strict : StrictMono p)
    (hm_strict : StrictMono m) :
    let w : ℕ → C₀(ℕ, 𝕜) := fun r ↦
      ∑ n ∈ Finset.Ico (p r) (p (r + 1)), c0BlockUnit (𝕜 := 𝕜) m n
    (∀ r, ‖w r‖ ≤ 1) ∧ IsWeakNull 𝕜 w := by
  intro w
  refine ⟨fun r ↦ ?_, ?_⟩
  · rw [ZeroAtInftyContinuousMap.norm_le zero_le_one]
    intro j
    rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    by_cases hex : ∃ n ∈ Finset.Ico (p r) (p (r + 1)),
        j ∈ Finset.Ico (m (2 * n)) (m (2 * n + 2))
    · obtain ⟨n₀, hn₀, hj₀⟩ := hex
      have hval := c0_block_diff_eval (𝕜 := 𝕜) hm_strict hn₀ hj₀
      rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply] at hval
      rw [hval]
      split_ifs <;> simp
    · push Not at hex
      rw [Finset.sum_eq_zero fun n hn ↦ c0BlockUnit_zero_of_notMem hm_strict n j (hex n hn),
        norm_zero]
      exact zero_le_one
  · rw [isWeakNull_iff_forall_eval]
    intro Λ
    let a : lp (fun _ : ℕ ↦ 𝕜) 1 := (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm Λ
    have ha_sum : Summable (fun i : ℕ ↦ ‖a i‖) := by
      have hs := ZeroAtInftyContinuousMap.summable_norm_apply_single_one (𝕜 := 𝕜) Λ
      simpa [a, ZeroAtInftyContinuousMap.dualEquiv_symm_apply] using hs
    have hΛ_apply (i : ℕ) : Λ (ZeroAtInftyContinuousMap.single i (1 : 𝕜)) = a i :=
      (ZeroAtInftyContinuousMap.dualEquiv_symm_apply (𝕜 := 𝕜) (ι := ℕ) Λ i).symm
    have hΛ_bound (r : ℕ) :
        ‖Λ (w r)‖ ≤ ∑ i ∈ Finset.Ico (m (2 * p r)) (m (2 * p (r + 1))), ‖a i‖ := by
      have hw_eq : Λ (w r) = ∑ n ∈ Finset.Ico (p r) (p (r + 1)),
          ((∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)), a i) -
            ∑ i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)), a i) := by
        simp only [w, c0BlockUnit, map_sum, map_sub, hΛ_apply]
      rw [hw_eq]
      have h1 : ‖∑ n ∈ Finset.Ico (p r) (p (r + 1)),
            ((∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)), a i) -
              ∑ i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)), a i)‖ ≤
          ∑ n ∈ Finset.Ico (p r) (p (r + 1)),
            ((∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)), ‖a i‖) +
              ∑ i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)), ‖a i‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
        exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      have h2 (n : ℕ) : (∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)), ‖a i‖) +
            ∑ i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)), ‖a i‖ =
          ∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 2)), ‖a i‖ :=
        Finset.sum_Ico_consecutive (fun i ↦ ‖a i‖)
          (hm_strict.monotone (by omega)) (hm_strict.monotone (by omega))
      simp_rw [h2] at h1
      have hbi : (Finset.Ico (p r) (p (r + 1))).biUnion
            (fun n ↦ Finset.Ico (m (2 * n)) (m (2 * n + 2))) ⊆
          Finset.Ico (m (2 * p r)) (m (2 * p (r + 1))) := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨n, hn, hin⟩
        rw [Finset.mem_Ico] at hn hin ⊢
        exact ⟨(hm_strict.monotone (by omega)).trans hin.1,
          hin.2.trans_le (hm_strict.monotone (by omega))⟩
      have hsum_bi : ∑ n ∈ Finset.Ico (p r) (p (r + 1)),
            ∑ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 2)), ‖a i‖ =
          ∑ i ∈ (Finset.Ico (p r) (p (r + 1))).biUnion
            (fun n ↦ Finset.Ico (m (2 * n)) (m (2 * n + 2))), ‖a i‖ :=
        (Finset.sum_biUnion fun _ _ _ _ hne ↦ c0BlockUnit_disjoint hm_strict hne).symm
      rw [hsum_bi] at h1
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hbi fun _ _ _ ↦ norm_nonneg _)
    have hcau : CauchySeq (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ‖a i‖) :=
      ha_sum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hcau ε hε
    refine ⟨M, fun r hr ↦ ?_⟩
    rw [dist_zero_right]
    have hm_le : m (2 * p r) ≤ m (2 * p (r + 1)) :=
      hm_strict.monotone (Nat.mul_le_mul_left 2 (hp_strict (Nat.lt_succ_self r)).le)
    have hsplit : ∑ i ∈ Finset.Ico (m (2 * p r)) (m (2 * p (r + 1))), ‖a i‖ =
        (∑ i ∈ Finset.range (m (2 * p (r + 1))), ‖a i‖) -
          ∑ i ∈ Finset.range (m (2 * p r)), ‖a i‖ := by
      have hc := Finset.sum_Ico_consecutive (fun i ↦ ‖a i‖) (Nat.zero_le _) hm_le
      rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hc
      exact eq_sub_of_add_eq' hc
    have hM1 : M ≤ m (2 * p r) := by
      have h1 : r ≤ p r := hp_strict.id_le r; have h2 : 2 * p r ≤ m (2 * p r) := hm_strict.id_le _
      omega
    have hM2 : M ≤ m (2 * p (r + 1)) := hM1.trans hm_le
    have hlt := hM (m (2 * p (r + 1))) hM2 (m (2 * p r)) hM1
    rw [Real.dist_eq, ← hsplit, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hlt
    exact (hΛ_bound r).trans_lt hlt

/-- If `X` is a Banach space containing an isomorphic copy of `c₀`, and either `B_{X*}` is weak*
sequentially compact or `ℓ₁` does not embed isomorphically into `X`, then `K₂(X) = 1`. -/
theorem K2_eq_one_of_isSeqCompact_weakStar_or_not_embedsIso_l1 [CompleteSpace X]
    (hbranch : IsSeqCompact
        (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1) ∨
      ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X)
    (hc0 : EmbedsIso 𝕜 C₀(ℕ, 𝕜) X) : K2 𝕜 X = 1 := by
  refine le_antisymm K2_le_one ?_
  suffices h : ∀ δ : ℝ, 0 < δ → δ < 1 → 1 - δ ≤ K2 𝕜 X by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ K2 𝕜 X := K2_nonneg
    linarith [h ((1 - K2 𝕜 X) / 2) (by linarith) (by linarith)]
  intro δ hδ0 hδ1
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨S, c, hc, hS⟩ := (embedsIso_iff_exists_clm_lower_bound (𝕜 := 𝕜)).mp hc0
  obtain ⟨T, hT⟩ := james_c0_distortion S hc hS hδ0 hδ1
  obtain ⟨h, hh_norm, hh_eval⟩ := embedsIso_c0_dual_seq hδ1 fun z ↦ (hT z).1
  have hcbs_tend : ∃ htilde : ℕ → StrongDual 𝕜 X,
      ConvexBlockSubseq 𝕜 h htilde ∧ ∃ f₀ : StrongDual 𝕜 X, IsWeakStarTendsto 𝕜 htilde f₀ := by
    rcases hbranch with hseq | hnol1
    · have hmem (k : ℕ) : StrongDual.toWeakDual (h k) ∈
          WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
        rw [Set.mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
        exact hh_norm k
      obtain ⟨f₀w, _, φ, hφ_strict, hφ_tend⟩ := hseq hmem
      refine ⟨h ∘ φ, (Subseq.of_strictMono h hφ_strict).convexBlockSubseq,
        WeakDual.toStrongDual f₀w, ?_⟩
      simpa only [isWeakStarTendsto_def, Function.comp_def, WeakDual.toWeakDual_toStrongDual]
        using hφ_tend
    · exact bourgain_pfitzner_weakStar_convexBlockCompact hnol1 hh_norm
  rcases hcbs_tend with ⟨htilde, h_cbs, f₀, hf₀⟩
  have htilde_norm : ∀ k, ‖htilde k‖ ≤ 1 := h_cbs.norm_le hh_norm
  let f : ℕ → StrongDual 𝕜 X := fun n ↦ ((2⁻¹ : ℝ) : 𝕜) • (htilde (2 * n) - htilde (2 * n + 1))
  have hf_norm (n : ℕ) : ‖f n‖ ≤ 1 := by
    dsimp [f]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    calc
      (2 : ℝ)⁻¹ * ‖htilde (2 * n) - htilde (2 * n + 1)‖
        ≤ (2 : ℝ)⁻¹ * (‖htilde (2 * n)‖ + ‖htilde (2 * n + 1)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * (1 + 1) := by linarith [htilde_norm (2 * n), htilde_norm (2 * n + 1)]
      _ = 1 := by norm_num
  have hf_null : IsWeakStarNull 𝕜 f := by
    rw [isWeakStarNull_iff_forall_eval]
    rw [isWeakStarTendsto_iff_forall_eval] at hf₀
    intro x
    have ht1 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      (strictMono_mul_left_of_pos two_pos).tendsto_atTop
    have hlim := ((hf₀ x).comp ht1).sub ((hf₀ x).comp ((Filter.tendsto_add_atTop_nat 1).comp ht1))
    rw [sub_self] at hlim
    simpa [f] using hlim.const_smul ((2⁻¹ : ℝ) : 𝕜)
  refine le_K2_of_witness hf_norm hf_null fun yStar hyStar ↦ ?_
  have hyStar_norm : ∀ r, ‖yStar r‖ ≤ 1 := hyStar.norm_le hf_norm
  rw [convexBlockSubseq_iff] at h_cbs hyStar
  rcases h_cbs with ⟨m, v, _, hm_strict, _, hv1, hhtilde_eq⟩
  rcases hyStar with ⟨p, lam, _, hp_strict, _, hlam1, hyStar_eq⟩
  let w : ℕ → C₀(ℕ, 𝕜) := fun r ↦
    ∑ n ∈ Finset.Ico (p r) (p (r + 1)), c0BlockUnit (𝕜 := 𝕜) m n
  obtain ⟨hw_norm, hw_null⟩ := c0_block_diff_weakNull (𝕜 := 𝕜) hp_strict hm_strict
  let x : ℕ → X := fun r ↦ T (w r)
  have hx_norm (r : ℕ) : ‖x r‖ ≤ 1 := (hT (w r)).2.trans (hw_norm r)
  have hx_null : IsWeakNull 𝕜 x := hw_null.map_clm T
  have heval_w (r n : ℕ) (hn : n ∈ Finset.Ico (p r) (p (r + 1))) :
      f n (x r) = ((1 - δ : ℝ) : 𝕜) := by
    have heven : htilde (2 * n) (x r) = ((1 - δ : ℝ) : 𝕜) := by
      rw [hhtilde_eq (2 * n), sum_apply]
      have hterm : ∀ i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 1)),
          ((v (2 * n) i : 𝕜) • h i) (x r) = (v (2 * n) i : 𝕜) * ((1 - δ : ℝ) : 𝕜) :=
        fun i hi ↦ by
          have hi2 : i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 2)) := Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hi).1,
              (Finset.mem_Ico.mp hi).2.trans_le (hm_strict.monotone (by omega))⟩
          have hwi := c0_block_diff_eval (𝕜 := 𝕜) hm_strict hn hi2
          rw [ite_eq_left (Finset.mem_Ico.mp hi).2] at hwi
          rw [smul_apply, smul_eq_mul, show x r = T (w r) from rfl, hh_eval i (w r), hwi, mul_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, hv1 (2 * n), map_one, one_mul]
    have hodd : htilde (2 * n + 1) (x r) = -((1 - δ : ℝ) : 𝕜) := by
      rw [hhtilde_eq (2 * n + 1), sum_apply]
      have hterm : ∀ i ∈ Finset.Ico (m (2 * n + 1)) (m (2 * n + 2)),
          ((v (2 * n + 1) i : 𝕜) • h i) (x r) =
            (v (2 * n + 1) i : 𝕜) * -((1 - δ : ℝ) : 𝕜) := fun i hi ↦ by
        have hi2 : i ∈ Finset.Ico (m (2 * n)) (m (2 * n + 2)) := Finset.mem_Ico.mpr
          ⟨(hm_strict.monotone (by omega)).trans (Finset.mem_Ico.mp hi).1,
            (Finset.mem_Ico.mp hi).2⟩
        have hwi := c0_block_diff_eval (𝕜 := 𝕜) hm_strict hn hi2
        rw [ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)] at hwi
        rw [smul_apply, smul_eq_mul, show x r = T (w r) from rfl, hh_eval i (w r), hwi, mul_neg_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, hv1 (2 * n + 1), map_one,
        one_mul]
    dsimp [f]
    rw [smul_apply, sub_apply, heven, hodd, smul_eq_mul, sub_neg_eq_add, ← two_mul, ← mul_assoc]
    have hhalf : ((2⁻¹ : ℝ) : 𝕜) * (2 : 𝕜) = 1 := by
      rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat, inv_mul_cancel₀ two_ne_zero]
    rw [hhalf, one_mul]
  have heval_yStar (r : ℕ) : ‖yStar r (x r)‖ = 1 - δ := by
    have hy_eq : yStar r (x r) = ((1 - δ : ℝ) : 𝕜) := by
      rw [hyStar_eq r, sum_apply]
      have hterm : ∀ n ∈ Finset.Ico (p r) (p (r + 1)),
          ((lam r n : 𝕜) • f n) (x r) = (lam r n : 𝕜) * ((1 - δ : ℝ) : 𝕜) := fun n hn ↦ by
        rw [smul_apply, smul_eq_mul, heval_w r n hn]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, hlam1 r, map_one, one_mul]
    rw [hy_eq, RCLike.norm_ofReal, abs_of_nonneg h1δ.le]
  have hlim : Filter.limsup (fun r ↦ ‖yStar r (x r)‖) atTop = 1 - δ := by
    simp_rw [heval_yStar]; exact Filter.limsup_const (1 - δ)
  exact hlim.ge.trans (le_beta_of_witness hyStar_norm hx_norm hx_null)

/-- If a separable Banach space `X` contains an isomorphic copy of `c₀`, then `K₂(X) = 1`. -/
theorem K2_eq_one_of_separableSpace_of_embedsIso_c0 [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hc0 : EmbedsIso 𝕜 C₀(ℕ, 𝕜) X) : K2 𝕜 X = 1 := by
  refine K2_eq_one_of_isSeqCompact_weakStar_or_not_embedsIso_l1 (Or.inl ?_) hc0
  exact WeakDual.isSeqCompact_closedBall 𝕜 X (0 : StrongDual 𝕜 X) 1

end ExampleA

section ConcreteExamplesA

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma separableSpace_zeroAtInfty_nat :
    TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := by
  let qVal : ℚ × ℚ → 𝕜 := fun p ↦ ((p.1 : ℝ) : 𝕜) + ((p.2 : ℝ) : 𝕜) * RCLike.I
  let embed : (Σ N : ℕ, Fin N → ℚ × ℚ) → C₀(ℕ, 𝕜) := fun ⟨N, q⟩ ↦
    ∑ i : Fin N, ZeroAtInftyContinuousMap.single (i : ℕ) (qVal (q i))
  refine ⟨⟨Set.range embed, Set.countable_range embed, fun f ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (by rw [← Nat.cofinite_eq_atTop]; exact f.tendsto_cofinite : Tendsto f atTop (𝓝 0))
    (ε / 2) (half_pos hε)
  have happrox (i : Fin N) : ∃ p : ℚ × ℚ, ‖qVal p - f (i : ℕ)‖ < ε / 2 := by
    have hre_lt : RCLike.re (f (i : ℕ)) - ε / 4 < RCLike.re (f (i : ℕ)) + ε / 4 := by linarith
    have him_lt : RCLike.im (f (i : ℕ)) - ε / 4 < RCLike.im (f (i : ℕ)) + ε / 4 := by linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hre_lt
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn him_lt
    refine ⟨(a, b), ?_⟩
    have ha_dist : |(a : ℝ) - RCLike.re (f (i : ℕ))| < ε / 4 :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hb_dist : |(b : ℝ) - RCLike.im (f (i : ℕ))| < ε / 4 :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hdiff : qVal (a, b) - f (i : ℕ) =
        (((a : ℝ) - RCLike.re (f (i : ℕ)) : ℝ) : 𝕜) +
          (((b : ℝ) - RCLike.im (f (i : ℕ)) : ℝ) : 𝕜) * (RCLike.I : 𝕜) := by
      dsimp only [qVal]
      simp only [map_sub]
      conv_lhs => rw [← RCLike.re_add_im (f (i : ℕ))]
      ring
    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      by_cases hI : (RCLike.I : 𝕜) = 0
      · simp [hI]
      · rw [RCLike.norm_I_of_ne_zero hI]
    rw [hdiff]
    calc
      ‖(((a : ℝ) - RCLike.re (f (i : ℕ)) : ℝ) : 𝕜) +
          (((b : ℝ) - RCLike.im (f (i : ℕ)) : ℝ) : 𝕜) * (RCLike.I : 𝕜)‖
        ≤ ‖(((a : ℝ) - RCLike.re (f (i : ℕ)) : ℝ) : 𝕜)‖ +
            ‖(((b : ℝ) - RCLike.im (f (i : ℕ)) : ℝ) : 𝕜) * (RCLike.I : 𝕜)‖ := norm_add_le _ _
      _ = |(a : ℝ) - RCLike.re (f (i : ℕ))| +
            |(b : ℝ) - RCLike.im (f (i : ℕ))| * ‖(RCLike.I : 𝕜)‖ := by
          rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      _ ≤ |(a : ℝ) - RCLike.re (f (i : ℕ))| + |(b : ℝ) - RCLike.im (f (i : ℕ))| :=
          add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hI_le)
      _ < ε / 4 + ε / 4 := add_lt_add ha_dist hb_dist
      _ = ε / 2 := by ring
  choose q hq using happrox
  refine ⟨embed ⟨N, q⟩, ⟨Sigma.mk N q, rfl⟩, ?_⟩
  have hnorm : ‖embed ⟨N, q⟩ - f‖ ≤ ε / 2 := by
    rw [ZeroAtInftyContinuousMap.norm_le (half_pos hε).le]
    intro j
    change ‖embed ⟨N, q⟩ j - f j‖ ≤ ε / 2
    by_cases hj : j < N
    · have heval : embed ⟨N, q⟩ j = qVal (q ⟨j, hj⟩) := by
        dsimp only [embed]
        rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single ⟨j, hj⟩]
        · rw [ZeroAtInftyContinuousMap.single_apply, ite_eq_left rfl]
        · intro i _ hne
          have hne' : j ≠ (i : ℕ) := fun h ↦ hne (Fin.ext h.symm)
          rw [ZeroAtInftyContinuousMap.single_apply, ite_eq_right hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [heval]
      exact (hq ⟨j, hj⟩).le
    · have heval : embed ⟨N, q⟩ j = 0 := by
        dsimp only [embed]
        rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne' : j ≠ (i : ℕ) := by have := i.isLt; omega
        rw [ZeroAtInftyContinuousMap.single_apply, ite_eq_right hne']
      rw [heval, zero_sub, norm_neg]
      have hlt := hN j (Nat.le_of_not_lt hj)
      rw [dist_zero_right] at hlt
      exact hlt.le
  rw [dist_comm, dist_eq_norm]
  linarith

/-- `K₂(c₀) = 1` for the sequence space `ZeroAtInftyContinuousMap ℕ 𝕜`. -/
theorem K2_zeroAtInfty : K2 𝕜 C₀(ℕ, 𝕜) = 1 := by
  have : TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := separableSpace_zeroAtInfty_nat
  exact K2_eq_one_of_separableSpace_of_embedsIso_c0 embedsIso_refl

/-- `K₂(c) = 1` for the convergent sequence space `SequenceSpace.ConvergentSeq 𝕜`. -/
theorem K2_convergentSeq : K2 𝕜 (SequenceSpace.ConvergentSeq 𝕜) = 1 := by
  let φ : 𝕜 × C₀(ℕ, 𝕜) → SequenceSpace.ConvergentSeq 𝕜 :=
    fun p ↦ p.1 • SequenceSpace.cConstOne 𝕜 + SequenceSpace.c0ToConvergentSeqLI 𝕜 p.2
  have hcont : Continuous φ :=
    (continuous_fst.smul continuous_const).add
      ((SequenceSpace.c0ToConvergentSeqLI 𝕜).continuous.comp continuous_snd)
  have hsurj : Function.Surjective φ := fun x ↦
    ⟨(SequenceSpace.cLimCLM 𝕜 x, SequenceSpace.cToC0CLM 𝕜 x),
      (SequenceSpace.eq_cLimCLM_smul_add_cToC0CLM 𝕜 x).symm⟩
  have : TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := separableSpace_zeroAtInfty_nat
  have : TopologicalSpace.SeparableSpace (SequenceSpace.ConvergentSeq 𝕜) :=
    hsurj.denseRange.separableSpace hcont
  have hemb : EmbedsIso 𝕜 C₀(ℕ, 𝕜) (SequenceSpace.ConvergentSeq 𝕜) := by
    rw [embedsIso_iff_exists_clm_lower_bound]
    refine ⟨(SequenceSpace.c0ToConvergentSeqLI 𝕜).toContinuousLinearMap, 1, zero_lt_one,
      fun z ↦ ?_⟩
    rw [one_mul]
    exact ((SequenceSpace.c0ToConvergentSeqLI 𝕜).norm_map z).ge
  exact K2_eq_one_of_separableSpace_of_embedsIso_c0 hemb

/-- `K₂(C[0, 1]) = 1` for the continuous function space on `[0, 1]`. -/
theorem K2_continuousMap_unitInterval : K2 𝕜 C(Set.Icc (0 : ℝ) 1, 𝕜) = 1 := by
  have : TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := separableSpace_zeroAtInfty_nat
  obtain ⟨M, hM_closed, ⟨e⟩⟩ :=
    ContinuousMap.exists_closedSubmodule_linearIsometryEquiv_Icc_of_separableSpace
      (𝕜 := 𝕜) (E := C₀(ℕ, 𝕜))
  have hemb : EmbedsIso 𝕜 C₀(ℕ, 𝕜) C(Set.Icc (0 : ℝ) 1, 𝕜) :=
    ⟨M, hM_closed, ⟨e.symm.toContinuousLinearEquiv⟩⟩
  exact K2_eq_one_of_separableSpace_of_embedsIso_c0 hemb

end ConcreteExamplesA

section CongruenceAndCardinality

private lemma K2_le_of_linearIsometryEquiv {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) : K2 𝕜 X ≤ K2 𝕜 Y := by
  by_contra hlt
  push Not at hlt
  let c : ℝ := (K2 𝕜 Y + K2 𝕜 X) / 2
  have hc_lt : c < K2 𝕜 X := by dsimp [c]; linarith
  have hK2_lt : K2 𝕜 Y < c := by dsimp [c]; linarith
  obtain ⟨f, hf_bd, hf_w, hfc⟩ := exists_seq_of_lt_K2 hc_lt
  let eCLM : X →L[𝕜] Y := e.toLinearIsometry.toContinuousLinearMap
  let eSymmCLM : Y →L[𝕜] X := e.symm.toLinearIsometry.toContinuousLinearMap
  let pull : StrongDual 𝕜 Y →ₗ[𝕜] StrongDual 𝕜 X :=
    { toFun := fun g ↦ g.comp eCLM
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
  let push : StrongDual 𝕜 X →ₗ[𝕜] StrongDual 𝕜 Y :=
    { toFun := fun g ↦ g.comp eSymmCLM
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
  let f' : ℕ → StrongDual 𝕜 Y := fun n ↦ push (f n)
  have hpush_norm (g : StrongDual 𝕜 X) : ‖push g‖ ≤ ‖g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    change ‖g (e.symm y)‖ ≤ ‖g‖ * ‖y‖
    simpa only [e.symm.norm_map] using g.le_opNorm (e.symm y)
  have hf'_bd (n : ℕ) : ‖f' n‖ ≤ 1 := (hpush_norm (f n)).trans (hf_bd n)
  have hf'_w : IsWeakStarNull 𝕜 f' := by
    rw [isWeakStarNull_iff_forall_eval] at hf_w ⊢
    intro y
    exact hf_w (e.symm y)
  have hbdd_outer : BddAbove { r : ℝ | ∃ u : ℕ → StrongDual 𝕜 Y, (∀ n, ‖u n‖ ≤ 1) ∧
      IsWeakStarNull 𝕜 u ∧
      r = sInf { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 Y, ConvexBlockSubseq 𝕜 u v ∧ s = beta 𝕜 v } } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, hu, _, rfl⟩
    have hbd : BddBelow { s : ℝ | ∃ v : ℕ → StrongDual 𝕜 Y,
        ConvexBlockSubseq 𝕜 u v ∧ s = beta 𝕜 v } :=
      ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ beta_nonneg _⟩
    exact (csInf_le hbd ⟨u, ConvexBlockSubseq.refl u, rfl⟩).trans (beta_le hu)
  have hinf_le : sInf { s : ℝ | ∃ g' : ℕ → StrongDual 𝕜 Y,
      ConvexBlockSubseq 𝕜 f' g' ∧ s = beta 𝕜 g' } ≤ K2 𝕜 Y := by
    rw [K2_def]
    exact le_csSup hbdd_outer ⟨f', hf'_bd, hf'_w, rfl⟩
  have hbd_in : BddBelow { s : ℝ | ∃ g' : ℕ → StrongDual 𝕜 Y,
      ConvexBlockSubseq 𝕜 f' g' ∧ s = beta 𝕜 g' } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ beta_nonneg _⟩
  obtain ⟨_, ⟨g', hfg', rfl⟩, hg'_lt⟩ :=
    (csInf_lt_iff hbd_in ⟨_, f', ConvexBlockSubseq.refl f', rfl⟩).mp (hinf_le.trans_lt hK2_lt)
  let g : ℕ → StrongDual 𝕜 X := fun n ↦ pull (g' n)
  have hpull_f' : pull ∘ f' = f := by ext n x; change f n (e.symm (e x)) = f n x; simp
  have hfg : ConvexBlockSubseq 𝕜 f g := by rw [← hpull_f']; exact hfg'.map_linear pull
  have hbeta_le : beta 𝕜 g ≤ beta 𝕜 g' := by
    refine beta_le_of_forall fun x hx hxw ↦ ?_
    let y : ℕ → Y := fun n ↦ e (x n)
    have hy_bd (n : ℕ) : ‖y n‖ ≤ 1 := by dsimp [y]; rw [e.norm_map]; exact hx n
    have hy_w : IsWeakNull 𝕜 y := hxw.map_clm eCLM
    have heval_eq (n : ℕ) : ‖g n (x n)‖ = ‖g' n (y n)‖ := rfl
    simp_rw [heval_eq]
    exact le_beta_of_witness (hfg'.norm_le hf'_bd) hy_bd hy_w
  linarith [hfc g hfg]

/-- `K₂` is invariant under linear isometric equivalences. -/
theorem K2_congr {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (e : X ≃ₗᵢ[𝕜] Y) : K2 𝕜 X = K2 𝕜 Y :=
  le_antisymm (K2_le_of_linearIsometryEquiv e) (K2_le_of_linearIsometryEquiv e.symm)

/-- The index set `Λ` of strictly increasing sequences `k : ℕ → ℕ` with `k 0 = 0`. -/
@[expose] def LambdaIndex : Type :=
  { k : ℕ → ℕ // StrictMono k ∧ k 0 = 0 }

/-- Definitional unfolding of `LambdaIndex`. -/
theorem lambdaIndex_def : LambdaIndex = { k : ℕ → ℕ // StrictMono k ∧ k 0 = 0 } := rfl

private def boolStepSeq (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => boolStepSeq b n + if b n then 1 else 2

/-- `LambdaIndex` has cardinality continuum (`#(LambdaIndex) = #ℝ`), giving `LambdaIndex ≃ ℝ`. -/
theorem nonempty_lambdaIndex_equiv_real : Nonempty (LambdaIndex ≃ ℝ) := by
  let f : (ℕ → Bool) → LambdaIndex := fun b ↦
    ⟨boolStepSeq b, strictMono_nat_of_lt_succ fun n ↦ by
      rw [boolStepSeq]; split_ifs <;> omega, rfl⟩
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    ext n
    have hval := congrArg (fun t : LambdaIndex ↦ t.1 (n + 1) - t.1 n) h
    change (boolStepSeq b₁ n + if b₁ n then 1 else 2) - boolStepSeq b₁ n =
      (boolStepSeq b₂ n + if b₂ n then 1 else 2) - boolStepSeq b₂ n at hval
    simp only [Nat.add_sub_cancel_left] at hval
    cases h1 : b₁ n <;> cases h2 : b₂ n <;> simp_all
  have h1 : 𝔠 ≤ #LambdaIndex := by
    calc
      𝔠 = 2 ^ ℵ₀ := Cardinal.two_power_aleph0.symm
      _ = #(ℕ → Bool) := by simp
      _ ≤ #LambdaIndex := Cardinal.mk_le_of_injective hf_inj
  have h2 : #LambdaIndex ≤ 𝔠 := by
    calc
      #LambdaIndex ≤ #(ℕ → ℕ) := Cardinal.mk_le_of_injective Subtype.val_injective
      _ = ℵ₀ ^ ℵ₀ := by simp
      _ = 𝔠 := Cardinal.aleph0_power_aleph0
  rw [← Cardinal.eq, Cardinal.mk_real]
  exact le_antisymm h2 h1

end CongruenceAndCardinality

section ExampleB

private abbrev unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private def rademacherFun (𝕜 : Type*) [Ring 𝕜] (m : ℕ) (t : ℝ) : 𝕜 :=
  if t ∈ Set.Ico (0 : ℝ) 1 then if Even (Nat.floor (2 ^ m * t)) then 1 else -1 else 0

private lemma measurable_rademacherFun (𝕜 : Type*) [Ring 𝕜] [MeasurableSpace 𝕜] (m : ℕ) :
    Measurable (rademacherFun 𝕜 m) := by
  have hfloor : Measurable fun t : ℝ ↦ Nat.floor ((2 : ℝ) ^ m * t) :=
    Nat.floor_mono.measurable.comp (continuous_const.mul continuous_id).measurable
  have hpred : MeasurableSet { t : ℝ | Even (Nat.floor ((2 : ℝ) ^ m * t)) } :=
    hfloor (MeasurableSet.of_discrete (s := { n : ℕ | Even n }))
  refine Measurable.ite measurableSet_Ico ?_ measurable_const
  exact Measurable.ite hpred measurable_const measurable_const

private lemma norm_rademacherFun_le_one {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (t : ℝ) :
    ‖rademacherFun 𝕜 m t‖ ≤ 1 := by
  dsimp [rademacherFun]
  split_ifs <;> simp

private lemma rademacherFun_mul_self {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : rademacherFun 𝕜 m t * rademacherFun 𝕜 m t = 1 := by
  simp only [rademacherFun, ite_eq_left ht]
  split_ifs <;> ring

private lemma rademacherFun_real_cast {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (t : ℝ) :
    rademacherFun 𝕜 m t = ((rademacherFun ℝ m t : ℝ) : 𝕜) := by
  dsimp [rademacherFun]
  split_ifs <;> simp

private lemma memLp_rademacherFun (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (m : ℕ) :
    MemLp (rademacherFun 𝕜 m) p unitIntervalMeasure :=
  MemLp.of_bound (measurable_rademacherFun 𝕜 m).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ norm_rademacherFun_le_one m t)

private def rademacherL1 (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    MeasureTheory.Lp 𝕜 1 unitIntervalMeasure :=
  (memLp_rademacherFun 𝕜 1 m).toLp (rademacherFun 𝕜 m)

private def rademacherL2 (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    MeasureTheory.Lp 𝕜 2 unitIntervalMeasure :=
  (memLp_rademacherFun 𝕜 2 m).toLp (rademacherFun 𝕜 m)

private def rademacherLInfty (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    MeasureTheory.Lp 𝕜 ∞ unitIntervalMeasure :=
  (memLp_rademacherFun 𝕜 ∞ m).toLp (rademacherFun 𝕜 m)

private lemma norm_rademacherLp_le_one (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (m : ℕ) :
    ‖(memLp_rademacherFun 𝕜 p m).toLp (rademacherFun 𝕜 m)‖ ≤ 1 := by
  rw [MeasureTheory.Lp.norm_def]
  have hae : ((memLp_rademacherFun 𝕜 p m).toLp (rademacherFun 𝕜 m) : ℝ → 𝕜) =ᵐ[unitIntervalMeasure]
      rademacherFun 𝕜 m := (memLp_rademacherFun 𝕜 p m).coeFn_toLp
  rw [eLpNorm_congr_ae hae]
  have hbd := eLpNorm_le_of_ae_bound (p := p) (μ := unitIntervalMeasure)
    (measurable_rademacherFun 𝕜 m).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ norm_rademacherFun_le_one m t)
  have hmeas : unitIntervalMeasure Set.univ = 1 := by simp [unitIntervalMeasure]
  rw [hmeas, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one] at hbd
  exact ENNReal.toReal_mono ENNReal.one_ne_top hbd

private lemma integral_rademacher_mul_self {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    ∫ t, rademacherFun 𝕜 m t * rademacherFun 𝕜 m t ∂unitIntervalMeasure = 1 := by
  have hae : (fun t ↦ rademacherFun 𝕜 m t * rademacherFun 𝕜 m t) =ᵐ[unitIntervalMeasure]
      fun _ ↦ (1 : 𝕜) := by
    have hnull : ∀ᵐ t ∂unitIntervalMeasure, t ∈ Set.Icc (0 : ℝ) 1 ∧ t ≠ 1 :=
      (ae_restrict_mem measurableSet_Icc).and (ae_iff.mpr (by simp))
    refine hnull.mono fun t ⟨ht, ht1⟩ ↦ ?_
    exact rademacherFun_mul_self m ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  rw [integral_congr_ae hae, integral_const]
  have hreal : unitIntervalMeasure.real Set.univ = 1 := by
    simp [unitIntervalMeasure, Measure.real]
  rw [hreal, one_smul]

private lemma integrable_rademacher_mul (m n : ℕ) :
    Integrable (fun t ↦ rademacherFun ℝ m t * rademacherFun ℝ n t) unitIntervalMeasure := by
  refine Integrable.of_bound
    (((measurable_rademacherFun ℝ m).mul (measurable_rademacherFun ℝ n)).aestronglyMeasurable)
    1 (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul (norm_rademacherFun_le_one m t) (norm_rademacherFun_le_one n t)
    (norm_nonneg (rademacherFun ℝ n t)) zero_le_one).trans_eq (one_mul 1)

private lemma integral_rademacher_mul_of_lt (m n : ℕ) (hmn : m < n) :
    ∫ t, rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure = 0 := by
  have hn1 : 1 ≤ n := by omega
  let J (k : ℕ) : Set ℝ := Set.Ico ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)
  let I (j : ℕ) : Set ℝ := Set.Ico ((j : ℝ) / 2 ^ (n - 1)) (((j : ℝ) + 1) / 2 ^ (n - 1))
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have hI_split (j : ℕ) : I j = J (2 * j) ∪ J (2 * j + 1) := by
    ext t
    simp only [I, J, Set.mem_Ico, Set.mem_union]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : ((j : ℝ) / 2 ^ (n - 1)) = ((2 * j : ℕ) : ℝ) / 2 ^ n := by
      push_cast; rw [hpow]; ring
    have h2 : (((j : ℝ) + 1) / 2 ^ (n - 1)) = (((2 * j + 1 : ℕ) : ℝ) + 1) / 2 ^ n := by
      push_cast; rw [hpow]; ring
    have hmid : (((2 * j : ℕ) : ℝ) + 1) / 2 ^ n = ((2 * j + 1 : ℕ) : ℝ) / 2 ^ n := by
      push_cast; ring
    rw [h1, h2, hmid]
    constructor
    · rintro ⟨hl, hr⟩
      rcases lt_or_ge t (((2 * j + 1 : ℕ) : ℝ) / 2 ^ n) with hlt | hge
      · exact Or.inl ⟨hl, hlt⟩
      · exact Or.inr ⟨hge, hr⟩
    · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩)
      · exact ⟨hl, hr.trans (by gcongr; push_cast; linarith)⟩
      · exact ⟨le_trans (by gcongr; linarith) hl, hr⟩
  have hJ_disj (j : ℕ) : Disjoint (J (2 * j)) (J (2 * j + 1)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Ico] at ht1 ht2
    have heq : (((2 * j : ℕ) : ℝ) + 1) / 2 ^ n = ((2 * j + 1 : ℕ) : ℝ) / 2 ^ n := by
      push_cast; ring
    linarith [ht1.2, ht2.1]
  have hI_disj : Pairwise fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Ico] at ht1 ht2
    have h2n1 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : ((j₁ : ℝ) + 1) / 2 ^ (n - 1) ≤ (j₂ : ℝ) / 2 ^ (n - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2n1.le
      linarith
    · have hle : ((j₂ : ℝ) + 1) / 2 ^ (n - 1) ≤ (j₁ : ℝ) / 2 ^ (n - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) h2n1.le
      linarith
  have hI_union : Set.Ico (0 : ℝ) 1 = ⋃ j ∈ Finset.range (2 ^ (n - 1)), I j := by
    ext t
    simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨ht0, ht1⟩
      have h2n1 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
      let j := Nat.floor ((2 : ℝ) ^ (n - 1) * t)
      have hj0 : (j : ℝ) ≤ (2 : ℝ) ^ (n - 1) * t := Nat.floor_le (mul_nonneg h2n1.le ht0)
      have hj1 : (2 : ℝ) ^ (n - 1) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_lt : j < 2 ^ (n - 1) := by
        rw [← Nat.cast_lt (α := ℝ)]
        calc
          (j : ℝ) ≤ (2 : ℝ) ^ (n - 1) * t := hj0
          _ < (2 : ℝ) ^ (n - 1) * 1 := mul_lt_mul_of_pos_left ht1 h2n1
          _ = ((2 ^ (n - 1) : ℕ) : ℝ) := by simp
      exact ⟨j, hj_lt, (div_le_iff₀ h2n1).mpr (by linarith), (lt_div_iff₀ h2n1).mpr (by linarith)⟩
    · rintro ⟨j, hj, hl, hr⟩
      have h2n1 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
      have hj_le : ((j : ℝ) + 1) ≤ 2 ^ (n - 1) := by exact_mod_cast hj
      exact ⟨(div_nonneg (Nat.cast_nonneg j) h2n1.le).trans hl,
        hr.trans_le ((div_le_one h2n1).mpr hj_le)⟩
  have hI_int (j : ℕ) (hj : j ∈ Finset.range (2 ^ (n - 1))) :
      ∫ t in I j, rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure = 0 := by
    rw [Finset.mem_range] at hj
    let d : ℕ := (n - 1) - m
    let q : ℕ := j / 2 ^ d
    let c : ℝ := if Even q then 1 else -1
    have hnd : n - 1 = m + d := by dsimp [d]; omega
    have hr_m_const : ∀ t ∈ I j, rademacherFun ℝ m t = c := fun t ht ↦ by
      have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 :=
        hI_union ▸ Set.mem_biUnion (Finset.mem_range.mpr hj) ht
      rw [rademacherFun, ite_eq_left ht_Ico]
      have hfloor_eq : Nat.floor ((2 : ℝ) ^ m * t) = q := by
        rw [Set.mem_Ico] at ht
        have hq1 : q * 2 ^ d ≤ j := Nat.div_mul_le_self j (2 ^ d)
        have hq2 : j + 1 ≤ (q + 1) * 2 ^ d := by
          dsimp only [q]
          rw [add_mul, one_mul]
          exact Nat.lt_div_mul_add (Nat.pow_pos (by norm_num))
        have h2m : (0 : ℝ) < 2 ^ m := by positivity
        have h2d : (0 : ℝ) < 2 ^ d := by positivity
        have hpow_md : (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ d := by rw [hnd, pow_add]
        have hl' : (q : ℝ) ≤ (2 : ℝ) ^ m * t := by
          have h1 : ((q : ℝ) * 2 ^ d) / 2 ^ (n - 1) ≤ (j : ℝ) / 2 ^ (n - 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hq1) (by positivity)
          have h2 : ((q : ℝ) * 2 ^ d) / 2 ^ (n - 1) = (q : ℝ) / 2 ^ m := by
            rw [hpow_md]; field_simp [h2m.ne', h2d.ne']
          rw [mul_comm]
          exact (div_le_iff₀ h2m).mp ((h2 ▸ h1).trans ht.1)
        have hr' : (2 : ℝ) ^ m * t < (q : ℝ) + 1 := by
          have h1 : ((j : ℝ) + 1) / 2 ^ (n - 1) ≤ (((q : ℝ) + 1) * 2 ^ d) / 2 ^ (n - 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hq2) (by positivity)
          have h2 : (((q : ℝ) + 1) * 2 ^ d) / 2 ^ (n - 1) = ((q : ℝ) + 1) / 2 ^ m := by
            rw [hpow_md]; field_simp [h2m.ne', h2d.ne']
          rw [mul_comm]
          exact (lt_div_iff₀ h2m).mp (ht.2.trans_le (h2 ▸ h1))
        exact (Nat.floor_eq_iff (mul_nonneg h2m.le ht_Ico.1)).mpr ⟨hl', hr'⟩
      rw [hfloor_eq]
    have hr_n_const (k : ℕ) (hk : k = 2 * j ∨ k = 2 * j + 1) :
        ∀ t ∈ J k, rademacherFun ℝ n t = if Even k then 1 else -1 := fun t ht ↦ by
      have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := by
        rw [hI_union]; refine Set.mem_biUnion (Finset.mem_range.mpr hj) ?_
        rw [hI_split j]
        rcases hk with rfl | rfl <;> [exact Or.inl ht; exact Or.inr ht]
      rw [rademacherFun, ite_eq_left ht_Ico]
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      have hfloor_eq : Nat.floor ((2 : ℝ) ^ n * t) = k := by
        rw [Set.mem_Ico] at ht
        exact (Nat.floor_eq_iff (mul_nonneg h2n.le ht_Ico.1)).mpr
          ⟨by rw [mul_comm]; exact (div_le_iff₀ h2n).mp ht.1,
            by rw [mul_comm]; exact (lt_div_iff₀ h2n).mp ht.2⟩
      rw [hfloor_eq]
    have hint := integrable_rademacher_mul m n
    rw [hI_split j, setIntegral_union (hJ_disj j) measurableSet_Ico
      hint.integrableOn hint.integrableOn]
    have hleft : ∫ t in J (2 * j), rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure =
        ∫ _t in J (2 * j), c ∂unitIntervalMeasure := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      rw [hr_m_const t (hI_split j ▸ Or.inl ht), hr_n_const (2 * j) (Or.inl rfl) t ht,
        ite_eq_left (even_two_mul j), mul_one]
    have hright :
        ∫ t in J (2 * j + 1), rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure =
        ∫ _t in J (2 * j + 1), -c ∂unitIntervalMeasure := by
      refine setIntegral_congr_fun measurableSet_Ico fun t ht ↦ ?_
      rw [hr_m_const t (hI_split j ▸ Or.inr ht), hr_n_const (2 * j + 1) (Or.inr rfl) t ht,
        ite_eq_right (Nat.not_even_two_mul_add_one j), mul_neg_one]
    have hmeas_J (k : ℕ) (hk : k < 2 ^ n) :
        unitIntervalMeasure.real (J k) = ((2 : ℝ) ^ n)⁻¹ := by
      have hsub : J k ⊆ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
        rw [Set.mem_Ico] at ht
        have h2n : (0 : ℝ) < 2 ^ n := by positivity
        have hk1 : (k : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast hk
        exact ⟨(div_nonneg (Nat.cast_nonneg k) h2n.le).trans ht.1,
          ht.2.le.trans ((div_le_one h2n).mpr hk1)⟩
      dsimp only [J]
      rw [unitIntervalMeasure, Measure.real_def, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_self_of_subset_left hsub, Real.volume_Ico, ENNReal.toReal_ofReal (by
          have h2n : (0 : ℝ) < 2 ^ n := by positivity
          exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) h2n.le))]
      have h2n : (0 : ℝ) < 2 ^ n := by positivity
      field_simp [h2n.ne']
      ring
    have hpow_nat : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    have hk_even : 2 * j < 2 ^ n := by omega
    have hk_odd : 2 * j + 1 < 2 ^ n := by omega
    rw [hleft, hright, setIntegral_const, setIntegral_const, hmeas_J (2 * j) hk_even,
      hmeas_J (2 * j + 1) hk_odd, smul_eq_mul, smul_eq_mul]
    ring
  have h_Ico_eq : ∫ t, rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure =
      ∫ t in Set.Ico (0 : ℝ) 1, rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [rademacherFun, ht]).symm
  rw [h_Ico_eq, hI_union, integral_biUnion_finset (Finset.range (2 ^ (n - 1)))
    (fun _ _ ↦ measurableSet_Ico) (fun _ _ _ _ hne ↦ hI_disj hne)
    (fun _ _ ↦ (integrable_rademacher_mul m n).integrableOn)]
  exact Finset.sum_eq_zero hI_int

private lemma orthonormal_rademacherL2 (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (rademacherL2 𝕜) := by
  rw [orthonormal_iff_ite]
  intro m n
  have hae_m : (rademacherL2 𝕜 m : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] rademacherFun 𝕜 m :=
    (memLp_rademacherFun 𝕜 2 m).coeFn_toLp
  have hae_n : (rademacherL2 𝕜 n : ℝ → 𝕜) =ᵐ[unitIntervalMeasure] rademacherFun 𝕜 n :=
    (memLp_rademacherFun 𝕜 2 n).coeFn_toLp
  have hinner : ⟪rademacherL2 𝕜 m, rademacherL2 𝕜 n⟫_𝕜 =
      ∫ t, rademacherFun 𝕜 m t * rademacherFun 𝕜 n t ∂unitIntervalMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hae_m, hae_n] with t htm htn
    rw [htm, htn, RCLike.inner_apply, rademacherFun_real_cast m t, RCLike.conj_ofReal, mul_comm]
  rw [hinner]
  by_cases hmn : m = n
  · subst hmn; simp [integral_rademacher_mul_self]
  · simp only [ite_eq_right hmn]
    have hreal_cast :
        ∫ t, rademacherFun 𝕜 m t * rademacherFun 𝕜 n t ∂unitIntervalMeasure =
          ((∫ t, rademacherFun ℝ m t * rademacherFun ℝ n t ∂unitIntervalMeasure : ℝ) : 𝕜) := by
      have h1 : (fun t ↦ rademacherFun 𝕜 m t * rademacherFun 𝕜 n t) =
          fun t ↦ (RCLike.ofRealLI (K := 𝕜)).toContinuousLinearMap
            (rademacherFun ℝ m t * rademacherFun ℝ n t) := by
        ext t
        rw [rademacherFun_real_cast m t, rademacherFun_real_cast n t]
        simp [RCLike.ofReal_mul]
      rw [h1]
      exact (RCLike.ofRealLI (K := 𝕜)).toContinuousLinearMap.integral_comp_comm
        (integrable_rademacher_mul m n)
    rw [hreal_cast]
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · rw [integral_rademacher_mul_of_lt m n hlt, RCLike.ofReal_zero]
    · have hcomm : (fun t ↦ rademacherFun ℝ m t * rademacherFun ℝ n t) =
          fun t ↦ rademacherFun ℝ n t * rademacherFun ℝ m t := by ext t; ring
      rw [hcomm, integral_rademacher_mul_of_lt n m hlt, RCLike.ofReal_zero]

private lemma tendsto_integral_rademacher_mul {𝕜 : Type*} [RCLike 𝕜]
    (f : MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) :
    Tendsto (fun m ↦ ∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure) atTop (𝓝 0) := by
  have hf_int : Integrable (f : ℝ → 𝕜) unitIntervalMeasure := MeasureTheory.L1.integrable_coeFn f
  have hf_sm : StronglyMeasurable (f : ℝ → 𝕜) := MeasureTheory.Lp.stronglyMeasurable f
  let trunc (M : ℕ) : ℝ → 𝕜 := { t : ℝ | ‖f t‖ ≤ (M : ℝ) }.indicator f
  have htrunc_set (M : ℕ) : MeasurableSet { t : ℝ | ‖f t‖ ≤ (M : ℝ) } :=
    measurableSet_le hf_sm.measurable.norm measurable_const
  have htrunc_sm (M : ℕ) : StronglyMeasurable (trunc M) := hf_sm.indicator (htrunc_set M)
  have htrunc_memLp (M : ℕ) : MemLp (trunc M) 2 unitIntervalMeasure :=
    MemLp.of_bound (htrunc_sm M).aestronglyMeasurable M (Eventually.of_forall fun t ↦ by
      dsimp [trunc]
      by_cases ht : ‖f t‖ ≤ (M : ℝ)
      · rw [Set.indicator_of_mem ht]; exact ht
      · rw [Set.indicator_of_notMem ht, norm_zero]; positivity)
  have hdiff_tend :
      Tendsto (fun M : ℕ ↦ ∫ t, ‖f t - trunc M t‖ ∂unitIntervalMeasure) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (μ := unitIntervalMeasure)
      (F := fun M t ↦ ‖f t - trunc M t‖) (f := fun _ ↦ (0 : ℝ)) (fun t ↦ ‖f t‖)
      (fun M ↦ (hf_int.aestronglyMeasurable.sub (htrunc_sm M).aestronglyMeasurable).norm)
      hf_int.norm
      (fun M ↦ Eventually.of_forall fun t ↦ by
        dsimp [trunc]
        by_cases ht : ‖f t‖ ≤ (M : ℝ)
        · rw [Set.indicator_of_mem ht, sub_self, norm_zero, abs_zero]; exact norm_nonneg _
        · have hnt : t ∉ { t : ℝ | ‖f t‖ ≤ (M : ℝ) } := ht
          rw [Set.indicator_of_notMem hnt, sub_zero, abs_of_nonneg (norm_nonneg _)])
      (Eventually.of_forall fun t ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖f t‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M₀] with M hM
        have hle : ‖f t‖ ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast hM)
        have hmem : t ∈ { t : ℝ | ‖f t‖ ≤ (M : ℝ) } := hle
        simp [trunc, Set.indicator_of_mem hmem])
    simpa only [integral_zero] using hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdiff_tend (ε / 2) (half_pos hε)
  have hM_lt : ∫ t, ‖f t - trunc M t‖ ∂unitIntervalMeasure < ε / 2 := by
    have hnn : 0 ≤ ∫ t, ‖f t - trunc M t‖ ∂unitIntervalMeasure :=
      integral_nonneg fun _ ↦ norm_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hM M le_rfl
  let gL2 : MeasureTheory.Lp 𝕜 2 unitIntervalMeasure := (htrunc_memLp M).toLp (trunc M)
  have hsum_sq : Summable fun m : ℕ ↦ ‖⟪rademacherL2 𝕜 m, gL2⟫_𝕜‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ by positivity) fun _ ↦
      (orthonormal_rademacherL2 𝕜).sum_inner_products_le (x := gL2)
  have hgL2_tend : Tendsto (fun m : ℕ ↦ ‖⟪rademacherL2 𝕜 m, gL2⟫_𝕜‖) atTop (𝓝 0) := by
    have ht := hsum_sq.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := ht (δ ^ 2) (sq_pos_of_pos hδ)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hlt := hN m hm
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hlt
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hlt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgL2_tend (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_zero_right]
  have hinter_eq : ⟪rademacherL2 𝕜 m, gL2⟫_𝕜 =
      ∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_rademacherFun 𝕜 2 m).coeFn_toLp, (htrunc_memLp M).coeFn_toLp]
      with t htm htg
    dsimp only [rademacherL2, gL2]
    rw [htm, htg, RCLike.inner_apply, rademacherFun_real_cast m t, RCLike.conj_ofReal, mul_comm]
  have hint_m_f : Integrable (fun t ↦ rademacherFun 𝕜 m t * f t) unitIntervalMeasure :=
    hf_int.bdd_mul (measurable_rademacherFun 𝕜 m).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ norm_rademacherFun_le_one m t)
  have hint_m_t : Integrable (fun t ↦ rademacherFun 𝕜 m t * trunc M t) unitIntervalMeasure :=
    ((htrunc_memLp M).integrable one_le_two).bdd_mul
      (measurable_rademacherFun 𝕜 m).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ norm_rademacherFun_le_one m t)
  have hdiff_bound : ‖(∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure) -
      ∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure‖ ≤
      ∫ t, ‖f t - trunc M t‖ ∂unitIntervalMeasure := by
    rw [← integral_sub hint_m_f hint_m_t]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf_int.sub ((htrunc_memLp M).integrable one_le_two)).norm
      (Eventually.of_forall fun t ↦ ?_))
    dsimp only
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_rademacherFun_le_one m t)
  have h1 : ‖∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure‖ < ε / 2 := by
    rw [← hinter_eq]
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN m hm
  have h2 : ‖(∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure) -
      ∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure‖ < ε / 2 :=
    hdiff_bound.trans_lt hM_lt
  calc
    ‖∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure‖
      = ‖((∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure) -
          ∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure) +
          ∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure‖ := by ring_nf
    _ ≤ ‖(∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure) -
          ∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure‖ +
          ‖∫ t, rademacherFun 𝕜 m t * trunc M t ∂unitIntervalMeasure‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := by ring

private lemma isWeakNull_rademacherL1 (𝕜 : Type*) [RCLike 𝕜] :
    IsWeakNull 𝕜 (rademacherL1 𝕜) := by
  rw [isWeakNull_iff_forall_eval]
  intro Λ
  let φ : MeasureTheory.Lp 𝕜 ∞ unitIntervalMeasure :=
    (MeasureTheory.Lp.dualOneEquiv 𝕜 unitIntervalMeasure).symm Λ
  have hφ_mem : MemLp (φ : ℝ → 𝕜) 1 unitIntervalMeasure :=
    (MeasureTheory.Lp.memLp φ).mono_exponent le_top
  let φ₁ : MeasureTheory.Lp 𝕜 1 unitIntervalMeasure := hφ_mem.toLp φ
  have hΛ_eq (m : ℕ) : Λ (rademacherL1 𝕜 m) =
      ∫ t, rademacherFun 𝕜 m t * φ₁ t ∂unitIntervalMeasure := by
    rw [← MeasureTheory.Lp.integral_dualOneEquiv_symm_mul (𝕜 := 𝕜) Λ (rademacherL1 𝕜 m)]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_rademacherFun 𝕜 1 m).coeFn_toLp, hφ_mem.coeFn_toLp] with t htm htφ
    change φ t * rademacherL1 𝕜 m t = _
    rw [show rademacherL1 𝕜 m t = ((memLp_rademacherFun 𝕜 1 m).toLp (rademacherFun 𝕜 m)) t
      from rfl, htm, htφ, mul_comm]
  simp_rw [hΛ_eq]
  exact tendsto_integral_rademacher_mul φ₁

private lemma exists_blockIdx (t : LambdaIndex) (n : ℕ) : ∃ j : ℕ, n < t.1 (j + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (t.2.1.id_le (n + 1))⟩

private def blockIdx (t : LambdaIndex) (n : ℕ) : ℕ :=
  Nat.find (exists_blockIdx t n)

private lemma blockIdx_spec (t : LambdaIndex) (n : ℕ) :
    t.1 (blockIdx t n) ≤ n ∧ n < t.1 (blockIdx t n + 1) := by
  have hspec : n < t.1 (blockIdx t n + 1) := Nat.find_spec (exists_blockIdx t n)
  refine ⟨?_, hspec⟩
  by_cases hj : blockIdx t n = 0
  · rw [hj, t.2.2]; exact Nat.zero_le n
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hk]
    have hmin := Nat.find_min (exists_blockIdx t n)
      (by change k < blockIdx t n; rw [hk]; exact Nat.lt_succ_self k)
    exact not_lt.mp hmin

private lemma blockIdx_eq_of_mem {t : LambdaIndex} {n m : ℕ} (hm1 : t.1 m ≤ n)
    (hm2 : n < t.1 (m + 1)) : blockIdx t n = m := by
  obtain ⟨h1, h2⟩ := blockIdx_spec t n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : t.1 (blockIdx t n + 1) ≤ t.1 m := t.2.1.monotone hlt; omega
  · have hle : t.1 (m + 1) ≤ t.1 (blockIdx t n) := t.2.1.monotone hlt; omega

private lemma tendsto_blockIdx (t : LambdaIndex) : Tendsto (blockIdx t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨t.1 M, fun n hn ↦ ?_⟩
  have hlt : t.1 M < t.1 (blockIdx t n + 1) := hn.trans_lt (blockIdx_spec t n).2
  have hm : M < blockIdx t n + 1 := t.2.1.lt_iff_lt.mp hlt
  omega

private def rademacherDual (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    StrongDual 𝕜 (MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) :=
  MeasureTheory.Lp.toDual 𝕜 unitIntervalMeasure ∞ 1 (rademacherLInfty 𝕜 m)

private lemma rademacherDual_norm (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) :
    ‖rademacherDual 𝕜 m‖ ≤ 1 := by
  have h := norm_rademacherLp_le_one 𝕜 ∞ m
  change ‖rademacherLInfty 𝕜 m‖ ≤ 1 at h
  simpa [rademacherDual, LinearIsometry.norm_map] using h

private lemma rademacherDual_apply (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)
    (f : MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) :
    rademacherDual 𝕜 m f = ∫ t, rademacherFun 𝕜 m t * f t ∂unitIntervalMeasure := by
  dsimp [rademacherDual, rademacherLInfty]
  rw [MeasureTheory.Lp.toDual_apply]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_rademacherFun 𝕜 ∞ m).coeFn_toLp] with t htm
  rw [htm]

private lemma summable_rademacherDual (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (x : lp (fun _ : LambdaIndex ↦ MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) 1) :
    Summable fun t : LambdaIndex ↦ rademacherDual 𝕜 (blockIdx t n) (x t) := by
  refine (lp.hasSum_norm_one x).summable.of_norm_bounded fun t ↦ ?_
  exact ((rademacherDual 𝕜 _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (rademacherDual_norm 𝕜 _) (norm_nonneg _)).trans_eq (one_mul _))

private lemma rademacherBlockDual_bound (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (x : lp (fun _ : LambdaIndex ↦ MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) 1) :
    ‖∑' t : LambdaIndex, rademacherDual 𝕜 (blockIdx t n) (x t)‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, ← (lp.hasSum_norm_one x).tsum_eq]
  have hsumm := (summable_rademacherDual 𝕜 n x).norm
  refine (norm_tsum_le_tsum_norm hsumm).trans (hsumm.tsum_le_tsum (fun t ↦ ?_)
    (lp.hasSum_norm_one x).summable)
  exact ((rademacherDual 𝕜 _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (rademacherDual_norm 𝕜 _) (norm_nonneg _)).trans_eq (one_mul _))

private def rademacherBlockDual (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    StrongDual 𝕜 (lp (fun _ : LambdaIndex ↦ MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) 1) :=
  let gLM : lp (fun _ : LambdaIndex ↦ MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) 1 →ₗ[𝕜] 𝕜 :=
    { toFun := fun x ↦ ∑' t : LambdaIndex, rademacherDual 𝕜 (blockIdx t n) (x t)
      map_add' := fun x₁ x₂ ↦ by
        have hadd : (fun t : LambdaIndex ↦ rademacherDual 𝕜 (blockIdx t n) ((x₁ + x₂) t)) =
            fun t ↦ rademacherDual 𝕜 (blockIdx t n) (x₁ t) +
              rademacherDual 𝕜 (blockIdx t n) (x₂ t) := by
          ext t; simp [map_add]
        rw [hadd, (summable_rademacherDual 𝕜 n x₁).tsum_add (summable_rademacherDual 𝕜 n x₂)]
      map_smul' := fun c x ↦ by
        have hsm : (fun t : LambdaIndex ↦ rademacherDual 𝕜 (blockIdx t n) ((c • x) t)) =
            fun t ↦ c • rademacherDual 𝕜 (blockIdx t n) (x t) := by
          ext t; simp [lp.coeFn_smul, map_smul]
        rw [hsm, (summable_rademacherDual 𝕜 n x).tsum_const_smul c, RingHom.id_apply,
          smul_eq_mul] }
  gLM.mkContinuous 1 (rademacherBlockDual_bound 𝕜 n)

private lemma rademacherBlockDual_apply (𝕜 : Type*) [RCLike 𝕜] (n : ℕ)
    (x : lp (fun _ : LambdaIndex ↦ MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) 1) :
    rademacherBlockDual 𝕜 n x = ∑' t : LambdaIndex, rademacherDual 𝕜 (blockIdx t n) (x t) := rfl

private lemma rademacherBlockDual_norm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖rademacherBlockDual 𝕜 n‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (rademacherBlockDual_bound 𝕜 n)

private lemma tendsto_finset_sum_zero {α 𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (F : Finset α) (u : α → ℕ → 𝕜) (hu : ∀ a ∈ F, Tendsto (u a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ F, u a n) atTop (𝓝 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [zero_add] using (hu a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))

private lemma isWeakStarNull_rademacherBlockDual (𝕜 : Type*) [RCLike 𝕜] :
    IsWeakStarNull 𝕜 (rademacherBlockDual 𝕜) := by
  rw [isWeakStarNull_iff_forall_eval]
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := (Metric.tendsto_nhds.mp (lp.hasSum_norm_one x) (ε / 2) (half_pos hε)).exists
  have hF_tail : ∑' t : { t : LambdaIndex // t ∉ F }, ‖x t‖ < ε / 2 := by
    have hsub := (lp.hasSum_norm_one x).summable.sum_add_tsum_subtype_compl F
    have hle : ∑ t ∈ F, ‖x t‖ ≤ ‖x‖ := (lp.hasSum_norm_one x).tsum_eq ▸
      (lp.hasSum_norm_one x).summable.sum_le_tsum F fun _ _ ↦ norm_nonneg _
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hF
    linarith [(lp.hasSum_norm_one x).tsum_eq]
  have hfin_tend : Tendsto (fun n ↦ ∑ t ∈ F, rademacherDual 𝕜 (blockIdx t n) (x t))
      atTop (𝓝 0) :=
    tendsto_finset_sum_zero F (fun a n ↦ rademacherDual 𝕜 (blockIdx a n) (x a)) fun a _ ↦ by
      have ht_tend : Tendsto (fun m ↦ rademacherDual 𝕜 m (x a)) atTop (𝓝 0) := by
        simp_rw [rademacherDual_apply]; exact tendsto_integral_rademacher_mul (x a)
      exact ht_tend.comp (tendsto_blockIdx a)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right, rademacherBlockDual_apply]
  have hsumm := summable_rademacherDual 𝕜 n x
  have hsplit : ∑' t : LambdaIndex, rademacherDual 𝕜 (blockIdx t n) (x t) =
      (∑ t ∈ F, rademacherDual 𝕜 (blockIdx t n) (x t)) +
        ∑' t : { t : LambdaIndex // t ∉ F }, rademacherDual 𝕜 (blockIdx t.1 n) (x t.1) :=
    (hsumm.sum_add_tsum_subtype_compl F).symm
  have htail_norm :
      ‖∑' t : { t : LambdaIndex // t ∉ F }, rademacherDual 𝕜 (blockIdx t.1 n) (x t.1)‖ ≤
      ∑' t : { t : LambdaIndex // t ∉ F }, ‖x t.1‖ := by
    have hsumm_c := hsumm.norm.subtype (fun t : LambdaIndex ↦ t ∉ F)
    refine (norm_tsum_le_tsum_norm hsumm_c).trans (hsumm_c.tsum_le_tsum (fun t ↦ ?_)
      ((lp.hasSum_norm_one x).summable.subtype (fun t : LambdaIndex ↦ t ∉ F)))
    exact ((rademacherDual 𝕜 _).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (rademacherDual_norm 𝕜 _) (norm_nonneg _)).trans_eq (one_mul _))
  have hfin_lt : ‖∑ t ∈ F, rademacherDual 𝕜 (blockIdx t n) (x t)‖ < ε / 2 := by
    simpa [dist_zero_right] using hN n hn
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add hfin_lt (htail_norm.trans_lt hF_tail)).trans_eq (add_halves ε))

private def lpSingleCLM {𝕜 α : Type*} {E : α → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [DecidableEq α] (i : α) :
    E i →L[𝕜] lp E 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ lp.single 1 i x
      map_add' := fun x y ↦ lp.single_add 1 i x y
      map_smul' := fun c x ↦ lp.single_smul 1 i c x }
    1 (fun x ↦ by change ‖lp.single 1 i x‖ ≤ 1 * ‖x‖; rw [one_mul, lp.norm_single (by norm_num)])

private lemma lpSingleCLM_apply {𝕜 α : Type*} {E : α → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [DecidableEq α]
    (i : α) (x : E i) (j : α) : (lpSingleCLM (𝕜 := 𝕜) i x) j = Pi.single i x j :=
  lp.single_apply 1 i x j

private lemma norm_lpSingleCLM {𝕜 α : Type*} {E : α → Type*} [RCLike 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [DecidableEq α]
    (i : α) (x : E i) : ‖lpSingleCLM (𝕜 := 𝕜) i x‖ = ‖x‖ :=
  lp.norm_single (by norm_num) i x

/-- Quantitative property `(K)` invariant of `ℓ₁(Λ, L₁[0, 1])`: `K₂(ℓ₁(Λ, L₁[0, 1])) = 1`. -/
theorem K2_lp_one_lambda_L1 {𝕜 : Type*} [RCLike 𝕜] :
    K2 𝕜 (lp (fun _ : LambdaIndex ↦
      MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) 1) = 1 := by
  classical
  refine le_antisymm K2_le_one ?_
  refine le_K2_of_witness (rademacherBlockDual_norm 𝕜) (isWeakStarNull_rademacherBlockDual 𝕜)
    fun hStar hhStar ↦ ?_
  have hhStar_norm : ∀ m, ‖hStar m‖ ≤ 1 := hhStar.norm_le (rademacherBlockDual_norm 𝕜)
  rw [convexBlockSubseq_iff] at hhStar
  rcases hhStar with ⟨k₀, w, hk₀_zero, hk₀_strict, _, hw1, hhStar_eq⟩
  let t₀ : LambdaIndex := ⟨k₀, hk₀_strict, hk₀_zero⟩
  let singleCLM := lpSingleCLM (𝕜 := 𝕜) (E := fun _ : LambdaIndex ↦
    MeasureTheory.Lp 𝕜 1 unitIntervalMeasure) t₀
  let hSeq := fun m ↦ singleCLM (rademacherL1 𝕜 m)
  have hhSeq_norm (m : ℕ) : ‖hSeq m‖ ≤ 1 := by
    dsimp only [hSeq]
    rw [norm_lpSingleCLM]
    exact norm_rademacherLp_le_one 𝕜 1 m
  have hhSeq_null : IsWeakNull 𝕜 hSeq := (isWeakNull_rademacherL1 𝕜).map_clm singleCLM
  have heval_hStar (m : ℕ) : hStar m (hSeq m) = 1 := by
    rw [hhStar_eq m, sum_apply]
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico (k₀ m) (k₀ (m + 1))) :
        ((w m j : 𝕜) • rademacherBlockDual 𝕜 j) (hSeq m) = (w m j : 𝕜) := by
      rw [smul_apply, smul_eq_mul]
      have hg_eval : rademacherBlockDual 𝕜 j (hSeq m) = 1 := by
        rw [rademacherBlockDual_apply]
        have hsing (t : LambdaIndex) :
            rademacherDual 𝕜 (blockIdx t j) (hSeq m t) =
              if t = t₀ then rademacherDual 𝕜 (blockIdx t₀ j) (rademacherL1 𝕜 m) else 0 := by
          dsimp only [hSeq]
          rw [lpSingleCLM_apply, Pi.single_apply]
          split_ifs with ht <;> [subst ht; exact map_zero _]
          rfl
        simp_rw [hsing, tsum_ite_eq]
        rw [Finset.mem_Ico] at hj
        rw [blockIdx_eq_of_mem hj.1 hj.2, rademacherDual_apply]
        have hae : (fun t ↦ rademacherFun 𝕜 m t * rademacherL1 𝕜 m t) =ᵐ[unitIntervalMeasure]
            fun t ↦ rademacherFun 𝕜 m t * rademacherFun 𝕜 m t :=
          ((memLp_rademacherFun 𝕜 1 m).coeFn_toLp).mono fun t ht ↦ by
            dsimp only; dsimp only [rademacherL1]; rw [ht]
        rw [integral_congr_ae hae, integral_rademacher_mul_self]
      rw [hg_eval, mul_one]
    rw [Finset.sum_congr rfl hterm, ← map_sum, hw1 m, map_one]
  have hlim : Filter.limsup (fun m ↦ ‖hStar m (hSeq m)‖) atTop = 1 := by
    simp_rw [heval_hStar, norm_one]; exact Filter.limsup_const 1
  exact hlim.ge.trans (le_beta_of_witness hhStar_norm hhSeq_norm hhSeq_null)

/-- Quantitative property `(K)` invariant of `ℓ₁(ℝ, L₁[0, 1])`: `K₂(ℓ₁(ℝ, L₁[0, 1])) = 1`. -/
theorem K2_lp_one_real_L1 {𝕜 : Type*} [RCLike 𝕜] :
    K2 𝕜 (lp (fun _ : ℝ ↦
      MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) 1) = 1 := by
  obtain ⟨e⟩ := nonempty_lambdaIndex_equiv_real
  let E := MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (0 : ℝ) 1))
  let hmem (x : lp (fun _ : LambdaIndex ↦ E) 1) : Memℓp (fun r : ℝ ↦ x (e.symm r)) 1 :=
    memℓp_gen <| by
      simpa only [ENNReal.toReal_one, Real.rpow_one, Function.comp_def] using
        (e.symm.summable_iff).mpr (lp.hasSum_norm_one x).summable
  let hmemInv (y : lp (fun _ : ℝ ↦ E) 1) : Memℓp (fun t : LambdaIndex ↦ y (e t)) 1 :=
    memℓp_gen <| by
      simpa only [ENNReal.toReal_one, Real.rpow_one, Function.comp_def] using
        (e.summable_iff).mpr (lp.hasSum_norm_one y).summable
  let equivLp : lp (fun _ : LambdaIndex ↦ E) 1 ≃ₗᵢ[𝕜] lp (fun _ : ℝ ↦ E) 1 :=
    { toFun := fun x ↦ ⟨fun r ↦ x (e.symm r), hmem x⟩
      invFun := fun y ↦ ⟨fun t ↦ y (e t), hmemInv y⟩
      left_inv := fun x ↦ lp.ext (funext fun t ↦ by simp)
      right_inv := fun y ↦ lp.ext (funext fun r ↦ by simp)
      map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ rfl)
      norm_map' := fun x ↦ by
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
        simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
        exact e.symm.tsum_eq (fun t ↦ ‖x t‖) }
  exact (K2_congr equivLp).symm.trans K2_lp_one_lambda_L1

end ExampleB

end Papers.arxiv_2102_00857
