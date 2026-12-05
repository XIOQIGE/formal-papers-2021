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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2102_00857.Grothendieck
public import Papers.arxiv_2102_00857.PropertyMuS
public import Papers.arxiv_2102_00857.ReflexivityQuant

import PaperLib.Analysis.LocallyConvex.MackeyTopology
import PaperLib.Analysis.Noncompactness.Weak
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Main Quantitative Chains, TFAE Equivalences, and Structural Corollaries

Collects the headline implications, quantitative chains, and structural corollaries from
Sections 1, 2, 3, 4, and 5 of Chen, Kania, and Ruan (`arXiv:2102.00857`):
1. The quantitative `ℓ₁`-exclusion chain `K₁(X) ≤ G(X) ≤ R(X*) ≤ 8 K₂(X)` (`main.tex:133, 549`).
2. Implications `(★)` (`reflexive_implies_isGrothendieck_and_hasPropertyK`, `main.tex:121-124`)
   and the Avilés–Rodríguez equivalence `(★★)` when `ℓ₁ ⊈ X`
   (`tfae_reflexive_isGrothendieck_hasPropertyK_of_not_embedsIso_l1`, `main.tex:129-132`).
3. Implications `(★★★)` (`hasPropertyMuS_of_hasBanachSaksProperty_strongDual`,
   `hasPropertyK_of_hasPropertyMuS`) and Rodríguez's reflexive equivalence `[Ro, Prop. 2.2]`
   (`hasBanachSaksProperty_strongDual_iff_hasPropertyMuS_of_reflexive`, `main.tex:142-148`).
4. Combined Angosto–Cascales / Theorem 4.8 chain on `B_X`
   (`weakClusterNoncompactness_le_weakNoncompactness_le_gammaQuant_le_two_mul_RQuant_closedBall`,
   `main.tex:186, 451`).
5. Metrizability of `(B_{X*}, μ(X*, X))` implies property `(K)` (`main.tex:188`), and the
   Banach–Saks / Erdős–Magidor / relative weak compactness corollaries (`main.tex:135-138`).

## Source correspondence
- `main.tex:121-124` (`(★)`): `reflexive_implies_isGrothendieck_and_hasPropertyK`.
- `main.tex:129-133` (`(★★)`):
  `K1_le_GQuant_le_RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1`,
  `tfae_reflexive_isGrothendieck_hasPropertyK_of_not_embedsIso_l1`.
- `main.tex:135-138` (`[LART]`, `[NW]`): `isCompact_closure_toWeakSpace_of_isBanachSaksSet`,
  `surjective_inclusionInDoubleDual_of_hasBanachSaksProperty`,
  `hasBanachSaksProperty_iff_forall_subseq_cesaro`.
- `main.tex:142-148` (`(★★★)`, `[Ro, Prop. 2.2]`):
  `hasPropertyMuS_of_hasBanachSaksProperty_strongDual`, `hasPropertyK_of_hasPropertyMuS`,
  `hasBanachSaksProperty_strongDual_iff_hasPropertyMuS_of_reflexive`.
- `main.tex:186, 451`:
  `weakClusterNoncompactness_le_weakNoncompactness_le_gammaQuant_le_two_mul_RQuant_closedBall`.
- `main.tex:188`: `hasPropertyK_of_firstCountable_mackey_closedBall`,
  `hasPropertyK_of_metrizable_mackey_closedBall`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section MainChainsAndTFAE

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Main `ℓ₁`-exclusion quantitative chain**: if a Banach space `X` over `ℝ` or `ℂ` contains
no subspace isomorphic to `ℓ₁`, then `K₁(X) ≤ G(X) ≤ R(X*) ≤ 8 K₂(X)`. -/
theorem K1_le_GQuant_le_RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1
    [CompleteSpace X] (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X) :
    K1 𝕜 X ≤ GQuant 𝕜 X ∧ GQuant 𝕜 X ≤ RQuant 𝕜 (StrongDual 𝕜 X) ∧
      RQuant 𝕜 (StrongDual 𝕜 X) ≤ 8 * K2 𝕜 X :=
  ⟨K1_le_GQuant_and_GQuant_le_RQuant_strongDual.1,
    K1_le_GQuant_and_GQuant_le_RQuant_strongDual.2,
    RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1 hno⟩

/-- Reflexive spaces are Grothendieck spaces, and Grothendieck spaces have property `(K)`. -/
theorem reflexive_implies_isGrothendieck_and_hasPropertyK :
    (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
      NormedSpace.IsGrothendieck 𝕜 X) ∧
    (NormedSpace.IsGrothendieck 𝕜 X → HasPropertyK 𝕜 X) :=
  ⟨NormedSpace.isGrothendieck_of_surjective_inclusionInDoubleDual, hasPropertyK_of_isGrothendieck⟩

/-- **Avilés–Rodríguez equivalence**: if a Banach space `X` over `ℝ` or `ℂ` contains no subspace
isomorphic to `ℓ₁`, then reflexivity, the Grothendieck property, and property `(K)` are
equivalent. -/
theorem tfae_reflexive_isGrothendieck_hasPropertyK_of_not_embedsIso_l1 [CompleteSpace X]
    (hno : ¬ EmbedsIso 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) X) :
    List.TFAE [
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X),
      NormedSpace.IsGrothendieck 𝕜 X,
      HasPropertyK 𝕜 X
    ] := by
  tfae_have 1 → 2 := NormedSpace.isGrothendieck_of_surjective_inclusionInDoubleDual
  tfae_have 2 → 3 := hasPropertyK_of_isGrothendieck
  tfae_have 3 → 1 := by
    intro hK
    have hK2 : K2 𝕜 X = 0 := hasPropertyK_iff_K2_eq_zero.mp hK
    have hRle : RQuant 𝕜 (StrongDual 𝕜 X) ≤ 0 := by
      have h1 := RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1 hno
      rwa [hK2, mul_zero] at h1
    have hReq : RQuant 𝕜 (StrongDual 𝕜 X) = 0 := le_antisymm hRle RQuant_nonneg
    exact TauCeti.surjective_inclusionInDoubleDual_strongDual_iff.mp
      (surjective_inclusionInDoubleDual_iff_RQuant_eq_zero.mpr hReq)
  tfae_finish

/-- If `X*` has the Banach–Saks property, then `X` has property `(μ^s)`. -/
theorem hasPropertyMuS_of_hasBanachSaksProperty_strongDual [CompleteSpace X]
    (hBS : NormedSpace.HasBanachSaksProperty (StrongDual 𝕜 X)) :
    HasPropertyMuS 𝕜 X := by
  have hbs0 : bsQuant 𝕜 (StrongDual 𝕜 X) = 0 := bsQuant_eq_zero_iff_hasBanachSaksProperty.mpr hBS
  have hle : muSQuant 𝕜 X ≤ 0 :=
    K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual.2.trans_eq hbs0
  exact hasPropertyMuS_iff_muSQuant_eq_zero.mpr (le_antisymm hle muSQuant_nonneg)

/-- Property `(μ^s)` implies property `(K)`. -/
theorem hasPropertyK_of_hasPropertyMuS [CompleteSpace X] (hμ : HasPropertyMuS 𝕜 X) :
    HasPropertyK 𝕜 X := by
  have hμ0 : muSQuant 𝕜 X = 0 := hasPropertyMuS_iff_muSQuant_eq_zero.mp hμ
  have hle : (1 / 3 : ℝ) * K1 𝕜 X ≤ 0 :=
    K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual.1.trans_eq hμ0
  exact hasPropertyK_iff_K1_eq_zero.mpr (le_antisymm (by linarith) K1_nonneg)

/-- **Rodríguez's reflexive equivalence**: if `X` is reflexive, then `X*` has the Banach–Saks
property if and only if `X` has property `(μ^s)`. -/
theorem hasBanachSaksProperty_strongDual_iff_hasPropertyMuS_of_reflexive
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) :
    NormedSpace.HasBanachSaksProperty (StrongDual 𝕜 X) ↔ HasPropertyMuS 𝕜 X := by
  have : CompleteSpace X := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hrefl
  constructor
  · exact hasPropertyMuS_of_hasBanachSaksProperty_strongDual
  · intro hμ
    have hμ0 : muSQuant 𝕜 X = 0 := hasPropertyMuS_iff_muSQuant_eq_zero.mp hμ
    have hle : bsQuant 𝕜 (StrongDual 𝕜 X) ≤ 0 := by
      have h1 := (muSQuant_le_bsQuant_strongDual_and_le_four_mul_of_reflexive hrefl).2
      rwa [hμ0, mul_zero] at h1
    exact bsQuant_eq_zero_iff_hasBanachSaksProperty.mp (le_antisymm hle bsQuant_nonneg)

/-- **Combined weak noncompactness / reflexivity chain on `B_X`**:
`wck_X(B_X) ≤ wk_X(B_X) ≤ γ_X(B_X) ≤ 2 wck_X(B_X) ≤ 2 R(X)`. -/
theorem weakClusterNoncompactness_le_weakNoncompactness_le_gammaQuant_le_two_mul_RQuant_closedBall
    [CompleteSpace X] :
    NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ≤
        NormedSpace.weakNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ∧
      NormedSpace.weakNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ≤
        gammaQuant 𝕜 X (Metric.closedBall (0 : X) 1) ∧
      gammaQuant 𝕜 X (Metric.closedBall (0 : X) 1) ≤
        2 * NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ∧
      2 * NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) ≤
        2 * RQuant 𝕜 X := by
  obtain ⟨h1, h2, h3⟩ := angosto_cascales_inequalities (𝕜 := 𝕜) (A := Metric.closedBall (0 : X) 1)
    isBounded_closedBall
  exact ⟨h1, h2, h3, mul_le_mul_of_nonneg_left weakClusterNoncompactness_closedBall_le_RQuant
    zero_le_two⟩

end MainChainsAndTFAE

section MackeyMetrizabilityAndBanachSaksCorollaries

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_convex_block_mem_of_mem_convexHull_tail {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {u : ℕ → E} {m : ℕ} {y : E} (hy : y ∈ convexHull ℝ (u '' Set.Ici m)) :
    ∃ K > m, ∃ w : ℕ → ℝ,
      (∀ i ∈ Finset.Ico m K, 0 ≤ w i) ∧
      (∑ i ∈ Finset.Ico m K, w i = 1) ∧
      y = ∑ i ∈ Finset.Ico m K, w i • u i := by
  classical
  let T : Set E := { z : E | ∃ K > m, ∃ w : ℕ → ℝ,
    (∀ i ∈ Finset.Ico m K, 0 ≤ w i) ∧ (∑ i ∈ Finset.Ico m K, w i = 1) ∧
      z = ∑ i ∈ Finset.Ico m K, w i • u i }
  have hsub : u '' Set.Ici m ⊆ T := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨i + 1, Nat.lt_succ_of_le hi, fun j ↦ if j = i then 1 else 0,
      fun j _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · simp [Finset.mem_Ico.mpr ⟨hi, Nat.lt_succ_self i⟩]
    · simp [Finset.mem_Ico.mpr ⟨hi, Nat.lt_succ_self i⟩]
  have hconv : Convex ℝ T := by
    rintro y₁ ⟨K₁, hK₁, w₁, hw₁0, hw₁1, rfl⟩ y₂ ⟨K₂, hK₂, w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
    let K := max K₁ K₂
    let w : ℕ → ℝ := fun i ↦
      a * (if i < K₁ then w₁ i else 0) + b * (if i < K₂ then w₂ i else 0)
    refine ⟨K, lt_of_lt_of_le hK₁ (le_max_left _ _), w, fun i hi ↦ ?_, ?_, ?_⟩
    · dsimp only [w]
      have him : m ≤ i := (Finset.mem_Ico.mp hi).1
      refine add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_) <;> split_ifs with hlt
      · exact hw₁0 i (Finset.mem_Ico.mpr ⟨him, hlt⟩)
      · exact le_rfl
      · exact hw₂0 i (Finset.mem_Ico.mpr ⟨him, hlt⟩)
      · exact le_rfl
    · have hs1 : ∑ i ∈ Finset.Ico m K, (if i < K₁ then w₁ i else 0) = 1 := by
        rw [← Finset.sum_filter]
        have hflt : Finset.filter (fun i ↦ i < K₁) (Finset.Ico m K) = Finset.Ico m K₁ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le (le_max_left _ _)⟩, h2⟩⟩
        rw [hflt, hw₁1]
      have hs2 : ∑ i ∈ Finset.Ico m K, (if i < K₂ then w₂ i else 0) = 1 := by
        rw [← Finset.sum_filter]
        have hflt : Finset.filter (fun i ↦ i < K₂) (Finset.Ico m K) = Finset.Ico m K₂ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le (le_max_right _ _)⟩, h2⟩⟩
        rw [hflt, hw₂1]
      simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, mul_one, hab]
    · have hv1 : ∑ i ∈ Finset.Ico m K, (if i < K₁ then w₁ i else 0) • u i =
          ∑ i ∈ Finset.Ico m K₁, w₁ i • u i := by
        have hite : ∀ i, (if i < K₁ then w₁ i else 0) • u i =
            if i < K₁ then w₁ i • u i else 0 := fun i ↦ by split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter]
        have hflt : Finset.filter (fun i ↦ i < K₁) (Finset.Ico m K) = Finset.Ico m K₁ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le (le_max_left _ _)⟩, h2⟩⟩
        rw [hflt]
      have hv2 : ∑ i ∈ Finset.Ico m K, (if i < K₂ then w₂ i else 0) • u i =
          ∑ i ∈ Finset.Ico m K₂, w₂ i • u i := by
        have hite : ∀ i, (if i < K₂ then w₂ i else 0) • u i =
            if i < K₂ then w₂ i • u i else 0 := fun i ↦ by split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter]
        have hflt : Finset.filter (fun i ↦ i < K₂) (Finset.Ico m K) = Finset.Ico m K₂ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
            fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le (le_max_right _ _)⟩, h2⟩⟩
        rw [hflt]
      symm
      dsimp only [w]
      simp_rw [add_smul]
      rw [Finset.sum_add_distrib]
      simp_rw [mul_smul, ← Finset.smul_sum]
      rw [hv1, hv2]
  exact convexHull_min hsub hconv hy

/-- If `(B_{X*}, μ(X*, X))` is first-countable, then `X` has property `(K)`. -/
theorem hasPropertyK_of_firstCountable_mackey_closedBall [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X]
    [FirstCountableTopology
      (toMackeySpace (topDualPairing 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1)] :
    HasPropertyK 𝕜 X := by
  let B := topDualPairing 𝕜 X
  let B_M : Set (MackeySpace B) :=
    toMackeySpace B '' Metric.closedBall (0 : StrongDual 𝕜 X) 1
  let z₀ : B_M := ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero _⟩⟩
  obtain ⟨U, hU_anti⟩ := Filter.exists_antitone_basis (𝓝 z₀)
  refine ((propertyK_tfae (𝕜 := 𝕜) (X := X)).out 3 1).mp fun f hfw ↦ ?_
  obtain ⟨M, _, hf_bd⟩ := bounded_of_isWeakStarNull hfw
  let R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let u : ℕ → StrongDual 𝕜 X := fun n ↦ ((R⁻¹ : ℝ) : 𝕜) • f n
  have hu_bd (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp [u]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((hf_bd n).trans (le_max_left M 1))
      (by positivity)).trans_eq (inv_mul_cancel₀ hR_pos.ne')
  have hu_w : IsWeakStarNull 𝕜 u := hfw.smul ((R⁻¹ : ℝ) : 𝕜)
  have hstep (n m : ℕ) :
      ∃ K > m, ∃ w : ℕ → ℝ,
        (∀ i ∈ Finset.Ico m K, 0 ≤ w i) ∧ (∑ i ∈ Finset.Ico m K, w i = 1) ∧
        ∃ hy_ball : toMackeySpace B (∑ i ∈ Finset.Ico m K, (w i : 𝕜) • u i) ∈ B_M,
          (⟨toMackeySpace B (∑ i ∈ Finset.Ico m K, (w i : 𝕜) • u i), hy_ball⟩ : B_M) ∈ U n := by
    let C : Set (StrongDual 𝕜 X) := convexHull ℝ (u '' Set.Ici m)
    have hC_sub : C ⊆ Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
      refine convexHull_min ?_ (convex_closedBall 0 1)
      rintro _ ⟨i, _, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hu_bd i)
    have h0_cl_ws : (0 : StrongDual 𝕜 X) ∈
        StrongDual.toWeakDual ⁻¹' closure (StrongDual.toWeakDual '' C) := by
      rw [Set.mem_preimage, _root_.mem_closure_iff]
      intro V hV h0V
      have hnhds : V ∈ 𝓝 (StrongDual.toWeakDual (0 : StrongDual 𝕜 X)) := hV.mem_nhds h0V
      have htend :
          Tendsto (fun i ↦ StrongDual.toWeakDual (u i)) atTop (𝓝 (StrongDual.toWeakDual 0)) := by
        rw [isWeakStarNull_def, isWeakStarTendsto_def] at hu_w
        exact hu_w
      obtain ⟨N, hN⟩ := (htend.eventually hnhds).exists_forall_of_atTop
      exact ⟨StrongDual.toWeakDual (u (max m N)), hN _ (le_max_right m N), u (max m N),
        subset_convexHull ℝ _ ⟨max m N, le_max_left m N, rfl⟩, rfl⟩
    have h0_cl_m : (0 : StrongDual 𝕜 X) ∈
        toMackeySpace B ⁻¹' closure (toMackeySpace B '' C) := by
      rwa [← closure_weakStar_eq_closure_mackey_of_convex (convex_convexHull ℝ _)]
    have hU_mem : U n ∈ 𝓝 z₀ := hU_anti.mem n
    obtain ⟨V_M, hV_M_sub, hV_M_open, hz₀_VM⟩ := mem_nhds_iff.mp hU_mem
    obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp hV_M_open
    have h0W₀ : (0 : MackeySpace B) ∈ W₀ := by
      change (z₀ : MackeySpace B) ∈ W₀
      rw [← hW₀_eq] at hz₀_VM
      exact hz₀_VM
    rw [Set.mem_preimage, map_zero, _root_.mem_closure_iff] at h0_cl_m
    obtain ⟨_, hmemW₀, y, hyC, rfl⟩ := h0_cl_m W₀ hW₀_open h0W₀
    obtain ⟨K, hK, w, hw0, hw1, rfl⟩ := exists_convex_block_mem_of_mem_convexHull_tail hyC
    have hsum_eq : ∑ i ∈ Finset.Ico m K, w i • u i = ∑ i ∈ Finset.Ico m K, (w i : 𝕜) • u i :=
      Finset.sum_congr rfl fun i _ ↦ RCLike.real_smul_eq_coe_smul (w i) (u i)
    have hy_BM : toMackeySpace B (∑ i ∈ Finset.Ico m K, (w i : 𝕜) • u i) ∈ B_M :=
      ⟨∑ i ∈ Finset.Ico m K, (w i : 𝕜) • u i, hsum_eq ▸ hC_sub hyC, rfl⟩
    refine ⟨K, hK, w, hw0, hw1, hy_BM, hV_M_sub ?_⟩
    rw [← hW₀_eq, Set.mem_preimage]
    simpa only [← hsum_eq] using hmemW₀
  let k : ℕ → ℕ := Nat.rec 0 fun n prev ↦ Classical.choose (hstep n prev)
  have hk0 : k 0 = 0 := rfl
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hstep n (k n))).1
  let w : ℕ → ℕ → ℝ := fun n ↦ Classical.choose (Classical.choose_spec (hstep n (k n))).2
  have hw0 (n i : ℕ) (hi : i ∈ Finset.Ico (k n) (k (n + 1))) : 0 ≤ w n i :=
    (Classical.choose_spec (Classical.choose_spec (hstep n (k n))).2).1 i hi
  have hw1 (n : ℕ) : ∑ i ∈ Finset.Ico (k n) (k (n + 1)), w n i = 1 :=
    (Classical.choose_spec (Classical.choose_spec (hstep n (k n))).2).2.1
  let g₀ : ℕ → StrongDual 𝕜 X := fun n ↦
    ∑ i ∈ Finset.Ico (k n) (k (n + 1)), (w n i : 𝕜) • u i
  have hg₀_cbs : ConvexBlockSubseq 𝕜 u g₀ :=
    (convexBlockSubseq_iff 𝕜).mpr ⟨k, w, hk0, hk_strict, hw0, hw1, fun _ ↦ rfl⟩
  have hg₀_mem (n : ℕ) :
      ∃ hy : toMackeySpace B (g₀ n) ∈ B_M, (⟨toMackeySpace B (g₀ n), hy⟩ : B_M) ∈ U n :=
    (Classical.choose_spec (Classical.choose_spec (hstep n (k n))).2).2.2
  choose hg₀_BM hg₀_U using hg₀_mem
  have hg₀_tend_sub : Tendsto (fun n ↦ (⟨toMackeySpace B (g₀ n), hg₀_BM n⟩ : B_M))
      atTop (𝓝 z₀) := by
    rw [hU_anti.tendsto_right_iff]
    intro N _
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ hU_anti.antitone hn (hg₀_U n)⟩
  have hg₀_tend : Tendsto (fun n ↦ toMackeySpace B (g₀ n)) atTop (𝓝 0) :=
    (continuous_subtype_val.tendsto z₀).comp hg₀_tend_sub
  let g : ℕ → StrongDual 𝕜 X := fun n ↦ ((R : ℝ) : 𝕜) • g₀ n
  have hfg : ConvexBlockSubseq 𝕜 f g := by
    have hf_eq : f = fun n ↦ ((R : ℝ) : 𝕜) • u n := by
      ext n x
      simp only [u, smul_apply, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul]
      rw [mul_inv_cancel₀ hR_pos.ne', RCLike.ofReal_one, one_mul]
    rw [hf_eq]
    exact hg₀_cbs.smul ((R : ℝ) : 𝕜)
  refine ⟨g, hfg, ?_⟩
  have hsmul_tend : Tendsto (fun n ↦ ((R : ℝ) : 𝕜) • toMackeySpace B (g₀ n)) atTop
      (𝓝 (((R : ℝ) : 𝕜) • (0 : MackeySpace B))) :=
    (continuous_const_smul ((R : ℝ) : 𝕜)).tendsto 0 |>.comp hg₀_tend
  simpa only [g, map_smul, smul_zero] using hsmul_tend

/-- If `(B_{X*}, μ(X*, X))` is metrizable, then `X` has property `(K)`. -/
theorem hasPropertyK_of_metrizable_mackey_closedBall [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X]
    [TopologicalSpace.MetrizableSpace
      (toMackeySpace (topDualPairing 𝕜 X) '' Metric.closedBall (0 : StrongDual 𝕜 X) 1)] :
    HasPropertyK 𝕜 X :=
  hasPropertyK_of_firstCountable_mackey_closedBall

private lemma tendsto_cesaroMean_tail [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {y : ℕ → X} {l : X} (hlim : Tendsto (cesaroMean 𝕜 y) atTop (𝓝 l)) (N : ℕ) :
    Tendsto (cesaroMean 𝕜 (fun i ↦ y (i + N))) atTop (𝓝 l) := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have heq (m : ℕ) : cesaroMean 𝕜 (fun i ↦ y (i + N)) m =
      (((m : ℝ) + N + 1) / ((m : ℝ) + 1)) • cesaroMean 𝕜 y (m + N) -
        ((m : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range N, y i := by
    have hsplit : ∑ i ∈ Finset.range (m + 1), y (i + N) =
        (∑ i ∈ Finset.range (m + N + 1), y i) - ∑ i ∈ Finset.range N, y i := by
      have h1 : ∑ i ∈ Finset.range (m + N + 1), y i =
          (∑ i ∈ Finset.range N, y i) + ∑ i ∈ Finset.range (m + 1), y (i + N) := by
        rw [show m + N + 1 = N + (m + 1) by omega, Finset.sum_range_add]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
      exact eq_sub_of_add_eq' h1.symm
    simp only [cesaroMean_apply, ← RCLike.real_smul_eq_coe_smul, hsplit, smul_sub, smul_smul]
    congr 1
    · congr 1
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hmN1 : (m : ℝ) + N + 1 ≠ 0 := by positivity
      push_cast; field_simp [hm1, hmN1]
  have hr1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + N + 1) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have hform (m : ℕ) : ((m : ℝ) + N + 1) / ((m : ℝ) + 1) = 1 + (N : ℝ) / ((m : ℝ) + 1) := by
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]; ring
    simp_rw [hform]
    have ht : Tendsto (fun m : ℕ ↦ (N : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add ht
  have hr2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_shift : Tendsto (fun m : ℕ ↦ cesaroMean 𝕜 y (m + N)) atTop (𝓝 l) :=
    hlim.comp (Filter.tendsto_add_atTop_nat N)
  have htend : Tendsto (fun m : ℕ ↦
      (((m : ℝ) + N + 1) / ((m : ℝ) + 1)) • cesaroMean 𝕜 y (m + N) -
        ((m : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range N, y i) atTop
      (𝓝 ((1 : ℝ) • l - (0 : ℝ) • ∑ i ∈ Finset.range N, y i)) :=
    (hr1.smul hlim_shift).sub (hr2.smul tendsto_const_nhds)
  simpa only [one_smul, zero_smul, sub_zero] using htend.congr fun m ↦ (heq m).symm

/-- Every Banach–Saks set in a Banach space is relatively weakly compact. -/
theorem isCompact_closure_toWeakSpace_of_isBanachSaksSet [CompleteSpace X] {A : Set X}
    (hA : IsBanachSaksSet 𝕜 A) : IsCompact (closure (toWeakSpace 𝕜 X '' A)) := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  let : IsScalarTower ℝ 𝕜 X := .of_algebraMap_smul fun _ _ ↦ rfl
  refine ((tfae_isCompact_closure_toWeakSpace_drs (𝕜 := 𝕜) hA.1).out 2 1).mp fun x hxA ↦ ?_
  obtain ⟨y, hxy, l, hl⟩ := hA.2 x hxA
  rw [subseq_iff] at hxy
  rcases hxy with ⟨φ, hφ, rfl⟩
  have hpick (N : ℕ) : ∃ m : ℕ,
      ‖cesaroMean 𝕜 (fun i ↦ (x ∘ φ) (i + N)) m - l‖ < 1 / ((N : ℝ) + 1) := by
    have hlim := Metric.tendsto_atTop.mp (tendsto_cesaroMean_tail hl N)
      (1 / ((N : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := hlim
    exact ⟨m, by simpa [dist_eq_norm] using hm m le_rfl⟩
  choose m hm using hpick
  let z : ℕ → X := fun N ↦ cesaroMean 𝕜 (fun i ↦ (x ∘ φ) (i + N)) (m N)
  refine ⟨z, fun N ↦ ?_, l, ?_⟩
  · dsimp [z]
    rw [cesaroMean_apply, ← RCLike.real_smul_eq_coe_smul]
    have hsum1 : ∑ i ∈ Finset.range (m N + 1), ((m N : ℝ) + 1)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ (by positivity : ((m N : ℝ) + 1) ≠ 0)]
    have hz_eq : ((m N : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (m N + 1), (x ∘ φ) (i + N) =
        ∑ i ∈ Finset.range (m N + 1), ((m N : ℝ) + 1)⁻¹ • (x ∘ φ) (i + N) :=
      Finset.smul_sum
    simp_rw [Function.comp_apply] at hz_eq
    rw [hz_eq]
    refine (convex_convexHull ℝ (x '' Set.Ici N)).sum_mem (fun _ _ ↦ by positivity) hsum1
      fun i _ ↦ subset_convexHull ℝ _ ?_
    exact ⟨φ (i + N),
      Set.mem_Ici.mpr (le_trans (Nat.le_add_left N i) (hφ.id_le (i + N))), rfl⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ (hm N).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- Every Banach space with the Banach–Saks property is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_hasBanachSaksProperty [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] (hBS : NormedSpace.HasBanachSaksProperty X) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  have hset : IsBanachSaksSet 𝕜 (Metric.closedBall (0 : X) 1) :=
    bsQuant_eq_zero_iff_isBanachSaksSet.mp (bsQuant_eq_zero_iff_hasBanachSaksProperty.mpr hBS)
  have hcpt : IsCompact (closure (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1)) :=
    isCompact_closure_toWeakSpace_of_isBanachSaksSet hset
  have hwck0 : NormedSpace.weakClusterNoncompactness 𝕜 X (Metric.closedBall (0 : X) 1) = 0 :=
    (NormedSpace.weakClusterNoncompactness_eq_zero_iff isBounded_closedBall).mpr hcpt
  by_contra hnot
  linarith [NormedSpace.weakClusterNoncompactness_closedBall_eq_one_of_not_reflexive hnot]

/-- **Erdős–Magidor characterization of the Banach–Saks property**: a Banach space has the
Banach–Saks property iff every sequence in `B_X` admits a subsequence all of whose further
subsequences are Cesàro convergent. -/
theorem hasBanachSaksProperty_iff_forall_subseq_cesaro [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [CompleteSpace X] :
    NormedSpace.HasBanachSaksProperty X ↔
      ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) →
        ∃ y : ℕ → X, Subseq x y ∧
          ∀ z : ℕ → X, Subseq y z → ∃ l : X, Tendsto (cesaroMean 𝕜 z) atTop (𝓝 l) := by
  constructor
  · intro hBS x hx
    have hset : IsBanachSaksSet 𝕜 (Metric.closedBall (0 : X) 1) :=
      bsQuant_eq_zero_iff_isBanachSaksSet.mp (bsQuant_eq_zero_iff_hasBanachSaksProperty.mpr hBS)
    have hx_bd : Bornology.IsBounded (Set.range x) :=
      isBounded_closedBall.subset (range_subset_iff.mpr fun n ↦ mem_closedBall_zero_iff.mpr (hx n))
    obtain ⟨y, hxy, hall | hnone⟩ := erdos_magidor (𝕜 := 𝕜) hx_bd
    · exact ⟨y, hxy, hall⟩
    · exfalso
      obtain ⟨z, hyz, l, hl⟩ := hset.2 y fun n ↦ mem_closedBall_zero_iff.mpr (hxy.norm_le hx n)
      exact hnone z hyz ⟨l, hl⟩
  · intro h
    refine (bsQuant_eq_zero_iff_hasBanachSaksProperty (𝕜 := 𝕜)).mp (le_antisymm ?_ bsQuant_nonneg)
    refine bsQuant_le_of_forall fun x hx ↦ ?_
    obtain ⟨y, hxy, hy⟩ := h x hx
    refine ⟨y, hxy, fun z hyz ↦ ?_⟩
    obtain ⟨l, hl⟩ := hy z hyz
    have hz_bd : ∃ M : ℝ, ∀ n, ‖cesaroMean 𝕜 z n‖ ≤ M :=
      ⟨1, norm_cesaroMean_le z fun n ↦ (hxy.trans hyz).norm_le hx n⟩
    rw [cca_def]
    exact ((ca_eq_zero_iff_cauchySeq hz_bd).mpr hl.cauchySeq).le

end MackeyMetrizabilityAndBanachSaksCorollaries

end Papers.arxiv_2102_00857
