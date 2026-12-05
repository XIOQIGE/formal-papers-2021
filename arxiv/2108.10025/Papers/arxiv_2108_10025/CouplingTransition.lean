module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.CouplingTransitionBase

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Finite-Box Coupling and Two-Step Slab Transition Lemmas

This module proves the finite-box coupling and transition lemmas in Appendices A.2–A.5 and A.7
of Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- **Claim A.4** (`claim_tau_le_sStar_prob`): stopping height $\tau \le s^*$ for Case 1 holds with
  probability strictly greater than $(1 - \epsilon^* / 5)^2$.
- **Claim A.5** (`claim_translation_prob_case1_fixed`, `claim_translation_prob_case1`):
  conditional and fixed-anchor upward translation by height $s^*$ inside
  $B([-2 l^*, 2 l^*]^{d - 2} \times [-l^*, 3 l^*] \times [w_d, w_d + s^*])$ holds with
  probability $> (1 - \epsilon^* / 5)^2$.
- **Lemma A.2** (`prob_coupling_case1_strictTop`, `exists_delta_coupling_case1_strictTop`,
  `exists_delta_coupling_case1`): Case 1 strict-top and cluster coupling at probability
  $p - \delta$.
- **Lemma A.7** (`prob_coupling_case2_strictTop`, `exists_delta_coupling_case2_strictTop`,
  `exists_delta_coupling_case2`): Case 2 single-hop strict-top and cluster coupling at
  $p - \delta$.
- **Parametrized Lemma A.3** (`shift_coupling_pos`, `shift_coupling_neg`,
  `transition_of_coupling_strictTop_lt`, `transition_of_coupling_strictTop`,
  `transition_of_coupling`): symmetric $d - 2$-flip and five-case two-step slab transition lemma
  shared by Case 1 and Case 2.

## Main declarations

- `claim_tau_le_sStar_prob`: Claim A.4.
- `claim_translation_prob_case1_fixed`, `claim_translation_prob_case1`: Claim A.5.
- `exists_delta_coupling_case1_strictTop`, `exists_delta_coupling_case1`: Lemma A.2.
- `exists_delta_coupling_case2_strictTop`, `exists_delta_coupling_case2`: Lemma A.7.
- `transition_of_coupling_strictTop_lt`, `transition_of_coupling_strictTop`,
  `transition_of_coupling`: parametrized Lemma A.3.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{claim tau is less than S probability}`: `claim_tau_le_sStar_prob`.
- `\label{claim translation probability}`: `claim_translation_prob_case1_fixed`,
  `claim_translation_prob_case1`.
- `\label{lemma coupling case 1}`: `exists_delta_coupling_case1_strictTop`,
  `exists_delta_coupling_case1`.
- `\label{lemma coupling case 2}`: `exists_delta_coupling_case2_strictTop`,
  `exists_delta_coupling_case2`.
- `\label{lemma transition case 1}` and `\label{appendix Proof of lemma coupling case 2}`:
  `transition_of_coupling_strictTop`, `transition_of_coupling`.

## Formalization Notes

None (in Claim A.4 / Lemma A.7, `bccStrictTopCluster` and the $k$-cyclic maximum bound
$z_d > y_d + \max \beta \ge u_d$ ensure every prefix path remains strictly below the target height
$z_d$; in Claim A.5, the Case 1 ambient box is stated using the centered box
$B([-2 l^*, 2 l^*]^{d - 2} \times [-l^*, 3 l^*] \times [w_d, w_d + s^*])$ that directly covers
both subcases $\hat{S}_2$ and $\bar{S}_2$).
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 0. Shared Local Trial and Box Helpers -/

section SharedLocalHelpers

private lemma mul_bccSignInt_decide_neg_le_zero (a : ℤ) :
    a * bccSignInt (decide (0 ≤ -a)) ≤ 0 := by
  by_cases h : 0 ≤ -a
  · rw [decide_eq_true h, bccSignInt_true]; omega
  · rw [decide_eq_false h, bccSignInt_false]; omega

private lemma two_dvd_of_two_mul_dvd_int {k : ℕ} {z : ℤ} (h : (2 * k : ℤ) ∣ z) : (2 : ℤ) ∣ z :=
  dvd_trans ⟨(k : ℤ), by ring⟩ h

private lemma two_dvd_of_two_mul_dvd_nat {k n : ℕ} (h : 2 * k ∣ n) : (2 : ℤ) ∣ (n : ℤ) :=
  two_dvd_of_two_mul_dvd_int (by exact_mod_cast h)

private lemma measureReal_preimage_bccBondShift {d : ℕ} (p : unitInterval) (v : BCCVertex d)
    {A : Set (BCCBondConfig d)} (hA : MeasurableSet A) :
    ((bccGraph d).bondMeasure p).real (bccBondShift v ⁻¹' A) =
      ((bccGraph d).bondMeasure p).real A := by
  rw [← map_measureReal_apply (measurable_bccBondShift v) hA, map_bccBondShift_bondMeasure]

private lemma measureReal_preimage_bccBondIsoMap {d : ℕ} (p : unitInterval)
    (φ : bccGraph d ≃g bccGraph d) {A : Set (BCCBondConfig d)} (hA : MeasurableSet A) :
    ((bccGraph d).bondMeasure p).real (bccBondIsoMap φ ⁻¹' A) =
      ((bccGraph d).bondMeasure p).real A := by
  rw [← map_measureReal_apply (measurable_bccBondIsoMap φ) hA, map_bccBondIsoMap_bondMeasure]

private lemma measurableSet_allStrictTop_translate {d r : ℕ} (hd : 2 ≤ d)
    (blo bhi clo₁ chi₁ clo₂ chi₂ : ℤ) (y : BCCVertex d) :
    MeasurableSet {ω : BCCBondConfig d |
      ∀ z' ∈ bccTranslateSet (bccAxisBox d r blo bhi clo₂ chi₂) y,
        z' ∈ bccStrictTopCluster ω orientedBackbend
          (bccTranslateSet (bccAxisBox d r blo bhi clo₁ chi₁) y) {y}} := by
  let B₂ := bccTranslateSet (bccAxisBox d r blo bhi clo₂ chi₂) y
  let B₁ := bccTranslateSet (bccAxisBox d r blo bhi clo₁ chi₁) y
  have hfin : B₂.Finite := by
    dsimp only [B₂]; rw [bccTranslateSet_def]; exact (finite_bccAxisBox hd _ _ _ _ _).image _
  rw [show {ω : BCCBondConfig d | ∀ z' ∈ B₂, z' ∈ bccStrictTopCluster ω orientedBackbend B₁ {y}} =
      ⋂ z' ∈ B₂, {ω | z' ∈ bccStrictTopCluster ω orientedBackbend B₁ {y}} from by ext; simp]
  exact MeasurableSet.biInter hfin.countable fun z' _ ↦
    measurableSet_mem_bccStrictTopCluster orientedBackbend _ {y} z'

private lemma dependsOnEdges_allStrictTop_translate {d r : ℕ}
    (blo bhi clo₁ chi₁ clo₂ chi₂ : ℤ) (y : BCCVertex d) :
    DependsOnEdges
      (bccVertexEdges (bccTranslateSet (bccAxisBox d r blo bhi clo₁ chi₁) y))
      {ω : BCCBondConfig d |
        ∀ z' ∈ bccTranslateSet (bccAxisBox d r blo bhi clo₂ chi₂) y,
          z' ∈ bccStrictTopCluster ω orientedBackbend
            (bccTranslateSet (bccAxisBox d r blo bhi clo₁ chi₁) y) {y}} := by
  let B₂ := bccTranslateSet (bccAxisBox d r blo bhi clo₂ chi₂) y
  let B₁ := bccTranslateSet (bccAxisBox d r blo bhi clo₁ chi₁) y
  rw [show {ω : BCCBondConfig d | ∀ z' ∈ B₂, z' ∈ bccStrictTopCluster ω orientedBackbend B₁ {y}} =
      ⋂ z' ∈ B₂, {ω | z' ∈ bccStrictTopCluster ω orientedBackbend B₁ {y}} from by ext; simp]
  exact DependsOnEdges.iInter fun z' ↦ DependsOnEdges.iInter fun _ ↦
    dependsOnEdges_mem_bccStrictTopCluster orientedBackbend _ {y} z'

private lemma bccLInfDist_translate_axisBox_le {d r : ℕ} (R : ℕ) (hd : 2 ≤ d)
    {blo bhi chi : ℤ} {y u : BCCVertex d}
    (hchi : chi = (R : ℤ)) (hblo : -(R : ℤ) ≤ blo) (hbhi : bhi ≤ (R : ℤ)) (hr : r ≤ R)
    (hu : u ∈ bccTranslateSet (bccAxisBox d r blo bhi 0 chi) y) :
    bccLInfDist u y ≤ R := by
  rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff] at hu
  refine bccLInfDist_le_iff.mpr fun i ↦ ?_
  have hle : |u.1 i - y.1 i| ≤ (R : ℤ) := by
    rw [← BCCVertex.sub_val_apply]
    by_cases hi1 : i.1 < d - 2
    · have := hu.1 i hi1; omega
    · by_cases hi2 : i.1 < d - 1
      · have hieq : i = ⟨d - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have := hu.2.1 hd; rw [hieq, abs_le]; omega
      · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have := hu.2.2; rw [bccLastCoord_of_pos (by omega)] at this; rw [hieq, abs_le]; omega
  rw [abs_le] at hle; omega

private lemma exists_separated_side_subset {d mStar R nStar : ℕ} {β : BackbendSeq}
    {U : Finset (BCCVertex d)} {V₁ D₀ K : Set (BCCVertex d)} {ω : BCCBondConfig d}
    (hKU : K ⊆ (U : Set (BCCVertex d))) (hn : mStar * (4 * R + 1) ^ d ≤ nStar)
    (hω : nStar ≤ (bccBackbendCluster ω β V₁ D₀ ∩ K).ncard) :
    ∃ S ⊆ U, mStar ≤ S.card ∧ (∀ y ∈ S, y ∈ bccBackbendCluster ω β V₁ D₀) ∧
      ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → 2 * R + 1 ≤ bccLInfDist y₁ y₂ := by
  obtain ⟨S, hSU, hSm, hSK, hSsep⟩ := exists_separated_finset_of_ncard_le (R := 2 * R)
    (Set.inter_subset_right.trans hKU)
    (by simpa [show 2 * (2 * R) + 1 = 4 * R + 1 by ring] using hn) hω
  exact ⟨S, hSU, hSm, fun y hy ↦ (hSK y hy).1,
    fun y₁ hy₁ y₂ hy₂ hne ↦ by have := hSsep y₁ hy₁ y₂ hy₂ hne; omega⟩

private lemma image_sub_inter_translateSet {d : ℕ} (C K₀ : Set (BCCVertex d))
    (x : BCCVertex d) :
    (· - x) '' C ∩ K₀ = (· - x) '' (C ∩ bccTranslateSet K₀ x) := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_image, mem_bccTranslateSet_iff]
  exact ⟨by rintro ⟨⟨y, hy, rfl⟩, hu⟩; exact ⟨y, ⟨hy, hu⟩, rfl⟩,
    by rintro ⟨y, ⟨hy, hyK⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hyK⟩⟩

private def mkTwoCoordVertex {d : ℕ} (y : BCCVertex d) (zpen zht : ℤ)
    (hy_even : ∀ j : Fin d, (2 : ℤ) ∣ y.1 j) (hpen : (2 : ℤ) ∣ zpen)
    (hht : (2 : ℤ) ∣ zht) : BCCVertex d :=
  ⟨fun i ↦ if i.1 < d - 2 then y.1 i else if i.1 < d - 1 then zpen else zht,
    mem_bccSubgroup.mpr fun i j ↦ by
      have hev (k : Fin d) :
          (2 : ℤ) ∣ if k.1 < d - 2 then y.1 k else if k.1 < d - 1 then zpen else zht := by
        split_ifs; exacts [hy_even k, hpen, hht]
      have h1 := hev i; have h2 := hev j; omega⟩

private lemma mkTwoCoordVertex_lt {d : ℕ} (y : BCCVertex d) (zpen zht : ℤ)
    (hy : ∀ j, (2 : ℤ) ∣ y.1 j) (hp : (2 : ℤ) ∣ zpen) (hh : (2 : ℤ) ∣ zht)
    {i : Fin d} (hi : i.1 < d - 2) :
    (mkTwoCoordVertex y zpen zht hy hp hh).1 i = y.1 i := by simp [mkTwoCoordVertex, hi]

private lemma mkTwoCoordVertex_penult {d : ℕ} (hd : 2 ≤ d) (y : BCCVertex d) (zpen zht : ℤ)
    (hy : ∀ j, (2 : ℤ) ∣ y.1 j) (hp : (2 : ℤ) ∣ zpen) (hh : (2 : ℤ) ∣ zht) :
    (mkTwoCoordVertex y zpen zht hy hp hh).1 ⟨d - 2, by omega⟩ = zpen := by
  simp [mkTwoCoordVertex, show d - 2 < d - 1 by omega]

private lemma mkTwoCoordVertex_last {d : ℕ} (hd : 2 ≤ d) (y : BCCVertex d) (zpen zht : ℤ)
    (hy : ∀ j, (2 : ℤ) ∣ y.1 j) (hp : (2 : ℤ) ∣ zpen) (hh : (2 : ℤ) ∣ zht) :
    bccLastCoord d (mkTwoCoordVertex y zpen zht hy hp hh) = zht := by
  rw [bccLastCoord_of_pos (by omega)]; simp [mkTwoCoordVertex, show ¬(d - 1 < d - 2) by omega]

private lemma bccStrictTopCluster_seed_trans {d r a : ℕ} {ω : BCCBondConfig d}
    {β : BackbendSeq} {blo₁ bhi₁ blo₂ bhi₂ blo₃ bhi₃ clo₁ chi₂ : ℤ}
    {w z : BCCVertex d} {D₀ : Set (BCCVertex d)}
    (hblo₁ : blo₃ ≤ blo₁) (hbhi₁ : bhi₁ ≤ bhi₃)
    (hblo₂ : blo₃ ≤ blo₂) (hbhi₂ : bhi₂ ≤ bhi₃)
    (hclo : clo₁ ≤ bccLastCoord d w) (hwz : bccLastCoord d w < bccLastCoord d z)
    (hchi₂ : chi₂ ≤ bccLastCoord d z)
    (hP : bccTranslateSet (bccSeedBox d r) w ⊆
      bccStrictTopCluster ω β (bccAxisBox d a blo₁ bhi₁ clo₁ (bccLastCoord d w)) D₀)
    (hQ : bccTranslateSet (bccSeedBox d r) z ⊆
      bccStrictTopCluster ω β (bccAxisBox d a blo₂ bhi₂ (bccLastCoord d w) chi₂)
        (bccTranslateSet (bccSeedBox d r) w)) :
    bccTranslateSet (bccSeedBox d r) z ⊆
      bccStrictTopCluster ω β (bccAxisBox d a blo₃ bhi₃ clo₁ (bccLastCoord d z)) D₀ := by
  have hD₁ : ∀ y ∈ bccTranslateSet (bccSeedBox d r) w,
      bccLastCoord d y = bccLastCoord d w := fun y hy ↦ by
    rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hy; omega
  have hV₂ : ∀ u ∈ bccAxisBox d a blo₂ bhi₂ (bccLastCoord d w) chi₂,
      bccLastCoord d w ≤ bccLastCoord d u := fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.1
  have hD₂ : ∀ u ∈ bccTranslateSet (bccSeedBox d r) z,
      bccLastCoord d w < bccLastCoord d u := fun u hu ↦ by
    rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hu; omega
  exact (bccStrictTopCluster_trans hP hD₁ hQ hV₂ hD₂).trans
    (bccStrictTopCluster_mono le_rfl le_rfl
      (Set.union_subset (bccAxisBox_mono le_rfl hblo₁ hbhi₁ le_rfl hwz.le)
        (bccAxisBox_mono le_rfl hblo₂ hbhi₂ hclo hchi₂)) Set.Subset.rfl)

private lemma sideFace_singleHop_prob_gt {d kHat rStar mStar nStar lStar tStar hExt tHi : ℕ}
    {zLo zHi : ℕ} {ambHi : ℤ} {p : unitInterval} {epsFrac α : ℝ} (hd : 2 ≤ d) (hk : 0 < kHat)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr_dvd : (2 * kHat) ∣ rStar)
    (hr_max : kCyclicMax kHat β ≤ 2 * rStar) (hl : rStar ≤ lStar) (hl_dvd : (2 * kHat) ∣ lStar)
    (htHi_eq : tHi = hExt + 2 * kHat) (hExt_ge : 2 * rStar ≤ hExt)
    (hzLo_le : (zLo : ℤ) ≤ (hExt : ℤ)) (hzHi_ge : (tStar : ℤ) + (tHi : ℤ) ≤ (zHi : ℤ))
    (hambHi : (lStar : ℤ) + 2 * (rStar : ℤ) ≤ ambHi) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hT_alpha : α ≤ ((bccGraph d).bondMeasure p).real
      {ω | ∀ z' ∈ bccAxisBox d rStar 0 (2 * rStar) hExt tHi,
        z' ∈ bccStrictTopCluster ω orientedBackbend (bccAxisBox d rStar 0 (2 * rStar) 0 tHi) {0}})
    (heps1 : epsFrac < 1) (hm_alpha : (1 - α) ^ mStar < epsFrac)
    (hn : mStar * (4 * tHi + 1) ^ d ≤ nStar)
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsFrac < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar 0 0 0 0) :
    (1 - epsFrac) ^ 2 < ((bccGraph d).bondMeasure p).real
      {ω | ∃ z ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) zLo zHi,
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) (-lStar) ambHi 0 (bccLastCoord d z))
          (bccTranslateSet (bccSeedBox d rStar) x)} := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let v : Fin (d - 2) → Bool := fun i ↦ decide (0 ≤ -x.1 ⟨i.1, by omega⟩)
  have hv : ∀ i : Fin (d - 2), x.1 ⟨i.1, by omega⟩ * bccSignInt (v i) ≤ 0 := fun _ ↦
    mul_bccSignInt_decide_neg_le_zero _
  let V₁ : Set (BCCVertex d) := bccTranslateSet (bccCylBox d lStar tStar) x
  let D₀ : Set (BCCVertex d) := bccTranslateSet (bccSeedBox d rStar) x
  let K : Set (BCCVertex d) := bccTranslateSet (bccPosSideOrthant v lStar tStar) x
  let U : Finset (BCCVertex d) := bccAxisFinBox d lStar lStar lStar 0 tStar
  have hKU : K ⊆ (U : Set (BCCVertex d)) := fun y hy ↦
    coe_bccAxisFinBox hd _ _ _ _ _ ▸ mem_bccAxisBox_side_translate hd hx hv hy
  let A₁ : Set (BCCBondConfig d) := {ω | nStar ≤ (bccBackbendCluster ω β V₁ D₀ ∩ K).ncard}
  have hA₁_prob : 1 - epsFrac < μ.real A₁ := by
    let A₀ : Set (BCCBondConfig d) :=
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar) (bccSeedBox d rStar) ∩
        bccPosSideOrthant v lStar tStar).ncard}
    have hx_ht : bccLastCoord d x = 0 := by have h := (mem_bccAxisBox_iff.mp hx).2.2; omega
    have hpre : A₁ = bccBondShift x ⁻¹' A₀ := by
      ext ω; simp only [A₁, A₀, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [bccBackbendCluster_bccBondShift ω β _ _ hx_ht,
        image_sub_inter_translateSet _ (bccPosSideOrthant v lStar tStar) x,
        Set.ncard_image_of_injective _ sub_left_injective]
    have hA₀_meas : MeasurableSet A₀ :=
      measurableSet_ncard_ge_inter β _ _ _ (U := bccAxisFinBox d lStar lStar lStar 0 tStar)
        fun y hy ↦ by
          rw [coe_bccAxisFinBox hd, mem_bccAxisBox_iff]
          rw [mem_bccPosSideOrthant_iff, mem_bccPosSideFace_iff, mem_bccSideFace_iff,
            mem_bccCylBox_iff] at hy
          have hp : y.1 ⟨d - 2, by omega⟩ = (lStar : ℤ) := by simpa [hd] using hy.1.2
          exact ⟨fun i hi ↦ hy.1.1.1.1 i (by omega), fun _ ↦ ⟨hp.ge, hp.le⟩,
            hy.1.1.1.2.1, hy.1.1.1.2.2⟩
    rw [hpre, measureReal_preimage_bccBondShift p x hA₀_meas]; exact h_side v
  let E₁ : Set (bccGraph d).edgeSet :=
    bccVertexEdges {u : BCCVertex d | u.1 ⟨d - 2, by omega⟩ ≤ (lStar : ℤ)}
  have hV₁_sub_E₁ : bccVertexEdges V₁ ⊆ E₁ := bccVertexEdges_mono fun u hu ↦
    ((mem_bccAxisBox_iff.mp (bccTranslateSet_bccCylBox_subset_bccAxisBox (a := 2 * lStar)
      hd hx le_rfl le_rfl le_rfl le_rfl le_rfl hu)).2.1 hd).2
  let R_ev : BCCVertex d → Set (BCCBondConfig d) := fun y ↦ {ω | y ∈ bccBackbendCluster ω β V₁ D₀}
  let Box (y : BCCVertex d) : Set (BCCVertex d) :=
    bccTranslateSet (bccAxisBox d rStar 0 (2 * rStar) 0 tHi) y
  let TopBox (y : BCCVertex d) : Set (BCCVertex d) :=
    bccTranslateSet (bccAxisBox d rStar 0 (2 * rStar) hExt tHi) y
  let T : BCCVertex d → Set (BCCBondConfig d) := fun y ↦
    {ω | ∀ z' ∈ TopBox y, z' ∈ bccStrictTopCluster ω orientedBackbend (Box y) {y}}
  have hdisj : ∀ y ∈ U, Disjoint E₁ (bccVertexEdges (Box y)) := fun y hy ↦ by
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff] at hy
    have hy_pen : y.1 ⟨d - 2, by omega⟩ = (lStar : ℤ) := le_antisymm (hy.2.1 hd).2 (hy.2.1 hd).1
    refine (disjoint_bccVertexEdges_coord_le_ge ⟨d - 2, by omega⟩ (lStar : ℤ)).mono_right
      (bccVertexEdges_mono fun u hu ↦ ?_)
    rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff] at hu
    have hpen := (hu.2.1 hd).1; rw [BCCVertex.sub_val_apply, hy_pen] at hpen
    change (lStar : ℤ) ≤ u.1 ⟨d - 2, by omega⟩; omega
  have hT_prob : ∀ y ∈ U, α ≤ μ.real (T y) := fun y hy ↦ by
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff] at hy
    have heq := measureReal_preimage_bccBondShift p y
      (measurableSet_allStrictTop_box hd rStar 0 (2 * rStar) hExt tHi
        (bccAxisBox d rStar 0 (2 * rStar) 0 tHi))
    exact hT_alpha.trans (heq ▸ measureReal_mono
      (fun ω hω ↦ oriented_translate_strictTop_box hy.2.2.1 hω) (measure_ne_top _ _))
  have htrial := measureReal_ge_of_separated_trials hα0 hα1
    (measurableSet_ncard_ge_inter β V₁ D₀ K hKU)
    ((dependsOnEdges_ncard_ge_inter β V₁ D₀ K hKU).mono hV₁_sub_E₁)
    (fun y _ ↦ measurableSet_mem_bccBackbendCluster β V₁ D₀ y)
    (fun y _ ↦ (dependsOnEdges_mem_bccBackbendCluster β V₁ D₀ y).mono hV₁_sub_E₁)
    (fun y _ ↦ measurableSet_allStrictTop_translate hd 0 (2 * rStar) 0 tHi hExt tHi y)
    (fun y _ ↦ dependsOnEdges_allStrictTop_translate 0 (2 * rStar) 0 tHi hExt tHi y)
    (fun y _ u hu ↦
      bccLInfDist_translate_axisBox_le tHi hd rfl (by omega) (by omega) (by omega) hu)
    hdisj hT_prob (fun ω hω ↦ exists_separated_side_subset hKU hn hω)
  let Target : Set (BCCBondConfig d) :=
    {ω | ∃ z ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) zLo zHi,
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) ambHi 0 (bccLastCoord d z))
          (bccTranslateSet (bccSeedBox d rStar) x)}
  have hTarget_sub : {ω | ∃ y ∈ U, ω ∈ R_ev y ∧ ω ∈ T y} ⊆ Target := by
    rintro ω ⟨y, hyU, hyR, hyT⟩
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff] at hyU
    have hy_pen : y.1 ⟨d - 2, by omega⟩ = (lStar : ℤ) :=
      le_antisymm (hyU.2.1 hd).2 (hyU.2.1 hd).1
    have hl2 := two_dvd_of_two_mul_dvd_nat hl_dvd
    have hy_even_all := even_of_mem_bccSubgroup_coord_even y ⟨d - 2, by omega⟩ (hy_pen ▸ hl2)
    have hy0 := hyU.2.2.1; have hyt := hyU.2.2.2
    obtain ⟨t₀, ht₀_dvd, _, ht₀_gt, ht₀_le⟩ :=
      exists_even_mul_in_Ioc hk ((bccLastCoord d y).toNat + hExt)
    have ht₀_even := two_dvd_of_two_mul_dvd_nat ht₀_dvd
    have hlr_even : (2 : ℤ) ∣ ((lStar + rStar : ℕ) : ℤ) := by
      push_cast; exact dvd_add hl2 (two_dvd_of_two_mul_dvd_nat hr_dvd)
    let z := mkTwoCoordVertex y (lStar + rStar : ℤ) t₀ hy_even_all hlr_even ht₀_even
    have hz_last : bccLastCoord d z = (t₀ : ℤ) := mkTwoCoordVertex_last hd ..
    have hz_pen : z.1 ⟨d - 2, by omega⟩ = (lStar + rStar : ℤ) := mkTwoCoordVertex_penult hd ..
    have hz_mem : z ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) zLo zHi :=
      mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ by
          simpa [z, mkTwoCoordVertex_lt y _ _ _ _ _ hi] using hyU.1 i hi,
        fun _ ↦ by rw [hz_pen]; exact ⟨le_rfl, le_rfl⟩,
        by rw [hz_last]; omega, by rw [hz_last]; omega⟩
    have hz_top : bccTranslateSet (bccSeedBox d rStar) z ⊆ TopBox y := fun w hw ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff] at hw
      rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff]
      refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
      · have hwi := hw.1 i (by omega)
        rw [BCCVertex.sub_val_apply] at hwi ⊢
        rwa [show z.1 i = y.1 i from mkTwoCoordVertex_lt y _ _ _ _ _ hi] at hwi
      · have hpen_w := hw.1 ⟨d - 2, by omega⟩ (by dsimp; omega)
        rw [BCCVertex.sub_val_apply, hz_pen] at hpen_w
        rw [BCCVertex.sub_val_apply, hy_pen]; rw [abs_le] at hpen_w; omega
      · rw [map_sub] at hw ⊢; rw [hz_last] at hw; omega
      · rw [map_sub] at hw ⊢; rw [hz_last] at hw; omega
    have hV₁_sub : V₁ ∩ {u : BCCVertex d | bccLastCoord d u ≤ bccLastCoord d z} ⊆
        bccAxisBox d (2 * lStar) (-lStar) ambHi 0 (bccLastCoord d z) := fun u ⟨hu, huz⟩ ↦ by
      have hu_ax := mem_bccAxisBox_iff.mp (bccTranslateSet_bccCylBox_subset_bccAxisBox
        (a := 2 * lStar) (blo := -(lStar : ℤ)) (bhi := lStar) (clo := 0) (chi := tStar) hd hx
        le_rfl le_rfl le_rfl le_rfl le_rfl hu)
      exact mem_bccAxisBox_iff.mpr ⟨hu_ax.1, fun _ ↦ by have := hu_ax.2.1 hd; omega,
        hu_ax.2.2.1, huz⟩
    have hV₂_sub : Box y ∩ {u | bccLastCoord d u ≤ bccLastCoord d z} ⊆
        bccAxisBox d (2 * lStar) (-lStar) ambHi 0 (bccLastCoord d z) := fun u ⟨huB, huz⟩ ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff] at huB
      refine mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, huz⟩
      · have h1 : |u.1 i - y.1 i| ≤ (rStar : ℤ) := by
          simpa [BCCVertex.sub_val_apply] using huB.1 i hi
        have h2 := hyU.1 i hi; rw [abs_le] at h1 h2 ⊢; omega
      · have h1 := huB.2.1 hd; rw [BCCVertex.sub_val_apply, hy_pen] at h1; omega
      · rw [map_sub] at huB; omega
    refine ⟨z, hz_mem, by rw [hz_last]; exact_mod_cast ht₀_dvd,
      concat_strictTop_seedBox_of_oriented hd hcyc hyR hV₁_sub hV₂_sub
        (by rw [hz_last]; omega) fun w hw ↦ hyT w (hz_top hw)⟩
  have hmul_strict : (1 - epsFrac) ^ 2 < (1 - (1 - α) ^ mStar) * μ.real A₁ := by
    rw [sq]; exact mul_lt_mul' (by linarith) hA₁_prob (by linarith) (by linarith)
  exact hmul_strict.trans_le (htrial.trans (measureReal_mono hTarget_sub (measure_ne_top _ _)))

private lemma exists_delta_of_coupling_box {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) {β : BackbendSeq} {p : unitInterval} (hp : 0 < (p : ℝ)) {epsStar : ℝ}
    (hprob : ∀ x ∈ bccAxisBox d lStar 0 0 0 0,
      1 - epsStar < ((bccGraph d).bondMeasure p).real
        {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
          (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
            bccStrictTopCluster ω β
              (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
              (bccTranslateSet (bccSeedBox d rStar) x)}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ x ∈ bccAxisBox d lStar 0 0 0 0,
        1 - epsStar < ((bccGraph d).bondMeasure q).real
          {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccStrictTopCluster ω β
                (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
                (bccTranslateSet (bccSeedBox d rStar) x)} := by
  let F : Finset (BCCVertex d) := bccAxisFinBox d lStar 0 0 0 0
  have hF : F.Nonempty := ⟨0, by
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff]
    exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp, by simp, by simp⟩⟩
  obtain ⟨δ, hδ0, hδp, hq⟩ := exists_delta_of_strict_coupling_at_p hF hp
    (E := fun _ ↦ bccInducedEdges
      (bccAxisFinBox d (2 * lStar) (-lStar) (3 * lStar) 0 (2 * sStar)))
    (fun _ _ ↦ by
      rw [coe_bccInducedEdges_eq_bccVertexEdges, coe_bccAxisFinBox hd]
      exact dependsOnEdges_exists_strictTop β _ _ _ _ _ _ _ _ _ _)
    (fun _ _ ↦ isUpperSet_exists_strictTop β _ _ _ _ _ _ _ _ _ _)
    (fun x hx ↦ by rw [← Finset.mem_coe, coe_bccAxisFinBox hd] at hx; exact hprob x hx)
  exact ⟨δ, hδ0, hδp, fun q hq_eq x hx ↦
    hq q hq_eq x (by rwa [← Finset.mem_coe, coe_bccAxisFinBox hd])⟩

end SharedLocalHelpers

/-! ### 1. Claim A.4: Stopping Height $\tau \le s^*$ in Case 1 -/

section ClaimA4

/-- **Claim A.4**: for $x \in B([-l^*, l^*]^{d-2} \times \{0\} \times \{0\})$, strict-top
reachability of some translate $D^* + z$ with $z \in B([-l^*, l^*]^{d-2} \times \{l^* + r^*\}
\times [1, s^*])$ and $2 \hat{k} \mid z_d$ holds with probability $> (1 - \epsilon^* / 5)^2$. -/
theorem claim_tau_le_sStar_prob {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat)
    (h_enough : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar 0 0 0 0) :
    (1 - epsStar / 5) ^ 2 < ((bccGraph d).bondMeasure p).real
      {ω | ∃ z ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)} :=
  sideFace_singleHop_prob_gt hd hk hcyc hr_dvd hr_max hl hl_dvd
    (tHi := 2 * rStar + 2 * kHat) (hExt := 2 * rStar) (zLo := 1) (zHi := sStar)
    rfl le_rfl (by omega) (by omega) le_rfl
    (case1Alpha_pos (kHat := kHat) hd hr hp).le (case1Alpha_le_one d kHat rStar p)
    (case1Alpha_def d kHat rStar p ▸ case1AlphaSide_def d kHat rStar p ▸ min_le_right _ _)
    (by linarith) hm_alpha
    (by simpa [show 4 * (2 * rStar + 2 * kHat) + 1 = 8 * rStar + 8 * kHat + 1 by ring] using hn)
    h_enough hx

end ClaimA4

/-! ### 2. Claim A.5: Fixed-Anchor and Conditional Upward Translation in Case 1 -/

section ClaimA5

/-- **Claim A.5 (fixed-anchor form)**: for any anchor $w \in B([-l^*, l^*]^{d-2} \times
\{l^* + r^*\} \times [1, s^*])$ with $2 \hat{k} \mid w_d$, strict-top reachability of some
translate $D^* + z$ with $z \in B([-l^*, l^*]^{d-2} \times [l^*, 2l^*] \times \{w_d + s^*\})$
and $2 \hat{k} \mid z_d$ inside $B([-2l^*, 2l^*]^{d-2} \times [-l^*, 3l^*] \times
[w_d, w_d + s^*])$ holds with probability $> (1 - \epsilon^* / 5)^2$. -/
theorem claim_translation_prob_case1_fixed {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat) (ht_dvd : (2 * kHat) ∣ tStar)
    (h_top : ∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard})
    {w : BCCVertex d} (hw : w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar)
    (hw_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d w) :
    (1 - epsStar / 5) ^ 2 < ((bccGraph d).bondMeasure p).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar)
          (bccLastCoord d w + sStar) (bccLastCoord d w + sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar)
            (bccLastCoord d w) (bccLastCoord d w + sStar))
            (bccTranslateSet (bccSeedBox d rStar) w)} := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let u : Fin (d - 1) → Bool := fun i ↦
    if h : i.1 < d - 2 then decide (0 ≤ -w.1 ⟨i.1, Nat.lt_of_lt_of_le h (Nat.sub_le d 2)⟩)
    else true
  have hu_sp (i : Fin (d - 2)) :
      w.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 2)⟩ *
        bccSignInt (u ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le_sub_left (Nat.le_succ 1) d)⟩) ≤
        0 := by
    simp only [u, i.2, ↓reduceDIte]; exact mul_bccSignInt_decide_neg_le_zero _
  have hu_pen : u ⟨d - 2, by omega⟩ = true := by simp [u]
  have hw_ax := mem_bccAxisBox_iff.mp hw
  have hw_pen : w.1 ⟨d - 2, by omega⟩ = (lStar + rStar : ℤ) :=
    le_antisymm (hw_ax.2.1 hd).2 (hw_ax.2.1 hd).1
  have hw_ht0 : 0 ≤ bccLastCoord d w := by omega
  let V₁ : Set (BCCVertex d) := bccTranslateSet (bccCylBox d lStar tStar) w
  let D₀ : Set (BCCVertex d) := bccTranslateSet (bccSeedBox d rStar) w
  let K : Set (BCCVertex d) := bccTranslateSet (bccTopOrthant u lStar tStar) w
  let U : Finset (BCCVertex d) := bccAxisFinBox d lStar (lStar + rStar) (2 * lStar + rStar)
    (bccLastCoord d w + tStar) (bccLastCoord d w + tStar)
  have hKU : K ⊆ (U : Set (BCCVertex d)) := fun y hy ↦ by
    rw [coe_bccAxisFinBox hd, mem_bccAxisBox_iff]
    rw [mem_bccTranslateSet_iff, mem_bccTopOrthant_iff, mem_bccTopFace_iff,
      mem_bccCylBox_iff] at hy
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · have hwi := hw_ax.1 i hi; have hyi := hy.2 ⟨i.1, by omega⟩; have hsi := hu_sp ⟨i.1, hi⟩
      have hw_i : ∀ h, w.1 ⟨i.1, h⟩ = w.1 i := fun _ ↦ congrArg w.1 (Fin.ext rfl)
      have hy_i : ∀ h, y.1 ⟨i.1, h⟩ = y.1 i := fun _ ↦ congrArg y.1 (Fin.ext rfl)
      rw [BCCVertex.sub_val_apply, hw_i _, hy_i _] at hyi; rw [hw_i _] at hsi
      cases hb : u ⟨i.1, by omega⟩ <;>
        simp only [hb, bccSignInt_true, bccSignInt_false, mul_neg_one, mul_one] at hyi hsi <;>
        rw [abs_le] at hwi ⊢ <;> omega
    · have hypen := hy.2 ⟨d - 2, by omega⟩
      have hy_p : y.1 ⟨(⟨d - 2, by omega⟩ : Fin (d - 1)).1, by omega⟩ =
          y.1 ⟨d - 2, by omega⟩ := congrArg y.1 (Fin.ext rfl)
      have hw_p : w.1 ⟨(⟨d - 2, by omega⟩ : Fin (d - 1)).1, by omega⟩ =
          w.1 ⟨d - 2, by omega⟩ := congrArg w.1 (Fin.ext rfl)
      rw [hu_pen, bccSignInt_true, mul_one, BCCVertex.sub_val_apply, hy_p, hw_p, hw_pen] at hypen
      omega
    · rw [map_sub] at hy; omega
    · rw [map_sub] at hy; omega
  let A₁ : Set (BCCBondConfig d) := {ω | nStar ≤ (bccBackbendCluster ω β V₁ D₀ ∩ K).ncard}
  have hA₁_prob : 1 - epsStar / 5 < μ.real A₁ := by
    let A₀ : Set (BCCBondConfig d) :=
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar) (bccSeedBox d rStar) ∩
        bccTopOrthant u lStar tStar).ncard}
    have hpre : A₁ = bccBondShift w ⁻¹' A₀ := by
      ext ω; simp only [A₁, A₀, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [bccBackbendCluster_bccBondShift_of_isKCyclic hcyc ω _ _
        (fun s hs ↦ by rw [mem_bccSeedBox_iff] at hs; exact hs.2.ge) hw_ht0
        (dvd_trans ⟨2, by ring⟩ hw_dvd),
        image_sub_inter_translateSet _ (bccTopOrthant u lStar tStar) w,
        Set.ncard_image_of_injective _ sub_left_injective]
    have hA₀_meas : MeasurableSet A₀ :=
      measurableSet_ncard_ge_inter β _ _ _
        (U := bccAxisFinBox d lStar (-lStar) lStar tStar tStar) fun y hy ↦ by
          rw [coe_bccAxisFinBox hd, mem_bccAxisBox_iff]
          rw [mem_bccTopOrthant_iff, mem_bccTopFace_iff, mem_bccCylBox_iff] at hy
          exact ⟨fun i hi ↦ hy.1.1.1 i (by omega),
            fun _ ↦ abs_le.mp (hy.1.1.1 ⟨d - 2, by omega⟩ (by dsimp; omega)),
            hy.1.2.ge, hy.1.2.le⟩
    rw [hpre, measureReal_preimage_bccBondShift p w hA₀_meas]; exact h_top u
  let E₁ : Set (bccGraph d).edgeSet :=
    bccVertexEdges {v : BCCVertex d | bccLastCoord d v ≤ bccLastCoord d w + (tStar : ℤ)}
  have hV₁_sub_E₁ : bccVertexEdges V₁ ⊆ E₁ := bccVertexEdges_mono fun v hv ↦ by
    rw [mem_bccTranslateSet_iff, mem_bccCylBox_iff, map_sub] at hv
    change bccLastCoord d v ≤ bccLastCoord d w + (tStar : ℤ); omega
  let R_ev : BCCVertex d → Set (BCCBondConfig d) := fun y ↦ {ω | y ∈ bccBackbendCluster ω β V₁ D₀}
  let blo_box (y : BCCVertex d) : ℤ :=
    if y.1 ⟨d - 2, by omega⟩ ≤ 2 * (lStar : ℤ) then -(rStar : ℤ) else -(2 * (rStar : ℤ))
  let bhi_box (y : BCCVertex d) : ℤ :=
    if y.1 ⟨d - 2, by omega⟩ ≤ 2 * (lStar : ℤ) then (rStar : ℤ) else 0
  let Box (y : BCCVertex d) : Set (BCCVertex d) :=
    bccTranslateSet (bccAxisBox d rStar (blo_box y) (bhi_box y) 0 (2 * rStar + 2 * kHat)) y
  let TopBox (y : BCCVertex d) : Set (BCCVertex d) := bccTranslateSet
    (bccAxisBox d rStar (blo_box y) (bhi_box y) (2 * rStar) (2 * rStar + 2 * kHat)) y
  let T : BCCVertex d → Set (BCCBondConfig d) := fun y ↦
    {ω | ∀ z' ∈ TopBox y, z' ∈ bccStrictTopCluster ω orientedBackbend (Box y) {y}}
  have hdisj : ∀ y ∈ U, Disjoint E₁ (bccVertexEdges (Box y)) := fun y hy ↦ by
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff] at hy
    refine (disjoint_bccVertexEdges_lastCoord_le_ge (by omega)
      (bccLastCoord d w + (tStar : ℤ))).mono_right (bccVertexEdges_mono fun v hv ↦ ?_)
    rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff, map_sub] at hv
    change bccLastCoord d w + (tStar : ℤ) ≤ bccLastCoord d v; omega
  have hT_prob : ∀ y ∈ U, case1Alpha d kHat rStar p ≤ μ.real (T y) := fun y hy ↦ by
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff] at hy
    have hy0 : 0 ≤ bccLastCoord d y := by omega
    by_cases hpen : y.1 ⟨d - 2, by omega⟩ ≤ 2 * (lStar : ℤ)
    · have hblo : blo_box y = -(rStar : ℤ) := by simp [blo_box, hpen]
      have hbhi : bhi_box y = (rStar : ℤ) := by simp [bhi_box, hpen]
      let T₀ : Set (BCCBondConfig d) :=
        {ω | ∀ z' ∈ bccAxisBox d rStar (-(rStar : ℤ)) rStar (2 * rStar) (2 * rStar + 2 * kHat),
          z' ∈ bccStrictTopCluster ω orientedBackbend
            (bccAxisBox d rStar (-(rStar : ℤ)) rStar 0 (2 * rStar + 2 * kHat)) {0}}
      have hsub : bccBondShift y ⁻¹' T₀ ⊆ T y := fun ω hω ↦ by
        simp only [T, TopBox, Box, hblo, hbhi, Set.mem_ofPred_eq]
        exact oriented_translate_strictTop_box hy0 hω
      have heq := measureReal_preimage_bccBondShift p y (measurableSet_allStrictTop_box hd rStar
        (-(rStar : ℤ)) rStar (2 * rStar) (2 * rStar + 2 * kHat)
        (bccAxisBox d rStar (-(rStar : ℤ)) rStar 0 (2 * rStar + 2 * kHat)))
      exact (case1Alpha_def d kHat rStar p ▸ min_le_left _ _).trans
        ((heq.trans (case1AlphaCenter_def d kHat rStar p).symm) ▸
          measureReal_mono hsub (measure_ne_top _ _))
    · have hblo : blo_box y = -(2 * (rStar : ℤ)) := by simp [blo_box, hpen]
      have hbhi : bhi_box y = 0 := by simp [bhi_box, hpen]
      let T₀ : Set (BCCBondConfig d) :=
        {ω | ∀ z' ∈ bccAxisBox d rStar 0 (2 * rStar) (2 * rStar) (2 * rStar + 2 * kHat),
          z' ∈ bccStrictTopCluster ω orientedBackbend
            (bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 2 * kHat)) {0}}
      let φ := bccSpatialFlipPenult d
      have hT₀_meas := measurableSet_allStrictTop_box hd rStar 0 (2 * rStar)
        (2 * rStar) (2 * rStar + 2 * kHat)
        (bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 2 * kHat))
      have hsub : bccBondShift y ⁻¹' (bccBondIsoMap φ ⁻¹' T₀) ⊆ T y := fun ω hω ↦ by
        simp only [T, TopBox, Box, hblo, hbhi, Set.mem_ofPred_eq]
        refine oriented_translate_strictTop_box hy0 fun z' hz' ↦ ?_
        have him : φ '' bccAxisBox d rStar (-(2 * (rStar : ℤ))) 0 (2 * rStar)
            (2 * rStar + 2 * kHat) =
            bccAxisBox d rStar 0 (2 * rStar) (2 * rStar) (2 * rStar + 2 * kHat) := by
          rw [bccSpatialFlipPenult_image_bccAxisBox hd]; simp
        have hmem := hω (φ z') (him ▸ ⟨z', hz', rfl⟩)
        rw [bccStrictTopCluster_bccBondIsoMap φ (bccLastCoord_bccSpatialFlipPenult d),
          Set.mem_image] at hmem
        obtain ⟨u, hu, hu_eq⟩ := hmem
        have him_box : φ '' bccAxisBox d rStar 0 (2 * rStar) 0 (2 * rStar + 2 * kHat) =
            bccAxisBox d rStar (-(2 * (rStar : ℤ))) 0 0 (2 * rStar + 2 * kHat) := by
          rw [bccSpatialFlipPenult_image_bccAxisBox hd]; simp
        have him_zero : φ '' ({0} : Set (BCCVertex d)) = {0} := by
          ext v; simp [φ, bccSpatialFlipPenult_def]
        rwa [him_box, him_zero, show u = z' by simpa [φ] using congrArg φ hu_eq] at hu
      have heq := (measureReal_preimage_bccBondShift p y
        (hT₀_meas.preimage (measurable_bccBondIsoMap φ))).trans
        (measureReal_preimage_bccBondIsoMap p φ hT₀_meas)
      exact (case1Alpha_def d kHat rStar p ▸ min_le_right _ _).trans
        ((heq.trans (case1AlphaSide_def d kHat rStar p).symm) ▸
          measureReal_mono hsub (measure_ne_top _ _))
  have htrial := measureReal_ge_of_separated_trials
    (case1Alpha_pos (kHat := kHat) hd hr hp).le (case1Alpha_le_one d kHat rStar p)
    (measurableSet_ncard_ge_inter β V₁ D₀ K hKU)
    ((dependsOnEdges_ncard_ge_inter β V₁ D₀ K hKU).mono hV₁_sub_E₁)
    (fun y _ ↦ measurableSet_mem_bccBackbendCluster β V₁ D₀ y)
    (fun y _ ↦ (dependsOnEdges_mem_bccBackbendCluster β V₁ D₀ y).mono hV₁_sub_E₁)
    (fun y _ ↦ measurableSet_allStrictTop_translate hd (blo_box y) (bhi_box y)
      0 (2 * rStar + 2 * kHat) (2 * rStar) (2 * rStar + 2 * kHat) y)
    (fun y _ ↦ dependsOnEdges_allStrictTop_translate (blo_box y) (bhi_box y)
      0 (2 * rStar + 2 * kHat) (2 * rStar) (2 * rStar + 2 * kHat) y)
    (fun y _ v hv ↦ bccLInfDist_translate_axisBox_le (2 * rStar + 2 * kHat) hd
      (by push_cast; rfl) (by dsimp only [blo_box]; split_ifs <;> omega)
      (by dsimp only [bhi_box]; split_ifs <;> omega) (by omega) hv)
    hdisj hT_prob (fun ω hω ↦ exists_separated_side_subset hKU
      (by simpa [show 4 * (2 * rStar + 2 * kHat) + 1 = 8 * rStar + 8 * kHat + 1 by ring] using hn)
      hω)
  let Target : Set (BCCBondConfig d) :=
    {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar)
        (bccLastCoord d w + sStar) (bccLastCoord d w + sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar)
          (bccLastCoord d w) (bccLastCoord d w + sStar)) (bccTranslateSet (bccSeedBox d rStar) w)}
  have hTarget_sub : {ω | ∃ y ∈ U, ω ∈ R_ev y ∧ ω ∈ T y} ⊆ Target := by
    rintro ω ⟨y, hyU, hyR, hyT⟩
    rw [← Finset.mem_coe, coe_bccAxisFinBox hd, mem_bccAxisBox_iff] at hyU
    have hy_ht : bccLastCoord d y = bccLastCoord d w + (tStar : ℤ) := by omega
    have hy_even_last : (2 : ℤ) ∣ y.1 ⟨d - 1, by omega⟩ := by
      rw [← bccLastCoord_of_pos (by omega), hy_ht]
      exact dvd_add (two_dvd_of_two_mul_dvd_int hw_dvd) (two_dvd_of_two_mul_dvd_nat ht_dvd)
    have hy_even_all := even_of_mem_bccSubgroup_coord_even y ⟨d - 1, by omega⟩ hy_even_last
    have hr2 := two_dvd_of_two_mul_dvd_nat hr_dvd
    have hzs_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d w + (sStar : ℤ) := by
      refine dvd_add hw_dvd ?_; rw [hs_eq]; push_cast
      exact dvd_add (dvd_add (by exact_mod_cast ht_dvd)
        (dvd_mul_of_dvd_right (by exact_mod_cast hr_dvd) 2)) ⟨1, by ring⟩
    let zpen : ℤ := if y.1 ⟨d - 2, by omega⟩ ≤ 2 * (lStar : ℤ) then
      y.1 ⟨d - 2, by omega⟩ else y.1 ⟨d - 2, by omega⟩ - (rStar : ℤ)
    have hzpen_even : (2 : ℤ) ∣ zpen := by
      dsimp only [zpen]; split_ifs
      exacts [hy_even_all ⟨d - 2, by omega⟩, dvd_sub (hy_even_all ⟨d - 2, by omega⟩) hr2]
    let z := mkTwoCoordVertex y zpen (bccLastCoord d w + (sStar : ℤ))
      hy_even_all hzpen_even (two_dvd_of_two_mul_dvd_int hzs_dvd)
    have hz_last : bccLastCoord d z = bccLastCoord d w + (sStar : ℤ) :=
      mkTwoCoordVertex_last hd ..
    have hz_pen : z.1 ⟨d - 2, by omega⟩ = zpen := mkTwoCoordVertex_penult hd ..
    have hz_mem : z ∈ bccAxisBox d lStar lStar (2 * lStar)
        (bccLastCoord d w + sStar) (bccLastCoord d w + sStar) :=
      mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ by
          simpa [z, mkTwoCoordVertex_lt y _ _ _ _ _ hi] using hyU.1 i hi,
        fun _ ↦ by rw [hz_pen]; have := hyU.2.1 hd; dsimp only [zpen]; split_ifs <;> omega,
        hz_last.ge, hz_last.le⟩
    have hV₁_sub : V₁ ∩ {v | bccLastCoord d v ≤ bccLastCoord d z} ⊆ bccAxisBox d (2 * lStar)
        (-lStar) (3 * lStar) (bccLastCoord d w) (bccLastCoord d w + sStar) := fun v ⟨hv, _⟩ ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccCylBox_iff] at hv
      refine mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
      · have h1 := hv.1 i (by omega); have h2 := hw_ax.1 i hi
        rw [BCCVertex.sub_val_apply] at h1; rw [abs_le] at h1 h2 ⊢; omega
      · have h1 := hv.1 ⟨d - 2, by omega⟩ (by dsimp; omega)
        rw [BCCVertex.sub_val_apply, hw_pen] at h1; rw [abs_le] at h1; omega
      · rw [map_sub] at hv; omega
      · rw [map_sub] at hv; omega
    have hV₂_sub : Box y ∩ {v | bccLastCoord d v ≤ bccLastCoord d z} ⊆ bccAxisBox d (2 * lStar)
        (-lStar) (3 * lStar) (bccLastCoord d w) (bccLastCoord d w + sStar) := fun v ⟨hv, _⟩ ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff] at hv
      have hy_pen := hyU.2.1 hd
      have hpen_bnd : -(lStar : ℤ) ≤ y.1 ⟨d - 2, by omega⟩ + blo_box y ∧
          y.1 ⟨d - 2, by omega⟩ + bhi_box y ≤ 3 * (lStar : ℤ) := by
        dsimp only [blo_box, bhi_box]; split_ifs <;> omega
      refine mem_bccAxisBox_iff.mpr ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
      · have h1 := hv.1 i hi; have h2 := hyU.1 i hi
        rw [BCCVertex.sub_val_apply] at h1; rw [abs_le] at h1 h2 ⊢; omega
      · have h1 := hv.2.1 hd; rw [BCCVertex.sub_val_apply] at h1; omega
      · rw [map_sub] at hv; omega
      · rw [map_sub] at hv; omega
    have hz_top : bccTranslateSet (bccSeedBox d rStar) z ⊆ TopBox y := fun v hv ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff] at hv
      rw [mem_bccTranslateSet_iff, mem_bccAxisBox_iff]
      have hpen_diff : blo_box y ≤ zpen - y.1 ⟨d - 2, by omega⟩ - (rStar : ℤ) ∧
          zpen - y.1 ⟨d - 2, by omega⟩ + (rStar : ℤ) ≤ bhi_box y := by
        dsimp only [zpen, blo_box, bhi_box]; split_ifs <;> omega
      refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
      · have hvi := hv.1 i (by omega)
        rw [BCCVertex.sub_val_apply] at hvi ⊢
        rwa [show z.1 i = y.1 i from mkTwoCoordVertex_lt y _ _ _ _ _ hi] at hvi
      · have hvpen := hv.1 ⟨d - 2, by omega⟩ (by dsimp; omega)
        rw [BCCVertex.sub_val_apply, hz_pen] at hvpen; rw [BCCVertex.sub_val_apply]
        rw [abs_le] at hvpen; omega
      · rw [map_sub] at hv ⊢; rw [hz_last] at hv; omega
      · rw [map_sub] at hv ⊢; rw [hz_last] at hv; omega
    refine ⟨z, hz_mem, hz_last ▸ hzs_dvd, concat_strictTop_seedBox_of_oriented hd hcyc hyR
      hV₁_sub hV₂_sub (by rw [hz_last]; omega) fun v hv ↦ hyT v (hz_top hv)⟩
  have hmul_strict : (1 - epsStar / 5) ^ 2 <
      (1 - (1 - case1Alpha d kHat rStar p) ^ mStar) * μ.real A₁ := by
    rw [sq]; exact mul_lt_mul' (by linarith) hA₁_prob (by linarith) (by linarith)
  exact hmul_strict.trans_le (htrial.trans (measureReal_mono hTarget_sub (measure_ne_top _ _)))

/-- **Claim A.5 (conditional form)**: conditioned on $\tau \in [1, s^*]$, the upward
translation by $s^*$ from the chosen anchor $w$ into $B([-l^*, l^*]^{d-2} \times [l^*, 2l^*]
\times \{w_d + s^*\})$ holds with probability $> (1 - \epsilon^* / 5)^2$. -/
theorem claim_translation_prob_case1 {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat)
    (ht_dvd : (2 * kHat) ∣ tStar)
    (h_top : ∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard})
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar 0 0 0 0) :
    (1 - epsStar / 5) ^ 2 <
      (((bccGraph d).bondMeasure p)[|
        {ω | ∃ w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
          (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
            bccStrictTopCluster ω β
              (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
              (bccTranslateSet (bccSeedBox d rStar) x)}]).real
        {ω | ∃ w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
          (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
            bccStrictTopCluster ω β
              (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
              (bccTranslateSet (bccSeedBox d rStar) x) ∧
          ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar)
              (bccLastCoord d w + sStar) (bccLastCoord d w + sStar),
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar)
                (bccLastCoord d w) (bccLastCoord d w + sStar))
                (bccTranslateSet (bccSeedBox d rStar) w)} := by
  classical
  let C : Finset (BCCVertex d) :=
    (bccAxisFinBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar).filter
      fun w ↦ (2 * kHat : ℤ) ∣ bccLastCoord d w
  have hmemC (w : BCCVertex d) : w ∈ C ↔
      w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar ∧
        (2 * kHat : ℤ) ∣ bccLastCoord d w := by
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_bccAxisFinBox hd]
  let P : BCCVertex d → Set (BCCBondConfig d) := fun w ↦
    {ω | bccTranslateSet (bccSeedBox d rStar) w ⊆ bccStrictTopCluster ω β
      (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
      (bccTranslateSet (bccSeedBox d rStar) x)}
  let Q : BCCVertex d → Set (BCCBondConfig d) := fun w ↦
    {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar)
        (bccLastCoord d w + sStar) (bccLastCoord d w + sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar)
          (bccLastCoord d w) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) w)}
  have hUnion_eq : (⋃ w ∈ C, P w) =
      {ω | ∃ w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
        (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
            (bccTranslateSet (bccSeedBox d rStar) x)} := by
    ext ω; simp only [P, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, hmemC]
    exact ⟨fun ⟨w, hw, hP⟩ ↦ ⟨w, hw.1, hw.2, hP⟩, fun ⟨w, hw, hdvd, hP⟩ ↦ ⟨w, ⟨hw, hdvd⟩, hP⟩⟩
  have htau := claim_tau_le_sStar_prob hd hk hcyc hr hr_dvd hr_max hp heps0 heps1 hm_alpha hn hl
    hl_dvd hs_eq h_side hx
  have hpos : 0 < ((bccGraph d).bondMeasure p).real (⋃ w ∈ C, P w) := by
    rw [hUnion_eq]; exact lt_trans (sq_pos_of_pos (by linarith)) htau
  let Target : Set (BCCBondConfig d) :=
    {ω | ∃ w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
      (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
          (bccTranslateSet (bccSeedBox d rStar) x) ∧
      ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar)
          (bccLastCoord d w + sStar) (bccLastCoord d w + sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar)
            (bccLastCoord d w) (bccLastCoord d w + sStar))
            (bccTranslateSet (bccSeedBox d rStar) w)}
  have hTarget_meas : MeasurableSet Target := by
    have hT_eq : Target = ⋃ w ∈ C, (P w ∩ Q w) := by
      ext ω; simp only [Target, P, Q, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop, hmemC]
      constructor
      · rintro ⟨w, hw, hdvd, hP, z, hz, hz_dvd, hz_sub⟩
        have hzh : bccLastCoord d z = bccLastCoord d w + (sStar : ℤ) := by
          have := (mem_bccAxisBox_iff.mp hz).2.2; omega
        exact ⟨w, ⟨hw, hdvd⟩, hP, z, hz, hz_dvd, by rwa [hzh]⟩
      · rintro ⟨w, ⟨hw, hdvd⟩, hP, z, hz, hz_dvd, hz_sub⟩
        have hzh : bccLastCoord d z = bccLastCoord d w + (sStar : ℤ) := by
          have := (mem_bccAxisBox_iff.mp hz).2.2; omega
        exact ⟨w, hw, hdvd, hP, z, hz, hz_dvd, by rwa [← hzh]⟩
    rw [hT_eq]
    exact MeasurableSet.biUnion C.countable_toSet fun w _ ↦
      (measurableSet_seed_subset_strictTop β _ _ w).inter
        (measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _)
  have hQ_prob : ∀ w ∈ C, (1 - epsStar / 5) ^ 2 < ((bccGraph d).bondMeasure p).real (Q w) :=
    fun w hw ↦ by
      rw [hmemC] at hw
      refine (claim_translation_prob_case1_fixed hd hk hcyc hr hr_dvd hr_max hp heps0 heps1
        hm_alpha hn hl hs_eq ht_dvd h_top hw.1 hw.2).trans_le
        (measureReal_mono ?_ (measure_ne_top _ _))
      rintro ω ⟨z, hz, hz_dvd, hz_sub⟩
      have hzh : bccLastCoord d z = bccLastCoord d w + (sStar : ℤ) := by
        have := (mem_bccAxisBox_iff.mp hz).2.2; omega
      exact ⟨z, hz, hz_dvd, by rwa [hzh]⟩
  have hPQ_sub : ∀ w ∈ C, P w ∩ Q w ⊆ Target := fun w hw ω ⟨hP, z, hz, hz_dvd, hz_sub⟩ ↦ by
    rw [hmemC] at hw
    have hzh : bccLastCoord d z = bccLastCoord d w + (sStar : ℤ) := by
      have := (mem_bccAxisBox_iff.mp hz).2.2; omega
    exact ⟨w, hw.1, hw.2, hP, z, hz, hz_dvd, by rwa [← hzh]⟩
  have hcond := cond_measureReal_gt_of_firstHeightPartition (P := P) (Q := Q) (Target := Target)
    (by omega : 1 ≤ d) C hTarget_meas
    (fun w _ ↦ measurableSet_seed_subset_strictTop β _ _ w)
    (fun w _ ↦ (dependsOnEdges_seed_subset_strictTop β _ _ w).mono
      (bccVertexEdges_mono fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.2))
    (fun w _ ↦ measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _)
    (fun w _ ↦ (dependsOnEdges_exists_strictTop β _ _ _ _ _ _ _ _ _ _).mono
      (bccVertexEdges_mono fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.1))
    hQ_prob hPQ_sub hpos
  rwa [hUnion_eq] at hcond

end ClaimA5

/-! ### 3. Lemma A.2: Case 1 Coupling at $p - \delta$ -/

section LemmaA2

/-- **Case 1 coupling at $p$ (strict-top form)**: for every $x \in B([-l^*, l^*]^{d-2} \times
\{0\} \times \{0\})$, strict-top reachability of some translate $D^* + z$ with $z \in
B([-l^*, l^*]^{d-2} \times [l^*, 2l^*] \times [s^*, 2s^*])$ and $2 \hat{k} \mid z_d$ holds with
probability $> 1 - \epsilon^*$ under $\mathbb{P}_p$. -/
theorem prob_coupling_case1_strictTop {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat)
    (ht_dvd : (2 * kHat) ∣ tStar)
    (h_top : ∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard})
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar 0 0 0 0) :
    1 - epsStar < ((bccGraph d).bondMeasure p).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)} := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let U_ev : Set (BCCBondConfig d) :=
    {ω | ∃ w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
      (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
          (bccTranslateSet (bccSeedBox d rStar) x)}
  let Target₁ : Set (BCCBondConfig d) :=
    {ω | ∃ w ∈ bccAxisBox d lStar (lStar + rStar) (lStar + rStar) 1 sStar,
      (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) (-lStar) (lStar + 2 * rStar) 0 (bccLastCoord d w))
          (bccTranslateSet (bccSeedBox d rStar) x) ∧
      ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar)
          (bccLastCoord d w + sStar) (bccLastCoord d w + sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar)
            (bccLastCoord d w) (bccLastCoord d w + sStar))
            (bccTranslateSet (bccSeedBox d rStar) w)}
  have hU_meas : MeasurableSet U_ev :=
    measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _
  have htau := claim_tau_le_sStar_prob hd hk hcyc hr hr_dvd hr_max hp heps0 heps1 hm_alpha hn hl
    hl_dvd hs_eq h_side hx
  have hcond := claim_translation_prob_case1 hd hk hcyc hr hr_dvd hr_max hp heps0 heps1 hm_alpha
    hn hl hl_dvd hs_eq ht_dvd h_top h_side hx
  have heps_pos : 0 < 1 - epsStar / 5 := by linarith
  have hU_pos : 0 < μ.real U_ev := lt_trans (sq_pos_of_pos heps_pos) htau
  have hmul : (1 - epsStar / 5) ^ 4 < ((μ[|U_ev]).real Target₁) * μ.real U_ev := by
    rw [show (1 - epsStar / 5 : ℝ) ^ 4 = (1 - epsStar / 5) ^ 2 * (1 - epsStar / 5) ^ 2 by ring]
    exact mul_lt_mul' hcond.le htau (sq_nonneg _) ((sq_pos_of_pos heps_pos).trans hcond)
  rw [cond_real_mul_measureReal hU_meas hU_pos] at hmul
  have hsub : Target₁ ∩ U_ev ⊆
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)} := by
    rintro ω ⟨⟨w, hw, _, hP, z, hz, hz_dvd, hQ⟩, _⟩
    have hw_ax := mem_bccAxisBox_iff.mp hw; have hz_ax := mem_bccAxisBox_iff.mp hz
    exact ⟨z, mem_bccAxisBox_iff.mpr ⟨hz_ax.1, hz_ax.2.1, by omega, by omega⟩, hz_dvd,
      bccStrictTopCluster_seed_trans le_rfl (by omega) le_rfl le_rfl (by omega)
        (by omega) (by omega) hP hQ⟩
  have hpow4 : 1 - epsStar < (1 - epsStar / 5) ^ 4 := by
    have : 0 < epsStar * (125 + epsStar * (130 + 20 * (1 - epsStar)) + epsStar ^ 3) / 625 := by
      positivity
    linarith [show (1 - epsStar / 5) ^ 4 - (1 - epsStar) =
      epsStar * (125 + epsStar * (130 + 20 * (1 - epsStar)) + epsStar ^ 3) / 625 by ring]
  exact hpow4.trans (hmul.trans_le (measureReal_mono hsub (measure_ne_top _ _)))

/-- **Lemma A.2 (strict-top form)**: there exists $0 < \delta < p$ such that for all
$x \in B([-l^*, l^*]^{d-2} \times \{0\} \times \{0\})$, strict-top reachability of some
translate $D^* + z$ inside $B([-2l^*, 2l^*]^{d-2} \times [-l^*, 3l^*] \times [0, z_d])$ holds
with probability $> 1 - \epsilon^*$ under $\mathbb{P}_{p - \delta}$. -/
theorem exists_delta_coupling_case1_strictTop {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat)
    (ht_dvd : (2 * kHat) ∣ tStar)
    (h_top : ∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard})
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ x ∈ bccAxisBox d lStar 0 0 0 0,
        1 - epsStar < ((bccGraph d).bondMeasure q).real
          {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccStrictTopCluster ω β
                (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
                (bccTranslateSet (bccSeedBox d rStar) x)} :=
  exists_delta_of_coupling_box hd hp fun _ hx ↦
    prob_coupling_case1_strictTop hd hk hcyc hr hr_dvd hr_max hp heps0 heps1 hm_alpha hn
      hl hl_dvd hs_eq ht_dvd h_top h_side hx

/-- **Lemma A.2**: cluster reachability form at probability $p - \delta$ obtained from
`exists_delta_coupling_case1_strictTop`. -/
theorem exists_delta_coupling_case1 {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case1Alpha d kHat rStar p) ^ mStar < epsStar / 5)
    (hn : mStar * (8 * rStar + 8 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (hs_eq : sStar = tStar + 2 * rStar + 2 * kHat)
    (ht_dvd : (2 * kHat) ∣ tStar)
    (h_top : ∀ u : Fin (d - 1) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccTopOrthant u lStar tStar).ncard})
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 5 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ x ∈ bccAxisBox d lStar 0 0 0 0,
        1 - epsStar < ((bccGraph d).bondMeasure q).real
          {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccBackbendCluster ω β
                (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
                (bccTranslateSet (bccSeedBox d rStar) x)} := by
  obtain ⟨δ, hδ0, hδp, hq⟩ := exists_delta_coupling_case1_strictTop hd hk hcyc hr hr_dvd hr_max hp
    heps0 heps1 hm_alpha hn hl hl_dvd hs_eq ht_dvd h_top h_side
  exact ⟨δ, hδ0, hδp, fun q hq_eq x hx ↦ (hq q hq_eq x hx).trans_le (measureReal_mono
    (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
      ⟨z, hz, hdvd, hsub.trans (bccStrictTopCluster_subset_bccBackbendCluster _ _ _ _)⟩)
    (measure_ne_top _ _))⟩

end LemmaA2

/-! ### 4. Lemma A.7: Case 2 Coupling at $p - \delta$ -/

section LemmaA7

/-- **Case 2 coupling at $p$ (strict-top form)**: in Case 2 ($t^* = 2 r^*$,
$s^* = t^* + 2 \hat{k}$), for every $x \in B([-l^*, l^*]^{d-2} \times \{0\} \times \{0\})$,
strict-top reachability of some translate $D^* + z$ with $z \in B([-l^*, l^*]^{d-2} \times
[l^*, 2l^*] \times [s^*, 2s^*])$ and $2 \hat{k} \mid z_d$ holds with probability $> 1 -
\epsilon^*$ under $\mathbb{P}_p$. -/
theorem prob_coupling_case2_strictTop {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case2Alpha d kHat rStar p) ^ mStar < epsStar / 2)
    (hn : mStar * (8 * rStar + 16 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (ht_eq : tStar = 2 * rStar) (hs_eq : sStar = tStar + 2 * kHat)
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 2 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar 0 0 0 0) :
    1 - epsStar < ((bccGraph d).bondMeasure p).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)} := by
  have h1 := sideFace_singleHop_prob_gt hd hk hcyc hr_dvd hr_max hl hl_dvd
    (tHi := 2 * rStar + 4 * kHat) (hExt := 2 * rStar + 2 * kHat)
    (zLo := sStar) (zHi := 2 * sStar) (ambHi := 3 * (lStar : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (case2Alpha_pos (kHat := kHat) hd hr hp).le (case2Alpha_le_one d kHat rStar p)
    (case2Alpha_def d kHat rStar p ▸ le_rfl) (by linarith) hm_alpha
    (by simpa [show 4 * (2 * rStar + 4 * kHat) + 1 = 8 * rStar + 16 * kHat + 1 by ring] using hn)
    h_side hx
  have hpow2 : 1 - epsStar < (1 - epsStar / 2) ^ 2 := by
    linarith [sq_pos_of_pos heps0, show (1 - epsStar / 2) ^ 2 - (1 - epsStar) = epsStar ^ 2 / 4
      by ring]
  exact hpow2.trans (h1.trans_le (measureReal_mono (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
    ⟨z, bccAxisBox_mono le_rfl (by omega) (by omega) le_rfl le_rfl hz, hdvd, hsub⟩)
    (measure_ne_top _ _)))

/-- **Lemma A.7 (strict-top form)**: there exists $0 < \delta < p$ such that for all
$x \in B([-l^*, l^*]^{d-2} \times \{0\} \times \{0\})$, strict-top reachability of some
translate $D^* + z$ inside $B([-2l^*, 2l^*]^{d-2} \times [-l^*, 3l^*] \times [0, z_d])$ holds
with probability $> 1 - \epsilon^*$ under $\mathbb{P}_{p - \delta}$. -/
theorem exists_delta_coupling_case2_strictTop {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case2Alpha d kHat rStar p) ^ mStar < epsStar / 2)
    (hn : mStar * (8 * rStar + 16 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (ht_eq : tStar = 2 * rStar) (hs_eq : sStar = tStar + 2 * kHat)
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 2 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ x ∈ bccAxisBox d lStar 0 0 0 0,
        1 - epsStar < ((bccGraph d).bondMeasure q).real
          {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccStrictTopCluster ω β
                (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
                (bccTranslateSet (bccSeedBox d rStar) x)} :=
  exists_delta_of_coupling_box hd hp fun _ hx ↦
    prob_coupling_case2_strictTop hd hk hcyc hr hr_dvd hr_max hp heps0 heps1 hm_alpha hn
      hl hl_dvd ht_eq hs_eq h_side hx

/-- **Lemma A.7**: cluster reachability form at probability $p - \delta$ obtained from
`exists_delta_coupling_case2_strictTop`. -/
theorem exists_delta_coupling_case2 {d kHat rStar mStar nStar lStar tStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) {β : BackbendSeq} (hcyc : IsKCyclic kHat β) (hr : 0 < rStar)
    (hr_dvd : (2 * kHat) ∣ rStar) (hr_max : kCyclicMax kHat β ≤ 2 * rStar) {p : unitInterval}
    (hp : 0 < (p : ℝ)) {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hm_alpha : (1 - case2Alpha d kHat rStar p) ^ mStar < epsStar / 2)
    (hn : mStar * (8 * rStar + 16 * kHat + 1) ^ d ≤ nStar) (hl : rStar ≤ lStar)
    (hl_dvd : (2 * kHat) ∣ lStar) (ht_eq : tStar = 2 * rStar) (hs_eq : sStar = tStar + 2 * kHat)
    (h_side : ∀ v : Fin (d - 2) → Bool, 1 - epsStar / 2 < ((bccGraph d).bondMeasure p).real
      {ω | nStar ≤ (bccBackbendCluster ω β (bccCylBox d lStar tStar)
        (bccSeedBox d rStar) ∩ bccPosSideOrthant v lStar tStar).ncard}) :
    ∃ δ : ℝ, 0 < δ ∧ δ < (p : ℝ) ∧ ∀ q : unitInterval, (q : ℝ) = (p : ℝ) - δ →
      ∀ x ∈ bccAxisBox d lStar 0 0 0 0,
        1 - epsStar < ((bccGraph d).bondMeasure q).real
          {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
            (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
              bccBackbendCluster ω β
                (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
                (bccTranslateSet (bccSeedBox d rStar) x)} := by
  obtain ⟨δ, hδ0, hδp, hq⟩ := exists_delta_coupling_case2_strictTop hd hk hcyc hr hr_dvd hr_max hp
    heps0 heps1 hm_alpha hn hl hl_dvd ht_eq hs_eq h_side
  exact ⟨δ, hδ0, hδp, fun q hq_eq x hx ↦ (hq q hq_eq x hx).trans_le (measureReal_mono
    (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
      ⟨z, hz, hdvd, hsub.trans (bccStrictTopCluster_subset_bccBackbendCluster _ _ _ _)⟩)
    (measure_ne_top _ _))⟩

end LemmaA7

/-! ### 5. Parametrized Lemma A.3: Symmetric Two-Step Slab Transition -/

section LemmaA3

private lemma coupling_box_mono {d kHat rStar lStar : ℕ} {β : BackbendSeq} {q : unitInterval}
    {blo₁ bhi₁ clo₁ chi₁ blo₂ bhi₂ clo₂ chi₂ ablo₁ abhi₁ ablo₂ abhi₂ aclo : ℤ}
    {D : Set (BCCVertex d)} {c : ℝ} (hblo : blo₂ ≤ blo₁) (hbhi : bhi₁ ≤ bhi₂)
    (hclo : clo₂ ≤ clo₁) (hchi : chi₁ ≤ chi₂) (hablo : ablo₂ ≤ ablo₁) (habhi : abhi₁ ≤ abhi₂)
    (hlt : c < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar blo₁ bhi₁ clo₁ chi₁, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) ablo₁ abhi₁ aclo (bccLastCoord d z)) D}) :
    c < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar blo₂ bhi₂ clo₂ chi₂, (2 * kHat : ℤ) ∣ bccLastCoord d z ∧
        bccTranslateSet (bccSeedBox d rStar) z ⊆ bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) ablo₂ abhi₂ aclo (bccLastCoord d z)) D} :=
  hlt.trans_le (measureReal_mono (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
    ⟨z, bccAxisBox_mono le_rfl hblo hbhi hclo hchi hz, hdvd,
      hsub.trans (bccStrictTopCluster_mono le_rfl le_rfl
        (bccAxisBox_mono le_rfl hablo habhi le_rfl le_rfl) Set.Subset.rfl)⟩)
    (measure_ne_top _ _))

/-- Positive penultimate shift of strict-top coupling to any base vertex $y$ with $|y_i| \le l^*$
($i < d - 2$), $y_d \ge 0$, and $2\hat{k} \mid y_d$. -/
theorem shift_coupling_pos {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d) (_hk : 0 < kHat)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {q : unitInterval} {epsStar : ℝ}
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    {y : BCCVertex d} (hy_sp : ∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (lStar : ℤ))
    (hy_ht : 0 ≤ bccLastCoord d y) (hy_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d y) :
    1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar (lStar + y.1 ⟨d - 2, by omega⟩)
          (2 * lStar + y.1 ⟨d - 2, by omega⟩)
          (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar + y.1 ⟨d - 2, by omega⟩)
            (3 * lStar + y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) y)} := by
  have hy_even_all := even_of_mem_bccSubgroup_coord_even y ⟨d - 1, by omega⟩
    (by rw [← bccLastCoord_of_pos (by omega)]; exact two_dvd_of_two_mul_dvd_int hy_dvd)
  let v : BCCVertex d := ⟨fun i ↦ if i.1 < d - 2 then 0 else y.1 i, mem_bccSubgroup.mpr fun i j ↦
    by
      have hev (k : Fin d) : (2 : ℤ) ∣ if k.1 < d - 2 then 0 else y.1 k := by
        split_ifs; exacts [dvd_zero _, hy_even_all k]
      have h1 := hev i; have h2 := hev j; omega⟩
  have hv_sp : ∀ i : Fin d, i.1 < d - 2 → v.1 i = 0 := fun i hi ↦ by simp [v, hi]
  have hv_pen : v.1 ⟨d - 2, by omega⟩ = y.1 ⟨d - 2, by omega⟩ := by simp [v]
  have hv_ht : bccLastCoord d v = bccLastCoord d y := by
    rw [bccLastCoord_of_pos (by omega), bccLastCoord_of_pos (by omega)]
    simp [v, show ¬(d - 1 < d - 2) by omega]
  let x₀ : BCCVertex d := y - v
  have hx₀ : x₀ ∈ bccAxisBox d lStar 0 0 0 0 := mem_bccAxisBox_iff.mpr
    ⟨fun i hi ↦ by rw [BCCVertex.sub_val_apply, hv_sp i hi, sub_zero]; exact hy_sp i hi,
      fun _ ↦ by rw [BCCVertex.sub_val_apply, hv_pen, sub_self]; exact ⟨le_rfl, le_rfl⟩,
      by rw [map_sub, hv_ht, sub_self], by rw [map_sub, hv_ht, sub_self]⟩
  let A₀ : Set (BCCBondConfig d) :=
    {ω | ∃ z₀ ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d z₀ ∧ bccTranslateSet (bccSeedBox d rStar) z₀ ⊆
        bccStrictTopCluster ω β
          (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z₀))
          (bccTranslateSet (bccSeedBox d rStar) x₀)}
  have hA₀_meas : MeasurableSet A₀ := measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _
  have hpre : bccBondShift v ⁻¹' A₀ ⊆
      {ω | ∃ z ∈ bccAxisBox d lStar (lStar + y.1 ⟨d - 2, by omega⟩)
          (2 * lStar + y.1 ⟨d - 2, by omega⟩)
          (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar + y.1 ⟨d - 2, by omega⟩)
            (3 * lStar + y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) y)} := by
    rintro ω ⟨z₀, hz₀, hz₀_dvd, hsub₀⟩
    have hz₀_ax := mem_bccAxisBox_iff.mp hz₀; let z := z₀ + v
    have hz_mem : z ∈ bccAxisBox d lStar (lStar + y.1 ⟨d - 2, by omega⟩)
        (2 * lStar + y.1 ⟨d - 2, by omega⟩)
        (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y) := mem_bccAxisBox_iff.mpr
      ⟨fun i hi ↦ by simpa [z, hv_sp i hi] using hz₀_ax.1 i hi,
        fun _ ↦ by have := hz₀_ax.2.1 hd; simp only [z, BCCVertex.add_val_apply, hv_pen]; omega,
        by simp only [z, map_add, hv_ht]; omega, by simp only [z, map_add, hv_ht]; omega⟩
    refine ⟨z, hz_mem, by simp only [z, map_add, hv_ht]; exact dvd_add hz₀_dvd hy_dvd,
      fun w hw ↦ ?_⟩
    have hmem := hsub₀ (by
      rw [mem_bccTranslateSet_iff] at hw ⊢; rwa [show w - v - z₀ = w - (z₀ + v) by abel])
    have hD₀ : ∀ u ∈ bccTranslateSet (bccSeedBox d rStar) x₀, 0 ≤ bccLastCoord d u :=
      fun u hu ↦ by
      rw [mem_bccTranslateSet_iff, mem_bccSeedBox_iff, map_sub] at hu
      have := (mem_bccAxisBox_iff.mp hx₀).2.2.1; omega
    rw [bccStrictTopCluster_bccBondShift_of_isKCyclic hcyc ω _ _ hD₀ (hv_ht ▸ hy_ht)
      (dvd_trans ⟨2, by ring⟩ (hv_ht ▸ hy_dvd)), Set.mem_image] at hmem
    obtain ⟨u, hu, hu_eq⟩ := hmem
    have him_seed : bccTranslateSet (bccTranslateSet (bccSeedBox d rStar) x₀) v =
        bccTranslateSet (bccSeedBox d rStar) y := by
      ext t; simp only [mem_bccTranslateSet_iff, x₀]; rw [show t - v - (y - v) = t - y by abel]
    have him_box : bccTranslateSet
        (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z₀)) v =
        bccAxisBox d (2 * lStar) (-lStar + y.1 ⟨d - 2, by omega⟩)
          (3 * lStar + y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z) := by
      rw [bccTranslateSet_bccAxisBox_eq hd _ _ _ _ _ v hv_sp, hv_pen, hv_ht, zero_add]
      congr 1; simp only [z, map_add, hv_ht]
    rwa [sub_left_injective hu_eq, him_seed, him_box] at hu
  exact (hcoupling x₀ hx₀).trans_le ((measureReal_preimage_bccBondShift q v hA₀_meas).symm ▸
    measureReal_mono hpre (measure_ne_top _ _))

/-- Negative penultimate shift of strict-top coupling obtained by applying `bccSpatialFlipPenult`
to `shift_coupling_pos`. -/
theorem shift_coupling_neg {d kHat rStar lStar sStar : ℕ} (hd : 2 ≤ d) (hk : 0 < kHat)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β) {q : unitInterval} {epsStar : ℝ}
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    {y : BCCVertex d} (hy_sp : ∀ i : Fin d, i.1 < d - 2 → |y.1 i| ≤ (lStar : ℤ))
    (hy_ht : 0 ≤ bccLastCoord d y) (hy_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d y) :
    1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar (-2 * lStar + y.1 ⟨d - 2, by omega⟩)
          (-lStar + y.1 ⟨d - 2, by omega⟩)
          (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar + y.1 ⟨d - 2, by omega⟩)
            (lStar + y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) y)} := by
  let φ := bccSpatialFlipPenult d; let y' := φ y
  have hy'_sp : ∀ i : Fin d, i.1 < d - 2 → |y'.1 i| ≤ (lStar : ℤ) := fun i hi ↦ by
    dsimp only [y']; rw [bccSpatialFlipPenult_val_of_ne y (by omega)]; exact hy_sp i hi
  have hpos := shift_coupling_pos hd hk hcyc hcoupling hy'_sp
    (by simpa [y', φ] using hy_ht) (by simpa [y', φ] using hy_dvd)
  rw [bccSpatialFlipPenult_val_penult hd y, bccLastCoord_bccSpatialFlipPenult] at hpos
  let A' : Set (BCCBondConfig d) :=
    {ω | ∃ z' ∈ bccAxisBox d lStar (lStar + -y.1 ⟨d - 2, by omega⟩)
        (2 * lStar + -y.1 ⟨d - 2, by omega⟩)
        (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y),
      (2 * kHat : ℤ) ∣ bccLastCoord d z' ∧ bccTranslateSet (bccSeedBox d rStar) z' ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-lStar + -y.1 ⟨d - 2, by omega⟩)
          (3 * lStar + -y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z'))
          (bccTranslateSet (bccSeedBox d rStar) y')}
  have hA'_meas : MeasurableSet A' := measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _
  have hpre : bccBondIsoMap φ ⁻¹' A' ⊆
      {ω | ∃ z ∈ bccAxisBox d lStar (-2 * lStar + y.1 ⟨d - 2, by omega⟩)
          (-lStar + y.1 ⟨d - 2, by omega⟩)
          (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar + y.1 ⟨d - 2, by omega⟩)
            (lStar + y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) y)} := by
    rintro ω ⟨z', hz', hz'_dvd, hsub'⟩; let z := φ z'
    have hz_im : φ '' bccAxisBox d lStar (lStar + -y.1 ⟨d - 2, by omega⟩)
        (2 * lStar + -y.1 ⟨d - 2, by omega⟩)
        (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y) =
        bccAxisBox d lStar (-2 * lStar + y.1 ⟨d - 2, by omega⟩) (-lStar + y.1 ⟨d - 2, by omega⟩)
          (sStar + bccLastCoord d y) (2 * sStar + bccLastCoord d y) := by
      rw [bccSpatialFlipPenult_image_bccAxisBox hd]; congr 1 <;> ring
    refine ⟨z, hz_im ▸ ⟨z', hz', rfl⟩, by simpa [z, φ] using hz'_dvd, fun w hw ↦ ?_⟩
    have hφw : φ w ∈ bccTranslateSet (bccSeedBox d rStar) z' := by
      have him := bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox d rStar z
      dsimp only [z, φ] at him; rw [bccSpatialFlipPenult_involutive d z'] at him
      exact him ▸ ⟨w, hw, rfl⟩
    have hmem := hsub' hφw
    rw [bccStrictTopCluster_bccBondIsoMap φ (bccLastCoord_bccSpatialFlipPenult d),
      Set.mem_image] at hmem
    obtain ⟨u, hu, hu_eq⟩ := hmem
    have him_amb : φ '' bccAxisBox d (2 * lStar) (-lStar + -y.1 ⟨d - 2, by omega⟩)
        (3 * lStar + -y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z') =
        bccAxisBox d (2 * lStar) (-3 * lStar + y.1 ⟨d - 2, by omega⟩)
          (lStar + y.1 ⟨d - 2, by omega⟩) (bccLastCoord d y) (bccLastCoord d z) := by
      rw [bccSpatialFlipPenult_image_bccAxisBox hd,
        show bccLastCoord d z = bccLastCoord d z' by simp [z, φ]]
      congr 1 <;> ring
    have him_seed : φ '' bccTranslateSet (bccSeedBox d rStar) y' =
        bccTranslateSet (bccSeedBox d rStar) y := by
      simpa [y', φ] using bccSpatialFlipPenult_image_bccTranslateSet_bccSeedBox d rStar y'
    rwa [show u = w by simpa [φ] using congrArg φ hu_eq, him_amb, him_seed] at hu
  exact hpos.trans_le ((measureReal_preimage_bccBondIsoMap q φ hA'_meas).symm ▸
    measureReal_mono hpre (measure_ne_top _ _))

private lemma transition_two_step_of_bounds {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    {x : BCCVertex d} (hx_le : bccLastCoord d x ≤ (sStar : ℤ))
    (bloC bhiC : ℤ) (hbloC : -(lStar : ℤ) ≤ bloC) (hbhiC : bhiC ≤ 3 * (lStar : ℤ))
    (hstep1 : 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ w ∈ bccAxisBox d lStar bloC bhiC sStar (3 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
            (bccLastCoord d x) (bccLastCoord d w)) (bccTranslateSet (bccSeedBox d rStar) x)}) :
    (1 - epsStar) ^ 2 < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar) (2 * sStar) (4 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
            (bccLastCoord d x) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) x)} := by
  classical
  let μ := (bccGraph d).bondMeasure q
  let C : Finset (BCCVertex d) := (bccAxisFinBox d lStar bloC bhiC sStar (2 * sStar)).filter
    fun w ↦ (2 * kHat : ℤ) ∣ bccLastCoord d w
  have hmemC (w : BCCVertex d) : w ∈ C ↔
      w ∈ bccAxisBox d lStar bloC bhiC sStar (2 * sStar) ∧ (2 * kHat : ℤ) ∣ bccLastCoord d w := by
    rw [Finset.mem_filter, ← Finset.mem_coe, coe_bccAxisFinBox hd]
  let A_hi : Set (BCCBondConfig d) :=
    {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar) (2 * sStar) (3 * sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
          (bccLastCoord d x) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) x)}
  let P : BCCVertex d → Set (BCCBondConfig d) := fun w ↦
    {ω | bccTranslateSet (bccSeedBox d rStar) w ⊆ bccStrictTopCluster ω β
      (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar) (bccLastCoord d x) (bccLastCoord d w))
      (bccTranslateSet (bccSeedBox d rStar) x)}
  let Q : BCCVertex d → Set (BCCBondConfig d) := fun w ↦
    {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar)
        (sStar + bccLastCoord d w) (2 * sStar + bccLastCoord d w),
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
          (bccLastCoord d w) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) w)}
  let Target : Set (BCCBondConfig d) :=
    {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar) (2 * sStar) (4 * sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
          (bccLastCoord d x) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) x)}
  have hQ_prob : ∀ w ∈ C, 1 - epsStar < μ.real (Q w) := fun w hw ↦ by
    rw [hmemC] at hw; have hw_ax := mem_bccAxisBox_iff.mp hw.1; have hw_pen := hw_ax.2.1 hd
    by_cases hpen : w.1 ⟨d - 2, by omega⟩ ≤ (lStar : ℤ)
    · exact coupling_box_mono (by omega) (by omega) le_rfl le_rfl (by omega) (by omega)
        (shift_coupling_pos hd hk hcyc hcoupling hw_ax.1 (by omega) hw.2)
    · exact coupling_box_mono (by omega) (by omega) le_rfl le_rfl (by omega) (by omega)
        (shift_coupling_neg hd hk hcyc hcoupling hw_ax.1 (by omega) hw.2)
  have hPQ_sub : ∀ w ∈ C, P w ∩ Q w ⊆ Target := fun w hw ω ⟨hP, z, hz, hdvd, hQ⟩ ↦ by
    rw [hmemC] at hw; have hw_ax := mem_bccAxisBox_iff.mp hw.1
    have hz_ax := mem_bccAxisBox_iff.mp hz
    exact ⟨z, mem_bccAxisBox_iff.mpr ⟨hz_ax.1, hz_ax.2.1, by omega, by omega⟩, hdvd,
      bccStrictTopCluster_seed_trans le_rfl le_rfl le_rfl le_rfl
        (by omega) (by omega) le_rfl hP hQ⟩
  have hStep_sub : {ω | ∃ w ∈ bccAxisBox d lStar bloC bhiC sStar (3 * sStar),
      (2 * kHat : ℤ) ∣ bccLastCoord d w ∧ bccTranslateSet (bccSeedBox d rStar) w ⊆
        bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
          (bccLastCoord d x) (bccLastCoord d w))
          (bccTranslateSet (bccSeedBox d rStar) x)} ⊆ A_hi ∪ ⋃ w ∈ C, P w := by
    rintro ω ⟨w, hw, hdvd, hsub⟩
    have hw_ax := mem_bccAxisBox_iff.mp hw; have hpen := hw_ax.2.1 hd
    by_cases hhi : 2 * (sStar : ℤ) ≤ bccLastCoord d w
    · exact Or.inl ⟨w, mem_bccAxisBox_iff.mpr
        ⟨hw_ax.1, fun _ ↦ ⟨by omega, by omega⟩, hhi, hw_ax.2.2.2⟩, hdvd, hsub⟩
    · exact Or.inr (Set.mem_biUnion ((hmemC _).mpr
        ⟨mem_bccAxisBox_iff.mpr ⟨hw_ax.1, hw_ax.2.1, hw_ax.2.2.1, by omega⟩, hdvd⟩) hsub)
  have hU_gt : 1 - epsStar < μ.real (A_hi ∪ ⋃ w ∈ C, P w) :=
    hstep1.trans_le (measureReal_mono hStep_sub (measure_ne_top _ _))
  have hgt := measureReal_gt_of_firstHeightPartition_union (P := P) (Q := Q) (Target := Target)
    (by omega : 1 ≤ d) C (by linarith : 1 - epsStar < 1)
    (measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _)
    (measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _)
    (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
      ⟨z, bccAxisBox_mono le_rfl le_rfl le_rfl le_rfl (by omega) hz, hdvd, hsub⟩)
    (fun w _ ↦ measurableSet_seed_subset_strictTop β _ _ w)
    (fun w _ ↦ (dependsOnEdges_seed_subset_strictTop β _ _ w).mono
      (bccVertexEdges_mono fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.2))
    (fun w _ ↦ measurableSet_exists_strictTop hd β _ _ _ _ _ _ _ _ _ _)
    (fun w _ ↦ (dependsOnEdges_exists_strictTop β _ _ _ _ _ _ _ _ _ _).mono
      (bccVertexEdges_mono fun u hu ↦ (mem_bccAxisBox_iff.mp hu).2.2.1))
    hQ_prob hPQ_sub (lt_trans (by linarith) hU_gt)
  exact (by rw [sq]; exact mul_lt_mul_of_pos_left hU_gt (by linarith) :
    (1 - epsStar) ^ 2 < (1 - epsStar) * μ.real (A_hi ∪ ⋃ w ∈ C, P w)).trans hgt

/-- **Parametrized Lemma A.3 (strict-height strict-top form)**: same conclusion as
`transition_of_coupling_strictTop` with the target height additionally strictly above
`bccLastCoord d x`. -/
theorem transition_of_coupling_strictTop_lt {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar (-2 * lStar) (2 * lStar) 0 (2 * sStar))
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ 2 < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar)
          (max (2 * sStar) (bccLastCoord d x + 1)) (4 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
            (bccLastCoord d x) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) x)} := by
  have hx_ax := mem_bccAxisBox_iff.mp hx; have hx_pen := hx_ax.2.1 hd
  have hsq : (1 - epsStar) ^ 2 < 1 - epsStar := by nlinarith
  have hpos := shift_coupling_pos hd hk hcyc hcoupling hx_ax.1 hx_ax.2.2.1 hx_dvd
  have hneg := shift_coupling_neg hd hk hcyc hcoupling hx_ax.1 hx_ax.2.2.1 hx_dvd
  by_cases hhi : (sStar : ℤ) ≤ bccLastCoord d x
  · by_cases hpen : x.1 ⟨d - 2, by omega⟩ ≤ (lStar : ℤ)
    · exact hsq.trans (coupling_box_mono (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hpos)
    · exact hsq.trans (coupling_box_mono (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hneg)
  · rw [show max (2 * (sStar : ℤ)) (bccLastCoord d x + 1) = 2 * (sStar : ℤ) by omega]
    by_cases hpen0 : x.1 ⟨d - 2, by omega⟩ ≤ 0
    · exact transition_two_step_of_bounds hd hk hs hcyc heps0 heps1 hcoupling (by omega)
        (-lStar) (2 * lStar) le_rfl (by omega) (coupling_box_mono (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) hpos)
    · by_cases hpen1 : x.1 ⟨d - 2, by omega⟩ ≤ (lStar : ℤ)
      · exact transition_two_step_of_bounds hd hk hs hcyc heps0 heps1 hcoupling (by omega)
          lStar (3 * lStar) (by omega) le_rfl (coupling_box_mono (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hpos)
      · exact transition_two_step_of_bounds hd hk hs hcyc heps0 heps1 hcoupling (by omega)
          (-lStar) lStar le_rfl (by omega) (coupling_box_mono (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) hneg)

/-- **Parametrized Lemma A.3 (strict-top form)**: from `hcoupling` on
$B([-l^*, l^*]^{d-2} \times \{0\} \times \{0\})$, every
$x \in B([-l^*, l^*]^{d-2} \times [-2l^*, 2l^*] \times [0, 2s^*])$ with $2\hat{k} \mid x_d$
reaches a seed translate at height $z_d \in [2s^*, 4s^*]$ with $z_{d-2} \in [-l^*, 3l^*]$ in
strict-top cluster with probability $> (1 - \epsilon^*)^2$. -/
theorem transition_of_coupling_strictTop {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar (-2 * lStar) (2 * lStar) 0 (2 * sStar))
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ 2 < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar) (2 * sStar) (4 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
            (bccLastCoord d x) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) x)} :=
  (transition_of_coupling_strictTop_lt hd hk hs hcyc heps0 heps1 hcoupling hx hx_dvd).trans_le
    (measureReal_mono (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
      ⟨z, bccAxisBox_mono le_rfl le_rfl le_rfl (le_max_left _ _) le_rfl hz, hdvd, hsub⟩)
      (measure_ne_top _ _))

/-- **Parametrized Lemma A.3**: cluster reachability form of the two-step slab transition lemma
shared by Case 1 and Case 2. -/
theorem transition_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hs : 0 < sStar) {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    {x : BCCVertex d} (hx : x ∈ bccAxisBox d lStar (-2 * lStar) (2 * lStar) 0 (2 * sStar))
    (hx_dvd : (2 * kHat : ℤ) ∣ bccLastCoord d x) :
    (1 - epsStar) ^ 2 < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar (-lStar) (3 * lStar) (2 * sStar) (4 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccBackbendCluster ω β (bccAxisBox d (2 * lStar) (-3 * lStar) (4 * lStar)
            (bccLastCoord d x) (bccLastCoord d z)) (bccTranslateSet (bccSeedBox d rStar) x)} :=
  (transition_of_coupling_strictTop hd hk hs hcyc heps0 heps1 hcoupling hx hx_dvd).trans_le
    (measureReal_mono (fun _ ⟨z, hz, hdvd, hsub⟩ ↦
      ⟨z, hz, hdvd, hsub.trans (bccStrictTopCluster_subset_bccBackbendCluster _ _ _ _)⟩)
      (measure_ne_top _ _))

end LemmaA3

end Papers.arxiv_2108_10025
