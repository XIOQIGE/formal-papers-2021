module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunping Wang, "Weighted mean topological
   dimension", arXiv:2109.11786 (v1), https://arxiv.org/abs/2109.11786, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124524. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11786.ShiftExample

/-!
# Cube-Realization and Volume-Threshold Counterexamples

This module establishes genuine-carrier counterexamples for the intermediate steps in the proof of
Theorem `\ref{thm1}` in `main.tex` (`arXiv:2109.11786v1`, lines
313–391):

1. **Ambient `X 0`-Lipschitz weights (`main.tex` lines 313–360)**: constructs a two-level compact
   metric shift tower `[0, 1]^ℤ → Unit` with `a = (1, 2)` and `weightedMetricMeanDim = 1` together
   with a `1`-Lipschitz `[0, 1]`-valued map on `X 0` whose `3N`-step orbit evaluations surject onto
   `(0, 1)^{3N}` (`not_claim_1_5_13_of_ambient_weights`).
2. **Continuity in Claim `\ref{1.5.4}` (`main.tex` lines 381–391)**: exhibits a continuous
   cover-compatible map `F : [0, 1] → [0, 1]^1` and a `(0, 1)`-preserving map `ρ` whose composition
   `ρ ∘ F` is not cover-compatible (`not_claim_1_5_4_without_continuity`).
3. **Volume exponent `(2 C_L)^{2D}` (`main.tex` lines 350, 375–377)**: exhibits on `[0, 1]` with
   `D = weightedMetricMeanDim = 0` that `δ = 1 / 4` satisfies both selection inequalities at
   `R_sum = 1, C_L = 2, ε = 2` while the volume bound equals `8^N ≥ 1` for all `N ≥ 1`
   (`not_claim_1_5_13_volume_bound_of_two_mul_D`).

## Main declarations

- `Papers.arxiv_2109_11786.not_claim_1_5_13_of_ambient_weights`.
- `Papers.arxiv_2109_11786.not_claim_1_5_4_without_continuity`.
- `Papers.arxiv_2109_11786.not_claim_1_5_13_volume_bound_of_two_mul_D`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 313–409).

## Formalization Notes

- `main.tex` (`arXiv:2109.11786v1`, lines 313–360, 381–391):
  `not_claim_1_5_13_of_ambient_weights`, `not_claim_1_5_4_without_continuity`, and
  `not_claim_1_5_13_volume_bound_of_two_mul_D`.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ExpGrowth ENNReal
open scoped Topology NNReal ENNReal

@[instance_reducible]
private def unitMetricSpace : MetricSpace Unit :=
  MetricSpace.ofDistTopology (fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ by norm_num)
    (fun s ↦ ⟨fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp_all⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun _ _ _ ↦ rfl)

section ErratumThree

private abbrev AmbientTowerSpace : Fin 2 → Type
  | ⟨0, _⟩ => ℤ → Set.Icc (0 : ℝ) 1
  | ⟨1, _⟩ => Unit

private instance instTopologicalSpaceAmbientTowerSpace :
    ∀ i : Fin 2, TopologicalSpace (AmbientTowerSpace i)
  | ⟨0, _⟩ => Pi.topologicalSpace
  | ⟨1, _⟩ => instTopologicalSpacePUnit

@[instance_reducible]
private noncomputable def ambientTowerMetric : ∀ i : Fin 2, MetricSpace (AmbientTowerSpace i)
  | ⟨0, _⟩ => shiftWeightedMetricSpace (Set.Icc (0 : ℝ) 1)
  | ⟨1, _⟩ => unitMetricSpace

private def ambientTowerMap : ∀ i : Fin 2, AmbientTowerSpace i → AmbientTowerSpace i
  | ⟨0, _⟩ => twoSidedShift (Set.Icc (0 : ℝ) 1)
  | ⟨1, _⟩ => id

private def ambientTowerFactor :
    ∀ i : Fin 1, AmbientTowerSpace i.castSucc → AmbientTowerSpace i.succ
  | ⟨0, _⟩ => fun _ ↦ ()

private def ambientTowerWeight : Fin 2 → ℝ := ![1, 2]

private lemma ambientTower_hd :
    ∀ i : Fin 2, instTopologicalSpaceAmbientTowerSpace i =
        (ambientTowerMetric i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  intro i; rcases i with ⟨_ | _ | _, hi⟩
  · rfl
  · exact @Subsingleton.elim (TopologicalSpace Unit) _ _ _
  · omega

private lemma ambientTower_continuous :
    (∀ i : Fin 2, Continuous (ambientTowerMap i)) ∧
      (∀ i : Fin 1, Continuous (ambientTowerFactor i)) := by
  refine ⟨fun i ↦ ?_, fun i ↦ by obtain rfl := Fin.eq_zero i; exact continuous_const⟩
  rcases i with ⟨_ | _ | _, hi⟩
  · exact (twoSidedShift (Set.Icc (0 : ℝ) 1)).continuous
  · exact continuous_id
  · omega

private lemma ambientTower_horizon_zero (n : ℕ) :
    weightedHorizon ambientTowerWeight 0 n = n := by
  rw [weightedHorizon_def, weightPrefixSum_zero]
  change Nat.ceil ((1 : ℝ) * (n : ℝ)) = n; rw [one_mul, Nat.ceil_natCast]

private lemma ambientTower_horizon_one (n : ℕ) :
    weightedHorizon ambientTowerWeight 1 n = 3 * n := by
  rw [weightedHorizon_def]
  have hsum : weightPrefixSum ambientTowerWeight 1 = 3 := by
    have h := weightPrefixSum_succ ambientTowerWeight 0
    rw [Fin.castSucc_zero, weightPrefixSum_zero] at h
    change weightPrefixSum ambientTowerWeight 1 = (1 : ℝ) + 2 at h; linarith
  rw [hsum, show (3 : ℝ) * (n : ℝ) = ((3 * n : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]

private lemma ambientTower_mdim_le_one :
    weightedMetricMeanDim ambientTowerMetric ambientTowerMap ambientTowerFactor
      ambientTowerWeight ≤ 1 := by
  rw [weightedMetricMeanDim_eq_liminf_span ambientTowerMetric ambientTowerMap ambientTowerFactor
    ambientTower_hd ambientTower_continuous.1 ambientTower_continuous.2 ambientTowerWeight]
  simpa using liminf_rate_div_neg_log_le _ 1 fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    let K : ℕ := Nat.floor (6 / ε) + 1
    obtain ⟨l, hl⟩ := exists_two_div_two_pow_lt (half_pos hε0)
    have hcard_bound : ∀ n : ℕ, 1 ≤ n →
        weightedSpanMincard ambientTowerMetric ambientTowerMap ambientTowerFactor
          ambientTowerWeight n ε Set.univ ≤ ((K ^ (2 * l) * K ^ n : ℕ) : ℕ∞) := fun n _ ↦ by
      classical
      let W : Set ℤ := {m : ℤ | -(l : ℤ) ≤ m ∧ m < (n : ℤ) + (l : ℤ)}
      have hW_fin : W.Finite := (Set.finite_Ico (-(l : ℤ)) ((n : ℤ) + l)).subset
        fun _ hm ↦ ⟨hm.1, hm.2⟩
      let _ : Fintype W := hW_fin.fintype
      have hW_card : Fintype.card W = n + 2 * l := by
        rw [Fintype.card_of_subtype (Finset.Ico (-(l : ℤ)) ((n : ℤ) + l))
          (fun m ↦ by simp [W]), Int.card_Ico]; omega
      let gridVal : Fin K → Set.Icc (0 : ℝ) 1 := fun k ↦
        ⟨min 1 ((k.1 : ℝ) * (ε / 6)), le_min zero_le_one (by positivity), min_le_left _ _⟩
      let build : (W → Fin K) → AmbientTowerSpace 0 := fun u m ↦
        if hm : m ∈ W then gridVal (u ⟨m, hm⟩) else ⟨0, le_rfl, zero_le_one⟩
      let F : Finset (AmbientTowerSpace 0) := Finset.univ.image build
      have hspan : IsWeightedSpanning ambientTowerMetric ambientTowerMap ambientTowerFactor
          ambientTowerWeight n ε Set.univ F := by
        intro x _
        choose f hf using fun m : W ↦ approx_Icc_grid hε0 (x m.1)
        refine ⟨build f, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        rw [weightedBowenDist_le_iff _ _ _ hε0.le]
        intro i j hj
        rcases i with ⟨_ | _ | _, hi⟩
        · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, ambientTower_horizon_zero] at hj
          rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, towerProj_zero_apply]
          change shiftWeightedDist ((twoSidedShift _)^[j] x) ((twoSidedShift _)^[j] (build f)) ≤ ε
          refine shiftWeightedDist_le_of_coord_le diam_Icc_zero_one_le hε0 hl _ _ fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm; have hmW : m + (j : ℤ) ∈ W := ⟨by omega, by omega⟩
          rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, Subtype.dist_eq,
            Real.dist_eq]
          simpa [build, hmW, gridVal] using hf ⟨m + (j : ℤ), hmW⟩
        · change @dist Unit unitMetricSpace.toPseudoMetricSpace.toDist () () ≤ ε
          rw [dist_self]; exact hε0.le
        · omega
      refine (weightedSpanMincard_le_card hspan).trans (Nat.cast_le.mpr ?_)
      calc F.card ≤ Fintype.card (W → Fin K) := Finset.card_image_le.trans (by simp)
        _ = K ^ (2 * l) * K ^ n := by
            rw [Fintype.card_fun, Fintype.card_fin, hW_card, Nat.add_comm n (2 * l), pow_add]
    rw [weightedSpanRate_def]
    simpa using expGrowthSup_le_ofReal_log_of_pow_bound (Nat.succ_pos _) hcard_bound

private lemma one_le_ambientTower_mdim :
    1 ≤ weightedMetricMeanDim ambientTowerMetric ambientTowerMap ambientTowerFactor
      ambientTowerWeight := by
  rw [weightedMetricMeanDim_eq_liminf_sep ambientTowerMetric ambientTowerMap ambientTowerFactor
    ambientTower_hd ambientTower_continuous.1 ambientTower_continuous.2 ambientTowerWeight]
  simpa using le_liminf_rate_div_neg_log _ 1 fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1; let Q : ℕ := Nat.floor (1 / (2 * ε))
    have hcard_ge : ∀ n : ℕ, 1 ≤ n →
        (((Q + 1) ^ n : ℕ) : ℕ∞) ≤
          weightedSepMaxcard ambientTowerMetric ambientTowerMap ambientTowerFactor
            ambientTowerWeight n ε Set.univ := fun n _ ↦ by
      classical
      let embed : (Fin n → Fin (Q + 1)) → AmbientTowerSpace 0 := fun u m ↦
        if hm : 0 ≤ m ∧ m < (n : ℤ) then
          ⟨((u ⟨m.toNat, by omega⟩).1 : ℝ) * (2 * ε), grid_mul_mem_Icc hε0 rfl _⟩
        else ⟨0, le_rfl, zero_le_one⟩
      have hinj : Function.Injective embed := fun u₁ u₂ heq ↦ by
        ext j
        have h := congrArg (fun x : AmbientTowerSpace 0 ↦ (x (j.1 : ℤ) : ℝ)) heq
        have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
        simp only [embed, dite_eq_left hcond] at h
        exact_mod_cast mul_right_cancel₀ (by positivity : (2 * ε : ℝ) ≠ 0) h
      let E : Finset (AmbientTowerSpace 0) := Finset.univ.image embed
      have hsep : IsWeightedSeparated ambientTowerMetric ambientTowerMap ambientTowerFactor
          ambientTowerWeight n ε Set.univ E := by
        refine ⟨Set.subset_univ _, fun x hx y hy hxy ↦ ?_⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨u₂, _, rfl⟩
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg embed h))
        have hj_hor : j.1 < weightedHorizon ambientTowerWeight 0 n := by
          rw [ambientTower_horizon_zero]; exact j.2
        have hle := dist_iterate_towerProj_le_weightedBowenDist ambientTowerMetric ambientTowerMap
          ambientTowerFactor (a := ambientTowerWeight) (n := n) (i := 0) (j := j.1) hj_hor
          (embed u₁) (embed u₂)
        have hcoord := div_two_pow_le_shiftWeightedDist
          ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.1] (embed u₁))
          ((twoSidedShift (Set.Icc (0 : ℝ) 1))^[j.1] (embed u₂)) 0
        rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, zero_add, Int.natAbs_zero,
          pow_zero, div_one, Subtype.dist_eq, Real.dist_eq] at hcoord
        have hcond : (0 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
        have hj_fin : (⟨(j.1 : ℤ).toNat, by omega⟩ : Fin n) = j := Fin.ext (Int.toNat_natCast j.1)
        simp only [embed, dite_eq_left hcond, hj_fin] at hcoord
        simp only [towerProj_zero_apply] at hle
        change shiftWeightedDist ((twoSidedShift _)^[j.1] (embed u₁))
          ((twoSidedShift _)^[j.1] (embed u₂)) ≤ _ at hle
        linarith [two_mul_eps_le_grid_dist hε0 hj]
      calc (((Q + 1) ^ n : ℕ) : ℕ∞) = ((E.card : ℕ) : ℕ∞) := by
            congr 1; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_fin]
        _ ≤ weightedSepMaxcard ambientTowerMetric ambientTowerMap ambientTowerFactor
              ambientTowerWeight n ε Set.univ := hsep.card_le_weightedSepMaxcard
    rw [weightedSepRate_def]
    simpa [Q] using ofReal_log_le_expGrowthSup_of_pow_bound (Nat.succ_pos _) hcard_ge

/-- Constructs a two-level compact metric shift tower of weighted metric mean dimension `1`
together with a `1`-Lipschitz `[0, 1]`-valued coordinate map on the base space `X 0` whose
`weightedHorizon a 1 N`-step orbit evaluations surject onto `(0, 1)^{3 * N}` for every `N ≥ 1`,
demonstrating that coordinate weights at tower level `i` must factor through `X i` rather than
only being Lipschitz on the ambient space `X 0`. -/
theorem not_claim_1_5_13_of_ambient_weights :
    ∃ (m : ℕ) (X : Fin (m + 1) → Type) (instTop : ∀ i, TopologicalSpace (X i))
      (d : ∀ i, MetricSpace (X i)) (T : ∀ i, X i → X i)
      (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ) (w : X 0 → ℝ),
      1 ≤ m ∧ (∀ i, @CompactSpace (X i) (instTop i)) ∧
      (∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) ∧
      (∀ i, @Continuous _ _ (instTop i) (instTop i) (T i)) ∧
      (∀ i, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i)) ∧
      (∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ)) ∧
      0 < a 0 ∧ (∀ i : Fin m, 0 ≤ a i.succ) ∧
      @weightedMetricMeanDim m X (instTop 0) d T π a = 1 ∧
      (@LipschitzWith (X 0) ℝ (d 0).toPseudoEMetricSpace _ 1 w) ∧
      (∀ x, w x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ S : Finset (Fin (weightedHorizon a (1 : Fin (m + 1)) N)),
          ((1 : ℝ) + 1 / 2) * (N : ℝ) ≤ (S.card : ℝ) ∧
          ∀ ξ : Fin (weightedHorizon a (1 : Fin (m + 1)) N) → ℝ,
            (∀ c, ξ c ∈ Set.Ioo (0 : ℝ) 1) →
            ∃ x : X 0, ∀ c ∈ S, w ((T 0)^[c.1] x) = ξ c := by
  let w : AmbientTowerSpace 0 → ℝ := fun x ↦ (x 0 : ℝ)
  have hcomp : ∀ i : Fin 2, CompactSpace (AmbientTowerSpace i) := fun i ↦ by
    rcases i with ⟨_ | _ | _, hi⟩
    · exact @Pi.compactSpace _ _ (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    · exact @Subsingleton.compactSpace Unit instTopologicalSpacePUnit _
    · omega
  have hsem : ∀ i : Fin 1, Function.Semiconj (ambientTowerFactor i)
      (ambientTowerMap i.castSucc) (ambientTowerMap i.succ) := fun i _ ↦ by
    obtain rfl := Fin.eq_zero i; rfl
  have hmdim : weightedMetricMeanDim ambientTowerMetric ambientTowerMap ambientTowerFactor
      ambientTowerWeight = 1 := le_antisymm ambientTower_mdim_le_one one_le_ambientTower_mdim
  have hlip : @LipschitzWith (AmbientTowerSpace 0) ℝ
      (ambientTowerMetric 0).toPseudoEMetricSpace _ 1 w := by
    refine @LipschitzWith.of_dist_le_mul (AmbientTowerSpace 0) ℝ
      (ambientTowerMetric 0).toPseudoMetricSpace _ 1 w fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have h0 := div_two_pow_le_shiftWeightedDist x y 0
    rw [Int.natAbs_zero, pow_zero, div_one, Subtype.dist_eq, Real.dist_eq] at h0; exact h0
  refine ⟨1, AmbientTowerSpace, instTopologicalSpaceAmbientTowerSpace, ambientTowerMetric,
    ambientTowerMap, ambientTowerFactor, ambientTowerWeight, w, le_rfl, hcomp, ambientTower_hd,
    ambientTower_continuous.1, ambientTower_continuous.2, hsem,
    by norm_num [ambientTowerWeight], fun i ↦ by
      obtain rfl := Fin.eq_zero i; norm_num [ambientTowerWeight],
    hmdim, hlip, fun x ↦ (x 0).2, fun N hN ↦ ?_⟩
  refine ⟨Finset.univ, ?_, fun ξ hξ ↦ ?_⟩
  · rw [Finset.card_fin, ambientTower_horizon_one]; push_cast
    linarith [show (0 : ℝ) ≤ N by exact_mod_cast Nat.zero_le N]
  · let x : AmbientTowerSpace 0 := fun m ↦
      if hm : 0 ≤ m ∧ m < (weightedHorizon ambientTowerWeight 1 N : ℤ) then
        ⟨ξ ⟨m.toNat, by omega⟩, (hξ _).1.le, (hξ _).2.le⟩
      else ⟨0, le_rfl, zero_le_one⟩
    refine ⟨x, fun c _ ↦ ?_⟩
    change (((twoSidedShift (Set.Icc (0 : ℝ) 1))^[c.1] x 0 : Set.Icc (0 : ℝ) 1) : ℝ) = ξ c
    rw [twoSidedShift_iterate_apply, zero_add]
    have hcond : (0 : ℤ) ≤ (c.1 : ℤ) ∧
        (c.1 : ℤ) < (weightedHorizon ambientTowerWeight 1 N : ℤ) := ⟨by omega, by omega⟩
    have hc_fin :
        (⟨(c.1 : ℤ).toNat, by omega⟩ : Fin (weightedHorizon ambientTowerWeight 1 N)) = c :=
      Fin.ext (Int.toNat_natCast c.1)
    simp only [x, dite_eq_left hcond, hc_fin]

/-- Disproof of cover compatibility without continuity: exhibits a continuous map `F : [0, 1] →
(Fin 1 → ℝ)` compatible with a binary open cover `α` and a discontinuous map `ρ : (Fin 1 → ℝ) →
(Fin 1 → ℝ)` preserving `[0, 1]^1` and fixing both `0` and `1` coordinatewise, yet `¬
Topology.IsCoverCompatible (ρ ∘ F) α`. -/
theorem not_claim_1_5_4_without_continuity :
    ∃ (F : Set.Icc (0 : ℝ) 1 → (Fin 1 → ℝ))
      (ρ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (α : Finset (Set (Set.Icc (0 : ℝ) 1))),
      (∀ U ∈ α, IsOpen U) ∧ (⋃ U ∈ α, U) = Set.univ ∧
      Topology.IsCoverCompatible F α ∧
      (∀ x, ∀ i : Fin 1, F x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ξ : Fin 1 → ℝ, (∀ i, ξ i ∈ Set.Icc (0 : ℝ) 1) →
        ∀ i, ρ ξ i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ ξ : Fin 1 → ℝ, ∀ a ∈ ({(0 : ℝ), 1} : Set ℝ), ∀ i : Fin 1,
        ξ i = a → ρ ξ i = a) ∧
      ¬ Topology.IsCoverCompatible (ρ ∘ F) α := by
  classical
  let F : Set.Icc (0 : ℝ) 1 → (Fin 1 → ℝ) := fun x _ ↦ (x : ℝ)
  let ρ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun ξ _ ↦
    if ξ 0 = 0 then 0 else if ξ 0 = 1 then 1 else 1 / 2
  let U₀ : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) < 1}
  let U₁ : Set (Set.Icc (0 : ℝ) 1) := {x | (0 : ℝ) < x}
  let α : Finset (Set (Set.Icc (0 : ℝ) 1)) := {U₀, U₁}
  have hα_open : ∀ U ∈ α, IsOpen U := fun U hU ↦
    (Finset.mem_insert.mp hU).elim (fun h ↦ h ▸ isOpen_lt continuous_subtype_val continuous_const)
      fun h ↦ (Finset.mem_singleton.mp h) ▸ isOpen_lt continuous_const continuous_subtype_val
  have hα_cov : (⋃ U ∈ α, U) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : (x : ℝ) < 1
    · exact Set.mem_iUnion₂.mpr ⟨U₀, Finset.mem_insert_self _ _, hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨U₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        lt_of_lt_of_le zero_lt_one (not_lt.mp hx)⟩
  have hF_compat : Topology.IsCoverCompatible F α := by
    let V₀ : Set (Fin 1 → ℝ) := {ξ | ξ 0 < 1}; let V₁ : Set (Fin 1 → ℝ) := {ξ | 0 < ξ 0}
    refine Topology.isCoverCompatible_iff.mpr
      ⟨continuous_pi fun _ ↦ continuous_subtype_val, {V₀, V₁}, fun V hV ↦ ?_, ?_, fun V hV ↦ ?_⟩
    · exact (Finset.mem_insert.mp hV).elim (fun h ↦ h ▸ isOpen_lt (continuous_apply 0)
        continuous_const) fun h ↦ (Finset.mem_singleton.mp h) ▸ isOpen_lt continuous_const
        (continuous_apply 0)
    · rintro _ ⟨x, rfl⟩
      by_cases hx : (x : ℝ) < 1
      · exact Set.mem_iUnion₂.mpr ⟨V₀, Finset.mem_insert_self _ _, hx⟩
      · exact Set.mem_iUnion₂.mpr ⟨V₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          lt_of_lt_of_le zero_lt_one (not_lt.mp hx)⟩
    · exact (Finset.mem_insert.mp hV).elim (fun h ↦ h ▸ ⟨U₀, Finset.mem_insert_self _ _,
        fun _ hx ↦ hx⟩) fun h ↦ (Finset.mem_singleton.mp h) ▸ ⟨U₁, Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _), fun _ hx ↦ hx⟩
  have hnot_cont : ¬ Continuous (ρ ∘ F) := fun hcont ↦ by
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have hpre : IsOpen ((fun x : Set.Icc (0 : ℝ) 1 ↦ (ρ ∘ F) x 0) ⁻¹' Set.Iio (1 / 4 : ℝ)) :=
      isOpen_Iio.preimage ((continuous_apply 0).comp hcont)
    have hx₀_mem : x₀ ∈ (fun x : Set.Icc (0 : ℝ) 1 ↦ (ρ ∘ F) x 0) ⁻¹' Set.Iio (1 / 4 : ℝ) := by
      change (if (0 : ℝ) = 0 then (0 : ℝ) else if (0 : ℝ) = 1 then 1 else 1 / 2) < 1 / 4; norm_num
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre x₀ hx₀_mem
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδ)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y : Set.Icc (0 : ℝ) 1 := ⟨t, ht0.le, ht1.le⟩
    have hy_ball : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show (y : ℝ) - (x₀ : ℝ) = t by simp [y, x₀], abs_of_pos ht0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hy_mem := hball hy_ball
    change (if t = 0 then (0 : ℝ) else if t = 1 then 1 else 1 / 2) < 1 / 4 at hy_mem
    rw [ite_eq_right ht0.ne', ite_eq_right ht1.ne] at hy_mem; norm_num at hy_mem
  refine ⟨F, ρ, α, hα_open, hα_cov, hF_compat, fun x _ ↦ x.2, fun ξ _ _ ↦ ?_, fun ξ a ha i hi ↦ ?_,
    fun hcompat ↦ hnot_cont hcompat.1⟩
  · dsimp only [ρ]; split_ifs <;> constructor <;> norm_num
  · obtain rfl := Fin.eq_zero i; dsimp only [ρ]; rcases ha with rfl | rfl <;> simp [hi]


/-- On the compact metric tower `X 0 = X 1 = [0, 1]` with identity dynamics and weights `(1, 1)`,
the weighted metric mean dimension is `D = 0`, yet choosing `δ = 1 / 4` at `R_sum = 1`, `C_L = 2`,
and `ε = 2` satisfies both threshold conditions `(2^{R_sum} (2 C_L)^{2D})^{-2/ε} > δ` and
`S^{\mathbf{a}}(X_1, δ) / |-log δ| ≤ D + ε / 4` while the unadjusted volume bound
`2^{R_sum N} δ^{-(D + ε/2) N} (2 C_L δ)^{(D + ε) N}` equals `8^N ≥ 1` for every `N ≥ 1`. -/
theorem not_claim_1_5_13_volume_bound_of_two_mul_D :
    ∃ (m : ℕ) (X : Fin (m + 1) → Type) (instTop : ∀ i, TopologicalSpace (X i))
      (d : ∀ i, MetricSpace (X i)) (T : ∀ i, X i → X i)
      (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
      (R_sum : ℕ) (C_L ε δ : ℝ),
      1 ≤ m ∧ (∀ i, @CompactSpace (X i) (instTop i)) ∧
      (∀ i, instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) ∧
      (∀ i, @Continuous _ _ (instTop i) (instTop i) (T i)) ∧
      (∀ i, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i)) ∧
      (∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ)) ∧
      0 < a 0 ∧ (∀ i : Fin m, 0 ≤ a i.succ) ∧
      1 ≤ R_sum ∧ 1 ≤ C_L ∧ 0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      @weightedMetricMeanDim m X (instTop 0) d T π a = 0 ∧
      δ < ((2 : ℝ) ^ R_sum * (2 * C_L) ^
        (2 * (@weightedMetricMeanDim m X (instTop 0) d T π a).toReal)) ^ (-2 / ε) ∧
      @weightedMeshRate m X (instTop 0) d T π a δ / ENNReal.ofReal (-Real.log δ) ≤
        @weightedMetricMeanDim m X (instTop 0) d T π a + ENNReal.ofReal (ε / 4) ∧
      ∀ N : ℕ, 1 ≤ N →
        ¬ ((2 : ℝ) ^ (R_sum * N) *
          δ ^ (-((@weightedMetricMeanDim m X (instTop 0) d T π a).toReal + ε / 2) * (N : ℝ)) *
          (2 * C_L * δ) ^
            (((@weightedMetricMeanDim m X (instTop 0) d T π a).toReal + ε) * (N : ℝ)) < 1) := by
  let X : Fin 2 → Type := fun _ ↦ Set.Icc (0 : ℝ) 1
  let instTop : ∀ i : Fin 2, TopologicalSpace (X i) := fun _ ↦ inferInstance
  let d : ∀ i : Fin 2, MetricSpace (X i) := fun _ ↦ inferInstance
  let T : ∀ i : Fin 2, X i → X i := fun _ ↦ id
  let π : ∀ i : Fin 1, X i.castSucc → X i.succ := fun _ ↦ id
  let a : Fin 2 → ℝ := ![1, 1]
  have hcomp : ∀ i : Fin 2, @CompactSpace (X i) (instTop i) :=
    fun _ ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  have hd : ∀ i : Fin 2,
      instTop i = (d i).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := fun _ ↦ rfl
  have hT : ∀ i : Fin 2, @Continuous _ _ (instTop i) (instTop i) (T i) := fun _ ↦ continuous_id
  have hπ : ∀ i : Fin 1, @Continuous _ _ (instTop i.castSucc) (instTop i.succ) (π i) :=
    fun _ ↦ continuous_id
  have hsem : ∀ i : Fin 1, Function.Semiconj (π i) (T i.castSucc) (T i.succ) := fun _ _ ↦ rfl
  have ha₀ : 0 < a 0 := by norm_num [a]
  have ha_succ : ∀ i : Fin 1, 0 ≤ a i.succ := fun i ↦ by obtain rfl := Fin.eq_zero i; norm_num [a]
  have hrate0 : ∀ η : ℝ, 0 < η → weightedSpanRate d T π a η = 0 := fun η hη ↦ by
    have hfin1 : weightedSpanMincard d T π a 1 η Set.univ < ⊤ :=
      @weightedSpanMincard_univ_lt_top 1 X d T π instTop (hcomp 0) hd hT hπ a 1 η hη
    obtain ⟨C, hC⟩ := WithTop.ne_top_iff_exists.mp hfin1.ne
    have hle_n : ∀ n : ℕ, 1 ≤ n →
        weightedSpanMincard d T π a n η Set.univ ≤ ((C * 1 ^ n : ℕ) : ℕ∞) := fun n hn ↦ by
      have heq_dist : ∀ x y : X 0,
          weightedBowenDist d T π a n x y = weightedBowenDist d T π a 1 x y := fun x y ↦ by
        have hproj : ∀ i : Fin 2, towerProj π i = id := Fin.induction rfl fun j ih ↦ by
          rw [towerProj_succ, ih]; rfl
        refine le_antisymm ?_ (weightedBowenDist_mono_time d T π a x y hn)
        rw [weightedBowenDist_le_iff _ _ _ (weightedBowenDist_nonneg d T π a 1 x y)]
        intro i j _
        have h0 : 0 < weightedHorizon a i 1 := weightedHorizon_pos Nat.one_pos ha₀ ha_succ i
        have hle1 := dist_iterate_towerProj_le_weightedBowenDist d T π h0 x y
        simpa [T, hproj i] using hle1
      have hmin_eq : weightedSpanMincard d T π a n η Set.univ =
          weightedSpanMincard d T π a 1 η Set.univ := by
        simp only [weightedSpanMincard_def, isWeightedSpanning_def, heq_dist]
      rw [hmin_eq, ← hC, one_pow, mul_one]; exact le_rfl
    rw [weightedSpanRate_def]
    refine nonpos_iff_eq_zero.mp ?_
    simpa using expGrowthSup_le_ofReal_log_of_pow_bound Nat.one_pos hle_n
  have hent0 : weightedTopEntropy d T π a = 0 := by
    rw [weightedTopEntropy_def]
    exact nonpos_iff_eq_zero.mp (iSup₂_le fun η hη ↦ (hrate0 η hη).le)
  have hmdim0 : @weightedMetricMeanDim 1 X (instTop 0) d T π a = 0 :=
    weightedMetricMeanDim_eq_zero_of_weightedTopEntropy_lt_top d T π hd hT hπ a
      (hent0 ▸ ENNReal.zero_lt_top)
  have hmesh0 : @weightedMeshRate 1 X (instTop 0) d T π a (1 / 4) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    have h3 := weightedMeshRate_three_mul_le_weightedSpanRate d T π hd hT hπ a
      (show (0 : ℝ) < 1 / 12 by norm_num)
    rw [show (3 : ℝ) * (1 / 12) = 1 / 4 by norm_num, hrate0 (1 / 12) (by norm_num)] at h3
    exact h3
  refine ⟨1, X, instTop, d, T, π, a, 1, 2, 2, 1 / 4, le_rfl, hcomp, hd, hT, hπ, hsem, ha₀,
    ha_succ, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, hmdim0, ?_, ?_,
    fun N hN ↦ ?_⟩
  · rw [hmdim0, ENNReal.toReal_zero]; norm_num
  · rw [hmesh0, hmdim0, ENNReal.zero_div, zero_add]; exact bot_le
  · rw [hmdim0, ENNReal.toReal_zero, not_lt]
    have hcalc : (2 : ℝ) ^ (1 * N) * (1 / 4 : ℝ) ^ (-((0 : ℝ) + 2 / 2) * (N : ℝ)) *
        (2 * 2 * (1 / 4 : ℝ)) ^ (((0 : ℝ) + 2) * (N : ℝ)) = (8 : ℝ) ^ N := by
      have h1 : (1 / 4 : ℝ) ^ (-((0 : ℝ) + 2 / 2) * (N : ℝ)) = (4 : ℝ) ^ N := by
        rw [show -((0 : ℝ) + 2 / 2) * (N : ℝ) = -(N : ℝ) by ring, Real.rpow_neg (by norm_num),
          Real.rpow_natCast, ← inv_pow]; norm_num
      have h2 : (2 * 2 * (1 / 4 : ℝ)) ^ (((0 : ℝ) + 2) * (N : ℝ)) = 1 := by
        rw [show (2 : ℝ) * 2 * (1 / 4) = 1 by norm_num, Real.one_rpow]
      rw [one_mul, h1, h2, mul_one, ← mul_pow]
      norm_num
    rw [hcalc]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)

end ErratumThree

end Papers.arxiv_2109_11786
