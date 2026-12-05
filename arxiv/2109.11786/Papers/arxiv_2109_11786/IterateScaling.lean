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

public import Papers.arxiv_2109_11786.WeightedMeanDim

import Mathlib.Order.Filter.ENNReal

/-!
# Classical Specialization, Iterate Scaling, and Finite-Dimension Vanishing

This module establishes the fundamental structural properties of weighted topological mean
dimension `weightedMeanDim`:

1. **Classical specialization**: when `a 0 = 1` and `a i.succ = 0` for all `i`,
   `weightedMeanDim T π a = topMeanDim (T 0)` (`weightedMeanDim_eq_topMeanDim_of_weight_first`).
2. **Iterate scaling**: for every `p > 0`,
   `weightedMeanDim (fun i ↦ (T i)^[p]) π a = p * weightedMeanDim T π a`
   (`weightedMeanDim_iterate`).
3. **Finite-covering-dimension vanishing**: whenever `HasFiniteCoveringDim (X 0)` holds,
   `weightedMeanDim T π a = 0` (`weightedMeanDim_eq_zero_of_hasFiniteCoveringDim`).

## Main declarations

- `Papers.arxiv_2109_11786.weightedMeanDim_eq_topMeanDim_of_weight_first`.
- `Papers.arxiv_2109_11786.weightedMeanDim_iterate`.
- `Papers.arxiv_2109_11786.weightedMeanDim_eq_zero_of_hasFiniteCoveringDim`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2109.11786v1`, lines 182–255):

- Remark (lines 182–188): `Papers.arxiv_2109_11786.weightedMeanDim_eq_topMeanDim_of_weight_first`.
- Proposition (lines 190–237, iterate scaling): `Papers.arxiv_2109_11786.weightedMeanDim_iterate`.
- Proposition (lines 239–255, finite covering dimension):
  `Papers.arxiv_2109_11786.weightedMeanDim_eq_zero_of_hasFiniteCoveringDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_11786

open Dynamics Filter Set ExpGrowth ENNReal
open scoped Topology NNReal ENNReal

section WeightedMeanDimProperties

variable {m : ℕ} {X : Fin (m + 1) → Type*}

private lemma weightedHorizon_eq_self_of_weight_first {a : Fin (m + 1) → ℝ}
    (ha₀ : a 0 = 1) (ha : ∀ i : Fin m, a i.succ = 0) (i : Fin (m + 1)) (n : ℕ) :
    weightedHorizon a i n = n := by
  have hsum : ∀ k : Fin (m + 1), weightPrefixSum a k = 1 := by
    refine Fin.induction ?_ (fun k ih ↦ ?_)
    · rw [weightPrefixSum_zero, ha₀]
    · rw [weightPrefixSum_succ, ih, ha k, add_zero]
  rw [weightedHorizon_def, hsum i, one_mul, Nat.ceil_natCast]

private lemma weightedDynCover_eq_dynCoverJoin_of_horizon_eq
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) (n : ℕ)
    (hhor : ∀ i : Fin (m + 1), weightedHorizon a i n = n) :
    weightedDynCover T π a α n =
      dynCoverJoin (T 0) (Topology.finsetCoverInterFin fun i : Fin (m + 1) ↦
        Topology.finsetCoverPreimage (towerProj π i) (α i)) n := by
  classical
  rw [weightedDynCover_def]
  simp_rw [hhor]
  ext W
  rw [Topology.mem_finsetCoverInterFin_iff, mem_dynCoverJoin_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hlevel : ∀ i : Fin (m + 1), ∃ u : Fin n → Set (X 0),
        (∀ j, u j ∈ Topology.finsetCoverPreimage (towerProj π i) (α i)) ∧
        (⋂ j : Fin n, ((T 0)^[j.1]) ⁻¹' u j) = g i := fun i ↦
      mem_dynCoverJoin_iff.mp (hg i)
    choose u hu hug using hlevel
    refine ⟨fun j ↦ ⋂ i : Fin (m + 1), u i j,
      fun j ↦ Topology.mem_finsetCoverInterFin_iff.mpr ⟨fun i ↦ u i j, fun i ↦ hu i j, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    rw [forall_comm]
    refine forall_congr' fun i ↦ ?_
    rw [← hug i]
    simp
  · rintro ⟨f, hf, rfl⟩
    have hmem : ∀ j : Fin n, ∃ h : Fin (m + 1) → Set (X 0),
        (∀ i, h i ∈ Topology.finsetCoverPreimage (towerProj π i) (α i)) ∧
        (⋂ i, h i) = f j := fun j ↦ Topology.mem_finsetCoverInterFin_iff.mp (hf j)
    choose h hh hfj using hmem
    refine ⟨fun i ↦ ⋂ j : Fin n, ((T 0)^[j.1]) ⁻¹' h j i,
      fun i ↦ mem_dynCoverJoin_iff.mpr ⟨fun j ↦ h j i, fun j ↦ hh j i, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    rw [forall_comm]
    refine forall_congr' fun j ↦ ?_
    rw [← hfj j]
    simp

/-- When `a = (1, 0, ..., 0)` and the factor projections `π i` are continuous, the weighted mean
dimension recovers the classical topological mean dimension of `(X 0, T 0)`. -/
theorem weightedMeanDim_eq_topMeanDim_of_weight_first [∀ i, TopologicalSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    {a : Fin (m + 1) → ℝ} (ha₀ : a 0 = 1) (ha : ∀ i : Fin m, a i.succ = 0) :
    weightedMeanDim T π a = topMeanDim (T 0) := by
  classical
  have hhor := weightedHorizon_eq_self_of_weight_first ha₀ ha
  rw [weightedMeanDim_def, topMeanDim_def]
  refine le_antisymm (iSup₂_le fun α hαo ↦ iSup_le fun hαc ↦ ?_)
    (iSup₂_le fun α₀ hα₀o ↦ iSup_le fun hα₀c ↦ ?_)
  · let β : Finset (Set (X 0)) := Topology.finsetCoverInterFin fun i : Fin (m + 1) ↦
      Topology.finsetCoverPreimage (towerProj π i) (α i)
    have hβo : ∀ U ∈ β, IsOpen U := fun _ hU ↦
      Topology.isOpen_mem_finsetCoverInterFin
        (fun i _ hV ↦ Topology.isOpen_mem_finsetCoverPreimage (continuous_towerProj hπ i)
          (hαo i) hV) hU
    have hβc : (⋃ U ∈ β, U) = Set.univ := Topology.iUnion_finsetCoverInterFin_eq_univ
      fun i ↦ Topology.iUnion_finsetCoverPreimage_eq_univ (hαc i)
    refine le_iSup₂_of_le β hβo (le_iSup_of_le hβc ?_)
    have heq : ∀ n : ℕ, weightedDynCover T π a α n = dynCoverJoin (T 0) β n := fun n ↦
      weightedDynCover_eq_dynCoverJoin_of_horizon_eq T π a α n fun i ↦ hhor i n
    rw [weightedCoverMeanDim_def, topCoverMeanDim_def]
    simp_rw [heq]
    exact le_rfl
  · let α : ∀ i : Fin (m + 1), Finset (Set (X i)) := Fin.cases α₀ fun _ ↦ {Set.univ}
    have hαo : ∀ i, ∀ U ∈ α i, IsOpen U := fun i U hU ↦ by
      induction i using Fin.cases with
      | zero => exact hα₀o U hU
      | succ k =>
        have hU' : U ∈ ({Set.univ} : Finset (Set (X k.succ))) := by simpa [α] using hU
        rw [Finset.mem_singleton.mp hU']
        exact isOpen_univ
    have hαc : ∀ i, (⋃ U ∈ α i, U) = Set.univ := fun i ↦ by
      induction i using Fin.cases with
      | zero => exact hα₀c
      | succ k => simp [α]
    refine le_iSup₂_of_le α hαo (le_iSup_of_le hαc ?_)
    have hβeq : (Topology.finsetCoverInterFin fun i : Fin (m + 1) ↦
        Topology.finsetCoverPreimage (towerProj π i) (α i)) = α₀ := by
      ext W
      rw [Topology.mem_finsetCoverInterFin_iff]
      constructor
      · rintro ⟨g, hg, rfl⟩
        have h0 := Topology.mem_finsetCoverPreimage_iff.mp (hg 0)
        rcases h0 with ⟨U, hU, hU0⟩
        have hall : ∀ i : Fin (m + 1), i ≠ 0 → g i = Set.univ := fun i hi ↦ by
          induction i using Fin.cases with
          | zero => exact False.elim (hi rfl)
          | succ k =>
            obtain ⟨V, hV, hVi⟩ := Topology.mem_finsetCoverPreimage_iff.mp (hg k.succ)
            have hV' : V ∈ ({Set.univ} : Finset (Set (X k.succ))) := by simpa [α] using hV
            have hVu : V = Set.univ := Finset.mem_singleton.mp hV'
            rw [← hVi, hVu, Set.preimage_univ]
        have hinter : (⋂ i : Fin (m + 1), g i) = g 0 := by
          ext x
          simp only [Set.mem_iInter]
          exact ⟨fun h ↦ h 0, fun hx i ↦ by
            by_cases hi : i = 0
            · exact hi ▸ hx
            · rw [hall i hi]; exact Set.mem_univ x⟩
        rw [hinter, ← hU0, towerProj_zero]
        exact hU
      · intro hW
        refine ⟨Fin.cases W fun _ ↦ Set.univ, fun i ↦ ?_, ?_⟩
        · induction i using Fin.cases with
          | zero =>
            exact Topology.mem_finsetCoverPreimage_iff.mpr
              ⟨W, hW, by rw [towerProj_zero]; rfl⟩
          | succ k =>
            exact Topology.mem_finsetCoverPreimage_iff.mpr
              ⟨Set.univ, by simp [α], Set.preimage_univ⟩
        · ext x
          simp only [Set.mem_iInter]
          refine ⟨fun h ↦ by simpa using h 0, fun hx i ↦ ?_⟩
          induction i using Fin.cases with
          | zero => exact hx
          | succ k => simp
    have heq : ∀ n : ℕ, weightedDynCover T π a α n = dynCoverJoin (T 0) α₀ n := fun n ↦ by
      rw [weightedDynCover_eq_dynCoverJoin_of_horizon_eq T π a α n fun i ↦ hhor i n, hβeq]
    rw [weightedCoverMeanDim_def, topCoverMeanDim_def]
    simp_rw [heq]
    exact le_rfl

private lemma limsup_div_eq_limsup_mul_div {d : ℕ → ℕ} (hd : Monotone d)
    {p : ℕ} (hp : 0 < p) :
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((d n : ℝ) / n)) Filter.atTop =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((d (p * n) : ℝ) / (p * n))) Filter.atTop := by
  let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((d n : ℝ) / n)
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨b, hLb, hbu⟩ := exists_between hlt
    have hb_top : b < ⊤ := hbu.trans_le le_top
    obtain ⟨b₁, hLb₁, hb₁b⟩ := exists_between hLb
    have hb₁_pos : 0 < b₁ := bot_le.trans_lt hLb₁
    have hb₁_top : b₁ < ⊤ := hb₁b.trans hb_top
    let r₁ : ℝ := b₁.toReal
    let r : ℝ := b.toReal
    have hr₁_pos : 0 < r₁ := ENNReal.toReal_pos hb₁_pos.ne' hb₁_top.ne
    have hr₁_lt_r : r₁ < r := (ENNReal.toReal_lt_toReal hb₁_top.ne hb_top.ne).mpr hb₁b
    have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal ((d (p * n) : ℝ) / (p * n)) < b₁ := by
      refine eventually_lt_of_limsup_lt ?_
      exact hLb₁.trans_eq' (limsup_congr (Eventually.of_forall fun n ↦ rfl))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((p : ℝ) * r₁ / (r - r₁))
    let M : ℕ := max (max (p * N₀) M₀) 1
    have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hM_ge_N₀ : p * N₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hM_ge_M₀ : M₀ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hu_le : ∀ m ≥ M, u m ≤ b := fun m hm ↦ by
      let n : ℕ := m / p + 1
      have hn_ge : N₀ ≤ n := by
        have hdiv : N₀ ≤ m / p := (Nat.le_div_iff_mul_le hp).mpr
          ((Nat.mul_comm p N₀ ▸ hM_ge_N₀).trans hm)
        exact hdiv.trans (Nat.le_succ _)
      have hn_pos : 0 < n := Nat.succ_pos _
      have hm_pos : 0 < m := hM_pos.trans_le hm
      have hmn_lt : ENNReal.ofReal ((d (p * n) : ℝ) / (p * n)) < ENNReal.ofReal r₁ := by
        simpa [r₁, ENNReal.ofReal_toReal hb₁_top.ne] using hN₀ n hn_ge
      have hdiv_lt : (d (p * n) : ℝ) / (p * n) < r₁ :=
        (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mp hmn_lt
      have hdiv_mod := Nat.div_add_mod m p
      have hmod_lt : m % p < p := Nat.mod_lt m hp
      have hm_le_pn : m ≤ p * n := by
        dsimp [n]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hpn_le_mp : p * n ≤ m + p := by
        dsimp [n]
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hdm_le : (d m : ℝ) ≤ (d (p * n) : ℝ) := Nat.cast_le.mpr (hd hm_le_pn)
      have hratio_le : (p * n : ℝ) / m ≤ 1 + (p : ℝ) / M := by
        have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        calc (p * n : ℝ) / m = ((p * n : ℕ) : ℝ) / m := by push_cast; rfl
          _ ≤ ((m + p : ℕ) : ℝ) / m :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hpn_le_mp) hm_r.le
          _ = 1 + (p : ℝ) / m := by
              push_cast; rw [add_div, div_self hm_r.ne']
          _ ≤ 1 + (p : ℝ) / M := by gcongr
      have hM_bound : (p : ℝ) / M < (r - r₁) / r₁ := by
        have hM_gt : (p : ℝ) * r₁ / (r - r₁) < M :=
          hM₀.trans_le (Nat.cast_le.mpr hM_ge_M₀)
        have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
        rw [div_lt_iff₀ (sub_pos.mpr hr₁_lt_r)] at hM_gt
        rw [div_lt_div_iff₀ hM_r hr₁_pos]
        linarith
      have hr₁_mul : r₁ * (1 + (p : ℝ) / M) ≤ r := by
        have hmul : r₁ * ((p : ℝ) / M) < r₁ * ((r - r₁) / r₁) :=
          mul_lt_mul_of_pos_left hM_bound hr₁_pos
        have hsimp : r₁ * ((r - r₁) / r₁) = r - r₁ := by
          field_simp [hr₁_pos.ne']
        linarith
      have hpn_pos : (0 : ℝ) < p * n :=
        mul_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hn_pos)
      have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hum_real : (d m : ℝ) / m ≤ r := by
        calc (d m : ℝ) / m ≤ (d (p * n) : ℝ) / m :=
              div_le_div_of_nonneg_right hdm_le hm_r.le
          _ = ((d (p * n) : ℝ) / (p * n)) * ((p * n : ℝ) / m) := by
              field_simp [hpn_pos.ne', hm_r.ne']
          _ ≤ r₁ * (1 + (p : ℝ) / M) :=
              mul_le_mul hdiv_lt.le hratio_le (div_nonneg hpn_pos.le hm_r.le) hr₁_pos.le
          _ ≤ r := hr₁_mul
      calc u m = ENNReal.ofReal ((d m : ℝ) / m) := rfl
        _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hum_real
        _ = b := ENNReal.ofReal_toReal hb_top.ne
    have hsup : Filter.limsup u atTop ≤ b :=
      limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨M, hu_le⟩)
    exact hbu.not_ge hsup
  · have ht : Tendsto (fun n : ℕ ↦ p * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ hn.trans (Nat.le_mul_of_pos_left n hp)⟩
    refine (ht.limsup_comp_le_limsup).trans_eq' (limsup_congr (Eventually.of_forall fun n ↦ ?_))
    simp only [Function.comp_apply]
    push_cast
    rfl

private lemma weightedDynCover_iterate_le {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} {a : Fin (m + 1) → ℝ}
    (ha₀ : 0 < a 0) (ha : ∀ i : Fin m, 0 ≤ a i.succ)
    (α : ∀ i : Fin (m + 1), Finset (Set (X i))) {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    ∀ W ∈ weightedDynCover T π a α (n * p),
      ∃ U ∈ weightedDynCover (fun i ↦ (T i)^[p]) π a α n, W ⊆ U := by
  intro W hW
  obtain ⟨f, hf, rfl⟩ := mem_weightedDynCover_iff.mp hW
  let g : ∀ i : Fin (m + 1), Fin (weightedHorizon a i n) → Set (X i) := fun i j ↦
    f i ⟨p * j.1, by
      have hge := weightedHorizon_mul_ge hn hp ha₀ ha i
      have hj_le : j.1 ≤ weightedHorizon a i n - 1 := Nat.le_pred_of_lt j.2
      have hmul_pos : 0 < weightedHorizon a i (n * p) :=
        weightedHorizon_pos (Nat.mul_pos hn hp) ha₀ ha i
      have hle : p * j.1 ≤ weightedHorizon a i (n * p) - 1 :=
        (Nat.mul_le_mul_left p hj_le).trans hge
      omega⟩
  refine ⟨⋂ (i : Fin (m + 1)) (j : Fin (weightedHorizon a i n)),
      (((T 0)^[p])^[j.1]) ⁻¹' (towerProj π i ⁻¹' g i j),
    mem_weightedDynCover_iff.mpr ⟨g, fun i j ↦ hf i _, rfl⟩, fun x hx ↦ ?_⟩
  simp only [Set.mem_iInter, Set.mem_preimage] at hx ⊢
  intro i j
  rw [← Function.iterate_mul]
  exact hx i ⟨p * j.1, _⟩

private lemma weightedDynCover_iterate_ge {T : ∀ i : Fin (m + 1), X i → X i}
    {π : ∀ i : Fin m, X i.castSucc → X i.succ}
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    (a : Fin (m + 1) → ℝ) (α : ∀ i : Fin (m + 1), Finset (Set (X i))) (p n : ℕ) :
    ∀ W ∈ weightedDynCover (fun i ↦ (T i)^[p]) π a (fun i ↦ dynCoverJoin (T i) (α i) p) n,
      ∃ U ∈ weightedDynCover T π a α (p * n), W ⊆ U := by
  classical
  intro W hW
  obtain ⟨f, hf, rfl⟩ := mem_weightedDynCover_iff.mp hW
  have hjoin : ∀ (i : Fin (m + 1)) (j : Fin (weightedHorizon a i n)),
      ∃ h : Fin p → Set (X i), (∀ k, h k ∈ α i) ∧
        (⋂ k : Fin p, (T i)^[k.1] ⁻¹' h k) = f i j := fun i j ↦
    mem_dynCoverJoin_iff.mp (hf i j)
  choose h hh hfj using hjoin
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hhor0 : ∀ i : Fin (m + 1), weightedHorizon a i (0 * n) = 0 := fun i ↦ by
      rw [Nat.zero_mul, weightedHorizon_zero]
    refine ⟨⋂ (i : Fin (m + 1)) (t : Fin (weightedHorizon a i (0 * n))),
        ((T 0)^[t.1]) ⁻¹' (towerProj π i ⁻¹' Set.univ), ?_, ?_⟩
    · rw [weightedDynCover_def]
      refine Topology.mem_finsetCoverInterFin_iff.mpr
        ⟨fun _ ↦ Set.univ, fun i ↦ ?_, by simp⟩
      rw [hhor0 i, dynCoverJoin_zero, Finset.mem_singleton]
    · intro x _
      simp only [Set.mem_iInter]
      intro i t
      have ht : t.1 < 0 := by simpa [hhor0 i] using t.2
      exact False.elim (Nat.not_lt_zero t.1 ht)
  · have hdiv_lt : ∀ (i : Fin (m + 1)) (t : Fin (weightedHorizon a i (p * n))),
        t.1 / p < weightedHorizon a i n := fun i t ↦ (Nat.div_lt_iff_lt_mul hp).mpr <|
      t.2.trans_le (weightedHorizon_mul_le a i n p)
    let u : ∀ i : Fin (m + 1), Fin (weightedHorizon a i (p * n)) → Set (X i) := fun i t ↦
      h i ⟨t.1 / p, hdiv_lt i t⟩ ⟨t.1 % p, Nat.mod_lt t.1 hp⟩
    refine ⟨⋂ (i : Fin (m + 1)) (t : Fin (weightedHorizon a i (p * n))),
        ((T 0)^[t.1]) ⁻¹' (towerProj π i ⁻¹' u i t),
      mem_weightedDynCover_iff.mpr ⟨u, fun i t ↦ hh i _ _, rfl⟩, ?_⟩
    refine Set.iInter_mono fun i ↦ Set.iInter_mono' fun t ↦ ?_
    let j : Fin (weightedHorizon a i n) := ⟨t.1 / p, hdiv_lt i t⟩
    let k : Fin p := ⟨t.1 % p, Nat.mod_lt t.1 hp⟩
    refine ⟨j, fun x hx ↦ ?_⟩
    simp only [Set.mem_preimage] at hx ⊢
    rw [← hfj i j] at hx
    simp only [Set.mem_preimage, Set.mem_iInter] at hx
    have hxk := hx k
    rw [← Function.iterate_mul, towerProj_iterate hcomm i k.1] at hxk
    have hdiv : p * j.1 + k.1 = t.1 := Nat.div_add_mod t.1 p
    have hiter : (T 0)^[k.1] ((T 0)^[p * j.1] x) = (T 0)^[t.1] x := by
      rw [← Function.iterate_add_apply, Nat.add_comm k.1 (p * j.1), hdiv]
    rwa [hiter] at hxk

/-- Iterate scaling of weighted topological mean dimension: for `0 < p`, continuous `T i` and
`π i`, semiconjugacies `π i ∘ T i.castSucc = T i.succ ∘ π i`, and admissible weights `0 < a 0`,
`0 ≤ a i.succ`, we have
`weightedMeanDim (fun i ↦ (T i)^[p]) π a = p * weightedMeanDim T π a`. -/
theorem weightedMeanDim_iterate [∀ i, TopologicalSpace (X i)]
    {T : ∀ i : Fin (m + 1), X i → X i} (hT : ∀ i, Continuous (T i))
    {π : ∀ i : Fin m, X i.castSucc → X i.succ} (hπ : ∀ i, Continuous (π i))
    (hcomm : ∀ i, Function.Semiconj (π i) (T i.castSucc) (T i.succ))
    {a : Fin (m + 1) → ℝ} (ha₀ : 0 < a 0) (ha : ∀ i : Fin m, 0 ≤ a i.succ)
    {p : ℕ} (hp : 0 < p) :
    weightedMeanDim (fun i ↦ (T i)^[p]) π a = (p : ℝ≥0∞) * weightedMeanDim T π a := by
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hp_ne_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hmono_order : ∀ (α : ∀ i, Finset (Set (X i))),
      (∀ i, ∀ U ∈ α i, IsOpen U) → (∀ i, (⋃ U ∈ α i, U) = Set.univ) →
      Monotone fun n ↦ Topology.coverMinOrder (weightedDynCover T π a α n) :=
    fun α hαo hαc n₁ n₂ hn ↦ Topology.coverMinOrder_mono_refinement
      (fun _ hW ↦ isOpen_mem_weightedDynCover (hT 0) hπ a hαo hW)
      (iUnion_weightedDynCover_eq_univ T π a hαc n₂)
      (weightedDynCover_mono_time T π a α hn)
  have hmul_cov : ∀ (α : ∀ i, Finset (Set (X i))),
      (∀ i, ∀ U ∈ α i, IsOpen U) → (∀ i, (⋃ U ∈ α i, U) = Set.univ) →
      (p : ℝ≥0∞) * weightedCoverMeanDim T π a α =
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α (p * n)) : ℝ) / n))
          Filter.atTop := fun α hαo hαc ↦ by
    rw [weightedCoverMeanDim_def, limsup_div_eq_limsup_mul_div (hmono_order α hαo hαc) hp,
      ← ENNReal.limsup_const_mul_of_ne_top hp_ne_top]
    refine limsup_congr ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    rw [← ENNReal.ofReal_natCast p, ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
    congr 1
    field_simp [hp_pos.ne', hn_pos.ne']
  refine le_antisymm ?_ ?_
  · rw [weightedMeanDim_def]
    refine iSup₂_le fun α hαo ↦ iSup_le fun hαc ↦ ?_
    have hle_α : weightedCoverMeanDim (fun i ↦ (T i)^[p]) π a α ≤
        (p : ℝ≥0∞) * weightedCoverMeanDim T π a α := by
      rw [hmul_cov α hαo hαc, weightedCoverMeanDim_def]
      refine limsup_le_limsup ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hord :
          Topology.coverMinOrder (weightedDynCover (fun i ↦ (T i)^[p]) π a α n) ≤
            Topology.coverMinOrder (weightedDynCover T π a α (n * p)) :=
        Topology.coverMinOrder_mono_refinement
          (fun _ hW ↦ isOpen_mem_weightedDynCover (hT 0) hπ a hαo hW)
          (iUnion_weightedDynCover_eq_univ T π a hαc (n * p))
          (weightedDynCover_iterate_le ha₀ ha α hp hn)
      rw [Nat.mul_comm p n]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Nat.cast_le.mpr hord)
        (Nat.cast_nonneg n))
    refine hle_α.trans (mul_le_mul_right ?_ (p : ℝ≥0∞))
    rw [weightedMeanDim_def]
    exact le_iSup₂_of_le α hαo (le_iSup_of_le hαc le_rfl)
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hp_ne0) (Or.inl hp_ne_top),
      weightedMeanDim_def]
    refine iSup₂_le fun α hαo ↦ iSup_le fun hαc ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp_ne0) (Or.inl hp_ne_top), mul_comm, hmul_cov α hαo hαc]
    let β : ∀ i : Fin (m + 1), Finset (Set (X i)) := fun i ↦ dynCoverJoin (T i) (α i) p
    have hβo : ∀ i, ∀ U ∈ β i, IsOpen U := fun i _ hU ↦
      isOpen_mem_dynCoverJoin (hT i) (hαo i) hU
    have hβc : ∀ i, (⋃ U ∈ β i, U) = Set.univ := fun i ↦
      iUnion_dynCoverJoin_eq_univ (T i) (hαc i) p
    have hle_β :
        Filter.limsup (fun n : ℕ ↦
          ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α (p * n)) : ℝ) / n))
          Filter.atTop ≤ weightedCoverMeanDim (fun i ↦ (T i)^[p]) π a β := by
      rw [weightedCoverMeanDim_def]
      refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      have hord :
          Topology.coverMinOrder (weightedDynCover T π a α (p * n)) ≤
            Topology.coverMinOrder (weightedDynCover (fun i ↦ (T i)^[p]) π a β n) :=
        Topology.coverMinOrder_mono_refinement
          (fun _ hW ↦ isOpen_mem_weightedDynCover ((hT 0).iterate p) hπ a hβo hW)
          (iUnion_weightedDynCover_eq_univ (fun i ↦ (T i)^[p]) π a hβc n)
          (weightedDynCover_iterate_ge hcomm a α p n)
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Nat.cast_le.mpr hord)
        (Nat.cast_nonneg n))
    refine hle_β.trans ?_
    rw [weightedMeanDim_def]
    exact le_iSup₂_of_le β hβo (le_iSup_of_le hβc le_rfl)

private lemma coverMinOrder_le_of_hasCoveringDimLE_any {Y : Type*} [TopologicalSpace Y]
    {d : ℕ} (hdim : HasCoveringDimLE Y d) (𝒰 : Finset (Set Y)) :
    Topology.coverMinOrder 𝒰 ≤ d := by
  rw [Topology.coverMinOrder_def, Dynamics.coverDim_def]
  let S : Set ℕ := {n : ℕ | ∃ 𝒱 : Finset (Set Y), (∀ V ∈ 𝒱, IsOpen V) ∧
    (⋃ V ∈ 𝒱, V) = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ Dynamics.coverOrder 𝒱 ≤ n}
  change sInf S - 1 ≤ d
  rcases Set.eq_empty_or_nonempty S with hS | hS
  · rw [hS, Nat.sInf_empty]
    exact Nat.zero_le d
  · obtain ⟨_, 𝒱, h𝒱o, h𝒱c, h𝒱r, _⟩ := hS
    have hle : Topology.coverMinOrder 𝒰 ≤ Topology.coverMinOrder 𝒱 :=
      Topology.coverMinOrder_mono_refinement h𝒱o h𝒱c h𝒱r
    have hle2 : Topology.coverMinOrder 𝒱 ≤ d :=
      Topology.coverMinOrder_le_of_hasCoveringDimLE hdim h𝒱o h𝒱c
    rw [Topology.coverMinOrder_def, Dynamics.coverDim_def] at hle
    exact hle.trans hle2

/-- Any weighted tower over a base space `X 0` of finite Lebesgue covering dimension has weighted
mean topological dimension `0`. -/
theorem weightedMeanDim_eq_zero_of_hasFiniteCoveringDim [∀ i, TopologicalSpace (X i)]
    (T : ∀ i : Fin (m + 1), X i → X i)
    (π : ∀ i : Fin m, X i.castSucc → X i.succ) (a : Fin (m + 1) → ℝ)
    (hdim : HasFiniteCoveringDim (X 0)) :
    weightedMeanDim T π a = 0 := by
  obtain ⟨d, hd⟩ := hasFiniteCoveringDim_iff.mp hdim
  rw [weightedMeanDim_def]
  refine le_antisymm (iSup₂_le fun α _ ↦ iSup_le fun _ ↦ ?_) bot_le
  rw [weightedCoverMeanDim_def]
  have hle :
      Filter.limsup (fun n : ℕ ↦
        ENNReal.ofReal ((Topology.coverMinOrder (weightedDynCover T π a α n) : ℝ) / n))
        Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((d : ℝ) / n)) Filter.atTop := by
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (coverMinOrder_le_of_hasCoveringDimLE_any hd _)) (Nat.cast_nonneg n))
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((d : ℝ) / n)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (d : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact hle.trans_eq htend.limsup_eq

end WeightedMeanDimProperties

end Papers.arxiv_2109_11786
