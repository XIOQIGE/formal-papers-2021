module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cem M. Unsal, A. Yavuz Oruc, "Faster
   Quantum Concentration via Grover's Search", arXiv:2103.09818,
   https://arxiv.org/abs/2103.09818. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09818.QuantumSearch
public import Papers.arxiv_2103_09818.RegularRouting
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Concentrator Routing Algorithms (Algorithms 4, 5, and 6) and Asymptotic Speedups

This module formalizes Section 5 (Algorithms 4, 5, and 6, `main.tex:606-769`) and Section 6
(`main.tex:772-785`) of Cem M. Unsal and A. Yavuz Oruc, *Faster Quantum Concentration via
Grover's Search* (`arXiv:2103.09818`), building on the genuine Grover-measurement discovery
subroutine `quantumFindAll` (`QuantumSearch`) and the classical routing backends
(`ClassicalRouting`, `RegularRouting`).

## Main definitions

- `Papers.arxiv_2103_09818.quantumFullFSRoute`: Algorithm 4 (`\label{alg:quantumFull}`),
  deterministic slim scan (`O(m)`) plus quantum search on the `n - m` fat inputs.
- `Papers.arxiv_2103_09818.quantumBoundedFSRoute`: Algorithm 5 (`\label{alg:quantumSparse}`),
  quantum search on both the slim (`n - q ≤ m`) and pseudo-fat (`q ≤ m`) sections followed by
  `routeBoundedFromActive` (`O(c)`).
- `Papers.arxiv_2103_09818.quantumRegularFSRoute`: Algorithm 6 (`\label{alg:quantumRegular}`),
  quantum search across all `n = p * m` inputs followed by `routeRegularFromActiveSet` (`O(m)`).

## Main results

- `Papers.arxiv_2103_09818.quantumFullFSRoute_spec` and
  `Papers.arxiv_2103_09818.quantumFullFSRoute_spec_const_err`: Algorithm 4 correctness and
  `O(m + √(k(n - m)) ln m) = O(√(n m) ln m)` complexity with error `≤ δ` (and `≤ 1 / 3`).
- `Papers.arxiv_2103_09818.quantumBoundedFSRoute_spec` and
  `Papers.arxiv_2103_09818.quantumBoundedFSRoute_spec_const_err`: Algorithm 5 correctness and
  `O(√(m c) ln c) = O(√(n c) ln c)` complexity (`c = ⌊m / q⌋`).
- `Papers.arxiv_2103_09818.quantumRegularFSRoute_spec` and
  `Papers.arxiv_2103_09818.quantumRegularFSRoute_spec_const_err`: Algorithm 6 correctness and
  `O(√(n m) ln m)` complexity (`n = p * m`, `p ≥ 3, p ∣ m`).
- `Papers.arxiv_2103_09818.quantum_isBigO_of_isBigO`,
  `Papers.arxiv_2103_09818.quantum_isLittleO_of_isLittleO`,
  `Papers.arxiv_2103_09818.rpow_mul_log_sq_isLittleO`,
  `Papers.arxiv_2103_09818.quantum_rpow_isBigO`,
  `Papers.arxiv_2103_09818.quantum_rpow_isLittleO`,
  `Papers.arxiv_2103_09818.quantum_sqrt_isBigO`,
  `Papers.arxiv_2103_09818.quantum_sqrt_isLittleO`: exact asymptotic speedup criteria
  (`n = Θ(c ln² c) → O(n)`, `c ln² c = o(n) → √(n c) ln c = o(n)`, `c = n^μ` for `0 < μ < 1`,
  and `c = √n → O(n^{3/4} ln n)`).
- `Papers.arxiv_2103_09818.parallel_speedup_comparison`: classical `n / k` vs quantum
  `√(n / k) = √n / √k` scaling with `k` replicated processors (`main.tex:781-784`).
- Concrete non-degenerate intended-domain witnesses exercising Figures 1, 2, 3, and the
  `m = 12, p = 3` Case (a) example (`main.tex:468`).
-/

public section

namespace Papers.arxiv_2103_09818

open Finset Filter Asymptotics
open Cslib.BitString (weight)

/-! ### Algorithm 4: Quantum Full-Capacity F-S Concentration (`main.tex:606-661`) -/

/-- **Algorithm 4 (`\label{alg:quantumFull}`, `main.tex:606-632`)**: quantum routing algorithm
for the full-capacity fat-and-slim `(n, m)`-concentrator.
Deterministically scans the `m` slim inputs (`n - m + j`) in `m` steps to pair active slim
inputs with their diagonal outputs and record idle outputs, then uses `quantumFindAll` on the
`n - m` fat inputs and pairs discovered active fat inputs with idle outputs. -/
noncomputable def quantumFullFSRoute {n m : ℕ} (hmn : m ≤ n) (δ : ℝ) (x : Cslib.BitString n) :
    PMF (Finset (Fin n × Fin m) × ℕ) :=
  let gSlim : Fin m → Fin n := fun j ↦ ⟨n - m + j.val, by omega⟩
  let slimPairs : List (Fin n × Fin m) :=
    ((List.finRange m).filter fun j ↦ x (gSlim j) = true).map fun j ↦ (gSlim j, j)
  let idleOutputs : List (Fin m) :=
    (List.finRange m).filter fun j ↦ x (gSlim j) = false
  if hfat : 0 < n - m then
    let xFat : Cslib.BitString (n - m) := fun u ↦ x ⟨u.val, by omega⟩
    (quantumFindAll hfat m (monteCarloReps m δ) xFat).map fun res ↦
      let fatList : List (Fin n) := res.1.toList.map fun u ↦ ⟨u.val, by omega⟩
      let fatPairs : List (Fin n × Fin m) := fatList.zip idleOutputs
      (slimPairs.toFinset ∪ fatPairs.toFinset, m + res.2 + res.1.card)
  else
    PMF.pure (slimPairs.toFinset, m)

private theorem fullFS_combine_valid {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n)
    (hw : weight x ≤ m) :
    let gSlim : Fin m → Fin n := fun j ↦ ⟨n - m + j.val, by omega⟩
    let slimPairs : List (Fin n × Fin m) :=
      ((List.finRange m).filter fun j ↦ x (gSlim j) = true).map fun j ↦ (gSlim j, j)
    let idleOutputs : List (Fin m) :=
      (List.finRange m).filter fun j ↦ x (gSlim j) = false
    let xFat : Cslib.BitString (n - m) := fun u ↦ x ⟨u.val, by omega⟩
    let fatList : List (Fin n) := (activeInputs xFat).toList.map fun u ↦ ⟨u.val, by omega⟩
    let fatPairs : List (Fin n × Fin m) := fatList.zip idleOutputs
    (fullFSCrossbar n m).IsValidMatching (activeInputs x)
      (slimPairs.toFinset ∪ fatPairs.toFinset) := by
  classical
  intro gSlim slimPairs idleOutputs xFat fatList fatPairs
  let slimActive := (List.finRange m).filter fun j ↦ x (gSlim j) = true
  let slimSet : Finset (Fin n) := Finset.univ.filter fun u ↦ n - m ≤ u.val ∧ x u = true
  let fatSet : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val < n - m ∧ x u = true
  have hgSlim_inj : Function.Injective gSlim := fun j₁ j₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [gSlim] at this; omega)
  have hslim_valid : (fullFSCrossbar n m).IsValidMatching slimSet slimPairs.toFinset := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j, _, rfl⟩
      exact (fullFSCrossbar_adj_iff n m _ _).mpr (Or.inr rfl)
    · ext u
      simp only [Finset.mem_image, List.mem_toFinset, slimPairs, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, slimSet, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨by dsimp [gSlim]; omega, hj⟩
      · rintro ⟨hge, hx⟩
        let j : Fin m := ⟨u.val - (n - m), by omega⟩
        have hgu : gSlim j = u := Fin.ext (by dsimp [gSlim, j]; omega)
        exact ⟨(gSlim j, j), ⟨j, by rwa [hgu], rfl⟩, hgu⟩
    · intro p hp q hq heq
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨j₂, _, rfl⟩
      have : j₁ = j₂ := hgSlim_inj heq
      subst this; rfl
    · intro p hp q hq heq
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨j₂, _, rfl⟩
      dsimp only at heq
      subst heq; rfl
  have hfat_nodup : fatList.Nodup :=
    ((activeInputs xFat).nodup_toList).map fun _ _ h ↦
      Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  have hidle_nodup : idleOutputs.Nodup := (List.nodup_finRange m).filter _
  have hfat_toFinset : fatList.toFinset = fatSet := by
    ext u
    simp only [List.mem_toFinset, fatList, List.mem_map, Finset.mem_toList, mem_activeInputs, xFat,
      fatSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.isLt, hv⟩
    · rintro ⟨hlt, hx⟩; exact ⟨⟨u.val, hlt⟩, hx, Fin.ext rfl⟩
  have hdisj_in : Disjoint slimSet fatSet := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.1
    omega
  have hunion_in : slimSet ∪ fatSet = activeInputs x := by
    ext u
    simp only [Finset.mem_union, slimSet, fatSet, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_activeInputs]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hlt : u.val < n - m
      · exact Or.inr ⟨hlt, h⟩
      · exact Or.inl ⟨by omega, h⟩
  have hcard_sum : slimSet.card + fatSet.card = weight x := by
    rw [← Finset.card_union_of_disjoint hdisj_in, hunion_in, card_activeInputs]
  have hidle_add_slim : slimSet.card + idleOutputs.length = m := by
    have hslim_out : slimPairs.toFinset.image Prod.snd = slimActive.toFinset := by
      ext j
      simp only [Finset.mem_image, List.mem_toFinset, slimPairs, List.mem_map]
      constructor
      · rintro ⟨_, ⟨j', hj', rfl⟩, rfl⟩; exact hj'
      · intro hj; exact ⟨(gSlim j, j), ⟨j, hj, rfl⟩, rfl⟩
    rw [← hslim_valid.card_outputs_eq, hslim_out,
      List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    have hpart := length_filter_add_length_filter_not (List.finRange m) (fun j ↦ x (gSlim j))
    have h1 : (List.finRange m).filter (fun j ↦ decide (x (gSlim j) = true)) =
        (List.finRange m).filter (fun j ↦ x (gSlim j)) :=
      List.filter_congr fun j _ ↦ by cases x (gSlim j) <;> rfl
    have h2 : idleOutputs = (List.finRange m).filter (fun j ↦ !x (gSlim j)) :=
      List.filter_congr fun j _ ↦ by cases x (gSlim j) <;> rfl
    rw [h1, h2, hpart, List.length_finRange]
  have hfat_le : fatList.length ≤ idleOutputs.length := by
    rw [← List.toFinset_card_of_nodup hfat_nodup, hfat_toFinset]
    omega
  have hfat_valid : (fullFSCrossbar n m).IsValidMatching fatSet fatPairs.toFinset := by
    rw [← hfat_toFinset]
    refine isValidMatching_zip hfat_nodup hidle_nodup hfat_le ?_
    intro ⟨u, j⟩ hp
    have hu : u ∈ fatSet := hfat_toFinset ▸ List.mem_toFinset.mpr (List.of_mem_zip hp).1
    exact (fullFSCrossbar_adj_iff n m u j).mpr (Or.inl (Finset.mem_filter.mp hu).2.1)
  have hdisj_out :
      Disjoint (slimPairs.toFinset.image Prod.snd) (fatPairs.toFinset.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨_, hp, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j', hj', rfl⟩
    have h1 : x (gSlim j') = true := by simpa using (List.mem_filter.mp hj').2
    have h2 : j' ∈ idleOutputs := List.mem_toFinset.mp (image_snd_zip_subset _ _ hj2)
    have h2' : x (gSlim j') = false := by simpa using (List.mem_filter.mp h2).2
    rw [h1] at h2'; cases h2'
  have hunion := isValidMatching_union hslim_valid hfat_valid hdisj_in hdisj_out
  rwa [hunion_in] at hunion

private theorem weight_fat_le_weight {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n) :
    weight (fun u : Fin (n - m) ↦ x ⟨u.val, by omega⟩) ≤ weight x := by
  let xFat : Cslib.BitString (n - m) := fun u ↦ x ⟨u.val, by omega⟩
  rw [← card_activeInputs, ← card_activeInputs]
  let emb : Fin (n - m) ↪ Fin n :=
    ⟨fun u ↦ ⟨u.val, by omega⟩, fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)⟩
  have hsub : (activeInputs xFat).map emb ⊆ activeInputs x := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact (mem_activeInputs x _).mpr ((mem_activeInputs xFat v).mp hv)
  calc (activeInputs xFat).card = ((activeInputs xFat).map emb).card := (Finset.card_map emb).symm
    _ ≤ (activeInputs x).card := Finset.card_le_card hsub

/-- Number of active inputs in the fat section (`i < n - m`) of a full-capacity crossbar. -/
@[expose] def fullFSFatWeight {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n) : ℕ :=
  weight (fun u : Fin (n - m) ↦ x ⟨u.val, by omega⟩)

/-- **Correctness and `O(m + √(k (n - m)) ln m)` complexity of Algorithm 4**
(`main.tex:606-661`): for `1 ≤ m ≤ n`, error tolerance `δ ∈ (0, 1]`, and any request `x` with
`weight x ≤ m` (having `kFat = fullFSFatWeight hmn x` active inputs in the fat section),
Algorithm 4 outputs a valid matching in `fullFSCrossbar n m` in at most
`2 * m + 288 * √((n - m) * max kFat 1) * (ln (m / δ) + 1)` steps with probability `≥ 1 - δ`. -/
theorem quantumFullFSRoute_spec {n m : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (x : Cslib.BitString n) (hw : weight x ≤ m) :
    ENNReal.ofReal (1 - δ) ≤
      pmfProb (quantumFullFSRoute hmn δ x)
        (fun res ↦ (fullFSCrossbar n m).IsValidMatching (activeInputs x) res.1 ∧
          (res.2 : ℝ) ≤ 2 * (m : ℝ) +
            288 * Real.sqrt (((n - m : ℕ) : ℝ) * (max (fullFSFatWeight hmn x) 1 : ℕ)) *
              (Real.log ((m : ℝ) / δ) + 1)) := by
  classical
  let kFat := fullFSFatWeight hmn x
  unfold quantumFullFSRoute
  by_cases hfat : 0 < n - m
  · simp only [hfat, ↓reduceDIte]
    let xFat : Cslib.BitString (n - m) := fun u ↦ x ⟨u.val, by omega⟩
    have hwFat : weight xFat ≤ m := (weight_fat_le_weight hmn x).trans hw
    have hq := quantumFindAll_spec hfat hm hδ0 hδ1 xFat hwFat
    rw [pmfProb_map]
    refine hq.trans (pmfProb_mono _ ?_)
    rintro ⟨S, q⟩ ⟨rfl, hqle⟩
    refine ⟨fullFS_combine_valid hmn x hw, ?_⟩
    have hcard : (activeInputs xFat).card ≤ m := by rw [card_activeInputs]; exact hwFat
    have hcardR : ((activeInputs xFat).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
    dsimp only at hqle
    have hkFat : fullFSFatWeight hmn x = weight xFat := rfl
    rw [hkFat]
    push_cast at hqle ⊢
    linarith
  · simp only [hfat, ↓reduceDIte]
    have hnm0 : n - m = 0 := by omega
    have hval := fullFS_combine_valid hmn x hw
    dsimp only at hval
    have hempty : (activeInputs (fun u : Fin (n - m) ↦ x ⟨u.val, by omega⟩)).toList = [] := by
      have : activeInputs (fun u : Fin (n - m) ↦ x ⟨u.val, by omega⟩) = ∅ := by
        ext u; exact absurd u.isLt (by omega)
      simp [this]
    have hvalid : (fullFSCrossbar n m).IsValidMatching (activeInputs x)
        (((List.finRange m).filter fun j ↦ x ⟨n - m + j.val, by omega⟩ = true).map
          fun j ↦ (⟨n - m + j.val, by omega⟩, j)).toFinset := by
      simpa [hempty] using hval
    have hbound : (m : ℝ) ≤ 2 * (m : ℝ) +
        288 * Real.sqrt (((n - m : ℕ) : ℝ) * (max kFat 1 : ℕ)) *
          (Real.log ((m : ℝ) / δ) + 1) := by
      rw [hnm0]
      simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_mul, add_zero]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [pmfProb_pure_of_true ⟨hvalid, hbound⟩]
    exact ENNReal.ofReal_le_one.mpr (by linarith)

/-- **Constant-error (`δ = 1 / 3`) `O(√(n m) ln m)` complexity of Algorithm 4**
(`main.tex:655`): for `2 ≤ m ≤ n` and `weight x ≤ m`, Algorithm 4 produces a valid matching
with probability `≥ 2 / 3` using at most `2020 * √(n * m) * ln m` steps. -/
theorem quantumFullFSRoute_spec_const_err {n m : ℕ} (hmn : m ≤ n) (hm : 2 ≤ m)
    (x : Cslib.BitString n) (hw : weight x ≤ m) :
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumFullFSRoute hmn (1 / 3) x)
        (fun res ↦ (fullFSCrossbar n m).IsValidMatching (activeInputs x) res.1 ∧
          (res.2 : ℝ) ≤ 2020 * Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.log (m : ℝ)) := by
  classical
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := by
    have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact hlog2.trans (Real.log_le_log (by norm_num) h2m)
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) := by
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    calc (m : ℝ) = Real.sqrt ((m : ℝ) * (m : ℝ)) :=
          (Real.sqrt_mul_self (Nat.cast_nonneg m)).symm
      _ ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmnR (Nat.cast_nonneg m))
  unfold quantumFullFSRoute
  by_cases hfat : 0 < n - m
  · simp only [hfat, ↓reduceDIte]
    let xFat : Cslib.BitString (n - m) := fun u ↦ x ⟨u.val, by omega⟩
    have hwFat : weight xFat ≤ m := (weight_fat_le_weight hmn x).trans hw
    have hq := quantumFindAll_spec_const_err hfat hm xFat hwFat
    rw [pmfProb_map]
    refine hq.trans (pmfProb_mono _ ?_)
    rintro ⟨S, q⟩ ⟨rfl, hqle⟩
    refine ⟨fullFS_combine_valid hmn x hw, ?_⟩
    have hcardR : ((activeInputs xFat).card : ℝ) ≤ (m : ℝ) := by
      rw [card_activeInputs]; exact_mod_cast hwFat
    have hsqrt_fat : Real.sqrt (((n - m : ℕ) : ℝ) * (m : ℝ)) ≤ Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have hle : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
      exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg m)
    have h2m : 2 * (m : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.log (m : ℝ) := by
      have h1 : 2 * (m : ℝ) ≤ 4 * (m : ℝ) * Real.log (m : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : 4 * (m : ℝ) * Real.log (m : ℝ) ≤
          4 * Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.log (m : ℝ) := by
        nlinarith
      linarith
    push_cast
    nlinarith
  · simp only [hfat, ↓reduceDIte]
    have hval := fullFS_combine_valid hmn x hw
    dsimp only at hval
    have hempty : (activeInputs (fun u : Fin (n - m) ↦ x ⟨u.val, by omega⟩)).toList = [] := by
      have : activeInputs (fun u : Fin (n - m) ↦ x ⟨u.val, by omega⟩) = ∅ := by
        ext u; exact absurd u.isLt (by omega)
      simp [this]
    have hvalid : (fullFSCrossbar n m).IsValidMatching (activeInputs x)
        (((List.finRange m).filter fun j ↦ x ⟨n - m + j.val, by omega⟩ = true).map
          fun j ↦ (⟨n - m + j.val, by omega⟩, j)).toFinset := by
      simpa [hempty] using hval
    have hbound : (m : ℝ) ≤ 2020 * Real.sqrt ((n : ℝ) * (m : ℝ)) * Real.log (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [pmfProb_pure_of_true ⟨hvalid, hbound⟩]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)

/-! ### Algorithm 5: Quantum Bounded-Capacity F-S Concentration (`main.tex:663-716`) -/

/-- **Algorithm 5 (`\label{alg:quantumSparse}`, `main.tex:675-711`)**: quantum routing algorithm
for the bounded-capacity fat-and-slim `(n, m, q)`-concentrator of capacity `c = ⌊m / q⌋`.
Uses `quantumFindAll` on both the slim section (`n - q ≤ m` inputs) and the pseudo-fat section
(`q ≤ m` inputs) with error budget `δ / 2` each, then runs the `O(c)` deterministic routing
backend `routeBoundedFromActive`. -/
noncomputable def quantumBoundedFSRoute {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hnmq : n - m ≤ q) (δ : ℝ) (x : Cslib.BitString n) :
    PMF (Finset (Fin n × Fin m) × ℕ) :=
  let c := m / q
  let xSlim : Cslib.BitString (n - q) := fun i ↦ x ⟨i.val, by omega⟩
  let xFat : Cslib.BitString q := fun r ↦ x ⟨n - q + r.val, by omega⟩
  let slimSearch : PMF (Finset (Fin (n - q)) × ℕ) :=
    if hslim : 0 < n - q then
      quantumFindAll hslim c (monteCarloReps c (δ / 2)) xSlim
    else
      PMF.pure (∅, 0)
  slimSearch.bind fun p₁ ↦
    (quantumFindAll hq0 c (monteCarloReps c (δ / 2)) xFat).map fun p₂ ↦
      let res := routeBoundedFromActive hmn hqm hnmq p₁.1 p₂.1
      (res.1, p₁.2 + p₂.2 + res.2)

private theorem bounded_split_active {n q : ℕ} (hqn : q ≤ n) (x : Cslib.BitString n) :
    let xSlim : Cslib.BitString (n - q) := fun i ↦ x ⟨i.val, by omega⟩
    let xFat : Cslib.BitString q := fun r ↦ x ⟨n - q + r.val, by omega⟩
    (activeInputs xSlim).map (boundedSlimEmb hqn) ∪
        (activeInputs xFat).map (boundedFatEmb hqn) =
      activeInputs x ∧
    weight xSlim + weight xFat = weight x := by
  intro xSlim xFat
  have hpart :
      (activeInputs xSlim).map (boundedSlimEmb hqn) ∪
          (activeInputs xFat).map (boundedFatEmb hqn) =
        activeInputs x := by
    ext u
    simp only [Finset.mem_union, Finset.mem_map, mem_activeInputs, xSlim, xFat,
      boundedSlimEmb_apply, boundedFatEmb_apply]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact hi
      · exact hr
    · intro hx
      by_cases hlt : u.val < n - q
      · exact Or.inl ⟨⟨u.val, hlt⟩, hx, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨u.val - (n - q), by omega⟩, ?_,
          Fin.ext (show n - q + (u.val - (n - q)) = u.val by omega)⟩
        have hu : (⟨n - q + (u.val - (n - q)), by omega⟩ : Fin n) = u := Fin.ext (by dsimp; omega)
        rwa [hu]
  have hdisj :
      Disjoint ((activeInputs xSlim).map (boundedSlimEmb hqn))
        ((activeInputs xFat).map (boundedFatEmb hqn)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨r, _, heq⟩
    have hv : n - q + r.val = i.val := congrArg (Fin.val : Fin n → ℕ) heq
    omega
  refine ⟨hpart, ?_⟩
  rw [← card_activeInputs, ← card_activeInputs, ← card_activeInputs,
    ← Finset.card_map (boundedSlimEmb hqn), ← Finset.card_map (boundedFatEmb hqn),
    ← Finset.card_union_of_disjoint hdisj, hpart]

/-- **Correctness and `O(√(m c) ln c)` complexity of Algorithm 5** (`main.tex:663-716`):
for `0 < q ≤ m ≤ n`, `n - m ≤ q`, `c = ⌊m / q⌋`, error tolerance `δ ∈ (0, 1]`, and any request
`x` of weight `≤ c`, Algorithm 5 produces a valid matching in `boundedFSCrossbar n m q` using at
most `c + 576 * √(m * c) * (ln (c / (δ / 2)) + 1)` steps with probability `≥ 1 - δ`. -/
theorem quantumBoundedFSRoute_spec {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hnmq : n - m ≤ q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (x : Cslib.BitString n) (hw : weight x ≤ m / q) :
    ENNReal.ofReal (1 - δ) ≤
      pmfProb (quantumBoundedFSRoute hmn hq0 hqm hnmq δ x)
        (fun res ↦ (boundedFSCrossbar n m q).IsValidMatching (activeInputs x) res.1 ∧
          (res.2 : ℝ) ≤ ((m / q : ℕ) : ℝ) +
            576 * Real.sqrt ((m : ℝ) * ((m / q : ℕ) : ℝ)) *
              (Real.log (((m / q : ℕ) : ℝ) / (δ / 2)) + 1)) := by
  classical
  set c := m / q
  have hc1 : 1 ≤ c := Nat.div_pos hqm hq0
  have hδ2_pos : 0 < δ / 2 := by linarith
  have hδ2_le : δ / 2 ≤ 1 := by linarith
  let xSlim : Cslib.BitString (n - q) := fun i ↦ x ⟨i.val, by omega⟩
  let xFat : Cslib.BitString q := fun r ↦ x ⟨n - q + r.val, by omega⟩
  have hsplit := bounded_split_active (by omega : q ≤ n) x
  dsimp only at hsplit
  have hw_sum : weight xSlim + weight xFat = weight x := hsplit.2
  have hwSlim : weight xSlim ≤ c := by omega
  have hwFat : weight xFat ≤ c := by omega
  have hlog_nn : (0 : ℝ) ≤ Real.log ((c : ℝ) / (δ / 2)) + 1 := by
    have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
    have hdiv : (1 : ℝ) ≤ (c : ℝ) / (δ / 2) := (one_le_div hδ2_pos).mpr (hδ2_le.trans hcR)
    linarith [Real.log_nonneg hdiv]
  let P₁ : Finset (Fin (n - q)) × ℕ → Prop := fun p₁ ↦
    p₁.1 = activeInputs xSlim ∧
    (p₁.2 : ℝ) ≤ 288 * Real.sqrt ((m : ℝ) * (c : ℝ)) * (Real.log ((c : ℝ) / (δ / 2)) + 1)
  let Q : Finset (Fin n × Fin m) × ℕ → Prop := fun res ↦
    (boundedFSCrossbar n m q).IsValidMatching (activeInputs x) res.1 ∧
    (res.2 : ℝ) ≤ (c : ℝ) +
      576 * Real.sqrt ((m : ℝ) * (c : ℝ)) * (Real.log ((c : ℝ) / (δ / 2)) + 1)
  unfold quantumBoundedFSRoute
  have hslim_prob : ENNReal.ofReal (1 - δ / 2) ≤
      pmfProb (if hslim : 0 < n - q then
          quantumFindAll hslim c (monteCarloReps c (δ / 2)) xSlim
        else PMF.pure (∅, 0)) P₁ := by
    by_cases hslim : 0 < n - q
    · simp only [hslim, ↓reduceDIte]
      have hq := quantumFindAll_spec hslim hc1 hδ2_pos hδ2_le xSlim hwSlim
      refine hq.trans (pmfProb_mono _ ?_)
      rintro ⟨S₁, q₁⟩ ⟨hS₁, hq₁⟩
      refine ⟨hS₁, ?_⟩
      have hsqrt_le :
          Real.sqrt (((n - q : ℕ) : ℝ) * (max (weight xSlim) 1 : ℕ)) ≤
            Real.sqrt ((m : ℝ) * (c : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have h1 : ((n - q : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n - q ≤ m by omega)
        have h2 : ((max (weight xSlim) 1 : ℕ) : ℝ) ≤ (c : ℝ) := by
          exact_mod_cast max_le hwSlim hc1
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc (q₁ : ℝ)
          ≤ 288 * Real.sqrt (((n - q : ℕ) : ℝ) * (max (weight xSlim) 1 : ℕ)) *
              (Real.log ((c : ℝ) / (δ / 2)) + 1) := hq₁
        _ ≤ 288 * Real.sqrt ((m : ℝ) * (c : ℝ)) * (Real.log ((c : ℝ) / (δ / 2)) + 1) := by
              nlinarith
    · simp only [hslim, ↓reduceDIte]
      have hempty : (∅ : Finset (Fin (n - q))) = activeInputs xSlim := by
        ext i; exact absurd i.isLt (by omega)
      have hP1 : P₁ (∅, 0) := by
        refine ⟨hempty, ?_⟩
        simp only [Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlog_nn
      rw [pmfProb_pure_of_true hP1]
      exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hmul_prob : ENNReal.ofReal (1 - δ) ≤
      ENNReal.ofReal (1 - δ / 2) * ENNReal.ofReal (1 - δ / 2) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine hmul_prob.trans ?_
  refine pmfProb_bind_ge _ _ P₁ Q hslim_prob ?_
  rintro ⟨S₁, q₁⟩ ⟨rfl, hq₁⟩
  rw [pmfProb_map]
  have hq2 := quantumFindAll_spec hq0 hc1 hδ2_pos hδ2_le xFat hwFat
  refine hq2.trans (pmfProb_mono _ ?_)
  rintro ⟨S₂, q₂⟩ ⟨rfl, hq₂⟩
  have hcard_le : (activeInputs xSlim).card + (activeInputs xFat).card ≤ c := by
    rw [card_activeInputs, card_activeInputs]; omega
  have hroute := routeBoundedFromActive_spec hmn hq0 hqm hnmq
    (activeInputs xSlim) (activeInputs xFat) hcard_le
  refine ⟨?_, ?_⟩
  · have hv := hroute.1
    rw [hsplit.1] at hv
    exact hv
  · have hsqrt_le :
        Real.sqrt ((q : ℝ) * (max (weight xFat) 1 : ℕ)) ≤ Real.sqrt ((m : ℝ) * (c : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqm
      have h2 : ((max (weight xFat) 1 : ℕ) : ℝ) ≤ (c : ℝ) := by
        exact_mod_cast max_le hwFat hc1
      exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hq2' : (q₂ : ℝ) ≤
        288 * Real.sqrt ((m : ℝ) * (c : ℝ)) * (Real.log ((c : ℝ) / (δ / 2)) + 1) := by
      calc (q₂ : ℝ)
          ≤ 288 * Real.sqrt ((q : ℝ) * (max (weight xFat) 1 : ℕ)) *
              (Real.log ((c : ℝ) / (δ / 2)) + 1) := hq₂
        _ ≤ 288 * Real.sqrt ((m : ℝ) * (c : ℝ)) * (Real.log ((c : ℝ) / (δ / 2)) + 1) := by
              nlinarith
    have hstep : ((routeBoundedFromActive hmn hqm hnmq
          (activeInputs xSlim) (activeInputs xFat)).2 : ℝ) ≤ (c : ℝ) := by
      have h1 : (routeBoundedFromActive hmn hqm hnmq
          (activeInputs xSlim) (activeInputs xFat)).2 ≤ c := hroute.2.trans hcard_le
      exact_mod_cast h1
    dsimp only at hq₁ ⊢
    push_cast
    linarith

/-- **Constant-error (`δ = 1 / 3`) `O(√(m c) ln c) = O(√(n c) ln c)` complexity of Algorithm 5**
(`main.tex:669-672`): for `2 ≤ c = ⌊m / q⌋` and `weight x ≤ c`, Algorithm 5 produces a valid
matching with probability `≥ 2 / 3` using at most
`3458 * √(m * c) * ln c ≤ 3458 * √(n * c) * ln c` steps. -/
theorem quantumBoundedFSRoute_spec_const_err {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q)
    (hqm : q ≤ m) (hnmq : n - m ≤ q) (hc2 : 2 ≤ m / q)
    (x : Cslib.BitString n) (hw : weight x ≤ m / q) :
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumBoundedFSRoute hmn hq0 hqm hnmq (1 / 3) x)
        (fun res ↦ (boundedFSCrossbar n m q).IsValidMatching (activeInputs x) res.1 ∧
          (res.2 : ℝ) ≤ 3458 * Real.sqrt ((m : ℝ) * ((m / q : ℕ) : ℝ)) *
            Real.log ((m / q : ℕ) : ℝ) ∧
          (res.2 : ℝ) ≤ 3458 * Real.sqrt ((n : ℝ) * ((m / q : ℕ) : ℝ)) *
            Real.log ((m / q : ℕ) : ℝ)) := by
  classical
  set c := m / q
  have hbase := quantumBoundedFSRoute_spec hmn hq0 hqm hnmq
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) x hw
  have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h23] at hbase
  refine hbase.trans (pmfProb_mono _ ?_)
  rintro ⟨M, steps⟩ ⟨hvalid, hsteps⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcR : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
  have hlogc : Real.log 2 ≤ Real.log (c : ℝ) := Real.log_le_log (by norm_num) hcR
  have hlog6 : Real.log (6 : ℝ) ≤ 3 * Real.log 2 := by
    have h8 : Real.log (6 : ℝ) ≤ Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at h8
  have hlog_bound : Real.log ((c : ℝ) / ((1 / 3 : ℝ) / 2)) + 1 ≤ 6 * Real.log (c : ℝ) := by
    have hmul : (c : ℝ) / ((1 / 3 : ℝ) / 2) = 6 * (c : ℝ) := by ring
    rw [hmul, Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hc_le_m : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.div_le_self m q
  have hc_le_sqrt : (c : ℝ) ≤ Real.sqrt ((m : ℝ) * (c : ℝ)) := by
    calc (c : ℝ) = Real.sqrt ((c : ℝ) * (c : ℝ)) :=
          (Real.sqrt_mul_self (Nat.cast_nonneg c)).symm
      _ ≤ Real.sqrt ((m : ℝ) * (c : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc_le_m (Nat.cast_nonneg c))
  have hc_le_term : (c : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) * (c : ℝ)) * Real.log (c : ℝ) := by
    have h1 : (c : ℝ) ≤ 2 * (c : ℝ) * Real.log (c : ℝ) := by nlinarith
    have h2 : 2 * (c : ℝ) * Real.log (c : ℝ) ≤
        2 * Real.sqrt ((m : ℝ) * (c : ℝ)) * Real.log (c : ℝ) := by
      nlinarith
    linarith
  have hm_bd : (steps : ℝ) ≤ 3458 * Real.sqrt ((m : ℝ) * (c : ℝ)) * Real.log (c : ℝ) := by
    have hsqrt_nn : 0 ≤ Real.sqrt ((m : ℝ) * (c : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hmn_sqrt : Real.sqrt ((m : ℝ) * (c : ℝ)) ≤ Real.sqrt ((n : ℝ) * (c : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Nat.cast_nonneg c)
  refine ⟨hvalid, hm_bd, ?_⟩
  have hlogc_nn : 0 ≤ Real.log (c : ℝ) := by linarith
  nlinarith

/-! ### Algorithm 6: Quantum Regular F-S Concentration (`main.tex:719-769`) -/

/-- **Algorithm 6 (`\label{alg:quantumRegular}`, `main.tex:726-769`)**: quantum routing algorithm
for the regular fat-and-slim `(p * m, m)`-concentrator (`p ≥ 3, p ∣ m, 1 ≤ m`).
Discovers all active inputs via `quantumFindAll` across all `n = p * m` inputs and invokes the
`O(m)` routing backend `routeRegularFromActiveSet`. -/
noncomputable def quantumRegularFSRoute {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m) (δ : ℝ)
    (x : Cslib.BitString (p * m)) : PMF (Finset (Fin (p * m) × Fin m) × ℕ) :=
  (quantumFindAll (Nat.mul_pos (by omega) hm) m (monteCarloReps m δ) x).map fun res ↦
    let r := routeRegularFromActiveSet hp res.1
    (r.1, res.2 + r.2)

/-- **Correctness and `O(m + √(n k) ln m)` complexity of Algorithm 6** (`main.tex:719-769`):
for `3 ≤ p`, `p ∣ m`, `1 ≤ m`, `δ ∈ (0, 1]`, and `weight x ≤ m`, Algorithm 6 produces a valid
matching in `regularFSCrossbar p m` using at most
`9 * m + 288 * √((p * m) * max (weight x) 1) * (ln (m / δ) + 1)` steps with probability `≥ 1 - δ`.
-/
theorem quantumRegularFSRoute_spec {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m) (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (x : Cslib.BitString (p * m)) (hw : weight x ≤ m) :
    ENNReal.ofReal (1 - δ) ≤
      pmfProb (quantumRegularFSRoute hp hm δ x)
        (fun res ↦ (regularFSCrossbar p m).IsValidMatching (activeInputs x) res.1 ∧
          (res.2 : ℝ) ≤ 9 * (m : ℝ) +
            288 * Real.sqrt (((p * m : ℕ) : ℝ) * (max (weight x) 1 : ℕ)) *
              (Real.log ((m : ℝ) / δ) + 1)) := by
  classical
  unfold quantumRegularFSRoute
  rw [pmfProb_map]
  have hq := quantumFindAll_spec (Nat.mul_pos (by omega) hm) hm hδ0 hδ1 x hw
  refine hq.trans (pmfProb_mono _ ?_)
  rintro ⟨S, q⟩ ⟨rfl, hqle⟩
  have hcard : (activeInputs x).card ≤ m := by rwa [card_activeInputs]
  have hroute := routeRegularFromActiveSet_spec hp hpm (activeInputs x) hcard
  have hpm_le : p ≤ m := Nat.le_of_dvd hm hpm
  have hsteps9 : (routeRegularFromActiveSet hp (activeInputs x)).2 ≤ 9 * m := by omega
  have hsteps9R : ((routeRegularFromActiveSet hp (activeInputs x)).2 : ℝ) ≤ 9 * (m : ℝ) := by
    exact_mod_cast hsteps9
  refine ⟨hroute.1, ?_⟩
  dsimp only at hqle ⊢
  push_cast at hqle ⊢
  linarith

/-- **Constant-error (`δ = 1 / 3`) `O(√(n m) ln m)` complexity of Algorithm 6**
(`main.tex:724`): for `3 ≤ p`, `p ∣ m`, `1 ≤ m` (hence `m ≥ 3 ≥ 2`), and `weight x ≤ m`,
Algorithm 6 outputs a valid matching with probability `≥ 2 / 3` using at most
`2034 * √((p * m) * m) * ln m` steps. -/
theorem quantumRegularFSRoute_spec_const_err {p m : ℕ} (hp : 3 ≤ p) (hpm : p ∣ m) (hm : 1 ≤ m)
    (x : Cslib.BitString (p * m)) (hw : weight x ≤ m) :
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumRegularFSRoute hp hm (1 / 3) x)
        (fun res ↦ (regularFSCrossbar p m).IsValidMatching (activeInputs x) res.1 ∧
          (res.2 : ℝ) ≤ 2034 * Real.sqrt (((p * m : ℕ) : ℝ) * (m : ℝ)) * Real.log (m : ℝ)) := by
  classical
  have hpm_le : p ≤ m := Nat.le_of_dvd hm hpm
  have hm2 : 2 ≤ m := by omega
  unfold quantumRegularFSRoute
  rw [pmfProb_map]
  have hq := quantumFindAll_spec_const_err (Nat.mul_pos (by omega) hm) hm2 x hw
  refine hq.trans (pmfProb_mono _ ?_)
  rintro ⟨S, q⟩ ⟨rfl, hqle⟩
  have hcard : (activeInputs x).card ≤ m := by rwa [card_activeInputs]
  have hroute := routeRegularFromActiveSet_spec hp hpm (activeInputs x) hcard
  have hsteps9 : (routeRegularFromActiveSet hp (activeInputs x)).2 ≤ 9 * m := by omega
  have hsteps9R : ((routeRegularFromActiveSet hp (activeInputs x)).2 : ℝ) ≤ 9 * (m : ℝ) := by
    exact_mod_cast hsteps9
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogm : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hm2))
  have hm_le_pm : (m : ℝ) ≤ ((p * m : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left m (by omega)
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt (((p * m : ℕ) : ℝ) * (m : ℝ)) := by
    calc (m : ℝ) = Real.sqrt ((m : ℝ) * (m : ℝ)) :=
          (Real.sqrt_mul_self (Nat.cast_nonneg m)).symm
      _ ≤ Real.sqrt (((p * m : ℕ) : ℝ) * (m : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm_le_pm (Nat.cast_nonneg m))
  have h9m : 9 * (m : ℝ) ≤ 18 * Real.sqrt (((p * m : ℕ) : ℝ) * (m : ℝ)) * Real.log (m : ℝ) := by
    have h1 : 9 * (m : ℝ) ≤ 18 * (m : ℝ) * Real.log (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : 18 * (m : ℝ) * Real.log (m : ℝ) ≤
        18 * Real.sqrt (((p * m : ℕ) : ℝ) * (m : ℝ)) * Real.log (m : ℝ) := by
      nlinarith
    linarith
  refine ⟨hroute.1, ?_⟩
  dsimp only at hqle ⊢
  push_cast at hqle h9m ⊢
  linarith

/-! ### Asymptotic Speedup & Parallelization Theorems (`main.tex:68-69, 657-660, 672, 776-784`) -/

/-- **Threshold regime (`main.tex:657`)**: if `c(k) * (ln c(k))² = O(n(k))` (in particular when
`n = Θ(c ln² c)`), then `√(n(k) * c(k)) * ln c(k) = O(n(k))`. -/
theorem quantum_isBigO_of_isBigO {α : Type*} {l : Filter α} {c n : α → ℝ}
    (hc : ∀ᶠ k in l, 1 ≤ c k) (hn : ∀ᶠ k in l, 0 < n k)
    (hO : (fun k ↦ c k * (Real.log (c k)) ^ 2) =O[l] n) :
    (fun k ↦ Real.sqrt (n k * c k) * Real.log (c k)) =O[l] n := by
  rw [Asymptotics.isBigO_iff] at hO ⊢
  rcases hO with ⟨C, hC⟩
  refine ⟨Real.sqrt (max C 0), ?_⟩
  filter_upwards [hc, hn, hC] with k hck hnk hCk
  have hlog_nn : 0 ≤ Real.log (c k) := Real.log_nonneg hck
  have hprod_nn : 0 ≤ n k * c k := by positivity
  have hval_nn : 0 ≤ Real.sqrt (n k * c k) * Real.log (c k) := by positivity
  rw [Real.norm_of_nonneg hval_nn, Real.norm_of_nonneg hnk.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnk.le] at hCk
  have hsq : (Real.sqrt (n k * c k) * Real.log (c k)) ^ 2 ≤
      (Real.sqrt (max C 0) * n k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod_nn, mul_pow, Real.sq_sqrt (le_max_right C 0)]
    have hCle : C ≤ max C 0 := le_max_left C 0
    nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt (max C 0) * n k := by positivity
  nlinarith [sq_nonneg (Real.sqrt (n k * c k) * Real.log (c k) - Real.sqrt (max C 0) * n k)]

/-- **Strict quantum speedup criterion (`main.tex:68-69, 658, 672`)**: if
`c(k) * (ln c(k))² = o(n(k))`, then `√(n(k) * c(k)) * ln c(k) = o(n(k))`. -/
theorem quantum_isLittleO_of_isLittleO {α : Type*} {l : Filter α} {c n : α → ℝ}
    (hc : ∀ᶠ k in l, 1 ≤ c k) (hn : ∀ᶠ k in l, 0 < n k)
    (ho : (fun k ↦ c k * (Real.log (c k)) ^ 2) =o[l] n) :
    (fun k ↦ Real.sqrt (n k * c k) * Real.log (c k)) =o[l] n := by
  rw [Asymptotics.isLittleO_iff] at ho ⊢
  intro ε hε
  filter_upwards [hc, hn, ho (sq_pos_of_pos hε)] with k hck hnk hεk
  have hlog_nn : 0 ≤ Real.log (c k) := Real.log_nonneg hck
  have hprod_nn : 0 ≤ n k * c k := by positivity
  have hval_nn : 0 ≤ Real.sqrt (n k * c k) * Real.log (c k) := by positivity
  rw [Real.norm_of_nonneg hval_nn, Real.norm_of_nonneg hnk.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hnk.le] at hεk
  have hsq : (Real.sqrt (n k * c k) * Real.log (c k)) ^ 2 ≤ (ε * n k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hprod_nn, mul_pow]
    nlinarith
  nlinarith [sq_nonneg (Real.sqrt (n k * c k) * Real.log (c k) - ε * n k),
    mul_nonneg hε.le hnk.le]

/-- **Polynomial capacity criterion (`main.tex:660, 779`)**: for every `μ < 1` (in particular
every `0 < μ < 1`), `x^μ * (ln (x^μ))² = o(x)` as `x → ∞`. -/
theorem rpow_mul_log_sq_isLittleO {μ : ℝ} (hμ1 : μ < 1) :
    (fun x : ℝ ↦ x ^ μ * (Real.log (x ^ μ)) ^ 2) =o[atTop] id := by
  have hr : 0 < (1 - μ) / 2 := by linarith
  have hlog : Real.log =o[atTop] fun x : ℝ ↦ x ^ ((1 - μ) / 2) :=
    isLittleO_log_rpow_atTop hr
  have hsq : (fun x : ℝ ↦ (Real.log x) ^ 2) =o[atTop] fun x : ℝ ↦ x ^ (1 - μ) := by
    have hmul := hlog.mul hlog
    refine hmul.congr' (Eventually.of_forall fun x ↦ by ring) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    congr 1; ring
  have hmul_rpow : (fun x : ℝ ↦ x ^ μ * (Real.log x) ^ 2) =o[atTop] id := by
    have h1 := (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ μ) atTop).mul_isLittleO hsq
    refine h1.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add hx]
    simp
  have hconst := hmul_rpow.const_mul_left (μ ^ 2)
  refine hconst.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.log_rpow hx]
  ring

/-- **Sublinear runtime for polynomial capacity `c = n^μ`** (`main.tex:660, 779`):
for every `0 < μ < 1`, `√(x * x^μ) * ln (x^μ) = O(x^{(1 + μ) / 2} * ln x)`. -/
theorem quantum_rpow_isBigO {μ : ℝ} (hμ0 : 0 < μ) :
    (fun x : ℝ ↦ Real.sqrt (x * x ^ μ) * Real.log (x ^ μ)) =O[atTop]
      fun x : ℝ ↦ x ^ ((1 + μ) / 2) * Real.log x := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨μ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hsqrt : Real.sqrt (x * x ^ μ) = x ^ ((1 + μ) / 2) := by
    rw [Real.sqrt_eq_rpow, show x * x ^ μ = x ^ (1 + μ) by
      rw [Real.rpow_add hx0, Real.rpow_one], ← Real.rpow_mul hx0.le]
    congr 1; ring
  rw [hsqrt, Real.log_rpow hx0]
  have hnn : 0 ≤ x ^ ((1 + μ) / 2) * Real.log x :=
    mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx)
  rw [show x ^ ((1 + μ) / 2) * (μ * Real.log x) = μ * (x ^ ((1 + μ) / 2) * Real.log x) by ring,
    Real.norm_of_nonneg (mul_nonneg hμ0.le hnn), Real.norm_of_nonneg hnn]

/-- **Strict sublinear speedup for every polynomial capacity `c = n^μ`, `0 < μ < 1`**
(`main.tex:660, 779`): `√(x * x^μ) * ln (x^μ) = o(x)` as `x → ∞`. -/
theorem quantum_rpow_isLittleO {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (fun x : ℝ ↦ Real.sqrt (x * x ^ μ) * Real.log (x ^ μ)) =o[atTop] id := by
  refine quantum_isLittleO_of_isLittleO ?_ (eventually_gt_atTop (0 : ℝ))
    (rpow_mul_log_sq_isLittleO hμ1)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact Real.one_le_rpow hx hμ0.le

/-- **Square-root capacity specialization (`m = √n`, `μ = 1 / 2`, `main.tex:659`)**:
`√(x * √x) * ln (√x) = O(x^{3/4} * ln x)` and `= o(x)` as `x → ∞`. -/
theorem quantum_sqrt_isBigO :
    (fun x : ℝ ↦ Real.sqrt (x * Real.sqrt x) * Real.log (Real.sqrt x)) =O[atTop]
      fun x : ℝ ↦ x ^ ((3 : ℝ) / 4) * Real.log x := by
  have h := quantum_rpow_isBigO (μ := (1 : ℝ) / 2) (by norm_num)
  have hpow : ((1 : ℝ) + 1 / 2) / 2 = 3 / 4 := by norm_num
  rw [hpow] at h
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  simp [Real.sqrt_eq_rpow]

theorem quantum_sqrt_isLittleO :
    (fun x : ℝ ↦ Real.sqrt (x * Real.sqrt x) * Real.log (Real.sqrt x)) =o[atTop] id := by
  have h := quantum_rpow_isLittleO (μ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  simp [Real.sqrt_eq_rpow]

/-- **Parallel processor scaling comparison (`main.tex:781-784`)**: with `k` replicated processors
(`1 ≤ k ≤ n`), classical search scales as `n / k` while quantum search scales as
`√(n / k) = √n / √k`; thus quantum search strictly beats classical search iff `k < n`, with
both reducing to `1` at `k = n`. -/
theorem parallel_speedup_comparison {n k : ℝ} (hn : 0 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Real.sqrt (n / k) = Real.sqrt n / Real.sqrt k ∧
    (Real.sqrt (n / k) < n / k ↔ k < n) := by
  have hk0 : 0 < k := by linarith
  refine ⟨Real.sqrt_div hn.le k, ?_⟩
  have hdiv_ge : 1 ≤ n / k := (one_le_div hk0).mpr hkn
  constructor
  · intro hlt
    by_contra hge
    have hkeq : k = n := by linarith
    rw [hkeq, div_self hn.ne', Real.sqrt_one] at hlt
    exact lt_irrefl _ hlt
  · intro hkn_lt
    have hgt1 : 1 < n / k := (one_lt_div hk0).mpr hkn_lt
    have hsq : (Real.sqrt (n / k)) ^ 2 < (n / k) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    have hnn : 0 ≤ Real.sqrt (n / k) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (n / k - Real.sqrt (n / k))]

/-! ### Non-Degenerate Intended-Domain Joint Witnesses -/

/-- Input bitstring for the Figure 1 `(11, 5)` joint witness (`2` slim + `3` fat active inputs). -/
@[expose] def fig1WitnessInput : Cslib.BitString 11 :=
  fun i ↦ decide (i.val ∈ ({0, 2, 5, 6, 9} : Finset ℕ))

/-- Joint non-vacuity witness for the Figure 1 `(11, 5)` full-capacity fat-and-slim concentrator
(`main.tex:125-131`), exercising both slim (`2` active) and fat (`3` active) inputs across
Algorithm 1 and Algorithm 4. -/
theorem witness_fullFS_fig1 :
    weight fig1WitnessInput = 5 ∧
    (fullFSCrossbar 11 5).crosspointCount = 35 ∧
    (fullFSCrossbar 11 5).IsValidMatching (activeInputs fig1WitnessInput)
      (classicalFullFSRoute (n := 11) (m := 5) (by omega) fig1WitnessInput).1 ∧
    (classicalFullFSRoute (n := 11) (m := 5) (by omega) fig1WitnessInput).2 = 11 ∧
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumFullFSRoute (n := 11) (m := 5) (by omega) (1 / 3) fig1WitnessInput)
        (fun res ↦ (fullFSCrossbar 11 5).IsValidMatching (activeInputs fig1WitnessInput) res.1 ∧
          (res.2 : ℝ) ≤ 2020 * Real.sqrt ((11 : ℝ) * (5 : ℝ)) * Real.log (5 : ℝ)) := by
  let x := fig1WitnessInput
  have hw : weight x = 5 := by
    rw [← card_activeInputs]
    decide
  refine ⟨hw, fig1_fullFSCrossbar_crosspointCount,
    classicalFullFSRoute_valid (by omega) x hw.le,
    classicalFullFSRoute_steps (by omega) x,
    quantumFullFSRoute_spec_const_err (by omega) (by omega) x hw.le⟩

/-- Input bitstring for the Figure 2 `(9, 7, 2)` joint witness (`1` slim + `2` fat active
inputs). -/
@[expose] def fig2WitnessInput : Cslib.BitString 9 :=
  fun i ↦ decide (i.val ∈ ({1, 7, 8} : Finset ℕ))

/-- Joint non-vacuity witness for the Figure 2 `(9, 7, 2)` bounded-capacity fat-and-slim
concentrator (`c = 3`, `main.tex:138-153`), exercising both slim (`1` active) and pseudo-fat
(`2` active) inputs across Algorithm 2 and Algorithm 5. -/
theorem witness_boundedFS_fig2 :
    weight fig2WitnessInput = 3 ∧
    (boundedFSCrossbar 9 7 2).crosspointCount = 13 ∧
    (boundedFSCrossbar 9 7 2).IsValidMatching (activeInputs fig2WitnessInput)
      (classicalBoundedFSRoute (n := 9) (m := 7) (q := 2)
        (by omega) (by omega) (by omega) fig2WitnessInput).1 ∧
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumBoundedFSRoute (n := 9) (m := 7) (q := 2)
          (by omega) (by omega) (by omega) (by omega) (1 / 3) fig2WitnessInput)
        (fun res ↦ (boundedFSCrossbar 9 7 2).IsValidMatching (activeInputs fig2WitnessInput) res.1 ∧
          (res.2 : ℝ) ≤ 3458 * Real.sqrt ((7 : ℝ) * ((7 / 2 : ℕ) : ℝ)) *
            Real.log ((7 / 2 : ℕ) : ℝ) ∧
          (res.2 : ℝ) ≤ 3458 * Real.sqrt ((9 : ℝ) * ((7 / 2 : ℕ) : ℝ)) *
            Real.log ((7 / 2 : ℕ) : ℝ)) := by
  let x := fig2WitnessInput
  have hw : weight x = 3 := by
    rw [← card_activeInputs]
    decide
  have hcp : (boundedFSCrossbar 9 7 2).crosspointCount = 13 := by
    rw [boundedFSCrossbar_crosspointCount (by omega) (by omega) (by omega) (by omega)]
  refine ⟨hw, hcp,
    classicalBoundedFSRoute_valid (by omega) (by omega) (by omega) (by omega) x (by omega),
    quantumBoundedFSRoute_spec_const_err (by omega) (by omega) (by omega) (by omega)
      (by omega) x (by omega)⟩

/-- Section active-index lists for the Figure 3 `(18, 6)` Case (b) joint witness. -/
@[expose] def fig3CaseBWitnessLists : Fin 3 → List (Fin 6) :=
  fun _ ↦ [⟨0, by omega⟩, ⟨3, by omega⟩]

/-- Input bitstring for the Figure 3 `(18, 6)` Case (b) joint witness. -/
@[expose] def fig3CaseBWitnessInput : Cslib.BitString 18 :=
  fun u ↦ decide (u.val % 6 ∈ ({0, 3} : Finset ℕ))

/-- Joint non-vacuity witness for the Figure 3 `(18, 6)` regular fat-and-slim concentrator
(`p = 3, m = 6`, `main.tex:157-170`), exercising Case (b) strictly non-diagonal routing,
Algorithm 3, and Algorithm 6. -/
theorem witness_regularFS_fig3_caseB :
    weight fig3CaseBWitnessInput = 6 ∧
    (regularFSCrossbar 3 6).IsValidMatching (regularListInputs fig3CaseBWitnessLists)
      (routeRegularCaseB (by omega) fig3CaseBWitnessLists).1 ∧
    (∀ e ∈ (routeRegularCaseB (by omega) fig3CaseBWitnessLists).1, e.2.val / 2 ≠ e.1.val / 6) ∧
    (regularFSCrossbar 3 6).IsValidMatching (activeInputs fig3CaseBWitnessInput)
      (classicalRegularFSRoute (p := 3) (m := 6) (by omega) fig3CaseBWitnessInput).1 ∧
    ENNReal.ofReal (2 / 3) ≤
      pmfProb (quantumRegularFSRoute (p := 3) (m := 6) (by omega) (by omega) (1 / 3)
          fig3CaseBWitnessInput)
        (fun res ↦ (regularFSCrossbar 3 6).IsValidMatching
            (activeInputs fig3CaseBWitnessInput) res.1 ∧
          (res.2 : ℝ) ≤ 2034 * Real.sqrt (((3 * 6 : ℕ) : ℝ) * (6 : ℝ)) * Real.log (6 : ℝ)) := by
  let R := fig3CaseBWitnessLists
  let x := fig3CaseBWitnessInput
  have hw : weight x = 6 := by
    rw [← card_activeInputs]
    decide
  have hnd : ∀ j : Fin 3, (R j).Nodup := by decide
  have hsum : ∑ j : Fin 3, (R j).length = 6 := by decide
  have hlight : ∀ j : Fin 3, (R j).length ≤ 6 - 6 / 3 := by decide
  have hB := routeRegularCaseB_spec (p := 3) (m := 6) (by omega) ⟨2, rfl⟩ R hnd hsum hlight
  refine ⟨hw, hB.1, hB.2.1,
    (classicalRegularFSRoute_spec (p := 3) (m := 6) (by omega) ⟨2, rfl⟩ x hw.le).1,
    quantumRegularFSRoute_spec_const_err (p := 3) (m := 6) (by omega) ⟨2, rfl⟩ (by omega)
      x hw.le⟩

/-- Section active-index lists for the `m = 12, p = 3` Case (a) example (`main.tex:468`). -/
@[expose] def regularCaseAExampleLists : Fin 3 → List (Fin 12) := fun j ↦
  if j.val = 0 then
    [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩,
      ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩]
  else if j.val = 1 then
    [⟨0, by omega⟩, ⟨1, by omega⟩]
  else
    [⟨0, by omega⟩]

/-- Joint non-vacuity witness for the paper's `m = 12, p = 3` Case (a) example (`main.tex:468`):
section `0` has `9 > 12 - 12 / 3 = 8` active inputs and sections `1, 2` have `3` active inputs,
exercising Case (a) routing and Algorithm 6. -/
theorem witness_regularFS_caseA_example :
    (regularFSCrossbar 3 12).IsValidMatching (regularListInputs regularCaseAExampleLists)
      (routeRegularCaseA (by omega) regularCaseAExampleLists ⟨0, by omega⟩).1 ∧
    (routeRegularCaseA (by omega) regularCaseAExampleLists ⟨0, by omega⟩).2 ≤ 48 := by
  let R := regularCaseAExampleLists
  have hnd : ∀ j : Fin 3, (R j).Nodup := by decide
  have hsum : ∑ j : Fin 3, (R j).length = 12 := by decide
  have hheavy : 12 - 12 / 3 < (R ⟨0, by omega⟩).length := by decide
  exact routeRegularCaseA_spec (p := 3) (m := 12) (by omega) ⟨4, rfl⟩ R hnd hsum
    ⟨0, by omega⟩ hheavy

end Papers.arxiv_2103_09818
