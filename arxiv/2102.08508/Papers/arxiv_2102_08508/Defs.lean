module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyuan Zhao, Yue Sun, Feng Zhao, "Refined
   Eulerian numbers and ballot permutations", arXiv:2102.08508 (arXiv:2102.08508v1),
   https://arxiv.org/abs/2102.08508, DOI: https://doi.org/10.1016/j.aam.2021.102300. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Combinatorial Statistics, Ballot Permutations, Spiro's Statistic, and Factors

This module formalizes the permutation-level definitions of Section 1 of Tongyuan Zhao, Yue Sun,
and Feng Zhao, *Refined Eulerian numbers and ballot permutations* (`arXiv:2102.08508v1`) under
standard Lean axioms, reusing `Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`,
`Equiv.Perm.ascentSet`, `Equiv.Perm.ascentCount`, and `Equiv.Perm.toWord` from `PaperLib`.

## Main declarations

* `Papers.«arxiv-2102.08508».permHeight`, `Papers.«arxiv-2102.08508».prefixDescentCount`,
  `Papers.«arxiv-2102.08508».prefixAscentCount`, `Papers.«arxiv-2102.08508».prefixHeight`:
  permutation height $h(\pi) = \mathrm{asc}(\pi) - \mathrm{des}(\pi)$ and prefix statistics.
* `Papers.«arxiv-2102.08508».IsBallot`, `Papers.«arxiv-2102.08508».ballotPermFinset`,
  `Papers.«arxiv-2102.08508».ballotNumber`, `Papers.«arxiv-2102.08508».IsDyck`: ballot
  permutations $\mathscr{B}_n$, ballot numbers $b_n$, and Dyck permutations.
* `Papers.«arxiv-2102.08508».IsCycleWord`, `Papers.«arxiv-2102.08508».cycleWordDescent`,
  `Papers.«arxiv-2102.08508».cycleWordAscent`, `Papers.«arxiv-2102.08508».orbitFinset`,
  `Papers.«arxiv-2102.08508».orbitSet`, `Papers.«arxiv-2102.08508».orbitDescentCount`,
  `Papers.«arxiv-2102.08508».orbitAscentCount`, `Papers.«arxiv-2102.08508».spiroStat`: cycle words,
  cyclic descents $\mathrm{cdes}(c)$, cyclic ascents $\mathrm{casc}(c)$, cycle orbits, and Spiro's
  statistic $M(\pi)$.
* `Papers.«arxiv-2102.08508».IsOddOrder`, `Papers.«arxiv-2102.08508».oddOrderPermFinset`,
  `Papers.«arxiv-2102.08508».oddOrderSpiroCount`: odd-order permutations $\mathscr{O}_n$ and their
  refinement by $M(\pi)$.
* `Papers.«arxiv-2102.08508».toWord_eq_ofFn`, `Papers.«arxiv-2102.08508».HasWordFactor`,
  `Papers.«arxiv-2102.08508».HasCyclicFactor`:
  word representation (`toWord_eq_ofFn`), contiguous word factors, and cyclic factors of
  permutations.

## Source correspondence

* `main.tex` (`arXiv:2102.08508v1`, Section 1, lines 108–226):
  height $h(\pi)$, ballot permutations $\mathscr{B}_n$, ballot numbers $b_n$, Dyck permutations,
  odd-order permutations $\mathscr{O}_n$, cyclic descents/ascents, Spiro's statistic $M(\pi)$,
  contiguous factors, and cyclic factors.
-/

public section

namespace Papers.arxiv_2102_08508

open Equiv Equiv.Perm

/-! ### 1. Permutation height, prefix statistics, ballot permutations, and Dyck permutations -/

section Ballot

variable {n : ℕ}

/-- The height $h(\sigma) = \mathrm{asc}(\sigma) - \mathrm{des}(\sigma) \in \mathbb{Z}$ of
$\sigma \in \mathfrak{S}_n$. -/
def permHeight (σ : Perm (Fin n)) : ℤ := (σ.ascentCount : ℤ) - (σ.descentCount : ℤ)
theorem permHeight_def (σ : Perm (Fin n)) :
    permHeight σ = (σ.ascentCount : ℤ) - (σ.descentCount : ℤ) := by rfl

@[simp, grind =]
theorem permHeight_zero (σ : Perm (Fin 0)) : permHeight σ = 0 := by simp [permHeight_def]

@[simp, grind =]
theorem permHeight_one (σ : Perm (Fin 1)) : permHeight σ = 0 := by simp [permHeight_def]

theorem permHeight_eq_sub_two_mul_descentCount (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    permHeight σ = (n : ℤ) - 1 - 2 * (σ.descentCount : ℤ) := by
  have h := σ.descentCount_add_ascentCount
  rw [permHeight_def]
  omega

@[simp, grind =] theorem descentCount_decomposeFin_symm_zero {m : ℕ} (e : Perm (Fin m)) :
    (decomposeFin.symm (0, e)).descentCount = e.descentCount := by
  rcases m with _ | r
  · simp
  · rw [descentCount_succ_eq_card_filter, descentCount_succ_eq_card_filter]
    have hset : (Finset.univ.filter fun j : Fin (r + 1) ↦
        (decomposeFin.symm (0, e)) j.succ < (decomposeFin.symm (0, e)) j.castSucc) =
        (Finset.univ.filter fun i : Fin r ↦ e i.succ < e i.castSucc).map (Fin.succEmb r) := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [decomposeFin_symm_apply_zero, decomposeFin_symm_apply_succ]
      · simp [decomposeFin_symm_apply_succ]
    rw [hset, Finset.card_map]

/-- Descents in the $(k + 1)$-letter prefix $\sigma_0 \dots \sigma_k$ of $\sigma$. -/
def prefixDescentCount (σ : Perm (Fin n)) (k : Fin n) : ℕ := (σ.descentSet.filter (· < k)).card
theorem prefixDescentCount_def (σ : Perm (Fin n)) (k : Fin n) :
    prefixDescentCount σ k = (σ.descentSet.filter (· < k)).card := by rfl

/-- Ascents in the $(k + 1)$-letter prefix $\sigma_0 \dots \sigma_k$ of $\sigma$. -/
def prefixAscentCount (σ : Perm (Fin n)) (k : Fin n) : ℕ := (σ.ascentSet.filter (· < k)).card
theorem prefixAscentCount_def (σ : Perm (Fin n)) (k : Fin n) :
    prefixAscentCount σ k = (σ.ascentSet.filter (· < k)).card := by rfl

/-- Prefix height $h(\sigma_0 \dots \sigma_k) =
\mathrm{asc}(\sigma_0 \dots \sigma_k) - \mathrm{des}(\sigma_0 \dots \sigma_k) \in \mathbb{Z}$. -/
def prefixHeight (σ : Perm (Fin n)) (k : Fin n) : ℤ :=
  (prefixAscentCount σ k : ℤ) - (prefixDescentCount σ k : ℤ)
theorem prefixHeight_def (σ : Perm (Fin n)) (k : Fin n) :
    prefixHeight σ k = (prefixAscentCount σ k : ℤ) - (prefixDescentCount σ k : ℤ) := by rfl

@[simp, grind =] theorem prefixDescentCount_zero {m : ℕ} (σ : Perm (Fin (m + 1))) :
    prefixDescentCount σ 0 = 0 := by simp [prefixDescentCount_def]

@[simp, grind =] theorem prefixAscentCount_zero {m : ℕ} (σ : Perm (Fin (m + 1))) :
    prefixAscentCount σ 0 = 0 := by simp [prefixAscentCount_def]

@[simp, grind =] theorem prefixHeight_zero {m : ℕ} (σ : Perm (Fin (m + 1))) :
    prefixHeight σ 0 = 0 := by simp [prefixHeight_def]

@[simp, grind =] theorem prefixDescentCount_last {m : ℕ} (σ : Perm (Fin (m + 1))) :
    prefixDescentCount σ (Fin.last m) = σ.descentCount := by
  rw [prefixDescentCount_def, descentCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hi ↦ lt_of_le_of_ne (Fin.le_last i) fun h ↦ not_mem_descentSet_last σ (h ▸ hi)

@[simp, grind =] theorem prefixAscentCount_last {m : ℕ} (σ : Perm (Fin (m + 1))) :
    prefixAscentCount σ (Fin.last m) = σ.ascentCount := by
  rw [prefixAscentCount_def, ascentCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact fun hi ↦ lt_of_le_of_ne (Fin.le_last i) fun h ↦ not_mem_ascentSet_last σ (h ▸ hi)

@[simp, grind =] theorem prefixHeight_last {m : ℕ} (σ : Perm (Fin (m + 1))) :
    prefixHeight σ (Fin.last m) = permHeight σ := by simp [prefixHeight_def, permHeight_def]

theorem prefixAscentCount_add_prefixDescentCount (σ : Perm (Fin n)) (k : Fin n) :
    prefixAscentCount σ k + prefixDescentCount σ k = (k : ℕ) := by
  rw [prefixAscentCount_def, prefixDescentCount_def,
    ← Finset.card_union_of_disjoint
      ((disjoint_descentSet_ascentSet σ).symm.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
  have hunion : σ.ascentSet.filter (· < k) ∪ σ.descentSet.filter (· < k) = Finset.Iio k := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iio]
    refine ⟨fun h ↦ h.elim And.right And.right, fun hik ↦ ?_⟩
    have hi : (i : ℕ) + 1 < n := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hik) k.isLt
    rcases (mem_descentSet_or_ascentSet_iff σ i).mpr hi with hd | ha
    · exact Or.inr ⟨hd, hik⟩
    · exact Or.inl ⟨ha, hik⟩
  rw [hunion, Fin.card_Iio]

theorem prefixHeight_eq_sub_two_mul_prefixDescentCount (σ : Perm (Fin n)) (k : Fin n) :
    prefixHeight σ k = (k : ℕ) - 2 * (prefixDescentCount σ k : ℤ) := by
  have h := prefixAscentCount_add_prefixDescentCount σ k
  rw [prefixHeight_def]
  omega

theorem prefixDescentCount_succ {m : ℕ} (σ : Perm (Fin (m + 1))) (j : Fin m) :
    prefixDescentCount σ j.succ =
      prefixDescentCount σ j.castSucc + if σ j.succ < σ j.castSucc then 1 else 0 := by
  rw [prefixDescentCount_def, prefixDescentCount_def]
  split_ifs with hlt
  · have hmem : j.castSucc ∈ σ.descentSet := (castSucc_mem_descentSet_iff σ j).mpr hlt
    have hset : σ.descentSet.filter (· < j.succ) =
        insert j.castSucc (σ.descentSet.filter (· < j.castSucc)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      refine ⟨fun ⟨hi, his⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp his) with heq | hilt
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨hi, hilt⟩
      · rcases h with rfl | ⟨hi, hilt⟩
        · exact ⟨hmem, Nat.lt_succ_self _⟩
        · exact ⟨hi, Nat.lt_succ_of_lt hilt⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]
  · have hnot : j.castSucc ∉ σ.descentSet := fun h ↦ hlt ((castSucc_mem_descentSet_iff σ j).mp h)
    have hset : σ.descentSet.filter (· < j.succ) = σ.descentSet.filter (· < j.castSucc) := by
      ext i
      simp only [Finset.mem_filter, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      refine ⟨fun ⟨hi, his⟩ ↦ ⟨hi, ?_⟩, fun ⟨hi, hilt⟩ ↦ ⟨hi, Nat.lt_succ_of_lt hilt⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp his) with heq | hilt
      · exact absurd ((Fin.ext heq : i = j.castSucc) ▸ hi) hnot
      · exact hilt
    rw [add_zero, hset]

/-- Step formula for `prefixHeight` along `Fin (m + 1)`. -/
theorem prefixHeight_succ {m : ℕ} (σ : Perm (Fin (m + 1))) (j : Fin m) :
    prefixHeight σ j.succ =
      prefixHeight σ j.castSucc + if σ j.castSucc < σ j.succ then 1 else -1 := by
  rw [prefixHeight_eq_sub_two_mul_prefixDescentCount,
    prefixHeight_eq_sub_two_mul_prefixDescentCount, prefixDescentCount_succ,
    Fin.val_succ, Fin.val_castSucc]
  by_cases hlt : σ j.castSucc < σ j.succ
  · have hnot : ¬ σ j.succ < σ j.castSucc := not_lt_of_gt hlt
    simp only [hlt, hnot, ↓reduceIte]
    omega
  · have hgt : σ j.succ < σ j.castSucc :=
      lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ Fin.castSucc_lt_succ.ne (σ.injective h.symm)
    simp only [hlt, hgt, ↓reduceIte]
    omega

/-- A permutation $\sigma \in \mathfrak{S}_n$ is a *ballot permutation* ($\sigma \in \mathscr{B}_n$)
if every prefix of $\sigma$ has nonnegative height. -/
def IsBallot (σ : Perm (Fin n)) : Prop := ∀ k : Fin n, 0 ≤ prefixHeight σ k

theorem isBallot_iff (σ : Perm (Fin n)) :
    IsBallot σ ↔ ∀ k : Fin n, 0 ≤ prefixHeight σ k := by rfl

/-- Decidability of `IsBallot` on `Perm (Fin n)`. -/
instance instDecidablePredIsBallot {n : ℕ} : DecidablePred (IsBallot (n := n)) :=
  fun σ ↦ inferInstanceAs (Decidable (∀ k : Fin n, 0 ≤ prefixHeight σ k))

@[simp] theorem isBallot_zero (σ : Perm (Fin 0)) : IsBallot σ := fun k ↦ k.elim0

@[simp] theorem isBallot_one (σ : Perm (Fin 1)) : IsBallot σ := fun k ↦ by fin_cases k; simp

variable (n) in
@[simp] theorem isBallot_perm_one : IsBallot (1 : Perm (Fin n)) := fun k ↦ by
  rw [prefixHeight_eq_sub_two_mul_prefixDescentCount, prefixDescentCount_def,
    descentSet_perm_one, Finset.filter_empty, Finset.card_empty]
  omega

theorem permHeight_nonneg_of_isBallot {σ : Perm (Fin n)} (hσ : IsBallot σ) : 0 ≤ permHeight σ := by
  rcases n with _ | m
  · simp
  · rw [← prefixHeight_last]
    exact hσ (Fin.last m)

/-- For $n \ge 1$, every ballot permutation satisfies $2\,\mathrm{des}(\sigma) < n$. -/
theorem two_mul_descentCount_lt_of_isBallot (hn : 1 ≤ n) {σ : Perm (Fin n)} (hσ : IsBallot σ) :
    2 * σ.descentCount < n := by
  have h := permHeight_nonneg_of_isBallot hσ
  rw [permHeight_eq_sub_two_mul_descentCount hn] at h
  omega

variable (n) in
/-- The finset $\mathscr{B}_n$ of ballot permutations in `Perm (Fin n)`. -/
def ballotPermFinset : Finset (Perm (Fin n)) := Finset.univ.filter IsBallot
theorem ballotPermFinset_def (n : ℕ) :
    ballotPermFinset n = Finset.univ.filter (IsBallot (n := n)) := by rfl

@[simp, grind =] theorem mem_ballotPermFinset_iff (σ : Perm (Fin n)) :
    σ ∈ ballotPermFinset n ↔ IsBallot σ := by simp [ballotPermFinset_def]

variable (n) in
/-- The ballot number $b_n = \lvert\mathscr{B}_n\rvert$. -/
def ballotNumber : ℕ := (ballotPermFinset n).card
theorem ballotNumber_def (n : ℕ) : ballotNumber n = (ballotPermFinset n).card := by rfl

@[simp, grind =] theorem ballotNumber_zero : ballotNumber 0 = 1 := by decide

@[simp, grind =] theorem ballotNumber_one : ballotNumber 1 = 1 := by decide

/-- A permutation $\sigma \in \mathfrak{S}_{2m + 1}$ is a *Dyck permutation* if it is a ballot
permutation with exactly $m$ descents. -/
def IsDyck {m : ℕ} (σ : Perm (Fin (2 * m + 1))) : Prop :=
  IsBallot σ ∧ σ.descentCount = m

@[simp, grind =] theorem isDyck_iff {m : ℕ} (σ : Perm (Fin (2 * m + 1))) :
    IsDyck σ ↔ IsBallot σ ∧ σ.descentCount = m := by rfl

/-- Decidability of `IsDyck` on `Perm (Fin (2 * m + 1))`. -/
instance instDecidablePredIsDyck {m : ℕ} : DecidablePred (IsDyck (m := m)) :=
  fun σ ↦ inferInstanceAs (Decidable (IsBallot σ ∧ σ.descentCount = m))

end Ballot

/-! ### 2. Cycle words, cyclic descents/ascents, Spiro's statistic, and odd-order permutations -/

section CyclesAndSpiro

variable {n : ℕ}

/-- A nonempty duplicate-free list `v : List (Fin n)` is a *cycle word* of `σ : Perm (Fin n)` if
`σ` maps each entry `v[i]` to `v[(i + 1) mod |v|]`. -/
def IsCycleWord (σ : Perm (Fin n)) (v : List (Fin n)) : Prop :=
  ∃ hv : v ≠ [], v.Nodup ∧ ∀ i : Fin v.length,
    σ (v.get i) = v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (List.length_pos_iff.mpr hv)⟩

@[simp, grind =] theorem isCycleWord_iff (σ : Perm (Fin n)) (v : List (Fin n)) :
    IsCycleWord σ v ↔ ∃ hv : v ≠ [], v.Nodup ∧ ∀ i : Fin v.length,
      σ (v.get i) = v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (List.length_pos_iff.mpr hv)⟩ :=
  by rfl

/-- Cyclic descent count $\mathrm{cdes}(c)$ of a cycle word $v$. -/
def cycleWordDescent (v : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin v.length ↦
    v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ < v.get i).card
theorem cycleWordDescent_def (v : List (Fin n)) :
    cycleWordDescent v = (Finset.univ.filter fun i : Fin v.length ↦
      v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ < v.get i).card :=
  by rfl

@[simp, grind =] theorem cycleWordDescent_nil : cycleWordDescent ([] : List (Fin n)) = 0 := by rfl

@[simp, grind =] theorem cycleWordDescent_singleton (x : Fin n) : cycleWordDescent [x] = 0 := by
  simp [cycleWordDescent_def]

/-- Cyclic ascent count $\mathrm{casc}(c)$ of a cycle word $v$. -/
def cycleWordAscent (v : List (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin v.length ↦
    v.get i < v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).card
theorem cycleWordAscent_def (v : List (Fin n)) :
    cycleWordAscent v = (Finset.univ.filter fun i : Fin v.length ↦
      v.get i < v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩).card :=
  by rfl

@[simp, grind =] theorem cycleWordAscent_nil : cycleWordAscent ([] : List (Fin n)) = 0 := by rfl

@[simp, grind =] theorem cycleWordAscent_singleton (x : Fin n) : cycleWordAscent [x] = 0 := by
  simp [cycleWordAscent_def]

theorem cycleWordAscent_eq_sub {v : List (Fin n)} (hnodup : v.Nodup) (hlen : 2 ≤ v.length) :
    cycleWordAscent v = v.length - cycleWordDescent v := by
  let next : Fin v.length → Fin v.length :=
    fun i ↦ ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (by omega)⟩
  let A : Finset (Fin v.length) := Finset.univ.filter fun i ↦ v.get i < v.get (next i)
  let D : Finset (Fin v.length) := Finset.univ.filter fun i ↦ v.get (next i) < v.get i
  have hdisj : _root_.Disjoint A D := Finset.disjoint_left.mpr fun i ha hd ↦
    lt_asymm (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hd).2
  have hunion : A ∪ D = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, D]
    refine lt_or_gt_of_ne fun h ↦ ?_
    have hval : ((i : ℕ) + 1) % v.length = (i : ℕ) :=
      congr_arg Fin.val ((List.nodup_iff_injective_get.mp hnodup) h.symm)
    rcases eq_or_lt_of_le (show (i : ℕ) + 1 ≤ v.length from i.isLt) with heq | hlt
    · rw [heq, Nat.mod_self] at hval; omega
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  have hsum : A.card + D.card = v.length := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA : cycleWordAscent v = A.card := by rfl
  have hD : cycleWordDescent v = D.card := by rfl
  omega

private lemma IsCycleWord.card_filter_rel {σ : Perm (Fin n)} {v : List (Fin n)}
    (hv : IsCycleWord σ v) (R : Fin n → Fin n → Prop) [DecidableRel R] :
    (Finset.univ.filter fun i : Fin v.length ↦ R (v.get i)
      (v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)).card =
      (v.toFinset.filter fun x ↦ R x (σ x)).card := by
  obtain ⟨hne, hnodup, hstep⟩ := hv
  let emb : Fin v.length ↪ Fin n := ⟨v.get, List.nodup_iff_injective_get.mp hnodup⟩
  rw [← Finset.card_map emb]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    emb, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hr, hxi⟩ ↦ ⟨hxi ▸ List.get_mem v i, by rw [← hxi, hstep i]; exact hr⟩,
    fun ⟨hx, hr⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  exact ⟨i, by rwa [← hstep i], rfl⟩

theorem IsCycleWord.cycleWordDescent_eq {σ : Perm (Fin n)} {v : List (Fin n)}
    (hv : IsCycleWord σ v) : cycleWordDescent v = (v.toFinset.filter fun x ↦ σ x < x).card :=
  hv.card_filter_rel fun a b ↦ b < a

theorem IsCycleWord.cycleWordAscent_eq {σ : Perm (Fin n)} {v : List (Fin n)}
    (hv : IsCycleWord σ v) : cycleWordAscent v = (v.toFinset.filter fun x ↦ x < σ x).card :=
  hv.card_filter_rel fun a b ↦ a < b

/-- The cycle-orbit finset $\{y \in \mathrm{Fin}\ n \mid \sigma.\mathrm{SameCycle}\ x\ y\}$. -/
def orbitFinset (σ : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ σ.SameCycle x y
theorem orbitFinset_def (σ : Perm (Fin n)) (x : Fin n) :
    orbitFinset σ x = Finset.univ.filter fun y ↦ σ.SameCycle x y := by rfl

@[simp, grind =] theorem mem_orbitFinset_iff (σ : Perm (Fin n)) (x y : Fin n) :
    y ∈ orbitFinset σ x ↔ σ.SameCycle x y := by simp [orbitFinset_def]

theorem mem_orbitFinset_self (σ : Perm (Fin n)) (x : Fin n) : x ∈ orbitFinset σ x := by
  simp [SameCycle.refl]

theorem orbitFinset_nonempty (σ : Perm (Fin n)) (x : Fin n) : (orbitFinset σ x).Nonempty :=
  ⟨x, mem_orbitFinset_self σ x⟩

theorem orbitFinset_eq_iff (σ : Perm (Fin n)) (x y : Fin n) :
    orbitFinset σ x = orbitFinset σ y ↔ σ.SameCycle x y :=
  ⟨fun h ↦ (mem_orbitFinset_iff σ x y).mp (h ▸ mem_orbitFinset_self σ y),
    fun h ↦ by ext z; simp only [mem_orbitFinset_iff]; exact ⟨h.symm.trans, h.trans⟩⟩

@[simp] theorem orbitFinset_apply (σ : Perm (Fin n)) (x : Fin n) :
    orbitFinset σ (σ x) = orbitFinset σ x := by rw [orbitFinset_eq_iff, sameCycle_apply_left]

theorem orbitFinset_eq_singleton_iff (σ : Perm (Fin n)) (x : Fin n) :
    orbitFinset σ x = {x} ↔ σ x = x := by
  refine ⟨fun h ↦ Finset.mem_singleton.mp (h ▸ (mem_orbitFinset_iff σ x (σ x)).mpr ⟨1, by simp⟩),
    fun hx ↦ ?_⟩
  ext y
  simp only [mem_orbitFinset_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ (h.eq_of_left hx).symm, fun hy ↦ hy ▸ SameCycle.refl σ x⟩

theorem orbitFinset_eq_support_cycleOf {σ : Perm (Fin n)} {x : Fin n} (hx : σ x ≠ x) :
    orbitFinset σ x = (σ.cycleOf x).support := by
  ext y
  rw [mem_orbitFinset_iff, mem_support_cycleOf_iff' hx]

/-- The finset of all cycle orbits (including fixed points) of $\sigma \in \mathfrak{S}_n$. -/
def orbitSet (σ : Perm (Fin n)) : Finset (Finset (Fin n)) := Finset.univ.image (orbitFinset σ)
theorem orbitSet_def (σ : Perm (Fin n)) : orbitSet σ = Finset.univ.image (orbitFinset σ) := by rfl

@[simp, grind =] theorem mem_orbitSet_iff (σ : Perm (Fin n)) (c : Finset (Fin n)) :
    c ∈ orbitSet σ ↔ ∃ x : Fin n, orbitFinset σ x = c := by simp [orbitSet_def]

theorem orbitFinset_mem_orbitSet (σ : Perm (Fin n)) (x : Fin n) :
    orbitFinset σ x ∈ orbitSet σ := (mem_orbitSet_iff σ _).mpr ⟨x, rfl⟩

theorem pairwiseDisjoint_orbitSet (σ : Perm (Fin n)) :
    (orbitSet σ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  rintro c₁ hc₁ c₂ hc₂ hne
  obtain ⟨x₁, rfl⟩ := (mem_orbitSet_iff σ c₁).mp hc₁
  obtain ⟨x₂, rfl⟩ := (mem_orbitSet_iff σ c₂).mp hc₂
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ((orbitFinset_eq_iff σ x₁ x₂).mpr ?_)
  exact ((mem_orbitFinset_iff σ x₁ z).mp hz₁).trans ((mem_orbitFinset_iff σ x₂ z).mp hz₂).symm

theorem biUnion_orbitSet (σ : Perm (Fin n)) : (orbitSet σ).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨orbitFinset σ x, orbitFinset_mem_orbitSet σ x, mem_orbitFinset_self σ x⟩

theorem sum_card_orbitSet (σ : Perm (Fin n)) : ∑ c ∈ orbitSet σ, c.card = n := by
  have h := Finset.card_biUnion (pairwiseDisjoint_orbitSet σ)
  rw [biUnion_orbitSet, Finset.card_univ, Fintype.card_fin] at h
  simpa using h.symm

/-- Cyclic descent count on a cycle orbit `c`: `x ∈ c` with `σ x < x`. -/
def orbitDescentCount (σ : Perm (Fin n)) (c : Finset (Fin n)) : ℕ :=
  (c.filter fun x ↦ σ x < x).card
theorem orbitDescentCount_def (σ : Perm (Fin n)) (c : Finset (Fin n)) :
    orbitDescentCount σ c = (c.filter fun x ↦ σ x < x).card := by rfl

/-- Cyclic ascent count on a cycle orbit `c`: `x ∈ c` with `x < σ x`. -/
def orbitAscentCount (σ : Perm (Fin n)) (c : Finset (Fin n)) : ℕ :=
  (c.filter fun x ↦ x < σ x).card
theorem orbitAscentCount_def (σ : Perm (Fin n)) (c : Finset (Fin n)) :
    orbitAscentCount σ c = (c.filter fun x ↦ x < σ x).card := by rfl

private lemma isCycleWord_get_pow {σ : Perm (Fin n)} {v : List (Fin n)} (hne : v ≠ [])
    (hstep : ∀ i : Fin v.length,
      σ (v.get i) = v.get ⟨((i : ℕ) + 1) % v.length, Nat.mod_lt _ (List.length_pos_iff.mpr hne)⟩)
    (k : ℕ) :
    (σ ^ k) (v.get ⟨0, List.length_pos_iff.mpr hne⟩) =
      v.get ⟨k % v.length, Nat.mod_lt _ (List.length_pos_iff.mpr hne)⟩ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, ih, hstep]; congr 1; ext; simp [Nat.add_mod]

theorem IsCycleWord.toFinset_eq_orbitFinset {σ : Perm (Fin n)} {v : List (Fin n)}
    (hv : IsCycleWord σ v) {x : Fin n} (hx : x ∈ v) : v.toFinset = orbitFinset σ x := by
  obtain ⟨hne, _, hstep⟩ := hv
  let x₀ : Fin n := v.get ⟨0, List.length_pos_iff.mpr hne⟩
  have hsc₀ : ∀ y ∈ v, σ.SameCycle x₀ y := fun y hy ↦ by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
    refine ⟨(i : ℕ), ?_⟩
    rw [zpow_natCast, isCycleWord_get_pow hne hstep (i : ℕ)]
    congr 1; ext; exact Nat.mod_eq_of_lt i.isLt
  have hx₀x : σ.SameCycle x₀ x := hsc₀ x hx
  ext y
  simp only [List.mem_toFinset, mem_orbitFinset_iff]
  refine ⟨fun hy ↦ hx₀x.symm.trans (hsc₀ y hy), fun hxy ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hx₀x.trans hxy).exists_nat_pow_eq
  rw [← hk, isCycleWord_get_pow hne hstep k]
  exact List.get_mem v _

theorem IsCycleWord.toFinset_mem_orbitSet {σ : Perm (Fin n)} {v : List (Fin n)}
    (hv : IsCycleWord σ v) : v.toFinset ∈ orbitSet σ := by
  obtain ⟨hne, _, _⟩ := id hv
  rw [hv.toFinset_eq_orbitFinset (List.get_mem v ⟨0, List.length_pos_iff.mpr hne⟩)]
  exact orbitFinset_mem_orbitSet σ _

private lemma isCycleWord_toList {σ : Perm (Fin n)} {x : Fin n} (hx : σ x ≠ x) :
    IsCycleWord σ (toList σ x) := by
  have hxmem : x ∈ σ.support := mem_support.mpr hx
  have hne : toList σ x ≠ [] := mt toList_eq_nil_iff.mp (not_not.mpr hxmem)
  refine ⟨hne, nodup_toList σ x, fun i ↦ ?_⟩
  let k : ℕ := i
  have h1 : (toList σ x).get i = (σ ^ k) x := getElem_toList σ x k i.isLt
  have h2 : (toList σ x).get
      ⟨(k + 1) % (toList σ x).length, Nat.mod_lt _ (List.length_pos_iff.mpr hne)⟩ =
      (σ ^ ((k + 1) % (toList σ x).length)) x := getElem_toList σ x _ _
  rw [h1, h2, length_toList, pow_mod_card_support_cycleOf_self_apply, pow_succ', mul_apply]

theorem exists_isCycleWord_of_mem_orbitSet {σ : Perm (Fin n)} {c : Finset (Fin n)}
    (hc : c ∈ orbitSet σ) :
    ∃ v : List (Fin n), IsCycleWord σ v ∧ v.toFinset = c ∧
      orbitDescentCount σ c = cycleWordDescent v ∧
      orbitAscentCount σ c = cycleWordAscent v := by
  obtain ⟨x, rfl⟩ := (mem_orbitSet_iff σ c).mp hc
  by_cases hx : σ x = x
  · have hcw : IsCycleWord σ [x] := ⟨List.cons_ne_nil _ _, List.nodup_singleton x,
      fun i ↦ by fin_cases i; simpa using hx⟩
    have hfin : ([x] : List (Fin n)).toFinset = orbitFinset σ x := by
      rw [(orbitFinset_eq_singleton_iff σ x).mpr hx]; simp
    exact ⟨[x], hcw, hfin, by rw [← hfin, orbitDescentCount_def, hcw.cycleWordDescent_eq],
      by rw [← hfin, orbitAscentCount_def, hcw.cycleWordAscent_eq]⟩
  · have hcw : IsCycleWord σ (toList σ x) := isCycleWord_toList hx
    have hfin : (toList σ x).toFinset = orbitFinset σ x :=
      hcw.toFinset_eq_orbitFinset (mem_toList_iff.mpr ⟨SameCycle.refl σ x, mem_support.mpr hx⟩)
    exact ⟨toList σ x, hcw, hfin,
      by rw [← hfin, orbitDescentCount_def, hcw.cycleWordDescent_eq],
      by rw [← hfin, orbitAscentCount_def, hcw.cycleWordAscent_eq]⟩

/-- **Spiro's statistic** $M(\sigma) = \sum_{c} \min(\mathrm{cdes}(c), \mathrm{casc}(c))$ summed
over all disjoint cycles $c$ of $\sigma \in \mathfrak{S}_n$. -/
def spiroStat (σ : Perm (Fin n)) : ℕ :=
  ∑ c ∈ orbitSet σ, min (orbitDescentCount σ c) (orbitAscentCount σ c)
theorem spiroStat_def (σ : Perm (Fin n)) :
    spiroStat σ = ∑ c ∈ orbitSet σ, min (orbitDescentCount σ c) (orbitAscentCount σ c) := by rfl

@[simp, grind =]
theorem spiroStat_zero (σ : Perm (Fin 0)) : spiroStat σ = 0 := by simp [spiroStat_def, orbitSet_def]

@[simp, grind =] theorem spiroStat_one (σ : Perm (Fin 1)) : spiroStat σ = 0 := by
  rw [spiroStat_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hd : orbitDescentCount σ c = 0 := by
    rw [orbitDescentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rw [Subsingleton.elim (σ x) x]
    exact lt_irrefl x
  rw [hd, Nat.zero_min]

variable (n) in
@[simp, grind =] theorem spiroStat_perm_one : spiroStat (1 : Perm (Fin n)) = 0 := by
  rw [spiroStat_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hd : orbitDescentCount (1 : Perm (Fin n)) c = 0 := by simp [orbitDescentCount_def]
  rw [hd, Nat.zero_min]

theorem orbitDescentCount_add_orbitAscentCount_le (σ : Perm (Fin n)) (c : Finset (Fin n)) :
    orbitDescentCount σ c + orbitAscentCount σ c ≤ c.card := by
  rw [orbitDescentCount_def, orbitAscentCount_def, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ c)
      (Finset.filter_subset _ c))
  · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      lt_asymm (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2

theorem orbitDescentCount_add_orbitAscentCount_eq {σ : Perm (Fin n)} {c : Finset (Fin n)}
    (hc : c ∈ orbitSet σ) (hlen : 2 ≤ c.card) :
    orbitDescentCount σ c + orbitAscentCount σ c = c.card := by
  obtain ⟨v, hv, rfl, hd, ha⟩ := exists_isCycleWord_of_mem_orbitSet hc
  have hcard : v.toFinset.card = v.length := List.toFinset_card_of_nodup hv.2.1
  rw [hcard] at hlen ⊢
  rw [hd, ha, cycleWordAscent_eq_sub hv.2.1 hlen]
  have hle : cycleWordDescent v ≤ v.length := by
    rw [← hcard, ← hd, orbitDescentCount_def]
    exact Finset.card_filter_le v.toFinset _
  omega

/-- A permutation $\sigma \in \mathfrak{S}_n$ is an *odd-order permutation*
($\sigma \in \mathscr{O}_n$) if every cycle orbit of $\sigma$ has odd length. -/
def IsOddOrder (σ : Perm (Fin n)) : Prop := ∀ c ∈ orbitSet σ, Odd c.card

theorem isOddOrder_iff (σ : Perm (Fin n)) :
    IsOddOrder σ ↔ ∀ c ∈ orbitSet σ, Odd c.card := by rfl

/-- Decidability of `IsOddOrder` on `Perm (Fin n)`. -/
instance instDecidablePredIsOddOrder {n : ℕ} : DecidablePred (IsOddOrder (n := n)) :=
  fun σ ↦ inferInstanceAs (Decidable (∀ c ∈ orbitSet σ, Odd c.card))

variable (n) in
@[simp] theorem isOddOrder_perm_one : IsOddOrder (1 : Perm (Fin n)) := fun c hc ↦ by
  obtain ⟨x, rfl⟩ := (mem_orbitSet_iff 1 c).mp hc
  rw [(orbitFinset_eq_singleton_iff 1 x).mpr rfl, Finset.card_singleton]
  exact odd_one

theorem isOddOrder_iff_forall_orbitFinset (σ : Perm (Fin n)) :
    IsOddOrder σ ↔ ∀ x : Fin n, Odd (orbitFinset σ x).card :=
  ⟨fun h x ↦ h _ (orbitFinset_mem_orbitSet σ x),
    fun h c hc ↦ by obtain ⟨x, rfl⟩ := (mem_orbitSet_iff σ c).mp hc; exact h x⟩

theorem isOddOrder_iff_cycleFactorsFinset (σ : Perm (Fin n)) :
    IsOddOrder σ ↔ ∀ c ∈ σ.cycleFactorsFinset, Odd c.support.card := by
  rw [isOddOrder_iff_forall_orbitFinset]
  refine ⟨fun h c hc ↦ ?_, fun h x ↦ ?_⟩
  · have hcyc : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨x, hx, -⟩ := id hcyc
    have hdisj := disjoint_mul_inv_of_mem_cycleFactorsFinset hc
    have hfix : (σ * c⁻¹) x = x := (disjoint_iff_eq_or_eq.mp hdisj x).resolve_right hx
    have hco : σ.cycleOf x = c := by
      have hmul : c * (σ * c⁻¹) = σ := by rw [hdisj.symm.commute.eq, inv_mul_cancel_right]
      rw [← hmul, cycleOf_mul_of_apply_right_eq_self hdisj.symm.commute x hfix, hcyc.cycleOf_eq hx]
    have hσx : σ x ≠ x := by
      rw [← (mem_cycleFactorsFinset_iff.mp hc).2 x (mem_support.mpr hx)]
      exact hx
    rw [← hco, ← orbitFinset_eq_support_cycleOf hσx]
    exact h x
  · by_cases hx : σ x = x
    · rw [(orbitFinset_eq_singleton_iff σ x).mpr hx, Finset.card_singleton]
      exact odd_one
    · rw [orbitFinset_eq_support_cycleOf hx]
      exact h (σ.cycleOf x) (cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx))

/-- For $n \ge 1$, every odd-order permutation satisfies $2\,M(\sigma) < n$. -/
theorem two_mul_spiroStat_lt_of_isOddOrder (hn : 1 ≤ n) {σ : Perm (Fin n)} (hσ : IsOddOrder σ) :
    2 * spiroStat σ < n := by
  have hne : (orbitSet σ).Nonempty :=
    ⟨orbitFinset σ ⟨0, hn⟩, orbitFinset_mem_orbitSet σ ⟨0, hn⟩⟩
  calc 2 * spiroStat σ
      = ∑ c ∈ orbitSet σ, 2 * min (orbitDescentCount σ c) (orbitAscentCount σ c) := by
        rw [spiroStat_def, Finset.mul_sum]
    _ < ∑ c ∈ orbitSet σ, c.card := by
        refine Finset.sum_lt_sum_of_nonempty hne fun c hc ↦ ?_
        have hle := orbitDescentCount_add_orbitAscentCount_le σ c
        obtain ⟨k, hk⟩ := hσ c hc
        omega
    _ = n := sum_card_orbitSet σ

variable (n) in
/-- The finset $\mathscr{O}_n$ of odd-order permutations in `Perm (Fin n)`. -/
def oddOrderPermFinset : Finset (Perm (Fin n)) := Finset.univ.filter IsOddOrder
theorem oddOrderPermFinset_def (n : ℕ) :
    oddOrderPermFinset n = Finset.univ.filter (IsOddOrder (n := n)) := by rfl

@[simp, grind =] theorem mem_oddOrderPermFinset_iff (σ : Perm (Fin n)) :
    σ ∈ oddOrderPermFinset n ↔ IsOddOrder σ := by simp [oddOrderPermFinset_def]

/-- Number of odd-order permutations $\sigma \in \mathscr{O}_n$ with $M(\sigma) = d$. -/
def oddOrderSpiroCount (n d : ℕ) : ℕ :=
  ((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d).card
theorem oddOrderSpiroCount_def (n d : ℕ) :
    oddOrderSpiroCount n d = ((oddOrderPermFinset n).filter fun σ ↦ spiroStat σ = d).card := by rfl

@[simp, grind =] theorem oddOrderSpiroCount_zero_zero : oddOrderSpiroCount 0 0 = 1 := by decide

end CyclesAndSpiro

/-! ### 3. Contiguous word factors and cyclic factors -/

section Factors

variable {n : ℕ}

theorem toWord_eq_ofFn (σ : Perm (Fin n)) : σ.toWord = List.ofFn σ := by
  rw [toWord_def, List.ofFn_eq_map]

/-- `σ : Perm (Fin n)` has `u : List (Fin n)` as a contiguous *word factor* if `u` is an infix of
`σ.toWord`. -/
def HasWordFactor (σ : Perm (Fin n)) (u : List (Fin n)) : Prop := u <:+: σ.toWord

@[simp, grind =] theorem hasWordFactor_iff (σ : Perm (Fin n)) (u : List (Fin n)) :
    HasWordFactor σ u ↔ u <:+: σ.toWord := by rfl

/-- Decidability of `HasWordFactor`. -/
instance instDecidableHasWordFactor (σ : Perm (Fin n)) (u : List (Fin n)) :
    Decidable (HasWordFactor σ u) := inferInstanceAs (Decidable (u <:+: σ.toWord))

theorem HasWordFactor.nodup {σ : Perm (Fin n)} {u : List (Fin n)} (hu : HasWordFactor σ u) :
    u.Nodup := hu.sublist.nodup σ.nodup_toWord

theorem HasWordFactor.length_le {σ : Perm (Fin n)} {u : List (Fin n)} (hu : HasWordFactor σ u) :
    u.length ≤ n := by simpa [σ.length_toWord] using hu.sublist.length_le

private lemma infix_triple_get {α : Type*} {s t l : List α} {a b c : α}
    (hst : s ++ [a, b, c] ++ t = l) :
    s.length + 2 < l.length ∧
      (∀ hp : s.length + 2 < l.length,
        l[s.length]'(by omega) = a ∧ l[s.length + 1]'(by omega) = b ∧ l[s.length + 2]'hp = c) := by
  have hlen : s.length + 3 + t.length = l.length := by
    rw [← hst]; simp only [List.length_append, List.length_cons, List.length_nil]
  refine ⟨by omega, fun hp ↦ ?_⟩
  have hget (k : ℕ) (hk : k < 3) : l[s.length + k]'(by omega) = [a, b, c][k]'hk := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    have hl := congr_arg (fun w : List α ↦ w[s.length + k]?) hst
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hk)] at hl
    exact hl.symm
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)⟩

/-- Position characterization of a 3-letter word factor `[a, b, c]` in `σ : Perm (Fin n)`. -/
theorem hasWordFactor_triple_iff (σ : Perm (Fin n)) (a b c : Fin n) :
    HasWordFactor σ [a, b, c] ↔
      ∃ p : ℕ, ∃ hp : p + 2 < n,
        σ ⟨p, by omega⟩ = a ∧ σ ⟨p + 1, by omega⟩ = b ∧ σ ⟨p + 2, hp⟩ = c := by
  rw [hasWordFactor_iff, toWord_eq_ofFn, List.IsInfix]
  refine ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun ⟨p, hp, ha, hb, hc⟩ ↦ ?_⟩
  · obtain ⟨hp, hg⟩ := infix_triple_get hst
    rw [List.length_ofFn] at hp
    obtain ⟨h0, h1, h2⟩ := hg (by simpa using hp)
    exact ⟨s.length, hp, by simpa using h0, by simpa using h1, by simpa using h2⟩
  · let w : List (Fin n) := List.ofFn σ
    have htl : (w.take p).length = p := by simp [w]; omega
    refine ⟨w.take p, w.drop (p + 3), List.ext_getElem? fun k ↦ ?_⟩
    by_cases hkn : k < n
    · rw [show w[k]? = some (σ ⟨k, hkn⟩) by simp [w, hkn]]
      by_cases hkp : k < p
      · rw [List.append_assoc, List.getElem?_append_left (by simp [htl, hkp]),
          List.getElem?_take_of_lt hkp]
        simp [w, hkn]
      · rw [List.append_assoc, List.getElem?_append_right (by simp [htl]; omega)]
        rcases lt_or_ge (k - p) 3 with hlt3 | hge3
        · rw [List.getElem?_append_left (by simpa [htl] using hlt3), htl]
          rcases (show k - p = 0 ∨ k - p = 1 ∨ k - p = 2 by omega) with _ | _ | _
          · simp [show k = p by omega, ha]
          · simp [show k = p + 1 by omega, hb]
          · simp [show k = p + 2 by omega, hc]
        · rw [List.getElem?_append_right (by simpa [htl] using hge3), List.getElem?_drop]
          simp [htl, show p + 3 + (k - p - 3) = k by omega, w, hkn]
    · rw [List.getElem?_eq_none (by simp [w]; omega), List.getElem?_eq_none (by simp; omega)]

/-- `σ : Perm (Fin n)` has `u : List (Fin n)` as a *cyclic factor* if `u` is an infix of some cycle
word `v` of `σ`. -/
def HasCyclicFactor (σ : Perm (Fin n)) (u : List (Fin n)) : Prop :=
  ∃ v : List (Fin n), IsCycleWord σ v ∧ u <:+: v
theorem hasCyclicFactor_def (σ : Perm (Fin n)) (u : List (Fin n)) :
    HasCyclicFactor σ u ↔ ∃ v : List (Fin n), IsCycleWord σ v ∧ u <:+: v := by rfl

/-- Characterization of a 3-letter cyclic factor `[a, b, c]` in `σ : Perm (Fin n)`. -/
@[simp, grind =] theorem hasCyclicFactor_triple_iff (σ : Perm (Fin n)) (a b c : Fin n) :
    HasCyclicFactor σ [a, b, c] ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ σ a = b ∧ σ b = c := by
  rw [hasCyclicFactor_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, ⟨hne, hnodup, hstep⟩, ⟨s, t, hst⟩⟩
    have hsub : [a, b, c].Nodup := (List.IsInfix.sublist ⟨s, t, hst⟩).nodup hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hsub
    obtain ⟨⟨hab, hac⟩, hbc, -⟩ := hsub
    obtain ⟨hp, hg⟩ := infix_triple_get hst
    obtain ⟨hg0, hg1, hg2⟩ := hg hp
    have hσa : σ a = b := by
      have hs := hstep ⟨s.length, by omega⟩
      have hmod : (s.length + 1) % v.length = s.length + 1 := Nat.mod_eq_of_lt (by omega)
      have hg1' : v.get ⟨s.length + 1, by omega⟩ = b := by rw [List.get_eq_getElem]; exact hg1
      rw [List.get_eq_getElem, hg0] at hs
      exact hs.trans ((congr_arg v.get (Fin.ext hmod)).trans hg1')
    have hσb : σ b = c := by
      have hs := hstep ⟨s.length + 1, by omega⟩
      have hmod : (s.length + 1 + 1) % v.length = s.length + 2 := Nat.mod_eq_of_lt (by omega)
      have hg2' : v.get ⟨s.length + 2, by omega⟩ = c := by rw [List.get_eq_getElem]; exact hg2
      rw [List.get_eq_getElem, hg1] at hs
      exact hs.trans ((congr_arg v.get (Fin.ext hmod)).trans hg2')
    exact ⟨hab, hbc, hac, hσa, hσb⟩
  · rintro ⟨hab, hbc, hac, hσa, hσb⟩
    have hxa : σ a ≠ a := by rw [hσa]; exact hab.symm
    let v := toList σ a
    have hcw : IsCycleWord σ v := isCycleWord_toList hxa
    have hamem : a ∈ σ.support := mem_support.mpr hxa
    have hsub : ({a, b, c} : Finset (Fin n)) ⊆ v.toFinset := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset, mem_toList_iff]
      rcases hz with hza | hzb | hzc
      · exact ⟨hza ▸ SameCycle.refl σ a, hamem⟩
      · exact ⟨hzb ▸ ⟨1, by simpa using hσa⟩, hamem⟩
      · exact ⟨hzc ▸ ⟨2, by simp [sq, mul_apply, hσa, hσb]⟩, hamem⟩
    have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hvlen : 3 ≤ v.length := by
      rw [← List.toFinset_card_of_nodup hcw.2.1, ← hcard3]
      exact Finset.card_le_card hsub
    refine ⟨v, hcw, [], v.drop 3, ?_⟩
    rw [List.nil_append]
    have htake : v.take 3 = [a, b, c] := by
      refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
      have hi3 : i < 3 := by simpa [Nat.min_eq_left hvlen] using hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        simp [v, getElem_toList, sq, mul_apply, hσa, hσb]
    rw [← htake, List.take_append_drop]

/-- Decidability of `HasCyclicFactor σ [a, b, c]`. -/
instance instDecidableHasCyclicFactorTriple (σ : Perm (Fin n)) (a b c : Fin n) :
    Decidable (HasCyclicFactor σ [a, b, c]) :=
  decidable_of_iff _ (hasCyclicFactor_triple_iff σ a b c).symm

end Factors

end Papers.arxiv_2102_08508

end
