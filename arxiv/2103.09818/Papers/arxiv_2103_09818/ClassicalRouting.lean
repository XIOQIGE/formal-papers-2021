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

public import CslibFrontier.Computability.DecisionTree.Basic
public import Papers.arxiv_2103_09818.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Classical Full-Capacity and Bounded-Capacity Routing and Classical Lower Bound

This module formalizes Sections 4.1–4.2 and Remark 1 (`\label{remark1}`) of Cem M. Unsal and
A. Yavuz Oruc, *Faster Quantum Concentration via Grover's Search* (`arXiv:2103.09818`), along
with shared matching-combination helpers reused by regular concentrator routing.

## Main definitions

- `Papers.arxiv_2103_09818.completeRequest`: deterministic `O(m)`-step completion of any
  `k`-request (`k ≤ m`) to an `m`-request (`main.tex:268-269, 379-384`).
- `Papers.arxiv_2103_09818.classicalFullFSRoute`: Algorithm 1 (`\label{alg:classicalFull}`),
  classical routing on the full-capacity fat-and-slim `(n, m)`-concentrator.
- `Papers.arxiv_2103_09818.routeBoundedFromActive` and `classicalBoundedFSRoute`:
  Algorithm 2 (`\label{alg:classicalSparse}`), classical routing on the bounded-capacity
  fat-and-slim `(n, m, ⌊m / q⌋)`-concentrator.

## Main results

- `Papers.arxiv_2103_09818.classicalFullFSRoute_valid`, `classicalFullFSRoute_steps`, and
  `fullFSCrossbar_isFullConcentrator`: correctness, exact `n`-step complexity, and concentrator
  property for Algorithm 1.
- `Papers.arxiv_2103_09818.routeBoundedFromActive_spec`, `classicalBoundedFSRoute_valid`,
  `classicalBoundedFSRoute_steps_le`, `boundedFSCrossbar_isConcentrator`, and
  `fig2_isConcentrator_three`: correctness, amortized `O(c)` nested-loop bound, `O(n) = O(m)`
  total complexity, and revised capacity `c = ⌊m / q⌋` for Algorithm 2.
- `Papers.arxiv_2103_09818.classical_exact_routing_depth_ge` and
  `classical_completed_routing_depth_ge`: Remark 1 (`\label{remark1}`), `Ω(n)` classical query
  lower bound via `Cslib.DecisionTree`.
-/

public section

namespace Papers.arxiv_2103_09818

open Finset

/-! ### Reusable matching and list helpers -/

/-- Disjoint union of two valid matchings with disjoint input sets and disjoint output sets is
a valid matching for the union of the input sets. -/
theorem isValidMatching_union {n m : ℕ} {C : Crossbar n m}
    {S₁ S₂ : Finset (Fin n)} {M₁ M₂ : Finset (Fin n × Fin m)}
    (h₁ : C.IsValidMatching S₁ M₁) (h₂ : C.IsValidMatching S₂ M₂)
    (hS : Disjoint S₁ S₂) (hO : Disjoint (M₁.image Prod.snd) (M₂.image Prod.snd)) :
    C.IsValidMatching (S₁ ∪ S₂) (M₁ ∪ M₂) where
  adj_of_mem p hp := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact h₁.adj_of_mem p hp
    · exact h₂.adj_of_mem p hp
  inputs_eq := by
    rw [Finset.image_union, h₁.inputs_eq, h₂.inputs_eq]
  inj_fst p hp q hq heq := by
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact h₁.inj_fst p hp q hq heq
    · exfalso
      have hpS : p.1 ∈ S₁ := h₁.inputs_eq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hqS : p.1 ∈ S₂ := heq ▸ (h₂.inputs_eq ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      exact Finset.disjoint_left.mp hS hpS hqS
    · exfalso
      have hpS : p.1 ∈ S₂ := h₂.inputs_eq ▸ Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hqS : p.1 ∈ S₁ := heq ▸ (h₁.inputs_eq ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      exact Finset.disjoint_left.mp hS hqS hpS
    · exact h₂.inj_fst p hp q hq heq
  inj_snd p hp q hq heq := by
    rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
    · exact h₁.inj_snd p hp q hq heq
    · exfalso
      have hpO : p.2 ∈ M₁.image Prod.snd := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hqO : p.2 ∈ M₂.image Prod.snd := heq ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
      exact Finset.disjoint_left.mp hO hpO hqO
    · exfalso
      have hpO : p.2 ∈ M₂.image Prod.snd := Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hqO : p.2 ∈ M₁.image Prod.snd := heq ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
      exact Finset.disjoint_left.mp hO hqO hpO
    · exact h₂.inj_snd p hp q hq heq

/-- Index characterization of membership in `List.zip`. -/
theorem mem_zip_iff_exists_getElem {α β : Type*} {xs : List α} {ys : List β}
    {a : α} {b : β} :
    (a, b) ∈ xs.zip ys ↔
      ∃ (t : ℕ) (hx : t < xs.length) (hy : t < ys.length), xs[t] = a ∧ ys[t] = b := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, hget⟩
    rw [List.length_zip] at ht
    have hx : t < xs.length := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    have hy : t < ys.length := lt_of_lt_of_le ht (Nat.min_le_right _ _)
    rw [List.getElem_zip] at hget
    exact ⟨t, hx, hy, (Prod.mk.inj hget).1, (Prod.mk.inj hget).2⟩
  · rintro ⟨t, hx, hy, ha, hb⟩
    refine ⟨t, ?_, ?_⟩
    · rw [List.length_zip]; exact lt_min hx hy
    · rw [List.getElem_zip, ha, hb]

/-- Zipping duplicate-free input and output lists (`xs.length ≤ ys.length`) along valid
crosspoints produces a valid matching of `xs.toFinset`. -/
theorem isValidMatching_zip {n m : ℕ} {C : Crossbar n m}
    {xs : List (Fin n)} {ys : List (Fin m)}
    (hx : xs.Nodup) (hy : ys.Nodup) (hlen : xs.length ≤ ys.length)
    (hadj : ∀ p ∈ xs.zip ys, C.adj p.1 p.2) :
    C.IsValidMatching xs.toFinset (xs.zip ys).toFinset where
  adj_of_mem p hp := hadj p (List.mem_toFinset.mp hp)
  inputs_eq := by
    ext i
    simp only [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact (List.of_mem_zip hab).1
    · intro hi
      rcases List.mem_iff_getElem.mp hi with ⟨t, ht, rfl⟩
      have hty : t < ys.length := lt_of_lt_of_le ht hlen
      exact ⟨(xs[t], ys[t]), mem_zip_iff_exists_getElem.mpr ⟨t, ht, hty, rfl, rfl⟩, rfl⟩
  inj_fst p hp q hq heq := by
    rcases p with ⟨a₁, b₁⟩
    rcases q with ⟨a₂, b₂⟩
    dsimp only at heq
    subst heq
    rcases mem_zip_iff_exists_getElem.mp (List.mem_toFinset.mp hp) with ⟨t₁, hx₁, hy₁, ha₁, hb₁⟩
    rcases mem_zip_iff_exists_getElem.mp (List.mem_toFinset.mp hq) with ⟨t₂, hx₂, hy₂, ha₂, hb₂⟩
    have hfin : (⟨t₁, hx₁⟩ : Fin xs.length) = ⟨t₂, hx₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hx) (ha₁.trans ha₂.symm)
    have ht : t₁ = t₂ := congrArg Fin.val hfin
    subst ht
    exact Prod.ext rfl (hb₁.symm.trans hb₂)
  inj_snd p hp q hq heq := by
    rcases p with ⟨a₁, b₁⟩
    rcases q with ⟨a₂, b₂⟩
    dsimp only at heq
    subst heq
    rcases mem_zip_iff_exists_getElem.mp (List.mem_toFinset.mp hp) with ⟨t₁, hx₁, hy₁, ha₁, hb₁⟩
    rcases mem_zip_iff_exists_getElem.mp (List.mem_toFinset.mp hq) with ⟨t₂, hx₂, hy₂, ha₂, hb₂⟩
    have hfin : (⟨t₁, hy₁⟩ : Fin ys.length) = ⟨t₂, hy₂⟩ :=
      (List.nodup_iff_injective_getElem.mp hy) (hb₁.trans hb₂.symm)
    have ht : t₁ = t₂ := congrArg Fin.val hfin
    subst ht
    exact Prod.ext (ha₁.symm.trans ha₂) rfl

/-- The second-projection image of `(xs.zip ys).toFinset` is contained in `ys.toFinset`. -/
theorem image_snd_zip_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) :
    (xs.zip ys).toFinset.image Prod.snd ⊆ ys.toFinset := by
  intro b hb
  rcases Finset.mem_image.mp hb with ⟨⟨a, b'⟩, hab, rfl⟩
  exact List.mem_toFinset.mpr (List.of_mem_zip (List.mem_toFinset.mp hab)).2

/-- When `xs.length ≤ ys.length`, the outputs matched by `xs.zip ys` are precisely
`(ys.take xs.length).toFinset`. -/
theorem image_snd_zip_eq_take {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List α) (ys : List β) :
    (xs.zip ys).toFinset.image Prod.snd = (ys.take xs.length).toFinset := by
  ext b
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨a, b'⟩, hab, rfl⟩
    rcases mem_zip_iff_exists_getElem.mp hab with ⟨t, hx, hy, _, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨t, by rw [List.length_take]; exact lt_min hx hy, by rw [List.getElem_take]⟩
  · intro hb
    rcases List.mem_iff_getElem.mp hb with ⟨t, ht, rfl⟩
    rw [List.length_take] at ht
    have hx : t < xs.length := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    have hy : t < ys.length := lt_of_lt_of_le ht (Nat.min_le_right _ _)
    rw [List.getElem_take]
    exact ⟨(xs[t], ys[t]), mem_zip_iff_exists_getElem.mpr ⟨t, hx, hy, rfl, rfl⟩, rfl⟩

/-- Partition of list length by a boolean filter predicate and its negation. -/
theorem length_filter_add_length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a ↦ !p a)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a <;> simp [hp] <;> omega

/-! ### Request completion (`main.tex:268-269, 379-384`) -/

/-- Deterministically completes a `k`-request (`k ≤ m`) on `n ≥ m` inputs to an `m`-request by
activating the leftmost `m - k` inactive inputs among the first `m` inputs (`main.tex:268-269`,
`main.tex:379-384`), taking `m` scan steps. -/
def completeRequest {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n) : Cslib.BitString n :=
  let inactive : List (Fin n) :=
    ((List.finRange m).filter fun j ↦ x ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ = false).map
      fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
  let extra : List (Fin n) := inactive.take (m - Cslib.BitString.weight x)
  fun i ↦ x i || decide (i ∈ extra)

/-- Every active input of `x` remains active in `completeRequest hmn x`. -/
theorem activeInputs_subset_completeRequest {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n) :
    activeInputs x ⊆ activeInputs (completeRequest hmn x) := by
  intro i hi
  rw [mem_activeInputs] at hi ⊢
  simp [completeRequest, hi]

/-- If `x` has at most `m` active inputs (`m ≤ n`), then `completeRequest hmn x` has exact
Hamming weight `m` (`main.tex:268-269, 379-382`). -/
theorem weight_completeRequest {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n)
    (hw : Cslib.BitString.weight x ≤ m) :
    Cslib.BitString.weight (completeRequest hmn x) = m := by
  let f : Fin m → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  let inactiveIdx : List (Fin m) := (List.finRange m).filter fun j ↦ x (f j) = false
  let inactive : List (Fin n) := inactiveIdx.map f
  let extra : List (Fin n) := inactive.take (m - Cslib.BitString.weight x)
  have hinact_nodup : inactive.Nodup := ((List.nodup_finRange m).filter _).map hf_inj
  have hextra_nodup : extra.Nodup := hinact_nodup.take
  have hinact_sub : ∀ u ∈ inactive, x u = false := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
    simpa using (List.mem_filter.mp hj).2
  have hfirst_inactive :
      inactive.length = (Finset.univ.filter fun j : Fin m ↦ x (f j) = false).card := by
    rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext j
    simp
  have hactive_in_first_le :
      (Finset.univ.filter fun j : Fin m ↦ x (f j) = true).card ≤
        Cslib.BitString.weight x := by
    rw [← card_activeInputs]
    let emb : Fin m ↪ Fin n := ⟨f, hf_inj⟩
    have hsub : (Finset.univ.filter fun j : Fin m ↦ x (f j) = true).map emb ⊆ activeInputs x := by
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨j, hj, rfl⟩
      exact (mem_activeInputs x _).mpr (Finset.mem_filter.mp hj).2
    calc _ = ((Finset.univ.filter fun j : Fin m ↦ x (f j) = true).map emb).card :=
              (Finset.card_map emb).symm
      _ ≤ (activeInputs x).card := Finset.card_le_card hsub
  have hpart_m := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun j ↦ x (f j) = true)
  rw [Finset.card_univ, Fintype.card_fin] at hpart_m
  have hneg_eq :
      (Finset.univ.filter fun j : Fin m ↦ ¬ x (f j) = true) =
        Finset.univ.filter fun j : Fin m ↦ x (f j) = false := by
    ext j; simp
  rw [hneg_eq, ← hfirst_inactive] at hpart_m
  have hlen_ge : m - Cslib.BitString.weight x ≤ inactive.length := by omega
  have hextra_len : extra.length = m - Cslib.BitString.weight x := by
    simp [extra, hlen_ge]
  have hdisj : Disjoint (activeInputs x) extra.toFinset := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have ht : x u = true := (mem_activeInputs x u).mp hu1
    have hf : x u = false := hinact_sub u (List.mem_of_mem_take (List.mem_toFinset.mp hu2))
    rw [ht] at hf
    cases hf
  have hunion : activeInputs (completeRequest hmn x) = activeInputs x ∪ extra.toFinset := by
    ext u
    simp [mem_activeInputs, completeRequest, extra, inactive, inactiveIdx, f]
  rw [← card_activeInputs, hunion, Finset.card_union_of_disjoint hdisj, card_activeInputs,
    List.toFinset_card_of_nodup hextra_nodup, hextra_len]
  omega

/-! ### Section 4.1: Algorithm 1 — Classical Full-Capacity F-S Concentration -/

/-- **Algorithm 1** (`\label{alg:classicalFull}`, `main.tex:238-264`): Classical routing on the
full-capacity fat-and-slim `(n, m)`-concentrator (`m ≤ n`).
- Loop 1 (`m` steps): scans slim inputs `y_j = n - m + j`, pairing active ones with `z_j` and
  collecting idle outputs in `L`.
- Loop 2 (`n - m` steps): scans fat inputs `x_i` (`i < n - m`), pairing active ones with
  outputs popped from `L`.
Returns `(matching, steps)`. -/
def classicalFullFSRoute {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n) :
    Finset (Fin n × Fin m) × ℕ :=
  let slimActive : List (Fin m) :=
    (List.finRange m).filter fun j ↦ x ⟨n - m + j.val, by omega⟩ = true
  let slimPairs : List (Fin n × Fin m) :=
    slimActive.map fun j ↦ (⟨n - m + j.val, by omega⟩, j)
  let idleOutputs : List (Fin m) :=
    (List.finRange m).filter fun j ↦ x ⟨n - m + j.val, by omega⟩ = false
  let activeFat : List (Fin n) :=
    ((List.finRange (n - m)).filter fun i ↦ x ⟨i.val, by omega⟩ = true).map
      fun i ↦ ⟨i.val, by omega⟩
  let fatPairs : List (Fin n × Fin m) := activeFat.zip idleOutputs
  (slimPairs.toFinset ∪ fatPairs.toFinset, m + (n - m))

/-- Exact time (step) complexity of Algorithm 1 (`main.tex:274`): `n` elementary steps (`O(n)`). -/
theorem classicalFullFSRoute_steps {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n) :
    (classicalFullFSRoute hmn x).2 = n := by
  dsimp [classicalFullFSRoute]
  omega

/-- Correctness of Algorithm 1 (`main.tex:271-273`): for any `x` with at most `m` active inputs,
Algorithm 1 produces a valid matching of `activeInputs x` in `fullFSCrossbar n m`. -/
theorem classicalFullFSRoute_valid {n m : ℕ} (hmn : m ≤ n) (x : Cslib.BitString n)
    (hw : Cslib.BitString.weight x ≤ m) :
    (fullFSCrossbar n m).IsValidMatching (activeInputs x) (classicalFullFSRoute hmn x).1 := by
  let gSlim : Fin m → Fin n := fun j ↦ ⟨n - m + j.val, by omega⟩
  have hgSlim_inj : Function.Injective gSlim := fun a b h ↦ by
    have hv : n - m + a.val = n - m + b.val := by simpa [gSlim] using congrArg Fin.val h
    exact Fin.ext (by omega)
  let gFat : Fin (n - m) → Fin n := fun i ↦ ⟨i.val, by omega⟩
  have hgFat_inj : Function.Injective gFat := fun a b h ↦
    Fin.ext (by simpa [gFat] using congrArg Fin.val h)
  let slimActive : List (Fin m) := (List.finRange m).filter fun j ↦ x (gSlim j) = true
  let slimPairs : List (Fin n × Fin m) := slimActive.map fun j ↦ (gSlim j, j)
  let idleOutputs : List (Fin m) := (List.finRange m).filter fun j ↦ x (gSlim j) = false
  let activeFat : List (Fin n) :=
    ((List.finRange (n - m)).filter fun i ↦ x (gFat i) = true).map gFat
  let slimSet : Finset (Fin n) := (activeInputs x).filter fun u ↦ n - m ≤ u.val
  let fatSet : Finset (Fin n) := (activeInputs x).filter fun u ↦ u.val < n - m
  have hslim_valid : (fullFSCrossbar n m).IsValidMatching slimSet slimPairs.toFinset := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j, _, rfl⟩
      exact Or.inr rfl
    · ext u
      simp only [Finset.mem_image, List.mem_toFinset, slimPairs, List.mem_map, slimActive,
        List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, slimSet, Finset.mem_filter,
        mem_activeInputs]
      constructor
      · rintro ⟨_, ⟨j, hx, rfl⟩, rfl⟩
        exact ⟨hx, by dsimp [gSlim]; omega⟩
      · rintro ⟨hx, hge⟩
        let j : Fin m := ⟨u.val - (n - m), by omega⟩
        have hu : gSlim j = u := Fin.ext (by dsimp [gSlim, j]; omega)
        exact ⟨(u, j), ⟨j, hu.symm ▸ hx, Prod.ext hu rfl⟩, rfl⟩
    · intro p hp q hq heq
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨j₂, _, rfl⟩
      have hj : j₁ = j₂ := hgSlim_inj heq
      subst hj; rfl
    · intro p hp q hq heq
      rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨j₂, _, rfl⟩
      dsimp only at heq
      subst heq; rfl
  have hfat_nodup : activeFat.Nodup := ((List.nodup_finRange (n - m)).filter _).map hgFat_inj
  have hidle_nodup : idleOutputs.Nodup := (List.nodup_finRange m).filter _
  have hfat_toFinset : activeFat.toFinset = fatSet := by
    ext u
    simp only [List.mem_toFinset, activeFat, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, fatSet, Finset.mem_filter, mem_activeInputs]
    constructor
    · rintro ⟨i, hx, rfl⟩
      exact ⟨hx, i.isLt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨⟨u.val, hlt⟩, hx, Fin.ext rfl⟩
  have hdisj_in : Disjoint slimSet fatSet := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hge := (Finset.mem_filter.mp h1).2
    have hlt := (Finset.mem_filter.mp h2).2
    omega
  have hunion_in : slimSet ∪ fatSet = activeInputs x := by
    ext u
    simp only [Finset.mem_union, slimSet, fatSet, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : u.val < n - m
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl ⟨h, by omega⟩
  have hcard_sum : slimSet.card + fatSet.card = Cslib.BitString.weight x := by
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
        (List.finRange m).filter (fun j ↦ x (gSlim j)) := by
      refine List.filter_congr fun j _ ↦ ?_
      cases x (gSlim j) <;> rfl
    have h2 : idleOutputs = (List.finRange m).filter (fun j ↦ !x (gSlim j)) := by
      refine List.filter_congr fun j _ ↦ ?_
      cases x (gSlim j) <;> rfl
    rw [h1, h2, hpart, List.length_finRange]
  have hfat_le : activeFat.length ≤ idleOutputs.length := by
    rw [← List.toFinset_card_of_nodup hfat_nodup, hfat_toFinset]
    omega
  have hfat_valid :
      (fullFSCrossbar n m).IsValidMatching fatSet (activeFat.zip idleOutputs).toFinset := by
      rw [← hfat_toFinset]
      refine isValidMatching_zip hfat_nodup hidle_nodup hfat_le ?_
      intro ⟨u, j⟩ hp
      have hu : u ∈ activeFat := (List.of_mem_zip hp).1
      have huf : u ∈ fatSet := hfat_toFinset ▸ List.mem_toFinset.mpr hu
      exact Or.inl (Finset.mem_filter.mp huf).2
  have hdisj_out :
      Disjoint (slimPairs.toFinset.image Prod.snd)
        ((activeFat.zip idleOutputs).toFinset.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨_, hp, rfl⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨j', hj', rfl⟩
    have ht : x (gSlim j') = true := by simpa [slimActive] using (List.mem_filter.mp hj').2
    have hidle : j' ∈ idleOutputs :=
      List.mem_toFinset.mp (image_snd_zip_subset activeFat idleOutputs hj2)
    have hf : x (gSlim j') = false := by simpa [idleOutputs] using (List.mem_filter.mp hidle).2
    rw [ht] at hf
    cases hf
  have hres := isValidMatching_union hslim_valid hfat_valid hdisj_in hdisj_out
  rw [hunion_in] at hres
  exact hres

/-- `fullFSCrossbar n m` is a full-capacity `(n, m)`-concentrator (`m ≤ n`), proved
constructively via Algorithm 1. -/
theorem fullFSCrossbar_isFullConcentrator {n m : ℕ} (hmn : m ≤ n) :
    (fullFSCrossbar n m).IsFullConcentrator := by
  rw [Crossbar.isFullConcentrator_iff, Crossbar.isConcentrator_iff]
  refine ⟨le_rfl, fun S hS ↦ ?_⟩
  let x : Cslib.BitString n := fun i ↦ decide (i ∈ S)
  have hact : activeInputs x = S := by ext i; simp [x]
  have hw : Cslib.BitString.weight x ≤ m := by rw [← card_activeInputs, hact]; exact hS
  have hv := classicalFullFSRoute_valid hmn x hw
  rw [hact] at hv
  exact ⟨(classicalFullFSRoute hmn x).1, hv⟩

/-! ### Section 4.2: Algorithm 2 — Classical Bounded-Capacity F-S Concentration -/

/-- Auxiliary inner loop of Algorithm 2 (lines 11–18, `main.tex:358-365`) and Algorithm 5
(lines 11–18, `main.tex:700-707`): scans `t = 0, 1, ..., c - 1` for the first available output
`z_{r + q * t}` for pseudo-fat input `y_r`, returning `(some j, checks)` on hit (where `checks`
counts both unsuccessful checks and the single successful check) or `(none, c)` if exhausted. -/
def scanPseudoFatSlot {m q : ℕ} (outAvail : Fin m → Bool) (r : Fin q) (c : ℕ)
    (hc : q * c ≤ m) : Option (Fin m) × ℕ :=
  let rec go (t : ℕ) (ht : t ≤ c) : Option (Fin m) × ℕ :=
    if hlt : t < c then
      let j : Fin m := ⟨r.val + q * t, by
        have h1 : q * (t + 1) ≤ q * c := Nat.mul_le_mul_left q hlt
        nlinarith [r.isLt]⟩
      if outAvail j = true then
        (some j, 1)
      else
        let res := go (t + 1) hlt
        (res.1, res.2 + 1)
    else
      (none, 0)
  termination_by c - t
  go 0 (Nat.zero_le c)

private theorem scanPseudoFatSlot_go_spec {m q : ℕ} (outAvail : Fin m → Bool) (r : Fin q)
    (c : ℕ) (hc : q * c ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ c),
      (∀ (j : Fin m), (scanPseudoFatSlot.go outAvail r c hc t ht).1 = some j →
        outAvail j = true ∧
        ∃ t' : ℕ, t ≤ t' ∧ t' < c ∧ j.val = r.val + q * t' ∧
          (scanPseudoFatSlot.go outAvail r c hc t ht).2 = (t' - t) + 1 ∧
          ∀ s : ℕ, t ≤ s → s < t' →
            ∃ hlt : r.val + q * s < m, outAvail ⟨r.val + q * s, hlt⟩ = false) ∧
      ((∃ t' : ℕ, t ≤ t' ∧ t' < c ∧
          ∃ hlt : r.val + q * t' < m, outAvail ⟨r.val + q * t', hlt⟩ = true) →
        (scanPseudoFatSlot.go outAvail r c hc t ht).1.isSome) := by
  intro t ht
  induction hrem : c - t generalizing t with
  | zero =>
    have htc : t = c := by omega
    subst htc
    rw [scanPseudoFatSlot.go]
    simp only [lt_self_iff_false, ↓reduceDIte, reduceCtorEq, false_implies, implies_true, true_and]
    rintro ⟨t', ht1, ht2, _⟩
    omega
  | succ d ih =>
    have hlt : t < c := by omega
    have h1 : q * (t + 1) ≤ q * c := Nat.mul_le_mul_left q hlt
    have hjlt : r.val + q * t < m := by nlinarith [r.isLt]
    let j₀ : Fin m := ⟨r.val + q * t, hjlt⟩
    rw [scanPseudoFatSlot.go]
    simp only [hlt, ↓reduceDIte]
    by_cases hav : outAvail j₀ = true
    · simp only [j₀, hav, ↓reduceIte, Option.some.injEq, Option.isSome_some, implies_true,
        and_true]
      intro j hj
      subst hj
      refine ⟨hav, t, le_rfl, hlt, rfl, by omega, fun s hs1 hs2 ↦ by omega⟩
    · have hfalse : outAvail j₀ = false := Bool.eq_false_iff.mpr hav
      simp only [j₀, hfalse, Bool.false_eq_true, ↓reduceIte]
      have hih := ih (t + 1) hlt (by omega)
      constructor
      · intro j hj
        rcases hih.1 j hj with ⟨havj, t', ht1, ht2, hjval, hsteps, hunsucc⟩
        refine ⟨havj, t', by omega, ht2, hjval, by omega, fun s hs1 hs2 ↦ ?_⟩
        · rcases eq_or_lt_of_le hs1 with rfl | hsgt
          · exact ⟨hjlt, hfalse⟩
          · exact hunsucc s (by omega) hs2
      · rintro ⟨t', ht1, ht2, hlt', htrue'⟩
        rcases eq_or_lt_of_le ht1 with rfl | htgt
        · exfalso
          have : j₀ = ⟨r.val + q * t, hlt'⟩ := Fin.ext rfl
          rw [← this] at htrue'
          exact hav htrue'
        · exact hih.2 ⟨t', by omega, ht2, hlt', htrue'⟩

/-- **Routing phase of Algorithms 2 and 5** (lines 11–18, `main.tex:358-365, 700-707`):
given the sets of active slim inputs and active pseudo-fat indices (discovered either classically
or via Grover's search), produces the matching and counts the exact number of inner-loop checks
in the nested loop. -/
def routeBoundedFromActive {n m q : ℕ} (hmn : m ≤ n) (hqm : q ≤ m) (hnmq : n - m ≤ q)
    (slimActive : Finset (Fin (n - q))) (fatActive : Finset (Fin q)) :
    Finset (Fin n × Fin m) × ℕ :=
  let slimPairs : Finset (Fin n × Fin m) :=
    slimActive.map ⟨fun i ↦ (⟨i.val, by omega⟩, ⟨i.val, by omega⟩),
      fun a b h ↦ Fin.ext (by simpa using congrArg (fun p : Fin n × Fin m ↦ p.1.val) h)⟩
  let outAvail : Fin m → Bool := fun j ↦
    if h : j.val < n - q then decide (⟨j.val, h⟩ ∉ slimActive) else true
  let hc : q * (m / q) ≤ m := Nat.mul_div_le m q
  let fatPairs : Finset (Fin n × Fin m) :=
    fatActive.biUnion fun r ↦
      match (scanPseudoFatSlot outAvail r (m / q) hc).1 with
      | some j => {(⟨n - q + r.val, by omega⟩, j)}
      | none => ∅
  let nestedSteps : ℕ :=
    ∑ r ∈ fatActive, (scanPseudoFatSlot outAvail r (m / q) hc).2
  (slimPairs ∪ fatPairs, nestedSteps)

/-- Canonical embedding of slim-section indices `Fin (n - q)` into `Fin n`. -/
@[expose] def boundedSlimEmb {n q : ℕ} (hqn : q ≤ n) : Fin (n - q) ↪ Fin n :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Canonical embedding of pseudo-fat indices `Fin q` into `Fin n`. -/
@[expose] def boundedFatEmb {n q : ℕ} (hqn : q ≤ n) : Fin q ↪ Fin n :=
  ⟨fun r ↦ ⟨n - q + r.val, by omega⟩, fun a b h ↦ by
    have hv : n - q + a.val = n - q + b.val := by simpa using congrArg Fin.val h
    exact Fin.ext (by omega)⟩

@[simp] theorem boundedSlimEmb_apply {n q : ℕ} (hqn : q ≤ n) (i : Fin (n - q)) :
    boundedSlimEmb hqn i = ⟨i.val, by omega⟩ := rfl

@[simp] theorem boundedFatEmb_apply {n q : ℕ} (hqn : q ≤ n) (r : Fin q) :
    boundedFatEmb hqn r = ⟨n - q + r.val, by omega⟩ := rfl

/-- Correctness and amortized `O(c)` nested-loop complexity of `routeBoundedFromActive`
(`main.tex:308-314`): if `slimActive.card + fatActive.card ≤ m / q`, then
1. the output is a valid matching of all active inputs in `boundedFSCrossbar n m q`, and
2. the total number of inner-loop checks is at most `slimActive.card + fatActive.card ≤ m / q`
   (at most `slimActive.card` unsuccessful checks plus `fatActive.card` successful checks). -/
theorem routeBoundedFromActive_spec {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hnmq : n - m ≤ q) (slimActive : Finset (Fin (n - q))) (fatActive : Finset (Fin q))
    (hcap : slimActive.card + fatActive.card ≤ m / q) :
    (boundedFSCrossbar n m q).IsValidMatching
      (slimActive.map (boundedSlimEmb (by omega)) ∪ fatActive.map (boundedFatEmb (by omega)))
      (routeBoundedFromActive hmn hqm hnmq slimActive fatActive).1 ∧
    (routeBoundedFromActive hmn hqm hnmq slimActive fatActive).2 ≤
      slimActive.card + fatActive.card := by
  classical
  let eSlim : Fin (n - q) ↪ Fin n := boundedSlimEmb (by omega)
  let eFat : Fin q ↪ Fin n := boundedFatEmb (by omega)
  let eSlimPair : Fin (n - q) ↪ Fin n × Fin m :=
    ⟨fun i ↦ (⟨i.val, by omega⟩, ⟨i.val, by omega⟩),
      fun a b h ↦ Fin.ext (by simpa using congrArg (fun p : Fin n × Fin m ↦ p.1.val) h)⟩
  let slimPairs : Finset (Fin n × Fin m) := slimActive.map eSlimPair
  let outAvail : Fin m → Bool := fun j ↦
    if h : j.val < n - q then decide (⟨j.val, h⟩ ∉ slimActive) else true
  let hc : q * (m / q) ≤ m := Nat.mul_div_le m q
  let fatPairs : Finset (Fin n × Fin m) :=
    fatActive.biUnion fun r ↦
      match (scanPseudoFatSlot outAvail r (m / q) hc).1 with
      | some j => {(⟨n - q + r.val, by omega⟩, j)}
      | none => ∅
  have hfound : ∀ r ∈ fatActive, ∃ j : Fin m,
      (scanPseudoFatSlot outAvail r (m / q) hc).1 = some j := by
    intro r hr
    have hslim_lt : slimActive.card < m / q := by
      have hpos : 0 < fatActive.card := Finset.card_pos.mpr ⟨r, hr⟩
      omega
    have hex : ∃ t' : ℕ, 0 ≤ t' ∧ t' < m / q ∧
        ∃ hlt : r.val + q * t' < m, outAvail ⟨r.val + q * t', hlt⟩ = true := by
      by_contra hall
      push Not at hall
      let emb : Fin (m / q) ↪ Fin (n - q) :=
        ⟨fun t ↦
          let hlt : r.val + q * t.val < m := by
            have h1 : q * (t.val + 1) ≤ q * (m / q) := Nat.mul_le_mul_left q t.isLt
            nlinarith [r.isLt, hc]
          have hfalse : outAvail ⟨r.val + q * t.val, hlt⟩ = false :=
            Bool.eq_false_iff.mpr (hall t.val (Nat.zero_le _) t.isLt hlt)
          ⟨r.val + q * t.val, by
            by_contra hge
            simp [outAvail, hge] at hfalse⟩,
        fun t₁ t₂ h ↦ by
          have hv : r.val + q * t₁.val = r.val + q * t₂.val := by
            simpa using congrArg Fin.val h
          have hm : q * t₁.val = q * t₂.val := by omega
          exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq0 hm)⟩
      have hsub : (Finset.univ : Finset (Fin (m / q))).map emb ⊆ slimActive := by
        intro u hu
        rcases Finset.mem_map.mp hu with ⟨t, _, rfl⟩
        have hlt : r.val + q * t.val < m := by
          have h1 : q * (t.val + 1) ≤ q * (m / q) := Nat.mul_le_mul_left q t.isLt
          nlinarith [r.isLt, hc]
        have hfalse : outAvail ⟨r.val + q * t.val, hlt⟩ = false :=
          Bool.eq_false_iff.mpr (hall t.val (Nat.zero_le _) t.isLt hlt)
        have hlt2 : r.val + q * t.val < n - q := (emb t).isLt
        simp only [outAvail, hlt2, ↓reduceDIte, decide_eq_false_iff_not, not_not] at hfalse
        exact hfalse
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hsome := (scanPseudoFatSlot_go_spec outAvail r (m / q) hc 0 (Nat.zero_le _)).2 hex
    exact Option.isSome_iff_exists.mp hsome
  let S₁ : Finset (Fin n) := slimActive.map eSlim
  let S₂ : Finset (Fin n) := fatActive.map eFat
  have hslim_valid : (boundedFSCrossbar n m q).IsValidMatching S₁ slimPairs := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩
      exact (boundedFSCrossbar_adj_iff n m q _ _).mpr (Or.inl ⟨i.isLt, rfl⟩)
    · ext u
      simp only [Finset.mem_image, slimPairs, S₁, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨eSlimPair i, ⟨i, hi, rfl⟩, rfl⟩
    · intro p hp q' hq' heq
      rcases Finset.mem_map.mp hp with ⟨i₁, _, rfl⟩
      rcases Finset.mem_map.mp hq' with ⟨i₂, _, rfl⟩
      have hv : i₁.val = i₂.val := congrArg (Fin.val : Fin n → ℕ) heq
      have hi : i₁ = i₂ := Fin.ext hv
      subst hi; rfl
    · intro p hp q' hq' heq
      rcases Finset.mem_map.mp hp with ⟨i₁, _, rfl⟩
      rcases Finset.mem_map.mp hq' with ⟨i₂, _, rfl⟩
      have hv : i₁.val = i₂.val := congrArg (Fin.val : Fin m → ℕ) heq
      have hi : i₁ = i₂ := Fin.ext hv
      subst hi; rfl
  have hfat_valid : (boundedFSCrossbar n m q).IsValidMatching S₂ fatPairs := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
      rcases hfound r hr with ⟨j, hj⟩
      rw [hj] at hpr
      rcases Finset.mem_singleton.mp hpr with rfl
      rcases (scanPseudoFatSlot_go_spec outAvail r (m / q) hc 0 (Nat.zero_le _)).1 j hj with
        ⟨_, t', _, ht', hjval, _, _⟩
      exact (boundedFSCrossbar_adj_iff n m q _ _).mpr
        (Or.inr ⟨by dsimp only [eFat]; omega, t', ht',
          by simpa [eFat, Nat.add_sub_cancel_left] using hjval⟩)
    · ext u
      simp only [Finset.mem_image, fatPairs, S₂, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨p, ⟨r, hr, hpr⟩, rfl⟩
        rcases hfound r hr with ⟨j, hj⟩
        rw [hj] at hpr
        rcases Finset.mem_singleton.mp hpr with rfl
        exact ⟨r, hr, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        rcases hfound r hr with ⟨j, hj⟩
        refine ⟨(eFat r, j), ⟨r, hr, ?_⟩, rfl⟩
        rw [hj]; exact Finset.mem_singleton_self _
    · intro p hp p' hp' heq
      rcases Finset.mem_biUnion.mp hp with ⟨r₁, hr₁, hpr₁⟩
      rcases Finset.mem_biUnion.mp hp' with ⟨r₂, hr₂, hpr₂⟩
      rcases hfound r₁ hr₁ with ⟨j₁, hj₁⟩
      rcases hfound r₂ hr₂ with ⟨j₂, hj₂⟩
      rw [hj₁] at hpr₁; rw [hj₂] at hpr₂
      rcases Finset.mem_singleton.mp hpr₁ with rfl
      rcases Finset.mem_singleton.mp hpr₂ with rfl
      have hv : n - q + r₁.val = n - q + r₂.val := congrArg Fin.val heq
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      have hj : j₁ = j₂ := Option.some.inj (hj₁.symm.trans hj₂)
      subst hj; rfl
    · intro p hp p' hp' heq
      rcases Finset.mem_biUnion.mp hp with ⟨r₁, hr₁, hpr₁⟩
      rcases Finset.mem_biUnion.mp hp' with ⟨r₂, hr₂, hpr₂⟩
      rcases hfound r₁ hr₁ with ⟨j₁, hj₁⟩
      rcases hfound r₂ hr₂ with ⟨j₂, hj₂⟩
      rw [hj₁] at hpr₁; rw [hj₂] at hpr₂
      rcases Finset.mem_singleton.mp hpr₁ with rfl
      rcases Finset.mem_singleton.mp hpr₂ with rfl
      dsimp only at heq
      subst heq
      rcases (scanPseudoFatSlot_go_spec outAvail r₁ (m / q) hc 0 (Nat.zero_le _)).1 j₁ hj₁ with
        ⟨_, t₁, _, _, hj₁val, _, _⟩
      rcases (scanPseudoFatSlot_go_spec outAvail r₂ (m / q) hc 0 (Nat.zero_le _)).1 j₁ hj₂ with
        ⟨_, t₂, _, _, hj₂val, _, _⟩
      have hmod1 : j₁.val % q = r₁.val := by
        rw [hj₁val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt]
      have hmod2 : j₁.val % q = r₂.val := by
        rw [hj₂val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt]
      have hr : r₁ = r₂ := Fin.ext (hmod1.symm.trans hmod2)
      subst hr; rfl
  have hdisj_in : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨r, _, heq⟩
    have hv : n - q + r.val = i.val := congrArg Fin.val heq
    omega
  have hdisj_out : Disjoint (slimPairs.image Prod.snd) (fatPairs.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨_, hp1, rfl⟩
    rcases Finset.mem_map.mp hp1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨p2, hp2, heq⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨r, hr, hpr⟩
    rcases hfound r hr with ⟨j', hj'⟩
    rw [hj'] at hpr
    rcases Finset.mem_singleton.mp hpr with rfl
    dsimp only at heq
    subst heq
    have hav := ((scanPseudoFatSlot_go_spec outAvail r (m / q) hc 0 (Nat.zero_le _)).1 _ hj').1
    change (if h : i.val < n - q then decide (⟨i.val, h⟩ ∉ slimActive) else true) = true at hav
    simp only [i.isLt, ↓reduceDIte, decide_eq_true_eq] at hav
    exact hav hi
  refine ⟨isValidMatching_union hslim_valid hfat_valid hdisj_in hdisj_out, ?_⟩
  let unsucc (r : Fin q) : Finset (Fin (n - q)) :=
    if hr : r ∈ fatActive then
      let j := (hfound r hr).choose
      let hj := (hfound r hr).choose_spec
      let hspec := (scanPseudoFatSlot_go_spec outAvail r (m / q) hc 0 (Nat.zero_le _)).1 j hj
      let t' := hspec.2.choose
      (Finset.range t').biUnion fun s ↦
        if hs : r.val + q * s < n - q then {⟨r.val + q * s, hs⟩} else ∅
    else ∅
  have hunsucc_sub : ∀ r ∈ fatActive, unsucc r ⊆ slimActive := by
    intro r hr u hu
    simp only [unsucc, hr, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_range] at hu
    rcases hu with ⟨s, hs, hus⟩
    split_ifs at hus with hlt
    · rcases Finset.mem_singleton.mp hus with rfl
      let j := (hfound r hr).choose
      let hj := (hfound r hr).choose_spec
      let hspec := (scanPseudoFatSlot_go_spec outAvail r (m / q) hc 0 (Nat.zero_le _)).1 j hj
      have hfalse := hspec.2.choose_spec.2.2.2.2 s (Nat.zero_le _) hs
      rcases hfalse with ⟨hltm, hof⟩
      simp only [outAvail, hlt, ↓reduceDIte, decide_eq_false_iff_not, not_not] at hof
      exact hof
    · cases hus
  have hunsucc_card : ∀ r ∈ fatActive,
      (scanPseudoFatSlot outAvail r (m / q) hc).2 = (unsucc r).card + 1 := by
    intro r hr
    let j := (hfound r hr).choose
    let hj := (hfound r hr).choose_spec
    let hspec := (scanPseudoFatSlot_go_spec outAvail r (m / q) hc 0 (Nat.zero_le _)).1 j hj
    let t' := hspec.2.choose
    have ht' := hspec.2.choose_spec
    have hsteps : (scanPseudoFatSlot outAvail r (m / q) hc).2 = t' + 1 := by
      simpa [scanPseudoFatSlot, t'] using ht'.2.2.2.1
    rw [hsteps]
    congr 1
    have hbij : (unsucc r).card = (Finset.range t').card := by
      refine Finset.card_bij (fun u _ ↦ (u.val - r.val) / q) ?_ ?_ ?_
      · intro u hu
        simp only [unsucc, hr, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_range] at hu
        rcases hu with ⟨s, hs, hus⟩
        split_ifs at hus with hlt
        · rcases Finset.mem_singleton.mp hus with rfl
          rw [Finset.mem_range]
          dsimp only
          rw [Nat.add_sub_cancel_left, Nat.mul_div_right s hq0]
          exact hs
        · cases hus
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [unsucc, hr, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_range] at hu₁ hu₂
        rcases hu₁ with ⟨s₁, _, hus₁⟩
        rcases hu₂ with ⟨s₂, _, hus₂⟩
        split_ifs at hus₁ with hlt₁
        · split_ifs at hus₂ with hlt₂
          · rcases Finset.mem_singleton.mp hus₁ with rfl
            rcases Finset.mem_singleton.mp hus₂ with rfl
            dsimp only at heq
            rw [Nat.add_sub_cancel_left, Nat.mul_div_right s₁ hq0,
              Nat.add_sub_cancel_left, Nat.mul_div_right s₂ hq0] at heq
            exact Fin.ext (by dsimp only; rw [heq])
          · cases hus₂
        · cases hus₁
      · intro s hs
        rw [Finset.mem_range] at hs
        rcases ht'.2.2.2.2 s (Nat.zero_le _) hs with ⟨hltm, hof⟩
        have hltnq : r.val + q * s < n - q := by
          by_contra hge
          simp [outAvail, hge] at hof
        refine ⟨⟨r.val + q * s, hltnq⟩, ?_, ?_⟩
        · simp only [unsucc, hr, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_range]
          exact ⟨s, hs, by simp [hltnq]⟩
        · dsimp only
          rw [Nat.add_sub_cancel_left, Nat.mul_div_right s hq0]
    rw [hbij, Finset.card_range]
  have hunsucc_disj : Pairwise fun r₁ r₂ ↦ Disjoint (unsucc r₁) (unsucc r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    by_cases hr₁ : r₁ ∈ fatActive
    · by_cases hr₂ : r₂ ∈ fatActive
      · simp only [unsucc, hr₁, hr₂, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_range] at hu₁ hu₂
        rcases hu₁ with ⟨s₁, _, hus₁⟩
        rcases hu₂ with ⟨s₂, _, hus₂⟩
        split_ifs at hus₁ with hlt₁
        · split_ifs at hus₂ with hlt₂
          · rcases Finset.mem_singleton.mp hus₁ with rfl
            have heq := Finset.mem_singleton.mp hus₂
            have hv : r₁.val + q * s₁ = r₂.val + q * s₂ := congrArg Fin.val heq
            have hmod := congrArg (· % q) hv
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₁.isLt,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r₂.isLt] at hmod
            exact hne (Fin.ext hmod)
          · cases hus₂
        · cases hus₁
      · simp [unsucc, hr₂] at hu₂
    · simp [unsucc, hr₁] at hu₁
  have hsum_unsucc : ∑ r ∈ fatActive, (unsucc r).card ≤ slimActive.card := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ hunsucc_disj hne)]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr hunsucc_sub)
  calc (routeBoundedFromActive hmn hqm hnmq slimActive fatActive).2
      = ∑ r ∈ fatActive, ((unsucc r).card + 1) := Finset.sum_congr rfl hunsucc_card
    _ = (∑ r ∈ fatActive, (unsucc r).card) + fatActive.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ slimActive.card + fatActive.card := Nat.add_le_add_right hsum_unsucc _

/-- **Algorithm 2** (`\label{alg:classicalSparse}`, `main.tex:332-369`): Classical routing on
the bounded-capacity fat-and-slim `(n, m, ⌊m / q⌋)`-concentrator (`m ≤ n`, `q ≤ m`,
`n - m ≤ q`). Returns `(matching, totalSteps)`. -/
def classicalBoundedFSRoute {n m q : ℕ} (hmn : m ≤ n) (hqm : q ≤ m) (hnmq : n - m ≤ q)
    (x : Cslib.BitString n) : Finset (Fin n × Fin m) × ℕ :=
  let slimActive : Finset (Fin (n - q)) :=
    Finset.univ.filter fun i ↦ x ⟨i.val, by omega⟩ = true
  let fatActive : Finset (Fin q) :=
    Finset.univ.filter fun r ↦ x ⟨n - q + r.val, by omega⟩ = true
  let res := routeBoundedFromActive hmn hqm hnmq slimActive fatActive
  (res.1, (n - q) + q + res.2)

private theorem bounded_active_partition {n m q : ℕ} (hmn : m ≤ n) (hqm : q ≤ m)
    (x : Cslib.BitString n) :
    let slimActive : Finset (Fin (n - q)) := Finset.univ.filter fun i ↦ x ⟨i.val, by omega⟩ = true
    let fatActive : Finset (Fin q) := Finset.univ.filter fun r ↦ x ⟨n - q + r.val, by omega⟩ = true
    slimActive.map (boundedSlimEmb (by omega)) ∪ fatActive.map (boundedFatEmb (by omega)) =
      activeInputs x ∧
    slimActive.card + fatActive.card = Cslib.BitString.weight x := by
  intro slimActive fatActive
  have hqn : q ≤ n := by omega
  have hpart :
      slimActive.map (boundedSlimEmb hqn) ∪ fatActive.map (boundedFatEmb hqn) =
        activeInputs x := by
    ext u
    simp only [Finset.mem_union, Finset.mem_map, slimActive, fatActive, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_activeInputs, boundedSlimEmb_apply, boundedFatEmb_apply]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨r, hr, rfl⟩) <;> assumption
    · intro hx
      by_cases hlt : u.val < n - q
      · exact Or.inl ⟨⟨u.val, hlt⟩, hx, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨u.val - (n - q), by omega⟩, ?_,
          Fin.ext (show n - q + (u.val - (n - q)) = u.val by omega)⟩
        have hu : (⟨n - q + (u.val - (n - q)), by omega⟩ : Fin n) = u := Fin.ext (by dsimp; omega)
        rwa [hu]
  have hdisj :
      Disjoint (slimActive.map (boundedSlimEmb hqn))
        (fatActive.map (boundedFatEmb hqn)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨r, _, heq⟩
    have hv : n - q + r.val = i.val := congrArg Fin.val heq
    omega
  refine ⟨hpart, ?_⟩
  rw [← Finset.card_map (boundedSlimEmb hqn), ← Finset.card_map (boundedFatEmb hqn),
    ← Finset.card_union_of_disjoint hdisj, hpart, card_activeInputs]

/-- Correctness of Algorithm 2 (`main.tex:304-314, 332-369`): for any `x` with at most
`c = ⌊m / q⌋` active inputs, Algorithm 2 produces a valid matching of `activeInputs x` in
`boundedFSCrossbar n m q`. -/
theorem classicalBoundedFSRoute_valid {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hnmq : n - m ≤ q) (x : Cslib.BitString n) (hw : Cslib.BitString.weight x ≤ m / q) :
    (boundedFSCrossbar n m q).IsValidMatching (activeInputs x)
      (classicalBoundedFSRoute hmn hqm hnmq x).1 := by
  rcases bounded_active_partition hmn hqm x with ⟨hpart, hcard⟩
  have hspec := routeBoundedFromActive_spec hmn hq0 hqm hnmq
    (Finset.univ.filter fun i : Fin (n - q) ↦ x ⟨i.val, by omega⟩ = true)
    (Finset.univ.filter fun r : Fin q ↦ x ⟨n - q + r.val, by omega⟩ = true)
    (hcard.le.trans hw)
  have hv := hspec.1
  change (boundedFSCrossbar n m q).IsValidMatching _ _ at hv
  rw [hpart] at hv
  exact hv

/-- Time complexity of Algorithm 2 (`main.tex:304-314`): at most `n + ⌊m / q⌋ ≤ 2 * n` (and
`≤ 3 * m`, hence `O(n) = O(m)`). -/
theorem classicalBoundedFSRoute_steps_le {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hnmq : n - m ≤ q) (x : Cslib.BitString n) (hw : Cslib.BitString.weight x ≤ m / q) :
    (classicalBoundedFSRoute hmn hqm hnmq x).2 ≤ n + m / q ∧
    (classicalBoundedFSRoute hmn hqm hnmq x).2 ≤ 2 * n ∧
    (classicalBoundedFSRoute hmn hqm hnmq x).2 ≤ 3 * m := by
  rcases bounded_active_partition hmn hqm x with ⟨_, hcard⟩
  have hnest :=
    (routeBoundedFromActive_spec hmn hq0 hqm hnmq
      (Finset.univ.filter fun i : Fin (n - q) ↦ x ⟨i.val, by omega⟩ = true)
      (Finset.univ.filter fun r : Fin q ↦ x ⟨n - q + r.val, by omega⟩ = true)
      (hcard.le.trans hw)).2
  have hc_le : m / q ≤ m := Nat.div_le_self m q
  have hnq : (n - q) + q = n := by omega
  dsimp only [classicalBoundedFSRoute]
  refine ⟨by omega, by omega, by omega⟩

/-- **Revised capacity theorem for bounded-capacity fat-and-slim crossbars** (`main.tex:148-153`):
without requiring `c ≤ √m`, for any `m ≤ n`, `0 < q ≤ m`, and `n - m ≤ q`,
`boundedFSCrossbar n m q` is an `(n, m, ⌊m / q⌋)`-concentrator. -/
theorem boundedFSCrossbar_isConcentrator {n m q : ℕ} (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hnmq : n - m ≤ q) :
    (boundedFSCrossbar n m q).IsConcentrator (m / q) := by
  rw [Crossbar.isConcentrator_iff]
  refine ⟨Nat.div_le_self m q, fun S hS ↦ ?_⟩
  let x : Cslib.BitString n := fun i ↦ decide (i ∈ S)
  have hact : activeInputs x = S := by ext i; simp [x]
  have hw : Cslib.BitString.weight x ≤ m / q := by rw [← card_activeInputs, hact]; exact hS
  have hv := classicalBoundedFSRoute_valid hmn hq0 hqm hnmq x hw
  rw [hact] at hv
  exact ⟨(classicalBoundedFSRoute hmn hqm hnmq x).1, hv⟩

/-- Concrete witness (Figure 2, `main.tex:132-135, 153`): the `(9, 7, 2)` bounded-capacity
fat-and-slim crossbar is a `(9, 7, 3)`-concentrator (and by `fig2_not_isConcentrator_four`,
has exact capacity `3`). -/
theorem fig2_isConcentrator_three :
    (boundedFSCrossbar 9 7 2).IsConcentrator 3 :=
  boundedFSCrossbar_isConcentrator (by omega) (by omega) (by omega) (by omega)

/-! ### Remark 1: Classical `Ω(n)` query lower bound (`main.tex:577-580`) -/

/-- **Remark 1 (exact routing lower bound)** (`\label{remark1}`, `main.tex:577-580`):
any classical deterministic decision tree (`Cslib.DecisionTree`) that routes every active input
request of weight `≤ c` (`1 ≤ c`) to a valid matching of `activeInputs x` on a crossbar `C`
must have depth at least `n` (`Ω(n)`). Hence Algorithms 1, 2, and 3 are asymptotically optimal. -/
theorem classical_exact_routing_depth_ge {n m c : ℕ} (C : Crossbar n m) (hc : 1 ≤ c)
    (t : Cslib.DecisionTree (Fin n) (Finset (Fin n × Fin m)))
    (hvalid : ∀ x : Cslib.BitString n, Cslib.BitString.weight x ≤ c →
      C.IsValidMatching (activeInputs x) (t.eval x)) :
    n ≤ t.depth := by
  let x₀ : Cslib.BitString n := fun _ ↦ false
  have hw₀ : Cslib.BitString.weight x₀ = 0 := by
    have hempty : activeInputs x₀ = ∅ := by ext u; simp [x₀]
    rw [← card_activeInputs, hempty, Finset.card_empty]
  have hall : ∀ i : Fin n, i ∈ t.queries x₀ := by
    intro i
    by_contra hnot
    let x₁ : Cslib.BitString n := Function.update x₀ i true
    have hw₁ : Cslib.BitString.weight x₁ = 1 := by
      rw [Cslib.BitString.weight_update_true rfl, hw₀]
    have hsame : t.eval x₁ = t.eval x₀ :=
      t.eval_eq_of_forall_mem_queries fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hnot (h ▸ hj)
        simp [x₁, hji]
    have hv₀ := (hvalid x₀ (by omega)).inputs_eq
    have hv₁ := (hvalid x₁ (by omega)).inputs_eq
    rw [hsame, hv₀] at hv₁
    have hi₁ : i ∈ activeInputs x₁ := by simp [x₁]
    have hi₀ : i ∈ activeInputs x₀ := hv₁ ▸ hi₁
    simp [x₀] at hi₀
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ t.queries x₀ := fun i _ ↦ hall i
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (t.queries x₀).card := Finset.card_le_card hsub
    _ ≤ t.depth := t.card_queries_le_depth x₀

/-- **Remark 1 (completed-request lower bound)** (`\label{remark1}`, `main.tex:577-580`):
even if a classical routing decision tree is allowed to complete any request of weight `≤ m`
into a matching of size `m` covering all active inputs, it still requires depth at least
`n - m` (so `Ω(n)` whenever `m ≤ (1 - ε) n`, e.g., `m = o(n)`). -/
theorem classical_completed_routing_depth_ge {n m : ℕ} (C : Crossbar n m) (hm : 1 ≤ m)
    (t : Cslib.DecisionTree (Fin n) (Finset (Fin n × Fin m)))
    (hvalid : ∀ x : Cslib.BitString n, Cslib.BitString.weight x ≤ m →
      ∃ S : Finset (Fin n), activeInputs x ⊆ S ∧ S.card = m ∧ C.IsValidMatching S (t.eval x)) :
    n - m ≤ t.depth := by
  let x₀ : Cslib.BitString n := fun _ ↦ false
  have hw₀ : Cslib.BitString.weight x₀ = 0 := by
    have hempty : activeInputs x₀ = ∅ := by ext u; simp [x₀]
    rw [← card_activeInputs, hempty, Finset.card_empty]
  rcases hvalid x₀ (by omega) with ⟨S₀, _, hS₀card, hM₀⟩
  have hnotS₀ : ∀ i : Fin n, i ∉ S₀ → i ∈ t.queries x₀ := by
    intro i hi
    by_contra hnot
    let x₁ : Cslib.BitString n := Function.update x₀ i true
    have hw₁ : Cslib.BitString.weight x₁ = 1 := by
      rw [Cslib.BitString.weight_update_true rfl, hw₀]
    have hsame : t.eval x₁ = t.eval x₀ :=
      t.eval_eq_of_forall_mem_queries fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hnot (h ▸ hj)
        simp [x₁, hji]
    rcases hvalid x₁ (by omega) with ⟨S₁, hsub₁, _, hM₁⟩
    have hS_eq : S₁ = S₀ := by
      rw [← hM₁.inputs_eq, hsame, hM₀.inputs_eq]
    have hi₁ : i ∈ S₁ := hsub₁ (by simp [x₁])
    exact hi (hS_eq ▸ hi₁)
  have hsub : S₀ᶜ ⊆ t.queries x₀ := fun i hi ↦ hnotS₀ i (Finset.mem_compl.mp hi)
  calc n - m = S₀ᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hS₀card]
    _ ≤ (t.queries x₀).card := Finset.card_le_card hsub
    _ ≤ t.depth := t.card_queries_le_depth x₀

end Papers.arxiv_2103_09818
