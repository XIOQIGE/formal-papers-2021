module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Sinnl,
   "An iterative exact algorithm for the weighted fair sequences problem",
   arXiv:2108.03024 (v1), https://arxiv.org/abs/2108.03024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2108_03024.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted Fair Sequences: Objective, Algorithm 1, and MIP Carrier

This module formalizes the weighted fair sequences (WFS) objective function, fixed-length and
variable-length feasibility predicates, the trivial block heuristic, the iterative fixed-length
decomposition (`Algorithm 1`), and the fixed-length mixed-integer programming (MIP) feasibility
predicate and canonical sequence assignment for Markus Sinnl, *"An iterative exact algorithm
for the weighted fair sequences problem"*, `arXiv:2108.03024v1`
(`wfs-techreport.tex`).

## Main declarations

- **WFS objective, feasibility, trivial heuristic, and iterative decomposition**:
  `Papers.arxiv_2108_03024.wfsObj`, `Papers.arxiv_2108_03024.wfsListObj`,
  `Papers.arxiv_2108_03024.IsFixedLenFeasible`,
  `Papers.arxiv_2108_03024.IsWFSFeasibleList`,
  `Papers.arxiv_2108_03024.trivialHeuristicList`,
  `Papers.arxiv_2108_03024.exists_isFixedLenFeasible`,
  `Papers.arxiv_2108_03024.fixedLenOptVal`, `Papers.arxiv_2108_03024.wfsOptVal`,
  `Papers.arxiv_2108_03024.iterAlgVal`,
  `Papers.arxiv_2108_03024.iterAlgVal_eq_wfsOptVal`.
- **Fixed-length MIP feasibility and canonical sequence assignment**:
  `Papers.arxiv_2108_03024.IsBinaryInt`,
  `Papers.arxiv_2108_03024.IsFixedLenMIPFeasible`,
  `Papers.arxiv_2108_03024.canonicalX`, `Papers.arxiv_2108_03024.canonicalP`,
  `Papers.arxiv_2108_03024.canonicalS`,
  `Papers.arxiv_2108_03024.canonicalS_eq_canonicalP`.

## Source correspondence

Anchored to `wfs-techreport.tex`:

- Problem objective and feasibility (`wfs-techreport.tex`, line 103):
  `wfsObj`, `wfsListObj`, `IsFixedLenFeasible`, `IsWFSFeasibleList`, `wfsOptVal`.
- Iterative fixed-length algorithm (``):
  `fixedLenOptVal`, `iterAlgVal`, `iterAlgVal_eq_wfsOptVal`.
- Fixed-length MIP model (``, ``, ``,
  ``, ``, ``, ``,
  ``):
  `IsBinaryInt`, `IsFixedLenMIPFeasible`, `canonicalX`, `canonicalP`, `canonicalS`.
- Initial heuristic sequence (`wfs-techreport.tex`, line 237):
  `trivialHeuristicList`, `isWFSFeasibleList_trivialHeuristicList`.
- Rotational and symbol-exchange invariance of the objective (`wfs-techreport.tex`, line 272):
  `wfsObj_comp_cyclicShiftEquiv`, `wfsObj_comp_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_03024

/-! ### 1. WFS Objective, Feasibility, Trivial Heuristic, and Algorithm 1 -/

section WFSObjectiveAndAlgorithm

/-- Weighted fair sequences objective value `max_{a} w(a) D_a` for a fixed-length sequence
`S : Fin T' → α`. -/
noncomputable def wfsObj {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ} (S : Fin T' → α) : ℕ :=
  Finset.univ.sup (fun a ↦ w a * maxSymbolDist S a)

lemma wfsObj_def {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ} (S : Fin T' → α) :
    wfsObj w S = Finset.univ.sup (fun a ↦ w a * maxSymbolDist S a) := rfl

/-- Each symbol's weight-distance product `w a * maxSymbolDist S a` is bounded by `wfsObj w S`. -/
theorem mul_maxSymbolDist_le_wfsObj {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ}
    (S : Fin T' → α) (a : α) :
    w a * maxSymbolDist S a ≤ wfsObj w S :=
  Finset.le_sup (f := fun b ↦ w b * maxSymbolDist S b) (Finset.mem_univ a)

/-- `wfsObj w S ≤ z` if and only if `w a * maxSymbolDist S a ≤ z` for every symbol `a`. -/
theorem wfsObj_le_iff {α : Type*} [Fintype α] {w : α → ℕ} {T' : ℕ} {S : Fin T' → α} {z : ℕ} :
    wfsObj w S ≤ z ↔ ∀ a, w a * maxSymbolDist S a ≤ z := by simp [wfsObj_def]

/-- Rotational invariance of the WFS objective under cyclic shifts of sequence positions. -/
@[simp]
theorem wfsObj_comp_cyclicShiftEquiv {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ} (k : ℕ)
    (S : Fin T' → α) :
    wfsObj w (S ∘ cyclicShiftEquiv T' k) = wfsObj w S := by simp [wfsObj_def]

/-- Alphabet-bijection invariance of the WFS objective. -/
theorem wfsObj_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (w : β → ℕ) {T' : ℕ}
    (S : Fin T' → α) :
    wfsObj w (e ∘ S) = wfsObj (w ∘ e) S := by
  apply le_antisymm
  · rw [wfsObj_le_iff]; intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [maxSymbolDist_comp_equiv]
    exact mul_maxSymbolDist_le_wfsObj (w ∘ e) S a
  · rw [wfsObj_le_iff]; intro a
    simp only [Function.comp_apply, ← maxSymbolDist_comp_equiv e S a]
    exact mul_maxSymbolDist_le_wfsObj w (e ∘ S) (e a)

@[simp] lemma wfsObj_comp_cast {α : Type*} [Fintype α] (w : α → ℕ) {T₁ T₂ : ℕ} (h : T₁ = T₂)
    (S : Fin T₂ → α) :
    wfsObj w (S ∘ Fin.cast h) = wfsObj w S := by subst h; rfl

private lemma list_ofFn_get_eq_comp_cast {α : Type*} {T' : ℕ} (S : Fin T' → α) :
    (List.ofFn S).get = S ∘ Fin.cast (List.length_ofFn (f := S)) := by
  ext i
  simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
  congr 1

/-- Weighted fair sequences objective evaluated on a variable-length list `L : List α`. -/
noncomputable def wfsListObj {α : Type*} [Fintype α] (w : α → ℕ) (L : List α) : ℕ :=
  wfsObj w L.get

lemma wfsListObj_def {α : Type*} [Fintype α] (w : α → ℕ) (L : List α) :
    wfsListObj w L = wfsObj w L.get := rfl

@[simp] lemma wfsListObj_ofFn {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ} (S : Fin T' → α) :
    wfsListObj w (List.ofFn S) = wfsObj w S := by
  rw [wfsListObj_def, list_ofFn_get_eq_comp_cast, wfsObj_comp_cast]

/-- Feasibility of a fixed-length sequence `S : Fin T' → α` with respect to minimum frequency
demands `f : α → ℕ`: every symbol `a` occurs at least `f a` times in `S`. -/
def IsFixedLenFeasible {α : Type*} (f : α → ℕ) {T' : ℕ} (S : Fin T' → α) : Prop :=
  ∀ a, f a ≤ occCount S a

lemma isFixedLenFeasible_def {α : Type*} (f : α → ℕ) {T' : ℕ} (S : Fin T' → α) :
    IsFixedLenFeasible f S = ∀ a, f a ≤ occCount S a := rfl

@[simp, grind =] lemma isFixedLenFeasible_iff {α : Type*} {f : α → ℕ} {T' : ℕ} {S : Fin T' → α} :
    IsFixedLenFeasible f S ↔ ∀ a, f a ≤ occCount S a := Iff.rfl

/-- Any sequence satisfying minimum demands `f` has length at least `∑ a, f a`. -/
theorem sum_le_of_isFixedLenFeasible {α : Type*} [Fintype α] {f : α → ℕ} {T' : ℕ}
    {S : Fin T' → α} (h : IsFixedLenFeasible f S) : ∑ a, f a ≤ T' := by
  rw [← sum_occCount S]; exact Finset.sum_le_sum fun a _ ↦ h a

/-- Fixed-length feasibility is invariant under cyclic shifts of sequence positions. -/
@[grind =] theorem isFixedLenFeasible_comp_cyclicShiftEquiv {α : Type*} {f : α → ℕ} {T' : ℕ}
    (k : ℕ) {S : Fin T' → α} :
    IsFixedLenFeasible f (S ∘ cyclicShiftEquiv T' k) ↔ IsFixedLenFeasible f S := by simp

/-- Fixed-length feasibility is preserved under alphabet equivalences. -/
theorem isFixedLenFeasible_comp_equiv {α β : Type*} (e : α ≃ β) {f : β → ℕ} {T' : ℕ}
    {S : Fin T' → α} :
    IsFixedLenFeasible f (e ∘ S) ↔ IsFixedLenFeasible (f ∘ e) S := by
  refine ⟨fun h a ↦ by simpa [Function.comp_apply] using h (e a), fun h b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective b; simpa [Function.comp_apply] using h a

/-- Global WFS feasibility of a variable-length sequence `L : List α` under maximum length `T`
and minimum occurrence demands `f`. -/
def IsWFSFeasibleList {α : Type*} (f : α → ℕ) (T : ℕ) (L : List α) : Prop :=
  L.length ≤ T ∧ IsFixedLenFeasible f L.get

lemma isWFSFeasibleList_def {α : Type*} (f : α → ℕ) (T : ℕ) (L : List α) :
    IsWFSFeasibleList f T L = (L.length ≤ T ∧ IsFixedLenFeasible f L.get) := rfl

@[simp, grind =] lemma isWFSFeasibleList_iff {α : Type*} {f : α → ℕ} {T : ℕ} {L : List α} :
    IsWFSFeasibleList f T L ↔ L.length ≤ T ∧ IsFixedLenFeasible f L.get := Iff.rfl

/-- Any globally feasible WFS list `L` satisfies `∑ a, f a ≤ L.length`. -/
theorem sum_le_length_of_isWFSFeasibleList {α : Type*} [Fintype α] {f : α → ℕ} {T : ℕ}
    {L : List α} (h : IsWFSFeasibleList f T L) :
    ∑ a, f a ≤ L.length :=
  sum_le_of_isFixedLenFeasible h.2

/-- Occurrence count of `a` in `L.get` equals `L.count a` for decidable equality. -/
theorem occCount_get_eq_count {α : Type*} [DecidableEq α] (L : List α) (a : α) :
    occCount L.get a = L.count a := by
  have hsum : ∀ M : List α,
      occCount M.get a = ∑ t : Fin M.length, if M.get t = a then 1 else 0 := by
    intro M
    rw [occCount_def, occFinset_def]
    have hcf := Finset.card_filter (p := fun t : Fin M.length ↦ M.get t = a) Finset.univ
    convert hcf using 1
    congr
  rw [hsum]
  induction L with
  | nil => simp
  | cons x xs ih =>
    change (∑ t : Fin (xs.length + 1), if (x :: xs).get t = a then 1 else 0) =
      List.count a (x :: xs)
    rw [Fin.sum_univ_succ, List.count_cons, Nat.add_comm]
    have h0 : (if (x :: xs).get 0 = a then 1 else 0) = (if (x == a) = true then 1 else 0) := by
      by_cases hxa : x = a <;> simp [hxa]
    have hsucc : (∑ i : Fin xs.length, if (x :: xs).get i.succ = a then 1 else 0) =
        ∑ t : Fin xs.length, if xs.get t = a then 1 else 0 := rfl
    rw [h0, hsucc, ih]

/-- Initial block heuristic solution placing `f 0` copies of symbol `0`, followed by `f 1`
copies of symbol `1`, and so on through `Fin n`. -/
def trivialHeuristicList {n : ℕ} (f : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun i ↦ List.replicate (f i) i)

lemma trivialHeuristicList_def {n : ℕ} (f : Fin n → ℕ) :
    trivialHeuristicList f = (List.finRange n).flatMap (fun i ↦ List.replicate (f i) i) := rfl

/-- The length of `trivialHeuristicList f` equals the total minimum demand `∑ i, f i`. -/
@[simp]
theorem length_trivialHeuristicList {n : ℕ} (f : Fin n → ℕ) :
    (trivialHeuristicList f).length = ∑ i, f i := by
  simp [trivialHeuristicList_def, List.length_flatMap, Fin.sum_univ_def]

/-- Symbol `i` occurs exactly `f i` times in `trivialHeuristicList f`. -/
@[simp]
theorem occCount_get_trivialHeuristicList {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    occCount (trivialHeuristicList f).get i = f i := by
  rw [occCount_get_eq_count, trivialHeuristicList_def, List.count_flatMap]
  simp only [Function.comp_def]
  have hmap : List.map (fun j : Fin n ↦ List.count i (List.replicate (f j) j)) (List.finRange n) =
      List.map (fun j : Fin n ↦ if j = i then f j else 0) (List.finRange n) := by
    refine List.map_congr_left fun j _ ↦ ?_
    rw [List.count_replicate]; by_cases hji : j = i <;> simp [hji]
  rw [hmap, ← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ i]; simp

/-- Whenever `∑ i, f i ≤ T`, `trivialHeuristicList f` is a globally feasible WFS sequence. -/
theorem isWFSFeasibleList_trivialHeuristicList {n T : ℕ} (f : Fin n → ℕ) (hT : ∑ i, f i ≤ T) :
    IsWFSFeasibleList f T (trivialHeuristicList f) :=
  ⟨by simpa using hT, fun _ ↦ by simp⟩

/-- For any nonempty finite alphabet `α` and sequence length `T'` with `∑ a, f a ≤ T'`, there
exists a feasible fixed-length sequence `S : Fin T' → α`. -/
theorem exists_isFixedLenFeasible {α : Type*} [Fintype α] [Nonempty α] {f : α → ℕ} {T' : ℕ}
    (h : ∑ a, f a ≤ T') : ∃ S : Fin T' → α, IsFixedLenFeasible f S := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let L₁ : List α := (trivialHeuristicList (f ∘ e.symm)).map e.symm
  have hlen₁ : L₁.length = ∑ a, f a := by
    simp only [L₁, List.length_map, length_trivialHeuristicList, Function.comp_apply]
    exact Equiv.sum_comp e.symm f
  let L : List α := L₁ ++ List.replicate (T' - L₁.length) a₀
  have hlen : L.length = T' := by
    simp only [L, List.length_append, List.length_replicate, hlen₁]; omega
  refine ⟨L.get ∘ Fin.cast hlen.symm, fun a ↦ ?_⟩
  rw [occCount_comp_cast, occCount_get_eq_count]
  have hcount₁ : L₁.count a = f a := by
    have hinj : L₁.count a = (trivialHeuristicList (f ∘ e.symm)).count (e a) := by
      simpa [L₁] using List.count_map_of_injective (trivialHeuristicList (f ∘ e.symm)) e.symm
        e.symm.injective (e a)
    rw [hinj, ← occCount_get_eq_count, occCount_get_trivialHeuristicList,
      Function.comp_apply, Equiv.symm_apply_apply]
  simp only [L, List.count_append, hcount₁]; omega

/-- Optimal WFS objective value in `ℕ∞` among sequences of exact fixed length `T'` (`⊤` if no
fixed-length feasible sequence exists). -/
noncomputable def fixedLenOptVal {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) : ℕ∞ :=
  sInf ((fun S : Fin T' → α ↦ (wfsObj w S : ℕ∞)) '' {S | IsFixedLenFeasible f S})

lemma fixedLenOptVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) :
    fixedLenOptVal w f T' =
      sInf ((fun S : Fin T' → α ↦ (wfsObj w S : ℕ∞)) '' {S | IsFixedLenFeasible f S}) := rfl

/-- Global optimal WFS objective value in `ℕ∞` among variable-length sequences of length at most
`T` (`⊤` if `T < ∑ a, f a`). -/
noncomputable def wfsOptVal {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) : ℕ∞ :=
  sInf ((fun L : List α ↦ (wfsListObj w L : ℕ∞)) '' {L | IsWFSFeasibleList f T L})

lemma wfsOptVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) :
    wfsOptVal w f T =
      sInf ((fun L : List α ↦ (wfsListObj w L : ℕ∞)) '' {L | IsWFSFeasibleList f T L}) := rfl

/-- Output value in `ℕ∞` of the iterative fixed-length algorithm over `∑ a, f a ≤ T' ≤ T`. -/
noncomputable def iterAlgVal {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) : ℕ∞ :=
  (Finset.Icc (∑ a, f a) T).inf (fixedLenOptVal w f)

lemma iterAlgVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) :
    iterAlgVal w f T = (Finset.Icc (∑ a, f a) T).inf (fixedLenOptVal w f) := rfl

private lemma isWFSFeasibleList_ofFn {α : Type*} {f : α → ℕ} {T T' : ℕ} (hT : T' ≤ T)
    {S : Fin T' → α} (hS : IsFixedLenFeasible f S) :
    IsWFSFeasibleList f T (List.ofFn S) := by
  refine ⟨(List.length_ofFn (f := S)).trans_le hT, fun a ↦ ?_⟩
  rw [list_ofFn_get_eq_comp_cast, occCount_comp_cast]
  exact hS a

/-- Exactness of the iterative fixed-length decomposition: minimizing `fixedLenOptVal w f T'`
over `T' ∈ [∑ a, f a, T]` yields the global optimum `wfsOptVal w f T`. -/
theorem iterAlgVal_eq_wfsOptVal {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) :
    iterAlgVal w f T = wfsOptVal w f T := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨L, hL, rfl⟩
    have hmem : L.length ∈ Finset.Icc (∑ a, f a) T :=
      Finset.mem_Icc.mpr ⟨sum_le_length_of_isWFSFeasibleList hL, hL.1⟩
    exact le_trans (Finset.inf_le hmem) (sInf_le ⟨L.get, hL.2, rfl⟩)
  · by_cases hne : (Finset.Icc (∑ a, f a) T).Nonempty
    · obtain ⟨T', hT', hinf⟩ := Finset.exists_mem_eq_inf (Finset.Icc (∑ a, f a) T) hne
        (fixedLenOptVal w f)
      rw [iterAlgVal, hinf]
      refine le_sInf ?_
      rintro _ ⟨S, hS, rfl⟩
      dsimp only
      rw [← wfsListObj_ofFn]
      exact sInf_le ⟨List.ofFn S, isWFSFeasibleList_ofFn (Finset.mem_Icc.mp hT').2 hS, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [iterAlgVal, hne, Finset.inf_empty]
      exact le_top

/-- When `T' < ∑ a, f a`, no sequence of length `T'` is feasible, so `fixedLenOptVal` is `⊤`. -/
theorem fixedLenOptVal_eq_top_of_lt {α : Type*} [Fintype α] (w f : α → ℕ) {T' : ℕ}
    (h : T' < ∑ a, f a) :
    fixedLenOptVal w f T' = ⊤ := by
  have hempty : {S : Fin T' → α | IsFixedLenFeasible f S} = ∅ := by
    ext S
    refine ⟨fun hS ↦ False.elim (not_le_of_gt h (sum_le_of_isFixedLenFeasible hS)), False.elim⟩
  rw [fixedLenOptVal, hempty, Set.image_empty, sInf_empty]

/-- Whenever `α` is nonempty and `∑ a, f a ≤ T'`, there exists a feasible sequence of length
`T'` attaining `fixedLenOptVal w f T'`. -/
theorem exists_eq_fixedLenOptVal {α : Type*} [Fintype α] [Nonempty α] (w f : α → ℕ) {T' : ℕ}
    (h : ∑ a, f a ≤ T') :
    ∃ S : Fin T' → α, IsFixedLenFeasible f S ∧ (wfsObj w S : ℕ∞) = fixedLenOptVal w f T' := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Fin T' → α, IsFixedLenFeasible f S ∧ wfsObj w S = n := by
    obtain ⟨S₀, hS₀⟩ := exists_isFixedLenFeasible (T' := T') h
    exact ⟨wfsObj w S₀, S₀, hS₀, rfl⟩
  obtain ⟨S, hS, hSn⟩ := Nat.find_spec hex
  refine ⟨S, hS, le_antisymm ?_ (sInf_le ⟨S, hS, rfl⟩)⟩
  refine le_sInf ?_
  rintro _ ⟨S', hS', rfl⟩
  dsimp only
  rw [hSn]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' hex ⟨S', hS', rfl⟩)

/-- Whenever `α` is nonempty and `∑ a, f a ≤ T`, there exists a globally feasible list of length
at most `T` attaining `wfsOptVal w f T`. -/
theorem exists_eq_wfsOptVal {α : Type*} [Fintype α] [Nonempty α] (w f : α → ℕ) {T : ℕ}
    (h : ∑ a, f a ≤ T) :
    ∃ L : List α, IsWFSFeasibleList f T L ∧ (wfsListObj w L : ℕ∞) = wfsOptVal w f T := by
  have hne : (Finset.Icc (∑ a, f a) T).Nonempty := ⟨∑ a, f a, Finset.mem_Icc.mpr ⟨le_refl _, h⟩⟩
  obtain ⟨T', hT', hinf⟩ := Finset.exists_mem_eq_inf (Finset.Icc (∑ a, f a) T) hne
    (fixedLenOptVal w f)
  obtain ⟨S, hS, hSopt⟩ := exists_eq_fixedLenOptVal w f (Finset.mem_Icc.mp hT').1
  refine ⟨List.ofFn S, isWFSFeasibleList_ofFn (Finset.mem_Icc.mp hT').2 hS, ?_⟩
  rw [wfsListObj_ofFn, hSopt, ← hinf]
  exact iterAlgVal_eq_wfsOptVal w f T

end WFSObjectiveAndAlgorithm

/-! ### 2. Fixed-Length MIP Carrier and Canonical Sequence Witness -/

section FixedLenMIP

/-- Predicate asserting that an integer variable `v : ℤ` takes a binary `{0, 1}` value. -/
def IsBinaryInt (v : ℤ) : Prop := v = 0 ∨ v = 1

lemma isBinaryInt_def (v : ℤ) : IsBinaryInt v = (v = 0 ∨ v = 1) := rfl

@[simp, grind =]
lemma isBinaryInt_iff {v : ℤ} : IsBinaryInt v ↔ v = 0 ∨ v = 1 := Iff.rfl

lemma isBinaryInt_zero : IsBinaryInt 0 := Or.inl rfl

lemma isBinaryInt_one : IsBinaryInt 1 := Or.inr rfl

lemma IsBinaryInt.nonneg {v : ℤ} (h : IsBinaryInt v) : 0 ≤ v := by rcases h with rfl | rfl <;> omega

lemma IsBinaryInt.le_one {v : ℤ} (h : IsBinaryInt v) : v ≤ 1 := by rcases h with rfl | rfl <;> omega

lemma IsBinaryInt.eq_one_of_pos {v : ℤ} (h : IsBinaryInt v) (hv : 0 < v) : v = 1 := by
  rcases h with rfl | rfl <;> omega

lemma IsBinaryInt.eq_zero_of_ne_one {v : ℤ} (h : IsBinaryInt v) (hv : v ≠ 1) : v = 0 := by
  rcases h with rfl | rfl <;> omega

/-- Feasibility of a mixed-integer assignment `(x, p, s, θ)` for the fixed-length WFS MIP model
of cycle length `T'`, weights `w`, and minimum occurrence demands `f`. -/
def IsFixedLenMIPFeasible {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ)
    (x : α → Fin T' → ℤ) (p s : α → Fin T' → Fin T' → ℤ) (θ : ℤ) : Prop :=
  (∀ i, (f i : ℤ) ≤ ∑ t : Fin T', x i t) ∧
  (∀ t : Fin T', ∑ i : α, x i t = 1) ∧
  (∀ i (t : Fin T'), x i t - ∑ t' : Fin T', p i t t' = 0) ∧
  (∀ i (t : Fin T'), x i t - ∑ t' : Fin T', s i t t' = 0) ∧
  (∀ i (t t' : Fin T'), s i t t' - p i t' t = 0) ∧
  (∀ t : Fin T',
    0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t') ∧
  (∀ t : Fin T',
    0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t') ∧
  (∀ i t, IsBinaryInt (x i t)) ∧
  (∀ i t t', IsBinaryInt (p i t t')) ∧
  (∀ i t t', IsBinaryInt (s i t t'))

lemma isFixedLenMIPFeasible_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ)
    (x : α → Fin T' → ℤ) (p s : α → Fin T' → Fin T' → ℤ) (θ : ℤ) :
    IsFixedLenMIPFeasible w f T' x p s θ =
      ((∀ i, (f i : ℤ) ≤ ∑ t : Fin T', x i t) ∧ (∀ t : Fin T', ∑ i : α, x i t = 1) ∧
      (∀ i (t : Fin T'), x i t - ∑ t' : Fin T', p i t t' = 0) ∧
      (∀ i (t : Fin T'), x i t - ∑ t' : Fin T', s i t t' = 0) ∧
      (∀ i (t t' : Fin T'), s i t t' - p i t' t = 0) ∧
      (∀ t : Fin T',
        0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t') ∧
      (∀ t : Fin T',
        0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t') ∧
      (∀ i t, IsBinaryInt (x i t)) ∧ (∀ i t t', IsBinaryInt (p i t t')) ∧
      (∀ i t t', IsBinaryInt (s i t t'))) := rfl

section MIPProjections

variable {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
  {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}

lemma isFixedLenMIPFeasible_iff :
    IsFixedLenMIPFeasible w f T' x p s θ ↔
      (∀ i, (f i : ℤ) ≤ ∑ t : Fin T', x i t) ∧ (∀ t : Fin T', ∑ i : α, x i t = 1) ∧
      (∀ i (t : Fin T'), x i t - ∑ t' : Fin T', p i t t' = 0) ∧
      (∀ i (t : Fin T'), x i t - ∑ t' : Fin T', s i t t' = 0) ∧
      (∀ i (t t' : Fin T'), s i t t' - p i t' t = 0) ∧
      (∀ t : Fin T',
        0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t') ∧
      (∀ t : Fin T',
        0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t') ∧
      (∀ i t, IsBinaryInt (x i t)) ∧ (∀ i t t', IsBinaryInt (p i t t')) ∧
      (∀ i t t', IsBinaryInt (s i t t')) := Iff.rfl

/-- Constructor assembling `IsFixedLenMIPFeasible` from the seven constraint families and three
binary-variable conditions. -/
theorem IsFixedLenMIPFeasible.mk'
    (hchosenmin : ∀ i, (f i : ℤ) ≤ ∑ t : Fin T', x i t)
    (hposition : ∀ t : Fin T', ∑ i : α, x i t = 1)
    (hpred : ∀ i (t : Fin T'), x i t - ∑ t' : Fin T', p i t t' = 0)
    (hsucc : ∀ i (t : Fin T'), x i t - ∑ t' : Fin T', s i t t' = 0)
    (hpredsuc : ∀ i (t t' : Fin T'), s i t t' - p i t' t = 0)
    (hobjpred : ∀ t : Fin T',
      0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t')
    (hobjsucc : ∀ t : Fin T',
      0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t')
    (hbinx : ∀ i t, IsBinaryInt (x i t))
    (hbinp : ∀ i t t', IsBinaryInt (p i t t'))
    (hbins : ∀ i t t', IsBinaryInt (s i t t')) :
    IsFixedLenMIPFeasible w f T' x p s θ :=
  ⟨hchosenmin, hposition, hpred, hsucc, hpredsuc, hobjpred, hobjsucc, hbinx, hbinp, hbins⟩

lemma IsFixedLenMIPFeasible.chosenmin (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α) :
    (f i : ℤ) ≤ ∑ t : Fin T', x i t := h.1 i

lemma IsFixedLenMIPFeasible.position (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    ∑ i : α, x i t = 1 := h.2.1 t

lemma IsFixedLenMIPFeasible.pred_eq (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t : Fin T') : x i t - ∑ t' : Fin T', p i t t' = 0 := h.2.2.1 i t

lemma IsFixedLenMIPFeasible.sum_p (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t : Fin T') : ∑ t' : Fin T', p i t t' = x i t := by have hp := h.pred_eq i t; omega

lemma IsFixedLenMIPFeasible.succ_eq (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t : Fin T') : x i t - ∑ t' : Fin T', s i t t' = 0 := h.2.2.2.1 i t

lemma IsFixedLenMIPFeasible.sum_s (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t : Fin T') : ∑ t' : Fin T', s i t t' = x i t := by have hs := h.succ_eq i t; omega

lemma IsFixedLenMIPFeasible.predsuc_eq (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t t' : Fin T') : s i t t' - p i t' t = 0 := h.2.2.2.2.1 i t t'

lemma IsFixedLenMIPFeasible.s_eq_p (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t t' : Fin T') : s i t t' = p i t' t := by have hps := h.predsuc_eq i t t'; omega

lemma IsFixedLenMIPFeasible.objpred (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t' :=
  h.2.2.2.2.2.1 t

lemma IsFixedLenMIPFeasible.sum_objpred_le (h : IsFixedLenMIPFeasible w f T' x p s θ)
    (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t' ≤ θ := by
  have hop := h.objpred t; omega

lemma IsFixedLenMIPFeasible.objsucc (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    0 ≤ θ - ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t' :=
  h.2.2.2.2.2.2.1 t

lemma IsFixedLenMIPFeasible.sum_objsucc_le (h : IsFixedLenMIPFeasible w f T' x p s θ)
    (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t' ≤ θ := by
  have hos := h.objsucc t; omega

lemma IsFixedLenMIPFeasible.binary_x (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t : Fin T') : IsBinaryInt (x i t) := h.2.2.2.2.2.2.2.1 i t

lemma IsFixedLenMIPFeasible.binary_p (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t t' : Fin T') : IsBinaryInt (p i t t') := h.2.2.2.2.2.2.2.2.1 i t t'

lemma IsFixedLenMIPFeasible.binary_s (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α)
    (t t' : Fin T') : IsBinaryInt (s i t t') := h.2.2.2.2.2.2.2.2.2 i t t'

end MIPProjections

/-- Canonical binary position-assignment variables `x_i^t ∈ {0, 1}` associated with a sequence
`S : Fin T' → α`, equal to `1` if `S t = i` and `0` otherwise. -/
noncomputable def canonicalX {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t : Fin T') : ℤ :=
  @ite _ (S t = i) (Classical.propDecidable _) 1 0

lemma canonicalX_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t : Fin T') :
    canonicalX S i t = @ite _ (S t = i) (Classical.propDecidable _) 1 0 := rfl

@[simp] lemma canonicalX_of_eq {T' : ℕ} {α : Type*} {S : Fin T' → α} {i : α} {t : Fin T'}
    (h : S t = i) : canonicalX S i t = 1 := by simp [canonicalX_def, h]

@[simp] lemma canonicalX_of_ne {T' : ℕ} {α : Type*} {S : Fin T' → α} {i : α} {t : Fin T'}
    (h : S t ≠ i) : canonicalX S i t = 0 := by simp [canonicalX_def, h]

/-- Canonical position variable `canonicalX S i t` takes values in `{0, 1}`. -/
theorem isBinaryInt_canonicalX {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t : Fin T') :
    IsBinaryInt (canonicalX S i t) := by by_cases h : S t = i <;> simp [h]

/-- Summing `canonicalX S i t` over all positions `t` equals `(occCount S i : ℤ)`. -/
@[simp] theorem sum_canonicalX_time {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) :
    ∑ t : Fin T', canonicalX S i t = (occCount S i : ℤ) := by
  classical
  have hsum : ∑ t : Fin T', canonicalX S i t =
      ∑ t : Fin T', (if t ∈ occFinset S i then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases h : S t = i <;> simp [h]
  rw [hsum, Finset.sum_boole, occCount_def]; simp only [Nat.cast_inj]; congr 1; ext t; simp

/-- Summing `canonicalX S i t` over all symbols `i` at a fixed position `t` equals `1`. -/
@[simp] theorem sum_canonicalX_sym {T' : ℕ} {α : Type*} [Fintype α] (S : Fin T' → α)
    (t : Fin T') : ∑ i : α, canonicalX S i t = 1 := by
  rw [Finset.sum_eq_single (S t)]
  · simp
  · intro b _ hb; exact canonicalX_of_ne hb.symm
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Canonical binary predecessor-indicator variables `p_i^{t,t'} ∈ {0, 1}` associated with
`S : Fin T' → α`, equal to `1` when `S t = i` and `circPred S t = t'`, and `0` otherwise. -/
noncomputable def canonicalP {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α)
    (t t' : Fin T') : ℤ :=
  @ite _ (S t = i ∧ circPred S t = t') (Classical.propDecidable _) 1 0

lemma canonicalP_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t t' : Fin T') :
    canonicalP S i t t' =
      @ite _ (S t = i ∧ circPred S t = t') (Classical.propDecidable _) 1 0 := rfl

@[simp] lemma canonicalP_of_eq {T' : ℕ} {α : Type*} {S : Fin T' → α} {i : α} {t t' : Fin T'}
    (h : S t = i ∧ circPred S t = t') : canonicalP S i t t' = 1 := by simp [canonicalP_def, h]

@[simp] lemma canonicalP_of_not {T' : ℕ} {α : Type*} {S : Fin T' → α} {i : α} {t t' : Fin T'}
    (h : ¬ (S t = i ∧ circPred S t = t')) : canonicalP S i t t' = 0 := by simp [canonicalP_def, h]

/-- Canonical predecessor variable `canonicalP S i t t'` takes values in `{0, 1}`. -/
theorem isBinaryInt_canonicalP {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t t' : Fin T') :
    IsBinaryInt (canonicalP S i t t') := by
  by_cases h : S t = i ∧ circPred S t = t' <;> simp [h]

@[simp] lemma sum_canonicalP_right {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t : Fin T') :
    ∑ t' : Fin T', canonicalP S i t t' = canonicalX S i t := by
  by_cases hi : S t = i
  · rw [canonicalX_of_eq hi, Finset.sum_eq_single (circPred S t)]
    · simp [hi]
    · intro b _ hb; exact canonicalP_of_not fun h ↦ hb h.2.symm
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [canonicalX_of_ne hi]
    exact Finset.sum_eq_zero fun t' _ ↦ canonicalP_of_not fun h ↦ hi h.1

/-- Canonical binary successor-indicator variables `s_i^{t,t'} ∈ {0, 1}` associated with
`S : Fin T' → α`, equal to `1` when `S t = i` and `circSucc S t = t'`, and `0` otherwise. -/
noncomputable def canonicalS {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α)
    (t t' : Fin T') : ℤ :=
  @ite _ (S t = i ∧ circSucc S t = t') (Classical.propDecidable _) 1 0

lemma canonicalS_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t t' : Fin T') :
    canonicalS S i t t' =
      @ite _ (S t = i ∧ circSucc S t = t') (Classical.propDecidable _) 1 0 := rfl

@[simp] lemma canonicalS_of_eq {T' : ℕ} {α : Type*} {S : Fin T' → α} {i : α} {t t' : Fin T'}
    (h : S t = i ∧ circSucc S t = t') : canonicalS S i t t' = 1 := by simp [canonicalS_def, h]

@[simp] lemma canonicalS_of_not {T' : ℕ} {α : Type*} {S : Fin T' → α} {i : α} {t t' : Fin T'}
    (h : ¬ (S t = i ∧ circSucc S t = t')) : canonicalS S i t t' = 0 := by simp [canonicalS_def, h]

/-- Canonical successor variable `canonicalS S i t t'` takes values in `{0, 1}`. -/
theorem isBinaryInt_canonicalS {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t t' : Fin T') :
    IsBinaryInt (canonicalS S i t t') := by
  by_cases h : S t = i ∧ circSucc S t = t' <;> simp [h]

@[simp] lemma sum_canonicalS_right {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α) (t : Fin T') :
    ∑ t' : Fin T', canonicalS S i t t' = canonicalX S i t := by
  by_cases hi : S t = i
  · rw [canonicalX_of_eq hi, Finset.sum_eq_single (circSucc S t)]
    · simp [hi]
    · intro b _ hb; exact canonicalS_of_not fun h ↦ hb h.2.symm
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · rw [canonicalX_of_ne hi]
    exact Finset.sum_eq_zero fun t' _ ↦ canonicalS_of_not fun h ↦ hi h.1

/-- Duality between canonical successor and predecessor variables: `s_i^{t,t'} = p_i^{t',t}`. -/
theorem canonicalS_eq_canonicalP {T' : ℕ} {α : Type*} (S : Fin T' → α) (i : α)
    (t t' : Fin T') :
    canonicalS S i t t' = canonicalP S i t' t := by
  have hiff : (S t = i ∧ circSucc S t = t') ↔ (S t' = i ∧ circPred S t' = t) := by
    constructor
    · rintro ⟨hi, rfl⟩
      exact ⟨by rw [apply_circSucc S t, hi], circPred_circSucc S t⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨by rw [apply_circPred S t', hi], circSucc_circPred S t'⟩
  by_cases h : S t = i ∧ circSucc S t = t'
  · rw [canonicalS_of_eq h, canonicalP_of_eq (hiff.mp h)]
  · rw [canonicalS_of_not h, canonicalP_of_not (fun hp ↦ h (hiff.mpr hp))]

end FixedLenMIP

end Papers.arxiv_2108_03024
