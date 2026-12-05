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

public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Sparse Crossbar Concentrators and Crosspoint Bounds

This module formalizes Section 2 (`\label{section:concentrators}`) of Cem M. Unsal and
A. Yavuz Oruc, *Faster Quantum Concentration via Grover's Search* (`arXiv:2103.09818`).

## Main definitions

- `Papers.arxiv_2103_09818.Crossbar`: a bipartite sparse crossbar with `n` inputs and `m`
  outputs, together with its canonical `SimpleGraph (Fin n ⊕ Fin m)` (`Crossbar.toSimpleGraph`).
- `Papers.arxiv_2103_09818.Crossbar.IsValidMatching`: a matching of a subset `S` of inputs
  to distinct outputs along crosspoints of `C` (bridged to `SimpleGraph.Subgraph.IsMatching`).
- `Papers.arxiv_2103_09818.Crossbar.IsConcentrator`, `IsFullConcentrator`,
  `IsBoundedConcentrator`: `(n, m, c)`-, full-capacity `(n, m)`-, and bounded-capacity
  concentrators.
- `Papers.arxiv_2103_09818.fullFSCrossbar`: the full-capacity fat-and-slim `(n, m)`-crossbar
  (Figure 1, Oruc–Huang 1996).
- `Papers.arxiv_2103_09818.boundedFSCrossbar`: the bounded-capacity fat-and-slim crossbar
  with fat-section width `q` and capacity `c = ⌊m / q⌋` (Figure 2, Section 2).
- `Papers.arxiv_2103_09818.regularFSCrossbar`: the regular fat-and-slim `(p * m, m)`-crossbar
  for `p ∣ m` (Figure 3, Guo–Oruc 1998).

## Main results

- `Papers.arxiv_2103_09818.Crossbar.IsConcentrator.crosspointCount_ge`: the Oruc–Huang
  crosspoint lower bound `⌊(n - c + 1) * m / (m - c + 1)⌋ ≤ C.crosspointCount`.
- `Papers.arxiv_2103_09818.Crossbar.IsFullConcentrator.crosspointCount_ge`: the full-capacity
  lower bound `(n - m + 1) * m ≤ C.crosspointCount`.
- `Papers.arxiv_2103_09818.fullFSCrossbar_crosspointCount`: exact crosspoint count
  `(n - m + 1) * m` (matching the lower bound).
- `Papers.arxiv_2103_09818.boundedFSCrossbar_crosspointCount` and
  `boundedFSCrossbar_crosspointCount_le_two_mul_lowerBound`: exact crosspoint count and
  factor-of-two optimality against the Oruc–Huang lower bound.
- `Papers.arxiv_2103_09818.regularFSCrossbar_output_degree`,
  `regularFSCrossbar_input_degree`, and `regularFSCrossbar_crosspointCount`: exact input/output
  degrees and minimal crosspoint count `(p * m - m + 1) * m`.
- `Papers.arxiv_2103_09818.fig2_not_isConcentrator_four`: sharpness of the revised capacity
  `c = 3` for the `(9, 7, 2)` crossbar of Figure 2.
-/

public section

namespace Papers.arxiv_2103_09818

open Finset

/-! ### Active input sets from bit-arrays -/

/-- The finite set of active input indices marked `true` (`1`) in an `n`-bit input array `x`. -/
@[expose] def activeInputs {n : ℕ} (x : Cslib.BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

@[simp] theorem mem_activeInputs {n : ℕ} (x : Cslib.BitString n) (i : Fin n) :
    i ∈ activeInputs x ↔ x i = true := by
  simp [activeInputs]

/-- The cardinality of `activeInputs x` equals the Hamming weight `Cslib.BitString.weight x`. -/
theorem card_activeInputs {n : ℕ} (x : Cslib.BitString n) :
    (activeInputs x).card = Cslib.BitString.weight x := by
  rw [activeInputs, Cslib.BitString.weight_eq_card_subtype, Fintype.card_subtype]

/-! ### Sparse crossbar graphs and concentrators -/

/-- A bipartite sparse crossbar with `n` inputs (`Fin n`) and `m` outputs (`Fin m`), specified
by its set of crosspoint pairs `edgeSet : Set (Fin n × Fin m)`. -/
@[ext] structure Crossbar (n m : ℕ) where
  /-- The set of crosspoint pairs `(i, j)` connecting input `i` to output `j`. -/
  edgeSet : Set (Fin n × Fin m)

namespace Crossbar

variable {n m : ℕ}

/-- `C.adj i j` holds iff input `i` is connected by a crosspoint (edge) to output `j`. -/
@[expose] def adj (C : Crossbar n m) (i : Fin n) (j : Fin m) : Prop :=
  (i, j) ∈ C.edgeSet

/-- The canonical bipartite `SimpleGraph (Fin n ⊕ Fin m)` underlying a sparse crossbar `C`,
with edges between `Sum.inl i` (inputs) and `Sum.inr j` (outputs). -/
def toSimpleGraph (C : Crossbar n m) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj u v := match u, v with
    | .inl i, .inr j => C.adj i j
    | .inr j, .inl i => C.adj i j
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp] theorem toSimpleGraph_adj_inl_inr (C : Crossbar n m) (i : Fin n) (j : Fin m) :
    C.toSimpleGraph.Adj (.inl i) (.inr j) ↔ C.adj i j := Iff.rfl

@[simp] theorem toSimpleGraph_adj_inr_inl (C : Crossbar n m) (j : Fin m) (i : Fin n) :
    C.toSimpleGraph.Adj (.inr j) (.inl i) ↔ C.adj i j := Iff.rfl

/-- `C.toSimpleGraph` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_toSimpleGraph (C : Crossbar n m) :
    C.toSimpleGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    cases h
  mem_of_adj := by
    rintro (i | j) (i' | j') h
    · exact False.elim h
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim h

/-- The set of crosspoints (input-output pairs connected by an edge) of `C`. -/
noncomputable def crosspoints (C : Crossbar n m) : Finset (Fin n × Fin m) := by
  classical
  exact Finset.univ.filter fun p ↦ C.adj p.1 p.2

theorem mem_crosspoints (C : Crossbar n m) (p : Fin n × Fin m) :
    p ∈ C.crosspoints ↔ C.adj p.1 p.2 := by
  classical
  simp [crosspoints]

/-- The total number of crosspoints (edges) of a sparse crossbar `C`. -/
noncomputable def crosspointCount (C : Crossbar n m) : ℕ :=
  C.crosspoints.card

/-- The set of outputs adjacent to input `i` in `C`. -/
noncomputable def inputNeighbors (C : Crossbar n m) (i : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j ↦ C.adj i j

theorem mem_inputNeighbors (C : Crossbar n m) (i : Fin n) (j : Fin m) :
    j ∈ C.inputNeighbors i ↔ C.adj i j := by
  classical
  simp [inputNeighbors]

/-- The set of inputs adjacent to output `j` in `C`. -/
noncomputable def outputNeighbors (C : Crossbar n m) (j : Fin m) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ C.adj i j

theorem mem_outputNeighbors (C : Crossbar n m) (j : Fin m) (i : Fin n) :
    i ∈ C.outputNeighbors j ↔ C.adj i j := by
  classical
  simp [outputNeighbors]

/-- Double counting: the total number of crosspoints equals the sum of input out-degrees. -/
theorem crosspointCount_eq_sum_input_deg (C : Crossbar n m) :
    C.crosspointCount = ∑ i : Fin n, (C.inputNeighbors i).card := by
  classical
  have hbij :
      C.crosspoints.card =
        (Finset.univ.biUnion fun i : Fin n ↦
          (C.inputNeighbors i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card := by
    congr 1
    ext ⟨i, j⟩
    simp only [mem_crosspoints, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      mem_inputNeighbors]
    constructor
    · intro h; exact ⟨i, j, h, rfl⟩
    · rintro ⟨a, b, h, heq⟩
      have h1 : a = i := (Prod.mk.inj heq).1
      have h2 : b = j := (Prod.mk.inj heq).2
      subst h1; subst h2; exact h
  rw [crosspointCount, hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_map]
  · intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨j₁, _, rfl⟩
    rcases hp₂ with ⟨j₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Double counting: the total number of crosspoints equals the sum of output in-degrees. -/
theorem crosspointCount_eq_sum_output_deg (C : Crossbar n m) :
    C.crosspointCount = ∑ j : Fin m, (C.outputNeighbors j).card := by
  classical
  have hbij :
      C.crosspoints.card =
        (Finset.univ.biUnion fun j : Fin m ↦
          (C.outputNeighbors j).map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := by
    congr 1
    ext ⟨i, j⟩
    simp only [mem_crosspoints, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      mem_outputNeighbors]
    constructor
    · intro h; exact ⟨j, i, h, rfl⟩
    · rintro ⟨a, b, h, heq⟩
      have h1 : b = i := (Prod.mk.inj heq).1
      have h2 : a = j := (Prod.mk.inj heq).2
      subst h1; subst h2; exact h
  rw [crosspointCount, hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map]
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [Finset.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, _, rfl⟩
    rcases hp₂ with ⟨i₂, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm

/-- A set of input-output pairs `M` is a valid matching for active input subset `S` in crossbar
`C` if every pair is a crosspoint of `C`, the inputs covered by `M` are exactly `S`, and `M`
is one-to-one on both inputs and outputs. -/
structure IsValidMatching (C : Crossbar n m) (S : Finset (Fin n))
    (M : Finset (Fin n × Fin m)) : Prop where
  /-- Every matched pair is an edge (crosspoint) of `C`. -/
  adj_of_mem : ∀ p ∈ M, C.adj p.1 p.2
  /-- The matched inputs are precisely `S`. -/
  inputs_eq : M.image Prod.fst = S
  /-- Each input is matched to at most one output. -/
  inj_fst : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q
  /-- Each output is matched to at most one input. -/
  inj_snd : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q

theorem IsValidMatching.card_eq {C : Crossbar n m} {S : Finset (Fin n)}
    {M : Finset (Fin n × Fin m)} (hM : C.IsValidMatching S M) :
    M.card = S.card := by
  rw [← hM.inputs_eq, Finset.card_image_of_injOn]
  intro p hp q hq h
  exact hM.inj_fst p hp q hq h

theorem IsValidMatching.card_outputs_eq {C : Crossbar n m} {S : Finset (Fin n)}
    {M : Finset (Fin n × Fin m)} (hM : C.IsValidMatching S M) :
    (M.image Prod.snd).card = S.card := by
  rw [Finset.card_image_of_injOn, hM.card_eq]
  intro p hp q hq h
  exact hM.inj_snd p hp q hq h

/-- Restricting a valid matching for `S'` to a subset `S ⊆ S'` yields a valid matching for `S`. -/
theorem IsValidMatching.restrict {C : Crossbar n m} {S S' : Finset (Fin n)}
    {M : Finset (Fin n × Fin m)} (hM : C.IsValidMatching S' M) (hsub : S ⊆ S') :
    C.IsValidMatching S (M.filter fun p ↦ p.1 ∈ S) where
  adj_of_mem p hp := hM.adj_of_mem p (Finset.mem_filter.mp hp).1
  inputs_eq := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨_, hpS⟩, rfl⟩
      exact hpS
    · intro hi
      have hi' : i ∈ M.image Prod.fst := hM.inputs_eq.symm ▸ hsub hi
      rcases Finset.mem_image.mp hi' with ⟨p, hpM, rfl⟩
      exact ⟨p, ⟨hpM, hi⟩, rfl⟩
  inj_fst p hp q hq := hM.inj_fst p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
  inj_snd p hp q hq := hM.inj_snd p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1

/-- Any valid matching `M` for `S` in `C` induces a Mathlib `SimpleGraph.Subgraph.IsMatching`
in `C.toSimpleGraph` whose vertex set is `Sum.inl '' S ∪ Sum.inr '' (M.image Prod.snd)`. -/
theorem IsValidMatching.exists_subgraph_isMatching {C : Crossbar n m} {S : Finset (Fin n)}
    {M : Finset (Fin n × Fin m)} (hM : C.IsValidMatching S M) :
    ∃ H : C.toSimpleGraph.Subgraph,
      H.verts = (Sum.inl '' (S : Set (Fin n))) ∪ (Sum.inr '' (M.image Prod.snd : Set (Fin m))) ∧
      H.IsMatching := by
  classical
  let s : Set (Fin n ⊕ Fin m) := Sum.inl '' (S : Set (Fin n))
  let t : Set (Fin n ⊕ Fin m) := Sum.inr '' (M.image Prod.snd : Set (Fin m))
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    cases h
  have hex_out : ∀ i ∈ S, ∃ j : Fin m, (i, j) ∈ M := by
    intro i hi
    have hi' : i ∈ M.image Prod.fst := hM.inputs_eq.symm ▸ hi
    rcases Finset.mem_image.mp hi' with ⟨⟨i', j⟩, hpM, rfl⟩
    exact ⟨j, hpM⟩
  have hex_in : ∀ j ∈ M.image Prod.snd, ∃ i : Fin n, (i, j) ∈ M := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨i, j'⟩, hpM, rfl⟩
    exact ⟨i, hpM⟩
  let toFun : s → t := fun u ↦
    let i := u.2.choose
    let hi : i ∈ S := u.2.choose_spec.1
    let j := (hex_out i hi).choose
    ⟨Sum.inr j, ⟨j, Finset.mem_image.mpr ⟨(i, j), (hex_out i hi).choose_spec, rfl⟩, rfl⟩⟩
  let invFun : t → s := fun v ↦
    let j := v.2.choose
    let hj : j ∈ M.image Prod.snd := v.2.choose_spec.1
    let i := (hex_in j hj).choose
    let hpM : (i, j) ∈ M := (hex_in j hj).choose_spec
    have hi : i ∈ S := hM.inputs_eq ▸ Finset.mem_image.mpr ⟨(i, j), hpM, rfl⟩
    ⟨Sum.inl i, ⟨i, hi, rfl⟩⟩
  let e : s ≃ t :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ by
        apply Subtype.ext
        let i := u.2.choose
        have hi : i ∈ S := u.2.choose_spec.1
        have hu : Sum.inl i = u.1 := u.2.choose_spec.2
        let j := (hex_out i hi).choose
        have hij : (i, j) ∈ M := (hex_out i hi).choose_spec
        have h1 : (toFun u).2.choose = j := Sum.inr.inj (toFun u).2.choose_spec.2
        have hpM' := (hex_in (toFun u).2.choose (toFun u).2.choose_spec.1).choose_spec
        have hpM : ((hex_in (toFun u).2.choose (toFun u).2.choose_spec.1).choose, j) ∈ M :=
          h1 ▸ hpM'
        have heq := hM.inj_snd _ hpM _ hij rfl
        change Sum.inl (hex_in (toFun u).2.choose (toFun u).2.choose_spec.1).choose = u.1
        rw [(Prod.mk.inj heq).1, hu]
      right_inv := fun v ↦ by
        apply Subtype.ext
        let j := v.2.choose
        have hj : j ∈ M.image Prod.snd := v.2.choose_spec.1
        have hv : Sum.inr j = v.1 := v.2.choose_spec.2
        let i := (hex_in j hj).choose
        have hij : (i, j) ∈ M := (hex_in j hj).choose_spec
        have h1 : (invFun v).2.choose = i := Sum.inl.inj (invFun v).2.choose_spec.2
        have hpM' := (hex_out (invFun v).2.choose (invFun v).2.choose_spec.1).choose_spec
        have hpM : (i, (hex_out (invFun v).2.choose (invFun v).2.choose_spec.1).choose) ∈ M :=
          h1 ▸ hpM'
        have heq := hM.inj_fst _ hpM _ hij rfl
        change Sum.inr (hex_out (invFun v).2.choose (invFun v).2.choose_spec.1).choose = v.1
        rw [(Prod.mk.inj heq).2, hv] }
  refine SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisj e ?_
  intro u
  let i := u.2.choose
  have hi : i ∈ S := u.2.choose_spec.1
  have hu : Sum.inl i = u.1 := u.2.choose_spec.2
  rw [← hu]
  exact hM.adj_of_mem (i, (hex_out i hi).choose) (hex_out i hi).choose_spec

/-- A sparse crossbar `C` is an `(n, m, c)`-concentrator if `c ≤ m` and every subset `S` of at
most `c` inputs admits a valid matching in `C` (`main.tex:108-111`). -/
def IsConcentrator (C : Crossbar n m) (c : ℕ) : Prop :=
  c ≤ m ∧ ∀ S : Finset (Fin n), S.card ≤ c → ∃ M : Finset (Fin n × Fin m), C.IsValidMatching S M

theorem isConcentrator_iff (C : Crossbar n m) (c : ℕ) :
    C.IsConcentrator c ↔
      c ≤ m ∧ ∀ S : Finset (Fin n), S.card ≤ c →
        ∃ M : Finset (Fin n × Fin m), C.IsValidMatching S M := Iff.rfl

/-- A full-capacity `(n, m)`-concentrator has capacity `c = m` (`main.tex:110-111`). -/
def IsFullConcentrator (C : Crossbar n m) : Prop :=
  C.IsConcentrator m

theorem isFullConcentrator_iff (C : Crossbar n m) :
    C.IsFullConcentrator ↔ C.IsConcentrator m := Iff.rfl

/-- A bounded-capacity `(n, m, c)`-concentrator has capacity `c < m` (`main.tex:110`). -/
def IsBoundedConcentrator (C : Crossbar n m) (c : ℕ) : Prop :=
  c < m ∧ C.IsConcentrator c

theorem isBoundedConcentrator_iff (C : Crossbar n m) (c : ℕ) :
    C.IsBoundedConcentrator c ↔ c < m ∧ C.IsConcentrator c := Iff.rfl

/-- **Oruc–Huang crosspoint lower bound** (`main.tex:145`, citing Oruc–Huang 1996): every
bipartite `(n, m, c)`-concentrator with `1 ≤ c ≤ m ≤ n` satisfies
`(n - c + 1) * m ≤ (m - c + 1) * C.crosspointCount`, and therefore
`((n - c + 1) * m) / (m - c + 1) ≤ C.crosspointCount`. -/
theorem IsConcentrator.mul_crosspointCount_ge {C : Crossbar n m} {c : ℕ}
    (hC : C.IsConcentrator c) (hc : 1 ≤ c) (hmn : m ≤ n) :
    (n - c + 1) * m ≤ (m - c + 1) * C.crosspointCount := by
  classical
  have hcm : c ≤ m := hC.1
  -- For every subset `A` of `m - c + 1` outputs, at least `n - c + 1` inputs hit `A`.
  have hA : ∀ A ∈ Finset.powersetCard (m - c + 1) (Finset.univ : Finset (Fin m)),
      n - c + 1 ≤ ∑ j ∈ A, (C.outputNeighbors j).card := by
    intro A hAmem
    rw [Finset.mem_powersetCard] at hAmem
    have hAcard : A.card = m - c + 1 := hAmem.2
    let unhit : Finset (Fin n) := Finset.univ.filter fun i ↦ ∀ j ∈ A, ¬ C.adj i j
    have hunhit_lt : unhit.card < c := by
      by_contra hge
      push Not at hge
      rcases Finset.exists_subset_card_eq hge with ⟨S, hSsub, hScard⟩
      rcases hC.2 S hScard.le with ⟨M, hM⟩
      have hout_sub : M.image Prod.snd ⊆ Aᶜ := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨⟨i, j'⟩, hpM, rfl⟩
        have hiS : i ∈ S := hM.inputs_eq ▸ Finset.mem_image.mpr ⟨(i, j'), hpM, rfl⟩
        have hi_unhit : i ∈ unhit := hSsub hiS
        rw [Finset.mem_compl]
        intro hjA
        exact (Finset.mem_filter.mp hi_unhit).2 j' hjA (hM.adj_of_mem (i, j') hpM)
      have hcard_le : (M.image Prod.snd).card ≤ Aᶜ.card := Finset.card_le_card hout_sub
      rw [hM.card_outputs_eq, hScard, Finset.card_compl, Fintype.card_fin, hAcard] at hcard_le
      omega
    let hit : Finset (Fin n) := Finset.univ.filter fun i ↦ ∃ j ∈ A, C.adj i j
    have hpart : hit.card + unhit.card = n := by
      have hdisj : Disjoint hit unhit := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨j, hjA, hadj⟩
        exact (Finset.mem_filter.mp h2).2 j hjA hadj
      have hunion : hit ∪ unhit = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          hit, unhit]
        by_cases h : ∃ j ∈ A, C.adj i j
        · exact Or.inl h
        · exact Or.inr fun j hj hadj ↦ h ⟨j, hj, hadj⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hhit_ge : n - c + 1 ≤ hit.card := by omega
    have hhit_sub : hit ⊆ A.biUnion C.outputNeighbors := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨j, hjA, hadj⟩
      exact Finset.mem_biUnion.mpr ⟨j, hjA, (C.mem_outputNeighbors j i).mpr hadj⟩
    exact hhit_ge.trans ((Finset.card_le_card hhit_sub).trans Finset.card_biUnion_le)
  -- Sum over all `A` of size `m - c + 1` and double count each output `j`.
  let k := m - c + 1
  have hk_pos : 1 ≤ k := by omega
  have hkm : k ≤ m := by omega
  have hsum :
      (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card * (n - c + 1) ≤
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          ∑ j ∈ A, (C.outputNeighbors j).card := by
    calc (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card * (n - c + 1)
        = ∑ _A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), (n - c + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hA
  have hswap :
      ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          ∑ j ∈ A, (C.outputNeighbors j).card =
        (m - 1).choose (k - 1) * C.crosspointCount := by
    rw [C.crosspointCount_eq_sum_output_deg, Finset.mul_sum]
    have hcomm :
        ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
            ∑ j ∈ A, (C.outputNeighbors j).card =
          ∑ j : Fin m,
            ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter (fun A ↦ j ∈ A)).card *
              (C.outputNeighbors j).card := by
      calc ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
              ∑ j ∈ A, (C.outputNeighbors j).card
          = ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
              ∑ j : Fin m, if j ∈ A then (C.outputNeighbors j).card else 0 :=
            Finset.sum_congr rfl fun A _ ↦ by
              rw [← Finset.sum_filter]
              congr 1
              ext j
              simp
        _ = ∑ j : Fin m, ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
              if j ∈ A then (C.outputNeighbors j).card else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hcomm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    -- Bijection between `k`-subsets containing `j` and `(k-1)`-subsets of `univ.erase j`.
    have hbij :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin m))).filter (fun A ↦ j ∈ A)).card =
          (Finset.powersetCard (k - 1) ((Finset.univ : Finset (Fin m)).erase j)).card := by
      refine Finset.card_bij (fun A _ ↦ A.erase j) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase j (Finset.subset_univ A),
          by rw [Finset.card_erase_of_mem hA.2, hA.1.2]⟩
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [Finset.mem_filter] at hA₁ hA₂
        rw [← Finset.insert_erase hA₁.2, ← Finset.insert_erase hA₂.2, heq]
      · intro B hB
        rw [Finset.mem_powersetCard] at hB
        have hjB : j ∉ B := fun h ↦ (Finset.mem_erase.mp (hB.1 h)).1 rfl
        refine ⟨insert j B, ?_, Finset.erase_insert hjB⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self j B⟩
        rw [Finset.card_insert_of_notMem hjB, hB.2]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  rw [hswap, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsum
  -- Multiply by `k` and apply `k * m.choose k = m * (m - 1).choose (k - 1)`.
  have hchoose : m * (m - 1).choose (k - 1) = k * m.choose k := by
    have haux : ∀ a b : ℕ, (a + 1) * a.choose b = (b + 1) * (a + 1).choose (b + 1) := by
      intro a b
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq a b)
    have hm1 : m = (m - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    conv_rhs => rw [hk1, hm1]
    exact haux (m - 1) (k - 1)
  have hpos : 0 < (m - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hmul :
      (m - 1).choose (k - 1) * ((n - c + 1) * m) ≤
        (m - 1).choose (k - 1) * (k * C.crosspointCount) := by
    calc (m - 1).choose (k - 1) * ((n - c + 1) * m)
        = (m * (m - 1).choose (k - 1)) * (n - c + 1) := by ring
      _ = (k * m.choose k) * (n - c + 1) := by rw [hchoose]
      _ = k * (m.choose k * (n - c + 1)) := by ring
      _ ≤ k * ((m - 1).choose (k - 1) * C.crosspointCount) := Nat.mul_le_mul_left k hsum
      _ = (m - 1).choose (k - 1) * (k * C.crosspointCount) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Integer-floor form of the Oruc–Huang crosspoint lower bound (`main.tex:145`):
`⌊(n - c + 1) * m / (m - c + 1)⌋ ≤ C.crosspointCount`. -/
theorem IsConcentrator.crosspointCount_ge {C : Crossbar n m} {c : ℕ}
    (hC : C.IsConcentrator c) (hc : 1 ≤ c) (hmn : m ≤ n) :
    ((n - c + 1) * m) / (m - c + 1) ≤ C.crosspointCount := by
  have hcm : c ≤ m := hC.1
  have hpos : 0 < m - c + 1 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  have hmul := hC.mul_crosspointCount_ge hc hmn
  calc (n - c + 1) * m ≤ (m - c + 1) * C.crosspointCount := hmul
    _ ≤ (m - c + 1) * C.crosspointCount + (m - c + 1 - 1) := Nat.le_add_right _ _

/-- **Full-capacity crosspoint lower bound** (`main.tex:127`, citing Oruc–Huang 1996): every
bipartite `(n, m)`-concentrator (`m ≤ n`) has at least `(n - m + 1) * m` crosspoints. -/
theorem IsFullConcentrator.crosspointCount_ge {C : Crossbar n m}
    (hC : C.IsFullConcentrator) (hmn : m ≤ n) :
    (n - m + 1) * m ≤ C.crosspointCount := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := hC.mul_crosspointCount_ge hm hmn
    simpa [Nat.sub_self] using h

end Crossbar

/-! ### Construction 1: Full-capacity fat-and-slim crossbar (Section 2, Figure 1) -/

/-- The **full-capacity fat-and-slim `(n, m)`-crossbar** (`main.tex:123-127`, Figure 1):
- The first `n - m` inputs (`i.val < n - m`, the fat section `X`) connect to all `m` outputs.
- The last `m` inputs (`n - m ≤ i.val`, the slim section `Y`) connect diagonally: input
  `n - m + k` connects only to output `k`. -/
@[expose] def fullFSCrossbar (n m : ℕ) : Crossbar n m where
  edgeSet := {p | p.1.val < n - m ∨ p.1.val = n - m + p.2.val}

/-- Decidability of adjacency in `fullFSCrossbar`. -/
instance instDecidableRelFullFSCrossbar (n m : ℕ) :
    DecidableRel (fullFSCrossbar n m).adj := fun i j ↦ by
  change Decidable (i.val < n - m ∨ i.val = n - m + j.val)
  infer_instance

theorem fullFSCrossbar_adj_iff (n m : ℕ) (i : Fin n) (j : Fin m) :
    (fullFSCrossbar n m).adj i j ↔ i.val < n - m ∨ i.val = n - m + j.val := Iff.rfl

/-- Exact crosspoint count of `fullFSCrossbar n m` (`main.tex:127`): `(n - m) * m + m =
(n - m + 1) * m`, achieving the Oruc–Huang lower bound. -/
theorem fullFSCrossbar_crosspointCount {n m : ℕ} (hmn : m ≤ n) :
    (fullFSCrossbar n m).crosspointCount = (n - m + 1) * m := by
  rw [Crossbar.crosspointCount_eq_sum_output_deg]
  have hdeg : ∀ j : Fin m, ((fullFSCrossbar n m).outputNeighbors j).card = n - m + 1 := by
    intro j
    let s : Finset (Fin n) :=
      insert ⟨n - m + j.val, by omega⟩
        (Finset.univ.filter fun i : Fin n ↦ i.val < n - m)
    have hEq : (fullFSCrossbar n m).outputNeighbors j = s := by
      ext i
      rw [Crossbar.mem_outputNeighbors, fullFSCrossbar_adj_iff]
      simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      tauto
    rw [hEq, Finset.card_insert_of_notMem]
    · have hcard : (Finset.univ.filter fun i : Fin n ↦ i.val < n - m).card = n - m := by
        have hbij :
            (Finset.univ.filter fun i : Fin n ↦ i.val < n - m).card =
              (Finset.univ : Finset (Fin (n - m))).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro k _
            exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
              Fin.ext rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simp [hdeg, Nat.mul_comm]

/-- Concrete witness (Figure 1, `main.tex:117`): the `(11, 5)` full-capacity fat-and-slim
concentrator has exactly `35` crosspoints. -/
theorem fig1_fullFSCrossbar_crosspointCount :
    (fullFSCrossbar 11 5).crosspointCount = 35 := by
  rw [fullFSCrossbar_crosspointCount (by omega)]

/-! ### Construction 2: Bounded-capacity fat-and-slim crossbar (Section 2, Figure 2) -/

/-- The **bounded-capacity fat-and-slim crossbar** (`main.tex:138-153`, Figure 2, Algorithms 2
and 5), parameterized by inputs `n`, outputs `m`, and fat-section width `q` (with capacity
`c = m / q`):
- The first `n - q` inputs (`i.val < n - q`, the slim section) connect diagonally: `x_i` to `z_i`.
- The last `q` inputs (`n - q + r` for `r < q`, the pseudo-fat section) connect `y_r` to the `c`
  strided outputs `z_{r + q * t}` for `0 ≤ t < m / q`. -/
def boundedFSCrossbar (n m q : ℕ) : Crossbar n m where
  edgeSet := {p |
    (p.1.val < n - q ∧ p.1.val = p.2.val) ∨
    (n - q ≤ p.1.val ∧ ∃ t : ℕ, t < m / q ∧ p.2.val = (p.1.val - (n - q)) + q * t)}

theorem boundedFSCrossbar_adj_iff (n m q : ℕ) (i : Fin n) (j : Fin m) :
    (boundedFSCrossbar n m q).adj i j ↔
      (i.val < n - q ∧ i.val = j.val) ∨
      (n - q ≤ i.val ∧ ∃ t : ℕ, t < m / q ∧ j.val = (i.val - (n - q)) + q * t) := Iff.rfl

/-- Exact crosspoint count of `boundedFSCrossbar n m q`: `(n - q) + q * (m / q)` under the
standing parameter constraints `n - m ≤ q`, `0 < q`, `q ≤ m`, `m ≤ n` (`main.tex:148-151`). -/
theorem boundedFSCrossbar_crosspointCount {n m q : ℕ}
    (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m) (hnmq : n - m ≤ q) :
    (boundedFSCrossbar n m q).crosspointCount = (n - q) + q * (m / q) := by
  classical
  rw [Crossbar.crosspointCount_eq_sum_input_deg]
  have hslim : ∀ i : Fin n, i.val < n - q → ((boundedFSCrossbar n m q).inputNeighbors i).card = 1 :=
    by
      intro i hi
      have him : i.val < m := by omega
      have hEq : (boundedFSCrossbar n m q).inputNeighbors i = {⟨i.val, him⟩} := by
        ext j
        rw [Crossbar.mem_inputNeighbors, boundedFSCrossbar_adj_iff, Finset.mem_singleton,
          Fin.ext_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨hge, _⟩)
          · exact h.symm
          · omega
        · intro h
          exact Or.inl ⟨hi, h.symm⟩
      rw [hEq, Finset.card_singleton]
  have hfat : ∀ i : Fin n, n - q ≤ i.val →
      ((boundedFSCrossbar n m q).inputNeighbors i).card = m / q := by
    intro i hi
    have hr : i.val - (n - q) < q := by omega
    have hbij :
        ((boundedFSCrossbar n m q).inputNeighbors i).card =
          (Finset.univ : Finset (Fin (m / q))).card := by
      refine Finset.card_bij
        (fun j hj ↦ ⟨(j.val - (i.val - (n - q))) / q, ?_⟩) ?_ ?_ ?_
      · rw [Crossbar.mem_inputNeighbors, boundedFSCrossbar_adj_iff] at hj
        rcases hj with ⟨hlt, _⟩ | ⟨_, t, ht, hjval⟩
        · omega
        · have hdiv : (j.val - (i.val - (n - q))) / q = t := by
            rw [hjval, Nat.add_sub_cancel_left, Nat.mul_div_right t hq0]
          simpa [hdiv] using ht
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Crossbar.mem_inputNeighbors, boundedFSCrossbar_adj_iff] at hj₁ hj₂
        rcases hj₁ with ⟨hlt, _⟩ | ⟨_, t₁, _, hj₁val⟩
        · omega
        rcases hj₂ with ⟨hlt, _⟩ | ⟨_, t₂, _, hj₂val⟩
        · omega
        have ht₁ : (j₁.val - (i.val - (n - q))) / q = t₁ := by
          rw [hj₁val, Nat.add_sub_cancel_left, Nat.mul_div_right t₁ hq0]
        have ht₂ : (j₂.val - (i.val - (n - q))) / q = t₂ := by
          rw [hj₂val, Nat.add_sub_cancel_left, Nat.mul_div_right t₂ hq0]
        have ht : t₁ = t₂ := by
          have := congrArg Fin.val heq
          dsimp only at this
          rw [ht₁, ht₂] at this
          exact this
        exact Fin.ext (by rw [hj₁val, hj₂val, ht])
      · intro t _
        have hlt : (i.val - (n - q)) + q * t.val < m := by
          have hmul : q * (t.val + 1) ≤ q * (m / q) := Nat.mul_le_mul_left q t.isLt
          have hdiv : q * (m / q) ≤ m := Nat.mul_div_le m q
          nlinarith
        refine ⟨⟨(i.val - (n - q)) + q * t.val, hlt⟩, ?_, ?_⟩
        · rw [Crossbar.mem_inputNeighbors, boundedFSCrossbar_adj_iff]
          exact Or.inr ⟨hi, t.val, t.isLt, rfl⟩
        · apply Fin.ext
          dsimp only
          rw [Nat.add_sub_cancel_left, Nat.mul_div_right t.val hq0]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsplit :
      ∑ i : Fin n, ((boundedFSCrossbar n m q).inputNeighbors i).card =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - q),
          ((boundedFSCrossbar n m q).inputNeighbors i).card) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - q),
          ((boundedFSCrossbar n m q).inputNeighbors i).card) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < n - q) _).symm
  rw [hsplit]
  have h1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - q),
          ((boundedFSCrossbar n m q).inputNeighbors i).card = n - q := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - q),
            ((boundedFSCrossbar n m q).inputNeighbors i).card
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - q), 1 :=
            Finset.sum_congr rfl fun i hi ↦ hslim i (Finset.mem_filter.mp hi).2
      _ = (Finset.univ.filter (fun i : Fin n ↦ i.val < n - q)).card := by simp
      _ = n - q := by
            have hbij :
                (Finset.univ.filter (fun i : Fin n ↦ i.val < n - q)).card =
                  (Finset.univ : Finset (Fin (n - q))).card := by
              refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro k _
                exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
                  Fin.ext rfl⟩
            rw [hbij, Finset.card_univ, Fintype.card_fin]
  have h2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - q),
          ((boundedFSCrossbar n m q).inputNeighbors i).card = q * (m / q) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - q),
            ((boundedFSCrossbar n m q).inputNeighbors i).card
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - q), (m / q) :=
            Finset.sum_congr rfl fun i hi ↦
              hfat i (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2)
      _ = (Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - q)).card * (m / q) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = q * (m / q) := by
            congr 1
            have hbij :
                (Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < n - q)).card =
                  (Finset.univ : Finset (Fin q)).card := by
              refine Finset.card_bij (fun i hi ↦ ⟨i.val - (n - q), by
                have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a ha b hb h
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                have hv := congrArg Fin.val h
                dsimp only at hv
                exact Fin.ext (by omega)
              · intro r _
                refine ⟨⟨n - q + r.val, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext ?_⟩
                dsimp only
                omega
            rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2]

/-- Factor-of-two crosspoint optimality of `boundedFSCrossbar n m q` against the Oruc–Huang
lower bound `⌊(n - c + 1) * m / (m - c + 1)⌋` (`main.tex:145`). -/
theorem boundedFSCrossbar_crosspointCount_le_two_mul_lowerBound {n m q : ℕ}
    (hmn : m ≤ n) (hq0 : 0 < q) (hqm : q ≤ m) (hnmq : n - m ≤ q) :
    (boundedFSCrossbar n m q).crosspointCount ≤
      2 * (((n - (m / q) + 1) * m) / (m - (m / q) + 1)) := by
  rw [boundedFSCrossbar_crosspointCount hmn hq0 hqm hnmq]
  have hc_le : m / q ≤ m := Nat.div_le_self m q
  have h1 : n - q ≤ m := by omega
  have h2 : q * (m / q) ≤ m := Nat.mul_div_le m q
  have hlb : m ≤ ((n - (m / q) + 1) * m) / (m - (m / q) + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact Nat.mul_le_mul_right m (by omega)
  omega

/-- Sharpness of the revised capacity `c = 3` in Figure 2 (`main.tex:132-135, 153`):
the `(9, 7, 2)` bounded-capacity fat-and-slim crossbar is not a `(9, 7, 4)`-concentrator
(inputs `{x_0, x_2, x_4, y_0}` have only `3` neighbors `{z_0, z_2, z_4}`). -/
theorem fig2_not_isConcentrator_four :
    ¬ (boundedFSCrossbar 9 7 2).IsConcentrator 4 := by
  intro hC
  let S : Finset (Fin 9) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩}
  have hScard : S.card = 4 := by decide
  rcases hC.2 S hScard.le with ⟨M, hM⟩
  let T : Finset (Fin 7) := {⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩}
  have hTcard : T.card = 3 := by decide
  have hsub : M.image Prod.snd ⊆ T := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨⟨i, j'⟩, hpM, rfl⟩
    have hiS : i ∈ S := hM.inputs_eq ▸ Finset.mem_image.mpr ⟨(i, j'), hpM, rfl⟩
    have hadj := hM.adj_of_mem (i, j') hpM
    rw [boundedFSCrossbar_adj_iff] at hadj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rcases hiS with rfl | rfl | rfl | rfl
    · dsimp only at hadj
      rcases hadj with ⟨_, h⟩ | ⟨hge, _⟩
      · left; exact Fin.ext h.symm
      · omega
    · dsimp only at hadj
      rcases hadj with ⟨_, h⟩ | ⟨hge, _⟩
      · right; left; exact Fin.ext h.symm
      · omega
    · dsimp only at hadj
      rcases hadj with ⟨_, h⟩ | ⟨hge, _⟩
      · right; right; exact Fin.ext h.symm
      · omega
    · dsimp only at hadj
      rcases hadj with ⟨hlt, _⟩ | ⟨_, t, ht, hjval⟩
      · omega
      · have ht3 : t < 3 := by omega
        interval_cases t
        · left; exact Fin.ext (by dsimp only; omega)
        · right; left; exact Fin.ext (by dsimp only; omega)
        · right; right; exact Fin.ext (by dsimp only; omega)
  have hle := Finset.card_le_card hsub
  rw [hM.card_outputs_eq, hScard, hTcard] at hle
  omega

/-! ### Construction 3: Regular fat-and-slim crossbar (Section 2, Figure 3, Guo–Oruc 1998) -/

/-- The **regular fat-and-slim `(p * m, m)`-crossbar** (`main.tex:156-170`, Figure 3,
Guo–Oruc 1998), for `p ∣ m` (`b = m / p`).
An input `u : Fin (p * m)` lies in section `sec = u.val / m` (`I_{sec+1}`) at local offset
`off = u.val % m`. An output `z : Fin m` lies in block `U_{z.val / b}`.
Input `u` is connected to output `z` iff `z ∉ U_{sec}` (full crossbar to `V_{sec}`) or
`z.val = off` (the diagonal matching between `W_{sec}` and `U_{sec}`). -/
def regularFSCrossbar (p m : ℕ) : Crossbar (p * m) m where
  edgeSet := {e | e.2.val / (m / p) ≠ e.1.val / m ∨ e.2.val = e.1.val % m}

/-- The input index in `Fin (p * m)` for section `j : Fin p` and local index `k : Fin m`
(`x_{j+1, k+1} ∈ I_{j+1}` in `main.tex:166`). -/
@[expose] def regularInput (p m : ℕ) (j : Fin p) (k : Fin m) : Fin (p * m) :=
  ⟨j.val * m + k.val, by
    have h1 : (j.val + 1) * m ≤ p * m := Nat.mul_le_mul_right m j.isLt
    nlinarith [k.isLt]⟩

theorem regularInput_val {p m : ℕ} (j : Fin p) (k : Fin m) :
    (regularInput p m j k).val = j.val * m + k.val := rfl

theorem regularInput_div {p m : ℕ} (j : Fin p) (k : Fin m) :
    (regularInput p m j k).val / m = j.val := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 k)
  dsimp [regularInput]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt k.isLt, zero_add]

theorem regularInput_mod {p m : ℕ} (j : Fin p) (k : Fin m) :
    (regularInput p m j k).val % m = k.val := by
  dsimp [regularInput]
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.isLt]

theorem regularInput_inj {p m : ℕ} {j₁ j₂ : Fin p} {k₁ k₂ : Fin m}
    (h : regularInput p m j₁ k₁ = regularInput p m j₂ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hdiv : j₁.val = j₂.val := by
    rw [← regularInput_div j₁ k₁, ← regularInput_div j₂ k₂, h]
  have hmod : k₁.val = k₂.val := by
    rw [← regularInput_mod j₁ k₁, ← regularInput_mod j₂ k₂, h]
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- The output block `U_j` of size `m / p` (`main.tex:167-168`). -/
def regularOutputBlock (p m : ℕ) (j : Fin p) : Finset (Fin m) :=
  Finset.univ.filter fun z : Fin m ↦ z.val / (m / p) = j.val

theorem mem_regularOutputBlock (p m : ℕ) (j : Fin p) (z : Fin m) :
    z ∈ regularOutputBlock p m j ↔ z.val / (m / p) = j.val := by
  simp [regularOutputBlock]

/-- The diagonal input subset `W_j ⊆ I_j` of inputs connected to `U_j` (`main.tex:167-168`). -/
def regularDiagInputs (p m : ℕ) (j : Fin p) : Finset (Fin (p * m)) :=
  Finset.univ.filter fun u : Fin (p * m) ↦
    u.val / m = j.val ∧ (u.val % m) / (m / p) = j.val

theorem regularFSCrossbar_adj_iff (p m : ℕ) (u : Fin (p * m)) (z : Fin m) :
    (regularFSCrossbar p m).adj u z ↔ z.val / (m / p) ≠ u.val / m ∨ z.val = u.val % m := Iff.rfl

theorem regularFSCrossbar_adj_regularInput (p m : ℕ) (j : Fin p) (k : Fin m) (z : Fin m) :
    (regularFSCrossbar p m).adj (regularInput p m j k) z ↔
      z.val / (m / p) ≠ j.val ∨ z.val = k.val := by
  rw [regularFSCrossbar_adj_iff, regularInput_div, regularInput_mod]

/-- Each output block `U_j` has cardinality `m / p` when `p ∣ m` and `0 < p` (`main.tex:167`). -/
theorem card_regularOutputBlock {p m : ℕ} (hp : 0 < p) (hpm : p ∣ m) (j : Fin p) :
    (regularOutputBlock p m j).card = m / p := by
  rcases hpm with ⟨b, rfl⟩
  have hb_eq : p * b / p = b := Nat.mul_div_cancel_left b hp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [regularOutputBlock]
  · have hbij :
        (regularOutputBlock p (p * b) j).card = (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij
        (fun z _ ↦ ⟨z.val % b, Nat.mod_lt z.val hb⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro z₁ hz₁ z₂ hz₂ h
        have h1 : z₁.val / b = j.val := by
          simpa [regularOutputBlock, hb_eq] using hz₁
        have h2 : z₂.val / b = j.val := by
          simpa [regularOutputBlock, hb_eq] using hz₂
        have hm : z₁.val % b = z₂.val % b := by simpa using congrArg Fin.val h
        apply Fin.ext
        have d1 := Nat.div_add_mod z₁.val b
        have d2 := Nat.div_add_mod z₂.val b
        rw [← d1, ← d2, h1, h2, hm]
      · intro r _
        have hlt : j.val * b + r.val < p * b := by
          have h1 : (j.val + 1) * b ≤ p * b := Nat.mul_le_mul_right b j.isLt
          nlinarith [r.isLt]
        refine ⟨⟨j.val * b + r.val, hlt⟩, ?_, Fin.ext ?_⟩
        · simp only [regularOutputBlock, Finset.mem_filter, Finset.mem_univ, true_and, hb_eq]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt r.isLt,
            zero_add]
        · dsimp only
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
    rw [hbij, Finset.card_univ, Fintype.card_fin, hb_eq]

/-- **Output degree of the regular fat-and-slim crossbar** (`main.tex:158`): every output `z`
is connected to exactly `p * m - m + 1` (`= n - m + 1`) inputs. -/
theorem regularFSCrossbar_output_degree {p m : ℕ} (hp : 0 < p) (hpm : p ∣ m) (z : Fin m) :
    ((regularFSCrossbar p m).outputNeighbors z).card = p * m - m + 1 := by
  classical
  rcases hpm with ⟨b, rfl⟩
  have hb_eq : p * b / p = b := Nat.mul_div_cancel_left b hp
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    exact Fin.elim0 z
  have hzdiv_lt : z.val / b < p := by
    rw [Nat.div_lt_iff_lt_mul hb_pos]
    have hzlt : z.val < p * b := z.isLt
    linarith [Nat.mul_comm p b]
  let sec : Fin p := ⟨z.val / b, hzdiv_lt⟩
  let diagU : Fin (p * (p * b)) := regularInput p (p * b) sec z
  have hEq :
      (regularFSCrossbar p (p * b)).outputNeighbors z =
        insert diagU (Finset.univ.filter fun u : Fin (p * (p * b)) ↦ u.val / (p * b) ≠ sec.val) :=
    by
      ext u
      rw [Crossbar.mem_outputNeighbors, regularFSCrossbar_adj_iff]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hb_eq]
      constructor
      · rintro (hne | heq)
        · exact Or.inr (Ne.symm hne)
        · by_cases hsec : u.val / (p * b) = sec.val
          · left
            apply Fin.ext
            dsimp [diagU, regularInput]
            have hdm := Nat.div_add_mod u.val (p * b)
            rw [hsec, ← heq] at hdm
            linarith [Nat.mul_comm (p * b) sec.val]
          · exact Or.inr hsec
      · rintro (rfl | hne)
        · right
          exact (regularInput_mod sec z).symm
        · left
          exact Ne.symm hne
  rw [hEq, Finset.card_insert_of_notMem]
  · have hcompl :
        (Finset.univ.filter fun u : Fin (p * (p * b)) ↦ u.val / (p * b) ≠ sec.val).card =
          p * (p * b) - p * b := by
      have hsec_card :
          (Finset.univ.filter fun u : Fin (p * (p * b)) ↦ u.val / (p * b) = sec.val).card =
            p * b := by
        have hbij :
            (Finset.univ.filter fun u : Fin (p * (p * b)) ↦ u.val / (p * b) = sec.val).card =
              (Finset.univ : Finset (Fin (p * b))).card := by
          refine Finset.card_bij
            (fun u _ ↦ ⟨u.val % (p * b), Nat.mod_lt u.val (Nat.mul_pos hp hb_pos)⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u₁ hu₁ u₂ hu₂ h
            have h1 := (Finset.mem_filter.mp hu₁).2
            have h2 := (Finset.mem_filter.mp hu₂).2
            have hm : u₁.val % (p * b) = u₂.val % (p * b) := by simpa using congrArg Fin.val h
            have d1 := Nat.div_add_mod u₁.val (p * b)
            have d2 := Nat.div_add_mod u₂.val (p * b)
            exact Fin.ext (by rw [← d1, ← d2, h1, h2, hm])
          · intro k _
            exact ⟨regularInput p (p * b) sec k,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, regularInput_div sec k⟩,
              Fin.ext (regularInput_mod sec k)⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (p * (p * b)))))
        (p := fun u ↦ u.val / (p * b) = sec.val)
      rw [Finset.card_univ, Fintype.card_fin, hsec_card] at hsum
      simpa [ne_eq] using (show _ = _ by omega)
    rw [hcompl]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
    exact regularInput_div sec z

/-- **Input degree of the regular fat-and-slim crossbar** (`main.tex:159, 164`):
every input `u` has degree `m - m / p + 1` if it lies in the diagonal set `W_j` (i.e.,
`(u.val % m) / (m / p) = u.val / m`), and `m - m / p` otherwise. -/
theorem regularFSCrossbar_input_degree {p m : ℕ} (hp : 0 < p) (hpm : p ∣ m) (u : Fin (p * m)) :
    ((regularFSCrossbar p m).inputNeighbors u).card =
      if (u.val % m) / (m / p) = u.val / m then m - m / p + 1 else m - m / p := by
  classical
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.mul_zero] at u
    exact Fin.elim0 u
  have hsec_lt : u.val / m < p := by
    rw [Nat.div_lt_iff_lt_mul hm_pos]
    exact u.isLt
  let sec : Fin p := ⟨u.val / m, hsec_lt⟩
  let z₀ : Fin m := ⟨u.val % m, Nat.mod_lt u.val hm_pos⟩
  have hcompl_card :
      (Finset.univ.filter fun z : Fin m ↦ z.val / (m / p) ≠ sec.val).card = m - m / p := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun z ↦ z.val / (m / p) = sec.val)
    have hU : (Finset.univ.filter fun z : Fin m ↦ z.val / (m / p) = sec.val).card = m / p :=
      card_regularOutputBlock hp hpm sec
    rw [Finset.card_univ, Fintype.card_fin, hU] at hsum
    simpa [ne_eq] using (show _ = _ by omega)
  by_cases hdiag : (u.val % m) / (m / p) = u.val / m
  · simp only [hdiag, ↓reduceIte]
    have hEq :
        (regularFSCrossbar p m).inputNeighbors u =
          insert z₀ (Finset.univ.filter fun z : Fin m ↦ z.val / (m / p) ≠ sec.val) := by
      ext z
      rw [Crossbar.mem_inputNeighbors, regularFSCrossbar_adj_iff]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        z₀, sec]
      tauto
    rw [hEq, Finset.card_insert_of_notMem, hcompl_card]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not, z₀, sec]
    exact hdiag
  · simp only [hdiag, ↓reduceIte]
    have hEq :
        (regularFSCrossbar p m).inputNeighbors u =
          Finset.univ.filter fun z : Fin m ↦ z.val / (m / p) ≠ sec.val := by
      ext z
      rw [Crossbar.mem_inputNeighbors, regularFSCrossbar_adj_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sec]
      constructor
      · rintro (hne | heq)
        · exact hne
        · rw [heq]; exact hdiag
      · exact Or.inl
    rw [hEq, hcompl_card]

/-- Minimal crosspoint count of `regularFSCrossbar p m` (`main.tex:158`):
`(p * m - m + 1) * m`, matching the full-capacity Oruc–Huang lower bound. -/
theorem regularFSCrossbar_crosspointCount {p m : ℕ} (hp : 0 < p) (hpm : p ∣ m) :
    (regularFSCrossbar p m).crosspointCount = (p * m - m + 1) * m := by
  rw [Crossbar.crosspointCount_eq_sum_output_deg]
  simp [regularFSCrossbar_output_degree hp hpm, Nat.mul_comm]

/-- Concrete witness (Figure 3, `main.tex:163-164, 175`): for the regular `(18, 6)`-crossbar
(`p = 3, m = 6`), every input has degree `4` or `5`, every output has degree `13`, and the
total crosspoint count is `78`. -/
theorem fig3_regularFSCrossbar_degrees :
    (regularFSCrossbar 3 6).crosspointCount = 78 ∧
    (∀ z : Fin 6, ((regularFSCrossbar 3 6).outputNeighbors z).card = 13) ∧
    (∀ u : Fin (3 * 6),
      ((regularFSCrossbar 3 6).inputNeighbors u).card = 4 ∨
      ((regularFSCrossbar 3 6).inputNeighbors u).card = 5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [regularFSCrossbar_crosspointCount (by omega) ⟨2, rfl⟩]
  · intro z
    rw [regularFSCrossbar_output_degree (by omega) ⟨2, rfl⟩]
  · intro u
    rw [regularFSCrossbar_input_degree (by omega) ⟨2, rfl⟩]
    split_ifs <;> simp

end Papers.arxiv_2103_09818
