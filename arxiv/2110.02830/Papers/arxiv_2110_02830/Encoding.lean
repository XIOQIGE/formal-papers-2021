module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2110_02830.Prelims
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Concrete MSA Encodings, Vertex-Set Characterization, and Membership in `NP`

Shared concrete encoding of Minimum Steiner Arborescence (MSA) instances (`MSAInstance`,
`encMSAInstance`), executable bitstring helpers, the vertex-set characterization of Steiner
arborescences in `Q⃗_m`, decision languages for cost, Steiner-node count, penalty, and level-2
instances, and the proof that `MSADecision ∈ NP` (`arXiv:2110.02830`, `main.tex:178-182, 620-625`).

## Main definitions

* `Papers.arxiv_2110_02830.MSAInstance`, `Papers.arxiv_2110_02830.encMSAInstance`:
  encoded instances `⟨m, R, k⟩` with unary dimension, bitstring terminal list, and binary budget.
* `Papers.arxiv_2110_02830.toQVertex`, `Papers.arxiv_2110_02830.toBitList`,
  `Papers.arxiv_2110_02830.toTerminalFinset`, `Papers.arxiv_2110_02830.isDirArcBool`:
  bridges between concrete bitstring lists and `QVertex m`.
* `Papers.arxiv_2110_02830.MSADecision`, `Papers.arxiv_2110_02830.MSASteinerDecision`,
  `Papers.arxiv_2110_02830.MSAPenaltyDecision`,
  `Papers.arxiv_2110_02830.Level2MSADecision`: decision problems for MSA.
* `Papers.arxiv_2110_02830.msaVerifier`: polynomial-time verifier for `MSADecision`.

## Main results

* `Papers.arxiv_2110_02830.optCost_le_iff_exists_closed_verts`: vertex-set characterization of
  Steiner arborescences in `Q⃗_m`.
* `Papers.arxiv_2110_02830.msa_mem_NP`: `MSADecision ∈ Cslib.Complexity.NP encMSAInstance`.
-/

public section

namespace Papers.arxiv_2110_02830

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete Encoded MSA Instances -/

/-- A concrete instance `⟨m, R, k⟩` of the decision version of the MSA problem: hypercube
dimension `m`, list of terminal bitstrings `R`, and integer threshold `k` (cost, Steiner-node
count `p`, or penalty `q` depending on the parameterization). -/
@[ext]
structure MSAInstance where
  /-- Hypercube dimension `m`. -/
  dim : ℕ
  /-- Input terminals represented as bitstrings of length `dim`. -/
  terminals : List (List Bool)
  /-- Decision threshold (cost bound, Steiner-node bound `p`, or penalty bound `q`). -/
  budget : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `MSAInstance` fields. -/
abbrev MSAFields : Type := ℕ × List (List Bool) × ℕ

/-- Encoding of `MSAFields`: `dim` in unary, `terminals` as a list of bitstrings, `budget` in
binary. -/
@[expose] def encMSAFields : MSAFields ↪ List Bool :=
  encPair encUnary (encPair (encList encBits) encNat)

/-- Binary encoding of `MSAInstance` via `encMSAFields`. -/
@[expose] def encMSAInstance : MSAInstance ↪ List Bool where
  toFun x := encMSAFields (x.dim, x.terminals, x.budget)
  inj' a b h := by
    have h' := encMSAFields.injective h
    exact MSAInstance.ext (congrArg Prod.fst h')
      (congrArg (fun p ↦ p.2.1) h') (congrArg (fun p ↦ p.2.2) h')

/-- Identity-word conversion from `MSAInstance` to `MSAFields`. -/
@[fun_prop]
theorem computableInPolyTime_toMSAFields :
    ComputableInPolyTime (fun x : MSAInstance ↦ (x.dim, x.terminals, x.budget))
      encMSAInstance encMSAFields :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- Extracting `dim` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_msaDim :
    ComputableInPolyTime (fun x : MSAInstance ↦ x.dim) encMSAInstance encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp computableInPolyTime_toMSAFields

/-- Extracting `terminals` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_msaTerminals :
    ComputableInPolyTime (fun x : MSAInstance ↦ x.terminals) encMSAInstance (encList encBits) :=
  ((ComputableInPolyTime.fst (encList encBits) encNat).comp
    (ComputableInPolyTime.snd encUnary _)).comp computableInPolyTime_toMSAFields

/-- Extracting `budget` in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_msaBudget :
    ComputableInPolyTime (fun x : MSAInstance ↦ x.budget) encMSAInstance encNat :=
  ((ComputableInPolyTime.snd (encList encBits) encNat).comp
    (ComputableInPolyTime.snd encUnary _)).comp computableInPolyTime_toMSAFields

/-- Constructing an `MSAInstance` from `(dim, terminals, budget)` is polynomial-time. -/
theorem computableInPolyTime_msaMk {α : Type} {encA : α ↪ List Bool}
    {d : α → ℕ} {ts : α → List (List Bool)} {b : α → ℕ}
    (hd : ComputableInPolyTime d encA encUnary)
    (hts : ComputableInPolyTime ts encA (encList encBits))
    (hb : ComputableInPolyTime b encA encNat) :
    ComputableInPolyTime (fun a ↦ MSAInstance.mk (d a) (ts a) (b a)) encA encMSAInstance := by
  have hmk : ComputableInPolyTime
      (fun p : MSAFields ↦ MSAInstance.mk p.1 p.2.1 p.2.2) encMSAFields encMSAInstance :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact hmk.comp (hd.prod (hts.prod hb))

/-- Exact bitlength of `encMSAInstance x` in terms of `x.dim`, `x.terminals`, and `x.budget`. -/
theorem length_encMSAInstance_eq (x : MSAInstance) :
    (encMSAInstance x).length =
      2 * (encUnary x.dim).length + 1 +
        (2 * (encList encBits x.terminals).length + 1 + (encNat x.budget).length) := by
  simp only [encMSAInstance, encMSAFields, Function.Embedding.coeFn_mk, length_encPair]

/-- `x.dim` is bounded by the encoded length of `x`. -/
theorem dim_le_length_encMSAInstance (x : MSAInstance) :
    x.dim ≤ (encMSAInstance x).length := by
  have h1 : (encUnary x.dim).length ≤ (encMSAInstance x).length := by
    simp only [encMSAInstance, encMSAFields, Function.Embedding.coeFn_mk, length_encPair]
    omega
  simpa using h1

/-- `x.terminals.length` is bounded by the encoded length of `x`. -/
theorem terminals_length_le_length_encMSAInstance (x : MSAInstance) :
    x.terminals.length ≤ (encMSAInstance x).length := by
  have h1 : x.terminals.length ≤ (encList encBits x.terminals).length :=
    length_le_length_encList encBits x.terminals
  have h2 : (encList encBits x.terminals).length ≤ (encMSAInstance x).length := by
    simp only [encMSAInstance, encMSAFields, Function.Embedding.coeFn_mk, length_encPair]
    omega
  omega

/-- Convert a bitstring `bs : List Bool` to a `QVertex m` (padding with `false`). -/
@[expose] def toQVertex (m : ℕ) (bs : List Bool) : QVertex m :=
  fun i ↦ bs.getD i.val false

theorem toQVertex_apply (m : ℕ) (bs : List Bool) (i : Fin m) :
    toQVertex m bs i = bs.getD i.val false := rfl

/-- Convert a `QVertex m` back to a bitstring of length `m`. -/
@[expose] def toBitList {m : ℕ} (v : QVertex m) : List Bool :=
  (List.finRange m).map v

@[simp]
theorem length_toBitList {m : ℕ} (v : QVertex m) : (toBitList v).length = m := by
  simp [toBitList]

theorem getD_toBitList {m : ℕ} (v : QVertex m) (i : Fin m) :
    (toBitList v).getD i.val false = v i := by
  simp [toBitList, List.getD_eq_getElem?_getD]

theorem getElem_toBitList {m : ℕ} (v : QVertex m) (i : ℕ) (hi : i < (toBitList v).length) :
    (toBitList v)[i] = v ⟨i, by simpa using hi⟩ := by
  simp [toBitList]

@[simp]
theorem toQVertex_toBitList {m : ℕ} (v : QVertex m) : toQVertex m (toBitList v) = v := by
  funext i
  simp [toQVertex, toBitList, List.getD_eq_getElem?_getD]

theorem toBitList_toQVertex {m : ℕ} {bs : List Bool} (hlen : bs.length = m) :
    toBitList (toQVertex m bs) = bs := by
  refine List.ext_getElem (by simp [hlen]) fun i hi hi' ↦ ?_
  simp [toBitList, toQVertex, hi']

/-- The terminal finset `R ⊆ V(Q⃗_m)` encoded by an `MSAInstance`. -/
@[expose] def toTerminalFinset (x : MSAInstance) : Finset (QVertex x.dim) :=
  (x.terminals.map (toQVertex x.dim)).toFinset

theorem mem_toTerminalFinset_iff {x : MSAInstance} {v : QVertex x.dim} :
    v ∈ toTerminalFinset x ↔ ∃ t ∈ x.terminals, toQVertex x.dim t = v := by
  simp [toTerminalFinset]

/-- Executable well-formedness test: every terminal bitstring has length `x.dim`. -/
@[expose] def msaWellFormedBool (x : MSAInstance) : Bool :=
  x.terminals.all fun t ↦ decide (t.length = x.dim)

theorem msaWellFormedBool_eq_true_iff (x : MSAInstance) :
    msaWellFormedBool x = true ↔ ∀ t ∈ x.terminals, t.length = x.dim := by
  simp [msaWellFormedBool]

/-- Executable zero bitstring of length `m`. -/
@[expose] def zeroBitList (m : ℕ) : List Bool :=
  List.replicate m false

@[simp]
theorem length_zeroBitList (m : ℕ) : (zeroBitList m).length = m :=
  List.length_replicate

theorem getD_zeroBitList (m i : ℕ) : (zeroBitList m).getD i false = false := by
  simp [zeroBitList, List.getD_eq_getElem?_getD]

theorem getElem_zeroBitList (m i : ℕ) (hi : i < (zeroBitList m).length) :
    (zeroBitList m)[i] = false := by
  simp [zeroBitList]

theorem toQVertex_zeroBitList (m : ℕ) : toQVertex m (zeroBitList m) = zeroVertex m := by
  funext i
  simp [toQVertex, zeroBitList, List.getD_eq_getElem?_getD]

theorem toBitList_zeroVertex (m : ℕ) : toBitList (zeroVertex m) = zeroBitList m := by
  refine List.ext_getElem (by simp [zeroBitList]) fun i hi _ ↦ by simp [toBitList, zeroBitList]

/-- Executable level (Hamming weight) of a bitstring. -/
@[expose] def bitListLevel (bs : List Bool) : ℕ :=
  bs.countP id

theorem bitListLevel_eq_level {m : ℕ} {bs : List Bool} (hlen : bs.length = m) :
    bitListLevel bs = level (toQVertex m bs) := by
  rw [bitListLevel, level_eq_hammingDist_zero, hammingDist]
  have h1 : bs = toBitList (toQVertex m bs) := (toBitList_toQVertex hlen).symm
  conv_lhs => rw [h1]
  rw [toBitList, List.countP_map, List.countP_eq_length_filter]
  have hnd : ((List.finRange m).filter (id ∘ toQVertex m bs)).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [zeroVertex_apply]

/-- Executable directed hypercube arc test on two bitstrings of length `m`. -/
@[expose] def isDirArcBool (m : ℕ) (u v : List Bool) : Bool :=
  decide (u.length = m) && decide (v.length = m) &&
    ((List.range m).all fun i ↦ !u.getD i false || v.getD i false) &&
    decide (((List.range m).countP fun i ↦ !u.getD i false && v.getD i false) = 1)

/-- `isDirArcBool m u v = true` iff `u, v` have length `m` and `(toQVertex m u, toQVertex m v)`
is a directed arc of `Q⃗_m`. -/
theorem isDirArcBool_eq_true_iff {m : ℕ} {u v : List Bool} :
    isDirArcBool m u v = true ↔
      u.length = m ∧ v.length = m ∧
        (directedHypercube m).Adj (toQVertex m u) (toQVertex m v) := by
  simp only [isDirArcBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨hu, hv⟩, hmono⟩, hcnt⟩
    refine ⟨hu, hv, ?_⟩
    let S : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ toQVertex m u i = false ∧ toQVertex m v i = true
    have hcard : S.card = 1 := by
      have hcnt' : ((List.finRange m).countP
          fun i : Fin m ↦ !toQVertex m u i && toQVertex m v i) = 1 := by
        rw [← hcnt]
        have hmap : List.range m = (List.finRange m).map Fin.val := by
          refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
        rw [hmap, List.countP_map]
        rfl
      rw [List.countP_eq_length_filter] at hcnt'
      have hnd := (List.nodup_finRange m).filter
        (fun i : Fin m ↦ !toQVertex m u i && toQVertex m v i)
      rw [← List.toFinset_card_of_nodup hnd] at hcnt'
      convert hcnt' using 2
      ext i
      simp [S, Bool.and_eq_true]
    obtain ⟨c, hS⟩ := Finset.card_eq_one.mp hcard
    have hc_mem : c ∈ S := hS ▸ Finset.mem_singleton_self c
    have hc01 := (Finset.mem_filter.mp hc_mem).2
    refine directedHypercube_adj_iff_exists_update.mpr ⟨c, hc01.1, ?_⟩
    funext j
    by_cases hjc : j = c
    · subst hjc; simp [hc01.2]
    · simp only [Function.update_of_ne hjc]
      have hnotS : j ∉ S := by rw [hS]; simp [hjc]
      have hnot01 : ¬ (toQVertex m u j = false ∧ toQVertex m v j = true) :=
        fun h ↦ hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      have hm := hmono j.val j.isLt
      cases huj : toQVertex m u j <;> cases hvj : toQVertex m v j
      · rfl
      · exact absurd ⟨huj, hvj⟩ hnot01
      · simp only [toQVertex] at huj hvj
        rcases hm with h1 | h2
        · exact Bool.noConfusion (huj.symm.trans h1)
        · exact Bool.noConfusion (hvj.symm.trans h2)
      · rfl
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨⟨⟨hu, hv⟩, ?_⟩, ?_⟩
    · intro i hi
      cases h1 : u.getD i false
      · exact Or.inl rfl
      · exact Or.inr (bit_mono_of_adj hadj ⟨i, hi⟩ h1)
    · obtain ⟨c, hc0, hcupd⟩ := directedHypercube_adj_iff_exists_update.mp hadj
      have hmap : List.range m = (List.finRange m).map Fin.val := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
      rw [hmap, List.countP_map, List.countP_eq_length_filter]
      have hnd := (List.nodup_finRange m).filter
        ((fun i ↦ !u.getD i false && v.getD i false) ∘ Fin.val)
      rw [← List.toFinset_card_of_nodup hnd]
      have hset : ((List.finRange m).filter
          ((fun i ↦ !u.getD i false && v.getD i false) ∘ Fin.val)).toFinset = {c} := by
        ext j
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true', Finset.mem_singleton]
        change (toQVertex m u j = false ∧ toQVertex m v j = true) ↔ j = c
        rw [hcupd]
        by_cases hjc : j = c
        · subst hjc; simp [hc0]
        · simp only [Function.update_of_ne hjc, hjc, iff_false, not_and]
          intro h0 h1; exact Bool.noConfusion (h0.symm.trans h1)
      rw [hset, Finset.card_singleton]

/-! ### Vertex-Set Characterization of Steiner Arborescences in `Q⃗_m` -/

/-- **Vertex-Set Characterization**: `optCost m R ≤ k` if and only if there is a vertex set
`V ⊆ V(Q⃗_m)` of size at most `k + 1` containing `0^m` and `R` such that every non-root vertex
`v ∈ V \ {0^m}` has a parent in `V` along `Q⃗_m`. -/
theorem optCost_le_iff_exists_closed_verts {m : ℕ} {R : Finset (QVertex m)} {k : ℕ} :
    optCost m R ≤ k ↔
      ∃ V : Finset (QVertex m),
        zeroVertex m ∈ V ∧ R ⊆ V ∧ V.card ≤ k + 1 ∧
        ∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v := by
  constructor
  · intro hle
    obtain ⟨T, hT⟩ := exists_opt_arborescence m R
    refine ⟨T.verts, T.root_mem, T.terminals_subset, ?_, ?_⟩
    · have hc := T.cost_eq_verts_card_sub_one
      have hpos : 1 ≤ T.verts.card := Finset.one_le_card.mpr ⟨zeroVertex m, T.root_mem⟩
      omega
    · intro v hv hne
      obtain ⟨u, hu, _⟩ := T.existsUnique_parent hv hne
      exact ⟨u, (T.edges_mem_verts (u, v) hu).1, T.edges_directed (u, v) hu⟩
  · rintro ⟨V, h0, hRV, hcard, hpar⟩
    classical
    let E : Finset (QVertex m × QVertex m) :=
      (V.product V).filter fun e ↦ (directedHypercube m).Adj e.1 e.2
    have hdir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 :=
      fun e he ↦ (Finset.mem_filter.mp he).2
    have hreachV : ∀ v ∈ V, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (zeroVertex m) v := by
      intro v
      suffices ∀ l : ℕ, ∀ x ∈ V, level x = l →
          Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) (zeroVertex m) x from
        fun hv ↦ this (level v) v hv rfl
      intro l
      induction l using Nat.strongRecOn with
      | ind l ih =>
        intro x hxV hlx
        by_cases hx0 : x = zeroVertex m
        · subst hx0; exact Relation.ReflTransGen.refl
        · obtain ⟨u, huV, hadj⟩ := hpar x hxV hx0
          have ih' := ih (level u) (hlx ▸ level_lt_of_adj hadj) u huV rfl
          have hmem : (u, x) ∈ E :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huV, hxV⟩, hadj⟩
          exact Relation.ReflTransGen.tail ih' hmem
    obtain ⟨T, _, hTreach⟩ := exists_arborescence_of_arcs E hdir (fun t ht ↦ hreachV t (hRV ht))
    have hTsubV : T.verts ⊆ V := by
      intro v hv
      rcases Relation.ReflTransGen.cases_tail (hTreach v hv) with rfl | ⟨_, _, huv⟩
      · exact h0
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2
    have hc := T.cost_eq_verts_card_sub_one
    have hle1 := optCost_le T
    have hle2 := Finset.card_le_card hTsubV
    omega

/-! ### Decision Languages -/

/-- The decision version of the **Minimum Steiner Arborescence (MSA) Problem**
(`main.tex:178-182, 620-625`): instances `⟨m, R, k⟩` with all terminals of length `m` admitting a
Steiner arborescence rooted at `0^m` spanning `R` of cost at most `k`. -/
def MSADecision : Set MSAInstance :=
  {x | (∀ t ∈ x.terminals, t.length = x.dim) ∧ optCost x.dim (toTerminalFinset x) ≤ x.budget}

/-- Decision MSA parameterized by the number of Steiner nodes `p` (`main.tex:638`):
`0^m ∈ R` and `p_opt ≤ budget`. -/
def MSASteinerDecision : Set MSAInstance :=
  {x | (∀ t ∈ x.terminals, t.length = x.dim) ∧
    zeroVertex x.dim ∈ toTerminalFinset x ∧
    optSteinerNodes x.dim (toTerminalFinset x) ≤ x.budget}

/-- Decision MSA parameterized by penalty `q` (`main.tex:234-237, 638`): Assumption 1 holds and
`optCost ≤ m + q`. -/
def MSAPenaltyDecision : Set MSAInstance :=
  {x | (∀ t ∈ x.terminals, t.length = x.dim) ∧
    HasAssumption1 (toTerminalFinset x) ∧
    optCost x.dim (toTerminalFinset x) ≤ x.dim + x.budget}

/-- Decision MSA restricted to instances where `0^m ∈ R` and all non-root terminals lie at level
`2`, parameterized by the number of Steiner nodes `p` (`claim:1:2:m-1:hardness`,
`main.tex:217-220, 640-650`). -/
def Level2MSADecision : Set MSAInstance :=
  {x | (∀ t ∈ x.terminals, t.length = x.dim) ∧
    zeroVertex x.dim ∈ toTerminalFinset x ∧
    (∀ t ∈ toTerminalFinset x, t ≠ zeroVertex x.dim → level t = 2) ∧
    optSteinerNodes x.dim (toTerminalFinset x) ≤ x.budget}

theorem mem_MSADecision_iff {x : MSAInstance} :
    x ∈ MSADecision ↔
      (∀ t ∈ x.terminals, t.length = x.dim) ∧ optCost x.dim (toTerminalFinset x) ≤ x.budget :=
  Iff.rfl

theorem mem_MSASteinerDecision_iff {x : MSAInstance} :
    x ∈ MSASteinerDecision ↔
      (∀ t ∈ x.terminals, t.length = x.dim) ∧
      zeroVertex x.dim ∈ toTerminalFinset x ∧
      optSteinerNodes x.dim (toTerminalFinset x) ≤ x.budget :=
  Iff.rfl

theorem mem_MSAPenaltyDecision_iff {x : MSAInstance} :
    x ∈ MSAPenaltyDecision ↔
      (∀ t ∈ x.terminals, t.length = x.dim) ∧
      HasAssumption1 (toTerminalFinset x) ∧
      optCost x.dim (toTerminalFinset x) ≤ x.dim + x.budget :=
  Iff.rfl

theorem mem_Level2MSADecision_iff {x : MSAInstance} :
    x ∈ Level2MSADecision ↔
      (∀ t ∈ x.terminals, t.length = x.dim) ∧
      zeroVertex x.dim ∈ toTerminalFinset x ∧
      (∀ t ∈ toTerminalFinset x, t ≠ zeroVertex x.dim → level t = 2) ∧
      optSteinerNodes x.dim (toTerminalFinset x) ≤ x.budget :=
  Iff.rfl

/-! ### `MSADecision ∈ NP` (`main.tex:620-625`) -/

/-- Capped number of non-root vertices in an MSA witness: `min budget (|R| * dim)`. -/
@[expose] def msaWitnessCap (x : MSAInstance) : ℕ :=
  min x.budget (x.terminals.length * x.dim)

/-- Decode the vertex list `[0^m, v_0, ..., v_{M-1}]` from a witness bitstring `w` of length
at least `M * x.dim`. -/
@[expose] def msaDecodeVerts (x : MSAInstance) (w : List Bool) : List (List Bool) :=
  zeroBitList x.dim :: (List.range (msaWitnessCap x)).map fun i ↦
    (List.range x.dim).map fun c ↦ w.getD (i * x.dim + c) false

/-- Executable check that every terminal appears in `V`. -/
@[expose] def allTerminalsIn (ts V : List (List Bool)) : Bool :=
  ts.all fun t ↦ V.any fun v ↦ decide (v = t)

/-- Executable check that every non-root vertex in `V` has a parent in `V` along `Q⃗_m`. -/
@[expose] def vertsParentClosed (m : ℕ) (V : List (List Bool)) : Bool :=
  V.all fun v ↦ decide (v = zeroBitList m) || V.any fun u ↦ isDirArcBool m u v

/-- Polynomial-time verifier for `MSADecision`: decodes `V` from `w` and checks well-formedness,
terminal coverage `R ⊆ V`, and parent-closure of every non-root vertex in `V`. -/
@[expose] def msaVerifier (p : MSAInstance × List Bool) : Bool :=
  let x := p.1
  let V := msaDecodeVerts x p.2
  msaWellFormedBool x && allTerminalsIn x.terminals V && vertsParentClosed x.dim V

/-- `msaVerifier` is a valid verifier for `MSADecision` with cubic certificate length `X ^ 3`. -/
theorem isVerifier_msaVerifier :
    IsVerifier encMSAInstance (Polynomial.X ^ 3) msaVerifier MSADecision := by
  intro x
  constructor
  · rintro ⟨hwf, hcost⟩
    have hcap_ge : optCost x.dim (toTerminalFinset x) ≤ msaWitnessCap x := by
      rw [msaWitnessCap]
      refine le_min hcost ?_
      obtain ⟨T, hT⟩ := exists_steinerArborescence_zero x.dim (toTerminalFinset x)
      have hcard : (toTerminalFinset x).card ≤ x.terminals.length := by
        rw [toTerminalFinset]
        exact (List.toFinset_card_le _).trans (by simp)
      exact (optCost_le T).trans (hT.trans (Nat.mul_le_mul_right x.dim hcard))
    obtain ⟨V, h0V, hRV, hVcard, hVpar⟩ := optCost_le_iff_exists_closed_verts.mp hcap_ge
    let V0 := V.erase (zeroVertex x.dim)
    have hV0_card : V0.card ≤ msaWitnessCap x := by
      have h1 := Finset.card_erase_add_one h0V
      change (V.erase (zeroVertex x.dim)).card ≤ msaWitnessCap x
      omega
    let L0 : List (QVertex x.dim) := V0.toList
    have hL0_len : L0.length ≤ msaWitnessCap x := by simpa [L0] using hV0_card
    let M := msaWitnessCap x
    let blk : ℕ → List Bool := fun j ↦
      if h : j < L0.length then toBitList L0[j] else zeroBitList x.dim
    have hblk_len : ∀ j, (blk j).length = x.dim := fun j ↦ by
      dsimp only [blk]; split_ifs <;> simp [zeroBitList]
    let w0 : List Bool := (List.range M).flatMap blk
    have hw0_len : w0.length = M * x.dim := by
      rw [List.length_flatMap, List.map_congr_left (fun j _ ↦ hblk_len j)]
      simp
    have hM_le : M ≤ (encMSAInstance x).length ^ 2 := by
      have h1 := terminals_length_le_length_encMSAInstance x
      have h2 := dim_le_length_encMSAInstance x
      have h3 : M ≤ x.terminals.length * x.dim := Nat.min_le_right _ _
      calc M ≤ x.terminals.length * x.dim := h3
        _ ≤ (encMSAInstance x).length * (encMSAInstance x).length := Nat.mul_le_mul h1 h2
        _ = (encMSAInstance x).length ^ 2 := (sq _).symm
    have hw0_bound :
        w0.length ≤ (Polynomial.X ^ 3 : Polynomial ℕ).eval (encMSAInstance x).length := by
      simp only [Polynomial.eval_pow, Polynomial.eval_X, hw0_len]
      have h2 := dim_le_length_encMSAInstance x
      calc M * x.dim ≤ (encMSAInstance x).length ^ 2 * (encMSAInstance x).length :=
            Nat.mul_le_mul hM_le h2
        _ = (encMSAInstance x).length ^ 3 := by ring
    let N := (Polynomial.X ^ 3 : Polynomial ℕ).eval (encMSAInstance x).length
    let w : List Bool := w0 ++ List.replicate (N - w0.length) false
    have hw_eq : w.length = N := by
      simp only [w, List.length_append, List.length_replicate]
      omega
    -- Compute each decoded block of `w`.
    have hblock : ∀ i < M,
        ((List.range x.dim).map fun c ↦ w.getD (i * x.dim + c) false) = blk i := by
      intro i hi
      have hget0 : ∀ (n i c : ℕ), i < n → c < x.dim →
          ((List.range n).flatMap blk).getD (i * x.dim + c) false = (blk i).getD c false := by
        intro n
        induction n with
        | zero => intro _ _ h; omega
        | succ n ih =>
          intro i c hi hc
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil]
          have hpref_len : ((List.range n).flatMap blk).length = n * x.dim := by
            rw [List.length_flatMap, List.map_congr_left (fun j _ ↦ hblk_len j)]
            simp
          by_cases hin : i < n
          · have hlt : i * x.dim + c < ((List.range n).flatMap blk).length := by
              rw [hpref_len]
              calc i * x.dim + c < i * x.dim + x.dim := Nat.add_lt_add_left hc _
                _ = (i + 1) * x.dim := by ring
                _ ≤ n * x.dim := Nat.mul_le_mul_right x.dim hin
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              ← List.getD_eq_getElem?_getD]
            exact ih i c hin hc
          · have hieq : i = n := by omega
            subst hieq
            have hge : ((List.range i).flatMap blk).length ≤ i * x.dim + c := by
              rw [hpref_len]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hpref_len,
              Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      refine List.ext_getElem (by rw [List.length_map, List.length_range, hblk_len i])
        fun c hc _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      have hcd : c < x.dim := by simpa using hc
      have hlt_w0 : i * x.dim + c < w0.length := by
        rw [hw0_len]
        calc i * x.dim + c < i * x.dim + x.dim := Nat.add_lt_add_left hcd _
          _ = (i + 1) * x.dim := by ring
          _ ≤ M * x.dim := Nat.mul_le_mul_right x.dim hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_w0,
        ← List.getD_eq_getElem?_getD, hget0 M i c hi hcd, List.getD_eq_getElem _ _ (by
          rw [hblk_len]; exact hcd)]
    have hmem_dec : ∀ v ∈ V, toBitList v ∈ msaDecodeVerts x w := by
      intro v hv
      by_cases hv0 : v = zeroVertex x.dim
      · subst hv0
        rw [toBitList_zeroVertex, msaDecodeVerts]
        exact List.mem_cons_self
      · have hv0' : v ∈ L0 := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hv0, hv⟩)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv0'
        have hiM : i < M := lt_of_lt_of_le hi hL0_len
        rw [msaDecodeVerts]
        refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hiM, ?_⟩)
        rw [hblock i hiM]
        dsimp only [blk]
        rw [dite_eq_left hi]
    have hdec_mem : ∀ bs ∈ msaDecodeVerts x w, bs.length = x.dim ∧ toQVertex x.dim bs ∈ V := by
      intro bs hbs
      rw [msaDecodeVerts, List.mem_cons] at hbs
      rcases hbs with rfl | hbs
      · exact ⟨by simp [zeroBitList], by rw [toQVertex_zeroBitList]; exact h0V⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbs
        rw [List.mem_range] at hi
        rw [hblock i hi]
        dsimp only [blk]
        split_ifs with hil
        · refine ⟨length_toBitList _, ?_⟩
          rw [toQVertex_toBitList]
          exact Finset.mem_of_mem_erase (Finset.mem_toList.mp (List.getElem_mem hil))
        · exact ⟨by simp [zeroBitList], by rw [toQVertex_zeroBitList]; exact h0V⟩
    refine ⟨w, hw_eq, ?_⟩
    simp only [msaVerifier, allTerminalsIn, vertsParentClosed, Bool.and_eq_true,
      msaWellFormedBool_eq_true_iff, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      Bool.or_eq_true]
    refine ⟨⟨hwf, fun t ht ↦ ?_⟩, fun bs hbs ↦ ?_⟩
    · have htV : toQVertex x.dim t ∈ V := hRV (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
      exact ⟨toBitList (toQVertex x.dim t), hmem_dec _ htV, toBitList_toQVertex (hwf t ht)⟩
    · obtain ⟨hbs_len, hbsV⟩ := hdec_mem bs hbs
      by_cases h0 : toQVertex x.dim bs = zeroVertex x.dim
      · left
        rw [← toBitList_toQVertex hbs_len, h0, toBitList_zeroVertex]
      · right
        obtain ⟨u, huV, hadj⟩ := hVpar (toQVertex x.dim bs) hbsV h0
        refine ⟨toBitList u, hmem_dec u huV, isDirArcBool_eq_true_iff.mpr ?_⟩
        exact ⟨length_toBitList u, hbs_len, by rwa [toQVertex_toBitList]⟩
  · rintro ⟨w, _, hacc⟩
    simp only [msaVerifier, allTerminalsIn, vertsParentClosed, Bool.and_eq_true,
      msaWellFormedBool_eq_true_iff, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      Bool.or_eq_true] at hacc
    obtain ⟨⟨hwf, hcov⟩, hclosed⟩ := hacc
    refine ⟨hwf, optCost_le_iff_exists_closed_verts.mpr ?_⟩
    let V : Finset (QVertex x.dim) := ((msaDecodeVerts x w).map (toQVertex x.dim)).toFinset
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · rw [← toQVertex_zeroBitList x.dim]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by simp [msaDecodeVerts]))
    · intro t ht
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
      obtain ⟨v, hv, rfl⟩ := hcov bs hbs
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hv)
    · calc V.card ≤ ((msaDecodeVerts x w).map (toQVertex x.dim)).length := List.toFinset_card_le _
        _ = msaWitnessCap x + 1 := by simp [msaDecodeVerts]
        _ ≤ x.budget + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1
    · intro v hv hne
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      rcases hclosed bs hbs with rfl | ⟨u, hu, harc⟩
      · exact absurd (toQVertex_zeroBitList x.dim) hne
      · obtain ⟨_, _, hadj⟩ := isDirArcBool_eq_true_iff.mp harc
        exact ⟨toQVertex x.dim u, List.mem_toFinset.mpr (List.mem_map_of_mem hu), hadj⟩

open ComputableInPolyTime in
/-- Length of a raw bitstring in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bitsLength :
    ComputableInPolyTime (fun bs : List Bool ↦ bs.length) encBits encUnary :=
  (length_list encBool).comp bitsToList

open ComputableInPolyTime in
/-- `msaWellFormedBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_msaWellFormedBool :
    ComputableInPolyTime msaWellFormedBool encMSAInstance encBool := by
  unfold msaWellFormedBool
  refine allWithInput computableInPolyTime_msaTerminals ?_
  have h1 : ComputableInPolyTime (fun p : MSAInstance × List Bool ↦ p.2.length)
      (encPair encMSAInstance encBits) encUnary :=
    computableInPolyTime_bitsLength.comp (snd encMSAInstance encBits)
  have h2 : ComputableInPolyTime (fun p : MSAInstance × List Bool ↦ p.1.dim)
      (encPair encMSAInstance encBits) encUnary :=
    computableInPolyTime_msaDim.comp (fst encMSAInstance encBits)
  exact h1.decide_eq' h2

open ComputableInPolyTime in
/-- `zeroBitList` is polynomial-time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_zeroBitList :
    ComputableInPolyTime zeroBitList encUnary encBits := by
  have h : zeroBitList = fun m ↦ (List.range m).map (fun _ ↦ false) := by
    funext m
    refine List.ext_getElem (by simp [zeroBitList]) fun i hi _ ↦ by simp [zeroBitList]
  rw [h]
  polytime

open ComputableInPolyTime in
/-- `bitListLevel` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_bitListLevel :
    ComputableInPolyTime bitListLevel encBits encUnary := by
  unfold bitListLevel
  exact bitsCountPWithInput (by polytime) (snd encBits encBool)

open ComputableInPolyTime in
/-- `msaWitnessCap` is polynomial-time in unary. -/
@[fun_prop]
theorem computableInPolyTime_msaWitnessCap :
    ComputableInPolyTime msaWitnessCap encMSAInstance encUnary := by
  unfold msaWitnessCap
  have hr : ComputableInPolyTime (fun x : MSAInstance ↦ x.terminals.length * x.dim)
      encMSAInstance encUnary := by
    polytime
  have hmin := binary_min_unary' hr computableInPolyTime_msaBudget
  have hcomm : (fun x : MSAInstance ↦ min x.budget (x.terminals.length * x.dim)) =
      fun x ↦ min (x.terminals.length * x.dim) x.budget := by
    funext x; exact Nat.min_comm _ _
  rw [hcomm]
  exact hmin

open ComputableInPolyTime in
/-- `isDirArcBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isDirArcBool :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ isDirArcBool p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) encBool := by
  polytime [isDirArcBool]

open ComputableInPolyTime in
/-- `msaDecodeVerts` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_msaDecodeVerts :
    ComputableInPolyTime (fun p : MSAInstance × List Bool ↦ msaDecodeVerts p.1 p.2)
      (encPair encMSAInstance encBits) (encList encBits) := by
  polytime [msaDecodeVerts]

open ComputableInPolyTime in
/-- `allTerminalsIn` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_allTerminalsIn :
    ComputableInPolyTime (fun p : List (List Bool) × List (List Bool) ↦ allTerminalsIn p.1 p.2)
      (encPair (encList encBits) (encList encBits)) encBool := by
  unfold allTerminalsIn
  refine allWithInput (fst (encList encBits) (encList encBits)) ?_
  refine anyWithInput ((snd (encList encBits) (encList encBits)).comp (fst _ _)) ?_
  exact (snd _ _).decide_eq' ((snd _ _).comp (fst _ _))

open ComputableInPolyTime in
/-- `vertsParentClosed` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vertsParentClosed :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ vertsParentClosed p.1 p.2)
      (encPair encUnary (encList encBits)) encBool := by
  unfold vertsParentClosed
  refine allWithInput (snd encUnary (encList encBits)) ?_
  have h0 : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦ decide (q.2 = zeroBitList q.1.1))
      (encPair (encPair encUnary (encList encBits)) encBits) encBool :=
    (snd _ _).decide_eq'
      (computableInPolyTime_zeroBitList.comp ((fst _ _).comp (fst _ _)))
  have hpar : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × List Bool ↦
        q.1.2.any fun u ↦ isDirArcBool q.1.1 u q.2)
      (encPair (encPair encUnary (encList encBits)) encBits) encBool := by
    refine anyWithInput ((snd _ _).comp (fst _ _)) ?_
    exact computableInPolyTime_isDirArcBool.comp
      (((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod (snd _ _))).prod
        ((snd _ _).comp (fst _ _)))
  exact bool_or' h0 hpar

open ComputableInPolyTime in
/-- `msaVerifier` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_msaVerifier :
    ComputableInPolyTime msaVerifier (encPair encMSAInstance encBits) encBool := by
  unfold msaVerifier
  have hwf : ComputableInPolyTime (fun p : MSAInstance × List Bool ↦ msaWellFormedBool p.1)
      (encPair encMSAInstance encBits) encBool :=
    computableInPolyTime_msaWellFormedBool.comp (fst _ _)
  have hcov : ComputableInPolyTime
      (fun p : MSAInstance × List Bool ↦ allTerminalsIn p.1.terminals (msaDecodeVerts p.1 p.2))
      (encPair encMSAInstance encBits) encBool :=
    computableInPolyTime_allTerminalsIn.comp
      ((computableInPolyTime_msaTerminals.comp (fst _ _)).prod computableInPolyTime_msaDecodeVerts)
  have hcl : ComputableInPolyTime
      (fun p : MSAInstance × List Bool ↦ vertsParentClosed p.1.dim (msaDecodeVerts p.1 p.2))
      (encPair encMSAInstance encBits) encBool :=
    computableInPolyTime_vertsParentClosed.comp
      ((computableInPolyTime_msaDim.comp (fst _ _)).prod computableInPolyTime_msaDecodeVerts)
  exact bool_and' (bool_and' hwf hcov) hcl

/-- **`MSADecision` lies in `NP` (`main.tex:620-625`)**. -/
theorem msa_mem_NP : MSADecision ∈ NP encMSAInstance :=
  ⟨Polynomial.X ^ 3, msaVerifier, computableInPolyTime_msaVerifier, isVerifier_msaVerifier⟩

end Papers.arxiv_2110_02830
