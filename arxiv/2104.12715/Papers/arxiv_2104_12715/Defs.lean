module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Arnold, Christian Kondor,
   "Topological invariants of sorting networks", arXiv:2104.12715,
   https://arxiv.org/abs/2104.12715, DOI: https://doi.org/10.2140/involve.2022.15.39. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.GroupTheory.Perm.Coxeter
public import PaperLib.GroupTheory.Perm.BruhatTableau.Basic
public import PaperLib.GroupTheory.Coxeter.ReducedWordGraph.Basic
public import PaperLib.GroupTheory.Braid.StrandForgetting
public import PaperLib.GroupTheory.Braid.PureBraidMilnor

/-!
# Core Definitions for Sorting Networks and Sorting Braids (`arXiv:2104.12715`)

This module formalizes the foundational objects of Sections 1–5 of Arnold and Kondor
(*Topological invariants of sorting networks*, `arXiv:2104.12715`):

- `Sign`: crossing signatures `+` (`Sign.pos`) and `-` (`Sign.neg`).
- `IsSortingNetwork n S`: minimal-length representations of the reverse permutation
  `Fin.revPerm` of length `N = Nat.choose n 2` in elementary transpositions `(j, j+1)`.
- `config`, `trajectory`, and `firstCrossing`: the wiring-diagram trajectories and the canonical
  bijection between step indices `Fin S.length` and ordered pairs `i < j` of strands.
- `signedBraidWord` and `sortingLoopBraid`: lifting signed sorting networks and signed sorting
  loops `S ++ T` to pure braids in `TauCeti.BraidGroup.pureSubgroup n`.
- `conjugateNetwork` ($S^*$), `braidMoveDistance` ($\langle S, T \rangle$), `inversionSignVec`
  ($\mathsf{inv}(p)$), `asbWord` ($\mathfrak{A}(S, \sigma)$), `dsbWord`
  ($\mathfrak{D}(S, \sigma)$), and `IsSlim`.
-/

@[expose] public section

namespace Papers.arxiv_2104_12715

open TauCeti TauCeti.BraidGroup

section Signs

/-- Crossing signature `+` (`pos`) or `-` (`neg`) assigned to an elementary crossing. -/
inductive Sign : Type
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

instance : Fintype Sign where
  elems := {.pos, .neg}
  complete x := by cases x <;> simp

instance : Neg Sign where
  neg
    | .pos => .neg
    | .neg => .pos

/-- Integer exponent `+1` or `-1` associated to a crossing signature. -/
def Sign.toInt : Sign → ℤ
  | .pos => 1
  | .neg => -1

@[simp]
theorem Sign.neg_pos : -Sign.pos = Sign.neg :=
  rfl

@[simp]
theorem Sign.neg_neg : -Sign.neg = Sign.pos :=
  rfl

@[simp]
theorem Sign.neg_neg_cancel (s : Sign) : -(-s) = s := by
  cases s <;> rfl

@[simp]
theorem Sign.toInt_pos : Sign.pos.toInt = 1 :=
  rfl

@[simp]
theorem Sign.toInt_neg : Sign.neg.toInt = -1 :=
  rfl

@[simp]
theorem Sign.toInt_neg_sign (s : Sign) : (-s).toInt = -s.toInt := by
  cases s <;> rfl

theorem Sign.toInt_add_eq_zero_iff (s t : Sign) : s.toInt + t.toInt = 0 ↔ t = -s := by
  cases s <;> cases t <;> decide

theorem Sign.card_eq_two : Fintype.card Sign = 2 :=
  rfl

end Signs

section SortingNetworks

@[simp]
theorem transposition_inv {n : ℕ} (i : Fin (n - 1)) :
    (transposition i)⁻¹ = transposition i := by
  rw [transposition_eq_swap]
  exact Equiv.swap_inv _ _

/-- Product of elementary transpositions `(j, j+1)` corresponding to a word `w` written in
wiring-diagram (left-to-right) order. -/
def wordPerm {n : ℕ} (w : List (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (w.map transposition).prod

@[simp]
theorem wordPerm_nil (n : ℕ) : wordPerm ([] : List (Fin (n - 1))) = 1 :=
  rfl

@[simp]
theorem wordPerm_cons {n : ℕ} (i : Fin (n - 1)) (w : List (Fin (n - 1))) :
    wordPerm (i :: w) = transposition i * wordPerm w := by
  simp [wordPerm]

@[simp]
theorem wordPerm_append {n : ℕ} (u v : List (Fin (n - 1))) :
    wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm]

theorem wordPerm_eq_coxeterWordProd {n : ℕ} (w : List (Fin (n - 1))) :
    wordPerm w = (permCoxeterSystem n).wordProd w := by
  rw [permCoxeterSystem_wordProd, wordPerm]

/-- A sorting network on `n` elements is a word `S` of minimal length `N = Nat.choose n 2`
representing the reverse permutation `Fin.revPerm`. -/
def IsSortingNetwork (n : ℕ) (S : List (Fin (n - 1))) : Prop :=
  S.length = n.choose 2 ∧ wordPerm S = (Fin.revPerm : Equiv.Perm (Fin n))

instance decidableIsSortingNetwork (n : ℕ) (S : List (Fin (n - 1))) :
    Decidable (IsSortingNetwork n S) :=
  instDecidableAnd

/-- Sorting networks on `n` elements are precisely reduced words for `Fin.revPerm` in the
type-`A_{n-1}` Coxeter system `permCoxeterSystem n`. -/
theorem isSortingNetwork_iff_isReduced {n : ℕ} (S : List (Fin (n - 1))) :
    IsSortingNetwork n S ↔
      (permCoxeterSystem n).IsReduced S ∧
        (permCoxeterSystem n).wordProd S = (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [IsSortingNetwork, CoxeterSystem.IsReduced, ← wordPerm_eq_coxeterWordProd]
  constructor
  · rintro ⟨hlen, hprod⟩
    rw [hprod, Equiv.Perm.permCoxeterSystem_length_revPerm]
    exact ⟨hlen.symm, rfl⟩
  · rintro ⟨hred, hprod⟩
    rw [hprod, Equiv.Perm.permCoxeterSystem_length_revPerm] at hred
    exact ⟨hred.symm, hprod⟩

/-- Convert a sorting network `S` into a reduced word for `Fin.revPerm`. -/
def IsSortingNetwork.toReducedWord {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S) :
    (permCoxeterSystem n).ReducedWord (Fin.revPerm : Equiv.Perm (Fin n)) :=
  ⟨S, (isSortingNetwork_iff_isReduced S).mp hS⟩

/-- Reversing a sorting network produces its conjugate sorting network `S*` (Definition 3). -/
def conjugateNetwork {n : ℕ} (S : List (Fin (n - 1))) : List (Fin (n - 1)) :=
  S.reverse

@[simp]
theorem conjugateNetwork_length {n : ℕ} (S : List (Fin (n - 1))) :
    (conjugateNetwork S).length = S.length :=
  List.length_reverse

@[simp]
theorem conjugateNetwork_involutive {n : ℕ} (S : List (Fin (n - 1))) :
    conjugateNetwork (conjugateNetwork S) = S :=
  List.reverse_reverse S

theorem wordPerm_reverse {n : ℕ} (w : List (Fin (n - 1))) :
    wordPerm w.reverse = (wordPerm w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp [ih, mul_inv_rev]

theorem isSortingNetwork_conjugateNetwork {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) : IsSortingNetwork n (conjugateNetwork S) := by
  rcases hS with ⟨hlen, hprod⟩
  refine ⟨by simpa using hlen, ?_⟩
  rw [conjugateNetwork, wordPerm_reverse, hprod]
  ext i
  simp [Fin.revPerm]

/-- Standard bubble-sort sorting network `S_0 = (1 2 ⋯ n-1)(1 2 ⋯ n-2)⋯(1 2)1` (Section 5.3). -/
def standardSortingNetwork : (n : ℕ) → List (Fin (n - 1))
  | 0 => []
  | 1 => []
  | m + 2 =>
    List.finRange (m + 1) ++
      (standardSortingNetwork (m + 1)).map (fun i : Fin m ↦ i.castSucc)

end SortingNetworks

section WiringDiagram

/-- Configuration permutation `s_k = j_1 ⋯ j_k` after the first `k` elementary swaps of `w`. -/
def config {n : ℕ} (w : List (Fin (n - 1))) (k : ℕ) : Equiv.Perm (Fin n) :=
  wordPerm (w.take k)

@[simp]
theorem config_zero {n : ℕ} (w : List (Fin (n - 1))) : config w 0 = 1 := by
  simp [config]

theorem config_succ {n : ℕ} (w : List (Fin (n - 1))) (k : Fin w.length) :
    config w (k.1 + 1) = config w k.1 * transposition w[k] := by
  have htake : w.take (k.1 + 1) = w.take k.1 ++ [w[k]] := by
    simp only [List.take_add_one, List.getElem?_eq_getElem k.2, Option.toList_some]
    rfl
  rw [config, config, htake, wordPerm_append, wordPerm_cons, wordPerm_nil, mul_one]

/-- Trajectory `s_k⁻¹(p)` of particle `p` at time `k` in the wiring diagram of `w`. -/
def trajectory {n : ℕ} (w : List (Fin (n - 1))) (p : Fin n) (k : ℕ) : Fin n :=
  (config w k)⁻¹ p

/-- The set of inversions of a permutation `π : Equiv.Perm (Fin n)` as a `Finset` of pairs. -/
def invPairs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1

theorem card_invPairs_eq_length {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (invPairs π).card = (permCoxeterSystem n).length π :=
  (permCoxeterSystem_length_eq_card_inversion π).symm

theorem card_invPairs_revPerm (n : ℕ) :
    (invPairs (Fin.revPerm : Equiv.Perm (Fin n))).card = n.choose 2 := by
  rw [card_invPairs_eq_length, Equiv.Perm.permCoxeterSystem_length_revPerm]

/-- The unordered pair of particles crossing at step `k` of word `w`, ordered as `(p₁, p₂)`
with `p₁ < p₂`. -/
def crossingPair {n : ℕ} (w : List (Fin (n - 1))) (k : Fin w.length) : Fin n × Fin n :=
  let a := config w k.1 (strand w[k])
  let b := config w k.1 (strandSucc w[k])
  if a < b then (a, b) else (b, a)

theorem crossingPair_lt {n : ℕ} (w : List (Fin (n - 1))) (k : Fin w.length) :
    (crossingPair w k).1 < (crossingPair w k).2 := by
  dsimp only [crossingPair]
  have hne : config w k.1 (strand w[k]) ≠ config w k.1 (strandSucc w[k]) := by
    intro h
    have hinj := (config w k.1).injective h
    have hval : (strand w[k]).1 = (strandSucc w[k]).1 := congrArg Fin.val hinj
    rw [val_strand, val_strandSucc] at hval
    omega
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm

theorem crossingPair_eq_iff {n : ℕ} (w : List (Fin (n - 1))) (k : Fin w.length)
    {p q : Fin n} (hpq : p < q) :
    crossingPair w k = (p, q) ↔
      ({config w k.1 (strand w[k]), config w k.1 (strandSucc w[k])} : Set (Fin n)) = {p, q} := by
  dsimp only [crossingPair]
  set a := config w k.1 (strand w[k])
  set b := config w k.1 (strandSucc w[k])
  split_ifs with h
  · constructor
    · intro heq
      rcases Prod.mk.inj heq with ⟨ha, hb⟩
      rw [← ha, ← hb]
    · intro hset
      have hp : p ∈ ({a, b} : Set (Fin n)) := by rw [hset]; simp
      have hq : q ∈ ({a, b} : Set (Fin n)) := by rw [hset]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exfalso; exact ne_of_lt hpq (hp.trans hq.symm)
      · exact Prod.ext hp.symm hq.symm
      · exfalso; exact absurd (hp ▸ hq ▸ h) (lt_asymm hpq)
      · exfalso; exact ne_of_lt hpq (hp.trans hq.symm)
  · constructor
    · intro heq
      rcases Prod.mk.inj heq with ⟨hb, ha⟩
      rw [← ha, ← hb]
      exact Set.pair_comm _ _
    · intro hset
      have hp : p ∈ ({a, b} : Set (Fin n)) := by rw [hset]; simp
      have hq : q ∈ ({a, b} : Set (Fin n)) := by rw [hset]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exfalso; exact ne_of_lt hpq (hp.trans hq.symm)
      · exfalso; apply h; rw [← hp, ← hq]; exact hpq
      · exact Prod.ext hp.symm hq.symm
      · exfalso; exact ne_of_lt hpq (hp.trans hq.symm)

private lemma invPairs_config_succ_sub {n : ℕ} (w : List (Fin (n - 1))) (k : Fin w.length) :
    invPairs (config w (k.1 + 1))⁻¹ ⊆ insert (crossingPair w k) (invPairs (config w k.1)⁻¹) := by
  intro ⟨p, q⟩ hpq
  simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpq
  rcases hpq with ⟨hpq_lt, hinv⟩
  rw [Finset.mem_insert]
  rw [config_succ, mul_inv_rev, transposition_inv, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply] at hinv
  set x := (config w k.1)⁻¹ p
  set y := (config w k.1)⁻¹ q
  have hxy_ne : x ≠ y := fun h ↦ absurd ((config w k.1).symm.injective h) (ne_of_lt hpq_lt)
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · left
    obtain ⟨hx, hy⟩ := eq_strand_of_transposition_lt hxy hinv
    have hp : config w k.1 (strand w[k]) = p := by
      rw [← hx]; simp [x]
    have hq : config w k.1 (strandSucc w[k]) = q := by
      rw [← hy]; simp [y]
    symm
    rw [crossingPair_eq_iff w k hpq_lt, hp, hq]
  · exact absurd hxy hxy_ne
  · right
    simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hpq_lt, hyx⟩

private lemma invPairs_config_sub_image {n : ℕ} (w : List (Fin (n - 1))) (m : ℕ)
    (hm : m ≤ w.length) :
    invPairs (config w m)⁻¹ ⊆
      (Finset.univ.filter fun k : Fin w.length ↦ k.1 < m).image (crossingPair w) := by
  induction m with
  | zero =>
    intro ⟨p, q⟩ hpq
    simp only [invPairs, config_zero, inv_one, Equiv.Perm.coe_one, id_eq,
      Finset.mem_filter, Finset.mem_univ, true_and] at hpq
    omega
  | succ m ih =>
    have hm' : m < w.length := hm
    have hsub := invPairs_config_succ_sub w ⟨m, hm'⟩
    refine Finset.Subset.trans hsub ?_
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · refine Finset.mem_image.mpr ⟨⟨m, hm'⟩, ?_, rfl⟩
      simp
    · have hmem := ih (Nat.le_of_lt hm') hx
      rcases Finset.mem_image.mp hmem with ⟨k, hk, rfl⟩
      refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega

/-- In a sorting network `S`, every pair of strands `p < q` crosses at a unique step
`k : Fin S.length`. -/
theorem crossingPair_bijective {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S) :
    Function.Bijective (fun k : Fin S.length ↦
      (⟨crossingPair S k, crossingPair_lt S k⟩ : {pq : Fin n × Fin n // pq.1 < pq.2})) := by
  have hcard_dom : Fintype.card (Fin S.length) = n.choose 2 := by
    simp [hS.1]
  have hcard_cod : Fintype.card {pq : Fin n × Fin n // pq.1 < pq.2} = n.choose 2 := by
    rw [Fintype.card_subtype]
    have hrev : (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2) =
        invPairs (Fin.revPerm : Equiv.Perm (Fin n)) := by
      ext ⟨p, q⟩
      simp only [invPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply,
        Fin.rev_lt_rev]
      tauto
    rw [hrev, card_invPairs_revPerm]
  have hsurj : Function.Surjective (fun k : Fin S.length ↦
      (⟨crossingPair S k, crossingPair_lt S k⟩ : {pq : Fin n × Fin n // pq.1 < pq.2})) := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
      ext x; simp [Fin.revPerm]
    have hmem_inv : (p, q) ∈ invPairs (config S S.length)⁻¹ := by
      simp only [invPairs, config, List.take_length, hS.2, hrev_inv, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.rev_lt_rev]
      exact ⟨hpq, hpq⟩
    have hmem_im := invPairs_config_sub_image S S.length le_rfl hmem_inv
    rcases Finset.mem_image.mp hmem_im with ⟨k, _, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_dom.trans hcard_cod.symm⟩

/-- Unique step `f(p, q) : Fin S.length` at which strands `p < q` cross in sorting network `S`. -/
noncomputable def firstCrossing {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (p q : Fin n) (hpq : p < q) : Fin S.length :=
  (Equiv.ofBijective _ (crossingPair_bijective hS)).symm ⟨(p, q), hpq⟩

@[simp]
theorem crossingPair_firstCrossing {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (p q : Fin n) (hpq : p < q) :
    crossingPair S (firstCrossing hS p q hpq) = (p, q) := by
  have h := (Equiv.ofBijective _ (crossingPair_bijective hS)).apply_symm_apply ⟨(p, q), hpq⟩
  exact congrArg Subtype.val h

theorem firstCrossing_eq_iff {n : ℕ} {S : List (Fin (n - 1))} (hS : IsSortingNetwork n S)
    (p q : Fin n) (hpq : p < q) (k : Fin S.length) :
    firstCrossing hS p q hpq = k ↔ crossingPair S k = (p, q) := by
  constructor
  · rintro rfl
    exact crossingPair_firstCrossing hS p q hpq
  · intro hk
    apply (crossingPair_bijective hS).1
    ext <;> simp [hk]

end WiringDiagram

section SignedBraids

/-- The braid `j_1^{σ_1} ⋯ j_m^{σ_m} : BraidGroup n` obtained by assigning signature `σ_k`
to each crossing of a word `w : List (Fin (n - 1))`. -/
def signedBraidWord {n : ℕ} (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) : BraidGroup n :=
  ((List.finRange w.length).map fun k ↦ (sigma w[k]) ^ (σ k).toInt).prod

@[simp]
theorem permHom_signedBraidWord {n : ℕ} (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    permHom n (signedBraidWord w σ) = wordPerm w := by
  have h : ∀ (l : List (Fin w.length)),
      permHom n (l.map fun k ↦ (sigma w[k]) ^ (σ k).toInt).prod =
        (l.map fun k ↦ transposition w[k]).prod := by
    intro l
    induction l with
    | nil => simp
    | cons k t ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, map_zpow, permHom_sigma, ih]
      cases σ k <;> simp
  rw [signedBraidWord, h, wordPerm]
  congr 1
  apply List.ext_getElem <;> simp

theorem signedBraidWord_append {n : ℕ} (u v : List (Fin (n - 1)))
    (σ : Fin (u ++ v).length → Sign) :
    signedBraidWord (u ++ v) σ =
      signedBraidWord u (fun k ↦ σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩) *
        signedBraidWord v (fun k ↦ σ ⟨u.length + k.1, by simp⟩) := by
  rw [signedBraidWord, signedBraidWord, signedBraidWord, ← List.prod_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_finRange, List.length_append] at hi1 hi2
    by_cases h : i < u.length
    · have h1 : i < (List.map (fun k : Fin u.length ↦
          sigma u[k] ^ (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩).toInt)
          (List.finRange u.length)).length := by simpa using h
      rw [List.getElem_append_left h1]
      simp only [List.getElem_map, List.getElem_finRange]
      congr 1
      · simp [List.getElem_append_left h]
    · have hge : u.length ≤ i := Nat.le_of_not_gt h
      have hge' : (List.map (fun k : Fin u.length ↦
          sigma u[k] ^ (σ ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩).toInt)
          (List.finRange u.length)).length ≤ i := by simpa using hge
      rw [List.getElem_append_right hge']
      simp only [List.getElem_map, List.getElem_finRange]
      congr 1
      · simp only [Fin.getElem_fin, Fin.val_cast, List.length_map, List.length_finRange,
          List.getElem_append_right hge]
      · exact congrArg (fun x : Fin (u ++ v).length ↦ (σ x).toInt)
          (Fin.ext (by simp only [List.length_map, List.length_finRange, Fin.val_cast]; omega))

/-- The pure braid in `pureSubgroup n` associated to a sorting loop `S ++ T` and signature `σ`. -/
def sortingLoopBraid {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign) : pureSubgroup n :=
  ⟨signedBraidWord (S ++ T) σ, by
    rw [mem_pureSubgroup, permHom_signedBraidWord, wordPerm_append, hS.2, hT.2]
    ext i
    simp [Fin.revPerm]⟩

/-- Conjugate signed word `(j_1^{σ_1} ⋯ j_m^{σ_m})* = j_m^{-σ_m} ⋯ j_1^{-σ_1}` (Section 4.2). -/
def conjugateSignedWord {n : ℕ} (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    BraidGroup n :=
  signedBraidWord w.reverse fun k ↦ -(σ ⟨w.length - 1 - k.1, by
    have hk : k.1 < w.length := by simpa using k.2
    omega⟩)

/-- Positive braid lift `(w.map sigma).prod` of an unsigned word `w`. -/
def posBraidWord {n : ℕ} (w : List (Fin (n - 1))) : BraidGroup n :=
  (w.map sigma).prod

theorem posBraidWord_eq_signedBraidWord {n : ℕ} (w : List (Fin (n - 1))) :
    posBraidWord w = signedBraidWord w (fun _ ↦ .pos) := by
  unfold posBraidWord signedBraidWord
  congr 1
  apply List.ext_getElem <;> simp

private lemma coxeterMatrixA_three_of_adj {m : ℕ} {i j : Fin m}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    CoxeterMatrix.A m i j = 3 := by
  have hne : i ≠ j := by
    intro h; subst h; omega
  simp only [CoxeterMatrix.A, Matrix.of_apply, hne, ↓reduceIte]
  split_ifs <;> omega

private lemma coxeterMatrixA_two_of_not_adj {m : ℕ} {i j : Fin m}
    (hdiff : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    CoxeterMatrix.A m i j = 2 := by
  have hne : i ≠ j := by
    intro h; subst h; omega
  simp only [CoxeterMatrix.A, Matrix.of_apply, hne, ↓reduceIte]
  split_ifs <;> omega

private lemma posBraidWord_eq_of_isBraidMoveAt {n : ℕ} {i j : Fin (n - 1)}
    {u v : List (Fin (n - 1))}
    (h : CoxeterSystem.IsBraidMoveAt (CoxeterMatrix.A (n - 1)) i j u v) :
    posBraidWord u = posBraidWord v := by
  rw [CoxeterSystem.isBraidMoveAt_iff] at h
  rcases h with ⟨pre, suf, hij, _, rfl, rfl⟩
  simp only [posBraidWord, List.map_append, List.prod_append]
  congr 1
  congr 1
  have hne : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · have hM1 : CoxeterMatrix.A (n - 1) i j = 3 := coxeterMatrixA_three_of_adj hadj
    have hM2 : CoxeterMatrix.A (n - 1) j i = 3 := coxeterMatrixA_three_of_adj hadj.symm
    rw [CoxeterSystem.leftBraidWord_def, CoxeterSystem.leftBraidWord_def, hM1, hM2,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_zero, CoxeterSystem.leftAlternatingWord_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simpa only [mul_assoc] using sigma_braid hadj
  · have hdiff : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    have hM1 : CoxeterMatrix.A (n - 1) i j = 2 := coxeterMatrixA_two_of_not_adj hdiff
    have hM2 : CoxeterMatrix.A (n - 1) j i = 2 := coxeterMatrixA_two_of_not_adj hdiff.symm
    rw [CoxeterSystem.leftBraidWord_def, CoxeterSystem.leftBraidWord_def, hM1, hM2,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_succ, CoxeterSystem.leftAlternatingWord_succ,
      CoxeterSystem.leftAlternatingWord_zero, CoxeterSystem.leftAlternatingWord_zero]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact sigma_mul_sigma_comm hdiff

/-- Any two reduced words for the same permutation have identical positive braid lifts. -/
theorem posBraidWord_eq_of_isReduced {n : ℕ} {w : Equiv.Perm (Fin n)}
    (u v : (permCoxeterSystem n).ReducedWord w) :
    posBraidWord u.1 = posBraidWord v.1 := by
  have hreach := (CoxeterSystem.connected_reducedWordGraph (permCoxeterSystem n) w) u v
  rcases hreach with ⟨p⟩
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rw [CoxeterSystem.reducedWordGraph_adj_iff] at hadj
    rcases hadj with ⟨m, hm⟩
    rw [CoxeterSystem.isBraidMoveOfLen_iff_exists_isBraidMoveAt] at hm
    rcases hm with ⟨i, j, _, hmove⟩
    exact (posBraidWord_eq_of_isBraidMoveAt hmove).trans ih

end SignedBraids

section BraidDistanceAndConstructions

/-- Number of braid moves (`m = 3` edges in `A_{n-1}`) along a walk in the reduced-word graph. -/
noncomputable def braidMoveCount {n : ℕ} {w : Equiv.Perm (Fin n)} :
    ∀ {u v : (permCoxeterSystem n).ReducedWord w},
      ((permCoxeterSystem n).reducedWordGraph w).Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := mid) _ p => by
    classical
    exact (if CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 u.1 mid.1
      then 1 else 0) + braidMoveCount p

@[simp]
theorem braidMoveCount_nil {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u : (permCoxeterSystem n).ReducedWord w} :
    braidMoveCount
      (SimpleGraph.Walk.nil : ((permCoxeterSystem n).reducedWordGraph w).Walk u u) = 0 :=
  rfl

@[simp]
theorem braidMoveCount_cons {n : ℕ} {w : Equiv.Perm (Fin n)}
    {u mid v : (permCoxeterSystem n).ReducedWord w}
    (hadj : ((permCoxeterSystem n).reducedWordGraph w).Adj u mid)
    (p : ((permCoxeterSystem n).reducedWordGraph w).Walk mid v) :
    by
      classical
      exact braidMoveCount (SimpleGraph.Walk.cons hadj p) =
        (if CoxeterSystem.IsBraidMoveOfLen (CoxeterMatrix.A (n - 1)) 3 u.1 mid.1
          then 1 else 0) + braidMoveCount p := by
  classical
  rfl

/-- Minimal number of braid moves `⟨S, T⟩` in a path connecting sorting networks `S` and `T`
(Definition 4). -/
noncomputable def braidMoveDistance {n : ℕ} {S T : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hT : IsSortingNetwork n T) : ℕ :=
  sInf {k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
    (Fin.revPerm : Equiv.Perm (Fin n))).Walk hS.toReducedWord hT.toReducedWord,
      braidMoveCount p = k}

/-- Inversion sign vector `inv(p) ∈ {±1}^N` of a permutation `p : Equiv.Perm (Fin n)`
indexed by ordered pairs `i < j` (Definition 2): `+1` if `p(i) > p(j)` and `-1` if `p(i) < p(j)`. -/
def inversionSignVec {n : ℕ} (p : Equiv.Perm (Fin n))
    (pq : {pq : Fin n × Fin n // pq.1 < pq.2}) : Sign :=
  if p pq.1.2 < p pq.1.1 then .pos else .neg

/-- Algebraic sorting braid `A(S, σ) = j_1^{σ_1} ⋯ j_N^{σ_N} (n - j_1)^{-σ_1} ⋯ (n - j_N)^{-σ_N}`
(Definition 5). -/
def asbWord {n : ℕ} (S : List (Fin (n - 1))) (σ : Fin S.length → Sign) : BraidGroup n :=
  signedBraidWord S σ * signedBraidWord (S.map Fin.rev) fun k ↦ -(σ ⟨k.1, by
    simpa using k.2⟩)

/-- Dynamic sorting braid `D(S, σ) = S(σ) S(-σ)` (Definition 6). -/
def dsbWord {n : ℕ} (S : List (Fin (n - 1))) (σ : Fin S.length → Sign) : BraidGroup n :=
  signedBraidWord S σ * signedBraidWord S fun k ↦ -(σ k)

/-- A sorting network `S` is *slim* if for every signature `σ`, the dynamic sorting braid
`D(S, σ)` is trivial in `BraidGroup n` (Definition 7). -/
def IsSlim {n : ℕ} (S : List (Fin (n - 1))) : Prop :=
  IsSortingNetwork n S ∧ ∀ σ : Fin S.length → Sign, dsbWord S σ = 1

end BraidDistanceAndConstructions

section UnfoldingAPI

theorem Sign.toInt_def (s : Sign) :
    s.toInt = match s with | .pos => 1 | .neg => -1 := by
  cases s <;> rfl

theorem wordPerm_def {n : ℕ} (w : List (Fin (n - 1))) :
    wordPerm w = (w.map transposition).prod := rfl

theorem IsSortingNetwork_def (n : ℕ) (S : List (Fin (n - 1))) :
    IsSortingNetwork n S ↔
      S.length = n.choose 2 ∧ wordPerm S = (Fin.revPerm : Equiv.Perm (Fin n)) := Iff.rfl

theorem IsSortingNetwork.toReducedWord_def {n : ℕ} {S : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) :
    hS.toReducedWord = ⟨S, (isSortingNetwork_iff_isReduced S).mp hS⟩ := rfl

theorem conjugateNetwork_def {n : ℕ} (S : List (Fin (n - 1))) :
    conjugateNetwork S = S.reverse := rfl

theorem standardSortingNetwork_zero : standardSortingNetwork 0 = [] := rfl

theorem standardSortingNetwork_one : standardSortingNetwork 1 = [] := rfl

theorem standardSortingNetwork_succ_succ (m : ℕ) :
    standardSortingNetwork (m + 2) =
      List.finRange (m + 1) ++
        (standardSortingNetwork (m + 1)).map (fun i : Fin m ↦ i.castSucc) := rfl

theorem config_def {n : ℕ} (w : List (Fin (n - 1))) (k : ℕ) :
    config w k = wordPerm (w.take k) := rfl

theorem invPairs_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    invPairs π =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1 := rfl

theorem crossingPair_def {n : ℕ} (w : List (Fin (n - 1))) (k : Fin w.length) :
    crossingPair w k =
      let a := config w k.1 (strand w[k])
      let b := config w k.1 (strandSucc w[k])
      if a < b then (a, b) else (b, a) := rfl

theorem signedBraidWord_def {n : ℕ} (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    signedBraidWord w σ =
      ((List.finRange w.length).map fun k ↦ (sigma w[k]) ^ (σ k).toInt).prod := rfl

theorem sortingLoopBraid_def {n : ℕ} (S : List (Fin (n - 1))) (hS : IsSortingNetwork n S)
    (T : List (Fin (n - 1))) (hT : IsSortingNetwork n T)
    (σ : Fin (S ++ T).length → Sign) :
    (sortingLoopBraid S hS T hT σ : BraidGroup n) = signedBraidWord (S ++ T) σ := rfl

theorem conjugateSignedWord_def {n : ℕ} (w : List (Fin (n - 1))) (σ : Fin w.length → Sign) :
    conjugateSignedWord w σ =
      signedBraidWord w.reverse fun k ↦ -(σ ⟨w.length - 1 - k.1, by
        have hk : k.1 < w.length := by simpa using k.2
        omega⟩) := rfl

theorem braidMoveDistance_def {n : ℕ} {S T : List (Fin (n - 1))}
    (hS : IsSortingNetwork n S) (hT : IsSortingNetwork n T) :
    braidMoveDistance hS hT =
      sInf {k : ℕ | ∃ p : ((permCoxeterSystem n).reducedWordGraph
        (Fin.revPerm : Equiv.Perm (Fin n))).Walk hS.toReducedWord hT.toReducedWord,
          braidMoveCount p = k} := rfl

theorem inversionSignVec_def {n : ℕ} (p : Equiv.Perm (Fin n))
    (pq : {pq : Fin n × Fin n // pq.1 < pq.2}) :
    inversionSignVec p pq = if p pq.1.2 < p pq.1.1 then .pos else .neg := rfl

theorem asbWord_def {n : ℕ} (S : List (Fin (n - 1))) (σ : Fin S.length → Sign) :
    asbWord S σ = signedBraidWord S σ * signedBraidWord (S.map Fin.rev) fun k ↦ -(σ ⟨k.1, by
      simpa using k.2⟩) := rfl

theorem dsbWord_def {n : ℕ} (S : List (Fin (n - 1))) (σ : Fin S.length → Sign) :
    dsbWord S σ = signedBraidWord S σ * signedBraidWord S fun k ↦ -(σ k) := rfl

theorem coe_borromeanBraid_def :
    (borromeanBraid : BraidGroup 3) = (sigma (0 : Fin 2) * (sigma (1 : Fin 2))⁻¹) ^ 3 := rfl

theorem IsUnlinked_iff {n : ℕ} (β : pureSubgroup n) :
    IsUnlinked β ↔ ∀ (i j : Fin n) (hij : i < j), linkingNumber β i j hij = 0 := Iff.rfl

theorem milnorThree_def {n : ℕ} (β : pureSubgroup n) (i j l : Fin n)
    (hij : i < j) (hjl : j < l) :
    milnorThree β i j l hij hjl = milnorInvariant β (tripleOrderEmb i j l hij hjl) := rfl

theorem milnorInvariant_def {n : ℕ} (p : pureSubgroup n) {m : ℕ}
    (f : Fin (m + 1) ↪o Fin n) :
    milnorInvariant p f = milnorTopInvariant (forgetStrandsHom f p) := rfl

theorem milnorTopInvariant_def {k : ℕ} (q : pureSubgroup (k + 1)) :
    milnorTopInvariant q =
      (magnusUpperRep k ((pureBraidCombingEquiv k).symm q).left :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) 0 (Fin.last k) := rfl

end UnfoldingAPI

end Papers.arxiv_2104_12715
