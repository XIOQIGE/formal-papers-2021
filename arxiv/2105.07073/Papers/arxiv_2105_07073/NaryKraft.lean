module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis S. Xezonakis, Svoronos Leivadaros,
   "N-ary Huffman Encoding Using High-Degree Trees -- A Performance Comparison",
   arXiv:2105.07073, https://arxiv.org/abs/2105.07073. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.InformationTheory.Coding.KraftMcMillan
public import Papers.arxiv_2105_07073.Coding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N-ary Kraft Converse and Prefix-Free Codebook Realization as Full N-ary Trees

Generalizes the constructive binary Kraft converse of `CslibFrontier.Algorithms.Lean.Huffman.Kraft`
to arbitrary alphabet degree `n ≥ 2` (`Fin n`), combining with Mathlib's $D$-ary Kraft and
Kraft–McMillan inequalities (`Mathlib.InformationTheory.Coding.Kraft`, `KraftMcMillan`) and
realizing every finite prefix-free or uniquely decodable `n`-ary codebook as a full
`NaryTree n (Option α)` with identical weighted path length.

## Main definitions

* `digitsOfNat`, `natOfDigits`: MSB-first fixed-width base-`n` representation on `Fin n`.
* `naryKraftAssign`: constructive base-`n` interval codeword assignment.
* `fullTreeOfNaryCodebook`: realizes any prefix-free `n`-ary codebook as a full
  `NaryTree n (Option α)` padded with zero-weight placeholder leaves (`none`).

## Main results

* `exists_isPrefixFree_nary_of_kraft_nat`: integer-scaled `n`-ary Kraft converse.
* `exists_isPrefixFree_nary_iff_kraft_le_one`: finite `n`-ary Kraft theorem.
* `exists_fullNaryTree_of_isPrefixFree`: every finite injective prefix-free `n`-ary code is
  realized with exact weighted path length by a full `NaryTree n (Option α)`.
* `exists_fullNaryTree_of_isUniquelyDecodable`: every finite injective uniquely decodable `n`-ary
  code is realized with exact weighted path length by a full `NaryTree n (Option α)`.
-/

public section

namespace Papers.arxiv_2105_07073

open Cslib.Algorithms.Lean.Huffman

/-! ## Base-`n` fixed-width representation and `n`-ary Kraft converse -/

/-- Most-significant-digit-first `k`-digit base-`n` representation of `q % n ^ k` (`0 < n`). -/
def digitsOfNat (n : ℕ) (hn : 0 < n) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | k + 1, q => digitsOfNat n hn k (q / n) ++ [⟨q % n, Nat.mod_lt q hn⟩]

/-- Natural number represented by a most-significant-digit-first list of base-`n` digits. -/
def natOfDigits (n : ℕ) (ds : List (Fin n)) : ℕ :=
  ds.foldl (fun acc d ↦ n * acc + d.val) 0

@[simp] theorem length_digitsOfNat (n : ℕ) (hn : 0 < n) (k q : ℕ) :
    (digitsOfNat n hn k q).length = k := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => simp [digitsOfNat, ih]

private theorem foldl_digitStep_eq (n : ℕ) (ds : List (Fin n)) (acc : ℕ) :
    ds.foldl (fun a d ↦ n * a + d.val) acc = acc * n ^ ds.length + natOfDigits n ds := by
  induction ds generalizing acc with
  | nil => simp [natOfDigits]
  | cons d ds ih =>
    have h0 : natOfDigits n (d :: ds) = d.val * n ^ ds.length + natOfDigits n ds := by
      simpa [natOfDigits] using ih d.val
    simp only [List.foldl_cons, List.length_cons, ih, h0, Nat.pow_succ]
    ring

theorem natOfDigits_append (n : ℕ) (u v : List (Fin n)) :
    natOfDigits n (u ++ v) = natOfDigits n u * n ^ v.length + natOfDigits n v := by
  unfold natOfDigits
  rw [List.foldl_append]
  exact foldl_digitStep_eq n v (natOfDigits n u)

theorem natOfDigits_lt_pow (n : ℕ) (ds : List (Fin n)) :
    natOfDigits n ds < n ^ ds.length := by
  induction ds with
  | nil => simp [natOfDigits]
  | cons d ds ih =>
    have h0 : natOfDigits n (d :: ds) = d.val * n ^ ds.length + natOfDigits n ds := by
      simpa [natOfDigits] using foldl_digitStep_eq n ds d.val
    rw [h0, List.length_cons, Nat.pow_succ]
    have hmul : (d.val + 1) * n ^ ds.length ≤ n * n ^ ds.length :=
      Nat.mul_le_mul_right _ d.isLt
    rw [Nat.add_mul, one_mul] at hmul
    rw [mul_comm (n ^ ds.length) n]
    omega

theorem natOfDigits_digitsOfNat {n : ℕ} (hn : 0 < n) {k q : ℕ} (hq : q < n ^ k) :
    natOfDigits n (digitsOfNat n hn k q) = q := by
  induction k generalizing q with
  | zero =>
    simp only [Nat.pow_zero, Nat.lt_one_iff] at hq
    subst hq
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at hq
    have hq_div : q / n < n ^ k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hlast : natOfDigits n [⟨q % n, Nat.mod_lt q hn⟩] = q % n := by
      simp [natOfDigits]
    rw [digitsOfNat, natOfDigits_append, ih hq_div, List.length_singleton, Nat.pow_one, hlast]
    have hdm := Nat.div_add_mod q n
    rw [mul_comm] at hdm
    exact hdm

private def naryStart (n L : ℕ) (c : List (Fin n)) : ℕ :=
  natOfDigits n c * n ^ (L - c.length)

private theorem naryStart_bounds_of_prefix {n L : ℕ} (hn : 0 < n) {c₁ c₂ : List (Fin n)}
    (hpref : c₁ <+: c₂) (hc₂ : c₂.length ≤ L) :
    naryStart n L c₁ ≤ naryStart n L c₂ ∧
      naryStart n L c₂ < naryStart n L c₁ + n ^ (L - c₁.length) := by
  rcases hpref with ⟨t, rfl⟩
  simp only [List.length_append] at hc₂
  have hsub : L - c₁.length = t.length + (L - (c₁.length + t.length)) := by omega
  have hexp : naryStart n L (c₁ ++ t) =
      naryStart n L c₁ + natOfDigits n t * n ^ (L - (c₁.length + t.length)) := by
    unfold naryStart
    rw [natOfDigits_append, List.length_append, hsub, Nat.pow_add]
    ring
  have hlt : natOfDigits n t * n ^ (L - (c₁.length + t.length)) < n ^ (L - c₁.length) := by
    rw [hsub, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (natOfDigits_lt_pow n t) (Nat.pow_pos hn)
  rw [hexp]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt _⟩

/-- Assign consecutive base-`n` subinterval codewords of lengths `ℓ` inside `[0, n ^ L)` to a list
of symbols sorted in nondecreasing order of `ℓ`. -/
def naryKraftAssign {α : Type*} (n : ℕ) (hn : 0 < n) (L : ℕ) (ℓ : α → ℕ) :
    ℕ → List α → List (α × List (Fin n))
  | _, [] => []
  | offset, a :: xs =>
    let step := n ^ (L - ℓ a)
    (a, digitsOfNat n hn (ℓ a) (offset / step)) :: naryKraftAssign n hn L ℓ (offset + step) xs

@[simp] theorem map_fst_naryKraftAssign {α : Type*} (n : ℕ) (hn : 0 < n) (L : ℕ) (ℓ : α → ℕ)
    (offset : ℕ) (xs : List α) : (naryKraftAssign n hn L ℓ offset xs).map Prod.fst = xs := by
  induction xs generalizing offset with
  | nil => rfl
  | cons a xs ih => simp [naryKraftAssign, ih]

theorem length_snd_of_mem_naryKraftAssign {α : Type*} {n : ℕ} {hn : 0 < n} {L : ℕ} {ℓ : α → ℕ}
    {offset : ℕ} {xs : List α} {p : α × List (Fin n)}
    (hp : p ∈ naryKraftAssign n hn L ℓ offset xs) :
    p.2.length = ℓ p.1 := by
  induction xs generalizing offset with
  | nil => cases hp
  | cons a xs ih =>
    rcases List.mem_cons.mp hp with rfl | htail
    · simp [length_digitsOfNat]
    · exact ih htail

private theorem naryKraftAssign_spec {α : Type*} {n : ℕ} (hn : 0 < n) {L : ℕ} {ℓ : α → ℕ}
    (xs : List α) (offset : ℕ)
    (hL : ∀ x ∈ xs, ℓ x ≤ L)
    (hpw : xs.Pairwise fun x y ↦ ℓ x ≤ ℓ y)
    (hdvd : ∀ x ∈ xs, n ^ (L - ℓ x) ∣ offset)
    (hsum : offset + (xs.map fun x ↦ n ^ (L - ℓ x)).sum ≤ n ^ L) :
    (∀ p ∈ naryKraftAssign n hn L ℓ offset xs,
      offset ≤ naryStart n L p.2 ∧
        naryStart n L p.2 + n ^ (L - ℓ p.1) ≤
          offset + (xs.map fun x ↦ n ^ (L - ℓ x)).sum) ∧
      ((naryKraftAssign n hn L ℓ offset xs).map Prod.snd).Pairwise
        (fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) := by
  induction xs generalizing offset with
  | nil => simp [naryKraftAssign]
  | cons a xs ih =>
    simp only [List.pairwise_cons, List.map_cons, List.sum_cons] at hpw hsum
    have haL : ℓ a ≤ L := hL a List.mem_cons_self
    have ha_dvd : n ^ (L - ℓ a) ∣ offset := hdvd a List.mem_cons_self
    have hstep_pos : 0 < n ^ (L - ℓ a) := Nat.pow_pos hn
    have hq_lt : offset / n ^ (L - ℓ a) < n ^ ℓ a := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, Nat.sub_add_cancel haL]
      omega
    have hca_len : (digitsOfNat n hn (ℓ a) (offset / n ^ (L - ℓ a))).length = ℓ a :=
      length_digitsOfNat _ _ _ _
    have hca_start : naryStart n L (digitsOfNat n hn (ℓ a) (offset / n ^ (L - ℓ a))) = offset := by
      unfold naryStart
      rw [hca_len, natOfDigits_digitsOfNat hn hq_lt, Nat.div_mul_cancel ha_dvd]
    have hL' : ∀ x ∈ xs, ℓ x ≤ L := fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    have hdvd' : ∀ x ∈ xs, n ^ (L - ℓ x) ∣ offset + n ^ (L - ℓ a) := fun x hx ↦
      Nat.dvd_add (hdvd x (List.mem_cons_of_mem a hx))
        (Nat.pow_dvd_pow n (Nat.sub_le_sub_left (hpw.1 x hx) L))
    rcases ih (offset + n ^ (L - ℓ a)) hL' hpw.2 hdvd' (by omega) with ⟨hbds, hpw_tail⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [naryKraftAssign, List.mem_cons, List.map_cons, List.sum_cons] at hp ⊢
      rcases hp with rfl | htail
      · dsimp only
        rw [hca_start]
        exact ⟨le_rfl, by omega⟩
      · rcases hbds p htail with ⟨hlo, hhi⟩
        exact ⟨by omega, by omega⟩
    · simp only [naryKraftAssign, List.map_cons, List.pairwise_cons, List.forall_mem_map]
      refine ⟨fun p hp ↦ ?_, hpw_tail⟩
      have hp_L : p.2.length ≤ L := (length_snd_of_mem_naryKraftAssign hp).symm ▸
        hL' p.1 (map_fst_naryKraftAssign n hn L ℓ (offset + n ^ (L - ℓ a)) xs ▸
          List.mem_map_of_mem hp)
      rcases hbds p hp with ⟨hp_lo, _⟩
      exact ⟨fun h ↦ by
          have := (naryStart_bounds_of_prefix hn h hp_L).2
          rw [hca_start, hca_len] at this
          omega,
        fun h ↦ by
          have := (naryStart_bounds_of_prefix hn h (hca_len ▸ haL)).1
          rw [hca_start] at this
          omega⟩

/-- **Integer-Scaled `n`-ary Kraft Converse**: if `s : Finset α` and `ℓ : α → ℕ` satisfy
`∀ a ∈ s, ℓ a ≤ L` and `∑ a ∈ s, n ^ (L - ℓ a) ≤ n ^ L` (`2 ≤ n`), then there exists an injective
prefix-free `n`-ary code on `s` whose codewords have exact lengths `ℓ`. -/
theorem exists_isPrefixFree_nary_of_kraft_nat {α : Type*} {n : ℕ} (hn : 2 ≤ n) (s : Finset α)
    (ℓ : α → ℕ) (L : ℕ) (hL : ∀ a ∈ s, ℓ a ≤ L)
    (hkraft : (∑ a ∈ s, n ^ (L - ℓ a)) ≤ n ^ L) :
    ∃ code : α → List (Fin n),
      Set.InjOn code (s : Set α) ∧
      InformationTheory.IsPrefixFree (code '' (s : Set α)) ∧
      ∀ a ∈ s, (code a).length = ℓ a := by
  classical
  have hn_pos : 0 < n := by omega
  let sorted := s.toList.mergeSort fun a b ↦ decide (ℓ a ≤ ℓ b)
  have hperm : sorted.Perm s.toList := List.mergeSort_perm s.toList _
  have hpw_sorted : sorted.Pairwise fun a b ↦ ℓ a ≤ ℓ b := by
    simpa [decide_eq_true_eq] using List.pairwise_mergeSort (le := fun a b ↦ decide (ℓ a ≤ ℓ b))
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hab hbc)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) s.toList
  have hL_sorted : ∀ a ∈ sorted, ℓ a ≤ L := fun a ha ↦
    hL a (Finset.mem_toList.mp (hperm.subset ha))
  have hsum_sorted : 0 + (sorted.map fun x ↦ n ^ (L - ℓ x)).sum ≤ n ^ L := by
    simpa [(hperm.map _).sum_eq] using hkraft
  let pairs := naryKraftAssign n hn_pos L ℓ 0 sorted
  have hspec := (naryKraftAssign_spec hn_pos sorted 0 hL_sorted hpw_sorted
    (fun _ _ ↦ Nat.dvd_zero _) hsum_sorted).2
  have hfst : pairs.map Prod.fst = sorted := map_fst_naryKraftAssign n hn_pos L ℓ 0 sorted
  let code : α → List (Fin n) := fun a ↦
    match pairs.find? fun p ↦ p.1 == a with
    | some p => p.2
    | none => []
  have hcode_mem : ∀ a ∈ s, (a, code a) ∈ pairs := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hfst ▸ hperm.symm.subset (Finset.mem_toList.mpr ha))
    cases hfind : pairs.find? fun q ↦ q.1 == p.1 with
    | none => exact absurd (List.find?_eq_none.mp hfind p hp) (by simp)
    | some q =>
      obtain ⟨q1, q2⟩ := q
      obtain rfl : q1 = p.1 := by simpa using List.find?_some hfind
      simpa only [code, hfind] using List.mem_of_find?_eq_some hfind
  have hnc : ∀ {a b : α}, a ∈ s → b ∈ s → code a <+: code b → a = b := fun ha hb hpref ↦
    by_contra fun hne ↦ (CodeTree.pairwise_rel_of_ne (fun h ↦ ⟨h.2, h.1⟩)
      (List.pairwise_map.mp hspec) (hcode_mem _ ha) (hcode_mem _ hb)
      (fun h ↦ hne (Prod.mk.inj h).1)).1 hpref
  refine ⟨code, fun _ ha _ hb hEq ↦ hnc ha hb (hEq ▸ List.prefix_refl _), ?_,
    fun a ha ↦ length_snd_of_mem_naryKraftAssign (hcode_mem a ha)⟩
  rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hpref
  exact congrArg code (hnc ha hb hpref)

/-- **Finite `n`-ary Kraft Theorem** (`2 ≤ n`): a finite symbol set `s` admits an injective
prefix-free `n`-ary code with codeword lengths `ℓ` if and only if
`∑ a ∈ s, (1 / n : ℝ) ^ ℓ a ≤ 1`. -/
theorem exists_isPrefixFree_nary_iff_kraft_le_one {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (s : Finset α) (ℓ : α → ℕ) :
    (∃ code : α → List (Fin n),
      Set.InjOn code (s : Set α) ∧
      InformationTheory.IsPrefixFree (code '' (s : Set α)) ∧
      ∀ a ∈ s, (code a).length = ℓ a) ↔
      (∑ a ∈ s, (1 / (n : ℝ)) ^ ℓ a) ≤ 1 := by
  classical
  constructor
  · rintro ⟨code, hinj, hpf, hlen⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hS : InformationTheory.IsPrefixFree
        ((s.image code : Finset (List (Fin n))) : Set (List (Fin n))) := by
      simpa [Finset.coe_image] using hpf
    have hkraft := hS.finsetSum_one_div_card_pow_length_le_one
    rw [Fintype.card_fin, Finset.sum_image hinj] at hkraft
    exact (Finset.sum_congr rfl fun a ha ↦ by rw [hlen a ha]).symm.trans_le hkraft
  · intro hkraft
    let L : ℕ := s.sup ℓ
    have hL : ∀ a ∈ s, ℓ a ≤ L := fun _ ha ↦ Finset.le_sup ha
    refine exists_isPrefixFree_nary_of_kraft_nat hn s ℓ L hL ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast_mul : ((∑ a ∈ s, n ^ (L - ℓ a) : ℕ) : ℝ) =
        (n : ℝ) ^ L * ∑ a ∈ s, (1 / (n : ℝ)) ^ ℓ a := by
      change (Nat.castAddMonoidHom ℝ) _ = (AddMonoidHom.mulLeft ((n : ℝ) ^ L)) _
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun a ha ↦ by simp [pow_sub₀ (n : ℝ) hn_ne (hL a ha)]
    exact_mod_cast hcast_mul.trans_le (mul_le_of_le_one_right (by positivity) hkraft)

/-! ## Realizing any prefix-free `n`-ary codebook as a full `NaryTree n (Option α)` -/

private def filterByHead {α : Type*} {n : ℕ} (i : Fin n) (table : List (α × List (Fin n))) :
    List (α × List (Fin n)) :=
  table.filterMap fun p ↦
    match p.2 with
    | [] => none
    | j :: rest => if j = i then some (p.1, rest) else none

/-- Build a full `NaryTree n (Option α)` realizing a prefix-free `n`-ary codebook of maximum
codeword length `≤ L`, padding all unused branches with zero-weight placeholder leaves (`none`). -/
def fullTreeOfNaryCodebook {α : Type*} (n : ℕ) :
    ℕ → List (α × List (Fin n)) → NaryTree n (Option α)
  | L, table =>
    match table.find? fun p ↦ p.2.isEmpty with
    | some p => .leaf (some p.1)
    | none =>
      match L with
      | 0 => .leaf none
      | L' + 1 => .node fun i ↦ fullTreeOfNaryCodebook n L' (filterByHead i table)

private theorem pairwise_filterByHead {α : Type*} {n : ℕ} (i : Fin n)
    {table : List (α × List (Fin n))}
    (hpw : (table.map Prod.snd).Pairwise fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁) :
    ((filterByHead i table).map Prod.snd).Pairwise fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁ := by
  induction table with
  | nil => simp [filterByHead]
  | cons p ps ih =>
    simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map] at hpw
    rcases p with ⟨a, c⟩
    cases c with
    | nil =>
      simpa [filterByHead] using ih hpw.2
    | cons j rest =>
      by_cases hji : j = i
      · subst hji
        simp only [filterByHead, List.filterMap_cons, ↓reduceIte, List.map_cons,
          List.pairwise_cons, List.forall_mem_map]
        refine ⟨fun q hq ↦ ?_, ih hpw.2⟩
        simp only [List.mem_filterMap] at hq
        rcases hq with ⟨⟨b, d⟩, hbd, hsome⟩
        cases d with
        | nil => simp at hsome
        | cons k rest' =>
          by_cases hkj : k = j
          · subst hkj
            simp only [↓reduceIte, Option.some.injEq] at hsome
            subst hsome
            have hcmp := hpw.1 (b, k :: rest') hbd
            exact ⟨fun hp ↦ hcmp.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
              fun hp ↦ hcmp.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩
          · simp [hkj] at hsome
      · simpa [filterByHead, hji] using ih hpw.2

private theorem flatMap_filterByHead_perm {α : Type*} {n : ℕ} {table : List (α × List (Fin n))}
    (hnonnil : ∀ p ∈ table, p.2 ≠ []) :
    ((List.finRange n).flatMap fun i ↦
      (filterByHead i table).map fun p ↦ (p.1, i :: p.2)).Perm table := by
  induction table with
  | nil =>
    have hnil : ((List.finRange n).flatMap fun i ↦
        (filterByHead i ([] : List (α × List (Fin n)))).map fun p ↦ (p.1, i :: p.2)) = [] := by
      simp [filterByHead]
    rw [hnil]
  | cons p ps ih =>
    rcases p with ⟨a, c⟩
    cases c with
    | nil => exact absurd rfl (hnonnil (a, []) List.mem_cons_self)
    | cons j rest =>
      have hps : ∀ q ∈ ps, q.2 ≠ [] := fun q hq ↦ hnonnil q (List.mem_cons_of_mem _ hq)
      have hih := ih hps
      have hmem : j ∈ List.finRange n := List.mem_finRange j
      rcases List.append_of_mem hmem with ⟨l₁, l₂, hl⟩
      have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
      rw [hl, List.nodup_append] at hnodup
      have hj_not_l₁ : j ∉ l₁ := fun h ↦ hnodup.2.2 j h j List.mem_cons_self rfl
      have hj_not_l₂ : j ∉ l₂ := (List.nodup_cons.mp hnodup.2.1).1
      have hcongr_off : ∀ {L : List (Fin n)}, j ∉ L →
          (L.flatMap fun i ↦ (filterByHead i ((a, j :: rest) :: ps)).map fun q ↦ (q.1, i :: q.2)) =
            L.flatMap fun i ↦ (filterByHead i ps).map fun q ↦ (q.1, i :: q.2) := by
        intro L hnot
        refine List.flatMap_congr fun i hi ↦ ?_
        have hne : j ≠ i := fun heq ↦ hnot (heq ▸ hi)
        simp [filterByHead, hne]
      have hhead : ((filterByHead j ((a, j :: rest) :: ps)).map fun q ↦ (q.1, j :: q.2)) =
          (a, j :: rest) :: (filterByHead j ps).map fun q ↦ (q.1, j :: q.2) := by
        simp [filterByHead]
      rw [hl] at hih ⊢
      simp only [List.flatMap_append, List.flatMap_cons] at hih
      simp only [List.flatMap_append, List.flatMap_cons, hcongr_off hj_not_l₁,
        hcongr_off hj_not_l₂, hhead, List.cons_append]
      exact List.perm_middle.trans (List.Perm.cons (a, j :: rest) hih)

private theorem sum_map_finRange_kraft {n : ℕ} {γ : Type*} [AddCommMonoid γ] (f : Fin n → γ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h1 : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := rfl
  rw [Finset.sum, h1, Multiset.map_coe, Multiset.sum_coe]

private theorem sum_flatMap_kraft {γ δ : Type*} [AddCommMonoid δ] (l : List γ) (f : γ → List δ) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem fullTreeOfNaryCodebook_spec {α β : Type*} [AddCommMonoid β] (n : ℕ) (w : α → β)
    (L : ℕ) (table : List (α × List (Fin n)))
    (hpw : (table.map Prod.snd).Pairwise fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁)
    (hL : ∀ p ∈ table, p.2.length ≤ L) :
    (fullTreeOfNaryCodebook n L table).symbolLeaves.Perm (table.map Prod.fst) ∧
      (fullTreeOfNaryCodebook n L table).weightedPathLength (NaryTree.optWeight w) =
        (table.map fun p ↦ p.2.length • w p.1).sum := by
  induction L generalizing table with
  | zero =>
    cases hfind : table.find? fun p ↦ p.2.isEmpty with
    | some p =>
      have hp_mem : p ∈ table := List.mem_of_find?_eq_some hfind
      have hp_nil : p.2 = [] := by simpa using List.find?_some hfind
      have hsingle : table = [p] := by
        cases table with
        | nil => cases hp_mem
        | cons x xs =>
          simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map] at hpw
          rcases List.mem_cons.mp hp_mem with rfl | hxs
          · cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso
              exact (hpw.1 y List.mem_cons_self).1 (hp_nil ▸ List.nil_prefix)
          · exfalso
            exact (hpw.1 p hxs).2 (hp_nil ▸ List.nil_prefix)
      subst hsingle
      simp [fullTreeOfNaryCodebook, hfind, hp_nil]
    | none =>
      have hnil : table = [] := by
        cases table with
        | nil => rfl
        | cons p ps =>
          exfalso
          have h0 : p.2.length ≤ 0 := hL p List.mem_cons_self
          have hemp : p.2.isEmpty = true := by
            cases hc : p.2 with
            | nil => rfl
            | cons _ _ => simp [hc] at h0
          exact absurd hemp (by simpa using List.find?_eq_none.mp hfind p List.mem_cons_self)
      subst hnil
      simp [fullTreeOfNaryCodebook]
  | succ L' ih =>
    cases hfind : table.find? fun p ↦ p.2.isEmpty with
    | some p =>
      have hp_mem : p ∈ table := List.mem_of_find?_eq_some hfind
      have hp_nil : p.2 = [] := by simpa using List.find?_some hfind
      have hsingle : table = [p] := by
        cases table with
        | nil => cases hp_mem
        | cons x xs =>
          simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map] at hpw
          rcases List.mem_cons.mp hp_mem with rfl | hxs
          · cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso
              exact (hpw.1 y List.mem_cons_self).1 (hp_nil ▸ List.nil_prefix)
          · exfalso
            exact (hpw.1 p hxs).2 (hp_nil ▸ List.nil_prefix)
      subst hsingle
      simp [fullTreeOfNaryCodebook, hfind, hp_nil]
    | none =>
      have hnonnil : ∀ p ∈ table, p.2 ≠ [] := by
        intro p hp hnil
        have := List.find?_eq_none.mp hfind p hp
        simp [hnil] at this
      have hsub_L : ∀ i p, p ∈ filterByHead i table → p.2.length ≤ L' := by
        intro i p hp
        simp only [filterByHead, List.mem_filterMap] at hp
        rcases hp with ⟨⟨a, c⟩, hmem, hsome⟩
        cases c with
        | nil => simp at hsome
        | cons j rest =>
          by_cases hji : j = i
          · subst hji
            simp only [↓reduceIte, Option.some.injEq] at hsome
            subst hsome
            have := hL (a, j :: rest) hmem
            simp only [List.length_cons] at this
            dsimp only
            omega
          · simp [hji] at hsome
      have hih : ∀ i : Fin n,
          (fullTreeOfNaryCodebook n L' (filterByHead i table)).symbolLeaves.Perm
              ((filterByHead i table).map Prod.fst) ∧
            (fullTreeOfNaryCodebook n L' (filterByHead i table)).weightedPathLength
                (NaryTree.optWeight w) =
              ((filterByHead i table).map fun p ↦ p.2.length • w p.1).sum :=
        fun i ↦ ih (filterByHead i table) (pairwise_filterByHead i hpw) (hsub_L i)
      have hpart := flatMap_filterByHead_perm hnonnil
      have htree_eq : fullTreeOfNaryCodebook n (L' + 1) table =
          .node fun i ↦ fullTreeOfNaryCodebook n L' (filterByHead i table) := by
        simp [fullTreeOfNaryCodebook, hfind]
      rw [htree_eq]
      constructor
      · have hsym_node :
            (NaryTree.node fun i ↦
                fullTreeOfNaryCodebook n L' (filterByHead i table)).symbolLeaves =
              (List.finRange n).flatMap fun i ↦
                (fullTreeOfNaryCodebook n L' (filterByHead i table)).symbolLeaves :=
          NaryTree.symbolLeaves_node _
        rw [hsym_node]
        have hperm1 :
            ((List.finRange n).flatMap fun i ↦
                (fullTreeOfNaryCodebook n L' (filterByHead i table)).symbolLeaves).Perm
              ((List.finRange n).flatMap fun i ↦ (filterByHead i table).map Prod.fst) :=
          List.Perm.flatMap (List.Perm.refl _) fun i _ ↦ (hih i).1
        have hperm2 :
            ((List.finRange n).flatMap fun i ↦ (filterByHead i table).map Prod.fst) =
              ((List.finRange n).flatMap fun i ↦
                (filterByHead i table).map fun p ↦ (p.1, i :: p.2)).map Prod.fst := by
          rw [List.map_flatMap]
          refine List.flatMap_congr fun i _ ↦ ?_
          simp [List.map_map, Function.comp_def]
        exact hperm1.trans (hperm2 ▸ hpart.map Prod.fst)
      · rw [NaryTree.weightedPathLength_node]
        have hwt : ∀ i : Fin n,
            (fullTreeOfNaryCodebook n L' (filterByHead i table)).weight (NaryTree.optWeight w) =
              ((filterByHead i table).map fun p ↦ w p.1).sum := by
          intro i
          rw [NaryTree.weight_eq_sum_leaves]
          have hopt : ∀ l : List (Option α),
              (l.map (NaryTree.optWeight w)).sum = ((l.filterMap id).map w).sum := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihx =>
              cases x <;> simp [ihx]
          rw [hopt]
          have hsym := (hih i).1
          exact (hsym.map w).sum_eq.trans (by simp [List.map_map, Function.comp_def])
        rw [Finset.sum_congr rfl fun i _ ↦ (hih i).2, Finset.sum_congr rfl fun i _ ↦ hwt i,
          ← Finset.sum_add_distrib, ← sum_map_finRange_kraft]
        have hcomb : ∀ i : Fin n,
            ((filterByHead i table).map fun p ↦ p.2.length • w p.1).sum +
                ((filterByHead i table).map fun p ↦ w p.1).sum =
              (((filterByHead i table).map fun p ↦ (p.1, i :: p.2)).map
                fun p ↦ p.2.length • w p.1).sum := by
          intro i
          rw [List.map_map]
          simp only [Function.comp_def, List.length_cons, succ_nsmul, List.sum_map_add]
        have hsum_eq :
            ((List.finRange n).map fun i ↦
              ((filterByHead i table).map fun p ↦ p.2.length • w p.1).sum +
                ((filterByHead i table).map fun p ↦ w p.1).sum).sum =
            (((List.finRange n).flatMap fun i ↦
              (filterByHead i table).map fun p ↦ (p.1, i :: p.2)).map
              fun p ↦ p.2.length • w p.1).sum := by
          rw [List.map_flatMap, sum_flatMap_kraft]
          exact congrArg List.sum (List.map_congr_left fun i _ ↦ hcomb i)
        exact hsum_eq.trans (hpart.map fun p ↦ p.2.length • w p.1).sum_eq

/-- Every finite injective `InformationTheory.IsPrefixFree` `n`-ary code on a duplicate-free list
`syms` is realized with exact weighted path length by a full `NaryTree n (Option α)`. -/
theorem exists_fullNaryTree_of_isPrefixFree {α β : Type*} [AddCommMonoid β] {n : ℕ}
    {syms : List α} (hnodup : syms.Nodup)
    {code : α → List (Fin n)}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms}))
    (w : α → β) :
    ∃ T : NaryTree n (Option α),
      T.symbolLeaves.Perm syms ∧
      T.weightedPathLength (NaryTree.optWeight w) =
        (syms.map fun a ↦ (code a).length • w a).sum := by
  let table : List (α × List (Fin n)) := syms.map fun a ↦ (a, code a)
  have hpw : (table.map Prod.snd).Pairwise fun c₁ c₂ ↦ ¬ c₁ <+: c₂ ∧ ¬ c₂ <+: c₁ := by
    have hmap : table.map Prod.snd = syms.map code := by
      simp [table, List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_map]
    refine hnodup.imp_of_mem fun {a b} ha hb hab ↦ ?_
    refine ⟨fun hp ↦ hab (hinj ha hb (hpf (code a) ⟨a, ha, rfl⟩ (code b) ⟨b, hb, rfl⟩ hp)),
      fun hp ↦ hab.symm (hinj hb ha (hpf (code b) ⟨b, hb, rfl⟩ (code a) ⟨a, ha, rfl⟩ hp))⟩
  let L : ℕ := (table.map fun p ↦ p.2.length).foldr max 0
  have hL : ∀ p ∈ table, p.2.length ≤ L := by
    have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
      intro l x hx
      induction l with
      | nil => cases hx
      | cons y ys ih =>
        rcases List.mem_cons.mp hx with rfl | hys
        · exact le_max_left _ _
        · exact (ih hys).trans (le_max_right _ _)
    intro p hp
    exact hfold _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rcases fullTreeOfNaryCodebook_spec n w L table hpw hL with ⟨hperm, hwpl⟩
  refine ⟨fullTreeOfNaryCodebook n L table, ?_, ?_⟩
  · simpa [table, List.map_map, Function.comp_def] using hperm
  · simpa [table, List.map_map, Function.comp_def] using hwpl

/-- Every finite injective `InformationTheory.IsUniquelyDecodable` `n`-ary code (`2 ≤ n`) on a
duplicate-free list `syms` is realized with exact weighted path length by a full
`NaryTree n (Option α)`. -/
theorem exists_fullNaryTree_of_isUniquelyDecodable {α β : Type*} [AddCommMonoid β] {n : ℕ}
    (hn : 2 ≤ n) {syms : List α} (hnodup : syms.Nodup)
    {code : α → List (Fin n)}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms}))
    (w : α → β) :
    ∃ T : NaryTree n (Option α),
      T.symbolLeaves.Perm syms ∧
      T.weightedPathLength (NaryTree.optWeight w) =
        (syms.map fun a ↦ (code a).length • w a).sum := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let s : Finset α := syms.toFinset
  have hs_coe : (s : Set α) = {a | a ∈ syms} := by
    ext a
    simp [s]
  have hS : InformationTheory.IsUniquelyDecodable
      ((s.image code : Finset (List (Fin n))) : Set (List (Fin n))) := by
    simpa [Finset.coe_image, hs_coe] using hud
  have hkraft : (∑ a ∈ s, (1 / (n : ℝ)) ^ (code a).length) ≤ 1 := by
    have hk := hS.finsetSum_one_div_card_pow_length_le_one
    rw [Fintype.card_fin, Finset.sum_image (by rwa [hs_coe])] at hk
    exact hk
  rcases (exists_isPrefixFree_nary_iff_kraft_le_one hn s fun a ↦ (code a).length).mpr hkraft with
    ⟨code', hinj', hpf', hlen'⟩
  rcases exists_fullNaryTree_of_isPrefixFree hnodup (hs_coe ▸ hinj') (hs_coe ▸ hpf') w with
    ⟨T, hperm, hwpl⟩
  refine ⟨T, hperm, hwpl.trans ?_⟩
  exact congrArg List.sum (List.map_congr_left fun a ha ↦ by
    rw [hlen' a (List.mem_toFinset.mpr ha)])

end Papers.arxiv_2105_07073
