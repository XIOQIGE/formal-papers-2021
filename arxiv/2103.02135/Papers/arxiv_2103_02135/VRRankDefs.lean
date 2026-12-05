module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Partition Families $V_{t,k}$, $V_R$-Rank, and the Operator $\widehat{O}$ (`arXiv:2103.02135`)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the core
definitions and operator $\widehat{O}$ from Sections 1 and 2 of Robert X. J. Hao, *Combinatorial
proofs of the Ramanujan type congruences modulo 3*, Discrete Mathematics (2022), `arXiv:2103.02135`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2103_02135.MultipleParts`, `Papers.arxiv_2103_02135.MultipleParts.ofList`:
  partitions of `n` whose parts are all divisible by `t` ($\mathcal{P}_{t_{\{0\}}}$).
- `Papers.arxiv_2103_02135.VElement`, `Papers.arxiv_2103_02135.VElementSigma`,
  `Papers.arxiv_2103_02135.velementEquivSigma`: elements of $V_{t,k}^n$ ($k = m + 3$) with
  `DecidableEq` and `Fintype` instances and extensionality API.
- `Papers.arxiv_2103_02135.vrRankOfVElement`, `Papers.arxiv_2103_02135.vrRank`:
  the $V_R$-rank statistic $\ell(\lambda^{(1)}) - \ell(\lambda^{(2)})$.
- `Papers.arxiv_2103_02135.headModCount`, `Papers.arxiv_2103_02135.shiftHeadParts`,
  `Papers.arxiv_2103_02135.shiftHead`, `Papers.arxiv_2103_02135.oHat`,
  `Papers.arxiv_2103_02135.oHatEquiv`, `Papers.arxiv_2103_02135.oHat_cube`,
  `Papers.arxiv_2103_02135.oHat_ne_self`,
  `Papers.arxiv_2103_02135.vrRankOfVElement_oHat_distinct`:
  the order-`3` alternating cyclic operator $\widehat{O}$, fixed-point-freeness, and pairwise
  distinctness of $V_R$-ranks modulo `3`.
- `Papers.arxiv_2103_02135.sum_headWeights_mod_three_eq_zero_of_dvd`,
  `Papers.arxiv_2103_02135.sum_headWeights_mod_three_ne_zero_of_tail`:
  divisibility of the head-weight sum when `3 ∣ t` and non-divisibility under a tail obstruction.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (``, ``): `MultipleParts`, `VElement`,
  `vrRankOfVElement`, `vrRank`.
- Section 2 (`\eqref{HLW-O}`, lines 213–348): `headModCount`, `shiftHead`, `oHat`, `oHat_cube`,
  `oHat_ne_self`, `vrRankOfVElement_oHat_distinct`, `sum_headWeights_mod_three_eq_zero_of_dvd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Partition Families $V_{t,k}$ and $V_R$-Rank -/

/-- Partitions of `n` all of whose parts are divisible by `t`. -/
abbrev MultipleParts (t n : ℕ) : Type :=
  { p : Nat.Partition n // ∀ a ∈ p.parts, t ∣ a }

/-- Every part appearing in `p : MultipleParts t n` is divisible by `t`. -/
theorem MultipleParts.dvd_of_mem_parts {t n : ℕ} (p : MultipleParts t n) {a : ℕ}
    (ha : a ∈ p.1.parts) : t ∣ a :=
  p.2 a ha

/-- Extensionality for `MultipleParts t n` by equality of underlying part multisets. -/
theorem MultipleParts.ext_parts {t n : ℕ} {p q : MultipleParts t n}
    (h : p.1.parts = q.1.parts) : p = q :=
  Subtype.ext (Nat.Partition.ext h)

/-- Construct an element of `MultipleParts t l.sum` from a list `l` of positive integers
divisible by `t`. -/
def MultipleParts.ofList {t : ℕ} (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a)
    (hdvd : ∀ a ∈ l, t ∣ a) : MultipleParts t l.sum :=
  ⟨{ parts := (l : Multiset ℕ)
     parts_pos := fun ha ↦ hpos _ (Multiset.mem_coe.mp ha)
     parts_sum := Multiset.sum_coe l },
   fun _ ha ↦ hdvd _ (Multiset.mem_coe.mp ha)⟩

/-- Underlying multiset of parts of `MultipleParts.ofList`. -/
@[simp, grind =]
theorem MultipleParts.ofList_parts {t : ℕ} (l : List ℕ) (hpos : ∀ a ∈ l, 0 < a)
    (hdvd : ∀ a ∈ l, t ∣ a) :
    (MultipleParts.ofList l hpos hdvd).1.parts = (l : Multiset ℕ) := by
  rfl

/-- Elements of $V_{t,k}^n$ ($k = m + 3$): three head partitions with parts divisible by `t`,
together with `m` restricted or ordinary tail components, whose weights sum to `n`. -/
@[ext]
structure VElement (t m : ℕ) (Tail : Fin m → ℕ → Type*) (n : ℕ) where
  /-- Weights of the three head partitions. -/
  headWeights : Fin 3 → ℕ
  /-- Weights of the `m` tail components. -/
  tailWeights : Fin m → ℕ
  /-- Total weight constraint equating the sum of all component weights to `n`. -/
  sum_weights : (∑ i : Fin 3, headWeights i) + (∑ i : Fin m, tailWeights i) = n
  /-- The three head partitions with parts divisible by `t`. -/
  head : ∀ i : Fin 3, MultipleParts t (headWeights i)
  /-- The `m` tail components. -/
  tail : ∀ i : Fin m, Tail i (tailWeights i)

/-- Extensionality for `VElement` via head part multisets and heterogeneous tail equality. -/
theorem VElement.eq_of_head_parts_eq {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {u v : VElement t m Tail n}
    (hh : ∀ i : Fin 3, (u.head i).1.parts = (v.head i).1.parts)
    (htw : u.tailWeights = v.tailWeights)
    (ht : HEq u.tail v.tail) : u = v := by
  have hhw : u.headWeights = v.headWeights := by
    funext i
    calc u.headWeights i = (u.head i).1.parts.sum := (u.head i).1.parts_sum.symm
      _ = (v.head i).1.parts.sum := congrArg Multiset.sum (hh i)
      _ = v.headWeights i := (v.head i).1.parts_sum
  cases u with | mk hw₁ tw₁ sw₁ h₁ t₁ =>
  cases v with | mk hw₂ tw₂ sw₂ h₂ t₂ =>
  dsimp only at hhw htw hh ht
  subst hhw
  subst htw
  congr 1
  · funext i
    exact MultipleParts.ext_parts (hh i)
  · exact eq_of_heq ht

/-- Bounded-weight sigma representation of `VElement t m Tail n`. -/
abbrev VElementSigma (t m : ℕ) (Tail : Fin m → ℕ → Type*) (n : ℕ) :=
  Σ w : { w : (Fin 3 → Fin (n + 1)) × (Fin m → Fin (n + 1)) //
      (∑ i : Fin 3, (w.1 i : ℕ)) + (∑ i : Fin m, (w.2 i : ℕ)) = n },
    (∀ i : Fin 3, MultipleParts t (w.1.1 i : ℕ)) × (∀ i : Fin m, Tail i (w.1.2 i : ℕ))

/-- Equivalence between `VElement t m Tail n` and its bounded-weight sigma representation. -/
def velementEquivSigma {t m n : ℕ} {Tail : Fin m → ℕ → Type*} :
    VElement t m Tail n ≃ VElementSigma t m Tail n where
  toFun v :=
    ⟨⟨(fun i ↦ ⟨v.headWeights i, by
          have h1 : v.headWeights i ≤ ∑ j : Fin 3, v.headWeights j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h2 := v.sum_weights
          omega⟩,
        fun i ↦ ⟨v.tailWeights i, by
          have h1 : v.tailWeights i ≤ ∑ j : Fin m, v.tailWeights j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h2 := v.sum_weights
          omega⟩),
      v.sum_weights⟩,
     (v.head, v.tail)⟩
  invFun s :=
    { headWeights := fun i ↦ (s.1.1.1 i : ℕ)
      tailWeights := fun i ↦ (s.1.1.2 i : ℕ)
      sum_weights := s.1.2
      head := s.2.1
      tail := s.2.2 }
  left_inv v := by cases v; rfl
  right_inv s := by rcases s with ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩; rfl

/-- Decidable equality on `VElement` when each tail fiber has decidable equality. -/
instance instDecidableEqVElement {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    [∀ i w, DecidableEq (Tail i w)] : DecidableEq (VElement t m Tail n) :=
  Equiv.decidableEq velementEquivSigma

/-- Finiteness of `VElement` when each tail fiber is finite. -/
instance instFintypeVElement {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    [∀ i w, Fintype (Tail i w)] : Fintype (VElement t m Tail n) :=
  Fintype.ofEquiv (VElementSigma t m Tail n) velementEquivSigma.symm

/-- The $V_R$-rank of an element of $V_{t,k}$, given by the difference between the number of parts
of its first and second head partitions. -/
def vrRankOfVElement {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : ℤ :=
  ((v.head 0).1.parts.card : ℤ) - ((v.head 1).1.parts.card : ℤ)

/-- Definitional unfolding of `vrRankOfVElement`. -/
theorem vrRankOfVElement_def {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    vrRankOfVElement v = ((v.head 0).1.parts.card : ℤ) - ((v.head 1).1.parts.card : ℤ) := by
  rfl

/-- The $V_R$-rank of an element `x` under a bijection `Λ` onto `VElement t m Tail n`. -/
def vrRank {α : Type*} {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (Λ : α ≃ VElement t m Tail n) (x : α) : ℤ :=
  vrRankOfVElement (Λ x)

/-- Definitional unfolding of `vrRank`. -/
theorem vrRank_def {α : Type*} {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (Λ : α ≃ VElement t m Tail n) (x : α) :
    vrRank Λ x = vrRankOfVElement (Λ x) := by
  rfl

/-! ### The Orbit Operator $\widehat{O}$ -/

/-- Total number of parts congruent to `r` modulo `3` across the three head partitions of `v`. -/
def headModCount (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : ℕ :=
  ∑ i : Fin 3, ((v.head i).1.parts.filter (· % 3 = r)).card

/-- Definitional unfolding of `headModCount`. -/
theorem headModCount_def (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    headModCount r v = ∑ i : Fin 3, ((v.head i).1.parts.filter (· % 3 = r)).card := by
  rfl

/-- Multiset of parts in head coordinate `i` after fixing parts `≢ r [MOD 3]` and cyclically
shifting parts `≡ r [MOD 3]` along `2 → 0 → 1 → 2`. -/
def shiftHeadParts (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) : Multiset ℕ :=
  (v.head i).1.parts.filter (· % 3 ≠ r) + (v.head (i - 1)).1.parts.filter (· % 3 = r)

/-- Definitional unfolding of `shiftHeadParts`. -/
theorem shiftHeadParts_def (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) :
    shiftHeadParts r v i =
      (v.head i).1.parts.filter (· % 3 ≠ r) + (v.head (i - 1)).1.parts.filter (· % 3 = r) := by
  rfl

/-- Cyclically shift parts `≡ r [MOD 3]` across the three head partitions while fixing all parts
`≢ r [MOD 3]` and all tail components. -/
def shiftHead (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : VElement t m Tail n where
  headWeights i := (shiftHeadParts r v i).sum
  tailWeights := v.tailWeights
  sum_weights := by
    have hsum : ∑ i : Fin 3, (shiftHeadParts r v i).sum = ∑ i : Fin 3, v.headWeights i := by
      simp only [shiftHeadParts, Multiset.sum_add, Fin.sum_univ_three]
      have h0 : (0 : Fin 3) - 1 = 2 := rfl
      have h1 : (1 : Fin 3) - 1 = 0 := rfl
      have h2 : (2 : Fin 3) - 1 = 1 := rfl
      rw [h0, h1, h2]
      have hp (i : Fin 3) :
          ((v.head i).1.parts.filter (· % 3 ≠ r)).sum +
            ((v.head i).1.parts.filter (· % 3 = r)).sum = v.headWeights i := by
        rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not (· % 3 = r) (v.head i).1.parts,
          (v.head i).1.parts_sum]
      have hp0 := hp 0
      have hp1 := hp 1
      have hp2 := hp 2
      omega
    rw [hsum, v.sum_weights]
  head i :=
    ⟨{ parts := shiftHeadParts r v i
       parts_pos := by
         intro a ha
         rcases Multiset.mem_add.mp ha with ha | ha
         · exact (v.head i).1.parts_pos (Multiset.mem_of_mem_filter ha)
         · exact (v.head (i - 1)).1.parts_pos (Multiset.mem_of_mem_filter ha)
       parts_sum := rfl },
     by
       intro a ha
       rcases Multiset.mem_add.mp ha with ha | ha
       · exact (v.head i).dvd_of_mem_parts (Multiset.mem_of_mem_filter ha)
       · exact (v.head (i - 1)).dvd_of_mem_parts (Multiset.mem_of_mem_filter ha)⟩
  tail := v.tail

private theorem shiftHead_head_parts (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) :
    ((shiftHead r v).head i).1.parts =
      (v.head i).1.parts.filter (· % 3 ≠ r) + (v.head (i - 1)).1.parts.filter (· % 3 = r) :=
  rfl

private theorem shiftHead_filter_eq (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) :
    ((shiftHead r v).head i).1.parts.filter (· % 3 = r) =
      (v.head (i - 1)).1.parts.filter (· % 3 = r) := by
  rw [shiftHead_head_parts, Multiset.filter_add]
  have hL : ((v.head i).1.parts.filter (· % 3 ≠ r)).filter (· % 3 = r) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2
  have hR : ((v.head (i - 1)).1.parts.filter (· % 3 = r)).filter (· % 3 = r) =
      (v.head (i - 1)).1.parts.filter (· % 3 = r) :=
    Multiset.filter_eq_self.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2
  rw [hL, hR, zero_add]

private theorem shiftHead_filter_ne (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) (i : Fin 3) :
    ((shiftHead r v).head i).1.parts.filter (· % 3 ≠ r) =
      (v.head i).1.parts.filter (· % 3 ≠ r) := by
  rw [shiftHead_head_parts, Multiset.filter_add]
  have hL : ((v.head i).1.parts.filter (· % 3 ≠ r)).filter (· % 3 ≠ r) =
      (v.head i).1.parts.filter (· % 3 ≠ r) :=
    Multiset.filter_eq_self.mpr fun _ ha ↦ (Multiset.mem_filter.mp ha).2
  have hR : ((v.head (i - 1)).1.parts.filter (· % 3 = r)).filter (· % 3 ≠ r) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ha h2 ↦ h2 (Multiset.mem_filter.mp ha).2
  rw [hL, hR, add_zero]

private theorem shiftHead_filter_eq_other {r s : ℕ} (hrs : s ≠ r) {t m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VElement t m Tail n) (i : Fin 3) :
    ((shiftHead r v).head i).1.parts.filter (· % 3 = s) =
      (v.head i).1.parts.filter (· % 3 = s) := by
  rw [shiftHead_head_parts, Multiset.filter_add]
  have hL : ((v.head i).1.parts.filter (· % 3 ≠ r)).filter (· % 3 = s) =
      (v.head i).1.parts.filter (· % 3 = s) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun a _ ↦ ?_
    exact and_iff_left_of_imp fun hs ↦ hs ▸ hrs
  have hR : ((v.head (i - 1)).1.parts.filter (· % 3 = r)).filter (· % 3 = s) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ha h2 ↦
      hrs (h2.symm.trans (Multiset.mem_filter.mp ha).2)
  rw [hL, hR, add_zero]

private theorem headModCount_shiftHead_same (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : headModCount r (shiftHead r v) = headModCount r v := by
  simp only [headModCount, shiftHead_filter_eq, Fin.sum_univ_three]
  have h0 : (0 : Fin 3) - 1 = 2 := rfl
  have h1 : (1 : Fin 3) - 1 = 0 := rfl
  have h2 : (2 : Fin 3) - 1 = 1 := rfl
  rw [h0, h1, h2]
  omega

private theorem headModCount_shiftHead_other {r s : ℕ} (hrs : s ≠ r) {t m n : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VElement t m Tail n) :
    headModCount s (shiftHead r v) = headModCount s v := by
  simp only [headModCount, shiftHead_filter_eq_other hrs]

private theorem shiftHead_cube (r : ℕ) {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    shiftHead r (shiftHead r (shiftHead r v)) = v := by
  refine VElement.eq_of_head_parts_eq (fun i ↦ ?_) rfl HEq.rfl
  rw [shiftHead_head_parts, shiftHead_filter_ne, shiftHead_filter_ne,
    shiftHead_filter_eq, shiftHead_filter_eq]
  have hi : i - 1 - 1 - 1 = i := by
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;> [rfl; rfl; rfl; omega]
  rw [hi, add_comm, Multiset.filter_add_not (· % 3 = r) (v.head i).1.parts]

/-- The cyclic alternating operator $\widehat{O}$ on $V_{t,k}^n$: if the total number of head parts
congruent to `1` modulo `3` is nonzero modulo `3`, it cyclically shifts parts `≡ 1 [MOD 3]` along
`2 → 0 → 1 → 2` while fixing all other parts; otherwise, if the total number of head parts
congruent to `2` modulo `3` is nonzero modulo `3`, it cyclically shifts parts `≡ 2 [MOD 3]` along
`2 → 0 → 1 → 2`; otherwise it acts as the identity. -/
def oHat {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : VElement t m Tail n :=
  if headModCount 1 v % 3 ≠ 0 then shiftHead 1 v
  else if headModCount 2 v % 3 ≠ 0 then shiftHead 2 v
  else v

/-- Definitional unfolding of `oHat`. -/
theorem oHat_def {t m n : ℕ} {Tail : Fin m → ℕ → Type*} (v : VElement t m Tail n) :
    oHat v =
      if headModCount 1 v % 3 ≠ 0 then shiftHead 1 v
      else if headModCount 2 v % 3 ≠ 0 then shiftHead 2 v
      else v := by
  rfl

private theorem oHat_eq_shiftHead_one {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (h1 : headModCount 1 v % 3 ≠ 0) :
    oHat v = shiftHead 1 v := by
  dsimp only [oHat]
  split_ifs
  rfl

private theorem oHat_eq_shiftHead_two {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (h1 : headModCount 1 v % 3 = 0)
    (h2 : headModCount 2 v % 3 ≠ 0) :
    oHat v = shiftHead 2 v := by
  dsimp only [oHat]
  split_ifs
  · contradiction
  · rfl

/-- When `headModCount 1 v % 3 ≠ 0`, `oHat` fixes parts `≢ 1 [MOD 3]` and cyclically shifts
parts `≡ 1 [MOD 3]`. -/
theorem oHat_head_parts_of_mod_one_ne_zero {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (h1 : headModCount 1 v % 3 ≠ 0) (i : Fin 3) :
    ((oHat v).head i).1.parts =
      (v.head i).1.parts.filter (· % 3 ≠ 1) + (v.head (i - 1)).1.parts.filter (· % 3 = 1) := by
  rw [oHat_eq_shiftHead_one h1, shiftHead_head_parts]

/-- When `headModCount 1 v % 3 = 0` and `headModCount 2 v % 3 ≠ 0`, `oHat` fixes parts
`≢ 2 [MOD 3]` and cyclically shifts parts `≡ 2 [MOD 3]`. -/
theorem oHat_head_parts_of_mod_one_eq_zero {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (h1 : headModCount 1 v % 3 = 0) (h2 : headModCount 2 v % 3 ≠ 0)
    (i : Fin 3) :
    ((oHat v).head i).1.parts =
      (v.head i).1.parts.filter (· % 3 ≠ 2) + (v.head (i - 1)).1.parts.filter (· % 3 = 2) := by
  rw [oHat_eq_shiftHead_two h1 h2, shiftHead_head_parts]

/-- Outside both active cases, `oHat` fixes `v`. -/
theorem oHat_of_mod_eq_zero {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (h1 : headModCount 1 v % 3 = 0) (h2 : headModCount 2 v % 3 = 0) :
    oHat v = v := by
  dsimp only [oHat]
  split_ifs
  · contradiction
  · contradiction
  · rfl

/-- `oHat` preserves `tailWeights`. -/
@[simp, grind =]
theorem oHat_tailWeights {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : (oHat v).tailWeights = v.tailWeights := by
  by_cases h1 : headModCount 1 v % 3 ≠ 0
  · rw [oHat_eq_shiftHead_one h1]; rfl
  · by_cases h2 : headModCount 2 v % 3 ≠ 0
    · rw [oHat_eq_shiftHead_two (not_not.mp h1) h2]; rfl
    · rw [oHat_of_mod_eq_zero (not_not.mp h1) (not_not.mp h2)]

/-- `oHat` leaves the tail components heterogeneously equal to those of `v`. -/
theorem oHat_tail {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : HEq (oHat v).tail v.tail := by
  by_cases h1 : headModCount 1 v % 3 ≠ 0
  · rw [oHat_eq_shiftHead_one h1]; exact HEq.rfl
  · by_cases h2 : headModCount 2 v % 3 ≠ 0
    · rw [oHat_eq_shiftHead_two (not_not.mp h1) h2]; exact HEq.rfl
    · rw [oHat_of_mod_eq_zero (not_not.mp h1) (not_not.mp h2)]

/-- `oHat` preserves the sum of the three head weights. -/
@[simp, grind =]
theorem oHat_sum_headWeights {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    ∑ i : Fin 3, (oHat v).headWeights i = ∑ i : Fin 3, v.headWeights i := by
  have h1 := (oHat v).sum_weights
  have h2 := v.sum_weights
  rw [oHat_tailWeights] at h1
  omega

/-- Applying `oHat` three times returns every element of $V_{t,k}^n$ to itself. -/
@[simp, grind =]
theorem oHat_cube {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : oHat (oHat (oHat v)) = v := by
  by_cases h1 : headModCount 1 v % 3 ≠ 0
  · have ha : headModCount 1 (shiftHead 1 v) % 3 ≠ 0 := by rwa [headModCount_shiftHead_same]
    have hb : headModCount 1 (shiftHead 1 (shiftHead 1 v)) % 3 ≠ 0 := by
      rwa [headModCount_shiftHead_same]
    rw [oHat_eq_shiftHead_one h1, oHat_eq_shiftHead_one ha, oHat_eq_shiftHead_one hb,
      shiftHead_cube]
  · have h1' : headModCount 1 v % 3 = 0 := not_not.mp h1
    by_cases h2 : headModCount 2 v % 3 ≠ 0
    · have ha1 : headModCount 1 (shiftHead 2 v) % 3 = 0 := by
        rwa [headModCount_shiftHead_other (by decide)]
      have ha2 : headModCount 2 (shiftHead 2 v) % 3 ≠ 0 := by rwa [headModCount_shiftHead_same]
      have hb1 : headModCount 1 (shiftHead 2 (shiftHead 2 v)) % 3 = 0 := by
        rwa [headModCount_shiftHead_other (by decide)]
      have hb2 : headModCount 2 (shiftHead 2 (shiftHead 2 v)) % 3 ≠ 0 := by
        rwa [headModCount_shiftHead_same]
      rw [oHat_eq_shiftHead_two h1' h2, oHat_eq_shiftHead_two ha1 ha2,
        oHat_eq_shiftHead_two hb1 hb2, shiftHead_cube]
    · have h2' : headModCount 2 v % 3 = 0 := not_not.mp h2
      rw [oHat_of_mod_eq_zero h1' h2', oHat_of_mod_eq_zero h1' h2', oHat_of_mod_eq_zero h1' h2']

/-- `oHat` packaged as an equivalence `VElement t m Tail n ≃ VElement t m Tail n` with inverse
`oHat ∘ oHat`. -/
def oHatEquiv {t m n : ℕ} {Tail : Fin m → ℕ → Type*} :
    VElement t m Tail n ≃ VElement t m Tail n where
  toFun := oHat
  invFun v := oHat (oHat v)
  left_inv v := oHat_cube v
  right_inv v := oHat_cube v

/-- Evaluation of `oHatEquiv` on `v`. -/
@[simp, grind =]
theorem oHatEquiv_apply {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : oHatEquiv v = oHat v := by
  rfl

/-- Evaluation of `oHatEquiv.symm` on `v`. -/
@[simp, grind =]
theorem oHatEquiv_symm_apply {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) : oHatEquiv.symm v = oHat (oHat v) := by
  rfl

private theorem sum_multiset_zmod3 (s : Multiset ℕ) :
    (s.sum : ZMod 3) =
      ((s.filter (· % 3 = 1)).card : ZMod 3) - ((s.filter (· % 3 = 2)).card : ZMod 3) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hcast : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by
      have hdiv : a = 3 * (a / 3) + a % 3 := (Nat.div_add_mod a 3).symm
      conv_lhs => rw [hdiv]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := rfl
      rw [h3, zero_mul, zero_add]
    rw [Multiset.sum_cons, Nat.cast_add, ih, hcast]
    rcases hmod with h | h | h
    · simp [h]
    · simp only [h, Nat.cast_one, Multiset.filter_cons_of_pos, Multiset.card_cons, Nat.cast_add,
        OfNat.one_ne_ofNat, not_false_eq_true, Multiset.filter_cons_of_neg]
      ring
    · simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_one, not_false_eq_true,
        Multiset.filter_cons_of_neg, Multiset.filter_cons_of_pos, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      have h23 : (2 : ZMod 3) = (-1 : ZMod 3) := rfl
      rw [h23]
      ring

private theorem sum_headWeights_zmod3 {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (v : VElement t m Tail n) :
    ((∑ i : Fin 3, v.headWeights i : ℕ) : ZMod 3) =
      (headModCount 1 v : ZMod 3) - (headModCount 2 v : ZMod 3) := by
  simp only [Nat.cast_sum, headModCount]
  have hterm (i : Fin 3) :
      (v.headWeights i : ZMod 3) =
        (((v.head i).1.parts.filter (· % 3 = 1)).card : ZMod 3) -
          (((v.head i).1.parts.filter (· % 3 = 2)).card : ZMod 3) := by
    have hsum_i : v.headWeights i = (v.head i).1.parts.sum := (v.head i).1.parts_sum.symm
    conv_lhs => rw [hsum_i]
    exact sum_multiset_zmod3 (v.head i).1.parts
  simp_rw [hterm, Finset.sum_sub_distrib]

private theorem headModCount_cases {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    headModCount 1 v % 3 ≠ 0 ∨ headModCount 2 v % 3 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hz1 : (headModCount 1 v : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero h1)
  have hz2 : (headModCount 2 v : ZMod 3) = 0 :=
    (ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero h2)
  have hz : ((∑ i : Fin 3, v.headWeights i : ℕ) : ZMod 3) = 0 := by
    rw [sum_headWeights_zmod3, hz1, hz2, sub_zero]
  exact hsum (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp hz))

/-- If the sum of tail weights of `v : VElement t m Tail (3 * n + j)` is not congruent to `j`
modulo `3`, then the sum of its three head weights is not divisible by `3`. -/
theorem sum_headWeights_mod_three_ne_zero_of_tail {t m n j : ℕ}
    {Tail : Fin m → ℕ → Type*} (v : VElement t m Tail (3 * n + j))
    (htail : (∑ i : Fin m, v.tailWeights i) % 3 ≠ j % 3) :
    (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0 := by
  have hw := v.sum_weights
  omega

/-- When `3 ∣ t`, the sum of the three head weights of any `v : VElement t m Tail n` is divisible
by `3`. -/
theorem sum_headWeights_mod_three_eq_zero_of_dvd {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    (ht : 3 ∣ t) (v : VElement t m Tail n) :
    (∑ i : Fin 3, v.headWeights i) % 3 = 0 := by
  refine Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun i _ ↦ ?_)
  rw [← (v.head i).1.parts_sum]
  exact Multiset.dvd_sum fun a ha ↦ ht.trans ((v.head i).dvd_of_mem_parts ha)

private theorem vrRankOfVElement_shiftHead_distinct (r : ℕ) {t m n : ℕ}
    {Tail : Fin m → ℕ → Type*} {v : VElement t m Tail n} (hr : headModCount r v % 3 ≠ 0) :
    (vrRankOfVElement v : ZMod 3) ≠ (vrRankOfVElement (shiftHead r v) : ZMod 3) ∧
      (vrRankOfVElement (shiftHead r v) : ZMod 3) ≠
        (vrRankOfVElement (shiftHead r (shiftHead r v)) : ZMod 3) ∧
      (vrRankOfVElement (shiftHead r (shiftHead r v)) : ZMod 3) ≠
        (vrRankOfVElement v : ZMod 3) := by
  let f : Fin 3 → ℕ := fun i ↦ ((v.head i).1.parts.filter (· % 3 ≠ r)).card
  let a : Fin 3 → ℕ := fun i ↦ ((v.head i).1.parts.filter (· % 3 = r)).card
  have hcard (i : Fin 3) : (v.head i).1.parts.card = f i + a i := by
    dsimp [f, a]
    rw [← Multiset.card_add, add_comm, Multiset.filter_add_not (· % 3 = r) (v.head i).1.parts]
  have hs1 (i : Fin 3) : ((shiftHead r v).head i).1.parts.card = f i + a (i - 1) := by
    dsimp [f, a]
    rw [shiftHead_head_parts, Multiset.card_add]
  have hs2 (i : Fin 3) :
      ((shiftHead r (shiftHead r v)).head i).1.parts.card = f i + a (i - 1 - 1) := by
    dsimp [f, a]
    rw [shiftHead_head_parts, shiftHead_filter_ne, shiftHead_filter_eq, Multiset.card_add]
  have hz0 : (vrRankOfVElement v : ZMod 3) =
      ((f 0 : ZMod 3) - (f 1 : ZMod 3)) + ((a 0 : ZMod 3) - (a 1 : ZMod 3)) := by
    simp only [vrRankOfVElement, hcard 0, hcard 1]
    push_cast
    ring
  have hz1 : (vrRankOfVElement (shiftHead r v) : ZMod 3) =
      ((f 0 : ZMod 3) - (f 1 : ZMod 3)) + ((a 2 : ZMod 3) - (a 0 : ZMod 3)) := by
    simp only [vrRankOfVElement, hs1 0, hs1 1]
    have h0 : (0 : Fin 3) - 1 = 2 := rfl
    have h1 : (1 : Fin 3) - 1 = 0 := rfl
    rw [h0, h1]
    push_cast
    ring
  have hz2 : (vrRankOfVElement (shiftHead r (shiftHead r v)) : ZMod 3) =
      ((f 0 : ZMod 3) - (f 1 : ZMod 3)) + ((a 1 : ZMod 3) - (a 2 : ZMod 3)) := by
    simp only [vrRankOfVElement, hs2 0, hs2 1]
    have h0 : (0 : Fin 3) - 1 - 1 = 1 := rfl
    have h1 : (1 : Fin 3) - 1 - 1 = 2 := rfl
    rw [h0, h1]
    push_cast
    ring
  have hsum_ne : (a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3) ≠ 0 := by
    intro hzero
    apply hr
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    simpa only [headModCount, a, Fin.sum_univ_three, Nat.cast_add] using hzero
  have h3 : (3 : ZMod 3) = 0 := rfl
  have hd01 : (vrRankOfVElement v : ZMod 3) - (vrRankOfVElement (shiftHead r v) : ZMod 3) =
      -((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by
    rw [hz0, hz1]
    calc ((f 0 : ZMod 3) - (f 1 : ZMod 3) + ((a 0 : ZMod 3) - (a 1 : ZMod 3))) -
          ((f 0 : ZMod 3) - (f 1 : ZMod 3) + ((a 2 : ZMod 3) - (a 0 : ZMod 3)))
        = (3 : ZMod 3) * (a 0 : ZMod 3) - ((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by
          ring
      _ = -((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by rw [h3, zero_mul, zero_sub]
  have hd12 : (vrRankOfVElement (shiftHead r v) : ZMod 3) -
      (vrRankOfVElement (shiftHead r (shiftHead r v)) : ZMod 3) =
      -((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by
    rw [hz1, hz2]
    calc ((f 0 : ZMod 3) - (f 1 : ZMod 3) + ((a 2 : ZMod 3) - (a 0 : ZMod 3))) -
          ((f 0 : ZMod 3) - (f 1 : ZMod 3) + ((a 1 : ZMod 3) - (a 2 : ZMod 3)))
        = (3 : ZMod 3) * (a 2 : ZMod 3) - ((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by
          ring
      _ = -((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by rw [h3, zero_mul, zero_sub]
  have hd20 : (vrRankOfVElement (shiftHead r (shiftHead r v)) : ZMod 3) -
      (vrRankOfVElement v : ZMod 3) =
      -((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by
    rw [hz2, hz0]
    calc ((f 0 : ZMod 3) - (f 1 : ZMod 3) + ((a 1 : ZMod 3) - (a 2 : ZMod 3))) -
          ((f 0 : ZMod 3) - (f 1 : ZMod 3) + ((a 0 : ZMod 3) - (a 1 : ZMod 3)))
        = (3 : ZMod 3) * (a 1 : ZMod 3) - ((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by
          ring
      _ = -((a 0 : ZMod 3) + (a 1 : ZMod 3) + (a 2 : ZMod 3)) := by rw [h3, zero_mul, zero_sub]
  refine ⟨sub_ne_zero.mp ?_, sub_ne_zero.mp ?_, sub_ne_zero.mp ?_⟩
  · rw [hd01, neg_ne_zero]
    exact hsum_ne
  · rw [hd12, neg_ne_zero]
    exact hsum_ne
  · rw [hd20, neg_ne_zero]
    exact hsum_ne

/-- When the sum of the three head weights of `v` is not divisible by `3`, the $V_R$-ranks of
`v`, `oHat v`, and `oHat (oHat v)` take three pairwise distinct values modulo `3`. -/
theorem vrRankOfVElement_oHat_distinct {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    (vrRankOfVElement v : ZMod 3) ≠ (vrRankOfVElement (oHat v) : ZMod 3) ∧
      (vrRankOfVElement (oHat v) : ZMod 3) ≠ (vrRankOfVElement (oHat (oHat v)) : ZMod 3) ∧
      (vrRankOfVElement (oHat (oHat v)) : ZMod 3) ≠ (vrRankOfVElement v : ZMod 3) := by
  rcases headModCount_cases hsum with h1 | h2
  · have ha : headModCount 1 (shiftHead 1 v) % 3 ≠ 0 := by rwa [headModCount_shiftHead_same]
    have ho1 : oHat v = shiftHead 1 v := oHat_eq_shiftHead_one h1
    have ho2 : oHat (oHat v) = shiftHead 1 (shiftHead 1 v) := by
      rw [ho1, oHat_eq_shiftHead_one ha]
    rw [ho2, ho1]
    exact vrRankOfVElement_shiftHead_distinct 1 h1
  · by_cases h1 : headModCount 1 v % 3 ≠ 0
    · have ha : headModCount 1 (shiftHead 1 v) % 3 ≠ 0 := by rwa [headModCount_shiftHead_same]
      have ho1 : oHat v = shiftHead 1 v := oHat_eq_shiftHead_one h1
      have ho2 : oHat (oHat v) = shiftHead 1 (shiftHead 1 v) := by
        rw [ho1, oHat_eq_shiftHead_one ha]
      rw [ho2, ho1]
      exact vrRankOfVElement_shiftHead_distinct 1 h1
    · have h1' : headModCount 1 v % 3 = 0 := not_not.mp h1
      have ha1 : headModCount 1 (shiftHead 2 v) % 3 = 0 := by
        rwa [headModCount_shiftHead_other (by decide)]
      have ha2 : headModCount 2 (shiftHead 2 v) % 3 ≠ 0 := by
        rwa [headModCount_shiftHead_same]
      have ho1 : oHat v = shiftHead 2 v := oHat_eq_shiftHead_two h1' h2
      have ho2 : oHat (oHat v) = shiftHead 2 (shiftHead 2 v) := by
        rw [ho1, oHat_eq_shiftHead_two ha1 ha2]
      rw [ho2, ho1]
      exact vrRankOfVElement_shiftHead_distinct 2 h2

/-- When the sum of the three head weights of `v` is not divisible by `3`, `oHat v ≠ v`. -/
theorem oHat_ne_self {t m n : ℕ} {Tail : Fin m → ℕ → Type*}
    {v : VElement t m Tail n} (hsum : (∑ i : Fin 3, v.headWeights i) % 3 ≠ 0) :
    oHat v ≠ v := by
  intro heq
  have hdist := (vrRankOfVElement_oHat_distinct hsum).1
  rw [heq] at hdist
  exact hdist rfl

end Papers.arxiv_2103_02135
