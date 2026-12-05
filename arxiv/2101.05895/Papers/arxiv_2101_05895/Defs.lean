module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaël Jecker, "A Ramsey Theorem for Finite
   Monoids", arXiv:2101.05895, https://arxiv.org/abs/2101.05895. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic

/-!
# Core Definitions for "A Ramsey Theorem for Finite Monoids"

Core definitions and basic API for the formalization of Ismaël Jecker's
*A Ramsey Theorem for Finite Monoids* (`arXiv:2101.05895`), covering Section 2
(idempotent powers, Ramsey decompositions, Ramsey function) and Section 3
(max monoids `H_n` and regular `𝒟`-length `L(M)`).

## Main definitions

- `Papers.arxiv_2101_05895.idempotentPower`: the unique idempotent positive power `s^#` of an
  element `s` in a finite monoid.
- `Papers.arxiv_2101_05895.RamseyDecomp`: a Ramsey `k`-decomposition
  `u = x y_1 ⋯ y_k z` of a word `u` over a monoid `M`.
- `Papers.arxiv_2101_05895.HasRamseyDecomp`: existence of a Ramsey `k`-decomposition.
- `Papers.arxiv_2101_05895.ramseyFun`: the Ramsey function `R_M(k)` of a finite monoid `M`.
- `Papers.arxiv_2101_05895.MaxMonoid`: the max monoid `H_n = ({1, …, n}, max)` for `n ≥ 1`.
- `Papers.arxiv_2101_05895.HasMaxMonoidEmbedding`: existence of an injective monoid homomorphism
  `H_ℓ →* M`.
- `Papers.arxiv_2101_05895.regularDLength`: the regular `𝒟`-length `L(M)`, defined as the
  maximum `ℓ` such that `H_ℓ` embeds into `M`.
-/

public section

namespace Papers.arxiv_2101_05895

section IdempotentPower

/-- Every element of a finite monoid has a positive power that is idempotent. -/
theorem exists_pow_isIdempotentElem {M : Type*} [Monoid M] [Finite M] (s : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (s ^ n) := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ s ^ (n + 1))
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  set d := b - a
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hstep : ∀ m : ℕ, a + 1 ≤ m → s ^ (m + d) = s ^ m := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    calc
      s ^ (a + 1 + r + d) = s ^ (b + 1 + r) := by congr 1; omega
      _ = s ^ (b + 1) * s ^ r := pow_add s (b + 1) r
      _ = s ^ (a + 1) * s ^ r := by rw [← hab]
      _ = s ^ (a + 1 + r) := (pow_add s (a + 1) r).symm
  have hiter : ∀ k m : ℕ, a + 1 ≤ m → s ^ (m + k * d) = s ^ m := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      calc
        s ^ (m + (k + 1) * d) = s ^ ((m + k * d) + d) := by
          congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        _ = s ^ (m + k * d) := hstep (m + k * d) (by omega)
        _ = s ^ m := ih m hm
  set t := (a + 1) * d
  have ht_pos : 0 < t := Nat.mul_pos (Nat.succ_pos a) hd
  have ht_ge : a + 1 ≤ t := Nat.le_mul_of_pos_right (a + 1) hd
  refine ⟨t, ht_pos, ?_⟩
  rw [isIdempotentElem_iff, ← pow_add]
  exact hiter (a + 1) t ht_ge

/-- The idempotent positive power of an element in a finite monoid is unique. -/
theorem existsUnique_idempotentPower {M : Type*} [Monoid M] [Finite M] (s : M) :
    ∃! e : M, IsIdempotentElem e ∧ ∃ n : ℕ, 0 < n ∧ s ^ n = e := by
  obtain ⟨n, hn, hne⟩ := exists_pow_isIdempotentElem s
  refine ⟨s ^ n, ⟨hne, n, hn, rfl⟩, ?_⟩
  rintro e ⟨he, m, hm, rfl⟩
  calc
    s ^ m = (s ^ m) ^ n := (he.pow_eq hn.ne').symm
    _ = s ^ (m * n) := (pow_mul s m n).symm
    _ = s ^ (n * m) := by rw [Nat.mul_comm]
    _ = (s ^ n) ^ m := pow_mul s n m
    _ = s ^ n := hne.pow_eq hm.ne'

/-- The idempotent power `s^#` of an element `s` in a finite monoid `M` (Section 2). -/
noncomputable def idempotentPower {M : Type*} [Monoid M] [Finite M] (s : M) : M :=
  (existsUnique_idempotentPower s).choose

/-- The idempotent power `s^#` is idempotent. -/
theorem isIdempotentElem_idempotentPower {M : Type*} [Monoid M] [Finite M] (s : M) :
    IsIdempotentElem (idempotentPower s) :=
  (existsUnique_idempotentPower s).choose_spec.1.1

/-- The idempotent power `s^#` equals `s ^ n` for some positive `n`. -/
theorem exists_pos_pow_eq_idempotentPower {M : Type*} [Monoid M] [Finite M] (s : M) :
    ∃ n : ℕ, 0 < n ∧ s ^ n = idempotentPower s :=
  (existsUnique_idempotentPower s).choose_spec.1.2

/-- Any idempotent positive power of `s` equals `idempotentPower s`. -/
theorem eq_idempotentPower_of_isIdempotentElem_pow {M : Type*} [Monoid M] [Finite M] {s e : M}
    (he : IsIdempotentElem e) {n : ℕ} (hn : 0 < n) (hpow : s ^ n = e) :
    e = idempotentPower s :=
  (existsUnique_idempotentPower s).choose_spec.2 e ⟨he, n, hn, hpow⟩

/-- The idempotent power of an idempotent element is itself. -/
@[simp]
theorem idempotentPower_of_isIdempotentElem {M : Type*} [Monoid M] [Finite M] {e : M}
    (he : IsIdempotentElem e) : idempotentPower e = e :=
  (eq_idempotentPower_of_isIdempotentElem_pow he Nat.one_pos (pow_one e)).symm

/-- The idempotent power of `1` is `1`. -/
@[simp]
theorem idempotentPower_one {M : Type*} [Monoid M] [Finite M] :
    idempotentPower (1 : M) = 1 :=
  idempotentPower_of_isIdempotentElem IsIdempotentElem.one

end IdempotentPower

section RamseyDecomp

/-- The factor `u[i, j]` of a word `u` between positions `i` and `j` (Section 2). -/
def wordSlice {α : Type*} (u : List α) (i j : ℕ) : List α :=
  (u.drop i).take (j - i)

/-- `wordSlice u 0 j = u.take j`. -/
@[simp]
theorem wordSlice_zero_left {α : Type*} (u : List α) (j : ℕ) :
    wordSlice u 0 j = u.take j := by
  simp [wordSlice]

/-- `wordSlice u i u.length = u.drop i`. -/
@[simp]
theorem wordSlice_length_right {α : Type*} (u : List α) (i : ℕ) :
    wordSlice u i u.length = u.drop i := by
  simp [wordSlice]

/-- Length of `wordSlice u i j` when `i ≤ j ≤ u.length`. -/
theorem wordSlice_length {α : Type*} {u : List α} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ u.length) :
    (wordSlice u i j).length = j - i := by
  simp only [wordSlice, List.length_take, List.length_drop]
  omega

/-- `wordSlice u i j` is non-empty when `i < j ≤ u.length`. -/
theorem wordSlice_ne_nil {α : Type*} {u : List α} {i j : ℕ} (hij : i < j) (hj : j ≤ u.length) :
    wordSlice u i j ≠ [] := by
  rw [← List.length_pos_iff, wordSlice_length hij.le hj]
  omega

/-- Element access in `wordSlice u i j`. -/
theorem wordSlice_getElem {α : Type*} (u : List α) {i j k : ℕ}
    (hk : k < (wordSlice u i j).length) (hik : i + k < u.length) :
    (wordSlice u i j)[k]'hk = u[i + k]'hik := by
  simp [wordSlice]

/-- `wordSlice u i (i + 1) = [u[i]]` for `i < u.length`. -/
theorem wordSlice_succ_singleton {α : Type*} (u : List α) {i : ℕ} (hi : i < u.length) :
    wordSlice u i (i + 1) = [u[i]'hi] := by
  apply List.ext_getElem
  · rw [wordSlice_length (by omega) hi]; simp
  · intro r hr1 hr2
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr2
    subst hr0
    simp [wordSlice]

/-- Concatenation of adjacent factors `u[i, j] ++ u[j, k] = u[i, k]` for `i ≤ j ≤ k`. -/
theorem wordSlice_append_wordSlice {α : Type*} (u : List α) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    wordSlice u i j ++ wordSlice u j k = wordSlice u i k := by
  simp only [wordSlice]
  have hdrop : u.drop j = (u.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  have hsub : k - i = (j - i) + (k - j) := by omega
  rw [hsub, List.take_add]

/-- Prefix-factor concatenation `u[0, i] ++ u[i, j] = u[0, j]` for `i ≤ j`. -/
theorem take_append_wordSlice {α : Type*} (u : List α) {i j : ℕ} (hij : i ≤ j) :
    u.take i ++ wordSlice u i j = u.take j := by
  simpa [wordSlice_zero_left] using wordSlice_append_wordSlice u (Nat.zero_le i) hij

/-- Factor-suffix concatenation `u[i, j] ++ u[j, |u|] = u[i, |u|]` for `i ≤ j ≤ |u|`. -/
theorem wordSlice_append_drop {α : Type*} (u : List α) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ u.length) : wordSlice u i j ++ u.drop j = u.drop i := by
  simpa [wordSlice_length_right] using wordSlice_append_wordSlice u hij hj

/-- Product of adjacent factors `(u[i, j]).prod * (u[j, k]).prod = (u[i, k]).prod`. -/
theorem wordSlice_prod_mul {M : Type*} [Monoid M] (u : List M) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (wordSlice u i j).prod * (wordSlice u j k).prod = (wordSlice u i k).prod := by
  rw [← List.prod_append, wordSlice_append_wordSlice u hij hjk]

/-- Any monotone sequence of `k + 1` positions `s 0 ≤ ⋯ ≤ s k` splits `u[s 0, s k]` into the `k`
consecutive factors `u[s i, s (i + 1)]`. -/
theorem wordSlice_eq_flatten_of_monotone {α : Type*} (u : List α) :
    ∀ (k : ℕ) (s : Fin (k + 1) → ℕ), Monotone s →
      (List.ofFn fun i : Fin k ↦ wordSlice u (s i.castSucc) (s i.succ)).flatten =
        wordSlice u (s 0) (s (Fin.last k))
  | 0, s, _ => by
    simp [wordSlice]
  | k + 1, s, hs => by
    rw [List.ofFn_succ, List.flatten_cons]
    have htail := wordSlice_eq_flatten_of_monotone u k (fun i : Fin (k + 1) ↦ s i.succ)
      (fun a b hab ↦ hs (Fin.succ_le_succ_iff.mpr hab))
    change wordSlice u (s 0) (s 1) ++
      (List.ofFn fun i : Fin k ↦ wordSlice u (s i.succ.castSucc) (s i.succ.succ)).flatten =
        wordSlice u (s 0) (s (Fin.last (k + 1)))
    have hsucc_eq : ∀ i : Fin k, i.succ.castSucc = i.castSucc.succ := fun _ ↦ rfl
    simp only [hsucc_eq]
    rw [htail]
    exact wordSlice_append_wordSlice u
      (hs (Fin.zero_le _))
      (hs (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))

/-- Any monotone sequence of `k + 1` positions `s 0 ≤ ⋯ ≤ s k` decomposes `u` as
`u[0, s 0] ++ u[s 0, s 1] ++ ⋯ ++ u[s (k-1), s k] ++ u[s k, |u|]`. -/
theorem eq_append_wordSlice_of_monotone {α : Type*} (u : List α) {k : ℕ}
    (s : Fin (k + 1) → ℕ) (hs : Monotone s) :
    u = u.take (s 0) ++
      (List.ofFn fun i : Fin k ↦ wordSlice u (s i.castSucc) (s i.succ)).flatten ++
      u.drop (s (Fin.last k)) := by
  rw [wordSlice_eq_flatten_of_monotone u k s hs, take_append_wordSlice u (hs (Fin.zero_le _)),
    List.take_append_drop]

/-- Pigeonhole selection of `k + 1` strictly increasing positions in `Fin (k * |β| + 1)` with
identical images under `f : Fin (k * |β| + 1) → β`. -/
theorem exists_strictMono_fiber {β : Type*} [Finite β] (k : ℕ)
    (f : Fin (k * Nat.card β + 1) → β) :
    ∃ (b : β) (s : Fin (k + 1) → ℕ),
      StrictMono s ∧ (∀ i : Fin (k + 1), s i ≤ k * Nat.card β) ∧
      ∀ i : Fin (k + 1), ∃ hi : s i < k * Nat.card β + 1, f ⟨s i, hi⟩ = b := by
  classical
  have := Fintype.ofFinite β
  have hcard : Fintype.card β * k < Fintype.card (Fin (k * Nat.card β + 1)) := by
    rw [Fintype.card_fin, Nat.card_eq_fintype_card, Nat.mul_comm]
    omega
  obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hcard
  set S : Finset (Fin (k * Nat.card β + 1)) := {x | f x = b}
  have hScard : k + 1 ≤ S.card := hb
  set emb := S.orderEmbOfFin rfl
  refine ⟨b, fun i ↦ (emb ⟨i.val, lt_of_lt_of_le i.isLt hScard⟩).val, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : (⟨i.val, lt_of_lt_of_le i.isLt hScard⟩ : Fin S.card) <
        ⟨j.val, lt_of_lt_of_le j.isLt hScard⟩ := hij
    exact emb.strictMono hlt
  · intro i
    exact Nat.lt_succ_iff.mp (emb ⟨i.val, lt_of_lt_of_le i.isLt hScard⟩).isLt
  · intro i
    refine ⟨(emb ⟨i.val, lt_of_lt_of_le i.isLt hScard⟩).isLt, ?_⟩
    have hmem : emb ⟨i.val, lt_of_lt_of_le i.isLt hScard⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl _
    exact (Finset.mem_filter.mp hmem).2

/-- A Ramsey `k`-decomposition of a word `u : List M` (Section 2):
`u = x ++ y_1 ++ ⋯ ++ y_k ++ z` where each `y_i` is non-empty and reduces to the same
idempotent element `e ∈ M`. -/
@[ext]
structure RamseyDecomp {M : Type*} [Monoid M] (k : ℕ) (u : List M) where
  /-- The prefix factor `x ∈ M^*`. -/
  prefixWord : List M
  /-- The `k` consecutive middle factors `y_1, …, y_k ∈ M^+`. -/
  factors : Fin k → List M
  /-- The suffix factor `z ∈ M^*`. -/
  suffixWord : List M
  /-- The common idempotent element `e ∈ M`. -/
  idem : M
  /-- Proof that `idem` is idempotent. -/
  isIdempotent : IsIdempotentElem idem
  /-- Every middle factor is non-empty. -/
  factors_ne_nil : ∀ i : Fin k, factors i ≠ []
  /-- Every middle factor reduces to `idem`. -/
  factors_prod : ∀ i : Fin k, (factors i).prod = idem
  /-- Concatenation of all factors equals `u`. -/
  eq_append : u = prefixWord ++ (List.ofFn factors).flatten ++ suffixWord

/-- A word `u : List M` admits a Ramsey `k`-decomposition. -/
def HasRamseyDecomp {M : Type*} [Monoid M] (k : ℕ) (u : List M) : Prop :=
  Nonempty (RamseyDecomp k u)

/-- Construct `HasRamseyDecomp` from a concrete `RamseyDecomp`. -/
theorem HasRamseyDecomp.of_decomp {M : Type*} [Monoid M] {k : ℕ} {u : List M}
    (d : RamseyDecomp k u) : HasRamseyDecomp k u :=
  ⟨d⟩

/-- Extract `Nonempty (RamseyDecomp k u)` from `HasRamseyDecomp k u`. -/
theorem HasRamseyDecomp.toNonempty {M : Type*} [Monoid M] {k : ℕ} {u : List M}
    (h : HasRamseyDecomp k u) : Nonempty (RamseyDecomp k u) :=
  h

/-- Every word admits a Ramsey `0`-decomposition. -/
theorem hasRamseyDecomp_zero {M : Type*} [Monoid M] (u : List M) :
    HasRamseyDecomp 0 u :=
  ⟨{ prefixWord := u
     factors := Fin.elim0
     suffixWord := []
     idem := 1
     isIdempotent := IsIdempotentElem.one
     factors_ne_nil := fun i ↦ Fin.elim0 i
     factors_prod := fun i ↦ Fin.elim0 i
     eq_append := by simp }⟩

/-- A word admitting a Ramsey `k`-decomposition has length at least `k`. -/
theorem le_length_of_hasRamseyDecomp {M : Type*} [Monoid M] {k : ℕ} {u : List M}
    (h : HasRamseyDecomp k u) : k ≤ u.length := by
  obtain ⟨d⟩ := h
  have hlen : k ≤ ((List.ofFn d.factors).flatten).length := by
    rw [List.length_flatten, List.map_ofFn]
    have hsum : ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, 1 ≤ f i) → m ≤ (List.ofFn f).sum := by
      intro m
      induction m with
      | zero => intro f _; simp
      | succ m ih =>
        intro f hf
        rw [List.ofFn_succ, List.sum_cons]
        have h1 : 1 ≤ f 0 := hf 0
        have h2 : m ≤ (List.ofFn (fun i : Fin m ↦ f i.succ)).sum :=
          ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
        omega
    exact hsum k (fun i ↦ (d.factors i).length)
      (fun i ↦ List.length_pos_iff.mpr (d.factors_ne_nil i))
  have hu := congrArg List.length d.eq_append
  simp only [List.length_append] at hu
  omega

/-- A Ramsey `k`-decomposition of a factor `v` lifts to `p ++ v ++ q`. -/
theorem HasRamseyDecomp.append_left_right {M : Type*} [Monoid M] {k : ℕ} {v : List M}
    (p q : List M) (h : HasRamseyDecomp k v) : HasRamseyDecomp k (p ++ v ++ q) := by
  obtain ⟨d⟩ := h
  refine ⟨{
    prefixWord := p ++ d.prefixWord
    factors := d.factors
    suffixWord := d.suffixWord ++ q
    idem := d.idem
    isIdempotent := d.isIdempotent
    factors_ne_nil := d.factors_ne_nil
    factors_prod := d.factors_prod
    eq_append := ?_ }⟩
  conv_lhs => rw [d.eq_append]
  simp only [List.append_assoc]

/-- A Ramsey `k`-decomposition of a prefix lifts to the whole word. -/
theorem HasRamseyDecomp.append_right {M : Type*} [Monoid M] {k : ℕ} {v : List M}
    (q : List M) (h : HasRamseyDecomp k v) : HasRamseyDecomp k (v ++ q) := by
  simpa using h.append_left_right [] q

/-- A Ramsey `k`-decomposition of a suffix lifts to the whole word. -/
theorem HasRamseyDecomp.append_left {M : Type*} [Monoid M] {k : ℕ} {v : List M}
    (p : List M) (h : HasRamseyDecomp k v) : HasRamseyDecomp k (p ++ v) := by
  simpa using h.append_left_right p []

private lemma list_map_split {α β : Type*} (f : α → β) (L : List α) (A B : List β)
    (hAB : L.map f = A ++ B) :
    ∃ L₁ L₂ : List α, L = L₁ ++ L₂ ∧ L₁.map f = A ∧ L₂.map f = B := by
  refine ⟨L.take A.length, L.drop A.length, (List.take_append_drop A.length L).symm, ?_, ?_⟩
  · rw [List.map_take, hAB, List.take_left]
  · rw [List.map_drop, hAB, List.drop_left]

private lemma list_map_chunks {α β : Type*} (f : α → β) :
    ∀ (m : ℕ) (L : List α) (fs : Fin m → List β),
      L.map f = (List.ofFn fs).flatten →
      ∃ gs : Fin m → List α,
        L = (List.ofFn gs).flatten ∧ ∀ i : Fin m, (gs i).map f = fs i
  | 0, L, fs, hL => by
    have hLnil : L = [] := by
      cases L with
      | nil => rfl
      | cons a t => simp at hL
    exact ⟨Fin.elim0, by simp [hLnil], fun i ↦ Fin.elim0 i⟩
  | m + 1, L, fs, hL => by
    rw [List.ofFn_succ, List.flatten_cons] at hL
    obtain ⟨L₁, L₂, hL12, hL1, hL2⟩ :=
      list_map_split f L (fs 0) (List.ofFn (fun i : Fin m ↦ fs i.succ)).flatten hL
    obtain ⟨gs', hgs', hgs'_map⟩ := list_map_chunks f m L₂ (fun i ↦ fs i.succ) hL2
    refine ⟨Fin.cons L₁ gs', ?_, ?_⟩
    · rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, List.flatten_cons, hL12, hgs']
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hL1
      · intro j; simpa using hgs'_map j

/-- Lifting a Ramsey `k`-decomposition through block contraction: if `blocks` is a list of
non-empty words whose products form a word with a Ramsey `k`-decomposition, then `blocks.flatten`
admits a Ramsey `k`-decomposition. -/
theorem HasRamseyDecomp.of_map_prod {M : Type*} [Monoid M] {k : ℕ} {blocks : List (List M)}
    (hne : ∀ b ∈ blocks, b ≠ []) (h : HasRamseyDecomp k (blocks.map List.prod)) :
    HasRamseyDecomp k blocks.flatten := by
  obtain ⟨d⟩ := h
  obtain ⟨Bpre, Brest, hB1, _, hBrest⟩ :=
    list_map_split List.prod blocks d.prefixWord ((List.ofFn d.factors).flatten ++ d.suffixWord)
      (by simpa [List.append_assoc] using d.eq_append)
  obtain ⟨Bmid, Bsuf, hB2, hBmid, _⟩ :=
    list_map_split List.prod Brest (List.ofFn d.factors).flatten d.suffixWord hBrest
  obtain ⟨gs, hgs_flat, hgs_map⟩ := list_map_chunks List.prod k Bmid d.factors hBmid
  have hBmem : ∀ (i : Fin k) (b : List M), b ∈ gs i → b ≠ [] := by
    intro i b hb
    apply hne b
    rw [hB1, hB2, hgs_flat]
    simp only [List.mem_append, List.mem_flatten, List.mem_ofFn]
    right; left
    exact ⟨gs i, ⟨i, rfl⟩, hb⟩
  refine ⟨{
    prefixWord := Bpre.flatten
    factors := fun i ↦ (gs i).flatten
    suffixWord := Bsuf.flatten
    idem := d.idem
    isIdempotent := d.isIdempotent
    factors_ne_nil := fun i ↦ by
      have hne_i : gs i ≠ [] := by
        intro hnil
        have hmap := hgs_map i
        rw [hnil, List.map_nil] at hmap
        exact d.factors_ne_nil i hmap.symm
      obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hne_i
      rw [hbt, List.flatten_cons]
      have hb : b ≠ [] := hBmem i b (by simp [hbt])
      intro hnil
      exact hb (List.append_eq_nil_iff.mp hnil).1
    factors_prod := fun i ↦ by
      rw [List.prod_flatten, hgs_map i, d.factors_prod i]
    eq_append := ?_ }⟩
  rw [hB1, hB2, hgs_flat]
  simp only [List.flatten_append, List.append_assoc]
  congr 2
  have hflat : ∀ (m : ℕ) (f : Fin m → List (List M)),
      ((List.ofFn f).flatten).flatten = (List.ofFn (fun i ↦ (f i).flatten)).flatten := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f
      simp only [List.ofFn_succ, List.flatten_cons, List.flatten_append, ih]
  exact hflat k gs

/-- A monoid homomorphism maps a Ramsey `k`-decomposition of `u` to one of `u.map φ`. -/
theorem HasRamseyDecomp.map {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) {k : ℕ}
    {u : List M} (h : HasRamseyDecomp k u) : HasRamseyDecomp k (u.map φ) := by
  obtain ⟨d⟩ := h
  refine ⟨{
    prefixWord := d.prefixWord.map φ
    factors := fun i ↦ (d.factors i).map φ
    suffixWord := d.suffixWord.map φ
    idem := φ d.idem
    isIdempotent := d.isIdempotent.map φ
    factors_ne_nil := fun i ↦ by
      simp [d.factors_ne_nil i]
    factors_prod := fun i ↦ by
      rw [← map_list_prod φ, d.factors_prod i]
    eq_append := ?_ }⟩
  conv_lhs => rw [d.eq_append]
  simp only [List.map_append, List.map_flatten, List.map_ofFn]
  rfl

/-- An injective monoid homomorphism reflects Ramsey `k`-decompositions. -/
theorem HasRamseyDecomp.of_map_injective {M N : Type*} [Monoid M] [Monoid N] {φ : M →* N}
    (hφ : Function.Injective φ) {k : ℕ} {u : List M} (h : HasRamseyDecomp k (u.map φ)) :
    HasRamseyDecomp k u := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hasRamseyDecomp_zero u
  obtain ⟨d⟩ := h
  obtain ⟨Upre, Urest, hU1, _, hUrest⟩ :=
    list_map_split φ u d.prefixWord ((List.ofFn d.factors).flatten ++ d.suffixWord)
      (by simpa [List.append_assoc] using d.eq_append)
  obtain ⟨Umid, Usuf, hU2, hUmid, _⟩ :=
    list_map_split φ Urest (List.ofFn d.factors).flatten d.suffixWord hUrest
  obtain ⟨gs, hgs_flat, hgs_map⟩ := list_map_chunks φ k Umid d.factors hUmid
  set i0 : Fin k := ⟨0, hk⟩
  set e : M := (gs i0).prod
  have hφe : φ e = d.idem := by
    rw [map_list_prod φ, hgs_map i0, d.factors_prod i0]
  have he_idem : IsIdempotentElem e := by
    rw [isIdempotentElem_iff]
    apply hφ
    rw [map_mul, hφe, d.isIdempotent.eq]
  refine ⟨{
    prefixWord := Upre
    factors := gs
    suffixWord := Usuf
    idem := e
    isIdempotent := he_idem
    factors_ne_nil := fun i hnil ↦ by
      have hm := hgs_map i
      rw [hnil, List.map_nil] at hm
      exact d.factors_ne_nil i hm.symm
    factors_prod := fun i ↦ by
      apply hφ
      rw [map_list_prod φ, hgs_map i, d.factors_prod i, hφe]
    eq_append := by rw [hU1, hU2, hgs_flat, List.append_assoc] }⟩

/-- An injective monoid homomorphism preserves and reflects Ramsey `k`-decompositions. -/
theorem hasRamseyDecomp_map_iff {M N : Type*} [Monoid M] [Monoid N] {φ : M →* N}
    (hφ : Function.Injective φ) {k : ℕ} {u : List M} :
    HasRamseyDecomp k (u.map φ) ↔ HasRamseyDecomp k u :=
  ⟨HasRamseyDecomp.of_map_injective hφ, HasRamseyDecomp.map φ⟩

/-- The Ramsey function `R_M(k)` of a monoid `M` (Section 2): the least `N ∈ ℕ` such that every
word `u : List M` of length `N` admits a Ramsey `k`-decomposition. -/
noncomputable def ramseyFun (M : Type*) [Monoid M] (k : ℕ) : ℕ :=
  sInf { N : ℕ | ∀ u : List M, u.length = N → HasRamseyDecomp k u }

/-- Every word of length `≥ N` admits a Ramsey `k`-decomposition whenever every word of length `N`
does. -/
theorem hasRamseyDecomp_of_le_length {M : Type*} [Monoid M] {k N : ℕ}
    (hN : ∀ u : List M, u.length = N → HasRamseyDecomp k u)
    {u : List M} (hle : N ≤ u.length) : HasRamseyDecomp k u := by
  have htake : (u.take N).length = N := List.length_take_of_le hle
  have hdec := hN (u.take N) htake
  rw [← List.take_append_drop N u]
  exact hdec.append_right (u.drop N)

/-- `ramseyFun M k ≤ N` whenever every word of length `N` admits a Ramsey `k`-decomposition. -/
theorem ramseyFun_le {M : Type*} [Monoid M] {k N : ℕ}
    (hN : ∀ u : List M, u.length = N → HasRamseyDecomp k u) : ramseyFun M k ≤ N :=
  Nat.sInf_le hN

/-- When the defining set of `ramseyFun M k` is nonempty, `ramseyFun M k` itself lies in the set. -/
theorem ramseyFun_mem {M : Type*} [Monoid M] {k : ℕ}
    (hne : { N : ℕ | ∀ w : List M, w.length = N → HasRamseyDecomp k w }.Nonempty) :
    ∀ u : List M, u.length = ramseyFun M k → HasRamseyDecomp k u :=
  Nat.sInf_mem hne

/-- When the defining set of `ramseyFun M k` is nonempty, every word of length at least
`ramseyFun M k` admits a Ramsey `k`-decomposition. -/
theorem hasRamseyDecomp_of_ramseyFun_le {M : Type*} [Monoid M] {k : ℕ}
    (hne : { N : ℕ | ∀ w : List M, w.length = N → HasRamseyDecomp k w }.Nonempty)
    {u : List M} (hle : ramseyFun M k ≤ u.length) : HasRamseyDecomp k u :=
  hasRamseyDecomp_of_le_length (Nat.sInf_mem hne) hle

/-- When the defining set of `ramseyFun M k` is nonempty, any word admitting no Ramsey
`k`-decomposition has length strictly less than `ramseyFun M k`. -/
theorem lt_ramseyFun_of_not_hasRamseyDecomp {M : Type*} [Monoid M] {k : ℕ}
    (hne : { N : ℕ | ∀ w : List M, w.length = N → HasRamseyDecomp k w }.Nonempty)
    {u : List M} (hno : ¬ HasRamseyDecomp k u) : u.length < ramseyFun M k := by
  by_contra hle
  exact hno (hasRamseyDecomp_of_ramseyFun_le hne (not_lt.mp hle))

/-- `ramseyFun M 0 = 0` for any monoid `M`. -/
@[simp]
theorem ramseyFun_zero (M : Type*) [Monoid M] : ramseyFun M 0 = 0 := by
  unfold ramseyFun
  have hmem : (0 : ℕ) ∈ { N : ℕ | ∀ u : List M, u.length = N → HasRamseyDecomp 0 u } :=
    fun u _ ↦ hasRamseyDecomp_zero u
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hmem)

/-- `ramseyFun` is monotone with respect to injective monoid homomorphisms:
if `φ : M →* N` is injective and `R_N(k)` is well-defined (the defining set is nonempty),
then `R_M(k) ≤ R_N(k)`. -/
theorem ramseyFun_le_of_injective {M N : Type*} [Monoid M] [Monoid N] {φ : M →* N}
    (hφ : Function.Injective φ) (k : ℕ)
    (hne : { n : ℕ | ∀ u : List N, u.length = n → HasRamseyDecomp k u }.Nonempty) :
    ramseyFun M k ≤ ramseyFun N k := by
  unfold ramseyFun
  apply Nat.sInf_le
  intro u hu
  have hN := Nat.sInf_mem hne
  have hmap :
      (u.map φ).length = sInf { n : ℕ | ∀ v : List N, v.length = n → HasRamseyDecomp k v } := by
    rw [List.length_map, hu]
  exact (hasRamseyDecomp_map_iff hφ).mp (hN (u.map φ) hmap)

end RamseyDecomp

section MaxMonoid

/-- The max monoid `H_n` over `{0, …, n - 1}` (modeling `{1, …, n}`) equipped with the `max`
operation (Sections 1.1 and 3.2). For `n ≥ 1` (`[NeZero n]`), `⟨0, _⟩` is the neutral element. -/
@[ext]
structure MaxMonoid (n : ℕ) where
  /-- The underlying index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

instance (n : ℕ) : Fintype (MaxMonoid n) :=
  Fintype.ofEquiv (Fin n) ⟨MaxMonoid.mk, MaxMonoid.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The cardinality of `MaxMonoid n` is `n`. -/
@[simp]
theorem card_maxMonoid (n : ℕ) : Fintype.card (MaxMonoid n) = n := by
  rw [Fintype.card_congr ⟨MaxMonoid.val, MaxMonoid.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, Fintype.card_fin]

/-- `Nat.card (MaxMonoid n) = n`. -/
theorem natCard_maxMonoid (n : ℕ) : Nat.card (MaxMonoid n) = n := by
  rw [Nat.card_eq_fintype_card, card_maxMonoid]

instance (n : ℕ) : Semigroup (MaxMonoid n) where
  mul a b := ⟨max a.val b.val⟩
  mul_assoc a b c := by
    apply MaxMonoid.ext
    exact max_assoc a.val b.val c.val

instance (n : ℕ) [NeZero n] : Monoid (MaxMonoid n) where
  one := ⟨⟨0, NeZero.pos n⟩⟩
  one_mul a := by
    apply MaxMonoid.ext
    exact max_eq_right (Nat.zero_le a.val.val)
  mul_one a := by
    apply MaxMonoid.ext
    exact max_eq_left (Nat.zero_le a.val.val)

/-- Multiplication in `MaxMonoid n` takes the maximum of underlying indices. -/
@[simp]
theorem MaxMonoid.val_mul {n : ℕ} (a b : MaxMonoid n) : (a * b).val = max a.val b.val := by
  rfl

/-- The neutral element of `MaxMonoid n` has underlying index `0`. -/
@[simp]
theorem MaxMonoid.val_one {n : ℕ} [NeZero n] : (1 : MaxMonoid n).val = ⟨0, NeZero.pos n⟩ := by
  rfl

/-- Every element of `MaxMonoid n` is idempotent. -/
theorem MaxMonoid.isIdempotentElem {n : ℕ} (a : MaxMonoid n) : IsIdempotentElem a := by
  rw [isIdempotentElem_iff]
  apply MaxMonoid.ext
  exact max_self a.val

/-- The maximum element of `MaxMonoid (n + 1)`. -/
def MaxMonoid.top (n : ℕ) : MaxMonoid (n + 1) := ⟨Fin.last n⟩

/-- Underlying index of `MaxMonoid.top n`. -/
@[simp]
theorem MaxMonoid.val_top (n : ℕ) : (MaxMonoid.top n).val = Fin.last n := by
  rfl

/-- `MaxMonoid.top n` is an absorbing element on the left. -/
@[simp]
theorem MaxMonoid.top_mul {n : ℕ} (a : MaxMonoid (n + 1)) :
    MaxMonoid.top n * a = MaxMonoid.top n := by
  apply MaxMonoid.ext
  rw [MaxMonoid.val_mul, MaxMonoid.val_top]
  exact max_eq_left (Fin.le_last a.val)

/-- `MaxMonoid.top n` is an absorbing element on the right. -/
@[simp]
theorem MaxMonoid.mul_top {n : ℕ} (a : MaxMonoid (n + 1)) :
    a * MaxMonoid.top n = MaxMonoid.top n := by
  apply MaxMonoid.ext
  rw [MaxMonoid.val_mul, MaxMonoid.val_top]
  exact max_eq_right (Fin.le_last a.val)

/-- A word over `MaxMonoid (n + 1)` reduces to `MaxMonoid.top n` if and only if it contains
`MaxMonoid.top n` as a letter (or `n = 0` and the word is empty). -/
theorem MaxMonoid.list_prod_eq_top_iff {n : ℕ} (u : List (MaxMonoid (n + 1))) :
    u.prod = MaxMonoid.top n ↔ MaxMonoid.top n ∈ u ∨ n = 0 ∧ u = [] := by
  induction u with
  | nil =>
    constructor
    · intro h
      right
      have hval : (0 : ℕ) = n := by
        have := congrArg (fun x : MaxMonoid (n + 1) ↦ x.val.val) h
        simpa using this
      exact ⟨hval.symm, rfl⟩
    · rintro (h | ⟨rfl, _⟩)
      · cases h
      · apply MaxMonoid.ext; rfl
  | cons a t ih =>
    simp only [List.prod_cons, List.mem_cons, reduceCtorEq, and_false, or_false]
    constructor
    · intro h
      have hval : max a.val t.prod.val = Fin.last n := by
        simpa [MaxMonoid.val_mul, MaxMonoid.val_top] using congrArg MaxMonoid.val h
      rcases max_choice a.val t.prod.val with hm | hm
      · left
        apply MaxMonoid.ext
        rw [MaxMonoid.val_top]
        exact (hm.symm.trans hval).symm
      · have ht : t.prod = MaxMonoid.top n := by
          apply MaxMonoid.ext
          rw [MaxMonoid.val_top]
          exact hm.symm.trans hval
        rcases ih.mp ht with hmem | ⟨rfl, _⟩
        · exact Or.inr hmem
        · left
          apply MaxMonoid.ext
          exact Fin.ext (by omega)
    · rintro (rfl | hmem)
      · exact MaxMonoid.top_mul t.prod
      · rw [ih.mpr (Or.inl hmem), MaxMonoid.mul_top]

/-- For a non-empty word over `MaxMonoid (n + 1)`, its product equals `MaxMonoid.top n` if and
only if `MaxMonoid.top n` occurs in the word. -/
theorem MaxMonoid.list_prod_eq_top_iff_of_ne_nil {n : ℕ} {u : List (MaxMonoid (n + 1))}
    (hu : u ≠ []) : u.prod = MaxMonoid.top n ↔ MaxMonoid.top n ∈ u := by
  rw [MaxMonoid.list_prod_eq_top_iff]
  simp [hu]

/-- Canonical monoid embedding `H_m ↪ H_n` for `1 ≤ m ≤ n`. -/
def MaxMonoid.castLE {m n : ℕ} [NeZero m] [NeZero n] (h : m ≤ n) :
    MaxMonoid m →* MaxMonoid n where
  toFun a := ⟨Fin.castLE h a.val⟩
  map_one' := by apply MaxMonoid.ext; rfl
  map_mul' a b := by
    apply MaxMonoid.ext
    apply Fin.ext
    simp [MaxMonoid.val_mul]

/-- Underlying value of `MaxMonoid.castLE`. -/
@[simp]
theorem MaxMonoid.val_castLE {m n : ℕ} [NeZero m] [NeZero n] (h : m ≤ n) (a : MaxMonoid m) :
    (MaxMonoid.castLE h a).val = Fin.castLE h a.val := by
  rfl

/-- `MaxMonoid.castLE` is injective. -/
theorem MaxMonoid.castLE_injective {m n : ℕ} [NeZero m] [NeZero n] (h : m ≤ n) :
    Function.Injective (MaxMonoid.castLE h) := by
  intro a b hab
  apply MaxMonoid.ext
  exact Fin.castLE_injective h (congrArg MaxMonoid.val hab)

/-- `MaxMonoid.castLE` for `n ≤ n + 1` avoids `MaxMonoid.top n`. -/
theorem MaxMonoid.castLE_ne_top {n : ℕ} [NeZero n] (a : MaxMonoid n) :
    MaxMonoid.castLE (Nat.le_succ n) a ≠ MaxMonoid.top n := by
  intro h
  have hv : a.val.val = n := congrArg (fun x : MaxMonoid (n + 1) ↦ x.val.val) h
  omega

/-- Construct a monoid homomorphism `H_ℓ →* M` from a chain of `ℓ` idempotents starting at `1_M`
satisfying `e_j * e_i = e_j = e_i * e_j` for all `i ≤ j`. -/
def MaxMonoid.monoidHomOfChain {M : Type*} [Monoid M] {ℓ : ℕ} [NeZero ℓ]
    (e : Fin ℓ → M) (he0 : e ⟨0, NeZero.pos ℓ⟩ = 1)
    (hmul : ∀ i j : Fin ℓ, i ≤ j → e j * e i = e j ∧ e i * e j = e j) :
    MaxMonoid ℓ →* M where
  toFun a := e a.val
  map_one' := he0
  map_mul' a b := by
    rw [MaxMonoid.val_mul]
    rcases le_total a.val b.val with h | h
    · rw [max_eq_right h, (hmul a.val b.val h).2]
    · rw [max_eq_left h, (hmul b.val a.val h).1]

/-- Evaluation of `MaxMonoid.monoidHomOfChain`. -/
@[simp]
theorem MaxMonoid.monoidHomOfChain_apply {M : Type*} [Monoid M] {ℓ : ℕ} [NeZero ℓ]
    (e : Fin ℓ → M) (he0 : e ⟨0, NeZero.pos ℓ⟩ = 1)
    (hmul : ∀ i j : Fin ℓ, i ≤ j → e j * e i = e j ∧ e i * e j = e j) (a : MaxMonoid ℓ) :
    MaxMonoid.monoidHomOfChain e he0 hmul a = e a.val := by
  rfl

/-- `MaxMonoid.monoidHomOfChain` is injective whenever the underlying sequence `e` is injective. -/
theorem MaxMonoid.monoidHomOfChain_injective {M : Type*} [Monoid M] {ℓ : ℕ} [NeZero ℓ]
    {e : Fin ℓ → M} (he0 : e ⟨0, NeZero.pos ℓ⟩ = 1)
    (hmul : ∀ i j : Fin ℓ, i ≤ j → e j * e i = e j ∧ e i * e j = e j)
    (hinj : Function.Injective e) :
    Function.Injective (MaxMonoid.monoidHomOfChain e he0 hmul) := fun _ _ hab ↦
  MaxMonoid.ext (hinj hab)

end MaxMonoid

section RegularDLength

/-- A monoid `M` embeds `H_ℓ` if `ℓ ≥ 1` and there is an injective monoid homomorphism
`φ : MaxMonoid ℓ →* M`. -/
def HasMaxMonoidEmbedding (M : Type*) [Monoid M] (ℓ : ℕ) : Prop :=
  ∃ (_ : NeZero ℓ) (φ : MaxMonoid ℓ →* M), Function.Injective φ

/-- Construct `HasMaxMonoidEmbedding M ℓ` from an injective monoid homomorphism
`φ : MaxMonoid ℓ →* M`. -/
theorem HasMaxMonoidEmbedding.of_hom {M : Type*} [Monoid M] {ℓ : ℕ} [NeZero ℓ]
    (φ : MaxMonoid ℓ →* M) (hφ : Function.Injective φ) : HasMaxMonoidEmbedding M ℓ :=
  ⟨inferInstance, φ, hφ⟩

/-- Unpack `HasMaxMonoidEmbedding M ℓ` into an injective monoid homomorphism. -/
theorem HasMaxMonoidEmbedding.exists_hom {M : Type*} [Monoid M] {ℓ : ℕ}
    (h : HasMaxMonoidEmbedding M ℓ) :
    ∃ (_ : NeZero ℓ) (φ : MaxMonoid ℓ →* M), Function.Injective φ :=
  h

/-- Every monoid embeds `H_1` via the unique map sending `1` to `1_M`. -/
theorem hasMaxMonoidEmbedding_one (M : Type*) [Monoid M] :
    HasMaxMonoidEmbedding M 1 := by
  refine ⟨inferInstance, { toFun := fun _ ↦ 1, map_one' := rfl, map_mul' := fun _ _ ↦ by simp }, ?_⟩
  intro a b _
  apply MaxMonoid.ext
  exact Subsingleton.elim a.val b.val

/-- Embedding `H_ℓ` is downward closed for `1 ≤ m ≤ ℓ`. -/
theorem HasMaxMonoidEmbedding.of_le {M : Type*} [Monoid M] {m ℓ : ℕ} (hm : 1 ≤ m) (hml : m ≤ ℓ)
    (h : HasMaxMonoidEmbedding M ℓ) : HasMaxMonoidEmbedding M m := by
  obtain ⟨_, φ, hφ⟩ := h
  have hm' : NeZero m := ⟨by omega⟩
  exact ⟨hm', φ.comp (MaxMonoid.castLE hml), hφ.comp (MaxMonoid.castLE_injective hml)⟩

/-- Any embedded max monoid `H_ℓ` in a finite monoid `M` satisfies `ℓ ≤ Nat.card M`. -/
theorem HasMaxMonoidEmbedding.le_natCard {M : Type*} [Monoid M] [Finite M] {ℓ : ℕ}
    (h : HasMaxMonoidEmbedding M ℓ) : ℓ ≤ Nat.card M := by
  obtain ⟨_, φ, hφ⟩ := h
  have hle := Nat.card_le_card_of_injective φ hφ
  rwa [natCard_maxMonoid] at hle

/-- The regular `𝒟`-length `L(M)` of a finite monoid `M` (Section 3.3): the largest `ℓ ∈ ℕ`
such that `H_ℓ` embeds into `M` via an injective monoid homomorphism. -/
noncomputable def regularDLength (M : Type*) [Monoid M] : ℕ :=
  sSup { ℓ : ℕ | HasMaxMonoidEmbedding M ℓ }

/-- The set of embeddable max-monoid sizes in a finite monoid is bounded above. -/
theorem bddAbove_hasMaxMonoidEmbedding (M : Type*) [Monoid M] [Finite M] :
    BddAbove { ℓ : ℕ | HasMaxMonoidEmbedding M ℓ } :=
  ⟨Nat.card M, fun _ h ↦ h.le_natCard⟩

/-- For any finite monoid `M`, `regularDLength M` is the greatest `ℓ` such that `H_ℓ` embeds
into `M`. -/
theorem isGreatest_regularDLength (M : Type*) [Monoid M] [Finite M] :
    IsGreatest { ℓ : ℕ | HasMaxMonoidEmbedding M ℓ } (regularDLength M) :=
  Nat.sSup_mem ⟨1, hasMaxMonoidEmbedding_one M⟩ (bddAbove_hasMaxMonoidEmbedding M) |> fun hmem ↦
    ⟨hmem, fun _ h ↦ le_csSup (bddAbove_hasMaxMonoidEmbedding M) h⟩

/-- Every finite monoid has regular `𝒟`-length at least `1`. -/
theorem one_le_regularDLength (M : Type*) [Monoid M] [Finite M] :
    1 ≤ regularDLength M :=
  (isGreatest_regularDLength M).2 (hasMaxMonoidEmbedding_one M)

/-- Every finite monoid embeds `H_{L(M)}`. -/
theorem hasMaxMonoidEmbedding_regularDLength (M : Type*) [Monoid M] [Finite M] :
    HasMaxMonoidEmbedding M (regularDLength M) :=
  (isGreatest_regularDLength M).1

/-- No finite monoid embeds `H_{L(M) + 1}`. -/
theorem not_hasMaxMonoidEmbedding_regularDLength_succ (M : Type*) [Monoid M] [Finite M] :
    ¬ HasMaxMonoidEmbedding M (regularDLength M + 1) := fun h ↦
  Nat.not_succ_le_self (regularDLength M) ((isGreatest_regularDLength M).2 h)

/-- Upper bound criterion for `regularDLength M`. -/
theorem regularDLength_le_iff {M : Type*} [Monoid M] [Finite M] {n : ℕ} :
    regularDLength M ≤ n ↔ ∀ ℓ, HasMaxMonoidEmbedding M ℓ → ℓ ≤ n :=
  ⟨fun h _ hℓ ↦ le_trans ((isGreatest_regularDLength M).2 hℓ) h,
   fun h ↦ h (regularDLength M) (hasMaxMonoidEmbedding_regularDLength M)⟩

/-- Lower bound criterion for `regularDLength M`. -/
theorem le_regularDLength_of_embedding {M : Type*} [Monoid M] [Finite M] {ℓ : ℕ}
    (h : HasMaxMonoidEmbedding M ℓ) : ℓ ≤ regularDLength M :=
  (isGreatest_regularDLength M).2 h

/-- Every finite monoid satisfies `L(M) ≤ |M|`. -/
theorem regularDLength_le_natCard (M : Type*) [Monoid M] [Finite M] :
    regularDLength M ≤ Nat.card M :=
  (hasMaxMonoidEmbedding_regularDLength M).le_natCard

/-- `regularDLength` is monotone under injective monoid homomorphisms. -/
theorem regularDLength_le_of_injective {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N]
    {φ : M →* N} (hφ : Function.Injective φ) :
    regularDLength M ≤ regularDLength N := by
  obtain ⟨hL, ψ, hψ⟩ := hasMaxMonoidEmbedding_regularDLength M
  exact le_regularDLength_of_embedding ⟨hL, φ.comp ψ, hφ.comp hψ⟩

end RegularDLength

end Papers.arxiv_2101_05895
