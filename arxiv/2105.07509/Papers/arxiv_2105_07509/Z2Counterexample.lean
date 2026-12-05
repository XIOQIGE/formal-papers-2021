module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aischa Amrhein, "Characterizing Biautomatic
   Groups", arXiv:2105.07509 (v1), https://arxiv.org/abs/2105.07509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07509.Defs

import Mathlib.Computability.NFA

/-!
# The `ℤ²` Counterexample to Epstein et al. Lemma 2.5.5

Formalizes the counterexample on `G = Multiplicative (ℤ × ℤ)` and the refutation of Lemma 2.5.5
from Aischa Amrhein, *Characterizing Biautomatic Groups* (`arXiv:2105.07509v1`, L85-97 & Fig. 1):

- `z2GenSet = {x, y, x⁻¹, y⁻¹}` and `z2Lang = {x^m y^n | m, n ∈ ℤ} · (x y x⁻¹ y⁻¹)*`:
  regular via a 9-state finite NFA and surjective onto `Multiplicative (ℤ × ℤ)`.
- Exact `ℓ¹` word metric (`z2_mulCayley_dist_eq`), `z2Lang_isAutomatic` (`k = 3`),
  `z2Lang_twoSidedFellowTraveler` (`k = 4`), `z2Lang_not_isBiautomatic` (at `t = 4n - 3`), and
  `epsteinLemma255Statement_false`.
- Formalization note (line 95): `z2_errata_counterexample` separates `L⁻¹` from
  `(y x y⁻¹ x⁻¹)* L` via `[y⁻¹, x⁻¹]` and `[x, y]`, and `z2_langInv_eq` proves
  `L⁻¹ = (y x y⁻¹ x⁻¹)* {y^n x^m}`.
-/

public section

namespace Papers.arxiv_2105_07509

open SimpleGraph
open scoped Computability

section GeneratorsAndLanguage

/-- The horizontal generator `x = (1, 0)` of `Multiplicative (ℤ × ℤ)`. -/
def z2X : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, 0)
/-- The vertical generator `y = (0, 1)` of `Multiplicative (ℤ × ℤ)`. -/
def z2Y : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1)
lemma z2X_def : z2X = Multiplicative.ofAdd (1, 0) := by unfold z2X; rfl
lemma z2Y_def : z2Y = Multiplicative.ofAdd (0, 1) := by unfold z2Y; rfl
@[simp] lemma toAdd_z2X : Multiplicative.toAdd z2X = (1, 0) := by rw [z2X_def, toAdd_ofAdd]
@[simp] lemma toAdd_z2Y : Multiplicative.toAdd z2Y = (0, 1) := by rw [z2Y_def, toAdd_ofAdd]

/-- Symmetric generating set `A = {x, y, x⁻¹, y⁻¹}` for `Multiplicative (ℤ × ℤ)`. -/
def z2GenSet : Set (Multiplicative (ℤ × ℤ)) := {z2X, z2Y, z2X⁻¹, z2Y⁻¹}
lemma z2GenSet_def : z2GenSet = {z2X, z2Y, z2X⁻¹, z2Y⁻¹} := by unfold z2GenSet; rfl
/-- `z2GenSet` is finite. -/
theorem z2GenSet_finite : z2GenSet.Finite := by
  rw [z2GenSet_def]; exact (((Set.finite_singleton _).insert _).insert _).insert _
/-- `z2GenSet` is closed under inversion. -/
theorem z2GenSet_inv_closed : ∀ a ∈ z2GenSet, a⁻¹ ∈ z2GenSet := by
  rw [z2GenSet_def]; rintro a (rfl | rfl | rfl | rfl) <;> simp [Set.mem_insert_iff]

/-- Generator letter `x` in `z2GenSet`. -/
def z2GenX : z2GenSet := ⟨z2X, by simp [z2GenSet_def]⟩
/-- Generator letter `y` in `z2GenSet`. -/
def z2GenY : z2GenSet := ⟨z2Y, by simp [z2GenSet_def]⟩
/-- Generator letter `x⁻¹` in `z2GenSet`. -/
def z2GenXInv : z2GenSet := ⟨z2X⁻¹, by simp [z2GenSet_def]⟩
/-- Generator letter `y⁻¹` in `z2GenSet`. -/
def z2GenYInv : z2GenSet := ⟨z2Y⁻¹, by simp [z2GenSet_def]⟩
@[simp] lemma z2GenX_val : z2GenX.1 = z2X := by unfold z2GenX; rfl
@[simp] lemma z2GenY_val : z2GenY.1 = z2Y := by unfold z2GenY; rfl
@[simp] lemma z2GenXInv_val : z2GenXInv.1 = z2X⁻¹ := by unfold z2GenXInv; rfl
@[simp] lemma z2GenYInv_val : z2GenYInv.1 = z2Y⁻¹ := by unfold z2GenYInv; rfl
@[simp] lemma invLetter_z2GenX : invLetter z2GenSet_inv_closed z2GenX = z2GenXInv :=
  Subtype.ext (by simp)
@[simp] lemma invLetter_z2GenY : invLetter z2GenSet_inv_closed z2GenY = z2GenYInv :=
  Subtype.ext (by simp)
@[simp] lemma invLetter_z2GenXInv : invLetter z2GenSet_inv_closed z2GenXInv = z2GenX :=
  Subtype.ext (by simp)
@[simp] lemma invLetter_z2GenYInv : invLetter z2GenSet_inv_closed z2GenYInv = z2GenY :=
  Subtype.ext (by simp)

private lemma z2Gen_ne_pairs :
    z2GenX ≠ z2GenY ∧ z2GenX ≠ z2GenXInv ∧ z2GenX ≠ z2GenYInv ∧
    z2GenY ≠ z2GenXInv ∧ z2GenY ≠ z2GenYInv ∧ z2GenXInv ≠ z2GenYInv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hadd := congrArg (fun a : z2GenSet ↦ Multiplicative.toAdd a.1) h <;>
    simp [toAdd_inv] at hadd

private lemma eq_z2Gen_cases (a : z2GenSet) :
    a = z2GenX ∨ a = z2GenY ∨ a = z2GenXInv ∨ a = z2GenYInv := by
  have h : a.1 = z2X ∨ a.1 = z2Y ∨ a.1 = z2X⁻¹ ∨ a.1 = z2Y⁻¹ := by
    simpa [z2GenSet_def] using a.2
  rcases h with h | h | h | h <;> simp [Subtype.ext_iff, h]

/-- Power word `x^m` over `z2GenSet` for `m : ℤ`. -/
def z2XPow (m : ℤ) : List z2GenSet :=
  if 0 ≤ m then List.replicate m.natAbs z2GenX else List.replicate m.natAbs z2GenXInv
/-- Power word `y^n` over `z2GenSet` for `n : ℤ`. -/
def z2YPow (n : ℤ) : List z2GenSet :=
  if 0 ≤ n then List.replicate n.natAbs z2GenY else List.replicate n.natAbs z2GenYInv
/-- Normal-form word `x^m y^n` representing `(m, n) ∈ ℤ × ℤ`. -/
def z2PairWord (m n : ℤ) : List z2GenSet := z2XPow m ++ z2YPow n
lemma z2XPow_def (m : ℤ) : z2XPow m =
    if 0 ≤ m then List.replicate m.natAbs z2GenX else List.replicate m.natAbs z2GenXInv := by
  unfold z2XPow; rfl
lemma z2YPow_def (n : ℤ) : z2YPow n =
    if 0 ≤ n then List.replicate n.natAbs z2GenY else List.replicate n.natAbs z2GenYInv := by
  unfold z2YPow; rfl
lemma z2PairWord_def (m n : ℤ) : z2PairWord m n = z2XPow m ++ z2YPow n := by
  unfold z2PairWord; rfl
@[simp] lemma z2XPow_zero : z2XPow 0 = [] := by simp [z2XPow_def]
@[simp] lemma z2YPow_zero : z2YPow 0 = [] := by simp [z2YPow_def]
@[simp] lemma length_z2XPow (m : ℤ) : (z2XPow m).length = m.natAbs := by
  rw [z2XPow_def]; split_ifs <;> simp
@[simp] lemma length_z2YPow (n : ℤ) : (z2YPow n).length = n.natAbs := by
  rw [z2YPow_def]; split_ifs <;> simp
@[simp] lemma length_z2PairWord (m n : ℤ) : (z2PairWord m n).length = m.natAbs + n.natAbs := by
  simp [z2PairWord_def]

private lemma wordEval_replicate_eq (a : z2GenSet) (k : ℕ) :
    Multiplicative.toAdd (wordEval z2GenSet (List.replicate k a)) =
      (k : ℤ) • Multiplicative.toAdd a.1 := by
  induction k with | zero => simp [wordEval_nil] | succ k ih =>
    rw [List.replicate_succ, wordEval_cons, toAdd_mul, ih, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul, add_comm]

@[simp] lemma toAdd_wordEval_z2XPow (m : ℤ) :
    Multiplicative.toAdd (wordEval z2GenSet (z2XPow m)) = (m, 0) := by
  rw [z2XPow_def]; split_ifs with hm
  · rw [wordEval_replicate_eq, z2GenX_val, toAdd_z2X]; ext <;> simp [Int.natAbs_of_nonneg hm]
  · rw [wordEval_replicate_eq, z2GenXInv_val, toAdd_inv, toAdd_z2X]
    ext <;> simp [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm)]
@[simp] lemma toAdd_wordEval_z2YPow (n : ℤ) :
    Multiplicative.toAdd (wordEval z2GenSet (z2YPow n)) = (0, n) := by
  rw [z2YPow_def]; split_ifs with hn
  · rw [wordEval_replicate_eq, z2GenY_val, toAdd_z2Y]; ext <;> simp [Int.natAbs_of_nonneg hn]
  · rw [wordEval_replicate_eq, z2GenYInv_val, toAdd_inv, toAdd_z2Y]
    ext <;> simp [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)]
@[simp] lemma wordEval_z2PairWord (m n : ℤ) :
    wordEval z2GenSet (z2PairWord m n) = Multiplicative.ofAdd (m, n) := by
  apply Multiplicative.toAdd.injective; simp [z2PairWord_def, wordEval_append]

private lemma wordEval_mem_closure_ne_nil :
    ∀ {w : List z2GenSet}, w ≠ [] → wordEval z2GenSet w ∈ Subsemigroup.closure z2GenSet
  | [], h => absurd rfl h
  | [a], _ => wordEval_singleton z2GenSet a ▸ Subsemigroup.subset_closure a.2
  | a :: b :: w, _ => wordEval_cons z2GenSet a (b :: w) ▸ Subsemigroup.mul_mem _
      (Subsemigroup.subset_closure a.2) (wordEval_mem_closure_ne_nil (List.cons_ne_nil b w))

/-- `z2GenSet` generates `Multiplicative (ℤ × ℤ)` as a semigroup. -/
theorem subsemigroup_closure_z2GenSet_eq_top : Subsemigroup.closure z2GenSet = ⊤ := by
  rw [eq_top_iff]; intro g _; by_cases hg1 : g = 1
  · subst hg1; rw [show (1 : Multiplicative (ℤ × ℤ)) = z2X * z2X⁻¹ from (mul_inv_cancel z2X).symm]
    exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (by simp [z2GenSet_def]))
      (Subsemigroup.subset_closure (by simp [z2GenSet_def]))
  · let w := z2PairWord (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2
    have hw : wordEval z2GenSet w = g := by simp [w, wordEval_z2PairWord]
    exact hw ▸ wordEval_mem_closure_ne_nil (fun hnil ↦ hg1 (by rw [← hw, hnil, wordEval_nil]))

/-- The unit-square loop `x y x⁻¹ y⁻¹` over `z2GenSet`. -/
def z2LoopWord : List z2GenSet := [z2GenX, z2GenY, z2GenXInv, z2GenYInv]
/-- The inverted unit-square loop `y x y⁻¹ x⁻¹` over `z2GenSet`. -/
def z2InvLoopWord : List z2GenSet := [z2GenY, z2GenX, z2GenYInv, z2GenXInv]
lemma z2LoopWord_def : z2LoopWord = [z2GenX, z2GenY, z2GenXInv, z2GenYInv] := by
  unfold z2LoopWord; rfl
lemma z2InvLoopWord_def : z2InvLoopWord = [z2GenY, z2GenX, z2GenYInv, z2GenXInv] := by
  unfold z2InvLoopWord; rfl
@[simp] lemma length_z2LoopWord : z2LoopWord.length = 4 := by rw [z2LoopWord_def]; rfl
@[simp] lemma length_z2InvLoopWord : z2InvLoopWord.length = 4 := by rw [z2InvLoopWord_def]; rfl
@[simp] lemma wordEval_z2LoopWord : wordEval z2GenSet z2LoopWord = 1 := by
  apply Multiplicative.toAdd.injective; simp [z2LoopWord_def, wordEval_def]
@[simp] lemma wordEval_z2InvLoopWord : wordEval z2GenSet z2InvLoopWord = 1 := by
  apply Multiplicative.toAdd.injective; simp [z2InvLoopWord_def, wordEval_def]
@[simp] lemma wordInv_z2LoopWord : wordInv z2GenSet_inv_closed z2LoopWord = z2InvLoopWord := by
  simp [wordInv_def, z2LoopWord_def, z2InvLoopWord_def]
@[simp] lemma wordInv_z2InvLoopWord : wordInv z2GenSet_inv_closed z2InvLoopWord = z2LoopWord := by
  simp [wordInv_def, z2LoopWord_def, z2InvLoopWord_def]

/-- Counterexample language `L = {x^m y^n | m, n ∈ ℤ} · (x y x⁻¹ y⁻¹)*` over `z2GenSet`. -/
def z2Lang : Language z2GenSet :=
  (show Language z2GenSet from {w | ∃ m n : ℤ, w = z2PairWord m n}) *
    ({z2LoopWord} : Language z2GenSet)∗
lemma z2Lang_def : z2Lang = (show Language z2GenSet from {w | ∃ m n : ℤ, w = z2PairWord m n}) *
    ({z2LoopWord} : Language z2GenSet)∗ := by unfold z2Lang; rfl
/-- Prefix-swapped language `{y^n x^m | m, n ∈ ℤ}` appearing in the true inverse `L⁻¹`. -/
def z2YXPrefixLang : Language z2GenSet := {w | ∃ m n : ℤ, w = z2YPow n ++ z2XPow m}
lemma z2YXPrefixLang_def :
    z2YXPrefixLang = {w | ∃ m n : ℤ, w = z2YPow n ++ z2XPow m} := by unfold z2YXPrefixLang; rfl

private lemma mem_kstar_singleton_iff {α : Type*} (u w : List α) :
    w ∈ ({u} : Language α)∗ ↔ ∃ k : ℕ, w = (List.replicate k u).flatten := by
  rw [Language.mem_kstar]; constructor
  · rintro ⟨L, rfl, hL⟩
    exact ⟨L.length, congrArg List.flatten (List.eq_replicate_iff.mpr ⟨rfl, hL⟩)⟩
  · rintro ⟨k, rfl⟩; exact ⟨List.replicate k u, rfl, fun _ h ↦ (List.mem_replicate.mp h).2⟩
private lemma wordEval_flatten_replicate_eq_one {u : List z2GenSet} (h : wordEval z2GenSet u = 1)
    (k : ℕ) : wordEval z2GenSet (List.replicate k u).flatten = 1 := by
  induction k with | zero => simp [wordEval_nil] | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, wordEval_append, h, one_mul, ih]
private lemma wordEval_flatten_replicate_z2LoopWord (k : ℕ) :
    wordEval z2GenSet (List.replicate k z2LoopWord).flatten = 1 :=
  wordEval_flatten_replicate_eq_one wordEval_z2LoopWord k
private lemma wordEval_flatten_replicate_z2InvLoopWord (k : ℕ) :
    wordEval z2GenSet (List.replicate k z2InvLoopWord).flatten = 1 :=
  wordEval_flatten_replicate_eq_one wordEval_z2InvLoopWord k
private lemma wordInv_flatten_replicate (u : List z2GenSet) (k : ℕ) :
    wordInv z2GenSet_inv_closed (List.replicate k u).flatten =
      (List.replicate k (wordInv z2GenSet_inv_closed u)).flatten := by
  induction k with | zero => simp | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, wordInv_append, ih, List.replicate_succ',
      List.flatten_append, List.flatten_singleton]
private lemma wordInv_replicate (a : z2GenSet) (k : ℕ) :
    wordInv z2GenSet_inv_closed (List.replicate k a) =
      List.replicate k (invLetter z2GenSet_inv_closed a) := by
  induction k with | zero => simp | succ k ih =>
    rw [List.replicate_succ, wordInv_cons, ih, List.replicate_succ']
private lemma wordInv_z2XPow (m : ℤ) : wordInv z2GenSet_inv_closed (z2XPow m) = z2XPow (-m) := by
  rw [z2XPow_def, z2XPow_def]; split_ifs
  exacts [by rw [show m = 0 by omega]; simp, by simp [wordInv_replicate],
    by simp [wordInv_replicate], by omega]
private lemma wordInv_z2YPow (n : ℤ) : wordInv z2GenSet_inv_closed (z2YPow n) = z2YPow (-n) := by
  rw [z2YPow_def, z2YPow_def]; split_ifs
  exacts [by rw [show n = 0 by omega]; simp, by simp [wordInv_replicate],
    by simp [wordInv_replicate], by omega]
private lemma mem_z2Lang_iff (w : List z2GenSet) : w ∈ z2Lang ↔
    ∃ m n : ℤ, ∃ k : ℕ, w = z2PairWord m n ++ (List.replicate k z2LoopWord).flatten := by
  rw [z2Lang_def, Language.mem_mul]; constructor
  · rintro ⟨_, ⟨m, n, rfl⟩, b, hb, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_kstar_singleton_iff z2LoopWord b).mp hb; exact ⟨m, n, k, rfl⟩
  · rintro ⟨m, n, k, rfl⟩
    exact ⟨z2PairWord m n, ⟨m, n, rfl⟩, _,
      (mem_kstar_singleton_iff z2LoopWord _).mpr ⟨k, rfl⟩, rfl⟩

/-- `z2Lang` maps surjectively onto `Multiplicative (ℤ × ℤ)` under `wordEval`. -/
theorem z2Lang_surjective : ∀ g : Multiplicative (ℤ × ℤ),
    ∃ w ∈ z2Lang, wordEval z2GenSet w = g := fun g ↦
  ⟨z2PairWord (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2,
    (mem_z2Lang_iff _).mpr ⟨(Multiplicative.toAdd g).1, (Multiplicative.toAdd g).2, 0, by simp⟩,
    by simp [wordEval_z2PairWord]⟩

end GeneratorsAndLanguage

section CayleyMetric

private lemma z2_adj_step_l1 {u v : Multiplicative (ℤ × ℤ)} (h : (mulCayley z2GenSet).Adj u v) :
    ((Multiplicative.toAdd u).1 - (Multiplicative.toAdd v).1).natAbs +
      ((Multiplicative.toAdd u).2 - (Multiplicative.toAdd v).2).natAbs = 1 := by
  rw [mulCayley_adj] at h
  have hmem : u⁻¹ * v ∈ ({z2X, z2Y, z2X⁻¹, z2Y⁻¹} : Set (Multiplicative (ℤ × ℤ))) := by
    rw [← z2GenSet_def]; rcases h.2 with hm | hm
    exacts [hm, by simpa [mul_inv_rev] using z2GenSet_inv_closed (v⁻¹ * u) hm]
  have hadd : Multiplicative.toAdd v - Multiplicative.toAdd u =
      Multiplicative.toAdd (u⁻¹ * v) := by rw [toAdd_mul, toAdd_inv]; abel
  rcases hmem with heq | heq | heq | heq <;> rw [heq] at hadd <;>
    have := congrArg Prod.fst hadd <;> have := congrArg Prod.snd hadd <;>
    simp [toAdd_inv] at * <;> omega

private lemma l1_le_walk_length {u v : Multiplicative (ℤ × ℤ)}
    (p : (mulCayley z2GenSet).Walk u v) :
    ((Multiplicative.toAdd u).1 - (Multiplicative.toAdd v).1).natAbs +
      ((Multiplicative.toAdd u).2 - (Multiplicative.toAdd v).2).natAbs ≤ p.length := by
  induction p with | nil => simp | @cons u _ v hadj _ ih =>
    have := z2_adj_step_l1 hadj; rw [Walk.length_cons]; omega

/-- Exact word metric on `mulCayley z2GenSet`: combinatorial distance equals `ℓ¹` distance. -/
theorem z2_mulCayley_dist_eq (u v : Multiplicative (ℤ × ℤ)) :
    (mulCayley z2GenSet).dist u v =
      ((Multiplicative.toAdd u).1 - (Multiplicative.toAdd v).1).natAbs +
        ((Multiplicative.toAdd u).2 - (Multiplicative.toAdd v).2).natAbs := by
  have hconn :=
    connected_mulCayley_of_subsemigroup_closure_eq_top subsemigroup_closure_z2GenSet_eq_top
  refine le_antisymm ?_ ?_
  · let w := z2PairWord ((Multiplicative.toAdd v).1 - (Multiplicative.toAdd u).1)
      ((Multiplicative.toAdd v).2 - (Multiplicative.toAdd u).2)
    let L : List (Multiplicative (ℤ × ℤ)) := w.map Subtype.val
    have hlen : L.length = ((Multiplicative.toAdd u).1 - (Multiplicative.toAdd v).1).natAbs +
        ((Multiplicative.toAdd u).2 - (Multiplicative.toAdd v).2).natAbs := by simp [L, w]; omega
    have hprod : L.prod = u⁻¹ * v := by
      rw [show L.prod = wordEval z2GenSet w by simp [L, wordEval_def], wordEval_z2PairWord]
      apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd, toAdd_mul, toAdd_inv]
      ext <;> simp [sub_eq_neg_add]
    obtain ⟨p, hp⟩ := (exists_walk_length_le_mulCayley_iff_mem z2GenSet).mpr ⟨L, hlen.le,
      fun g hg ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg; exact Or.inl a.2, hprod⟩
    exact (SimpleGraph.dist_le p).trans hp
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v; exact hp ▸ l1_le_walk_length p

/-- Coordinate form of `z2_mulCayley_dist_eq` for `Multiplicative.ofAdd`. -/
theorem z2_mulCayley_dist_ofAdd (p q : ℤ × ℤ) :
    (mulCayley z2GenSet).dist (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) =
      (p.1 - q.1).natAbs + (p.2 - q.2).natAbs :=
  z2_mulCayley_dist_eq (Multiplicative.ofAdd p) (Multiplicative.ofAdd q)

end CayleyMetric

section Regularity

private inductive Z2State | q0 | qXPos | qXNeg | qYPos | qYNeg | qL0 | qL1 | qL2 | qL3
  deriving DecidableEq

private def z2StateEquiv : Z2State ≃ Fin 9 where
  toFun | .q0 => 0 | .qXPos => 1 | .qXNeg => 2 | .qYPos => 3 | .qYNeg => 4
        | .qL0 => 5 | .qL1 => 6 | .qL2 => 7 | .qL3 => 8
  invFun | 0 => .q0 | 1 => .qXPos | 2 => .qXNeg | 3 => .qYPos | 4 => .qYNeg
         | 5 => .qL0 | 6 => .qL1 | 7 => .qL2 | 8 => .qL3
  left_inv s := by cases s <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega

private instance instFintypeZ2State : Fintype Z2State := Fintype.ofEquiv (Fin 9) z2StateEquiv.symm

private def z2NFA : NFA z2GenSet Z2State where
  step s a := by
    classical
    exact match s with
    | .q0 => if a = z2GenX then {.qXPos, .qL1} else if a = z2GenXInv then {.qXNeg}
        else if a = z2GenY then {.qYPos} else {.qYNeg}
    | .qXPos => if a = z2GenX then {.qXPos, .qL1} else if a = z2GenY then {.qYPos}
        else if a = z2GenYInv then {.qYNeg} else ∅
    | .qXNeg => if a = z2GenXInv then {.qXNeg} else if a = z2GenX then {.qL1}
        else if a = z2GenY then {.qYPos} else {.qYNeg}
    | .qYPos => if a = z2GenY then {.qYPos} else if a = z2GenX then {.qL1} else ∅
    | .qYNeg => if a = z2GenYInv then {.qYNeg} else if a = z2GenX then {.qL1} else ∅
    | .qL0 => if a = z2GenX then {.qL1} else ∅
    | .qL1 => if a = z2GenY then {.qL2} else ∅
    | .qL2 => if a = z2GenXInv then {.qL3} else ∅
    | .qL3 => if a = z2GenYInv then {.qL0} else ∅
  start := {.q0}
  accept := {.q0, .qXPos, .qXNeg, .qYPos, .qYNeg, .qL0}

private lemma z2NFA_step_x (s : Z2State) : z2NFA.step s z2GenX = match s with
    | .q0 | .qXPos => {.qXPos, .qL1} | .qXNeg | .qYPos | .qYNeg | .qL0 => {.qL1} | _ => ∅ := by
  have h := z2Gen_ne_pairs; cases s <;> simp [z2NFA, h.1, h.2.1, h.2.2.1]
private lemma z2NFA_step_y (s : Z2State) : z2NFA.step s z2GenY = match s with
    | .q0 | .qXPos | .qXNeg | .qYPos => {.qYPos} | .qL1 => {.qL2} | _ => ∅ := by
  have h := z2Gen_ne_pairs; cases s <;> simp [z2NFA, h.1.symm, h.2.2.2.1, h.2.2.2.2.1]
private lemma z2NFA_step_xInv (s : Z2State) : z2NFA.step s z2GenXInv = match s with
    | .q0 | .qXNeg => {.qXNeg} | .qL2 => {.qL3} | _ => ∅ := by
  have h := z2Gen_ne_pairs; cases s <;> simp [z2NFA, h.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2]
private lemma z2NFA_step_yInv (s : Z2State) : z2NFA.step s z2GenYInv = match s with
    | .q0 | .qXPos | .qXNeg | .qYNeg => {.qYNeg} | .qL3 => {.qL0} | _ => ∅ := by
  have h := z2Gen_ne_pairs
  cases s <;> simp [z2NFA, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

private lemma z2NFA_eval_loops (s : Z2State) (hs : s ∈ z2NFA.accept) (k : ℕ) :
    ∃ t ∈ z2NFA.accept, t ∈ z2NFA.evalFrom {s} (List.replicate k z2LoopWord).flatten := by
  induction k generalizing s with
  | zero => exact ⟨s, hs, by simp⟩
  | succ k ih =>
    have hx : Z2State.qL1 ∈ z2NFA.step s z2GenX := by
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [z2NFA_step_x]
    have hloop : Z2State.qL0 ∈ z2NFA.evalFrom {s} z2LoopWord := by
      rw [z2LoopWord_def, NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      refine ⟨.qL1, hx, ?_⟩
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      refine ⟨.qL2, by simp [z2NFA_step_y], ?_⟩
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
      exact ⟨.qL3, by simp [z2NFA_step_xInv], by simp [z2NFA_step_yInv]⟩
    obtain ⟨t, htacc, ht⟩ := ih .qL0 (by simp [z2NFA])
    refine ⟨t, htacc, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨.qL0, hloop, ht⟩

private lemma z2NFA_eval_replicate (a : z2GenSet) (s t : Z2State)
    (h0 : t ∈ z2NFA.step s a) (h1 : t ∈ z2NFA.step t a) (k : ℕ) :
    (if k = 0 then s else t) ∈ z2NFA.evalFrom {s} (List.replicate k a) := by
  induction k with | zero => simp | succ k ih =>
    rw [List.replicate_succ', NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨if k = 0 then s else t, ih, by cases k <;> simp [h0, h1]⟩

private def Z2StateSpec (s : Z2State) (w : List z2GenSet) : Prop :=
  match s with
  | .q0 => w ∈ z2Lang
  | .qXPos =>
    ∃ m ≥ 0, ∃ n : ℤ, ∃ k : ℕ, w = z2PairWord m n ++ (List.replicate k z2LoopWord).flatten
  | .qXNeg =>
    ∃ m ≤ 0, ∃ n : ℤ, ∃ k : ℕ, w = z2PairWord m n ++ (List.replicate k z2LoopWord).flatten
  | .qYPos => ∃ n ≥ 0, ∃ k : ℕ, w = z2YPow n ++ (List.replicate k z2LoopWord).flatten
  | .qYNeg => ∃ n ≤ 0, ∃ k : ℕ, w = z2YPow n ++ (List.replicate k z2LoopWord).flatten
  | .qL0 => ∃ k : ℕ, w = (List.replicate k z2LoopWord).flatten
  | .qL1 => ∃ k : ℕ, w = [z2GenY, z2GenXInv, z2GenYInv] ++ (List.replicate k z2LoopWord).flatten
  | .qL2 => ∃ k : ℕ, w = [z2GenXInv, z2GenYInv] ++ (List.replicate k z2LoopWord).flatten
  | .qL3 => ∃ k : ℕ, w = [z2GenYInv] ++ (List.replicate k z2LoopWord).flatten

private lemma z2XPow_cons_pos {m : ℤ} (hm : 0 ≤ m) : z2GenX :: z2XPow m = z2XPow (m + 1) := by
  simp [z2XPow_def, hm, show 0 ≤ m + 1 by omega, show (m + 1).natAbs = m.natAbs + 1 by omega,
    List.replicate_succ]
private lemma z2XPow_cons_neg {m : ℤ} (hm : m ≤ 0) : z2GenXInv :: z2XPow m = z2XPow (m - 1) := by
  rw [z2XPow_def, z2XPow_def]; split_ifs <;> try omega
  · rw [show m = 0 by omega]; simp
  · rw [show (m - 1).natAbs = m.natAbs + 1 by omega, List.replicate_succ]
private lemma z2YPow_cons_pos {n : ℤ} (hn : 0 ≤ n) : z2GenY :: z2YPow n = z2YPow (n + 1) := by
  simp [z2YPow_def, hn, show 0 ≤ n + 1 by omega, show (n + 1).natAbs = n.natAbs + 1 by omega,
    List.replicate_succ]
private lemma z2YPow_cons_neg {n : ℤ} (hn : n ≤ 0) : z2GenYInv :: z2YPow n = z2YPow (n - 1) := by
  rw [z2YPow_def, z2YPow_def]; split_ifs <;> try omega
  · rw [show n = 0 by omega]; simp
  · rw [show (n - 1).natAbs = n.natAbs + 1 by omega, List.replicate_succ]

private lemma z2StateSpec_of_evalFrom : ∀ (w : List z2GenSet) (s t : Z2State),
    t ∈ z2NFA.accept → t ∈ z2NFA.evalFrom {s} w → Z2StateSpec s w
  | [], s, t, ht, hmem => by
    obtain rfl : s = t := (Set.mem_singleton_iff.mp (by simpa using hmem)).symm
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(mem_z2Lang_iff []).mpr ⟨0, 0, 0, by simp [z2PairWord_def]⟩,
      ⟨0, le_rfl, 0, 0, by simp [z2PairWord_def]⟩, ⟨0, le_rfl, 0, 0, by simp [z2PairWord_def]⟩,
      ⟨0, le_rfl, 0, by simp⟩, ⟨0, le_rfl, 0, by simp⟩, ⟨0, by simp⟩]
  | a :: w, s, t, ht, hmem => by
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at hmem
    obtain ⟨s', hs', hmem'⟩ := hmem; have ih := z2StateSpec_of_evalFrom w s' t ht hmem'
    rcases eq_z2Gen_cases a with rfl | rfl | rfl | rfl
    · cases s <;> simp only [z2NFA_step_x, Set.mem_empty_iff_false, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hs'
      · rcases hs' with rfl | rfl
        · obtain ⟨m, hm, n, k, rfl⟩ := ih; exact (mem_z2Lang_iff _).mpr ⟨m + 1, n, k, by
            simp only [z2PairWord_def, List.append_assoc, ← List.cons_append, z2XPow_cons_pos hm]⟩
        · obtain ⟨k, rfl⟩ := ih; exact (mem_z2Lang_iff _).mpr ⟨0, 0, k + 1, by
            simp [z2PairWord_def, z2LoopWord_def, List.replicate_succ]⟩
      · rcases hs' with rfl | rfl
        · obtain ⟨m, hm, n, k, rfl⟩ := ih; exact ⟨m + 1, by omega, n, k, by
            simp only [z2PairWord_def, List.append_assoc, ← List.cons_append, z2XPow_cons_pos hm]⟩
        · obtain ⟨k, rfl⟩ := ih; exact ⟨0, le_rfl, 0, k + 1, by
            simp [z2PairWord_def, z2LoopWord_def, List.replicate_succ]⟩
      · subst hs'; obtain ⟨k, rfl⟩ := ih; exact ⟨0, le_rfl, 0, k + 1, by
          simp [z2PairWord_def, z2LoopWord_def, List.replicate_succ]⟩
      · subst hs'; obtain ⟨k, rfl⟩ := ih
        exact ⟨0, le_rfl, k + 1, by simp [z2LoopWord_def, List.replicate_succ]⟩
      · subst hs'; obtain ⟨k, rfl⟩ := ih
        exact ⟨0, le_rfl, k + 1, by simp [z2LoopWord_def, List.replicate_succ]⟩
      · subst hs'; obtain ⟨k, rfl⟩ := ih
        exact ⟨k + 1, by simp [z2LoopWord_def, List.replicate_succ]⟩
    · cases s <;>
        simp only [z2NFA_step_y, Set.mem_empty_iff_false, Set.mem_singleton_iff] at hs' <;>
        subst hs'
      · obtain ⟨n, hn, k, rfl⟩ := ih; exact (mem_z2Lang_iff _).mpr
          ⟨0, n + 1, k, by simp [z2PairWord_def, ← List.cons_append, z2YPow_cons_pos hn]⟩
      · obtain ⟨n, hn, k, rfl⟩ := ih; exact ⟨0, le_rfl, n + 1, k, by
          simp [z2PairWord_def, ← List.cons_append, z2YPow_cons_pos hn]⟩
      · obtain ⟨n, hn, k, rfl⟩ := ih; exact ⟨0, le_rfl, n + 1, k, by
          simp [z2PairWord_def, ← List.cons_append, z2YPow_cons_pos hn]⟩
      · obtain ⟨n, hn, k, rfl⟩ := ih
        exact ⟨n + 1, by omega, k, by rw [← List.cons_append, z2YPow_cons_pos hn]⟩
      · obtain ⟨k, rfl⟩ := ih; exact ⟨k, rfl⟩
    · cases s <;>
        simp only [z2NFA_step_xInv, Set.mem_empty_iff_false, Set.mem_singleton_iff] at hs' <;>
        subst hs'
      · obtain ⟨m, hm, n, k, rfl⟩ := ih; exact (mem_z2Lang_iff _).mpr ⟨m - 1, n, k, by
          simp only [z2PairWord_def, List.append_assoc, ← List.cons_append, z2XPow_cons_neg hm]⟩
      · obtain ⟨m, hm, n, k, rfl⟩ := ih; exact ⟨m - 1, by omega, n, k, by
          simp only [z2PairWord_def, List.append_assoc, ← List.cons_append, z2XPow_cons_neg hm]⟩
      · obtain ⟨k, rfl⟩ := ih; exact ⟨k, rfl⟩
    · cases s <;>
        simp only [z2NFA_step_yInv, Set.mem_empty_iff_false, Set.mem_singleton_iff] at hs' <;>
        subst hs'
      · obtain ⟨n, hn, k, rfl⟩ := ih; exact (mem_z2Lang_iff _).mpr
          ⟨0, n - 1, k, by simp [z2PairWord_def, ← List.cons_append, z2YPow_cons_neg hn]⟩
      · obtain ⟨n, hn, k, rfl⟩ := ih; exact ⟨0, le_rfl, n - 1, k, by
          simp [z2PairWord_def, ← List.cons_append, z2YPow_cons_neg hn]⟩
      · obtain ⟨n, hn, k, rfl⟩ := ih; exact ⟨0, le_rfl, n - 1, k, by
          simp [z2PairWord_def, ← List.cons_append, z2YPow_cons_neg hn]⟩
      · obtain ⟨n, hn, k, rfl⟩ := ih
        exact ⟨n - 1, by omega, k, by rw [← List.cons_append, z2YPow_cons_neg hn]⟩
      · obtain ⟨k, rfl⟩ := ih; exact ⟨k, rfl⟩

private lemma z2NFA_accepts_eq : z2NFA.accepts = z2Lang := by
  ext w; rw [NFA.mem_accepts]; constructor
  · rintro ⟨t, ht, hmem⟩; exact z2StateSpec_of_evalFrom w .q0 t ht hmem
  · intro hw; obtain ⟨m, n, k, rfl⟩ := (mem_z2Lang_iff w).mp hw
    have hx : ∃ s ∈ ({Z2State.q0, .qXPos, .qXNeg} : Set Z2State),
        s ∈ z2NFA.evalFrom {.q0} (z2XPow m) := by
      rw [z2XPow_def]; split_ifs
      exacts [⟨_, by split_ifs <;> simp, z2NFA_eval_replicate z2GenX .q0 .qXPos
          (by simp [z2NFA_step_x]) (by simp [z2NFA_step_x]) m.natAbs⟩,
        ⟨_, by split_ifs <;> simp, z2NFA_eval_replicate z2GenXInv .q0 .qXNeg
          (by simp [z2NFA_step_xInv]) (by simp [z2NFA_step_xInv]) m.natAbs⟩]
    obtain ⟨s₁, hs₁, hmem₁⟩ := hx
    have hy : ∃ s₂ ∈ z2NFA.accept, s₂ ∈ z2NFA.evalFrom {s₁} (z2YPow n) := by
      rw [z2YPow_def]; split_ifs
      exacts [⟨_, by split_ifs <;> rcases hs₁ with rfl | rfl | rfl <;> simp [z2NFA],
          z2NFA_eval_replicate z2GenY s₁ .qYPos (by rcases hs₁ with rfl | rfl | rfl <;>
            simp [z2NFA_step_y]) (by simp [z2NFA_step_y]) n.natAbs⟩,
        ⟨_, by split_ifs <;> rcases hs₁ with rfl | rfl | rfl <;> simp [z2NFA],
          z2NFA_eval_replicate z2GenYInv s₁ .qYNeg (by rcases hs₁ with rfl | rfl | rfl <;>
            simp [z2NFA_step_yInv]) (by simp [z2NFA_step_yInv]) n.natAbs⟩]
    obtain ⟨s₂, hs₂, hmem₂⟩ := hy; obtain ⟨t, ht, hmem₃⟩ := z2NFA_eval_loops s₂ hs₂ k
    refine ⟨t, ht, ?_⟩
    rw [z2PairWord_def, List.append_assoc, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨s₁, hmem₁, by
      rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]; exact ⟨s₂, hmem₂, hmem₃⟩⟩

/-- `z2Lang` is a regular language over `z2GenSet`. -/
theorem z2Lang_isRegular : z2Lang.IsRegular := by
  rw [← z2NFA_accepts_eq, ← z2NFA.toDFA_correct]
  exact Language.isRegular_iff.mpr ⟨Set Z2State, inferInstance, z2NFA.toDFA, rfl⟩

end Regularity

section CoordinatePaths

private def z2Clamp (target : ℤ) (steps : ℕ) : ℤ :=
  max (-(steps : ℤ)) (min (steps : ℤ) target)
private def z2Pref (m n : ℤ) (i : ℕ) : ℤ × ℤ := (z2Clamp m i, z2Clamp n (i - m.natAbs))
private def z2ShiftPref (ax ay m n : ℤ) (la i : ℕ) : ℤ × ℤ :=
  if i < la then (0, 0) else (ax + z2Clamp m (i - la), ay + z2Clamp n (i - la - m.natAbs))
private def z2Dist (p q : ℤ × ℤ) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs
private def z2LoopPt : ℕ → ℤ × ℤ | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | _ => (0, 1)
private def z2Coord (w : List z2GenSet) (i : ℕ) : ℤ × ℤ :=
  Multiplicative.toAdd (wordEval z2GenSet (w.take i))

private lemma z2Coord_eq_dist (u v : List z2GenSet) (i j : ℕ) :
    (mulCayley z2GenSet).dist (wordEval z2GenSet (u.take i)) (wordEval z2GenSet (v.take j)) =
      z2Dist (z2Coord u i) (z2Coord v j) := z2_mulCayley_dist_eq _ _
private lemma z2Dist_symm (p q : ℤ × ℤ) : z2Dist p q = z2Dist q p := by simp only [z2Dist]; omega
private lemma z2Dist_triangle (p q r : ℤ × ℤ) : z2Dist p r ≤ z2Dist p q + z2Dist q r := by
  simp only [z2Dist]; omega
private lemma z2Dist_quad (p q r s : ℤ × ℤ) :
    z2Dist p s ≤ z2Dist p q + z2Dist q r + z2Dist s r := by
  have := z2Dist_triangle p q s; have := z2Dist_triangle q r s; rw [z2Dist_symm r s] at *; omega
private lemma z2Dist_add_le (m₁ n₁ m₂ n₂ : ℤ) (p q : ℤ × ℤ) :
    z2Dist ((m₁, n₁) + p) ((m₂, n₂) + q) ≤ (m₁ - m₂).natAbs + (n₁ - n₂).natAbs + z2Dist p q := by
  simp only [z2Dist, Prod.fst_add, Prod.snd_add]; omega
private lemma z2Dist_add_right_le (m₁ n₁ m₂ n₂ : ℤ) (p : ℤ × ℤ) :
    z2Dist ((m₁, n₁) + p) (m₂, n₂) ≤ (m₁ - m₂).natAbs + (n₁ - n₂).natAbs + z2Dist p (0, 0) := by
  simpa [Prod.mk_add_mk] using z2Dist_add_le m₁ n₁ m₂ n₂ p (0, 0)
private lemma z2Dist_add_left_le (m₁ n₁ m₂ n₂ : ℤ) (q : ℤ × ℤ) :
    z2Dist (m₁, n₁) ((m₂, n₂) + q) ≤ (m₁ - m₂).natAbs + (n₁ - n₂).natAbs + z2Dist (0, 0) q := by
  simpa [Prod.mk_add_mk] using z2Dist_add_le m₁ n₁ m₂ n₂ (0, 0) q
private lemma z2LoopPt_bounds (r : ℕ) : 0 ≤ (z2LoopPt (r % 4)).1 ∧ (z2LoopPt (r % 4)).1 ≤ 1 ∧
    0 ≤ (z2LoopPt (r % 4)).2 ∧ (z2LoopPt (r % 4)).2 ≤ 1 := by
  rcases (by omega : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3) with h | h | h | h <;>
    simp [h, z2LoopPt]
private lemma z2LoopPt_mod (r : ℕ) : z2Dist (z2LoopPt (r % 4)) (0, 0) ≤ 2 := by
  have := z2LoopPt_bounds r; simp only [z2Dist]; omega
private lemma z2LoopPt_dist_le_two (r₁ r₂ : ℕ) :
    z2Dist (z2LoopPt (r₁ % 4)) (z2LoopPt (r₂ % 4)) ≤ 2 := by
  have := z2LoopPt_bounds r₁; have := z2LoopPt_bounds r₂; simp only [z2Dist]; omega
private lemma z2LoopPt_adj_of_sub {j a b : ℕ} (ha : a ≤ j) (hb : b ≤ j)
    (h : (a : ℤ) - b = -1 ∨ (a : ℤ) - b = 0 ∨ (a : ℤ) - b = 1 ∨ (a : ℤ) - b = 3) :
    z2Dist (z2LoopPt ((j - a) % 4)) (z2LoopPt ((j - b) % 4)) ≤ 1 := by
  have hm : ((j - a) % 4 + 1) % 4 = (j - b) % 4 ∨ ((j - b) % 4 + 1) % 4 = (j - a) % 4 ∨
      (j - a) % 4 = (j - b) % 4 := by omega
  rcases (by omega : (j - a) % 4 = 0 ∨ (j - a) % 4 = 1 ∨ (j - a) % 4 = 2 ∨
      (j - a) % 4 = 3) with h1 | h1 | h1 | h1 <;>
    rcases (by omega : (j - b) % 4 = 0 ∨ (j - b) % 4 = 1 ∨ (j - b) % 4 = 2 ∨
      (j - b) % 4 = 3) with h2 | h2 | h2 | h2 <;> simp [h1, h2, z2LoopPt, z2Dist] at hm ⊢
private lemma z2Clamp_eq_of_le (x : ℤ) {r : ℕ} (h : x.natAbs ≤ r) : z2Clamp x r = x := by
  unfold z2Clamp; omega
private lemma z2Clamp_natAbs_le (x : ℤ) (r : ℕ) : (z2Clamp x r).natAbs ≤ r := by
  unfold z2Clamp; omega
private lemma z2Clamp_of_le_natAbs (x : ℤ) {r : ℕ} (h : r ≤ x.natAbs) :
    z2Clamp x r = if 0 ≤ x then (r : ℤ) else -(r : ℤ) := by unfold z2Clamp; split_ifs <;> omega
private lemma z2Clamp_dist_self (x : ℤ) {r : ℕ} (h : r ≤ x.natAbs) :
    (z2Clamp x r - x).natAbs = x.natAbs - r := by unfold z2Clamp; omega
private lemma z2Clamp_sub_le (x y : ℤ) (r s : ℕ) :
    (z2Clamp x r - z2Clamp y s).natAbs ≤ (x - y).natAbs + ((r : ℤ) - (s : ℤ)).natAbs := by
  unfold z2Clamp; omega
private lemma cast_min_natAbs_pos {x : ℤ} (hx : 0 ≤ x) (r : ℕ) :
    ((min r x.natAbs : ℕ) : ℤ) = z2Clamp x r := by
  rw [Nat.min_def]; unfold z2Clamp; split_ifs <;> omega
private lemma neg_cast_min_natAbs_neg {x : ℤ} (hx : ¬ 0 ≤ x) (r : ℕ) :
    -((min r x.natAbs : ℕ) : ℤ) = z2Clamp x r := by
  rw [Nat.min_def]; unfold z2Clamp; split_ifs <;> omega
private lemma z2Coord_one_dist (u : List z2GenSet) : z2Dist (z2Coord u 1) (0, 0) ≤ 1 := by
  cases u with | nil => simp [z2Coord, wordEval_nil, z2Dist] | cons g _ =>
    rcases eq_z2Gen_cases g with rfl | rfl | rfl | rfl <;> simp [z2Coord, z2Dist, toAdd_inv]

private lemma z2Coord_z2PairWord (m n : ℤ) (i : ℕ) :
    z2Coord (z2PairWord m n) i = z2Pref m n i := by
  rw [z2Coord, z2PairWord_def, z2Pref]; by_cases hi : i ≤ m.natAbs
  · rw [List.take_append_of_le_length (by simp [hi]), z2XPow_def,
      show z2Clamp n (i - m.natAbs) = 0 by simp [z2Clamp, show i - m.natAbs = 0 by omega]]
    split_ifs with hm
    · rw [List.take_replicate, wordEval_replicate_eq, z2GenX_val, toAdd_z2X]
      ext <;> simp [cast_min_natAbs_pos hm i]
    · rw [List.take_replicate, wordEval_replicate_eq, z2GenXInv_val, toAdd_inv, toAdd_z2X,
        ← neg_cast_min_natAbs_neg hm i]; ext <;> simp
  · have hi' : m.natAbs ≤ i := le_of_not_ge hi
    rw [List.take_append, List.take_of_length_le (by simp [hi']), wordEval_append, toAdd_mul,
      toAdd_wordEval_z2XPow, z2Clamp_eq_of_le m hi', length_z2XPow, z2YPow_def]
    split_ifs with hn
    · rw [List.take_replicate, wordEval_replicate_eq, z2GenY_val, toAdd_z2Y]
      ext <;> simp [cast_min_natAbs_pos hn (i - m.natAbs)]
    · rw [List.take_replicate, wordEval_replicate_eq, z2GenYInv_val, toAdd_inv, toAdd_z2Y,
        ← neg_cast_min_natAbs_neg hn (i - m.natAbs)]; ext <;> simp

private lemma z2Coord_loops (k i : ℕ) :
    z2Coord ((List.replicate k z2LoopWord).flatten) i =
      if i ≤ 4 * k then z2LoopPt (i % 4) else (0, 0) := by
  induction k generalizing i with
  | zero =>
    rw [List.replicate_zero, List.flatten_nil, z2Coord, List.take_nil, wordEval_nil, toAdd_one]
    split_ifs with h; exacts [(by omega : i = 0) ▸ rfl, rfl]
  | succ k ih =>
    by_cases hi4 : i < 4
    · rw [List.replicate_succ, List.flatten_cons, z2Coord,
        List.take_append_of_le_length (by simp [hi4.le]),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i ≤ 4 * (k + 1)) h), Nat.mod_eq_of_lt hi4]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [z2LoopWord_def, z2LoopPt, wordEval_def]
      rfl
    · have hi4' : 4 ≤ i := le_of_not_gt hi4
      rw [List.replicate_succ, List.flatten_cons, z2Coord, List.take_append,
        List.take_of_length_le (by simp [hi4']), length_z2LoopWord, wordEval_append, toAdd_mul,
        wordEval_z2LoopWord, toAdd_one, zero_add]
      have ih' := ih (i - 4); simp only [z2Coord] at ih'
      rw [ih', show (i - 4) % 4 = i % 4 by omega]; split_ifs <;> first | rfl | omega

private lemma z2Coord_langWord (m n : ℤ) (k i : ℕ) :
    z2Coord (z2PairWord m n ++ (List.replicate k z2LoopWord).flatten) i =
      if i ≤ m.natAbs + n.natAbs then z2Pref m n i
      else if i ≤ m.natAbs + n.natAbs + 4 * k then
        (m, n) + z2LoopPt ((i - (m.natAbs + n.natAbs)) % 4)
      else (m, n) := by
  by_cases hi : i ≤ m.natAbs + n.natAbs
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), z2Coord,
      List.take_append_of_le_length (by simp [hi])]; exact z2Coord_z2PairWord m n i
  · have hi' : m.natAbs + n.natAbs ≤ i := le_of_not_ge hi
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), z2Coord, List.take_append,
      List.take_of_length_le (by simp [hi']), length_z2PairWord, wordEval_append, toAdd_mul,
      wordEval_z2PairWord, toAdd_ofAdd]
    have hloops := z2Coord_loops k (i - (m.natAbs + n.natAbs)); simp only [z2Coord] at hloops
    have hiff : i - (m.natAbs + n.natAbs) ≤ 4 * k ↔ i ≤ m.natAbs + n.natAbs + 4 * k := by omega
    rw [hloops]; split_ifs <;> simp_all

private lemma z2Coord_langWord_pref (m n : ℤ) (k i : ℕ) (hi : i ≤ m.natAbs + n.natAbs) :
    z2Coord (z2PairWord m n ++ (List.replicate k z2LoopWord).flatten) i = z2Pref m n i := by
  rw [z2Coord_langWord, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

private lemma z2Coord_langWord_le (m n : ℤ) (k i : ℕ) (hi1 : m.natAbs + n.natAbs ≤ i)
    (hi2 : i ≤ m.natAbs + n.natAbs + 4 * k) :
    z2Coord (z2PairWord m n ++ (List.replicate k z2LoopWord).flatten) i =
      (m, n) + z2LoopPt ((i - (m.natAbs + n.natAbs)) % 4) := by
  by_cases heq : i = m.natAbs + n.natAbs
  · subst heq; rw [z2Coord_langWord_pref m n k _ le_rfl]
    simp [z2Pref, z2Clamp_eq_of_le m (by omega : m.natAbs ≤ m.natAbs + n.natAbs),
      z2Clamp_eq_of_le n le_rfl, z2LoopPt]
  · rw [z2Coord_langWord, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi2 h)]

private lemma oneComplexDist_cayleyPath_le_of_nat_bounds (u v : List z2GenSet) (k : ℝ)
    (hk0 : 0 ≤ k) (hstep : ∀ i : ℕ,
      (z2Dist (z2Coord u i) (z2Coord v i) : ℝ) +
        (z2Dist (z2Coord u (i + 1)) (z2Coord v (i + 1)) : ℝ) ≤ 2 * k - 2 ∨
      (z2Dist (z2Coord u i) (z2Coord v (i + 1)) : ℝ) ≤ k - 1 ∨
      (z2Dist (z2Coord u (i + 1)) (z2Coord v i) : ℝ) ≤ k - 1) :
    uniformPathDist z2GenSet u v ≤ k := by
  apply uniformPathDist_le; intro t; by_cases ht0 : t ≤ 0
  · rw [cayleyPath_le_zero z2GenSet u ht0, cayleyPath_le_zero z2GenSet v ht0, oneComplexDist_self]
    exact hk0
  · let i : ℕ := Nat.floor t; let r : ℝ := t - (i : ℝ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (lt_of_not_ge ht0).le)
    have hr1 : r < 1 := by have := Nat.lt_floor_add_one t; linarith
    let G := mulCayley z2GenSet; let V := G.vertexMap
    have hconn :=
      connected_mulCayley_of_subsemigroup_closure_eq_top subsemigroup_closure_z2GenSet_eq_top
    have hquad : ∀ (j₁ j₂ : ℕ) (d₁ d₂ : ℝ), |t - (j₁ : ℝ)| = d₁ → |t - (j₂ : ℝ)| = d₂ →
        oneComplexDist G (cayleyPath z2GenSet u t) (cayleyPath z2GenSet v t) ≤
          d₁ + (z2Dist (z2Coord u j₁) (z2Coord v j₂) : ℝ) + d₂ := by
      intro j₁ j₂ d₁ d₂ hd₁ hd₂
      have hu := hd₁ ▸ cayleyPath_lipschitz subsemigroup_closure_z2GenSet_eq_top u t (j₁ : ℝ)
      have hv := hd₂ ▸ cayleyPath_lipschitz subsemigroup_closure_z2GenSet_eq_top v t (j₂ : ℝ)
      rw [cayleyPath_nat] at hu hv; rw [oneComplexDist_comm] at hv
      have t1 := oneComplexDist_triangle G hconn (cayleyPath z2GenSet u t)
        (V (wordEval z2GenSet (u.take j₁))) (cayleyPath z2GenSet v t)
      have t2 := oneComplexDist_triangle G hconn (V (wordEval z2GenSet (u.take j₁)))
        (V (wordEval z2GenSet (v.take j₂))) (cayleyPath z2GenSet v t)
      rw [oneComplexDist_vertexMap, z2Coord_eq_dist] at t2; linarith
    have hi0 : |t - (i : ℝ)| = r := abs_of_nonneg hr0
    have hi1 : |t - ((i + 1 : ℕ) : ℝ)| = 1 - r := by
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
    have := hquad i i r r hi0 hi0; have := hquad (i + 1) (i + 1) (1 - r) (1 - r) hi1 hi1
    have := hquad i (i + 1) r (1 - r) hi0 hi1; have := hquad (i + 1) i (1 - r) r hi1 hi0
    rcases hstep i with hsum | h01 | h10 <;> linarith

end CoordinatePaths

section AutomaticAndTwoSided

private lemma option_coord_cases (a : Option z2GenSet) :
    ∃ ax ay : ℤ, Multiplicative.toAdd (wordEval z2GenSet a.toList) = (ax, ay) ∧
      a.toList.length = ax.natAbs + ay.natAbs ∧ ax.natAbs + ay.natAbs ≤ 1 := by
  cases a with
  | none => exact ⟨0, 0, by simp [wordEval_nil]; rfl, by simp, by norm_num⟩
  | some g =>
    rcases eq_z2Gen_cases g with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, by simp, by simp, by norm_num⟩
    · exact ⟨0, 1, by simp, by simp, by norm_num⟩
    · exact ⟨-1, 0, by simp [toAdd_inv], by simp, by norm_num⟩
    · exact ⟨0, -1, by simp [toAdd_inv], by simp, by norm_num⟩

private lemma z2Clamp_val_cases (x : ℤ) (r : ℕ) :
    ((r : ℤ) < x ∧ z2Clamp x r = r) ∨ (x < -(r : ℤ) ∧ z2Clamp x r = -r) ∨
      (x.natAbs ≤ r ∧ z2Clamp x r = x) := by unfold z2Clamp; omega
private lemma z2Clamp_cases (x : ℤ) (r : ℕ) :
    ((r : ℤ) < x ∧ z2Clamp x r = r ∧ z2Clamp x (r + 1) = r + 1) ∨
    (x < -(r : ℤ) ∧ z2Clamp x r = -r ∧ z2Clamp x (r + 1) = -(r + 1)) ∨
    (x.natAbs ≤ r ∧ z2Clamp x r = x ∧ z2Clamp x (r + 1) = x) := by unfold z2Clamp; omega
private lemma z2Pref_at_len (m n : ℤ) : z2Pref m n (m.natAbs + n.natAbs) = (m, n) := by
  simp [z2Pref, z2Clamp_eq_of_le m (by omega : m.natAbs ≤ m.natAbs + n.natAbs),
    z2Clamp_eq_of_le n le_rfl]

private lemma z2Coord_langWord_eq_end (m n : ℤ) (k i : ℕ) (hi : m.natAbs + n.natAbs + 4 * k ≤ i) :
    z2Coord (z2PairWord m n ++ (List.replicate k z2LoopWord).flatten) i = (m, n) := by
  by_cases heq : i = m.natAbs + n.natAbs + 4 * k
  · subst heq; rw [z2Coord_langWord_le m n k _ (by omega) le_rfl,
      show (m.natAbs + n.natAbs + 4 * k - (m.natAbs + n.natAbs)) % 4 = 0 by omega]
    simp [z2LoopPt]
  · rw [z2Coord_langWord, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

private lemma z2Coord_langWord_to_end (m n : ℤ) (k j : ℕ) (hj : m.natAbs + n.natAbs ≤ j) :
    z2Dist (z2Coord (z2PairWord m n ++ (List.replicate k z2LoopWord).flatten) j) (m, n) ≤ 2 := by
  by_cases h2 : j ≤ m.natAbs + n.natAbs + 4 * k
  · rw [z2Coord_langWord_le m n k j hj h2]
    exact (z2Dist_add_right_le m n m n _).trans (by simpa using z2LoopPt_mod _)
  · rw [z2Coord_langWord_eq_end m n k j (by omega)]; simp [z2Dist]

private lemma z2Pref_dist_le_two {m₁ n₁ m₂ n₂ : ℤ} (h : (m₁ - m₂).natAbs + (n₁ - n₂).natAbs ≤ 1)
    (i : ℕ) : z2Dist (z2Pref m₁ n₁ i) (z2Pref m₂ n₂ i) ≤ 2 := by
  have hx := z2Clamp_sub_le m₁ m₂ i i
  have hy := z2Clamp_sub_le n₁ n₂ (i - m₁.natAbs) (i - m₂.natAbs)
  have hsub : (((i - m₁.natAbs : ℕ) : ℤ) - ((i - m₂.natAbs : ℕ) : ℤ)).natAbs ≤
      (m₁ - m₂).natAbs := by omega
  simp only [z2Dist, z2Pref, sub_self, Int.natAbs_zero, add_zero] at hx hy ⊢; omega

private lemma z2Auto_pt_le {m₁ n₁ m₂ n₂ : ℤ} (k₁ k₂ j : ℕ)
    (hdiff : (m₁ - m₂).natAbs + (n₁ - n₂).natAbs ≤ 1)
    (hj1 : j ≤ m₁.natAbs + n₁.natAbs + 4 * k₁) (hj2 : j ≤ m₂.natAbs + n₂.natAbs + 4 * k₂) :
    z2Dist (z2Coord (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) j)
      (z2Coord (z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten) j) ≤ 2 := by
  let L₁ := m₁.natAbs + n₁.natAbs; let L₂ := m₂.natAbs + n₂.natAbs
  by_cases h1 : j ≤ L₁ <;> by_cases h2 : j ≤ L₂
  · rw [z2Coord_langWord_pref m₁ n₁ k₁ j h1, z2Coord_langWord_pref m₂ n₂ k₂ j h2]
    exact z2Pref_dist_le_two hdiff j
  · obtain rfl : j = L₁ := by omega
    rw [z2Coord_langWord_pref m₁ n₁ k₁ L₁ le_rfl, z2Coord_langWord_le m₂ n₂ k₂ L₁ (by omega) hj2,
      z2Pref_at_len, show (L₁ - (m₂.natAbs + n₂.natAbs)) % 4 = 1 by dsimp [L₁] at *; omega]
    have := z2Dist_add_left_le m₁ n₁ m₂ n₂ (z2LoopPt 1)
    have : z2Dist (0, 0) (z2LoopPt 1) = 1 := rfl; omega
  · obtain rfl : j = L₂ := by omega
    rw [z2Coord_langWord_le m₁ n₁ k₁ L₂ (by omega) hj1, z2Coord_langWord_pref m₂ n₂ k₂ L₂ le_rfl,
      z2Pref_at_len, show (L₂ - (m₁.natAbs + n₁.natAbs)) % 4 = 1 by dsimp [L₂] at *; omega]
    have := z2Dist_add_right_le m₁ n₁ m₂ n₂ (z2LoopPt 1)
    have : z2Dist (z2LoopPt 1) (0, 0) = 1 := rfl; omega
  · rw [z2Coord_langWord_le m₁ n₁ k₁ j (by omega) hj1,
      z2Coord_langWord_le m₂ n₂ k₂ j (by omega) hj2]
    have hadj := z2LoopPt_adj_of_sub (j := j) (a := m₁.natAbs + n₁.natAbs)
      (b := m₂.natAbs + n₂.natAbs) (by dsimp [L₁] at h1; omega)
      (by dsimp [L₂] at h2; omega) (by dsimp [L₁, L₂]; omega)
    exact (z2Dist_add_le m₁ n₁ m₂ n₂ _ _).trans (Nat.add_le_add hdiff hadj)

private lemma z2Auto_step_bound (m₁ n₁ m₂ n₂ : ℤ) (k₁ k₂ : ℕ) (a : Option z2GenSet)
    (heq : Multiplicative.ofAdd (m₁, n₁) * wordEval z2GenSet a.toList =
      Multiplicative.ofAdd (m₂, n₂)) (i : ℕ) :
    let u := z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten ++ a.toList
    let v := z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten
    (z2Dist (z2Coord u i) (z2Coord v i) : ℝ) +
      (z2Dist (z2Coord u (i + 1)) (z2Coord v (i + 1)) : ℝ) ≤ 4 ∨
      (z2Dist (z2Coord u i) (z2Coord v (i + 1)) : ℝ) ≤ 2 ∨
      (z2Dist (z2Coord u (i + 1)) (z2Coord v i) : ℝ) ≤ 2 := by
  obtain ⟨ax, ay, ha_eq, _, hla1⟩ := option_coord_cases a
  have hdiff : (m₁ - m₂).natAbs + (n₁ - n₂).natAbs ≤ 1 := by
    have hadd := congrArg Multiplicative.toAdd heq
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, ha_eq] at hadd
    have h1 := congrArg Prod.fst hadd; have h2 := congrArg Prod.snd hadd; simp at h1 h2; omega
  let w₁ := z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten
  let w₂ := z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten
  let L₁ := m₁.natAbs + n₁.natAbs; let L₂ := m₂.natAbs + n₂.natAbs
  have hw1_len : w₁.length = L₁ + 4 * k₁ := by simp [w₁, L₁, List.length_flatten, Nat.mul_comm]
  have hge_w1 : ∀ j : ℕ, L₁ + 4 * k₁ < j → z2Coord (w₁ ++ a.toList) j = (m₂, n₂) := fun j hj ↦ by
    have hla_len : a.toList.length ≤ 1 := by cases a <;> simp
    rw [z2Coord, List.take_append, List.take_of_length_le (by rw [hw1_len]; omega), hw1_len,
      List.take_of_length_le (by omega),
      wordEval_append, show wordEval z2GenSet w₁ = Multiplicative.ofAdd (m₁, n₁) by
        simp [w₁, wordEval_flatten_replicate_z2LoopWord], heq, toAdd_ofAdd]
  intro u v
  have htake : ∀ j ≤ L₁ + 4 * k₁, z2Coord u j = z2Coord w₁ j := fun j hj ↦ by
    rw [z2Coord, List.take_append_of_le_length (by rw [hw1_len]; omega)]; rfl
  by_cases hi1 : i + 1 ≤ L₁ + 4 * k₁
  · by_cases hi2 : i + 1 ≤ L₂ + 4 * k₂
    · left; rw [htake i (by omega), htake (i + 1) hi1]
      have h0 : z2Dist (z2Coord w₁ i) (z2Coord v i) ≤ 2 :=
        z2Auto_pt_le k₁ k₂ i hdiff (by omega) (by omega)
      have h1 : z2Dist (z2Coord w₁ (i + 1)) (z2Coord v (i + 1)) ≤ 2 :=
        z2Auto_pt_le k₁ k₂ (i + 1) hdiff hi1 hi2
      exact_mod_cast (by omega : z2Dist _ _ + z2Dist _ _ ≤ 4)
    · rw [z2Coord_langWord_eq_end m₂ n₂ k₂ i (by dsimp [L₂] at hi2; omega),
        z2Coord_langWord_eq_end m₂ n₂ k₂ (i + 1) (by dsimp [L₂] at hi2; omega)]
      by_cases hle_L1 : L₁ ≤ i
      · rw [htake i (by omega), htake (i + 1) hi1,
          z2Coord_langWord_le m₁ n₁ k₁ i hle_L1 (by omega),
          z2Coord_langWord_le m₁ n₁ k₁ (i + 1) (by omega) hi1,
          show (i + 1 - L₁) % 4 = ((i - L₁) % 4 + 1) % 4 by omega]
        have hlp : ∀ q, z2Dist ((m₁, n₁) + z2LoopPt q) (m₂, n₂) ≤
            1 + z2Dist (z2LoopPt q) (0, 0) :=
          fun q ↦ (z2Dist_add_right_le m₁ n₁ m₂ n₂ (z2LoopPt q)).trans (by omega)
        have hpt : z2Dist (z2LoopPt 0) (0, 0) = 0 ∧ z2Dist (z2LoopPt 1) (0, 0) = 1 ∧
            z2Dist (z2LoopPt 3) (0, 0) = 1 := ⟨rfl, rfl, rfl⟩
        rcases (by omega : (i - L₁) % 4 = 0 ∨ (i - L₁) % 4 = 1 ∨
            (i - L₁) % 4 = 2 ∨ (i - L₁) % 4 = 3) with hm | hm | hm | hm <;>
          rw [hm] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
        · have := hlp 0; have := hlp 1; left
          exact_mod_cast (by omega : z2Dist _ _ + z2Dist _ _ ≤ 4)
        · have := hlp 1; right; left; exact_mod_cast (by omega : z2Dist _ _ ≤ 2)
        · have := hlp 3; right; right; exact_mod_cast (by omega : z2Dist _ _ ≤ 2)
        · have := hlp 3; have := hlp 0; left
          exact_mod_cast (by omega : z2Dist _ _ + z2Dist _ _ ≤ 4)
      · have hi_eq : i = L₂ := by omega
        rw [htake i (by omega), htake (i + 1) hi1]
        have hu0 : z2Dist (z2Coord w₁ i) (m₂, n₂) ≤ 2 := by
          rw [z2Coord_langWord_pref m₁ n₁ k₁ i (by omega), hi_eq, ← z2Pref_at_len m₂ n₂]
          exact z2Pref_dist_le_two hdiff L₂
        have hu1 : z2Dist (z2Coord w₁ (i + 1)) (m₂, n₂) ≤ 1 := by
          rw [z2Coord_langWord_pref m₁ n₁ k₁ (i + 1) (by omega), show i + 1 = L₁ by omega,
            z2Pref_at_len]; exact hdiff
        left; exact_mod_cast (by omega : z2Dist _ _ + z2Dist _ _ ≤ 4)
  · left
    have hd0 : z2Dist (z2Coord u i) (z2Coord v i) ≤ 2 := by
      by_cases h01 : i ≤ L₁ + 4 * k₁
      · obtain rfl : i = L₁ + 4 * k₁ := by omega
        rw [htake _ le_rfl]; by_cases h02 : L₁ + 4 * k₁ ≤ L₂ + 4 * k₂
        · exact z2Auto_pt_le k₁ k₂ _ hdiff le_rfl h02
        · rw [z2Coord_langWord_eq_end m₁ n₁ k₁ _ (by dsimp [L₁]; omega),
            z2Coord_langWord_eq_end m₂ n₂ k₂ _ (by dsimp [L₂] at h02; omega)]
          exact Nat.le_succ_of_le hdiff
      · rw [show u = w₁ ++ a.toList from rfl, hge_w1 i (by omega), z2Dist_symm]
        exact z2Coord_langWord_to_end m₂ n₂ k₂ i (by dsimp [L₁, L₂] at *; omega)
    have hd1 : z2Dist (z2Coord u (i + 1)) (z2Coord v (i + 1)) ≤ 2 := by
      rw [show u = w₁ ++ a.toList from rfl, hge_w1 (i + 1) (by omega), z2Dist_symm]
      exact z2Coord_langWord_to_end m₂ n₂ k₂ (i + 1) (by dsimp [L₁, L₂] at *; omega)
    exact_mod_cast (by omega : z2Dist _ _ + z2Dist _ _ ≤ 4)

/-- `(z2GenSet, z2Lang)` is an automatic structure with fellow-traveler constant `k = 3`. -/
theorem z2Lang_isAutomatic : IsAutomaticStructure z2GenSet z2Lang := by
  rw [isAutomaticStructure_def]
  refine ⟨z2GenSet_finite, subsemigroup_closure_z2GenSet_eq_top,
    z2Lang_isRegular, z2Lang_surjective, 3, fun w₁ hw₁ w₂ hw₂ a heval ↦ ?_⟩
  obtain ⟨m₁, n₁, k₁, rfl⟩ := (mem_z2Lang_iff w₁).mp hw₁
  obtain ⟨m₂, n₂, k₂, rfl⟩ := (mem_z2Lang_iff w₂).mp hw₂
  have heq : Multiplicative.ofAdd (m₁, n₁) * wordEval z2GenSet a.toList =
      Multiplicative.ofAdd (m₂, n₂) := by
    simpa [wordEval_flatten_replicate_z2LoopWord] using heval
  refine oneComplexDist_cayleyPath_le_of_nat_bounds _ _ 3 (by norm_num) (fun i ↦ ?_)
  have h := z2Auto_step_bound m₁ n₁ m₂ n₂ k₁ k₂ a heq i
  norm_num at h ⊢; simpa [List.append_assoc] using h

private lemma z2ShiftPref_of_le (ax ay m₁ n₁ : ℤ) {la i : ℕ} (hi : la ≤ i) :
    z2ShiftPref ax ay m₁ n₁ la i =
      (ax + z2Clamp m₁ (i - la), ay + z2Clamp n₁ (i - la - m₁.natAbs)) := by
  rw [z2ShiftPref, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

private lemma z2Coord_shift_langWord (a b : Option z2GenSet) (ax ay m₁ n₁ : ℤ) (k₁ : ℕ)
    (m₂ n₂ : ℤ) (ha : Multiplicative.toAdd (wordEval z2GenSet a.toList) = (ax, ay))
    (heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂)) (i : ℕ) :
    z2Coord (a.toList ++ (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) ++
      b.toList) i =
      if i ≤ a.toList.length + (m₁.natAbs + n₁.natAbs) then
        z2ShiftPref ax ay m₁ n₁ a.toList.length i
      else if i ≤ a.toList.length + (m₁.natAbs + n₁.natAbs) + 4 * k₁ then
        (m₁ + ax, n₁ + ay) + z2LoopPt ((i - (a.toList.length + (m₁.natAbs + n₁.natAbs))) % 4)
      else (m₂, n₂) := by
  let la := a.toList.length; let S₁ := la + (m₁.natAbs + n₁.natAbs)
  let w₁ := z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten
  have hw1_len : w₁.length = m₁.natAbs + n₁.natAbs + 4 * k₁ := by
    simp [w₁, List.length_flatten, Nat.mul_comm, Nat.add_assoc]
  have hS1 : S₁ + 4 * k₁ = (a.toList ++ w₁).length := by
    rw [List.length_append, hw1_len]; dsimp [S₁, la]; omega
  have hla1 : la ≤ 1 := by cases a <;> simp [la]
  change z2Coord (a.toList ++ w₁ ++ b.toList) i =
    if i ≤ S₁ then z2ShiftPref ax ay m₁ n₁ la i
    else if i ≤ S₁ + 4 * k₁ then (m₁ + ax, n₁ + ay) + z2LoopPt ((i - S₁) % 4) else (m₂, n₂)
  by_cases hiS : i ≤ S₁
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiS h)]
    by_cases hila : i < la
    · rw [z2ShiftPref, ite_eq_left_iff.mpr (fun h ↦ absurd hila h)]
      rw [show i = 0 by omega]; simp [z2Coord, wordEval_nil]; rfl
    · have hla : la ≤ i := le_of_not_gt hila
      rw [z2ShiftPref_of_le ax ay m₁ n₁ hla, z2Coord, List.take_append_of_le_length
          (by rw [List.length_append, hw1_len]; dsimp [S₁] at hiS; omega),
        List.take_append, List.take_of_length_le hla, wordEval_append, toAdd_mul, ha]
      have hl := z2Coord_langWord_pref m₁ n₁ k₁ (i - la) (by dsimp [S₁] at hiS; omega)
      simp only [z2Coord, z2Pref] at hl; rw [hl]; ext <;> simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiS)]
    have hla : la ≤ i := by dsimp [S₁] at hiS; omega
    by_cases hiL : i ≤ S₁ + 4 * k₁
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiL h), z2Coord,
        List.take_append_of_le_length (hS1 ▸ hiL), List.take_append,
        List.take_of_length_le hla, wordEval_append, toAdd_mul, ha]
      have hl := z2Coord_langWord_le m₁ n₁ k₁ (i - la)
        (by dsimp [S₁] at hiS; omega) (by dsimp [S₁] at hiL; omega)
      simp only [z2Coord] at hl; rw [hl, show i - la - (m₁.natAbs + n₁.natAbs) = i - S₁ by
        dsimp [S₁]; omega]; ext <;> simp <;> omega
    · have hlb1 : b.toList.length ≤ 1 := by cases b <;> simp
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiL), z2Coord, List.take_append,
        List.take_of_length_le (by rw [← hS1]; omega),
        List.take_of_length_le (by rw [← hS1]; omega), wordEval_append,
        wordEval_append, show wordEval z2GenSet w₁ = Multiplicative.ofAdd (m₁, n₁) by
          simp [w₁, wordEval_flatten_replicate_z2LoopWord], heq, toAdd_ofAdd]

private lemma z2Clamp_zero (x : ℤ) : z2Clamp x 0 = 0 := by simp [z2Clamp]
private lemma z2ShiftPref_x_le2 (ax ay bx by_ m₁ : ℤ) (j : ℕ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1)
    (hj : ax.natAbs + ay.natAbs ≤ j) :
    ((ax + z2Clamp m₁ (j - (ax.natAbs + ay.natAbs))) - z2Clamp (m₁ + ax + bx) j).natAbs ≤ 2 := by
  rcases z2Clamp_val_cases m₁ (j - (ax.natAbs + ay.natAbs)) with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases z2Clamp_val_cases (m₁ + ax + bx) j with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    (rw [h1, h2]; omega)
private lemma z2ShiftPref_x_le1 (ax ay bx by_ m₁ : ℤ) (j : ℕ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1)
    (hj : ax.natAbs + ay.natAbs + m₁.natAbs ≤ j) :
    ((ax + z2Clamp m₁ (j - (ax.natAbs + ay.natAbs))) - z2Clamp (m₁ + ax + bx) j).natAbs ≤ 1 := by
  rw [z2Clamp_eq_of_le m₁ (by omega)]
  rcases z2Clamp_val_cases (m₁ + ax + bx) j with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h2]; omega)
private lemma z2ShiftPref_y_le3 (n₁ ay by_ ds : ℤ) (i₁ i₂ : ℕ) (hay : ay.natAbs ≤ 1)
    (hby : by_.natAbs ≤ 1) (hds_lo : -1 ≤ ds) (hds_hi : ds ≤ 3) (hds_ay : ay = 0 ∨ ds ≤ 2)
    (hds_by3 : ds ≤ 2 ∨ (ay = 0 ∧ by_ = 0)) (hdiff : (i₂ : ℤ) - (i₁ : ℤ) = ds) :
    ((ay + z2Clamp n₁ i₁) - z2Clamp (n₁ + ay + by_) i₂).natAbs ≤ 3 := by
  rcases z2Clamp_val_cases n₁ i₁ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
    rcases z2Clamp_val_cases (n₁ + ay + by_) i₂ with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    (rw [h1, h2]; omega)
private lemma z2ShiftPref_y_step (n₁ ay by_ ds : ℤ) (i₁ i₂ : ℕ) (hay : ay.natAbs ≤ 1)
    (hby : by_.natAbs ≤ 1) (hds_lo : -1 ≤ ds) (hds_hi : ds ≤ 3) (hds_ay : ay = 0 ∨ ds ≤ 2)
    (hds_by2 : ds ≠ 2 ∨ ay = 0 ∨ by_ = 0) (hds_by3 : ds ≤ 2 ∨ (ay = 0 ∧ by_ = 0))
    (hdiff : (i₂ : ℤ) - (i₁ : ℤ) = ds) :
    let u0 := ay + z2Clamp n₁ i₁; let u1 := ay + z2Clamp n₁ (i₁ + 1)
    let v0 := z2Clamp (n₁ + ay + by_) i₂; let v1 := z2Clamp (n₁ + ay + by_) (i₂ + 1)
    ((u0 - v0).natAbs = 3 → (u1 - v0).natAbs ≤ 2) ∧
      ((u0 - v0).natAbs = 2 → (u1 - v1).natAbs ≤ 2) := by
  rcases z2Clamp_cases n₁ i₁ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;>
    rcases z2Clamp_cases (n₁ + ay + by_) i₂ with ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩ | ⟨_, h3, h4⟩ <;>
    (dsimp only; rw [h1, h2, h3, h4]; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩)
private lemma z2Dist_combine_3 {x0 x1 y0 y1 y10 : ℕ} (hx0 : x0 ≤ 1) (hy0 : y0 ≤ 3) (hy1 : y1 ≤ 3)
    (hs1 : y0 = 3 → y10 ≤ 2) (hs2 : y0 = 2 → y1 ≤ 2) (heq : x1 = x0) :
    x0 + y0 ≤ 4 ∧ x1 + y1 ≤ 4 ∧ (x0 + y0 + (x1 + y1) ≤ 6 ∨ x1 + y10 ≤ 3) := by omega

private def z2ShiftStepOk (ax ay bx by_ m₁ n₁ : ℤ) (i : ℕ) : Prop :=
  let la := ax.natAbs + ay.natAbs
  let u0 := z2ShiftPref ax ay m₁ n₁ la i; let u1 := z2ShiftPref ax ay m₁ n₁ la (i + 1)
  let v0 := z2Pref (m₁ + ax + bx) (n₁ + ay + by_) i
  let v1 := z2Pref (m₁ + ax + bx) (n₁ + ay + by_) (i + 1)
  z2Dist u0 v0 ≤ 4 ∧ z2Dist u1 v1 ≤ 4 ∧ (z2Dist u0 v0 + z2Dist u1 v1 ≤ 6 ∨ z2Dist u1 v0 ≤ 3)

private lemma z2ShiftPref_bound_zero (ax ay bx by_ m₁ n₁ : ℤ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1) :
    z2ShiftStepOk ax ay bx by_ m₁ n₁ 0 := by
  dsimp only [z2ShiftStepOk]; rw [Nat.zero_add]
  have hu0 : z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) 0 = (0, 0) := by
    dsimp only [z2ShiftPref]; split_ifs
    exacts [rfl, by simp [z2Clamp, show ax = 0 by omega, show ay = 0 by omega]]
  have hv0 : z2Pref (m₁ + ax + bx) (n₁ + ay + by_) 0 = (0, 0) := by simp [z2Pref, z2Clamp]
  have hu1 : z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) 1 =
      (ax + z2Clamp m₁ (1 - (ax.natAbs + ay.natAbs)),
        ay + z2Clamp n₁ (1 - (ax.natAbs + ay.natAbs) - m₁.natAbs)) :=
    z2ShiftPref_of_le ax ay m₁ n₁ (by omega)
  have hdx1 : ((z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) 1).1 -
      (z2Pref (m₁ + ax + bx) (n₁ + ay + by_) 1).1).natAbs ≤ 2 := by
    rw [hu1]; exact z2ShiftPref_x_le2 ax ay bx by_ m₁ 1 ha hb (by omega)
  have hc1 := z2Clamp_natAbs_le n₁ (1 - (ax.natAbs + ay.natAbs) - m₁.natAbs)
  have hc2 := z2Clamp_natAbs_le (n₁ + ay + by_) (1 - (m₁ + ax + bx).natAbs)
  have hdy1 : ((z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) 1).2 -
      (z2Pref (m₁ + ax + bx) (n₁ + ay + by_) 1).2).natAbs ≤ 2 := by
    rw [hu1]; dsimp only [z2Pref]
    have h1 : (ay + z2Clamp n₁ (1 - (ax.natAbs + ay.natAbs) - m₁.natAbs) -
        z2Clamp (n₁ + ay + by_) (1 - (m₁ + ax + bx).natAbs)).natAbs ≤
        ay.natAbs + (1 - (ax.natAbs + ay.natAbs) - m₁.natAbs) + (1 - (m₁ + ax + bx).natAbs) :=
      (Int.natAbs_sub_le _ _).trans
        (Nat.add_le_add ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_left hc1 _)) hc2)
    exact h1.trans (Nat.add_le_add
      (by clear hu0 hv0 hu1 hdx1 hc1 hc2 h1; omega) (Nat.sub_le 1 _))
  have hd0 : z2Dist (z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) 0)
      (z2Pref (m₁ + ax + bx) (n₁ + ay + by_) 0) = 0 := by rw [hu0, hv0]; rfl
  have hd1 : z2Dist (z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) 1)
      (z2Pref (m₁ + ax + bx) (n₁ + ay + by_) 1) ≤ 4 := Nat.add_le_add hdx1 hdy1
  refine ⟨by rw [hd0]; decide, hd1, Or.inl ?_⟩; rw [hd0, zero_add]; exact hd1.trans (by decide)

private lemma z2ShiftPref_mid_x (ax ay bx by_ m₁ : ℤ) (i : ℕ) (ha : ax.natAbs + ay.natAbs ≤ 1)
    (hb : bx.natAbs + by_.natAbs ≤ 1) (hi1 : ax.natAbs + ay.natAbs ≤ i)
    (hi_lt : i < ax.natAbs + ay.natAbs + m₁.natAbs) (hs2_le : (m₁ + ax + bx).natAbs ≤ i) :
    let s₂ := (m₁ + ax + bx).natAbs
    let dx0 := (ax + z2Clamp m₁ (i - (ax.natAbs + ay.natAbs)) - (m₁ + ax + bx)).natAbs
    let dx1 := (ax + z2Clamp m₁ (i + 1 - (ax.natAbs + ay.natAbs)) - (m₁ + ax + bx)).natAbs
    dx0 + (ay.natAbs + (i - s₂)) ≤ 2 ∧ dx1 + (ay.natAbs + (i + 1 - s₂)) ≤ 4 ∧
      dx0 + dx1 + (2 * ay.natAbs + (i - s₂) + (i + 1 - s₂)) ≤ 6 := by
  intro s₂ dx0 dx1; dsimp only [dx0, dx1, s₂]
  rw [z2Clamp_of_le_natAbs m₁ (by omega : i - (ax.natAbs + ay.natAbs) ≤ m₁.natAbs),
    z2Clamp_of_le_natAbs m₁ (by omega : i + 1 - (ax.natAbs + ay.natAbs) ≤ m₁.natAbs)]
  rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = -1) with rfl | rfl | rfl <;>
    rcases (by omega : bx = 0 ∨ bx = 1 ∨ bx = -1) with rfl | rfl | rfl <;>
    by_cases hm1 : 0 ≤ m₁ <;> (simp only [hm1, ↓reduceIte]; exact ⟨by omega, by omega, by omega⟩)

private lemma z2ShiftPref_bound_mid (ax ay bx by_ m₁ n₁ : ℤ) (i : ℕ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1)
    (hi1 : ax.natAbs + ay.natAbs ≤ i) (hi_lt : i < ax.natAbs + ay.natAbs + m₁.natAbs)
    (hs2_le : (m₁ + ax + bx).natAbs ≤ i) : z2ShiftStepOk ax ay bx by_ m₁ n₁ i := by
  dsimp only [z2ShiftStepOk]
  have hx := z2ShiftPref_mid_x ax ay bx by_ m₁ i ha hb hi1 hi_lt hs2_le
  have hc0 := z2Clamp_natAbs_le (n₁ + ay + by_) (i - (m₁ + ax + bx).natAbs)
  have hc1 := z2Clamp_natAbs_le (n₁ + ay + by_) (i + 1 - (m₁ + ax + bx).natAbs)
  dsimp only [z2Dist, z2Pref]
  rw [z2ShiftPref_of_le ax ay m₁ n₁ hi1, z2ShiftPref_of_le ax ay m₁ n₁ (by omega),
    show i - (ax.natAbs + ay.natAbs) - m₁.natAbs = 0 by omega,
    show i + 1 - (ax.natAbs + ay.natAbs) - m₁.natAbs = 0 by omega, z2Clamp_zero, add_zero,
    z2Clamp_eq_of_le (m₁ + ax + bx) hs2_le, z2Clamp_eq_of_le (m₁ + ax + bx) (by omega)]
  have hy0 := (Int.natAbs_sub_le ay _).trans (Nat.add_le_add_left hc0 _)
  have hy1 := (Int.natAbs_sub_le ay _).trans (Nat.add_le_add_left hc1 _)
  dsimp only at hx
  refine ⟨(Nat.add_le_add_left hy0 _).trans (hx.1.trans (by decide)),
    (Nat.add_le_add_left hy1 _).trans hx.2.1, Or.inl ?_⟩
  have hsum := Nat.add_le_add hy0 hy1; linarith [hx.2.2]

private lemma z2ShiftPref_bound_case3 (ax ay bx by_ m₁ n₁ : ℤ) (i : ℕ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1)
    (hi : i = ax.natAbs + ay.natAbs + m₁.natAbs) (h2 : i < (m₁ + ax + bx).natAbs) :
    z2ShiftStepOk ax ay bx by_ m₁ n₁ i := by
  dsimp only [z2ShiftStepOk]
  have hdx0 := z2ShiftPref_x_le1 ax ay bx by_ m₁ i ha hb (by omega)
  have hdx1 := z2ShiftPref_x_le1 ax ay bx by_ m₁ (i + 1) ha hb (by omega)
  have hc1 := z2Clamp_natAbs_le n₁ 1; have hay0 : ay.natAbs ≤ 1 := by omega
  dsimp only [z2Dist, z2Pref]
  rw [z2ShiftPref_of_le ax ay m₁ n₁ (by omega), z2ShiftPref_of_le ax ay m₁ n₁ (by omega),
    show i - (ax.natAbs + ay.natAbs) - m₁.natAbs = 0 by omega,
    show i + 1 - (ax.natAbs + ay.natAbs) - m₁.natAbs = 1 by omega,
    show i - (m₁ + ax + bx).natAbs = 0 by omega, show i + 1 - (m₁ + ax + bx).natAbs = 0 by omega]
  simp only [z2Clamp_zero, add_zero, sub_zero]; exact ⟨by omega, by omega, Or.inl (by omega)⟩

private lemma z2ShiftPref_gaps (ax ay bx by_ m₁ : ℤ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1) :
    let d : ℤ := (ax.natAbs + ay.natAbs + m₁.natAbs : ℤ) - (m₁ + ax + bx).natAbs
    (-1 ≤ d ∧ d ≤ 3) ∧ (ay = 0 ∨ d ≤ 2) ∧ (d ≠ 2 ∨ ay = 0 ∨ by_ = 0) ∧
      (d ≤ 2 ∨ (ay = 0 ∧ by_ = 0)) := by omega

private lemma z2ShiftPref_bound (ax ay bx by_ m₁ n₁ : ℤ)
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1) (i : ℕ) :
    z2ShiftStepOk ax ay bx by_ m₁ n₁ i := by
  by_cases hi0 : i = 0
  · subst hi0; exact z2ShiftPref_bound_zero ax ay bx by_ m₁ n₁ ha hb
  · dsimp only [z2ShiftStepOk]
    let la := ax.natAbs + ay.natAbs; let m₂ := m₁ + ax + bx; let n₂ := n₁ + ay + by_
    let s₁ := la + m₁.natAbs; let s₂ := m₂.natAbs
    have hi1 : ax.natAbs + ay.natAbs ≤ i := by omega
    by_cases h1 : i < s₁ <;> by_cases h2 : i < s₂
    · have hdx0 := z2ShiftPref_x_le2 ax ay bx by_ m₁ i ha hb hi1
      have hdx1 := z2ShiftPref_x_le2 ax ay bx by_ m₁ (i + 1) ha hb (by omega)
      have hay : ay.natAbs ≤ 1 := (by omega)
      dsimp only [z2Dist, z2Pref, la, s₁, s₂, m₂] at *
      rw [z2ShiftPref_of_le ax ay m₁ n₁ hi1, z2ShiftPref_of_le ax ay m₁ n₁ (by omega),
        show i - (ax.natAbs + ay.natAbs) - m₁.natAbs = 0 by omega,
        show i + 1 - (ax.natAbs + ay.natAbs) - m₁.natAbs = 0 by omega,
        show i - (m₁ + ax + bx).natAbs = 0 by omega,
        show i + 1 - (m₁ + ax + bx).natAbs = 0 by omega]
      simp only [z2Clamp_zero, add_zero, sub_zero]; exact ⟨by omega, by omega, Or.inl (by omega)⟩
    · exact z2ShiftPref_bound_mid ax ay bx by_ m₁ n₁ i ha hb hi1 h1 (le_of_not_gt h2)
    · exact z2ShiftPref_bound_case3 ax ay bx by_ m₁ n₁ i ha hb
        (by dsimp [s₁, s₂, m₂, la] at *; omega) h2
    · have hs1 : s₁ ≤ i := le_of_not_gt h1; have hs2 : s₂ ≤ i := le_of_not_gt h2
      obtain ⟨hgap1, hgap2, hgap3, hgap4⟩ := z2ShiftPref_gaps ax ay bx by_ m₁ ha hb
      have hdiff : ∀ k, s₁ ≤ k → s₂ ≤ k → ((k - s₂ : ℕ) : ℤ) - ((k - s₁ : ℕ) : ℤ) =
          (ax.natAbs + ay.natAbs + m₁.natAbs : ℤ) - (m₁ + ax + bx).natAbs := fun k hk1 hk2 ↦ by
        dsimp [s₁, s₂, la, m₂] at hk1 hk2 ⊢; omega
      have hay1 : ay.natAbs ≤ 1 := (by omega); have hby1 : by_.natAbs ≤ 1 := (by omega)
      have hyle0 := z2ShiftPref_y_le3 n₁ ay by_ _ (i - s₁) (i - s₂)
        hay1 hby1 hgap1.1 hgap1.2 hgap2 hgap4 (hdiff i hs1 hs2)
      have hyle1 := z2ShiftPref_y_le3 n₁ ay by_ _ (i + 1 - s₁) (i + 1 - s₂)
        hay1 hby1 hgap1.1 hgap1.2 hgap2 hgap4 (hdiff (i + 1) (by omega) (by omega))
      have hystep := z2ShiftPref_y_step n₁ ay by_ _ (i - s₁) (i - s₂)
        hay1 hby1 hgap1.1 hgap1.2 hgap2 hgap3 hgap4 (hdiff i hs1 hs2)
      rw [show (i - s₁) + 1 = i + 1 - s₁ by dsimp [s₁] at hs1; omega,
        show (i - s₂) + 1 = i + 1 - s₂ by dsimp [s₂] at hs2; omega] at hystep
      have hdx0 := z2ShiftPref_x_le1 ax ay bx by_ m₁ i ha hb hs1
      rw [z2Clamp_eq_of_le (m₁ + ax + bx) (by dsimp [s₂, m₂] at hs2; exact hs2)] at hdx0
      have hx_eq : ax + z2Clamp m₁ (i + 1 - la) = ax + z2Clamp m₁ (i - la) := by
        rw [z2Clamp_eq_of_le m₁ (by dsimp [s₁] at hs1; omega),
          z2Clamp_eq_of_le m₁ (by dsimp [s₁] at hs1; omega)]
      dsimp only [z2Dist, z2Pref]
      rw [z2ShiftPref_of_le ax ay m₁ n₁ hi1, z2ShiftPref_of_le ax ay m₁ n₁ (by omega),
        Nat.sub_sub, Nat.sub_sub, z2Clamp_eq_of_le m₂ (by dsimp [s₂] at hs2; exact hs2),
        z2Clamp_eq_of_le m₂ (by dsimp [s₂] at hs2; omega)]
      dsimp only [la, s₁, s₂, m₂, n₂] at hdx0 hyle0 hyle1 hystep hx_eq ⊢
      exact z2Dist_combine_3 hdx0 hyle0 hyle1 hystep.1 hystep.2
        (congrArg (fun t ↦ (t - (m₁ + ax + bx)).natAbs) hx_eq)

private lemma z2ShiftPref_dist_end (ax ay m₁ n₁ : ℤ) (j : ℕ) (hla : ax.natAbs + ay.natAbs ≤ j)
    (hS : j ≤ ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs)) :
    z2Dist (z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs) j) (m₁ + ax, n₁ + ay) =
      (ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs)) - j := by
  rw [z2ShiftPref_of_le ax ay m₁ n₁ hla]; simp only [z2Dist]
  rw [add_comm m₁ ax, add_sub_add_left_eq_sub, add_comm n₁ ay, add_sub_add_left_eq_sub]
  by_cases hm : j - (ax.natAbs + ay.natAbs) ≤ m₁.natAbs
  · rw [z2Clamp_dist_self m₁ hm, show j - (ax.natAbs + ay.natAbs) - m₁.natAbs = 0 by omega,
      z2Clamp_dist_self n₁ (Nat.zero_le _)]; omega
  · rw [z2Clamp_eq_of_le m₁ (by omega), z2Clamp_dist_self n₁ (by omega)]; simp; omega

private lemma z2ShiftPref_at_S1 (ax ay m₁ n₁ : ℤ) :
    z2ShiftPref ax ay m₁ n₁ (ax.natAbs + ay.natAbs)
      (ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs)) = (m₁ + ax, n₁ + ay) := by
  rw [z2ShiftPref_of_le ax ay m₁ n₁ (by omega),
    z2Clamp_eq_of_le m₁ (by omega), z2Clamp_eq_of_le n₁ (by omega)]
  ext <;> simp <;> omega
private lemma z2TwoSided_hv_end {m₁ n₁ m₂ n₂ ax ay bx by_ : ℤ} {k₂ : ℕ}
    (ha : ax.natAbs + ay.natAbs ≤ 1) (hb : bx.natAbs + by_.natAbs ≤ 1)
    (hm2 : m₂ = m₁ + ax + bx) (hn2 : n₂ = n₁ + ay + by_) {j : ℕ}
    (hj : ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs) ≤ j) :
    z2Dist (z2Coord (z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten) j)
      (m₂, n₂) ≤ 2 := by
  let S₁ := ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs); let L₂ := m₂.natAbs + n₂.natAbs
  by_cases hL : L₂ ≤ j
  · exact z2Coord_langWord_to_end m₂ n₂ k₂ j hL
  · obtain rfl : j = S₁ := by dsimp [S₁, L₂] at *; omega
    have hL2 : L₂ = S₁ + 1 := by dsimp [S₁, L₂] at *; omega
    rw [z2Coord_langWord_pref m₂ n₂ k₂ S₁ (by dsimp [L₂] at *; omega)]; simp only [z2Dist, z2Pref]
    rcases z2Clamp_val_cases m₂ S₁ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      rcases z2Clamp_val_cases n₂ (S₁ - m₂.natAbs) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      · rw [h1, h2]; dsimp [L₂] at hL2; omega
private lemma z2TwoSided_hv_step {m₂ n₂ : ℤ} {k₂ j : ℕ}
    (hj1 : m₂.natAbs + n₂.natAbs ≤ j) (hj2 : j ≤ m₂.natAbs + n₂.natAbs + 4 * k₂) :
    z2Dist (z2Coord (z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten) j) (m₂, n₂) ≤
      j - (m₂.natAbs + n₂.natAbs) := by
  rw [z2Coord_langWord_le m₂ n₂ k₂ j hj1 hj2]
  have hbd := z2Dist_add_right_le m₂ n₂ m₂ n₂ (z2LoopPt ((j - (m₂.natAbs + n₂.natAbs)) % 4))
  have hmod := z2LoopPt_mod (j - (m₂.natAbs + n₂.natAbs))
  rcases (by omega : j - (m₂.natAbs + n₂.natAbs) = 0 ∨ j - (m₂.natAbs + n₂.natAbs) = 1 ∨
      2 ≤ j - (m₂.natAbs + n₂.natAbs)) with h | h | h
  · simp [h, z2LoopPt, z2Dist]
  · rw [h]; simp only [Nat.one_mod, z2LoopPt, z2Dist, Prod.fst_add, Prod.snd_add]; omega
  · omega
private lemma z2TwoSided_hu_to_end (a b : Option z2GenSet) {ax ay m₁ n₁ m₂ n₂ : ℤ} {k₁ j : ℕ}
    (ha_eq : Multiplicative.toAdd (wordEval z2GenSet a.toList) = (ax, ay))
    (hla : a.toList.length = ax.natAbs + ay.natAbs) (hlb1 : b.toList.length ≤ 1)
    (hmid : z2Dist (m₁ + ax, n₁ + ay) (m₂, n₂) ≤ b.toList.length)
    (heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂))
    (hj : a.toList.length + (m₁.natAbs + n₁.natAbs) ≤ j) :
    z2Dist (z2Coord (a.toList ++ (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) ++
      b.toList) j) (m₂, n₂) ≤ 3 := by
  rw [z2Coord_shift_langWord a b ax ay m₁ n₁ k₁ m₂ n₂ ha_eq heq j]
  by_cases h1 : j ≤ a.toList.length + (m₁.natAbs + n₁.natAbs)
  · obtain rfl : j = a.toList.length + (m₁.natAbs + n₁.natAbs) := le_antisymm h1 hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hla, z2ShiftPref_at_S1]; omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]; split_ifs
    · have := z2LoopPt_mod (j - (a.toList.length + (m₁.natAbs + n₁.natAbs)))
      have := z2Dist_add_right_le (m₁ + ax) (n₁ + ay) m₂ n₂
        (z2LoopPt ((j - (a.toList.length + (m₁.natAbs + n₁.natAbs))) % 4))
      dsimp only [z2Dist] at hmid; omega
    · simp [z2Dist]
private lemma z2TwoSided_both_loop (a b : Option z2GenSet) {ax ay m₁ n₁ m₂ n₂ : ℤ} {k₁ k₂ j : ℕ}
    (ha_eq : Multiplicative.toAdd (wordEval z2GenSet a.toList) = (ax, ay))
    (hla : a.toList.length = ax.natAbs + ay.natAbs) (hlb1 : b.toList.length ≤ 1)
    (hmid : z2Dist (m₁ + ax, n₁ + ay) (m₂, n₂) ≤ b.toList.length)
    (hmod2 : ((a.toList.length + (m₁.natAbs + n₁.natAbs) : ℤ) -
        (m₂.natAbs + n₂.natAbs : ℤ)) % 2 = (b.toList.length : ℤ) % 2)
    (hSL : -1 ≤ (a.toList.length + (m₁.natAbs + n₁.natAbs) : ℤ) - (m₂.natAbs + n₂.natAbs) ∧
      (a.toList.length + (m₁.natAbs + n₁.natAbs) : ℤ) - (m₂.natAbs + n₂.natAbs) ≤ 3)
    (heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂))
    (hjS1 : a.toList.length + (m₁.natAbs + n₁.natAbs) ≤ j)
    (hkS1 : j ≤ a.toList.length + (m₁.natAbs + n₁.natAbs) + 4 * k₁)
    (hjL2 : m₂.natAbs + n₂.natAbs ≤ j) (hkL2 : j ≤ m₂.natAbs + n₂.natAbs + 4 * k₂) :
    z2Dist (z2Coord (a.toList ++ (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) ++
      b.toList) j) (z2Coord (z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten) j) ≤
      2 := by
  let S₁ := a.toList.length + (m₁.natAbs + n₁.natAbs); let L₂ := m₂.natAbs + n₂.natAbs
  rw [z2Coord_shift_langWord a b ax ay m₁ n₁ k₁ m₂ n₂ ha_eq heq j,
    z2Coord_langWord_le m₂ n₂ k₂ j hjL2 hkL2]
  have hloop_u : (if j ≤ S₁ then z2ShiftPref ax ay m₁ n₁ a.toList.length j
      else if j ≤ S₁ + 4 * k₁ then (m₁ + ax, n₁ + ay) + z2LoopPt ((j - S₁) % 4)
      else (m₂, n₂)) = (m₁ + ax, n₁ + ay) + z2LoopPt ((j - S₁) % 4) := by
    split_ifs with h1
    · obtain rfl : j = S₁ := le_antisymm h1 hjS1
      dsimp only [S₁]; rw [hla, z2ShiftPref_at_S1, Nat.sub_self, Nat.zero_mod]; simp [z2LoopPt]
    · rfl
  rw [hloop_u]
  have hle := z2Dist_add_le (m₁ + ax) (n₁ + ay) m₂ n₂
    (z2LoopPt ((j - S₁) % 4)) (z2LoopPt ((j - L₂) % 4))
  dsimp only [z2Dist] at hmid; by_cases hlb0 : b.toList.length = 0
  · have hlp := z2LoopPt_dist_le_two (j - S₁) (j - L₂)
    dsimp only [S₁, L₂] at hle hlp ⊢; exact hle.trans (by omega)
  · have hlp := z2LoopPt_adj_of_sub hjS1 hjL2 (by dsimp [S₁, L₂]; omega)
    dsimp only [S₁, L₂] at hle ⊢; exact hle.trans (by omega)
private lemma z2TwoSided_hi_lt_S1 (a b : Option z2GenSet) {ax ay bx by_ m₁ n₁ m₂ n₂ : ℤ}
    {k₁ k₂ i : ℕ} (ha_eq : Multiplicative.toAdd (wordEval z2GenSet a.toList) = (ax, ay))
    (hla : a.toList.length = ax.natAbs + ay.natAbs) (hla1 : ax.natAbs + ay.natAbs ≤ 1)
    (hlb : b.toList.length = bx.natAbs + by_.natAbs) (hlb1 : bx.natAbs + by_.natAbs ≤ 1)
    (hm2 : m₂ = m₁ + ax + bx) (hn2 : n₂ = n₁ + ay + by_)
    (hmid : z2Dist (m₁ + ax, n₁ + ay) (m₂, n₂) ≤ b.toList.length)
    (heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂))
    (hi_lt : i < a.toList.length + (m₁.natAbs + n₁.natAbs))
    (hL2_le : m₂.natAbs + n₂.natAbs ≤ i) (hi_end2 : i + 1 ≤ m₂.natAbs + n₂.natAbs + 4 * k₂) :
    let u := a.toList ++ (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) ++ b.toList
    let v := z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten
    z2Dist (z2Coord u i) (z2Coord v i) + z2Dist (z2Coord u (i + 1)) (z2Coord v (i + 1)) ≤ 6 ∨
      z2Dist (z2Coord u i) (z2Coord v (i + 1)) ≤ 3 ∨
      z2Dist (z2Coord u (i + 1)) (z2Coord v i) ≤ 3 := by
  intro u v; let la := a.toList.length; let S₁ := la + (m₁.natAbs + n₁.natAbs)
  let L₂ := m₂.natAbs + n₂.natAbs
  have hu_eq := z2Coord_shift_langWord a b ax ay m₁ n₁ k₁ m₂ n₂ ha_eq heq
  by_cases hi0 : i = 0
  · subst hi0
    have hd0 : z2Dist (z2Coord u 0) (z2Coord v 0) = 0 := by simp [z2Coord, wordEval_nil, z2Dist]
    have hL2_zero : L₂ = 0 := by dsimp [L₂]; omega
    have hu1 := z2Coord_one_dist u
    have hv1 : z2Dist (z2Coord v 1) (0, 0) = 1 := by
      rw [z2Coord_langWord_le m₂ n₂ k₂ 1 (by omega) hi_end2]
      have : m₂ = 0 ∧ n₂ = 0 := by dsimp [L₂] at hL2_zero; omega
      simp [this.1, this.2, z2LoopPt, z2Dist]
    have htri := z2Dist_triangle (z2Coord u 1) (0, 0) (z2Coord v 1)
    rw [z2Dist_symm (0, 0) (z2Coord v 1)] at htri; rw [Nat.zero_add]; left; omega
  · have hd_end : ∀ j, la ≤ j → j ≤ S₁ → z2Dist (z2Coord u j) (m₁ + ax, n₁ + ay) = S₁ - j :=
        fun j hj1 hj2 ↦ by
      dsimp only [la, S₁] at hj1 hj2 ⊢
      rw [hu_eq j, ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h), hla]
      exact z2ShiftPref_dist_end ax ay m₁ n₁ j (by omega) (by omega)
    have du0 := hd_end i (by omega) (by omega); have du1 := hd_end (i + 1) (by omega) (by omega)
    have hv0 : z2Dist (z2Coord v i) (m₂, n₂) ≤ i - L₂ := z2TwoSided_hv_step hL2_le (by omega)
    have hv1 : z2Dist (z2Coord v (i + 1)) _ ≤ _ := z2TwoSided_hv_step (by omega) hi_end2
    have t0 := z2Dist_quad (z2Coord u i) (m₁ + ax, n₁ + ay) (m₂, n₂) (z2Coord v i)
    have t1 := z2Dist_quad (z2Coord u (i + 1)) (m₁ + ax, n₁ + ay) (m₂, n₂) (z2Coord v (i + 1))
    have t10 := z2Dist_quad (z2Coord u (i + 1)) (m₁ + ax, n₁ + ay) (m₂, n₂) (z2Coord v i)
    have hS1_def : S₁ = ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs) := hla ▸ rfl
    have hL2_def : L₂ = m₂.natAbs + n₂.natAbs := rfl
    by_cases hgap3 : S₁ = L₂ + 3
    · right; right; omega
    · left; omega
private lemma z2TwoSided_fin_branch (a b : Option z2GenSet) {ax ay bx by_ m₁ n₁ m₂ n₂ : ℤ}
    {k₁ k₂ i : ℕ} (ha_eq : Multiplicative.toAdd (wordEval z2GenSet a.toList) = (ax, ay))
    (hla : a.toList.length = ax.natAbs + ay.natAbs) (hla1 : ax.natAbs + ay.natAbs ≤ 1)
    (hlb : b.toList.length = bx.natAbs + by_.natAbs) (hlb1 : bx.natAbs + by_.natAbs ≤ 1)
    (hm2 : m₂ = m₁ + ax + bx) (hn2 : n₂ = n₁ + ay + by_)
    (hmid : z2Dist (m₁ + ax, n₁ + ay) (m₂, n₂) ≤ b.toList.length)
    (heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂))
    (hnot : ¬ (i + 1 ≤ a.toList.length + (m₁.natAbs + n₁.natAbs) + 4 * k₁ ∧
      i + 1 ≤ m₂.natAbs + n₂.natAbs + 4 * k₂)) :
    let u := a.toList ++ (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) ++ b.toList
    let v := z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten
    z2Dist (z2Coord u i) (z2Coord v i) + z2Dist (z2Coord u (i + 1)) (z2Coord v (i + 1)) ≤ 6 ∨
      z2Dist (z2Coord u i) (z2Coord v (i + 1)) ≤ 3 ∨
      z2Dist (z2Coord u (i + 1)) (z2Coord v i) ≤ 3 := by
  intro u v; let la := a.toList.length; let S₁ := la + (m₁.natAbs + n₁.natAbs)
  let L₂ := m₂.natAbs + n₂.natAbs
  have hu_eq := z2Coord_shift_langWord a b ax ay m₁ n₁ k₁ m₂ n₂ ha_eq heq
  have hv_end : ∀ j, S₁ ≤ j → z2Dist (z2Coord v j) (m₂, n₂) ≤ 2 := fun j hj ↦
    z2TwoSided_hv_end hla1 hlb1 hm2 hn2 (by dsimp [S₁] at hj; omega)
  have hu_to_end : ∀ j, S₁ ≤ j → z2Dist (z2Coord u j) (m₂, n₂) ≤ 3 := fun j hj ↦
    z2TwoSided_hu_to_end a b ha_eq hla (by omega) hmid heq hj
  by_cases hu_fin : S₁ + 4 * k₁ < i + 1
  · have hSi : S₁ ≤ i := by dsimp [S₁] at hu_fin ⊢; omega
    have hd1 : z2Coord u (i + 1) = (m₂, n₂) := by
      rw [hu_eq (i + 1), ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [S₁] at hSi; omega)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by dsimp [S₁, la] at hu_fin; omega))]
    have hv0 := hv_end i hSi; have hv1 := hv_end (i + 1) (by omega)
    have du0 : z2Dist (z2Coord u i) (m₂, n₂) ≤ 1 := by
      rw [hu_eq i]; split_ifs with h1 h2
      · obtain rfl : i = a.toList.length + (m₁.natAbs + n₁.natAbs) :=
          le_antisymm h1 (by dsimp [S₁] at hSi; exact hSi)
        rw [hla, z2ShiftPref_at_S1]; exact hmid.trans (by omega)
      · obtain hi_eq : i = a.toList.length + (m₁.natAbs + n₁.natAbs) + 4 * k₁ := by
          dsimp [S₁] at hu_fin; omega
        rw [hi_eq, Nat.add_sub_cancel_left, Nat.mul_mod_right,
          show (m₁ + ax, n₁ + ay) + z2LoopPt 0 = (m₁ + ax, n₁ + ay) by simp [z2LoopPt]]
        exact hmid.trans (by omega)
      · simp [z2Dist]
    have t0 := z2Dist_triangle (z2Coord u i) (m₂, n₂) (z2Coord v i)
    rw [z2Dist_symm (m₂, n₂) (z2Coord v i)] at t0
    rw [hd1, z2Dist_symm (m₂, n₂) (z2Coord v (i + 1))]; left; omega
  · have hv_fin : L₂ + 4 * k₂ < i + 1 := by dsimp [S₁, L₂] at *; omega
    have hv0 := z2Coord_langWord_eq_end m₂ n₂ k₂ i (by dsimp [L₂] at hv_fin; omega)
    have hv1 := z2Coord_langWord_eq_end m₂ n₂ k₂ (i + 1) (by dsimp [L₂] at hv_fin; omega)
    rw [hv0, hv1]; by_cases hS_i : S₁ ≤ i
    · have := hu_to_end i hS_i; have := hu_to_end (i + 1) (by omega); left; omega
    · by_cases hi0 : i = 0
      · subst hi0; have hmn0 : m₂ = 0 ∧ n₂ = 0 := by dsimp [L₂] at hv_fin; omega
        have h00 : z2Coord u 0 = (0, 0) := by simp [z2Coord, wordEval_nil]; rfl
        have hu1 := z2Coord_one_dist u; rw [h00, hmn0.1, hmn0.2, Nat.zero_add]
        have hdz : z2Dist (0, 0) (0, 0) = 0 := rfl; left; omega
      · have : z2Dist (z2Coord u (i + 1)) (m₁ + ax, n₁ + ay) =
            ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs) - (i + 1) := by
          rw [hu_eq (i + 1),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp [S₁] at hS_i; omega) h), hla]
          exact z2ShiftPref_dist_end ax ay m₁ n₁ (i + 1) (by omega) (by dsimp [S₁] at hS_i; omega)
        have := z2Dist_triangle (z2Coord u (i + 1)) (m₁ + ax, n₁ + ay) (m₂, n₂)
        right; right; dsimp [S₁, la] at *; omega
private lemma int_natAbs_sub_mod2 (x d : ℤ) :
    ∃ q : ℤ, (x.natAbs : ℤ) - (x + d).natAbs + d = 2 * q :=
  ⟨((x.natAbs : ℤ) - (x + d).natAbs + d) / 2,
    by cases Int.natAbs_eq x <;> cases Int.natAbs_eq (x + d) <;> omega⟩
private lemma z2_mod2_parity (ax ay bx by_ m₁ n₁ : ℤ) :
    ((ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs) : ℤ) -
      ((m₁ + ax + bx).natAbs + (n₁ + ay + by_).natAbs)) % 2 =
      ((bx.natAbs + by_.natAbs : ℕ) : ℤ) % 2 := by
  obtain ⟨q1, h1⟩ := int_natAbs_sub_mod2 m₁ (ax + bx)
  obtain ⟨q2, h2⟩ := int_natAbs_sub_mod2 n₁ (ay + by_)
  obtain ⟨q3, h3⟩ := int_natAbs_sub_mod2 0 ax; obtain ⟨q4, h4⟩ := int_natAbs_sub_mod2 0 ay
  obtain ⟨q5, h5⟩ := int_natAbs_sub_mod2 0 bx; obtain ⟨q6, h6⟩ := int_natAbs_sub_mod2 0 by_
  rw [← add_assoc m₁ ax bx] at h1; rw [← add_assoc n₁ ay by_] at h2
  simp only [Int.natAbs_zero, Nat.cast_zero, zero_sub, zero_add] at h3 h4 h5 h6
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show ((ax.natAbs + ay.natAbs +
      (m₁.natAbs + n₁.natAbs) : ℤ) - ((m₁ + ax + bx).natAbs + (n₁ + ay + by_).natAbs) -
      (bx.natAbs + by_.natAbs : ℕ)) = 2 * (q1 + q2 - q3 - q4 + q5 + q6 - bx - by_) by
    push_cast at *; omega]; omega
private lemma z2TwoSided_step_bound (m₁ n₁ m₂ n₂ : ℤ) (k₁ k₂ : ℕ) (a b : Option z2GenSet)
    (heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂)) (i : ℕ) :
    let u := a.toList ++ (z2PairWord m₁ n₁ ++ (List.replicate k₁ z2LoopWord).flatten) ++ b.toList
    let v := z2PairWord m₂ n₂ ++ (List.replicate k₂ z2LoopWord).flatten
    (z2Dist (z2Coord u i) (z2Coord v i) : ℝ) +
      (z2Dist (z2Coord u (i + 1)) (z2Coord v (i + 1)) : ℝ) ≤ 6 ∨
      (z2Dist (z2Coord u i) (z2Coord v (i + 1)) : ℝ) ≤ 3 ∨
      (z2Dist (z2Coord u (i + 1)) (z2Coord v i) : ℝ) ≤ 3 := by
  intro u v
  obtain ⟨ax, ay, ha_eq, hla, hla1⟩ := option_coord_cases a
  obtain ⟨bx, by_, hb_eq, hlb, hlb1⟩ := option_coord_cases b
  let la := a.toList.length; let lb := b.toList.length
  have hadd := congrArg Multiplicative.toAdd heq
  rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, ha_eq, hb_eq] at hadd
  have hm2 : m₂ = m₁ + ax + bx := by have := congrArg Prod.fst hadd; simp at this; omega
  have hn2 : n₂ = n₁ + ay + by_ := by have := congrArg Prod.snd hadd; simp at this; omega
  have hmid : z2Dist (m₁ + ax, n₁ + ay) (m₂, n₂) ≤ lb := by simp only [z2Dist]; omega
  let S₁ := la + (m₁.natAbs + n₁.natAbs); let L₂ := m₂.natAbs + n₂.natAbs
  have hSL : -1 ≤ (S₁ : ℤ) - (L₂ : ℤ) ∧ (S₁ : ℤ) - (L₂ : ℤ) ≤ 3 := by dsimp [S₁, L₂]; omega
  have hmod2 : ((S₁ : ℤ) - (L₂ : ℤ)) % 2 = (lb : ℤ) % 2 := by
    dsimp [S₁, L₂, la, lb]; rw [hla, hlb, hm2, hn2]; exact z2_mod2_parity ax ay bx by_ m₁ n₁
  have hu_eq := z2Coord_shift_langWord a b ax ay m₁ n₁ k₁ m₂ n₂ ha_eq heq
  by_cases hiS : i + 1 ≤ S₁ ∧ i + 1 ≤ L₂
  · rw [hu_eq i, hu_eq (i + 1), ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i ≤ S₁) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hiS.1 h),
      z2Coord_langWord_pref m₂ n₂ k₂ i (by omega), z2Coord_langWord_pref m₂ n₂ k₂ (i + 1) hiS.2]
    have hpb := z2ShiftPref_bound ax ay bx by_ m₁ n₁ hla1 hlb1 i
    dsimp only [z2ShiftStepOk] at hpb
    rw [← hla, ← hm2, ← hn2] at hpb; rcases hpb.2.2 with hsum | h10
    · left; exact_mod_cast hsum
    · right; right; exact_mod_cast h10
  · by_cases hi_end : i + 1 ≤ S₁ + 4 * k₁ ∧ i + 1 ≤ L₂ + 4 * k₂
    · by_cases hboth : S₁ ≤ i ∧ L₂ ≤ i
      · left
        have d0 := z2TwoSided_both_loop a b (k₁ := k₁) (k₂ := k₂) (j := i) ha_eq hla
          (by omega) hmid hmod2 hSL heq hboth.1 (by omega) hboth.2 (by omega)
        have d1 := z2TwoSided_both_loop a b (k₁ := k₁) (k₂ := k₂) (j := i + 1) ha_eq hla
          (by omega) hmid hmod2 hSL heq (by omega) hi_end.1 (by omega) hi_end.2
        exact_mod_cast (Nat.add_le_add d0 d1).trans (by decide)
      · by_cases hi_lt_S1 : i < S₁
        · rcases z2TwoSided_hi_lt_S1 a b ha_eq hla hla1 hlb hlb1 hm2 hn2 hmid heq
              hi_lt_S1 (by omega) hi_end.2 with h | h | h
          exacts [Or.inl (by exact_mod_cast h), Or.inr (Or.inl (by exact_mod_cast h)),
            Or.inr (Or.inr (by exact_mod_cast h))]
        · obtain rfl : i = S₁ := (by omega); have hL2_eq : L₂ = S₁ + 1 := (by omega)
          have hv0 : z2Dist (z2Coord v S₁) (m₂, n₂) ≤ 2 :=
            z2TwoSided_hv_end (k₂ := k₂) (j := S₁) hla1 hlb1 hm2 hn2 (by dsimp [S₁, la]; omega)
          have du1 : z2Dist (z2Coord u (S₁ + 1)) (m₂, n₂) ≤ 3 :=
            z2TwoSided_hu_to_end a b (k₁ := k₁) (j := S₁ + 1) ha_eq hla
              (by omega) hmid heq (by dsimp [S₁]; omega)
          have hv1 : z2Coord v (S₁ + 1) = (m₂, n₂) := by
            rw [← hL2_eq]; dsimp only [L₂]
            rw [z2Coord_langWord_le m₂ n₂ k₂ _ le_rfl (Nat.le_add_right _ _)]; simp [z2LoopPt]
          have hdu0' : z2Dist (z2Coord u S₁) (m₁ + ax, n₁ + ay) = 0 := by
            have hS1_eq : S₁ = ax.natAbs + ay.natAbs + (m₁.natAbs + n₁.natAbs) := hla ▸ rfl
            rw [hu_eq S₁, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hla, hS1_eq,
              z2ShiftPref_at_S1]; simp [z2Dist]
          have t0 := z2Dist_quad (z2Coord u S₁) (m₁ + ax, n₁ + ay) (m₂, n₂) (z2Coord v S₁)
          rw [hv1]; left; exact_mod_cast (by omega : z2Dist _ _ + z2Dist _ _ ≤ 6)
    · rcases z2TwoSided_fin_branch a b ha_eq hla hla1 hlb hlb1 hm2 hn2 hmid heq hi_end with
        h | h | h
      exacts [Or.inl (by exact_mod_cast h), Or.inr (Or.inl (by exact_mod_cast h)),
        Or.inr (Or.inr (by exact_mod_cast h))]

/-- `(z2GenSet, z2Lang)` satisfies the two-sided fellow-traveler property with `k = 4`. -/
theorem z2Lang_twoSidedFellowTraveler : TwoSidedFellowTraveler z2GenSet z2Lang := by
  rw [twoSidedFellowTraveler_def]; refine ⟨4, fun w₁ hw₁ w₂ hw₂ a b heval ↦ ?_⟩
  obtain ⟨m₁, n₁, k₁, rfl⟩ := (mem_z2Lang_iff w₁).mp hw₁
  obtain ⟨m₂, n₂, k₂, rfl⟩ := (mem_z2Lang_iff w₂).mp hw₂
  have heq : wordEval z2GenSet a.toList * Multiplicative.ofAdd (m₁, n₁) *
      wordEval z2GenSet b.toList = Multiplicative.ofAdd (m₂, n₂) := by
    simpa [wordEval_flatten_replicate_z2LoopWord, mul_assoc] using heval
  refine oneComplexDist_cayleyPath_le_of_nat_bounds _ _ 4 (by norm_num) (fun i ↦ ?_)
  have h := z2TwoSided_step_bound m₁ n₁ m₂ n₂ k₁ k₂ a b heq i; norm_num at h ⊢; exact h

end AutomaticAndTwoSided

section RefutationAndErrata

/-- `(z2GenSet, z2Lang)` is NOT biautomatic: `L⁻¹` fails synchronous fellow-traveling
via `w₁ = (y x y⁻¹ x⁻¹)^n x^n` and `w₂ = x^n` evaluated at time `t = 4n - 3`. -/
theorem z2Lang_not_isBiautomatic : ¬ IsBiautomaticStructure z2GenSet z2Lang := by
  intro hbi; rw [isBiautomaticStructure_iff z2GenSet_inv_closed] at hbi
  obtain ⟨_, hbiInv⟩ := hbi; rw [isAutomaticStructure_def] at hbiInv
  obtain ⟨_, _, _, _, k, hk⟩ := hbiInv
  let n : ℕ := Nat.floor (max k 0) + 1; have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  let w₁ := (List.replicate n z2InvLoopWord).flatten ++ List.replicate n z2GenX
  let w₂ := List.replicate n z2GenX
  have hw1 : w₁ ∈ langInv z2GenSet_inv_closed z2Lang := by
    rw [mem_langInv_iff, wordInv_append, wordInv_replicate, invLetter_z2GenX,
      wordInv_flatten_replicate, wordInv_z2InvLoopWord]
    exact (mem_z2Lang_iff _).mpr ⟨-(n : ℤ), 0, n, by simp [z2PairWord_def, z2XPow_def]⟩
  have hw2 : w₂ ∈ langInv z2GenSet_inv_closed z2Lang := by
    rw [mem_langInv_iff, wordInv_replicate, invLetter_z2GenX]
    exact (mem_z2Lang_iff _).mpr ⟨-(n : ℤ), 0, 0, by simp [z2PairWord_def, z2XPow_def]⟩
  have hdist := (oneComplexDist_cayleyPath_le_uniformPathDist z2GenSet w₁ w₂
    ((4 * n - 3 : ℕ) : ℝ)).trans (by simpa using hk w₁ hw1 w₂ hw2 none (by
      simp [w₁, w₂, wordEval_flatten_replicate_z2InvLoopWord]))
  have hc1 : cayleyPath z2GenSet w₁ ((4 * n - 3 : ℕ) : ℝ) =
      (mulCayley z2GenSet).vertexMap (Multiplicative.ofAdd (0, 1)) := by
    rw [cayleyPath_nat]; congr 1
    have hsplit : (List.replicate n z2InvLoopWord).flatten =
        (List.replicate (n - 1) z2InvLoopWord).flatten ++ z2InvLoopWord := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ',
        List.flatten_append, List.flatten_singleton]
    have hlen1 : (List.replicate (n - 1) z2InvLoopWord).flatten.length = 4 * (n - 1) := by
      simp [List.length_flatten, Nat.mul_comm]
    rw [show w₁ = (List.replicate (n - 1) z2InvLoopWord).flatten ++
        (z2InvLoopWord ++ List.replicate n z2GenX) by simp [w₁, hsplit, List.append_assoc],
      show 4 * n - 3 = 4 * (n - 1) + 1 by omega, List.take_append,
      List.take_of_length_le (by rw [hlen1]; omega), hlen1,
      show 4 * (n - 1) + 1 - 4 * (n - 1) = 1 by omega, wordEval_append,
      wordEval_flatten_replicate_z2InvLoopWord, one_mul, z2InvLoopWord_def]; simp [z2Y_def]
  have hc2 : cayleyPath z2GenSet w₂ ((4 * n - 3 : ℕ) : ℝ) =
      (mulCayley z2GenSet).vertexMap (Multiplicative.ofAdd ((n : ℤ), 0)) := by
    rw [cayleyPath_length_le z2GenSet w₂ (by simp [w₂]; omega)]; congr 1
    apply Multiplicative.toAdd.injective
    rw [wordEval_replicate_eq, z2GenX_val, toAdd_z2X, toAdd_ofAdd]; ext <;> simp
  rw [hc1, hc2, oneComplexDist_vertexMap, z2_mulCayley_dist_ofAdd,
    show ((0 : ℤ) - (n : ℤ)).natAbs + ((1 : ℤ) - 0).natAbs = n + 1 by omega] at hdist
  have hfloor : max k 0 < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (max k 0)
  have hk_le : k ≤ max k 0 := le_max_left k 0; push_cast at hdist; linarith

/-- Counterexample refuting Lemma 2.5.5 of Epstein et al. (`arXiv:2105.07509v1`). -/
theorem epsteinLemma255Statement_false : ¬ EpsteinLemma255Statement.{0} := fun h ↦
  z2Lang_not_isBiautomatic ((epsteinLemma255Statement_def ▸ h) z2GenSet z2Lang z2GenSet_finite
    subsemigroup_closure_z2GenSet_eq_top z2GenSet_inv_closed z2Lang_isRegular
    z2Lang_surjective |>.mpr z2Lang_twoSidedFellowTraveler)

private lemma not_mem_z2Lang_yInv_xInv : [z2GenYInv, z2GenXInv] ∉ z2Lang := by
  intro h; obtain ⟨m, n, k, heq⟩ := (mem_z2Lang_iff _).mp h
  have hlen := congrArg List.length heq; simp [List.length_flatten] at hlen
  obtain rfl : k = 0 := (by omega); have hne := z2Gen_ne_pairs
  simp only [List.replicate_zero, List.flatten_nil, List.append_nil, z2PairWord_def] at heq
  by_cases hm : m = 0
  · subst hm; simp only [z2XPow_zero, List.nil_append, z2YPow_def] at heq
    split_ifs at heq with hn
    · exact hne.2.2.2.2.1.symm (List.mem_replicate.mp (show z2GenYInv ∈ _ by rw [← heq]; simp)).2
    · exact hne.2.2.2.2.2 (List.mem_replicate.mp (show z2GenXInv ∈ _ by rw [← heq]; simp)).2
  · rw [z2XPow_def, show m.natAbs = (m.natAbs - 1) + 1 by omega] at heq; split_ifs at heq <;>
      have hhd := congrArg List.head? heq <;> rw [List.replicate_succ] at hhd <;>
      simp [hne.2.2.1.symm, hne.2.2.2.2.2.symm] at hhd

/-- Refutation of the inverse-language identity `L⁻¹ = (y x y⁻¹ x⁻¹)* L`:
`[y⁻¹, x⁻¹]` lies in `L⁻¹` but not `(y x y⁻¹ x⁻¹)* L`, while `[x, y]` lies in
`(y x y⁻¹ x⁻¹)* L` but not `L⁻¹`. -/
theorem z2_errata_counterexample :
    ([z2GenYInv, z2GenXInv] ∈ langInv z2GenSet_inv_closed z2Lang ∧
      [z2GenYInv, z2GenXInv] ∉ ({z2InvLoopWord} : Language z2GenSet)∗ * z2Lang) ∧
    ([z2GenX, z2GenY] ∈ ({z2InvLoopWord} : Language z2GenSet)∗ * z2Lang ∧
      [z2GenX, z2GenY] ∉ langInv z2GenSet_inv_closed z2Lang) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [mem_langInv_iff]; exact (mem_z2Lang_iff _).mpr ⟨1, 1, 0, by
      simp [wordInv_def, z2PairWord_def, z2XPow_def, z2YPow_def]⟩
  · intro h; rw [Language.mem_mul] at h; obtain ⟨u, hu, v, hv, huv⟩ := h
    obtain ⟨k, rfl⟩ := (mem_kstar_singleton_iff z2InvLoopWord u).mp hu
    have hlen := congrArg List.length huv; simp [List.length_flatten] at hlen
    obtain rfl : k = 0 := (by omega)
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append] at huv
    exact not_mem_z2Lang_yInv_xInv (huv ▸ hv)
  · exact Language.mem_mul.mpr ⟨[], Language.nil_mem_kstar _, [z2GenX, z2GenY],
      (mem_z2Lang_iff _).mpr ⟨1, 1, 0, by simp [z2PairWord_def, z2XPow_def, z2YPow_def]⟩, rfl⟩
  · rw [mem_langInv_iff]; simpa [wordInv_def] using not_mem_z2Lang_yInv_xInv

/-- Exact characterization of the inverse language
`L⁻¹ = (y x y⁻¹ x⁻¹)* · {y^n x^m | m, n ∈ ℤ}`. -/
theorem z2_langInv_eq :
    langInv z2GenSet_inv_closed z2Lang =
      ({z2InvLoopWord} : Language z2GenSet)∗ * z2YXPrefixLang := by
  ext w; rw [mem_langInv_iff, mem_z2Lang_iff, Language.mem_mul, z2YXPrefixLang_def]; constructor
  · rintro ⟨m, n, k, h⟩; have hw := congrArg (wordInv z2GenSet_inv_closed) h
    rw [wordInv_wordInv, wordInv_append, z2PairWord_def, wordInv_append, wordInv_z2XPow,
      wordInv_z2YPow, wordInv_flatten_replicate, wordInv_z2LoopWord] at hw
    exact ⟨_, (mem_kstar_singleton_iff z2InvLoopWord _).mpr ⟨k, rfl⟩,
      z2YPow (-n) ++ z2XPow (-m), ⟨-m, -n, rfl⟩, hw.symm⟩
  · rintro ⟨u, hu, v, ⟨m, n, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := (mem_kstar_singleton_iff z2InvLoopWord u).mp hu
    exact ⟨-m, -n, k, by rw [wordInv_append, wordInv_append, wordInv_z2XPow, wordInv_z2YPow,
      wordInv_flatten_replicate, wordInv_z2InvLoopWord, z2PairWord_def, List.append_assoc]⟩

end RefutationAndErrata

end Papers.arxiv_2105_07509

end
