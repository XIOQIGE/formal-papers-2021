module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aischa Amrhein, "Characterizing Biautomatic
   Groups", arXiv:2105.07509 (v1), https://arxiv.org/abs/2105.07509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Papers.arxiv_2105_07509.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Computability.NFA

/-!
# The Simpler $\mathbb{Z}$ Counterexample

This module formalizes the simpler one-dimensional counterexample to Lemma 2.5.5 of Epstein et al.
given on line 98 of Aischa Amrhein's *Characterizing Biautomatic Groups* (`arXiv:2105.07509v1`):
over $G = \mathrm{Multiplicative}\,\mathbb{Z}$ with the symmetric generating set
$A = \{x, x^{-1}\}$ (`Group.intSymmetricGenSet`), the language
$L = \{x^n \mid n \in \mathbb{Z}\}(xx^{-1})^*$ (`zLang`) is regular, maps onto $G$, forms an
automatic structure, satisfies the two-sided fellow-traveler condition, yet fails to be a
biautomatic structure.

## Main declarations

- `subsemigroup_closure_intSymmetricGenSet_eq_top`, `intSymmetricGenSet_inv_closed`.
- `zPowerWord`, `zLoopWord`, `zLang`, `zLang_isRegular`, `zLang_surjective`.
- `mulCayley_intSymmetricGenSet_dist`.
- `zLang_isAutomatic`, `zLang_not_isBiautomatic`, `zLang_twoSidedFellowTraveler`.

## Source correspondence

- Paper: Aischa Amrhein, *Characterizing Biautomatic Groups*, `arXiv:2105.07509v1`,
  `Characterizing_Biautomatic.tex`, line 98 (remark after Example 4).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_07509

open SimpleGraph
open scoped Computability

section GeneratorProperties

/-- The positive generator `x = Multiplicative.ofAdd 1` in `Group.intSymmetricGenSet`. -/
def zGenX : Group.intSymmetricGenSet :=
  ⟨Multiplicative.ofAdd 1, by simp⟩

/-- The negative generator `x⁻¹ = Multiplicative.ofAdd (-1)` in `Group.intSymmetricGenSet`. -/
def zGenXInv : Group.intSymmetricGenSet :=
  ⟨Multiplicative.ofAdd (-1), by simp⟩

lemma zGenX_def : zGenX = ⟨Multiplicative.ofAdd 1, by simp⟩ := by
  unfold zGenX; rfl

lemma zGenXInv_def : zGenXInv = ⟨Multiplicative.ofAdd (-1), by simp⟩ := by
  unfold zGenXInv; rfl

@[simp] lemma val_zGenX : zGenX.1 = Multiplicative.ofAdd 1 := by
  unfold zGenX; rfl

@[simp] lemma val_zGenXInv : zGenXInv.1 = Multiplicative.ofAdd (-1) := by
  unfold zGenXInv; rfl

lemma zGenX_ne_zGenXInv : zGenX ≠ zGenXInv := by
  intro h
  have := congrArg (fun a : Group.intSymmetricGenSet ↦ Multiplicative.toAdd a.1) h
  simp at this

lemma eq_zGenX_or_eq_zGenXInv (a : Group.intSymmetricGenSet) :
    a = zGenX ∨ a = zGenXInv := by
  rcases Group.mem_intSymmetricGenSet.mp a.2 with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

/-- `Group.intSymmetricGenSet` generates `Multiplicative ℤ` as a subsemigroup. -/
theorem subsemigroup_closure_intSymmetricGenSet_eq_top :
    Subsemigroup.closure Group.intSymmetricGenSet = ⊤ := by
  have hx : Multiplicative.ofAdd (1 : ℤ) ∈ Subsemigroup.closure Group.intSymmetricGenSet :=
    Subsemigroup.subset_closure (by simp)
  have hxinv :
      Multiplicative.ofAdd (-1 : ℤ) ∈ Subsemigroup.closure Group.intSymmetricGenSet :=
    Subsemigroup.subset_closure (by simp)
  have hzero :
      Multiplicative.ofAdd (0 : ℤ) ∈ Subsemigroup.closure Group.intSymmetricGenSet := by
    have hmul := (Subsemigroup.closure Group.intSymmetricGenSet).mul_mem hx hxinv
    rw [← ofAdd_add] at hmul
    simpa using hmul
  have hnat : ∀ k : ℕ,
      Multiplicative.ofAdd (k : ℤ) ∈ Subsemigroup.closure Group.intSymmetricGenSet := by
    intro k
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      have hmul := (Subsemigroup.closure Group.intSymmetricGenSet).mul_mem ih hx
      rw [← ofAdd_add] at hmul
      simpa [Nat.cast_succ] using hmul
  have hneg : ∀ k : ℕ,
      Multiplicative.ofAdd (-(k : ℤ)) ∈ Subsemigroup.closure Group.intSymmetricGenSet := by
    intro k
    induction k with
    | zero => simpa using hzero
    | succ k ih =>
      have hmul := (Subsemigroup.closure Group.intSymmetricGenSet).mul_mem ih hxinv
      rw [← ofAdd_add] at hmul
      have heq : (-(k : ℤ)) + (-1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hmul
  rw [eq_top_iff]
  intro g _
  rw [← ofAdd_toAdd g]
  cases Multiplicative.toAdd g with
  | ofNat k => exact hnat k
  | negSucc k =>
    simpa [Int.negSucc_eq] using hneg (k + 1)

/-- `Group.intSymmetricGenSet` is closed under inversion. -/
theorem intSymmetricGenSet_inv_closed :
    ∀ a ∈ Group.intSymmetricGenSet, a⁻¹ ∈ Group.intSymmetricGenSet :=
  fun _ ha ↦ Group.isSymmetricGeneratingSet_intSymmetricGenSet.inv_mem ha

@[simp] lemma invLetter_zGenX :
    invLetter intSymmetricGenSet_inv_closed zGenX = zGenXInv := by
  ext
  simp [← ofAdd_neg]

@[simp] lemma invLetter_zGenXInv :
    invLetter intSymmetricGenSet_inv_closed zGenXInv = zGenX := by
  ext
  simp [← ofAdd_neg]

end GeneratorProperties

section ZLanguageAndRegularity

/-- Canonical reduced word `x^n` over `Group.intSymmetricGenSet` representing `ofAdd n`. -/
def zPowerWord : ℤ → List Group.intSymmetricGenSet
  | Int.ofNat k => List.replicate k zGenX
  | Int.negSucc k => List.replicate (k + 1) zGenXInv

lemma zPowerWord_natCast (k : ℕ) :
    zPowerWord (k : ℤ) = List.replicate k zGenX := by
  unfold zPowerWord; rfl

lemma zPowerWord_zero : zPowerWord 0 = [] := by
  unfold zPowerWord; rfl

lemma zPowerWord_negSucc (k : ℕ) :
    zPowerWord (Int.negSucc k) = List.replicate (k + 1) zGenXInv := by
  unfold zPowerWord; rfl

lemma zPowerWord_neg_natCast (k : ℕ) :
    zPowerWord (-(k : ℤ)) = List.replicate k zGenXInv := by
  cases k with
  | zero => simp [zPowerWord_zero]
  | succ k =>
    change zPowerWord (Int.negSucc k) = List.replicate (k + 1) zGenXInv
    exact zPowerWord_negSucc k

@[simp] lemma length_zPowerWord (n : ℤ) :
    (zPowerWord n).length = n.natAbs := by
  cases n with
  | ofNat k => simp [zPowerWord_natCast]
  | negSucc k => simp [zPowerWord_negSucc]

private lemma wordEval_replicate_zGenX (k : ℕ) :
    wordEval Group.intSymmetricGenSet (List.replicate k zGenX) =
      Multiplicative.ofAdd (k : ℤ) := by
  induction k with
  | zero => simp [wordEval_nil]
  | succ k ih =>
    rw [List.replicate_succ, wordEval_cons, ih, val_zGenX, ← ofAdd_add, Nat.cast_succ,
      add_comm 1 (k : ℤ)]

private lemma wordEval_replicate_zGenXInv (k : ℕ) :
    wordEval Group.intSymmetricGenSet (List.replicate k zGenXInv) =
      Multiplicative.ofAdd (-(k : ℤ)) := by
  induction k with
  | zero => simp [wordEval_nil]
  | succ k ih =>
    rw [List.replicate_succ, wordEval_cons, ih, val_zGenXInv, ← ofAdd_add]
    congr 1; push_cast; ring

@[simp] lemma wordEval_zPowerWord (n : ℤ) :
    wordEval Group.intSymmetricGenSet (zPowerWord n) = Multiplicative.ofAdd n := by
  cases n with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast, zPowerWord_natCast] using wordEval_replicate_zGenX k
  | negSucc k =>
    rw [zPowerWord_negSucc, wordEval_replicate_zGenXInv, Int.negSucc_eq]
    simp

private lemma wordInv_replicate (a : Group.intSymmetricGenSet) (k : ℕ) :
    wordInv intSymmetricGenSet_inv_closed (List.replicate k a) =
      List.replicate k (invLetter intSymmetricGenSet_inv_closed a) := by
  rw [wordInv_def, List.map_replicate, List.reverse_replicate]

@[simp] lemma wordInv_zPowerWord (n : ℤ) :
    wordInv intSymmetricGenSet_inv_closed (zPowerWord n) = zPowerWord (-n) := by
  cases n with
  | ofNat k =>
    simpa [Int.ofNat_eq_natCast, zPowerWord_natCast, wordInv_replicate, invLetter_zGenX] using
      (zPowerWord_neg_natCast k).symm
  | negSucc k =>
    rw [zPowerWord_negSucc, wordInv_replicate, invLetter_zGenXInv, Int.neg_negSucc]
    exact (zPowerWord_natCast (k + 1)).symm

/-- Elementary loop word `x x⁻¹` over `Group.intSymmetricGenSet`. -/
def zLoopWord : List Group.intSymmetricGenSet := [zGenX, zGenXInv]

lemma zLoopWord_def : zLoopWord = [zGenX, zGenXInv] := by
  unfold zLoopWord; rfl

@[simp] lemma length_zLoopWord : zLoopWord.length = 2 := by
  unfold zLoopWord; rfl

@[simp] lemma wordEval_zLoopWord :
    wordEval Group.intSymmetricGenSet zLoopWord = 1 := by
  rw [zLoopWord_def, wordEval_cons, wordEval_cons, wordEval_nil, val_zGenX, val_zGenXInv,
    mul_one, ← ofAdd_add]
  simp

@[simp] lemma wordInv_zLoopWord :
    wordInv intSymmetricGenSet_inv_closed zLoopWord = zLoopWord := by
  rw [zLoopWord_def, wordInv_cons, wordInv_singleton, invLetter_zGenX, invLetter_zGenXInv]
  rfl

private lemma wordEval_replicate_zLoopWord (m : ℕ) :
    wordEval Group.intSymmetricGenSet (List.replicate m zLoopWord).flatten = 1 := by
  induction m with
  | zero => simp [wordEval_nil]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, wordEval_append, wordEval_zLoopWord, ih, one_mul]

private lemma length_replicate_zLoopWord (m : ℕ) :
    (List.replicate m zLoopWord).flatten.length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, length_zLoopWord, ih]
    omega

private lemma wordInv_replicate_zLoopWord (m : ℕ) :
    wordInv intSymmetricGenSet_inv_closed (List.replicate m zLoopWord).flatten =
      (List.replicate m zLoopWord).flatten := by
  induction m with
  | zero => simp [wordInv_nil]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, wordInv_append, ih, wordInv_zLoopWord]
    have hfl : (List.replicate m zLoopWord).flatten ++ zLoopWord =
        (List.replicate (m + 1) zLoopWord).flatten := by
      clear ih
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ihm,
          ← List.flatten_cons, ← List.replicate_succ]
    simpa [List.replicate_succ, List.flatten_cons] using hfl

/-- The base language `{x^n | n ∈ ℤ}` over `Group.intSymmetricGenSet`. -/
def zPowerLang : Language Group.intSymmetricGenSet :=
  {w | ∃ n : ℤ, w = zPowerWord n}

lemma zPowerLang_def :
    zPowerLang = {w | ∃ n : ℤ, w = zPowerWord n} := by
  unfold zPowerLang; rfl

@[simp] lemma mem_zPowerLang_iff (w : List Group.intSymmetricGenSet) :
    w ∈ zPowerLang ↔ ∃ n : ℤ, w = zPowerWord n := by
  unfold zPowerLang; rfl

/-- The counterexample language `L = {x^n | n ∈ ℤ} (x x⁻¹)*` over `Group.intSymmetricGenSet`. -/
def zLang : Language Group.intSymmetricGenSet :=
  zPowerLang * ({zLoopWord} : Language Group.intSymmetricGenSet)∗

lemma zLang_def :
    zLang = zPowerLang * ({zLoopWord} : Language Group.intSymmetricGenSet)∗ := by
  unfold zLang; rfl

private lemma mem_kstar_zLoopWord_iff (u : List Group.intSymmetricGenSet) :
    u ∈ ({zLoopWord} : Language Group.intSymmetricGenSet)∗ ↔
      ∃ m : ℕ, u = (List.replicate m zLoopWord).flatten := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, congrArg List.flatten ?_⟩
    exact List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ hL y hy⟩
  · rintro ⟨m, rfl⟩
    refine ⟨List.replicate m zLoopWord, rfl, fun y hy ↦ ?_⟩
    exact (List.mem_replicate.mp hy).2

lemma mem_zLang_iff (w : List Group.intSymmetricGenSet) :
    w ∈ zLang ↔ ∃ n : ℤ, ∃ m : ℕ, w = zPowerWord n ++ (List.replicate m zLoopWord).flatten := by
  rw [zLang_def, Language.mem_mul]
  constructor
  · rintro ⟨p, hp, u, hu, rfl⟩
    rcases (mem_zPowerLang_iff p).mp hp with ⟨n, rfl⟩
    rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
    exact ⟨n, m, rfl⟩
  · rintro ⟨n, m, rfl⟩
    exact ⟨zPowerWord n, (mem_zPowerLang_iff _).mpr ⟨n, rfl⟩,
      (List.replicate m zLoopWord).flatten, (mem_kstar_zLoopWord_iff _).mpr ⟨m, rfl⟩, rfl⟩

lemma zPowerWord_append_replicate_mem_zLang (n : ℤ) (m : ℕ) :
    zPowerWord n ++ (List.replicate m zLoopWord).flatten ∈ zLang :=
  (mem_zLang_iff _).mpr ⟨n, m, rfl⟩

lemma mem_langInv_zLang_iff (w : List Group.intSymmetricGenSet) :
    w ∈ langInv intSymmetricGenSet_inv_closed zLang ↔
      ∃ n : ℤ, ∃ m : ℕ, w = (List.replicate m zLoopWord).flatten ++ zPowerWord n := by
  rw [mem_langInv_iff, mem_zLang_iff]
  constructor
  · rintro ⟨n, m, hw⟩
    refine ⟨-n, m, ?_⟩
    have hw' := congrArg (wordInv intSymmetricGenSet_inv_closed) hw
    rw [wordInv_wordInv, wordInv_append, wordInv_replicate_zLoopWord, wordInv_zPowerWord] at hw'
    exact hw'
  · rintro ⟨n, m, rfl⟩
    refine ⟨-n, m, ?_⟩
    rw [wordInv_append, wordInv_replicate_zLoopWord, wordInv_zPowerWord]

/-- Surjectivity of `wordEval` restricted to `zLang`. -/
theorem zLang_surjective :
    ∀ g : Multiplicative ℤ, ∃ w ∈ zLang, wordEval Group.intSymmetricGenSet w = g := by
  intro g
  refine ⟨zPowerWord (Multiplicative.toAdd g), ?_, ?_⟩
  · simpa using zPowerWord_append_replicate_mem_zLang (Multiplicative.toAdd g) 0
  · simp

private def zStep (s : Fin 5) (a : Group.intSymmetricGenSet) : Set (Fin 5) :=
  match s with
  | 0 => if a = zGenX then {1, 3} else {2}
  | 1 => if a = zGenX then {1, 3} else ∅
  | 2 => if a = zGenX then {3} else {2}
  | 3 => if a = zGenX then ∅ else {4}
  | 4 => if a = zGenX then {3} else ∅

private def zNFA : NFA Group.intSymmetricGenSet (Fin 5) where
  step := zStep
  start := {0}
  accept := {0, 1, 2, 4}

private lemma mem_zNFA_evalFrom_replicate_zGenX (k : ℕ) :
    ∀ s ∈ ({0, 1} : Set (Fin 5)),
      1 ∈ zNFA.evalFrom {s} (List.replicate (k + 1) zGenX) := by
  induction k with
  | zero =>
    intro s hs
    simp only [zero_add, List.replicate_one, NFA.evalFrom_singleton, NFA.stepSet_singleton]
    rcases hs with rfl | rfl <;> simp [zNFA, zStep]
  | succ k ih =>
    intro s hs
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hpos : (1 : Fin 5) ∈ zNFA.step s zGenX := by
      rcases hs with rfl | rfl <;> simp [zNFA, zStep]
    exact NFA.mem_evalFrom_iff_exists.mpr ⟨1, hpos, ih 1 (by simp)⟩

private lemma mem_zNFA_evalFrom_replicate_zGenXInv (k : ℕ) :
    ∀ s ∈ ({0, 2} : Set (Fin 5)),
      2 ∈ zNFA.evalFrom {s} (List.replicate (k + 1) zGenXInv) := by
  induction k with
  | zero =>
    intro s hs
    simp only [zero_add, List.replicate_one, NFA.evalFrom_singleton, NFA.stepSet_singleton]
    rcases hs with rfl | rfl <;> simp [zNFA, zStep, zGenX_ne_zGenXInv.symm]
  | succ k ih =>
    intro s hs
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hneg : (2 : Fin 5) ∈ zNFA.step s zGenXInv := by
      rcases hs with rfl | rfl <;> simp [zNFA, zStep, zGenX_ne_zGenXInv.symm]
    exact NFA.mem_evalFrom_iff_exists.mpr ⟨2, hneg, ih 2 (by simp)⟩

private lemma zNFA_evalFrom_zPowerWord (n : ℤ) :
    ∃ s ∈ zNFA.accept, s ∈ zNFA.evalFrom zNFA.start (zPowerWord n) := by
  have hstart : zNFA.start = {0} := rfl
  rw [hstart]
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      exact ⟨0, by simp [zNFA], by simp [zPowerWord_zero, NFA.evalFrom_nil]⟩
    | succ k =>
      refine ⟨1, by simp [zNFA], ?_⟩
      rw [Int.ofNat_eq_natCast, zPowerWord_natCast]
      exact mem_zNFA_evalFrom_replicate_zGenX k 0 (by simp)
  | negSucc k =>
    refine ⟨2, by simp [zNFA], ?_⟩
    rw [zPowerWord_negSucc]
    exact mem_zNFA_evalFrom_replicate_zGenXInv k 0 (by simp)

private lemma zNFA_evalFrom_zLoopWord {s : Fin 5} (hs : s ∈ zNFA.accept) :
    (4 : Fin 5) ∈ zNFA.evalFrom {s} zLoopWord := by
  rw [zLoopWord_def, NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.evalFrom_singleton]
  have hhalf : (3 : Fin 5) ∈ zNFA.step s zGenX := by
    simp only [zNFA, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [zNFA, zStep]
  refine NFA.mem_stepSet.mpr ⟨3, hhalf, ?_⟩
  simp [zNFA, zStep, zGenX_ne_zGenXInv.symm]

private lemma zNFA_evalFrom_replicate_zLoopWord (m : ℕ) :
    ∀ {s : Fin 5}, s ∈ zNFA.accept →
      ∃ t ∈ zNFA.accept, t ∈ zNFA.evalFrom {s} (List.replicate m zLoopWord).flatten := by
  induction m with
  | zero =>
    intro s hs
    exact ⟨s, hs, by simp [NFA.evalFrom_nil]⟩
  | succ m ih =>
    intro s hs
    rw [List.replicate_succ, List.flatten_cons, NFA.evalFrom_append]
    have hdone : (4 : Fin 5) ∈ zNFA.evalFrom {s} zLoopWord := zNFA_evalFrom_zLoopWord hs
    obtain ⟨t, ht, hmem⟩ := ih (s := 4) (by simp [zNFA])
    exact ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨4, hdone, hmem⟩⟩

private lemma not_mem_acceptsFrom_empty (w : List Group.intSymmetricGenSet) :
    w ∉ zNFA.acceptsFrom ∅ := by
  rw [NFA.mem_acceptsFrom]
  rintro ⟨_, _, hs⟩
  rw [NFA.mem_evalFrom_iff_exists] at hs
  rcases hs with ⟨_, hmem, _⟩
  exact hmem

private lemma zNFA_acceptsFrom_states (w : List Group.intSymmetricGenSet) :
    (w ∈ zNFA.acceptsFrom {4} →
      w ∈ ({zLoopWord} : Language Group.intSymmetricGenSet)∗) ∧
    (w ∈ zNFA.acceptsFrom {3} →
      ∃ u ∈ ({zLoopWord} : Language Group.intSymmetricGenSet)∗, w = zGenXInv :: u) ∧
    (w ∈ zNFA.acceptsFrom {2} →
      ∃ k : ℕ, ∃ u ∈ ({zLoopWord} : Language Group.intSymmetricGenSet)∗,
        w = List.replicate k zGenXInv ++ u) ∧
    (w ∈ zNFA.acceptsFrom {1} →
      ∃ k : ℕ, ∃ u ∈ ({zLoopWord} : Language Group.intSymmetricGenSet)∗,
        w = List.replicate k zGenX ++ u) ∧
    (w ∈ zNFA.acceptsFrom {0} → w ∈ zLang) := by
  induction w with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact Language.nil_mem_kstar _
    · intro h; simp [NFA.nil_mem_acceptsFrom, zNFA] at h
    · intro _; exact ⟨0, [], Language.nil_mem_kstar _, rfl⟩
    · intro _; exact ⟨0, [], Language.nil_mem_kstar _, rfl⟩
    · intro _; exact zPowerWord_append_replicate_mem_zLang 0 0
  | cons a w ih =>
    rcases ih with ⟨ihDone, ihHalf, ihNeg, ihPos, _⟩
    rcases eq_zGenX_or_eq_zGenXInv a with rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        obtain ⟨u, hu, rfl⟩ := ihHalf (by simpa [zNFA, zStep] using h)
        rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
        exact (mem_kstar_zLoopWord_iff _).mpr
          ⟨m + 1, by simp [List.replicate_succ, zLoopWord_def]⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        exact absurd (by simpa [zNFA, zStep] using h) (not_mem_acceptsFrom_empty w)
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        obtain ⟨u, hu, rfl⟩ := ihHalf (by simpa [zNFA, zStep] using h)
        rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
        exact ⟨0, (List.replicate (m + 1) zLoopWord).flatten,
          (mem_kstar_zLoopWord_iff _).mpr ⟨m + 1, rfl⟩,
          by simp [List.replicate_succ, zLoopWord_def]⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        have hset : zNFA.step 1 zGenX = ({1} : Set (Fin 5)) ∪ {3} := by
          ext s
          simp only [zNFA, zStep, ↓reduceIte, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff]
        rw [hset, NFA.acceptsFrom_union, Language.mem_add] at h
        rcases h with hpos | hhalf
        · obtain ⟨k, u, hu, rfl⟩ := ihPos hpos
          exact ⟨k + 1, u, hu, by simp [List.replicate_succ]⟩
        · obtain ⟨u, hu, rfl⟩ := ihHalf hhalf
          rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
          exact ⟨0, (List.replicate (m + 1) zLoopWord).flatten,
            (mem_kstar_zLoopWord_iff _).mpr ⟨m + 1, rfl⟩,
            by simp [List.replicate_succ, zLoopWord_def]⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        have hset : zNFA.step 0 zGenX = ({1} : Set (Fin 5)) ∪ {3} := by
          ext s
          simp only [zNFA, zStep, ↓reduceIte, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff]
        rw [hset, NFA.acceptsFrom_union, Language.mem_add] at h
        rcases h with hpos | hhalf
        · obtain ⟨k, u, hu, rfl⟩ := ihPos hpos
          rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
          have hw : zGenX :: (List.replicate k zGenX ++ (List.replicate m zLoopWord).flatten) =
              zPowerWord (k + 1 : ℤ) ++ (List.replicate m zLoopWord).flatten := by
            rw [← Nat.cast_succ, zPowerWord_natCast, List.replicate_succ, List.cons_append]
          rw [hw]
          exact zPowerWord_append_replicate_mem_zLang _ _
        · obtain ⟨u, hu, rfl⟩ := ihHalf hhalf
          rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
          have hw : zGenX :: zGenXInv :: (List.replicate m zLoopWord).flatten =
              zPowerWord 0 ++ (List.replicate (m + 1) zLoopWord).flatten := by
            simp [zPowerWord_zero, List.replicate_succ, zLoopWord_def]
          rw [hw]
          exact zPowerWord_append_replicate_mem_zLang _ _
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        exact absurd (by simpa [zNFA, zStep, zGenX_ne_zGenXInv.symm] using h)
          (not_mem_acceptsFrom_empty w)
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        exact ⟨w, ihDone (by simpa [zNFA, zStep, zGenX_ne_zGenXInv.symm] using h), rfl⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        obtain ⟨k, u, hu, rfl⟩ := ihNeg (by simpa [zNFA, zStep, zGenX_ne_zGenXInv.symm] using h)
        exact ⟨k + 1, u, hu, by simp [List.replicate_succ]⟩
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        exact absurd (by simpa [zNFA, zStep, zGenX_ne_zGenXInv.symm] using h)
          (not_mem_acceptsFrom_empty w)
      · intro h
        rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton] at h
        obtain ⟨k, u, hu, rfl⟩ := ihNeg (by simpa [zNFA, zStep, zGenX_ne_zGenXInv.symm] using h)
        rcases (mem_kstar_zLoopWord_iff u).mp hu with ⟨m, rfl⟩
        have hw : zGenXInv :: (List.replicate k zGenXInv ++
            (List.replicate m zLoopWord).flatten) =
            zPowerWord (Int.negSucc k) ++ (List.replicate m zLoopWord).flatten := by
          rw [zPowerWord_negSucc, List.replicate_succ, List.cons_append]
        rw [hw]
        exact zPowerWord_append_replicate_mem_zLang _ _

private lemma zNFA_accepts_eq : zNFA.accepts = zLang := by
  ext w
  constructor
  · intro hw
    rw [NFA.accepts_eq_acceptsFrom_start] at hw
    exact (zNFA_acceptsFrom_states w).2.2.2.2 hw
  · intro hw
    rcases (mem_zLang_iff w).mp hw with ⟨n, m, rfl⟩
    rw [NFA.mem_accepts, NFA.evalFrom_append]
    obtain ⟨s, hs, hpow⟩ := zNFA_evalFrom_zPowerWord n
    obtain ⟨t, ht, hloop⟩ := zNFA_evalFrom_replicate_zLoopWord m hs
    exact ⟨t, ht, NFA.mem_evalFrom_iff_exists.mpr ⟨s, hpow, hloop⟩⟩

/-- Regularity of `zLang`. -/
theorem zLang_isRegular : zLang.IsRegular :=
  Language.isRegular_iff.mpr
    ⟨Set (Fin 5), inferInstance, zNFA.toDFA, by rw [NFA.toDFA_correct, zNFA_accepts_eq]⟩

end ZLanguageAndRegularity

section CayleyDistanceAndPaths

private lemma natAbs_sub_le_walk_length :
    ∀ {u v : Multiplicative ℤ} (w : (mulCayley Group.intSymmetricGenSet).Walk u v),
      (Multiplicative.toAdd u - Multiplicative.toAdd v).natAbs ≤ w.length
  | _, _, .nil => by simp
  | u, v, .cons (v := z) hadj w => by
    have ih := natAbs_sub_le_walk_length w
    rw [mulCayley_adj] at hadj
    have hstep : (Multiplicative.toAdd u - Multiplicative.toAdd z).natAbs = 1 := by
      rcases hadj.2 with hmem | hmem <;>
        rcases Group.mem_intSymmetricGenSet.mp hmem with h | h <;>
        have hadd := congrArg Multiplicative.toAdd h <;>
        simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at hadd <;>
        omega
    have htri : (Multiplicative.toAdd u - Multiplicative.toAdd v).natAbs ≤
        (Multiplicative.toAdd u - Multiplicative.toAdd z).natAbs +
          (Multiplicative.toAdd z - Multiplicative.toAdd v).natAbs := by
      simpa [sub_add_sub_cancel] using
        Int.natAbs_add_le (Multiplicative.toAdd u - Multiplicative.toAdd z)
          (Multiplicative.toAdd z - Multiplicative.toAdd v)
    simp only [Walk.length_cons]
    omega

/-- Exact graph distance in `mulCayley Group.intSymmetricGenSet`. -/
theorem mulCayley_intSymmetricGenSet_dist (p q : ℤ) :
    (mulCayley Group.intSymmetricGenSet).dist (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) =
      (p - q).natAbs := by
  apply le_antisymm
  · have hex : ∃ L : List (Multiplicative ℤ), L.length ≤ (p - q).natAbs ∧
        (∀ g ∈ L, g ∈ Group.intSymmetricGenSet ∨ g⁻¹ ∈ Group.intSymmetricGenSet) ∧
        L.prod = (Multiplicative.ofAdd p)⁻¹ * Multiplicative.ofAdd q := by
      refine ⟨(zPowerWord (q - p)).map Subtype.val, ?_, ?_, ?_⟩
      · rw [List.length_map, length_zPowerWord, ← Int.natAbs_neg (p - q), neg_sub]
      · intro g hg
        rcases List.mem_map.mp hg with ⟨a, _, rfl⟩
        exact Or.inl a.2
      · rw [← wordEval_def, wordEval_zPowerWord, ← ofAdd_neg, ← ofAdd_add]
        congr 1; omega
    obtain ⟨w, hw⟩ := (exists_walk_length_le_mulCayley_iff_mem Group.intSymmetricGenSet).mpr hex
    exact (SimpleGraph.dist_le w).trans hw
  · have hconn : (mulCayley Group.intSymmetricGenSet).Connected :=
      connected_mulCayley_of_subsemigroup_closure_eq_top
        subsemigroup_closure_intSymmetricGenSet_eq_top
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist
      (Multiplicative.ofAdd p) (Multiplicative.ofAdd q)
    have hle := natAbs_sub_le_walk_length w
    simpa [hw] using hle

private lemma natAbs_cast_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  cases n with
  | ofNat k =>
    simp [Int.ofNat_eq_natCast, abs_of_nonneg]
  | negSucc k =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]

private lemma oneComplexDist_vertexMap_ofAdd (p q : ℤ) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd p))
      ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd q)) =
      |(p : ℝ) - (q : ℝ)| := by
  rw [oneComplexDist_vertexMap, mulCayley_intSymmetricGenSet_dist, natAbs_cast_real]
  push_cast; rfl

private lemma oneComplexDist_cayleyPathFrom_singleton_left
    (g : Multiplicative ℤ) (a : Group.intSymmetricGenSet) (r : ℝ) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPathFrom Group.intSymmetricGenSet g [a] r)
      ((mulCayley Group.intSymmetricGenSet).vertexMap g) ≤ 1 := by
  by_cases hr0 : r ≤ 0
  · rw [cayleyPathFrom_le_zero _ _ _ hr0, oneComplexDist_self]
    exact zero_le_one
  · have hr0' : 0 ≤ r := (lt_of_not_ge hr0).le
    by_cases hr1 : 1 ≤ r
    · rw [cayleyPathFrom_length_le _ _ _ (by simpa using hr1), wordEval_singleton,
        ← ofAdd_toAdd g, ← ofAdd_toAdd a.1, ← ofAdd_add, oneComplexDist_vertexMap_ofAdd]
      rcases eq_zGenX_or_eq_zGenXInv a with rfl | rfl <;> simp
    · have hr1' : r ≤ 1 := (lt_of_not_ge hr1).le
      have hlip := cayleyPathFrom_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
        g [a] r 0
      rw [cayleyPathFrom_zero, sub_zero, abs_of_nonneg hr0'] at hlip
      exact hlip.trans hr1'

private lemma oneComplexDist_cayleyPathFrom_singleton_right
    (g : Multiplicative ℤ) (a : Group.intSymmetricGenSet) (r : ℝ) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPathFrom Group.intSymmetricGenSet g [a] r)
      ((mulCayley Group.intSymmetricGenSet).vertexMap (g * a.1)) ≤ 1 := by
  by_cases hr0 : r ≤ 0
  · rw [cayleyPathFrom_le_zero _ _ _ hr0, ← ofAdd_toAdd g, ← ofAdd_toAdd a.1, ← ofAdd_add,
      oneComplexDist_vertexMap_ofAdd]
    rcases eq_zGenX_or_eq_zGenXInv a with rfl | rfl <;> simp
  · have hr0' : 0 ≤ r := (lt_of_not_ge hr0).le
    by_cases hr1 : 1 ≤ r
    · rw [cayleyPathFrom_length_le _ _ _ (by simpa using hr1), wordEval_singleton,
        oneComplexDist_self]
      exact zero_le_one
    · have hr1' : r ≤ 1 := (lt_of_not_ge hr1).le
      have hlip := cayleyPathFrom_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
        g [a] r 1
      have h1 := cayleyPathFrom_length Group.intSymmetricGenSet g [a]
      simp only [List.length_singleton, Nat.cast_one] at h1
      rw [h1, wordEval_singleton, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr1')] at hlip
      linarith

private lemma oneComplexDist_cayleyPathFrom_zLoop_base (n : ℤ) (m : ℕ) (r : ℝ) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPathFrom Group.intSymmetricGenSet (Multiplicative.ofAdd n)
        (List.replicate m zLoopWord).flatten r)
      ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n)) ≤ 1 := by
  induction m generalizing r with
  | zero => simp [cayleyPathFrom_nil]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hr2 : r ≤ 2
    · rw [cayleyPathFrom_append_of_le _ _ zLoopWord _ (by simpa using hr2)]
      have hzloop : zLoopWord = [zGenX] ++ [zGenXInv] := rfl
      rw [hzloop]
      by_cases hr1 : r ≤ 1
      · rw [cayleyPathFrom_append_of_le _ _ [zGenX] [zGenXInv] (by simpa using hr1)]
        exact oneComplexDist_cayleyPathFrom_singleton_left _ zGenX r
      · have hr1' : 1 ≤ r := (lt_of_not_ge hr1).le
        rw [cayleyPathFrom_append_of_ge _ _ [zGenX] [zGenXInv] (by simpa using hr1'),
          wordEval_singleton, val_zGenX, List.length_singleton, Nat.cast_one]
        have hright := oneComplexDist_cayleyPathFrom_singleton_right
          (Multiplicative.ofAdd n * Multiplicative.ofAdd 1) zGenXInv (r - 1)
        have hid : (Multiplicative.ofAdd n * Multiplicative.ofAdd 1) * zGenXInv.1 =
            Multiplicative.ofAdd n := by
          rw [val_zGenXInv, mul_assoc, ← ofAdd_add]
          simp
        simpa [hid] using hright
    · have hr2' : 2 ≤ r := (lt_of_not_ge hr2).le
      rw [cayleyPathFrom_append_of_ge _ _ zLoopWord _ (by simpa using hr2'),
        wordEval_zLoopWord, mul_one, length_zLoopWord]
      exact ih (r - 2)

private lemma zLang_cayleyPath_dist_base (n : ℤ) (m : ℕ) (t : ℝ) (ht : (n.natAbs : ℝ) ≤ t) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet
        (zPowerWord n ++ (List.replicate m zLoopWord).flatten) t)
      ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n)) ≤ 1 := by
  rw [cayleyPath_append_of_ge _ _ _ (by rw [length_zPowerWord]; exact ht),
    wordEval_zPowerWord, length_zPowerWord]
  exact oneComplexDist_cayleyPathFrom_zLoop_base n m (t - n.natAbs)

private lemma zPowerWord_prefix_eq_of_le {n₁ n₂ : ℤ} (hsign : 0 ≤ n₁ * n₂)
    (hle : n₁.natAbs ≤ n₂.natAbs) :
    ∃ r : List Group.intSymmetricGenSet, zPowerWord n₂ = zPowerWord n₁ ++ r := by
  cases n₁ with
  | ofNat k₁ =>
    cases n₂ with
    | ofNat k₂ =>
      have hk : k₁ ≤ k₂ := by simpa using hle
      refine ⟨List.replicate (k₂ - k₁) zGenX, ?_⟩
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, zPowerWord_natCast, zPowerWord_natCast,
        ← List.replicate_add, Nat.add_sub_of_le hk]
    | negSucc k₂ =>
      cases k₁ with
      | zero => exact ⟨zPowerWord (Int.negSucc k₂), by simp [zPowerWord_zero]⟩
      | succ k₁ =>
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq] at hsign
        have hk1 : (0 : ℤ) < (k₁ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k₁
        have hk2 : (0 : ℤ) < (k₂ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k₂
        have hlt : ((k₁ + 1 : ℕ) : ℤ) * -((k₂ + 1 : ℕ) : ℤ) < 0 := by nlinarith
        have hle' : (0 : ℤ) ≤ ((k₁ + 1 : ℕ) : ℤ) * -((k₂ + 1 : ℕ) : ℤ) := by
          push_cast at hsign ⊢; exact hsign
        exact absurd hle' (not_le_of_gt hlt)
  | negSucc k₁ =>
    cases n₂ with
    | ofNat k₂ =>
      rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at hsign
      rcases Nat.eq_zero_or_pos k₂ with rfl | hk2
      · simp at hle
      · have hk1 : (0 : ℤ) < (k₁ + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k₁
        have hk2' : (0 : ℤ) < (k₂ : ℕ) := by exact_mod_cast hk2
        have hlt : -((k₁ + 1 : ℕ) : ℤ) * (k₂ : ℤ) < 0 := by nlinarith
        have hle' : (0 : ℤ) ≤ -((k₁ + 1 : ℕ) : ℤ) * (k₂ : ℤ) := by
          push_cast at hsign ⊢; exact hsign
        exact absurd hle' (not_le_of_gt hlt)
    | negSucc k₂ =>
      have hk : k₁ + 1 ≤ k₂ + 1 := by simpa using hle
      refine ⟨List.replicate (k₂ - k₁) zGenXInv, ?_⟩
      rw [zPowerWord_negSucc, zPowerWord_negSucc, ← List.replicate_add]
      congr 1; omega

private lemma cayleyPath_zPowerWord_eq_of_le {n₁ n₂ : ℤ} (hsign : 0 ≤ n₁ * n₂)
    (hle : n₁.natAbs ≤ n₂.natAbs) {t : ℝ} (ht : t ≤ (n₁.natAbs : ℝ)) :
    cayleyPath Group.intSymmetricGenSet (zPowerWord n₂) t =
      cayleyPath Group.intSymmetricGenSet (zPowerWord n₁) t := by
  obtain ⟨r, hr⟩ := zPowerWord_prefix_eq_of_le hsign hle
  rw [hr, cayleyPath_append_of_le _ _ _ (by rw [length_zPowerWord]; exact ht)]

private lemma optInt_cases (a : Option Group.intSymmetricGenSet) :
    wordEval Group.intSymmetricGenSet a.toList = Multiplicative.ofAdd 0 ∨
    wordEval Group.intSymmetricGenSet a.toList = Multiplicative.ofAdd 1 ∨
    wordEval Group.intSymmetricGenSet a.toList = Multiplicative.ofAdd (-1) := by
  cases a with
  | none => left; simp [wordEval_nil]
  | some x =>
    rcases eq_zGenX_or_eq_zGenXInv x with rfl | rfl
    · right; left; simp
    · right; right; simp

private lemma oneComplexDist_zLang_mixed {d : ℕ} {n₁ n₂ : ℤ}
    (hdiff : (n₁ - n₂).natAbs ≤ d) (m₁ m₂ : ℕ) {t : ℝ}
    (ht1 : (n₁.natAbs : ℝ) ≤ t) (ht2 : t ≤ (n₂.natAbs : ℝ)) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet
        (zPowerWord n₁ ++ (List.replicate m₁ zLoopWord).flatten) t)
      (cayleyPath Group.intSymmetricGenSet
        (zPowerWord n₂ ++ (List.replicate m₂ zLoopWord).flatten) t) ≤ (d : ℝ) + 1 := by
  have hconn := connected_mulCayley_of_subsemigroup_closure_eq_top
    subsemigroup_closure_intSymmetricGenSet_eq_top
  set w₁ := zPowerWord n₁ ++ (List.replicate m₁ zLoopWord).flatten
  set w₂ := zPowerWord n₂ ++ (List.replicate m₂ zLoopWord).flatten
  have d1 := zLang_cayleyPath_dist_base n₁ m₁ t ht1
  have hle : n₁.natAbs ≤ n₂.natAbs := by
    have : (n₁.natAbs : ℝ) ≤ (n₂.natAbs : ℝ) := ht1.trans ht2
    exact_mod_cast this
  have ht0 : 0 ≤ t := (Nat.cast_nonneg n₁.natAbs).trans ht1
  have d2 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet w₂ t)
      ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁)) ≤ d := by
    by_cases hsign : 0 ≤ n₁ * n₂
    · have hsub_nat : n₂.natAbs - n₁.natAbs ≤ d := by
        have h1 : n₂.natAbs - n₁.natAbs ≤ (n₁ - n₂).natAbs := by
          rcases le_or_gt 0 n₁ with hn1 | hn1 <;> rcases le_or_gt 0 n₂ with hn2 | hn2
          · omega
          · rcases eq_or_lt_of_le hn1 with rfl | hn1'
            · simp
            · have : n₁ * n₂ < 0 := mul_neg_of_pos_of_neg hn1' hn2; omega
          · rcases eq_or_lt_of_le hn2 with rfl | hn2'
            · simp
            · have : n₁ * n₂ < 0 := mul_neg_of_neg_of_pos hn1 hn2'; omega
          · omega
        omega
      have hc_n1 : cayleyPath Group.intSymmetricGenSet w₂ (n₁.natAbs : ℝ) =
          (mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁) := by
        rw [cayleyPath_append_of_le _ _ _ (by rw [length_zPowerWord]; exact_mod_cast hle),
          cayleyPath_zPowerWord_eq_of_le hsign hle le_rfl]
        simpa [length_zPowerWord] using cayleyPath_length _ (zPowerWord n₁)
      rw [← hc_n1]
      have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
        w₂ t (n₁.natAbs : ℝ)
      rw [abs_of_nonneg (sub_nonneg.mpr ht1)] at hlip
      have hd : (n₂.natAbs : ℝ) - (n₁.natAbs : ℝ) ≤ (d : ℝ) := by
        have : ((n₂.natAbs - n₁.natAbs : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsub_nat
        rwa [Nat.cast_sub hle] at this
      linarith
    · have hneg : n₁ * n₂ < 0 := lt_of_not_ge hsign
      have hsum : n₁.natAbs + n₂.natAbs ≤ d := by
        have heq : (n₁ - n₂).natAbs = n₁.natAbs + n₂.natAbs := by
          rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        omega
      have h1 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
          (cayleyPath Group.intSymmetricGenSet w₂ t)
          ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ t := by
        have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top w₂ t 0
        rwa [cayleyPath_zero, sub_zero, abs_of_nonneg ht0] at hlip
      have h2 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
          ((mulCayley Group.intSymmetricGenSet).vertexMap 1)
          ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁)) =
          (n₁.natAbs : ℝ) := by
        change oneComplexDist _
          ((mulCayley _).vertexMap (Multiplicative.ofAdd 0))
          ((mulCayley _).vertexMap (Multiplicative.ofAdd n₁)) = _
        rw [oneComplexDist_vertexMap_ofAdd, Int.cast_zero, zero_sub, abs_neg, natAbs_cast_real]
      have htri := oneComplexDist_triangle _ hconn
        (cayleyPath Group.intSymmetricGenSet w₂ t)
        ((mulCayley Group.intSymmetricGenSet).vertexMap 1)
        ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁))
      have hd : (n₁.natAbs : ℝ) + (n₂.natAbs : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsum
      linarith
  rw [oneComplexDist_comm (x := cayleyPath _ w₂ t)] at d2
  have htri := oneComplexDist_triangle _ hconn
    (cayleyPath Group.intSymmetricGenSet w₁ t)
    ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁))
    (cayleyPath Group.intSymmetricGenSet w₂ t)
  linarith

private lemma oneComplexDist_zLang_le (d : ℕ) (n₁ n₂ : ℤ) (m₁ m₂ : ℕ)
    (hdiff : (n₁ - n₂).natAbs ≤ d) (t : ℝ) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet
        (zPowerWord n₁ ++ (List.replicate m₁ zLoopWord).flatten) t)
      (cayleyPath Group.intSymmetricGenSet
        (zPowerWord n₂ ++ (List.replicate m₂ zLoopWord).flatten) t) ≤ (d : ℝ) + 2 := by
  have hconn := connected_mulCayley_of_subsemigroup_closure_eq_top
    subsemigroup_closure_intSymmetricGenSet_eq_top
  set w₁ := zPowerWord n₁ ++ (List.replicate m₁ zLoopWord).flatten
  set w₂ := zPowerWord n₂ ++ (List.replicate m₂ zLoopWord).flatten
  by_cases ht0 : t ≤ 0
  · rw [cayleyPath_le_zero _ _ ht0, cayleyPath_le_zero _ _ ht0, oneComplexDist_self]
    positivity
  · have ht0' : 0 ≤ t := (lt_of_not_ge ht0).le
    by_cases ht1 : (n₁.natAbs : ℝ) ≤ t
    · by_cases ht2 : (n₂.natAbs : ℝ) ≤ t
      · have d1 := zLang_cayleyPath_dist_base n₁ m₁ t ht1
        have d2 := zLang_cayleyPath_dist_base n₂ m₂ t ht2
        have hv : oneComplexDist (mulCayley Group.intSymmetricGenSet)
            ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁))
            ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₂)) ≤ d := by
          rw [oneComplexDist_vertexMap, mulCayley_intSymmetricGenSet_dist]
          exact_mod_cast hdiff
        rw [oneComplexDist_comm (x := cayleyPath _ w₂ t)] at d2
        have h1 := oneComplexDist_triangle _ hconn (cayleyPath _ w₁ t)
          ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁))
          (cayleyPath _ w₂ t)
        have h2 := oneComplexDist_triangle _ hconn
          ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₁))
          ((mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd n₂))
          (cayleyPath _ w₂ t)
        linarith
      · exact (oneComplexDist_zLang_mixed hdiff m₁ m₂ ht1 (lt_of_not_ge ht2).le).trans
          (by linarith)
    · have ht1' : t ≤ (n₁.natAbs : ℝ) := (lt_of_not_ge ht1).le
      by_cases ht2 : (n₂.natAbs : ℝ) ≤ t
      · rw [oneComplexDist_comm]
        have hdiff' : (n₂ - n₁).natAbs ≤ d := by
          rwa [← Int.natAbs_neg (n₁ - n₂), neg_sub] at hdiff
        exact (oneComplexDist_zLang_mixed hdiff' m₂ m₁ ht2 ht1').trans (by linarith)
      · have ht2' : t ≤ (n₂.natAbs : ℝ) := (lt_of_not_ge ht2).le
        by_cases hsign : 0 ≤ n₁ * n₂
        · rw [cayleyPath_append_of_le _ _ _ (by rw [length_zPowerWord]; exact ht1'),
            cayleyPath_append_of_le _ _ _ (by rw [length_zPowerWord]; exact ht2')]
          rcases le_total n₁.natAbs n₂.natAbs with hle | hle
          · rw [cayleyPath_zPowerWord_eq_of_le hsign hle ht1', oneComplexDist_self]
            positivity
          · have hsign' : 0 ≤ n₂ * n₁ := by rw [mul_comm]; exact hsign
            rw [cayleyPath_zPowerWord_eq_of_le hsign' hle ht2', oneComplexDist_self]
            positivity
        · have hneg : n₁ * n₂ < 0 := lt_of_not_ge hsign
          have hsum : n₁.natAbs + n₂.natAbs ≤ d := by
            have heq : (n₁ - n₂).natAbs = n₁.natAbs + n₂.natAbs := by
              rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            omega
          have d1 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
              (cayleyPath Group.intSymmetricGenSet w₁ t)
              ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ t := by
            have hlip :=
              cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top w₁ t 0
            rwa [cayleyPath_zero, sub_zero, abs_of_nonneg ht0'] at hlip
          have d2 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
              (cayleyPath Group.intSymmetricGenSet w₂ t)
              ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ t := by
            have hlip :=
              cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top w₂ t 0
            rwa [cayleyPath_zero, sub_zero, abs_of_nonneg ht0'] at hlip
          rw [oneComplexDist_comm (x := cayleyPath _ w₂ t)] at d2
          have htri := oneComplexDist_triangle _ hconn (cayleyPath _ w₁ t)
            ((mulCayley Group.intSymmetricGenSet).vertexMap 1) (cayleyPath _ w₂ t)
          have hd : (n₁.natAbs : ℝ) + (n₂.natAbs : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsum
          linarith

/-- `(Group.intSymmetricGenSet, zLang)` is an automatic structure. -/
theorem zLang_isAutomatic :
    IsAutomaticStructure Group.intSymmetricGenSet zLang := by
  rw [isAutomaticStructure_def]
  refine ⟨Group.intSymmetricGenSet_finite, subsemigroup_closure_intSymmetricGenSet_eq_top,
    zLang_isRegular, zLang_surjective, 4, ?_⟩
  intro w₁ hw₁ w₂ hw₂ a heval
  rcases (mem_zLang_iff w₁).mp hw₁ with ⟨n₁, m₁, rfl⟩
  rcases (mem_zLang_iff w₂).mp hw₂ with ⟨n₂, m₂, rfl⟩
  set u₁ := zPowerWord n₁ ++ (List.replicate m₁ zLoopWord).flatten
  set u₂ := zPowerWord n₂ ++ (List.replicate m₂ zLoopWord).flatten
  have hdiff : (n₁ - n₂).natAbs ≤ 1 := by
    have hev : Multiplicative.ofAdd n₁ * wordEval Group.intSymmetricGenSet a.toList =
        Multiplicative.ofAdd n₂ := by
      simpa [u₁, u₂, wordEval_append, wordEval_zPowerWord,
        wordEval_replicate_zLoopWord] using heval
    rcases optInt_cases a with h | h | h <;>
      · rw [h, ← ofAdd_add] at hev
        have := congrArg Multiplicative.toAdd hev
        simp only [toAdd_ofAdd] at this
        omega
  have hconn := connected_mulCayley_of_subsemigroup_closure_eq_top
    subsemigroup_closure_intSymmetricGenSet_eq_top
  refine uniformPathDist_le _ _ _ (fun t ↦ ?_)
  have ha := oneComplexDist_cayleyPath_append_option_le_one Group.intSymmetricGenSet u₁ a t
  rw [oneComplexDist_comm] at ha
  have hu := oneComplexDist_zLang_le 1 n₁ n₂ m₁ m₂ hdiff t
  have htri := oneComplexDist_triangle _ hconn
    (cayleyPath Group.intSymmetricGenSet (u₁ ++ a.toList) t)
    (cayleyPath Group.intSymmetricGenSet u₁ t)
    (cayleyPath Group.intSymmetricGenSet u₂ t)
  norm_num at hu
  linarith

end CayleyDistanceAndPaths

section NonBiautomaticAndTwoSided

/-- `(Group.intSymmetricGenSet, zLang)` is not a biautomatic structure. -/
theorem zLang_not_isBiautomatic :
    ¬ IsBiautomaticStructure Group.intSymmetricGenSet zLang := by
  rw [isBiautomaticStructure_iff intSymmetricGenSet_inv_closed]
  rintro ⟨_, hautoInv⟩
  rw [isAutomaticStructure_def] at hautoInv
  rcases hautoInv with ⟨_, _, _, _, k, hk⟩
  let n : ℕ := Nat.floor (max k 0) + 2
  let w₁ : List Group.intSymmetricGenSet :=
    (List.replicate n zLoopWord).flatten ++ List.replicate n zGenX
  let w₂ : List Group.intSymmetricGenSet := List.replicate n zGenX
  have hw₁ : w₁ ∈ langInv intSymmetricGenSet_inv_closed zLang :=
    (mem_langInv_zLang_iff w₁).mpr ⟨(n : ℤ), n, by simp [w₁, zPowerWord_natCast]⟩
  have hw₂ : w₂ ∈ langInv intSymmetricGenSet_inv_closed zLang :=
    (mem_langInv_zLang_iff w₂).mpr ⟨(n : ℤ), 0, by simp [w₂, zPowerWord_natCast]⟩
  have heval : wordEval Group.intSymmetricGenSet (w₁ ++ (none : Option _).toList) =
      wordEval Group.intSymmetricGenSet w₂ := by
    simp [w₁, w₂, wordEval_append, wordEval_replicate_zLoopWord]
  have hle := hk w₁ hw₁ w₂ hw₂ none heval
  let t : ℕ := 2 * n - 1
  have hpoint := (oneComplexDist_cayleyPath_le_uniformPathDist
    Group.intSymmetricGenSet (w₁ ++ (none : Option _).toList) w₂ (t : ℝ)).trans hle
  have hn2 : 2 ≤ n := by simp [n]
  have htake : w₁.take t = (List.replicate (n - 1) zLoopWord).flatten ++ [zGenX] := by
    have hn_eq : n = (n - 1) + 1 := by omega
    have hflat : (List.replicate n zLoopWord).flatten =
        (List.replicate (n - 1) zLoopWord).flatten ++ [zGenX, zGenXInv] := by
      have happ : List.replicate n zLoopWord =
          List.replicate (n - 1) zLoopWord ++ [zLoopWord] := by
        conv_lhs => rw [hn_eq, List.replicate_add, List.replicate_one]
      rw [happ, List.flatten_append, List.flatten_singleton, zLoopWord_def]
    have hw1_decomp : w₁ =
        ((List.replicate (n - 1) zLoopWord).flatten ++ [zGenX]) ++
          (zGenXInv :: List.replicate n zGenX) := by
      simp only [w₁, hflat, List.append_assoc, List.cons_append, List.nil_append]
    have hlen : ((List.replicate (n - 1) zLoopWord).flatten ++ [zGenX]).length = t := by
      rw [List.length_append, length_replicate_zLoopWord, List.length_singleton]
      omega
    rw [hw1_decomp, List.take_left' hlen]
  have hp1 : cayleyPath Group.intSymmetricGenSet (w₁ ++ (none : Option _).toList) (t : ℝ) =
      (mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd 1) := by
    simp only [Option.toList_none, List.append_nil]
    have hc := cayleyPath_nat Group.intSymmetricGenSet w₁ t
    rw [hc, htake, wordEval_append, wordEval_replicate_zLoopWord, one_mul,
      wordEval_singleton, val_zGenX]
  have hp2 : cayleyPath Group.intSymmetricGenSet w₂ (t : ℝ) =
      (mulCayley Group.intSymmetricGenSet).vertexMap (Multiplicative.ofAdd (n : ℤ)) := by
    have hlen2 : (w₂.length : ℝ) ≤ (t : ℝ) := by
      have : w₂.length ≤ t := by simp [w₂, t]; omega
      exact_mod_cast this
    rw [cayleyPath_length_le _ w₂ hlen2]
    simp [w₂, wordEval_replicate_zGenX]
  rw [hp1, hp2, oneComplexDist_vertexMap_ofAdd] at hpoint
  push_cast at hpoint
  have hfloor : max k 0 < (Nat.floor (max k 0) : ℝ) + 1 := Nat.lt_floor_add_one (max k 0)
  have hnonneg : (0 : ℝ) ≤ max k 0 := le_max_right k 0
  have hn_real : (n : ℝ) = (Nat.floor (max k 0) : ℝ) + 2 := by
    simp [n, Nat.cast_add]
  have hk_le : k ≤ max k 0 := le_max_left k 0
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hpoint
  linarith

private lemma oneComplexDist_mapLeft_cayleyPathFrom_singleton_le_one
    (δ : Group.intSymmetricGenSet) (g : Multiplicative ℤ) (a : Group.intSymmetricGenSet)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      ((mulCayleyMulLeftIso Group.intSymmetricGenSet δ.1).mapOneComplex
        (cayleyPathFrom Group.intSymmetricGenSet g [a] r))
      (cayleyPathFrom Group.intSymmetricGenSet g [a] r) ≤ 1 := by
  have hconn := connected_mulCayley_of_subsemigroup_closure_eq_top
    subsemigroup_closure_intSymmetricGenSet_eq_top
  let φ := mulCayleyMulLeftIso Group.intSymmetricGenSet δ.1
  let p := cayleyPathFrom Group.intSymmetricGenSet g [a] r
  have hleft : oneComplexDist (mulCayley Group.intSymmetricGenSet) p
      ((mulCayley Group.intSymmetricGenSet).vertexMap g) ≤ r := by
    have hlip := cayleyPathFrom_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top g [a] r 0
    rwa [cayleyPathFrom_zero, sub_zero, abs_of_nonneg hr0] at hlip
  have hright : oneComplexDist (mulCayley Group.intSymmetricGenSet) p
      ((mulCayley Group.intSymmetricGenSet).vertexMap (g * a.1)) ≤ 1 - r := by
    have hlip := cayleyPathFrom_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top g [a] r 1
    have h1 := cayleyPathFrom_length Group.intSymmetricGenSet g [a]
    simp only [List.length_singleton, Nat.cast_one] at h1
    rwa [h1, wordEval_singleton, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr1)] at hlip
  by_cases hda : δ = a
  · subst hda
    have heqv : φ.mapOneComplex ((mulCayley Group.intSymmetricGenSet).vertexMap g) =
        (mulCayley Group.intSymmetricGenSet).vertexMap (g * δ.1) := by
      rw [Iso.mapOneComplex_vertexMap, mulCayleyMulLeftIso_apply, mul_comm]
    have d1 : oneComplexDist (mulCayley Group.intSymmetricGenSet) (φ.mapOneComplex p)
        (φ.mapOneComplex ((mulCayley Group.intSymmetricGenSet).vertexMap g)) ≤ r := by
      rwa [Iso.oneComplexDist_mapOneComplex]
    rw [heqv] at d1
    rw [oneComplexDist_comm (x := p)] at hright
    have htri := oneComplexDist_triangle _ hconn (φ.mapOneComplex p)
      ((mulCayley Group.intSymmetricGenSet).vertexMap (g * δ.1)) p
    linarith
  · have hinv : δ.1 * (g * a.1) = g := by
      rcases eq_zGenX_or_eq_zGenXInv δ with rfl | rfl <;>
        rcases eq_zGenX_or_eq_zGenXInv a with rfl | rfl
      · exact absurd rfl hda
      · rw [val_zGenX, val_zGenXInv, ← ofAdd_toAdd g, ← ofAdd_add, ← ofAdd_add]
        congr 1; omega
      · rw [val_zGenXInv, val_zGenX, ← ofAdd_toAdd g, ← ofAdd_add, ← ofAdd_add]
        congr 1; omega
      · exact absurd rfl hda
    have heqv : φ.mapOneComplex ((mulCayley Group.intSymmetricGenSet).vertexMap (g * a.1)) =
        (mulCayley Group.intSymmetricGenSet).vertexMap g := by
      rw [Iso.mapOneComplex_vertexMap, mulCayleyMulLeftIso_apply, hinv]
    have d1 : oneComplexDist (mulCayley Group.intSymmetricGenSet) (φ.mapOneComplex p)
        (φ.mapOneComplex ((mulCayley Group.intSymmetricGenSet).vertexMap (g * a.1))) ≤ 1 - r := by
      rwa [Iso.oneComplexDist_mapOneComplex]
    rw [heqv] at d1
    rw [oneComplexDist_comm (x := p)] at hleft
    have htri := oneComplexDist_triangle _ hconn (φ.mapOneComplex p)
      ((mulCayley Group.intSymmetricGenSet).vertexMap g) p
    linarith

private lemma oneComplexDist_mapLeft_cayleyPath_le_one
    (δ : Group.intSymmetricGenSet) (w : List Group.intSymmetricGenSet) (s : ℝ) :
    oneComplexDist (mulCayley Group.intSymmetricGenSet)
      ((mulCayleyMulLeftIso Group.intSymmetricGenSet δ.1).mapOneComplex
        (cayleyPath Group.intSymmetricGenSet w s))
      (cayleyPath Group.intSymmetricGenSet w s) ≤ 1 := by
  let φ := mulCayleyMulLeftIso Group.intSymmetricGenSet δ.1
  have hvertex : ∀ g : Multiplicative ℤ,
      oneComplexDist (mulCayley Group.intSymmetricGenSet)
        (φ.mapOneComplex ((mulCayley Group.intSymmetricGenSet).vertexMap g))
        ((mulCayley Group.intSymmetricGenSet).vertexMap g) ≤ 1 := by
    intro g
    rw [Iso.mapOneComplex_vertexMap, mulCayleyMulLeftIso_apply,
      ← ofAdd_toAdd δ.1, ← ofAdd_toAdd g, ← ofAdd_add, oneComplexDist_vertexMap_ofAdd]
    rcases eq_zGenX_or_eq_zGenXInv δ with rfl | rfl <;> simp
  by_cases hs0 : s ≤ 0
  · rw [cayleyPath_le_zero _ _ hs0]
    exact hvertex 1
  · have hs0' : 0 ≤ s := (lt_of_not_ge hs0).le
    by_cases hslen : (w.length : ℝ) ≤ s
    · rw [cayleyPath_length_le _ _ hslen]
      exact hvertex _
    · have hslen' : s < (w.length : ℝ) := lt_of_not_ge hslen
      let i : ℕ := Nat.floor s
      have hi_le : (i : ℝ) ≤ s := Nat.floor_le hs0'
      have hs_lt : s < (i : ℝ) + 1 := Nat.lt_floor_add_one s
      have hi_lt : i < w.length := by
        have : (i : ℝ) < (w.length : ℝ) := hi_le.trans_lt hslen'
        exact_mod_cast this
      have hdecomp : w = (w.take i ++ [w[i]]) ++ w.drop (i + 1) := by
        have hdrop : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
        rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
      have hlen_prefix : ((w.take i ++ [w[i]]).length : ℝ) = (i : ℝ) + 1 := by
        rw [List.length_append, List.length_take_of_le hi_lt.le, List.length_singleton,
          Nat.cast_add, Nat.cast_one]
      have hlen_take : ((w.take i).length : ℝ) = (i : ℝ) := by
        rw [List.length_take_of_le hi_lt.le]
      have hcp : cayleyPath Group.intSymmetricGenSet w s =
          cayleyPathFrom Group.intSymmetricGenSet
            (wordEval Group.intSymmetricGenSet (w.take i)) [w[i]] (s - i) := by
        conv_lhs => rw [hdecomp]
        rw [cayleyPath_append_of_le _ _ _ (by rw [hlen_prefix]; exact hs_lt.le)]
        rw [cayleyPath_append_of_ge _ _ _ (by rw [hlen_take]; exact hi_le), hlen_take]
      rw [hcp]
      exact oneComplexDist_mapLeft_cayleyPathFrom_singleton_le_one δ _ w[i] (s - i)
        (by linarith) (by linarith)

/-- `(Group.intSymmetricGenSet, zLang)` satisfies the two-sided fellow-traveler condition. -/
theorem zLang_twoSidedFellowTraveler :
    TwoSidedFellowTraveler Group.intSymmetricGenSet zLang := by
  rw [twoSidedFellowTraveler_def]
  refine ⟨7, fun w₁ hw₁ w₂ hw₂ a b heval ↦ ?_⟩
  rcases (mem_zLang_iff w₁).mp hw₁ with ⟨n₁, m₁, rfl⟩
  rcases (mem_zLang_iff w₂).mp hw₂ with ⟨n₂, m₂, rfl⟩
  set u₁ := zPowerWord n₁ ++ (List.replicate m₁ zLoopWord).flatten
  set u₂ := zPowerWord n₂ ++ (List.replicate m₂ zLoopWord).flatten
  have hdiff : (n₁ - n₂).natAbs ≤ 2 := by
    have hev : Multiplicative.ofAdd n₁ *
        (wordEval Group.intSymmetricGenSet a.toList *
          wordEval Group.intSymmetricGenSet b.toList) = Multiplicative.ofAdd n₂ := by
      have hev0 := heval
      rw [List.append_assoc, wordEval_append, wordEval_append] at hev0
      have hu1 : wordEval Group.intSymmetricGenSet u₁ = Multiplicative.ofAdd n₁ := by
        simp [u₁, wordEval_append, wordEval_zPowerWord, wordEval_replicate_zLoopWord]
      have hu2 : wordEval Group.intSymmetricGenSet u₂ = Multiplicative.ofAdd n₂ := by
        simp [u₂, wordEval_append, wordEval_zPowerWord, wordEval_replicate_zLoopWord]
      rw [hu1, hu2] at hev0
      simpa [mul_comm, mul_left_comm, mul_assoc] using hev0
    rcases optInt_cases a with ha | ha | ha <;>
      rcases optInt_cases b with hb | hb | hb <;>
      · rw [ha, hb, ← ofAdd_add, ← ofAdd_add] at hev
        have hadd := congrArg Multiplicative.toAdd hev
        simp only [toAdd_ofAdd] at hadd
        omega
  have hconn := connected_mulCayley_of_subsemigroup_closure_eq_top
    subsemigroup_closure_intSymmetricGenSet_eq_top
  refine uniformPathDist_le _ _ _ (fun t ↦ ?_)
  have hb_dist : oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet (a.toList ++ u₁ ++ b.toList) t)
      (cayleyPath Group.intSymmetricGenSet (a.toList ++ u₁) t) ≤ 1 := by
    rw [oneComplexDist_comm]
    exact oneComplexDist_cayleyPath_append_option_le_one Group.intSymmetricGenSet
      (a.toList ++ u₁) b t
  have ha_dist : oneComplexDist (mulCayley Group.intSymmetricGenSet)
      (cayleyPath Group.intSymmetricGenSet (a.toList ++ u₁) t)
      (cayleyPath Group.intSymmetricGenSet u₁ t) ≤ 2 := by
    cases a with
    | none => simp [oneComplexDist_self]
    | some δ =>
      simp only [Option.toList_some]
      by_cases ht0 : t ≤ 0
      · rw [cayleyPath_le_zero _ _ ht0, cayleyPath_le_zero _ _ ht0, oneComplexDist_self]
        norm_num
      · have ht0' : 0 ≤ t := (lt_of_not_ge ht0).le
        by_cases ht1 : t ≤ 1
        · have d1 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
              (cayleyPath Group.intSymmetricGenSet ([δ] ++ u₁) t)
              ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ 1 := by
            have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
              ([δ] ++ u₁) t 0
            rw [cayleyPath_zero, sub_zero, abs_of_nonneg ht0'] at hlip
            exact hlip.trans ht1
          have d2 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
              (cayleyPath Group.intSymmetricGenSet u₁ t)
              ((mulCayley Group.intSymmetricGenSet).vertexMap 1) ≤ 1 := by
            have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
              u₁ t 0
            rw [cayleyPath_zero, sub_zero, abs_of_nonneg ht0'] at hlip
            exact hlip.trans ht1
          rw [oneComplexDist_comm (x := cayleyPath _ u₁ t)] at d2
          exact (oneComplexDist_triangle _ hconn
            (cayleyPath Group.intSymmetricGenSet ([δ] ++ u₁) t)
            ((mulCayley Group.intSymmetricGenSet).vertexMap 1)
            (cayleyPath Group.intSymmetricGenSet u₁ t)).trans (by linarith)
        · have ht1' : 1 ≤ t := (lt_of_not_ge ht1).le
          have hc : cayleyPath Group.intSymmetricGenSet ([δ] ++ u₁) t =
              (mulCayleyMulLeftIso Group.intSymmetricGenSet δ.1).mapOneComplex
                (cayleyPath Group.intSymmetricGenSet u₁ (t - 1)) := by
            rw [cayleyPath_append_of_ge _ [δ] u₁ (by simpa using ht1'),
              wordEval_singleton, List.length_singleton, Nat.cast_one,
              cayleyPathFrom_eq_mapOneComplex]
          rw [hc]
          have d1 := oneComplexDist_mapLeft_cayleyPath_le_one δ u₁ (t - 1)
          have d2 : oneComplexDist (mulCayley Group.intSymmetricGenSet)
              (cayleyPath Group.intSymmetricGenSet u₁ (t - 1))
              (cayleyPath Group.intSymmetricGenSet u₁ t) ≤ 1 := by
            have hlip := cayleyPath_lipschitz subsemigroup_closure_intSymmetricGenSet_eq_top
              u₁ (t - 1) t
            simpa [show |(t - 1) - t| = (1 : ℝ) by norm_num] using hlip
          exact (oneComplexDist_triangle _ hconn _ _ _).trans (by linarith)
  have hu_dist := oneComplexDist_zLang_le 2 n₁ n₂ m₁ m₂ hdiff t
  norm_num at hu_dist
  have htri1 := oneComplexDist_triangle _ hconn
    (cayleyPath Group.intSymmetricGenSet (a.toList ++ u₁ ++ b.toList) t)
    (cayleyPath Group.intSymmetricGenSet (a.toList ++ u₁) t)
    (cayleyPath Group.intSymmetricGenSet u₂ t)
  have htri2 := oneComplexDist_triangle _ hconn
    (cayleyPath Group.intSymmetricGenSet (a.toList ++ u₁) t)
    (cayleyPath Group.intSymmetricGenSet u₁ t)
    (cayleyPath Group.intSymmetricGenSet u₂ t)
  linarith

end NonBiautomaticAndTwoSided

end Papers.arxiv_2105_07509

end
