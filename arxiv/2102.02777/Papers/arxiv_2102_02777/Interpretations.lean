module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Nth
import TauCeti.NumberTheory.PrimeCounting

/-!
# Interpretations, Dyck Language, Recursion Trees, and Prime Factorizations

Foundational definitions and structural lemmas for the formalization of Childress,
*Recursive Prime Factorizations: Dyck Words as Numbers* (`arXiv:2102.02777v4`), built over
canonical Mathlib and TauCeti carriers (`Language`, `DyckWord`, `ContextFreeGrammar`,
`Nat.factorization`, `padicValRat`, `Nat.nth Nat.Prime`, `Nat.primeCounting`).

## Main declarations

* `Interpretation`, `Interpretation.InterpretsAs`, `Interpretation.Represents`,
  `Interpretation.LangRepresents`, `Interpretation.IsMinimal`, `Interpretation.IsNumeralSystem`:
  abstract formal-language interpretations and numeral systems.
* `stdPrimePerm`, `permPrime`, `bigOPlus`: prime-number permutations and indexed string
  concatenation.
* `dyckLanguage`, `dyckCFG`, `dyckLanguage_isContextFree`: the Dyck language over `DyckStep`
  and its two-rule context-free grammar.
* `OrderedTree` (canonical), `IsTrivialTree`, `treeHeight`, `buildRecursionTree`,
  `DirectlyEntails`, `Entails`, `RecursionChain`: ordered recursion trees, entailment
  relations, and root-to-leaf chains.
* `maxPrimeCount`, `maxPermPrimeCount`, `ratMaxPrimeCount`, `greatestPrimeBase`,
  `prod_nthPrime_zpow_padicValRat`, `not_exists_prod_nthPrime_zpow_of_neg`,
  `eq_zero_of_prod_nthPrime_zpow_eq_one`: prime-index bounds, finite-product prime factorizations,
  and disproofs for `def:MostSignificantPrimeBase`.

## Source correspondence

* `RPFs.tex` Section 2.2 (`def:Interpretation`–`def:StandardPermutation`), Section 2.3
  (`def:Frown`, `def:BigOPlus`), Section 2.4 (`def:DyckLanguage`, `def:RecursionTree`,
  `def:EntailsAndDirectlyEntails`, `def:RecursionChain`), and Section 3.1–3.2
  (`def:PrimeFactorizationOfRationalNumber`, `def:MostSignificantPrimeBase`).

## Source notes

* `not_exists_prod_nthPrime_zpow_of_neg` refutes the omitted `|·|` in `def:MostSignificantPrimeBase`
  (`RPFs.tex` L1332); `eq_zero_of_prod_nthPrime_zpow_eq_one` justifies the `|s| = 1` base case
  explicitly added in `v4` (`RPFs.tex` L1330), and `greatestPrimeBase` implements the repaired
  `|q|` formulation on `ℚ \ {0}`.
-/

public section

namespace Papers.arxiv_2102_02777

open List

universe u v

/-! ### Interpretations and numeral systems -/

/-- An interpretation of a formal language `lang` over alphabet `α` as a target type `S` via a
surjective evaluation map `eval`. -/
@[ext]
structure Interpretation (α : Type u) (S : Type v) where
  /-- The underlying formal language `L ⊆ Σ*`. -/
  lang : Language α
  /-- The evaluation function `f : L → S`. -/
  eval : { w : List α // w ∈ lang } → S
  /-- Surjectivity ensuring every element of `S` has at least one representation in `lang`. -/
  surjective : Function.Surjective eval

namespace Interpretation

variable {α : Type u} {S : Type v}

/-- `I.InterpretsAs l s` holds when `I.eval l = s`. -/
def InterpretsAs (I : Interpretation α S) (l : { w : List α // w ∈ I.lang }) (s : S) : Prop :=
  I.eval l = s

theorem interpretsAs_def (I : Interpretation α S) (l : { w : List α // w ∈ I.lang }) (s : S) :
    I.InterpretsAs l s = (I.eval l = s) := by rfl

@[simp, grind =]
theorem interpretsAs_iff (I : Interpretation α S) (l : { w : List α // w ∈ I.lang }) (s : S) :
    I.InterpretsAs l s ↔ I.eval l = s := by rfl

/-- `I.Represents l s` holds when `l` represents `s` in `I`, i.e., `I.eval l = s`. -/
def Represents (I : Interpretation α S) (l : { w : List α // w ∈ I.lang }) (s : S) : Prop :=
  I.eval l = s

theorem represents_def (I : Interpretation α S) (l : { w : List α // w ∈ I.lang }) (s : S) :
    I.Represents l s = (I.eval l = s) := by rfl

@[simp, grind =]
theorem represents_iff (I : Interpretation α S) (l : { w : List α // w ∈ I.lang }) (s : S) :
    I.Represents l s ↔ I.eval l = s := by rfl

/-- `I.LangRepresents` asserts that the underlying language of `I` represents `S` via `I.eval`. -/
def LangRepresents (I : Interpretation α S) : Prop :=
  Function.Surjective I.eval

theorem langRepresents_def (I : Interpretation α S) :
    I.LangRepresents = Function.Surjective I.eval := by rfl

@[simp]
theorem langRepresents (I : Interpretation α S) : I.LangRepresents := I.surjective

/-- An interpretation `(L, S, f)` is minimal when its evaluation map `f` is bijective. -/
def IsMinimal (I : Interpretation α S) : Prop :=
  Function.Bijective I.eval

theorem isMinimal_def (I : Interpretation α S) :
    I.IsMinimal = Function.Bijective I.eval := by rfl

@[simp]
theorem isMinimal_iff (I : Interpretation α S) :
    I.IsMinimal ↔ Function.Bijective I.eval := by rfl

theorem isMinimal_iff_injective (I : Interpretation α S) :
    I.IsMinimal ↔ Function.Injective I.eval :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, I.surjective⟩⟩

/-- An interpretation `I` is a numeral system when its target type carries characteristic-zero
numerical arithmetic (`AddMonoidWithOne` and `CharZero`). -/
def IsNumeralSystem (_I : Interpretation α S) : Prop :=
  ∃ inst : AddMonoidWithOne S, @CharZero S inst

theorem isNumeralSystem_def (I : Interpretation α S) :
    I.IsNumeralSystem = ∃ inst : AddMonoidWithOne S, @CharZero S inst := by rfl

@[simp]
theorem isNumeralSystem_of_charZero [inst : AddMonoidWithOne S] [hcz : CharZero S]
    (I : Interpretation α S) : I.IsNumeralSystem :=
  ⟨inst, hcz⟩

end Interpretation

/-- A formal language `L` represents a target type `S` when there exists a surjective evaluation map
from `L` onto `S` (equivalently, an `Interpretation α S` with underlying language `L`). -/
def LanguageRepresents {α : Type u} (L : Language α) (S : Type v) : Prop :=
  ∃ f : { w : List α // w ∈ L } → S, Function.Surjective f

theorem languageRepresents_def {α : Type u} (L : Language α) (S : Type v) :
    LanguageRepresents L S = ∃ f : { w : List α // w ∈ L } → S, Function.Surjective f := by
  rfl

@[simp]
theorem languageRepresents_iff_nonempty_interpretation {α : Type u} (L : Language α) (S : Type v) :
    LanguageRepresents L S ↔ ∃ I : Interpretation α S, I.lang = L :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨⟨L, f, hf⟩, rfl⟩, fun ⟨I, hL⟩ ↦ hL ▸ ⟨I.eval, I.surjective⟩⟩

/-! ### Prime permutations and indexed string concatenation -/

/-- The standard (identity) permutation of the prime numbers. -/
def stdPrimePerm : Equiv.Perm {p : ℕ // Nat.Prime p} := Equiv.refl _

theorem stdPrimePerm_def : stdPrimePerm = Equiv.refl {p : ℕ // Nat.Prime p} := by rfl

@[simp]
theorem stdPrimePerm_apply (p : {p : ℕ // Nat.Prime p}) : stdPrimePerm p = p := by rfl

/-- The `(i + 1)`-th prime under permutation `σ` (0-indexed: `i = 0` corresponds to `σ(2)`). -/
noncomputable def permPrime (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (i : ℕ) : ℕ :=
  (σ ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩).1

theorem permPrime_def (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (i : ℕ) :
    permPrime σ i = (σ ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩).1 := by rfl

@[simp]
theorem permPrime_std (i : ℕ) : permPrime stdPrimePerm i = Nat.nth Nat.Prime i := by
  rw [permPrime_def, stdPrimePerm_apply]

/-- Every entry `permPrime σ i` of a prime-permuted sequence is prime. -/
theorem permPrime_prime (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (i : ℕ) :
    (permPrime σ i).Prime := by
  rw [permPrime_def]
  exact (σ ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩).2

/-- Every entry `permPrime σ i` of a prime-permuted sequence is at least `2`. -/
theorem two_le_permPrime (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (i : ℕ) :
    2 ≤ permPrime σ i :=
  (permPrime_prime σ i).two_le

/-- The prime-permuted sequence `permPrime σ` is injective. -/
theorem permPrime_injective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    Function.Injective (permPrime σ) := by
  intro i j hij
  rw [permPrime_def, permPrime_def] at hij
  have hsub : (⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩ : {p : ℕ // Nat.Prime p}) =
      ⟨Nat.nth Nat.Prime j, Nat.prime_nth_prime j⟩ :=
    σ.injective (Subtype.ext hij)
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val hsub)

/-- Every prime number appears in the prime-permuted sequence `permPrime σ`. -/
theorem permPrime_surjective (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) {p : ℕ} (hp : p.Prime) :
    ∃ i : ℕ, permPrime σ i = p := by
  obtain ⟨q, hq⟩ := σ.surjective ⟨p, hp⟩
  refine ⟨Nat.primeCounting' q.1, ?_⟩
  have hnth : Nat.nth Nat.Prime (Nat.primeCounting' q.1) = q.1 :=
    Nat.nth_count q.2
  have hsub : (⟨Nat.nth Nat.Prime (Nat.primeCounting' q.1),
      Nat.prime_nth_prime _⟩ : {p : ℕ // Nat.Prime p}) = q :=
    Subtype.ext hnth
  rw [permPrime_def, hsub, hq]

/-- Indexed string concatenation `⨁_{i = j}^k s i`, returning `[]` when `k < j`. -/
def bigOPlus {α : Type u} (j k : ℕ) (s : ℕ → List α) : List α :=
  if j ≤ k then ((List.range (k + 1 - j)).map (fun i ↦ s (j + i))).flatten else []

theorem bigOPlus_def {α : Type u} (j k : ℕ) (s : ℕ → List α) :
    bigOPlus j k s =
      if j ≤ k then ((List.range (k + 1 - j)).map (fun i ↦ s (j + i))).flatten else [] := by
  rfl

@[simp]
theorem bigOPlus_of_lt {α : Type u} {j k : ℕ} (h : k < j) (s : ℕ → List α) :
    bigOPlus j k s = [] := by
  simp [bigOPlus_def, Nat.not_le_of_lt h]

@[simp]
theorem bigOPlus_self {α : Type u} (j : ℕ) (s : ℕ → List α) :
    bigOPlus j j s = s j := by
  simp [bigOPlus_def]

theorem bigOPlus_succ_right {α : Type u} {j k : ℕ} (h : j ≤ k + 1) (s : ℕ → List α) :
    bigOPlus j (k + 1) s = bigOPlus j k s ++ s (k + 1) := by
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · have hle : j ≤ k := Nat.lt_succ_iff.mp hlt
    have hsub : k + 1 + 1 - j = (k + 1 - j) + 1 := by omega
    simp only [bigOPlus_def, hle, ite_true, h, hsub, List.range_succ, List.map_append,
      List.map_singleton, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    congr 2
    omega
  · subst heq
    simp

/-! ### The Dyck language and its context-free grammar -/

/-- The Dyck language `𝒟` over `DyckStep`, defined as the set of underlying lists of `DyckWord`. -/
def dyckLanguage : Language DyckStep :=
  Set.range DyckWord.toList

theorem dyckLanguage_def : dyckLanguage = Set.range DyckWord.toList := by rfl

@[simp]
theorem toList_mem_dyckLanguage (p : DyckWord) : p.toList ∈ dyckLanguage :=
  ⟨p, rfl⟩

/-- A word over `{U, D}` belongs to `dyckLanguage` iff every prefix has at least as many `U`s as
`D`s and the total counts of `U` and `D` are equal. -/
theorem mem_dyckLanguage_iff (w : List DyckStep) :
    w ∈ dyckLanguage ↔
      (∀ i : ℕ, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U) ∧
        w.count DyckStep.U = w.count DyckStep.D := by
  rw [dyckLanguage_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.count_D_le_count_U, p.count_U_eq_count_D⟩
  · rintro ⟨hpref, htot⟩
    exact ⟨⟨w, htot, hpref⟩, rfl⟩

private abbrev dyckCFGImpl : ContextFreeGrammar DyckStep where
  NT := Unit
  initial := ()
  rules :=
    { ⟨(), [.terminal DyckStep.U, .nonterminal (), .terminal DyckStep.D, .nonterminal ()]⟩,
      ⟨(), []⟩ }

/-- The canonical two-rule context-free grammar `S → U S D S | ε` generating `dyckLanguage`. -/
def dyckCFG : ContextFreeGrammar DyckStep := dyckCFGImpl

theorem dyckCFG_def :
    dyckCFG =
      { NT := Unit
        initial := ()
        rules :=
          { ⟨(), [.terminal DyckStep.U, .nonterminal (), .terminal DyckStep.D, .nonterminal ()]⟩,
            ⟨(), []⟩ } } := by rfl

private lemma dyckCFG_produces_nil :
    dyckCFGImpl.Produces [.nonterminal ()] [] := by
  refine ⟨⟨(), []⟩, ?_, ContextFreeRule.Rewrites.input_output⟩
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

private lemma dyckCFG_produces_step :
    dyckCFGImpl.Produces [.nonterminal ()]
      [.terminal DyckStep.U, .nonterminal (), .terminal DyckStep.D, .nonterminal ()] := by
  refine ⟨⟨(), [.terminal DyckStep.U, .nonterminal (),
      .terminal DyckStep.D, .nonterminal ()]⟩, ?_, ContextFreeRule.Rewrites.input_output⟩
  exact Finset.mem_insert_self _ _

private lemma dyckCFG_derives_of_dyckWord (p : DyckWord) :
    dyckCFGImpl.Derives [.nonterminal ()] (p.toList.map Symbol.terminal) := by
  by_cases hp : p = 0
  · subst hp
    have hnil : (0 : DyckWord).toList = [] := DyckWord.toList_eq_nil.mpr rfl
    rw [hnil, List.map_nil]
    exact dyckCFG_produces_nil.single
  · have hin := dyckCFG_derives_of_dyckWord p.insidePart
    have hout := dyckCFG_derives_of_dyckWord p.outsidePart
    have hdecomp : p.toList =
        DyckStep.U :: p.insidePart.toList ++ [DyckStep.D] ++ p.outsidePart.toList := by
      have h := congrArg DyckWord.toList (DyckWord.nest_insidePart_add_outsidePart hp)
      exact h.symm
    rw [hdecomp]
    have hstep : dyckCFGImpl.Derives [.nonterminal ()]
        ([.terminal DyckStep.U] ++ [.nonterminal ()] ++
          ([.terminal DyckStep.D] ++ [.nonterminal ()])) := by
      simpa using dyckCFG_produces_step.single
    have h1 : dyckCFGImpl.Derives
        ([.terminal DyckStep.U] ++ [.nonterminal ()] ++
          ([.terminal DyckStep.D] ++ [.nonterminal ()]))
        ([.terminal DyckStep.U] ++ (p.insidePart.toList.map Symbol.terminal) ++
          ([.terminal DyckStep.D] ++ [.nonterminal ()])) :=
      (hin.append_left [.terminal DyckStep.U]).append_right
        ([.terminal DyckStep.D] ++ [.nonterminal ()])
    have h2 : dyckCFGImpl.Derives
        ([.terminal DyckStep.U] ++ (p.insidePart.toList.map Symbol.terminal) ++
          ([.terminal DyckStep.D] ++ [.nonterminal ()]))
        ([.terminal DyckStep.U] ++ (p.insidePart.toList.map Symbol.terminal) ++
          ([.terminal DyckStep.D] ++ (p.outsidePart.toList.map Symbol.terminal))) :=
      (hout.append_left [.terminal DyckStep.D]).append_left
        ([.terminal DyckStep.U] ++ p.insidePart.toList.map Symbol.terminal)
    refine hstep.trans (h1.trans ?_)
    simpa [List.map_append, List.append_assoc] using h2
termination_by p.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt hp
  · exact DyckWord.semilength_outsidePart_lt hp

private lemma dyckSentential_mem_dyckLanguage :
    ∀ s : List (Symbol DyckStep Unit),
      dyckCFGImpl.Derives [.nonterminal ()] s →
      s.filterMap (fun sym ↦ match sym with | .terminal a => some a | .nonterminal _ => none) ∈
        dyckLanguage := by
  let extract : Symbol DyckStep Unit → Option DyckStep
    | .terminal a => some a
    | .nonterminal _ => none
  intro s hs
  induction hs with
  | refl =>
    exact ⟨0, rfl⟩
  | tail hprev hprod ih =>
    rcases hprod with ⟨r, hr, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
    have hsplit := ih
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hsplit ⊢
    rcases (mem_dyckLanguage_iff _).mp hsplit with ⟨hpref, htot⟩
    have hr' : r = ⟨(), [.terminal DyckStep.U, .nonterminal (),
          .terminal DyckStep.D, .nonterminal ()]⟩ ∨ r = ⟨(), []⟩ := by
      simpa [dyckCFGImpl] using hr
    rcases hr' with rfl | rfl
    · set P := p.filterMap extract
      set Q := q.filterMap extract
      have hPQ_pref : ∀ i, ((P ++ Q).take i).count DyckStep.D ≤
          ((P ++ Q).take i).count DyckStep.U := by
        intro i
        simpa [P, Q, extract] using hpref i
      have hPQ_tot : (P ++ Q).count DyckStep.U = (P ++ Q).count DyckStep.D := by
        simpa [P, Q, extract] using htot
      change P ++ [DyckStep.U, DyckStep.D] ++ Q ∈ dyckLanguage
      rw [mem_dyckLanguage_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hi : i ≤ P.length
        · rw [List.append_assoc, List.take_append_of_le_length hi]
          have h0 := hPQ_pref i
          rwa [List.take_append_of_le_length hi] at h0
        · by_cases hi1 : i = P.length + 1
          · subst hi1
            have h0 := hPQ_pref P.length
            rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl] at h0
            rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
              Nat.add_sub_cancel_left]
            have ht : ([DyckStep.U, DyckStep.D] ++ Q).take 1 = [DyckStep.U] := rfl
            rw [ht, List.count_append, List.count_append]
            simp
            omega
          · have hi2 : P.length + 2 ≤ i := by omega
            have h0 := hPQ_pref (i - 2)
            rw [List.take_append, List.take_of_length_le (by omega)] at h0
            rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
            have ht : ([DyckStep.U, DyckStep.D] ++ Q).take (i - P.length) =
                [DyckStep.U, DyckStep.D] ++ Q.take (i - P.length - 2) := by
              rw [List.take_append, List.take_of_length_le (by simp; omega)]
              congr 2
            rw [ht, List.count_append, List.count_append, List.count_append, List.count_append]
            rw [List.count_append, List.count_append] at h0
            have hsub : i - 2 - P.length = i - P.length - 2 := by omega
            rw [hsub] at h0
            simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
              beq_iff_eq, reduceCtorEq]
            omega
      · simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
          ↓reduceIte, beq_iff_eq, reduceCtorEq] at hPQ_tot ⊢
        omega
    · simpa [extract] using hsplit

/-- `dyckCFG` generates `dyckLanguage` exactly. -/
theorem dyckCFG_language_eq : dyckCFG.language = dyckLanguage := by
  change dyckCFGImpl.language = dyckLanguage
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
  · have hmem := dyckSentential_mem_dyckLanguage (w.map Symbol.terminal) h
    have hfm : (w.map Symbol.terminal).filterMap
        (fun sym : Symbol DyckStep Unit ↦
          match sym with | .terminal a => some a | .nonterminal _ => none) = w := by
      induction w with
      | nil => rfl
      | cons a w _ => simp
    rwa [hfm] at hmem
  · obtain ⟨p, rfl⟩ := hw
    exact dyckCFG_derives_of_dyckWord p

/-- The Dyck language `dyckLanguage` is context-free. -/
theorem dyckLanguage_isContextFree : dyckLanguage.IsContextFree :=
  ⟨dyckCFG, dyckCFG_language_eq⟩

/-! ### Ordered recursion trees, entailment, and recursion chains -/

/-- An ordered recursion tree is trivial when it consists solely of its root node. -/
def IsTrivialTree {α : Type u} (t : OrderedTree α) : Prop :=
  t.children = []

theorem isTrivialTree_def {α : Type u} (t : OrderedTree α) :
    IsTrivialTree t = (t.children = []) := by rfl

@[simp]
theorem isTrivialTree_iff {α : Type u} (t : OrderedTree α) :
    IsTrivialTree t ↔ t.children = [] := by rfl

/-- Height (maximum root-to-leaf node count) of an ordered tree. -/
def treeHeight {α : Type u} : OrderedTree α → ℕ
  | .node _ cs => 1 + (cs.map treeHeight).foldr max 0

private lemma treeHeight_lt_of_mem {α : Type u} {a : α} {c : OrderedTree α}
    {cs : List (OrderedTree α)} (hc : c ∈ cs) :
    treeHeight c < treeHeight (OrderedTree.node a cs) := by
  have hle : treeHeight c ≤ (cs.map treeHeight).foldr max 0 := by
    induction cs with
    | nil => simp at hc
    | cons d ds ih =>
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hds
      · simp
      · exact le_trans (ih hds) (le_max_right _ _)
  simp [treeHeight]
  omega

/-- Root-to-leaf paths in an ordered tree. -/
inductive RootToLeafPath {α : Type u} : OrderedTree α → List α → Prop
  | leaf (a : α) : RootToLeafPath (.node a []) [a]
  | step {a : α} {cs : List (OrderedTree α)} {c : OrderedTree α} {p : List α}
      (hc : c ∈ cs) (hp : RootToLeafPath c p) : RootToLeafPath (.node a cs) (a :: p)

/-- Every root-to-leaf path in a finite ordered tree is nonempty and has length bounded by
`treeHeight t`. -/
theorem rootToLeafPath_length_le_height {α : Type u} :
    ∀ {t : OrderedTree α} {p : List α}, RootToLeafPath t p → 1 ≤ p.length ∧ p.length ≤ treeHeight t
  | .node _ [], _, .leaf _ => by simp [treeHeight]
  | .node a cs, _, .step hc hp => by
    obtain ⟨h1, h2⟩ := rootToLeafPath_length_le_height hp
    have hlt := treeHeight_lt_of_mem (a := a) hc
    simp only [List.length_cons]
    omega

/-- The ordered recursion tree generated by a well-founded child-invocation function
`children : S → List S` starting from root `s : S`. -/
noncomputable def buildRecursionTree {S : Type u} (children : S → List S)
    (wf : WellFounded (fun y x ↦ y ∈ children x)) (s : S) : OrderedTree S :=
  wf.fix (C := fun _ ↦ OrderedTree S)
    (fun x rec ↦ .node x ((children x).attach.map fun y ↦ rec y.1 y.2)) s

theorem buildRecursionTree_eq {S : Type u} (children : S → List S)
    (wf : WellFounded (fun y x ↦ y ∈ children x)) (s : S) :
    buildRecursionTree children wf s =
      .node s ((children s).map (buildRecursionTree children wf)) := by
  change wf.fix (C := fun _ ↦ OrderedTree S)
      (fun x rec ↦ .node x ((children x).attach.map fun y ↦ rec y.1 y.2)) s =
    .node s ((children s).map (buildRecursionTree children wf))
  rw [WellFounded.fix_eq]
  congr 1
  exact List.attach_map_val

/-- `DirectlyEntails children a b` holds when evaluating at `a` directly invokes `b`. -/
def DirectlyEntails {S : Type u} (children : S → List S) (a b : S) : Prop :=
  b ∈ children a

theorem directlyEntails_def {S : Type u} (children : S → List S) (a b : S) :
    DirectlyEntails children a b = (b ∈ children a) := by rfl

@[simp]
theorem directlyEntails_iff {S : Type u} (children : S → List S) (a b : S) :
    DirectlyEntails children a b ↔ b ∈ children a := by rfl

/-- `Entails children a b` holds when `b` is a proper descendant of `a` in the call graph. -/
def Entails {S : Type u} (children : S → List S) (a b : S) : Prop :=
  Relation.TransGen (fun x y ↦ y ∈ children x) a b

theorem entails_def {S : Type u} (children : S → List S) (a b : S) :
    Entails children a b = Relation.TransGen (fun x y ↦ y ∈ children x) a b := by rfl

theorem entails_of_directlyEntails {S : Type u} {children : S → List S} {a b : S}
    (h : DirectlyEntails children a b) : Entails children a b :=
  Relation.TransGen.single h

/-- `RecursionChain children wf s p` means `p` is a root-to-leaf path in the recursion tree of
`s`. -/
def RecursionChain {S : Type u} (children : S → List S)
    (wf : WellFounded (fun y x ↦ y ∈ children x)) (s : S) (p : List S) : Prop :=
  RootToLeafPath (buildRecursionTree children wf s) p

theorem recursionChain_def {S : Type u} (children : S → List S)
    (wf : WellFounded (fun y x ↦ y ∈ children x)) (s : S) (p : List S) :
    RecursionChain children wf s p = RootToLeafPath (buildRecursionTree children wf s) p := by
  rfl

/-- Every recursion chain in a well-founded recursion tree has positive length bounded by the tree
height. -/
theorem recursionChain_finite_length {S : Type u} (children : S → List S)
    (wf : WellFounded (fun y x ↦ y ∈ children x)) (s : S) {p : List S}
    (hp : RecursionChain children wf s p) :
    1 ≤ p.length ∧ p.length ≤ treeHeight (buildRecursionTree children wf s) :=
  rootToLeafPath_length_le_height (by rwa [← recursionChain_def])

/-! ### Prime-index bounds and rational prime factorizations -/

/-- The greatest 1-based prime index dividing `n` (i.e., `Nat.primeCounting p` for the greatest
prime factor `p` of `n`), returning `0` when `n ≤ 1`. -/
def maxPrimeCount (n : ℕ) : ℕ :=
  n.primeFactors.sup Nat.primeCounting

theorem maxPrimeCount_def (n : ℕ) :
    maxPrimeCount n = n.primeFactors.sup Nat.primeCounting := by rfl

@[simp] theorem maxPrimeCount_zero : maxPrimeCount 0 = 0 := by simp [maxPrimeCount_def]
@[simp] theorem maxPrimeCount_one : maxPrimeCount 1 = 0 := by simp [maxPrimeCount_def]

/-- Every natural number `n > 1` has `0 < maxPrimeCount n`. -/
theorem maxPrimeCount_pos_of_one_lt {n : ℕ} (hn : 1 < n) : 0 < maxPrimeCount n := by
  rw [maxPrimeCount_def]
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [h, Finset.prod_empty] at this
    omega
  obtain ⟨p, hp⟩ := hne
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpc : 0 < Nat.primeCounting p := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Nat.primeCounting_eq_zero_iff]
    exact Nat.not_le_of_lt hp_prime.one_lt
  exact lt_of_lt_of_le hpc (Finset.le_sup hp)

/-- Every prime factor `p` of `n` has 0-based prime index strictly below `maxPrimeCount n`. -/
theorem mem_primeFactors_lt_maxPrimeCount {n p : ℕ} (hp : p ∈ n.primeFactors) :
    Nat.primeCounting' p < maxPrimeCount n := by
  rw [maxPrimeCount_def]
  have hle : Nat.primeCounting p ≤ n.primeFactors.sup Nat.primeCounting := Finset.le_sup hp
  have hlt : Nat.primeCounting' p < Nat.primeCounting p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [← Nat.nth_count hpp, Nat.primeCounting_nth_prime, Nat.primeCounting'_nth_eq]
    exact Nat.lt_succ_self _
  exact lt_of_lt_of_le hlt hle

/-- Primes at 0-based index `i ≥ maxPrimeCount n` have multiplicity `0` in `n`. -/
theorem factorization_eq_zero_of_maxPrimeCount_le {n i : ℕ} (hi : maxPrimeCount n ≤ i) :
    n.factorization (Nat.nth Nat.Prime i) = 0 := by
  rw [maxPrimeCount_def] at hi
  rw [Nat.factorization_eq_zero_iff]
  right
  by_cases hn : n = 0
  · exact Or.inr hn
  · left
    intro hdvd
    have hmem : Nat.nth Nat.Prime i ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime i, hdvd, hn⟩
    have hle := Finset.le_sup (f := Nat.primeCounting) hmem
    rw [Nat.primeCounting_nth_prime] at hle
    omega

/-- For `n > 1`, the `(maxPrimeCount n - 1)`-th prime has nonzero multiplicity in `n`. -/
theorem last_prime_factorization_ne_zero {n : ℕ} (hn : 1 < n) :
    n.factorization (Nat.nth Nat.Prime (maxPrimeCount n - 1)) ≠ 0 := by
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [h, Finset.prod_empty] at this
    omega
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hne Nat.primeCounting
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpc : Nat.primeCounting p = maxPrimeCount n := by
    rw [maxPrimeCount_def, hpmax]
  have hcount : Nat.count Nat.Prime p + 1 = maxPrimeCount n := by
    have h1 := hpc
    rw [← Nat.nth_count hpp, Nat.primeCounting_nth_prime] at h1
    exact h1
  have hidx : Nat.nth Nat.Prime (maxPrimeCount n - 1) = p := by
    have hsub : maxPrimeCount n - 1 = Nat.count Nat.Prime p := by omega
    rw [hsub, Nat.nth_count hpp]
  rw [hidx]
  exact (hpp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne'

/-- Padded consecutive-prime product identity `∏_{i < maxPrimeCount n} p_i^{v_{p_i}(n)} = n` for
nonzero `n : ℕ`. -/
theorem prod_nthPrime_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    (∏ i ∈ Finset.range (maxPrimeCount n),
      (Nat.nth Nat.Prime i) ^ (n.factorization (Nat.nth Nat.Prime i))) = n := by
  have hsub : n.primeFactors ⊆
      (Finset.range (maxPrimeCount n)).image (Nat.nth Nat.Prime) := by
    intro p hp
    rw [Finset.mem_image]
    refine ⟨Nat.primeCounting' p, Finset.mem_range.mpr (mem_primeFactors_lt_maxPrimeCount hp), ?_⟩
    exact Nat.nth_count (Nat.prime_of_mem_primeFactors hp)
  have hinj : Set.InjOn (Nat.nth Nat.Prime) (Finset.range (maxPrimeCount n) : Set ℕ) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.injOn
  have hpi :
      (∏ i ∈ Finset.range (maxPrimeCount n),
        (Nat.nth Nat.Prime i) ^ (n.factorization (Nat.nth Nat.Prime i))) =
      ∏ p ∈ (Finset.range (maxPrimeCount n)).image (Nat.nth Nat.Prime),
        p ^ (n.factorization p) :=
    (Finset.prod_image (f := fun p ↦ p ^ n.factorization p)
      (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
  rw [hpi]
  symm
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ (Finset.range (maxPrimeCount n)).image (Nat.nth Nat.Prime),
          p ^ n.factorization p := by
        refine Finset.prod_subset hsub ?_
        intro p _ hpnot
        have hfz : n.factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          by_cases hpp : p.Prime
          · right; left; intro hd; exact hpnot (Nat.mem_primeFactors.mpr ⟨hpp, hd, hn⟩)
          · left; exact hpp
        rw [hfz, pow_zero]

/-- The greatest 1-based prime index dividing `n` under prime permutation `σ`, returning `0`
when `n ≤ 1`. -/
noncomputable def maxPermPrimeCount (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) : ℕ :=
  n.primeFactors.sup fun p ↦
    if hp : p.Prime then Nat.primeCounting' (σ.symm ⟨p, hp⟩).1 + 1 else 0

theorem maxPermPrimeCount_def (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) (n : ℕ) :
    maxPermPrimeCount σ n = n.primeFactors.sup fun p ↦
      if hp : p.Prime then Nat.primeCounting' (σ.symm ⟨p, hp⟩).1 + 1 else 0 := by rfl

@[simp] theorem maxPermPrimeCount_zero (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    maxPermPrimeCount σ 0 = 0 := by simp [maxPermPrimeCount_def]

@[simp] theorem maxPermPrimeCount_one (σ : Equiv.Perm {p : ℕ // Nat.Prime p}) :
    maxPermPrimeCount σ 1 = 0 := by simp [maxPermPrimeCount_def]

@[simp]
theorem maxPermPrimeCount_std (n : ℕ) :
    maxPermPrimeCount stdPrimePerm n = maxPrimeCount n := by
  rw [maxPermPrimeCount_def, maxPrimeCount_def]
  refine Finset.sup_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp only [hpp, ↓reduceDIte, stdPrimePerm_def, Equiv.refl_symm, Equiv.refl_apply]
  have heq : Nat.primeCounting' p + 1 = Nat.primeCounting p := by
    rw [← Nat.nth_count hpp, Nat.primeCounting_nth_prime, Nat.primeCounting'_nth_eq]
  exact heq

/-- Every natural number `n > 1` has `0 < maxPermPrimeCount σ n` under any prime permutation `σ`. -/
theorem maxPermPrimeCount_pos_of_one_lt (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {n : ℕ} (hn : 1 < n) : 0 < maxPermPrimeCount σ n := by
  rw [maxPermPrimeCount_def]
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [h, Finset.prod_empty] at this
    omega
  obtain ⟨p, hp⟩ := hne
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  let f : ℕ → ℕ := fun q ↦
    if hq : q.Prime then Nat.primeCounting' (σ.symm ⟨q, hq⟩).1 + 1 else 0
  have hpos : 0 < f p := by
    dsimp [f]
    simp only [hpp, ↓reduceDIte]
    exact Nat.succ_pos _
  exact lt_of_lt_of_le hpos (Finset.le_sup (f := f) hp)

/-- Permuted primes at index `i ≥ maxPermPrimeCount σ n` have multiplicity `0` in `n`. -/
theorem permPrime_factorization_eq_zero_of_le (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {n i : ℕ} (hi : maxPermPrimeCount σ n ≤ i) :
    n.factorization (permPrime σ i) = 0 := by
  rw [maxPermPrimeCount_def] at hi
  rw [Nat.factorization_eq_zero_iff]
  right
  by_cases hn : n = 0
  · exact Or.inr hn
  · left
    intro hdvd
    have hp := permPrime_prime σ i
    have hmem : permPrime σ i ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩
    have hle := Finset.le_sup
      (f := fun p ↦ if hp' : p.Prime then Nat.primeCounting' (σ.symm ⟨p, hp'⟩).1 + 1 else 0) hmem
    simp only [hp, ↓reduceDIte] at hle
    have hsub : (⟨permPrime σ i, hp⟩ : {p : ℕ // Nat.Prime p}) =
        σ ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩ := by
      ext; exact permPrime_def σ i
    rw [hsub, Equiv.symm_apply_apply, Nat.primeCounting'_nth_eq] at hle
    omega

/-- For `n > 1`, the last prime in the `σ`-permuted prefix of length `maxPermPrimeCount σ n` divides
`n` with nonzero multiplicity. -/
theorem last_permPrime_factorization_ne_zero (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {n : ℕ} (hn : 1 < n) :
    n.factorization (permPrime σ (maxPermPrimeCount σ n - 1)) ≠ 0 := by
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [h, Finset.prod_empty] at this
    omega
  let f : ℕ → ℕ := fun p ↦
    if hp : p.Prime then Nat.primeCounting' (σ.symm ⟨p, hp⟩).1 + 1 else 0
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hne f
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hf_eq : maxPermPrimeCount σ n = Nat.primeCounting' (σ.symm ⟨p, hpp⟩).1 + 1 := by
    rw [maxPermPrimeCount_def, hpmax]
    dsimp [f]
    simp only [hpp, ↓reduceDIte]
  have hsub : maxPermPrimeCount σ n - 1 = Nat.primeCounting' (σ.symm ⟨p, hpp⟩).1 := by omega
  have hp_eq : permPrime σ (maxPermPrimeCount σ n - 1) = p := by
    rw [permPrime_def, hsub]
    have hnth : Nat.nth Nat.Prime (Nat.primeCounting' (σ.symm ⟨p, hpp⟩).1) =
        (σ.symm ⟨p, hpp⟩).1 := Nat.nth_count (σ.symm ⟨p, hpp⟩).2
    have hs : (⟨Nat.nth Nat.Prime (Nat.primeCounting' (σ.symm ⟨p, hpp⟩).1),
        Nat.prime_nth_prime _⟩ : {p : ℕ // Nat.Prime p}) = σ.symm ⟨p, hpp⟩ :=
      Subtype.ext hnth
    rw [hs, Equiv.apply_symm_apply]
  rw [hp_eq]
  exact (hpp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne'

/-- Padded `σ`-permuted prime product identity for nonzero `n : ℕ`. -/
theorem prod_permPrime_pow_factorization (σ : Equiv.Perm {p : ℕ // Nat.Prime p})
    {n : ℕ} (hn : n ≠ 0) :
    (∏ i ∈ Finset.range (maxPermPrimeCount σ n),
      (permPrime σ i) ^ (n.factorization (permPrime σ i))) = n := by
  have hsub : n.primeFactors ⊆
      (Finset.range (maxPermPrimeCount σ n)).image (permPrime σ) := by
    intro p hp
    rw [Finset.mem_image]
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let idx := Nat.primeCounting' (σ.symm ⟨p, hpp⟩).1
    refine ⟨idx, Finset.mem_range.mpr ?_, ?_⟩
    · rw [maxPermPrimeCount_def]
      have hle := Finset.le_sup
        (f := fun q ↦ if hq : q.Prime then Nat.primeCounting' (σ.symm ⟨q, hq⟩).1 + 1 else 0) hp
      simp only [hpp, ↓reduceDIte] at hle
      exact Nat.lt_of_succ_le hle
    · rw [permPrime_def]
      have hnth : Nat.nth Nat.Prime idx = (σ.symm ⟨p, hpp⟩).1 :=
        Nat.nth_count (σ.symm ⟨p, hpp⟩).2
      have hs : (⟨Nat.nth Nat.Prime idx, Nat.prime_nth_prime idx⟩ : {q : ℕ // Nat.Prime q}) =
          σ.symm ⟨p, hpp⟩ := Subtype.ext hnth
      rw [hs, Equiv.apply_symm_apply]
  have hinj : Set.InjOn (permPrime σ) (Finset.range (maxPermPrimeCount σ n) : Set ℕ) :=
    (permPrime_injective σ).injOn
  have hpi :
      (∏ i ∈ Finset.range (maxPermPrimeCount σ n),
        (permPrime σ i) ^ (n.factorization (permPrime σ i))) =
      ∏ p ∈ (Finset.range (maxPermPrimeCount σ n)).image (permPrime σ),
        p ^ (n.factorization p) :=
    (Finset.prod_image (f := fun p ↦ p ^ n.factorization p)
      (fun x hx y hy hxy ↦ hinj hx hy hxy)).symm
  rw [hpi]
  symm
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ (Finset.range (maxPermPrimeCount σ n)).image (permPrime σ),
          p ^ n.factorization p := by
        refine Finset.prod_subset hsub ?_
        intro p _ hpnot
        have hfz : n.factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          by_cases hpp : p.Prime
          · right; left; intro hd; exact hpnot (Nat.mem_primeFactors.mpr ⟨hpp, hd, hn⟩)
          · left; exact hpp
        rw [hfz, pow_zero]

/-- Greatest 1-based prime index appearing in the numerator or denominator of `q : ℚ`. -/
def ratMaxPrimeCount (q : ℚ) : ℕ :=
  max (maxPrimeCount q.num.natAbs) (maxPrimeCount q.den)

theorem ratMaxPrimeCount_def (q : ℚ) :
    ratMaxPrimeCount q = max (maxPrimeCount q.num.natAbs) (maxPrimeCount q.den) := by rfl

@[simp] theorem ratMaxPrimeCount_zero : ratMaxPrimeCount 0 = 0 := by simp [ratMaxPrimeCount_def]
@[simp] theorem ratMaxPrimeCount_one : ratMaxPrimeCount 1 = 0 := by simp [ratMaxPrimeCount_def]
@[simp] theorem ratMaxPrimeCount_neg (q : ℚ) :
    ratMaxPrimeCount (-q) = ratMaxPrimeCount q := by
  simp [ratMaxPrimeCount_def]

@[simp] theorem ratMaxPrimeCount_abs (q : ℚ) :
    ratMaxPrimeCount |q| = ratMaxPrimeCount q := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, ratMaxPrimeCount_neg]

/-- For natural numbers `n`, `ratMaxPrimeCount (n : ℚ)` agrees with `maxPrimeCount n`. -/
theorem ratMaxPrimeCount_natCast (n : ℕ) :
    ratMaxPrimeCount (n : ℚ) = maxPrimeCount n := by
  simp [ratMaxPrimeCount_def]

private lemma rat_abs_eq_natAbs_div_den (q : ℚ) :
    |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.pos
  rcases le_total 0 q.num with h | h
  · have hq0 : 0 ≤ q := Rat.num_nonneg.mp h
    rw [abs_of_nonneg hq0]
    nth_rw 1 [h1]
    congr 1
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
  · have hq0 : q ≤ 0 := Rat.num_nonpos.mp h
    rw [abs_of_nonpos hq0]
    nth_rw 1 [h1]
    rw [← neg_div]
    congr 1
    rw [← Int.cast_neg, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]

/-- Every nonzero rational `q` with `|q| ≠ 1` has `0 < ratMaxPrimeCount q`. -/
theorem ratMaxPrimeCount_pos_of_abs_ne_one {q : ℚ} (hq : q ≠ 0) (hq1 : |q| ≠ 1) :
    0 < ratMaxPrimeCount q := by
  rw [ratMaxPrimeCount_def]
  have h1 : 1 < q.num.natAbs ∨ 1 < q.den := by
    by_contra h
    push Not at h
    have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
    have hnum1 : q.num.natAbs = 1 := by omega
    have hden1 : q.den = 1 := by have := q.den_nz; omega
    have hqabs := rat_abs_eq_natAbs_div_den q
    rw [hqabs, hnum1, hden1] at hq1
    norm_num at hq1
  rcases h1 with h | h
  · exact lt_of_lt_of_le (maxPrimeCount_pos_of_one_lt h) (le_max_left _ _)
  · exact lt_of_lt_of_le (maxPrimeCount_pos_of_one_lt h) (le_max_right _ _)

/-- The `p`-adic valuation of `q : ℚ` at a prime `p` equals the difference of natural-number
factorizations of `|q.num|` and `q.den`. -/
theorem padicValRat_eq_factorization_sub (p : ℕ) (hp : p.Prime) (q : ℚ) :
    padicValRat p q = (q.num.natAbs.factorization p : ℤ) - (q.den.factorization p : ℤ) := by
  rw [padicValRat_def, padicValInt, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp]

/-- Primes at 0-based index `i ≥ ratMaxPrimeCount q` have zero `p`-adic valuation in `q`. -/
theorem padicValRat_nthPrime_eq_zero_of_le {q : ℚ} {i : ℕ} (hi : ratMaxPrimeCount q ≤ i) :
    padicValRat (Nat.nth Nat.Prime i) q = 0 := by
  rw [ratMaxPrimeCount_def] at hi
  have hp := Nat.prime_nth_prime i
  rw [padicValRat_eq_factorization_sub _ hp,
    factorization_eq_zero_of_maxPrimeCount_le (le_trans (le_max_left _ _) hi),
    factorization_eq_zero_of_maxPrimeCount_le (le_trans (le_max_right _ _) hi)]
  simp

/-- For `q ≠ 0` and `|q| ≠ 1`, the `(ratMaxPrimeCount q - 1)`-th prime has nonzero `p`-adic
valuation in `q`. -/
theorem last_padicValRat_ne_zero {q : ℚ} (hq : q ≠ 0) (hq1 : |q| ≠ 1) :
    padicValRat (Nat.nth Nat.Prime (ratMaxPrimeCount q - 1)) q ≠ 0 := by
  have hpos := ratMaxPrimeCount_pos_of_abs_ne_one hq hq1
  set i := ratMaxPrimeCount q - 1
  have hp := Nat.prime_nth_prime i
  rw [padicValRat_eq_factorization_sub _ hp]
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdisj : q.num.natAbs.factorization (Nat.nth Nat.Prime i) = 0 ∨
      q.den.factorization (Nat.nth Nat.Prime i) = 0 := by
    by_contra h
    push Not at h
    have hd1 : Nat.nth Nat.Prime i ∣ q.num.natAbs := Nat.dvd_of_factorization_pos h.1
    have hd2 : Nat.nth Nat.Prime i ∣ q.den := Nat.dvd_of_factorization_pos h.2
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd1 hd2)
  rcases le_total (maxPrimeCount q.num.natAbs) (maxPrimeCount q.den) with hle | hle
  · have hmax : ratMaxPrimeCount q = maxPrimeCount q.den := by
      rw [ratMaxPrimeCount_def, max_eq_right hle]
    have hden1 : 1 < q.den := by
      by_contra h; have hd0 : q.den ≠ 0 := q.den_nz
      have hd1 : q.den = 1 := by omega
      rw [hd1, maxPrimeCount_one] at hmax
      omega
    have hnz : q.den.factorization (Nat.nth Nat.Prime i) ≠ 0 := by
      simpa [i, hmax] using last_prime_factorization_ne_zero hden1
    rcases hdisj with h0 | h0
    · rw [h0]; omega
    · contradiction
  · have hmax : ratMaxPrimeCount q = maxPrimeCount q.num.natAbs := by
      rw [ratMaxPrimeCount_def, max_eq_left hle]
    have hnum1 : 1 < q.num.natAbs := by
      by_contra h; have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
      have hn1 : q.num.natAbs = 1 := by omega
      rw [hn1, maxPrimeCount_one] at hmax
      omega
    have hnz : q.num.natAbs.factorization (Nat.nth Nat.Prime i) ≠ 0 := by
      simpa [i, hmax] using last_prime_factorization_ne_zero hnum1
    rcases hdisj with h0 | h0
    · contradiction
    · rw [h0]; omega

/-- Padded consecutive-prime `ℤ`-power product identity
`∏_{i < ratMaxPrimeCount q} p_i^{v_{p_i}(q)} = |q|` for nonzero `q : ℚ`. -/
theorem prod_nthPrime_zpow_padicValRat {q : ℚ} (hq : q ≠ 0) :
    (∏ i ∈ Finset.range (ratMaxPrimeCount q),
      (Nat.nth Nat.Prime i : ℚ) ^ padicValRat (Nat.nth Nat.Prime i) q) = |q| := by
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden0 : q.den ≠ 0 := q.den_nz
  have hnum : (∏ i ∈ Finset.range (ratMaxPrimeCount q),
      (Nat.nth Nat.Prime i : ℚ) ^ (q.num.natAbs.factorization (Nat.nth Nat.Prime i) : ℤ)) =
      (q.num.natAbs : ℚ) := by
    have heq : ∀ i ∈ Finset.range (ratMaxPrimeCount q),
        (Nat.nth Nat.Prime i : ℚ) ^ (q.num.natAbs.factorization (Nat.nth Nat.Prime i) : ℤ) =
          ((Nat.nth Nat.Prime i ^ q.num.natAbs.factorization (Nat.nth Nat.Prime i) : ℕ) : ℚ) := by
      intro i _; rw [zpow_natCast, Nat.cast_pow]
    rw [Finset.prod_congr rfl heq, ← Nat.cast_prod]
    congr 1
    have hsplit := Finset.prod_range_mul_prod_Ico
      (fun i ↦ Nat.nth Nat.Prime i ^ q.num.natAbs.factorization (Nat.nth Nat.Prime i))
      (le_max_left (maxPrimeCount q.num.natAbs) (maxPrimeCount q.den))
    rw [← ratMaxPrimeCount_def] at hsplit
    rw [← hsplit, prod_nthPrime_pow_factorization hnum0]
    have hone : (∏ i ∈ Finset.Ico (maxPrimeCount q.num.natAbs) (ratMaxPrimeCount q),
        Nat.nth Nat.Prime i ^ q.num.natAbs.factorization (Nat.nth Nat.Prime i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [factorization_eq_zero_of_maxPrimeCount_le hi.1, pow_zero]
    rw [hone, mul_one]
  have hden : (∏ i ∈ Finset.range (ratMaxPrimeCount q),
      (Nat.nth Nat.Prime i : ℚ) ^ (q.den.factorization (Nat.nth Nat.Prime i) : ℤ)) =
      (q.den : ℚ) := by
    have heq : ∀ i ∈ Finset.range (ratMaxPrimeCount q),
        (Nat.nth Nat.Prime i : ℚ) ^ (q.den.factorization (Nat.nth Nat.Prime i) : ℤ) =
          ((Nat.nth Nat.Prime i ^ q.den.factorization (Nat.nth Nat.Prime i) : ℕ) : ℚ) := by
      intro i _; rw [zpow_natCast, Nat.cast_pow]
    rw [Finset.prod_congr rfl heq, ← Nat.cast_prod]
    congr 1
    have hsplit := Finset.prod_range_mul_prod_Ico
      (fun i ↦ Nat.nth Nat.Prime i ^ q.den.factorization (Nat.nth Nat.Prime i))
      (le_max_right (maxPrimeCount q.num.natAbs) (maxPrimeCount q.den))
    rw [← ratMaxPrimeCount_def] at hsplit
    rw [← hsplit, prod_nthPrime_pow_factorization hden0]
    have hone : (∏ i ∈ Finset.Ico (maxPrimeCount q.den) (ratMaxPrimeCount q),
        Nat.nth Nat.Prime i ^ q.den.factorization (Nat.nth Nat.Prime i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [factorization_eq_zero_of_maxPrimeCount_le hi.1, pow_zero]
    rw [hone, mul_one]
  have hdiv : (∏ i ∈ Finset.range (ratMaxPrimeCount q),
      (Nat.nth Nat.Prime i : ℚ) ^ padicValRat (Nat.nth Nat.Prime i) q) =
      (∏ i ∈ Finset.range (ratMaxPrimeCount q),
        (Nat.nth Nat.Prime i : ℚ) ^ (q.num.natAbs.factorization (Nat.nth Nat.Prime i) : ℤ)) /
      (∏ i ∈ Finset.range (ratMaxPrimeCount q),
        (Nat.nth Nat.Prime i : ℚ) ^ (q.den.factorization (Nat.nth Nat.Prime i) : ℤ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp := Nat.prime_nth_prime i
    have hp0 : (Nat.nth Nat.Prime i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [padicValRat_eq_factorization_sub _ hp, zpow_sub₀ hp0]
  rw [hdiv, hnum, hden, ← rat_abs_eq_natAbs_div_den]

/-- The greatest prime base `gpb(q)` for nonzero rationals `q`, returning `2` when `|q| = 1`
(and `0` by guard when `q = 0`). -/
noncomputable def greatestPrimeBase (q : ℚ) : ℕ :=
  if q = 0 then 0
  else if |q| = 1 then 2
  else Nat.nth Nat.Prime (ratMaxPrimeCount q - 1)

theorem greatestPrimeBase_def (q : ℚ) :
    greatestPrimeBase q =
      if q = 0 then 0 else if |q| = 1 then 2 else Nat.nth Nat.Prime (ratMaxPrimeCount q - 1) := by
  rfl

@[simp] theorem greatestPrimeBase_zero : greatestPrimeBase 0 = 0 := by
  simp [greatestPrimeBase_def]

@[simp] theorem greatestPrimeBase_one : greatestPrimeBase 1 = 2 := by
  simp [greatestPrimeBase_def]

@[simp] theorem greatestPrimeBase_neg_one : greatestPrimeBase (-1) = 2 := by
  simp [greatestPrimeBase_def]

/-- For every nonzero rational `q`, `greatestPrimeBase q` is a prime number. -/
theorem greatestPrimeBase_prime {q : ℚ} (hq : q ≠ 0) : (greatestPrimeBase q).Prime := by
  rw [greatestPrimeBase_def]
  simp only [hq, ↓reduceIte]
  split_ifs
  · exact Nat.prime_two
  · exact Nat.prime_nth_prime _

/-- Disproof of the literal `q = ∏ p_i^{a_i}` branch in `def:MostSignificantPrimeBase`
(`RPFs.tex` L1332): every finite consecutive-prime `ℤ`-power product is strictly positive, so no
such factorization exists for any negative rational `q < 0` (witnessing the missing `|·|`). -/
theorem not_exists_prod_nthPrime_zpow_of_neg {q : ℚ} (hq : q < 0) :
    ¬ ∃ (m : ℕ) (a : Fin m → ℤ),
      (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ a i) = q := by
  rintro ⟨m, a, hprod⟩
  have hpos : (0 : ℚ) < ∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ a i :=
    Finset.prod_pos fun i _ ↦ zpow_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _
  linarith

/-- Any consecutive-prime `ℤ`-power product equal to `1` has every exponent `a i = 0`, showing
that `q = -1` (`|q| = 1`) likewise admits no `m` with `a_m ≠ 0` under `|q| = ∏ p_i^{a_i}` unless
grouped into the `|q| = 1` base case of `greatestPrimeBase`. -/
theorem eq_zero_of_prod_nthPrime_zpow_eq_one {m : ℕ} {a : Fin m → ℤ}
    (hprod : (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ a i) = 1) (j : Fin m) :
    a j = 0 := by
  let posExp : Fin m → ℕ := fun i ↦ (a i).toNat
  let negExp : Fin m → ℕ := fun i ↦ (-a i).toNat
  have hmul_q : (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ posExp i) =
      ∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ negExp i := by
    calc
      (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ posExp i)
        = ∏ i : Fin m, ((Nat.nth Nat.Prime i.1 : ℚ) ^ a i *
            (Nat.nth Nat.Prime i.1 : ℚ) ^ negExp i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hp0 : (Nat.nth Nat.Prime i.1 : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.prime_nth_prime i.1).ne_zero
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0]
          congr 1
          dsimp [posExp, negExp]
          omega
      _ = (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ a i) *
            ∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ negExp i :=
          Finset.prod_mul_distrib
      _ = ∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ negExp i := by
          rw [hprod, one_mul]
  have hnat : (∏ i : Fin m, Nat.nth Nat.Prime i.1 ^ posExp i) =
      ∏ i : Fin m, Nat.nth Nat.Prime i.1 ^ negExp i := by
    apply Nat.cast_injective (R := ℚ)
    simpa only [Nat.cast_prod, Nat.cast_pow] using hmul_q
  have hpj := Nat.prime_nth_prime j.1
  have hsum_val : ∀ e : Fin m → ℕ,
      (∏ i : Fin m, Nat.nth Nat.Prime i.1 ^ e i).factorization
        (Nat.nth Nat.Prime j.1) = e j := fun e ↦ by
    rw [Nat.factorization_prod fun i _ ↦ pow_ne_zero _ (Nat.prime_nth_prime i.1).ne_zero]
    simp only [Nat.factorization_pow, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : Nat.nth Nat.Prime i.1 ≠ Nat.nth Nat.Prime j.1 := fun h ↦
        hij (Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h))
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have heq_j : posExp j = negExp j := by
    have h := congrArg (fun n : ℕ ↦ n.factorization (Nat.nth Nat.Prime j.1)) hnat
    rwa [hsum_val posExp, hsum_val negExp] at h
  dsimp [posExp, negExp] at heq_j
  omega

end Papers.arxiv_2102_02777
