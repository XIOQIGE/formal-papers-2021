module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aria Beaupré, Anthony Dickson, David Milan,
   Christin Sum, "On the inverse hull of a Markov shift", arXiv:2102.13612,
   https://arxiv.org/abs/2102.13612. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13612.Defs
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Mathlib.Data.List.Chain

/-!
# Markov Transition Matrices, Languages $L_T$, and Semigroups $S_T$ (§3)

This module formalizes the foundational Markov shift constructions of Section 3
(*The semilattice of the inverse hull of a Markov shift*, lines 140–221) of Beaupré, Dickson,
Milan, and Sum, *On the Inverse Hull of a Markov Shift* (`arXiv:2102.13612v1`):

1. **Markov transition matrices and languages**:
   `HasNoZeroRows`, `markovSubshift`, the Markov language `markovLanguage` ($L_T$) of nonempty
   finite subwords of `markovSubshift T`, the chain characterization
   `mem_markovLanguage_iff_isChain`, and `markovLanguageWithOne` ($L_T^1 = L_T \cup \{1\}$).
2. **The $0$-cancellative semigroup $S_T = L_T \cup \{0\}$ and inverse hull $H(S_T)$**:
   `MarkovSemigroup` ($S_T$), `MarkovInverseHull` ($H(S_T)$), generators `markovTheta` ($\theta_u$)
   and `markovLetterTheta` ($\theta_a$), letter range/domain idempotents `markovRangeIdempotent`
   and `markovDomainIdempotent`, and the distinguished set `markovRangeIdempotents` ($\mathcal{O}$).
-/

public section

namespace Papers.arxiv_2102_13612

open Set Semigroup InverseSemigroup
open scoped Papers.arxiv_2102_13612

/-! ### 1. Markov Subshifts, Languages $L_T$, and $L_T^1$ (§3) -/

section MarkovShiftLanguage

variable {A : Type*}

/-- Standing assumption of Section 3: a Markov transition matrix $T$ contains no zero rows. -/
def HasNoZeroRows (T : Matrix A A ℕ) : Prop :=
  ∀ a : A, ∃ b : A, T a b = 1

lemma hasNoZeroRows_def (T : Matrix A A ℕ) :
    HasNoZeroRows T = ∀ a : A, ∃ b : A, T a b = 1 := by rfl

@[simp]
theorem hasNoZeroRows_iff {T : Matrix A A ℕ} :
    HasNoZeroRows T ↔ ∀ a : A, ∃ b : A, T a b = 1 := Iff.rfl

/-- The one-sided Markov subshift $\{x : \mathbb{N} \to A \mid \forall n,\, T_{x_n, x_{n+1}} = 1\}$
associated with a transition matrix $T$. -/
def markovSubshift (T : Matrix A A ℕ) : Set (ℕ → A) :=
  {x : ℕ → A | ∀ n : ℕ, T (x n) (x (n + 1)) = 1}

lemma markovSubshift_def (T : Matrix A A ℕ) :
    markovSubshift T = {x : ℕ → A | ∀ n : ℕ, T (x n) (x (n + 1)) = 1} := by rfl

@[simp]
theorem mem_markovSubshift_iff {T : Matrix A A ℕ} {x : ℕ → A} :
    x ∈ markovSubshift T ↔ ∀ n : ℕ, T (x n) (x (n + 1)) = 1 := Iff.rfl

/-- Over a discrete topological alphabet $A$, `markovSubshift T` coincides with the carrier of
`SymbolicDynamics.FullShift.oneSidedMarkovShift T`. -/
theorem markovSubshift_eq_oneSidedMarkovShift [TopologicalSpace A] [DiscreteTopology A]
    (T : Matrix A A ℕ) :
    markovSubshift T = (SymbolicDynamics.FullShift.oneSidedMarkovShift T : Set (ℕ → A)) := by rfl

/-- The language $L_T$ of all nonempty finite words occurring as subwords of elements of the
Markov subshift of $T$ (Section 3, line 148). -/
def markovLanguage (T : Matrix A A ℕ) : Set (List A) :=
  {w : List A | w ≠ [] ∧ ∃ x ∈ markovSubshift T, ∃ k : ℕ,
    List.ofFn (fun i : Fin w.length ↦ x (k + i.1)) = w}

lemma markovLanguage_def (T : Matrix A A ℕ) :
    markovLanguage T = {w : List A | w ≠ [] ∧ ∃ x ∈ markovSubshift T, ∃ k : ℕ,
      List.ofFn (fun i : Fin w.length ↦ x (k + i.1)) = w} := by rfl

theorem ne_nil_of_mem_markovLanguage {T : Matrix A A ℕ} {w : List A}
    (hw : w ∈ markovLanguage T) : w ≠ [] := hw.1

private lemma isChain_of_ofFn_eq {T : Matrix A A ℕ} {x : ℕ → A} (hx : x ∈ markovSubshift T)
    (k : ℕ) : ∀ (w : List A), List.ofFn (fun i : Fin w.length ↦ x (k + i.1)) = w →
      w.IsChain (fun a b ↦ T a b = 1)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: t, h => by
    have h0 : x k = a := by
      have := congrArg (fun l : List A ↦ l[0]?) h
      simpa using this
    have h1 : x (k + 1) = b := by
      have := congrArg (fun l : List A ↦ l[1]?) h
      simpa using this
    have htail : List.ofFn (fun i : Fin (b :: t).length ↦ x ((k + 1) + i.1)) = b :: t := by
      have := congrArg List.tail h
      simpa [List.ofFn_succ, Nat.add_right_comm, Nat.add_assoc] using this
    exact List.IsChain.cons_cons (h0 ▸ h1 ▸ hx k) (isChain_of_ofFn_eq hx (k + 1) (b :: t) htail)

private noncomputable def nextMarkovLetter {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    (a : A) : A :=
  Classical.choose (hrow a)

private lemma nextMarkovLetter_spec {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    T a (nextMarkovLetter hrow a) = 1 :=
  Classical.choose_spec (hrow a)

private noncomputable def extendMarkovWord {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    (w : List A) (hw : w ≠ []) (n : ℕ) : A :=
  if hn : n < w.length then w[n]
  else (nextMarkovLetter hrow)^[n - (w.length - 1)] (w.getLast hw)

private lemma extendMarkovWord_lt {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    (w : List A) (hw : w ≠ []) {n : ℕ} (hn : n < w.length) :
    extendMarkovWord hrow w hw n = w[n] :=
  dite_eq_left hn

private lemma extendMarkovWord_ge {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    (w : List A) (hw : w ≠ []) (m : ℕ) :
    extendMarkovWord hrow w hw (w.length - 1 + m) =
      (nextMarkovLetter hrow)^[m] (w.getLast hw) := by
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  rcases m with _ | m
  · have hlt : w.length - 1 < w.length := Nat.sub_lt hlen Nat.one_pos
    rw [Nat.add_zero, extendMarkovWord_lt hrow w hw hlt, Function.iterate_zero_apply]
    exact (List.getLast_eq_getElem hw).symm
  · have hnot : ¬ (w.length - 1 + (m + 1) < w.length) := by omega
    change (if hn : w.length - 1 + (m + 1) < w.length then w[w.length - 1 + (m + 1)]
      else (nextMarkovLetter hrow)^[w.length - 1 + (m + 1) - (w.length - 1)] (w.getLast hw)) = _
    rw [dite_eq_right hnot, Nat.add_sub_cancel_left]

private lemma isChain_getElem {R : A → A → Prop} :
    ∀ {w : List A}, w.IsChain R → ∀ (i : ℕ) (hi : i + 1 < w.length), R w[i] w[i + 1]
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: t, List.IsChain.cons_cons hab _, 0, _ => hab
  | a :: b :: t, List.IsChain.cons_cons _ hchain, i + 1, hi =>
    isChain_getElem hchain i (by simpa using hi)

private lemma extendMarkovWord_mem_markovSubshift {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    {w : List A} (hw : w ≠ []) (hchain : w.IsChain (fun a b ↦ T a b = 1)) :
    extendMarkovWord hrow w hw ∈ markovSubshift T := by
  intro n
  have hlen : 0 < w.length := List.length_pos_of_ne_nil hw
  by_cases hn1 : n + 1 < w.length
  · have hn : n < w.length := Nat.lt_of_succ_lt hn1
    rw [extendMarkovWord_lt hrow w hw hn, extendMarkovWord_lt hrow w hw hn1]
    exact isChain_getElem hchain n hn1
  · have hge : w.length - 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [extendMarkovWord_ge hrow w hw m,
      show w.length - 1 + m + 1 = w.length - 1 + (m + 1) by omega,
      extendMarkovWord_ge hrow w hw (m + 1), Function.iterate_succ_apply']
    exact nextMarkovLetter_spec hrow _

/-- Under the standing no-zero-rows assumption `HasNoZeroRows T`, a finite word $w$ belongs to
$L_T$ if and only if $w \neq []$ and consecutive letters of $w$ satisfy $T_{a, b} = 1$. -/
theorem mem_markovLanguage_iff_isChain {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) {w : List A} :
    w ∈ markovLanguage T ↔ w ≠ [] ∧ w.IsChain (fun a b ↦ T a b = 1) := by
  refine ⟨fun ⟨hw, x, hx, k, hof⟩ ↦ ⟨hw, isChain_of_ofFn_eq hx k w hof⟩, fun ⟨hw, hchain⟩ ↦ ?_⟩
  refine ⟨hw, extendMarkovWord hrow w hw, extendMarkovWord_mem_markovSubshift hrow hw hchain, 0,
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_⟩
  simp only [List.getElem_ofFn, zero_add]
  exact extendMarkovWord_lt hrow w hw hi2

theorem singleton_mem_markovLanguage {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    [a] ∈ markovLanguage T := by
  rw [mem_markovLanguage_iff_isChain hrow]
  exact ⟨List.cons_ne_nil a [], List.IsChain.singleton a⟩

theorem pair_mem_markovLanguage_iff {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) {a b : A} :
    [a, b] ∈ markovLanguage T ↔ T a b = 1 := by
  rw [mem_markovLanguage_iff_isChain hrow]
  simp

/-- For nonempty words $u, v \in A^+$, $u v \in L_T$ iff $u \in L_T$, $v \in L_T$, and the
transition from the last letter of $u$ to the first letter of $v$ is valid in $T$. -/
theorem append_mem_markovLanguage_iff {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    {u v : List A} (hu : u ≠ []) (hv : v ≠ []) :
    u ++ v ∈ markovLanguage T ↔
      u ∈ markovLanguage T ∧ v ∈ markovLanguage T ∧ T (u.getLast hu) (v.head hv) = 1 := by
  rw [mem_markovLanguage_iff_isChain hrow, mem_markovLanguage_iff_isChain hrow,
    mem_markovLanguage_iff_isChain hrow, List.isChain_append]
  have huv : u ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil hu v
  simp only [Option.mem_def, List.getLast?_eq_some_getLast hu, List.head?_eq_some_head hv,
    Option.some.injEq, forall_eq']
  tauto

theorem left_mem_markovLanguage_of_append {T : Matrix A A ℕ} {u v : List A} (hu : u ≠ [])
    (huv : u ++ v ∈ markovLanguage T) : u ∈ markovLanguage T := by
  rcases huv with ⟨_, x, hx, k, hof⟩
  refine ⟨hu, x, hx, k, List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_⟩
  have hlt : i < (u ++ v).length := Nat.lt_of_lt_of_le hi2 (by simp)
  have hget := congrArg (fun l : List A ↦ l[i]?) hof
  rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), List.getElem?_append_left hi2,
    List.getElem?_eq_getElem hi2, Option.some.injEq] at hget
  simpa using hget

theorem right_mem_markovLanguage_of_append {T : Matrix A A ℕ} {u v : List A} (hv : v ≠ [])
    (huv : u ++ v ∈ markovLanguage T) : v ∈ markovLanguage T := by
  rcases huv with ⟨_, x, hx, k, hof⟩
  refine ⟨hv, x, hx, k + u.length, List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_⟩
  have hlt : u.length + i < (u ++ v).length := by simp [hi2]
  have hget := congrArg (fun l : List A ↦ l[u.length + i]?) hof
  rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt),
    List.getElem?_append_right (Nat.le_add_right u.length i)] at hget
  simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi2, Option.some.injEq] at hget
  simpa [Nat.add_assoc] using hget

/-- If $u \in L_T$ has last letter $a$, then $u x \in L_T \iff a x \in L_T$ for every nonempty
word $x$. -/
theorem append_mem_markovLanguage_iff_getLast_cons {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    {u x : List A} (hu : u ∈ markovLanguage T) (hx : x ≠ []) :
    u ++ x ∈ markovLanguage T ↔
      (u.getLast (ne_nil_of_mem_markovLanguage hu) :: x) ∈ markovLanguage T := by
  have hu_ne : u ≠ [] := ne_nil_of_mem_markovLanguage hu
  have hsingle : [u.getLast hu_ne] ∈ markovLanguage T := singleton_mem_markovLanguage hrow _
  rw [append_mem_markovLanguage_iff hrow hu_ne hx,
    show u.getLast hu_ne :: x = [u.getLast hu_ne] ++ x from rfl,
    append_mem_markovLanguage_iff hrow (List.cons_ne_nil _ []) hx]
  simp [hu, hsingle]

/-- The set $L_T^1 = L_T \cup \{1\}$ of words in $L_T$ together with the empty word `[]`. -/
def markovLanguageWithOne (T : Matrix A A ℕ) : Set (List A) :=
  insert [] (markovLanguage T)

lemma markovLanguageWithOne_def (T : Matrix A A ℕ) :
    markovLanguageWithOne T = insert [] (markovLanguage T) := by rfl

@[simp]
theorem mem_markovLanguageWithOne_iff {T : Matrix A A ℕ} {w : List A} :
    w ∈ markovLanguageWithOne T ↔ w = [] ∨ w ∈ markovLanguage T := Iff.rfl

theorem nil_mem_markovLanguageWithOne (T : Matrix A A ℕ) :
    ([] : List A) ∈ markovLanguageWithOne T := Or.inl rfl

theorem subset_markovLanguageWithOne (T : Matrix A A ℕ) :
    markovLanguage T ⊆ markovLanguageWithOne T :=
  Set.subset_insert [] (markovLanguage T)

end MarkovShiftLanguage

/-! ### 2. The $0$-Cancellative Semigroup $S_T = L_T \cup \{0\}$ and $H(S_T)$ (§3) -/

section MarkovSemigroupAndHull

variable {A : Type*} (T : Matrix A A ℕ)

/-- The semigroup $S_T = L_T \cup \{0\}$ associated with a Markov transition matrix $T$
(Section 3, line 150). -/
inductive MarkovSemigroup (T : Matrix A A ℕ) : Type _
  | zero : MarkovSemigroup T
  | word (w : List A) (hw : w ∈ markovLanguage T) : MarkovSemigroup T

namespace MarkovSemigroup

variable {T}

instance instZero : Zero (MarkovSemigroup T) := ⟨zero⟩

lemma zero_def : (0 : MarkovSemigroup T) = zero := by rfl

@[simp]
theorem word_ne_zero (w : List A) (hw : w ∈ markovLanguage T) :
    (word w hw : MarkovSemigroup T) ≠ 0 := by
  rintro ⟨⟩

theorem word_inj {w₁ w₂ : List A} {hw₁ : w₁ ∈ markovLanguage T} {hw₂ : w₂ ∈ markovLanguage T} :
    (word w₁ hw₁ : MarkovSemigroup T) = word w₂ hw₂ ↔ w₁ = w₂ :=
  ⟨fun h ↦ MarkovSemigroup.word.inj h, fun h ↦ by subst h; rfl⟩

/-- Concatenation multiplication on $S_T = L_T \cup \{0\}$:
$x * y = x y$ if $x y \in L_T$, and $0$ otherwise (Section 3, line 151). -/
noncomputable instance instMul : Mul (MarkovSemigroup T) where
  mul x y := by
    classical
    exact match x, y with
      | zero, _ => zero
      | _, zero => zero
      | word u _, word v _ =>
        if h : u ++ v ∈ markovLanguage T then word (u ++ v) h else zero

theorem zero_mul_eq (x : MarkovSemigroup T) : (0 : MarkovSemigroup T) * x = 0 := by rfl

theorem mul_zero_eq (x : MarkovSemigroup T) : x * (0 : MarkovSemigroup T) = 0 := by
  cases x <;> rfl

theorem word_mul_word_of_mem {u v : List A} (hu : u ∈ markovLanguage T)
    (hv : v ∈ markovLanguage T) (huv : u ++ v ∈ markovLanguage T) :
    (word u hu : MarkovSemigroup T) * word v hv = word (u ++ v) huv := by
  classical
  change (if h : u ++ v ∈ markovLanguage T then word (u ++ v) h else zero) = word (u ++ v) huv
  exact dite_eq_left huv

theorem word_mul_word_of_notMem {u v : List A} (hu : u ∈ markovLanguage T)
    (hv : v ∈ markovLanguage T) (huv : u ++ v ∉ markovLanguage T) :
    (word u hu : MarkovSemigroup T) * word v hv = 0 := by
  classical
  change (if h : u ++ v ∈ markovLanguage T then word (u ++ v) h else zero) = zero
  exact dite_eq_right huv

theorem word_mul_word_ne_zero_iff {u v : List A} {hu : u ∈ markovLanguage T}
    {hv : v ∈ markovLanguage T} :
    (word u hu : MarkovSemigroup T) * word v hv ≠ 0 ↔ u ++ v ∈ markovLanguage T := by
  by_cases huv : u ++ v ∈ markovLanguage T
  · rw [word_mul_word_of_mem hu hv huv]
    simp [huv]
  · rw [word_mul_word_of_notMem hu hv huv]
    simp [huv]

@[simp]
theorem word_mul_word_eq_zero_iff {u v : List A} {hu : u ∈ markovLanguage T}
    {hv : v ∈ markovLanguage T} :
    (word u hu : MarkovSemigroup T) * word v hv = 0 ↔ u ++ v ∉ markovLanguage T := by
  rw [← not_iff_not, not_not]
  exact word_mul_word_ne_zero_iff

noncomputable instance instSemigroupWithZero : SemigroupWithZero (MarkovSemigroup T) where
  mul_assoc a b c := by
    cases a with
    | zero => rfl
    | word u hu =>
      cases b with
      | zero => rfl
      | word v hv =>
        cases c with
        | zero => simp only [← zero_def, mul_zero_eq]
        | word w hw =>
          by_cases huvw : u ++ v ++ w ∈ markovLanguage T
          · have huv : u ++ v ∈ markovLanguage T :=
              left_mem_markovLanguage_of_append (List.append_ne_nil_of_left_ne_nil hu.1 v) huvw
            have hvw : v ++ w ∈ markovLanguage T := by
              rw [List.append_assoc] at huvw
              exact right_mem_markovLanguage_of_append
                (List.append_ne_nil_of_left_ne_nil hv.1 w) huvw
            have huvw' : u ++ (v ++ w) ∈ markovLanguage T := by
              rwa [← List.append_assoc]
            rw [word_mul_word_of_mem hu hv huv, word_mul_word_of_mem huv hw huvw,
              word_mul_word_of_mem hv hw hvw, word_mul_word_of_mem hu hvw huvw', word_inj,
              List.append_assoc]
          · have huvw' : u ++ (v ++ w) ∉ markovLanguage T := by
              rwa [← List.append_assoc]
            have hleft : word u hu * word v hv * word w hw = 0 := by
              by_cases huv : u ++ v ∈ markovLanguage T
              · rw [word_mul_word_of_mem hu hv huv, word_mul_word_of_notMem huv hw huvw]
              · rw [word_mul_word_of_notMem hu hv huv, zero_mul_eq]
            have hright : word u hu * (word v hv * word w hw) = 0 := by
              by_cases hvw : v ++ w ∈ markovLanguage T
              · rw [word_mul_word_of_mem hv hw hvw, word_mul_word_of_notMem hu hvw huvw']
              · rw [word_mul_word_of_notMem hv hw hvw, mul_zero_eq]
            rw [hleft, hright]
  zero_mul := zero_mul_eq
  mul_zero := mul_zero_eq

/-- $S_T$ is $0$-left cancellative. -/
theorem isZeroLeftCancel : IsZeroLeftCancel (MarkovSemigroup T) := by
  rw [isZeroLeftCancel_iff]
  rintro (⟨⟩ | ⟨s, hs⟩) (⟨⟩ | ⟨x, hx⟩) (⟨⟩ | ⟨y, hy⟩) hne hEq
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne (hEq.trans (mul_zero (word s hs)))).elim
  · have hsx : s ++ x ∈ markovLanguage T := word_mul_word_ne_zero_iff.mp hne
    have hsy : s ++ y ∈ markovLanguage T :=
      word_mul_word_ne_zero_iff.mp (hEq ▸ hne)
    rw [word_mul_word_of_mem hs hx hsx, word_mul_word_of_mem hs hy hsy, word_inj] at hEq
    exact word_inj.mpr (List.append_cancel_left hEq)

/-- $S_T$ is $0$-right cancellative. -/
theorem isZeroRightCancel : IsZeroRightCancel (MarkovSemigroup T) := by
  rw [isZeroRightCancel_iff]
  rintro (⟨⟩ | ⟨s, hs⟩) (⟨⟩ | ⟨x, hx⟩) (⟨⟩ | ⟨y, hy⟩) hne hEq
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · exact (hne (hEq.trans (zero_mul (word s hs)))).elim
  · have hxs : x ++ s ∈ markovLanguage T := word_mul_word_ne_zero_iff.mp hne
    have hys : y ++ s ∈ markovLanguage T :=
      word_mul_word_ne_zero_iff.mp (hEq ▸ hne)
    rw [word_mul_word_of_mem hx hs hxs, word_mul_word_of_mem hy hs hys, word_inj] at hEq
    exact word_inj.mpr (List.append_cancel_right hEq)

/-- $S_T$ is a $0$-cancellative semigroup (Section 3, line 155). -/
theorem isZeroCancel : IsZeroCancel (MarkovSemigroup T) :=
  isZeroCancel_iff.mpr ⟨isZeroLeftCancel, isZeroRightCancel⟩

/-- Equivalence between `markovLanguage T` ($L_T$) and the nonzero elements
$S_T \setminus \{0\}$. -/
def languageEquivNonzero : markovLanguage T ≃ NonzeroElem (MarkovSemigroup T) where
  toFun u := ⟨word u.1 u.2, word_ne_zero u.1 u.2⟩
  invFun x :=
    match x with
    | ⟨zero, h⟩ => (h rfl).elim
    | ⟨word u hu, _⟩ => ⟨u, hu⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨⟩ | ⟨u, hu⟩, h⟩
    · exact (h rfl).elim
    · rfl

@[simp]
theorem languageEquivNonzero_apply (u : markovLanguage T) :
    (languageEquivNonzero u).1 = word u.1 u.2 := by rfl

@[simp]
theorem languageEquivNonzero_symm_word (u : List A) (hu : u ∈ markovLanguage T) :
    ((languageEquivNonzero.symm ⟨word u hu, word_ne_zero u hu⟩ : markovLanguage T) : List A) =
      u := by rfl

end MarkovSemigroup

/-- The inverse hull $H(S_T)$ of the Markov shift semigroup $S_T$ (Section 3, line 157). -/
abbrev MarkovInverseHull (T : Matrix A A ℕ) : Type _ :=
  ZeroInverseHull (MarkovSemigroup.isZeroLeftCancel (T := T))

/-- The generating partial bijection $\theta_u \in H(S_T)$ associated with a word $u \in L_T$. -/
noncomputable def markovTheta {T : Matrix A A ℕ} (u : List A) (hu : u ∈ markovLanguage T) :
    MarkovInverseHull T :=
  theta MarkovSemigroup.isZeroLeftCancel (MarkovSemigroup.word u hu)

lemma markovTheta_def {T : Matrix A A ℕ} (u : List A) (hu : u ∈ markovLanguage T) :
    markovTheta u hu =
      theta MarkovSemigroup.isZeroLeftCancel (MarkovSemigroup.word u hu) := by rfl

@[simp]
theorem coe_markovTheta {T : Matrix A A ℕ} (u : List A) (hu : u ∈ markovLanguage T) :
    (markovTheta u hu : (PartialPerm (NonzeroElem (MarkovSemigroup T)))ᵐᵒᵖ) =
      hullTheta MarkovSemigroup.isZeroLeftCancel (MarkovSemigroup.word u hu) := by
  rw [markovTheta_def, coe_theta]

/-- The generating partial bijection $\theta_a \in H(S_T)$ associated with a letter $a \in A$. -/
noncomputable def markovLetterTheta {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    MarkovInverseHull T :=
  markovTheta [a] (singleton_mem_markovLanguage hrow a)

lemma markovLetterTheta_def {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    markovLetterTheta hrow a =
      markovTheta [a] (singleton_mem_markovLanguage hrow a) := by rfl

/-- The range idempotent $\theta_a \theta_a^{-1} \in H(S_T)$ associated with a letter $a \in A$. -/
noncomputable def markovRangeIdempotent {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    MarkovInverseHull T :=
  markovLetterTheta hrow a * star (markovLetterTheta hrow a)

lemma markovRangeIdempotent_def {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    markovRangeIdempotent hrow a =
      markovLetterTheta hrow a * star (markovLetterTheta hrow a) := by rfl

/-- The domain idempotent $\theta_a^{-1} \theta_a \in H(S_T)$ associated with a letter $a \in A$. -/
noncomputable def markovDomainIdempotent {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    MarkovInverseHull T :=
  star (markovLetterTheta hrow a) * markovLetterTheta hrow a

lemma markovDomainIdempotent_def {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) (a : A) :
    markovDomainIdempotent hrow a =
      star (markovLetterTheta hrow a) * markovLetterTheta hrow a := by rfl

/-- The distinguished set $\mathcal{O} = \{\theta_a \theta_a^{-1} : a \in A\} \subseteq H(S_T)$ of
letter range idempotents (Section 3, line 214). -/
noncomputable def markovRangeIdempotents {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    Set (MarkovInverseHull T) :=
  Set.range (markovRangeIdempotent hrow)

lemma markovRangeIdempotents_def {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    markovRangeIdempotents hrow = Set.range (markovRangeIdempotent hrow) := by rfl

@[simp]
theorem mem_markovRangeIdempotents_iff {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    {e : MarkovInverseHull T} :
    e ∈ markovRangeIdempotents hrow ↔ ∃ a : A, markovRangeIdempotent hrow a = e := Iff.rfl

theorem markovRangeIdempotent_mem_idempotents {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    (a : A) : markovRangeIdempotent hrow a ∈ idempotents (MarkovInverseHull T) :=
  mul_star_self_mem_idempotents (markovLetterTheta hrow a)

theorem markovDomainIdempotent_mem_idempotents {T : Matrix A A ℕ} (hrow : HasNoZeroRows T)
    (a : A) : markovDomainIdempotent hrow a ∈ idempotents (MarkovInverseHull T) :=
  star_mul_self_mem_idempotents (markovLetterTheta hrow a)

theorem markovRangeIdempotents_subset_idempotents {T : Matrix A A ℕ} (hrow : HasNoZeroRows T) :
    markovRangeIdempotents hrow ⊆ idempotents (MarkovInverseHull T) := by
  rintro _ ⟨a, rfl⟩
  exact markovRangeIdempotent_mem_idempotents hrow a

end MarkovSemigroupAndHull

end Papers.arxiv_2102_13612
