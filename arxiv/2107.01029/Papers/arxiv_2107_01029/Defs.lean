module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ennis, William Holland, Omer
   Mujawar, Aadit Narayanan, Frank Neubrander, Marie Neubrander, Christina Simino, "Words in
   Random Binary Sequences I", arXiv:2107.01029 (v1), https://arxiv.org/abs/2107.01029. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Infix
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn

/-!
# Core Definitions for First Appearance of Binary Words

This module defines the combinatorial and probabilistic objects of Section 1 of Ennis, Holland,
Mujawar, Narayanan, Neubrander, Neubrander, and Simino, *Words in Random Binary Sequences I*
(`arXiv:2107.01029v1`).

## Main declarations

- `coinH`, `coinT`, `wordHT`, `wordHH`, `wordHHH`, `wordHTT`, `wordHHT`, `wordHTH`: the binary
  coin alphabet `{H, T}` (`Bool`) and target words of lengths 2 and 3 (together with their
  bit-complement dual words).
- `FirstAppearsAt`: predicate asserting that a word `W` appears as a contiguous suffix of `s` and
  does not occur as a contiguous infix in any proper prefix of `s`.
- `firstAppearanceSet` and `firstAppearanceCount`: the finite set $\mathcal{M}_W(n)$ of binary
  sequences of length `n` in which `W` first appears at step `n`, and its cardinality $a_W(n)$.
- `firstAppearanceProb`, `probAtMost`, `probAtLeast`, `expectedFlips`, `varianceFlips`,
  `stdDevFlips`: fair-coin first-appearance probabilities $p_W(n)$, cumulative and tail
  probabilities $p_W(\le m)$ and $p_W(\ge N)$, expected waiting time $\mu_W$, variance
  $\mathrm{Var}_W$, and standard deviation $\sigma_W$.
- `partialGenFun`, `genSeries`, `genFun`, `genFunRadius`: the finite generating polynomial
  $f_{W,m}(x)$, the power series $f_W(x) = \sum_{n=1}^\infty a_W(n) x^n$, and its radius of
  convergence $R(f_W)$.

## Source correspondence

- Alphabet, target words, and $a_W(n)$: `PaperFinalEdits.tex`, Section 1 (lines 69–126) and
  Section 2 (lines 190, 197).
- Probabilities $p_W(n)$, $p_W(\le m)$, $p_W(\ge m+1)$: `PaperFinalEdits.tex`,
  Equation `(\ref{prob})` (lines 130–140).
- Expectation $\mu_W$, variance $\mathrm{Var}_W$, standard deviation $\sigma_W$, and generating
  functions $f_W(x)$, $f_{W,m}(x)$: `PaperFinalEdits.tex`, Equation `(\ref{gf})` (lines 141–151).

## Formalization Notes

None.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2107_01029

/-- Coin outcome representing heads (`H`). -/
def coinH : Bool := true

/-- Coin outcome representing tails (`T`). -/
def coinT : Bool := false

@[simp]
theorem coinH_def : coinH = true := by rfl

@[simp]
theorem coinT_def : coinT = false := by rfl

/-- The two-letter binary word `HT`. -/
def wordHT : List Bool := [coinH, coinT]

/-- The two-letter binary word `HH`. -/
def wordHH : List Bool := [coinH, coinH]

/-- The two-letter binary word `TH` (dual to `HT`). -/
def wordTH : List Bool := [coinT, coinH]

/-- The two-letter binary word `TT` (dual to `HH`). -/
def wordTT : List Bool := [coinT, coinT]

/-- The three-letter binary word `HHH`. -/
def wordHHH : List Bool := [coinH, coinH, coinH]

/-- The three-letter binary word `HTT`. -/
def wordHTT : List Bool := [coinH, coinT, coinT]

/-- The three-letter binary word `HHT`. -/
def wordHHT : List Bool := [coinH, coinH, coinT]

/-- The three-letter binary word `HTH`. -/
def wordHTH : List Bool := [coinH, coinT, coinH]

/-- The three-letter binary word `TTT` (dual to `HHH`). -/
def wordTTT : List Bool := [coinT, coinT, coinT]

/-- The three-letter binary word `THH` (dual to `HTT`). -/
def wordTHH : List Bool := [coinT, coinH, coinH]

/-- The three-letter binary word `TTH` (dual to `HHT`). -/
def wordTTH : List Bool := [coinT, coinT, coinH]

/-- The three-letter binary word `THT` (dual to `HTH`). -/
def wordTHT : List Bool := [coinT, coinH, coinT]

theorem wordHT_def : wordHT = [true, false] := by rfl
theorem wordHH_def : wordHH = [true, true] := by rfl
theorem wordTH_def : wordTH = [false, true] := by rfl
theorem wordTT_def : wordTT = [false, false] := by rfl
theorem wordHHH_def : wordHHH = [true, true, true] := by rfl
theorem wordHTT_def : wordHTT = [true, false, false] := by rfl
theorem wordHHT_def : wordHHT = [true, true, false] := by rfl
theorem wordHTH_def : wordHTH = [true, false, true] := by rfl
theorem wordTTT_def : wordTTT = [false, false, false] := by rfl
theorem wordTHH_def : wordTHH = [false, true, true] := by rfl
theorem wordTTH_def : wordTTH = [false, false, true] := by rfl
theorem wordTHT_def : wordTHT = [false, true, false] := by rfl

@[simp] theorem length_wordHT : wordHT.length = 2 := by rfl
@[simp] theorem length_wordHH : wordHH.length = 2 := by rfl
@[simp] theorem length_wordTH : wordTH.length = 2 := by rfl
@[simp] theorem length_wordTT : wordTT.length = 2 := by rfl
@[simp] theorem length_wordHHH : wordHHH.length = 3 := by rfl
@[simp] theorem length_wordHTT : wordHTT.length = 3 := by rfl
@[simp] theorem length_wordHHT : wordHHT.length = 3 := by rfl
@[simp] theorem length_wordHTH : wordHTH.length = 3 := by rfl
@[simp] theorem length_wordTTT : wordTTT.length = 3 := by rfl
@[simp] theorem length_wordTHH : wordTHH.length = 3 := by rfl
@[simp] theorem length_wordTTH : wordTTH.length = 3 := by rfl
@[simp] theorem length_wordTHT : wordTHT.length = 3 := by rfl

@[simp] theorem wordHT_ne_nil : wordHT ≠ [] := by decide
@[simp] theorem wordHH_ne_nil : wordHH ≠ [] := by decide
@[simp] theorem wordTH_ne_nil : wordTH ≠ [] := by decide
@[simp] theorem wordTT_ne_nil : wordTT ≠ [] := by decide
@[simp] theorem wordHHH_ne_nil : wordHHH ≠ [] := by decide
@[simp] theorem wordHTT_ne_nil : wordHTT ≠ [] := by decide
@[simp] theorem wordHHT_ne_nil : wordHHT ≠ [] := by decide
@[simp] theorem wordHTH_ne_nil : wordHTH ≠ [] := by decide
@[simp] theorem wordTTT_ne_nil : wordTTT ≠ [] := by decide
@[simp] theorem wordTHH_ne_nil : wordTHH ≠ [] := by decide
@[simp] theorem wordTTH_ne_nil : wordTTH ≠ [] := by decide
@[simp] theorem wordTHT_ne_nil : wordTHT ≠ [] := by decide

theorem wordTH_eq_map_not : wordTH = wordHT.map Bool.not := by rfl
theorem wordTT_eq_map_not : wordTT = wordHH.map Bool.not := by rfl
theorem wordTTT_eq_map_not : wordTTT = wordHHH.map Bool.not := by rfl
theorem wordTHH_eq_map_not : wordTHH = wordHTT.map Bool.not := by rfl
theorem wordTTH_eq_map_not : wordTTH = wordHHT.map Bool.not := by rfl
theorem wordTHT_eq_map_not : wordTHT = wordHTH.map Bool.not := by rfl

/-- `FirstAppearsAt W s` holds when `W` occurs as a contiguous suffix of `s` and does not appear as
a contiguous subword in any proper prefix of `s`. -/
def FirstAppearsAt (W s : List Bool) : Prop :=
  W <:+ s ∧ ∀ p : List Bool, p <+: s → p ≠ s → ¬ (W <:+: p)

theorem firstAppearsAt_def (W s : List Bool) :
    FirstAppearsAt W s ↔ W <:+ s ∧ ∀ p : List Bool, p <+: s → p ≠ s → ¬ (W <:+: p) := by
  rfl

@[simp]
theorem firstAppearsAt_iff {W s : List Bool} :
    FirstAppearsAt W s ↔ W <:+ s ∧ ∀ p : List Bool, p <+: s → p ≠ s → ¬ (W <:+: p) := by
  rfl

instance instDecidableFirstAppearsAt (W s : List Bool) : Decidable (FirstAppearsAt W s) :=
  decidable_of_iff
    (W <:+ s ∧ ∀ k ∈ Finset.range s.length, ¬ (W <:+: s.take k))
    ⟨fun ⟨hsuf, hpre⟩ ↦ firstAppearsAt_iff.mpr ⟨hsuf, fun p hp hne ↦ by
        have hlt : p.length < s.length :=
          Nat.lt_of_le_of_ne hp.length_le fun heq ↦ hne (hp.eq_of_length heq)
        rcases hp with ⟨t, rfl⟩
        simpa using hpre p.length (Finset.mem_range.mpr hlt)⟩,
     fun h ↦ ⟨(firstAppearsAt_iff.mp h).1, fun k hk ↦ by
        have hlt : k < s.length := Finset.mem_range.mp hk
        have hne : s.take k ≠ s := fun heq ↦ by
          have := congrArg List.length heq
          simp [Nat.le_of_lt hlt] at this
          omega
        exact (firstAppearsAt_iff.mp h).2 (s.take k) (List.take_prefix k s) hne⟩⟩

/-- If `W` first appears at the end of `s`, then `W` is a suffix of `s`. -/
theorem FirstAppearsAt.isSuffix {W s : List Bool} (h : FirstAppearsAt W s) : W <:+ s :=
  (firstAppearsAt_iff.mp h).1

/-- If `W` first appears at the end of `s`, then `W` is not an infix of any proper prefix of `s`. -/
theorem FirstAppearsAt.not_isInfix_properPrefix {W s p : List Bool}
    (h : FirstAppearsAt W s) (hp : p <+: s) (hne : p ≠ s) : ¬ (W <:+: p) :=
  (firstAppearsAt_iff.mp h).2 p hp hne

/-- If `W` first appears at the end of `s`, then `W.length ≤ s.length`. -/
theorem FirstAppearsAt.length_le {W s : List Bool} (h : FirstAppearsAt W s) :
    W.length ≤ s.length :=
  h.isSuffix.length_le

theorem firstAppearsAt_nil_right {W : List Bool} : FirstAppearsAt W [] ↔ W = [] := by
  rw [firstAppearsAt_iff]
  constructor
  · intro h
    exact List.suffix_nil.mp h.1
  · rintro rfl
    exact ⟨List.nil_suffix, fun p hp hne _ ↦ hne (List.prefix_nil.mp hp)⟩

/-- Any word `W` first appears at the end of `W` itself. -/
theorem firstAppearsAt_self (W : List Bool) : FirstAppearsAt W W := by
  rw [firstAppearsAt_iff]
  refine ⟨List.suffix_refl W, fun p hp hne hinf ↦ ?_⟩
  have hlen : W.length ≤ p.length := hinf.length_le
  exact hne (hp.eq_of_length (Nat.le_antisymm hp.length_le hlen))

/-- A word `W` first appears at the end of a sequence `s` of the same length iff `s = W`. -/
theorem firstAppearsAt_of_length_eq {W s : List Bool} (hlen : s.length = W.length) :
    FirstAppearsAt W s ↔ s = W := by
  constructor
  · intro h
    exact (h.isSuffix.eq_of_length hlen.symm).symm
  · rintro rfl
    exact firstAppearsAt_self s

/-- Prepending a letter `b` to `s` preserves `FirstAppearsAt W` whenever `W` is non-empty and not
a prefix of `b :: s`. -/
theorem firstAppearsAt_cons_of_not_isPrefix {W : List Bool} {b : Bool} {s : List Bool}
    (hW : W ≠ []) (hpre : ¬ (W <+: b :: s)) :
    FirstAppearsAt W (b :: s) ↔ FirstAppearsAt W s := by
  rw [firstAppearsAt_iff, firstAppearsAt_iff]
  constructor
  · intro h
    refine ⟨?_, fun p hp hne hinf ↦ ?_⟩
    · rcases List.suffix_cons_iff.mp h.1 with rfl | hsuf
      · exact False.elim (hpre (List.prefix_refl _))
      · exact hsuf
    · exact h.2 (b :: p) (List.cons_prefix_cons.mpr ⟨rfl, hp⟩) (by simp [hne])
        (hinf.trans (List.suffix_cons b p).isInfix)
  · intro h
    refine ⟨h.1.trans (List.suffix_cons b s), fun q hq hne hinf ↦ ?_⟩
    cases q with
    | nil =>
      exact hW (List.infix_nil.mp hinf)
    | cons a p =>
      rcases List.cons_prefix_cons.mp hq with ⟨rfl, hp⟩
      have hpne : p ≠ s := fun hps ↦ hne (by simp [hps])
      rcases List.infix_cons_iff.mp hinf with hpre' | hinf'
      · exact hpre (hpre'.trans (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))
      · exact h.2 p hp hpne hinf'

/-- Bit-complementing both `W` and `s` preserves `FirstAppearsAt`. -/
theorem firstAppearsAt_map_not {W s : List Bool} :
    FirstAppearsAt (W.map Bool.not) (s.map Bool.not) ↔ FirstAppearsAt W s := by
  have hinv : ∀ l : List Bool, (l.map Bool.not).map Bool.not = l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [firstAppearsAt_iff, firstAppearsAt_iff]
  constructor
  · intro h
    refine ⟨?_, fun p hp hne hinf ↦ ?_⟩
    · simpa [hinv] using h.1.map Bool.not
    · refine h.2 (p.map Bool.not) (hp.map Bool.not) ?_ (hinf.map Bool.not)
      intro heq
      have hcongr := congrArg (List.map Bool.not) heq
      rw [hinv p, hinv s] at hcongr
      exact hne hcongr
  · intro h
    refine ⟨h.1.map Bool.not, fun q hq hne hinf ↦ ?_⟩
    have hq' : q.map Bool.not <+: s := by simpa [hinv] using hq.map Bool.not
    have hne' : q.map Bool.not ≠ s := by
      intro heq
      have hcongr := congrArg (List.map Bool.not) heq
      rw [hinv q] at hcongr
      exact hne hcongr
    have hinf' : W <:+: q.map Bool.not := by simpa [hinv] using hinf.map Bool.not
    exact h.2 (q.map Bool.not) hq' hne' hinf'

/-- The finite set $\mathcal{M}_W(n)$ of length-`n` binary sequences in which `W` first appears at
step `n`. -/
def firstAppearanceSet (W : List Bool) (n : ℕ) : Finset (List Bool) :=
  (Finset.univ.filter fun f : Fin n → Bool ↦ FirstAppearsAt W (List.ofFn f)).image List.ofFn

theorem firstAppearanceSet_def (W : List Bool) (n : ℕ) :
    firstAppearanceSet W n =
      (Finset.univ.filter fun f : Fin n → Bool ↦ FirstAppearsAt W (List.ofFn f)).image
        List.ofFn := by
  rfl

@[simp]
theorem mem_firstAppearanceSet {W : List Bool} {n : ℕ} {s : List Bool} :
    s ∈ firstAppearanceSet W n ↔ s.length = n ∧ FirstAppearsAt W s := by
  rw [firstAppearanceSet_def]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨List.length_ofFn, hf⟩
  · rintro ⟨rfl, hs⟩
    refine ⟨fun i ↦ s[i.1], ?_, List.ofFn_getElem⟩
    simpa [List.ofFn_getElem] using hs

/-- The number $a_W(n)$ of binary sequences of length `n` in which the word `W` appears for the
first time at the `n`-th toss. -/
def firstAppearanceCount (W : List Bool) (n : ℕ) : ℕ :=
  (firstAppearanceSet W n).card

theorem firstAppearanceCount_def (W : List Bool) (n : ℕ) :
    firstAppearanceCount W n = (firstAppearanceSet W n).card := by
  rfl

/-- `firstAppearanceCount W n` equals the number of functions `f : Fin n → Bool` whose sequence
`List.ofFn f` first exhibits `W` at the end. -/
theorem firstAppearanceCount_eq_card_piFin (W : List Bool) (n : ℕ) :
    firstAppearanceCount W n =
      (Finset.univ.filter fun f : Fin n → Bool ↦ FirstAppearsAt W (List.ofFn f)).card := by
  rw [firstAppearanceCount_def, firstAppearanceSet_def,
    Finset.card_image_of_injective _ List.ofFn_injective]

/-- For `n < W.length`, `W` cannot appear in `n` tosses, so $a_W(n) = 0$. -/
theorem firstAppearanceCount_eq_zero_of_lt {W : List Bool} {n : ℕ} (hn : n < W.length) :
    firstAppearanceCount W n = 0 := by
  rw [firstAppearanceCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rcases mem_firstAppearanceSet.mp hs with ⟨rfl, h⟩
  exact Nat.not_lt_of_ge h.length_le hn

/-- For any non-empty word `W`, $a_W(|W|) = 1$. -/
theorem firstAppearanceCount_length {W : List Bool} (hW : W ≠ []) :
    firstAppearanceCount W W.length = 1 := by
  rw [firstAppearanceCount_def, Finset.card_eq_one]
  refine ⟨W, ?_⟩
  ext s
  simp only [mem_firstAppearanceSet, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, h⟩
    exact (firstAppearsAt_of_length_eq hlen).mp h
  · rintro rfl
    exact ⟨rfl, firstAppearsAt_self s⟩

/-- For any non-empty word `W` and any `n ≥ |W|`, $1 \le a_W(n)$. -/
theorem one_le_firstAppearanceCount {W : List Bool} (hW : W ≠ []) {n : ℕ} (hn : W.length ≤ n) :
    1 ≤ firstAppearanceCount W n := by
  rw [firstAppearanceCount_def, Finset.one_le_card]
  cases hW_eq : W with
  | nil => exact False.elim (hW hW_eq)
  | cons b W' =>
    have hlen_le : W'.length + 1 ≤ n := by simpa [hW_eq] using hn
    refine ⟨List.replicate (n - (b :: W').length) (!b) ++ (b :: W'), ?_⟩
    rw [mem_firstAppearanceSet, ← hW_eq]
    refine ⟨?_, ?_⟩
    · simp only [hW_eq, List.length_append, List.length_replicate, List.length_cons]
      omega
    · have hrec : ∀ k : ℕ, FirstAppearsAt (b :: W') (List.replicate k (!b) ++ (b :: W')) := by
        intro k
        induction k with
        | zero =>
          simpa [hW_eq] using firstAppearsAt_self W
        | succ k ih =>
          rw [List.replicate_succ, List.cons_append]
          refine (firstAppearsAt_cons_of_not_isPrefix (by simp) ?_).mpr ih
          intro hpre
          rcases hpre with ⟨t, ht⟩
          simp only [List.cons_append] at ht
          injection ht with h1 _
          simp at h1
      simpa [hW_eq] using hrec (n - (b :: W').length)

/-- For every word `W` and `n : ℕ`, $a_W(n) \le 2^n$. -/
theorem firstAppearanceCount_le_two_pow (W : List Bool) (n : ℕ) :
    firstAppearanceCount W n ≤ 2 ^ n := by
  rw [firstAppearanceCount_eq_card_piFin]
  calc
    (Finset.univ.filter fun f : Fin n → Bool ↦ FirstAppearsAt W (List.ofFn f)).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Bit-complementing a word preserves its first-appearance counts: $a_{\overline{W}}(n) = a_W(n)$.
-/
theorem firstAppearanceCount_compl (W : List Bool) (n : ℕ) :
    firstAppearanceCount (W.map Bool.not) n = firstAppearanceCount W n := by
  rw [firstAppearanceCount_eq_card_piFin, firstAppearanceCount_eq_card_piFin]
  refine Finset.card_bij (fun f _ i ↦ !(f i)) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_)
    (fun g hg ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have hofFn : List.ofFn (fun i ↦ !(f i)) = (List.ofFn f).map Bool.not := by
      apply List.ext_getElem <;> simp
    have hinv : ∀ l : List Bool, (l.map Bool.not).map Bool.not = l := fun l ↦ by
      induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [hofFn, ← hinv W, firstAppearsAt_map_not]
    exact hf
  · ext i
    have hi := congrFun h i
    simpa using hi
  · refine ⟨fun i ↦ !(g i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hofFn : List.ofFn (fun i ↦ !(g i)) = (List.ofFn g).map Bool.not := by
        apply List.ext_getElem <;> simp
      rw [hofFn]
      exact firstAppearsAt_map_not.mpr hg
    · ext i
      simp

/-- The fair-coin probability $p_W(n) = a_W(n) (1/2)^n$ that `W` appears for the first time at
the `n`-th toss. -/
noncomputable def firstAppearanceProb (W : List Bool) (n : ℕ) : ℝ :=
  (firstAppearanceCount W n : ℝ) * (1 / 2 : ℝ) ^ n

theorem firstAppearanceProb_def (W : List Bool) (n : ℕ) :
    firstAppearanceProb W n = (firstAppearanceCount W n : ℝ) * (1 / 2 : ℝ) ^ n := by
  rfl

/-- The cumulative probability $p_W(\le m) = \sum_{n=1}^m p_W(n)$ that `W` appears for the first
time during the first `m` tosses. -/
noncomputable def probAtMost (W : List Bool) (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, firstAppearanceProb W n

theorem probAtMost_def (W : List Bool) (m : ℕ) :
    probAtMost W m = ∑ n ∈ Finset.Icc 1 m, firstAppearanceProb W n := by
  rfl

/-- The tail probability $p_W(\ge N) = 1 - p_W(\le N - 1)$ that it takes at least `N` tosses for
`W` to appear for the first time. -/
noncomputable def probAtLeast (W : List Bool) (N : ℕ) : ℝ :=
  1 - probAtMost W (N - 1)

theorem probAtLeast_def (W : List Bool) (N : ℕ) :
    probAtLeast W N = 1 - probAtMost W (N - 1) := by
  rfl

/-- The expected number of fair coin flips $\mu_W = \sum_{n=1}^\infty n p_W(n)$ until `W` first
appears. -/
noncomputable def expectedFlips (W : List Bool) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * firstAppearanceProb W n

theorem expectedFlips_def (W : List Bool) :
    expectedFlips W = ∑' n : ℕ, (n : ℝ) * firstAppearanceProb W n := by
  rfl

/-- The variance $\mathrm{Var}_W = \sum_{n=1}^\infty n^2 p_W(n) - \mu_W^2$ of the number of fair
coin flips until `W` first appears. -/
noncomputable def varianceFlips (W : List Bool) : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ 2 * firstAppearanceProb W n) - (expectedFlips W) ^ 2

theorem varianceFlips_def (W : List Bool) :
    varianceFlips W =
      (∑' n : ℕ, (n : ℝ) ^ 2 * firstAppearanceProb W n) - (expectedFlips W) ^ 2 := by
  rfl

/-- The standard deviation $\sigma_W = \sqrt{\mathrm{Var}_W}$ of the number of fair coin flips
until `W` first appears. -/
noncomputable def stdDevFlips (W : List Bool) : ℝ :=
  Real.sqrt (varianceFlips W)

theorem stdDevFlips_def (W : List Bool) :
    stdDevFlips W = Real.sqrt (varianceFlips W) := by
  rfl

/-- The finite generating polynomial $f_{W,m}(x) = \sum_{n=1}^m a_W(n) x^n$. -/
noncomputable def partialGenFun (W : List Bool) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 m, (firstAppearanceCount W n : ℝ) * x ^ n

theorem partialGenFun_def (W : List Bool) (m : ℕ) (x : ℝ) :
    partialGenFun W m x = ∑ n ∈ Finset.Icc 1 m, (firstAppearanceCount W n : ℝ) * x ^ n := by
  rfl

/-- The formal power series $\sum_{n=1}^\infty a_W(n) x^n$ encoded as a
`FormalMultilinearSeries ℝ ℝ ℝ` with constant term `0`. -/
noncomputable def genSeries (W : List Bool) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun n ↦
    if n = 0 then 0 else (firstAppearanceCount W n : ℝ)

theorem genSeries_def (W : List Bool) :
    genSeries W =
      FormalMultilinearSeries.ofScalars ℝ fun n ↦
        if n = 0 then 0 else (firstAppearanceCount W n : ℝ) := by
  rfl

@[simp]
theorem genSeries_coeff_zero (W : List Bool) : (genSeries W).coeff 0 = 0 := by
  simp [genSeries_def]

@[simp]
theorem genSeries_coeff_succ (W : List Bool) (n : ℕ) :
    (genSeries W).coeff (n + 1) = (firstAppearanceCount W (n + 1) : ℝ) := by
  simp [genSeries_def]

/-- The generating function $f_W(x) = \sum_{n=1}^\infty a_W(n) x^n$ evaluated via
`FormalMultilinearSeries.sum`. -/
noncomputable def genFun (W : List Bool) (x : ℝ) : ℝ :=
  (genSeries W).sum x

theorem genFun_def (W : List Bool) (x : ℝ) :
    genFun W x = (genSeries W).sum x := by
  rfl

/-- The radius of convergence $R(f_W)$ of the generating series $f_W$. -/
noncomputable def genFunRadius (W : List Bool) : ℝ≥0∞ :=
  (genSeries W).radius

theorem genFunRadius_def (W : List Bool) :
    genFunRadius W = (genSeries W).radius := by
  rfl

end Papers.arxiv_2107_01029
