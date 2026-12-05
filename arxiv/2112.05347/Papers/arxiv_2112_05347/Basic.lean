module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen,
   and Wen Wu, "On the 2-binomial complexity of the generalized Thue-Morse words",
   arXiv:2112.05347, https://arxiv.org/abs/2112.05347
   (DOI: https://doi.org/10.1016/j.tcs.2023.114342).
   Original paper copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Words.BinomialEquiv
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Generalized Thue–Morse Word, Cyclic Arcs, and Recognizability

This module introduces the alphabet $\Sigma_m = \mathbb{Z}/m\mathbb{Z}$ (`ZMod m`), the cyclic
shift $m$-uniform morphism $\sigma_m : a \mapsto a (a+1) \cdots (a+m-1)$, and the generalized
Thue–Morse infinite word
$\mathbf{t}_m = \sigma_m^\infty(0) : \mathbb{N} \to \mathbb{Z}/m\mathbb{Z}$, together with:
- Digit-sum characterization $t_m(n) = \sum \mathrm{digits}_m(n) \pmod m$ and self-similarity
  $t_m(mq + r) = t_m(q) + r$.
- Absence of three consecutive equal letters $aaa$ in $\mathbf{t}_m$ (when $m \ge 2$), whence
  every factor $u \in \mathcal{F}_{\mathbf{t}_m}(n)$ with $n \ge 3$ satisfies $|u|_a < |u|$ for all
  $a \in \Sigma_m$.
- Exact recognizability of $\sigma_m$: any occurrence of $\sigma_m(u)$ in $\mathbf{t}_m$ with
  $|u| \ge 2$ occurs at an index divisible by $m$, forcing $u$ itself to be a factor of
  $\mathbf{t}_m$.
- Cyclic intervals $[c, d]$, $(c, d)$, $(c, d]$, $[c, d)$ on `ZMod m`, proper suffixes $\mathcal{S}$
  and prefixes $\mathcal{P}$ of blocks $\sigma_m(a)$, cyclic arcs $a|_\ell$, and the foundational
  structural lemmas of Section 3.1 (Lemmas 2–3 in `main.tex`) and Lemma 4 in Section 4
  (`\label{bound:t}`, Chen–Wen 2019).

## Main declarations

- `Papers.arxiv_2112_05347.sigmaMorphism`, `Papers.arxiv_2112_05347.sigmaWord`,
  `Papers.arxiv_2112_05347.sigmaExpand`, `Papers.arxiv_2112_05347.word`: the morphism
  $\sigma_m$ and infinite word $\mathbf{t}_m = \sigma_m^\infty(0)$.
- `Papers.arxiv_2112_05347.cyclicArc`: the word $x|_\ell = x(x+1)\cdots(x+\ell-1) \pmod m$.
- `Papers.arxiv_2112_05347.properSuffixSet`, `Papers.arxiv_2112_05347.properPrefixSet`: the
  sets $\mathcal{S}$ and $\mathcal{P}$ of proper suffixes and proper prefixes of $\sigma_m(a)$.
- `Papers.arxiv_2112_05347.cyclicIcc`, `Papers.arxiv_2112_05347.cyclicIoo`,
  `Papers.arxiv_2112_05347.cyclicIoc`, `Papers.arxiv_2112_05347.cyclicIco`: cyclic intervals
  on `ZMod m`.
- `Papers.arxiv_2112_05347.word_mul_add`, `Papers.arxiv_2112_05347.not_three_consec`,
  `Papers.arxiv_2112_05347.count_lt_length_of_mem_language`,
  `Papers.arxiv_2112_05347.dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand`:
  self-similarity, no $aaa$, strict letter-count bound, and recognizability.
- `Papers.arxiv_2112_05347.eq_of_binomialEquiv_one_of_infix_sigmaWord`:
  Lemma `\label{alpha:beta:equal}`.
- `Papers.arxiv_2112_05347.count_le_one_of_infix_sigmaWord`,
  `Papers.arxiv_2112_05347.wordBinom_pair_or_swap_of_infix_sigmaWord`,
  `Papers.arxiv_2112_05347.count_eq_one_of_mem_cyclicIcc`,
  `Papers.arxiv_2112_05347.exists_mem_cyclicIoo_count_zero`: Lemma `\label{e}`.
- `Papers.arxiv_2112_05347.length_eq_of_append_binomialEquiv_one`: Lemma `\label{abel:a:b}`.
- `Papers.arxiv_2112_05347.boundaryWord`, `Papers.arxiv_2112_05347.boundaryLanguage_eq_univ`:
  Lemma `\label{bound:t}` (Lemma 2 of Chen–Wen 2019).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.05347`):
- §1 (lines 125–127, 141–145), §2.1 (lines 182), §3 (lines 242–245), §4 (line 579):
  `sigmaMorphism`, `sigmaWord`, `sigmaExpand`, `word`, `properSuffixSet`, `properPrefixSet`,
  `cyclicArc`, `boundaryWord`, `boundaryLanguage`.
- §3.1 Lemma `\label{alpha:beta:equal}` (lines 257–262):
  `eq_of_binomialEquiv_one_of_infix_sigmaWord`.
- §3.1 cyclic intervals (lines 263–267): `cyclicIcc`, `cyclicIoo`, `cyclicIoc`, `cyclicIco`.
- §3.1 Lemma `\label{e}` (lines 298–308): `count_le_one_of_infix_sigmaWord`,
  `wordBinom_pair_or_swap_of_infix_sigmaWord`, `count_eq_one_of_mem_cyclicIcc`,
  `exists_mem_cyclicIoo_count_zero`.
- §3.1 Lemma `\label{abel:a:b}` (lines 309–314): `length_eq_of_append_binomialEquiv_one`.
- §4 Lemma `\label{bound:t}` (lines 584–587, Lemma 2 of Chen–Wen 2019):
  `boundaryLanguage_eq_univ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section Definitions

variable (m : ℕ)

/-- The $m$-uniform cyclic-shift morphism $\sigma_m$ on $\Sigma_m = \mathbb{Z}/m\mathbb{Z}$,
mapping $a \mapsto a(a+1)\cdots(a+m-1)$. -/
def sigmaMorphism : TauCeti.UniformMorphism m (ZMod m) where
  block a d := a + (d.1 : ZMod m)

/-- Definitional unfolding of `sigmaMorphism`. -/
theorem sigmaMorphism_def : sigmaMorphism m = ⟨fun a d ↦ a + (d.1 : ZMod m)⟩ := rfl

@[simp, grind =]
theorem sigmaMorphism_block (a : ZMod m) (d : Fin m) :
    (sigmaMorphism m).block a d = a + (d.1 : ZMod m) := rfl

/-- The single-letter image block $\sigma_m(a) = [a, a+1, \dots, a+m-1]$ of length $m$. -/
def sigmaWord (a : ZMod m) : List (ZMod m) := (sigmaMorphism m).wordBlock a

/-- Definitional unfolding of `sigmaWord`. -/
theorem sigmaWord_def (a : ZMod m) : sigmaWord m a = (sigmaMorphism m).wordBlock a := rfl

@[simp, grind =]
theorem length_sigmaWord (a : ZMod m) : (sigmaWord m a).length = m :=
  (sigmaMorphism m).length_wordBlock a

@[simp, grind =]
theorem getElem_sigmaWord (a : ZMod m) (i : ℕ) (h : i < (sigmaWord m a).length) :
    (sigmaWord m a)[i] = a + (i : ZMod m) :=
  (sigmaMorphism m).getElem_wordBlock a i h

/-- The word morphism $\sigma_m : \Sigma_m^* \to \Sigma_m^*$ extending `sigmaWord` by
concatenation. -/
def sigmaExpand (u : List (ZMod m)) : List (ZMod m) := (sigmaMorphism m).expandWord u

/-- Definitional unfolding of `sigmaExpand`. -/
theorem sigmaExpand_def (u : List (ZMod m)) :
    sigmaExpand m u = (sigmaMorphism m).expandWord u := rfl

@[simp, grind =]
theorem sigmaExpand_nil : sigmaExpand m [] = [] :=
  (sigmaMorphism m).expandWord_nil

@[simp, grind =]
theorem sigmaExpand_cons (a : ZMod m) (u : List (ZMod m)) :
    sigmaExpand m (a :: u) = sigmaWord m a ++ sigmaExpand m u :=
  (sigmaMorphism m).expandWord_cons a u

/-- Evaluating `sigmaExpand` on a singleton word `[a]` yields `sigmaWord m a`. -/
theorem sigmaExpand_singleton (a : ZMod m) : sigmaExpand m [a] = sigmaWord m a :=
  (sigmaMorphism m).expandWord_singleton a

@[simp, grind =]
theorem sigmaExpand_append (u v : List (ZMod m)) :
    sigmaExpand m (u ++ v) = sigmaExpand m u ++ sigmaExpand m v :=
  (sigmaMorphism m).expandWord_append u v

@[simp, grind =]
theorem length_sigmaExpand (u : List (ZMod m)) : (sigmaExpand m u).length = m * u.length :=
  (sigmaMorphism m).length_expandWord u

/-- The generalized Thue–Morse infinite word $\mathbf{t}_m = \sigma_m^\infty(0) : \mathbb{N} \to
\mathbb{Z}/m\mathbb{Z}$. -/
def word [NeZero m] : ℕ → ZMod m := (sigmaMorphism m).fixedPoint 0

/-- Definitional unfolding of `word`. -/
theorem word_def [NeZero m] : word m = (sigmaMorphism m).fixedPoint 0 := rfl

/-- The cyclic arc $x|_\ell = x(x+1)\cdots(x+\ell-1) \pmod m$ of length $\ell$ starting at $x$. -/
def cyclicArc (x : ZMod m) (l : ℕ) : List (ZMod m) :=
  (List.range l).map (fun i : ℕ ↦ x + (i : ZMod m))

/-- Definitional unfolding of `cyclicArc`. -/
theorem cyclicArc_def (x : ZMod m) (l : ℕ) :
    cyclicArc m x l = (List.range l).map (fun i : ℕ ↦ x + (i : ZMod m)) := rfl

@[simp, grind =]
theorem length_cyclicArc (x : ZMod m) (l : ℕ) : (cyclicArc m x l).length = l := by
  simp [cyclicArc_def]

@[simp, grind =]
theorem cyclicArc_zero (x : ZMod m) : cyclicArc m x 0 = [] := rfl

@[simp, grind =]
theorem cyclicArc_one (x : ZMod m) : cyclicArc m x 1 = [x] := by
  simp [cyclicArc_def]

@[simp, grind =]
theorem getElem_cyclicArc (x : ZMod m) (l i : ℕ) (hi : i < (cyclicArc m x l).length) :
    (cyclicArc m x l)[i] = x + (i : ZMod m) := by
  simp [cyclicArc_def]

/-- The block $\sigma_m(a)$ equals the length-$m$ cyclic arc $a|_m$. -/
theorem sigmaWord_eq_cyclicArc (a : ZMod m) : sigmaWord m a = cyclicArc m a m := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Splitting a cyclic arc at an intermediate length:
$x|_{l_1 + l_2} = x|_{l_1} (x + l_1)|_{l_2}$. -/
theorem cyclicArc_add (x : ZMod m) (l₁ l₂ : ℕ) :
    cyclicArc m x (l₁ + l₂) = cyclicArc m x l₁ ++ cyclicArc m (x + (l₁ : ZMod m)) l₂ := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_cyclicArc, List.getElem_append]
  split_ifs with h
  · rw [getElem_cyclicArc]
  · rw [getElem_cyclicArc, length_cyclicArc]
    rw [length_cyclicArc] at h
    have hi : l₁ ≤ i := Nat.le_of_not_lt h
    have hcast : ((i - l₁ : ℕ) : ZMod m) = (i : ZMod m) - (l₁ : ZMod m) := Nat.cast_sub hi
    rw [hcast]
    ring

/-- The set $\mathcal{S}$ of proper suffixes of single-letter images $\sigma_m(a)$
(with length $< m$). -/
def properSuffixSet : Set (List (ZMod m)) :=
  {w | (∃ a : ZMod m, w <:+ sigmaWord m a) ∧ w.length < m}

/-- Definitional unfolding of `properSuffixSet`. -/
theorem properSuffixSet_def :
    properSuffixSet m = {w | (∃ a : ZMod m, w <:+ sigmaWord m a) ∧ w.length < m} := rfl

@[simp, grind =]
theorem mem_properSuffixSet_iff {w : List (ZMod m)} :
    w ∈ properSuffixSet m ↔ (∃ a : ZMod m, w <:+ sigmaWord m a) ∧ w.length < m := Iff.rfl

/-- The set $\mathcal{P}$ of proper prefixes of single-letter images $\sigma_m(a)$
(with length $< m$). -/
def properPrefixSet : Set (List (ZMod m)) :=
  {w | (∃ a : ZMod m, w <+: sigmaWord m a) ∧ w.length < m}

/-- Definitional unfolding of `properPrefixSet`. -/
theorem properPrefixSet_def :
    properPrefixSet m = {w | (∃ a : ZMod m, w <+: sigmaWord m a) ∧ w.length < m} := rfl

@[simp, grind =]
theorem mem_properPrefixSet_iff {w : List (ZMod m)} :
    w ∈ properPrefixSet m ↔ (∃ a : ZMod m, w <+: sigmaWord m a) ∧ w.length < m := Iff.rfl

/-- The closed cyclic interval $[c, d] \subseteq \mathbb{Z}/m\mathbb{Z}$ for $c, d \in \Sigma_m$:
$\{c, c+1, \dots, d\}$ when $c.\mathrm{val} \le d.\mathrm{val}$, and
$\{c, \dots, m-1\} \cup \{0, \dots, d\}$ when $c.\mathrm{val} > d.\mathrm{val}$. -/
def cyclicIcc [NeZero m] (c d : ZMod m) : Finset (ZMod m) :=
  Finset.univ.filter fun e : ZMod m ↦ (e - c).val ≤ (d - c).val

/-- Definitional unfolding of `cyclicIcc`. -/
theorem cyclicIcc_def [NeZero m] (c d : ZMod m) :
    cyclicIcc m c d = Finset.univ.filter fun e : ZMod m ↦ (e - c).val ≤ (d - c).val := rfl

@[simp, grind =]
theorem mem_cyclicIcc_iff [NeZero m] {c d e : ZMod m} :
    e ∈ cyclicIcc m c d ↔ (e - c).val ≤ (d - c).val := by
  simp [cyclicIcc_def]

/-- The open cyclic interval $(c, d) = [c, d] \setminus \{c, d\}$. -/
def cyclicIoo [NeZero m] (c d : ZMod m) : Finset (ZMod m) :=
  (cyclicIcc m c d).erase c |>.erase d

/-- Definitional unfolding of `cyclicIoo`. -/
theorem cyclicIoo_def [NeZero m] (c d : ZMod m) :
    cyclicIoo m c d = ((cyclicIcc m c d).erase c).erase d := rfl

@[simp, grind =]
theorem mem_cyclicIoo_iff [NeZero m] {c d e : ZMod m} :
    e ∈ cyclicIoo m c d ↔ e ≠ d ∧ e ≠ c ∧ (e - c).val ≤ (d - c).val := by
  simp [cyclicIoo_def]

/-- The half-open cyclic interval $(c, d] = [c, d] \setminus \{c\}$. -/
def cyclicIoc [NeZero m] (c d : ZMod m) : Finset (ZMod m) :=
  (cyclicIcc m c d).erase c

/-- Definitional unfolding of `cyclicIoc`. -/
theorem cyclicIoc_def [NeZero m] (c d : ZMod m) :
    cyclicIoc m c d = (cyclicIcc m c d).erase c := rfl

@[simp, grind =]
theorem mem_cyclicIoc_iff [NeZero m] {c d e : ZMod m} :
    e ∈ cyclicIoc m c d ↔ e ≠ c ∧ (e - c).val ≤ (d - c).val := by
  simp [cyclicIoc_def]

/-- The half-open cyclic interval $[c, d) = [c, d] \setminus \{d\}$. -/
def cyclicIco [NeZero m] (c d : ZMod m) : Finset (ZMod m) :=
  (cyclicIcc m c d).erase d

/-- Definitional unfolding of `cyclicIco`. -/
theorem cyclicIco_def [NeZero m] (c d : ZMod m) :
    cyclicIco m c d = (cyclicIcc m c d).erase d := rfl

@[simp, grind =]
theorem mem_cyclicIco_iff [NeZero m] {c d e : ZMod m} :
    e ∈ cyclicIco m c d ↔ e ≠ d ∧ (e - c).val ≤ (d - c).val := by
  simp [cyclicIco_def]

/-- The $1$-length boundary word $\partial u = (u_0, u_{|u|-1})$ of a finite word $u$, defined
when $u \ne []$. -/
def boundaryWord {α : Type*} (u : List α) (h : u ≠ []) : α × α :=
  (u.head h, u.getLast h)

/-- Definitional unfolding of `boundaryWord`. -/
theorem boundaryWord_def {α : Type*} (u : List α) (h : u ≠ []) :
    boundaryWord u h = (u.head h, u.getLast h) := rfl

/-- The set $\partial \mathcal{F}_{\mathbf{w}}(n) = \{ (u_0, u_{n-1}) \mid u \in
\mathcal{F}_{\mathbf{w}}(n) \}$ of boundary pairs of length-$n$ factors of $\mathbf{w}$. -/
def boundaryLanguage {α : Type*} (w : ℕ → α) (n : ℕ) : Set (α × α) :=
  {p | ∃ u ∈ InfiniteWord.oneSidedLanguageOfLength w n, ∃ h : u ≠ [], boundaryWord u h = p}

/-- Definitional unfolding of `boundaryLanguage`. -/
theorem boundaryLanguage_def {α : Type*} (w : ℕ → α) (n : ℕ) :
    boundaryLanguage w n =
      {p | ∃ u ∈ InfiniteWord.oneSidedLanguageOfLength w n, ∃ h : u ≠ [], boundaryWord u h = p} :=
  rfl

@[simp, grind =]
theorem mem_boundaryLanguage_iff {α : Type*} {w : ℕ → α} {n : ℕ} {p : α × α} :
    p ∈ boundaryLanguage w n ↔
      ∃ u ∈ InfiniteWord.oneSidedLanguageOfLength w n, ∃ h : u ≠ [], boundaryWord u h = p :=
  Iff.rfl

end Definitions

section WordProperties

variable {m : ℕ} [NeZero m]

/-- The cyclic-shift morphism $\sigma_m$ is prolongable at $0 \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem isProlongable_sigmaMorphism : (sigmaMorphism m).IsProlongable 0 := by
  simp [TauCeti.UniformMorphism.isProlongable_iff]

/-- At index $0$, $\mathbf{t}_m(0) = 0$. -/
@[simp, grind =]
theorem word_zero : word m 0 = 0 :=
  (sigmaMorphism m).fixedPoint_zero 0

/-- Self-similarity recurrence of the generalized Thue–Morse word ($m \ge 2$):
$t_m(m q + r) = t_m(q) + r$ for all $q \in \mathbb{N}$ and $r < m$. -/
theorem word_mul_add (hm : 2 ≤ m) (q : ℕ) {r : ℕ} (hr : r < m) :
    word m (m * q + r) = word m q + (r : ZMod m) := by
  have hp := isProlongable_sigmaMorphism (m := m)
  simpa only [word_def, sigmaMorphism_block] using hp.fixedPoint_mul_add hm ⟨r, hr⟩ q

/-- Scaling invariance: $t_m(m q) = t_m(q)$ for $m \ge 2$. -/
@[simp]
theorem word_mul (hm : 2 ≤ m) (q : ℕ) : word m (m * q) = word m q := by
  simpa using word_mul_add hm q (r := 0) (by omega)

/-- Explicit base-$m$ digit-sum formula for the generalized Thue–Morse word ($m \ge 2$):
$t_m(n) = \sum_{d \in \mathrm{digits}_m(n)} d \pmod m$. -/
theorem word_eq_digits_sum (hm : 2 ≤ m) (n : ℕ) :
    word m n = ((Nat.digits m n).sum : ZMod m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · have hdiv : n / m < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega)
      have hmod : n % m < m := Nat.mod_lt n (by omega)
      have hsplit : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      conv_lhs => rw [hsplit]
      rw [word_mul_add hm (n / m) hmod, ih (n / m) hdiv, Nat.digits_def' hm (Nat.pos_of_ne_zero h0),
        List.sum_cons, Nat.cast_add, add_comm]

/-- Power-shift additivity: for $r < m^k$, $t_m(q \cdot m^k + r) = t_m(q) + t_m(r)$. -/
theorem word_mul_pow_add (hm : 2 ≤ m) (k q : ℕ) {r : ℕ} (hr : r < m ^ k) :
    word m (q * m ^ k + r) = word m q + word m r := by
  induction k generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0; simp
  | succ k ih =>
    have hmod : r % m < m := Nat.mod_lt r (by omega)
    have hdiv : r / m < m ^ k := by
      rw [pow_succ'] at hr
      exact Nat.div_lt_of_lt_mul hr
    have h1 : q * m ^ (k + 1) + r = m * (q * m ^ k + r / m) + r % m := by
      rw [pow_succ']
      have := Nat.div_add_mod r m
      linarith
    have h2 : r = m * (r / m) + r % m := (Nat.div_add_mod r m).symm
    rw [h1, word_mul_add hm _ hmod, ih hdiv]
    conv_rhs => rw [h2, word_mul_add hm _ hmod]
    ring

/-- Evaluation at $m^k - 1$ for $m \ge 2$: $t_m(m^k - 1) = -k \pmod m$. -/
theorem word_pow_sub_one (hm : 2 ≤ m) (k : ℕ) :
    word m (m ^ k - 1) = - (k : ZMod m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 1 ≤ m ^ k := Nat.one_le_pow k m (by omega)
    have hpos1 : 1 ≤ m * m ^ k := Nat.mul_pos (by omega) hpos
    have hsplit : m ^ (k + 1) - 1 = m * (m ^ k - 1) + (m - 1) := by
      rw [pow_succ']
      zify [hpos, (by omega : 1 ≤ m), hpos1]
      ring
    rw [hsplit, word_mul_add hm _ (by omega : m - 1 < m), ih]
    have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hcast, Nat.cast_add, Nat.cast_one]
    ring

/-- The contiguous slice of $\mathbf{t}_m$ at aligned index $m q$ of length $m \ell$ equals
$\sigma_m(\mathrm{infSlice}\,\mathbf{t}_m\,q\,\ell)$. -/
theorem infSlice_word_mul (hm : 2 ≤ m) (q l : ℕ) :
    InfiniteWord.infSlice (word m) (m * q) (m * l) =
      sigmaExpand m (InfiniteWord.infSlice (word m) q l) := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [InfiniteWord.getElem_infSlice]
  have hexp : (sigmaExpand m (InfiniteWord.infSlice (word m) q l))[j]'hj₂ =
      word m (q + j / m) + ((j % m : ℕ) : ZMod m) :=
    ((sigmaMorphism m).getElem_expandWord (InfiniteWord.infSlice (word m) q l) j hj₂).trans
      (by simp only [sigmaMorphism_block, InfiniteWord.getElem_infSlice])
  rw [hexp]
  have hsplit : m * q + j = m * (q + j / m) + j % m := by
    have := Nat.div_add_mod j m
    linarith
  rw [hsplit, word_mul_add hm _ (Nat.mod_lt j (by omega))]

/-- The single block slice at $m q$ of length $m$ is $\sigma_m(t_m(q))$. -/
theorem infSlice_word_block (hm : 2 ≤ m) (q : ℕ) :
    InfiniteWord.infSlice (word m) (m * q) m = sigmaWord m (word m q) := by
  have h := infSlice_word_mul hm q 1
  simpa using h

/-- For $m \ge 2$, $\mathbf{t}_m$ contains no three consecutive equal letters:
it is impossible that $t_m(i) = t_m(i + 1) = t_m(i + 2)$. -/
theorem not_three_consec (hm : 2 ≤ m) (i : ℕ) :
    ¬ (word m i = word m (i + 1) ∧ word m (i + 1) = word m (i + 2)) := by
  have : Fact (1 < m) := ⟨by omega⟩
  have h1_ne : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one] at hv
    exact Nat.one_ne_zero hv
  rintro ⟨h01, h12⟩
  set q := i / m
  set r := i % m
  have hr : r < m := Nat.mod_lt i (by omega)
  have hi : i = m * q + r := (Nat.div_add_mod i m).symm
  by_cases hr1 : r + 1 < m
  · have hi1 : i + 1 = m * q + (r + 1) := by omega
    rw [hi1, hi, word_mul_add hm q hr, word_mul_add hm q hr1, Nat.cast_add, Nat.cast_one] at h01
    have h0 : (0 : ZMod m) = 1 := by linear_combination h01
    exact h1_ne h0.symm
  · have hrm : r = m - 1 := by omega
    have hi1 : i + 1 = m * (q + 1) + 0 := by rw [Nat.mul_add, mul_one]; omega
    have hi2 : i + 2 = m * (q + 1) + 1 := by rw [Nat.mul_add, mul_one]; omega
    rw [hi1, hi2, word_mul_add hm (q + 1) (by omega : 0 < m),
      word_mul_add hm (q + 1) (by omega : 1 < m), Nat.cast_zero, add_zero, Nat.cast_one] at h12
    have h0 : (0 : ZMod m) = 1 := by linear_combination h12
    exact h1_ne h0.symm

/-- Every factor $u \in \mathcal{F}_{\mathbf{t}_m}(n)$ of length $n \ge 3$ satisfies
$|u|_a < |u|$ for every letter $a \in \Sigma_m$ ($m \ge 2$). -/
theorem count_lt_length_of_mem_language (hm : 2 ≤ m) {n : ℕ} (hn : 3 ≤ n) {u : List (ZMod m)}
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n) (a : ZMod m) :
    u.count a < u.length := by
  obtain ⟨i, rfl⟩ := hu
  have hle : (InfiniteWord.infSlice (word m) i n).count a ≤
      (InfiniteWord.infSlice (word m) i n).length := List.count_le_length
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hall : ∀ x ∈ InfiniteWord.infSlice (word m) i n, x = a := fun x hx ↦
    (List.count_eq_length.mp heq x hx).symm
  have h0lt : 0 < (InfiniteWord.infSlice (word m) i n).length := by simp; omega
  have h1lt : 1 < (InfiniteWord.infSlice (word m) i n).length := by simp; omega
  have h2lt : 2 < (InfiniteWord.infSlice (word m) i n).length := by simp; omega
  have h0 : word m i = a := by
    have := hall ((InfiniteWord.infSlice (word m) i n)[0]'h0lt) (List.getElem_mem h0lt)
    simpa [InfiniteWord.getElem_infSlice] using this
  have h1 : word m (i + 1) = a := by
    have := hall ((InfiniteWord.infSlice (word m) i n)[1]'h1lt) (List.getElem_mem h1lt)
    simpa [InfiniteWord.getElem_infSlice] using this
  have h2 : word m (i + 2) = a := by
    have := hall ((InfiniteWord.infSlice (word m) i n)[2]'h2lt) (List.getElem_mem h2lt)
    simpa [InfiniteWord.getElem_infSlice] using this
  exact not_three_consec hm i ⟨h0.trans h1.symm, h1.trans h2.symm⟩

/-- Recognizability of $\sigma_m$: if $\sigma_m(u)$ occurs as the slice of $\mathbf{t}_m$ at
index $i$ and $|u| \ge 2$, then $m \mid i$ and $u = \mathrm{infSlice}\,\mathbf{t}_m\,(i/m)\,|u|$. -/
theorem dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand (hm : 2 ≤ m) {i : ℕ} {u : List (ZMod m)}
    (hu : 2 ≤ u.length)
    (heq : InfiniteWord.infSlice (word m) i (m * u.length) = sigmaExpand m u) :
    m ∣ i ∧ u = InfiniteWord.infSlice (word m) (i / m) u.length := by
  have hget : ∀ j (hj : j < m * u.length),
      word m (i + j) =
        u[j / m]'(by exact (Nat.div_lt_iff_lt_mul (by omega)).2 (mul_comm m _ ▸ hj)) +
          ((j % m : ℕ) : ZMod m) := by
    intro j hj
    have h1 := congrArg (·[j]?) heq
    have hj1 : j < (InfiniteWord.infSlice (word m) i (m * u.length)).length := by simpa using hj
    have hj2 : j < (sigmaExpand m u).length := by simpa using hj
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, Option.some.injEq] at h1
    rw [InfiniteWord.getElem_infSlice] at h1
    have h2 : (sigmaExpand m u)[j]'hj2 =
        u[j / m]'(by exact (Nat.div_lt_iff_lt_mul (by omega)).2 (mul_comm m _ ▸ hj)) +
          ((j % m : ℕ) : ZMod m) :=
      (sigmaMorphism m).getElem_expandWord u j hj2
    exact h1.trans h2
  have hdvd : m ∣ i := by
    by_contra hndvd
    set q := i / m
    set s := i % m
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hs_lt : s < m := Nat.mod_lt i (by omega)
    have hi : i = m * q + s := (Nat.div_add_mod i m).symm
    have hstep : ∀ k (hk : k < 2), word m (q + k) = word m (q + k + 1) := by
      intro k hk
      set j₁ := k * m + (m - s - 1)
      set j₂ := k * m + (m - s)
      have hkm_le : (k + 1) * m ≤ m * u.length := by
        rw [mul_comm m u.length]
        exact Nat.mul_le_mul_right m (by omega)
      have hj₁_lt : j₁ < m * u.length := by
        have : j₁ < (k + 1) * m := by rw [Nat.add_one_mul]; omega
        exact lt_of_lt_of_le this hkm_le
      have hj₂_lt : j₂ < m * u.length := by
        have : j₂ < (k + 1) * m := by rw [Nat.add_one_mul]; omega
        exact lt_of_lt_of_le this hkm_le
      have hj₁_div : j₁ / m = k := by
        rw [show j₁ = m * k + (m - s - 1) by ring, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hj₂_div : j₂ / m = k := by
        rw [show j₂ = m * k + (m - s) by ring, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hj₁_mod : j₁ % m = m - s - 1 := by
        rw [show j₁ = m * k + (m - s - 1) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hj₂_mod : j₂ % m = m - s := by
        rw [show j₂ = m * k + (m - s) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h1 := hget j₁ hj₁_lt
      have h2 := hget j₂ hj₂_lt
      have hpos1 : i + j₁ = m * (q + k) + (m - 1) := by
        rw [hi, Nat.mul_add]; simp only [j₁]; rw [mul_comm k m]; omega
      have hpos2 : i + j₂ = m * (q + k + 1) + 0 := by
        rw [hi, Nat.mul_add, Nat.mul_add, mul_one]; simp only [j₂]; rw [mul_comm k m]; omega
      rw [hpos1, word_mul_add hm (q + k) (by omega : m - 1 < m)] at h1
      rw [hpos2, word_mul_add hm (q + k + 1) (by omega : 0 < m), Nat.cast_zero, add_zero] at h2
      have hdiff : word m (q + k + 1) - (word m (q + k) + ((m - 1 : ℕ) : ZMod m)) = 1 := by
        rw [h2, h1]
        have hu_eq : u[j₂ / m]'(by omega) = u[j₁ / m]'(by omega) := by congr 1; omega
        rw [hu_eq, hj₁_mod, hj₂_mod]
        have hcast : ((m - s : ℕ) : ZMod m) = ((m - s - 1 : ℕ) : ZMod m) + 1 := by
          have heq_nat : m - s = (m - s - 1) + 1 := by omega
          conv_lhs => rw [heq_nat]
          rw [Nat.cast_add, Nat.cast_one]
        rw [hcast]
        ring
      have hm1 : ((m - 1 : ℕ) : ZMod m) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [hm1] at hdiff
      have hzero : word m (q + k + 1) - word m (q + k) = 0 := by
        linear_combination hdiff
      exact (sub_eq_zero.mp hzero).symm
    exact not_three_consec hm q ⟨hstep 0 (by omega), hstep 1 (by omega)⟩
  refine ⟨hdvd, ?_⟩
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [InfiniteWord.getElem_infSlice]
  have hkm : m * k < m * u.length := Nat.mul_lt_mul_of_pos_left hk₁ (by omega)
  have hg := hget (m * k) hkm
  have hi_eq : i = m * (i / m) := (Nat.mul_div_cancel' hdvd).symm
  have hidx : i + m * k = m * (i / m + k) := by rw [Nat.mul_add, ← hi_eq]
  have hdivk : m * k / m = k := Nat.mul_div_right k (by omega)
  have hget_k : u[m * k / m]'(by omega) = u[k]'hk₁ := by congr 1
  rw [hidx, word_mul hm, hget_k, Nat.mul_mod_right, Nat.cast_zero, add_zero] at hg
  exact hg.symm

/-- Recognizability consequence: if $\alpha \sigma_m(u) \beta \in \mathcal{F}_{\mathbf{t}_m}(n)$
with $|u| \ge 2$, then $u \in \mathcal{F}_{\mathbf{t}_m}(|u|)$. -/
theorem mem_language_of_append_sigmaExpand_mem_language (hm : 2 ≤ m)
    {α β u : List (ZMod m)} (hu : 2 ≤ u.length) {n : ℕ}
    (hmem : α ++ sigmaExpand m u ++ β ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n) :
    u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) u.length := by
  obtain ⟨i, hi⟩ := hmem
  have hmid : InfiniteWord.infSlice (word m) (i + α.length) (m * u.length) = sigmaExpand m u := by
    have hdrop := congrArg (List.drop α.length) hi
    rw [InfiniteWord.infSlice_drop, List.append_assoc, List.drop_left] at hdrop
    have htake := congrArg (List.take (m * u.length)) hdrop
    have hlen : α.length + m * u.length + β.length = n := by
      have := congrArg List.length hi
      simpa only [InfiniteWord.length_infSlice, List.length_append, length_sigmaExpand] using
        this.symm
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (by omega)] at htake
    have htake_rhs : (sigmaExpand m u ++ β).take (m * u.length) = sigmaExpand m u := by
      rw [← length_sigmaExpand m u, List.take_left]
    rw [htake_rhs] at htake
    exact htake
  obtain ⟨_, hu_eq⟩ := dvd_and_eq_infSlice_of_infSlice_eq_sigmaExpand hm hu hmid
  exact ⟨(i + α.length) / m, hu_eq.symm⟩

/-- Every ordered pair $(a, b) \in \Sigma_m^2$ occurs as the first-and-last boundary pair of some
factor of $\mathbf{t}_m$ of length $n$ ($m \ge 2$, $n \ge 2$). -/
theorem boundaryLanguage_eq_univ (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) :
    boundaryLanguage (word m) n = Set.univ := by
  ext ⟨a, b⟩
  simp only [Set.mem_univ, iff_true, mem_boundaryLanguage_iff]
  set d := n - 1
  have hd : 1 ≤ d := by omega
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, d < m ^ k₀ := by
    refine ⟨d, ?_⟩
    exact lt_of_lt_of_le (Nat.lt_two_pow_self (n := d)) (Nat.pow_le_pow_left hm d)
  set c0 : ZMod m := 1 - word m (m ^ k₀ - d)
  set r : ℕ := ((b - a) - c0).val
  have hr_lt : r < m := ZMod.val_lt _
  have hmk_le : d ≤ m ^ k₀ := hk₀.le
  have hmk_pos : 1 ≤ m ^ k₀ := Nat.one_le_pow k₀ m (by omega)
  have hpow_le : d ≤ m ^ (k₀ + r) := by
    calc d ≤ m ^ k₀ := hmk_le
      _ ≤ m ^ (k₀ + r) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right k₀ r)
  set i₁ := m ^ (k₀ + r) - d
  have hi₁_lt : i₁ < m ^ (k₀ + r) := Nat.sub_lt (Nat.pow_pos (by omega)) hd
  have hi₁_split : i₁ = (m ^ r - 1) * m ^ k₀ + (m ^ k₀ - d) := by
    have h1 : 1 ≤ m ^ r := Nat.one_le_pow r m (by omega)
    have h2 : m ^ (k₀ + r) = m ^ r * m ^ k₀ := by rw [pow_add, mul_comm]
    change m ^ (k₀ + r) - d = (m ^ r - 1) * m ^ k₀ + (m ^ k₀ - d)
    zify [hpow_le, h1, hmk_le]
    have h2Z : ((m ^ (k₀ + r) : ℕ) : ℤ) = (m : ℤ) ^ r * (m : ℤ) ^ k₀ := by
      rw [h2]; push_cast; rfl
    push_cast at h2Z ⊢
    rw [h2Z]; ring
  have hsub_lt : m ^ k₀ - d < m ^ k₀ := Nat.sub_lt (Nat.pow_pos (by omega)) hd
  have hti₁ : word m i₁ = - (r : ZMod m) + word m (m ^ k₀ - d) := by
    rw [hi₁_split, word_mul_pow_add hm k₀ (m ^ r - 1) hsub_lt, word_pow_sub_one hm r]
  have hti₁_add : word m (i₁ + d) = 1 := by
    rw [Nat.sub_add_cancel hpow_le]
    have hpow_eq : m ^ (k₀ + r) = 1 * m ^ (k₀ + r) + 0 := by ring
    rw [hpow_eq, word_mul_pow_add hm (k₀ + r) 1 (Nat.pow_pos (by omega)), word_zero, add_zero]
    have h1eq : (1 : ℕ) = m * 0 + 1 := by ring
    rw [h1eq, word_mul_add hm 0 (by omega : 1 < m), word_zero, zero_add, Nat.cast_one]
  have hdiff : word m (i₁ + d) - word m i₁ = b - a := by
    rw [hti₁_add, hti₁]
    have hrcast : (r : ZMod m) = (b - a) - c0 := ZMod.natCast_zmod_val _
    rw [hrcast]
    simp only [c0]
    ring
  set L := k₀ + r + 1
  have hi₁_add_lt : i₁ + d < m ^ L := by
    rw [Nat.sub_add_cancel hpow_le, pow_succ]
    exact lt_mul_of_one_lt_right (Nat.pow_pos (by omega)) (by omega)
  have hi₁_lt_L : i₁ < m ^ L := lt_of_le_of_lt (Nat.le_add_right i₁ d) hi₁_add_lt
  set q : ℕ := (a - word m i₁).val
  have hq_lt : q < m := ZMod.val_lt _
  have htq : word m q = a - word m i₁ := by
    have hq_eq : q = m * 0 + q := by ring
    rw [hq_eq, word_mul_add hm 0 hq_lt, word_zero, zero_add, ZMod.natCast_zmod_val]
  set i := q * m ^ L + i₁
  have hti : word m i = a := by
    rw [word_mul_pow_add hm L q hi₁_lt_L, htq]
    ring
  have hti_d : word m (i + d) = b := by
    rw [show i + d = q * m ^ L + (i₁ + d) by ring, word_mul_pow_add hm L q hi₁_add_lt, htq]
    have := congrArg (fun x ↦ x + (a - word m i₁) + word m i₁) hdiff
    ring_nf at this ⊢
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  have hne_slice : InfiniteWord.infSlice (word m) i n ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [InfiniteWord.length_infSlice, List.length_nil] at this
    omega
  refine ⟨InfiniteWord.infSlice (word m) i n, ⟨i, rfl⟩, hne_slice, ?_⟩
  rw [boundaryWord_def]
  refine Prod.ext ?_ ?_
  · rw [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero]
    exact hti
  · rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice]
    simpa [InfiniteWord.length_infSlice, d] using hti_d

end WordProperties

section CyclicIntervalAndBlockLemmas

variable {m : ℕ}

/-- Every factor $\gamma$ of $\sigma_m(a)$ equals a cyclic arc $x|_{|\gamma|}$ for some
$x \in \Sigma_m$. -/
theorem exists_cyclicArc_of_infix_sigmaWord {a : ZMod m} {γ : List (ZMod m)}
    (hγ : γ <:+: sigmaWord m a) :
    ∃ x : ZMod m, γ = cyclicArc m x γ.length := by
  obtain ⟨p, s, hps⟩ := hγ
  refine ⟨a + (p.length : ZMod m), ?_⟩
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_cyclicArc]
  have hidx : p.length + i < (sigmaWord m a).length := by
    rw [← hps, List.length_append, List.length_append]; omega
  have hget := congrArg (·[p.length + i]?) hps
  rw [List.getElem?_eq_getElem (by rw [List.length_append, List.length_append]; omega),
    List.getElem?_eq_getElem hidx, Option.some.injEq, getElem_sigmaWord] at hget
  have hleft : (p ++ γ ++ s)[p.length + i]'(by rw [List.length_append, List.length_append]; omega) =
      γ[i]'hi₁ := by
    have h1 : (p ++ γ ++ s)[p.length + i]'(by rw [List.length_append, List.length_append]; omega) =
        (p ++ γ)[p.length + i]'(by rw [List.length_append]; omega) :=
      List.getElem_append_left (by rw [List.length_append]; omega)
    rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  rw [hleft] at hget
  rw [hget, Nat.cast_add, add_assoc]

/-- Every suffix of $\sigma_m(a)$ of length $\ell \le m$ equals $(a + (m - \ell))|_\ell$. -/
theorem eq_cyclicArc_of_suffix_sigmaWord {a : ZMod m} {w : List (ZMod m)}
    (hw : w <:+ sigmaWord m a) :
    w = cyclicArc m (a - (w.length : ZMod m)) w.length := by
  obtain ⟨p, hp⟩ := hw
  have hlen : p.length + w.length = m := by
    have := congrArg List.length hp
    simpa [List.length_append, length_sigmaWord] using this
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_cyclicArc]
  have hget := congrArg (·[p.length + i]?) hp
  have hidx : p.length + i < (sigmaWord m a).length := by
    rw [length_sigmaWord]; omega
  rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
    List.getElem?_eq_getElem hidx, Option.some.injEq,
    List.getElem_append_right (Nat.le_add_right _ _), getElem_sigmaWord] at hget
  have hidx_sub : w[p.length + i - p.length]'(by omega) = w[i]'hi₁ := by congr 1; omega
  rw [hidx_sub] at hget
  rw [hget]
  have hp_cast : (p.length : ZMod m) = - (w.length : ZMod m) := by
    have hsum : ((p.length + w.length : ℕ) : ZMod m) = 0 := by
      rw [hlen, ZMod.natCast_self]
    rw [Nat.cast_add] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  rw [Nat.cast_add, hp_cast]
  ring

/-- Every prefix of $\sigma_m(a)$ equals $a|_{|w|}$. -/
theorem eq_cyclicArc_of_prefix_sigmaWord {a : ZMod m} {w : List (ZMod m)}
    (hw : w <+: sigmaWord m a) :
    w = cyclicArc m a w.length := by
  obtain ⟨s, hs⟩ := hw
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_cyclicArc]
  have hget := congrArg (·[i]?) hs
  have hidx : i < (sigmaWord m a).length := by
    rw [← hs, List.length_append]; omega
  rw [List.getElem?_eq_getElem (by rw [List.length_append]; omega),
    List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
  rw [List.getElem_append_left hi₁, getElem_sigmaWord] at hget
  exact hget

/-- For $\ell \le m$, $x|_\ell$ is a prefix of $\sigma_m(x)$. -/
theorem cyclicArc_isPrefix_sigmaWord (x : ZMod m) {l : ℕ} (hl : l ≤ m) :
    cyclicArc m x l <+: sigmaWord m x := by
  refine ⟨cyclicArc m (x + (l : ZMod m)) (m - l), ?_⟩
  rw [← cyclicArc_add, Nat.add_sub_of_le hl, sigmaWord_eq_cyclicArc]

/-- For $\ell \le m$, $x|_\ell$ is a suffix of $\sigma_m(x + \ell)$. -/
theorem cyclicArc_isSuffix_sigmaWord (x : ZMod m) {l : ℕ} (hl : l ≤ m) :
    cyclicArc m x l <:+ sigmaWord m (x + (l : ZMod m)) := by
  refine ⟨cyclicArc m (x + (l : ZMod m)) (m - l), ?_⟩
  have hx : x + (l : ZMod m) + ((m - l : ℕ) : ZMod m) = x := by
    rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hl, ZMod.natCast_self, add_zero]
  have hsplit := cyclicArc_add m (x + (l : ZMod m)) (m - l) l
  rw [Nat.sub_add_cancel hl, hx, ← sigmaWord_eq_cyclicArc] at hsplit
  exact hsplit.symm

/-- A cyclic arc $x|_\ell$ with $\ell \le m$ has no duplicate letters. -/
theorem nodup_cyclicArc (x : ZMod m) {l : ℕ} (hl : l ≤ m) :
    (cyclicArc m x l).Nodup := by
  rw [cyclicArc_def, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hcast : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  exact hv

/-- Count of a letter $c$ in a cyclic arc $x|_\ell$ ($\ell \le m$):
$|x|_\ell|_c = 1$ if $(c - x).\mathrm{val} < \ell$ and $0$ otherwise. -/
theorem count_cyclicArc [NeZero m] (x c : ZMod m) {l : ℕ} (hl : l ≤ m) :
    (cyclicArc m x l).count c = if (c - x).val < l then 1 else 0 := by
  have hnd := nodup_cyclicArc (m := m) x hl
  split_ifs with hlt
  · rw [List.count_eq_one_of_mem hnd]
    rw [cyclicArc_def, List.mem_map]
    refine ⟨(c - x).val, List.mem_range.mpr hlt, ?_⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · rw [List.count_eq_zero]
    rw [cyclicArc_def, List.mem_map]
    rintro ⟨i, hi, hic⟩
    rw [List.mem_range] at hi
    have hsub : c - x = (i : ZMod m) := by rw [← hic, add_sub_cancel_left]
    have hv : (c - x).val = i := by
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- In particular, every letter appears exactly once in $\sigma_m(a)$. -/
@[simp, grind =]
theorem count_sigmaWord [NeZero m] (a c : ZMod m) : (sigmaWord m a).count c = 1 := by
  rw [sigmaWord_eq_cyclicArc, count_cyclicArc a c le_rfl, ite_eq_left (ZMod.val_lt _)]

/-- Consequently, $|\sigma_m(u)|_c = |u|$ for every word $u$ and every letter $c$. -/
@[simp, grind =]
theorem count_sigmaExpand [NeZero m] (u : List (ZMod m)) (c : ZMod m) :
    (sigmaExpand m u).count c = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [sigmaExpand_cons, List.count_append, count_sigmaWord, ih, List.length_cons, add_comm]

/-- Pair binomial coefficient inside a cyclic arc $x|_\ell$ ($\ell \le m$) for distinct $c \ne d$:
$\binom{x|_\ell}{[c, d]} = 1$ iff $(c - x).\mathrm{val} < (d - x).\mathrm{val} < \ell$,
and $0$ otherwise. -/
theorem wordBinom_pair_cyclicArc [NeZero m] (x : ZMod m) {l : ℕ} (hl : l ≤ m)
    {c d : ZMod m} (hcd : c ≠ d) :
    List.wordBinom (cyclicArc m x l) [c, d] =
      if (c - x).val < (d - x).val ∧ (d - x).val < l then 1 else 0 := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    have hl' : l ≤ m := Nat.le_of_succ_le hl
    have hcons : cyclicArc m x (l + 1) = x :: cyclicArc m (x + 1) l := by
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      cases i with
      | zero => simp
      | succ i =>
        simp only [getElem_cyclicArc, List.getElem_cons_succ, Nat.cast_add, Nat.cast_one]
        ring
    rw [hcons, List.wordBinom_cons_cons, ih (x + 1) hl', List.wordBinom_singleton,
      count_cyclicArc (x + 1) d hl']
    by_cases hxc : x = c
    · subst hxc
      have hdx_ne : d - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
      have hdx_pos : 0 < (d - x).val := Nat.pos_of_ne_zero fun h0 ↦
        hdx_ne (by rw [← ZMod.natCast_zmod_val (d - x), h0, Nat.cast_zero])
      have hdx_sub : (d - (x + 1)).val = (d - x).val - 1 := by
        have heq : d - (x + 1) = (((d - x).val - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hdx_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
      have hcx_sub : (x - (x + 1)).val = m - 1 := by
        have heq : x - (x + 1) = ((m - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self, Nat.cast_one]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)]
      have hcx_val : (x - x).val = 0 := by simp
      have hnot : ¬ ((x - (x + 1)).val < (d - (x + 1)).val ∧ (d - (x + 1)).val < l) := by
        rw [hcx_sub]; omega
      rw [ite_eq_right hnot, zero_add, ite_eq_left rfl, hdx_sub, hcx_val]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    · have hcx_ne : c - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxc)
      have hcx_pos : 0 < (c - x).val := Nat.pos_of_ne_zero fun h0 ↦
        hcx_ne (by rw [← ZMod.natCast_zmod_val (c - x), h0, Nat.cast_zero])
      have hcx_sub : (c - (x + 1)).val = (c - x).val - 1 := by
        have heq : c - (x + 1) = (((c - x).val - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hcx_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (c - x); omega)]
      rw [ite_eq_right hxc, add_zero]
      by_cases hxd : x = d
      · subst hxd
        have hdx_val : (x - x).val = 0 := by simp
        have hdx_sub : (x - (x + 1)).val = m - 1 := by
          have heq : x - (x + 1) = ((m - 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self, Nat.cast_one]; ring
          rw [heq, ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)]
        rw [ite_eq_right (by rw [hdx_sub]; omega), ite_eq_right (by rw [hdx_val]; omega)]
      · have hdx_ne : d - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxd)
        have hdx_pos : 0 < (d - x).val := Nat.pos_of_ne_zero fun h0 ↦
          hdx_ne (by rw [← ZMod.natCast_zmod_val (d - x), h0, Nat.cast_zero])
        have hdx_sub : (d - (x + 1)).val = (d - x).val - 1 := by
          have heq : d - (x + 1) = (((d - x).val - 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_sub hdx_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
          rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
        rw [hcx_sub, hdx_sub]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl

/-- Specialization to a full block $\sigma_m(x)$: for $c \ne d$,
$\binom{\sigma_m(x)}{[c, d]} = 1$ iff $x \in (d, c]$, and $0$ otherwise. -/
theorem wordBinom_pair_sigmaWord [NeZero m] (x : ZMod m) {c d : ZMod m} (hcd : c ≠ d) :
    List.wordBinom (sigmaWord m x) [c, d] = if x ∈ cyclicIoc m d c then 1 else 0 := by
  rw [sigmaWord_eq_cyclicArc, wordBinom_pair_cyclicArc x le_rfl hcd]
  have hiff : ((c - x).val < (d - x).val ∧ (d - x).val < m) ↔ x ∈ cyclicIoc m d c := by
    rw [mem_cyclicIoc_iff]
    constructor
    · rintro ⟨hlt, _⟩
      have hxd : x ≠ d := by
        rintro rfl; simp at hlt
      refine ⟨hxd, ?_⟩
      have hxd_pos : 0 < (d - x).val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hxd_val : (x - d).val = m - (d - x).val := by
        have heq : x - d = ((m - (d - x).val : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
      have hcd_val : (c - d).val = m - ((d - x).val - (c - x).val) := by
        have hpos : 0 < (d - x).val - (c - x).val := by omega
        have heq : c - d = ((m - ((d - x).val - (c - x).val) : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (by have := ZMod.val_lt (d - x); omega),
            Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
      rw [hxd_val, hcd_val]; omega
    · rintro ⟨hxd, hle⟩
      refine ⟨?_, ZMod.val_lt _⟩
      have hxd_pos : 0 < (x - d).val := Nat.pos_of_ne_zero fun h0 ↦
        hxd (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (x - d), h0, Nat.cast_zero]))
      have hdx_val : (d - x).val = m - (x - d).val := by
        have heq : d - x = ((m - (x - d).val : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (x - d); omega)]
      have hcx_val : (c - x).val = (c - d).val - (x - d).val := by
        have heq : c - x = (((c - d).val - (x - d).val : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (c - d); omega)]
      rw [hdx_val, hcx_val]
      have := ZMod.val_lt (c - d)
      omega
  by_cases h : x ∈ cyclicIoc m d c
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- If $\alpha \prec \sigma_m(a)$ and $\beta \prec \sigma_m(b)$ have lengths strictly less than $m$,
then $\alpha \sim_1 \beta$ if and only if $\alpha = \beta$. -/
theorem eq_of_binomialEquiv_one_of_infix_sigmaWord [NeZero m] {a b : ZMod m}
    {α β : List (ZMod m)} (hα : α <:+: sigmaWord m a) (hβ : β <:+: sigmaWord m b)
    (hαlen : α.length < m) (hβlen : β.length < m) :
    List.BinomialEquiv 1 α β ↔ α = β := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ List.BinomialEquiv.refl 1 α⟩
  have hlen : α.length = β.length := heq.length_eq le_rfl
  obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord hα
  obtain ⟨y, hy⟩ := exists_cyclicArc_of_infix_sigmaWord hβ
  by_cases h0 : α.length = 0
  · rw [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp (hlen.symm.trans h0)]
  · have hpos : 0 < α.length := Nat.pos_of_ne_zero h0
    have hxy : x = y := by
      by_contra hne
      have hcount : ∀ c : ZMod m, (cyclicArc m x α.length).count c =
          (cyclicArc m y α.length).count c := by
        intro c
        have hc := heq.count_eq le_rfl c
        rw [← hx, hlen, ← hy]
        exact hc
      have hiff : ∀ c : ZMod m, (c - x).val < α.length ↔ (c - y).val < α.length := by
        intro c
        have hc := hcount c
        rw [count_cyclicArc x c hαlen.le, count_cyclicArc y c hαlen.le] at hc
        by_cases h1 : (c - x).val < α.length <;> by_cases h2 : (c - y).val < α.length <;>
          simp [h1, h2] at hc ⊢
      have hx_in : (x - y).val < α.length := (hiff x).mp (by simpa using hpos)
      have hxy_pos : 0 < (x - y).val := Nat.pos_of_ne_zero fun h0' ↦
        hne (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (x - y), h0', Nat.cast_zero]))
      have hxm1_in : ((x - 1) - y).val < α.length := by
        have heq' : (x - 1) - y = (((x - y).val - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hxy_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
        rw [heq', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (x - y); omega)]
        omega
      have hxm1_out : ¬ (((x - 1) - x).val < α.length) := by
        have heq' : (x - 1) - x = ((m - 1 : ℕ) : ZMod m) := by
          rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one]; ring
        rw [heq', ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)]
        omega
      exact hxm1_out ((hiff (x - 1)).mpr hxm1_in)
    rw [hx, hy, hxy, hlen]

/-- For every factor $\gamma \prec \sigma_m(a)$, every letter occurs at most once in $\gamma$. -/
theorem count_le_one_of_infix_sigmaWord [NeZero m] {a : ZMod m} {γ : List (ZMod m)}
    (hγ : γ <:+: sigmaWord m a) (c : ZMod m) : γ.count c ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord hγ
  have hlen : γ.length ≤ m := by
    have := hγ.length_le
    simpa using this
  rw [hx, count_cyclicArc x c hlen]
  split_ifs <;> omega

/-- If $\gamma \prec \sigma_m(a)$ contains distinct letters $c \ne d$ with $|\gamma|_c = |\gamma|_d
= 1$, then exactly one of $\binom{\gamma}{[c, d]}$ and $\binom{\gamma}{[d, c]}$ equals $1$ and the
other equals $0$. -/
theorem wordBinom_pair_or_swap_of_infix_sigmaWord [NeZero m] {a : ZMod m} {γ : List (ZMod m)}
    (hγ : γ <:+: sigmaWord m a) {c d : ZMod m} (hcd : c ≠ d)
    (hc : γ.count c = 1) (hd : γ.count d = 1) :
    (List.wordBinom γ [c, d] = 1 ∧ List.wordBinom γ [d, c] = 0) ∨
      (List.wordBinom γ [c, d] = 0 ∧ List.wordBinom γ [d, c] = 1) := by
  obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord hγ
  have hlen : γ.length ≤ m := by simpa using hγ.length_le
  have hsum := List.wordBinom_pair_add_swap γ hcd
  rw [hc, hd, mul_one] at hsum
  have h1 : List.wordBinom γ [c, d] =
      if (c - x).val < (d - x).val ∧ (d - x).val < γ.length then 1 else 0 := by
    conv_lhs => rw [hx]
    exact wordBinom_pair_cyclicArc x hlen hcd
  have h2 : List.wordBinom γ [d, c] =
      if (d - x).val < (c - x).val ∧ (c - x).val < γ.length then 1 else 0 := by
    conv_lhs => rw [hx]
    exact wordBinom_pair_cyclicArc x hlen hcd.symm
  rw [h1, h2] at hsum ⊢
  split_ifs at hsum ⊢ <;> omega

/-- If $\gamma \prec \sigma_m(a)$ and $\binom{\gamma}{[c, d]} = 1$ with $c \ne d$, then
$|\gamma|_e = 1$ for every $e \in [c, d]$. -/
theorem count_eq_one_of_mem_cyclicIcc [NeZero m] {a : ZMod m} {γ : List (ZMod m)}
    (hγ : γ <:+: sigmaWord m a) {c d : ZMod m} (hcd : c ≠ d)
    (hbin : List.wordBinom γ [c, d] = 1) {e : ZMod m} (he : e ∈ cyclicIcc m c d) :
    γ.count e = 1 := by
  obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord hγ
  have hlen : γ.length ≤ m := by simpa using hγ.length_le
  have hbin' : List.wordBinom (cyclicArc m x γ.length) [c, d] = 1 := by
    rw [← hx]; exact hbin
  rw [wordBinom_pair_cyclicArc x hlen hcd] at hbin'
  have hord : (c - x).val < (d - x).val ∧ (d - x).val < γ.length := by
    by_contra h
    rw [ite_eq_right h] at hbin'; omega
  rw [mem_cyclicIcc_iff] at he
  have hcnt_eq : γ.count e = (cyclicArc m x γ.length).count e := by rw [← hx]
  rw [hcnt_eq, count_cyclicArc x e hlen, ite_eq_left]
  have hdc : (d - c).val = (d - x).val - (c - x).val := by
    have h1 : d - c = (((d - x).val - (c - x).val : ℕ) : ZMod m) := by
      rw [Nat.cast_sub hord.1.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [h1, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
  have hex : (e - x).val = (c - x).val + (e - c).val := by
    have h1 : e - x = (((c - x).val + (e - c).val : ℕ) : ZMod m) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [h1, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
  omega

/-- If $\gamma \prec \sigma_m(a)$, $\binom{\gamma}{[c, d]} = 1$ ($c \ne d$), and $|\gamma| < m$,
then $(d, c)$ is nonempty and contains some letter $e \in (d, c)$ with $|\gamma|_e = 0$. -/
theorem exists_mem_cyclicIoo_count_zero [NeZero m] {a : ZMod m} {γ : List (ZMod m)}
    (hγ : γ <:+: sigmaWord m a) {c d : ZMod m} (hcd : c ≠ d)
    (hbin : List.wordBinom γ [c, d] = 1) (hγlen : γ.length < m) :
    ∃ e ∈ cyclicIoo m d c, γ.count e = 0 := by
  obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord hγ
  have hbin' : List.wordBinom (cyclicArc m x γ.length) [c, d] = 1 := by
    rw [← hx]; exact hbin
  rw [wordBinom_pair_cyclicArc x hγlen.le hcd] at hbin'
  have hord : (c - x).val < (d - x).val ∧ (d - x).val < γ.length := by
    by_contra h
    rw [ite_eq_right h] at hbin'; omega
  refine ⟨x + (γ.length : ZMod m), ?_, ?_⟩
  · rw [mem_cyclicIoo_iff]
    have hcd_val : (c - d).val = m - ((d - x).val - (c - x).val) := by
      have h1 : c - d = ((m - ((d - x).val - (c - x).val) : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (by have := ZMod.val_lt (d - x); omega),
          Nat.cast_sub hord.1.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]; ring
      rw [h1, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
    have hed_val : (x + (γ.length : ZMod m) - d).val = γ.length - (d - x).val := by
      have h1 : x + (γ.length : ZMod m) - d = ((γ.length - (d - x).val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hord.2.le, ZMod.natCast_zmod_val]; ring
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hv := congrArg (fun z ↦ (z - x).val) h
      simp only [add_sub_cancel_left] at hv
      rw [ZMod.val_natCast_of_lt hγlen] at hv
      omega
    · intro h
      have hv := congrArg (fun z ↦ (z - x).val) h
      simp only [add_sub_cancel_left] at hv
      rw [ZMod.val_natCast_of_lt hγlen] at hv
      omega
    · rw [hed_val, hcd_val]
      omega
  · have hcnt : γ.count (x + (γ.length : ZMod m)) =
        (cyclicArc m x γ.length).count (x + (γ.length : ZMod m)) := by rw [← hx]
    rw [hcnt, count_cyclicArc x (x + (γ.length : ZMod m)) hγlen.le, add_sub_cancel_left,
      ZMod.val_natCast_of_lt hγlen, ite_eq_right (lt_irrefl _)]

/-- For $c \ne d$, the closed cyclic intervals $[c, d]$ and $[d, c]$ cover
$\mathbb{Z}/m\mathbb{Z}$. -/
theorem mem_cyclicIcc_or_mem_cyclicIcc_swap [NeZero m] {c d : ZMod m} (hcd : c ≠ d) (e : ZMod m) :
    e ∈ cyclicIcc m c d ∨ e ∈ cyclicIcc m d c := by
  simp only [mem_cyclicIcc_iff]
  by_cases h1 : (e - c).val ≤ (d - c).val
  · exact Or.inl h1
  · right
    have hgt : (d - c).val < (e - c).val := Nat.lt_of_not_ge h1
    have hdc_pos : 0 < (d - c).val := Nat.pos_of_ne_zero fun h0 ↦
      hcd (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (d - c), h0, Nat.cast_zero])).symm
    have hed_val : (e - d).val = (e - c).val - (d - c).val := by
      have heq : e - d = (((e - c).val - (d - c).val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hgt.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (e - c); omega)]
    have hcd_val : (c - d).val = m - (d - c).val := by
      have heq : c - d = ((m - (d - c).val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring
      rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - c); omega)]
    rw [hed_val, hcd_val]
    have := ZMod.val_lt (e - c)
    omega

/-- Total sum of letter counts over `ZMod m` equals the word length. -/
theorem sum_count_univ [NeZero m] (u : List (ZMod m)) :
    ∑ x : ZMod m, u.count x = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons, beq_iff_eq]
    congr 1
    simp

/-- If $\alpha \prec \sigma_m(a)$, $\beta \prec \sigma_m(b)$, $\alpha' \prec \sigma_m(a')$,
$\beta' \prec \sigma_m(b')$, $\alpha\beta \sim_1 \alpha'\beta'$, and there exist $c \ne d$ with
$\binom{\alpha}{[c, d]} = \binom{\alpha'}{[d, c]} = \binom{\beta'}{[d, c]} = 1$, then
$|\alpha| = m$. -/
theorem length_eq_of_append_binomialEquiv_one [NeZero m] {a b a' b' : ZMod m}
    {α β α' β' : List (ZMod m)}
    (hα : α <:+: sigmaWord m a) (hβ : β <:+: sigmaWord m b)
    (hα' : α' <:+: sigmaWord m a') (hβ' : β' <:+: sigmaWord m b')
    (hsim : List.BinomialEquiv 1 (α ++ β) (α' ++ β'))
    {c d : ZMod m} (hcd : c ≠ d)
    (h1 : List.wordBinom α [c, d] = 1)
    (h2 : List.wordBinom α' [d, c] = 1)
    (h3 : List.wordBinom β' [d, c] = 1) :
    α.length = m := by
  have hall : ∀ e : ZMod m, α.count e = 1 := by
    intro e
    rcases mem_cyclicIcc_or_mem_cyclicIcc_swap hcd e with he1 | he2
    · exact count_eq_one_of_mem_cyclicIcc hα hcd h1 he1
    · have ha' := count_eq_one_of_mem_cyclicIcc hα' hcd.symm h2 he2
      have hb' := count_eq_one_of_mem_cyclicIcc hβ' hcd.symm h3 he2
      have hcnt := hsim.count_eq le_rfl e
      rw [List.count_append, List.count_append, ha', hb'] at hcnt
      have hα_le := count_le_one_of_infix_sigmaWord hα e
      have hβ_le := count_le_one_of_infix_sigmaWord hβ e
      omega
  rw [← sum_count_univ α]
  simp [hall, ZMod.card]

end CyclicIntervalAndBlockLemmas

end Papers.arxiv_2112_05347
