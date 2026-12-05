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

public import Papers.arxiv_2112_05347.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parikh-Vector Enumeration and Abelian Complexity of the Generalized Thue–Morse Word

This module develops the cyclic finite-difference characterization of Parikh vectors of factors
of $\mathbf{t}_m$ of length $n \ge m$ and proves:
1. Lemma `\label{0:a}` (Lemma 5 in `main.tex`): for $n = k m$ ($k \ge 1$) and every
   $a \in \Sigma_m$,
   $\#\{\Psi(au) \mid au \in \mathcal{F}_{\mathbf{t}_m}(n)\}
   = \#\{\Psi(ua) \mid ua \in \mathcal{F}_{\mathbf{t}_m}(n)\}
   = 1 + \frac{m(m - 1)}{2}$.
2. Lemma `\label{a:r:a}` (Lemma 6 in `main.tex`): for $n = k m + r$ ($k \ge 1$, $1 \le r \le m - 1$)
   and every $a \in \Sigma_m$, the same cardinality $1 + \frac{m(m - 1)}{2}$ holds.
3. Lemma `\label{a:b:n}` (Lemma 7 in `main.tex`): for every $a, b \in \Sigma_m$ and $n \ge m + 1$,
   $\#\{\Psi(aub) \mid aub \in \mathcal{F}_{\mathbf{t}_m}(n)\}$ equals $1$ if
   $n \equiv b - a + 1 \pmod m$ and $m$ otherwise.

## Main declarations

- `Papers.arxiv_2112_05347.parikhDiff`: cyclic finite difference
  $\Delta \Psi(u)(x) = |u|_x - |u|_{x - 1} \in \mathbb{Z}$.
- `Papers.arxiv_2112_05347.fourPointDelta`: the four-point delta vector
  $\delta_p + \delta_w - \delta_u - \delta_q : \mathbb{Z}/m\mathbb{Z} \to \mathbb{Z}$.
- `Papers.arxiv_2112_05347.ncard_parikhVector_first_eq_of_ge`: unified proof of Lemmas
  `\label{0:a}` and `\label{a:r:a}` for fixed first letter $a$.
- `Papers.arxiv_2112_05347.ncard_parikhVector_last_eq_of_ge`: unified proof of Lemmas
  `\label{0:a}` and `\label{a:r:a}` for fixed last letter $a$.
- `Papers.arxiv_2112_05347.ncard_parikhVector_first_mul`,
  `Papers.arxiv_2112_05347.ncard_parikhVector_last_mul`: Lemma `\label{0:a}`.
- `Papers.arxiv_2112_05347.ncard_parikhVector_first_mul_add`,
  `Papers.arxiv_2112_05347.ncard_parikhVector_last_mul_add`: Lemma `\label{a:r:a}`.
- `Papers.arxiv_2112_05347.ncard_parikhVector_first_last`: Lemma `\label{a:b:n}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.05347`):
- §4 Lemma `\label{0:a}` (lines 592–619): `ncard_parikhVector_first_mul`,
  `ncard_parikhVector_last_mul`.
- §4 Lemma `\label{a:r:a}` (lines 621–648): `ncard_parikhVector_first_mul_add`,
  `ncard_parikhVector_last_mul_add`.
- §4 Lemma `\label{a:b:n}` (lines 650–664): `ncard_parikhVector_first_last`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section ParikhFiniteDifference

variable {m : ℕ}

/-- The cyclic finite difference $\Delta f(x) = (f(x) : \mathbb{Z}) - (f(x - 1) : \mathbb{Z})$ of a
Parikh vector $f : \mathbb{Z}/m\mathbb{Z} \to \mathbb{N}$. -/
def parikhDiff (f : ZMod m → ℕ) : ZMod m → ℤ := fun x ↦ (f x : ℤ) - (f (x - 1) : ℤ)

/-- Definitional unfolding of `parikhDiff`. -/
theorem parikhDiff_def (f : ZMod m → ℕ) :
    parikhDiff f = fun x ↦ (f x : ℤ) - (f (x - 1) : ℤ) := rfl

@[simp, grind =]
theorem parikhDiff_apply (f : ZMod m → ℕ) (x : ZMod m) :
    parikhDiff f x = (f x : ℤ) - (f (x - 1) : ℤ) := rfl

/-- Single-point Dirac indicator $\delta_a : \mathbb{Z}/m\mathbb{Z} \to \mathbb{Z}$. -/
def diracZ (a : ZMod m) : ZMod m → ℤ := fun x ↦ if x = a then 1 else 0

/-- Definitional unfolding of `diracZ`. -/
theorem diracZ_def (a : ZMod m) : diracZ a = fun x ↦ if x = a then 1 else 0 := rfl

@[simp, grind =]
theorem diracZ_apply (a x : ZMod m) : diracZ a x = if x = a then 1 else 0 := rfl

/-- The four-point delta vector $\delta_p + \delta_w - \delta_u - \delta_q$ on
$\mathbb{Z}/m\mathbb{Z}$. -/
def fourPointDelta (p w u q : ZMod m) : ZMod m → ℤ :=
  fun x ↦ diracZ p x + diracZ w x - diracZ u x - diracZ q x

/-- Definitional unfolding of `fourPointDelta`. -/
theorem fourPointDelta_def (p w u q : ZMod m) :
    fourPointDelta p w u q = fun x ↦ diracZ p x + diracZ w x - diracZ u x - diracZ q x := rfl

@[simp, grind =]
theorem fourPointDelta_apply (p w u q x : ZMod m) :
    fourPointDelta p w u q x = diracZ p x + diracZ w x - diracZ u x - diracZ q x := rfl

/-- Cyclic finite difference of a cyclic arc $a|_\ell$ ($\ell \le m$):
$\Delta \Psi(a|_\ell) = \delta_a - \delta_{a + \ell}$. -/
theorem parikhDiff_cyclicArc [NeZero m] (a : ZMod m) {l : ℕ} (hl : l ≤ m) :
    parikhDiff (List.parikhVector (cyclicArc m a l)) =
      fun x ↦ diracZ a x - diracZ (a + (l : ZMod m)) x := by
  ext x
  simp only [parikhDiff_apply, List.parikhVector_apply, count_cyclicArc a _ hl, diracZ_apply]
  by_cases hl0 : l = 0
  · subst hl0; simp
  · by_cases hlm : l = m
    · subst hlm
      simp only [ZMod.val_lt, ite_true, ZMod.natCast_self, add_zero, sub_self]
    · have hl_pos : 0 < l := Nat.pos_of_ne_zero hl0
      have hl_lt : l < m := lt_of_le_of_ne hl hlm
      by_cases hxa : x = a
      · subst hxa
        have hne : x ≠ x + (l : ZMod m) := by
          intro h
          have hl0' : (l : ZMod m) = 0 := by
            have := congrArg (fun z ↦ z - x) h
            simpa using this.symm
          have hv := congrArg ZMod.val hl0'
          rw [ZMod.val_natCast_of_lt hl_lt, ZMod.val_zero] at hv
          omega
        have hprev : ((x - 1) - x).val = m - 1 := by
          have heq : (x - 1) - x = ((m - 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one]; ring
          rw [heq, ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)]
        rw [sub_self, ZMod.val_zero, hprev, ite_eq_left hl_pos,
          ite_eq_right (by omega : ¬ (m - 1 < l)), ite_eq_left rfl, ite_eq_right hne]
        norm_num
      · have hxa_pos : 0 < (x - a).val := Nat.pos_of_ne_zero fun h0 ↦
          hxa (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (x - a), h0, Nat.cast_zero]))
        have hprev : ((x - 1) - a).val = (x - a).val - 1 := by
          have heq : (x - 1) - a = (((x - a).val - 1 : ℕ) : ZMod m) := by
            rw [Nat.cast_sub hxa_pos, ZMod.natCast_zmod_val, Nat.cast_one]; ring
          rw [heq, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (x - a); omega)]
        rw [hprev, ite_eq_right hxa]
        by_cases hxl : x = a + (l : ZMod m)
        · subst hxl
          have hval : (a + (l : ZMod m) - a).val = l := by
            rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hl_lt]
          rw [hval, ite_eq_right (lt_irrefl l), ite_eq_left (by omega : l - 1 < l), ite_eq_left rfl]
          norm_num
        · have hv_ne : (x - a).val ≠ l := fun hv ↦
            hxl (by
              have : x - a = (l : ZMod m) := by rw [← ZMod.natCast_zmod_val (x - a), hv]
              linear_combination this)
          rw [ite_eq_right hxl]
          by_cases hlt : (x - a).val < l
          · rw [ite_eq_left hlt, ite_eq_left (by omega : (x - a).val - 1 < l)]; norm_num
          · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ ((x - a).val - 1 < l))]; norm_num

/-- Two Parikh vectors of words of the same length are equal iff their cyclic finite differences
are equal. -/
theorem parikhVector_eq_iff_parikhDiff_eq [NeZero m] {u v : List (ZMod m)}
    (hlen : u.length = v.length) :
    List.parikhVector u = List.parikhVector v ↔
      parikhDiff (List.parikhVector u) = parikhDiff (List.parikhVector v) := by
  refine ⟨fun h ↦ congrArg parikhDiff h, fun hdiff ↦ ?_⟩
  -- `d x = (u.count x : ℤ) - (v.count x : ℤ)` is constant (`d x = d 0`), so
  -- `m * d 0 = ∑ x, d x = u.length - v.length = 0`, forcing `d 0 = 0`.
  have hconst_step : ∀ x : ZMod m,
      ((u.count x : ℤ) - (v.count x : ℤ)) =
        ((u.count (x - 1) : ℤ) - (v.count (x - 1) : ℤ)) := by
    intro x
    have hx := congrFun hdiff x
    simp only [parikhDiff_apply, List.parikhVector_apply] at hx
    linarith
  have hconst_nat : ∀ k : ℕ,
      ((u.count (k : ZMod m) : ℤ) - (v.count (k : ZMod m) : ℤ)) =
        ((u.count 0 : ℤ) - (v.count 0 : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hconst_step ((k + 1 : ℕ) : ZMod m)
      have hsub : ((k + 1 : ℕ) : ZMod m) - 1 = (k : ZMod m) := by push_cast; ring
      rw [hsub] at h
      exact h.trans ih
  have hconst : ∀ x : ZMod m,
      ((u.count x : ℤ) - (v.count x : ℤ)) = ((u.count 0 : ℤ) - (v.count 0 : ℤ)) := by
    intro x
    simpa [ZMod.natCast_zmod_val] using hconst_nat x.val
  have hsum_u : ∑ x : ZMod m, u.count x = u.length := sum_count_univ u
  have hsum_v : ∑ x : ZMod m, v.count x = v.length := sum_count_univ v
  have hsum_zero : ∑ x : ZMod m, ((u.count x : ℤ) - (v.count x : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum_u, hsum_v, hlen, sub_self]
  have hsum_const : ∑ x : ZMod m, ((u.count x : ℤ) - (v.count x : ℤ)) =
      (m : ℤ) * ((u.count 0 : ℤ) - (v.count 0 : ℤ)) := by
    simp [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, mul_sub]
  have hm_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hd0 : (u.count 0 : ℤ) - (v.count 0 : ℤ) = 0 := by
    have hmul : (m : ℤ) * ((u.count 0 : ℤ) - (v.count 0 : ℤ)) = 0 :=
      hsum_const.symm.trans hsum_zero
    exact (mul_eq_zero.mp hmul).resolve_left hm_ne
  ext x
  have hdx := (hconst x).trans hd0
  simp only [List.parikhVector_apply]
  omega

/-- Universal cyclic finite-difference formula for any factor `infSlice (word m) i n` ($n \ge 1$,
$m \ge 2$): writing $p = t_m(i)$ (first letter), $q = t_m(i + n - 1) + 1$ (successor of last
letter), $u = t_m(i / m) = p - (i \bmod m)$, and $w = u + q - p - n$,
\[
  \Delta \Psi(\mathrm{infSlice}\,\mathbf{t}_m\,i\,n) = \delta_p + \delta_w - \delta_u - \delta_q.
\] -/
theorem parikhDiff_infSlice_word [NeZero m] (hm : 2 ≤ m) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let p : ZMod m := word m i
    let q : ZMod m := word m (i + n - 1) + 1
    let u : ZMod m := word m (i / m)
    let w : ZMod m := u + q - p - (n : ZMod m)
    parikhDiff (List.parikhVector (InfiniteWord.infSlice (word m) i n)) =
      fourPointDelta p w u q := by
  let q₀ := i / m
  let s := i % m
  have hs_lt : s < m := Nat.mod_lt i (by omega)
  have hi_eq : i = m * q₀ + s := (Nat.div_add_mod i m).symm
  have hp_eq : word m i = word m q₀ + (s : ZMod m) := by
    rw [hi_eq, word_mul_add hm q₀ hs_lt]
  let q₁ := (i + n - 1) / m
  let t := (i + n - 1) % m
  have ht_lt : t < m := Nat.mod_lt _ (by omega)
  have hend_eq : i + n - 1 = m * q₁ + t := (Nat.div_add_mod _ m).symm
  have hq_eq : word m (i + n - 1) + 1 = word m q₁ + ((t + 1 : ℕ) : ZMod m) := by
    rw [hend_eq, word_mul_add hm q₁ ht_lt, Nat.cast_add, Nat.cast_one]; ring
  have hq0_le : q₀ ≤ q₁ := Nat.div_le_div_right (by omega)
  -- Express `w = u + q - p - n` as `word m q₁`.
  have hw_eq : word m q₀ + (word m (i + n - 1) + 1) - word m i - (n : ZMod m) = word m q₁ := by
    rw [hp_eq, hq_eq]
    have hmod_eq : ((t + 1 : ℕ) : ZMod m) - (s : ZMod m) - (n : ZMod m) = 0 := by
      have hnat : s + n = m * (q₁ - q₀) + (t + 1) := by
        have h1 : m * q₀ + s + n - 1 = m * q₁ + t := by omega
        have hmul : m * (q₁ - q₀) = m * q₁ - m * q₀ := Nat.mul_sub m q₁ q₀
        have h2 : m * q₀ ≤ m * q₁ := Nat.mul_le_mul_left m hq0_le
        omega
      have hcast : ((s + n : ℕ) : ZMod m) = ((m * (q₁ - q₀) + (t + 1) : ℕ) : ZMod m) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      rw [ZMod.natCast_self, zero_mul, zero_add] at hcast
      push_cast
      linear_combination -hcast
    linear_combination hmod_eq
  -- Split into `q₀ = q₁` (single block) vs `q₀ < q₁` (two boundary arcs + middle blocks).
  by_cases hqq : q₀ = q₁
  · have hq01 : m * q₀ = m * q₁ := by rw [hqq]
    have hn_le : n ≤ m := by omega
    have hslice_eq : InfiniteWord.infSlice (word m) i n = cyclicArc m (word m i) n := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      rw [InfiniteWord.getElem_infSlice, getElem_cyclicArc, hp_eq]
      have hj_lt : j < n := by simpa [InfiniteWord.length_infSlice] using hj₁
      have hsj : s + j < m := by omega
      rw [show i + j = m * q₀ + (s + j) by omega, word_mul_add hm q₀ hsj, Nat.cast_add, add_assoc]
    rw [hslice_eq, parikhDiff_cyclicArc (word m i) hn_le]
    dsimp only
    rw [hw_eq, ← hqq]
    ext x
    simp only [fourPointDelta_apply, diracZ_apply]
    have hsum : word m i + (n : ZMod m) = word m (i + n - 1) + 1 := by
      rw [hp_eq, hq_eq, hqq]
      have hsn : s + n = t + 1 := by omega
      have hcast : ((s + n : ℕ) : ZMod m) = ((t + 1 : ℕ) : ZMod m) := congrArg Nat.cast hsn
      push_cast at hcast ⊢
      linear_combination hcast
    rw [hsum]
    ring
  · -- Multi-block (`q₀ < q₁`): decompose `infSlice (word m) i n` into
    -- `cyclicArc m (word m i) (m - s)`
    -- ++ `sigmaExpand m (infSlice (word m) (q₀ + 1) (q₁ - q₀ - 1))`
    -- ++ `cyclicArc m (word m q₁) (t + 1)`.
    have hq0_lt : q₀ < q₁ := lt_of_le_of_ne hq0_le hqq
    have hlen_split : n = (m - s) + (m * (q₁ - q₀ - 1)) + (t + 1) := by
      have : m * q₀ + s + n - 1 = m * q₁ + t := by omega
      have h1 : m * (q₁ - q₀ - 1) + m = m * (q₁ - q₀) := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      have h2 : m * (q₁ - q₀) = m * q₁ - m * q₀ := Nat.mul_sub m q₁ q₀
      have : m * q₀ ≤ m * q₁ := Nat.mul_le_mul_left m hq0_le
      omega
    have hslice_decomp : InfiniteWord.infSlice (word m) i n =
        cyclicArc m (word m i) (m - s) ++
        sigmaExpand m (InfiniteWord.infSlice (word m) (q₀ + 1) (q₁ - q₀ - 1)) ++
        cyclicArc m (word m q₁) (t + 1) := by
      rw [hlen_split, InfiniteWord.infSlice_add, InfiniteWord.infSlice_add]
      congr 1
      · congr 1
        · refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
          rw [InfiniteWord.getElem_infSlice, getElem_cyclicArc, hp_eq]
          rw [InfiniteWord.length_infSlice] at hj₁
          rw [show i + j = m * q₀ + (s + j) by omega, word_mul_add hm q₀ (by omega),
            Nat.cast_add, add_assoc]
        · have hims : i + (m - s) = m * (q₀ + 1) := by rw [hi_eq, Nat.mul_add_one]; omega
          rw [hims, infSlice_word_mul hm]
      · refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
        rw [InfiniteWord.getElem_infSlice, getElem_cyclicArc]
        rw [InfiniteWord.length_infSlice] at hj₁
        have hidx : i + ((m - s) + m * (q₁ - q₀ - 1)) + j = m * q₁ + j := by
          have : m * (q₁ - q₀ - 1) + m = m * (q₁ - q₀) := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
          have : m * (q₁ - q₀) = m * q₁ - m * q₀ := Nat.mul_sub m q₁ q₀
          have : m * q₀ ≤ m * q₁ := Nat.mul_le_mul_left m hq0_le
          omega
        rw [hidx, word_mul_add hm q₁ (by omega)]
    have hdiff_add : ∀ A B : List (ZMod m),
        parikhDiff (List.parikhVector (A ++ B)) =
          fun x ↦ parikhDiff (List.parikhVector A) x + parikhDiff (List.parikhVector B) x := by
      intro A B; ext x
      simp only [parikhDiff_apply, List.parikhVector_append, Nat.cast_add]; ring
    have hdiff_sig : ∀ V : List (ZMod m),
        parikhDiff (List.parikhVector (sigmaExpand m V)) = fun _ ↦ 0 := by
      intro V; ext x
      simp only [parikhDiff_apply, List.parikhVector_apply, count_sigmaExpand, sub_self]
    rw [hslice_decomp, hdiff_add, hdiff_add, hdiff_sig,
      parikhDiff_cyclicArc (word m i) (by omega : m - s ≤ m),
      parikhDiff_cyclicArc (word m q₁) (by omega : t + 1 ≤ m)]
    dsimp only
    rw [hw_eq]
    ext x
    have h1 : word m i + ((m - s : ℕ) : ZMod m) = word m q₀ := by
      rw [hp_eq, Nat.cast_sub hs_lt.le, ZMod.natCast_self]; ring
    rw [h1, ← hq_eq]
    simp only [fourPointDelta_apply]
    ring

/-- Realization of every four-point delta vector $\delta_p + \delta_w - \delta_u - \delta_q$ with
$w = u + q - p - n$ as the cyclic finite difference of a length-$n$ factor of $\mathbf{t}_m$
($m \ge 2$, $n \ge m$) starting at $p$ (and also ending at $q - 1$ whenever $n \ge m + 1$). -/
theorem exists_infSlice_word_with_parikhDiff [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : m ≤ n)
    (p u q : ZMod m) :
    let w : ZMod m := u + q - p - (n : ZMod m)
    (∃ i : ℕ, word m i = p ∧
      parikhDiff (List.parikhVector (InfiniteWord.infSlice (word m) i n)) =
        fourPointDelta p w u q) ∧
    (m + 1 ≤ n → ∃ i : ℕ, word m i = p ∧ word m (i + n - 1) = q - 1 ∧
      parikhDiff (List.parikhVector (InfiniteWord.infSlice (word m) i n)) =
        fourPointDelta p w u q) := by
  let w : ZMod m := u + q - p - (n : ZMod m)
  let s : ℕ := (p - u).val
  have hs_lt : s < m := ZMod.val_lt _
  have hs_cast : (s : ZMod m) = p - u := ZMod.natCast_zmod_val _
  let q_delta : ℕ := (s + n - 1) / m
  let t : ℕ := (s + n - 1) % m
  have ht_lt : t < m := Nat.mod_lt _ (by omega)
  have ht_eq : m * q_delta + t = s + n - 1 := Nat.div_add_mod (s + n - 1) m
  have ht_cast : ((t + 1 : ℕ) : ZMod m) = q - w := by
    have hnat : s + n = m * q_delta + (t + 1) := by omega
    have hcast : ((s + n : ℕ) : ZMod m) = ((m * q_delta + (t + 1) : ℕ) : ZMod m) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    rw [ZMod.natCast_self, zero_mul, zero_add, hs_cast] at hcast
    simp only [w]
    push_cast
    linear_combination -hcast
  have build_of_pos : 1 ≤ q_delta →
      ∃ i : ℕ, word m i = p ∧ word m (i + n - 1) = q - 1 ∧
        parikhDiff (List.parikhVector (InfiniteWord.infSlice (word m) i n)) =
          fourPointDelta p w u q := by
    intro hqd
    have hbd := boundaryLanguage_eq_univ hm (n := q_delta + 1) (by omega)
    have hmem : (u, w) ∈ boundaryLanguage (word m) (q_delta + 1) := by rw [hbd]; trivial
    obtain ⟨v, ⟨q₀, rfl⟩, hv_ne, hv_bd⟩ := hmem
    rw [boundaryWord_def] at hv_bd
    have hq0 : word m q₀ = u := by
      have h := congrArg Prod.fst hv_bd
      rw [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero] at h
      exact h
    have hq1 : word m (q₀ + q_delta) = w := by
      have h := congrArg Prod.snd hv_bd
      rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice,
        InfiniteWord.length_infSlice, Nat.add_sub_cancel] at h
      exact h
    let i := m * q₀ + s
    have hi_div : i / m = q₀ := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs_lt, add_zero]
    have hti : word m i = p := by
      rw [word_mul_add hm q₀ hs_lt, hq0, hs_cast]; ring
    have hend_eq : i + n - 1 = m * (q₀ + q_delta) + t := by
      have hmul : m * (q₀ + q_delta) = m * q₀ + m * q_delta := Nat.mul_add m q₀ q_delta
      omega
    have hti_end : word m (i + n - 1) = q - 1 := by
      rw [hend_eq, word_mul_add hm (q₀ + q_delta) ht_lt, hq1]
      have : (t : ZMod m) = q - w - 1 := by
        have hct := ht_cast; push_cast at hct; linear_combination hct
      rw [this]; ring
    refine ⟨i, hti, hti_end, ?_⟩
    have hdiff := parikhDiff_infSlice_word hm i (by omega : 1 ≤ n)
    dsimp only at hdiff
    rw [hti, hti_end, hi_div, hq0] at hdiff
    have hq1_eq : q - 1 + 1 = q := sub_add_cancel q 1
    rw [hq1_eq] at hdiff
    exact hdiff
  constructor
  · by_cases hqd : 1 ≤ q_delta
    · obtain ⟨i, h1, _, h3⟩ := build_of_pos hqd
      exact ⟨i, h1, h3⟩
    · -- `q_delta = 0`, which forces `s = 0` and `n = m`.
      have hq0 : q_delta = 0 := Nat.eq_zero_of_not_pos hqd
      have hlt_sn : s + n - 1 < m := by rw [hq0, mul_zero, zero_add] at ht_eq; omega
      have hs0 : s = 0 := by omega
      have hpu : p = u := by
        have : p - u = 0 := by rw [← hs_cast, hs0, Nat.cast_zero]
        exact sub_eq_zero.mp this
      have hnm : n = m := by omega
      let q₀ := p.val
      have hq0_lt : q₀ < m := ZMod.val_lt _
      have htq0 : word m q₀ = p := by
        have h : q₀ = m * 0 + q₀ := by ring
        rw [h, word_mul_add hm 0 hq0_lt, word_zero, zero_add, ZMod.natCast_zmod_val]
      refine ⟨m * q₀, ?_, ?_⟩
      · rw [word_mul hm, htq0]
      · have hwq : u + q - p - (n : ZMod m) = q := by
          rw [hpu, hnm, ZMod.natCast_self]; ring
        rw [hwq, hnm, infSlice_word_block hm, htq0, hpu, sigmaWord_eq_cyclicArc,
          parikhDiff_cyclicArc _ le_rfl]
        ext x; simp only [ZMod.natCast_self, add_zero, fourPointDelta_apply]; ring
  · intro hn1
    have hqd : 1 ≤ q_delta := by
      have : m ≤ s + n - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using this)
    exact build_of_pos hqd

end ParikhFiniteDifference

section CountingLemmas

variable {m : ℕ}

/-- For $m \ge 2$, $a, b \in \Sigma_m$, and $n \ge m + 1$, the number of distinct Parikh vectors
of length-$n$ factors of $\mathbf{t}_m$ starting with $a$ and ending with $b$ is
\[
  \#\{\Psi(u) \mid u \in \mathcal{F}_{\mathbf{t}_m}(n),\; u_0 = a,\; u_{n-1} = b\}
  = \begin{cases} 1, & n \equiv b - a + 1 \pmod m; \\ m, & \text{otherwise.} \end{cases}
\] -/
theorem ncard_parikhVector_first_last [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : m + 1 ≤ n)
    (a b : ZMod m) :
    (List.parikhVector '' {u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ h : u ≠ [], u.head h = a ∧ u.getLast h = b}).ncard =
      if (n : ZMod m) = b - a + 1 then 1 else m := by
  let S := {u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
    ∃ h : u ≠ [], u.head h = a ∧ u.getLast h = b}
  let q : ZMod m := b + 1
  -- Image of `S` under `parikhDiff ∘ parikhVector` equals
  -- `{ fourPointDelta a (u + q - a - n) u q | u : ZMod m }`.
  have hdiff_img : parikhDiff '' (List.parikhVector '' S) =
      Set.range fun u : ZMod m ↦ fourPointDelta a (u + q - a - (n : ZMod m)) u q := by
    ext f
    simp only [Set.mem_image, Set.mem_range, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨v, ⟨⟨i, rfl⟩, hv_ne, hhead, hlast⟩, rfl⟩, rfl⟩
      refine ⟨word m (i / m), ?_⟩
      have hti : word m i = a := by
        rwa [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero] at hhead
      have hti_end : word m (i + n - 1) = b := by
        rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice,
          InfiniteWord.length_infSlice] at hlast
        rwa [Nat.add_sub_assoc (by omega : 1 ≤ n)]
      have hdiff := parikhDiff_infSlice_word hm i (by omega : 1 ≤ n)
      dsimp only at hdiff
      rw [hti, hti_end] at hdiff
      exact hdiff.symm
    · rintro ⟨u, rfl⟩
      obtain ⟨i, hti, hti_end, hdiff⟩ :=
        (exists_infSlice_word_with_parikhDiff hm (by omega) a u q).2 hn
      refine ⟨List.parikhVector (InfiniteWord.infSlice (word m) i n),
        ⟨InfiniteWord.infSlice (word m) i n, ⟨⟨i, rfl⟩, ?_, ?_, ?_⟩, rfl⟩, hdiff⟩
      · intro hnil
        have := congrArg List.length hnil
        simp only [InfiniteWord.length_infSlice, List.length_nil] at this; omega
      · rw [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero]; exact hti
      · rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice, InfiniteWord.length_infSlice,
          ← Nat.add_sub_assoc (by omega : 1 ≤ n)]
        simpa [q] using hti_end
  have hinj : Set.InjOn parikhDiff (List.parikhVector '' S) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hdiff
    have hl1 : u₁.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₁.1
    have hl2 : u₂.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₂.1
    exact (parikhVector_eq_iff_parikhDiff_eq (hl1.trans hl2.symm)).mpr hdiff
  rw [← Set.InjOn.ncard_image hinj, hdiff_img]
  let δ : ZMod m := q - a - (n : ZMod m)
  have hδ_eq : δ = 0 ↔ (n : ZMod m) = b - a + 1 := by
    simp only [δ, q]
    constructor <;> intro h <;> linear_combination -h
  by_cases hcond : (n : ZMod m) = b - a + 1
  · rw [ite_eq_left hcond]
    have hδ0 : δ = 0 := hδ_eq.mpr hcond
    have hconst : (Set.range fun u : ZMod m ↦ fourPointDelta a (u + q - a - (n : ZMod m)) u q) =
        {fun x ↦ diracZ a x - diracZ q x} := by
      ext f
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, rfl⟩
        ext x
        have hu : u + q - a - (n : ZMod m) = u := by
          have : q - a - (n : ZMod m) = 0 := hδ0; linear_combination this
        simp only [fourPointDelta_apply, hu]; ring
      · rintro rfl
        refine ⟨0, ?_⟩
        ext x
        have hu : 0 + q - a - (n : ZMod m) = 0 := by
          have : q - a - (n : ZMod m) = 0 := hδ0; linear_combination this
        simp only [fourPointDelta_apply, hu]; ring
    rw [hconst, Set.ncard_singleton]
  · rw [ite_eq_right hcond]
    have hδ_ne : δ ≠ 0 := mt hδ_eq.mp hcond
    have hinj_u : Function.Injective fun u : ZMod m ↦
        fourPointDelta a (u + q - a - (n : ZMod m)) u q := by
      intro u₁ u₂ heq
      have hdiff_eq : ∀ x : ZMod m,
          diracZ (u₁ + δ) x - diracZ u₁ x = diracZ (u₂ + δ) x - diracZ u₂ x := by
        intro x
        have hx := congrFun heq x
        simp only [fourPointDelta_apply] at hx
        have h1 : u₁ + q - a - (n : ZMod m) = u₁ + δ := by simp only [δ]; ring
        have h2 : u₂ + q - a - (n : ZMod m) = u₂ + δ := by simp only [δ]; ring
        rw [h1, h2] at hx
        linarith
      have hval := hdiff_eq u₁
      have hne1 : u₁ ≠ u₁ + δ := fun h ↦ hδ_ne (by linear_combination -h)
      simp only [diracZ_apply, ite_eq_right hne1, zero_sub, ite_true] at hval
      by_contra hne12
      rw [ite_eq_right hne12, sub_zero] at hval
      split_ifs at hval
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj_u, Set.ncard_univ,
      Nat.card_eq_fintype_card, ZMod.card]

/-- Exact count of all four-point delta vectors with fixed $p, r$:
$\{\delta_p + \delta_{u + q - p - r} - \delta_u - \delta_q \mid u, q \in \mathbb{Z}/m\mathbb{Z}\}$
has cardinality $1 + m(m - 1) / 2$. -/
private theorem ncard_range_fourPointDelta_fixed_first [NeZero m] (p r : ZMod m) :
    (Set.range fun uq : ZMod m × ZMod m ↦
      fourPointDelta p (uq.1 + uq.2 - p - r) uq.1 uq.2).ncard = 1 + m * (m - 1) / 2 := by
  let f : ZMod m × ZMod m → (ZMod m → ℤ) :=
    fun uq ↦ fourPointDelta p (uq.1 + uq.2 - p - r) uq.1 uq.2
  -- Split `Set.range f` into `Set.range v1` (from `u = p`, `q = p`, `u = p + r`, or
  -- `q = p + r`, which gives `{0}` if `r = 0` and `m` vectors if `r ≠ 0`) and `g '' D`
  -- (unordered pairs `{u, q}` disjoint from `{p, p + r}`), giving
  -- `m + (m - 2) * (m - 1) / 2 = 1 + m * (m - 1) / 2`.
  let v1 : ZMod m → (ZMod m → ℤ) := fun q x ↦ diracZ (q - r) x - diracZ q x
  let D : Finset (Sym2 (ZMod m)) :=
    Finset.univ.filter fun s : Sym2 (ZMod m) ↦ p ∉ s ∧ (p + r) ∉ s
  let g : Sym2 (ZMod m) → (ZMod m → ℤ) :=
    Sym2.lift ⟨fun u q ↦ f (u, q), fun u q ↦ by
      ext x; simp only [f, fourPointDelta_apply]
      have : u + q - p - r = q + u - p - r := by ring
      rw [this]; ring⟩
  -- Key property 1: `g` is injective on `D` (`{u, q}` is the negative support of `g s`).
  have hg_inj : Set.InjOn g (D : Set (Sym2 (ZMod m))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    induction s₁ using Sym2.ind with
    | _ u₁ q₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ q₂ =>
        obtain ⟨_, h1p, h1pr⟩ := hs₁
        obtain ⟨_, h2p, h2pr⟩ := hs₂
        have hu1p : u₁ ≠ p := fun h ↦ h1p (h ▸ Sym2.mem_mk_left u₁ q₁)
        have hq1p : q₁ ≠ p := fun h ↦ h1p (h ▸ Sym2.mem_mk_right u₁ q₁)
        have hu1pr : u₁ ≠ p + r := fun h ↦ h1pr (h ▸ Sym2.mem_mk_left u₁ q₁)
        have hq1pr : q₁ ≠ p + r := fun h ↦ h1pr (h ▸ Sym2.mem_mk_right u₁ q₁)
        have hu2p : u₂ ≠ p := fun h ↦ h2p (h ▸ Sym2.mem_mk_left u₂ q₂)
        have hq2p : q₂ ≠ p := fun h ↦ h2p (h ▸ Sym2.mem_mk_right u₂ q₂)
        have hu2pr : u₂ ≠ p + r := fun h ↦ h2pr (h ▸ Sym2.mem_mk_left u₂ q₂)
        have hq2pr : q₂ ≠ p + r := fun h ↦ h2pr (h ▸ Sym2.mem_mk_right u₂ q₂)
        have hneg : ∀ (u q : ZMod m), u ≠ p → q ≠ p → u ≠ p + r → q ≠ p + r →
            ∀ x : ZMod m, f (u, q) x < 0 ↔ x = u ∨ x = q := by
          intro u q hup hqp hupr hqpr x
          have hwu : u + q - p - r ≠ u := fun h ↦ hqpr (by linear_combination h)
          have hwq : u + q - p - r ≠ q := fun h ↦ hupr (by linear_combination h)
          simp only [f, fourPointDelta_apply, diracZ_apply]
          by_cases hxu : x = u
          · subst hxu
            rw [ite_eq_right hup, ite_eq_right hwu.symm, ite_eq_left rfl]
            split_ifs <;> simp
          · by_cases hxq : x = q
            · subst hxq
              rw [ite_eq_right hqp, ite_eq_right hwq.symm, ite_eq_right hxu, ite_eq_left rfl]
              simp
            · rw [ite_eq_right hxu, ite_eq_right hxq]
              split_ifs <;> simp [hxu, hxq]
        have hval : ∀ x : ZMod m, f (u₁, q₁) x = f (u₂, q₂) x := fun x ↦ congrFun heq x
        have hmem1 : u₁ = u₂ ∨ u₁ = q₂ :=
          (hneg u₂ q₂ hu2p hq2p hu2pr hq2pr u₁).mp
            (hval u₁ ▸ (hneg u₁ q₁ hu1p hq1p hu1pr hq1pr u₁).mpr (Or.inl rfl))
        have hmem2 : q₁ = u₂ ∨ q₁ = q₂ :=
          (hneg u₂ q₂ hu2p hq2p hu2pr hq2pr q₁).mp
            (hval q₁ ▸ (hneg u₁ q₁ hu1p hq1p hu1pr hq1pr q₁).mpr (Or.inr rfl))
        have hmem3 : u₂ = u₁ ∨ u₂ = q₁ :=
          (hneg u₁ q₁ hu1p hq1p hu1pr hq1pr u₂).mp
            ((hval u₂).symm ▸ (hneg u₂ q₂ hu2p hq2p hu2pr hq2pr u₂).mpr (Or.inl rfl))
        have hmem4 : q₂ = u₁ ∨ q₂ = q₁ :=
          (hneg u₁ q₁ hu1p hq1p hu1pr hq1pr q₂).mp
            ((hval q₂).symm ▸ (hneg u₂ q₂ hu2p hq2p hu2pr hq2pr q₂).mpr (Or.inr rfl))
        by_cases h11 : u₁ = q₁
        · subst h11
          have h22 : u₂ = q₂ := by
            rcases hmem3 with rfl | rfl <;> rcases hmem4 with rfl | rfl <;> rfl
          subst h22
          rcases hmem1 with rfl | rfl <;> rfl
        · by_cases h22 : u₂ = q₂
          · subst h22
            rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl <;> exact absurd rfl h11
          · rcases hmem1 with rfl | rfl <;> rcases hmem2 with hq | hq
            · exact absurd hq (Ne.symm h11)
            · subst hq; rfl
            · subst hq; exact Sym2.eq_swap
            · exact absurd hq (Ne.symm h11)
  -- Key property 2: every `g s` (`s ∈ D`) has total negative weight `2`, while every `v1 q` has
  -- total negative weight `≤ 1`, so `g '' D` and `Set.range v1` are disjoint!
  have hdisj : Disjoint (Set.range v1) (g '' (D : Set (Sym2 (ZMod m)))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q₀, rfl⟩ ⟨s, hs, heq⟩
    rw [Finset.mem_coe, Finset.mem_filter] at hs
    induction s using Sym2.ind with
    | _ u q =>
      obtain ⟨_, hup_all, hupr_all⟩ := hs
      have hup : u ≠ p := fun h ↦ hup_all (h ▸ Sym2.mem_mk_left u q)
      have hqp : q ≠ p := fun h ↦ hup_all (h ▸ Sym2.mem_mk_right u q)
      have hupr : u ≠ p + r := fun h ↦ hupr_all (h ▸ Sym2.mem_mk_left u q)
      have hqpr : q ≠ p + r := fun h ↦ hupr_all (h ▸ Sym2.mem_mk_right u q)
      have hwu : u + q - p - r ≠ u := fun h ↦ hqpr (by linear_combination h)
      have hwq : u + q - p - r ≠ q := fun h ↦ hupr (by linear_combination h)
      have hsum_neg : ∀ hfn : ZMod m → ℤ,
          (∀ x, hfn x = f (u, q) x) → ∑ x : ZMod m, max (- hfn x) 0 = 2 := by
        intro hfn hh
        have hval : ∀ x : ZMod m, max (- hfn x) 0 =
            (if x = u then 1 else 0) + (if x = q then 1 else 0) := by
          intro x
          rw [hh x]
          simp only [f, fourPointDelta_apply, diracZ_apply]
          by_cases hxu : x = u
          · subst hxu
            rw [ite_eq_right hup, ite_eq_right hwu.symm, ite_eq_left rfl]
            by_cases huq : x = q
            · subst huq; simp
            · rw [ite_eq_right huq]; simp
          · by_cases hxq : x = q
            · subst hxq
              rw [ite_eq_right hqp, ite_eq_right hwq.symm, ite_eq_right hxu, ite_eq_left rfl]
              simp
            · rw [ite_eq_right hxu, ite_eq_right hxq]
              split_ifs <;> simp
        simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      have h2 := hsum_neg (v1 q₀) (fun x ↦ (congrFun heq x).symm)
      have hle1 : ∑ x : ZMod m, max (- v1 q₀ x) 0 ≤ 1 := by
        have hpt : ∀ x : ZMod m, max (- v1 q₀ x) 0 ≤ if x = q₀ then 1 else 0 := by
          intro x; simp only [v1, diracZ_apply]; split_ifs <;> omega
        calc ∑ x : ZMod m, max (- v1 q₀ x) 0
            ≤ ∑ x : ZMod m, (if x = q₀ then (1 : ℤ) else 0) := Finset.sum_le_sum fun x _ ↦ hpt x
          _ = 1 := by simp
      omega
  -- Key property 3: `Set.range f = Set.range v1 ∪ g '' (D : Set (Sym2 (ZMod m)))`.
  have hunion : Set.range f = Set.range v1 ∪ g '' (D : Set (Sym2 (ZMod m))) := by
    ext hfn
    constructor
    · rintro ⟨⟨u, q⟩, rfl⟩
      by_cases hmem : s(u, q) ∈ D
      · exact Or.inr ⟨s(u, q), Finset.mem_coe.mpr hmem, rfl⟩
      · left
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not,
          Sym2.mem_iff] at hmem
        rcases hmem with (rfl | rfl) | (rfl | rfl)
        · refine ⟨q, ?_⟩
          ext x; simp only [v1, f, fourPointDelta_apply, show p + q - p - r = q - r by ring]; ring
        · refine ⟨u, ?_⟩
          ext x; simp only [v1, f, fourPointDelta_apply, show u + p - p - r = u - r by ring]; ring
        · refine ⟨p + r, ?_⟩
          ext x
          simp only [v1, f, fourPointDelta_apply, show p + r + q - p - r = q by ring,
            show p + r - r = p by ring]
          ring
        · refine ⟨p + r, ?_⟩
          ext x
          simp only [v1, f, fourPointDelta_apply, show u + (p + r) - p - r = u by ring,
            show p + r - r = p by ring]
          ring
    · rintro (⟨q, rfl⟩ | ⟨s, _, rfl⟩)
      · refine ⟨(p, q), ?_⟩
        ext x; simp only [f, v1, fourPointDelta_apply, show p + q - p - r = q - r by ring]; ring
      · induction s using Sym2.ind with
        | _ u q => exact ⟨(u, q), rfl⟩
  -- Biject `{s : Sym2 (ZMod m) // ∀ a ∈ s, a ∈ A}` with `Sym2 A` via `Sym2.map Subtype.val`.
  have hcard_sym2_sub : ∀ A : Finset (ZMod m),
      (Finset.univ.filter fun s : Sym2 (ZMod m) ↦ ∀ a ∈ s, a ∈ A).card =
        A.card * (A.card + 1) / 2 := by
    intro A
    have hcard_sym2 : Fintype.card (Sym2 A) = A.card * (A.card + 1) / 2 := by
      rw [Sym2.card, Fintype.card_coe, Nat.choose_two_right, Nat.add_sub_cancel,
        Nat.mul_comm (A.card + 1) A.card]
    rw [← hcard_sym2, ← Fintype.card_subtype]
    refine (Fintype.card_congr ?_).symm
    let toF : Sym2 A → {s : Sym2 (ZMod m) // ∀ a ∈ s, a ∈ A} := fun s ↦
      ⟨Sym2.map Subtype.val s, fun a ha ↦ by
        obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp ha
        exact x.2⟩
    have htoF_inj : Function.Injective toF := fun s₁ s₂ h ↦
      Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
    have htoF_surj : Function.Surjective toF := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ x y =>
        refine ⟨s(⟨x, hs x (Sym2.mem_mk_left x y)⟩, ⟨y, hs y (Sym2.mem_mk_right x y)⟩), ?_⟩
        ext; rfl
    exact Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  have hD_eq : D = Finset.univ.filter fun s : Sym2 (ZMod m) ↦
      ∀ a ∈ s, a ∈ (Finset.univ.erase p).erase (p + r) := by
    ext s
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨hp, hpr⟩ a ha
      exact ⟨fun h ↦ hpr (h ▸ ha), fun h ↦ hp (h ▸ ha)⟩
    · intro h
      exact ⟨fun hp ↦ (h p hp).2 rfl, fun hpr ↦ (h (p + r) hpr).1 rfl⟩
  have hncard_union : (Set.range f).ncard =
      (Set.range v1).ncard + (g '' (D : Set (Sym2 (ZMod m)))).ncard := by
    rw [hunion, Set.ncard_union_eq hdisj (Set.finite_range v1) (D.finite_toSet.image g)]
  rw [hncard_union, Set.InjOn.ncard_image hg_inj, Set.ncard_coe_finset, hD_eq, hcard_sym2_sub]
  by_cases hr0 : r = 0
  · subst hr0
    have hv1_const : Set.range v1 = {0} := by
      ext hfn
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨q, rfl⟩; ext x; simp [v1]
      · rintro rfl; refine ⟨0, ?_⟩; ext x; simp [v1]
    rw [hv1_const, Set.ncard_singleton, add_zero, Finset.erase_idem,
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, ZMod.card]
    have hm1 : 1 ≤ m := NeZero.one_le
    rw [Nat.sub_add_cancel hm1, Nat.mul_comm (m - 1) m]
  · have hpr_ne : p + r ≠ p := fun h ↦ hr0 (by linear_combination h)
    have hv1_inj : Function.Injective v1 := by
      intro q₁ q₂ heq
      have h := congrFun heq q₁
      simp only [v1, diracZ_apply, ite_true] at h
      have hne1 : q₁ ≠ q₁ - r := fun h0 ↦ hr0 (by linear_combination h0)
      rw [ite_eq_right hne1, zero_sub] at h
      by_contra h12
      rw [ite_eq_right h12, sub_zero] at h
      split_ifs at h
    have hcard_v1 : (Set.range v1).ncard = m := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hv1_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, ZMod.card]
    have hcard_A : ((Finset.univ.erase p).erase (p + r)).card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpr_ne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, ZMod.card, Nat.sub_sub]
    rw [hcard_v1, hcard_A]
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by have := NeZero.one_le (n := m); omega
      subst hm1
      exact hr0 (Subsingleton.elim r 0)
    have hsub1 : m - 2 + 1 = m - 1 := by omega
    rw [hsub1]
    have h2dvd : 2 ∣ (m - 2) * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(k - 1) * (m - 1), ?_⟩
        have : m - 2 = 2 * (k - 1) := by omega
        rw [this]; ring
      · refine ⟨(m - 2) * k, ?_⟩
        have hm1' : m - 1 = 2 * k := by omega
        rw [hm1']; ring
    have h2dvd2 : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k * (m - 1), ?_⟩; rw [hk]; ring
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have hm1' : m - 1 = 2 * k := by omega
        rw [hm1', hk]; ring
    have halg : 2 * m + (m - 2) * (m - 1) = 2 + m * (m - 1) := by
      zify [hm2, (by omega : 1 ≤ m)]; ring
    omega

/-- For $m \ge 2$, $n \ge m$, and every $a \in \Sigma_m$, the number of distinct Parikh vectors of
length-$n$ factors of $\mathbf{t}_m$ starting with $a$ is
$\#\{\Psi(w) \mid w \in \mathcal{F}_{\mathbf{t}_m}(n),\; w_0 = a\} = 1 + m(m - 1) / 2$. -/
theorem ncard_parikhVector_first_eq_of_ge [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : m ≤ n)
    (a : ZMod m) :
    (List.parikhVector '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ h : w ≠ [], w.head h = a}).ncard = 1 + m * (m - 1) / 2 := by
  let S := {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
    ∃ h : w ≠ [], w.head h = a}
  have hdiff_img : parikhDiff '' (List.parikhVector '' S) =
      Set.range fun uq : ZMod m × ZMod m ↦
        fourPointDelta a (uq.1 + uq.2 - a - (n : ZMod m)) uq.1 uq.2 := by
    ext f
    simp only [Set.mem_image, Set.mem_range, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨v, ⟨⟨i, rfl⟩, hv_ne, hhead⟩, rfl⟩, rfl⟩
      refine ⟨(word m (i / m), word m (i + n - 1) + 1), ?_⟩
      have hti : word m i = a := by
        rwa [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero] at hhead
      have hdiff := parikhDiff_infSlice_word hm i (by omega : 1 ≤ n)
      dsimp only at hdiff
      rw [hti] at hdiff
      exact hdiff.symm
    · rintro ⟨⟨u, q⟩, rfl⟩
      obtain ⟨i, hti, hdiff⟩ := (exists_infSlice_word_with_parikhDiff hm hn a u q).1
      refine ⟨List.parikhVector (InfiniteWord.infSlice (word m) i n),
        ⟨InfiniteWord.infSlice (word m) i n, ⟨⟨i, rfl⟩, ?_, ?_⟩, rfl⟩, hdiff⟩
      · intro hnil
        have := congrArg List.length hnil
        simp only [InfiniteWord.length_infSlice, List.length_nil] at this; omega
      · rw [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero]; exact hti
  have hinj : Set.InjOn parikhDiff (List.parikhVector '' S) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hdiff
    have hl1 : u₁.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₁.1
    have hl2 : u₂.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₂.1
    exact (parikhVector_eq_iff_parikhDiff_eq (hl1.trans hl2.symm)).mpr hdiff
  rw [← Set.InjOn.ncard_image hinj, hdiff_img]
  exact ncard_range_fourPointDelta_fixed_first a (n : ZMod m)

/-- For $m \ge 2$, $n \ge m$, and every $a \in \Sigma_m$, the number of distinct Parikh vectors of
length-$n$ factors of $\mathbf{t}_m$ ending with $a$ is
$\#\{\Psi(w) \mid w \in \mathcal{F}_{\mathbf{t}_m}(n),\; w_{n-1} = a\} = 1 + m(m - 1) / 2$. -/
theorem ncard_parikhVector_last_eq_of_ge [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : m ≤ n)
    (a : ZMod m) :
    (List.parikhVector '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
      ∃ h : w ≠ [], w.getLast h = a}).ncard = 1 + m * (m - 1) / 2 := by
  let S := {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n |
    ∃ h : w ≠ [], w.getLast h = a}
  let q : ZMod m := a + 1
  have hneg_img :
      (fun f : ZMod m → ℤ ↦ fun x ↦ - f x) '' (parikhDiff '' (List.parikhVector '' S)) =
      Set.range fun pu : ZMod m × ZMod m ↦
        fourPointDelta q (pu.1 + pu.2 - q - (- (n : ZMod m))) pu.1 pu.2 := by
    ext f
    simp only [Set.mem_image, Set.mem_range, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨_, ⟨v, ⟨⟨i, rfl⟩, hv_ne, hlast⟩, rfl⟩, rfl⟩, rfl⟩
      have hti_end : word m (i + n - 1) = a := by
        rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice,
          InfiniteWord.length_infSlice] at hlast
        rwa [Nat.add_sub_assoc (by omega : 1 ≤ n)]
      have hdiff := parikhDiff_infSlice_word hm i (by omega : 1 ≤ n)
      dsimp only at hdiff
      rw [hti_end] at hdiff
      let p := word m i
      let u := word m (i / m)
      let w := u + q - p - (n : ZMod m)
      refine ⟨(p, w), ?_⟩
      ext x
      rw [hdiff]
      have hw_sum : p + w - q - (- (n : ZMod m)) = u := by simp only [w]; ring
      rw [hw_sum]
      simp only [fourPointDelta_apply]
      ring
    · rintro ⟨⟨p, w⟩, rfl⟩
      let u : ZMod m := p + w - q + (n : ZMod m)
      have hw_eq : u + q - p - (n : ZMod m) = w := by simp only [u]; ring
      have hex_i : ∃ i : ℕ, word m (i + n - 1) = a ∧
          parikhDiff (List.parikhVector (InfiniteWord.infSlice (word m) i n)) =
            fourPointDelta p w u q := by
        by_cases hn1 : m + 1 ≤ n
        · obtain ⟨i, _, hlast, hdiff⟩ := (exists_infSlice_word_with_parikhDiff hm hn p u q).2 hn1
          rw [hw_eq] at hdiff
          exact ⟨i, by simpa [q] using hlast, hdiff⟩
        · have hnm : n = m := by omega
          by_cases hpu : p = u
          · have hwq : w = q := by rw [← hw_eq, hpu, hnm, ZMod.natCast_self]; ring
            let q₀ := q.val
            have hq0_lt : q₀ < m := ZMod.val_lt _
            have htq0 : word m q₀ = q := by
              have h : q₀ = m * 0 + q₀ := by ring
              rw [h, word_mul_add hm 0 hq0_lt, word_zero, zero_add, ZMod.natCast_zmod_val]
            refine ⟨m * q₀, ?_, ?_⟩
            · rw [hnm, show m * q₀ + m - 1 = m * q₀ + (m - 1) by omega,
                word_mul_add hm q₀ (by omega : m - 1 < m), htq0]
              rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]
              simp only [q]; ring
            · rw [hnm, infSlice_word_block hm, sigmaWord_eq_cyclicArc,
                parikhDiff_cyclicArc _ le_rfl, hpu, hwq]
              ext x; simp only [ZMod.natCast_self, add_zero, sub_self, fourPointDelta_apply]; ring
          · let s := (p - u).val
            have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦
              hpu (sub_eq_zero.mp (by
                rw [← ZMod.natCast_zmod_val (p - u), show (p - u).val = s from rfl,
                  h0, Nat.cast_zero]))
            have hs_lt : s < m := ZMod.val_lt _
            have hs_cast : (s : ZMod m) = p - u := ZMod.natCast_zmod_val _
            have hbd := boundaryLanguage_eq_univ hm (n := 2) le_rfl
            have hmem : (u, w) ∈ boundaryLanguage (word m) 2 := by rw [hbd]; trivial
            obtain ⟨v, ⟨q₀, rfl⟩, hv_ne, hv_bd⟩ := hmem
            rw [boundaryWord_def] at hv_bd
            have hq0 : word m q₀ = u := by
              have h := congrArg Prod.fst hv_bd
              rw [List.head_eq_getElem_zero, InfiniteWord.getElem_infSlice, Nat.add_zero] at h
              exact h
            have hq1 : word m (q₀ + 1) = w := by
              have h := congrArg Prod.snd hv_bd
              rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice,
                InfiniteWord.length_infSlice] at h
              exact h
            let i := m * q₀ + s
            have hi_div : i / m = q₀ := by
              rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs_lt, add_zero]
            have hti : word m i = p := by
              rw [word_mul_add hm q₀ hs_lt, hq0, hs_cast]; ring
            have hend : i + n - 1 = m * (q₀ + 1) + (s - 1) := by
              have hmul : m * (q₀ + 1) = m * q₀ + m := Nat.mul_add_one m q₀
              dsimp only [i]
              rw [hnm, hmul]
              omega
            have hti_end : word m (i + n - 1) = a := by
              rw [hend, word_mul_add hm (q₀ + 1) (by omega : s - 1 < m), hq1,
                Nat.cast_sub hs_pos, hs_cast, Nat.cast_one]
              have hwm : w = u + q - p := by
                rw [← hw_eq, hnm, ZMod.natCast_self, sub_zero]
              rw [hwm]; simp only [q]; ring
            refine ⟨i, hti_end, ?_⟩
            have hdiff := parikhDiff_infSlice_word hm i (by omega : 1 ≤ n)
            dsimp only at hdiff
            rw [hti, hti_end, hi_div, hq0] at hdiff
            have : a + 1 = q := rfl
            rw [this, hw_eq] at hdiff
            exact hdiff
      obtain ⟨i, hlast, hdiff⟩ := hex_i
      refine ⟨fourPointDelta p w u q,
        ⟨List.parikhVector (InfiniteWord.infSlice (word m) i n),
          ⟨InfiniteWord.infSlice (word m) i n, ⟨⟨i, rfl⟩, ?_, ?_⟩, rfl⟩, hdiff⟩, ?_⟩
      · intro hnil
        have := congrArg List.length hnil
        simp only [InfiniteWord.length_infSlice, List.length_nil] at this; omega
      · rw [List.getLast_eq_getElem, InfiniteWord.getElem_infSlice, InfiniteWord.length_infSlice,
          ← Nat.add_sub_assoc (by omega : 1 ≤ n)]
        exact hlast
      · ext x
        simp only [fourPointDelta_apply, u]
        have : p + w - q - -(n : ZMod m) = p + w - q + (n : ZMod m) := by ring
        rw [this]; ring
  have hinj_neg : Function.Injective (fun f : ZMod m → ℤ ↦ fun x ↦ - f x) := fun f₁ f₂ h ↦ by
    ext x; have hx := congrFun h x; dsimp only at hx; omega
  have hinj_diff : Set.InjOn parikhDiff (List.parikhVector '' S) := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hdiff
    have hl1 : u₁.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₁.1
    have hl2 : u₂.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu₂.1
    exact (parikhVector_eq_iff_parikhDiff_eq (hl1.trans hl2.symm)).mpr hdiff
  rw [← Set.InjOn.ncard_image hinj_diff, ← Set.ncard_image_of_injective _ hinj_neg, hneg_img]
  exact ncard_range_fourPointDelta_fixed_first q (- (n : ZMod m))

/-- For $m \ge 2$, $k \ge 1$, and $a \in \Sigma_m$, the number of distinct Parikh vectors of
length-$km$ factors of $\mathbf{t}_m$ starting with $a$ is $1 + m(m - 1) / 2$. -/
theorem ncard_parikhVector_first_mul [NeZero m] (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) (a : ZMod m) :
    (List.parikhVector '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k * m) |
      ∃ h : w ≠ [], w.head h = a}).ncard = 1 + m * (m - 1) / 2 :=
  ncard_parikhVector_first_eq_of_ge hm (Nat.le_mul_of_pos_left m hk) a

/-- For $m \ge 2$, $k \ge 1$, and $a \in \Sigma_m$, the number of distinct Parikh vectors of
length-$km$ factors of $\mathbf{t}_m$ ending with $a$ is $1 + m(m - 1) / 2$. -/
theorem ncard_parikhVector_last_mul [NeZero m] (hm : 2 ≤ m) {k : ℕ} (hk : 1 ≤ k) (a : ZMod m) :
    (List.parikhVector '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k * m) |
      ∃ h : w ≠ [], w.getLast h = a}).ncard = 1 + m * (m - 1) / 2 :=
  ncard_parikhVector_last_eq_of_ge hm (Nat.le_mul_of_pos_left m hk) a

/-- For $m \ge 2$, $k \ge 1$, any $r \in \mathbb{N}$ (in particular $1 \le r \le m - 1$), and
$a \in \Sigma_m$, the number of distinct Parikh vectors of length-$(km + r)$ factors of
$\mathbf{t}_m$ starting with $a$ is $1 + m(m - 1) / 2$. -/
theorem ncard_parikhVector_first_mul_add [NeZero m] (hm : 2 ≤ m) {k r : ℕ} (hk : 1 ≤ k)
    (a : ZMod m) :
    (List.parikhVector '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k * m + r) |
      ∃ h : w ≠ [], w.head h = a}).ncard = 1 + m * (m - 1) / 2 :=
  ncard_parikhVector_first_eq_of_ge hm
    (le_trans (Nat.le_mul_of_pos_left m hk) (Nat.le_add_right _ _)) a

/-- For $m \ge 2$, $k \ge 1$, any $r \in \mathbb{N}$ (in particular $1 \le r \le m - 1$), and
$a \in \Sigma_m$, the number of distinct Parikh vectors of length-$(km + r)$ factors of
$\mathbf{t}_m$ ending with $a$ is $1 + m(m - 1) / 2$. -/
theorem ncard_parikhVector_last_mul_add [NeZero m] (hm : 2 ≤ m) {k r : ℕ} (hk : 1 ≤ k)
    (a : ZMod m) :
    (List.parikhVector '' {w ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (k * m + r) |
      ∃ h : w ≠ [], w.getLast h = a}).ncard = 1 + m * (m - 1) / 2 :=
  ncard_parikhVector_last_eq_of_ge hm
    (le_trans (Nat.le_mul_of_pos_left m hk) (Nat.le_add_right _ _)) a

end CountingLemmas

end Papers.arxiv_2112_05347
