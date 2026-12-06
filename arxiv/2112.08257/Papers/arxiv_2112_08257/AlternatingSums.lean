module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating Sums on Tuples and Ordered Rightmost-Atom Inequalities

Alternating sums $\sum_{k=0}^{d-1} (-1)^{d - 1 - k} v_k$ on tuples `Fin d → G` and the ordered
alternating-sum bounds underlying Lemma 1 in Pavle Saksida,
*Discrete nonlinear Fourier transforms and their inverses*, `arXiv:2112.08257`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Alternating sums**: `altSum`, `altSum_snoc`, `altSum_cons`, `altSum_map`,
  `altSum_even_eq_sum_pairs`, `altSum_odd_eq_first_add_sum_pairs`,
  `altSum_odd_eq_last_sub_sum_pairs`.
- **Ordered bounds & Lemma 1**: `not_altSum_lt_last_singleton`, `altSum_even_pos`,
  `altSum_odd_le_last`, `altSum_odd_lt_last`, `altSum_odd_eq_last_iff`.

## Source correspondence

- Section 4, Lemma 1 (lines 663--691) and rightmost/zero atom isolation
  (lines 738--765).

## Formalization Notes

- **Lemma 1 (lines 663--671)**: Odd tuple length $2k - 1 \ge 1$ requires
  $k \ge 1$, and at $k = 1$, $n_1 = N$ (0-indexed: `f 0 = N - 1`), the singleton alternating sum
  equals $x_N$, refuting $x_N > x_N$ (`not_altSum_lt_last_singleton`). We prove the unconditional
  bound `altSum_odd_le_last`, the repaired strict inequality `altSum_odd_lt_last` under
  $2 \le k \lor n_1 < N - 1$, and the sharp equality characterization `altSum_odd_eq_last_iff`.
-/

public section

open Finset

namespace Papers.arxiv_2112_08257

/-! ### 1. Alternating Sums on `Fin d → G` -/

section AltSum

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Alternating sum $\sum_{k=0}^{d-1} (-1)^{d - 1 - k} v_k =
v_{d-1} - v_{d-2} + \dots + (-1)^{d-1} v_0$ of a tuple `v : Fin d → G` in an additive commutative
group. -/
def altSum {d : ℕ} (v : Fin d → G) : G :=
  ∑ k : Fin d, (-1 : ℤ) ^ (d - 1 - (k : ℕ)) • v k

/-- Defining equation for `altSum`. -/
theorem altSum_def {d : ℕ} (v : Fin d → G) :
    altSum v = ∑ k : Fin d, (-1 : ℤ) ^ (d - 1 - (k : ℕ)) • v k := by
  rfl

@[simp, grind =]
theorem altSum_zero (v : Fin 0 → G) : altSum v = 0 := by
  simp [altSum_def]

@[simp, grind =]
theorem altSum_one (v : Fin 1 → G) : altSum v = v 0 := by
  simp [altSum_def]

/-- Alternating sum of a pair `v : Fin 2 → G` equals `v 1 - v 0`. -/
theorem altSum_two (v : Fin 2 → G) : altSum v = v 1 - v 0 := by
  rw [altSum_def, Fin.sum_univ_two]
  simp [sub_eq_add_neg, add_comm]

/-- Alternating sum of a triple `v : Fin 3 → G` equals `v 2 - v 1 + v 0`. -/
theorem altSum_three (v : Fin 3 → G) : altSum v = v 2 - v 1 + v 0 := by
  rw [altSum_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  abel

/-- Reindexing `altSum` along `Fin.cast` preserves the alternating sum. -/
theorem altSum_comp_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : Fin d₂ → G) :
    altSum (v ∘ Fin.cast h) = altSum v := by
  subst h
  rfl

@[simp, grind =]
theorem altSum_snoc {d : ℕ} (v : Fin d → G) (a : G) :
    altSum (Fin.snoc v a) = a - altSum v := by
  rw [altSum_def, Fin.sum_univ_castSucc]
  simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Nat.sub_self,
    pow_zero, one_smul, Fin.snoc_last]
  have hsum :
      (∑ i : Fin d, (-1 : ℤ) ^ (d - (i : ℕ)) • v i) = -altSum v := by
    rw [altSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : d - (i : ℕ) = d - 1 - (i : ℕ) + 1 := by omega
    rw [hi, pow_succ, mul_neg, mul_one, neg_smul]
  rw [hsum]
  abel

@[simp, grind =]
theorem altSum_cons {d : ℕ} (a : G) (v : Fin d → G) :
    altSum (Fin.cons a v) = altSum v + (-1 : ℤ) ^ d • a := by
  rw [altSum_def, Fin.sum_univ_succ]
  simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.cons_zero, Fin.val_succ,
    Fin.cons_succ]
  have htail :
      (∑ i : Fin d, (-1 : ℤ) ^ (d - ((i : ℕ) + 1)) • v i) = altSum v := by
    rw [altSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : d - ((i : ℕ) + 1) = d - 1 - (i : ℕ) := by omega
    rw [hi]
  rw [htail, add_comm]

/-- Any additive monoid homomorphism commutes with `altSum`. -/
theorem altSum_map {F : Type*} [FunLike F G H] [AddMonoidHomClass F G H] (φ : F) {d : ℕ}
    (v : Fin d → G) :
    altSum (fun k ↦ φ (v k)) = φ (altSum v) := by
  rw [altSum_def, altSum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul]

@[simp, norm_cast]
theorem altSum_intCast {R : Type*} [Ring R] {d : ℕ} (v : Fin d → ℤ) :
    altSum (fun k ↦ (v k : R)) = ((altSum v : ℤ) : R) :=
  altSum_map (Int.castRingHom R) v

@[simp, grind =]
theorem altSum_smul {R : Type*} [Monoid R] [DistribMulAction R G] (c : R) {d : ℕ}
    (v : Fin d → G) :
    altSum (c • v) = c • altSum v :=
  altSum_map (AddMonoidHom.mk' (c • ·) (smul_add c)) v

@[simp, grind =]
theorem altSum_zero_vec {d : ℕ} : altSum (0 : Fin d → G) = 0 := by
  simp [altSum_def]

@[simp, grind =]
theorem altSum_add {d : ℕ} (u v : Fin d → G) :
    altSum (u + v) = altSum u + altSum v := by
  simp only [altSum_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem altSum_neg {d : ℕ} (v : Fin d → G) :
    altSum (-v) = -altSum v := by
  simp only [altSum_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

@[simp, grind =]
theorem altSum_sub {d : ℕ} (u v : Fin d → G) :
    altSum (u - v) = altSum u - altSum v := by
  rw [sub_eq_add_neg, altSum_add, altSum_neg, ← sub_eq_add_neg]

/-- An even-length alternating sum `altSum v` (`v : Fin (2 * k) → G`) decomposes as the sum of
consecutive odd-minus-even differences `v (2j + 1) - v (2j)`. -/
theorem altSum_even_eq_sum_pairs {k : ℕ} (v : Fin (2 * k) → G) :
    altSum v = ∑ j : Fin k, (v ⟨2 * j + 1, by omega⟩ - v ⟨2 * j, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlen : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    let w : Fin (2 * k + 1 + 1) → G := v ∘ Fin.cast hlen.symm
    have hw : altSum v = altSum w := (altSum_comp_cast hlen.symm v).symm
    have hsnoc₁ : w = Fin.snoc (Fin.init w) (w (Fin.last (2 * k + 1))) :=
      (Fin.snoc_init_self w).symm
    have hsnoc₂ : Fin.init w = Fin.snoc (Fin.init (Fin.init w)) (Fin.init w (Fin.last (2 * k))) :=
      (Fin.snoc_init_self (Fin.init w)).symm
    rw [hw, hsnoc₁, altSum_snoc, hsnoc₂, altSum_snoc, ih (Fin.init (Fin.init w)),
      Fin.sum_univ_castSucc]
    have hsum :
        (∑ j : Fin k,
            (Fin.init (Fin.init w) ⟨2 * j + 1, by omega⟩ -
              Fin.init (Fin.init w) ⟨2 * j, by omega⟩)) =
          ∑ j : Fin k,
            (v ⟨2 * (j.castSucc : ℕ) + 1, by omega⟩ -
              v ⟨2 * (j.castSucc : ℕ), by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [w, Fin.init]
    rw [hsum]
    have hlast₁ : w (Fin.last (2 * k + 1)) = v ⟨2 * k + 1, by omega⟩ := by
      simp [w, Fin.last]
    have hlast₂ : Fin.init w (Fin.last (2 * k)) = v ⟨2 * k, by omega⟩ := by
      simp [w, Fin.init, Fin.last]
    rw [hlast₁, hlast₂]
    simp only [Fin.val_last]
    abel

/-- An odd-length alternating sum `altSum v` (`v : Fin (2 * k + 1) → G`) equals `v 0` plus the sum
of shifted differences `v (2j + 2) - v (2j + 1)`. -/
theorem altSum_odd_eq_first_add_sum_pairs {k : ℕ} (v : Fin (2 * k + 1) → G) :
    altSum v = v 0 + ∑ j : Fin k, (v ⟨2 * j + 2, by omega⟩ - v ⟨2 * j + 1, by omega⟩) := by
  conv_lhs => rw [← Fin.cons_self_tail v]
  rw [altSum_cons, pow_mul, neg_one_sq, one_pow, one_smul, add_comm,
    altSum_even_eq_sum_pairs (Fin.tail v)]
  congr 1

/-- An odd-length alternating sum `altSum v` (`v : Fin (2 * k + 1) → G`) equals the last entry
`v (2k)` minus the sum of differences `v (2j + 1) - v (2j)`. -/
theorem altSum_odd_eq_last_sub_sum_pairs {k : ℕ} (v : Fin (2 * k + 1) → G) :
    altSum v =
      v ⟨2 * k, by omega⟩ - ∑ j : Fin k, (v ⟨2 * j + 1, by omega⟩ - v ⟨2 * j, by omega⟩) := by
  conv_lhs => rw [← Fin.snoc_init_self v]
  rw [altSum_snoc, altSum_even_eq_sum_pairs (Fin.init v)]
  congr 1

end AltSum

/-! ### 2. Ordered Alternating-Sum Inequalities and Singleton Counterexample -/

section OrderedAltSum

/-- Concrete counterexample showing that for $N = 1$, $k = 1$ (odd length $2k - 1 = 1$), strictly
increasing $x : \mathrm{Fin}\,1 \to \mathbb{R}$ in $(0, 1)$ given by $x_0 = 1/2$, and strictly
increasing $f : \mathrm{Fin}\,1 \to \mathrm{Fin}\,1$ given by $f_0 = 0$, the strict inequality
`altSum (x ∘ f) < x 0` fails because `altSum (x ∘ f) = x 0`. -/
theorem not_altSum_lt_last_singleton :
    let x : Fin 1 → ℝ := ![1 / 2]
    let f : Fin 1 → Fin 1 := ![0]
    StrictMono x ∧ (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono f ∧
      ¬ (altSum (x ∘ f) < x ⟨0, by omega⟩) := by
  refine ⟨Subsingleton.strictMono _, ?_, Subsingleton.strictMono _, ?_⟩
  · intro i
    fin_cases i
    simp only [Matrix.cons_val_fin_one, Set.mem_Ioo]
    norm_num
  · simp

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- For a strictly increasing sequence `x : Fin N → G` and a strictly increasing index tuple
`f : Fin (2 * k) → Fin N` of positive even length (`1 ≤ k`), the alternating sum
`altSum (x ∘ f)` is strictly positive. -/
theorem altSum_even_pos {N k : ℕ} (hk : 1 ≤ k) {x : Fin N → G} (hx : StrictMono x)
    {f : Fin (2 * k) → Fin N} (hf : StrictMono f) :
    0 < altSum (x ∘ f) := by
  rw [altSum_even_eq_sum_pairs]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun j _ ↦ sub_pos.mpr ?_) hne
  exact hx (hf (show (⟨2 * j, by omega⟩ : Fin (2 * k)) < ⟨2 * j + 1, by omega⟩ by
    simp [Fin.lt_def]))

/-- For a strictly increasing sequence `x : Fin N → G` and a strictly increasing index tuple
`f : Fin (2 * k - 1) → Fin N` of odd length (`1 ≤ k`), the alternating sum `altSum (x ∘ f)` is at
least its initial term `x (f 0)`. -/
theorem le_altSum_odd {N k : ℕ} (hk : 1 ≤ k) {x : Fin N → G} (hx : StrictMono x)
    {f : Fin (2 * k - 1) → Fin N} (hf : StrictMono f) :
    x (f ⟨0, by omega⟩) ≤ altSum (x ∘ f) := by
  have hlen : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  rw [← altSum_comp_cast hlen (x ∘ f), altSum_odd_eq_first_add_sum_pairs]
  have h0 : ((x ∘ f) ∘ Fin.cast hlen) 0 = x (f ⟨0, by omega⟩) := rfl
  rw [h0]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (le_of_lt ?_))
  exact hx (hf (show (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) < ⟨2 * j + 2, by omega⟩ by
    simp [Fin.lt_def]))

/-- For a strictly increasing sequence `x : Fin N → G` and a strictly increasing index tuple
`f : Fin (2 * k - 1) → Fin N` of odd length at least `3` (`2 ≤ k`), the alternating sum
`altSum (x ∘ f)` is strictly greater than its initial term `x (f 0)`. -/
theorem lt_altSum_odd {N k : ℕ} (hk : 2 ≤ k) {x : Fin N → G} (hx : StrictMono x)
    {f : Fin (2 * k - 1) → Fin N} (hf : StrictMono f) :
    x (f ⟨0, by omega⟩) < altSum (x ∘ f) := by
  have hlen : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  rw [← altSum_comp_cast hlen (x ∘ f), altSum_odd_eq_first_add_sum_pairs]
  have h0 : ((x ∘ f) ∘ Fin.cast hlen) 0 = x (f ⟨0, by omega⟩) := rfl
  rw [h0]
  have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine lt_add_of_pos_right _ (Finset.sum_pos (fun j _ ↦ sub_pos.mpr ?_) hne)
  exact hx (hf (show (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) < ⟨2 * j + 2, by omega⟩ by
    simp [Fin.lt_def]))

/-- For a strictly increasing sequence `x : Fin N → G` (`0 < N`) and a strictly increasing index
tuple `f : Fin (2 * k - 1) → Fin N` of odd length (`1 ≤ k`), the alternating sum `altSum (x ∘ f)`
is unconditionally bounded above by `x ⟨N - 1, by omega⟩`. -/
theorem altSum_odd_le_last {N k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {x : Fin N → G}
    (hx : StrictMono x) {f : Fin (2 * k - 1) → Fin N} (hf : StrictMono f) :
    altSum (x ∘ f) ≤ x ⟨N - 1, by omega⟩ := by
  have hlen : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  rw [← altSum_comp_cast hlen (x ∘ f), altSum_odd_eq_last_sub_sum_pairs]
  have hnonneg :
      0 ≤ ∑ j : Fin (k - 1),
        (((x ∘ f) ∘ Fin.cast hlen) ⟨2 * j + 1, by omega⟩ -
          ((x ∘ f) ∘ Fin.cast hlen) ⟨2 * j, by omega⟩) := by
    refine Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (le_of_lt ?_)
    exact hx (hf (show (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) < ⟨2 * j + 1, by omega⟩ by
      simp [Fin.lt_def]))
  refine le_trans (sub_le_self _ hnonneg) (hx.monotone ?_)
  simp only [Fin.le_def, Fin.cast_mk]
  have hlt := (f ⟨2 * (k - 1), by omega⟩).isLt
  omega

/-- For a strictly increasing sequence `x : Fin N → G` (`0 < N`) and a strictly increasing index
tuple `f : Fin (2 * k - 1) → Fin N` of odd length (`1 ≤ k`), if either `2 ≤ k` or
`(f ⟨0, by omega⟩ : ℕ) < N - 1`, then `altSum (x ∘ f) < x ⟨N - 1, by omega⟩`. -/
theorem altSum_odd_lt_last {N k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {x : Fin N → G}
    (hx : StrictMono x) {f : Fin (2 * k - 1) → Fin N} (hf : StrictMono f)
    (h : 2 ≤ k ∨ (f ⟨0, by omega⟩ : ℕ) < N - 1) :
    altSum (x ∘ f) < x ⟨N - 1, by omega⟩ := by
  by_cases hk2 : 2 ≤ k
  · have hlen : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    rw [← altSum_comp_cast hlen (x ∘ f), altSum_odd_eq_last_sub_sum_pairs]
    have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hpos :
        0 < ∑ j : Fin (k - 1),
          (((x ∘ f) ∘ Fin.cast hlen) ⟨2 * j + 1, by omega⟩ -
            ((x ∘ f) ∘ Fin.cast hlen) ⟨2 * j, by omega⟩) := by
      refine Finset.sum_pos (fun j _ ↦ sub_pos.mpr ?_) hne
      exact hx (hf (show (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) < ⟨2 * j + 1, by omega⟩ by
        simp [Fin.lt_def]))
    refine lt_of_lt_of_le (sub_lt_self _ hpos) (hx.monotone ?_)
    simp only [Fin.le_def, Fin.cast_mk]
    have hlt := (f ⟨2 * (k - 1), by omega⟩).isLt
    omega
  · obtain rfl : k = 1 := by omega
    have hf0 : (f ⟨0, by omega⟩ : ℕ) < N - 1 := h.resolve_left hk2
    rw [altSum_one]
    exact hx (show f 0 < ⟨N - 1, by omega⟩ by simpa [Fin.lt_def] using hf0)

/-- Under `1 ≤ k`, `0 < N`, `StrictMono x`, and `StrictMono f`, the odd-length alternating sum
`altSum (x ∘ f)` equals `x ⟨N - 1, by omega⟩` if and only if `k = 1` and
`(f ⟨0, by omega⟩ : ℕ) = N - 1`. -/
theorem altSum_odd_eq_last_iff {N k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {x : Fin N → G}
    (hx : StrictMono x) {f : Fin (2 * k - 1) → Fin N} (hf : StrictMono f) :
    altSum (x ∘ f) = x ⟨N - 1, by omega⟩ ↔ k = 1 ∧ (f ⟨0, by omega⟩ : ℕ) = N - 1 := by
  constructor
  · intro heq
    by_contra hnot
    have hlt0 := (f ⟨0, by omega⟩).isLt
    have hor : 2 ≤ k ∨ (f ⟨0, by omega⟩ : ℕ) < N - 1 := by omega
    exact (altSum_odd_lt_last hk hN hx hf hor).ne heq
  · rintro ⟨rfl, hf0⟩
    rw [altSum_one, Function.comp_apply]
    congr 1
    ext
    simpa using hf0

end OrderedAltSum

end Papers.arxiv_2112_08257

end
