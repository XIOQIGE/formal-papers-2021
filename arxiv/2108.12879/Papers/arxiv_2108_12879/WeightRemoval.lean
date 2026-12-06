module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.FanGadget
public import Papers.arxiv_2108_12879.WheelPlanarity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Removing Negative Edge Weights via Polynomial Interpolation (Lemma 10)

This module proves **Lemma 10** (`lem: remove weights` in `per-hadw.tex`): `#PerfMatch` on
`±1`-weighted ring blowups with no `-1` edges incident to blowup vertices admits a polynomial-time
counting Turing reduction to unweighted `#PerfMatch` on ring blowups.

1. **Integer finite-difference interpolation** (`poly_eval_neg_one_eq_sum_choose`): any polynomial
   `p ∈ ℤ[X]` of degree `≤ d` satisfies
   `p(-1) = ∑_{k=0}^d (-1)^k * (d + 1).choose (k + 1) * p(k)`.
2. **Simultaneous parallel length-3 fan replacement** (`fanMultiGraph`,
   `perfMatchWeighted_fanMultiGraph`, `isRingBlowup_fanMultiGraph`): replacing a list `L` of
   non-blowup-incident edges by `k` internally disjoint length-3 paths each evaluates the edge
   polynomial at `x = k` while preserving `IsRingBlowup` via `IsOuterPlaneGraph.replaceEdgeWithFan`.
3. **Polynomial-time Turing reduction** (`lemma_removeWeights_int`, `lemma_removeWeights`):
   queries `k = 0, …, ⌊n/2⌋` in a single batch and combines the oracle answers via the exact
   integer binomial formula.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM Polynomial

/-! ### 1. Integer Finite-Difference Polynomial Interpolation -/

section FiniteDifference

/-- The `N`-th alternating binomial moment of degree `r < N` vanishes:
`∑_{j=0}^N (-1)^j * C(N, j) * j^r = 0`. -/
theorem sum_neg_one_pow_choose_mul_pow_eq_zero :
    ∀ (N r : ℕ), r < N →
      ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ j * (N.choose j : ℤ) * (j : ℤ) ^ r = 0 := by
  intro N
  induction N with
  | zero => intro r hr; omega
  | succ N ih =>
    intro r hr
    cases r with
    | zero =>
      have h : ∑ j ∈ Finset.range (N + 1 + 1),
          (-1 : ℤ) ^ j * ((N + 1).choose j : ℤ) * (j : ℤ) ^ 0 =
          ((-1 : ℤ) + 1) ^ (N + 1) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [mul_comm]
      rw [h]
      simp
    | succ r =>
      -- Drop the `j = 0` term since `0^(r+1) = 0`, then apply `j * C(N+1, j) = (N+1) * C(N, j-1)`.
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero r), mul_zero, add_zero]
      have hrewrite : ∀ i ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (i + 1) * ((N + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) ^ (r + 1) =
          -(N + 1 : ℤ) * ((-1 : ℤ) ^ i * (N.choose i : ℤ) * ((i : ℤ) + 1) ^ r) := by
        intro i _
        have hchoose : ((N + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) =
            (N + 1 : ℤ) * (N.choose i : ℤ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq N i).symm
        push_cast
        rw [pow_succ (-1 : ℤ) i, pow_succ ((i : ℤ) + 1) r]
        have hch' : ((N + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1) =
            (N + 1 : ℤ) * (N.choose i : ℤ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hchoose
        calc (-1 : ℤ) ^ i * -1 * ((N + 1).choose (i + 1) : ℤ) *
              (((i : ℤ) + 1) ^ r * ((i : ℤ) + 1))
            = -((-1 : ℤ) ^ i * (((N + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1)) *
                ((i : ℤ) + 1) ^ r) := by ring
          _ = -((-1 : ℤ) ^ i * ((N + 1 : ℤ) * (N.choose i : ℤ)) * ((i : ℤ) + 1) ^ r) := by
                rw [hch']
          _ = -(N + 1 : ℤ) * ((-1 : ℤ) ^ i * (N.choose i : ℤ) * ((i : ℤ) + 1) ^ r) := by ring
      rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
      suffices hinner : ∑ i ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ i * (N.choose i : ℤ) * ((i : ℤ) + 1) ^ r = 0 by
        rw [hinner, mul_zero]
      have hexp : ∀ i ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ i * (N.choose i : ℤ) * ((i : ℤ) + 1) ^ r =
          ∑ t ∈ Finset.range (r + 1),
            (r.choose t : ℤ) * ((-1 : ℤ) ^ i * (N.choose i : ℤ) * (i : ℤ) ^ t) := by
        intro i _
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [one_pow, mul_one]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [← Finset.mul_sum, ih t (by rw [Finset.mem_range] at ht; omega), mul_zero]

/-- **Integer Finite-Difference Interpolation at `-1`**: every polynomial `p ∈ ℤ[X]` of degree
`≤ d` satisfies `p(-1) = ∑_{k=0}^d (-1)^k * C(d + 1, k + 1) * p(k)`. -/
theorem poly_eval_neg_one_eq_sum_choose (p : Polynomial ℤ) (d : ℕ) (hd : p.natDegree ≤ d) :
    p.eval (-1 : ℤ) =
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) * p.eval (k : ℤ) := by
  have hmono : ∀ m ≤ d,
      (-1 : ℤ) ^ m =
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) * (k : ℤ) ^ m := by
    intro m hm
    -- Expand `∑_{j=0}^{d+1} (-1)^j * C(d+1, j) * (j - 1)^m = 0`.
    have hzero : ∑ j ∈ Finset.range (d + 1 + 1),
        (-1 : ℤ) ^ j * ((d + 1).choose j : ℤ) * ((j : ℤ) - 1) ^ m = 0 := by
      have hexp : ∀ j ∈ Finset.range (d + 1 + 1),
          (-1 : ℤ) ^ j * ((d + 1).choose j : ℤ) * ((j : ℤ) - 1) ^ m =
          ∑ t ∈ Finset.range (m + 1),
            ((-1 : ℤ) ^ (m - t) * (m.choose t : ℤ)) *
              ((-1 : ℤ) ^ j * ((d + 1).choose j : ℤ) * (j : ℤ) ^ t) := by
        intro j _
        rw [show (j : ℤ) - 1 = (j : ℤ) + (-1 : ℤ) by ring, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [← Finset.mul_sum,
        sum_neg_one_pow_choose_mul_pow_eq_zero (d + 1) t (by rw [Finset.mem_range] at ht; omega),
        mul_zero]
    rw [Finset.sum_range_succ'] at hzero
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_sub]
      at hzero
    have hstep : ∀ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (k + 1) * ((d + 1).choose (k + 1) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) ^ m =
        -((-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) * (k : ℤ) ^ m) := by
      intro k _
      push_cast
      rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring, pow_succ]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib] at hzero
    linarith
  have hsum : p = ∑ m ∈ Finset.range (d + 1), Polynomial.C (p.coeff m) * Polynomial.X ^ m :=
    p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)
  conv_lhs => rw [hsum]
  conv_rhs =>
    arg 2; ext k
    rw [hsum]
  simp_rw [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
  simp only [Polynomial.coe_evalRingHom, eval_C, eval_X]
  calc ∑ m ∈ Finset.range (d + 1), p.coeff m * (-1 : ℤ) ^ m
      = ∑ m ∈ Finset.range (d + 1), p.coeff m *
          (∑ k ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) * (k : ℤ) ^ m) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hmono m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    _ = ∑ m ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) * (p.coeff m * (k : ℤ) ^ m) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) * (p.coeff m * (k : ℤ) ^ m) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ k * ((d + 1).choose (k + 1) : ℤ) *
            ∑ m ∈ Finset.range (d + 1), p.coeff m * (k : ℤ) ^ m := by
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm

end FiniteDifference

/-! ### 2. Simultaneous Multi-Edge Parallel Fan Replacement -/

section MultiFan

variable {V : Type*}

/-- Replacing every edge `(u, v)` in a list `L : List (V × V)` simultaneously by `k` internally
disjoint length-3 paths `u — (idx, t, 0) — (idx, t, 1) — v`. -/
@[expose]
def fanMultiGraph (G : SimpleGraph V) (L : List (V × V)) (k : ℕ) :
    SimpleGraph (V ⊕ Fin L.length × Fin k × Fin 2) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b ∧ ∀ p ∈ L, s(a, b) ≠ s(p.1, p.2)
    | .inl a, .inr (idx, _, b) => (a = L[idx].1 ∧ b = 0) ∨ (a = L[idx].2 ∧ b = 1)
    | .inr (idx, _, b), .inl a => (a = L[idx].1 ∧ b = 0) ∨ (a = L[idx].2 ∧ b = 1)
    | .inr (idx₁, t₁, b₁), .inr (idx₂, t₂, b₂) => idx₁ = idx₂ ∧ t₁ = t₂ ∧ b₁ ≠ b₂
  symm := ⟨by
    rintro (a | ⟨i₁, t₁, b₁⟩) (c | ⟨i₂, t₂, b₂⟩) h
    · exact ⟨h.1.symm, fun p hp ↦ by rw [Sym2.eq_swap]; exact h.2 p hp⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | ⟨i, t, b⟩) h
    · exact G.loopless.irrefl a h.1
    · exact h.2.2 rfl⟩

/-- Graph isomorphism peeling off the head `(u, v)` of `L` from `fanMultiGraph G ((u, v) :: rest) k`
as `replaceEdgeWithFan (fanMultiGraph G rest k) (.inl u) (.inl v) k`. -/
private def fanMultiGraph_cons_iso (G : SimpleGraph V) (u v : V) (rest : List (V × V)) (k : ℕ) :
    fanMultiGraph G ((u, v) :: rest) k ≃g
      replaceEdgeWithFan (fanMultiGraph G rest k) (.inl u) (.inl v) k where
  toFun x := match x with
    | .inl a => .inl (.inl a)
    | .inr (idx, t, b) =>
        match idx with
        | ⟨0, _⟩ => .inr (t, b)
        | ⟨i + 1, hi⟩ => .inl (.inr (⟨i, Nat.lt_of_succ_lt_succ hi⟩, t, b))
  invFun y := match y with
    | .inl (.inl a) => .inl a
    | .inl (.inr (idx, t, b)) => .inr (idx.succ, t, b)
    | .inr (t, b) => .inr (⟨0, Nat.zero_lt_succ _⟩, t, b)
  left_inv := by
    rintro (a | ⟨⟨_ | i, hi⟩, t, b⟩) <;> rfl
  right_inv := by
    rintro ((a | ⟨idx, t, b⟩) | ⟨t, b⟩) <;> rfl
  map_rel_iff' := by
    rintro (a | ⟨⟨_ | i₁, hi₁⟩, t₁, b₁⟩) (c | ⟨⟨_ | i₂, hi₂⟩, t₂, b₂⟩)
    · dsimp only [fanMultiGraph, replaceEdgeWithFan]
      rw [List.forall_mem_cons]
      have hsym : s((Sum.inl a : V ⊕ Fin rest.length × Fin k × Fin 2), Sum.inl c) =
          s(Sum.inl u, Sum.inl v) ↔ s(a, c) = s(u, v) := by
        simp only [Sym2.eq_iff, Sum.inl.injEq]
      constructor
      · rintro ⟨⟨hadj, hrest⟩, hne⟩
        exact ⟨hadj, fun h ↦ hne (hsym.mpr h), hrest⟩
      · rintro ⟨hadj, huv, hrest⟩
        exact ⟨⟨hadj, hrest⟩, fun h ↦ huv (hsym.mp h)⟩
    · change ((Sum.inl a = Sum.inl u ∧ b₂ = 0) ∨ (Sum.inl a = Sum.inl v ∧ b₂ = 1)) ↔
        ((a = u ∧ b₂ = 0) ∨ (a = v ∧ b₂ = 1))
      simp only [Sum.inl.injEq]
    · let j₂ : Fin rest.length := ⟨i₂, Nat.lt_of_succ_lt_succ hi₂⟩
      change ((a = rest[j₂].1 ∧ b₂ = 0) ∨ (a = rest[j₂].2 ∧ b₂ = 1)) ∧
          s((Sum.inl a : V ⊕ Fin rest.length × Fin k × Fin 2), Sum.inr (j₂, t₂, b₂)) ≠
            s(Sum.inl u, Sum.inl v) ↔
        ((a = rest[j₂].1 ∧ b₂ = 0) ∨ (a = rest[j₂].2 ∧ b₂ = 1))
      refine ⟨And.left, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
    · change ((Sum.inl c = Sum.inl u ∧ b₁ = 0) ∨ (Sum.inl c = Sum.inl v ∧ b₁ = 1)) ↔
        ((c = u ∧ b₁ = 0) ∨ (c = v ∧ b₁ = 1))
      simp only [Sum.inl.injEq]
    · change (t₁ = t₂ ∧ b₁ ≠ b₂) ↔
        ((⟨0, hi₁⟩ : Fin (rest.length + 1)) = ⟨0, hi₂⟩ ∧ t₁ = t₂ ∧ b₁ ≠ b₂)
      simp only [true_and]
    · let j₂ : Fin rest.length := ⟨i₂, Nat.lt_of_succ_lt_succ hi₂⟩
      change (((Sum.inr (j₂, t₂, b₂) : V ⊕ Fin rest.length × Fin k × Fin 2) = Sum.inl u ∧ b₁ = 0) ∨
          ((Sum.inr (j₂, t₂, b₂) : V ⊕ Fin rest.length × Fin k × Fin 2) = Sum.inl v ∧ b₁ = 1)) ↔
        ((⟨0, hi₁⟩ : Fin (rest.length + 1)) = ⟨i₂ + 1, hi₂⟩ ∧ t₁ = t₂ ∧ b₁ ≠ b₂)
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
      · rintro ⟨h, _⟩; cases h
    · let j₁ : Fin rest.length := ⟨i₁, Nat.lt_of_succ_lt_succ hi₁⟩
      change ((c = rest[j₁].1 ∧ b₁ = 0) ∨ (c = rest[j₁].2 ∧ b₁ = 1)) ∧
          s((Sum.inr (j₁, t₁, b₁) : V ⊕ Fin rest.length × Fin k × Fin 2), Sum.inl c) ≠
            s(Sum.inl u, Sum.inl v) ↔
        ((c = rest[j₁].1 ∧ b₁ = 0) ∨ (c = rest[j₁].2 ∧ b₁ = 1))
      refine ⟨And.left, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · let j₁ : Fin rest.length := ⟨i₁, Nat.lt_of_succ_lt_succ hi₁⟩
      change (((Sum.inr (j₁, t₁, b₁) : V ⊕ Fin rest.length × Fin k × Fin 2) = Sum.inl u ∧ b₂ = 0) ∨
          ((Sum.inr (j₁, t₁, b₁) : V ⊕ Fin rest.length × Fin k × Fin 2) = Sum.inl v ∧ b₂ = 1)) ↔
        ((⟨i₁ + 1, hi₁⟩ : Fin (rest.length + 1)) = ⟨0, hi₂⟩ ∧ t₁ = t₂ ∧ b₁ ≠ b₂)
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
      · rintro ⟨h, _⟩; cases h
    · let j₁ : Fin rest.length := ⟨i₁, Nat.lt_of_succ_lt_succ hi₁⟩
      let j₂ : Fin rest.length := ⟨i₂, Nat.lt_of_succ_lt_succ hi₂⟩
      change ((j₁ = j₂ ∧ t₁ = t₂ ∧ b₁ ≠ b₂) ∧
          s((Sum.inr (j₁, t₁, b₁) : V ⊕ Fin rest.length × Fin k × Fin 2), Sum.inr (j₂, t₂, b₂)) ≠
            s(Sum.inl u, Sum.inl v)) ↔
        ((⟨i₁ + 1, hi₁⟩ : Fin (rest.length + 1)) = ⟨i₂ + 1, hi₂⟩ ∧ t₁ = t₂ ∧ b₁ ≠ b₂)
      simp only [j₁, j₂, Fin.ext_iff, Nat.succ.injEq]
      refine ⟨And.left, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private def fanMultiGraph_nil_iso (G : SimpleGraph V) (k : ℕ) :
    fanMultiGraph G [] k ≃g G where
  toFun x := match x with
    | .inl a => a
    | .inr (idx, _, _) => Fin.elim0 idx
  invFun a := .inl a
  left_inv := by
    rintro (a | ⟨idx, _, _⟩)
    · rfl
    · exact Fin.elim0 idx
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro (a | ⟨idx, _, _⟩) (b | ⟨idx₂, _, _⟩)
    · simp [fanMultiGraph]
    · exact Fin.elim0 idx₂
    · exact Fin.elim0 idx
    · exact Fin.elim0 idx

/-- Weight function on `fanMultiGraph G L k`: preserves `w` on original vertices and assigns `1`
to all fan edges. -/
def fanMultiWeight {R : Type*} [Ring R] (w : Sym2 V → R) (L : List (V × V)) (k : ℕ) :
    Sym2 (V ⊕ Fin L.length × Fin k × Fin 2) → R :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl a, .inl b => w s(a, b)
    | _, _ => 1, by
    rintro (a | _) (b | _)
    · exact congrArg w Sym2.eq_swap
    · rfl
    · rfl
    · rfl⟩

/-- Generalized multi-edge fan replacement: reweights every edge in `L` to `(k : R)` while keeping
`w` on all other edges of `G`. -/
theorem perfMatchWeighted_fanMultiGraph_weight {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (w : Sym2 V → R) (L : List (V × V)) (k : ℕ)
    (hL_adj : ∀ p ∈ L, G.Adj p.1 p.2)
    (hL_uniq : L.Pairwise fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2)) :
    perfMatchWeighted (fanMultiGraph G L k) (fanMultiWeight w L k) =
      perfMatchWeighted G
        (let : DecidableEq V := Classical.decEq V
         fun e ↦ if ∃ p ∈ L, s(p.1, p.2) = e then (k : R) else w e) := by
  classical
  induction L generalizing w with
  | nil =>
    rw [perfMatchWeighted_iso (fanMultiGraph_nil_iso G k) (wH := w) (by
      rintro (a | ⟨idx, _, _⟩) (b | ⟨idx₂, _, _⟩) _
      · rfl
      · exact Fin.elim0 idx₂
      · exact Fin.elim0 idx
      · exact Fin.elim0 idx)]
    simp
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    rw [List.pairwise_cons] at hL_uniq
    have huv : G.Adj u v := hL_adj (u, v) List.mem_cons_self
    have hrest_adj : ∀ p ∈ rest, G.Adj p.1 p.2 := fun p hp ↦ hL_adj p (List.mem_cons_of_mem _ hp)
    have hfan_adj : (fanMultiGraph G rest k).Adj (.inl u) (.inl v) :=
      ⟨huv, fun p hp ↦ hL_uniq.1 p hp⟩
    rw [perfMatchWeighted_iso (fanMultiGraph_cons_iso G u v rest k)
      (wH := replaceEdgeWithFanWeight (fanMultiWeight w rest k) k) (by
      rintro (a | ⟨⟨_ | i₁, hi₁⟩, t₁, b₁⟩) (c | ⟨⟨_ | i₂, hi₂⟩, t₂, b₂⟩) _ <;> rfl)]
    rw [perfMatchWeighted_replaceEdgeWithFan _ _ _ _ hfan_adj k]
    have hw_eq : Function.update (fanMultiWeight w rest k) s(.inl u, .inl v) (k : R) =
        fanMultiWeight (Function.update w s(u, v) (k : R)) rest k := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with a | ⟨i₁, t₁, b₁⟩ <;> rcases y with c | ⟨i₂, t₂, b₂⟩
        · simp only [Function.update_apply, fanMultiWeight, Sym2.lift_mk]
          have hiff : s((Sum.inl a : V ⊕ Fin rest.length × Fin k × Fin 2), Sum.inl c) =
              s(Sum.inl u, Sum.inl v) ↔ s(a, c) = s(u, v) := by
            simp only [Sym2.eq_iff, Sum.inl.injEq]
          by_cases h : s(a, c) = s(u, v)
          · simp [h, hiff.mpr h]
          · simp [h, mt hiff.mp h]
        · have hne : s((Sum.inl a : V ⊕ Fin rest.length × Fin k × Fin 2),
              Sum.inr (i₂, t₂, b₂)) ≠ s(Sum.inl u, Sum.inl v) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          simp [Function.update_apply, hne, fanMultiWeight]
        · have hne : s((Sum.inr (i₁, t₁, b₁) : V ⊕ Fin rest.length × Fin k × Fin 2),
              Sum.inl c) ≠ s(Sum.inl u, Sum.inl v) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          simp [Function.update_apply, hne, fanMultiWeight]
        · have hne : s((Sum.inr (i₁, t₁, b₁) : V ⊕ Fin rest.length × Fin k × Fin 2),
              Sum.inr (i₂, t₂, b₂)) ≠ s(Sum.inl u, Sum.inl v) := by
            intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          simp [Function.update_apply, hne, fanMultiWeight]
    trans perfMatchWeighted (fanMultiGraph G rest k)
        (fanMultiWeight (Function.update w s(u, v) (k : R)) rest k)
    · congr 1; convert hw_eq
    rw [ih (Function.update w s(u, v) (k : R)) hrest_adj hL_uniq.2]
    congr 1
    ext e
    by_cases hrest : ∃ p ∈ rest, s(p.1, p.2) = e
    · have hcons : ∃ p ∈ (u, v) :: rest, s(p.1, p.2) = e :=
        let ⟨p, hp, he⟩ := hrest; ⟨p, List.mem_cons_of_mem _ hp, he⟩
      simp only [hrest, hcons, ↓reduceIte]
    · by_cases huv_e : s(u, v) = e
      · subst huv_e
        have hcons : ∃ p ∈ (u, v) :: rest, s(p.1, p.2) = s(u, v) :=
          ⟨(u, v), List.mem_cons_self, rfl⟩
        simp only [hrest, hcons, ↓reduceIte, Function.update_self]
      · have hcons : ¬ ∃ p ∈ (u, v) :: rest, s(p.1, p.2) = e := by
          rintro ⟨p, hp, rfl⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact huv_e rfl
          · exact hrest ⟨p, hp', rfl⟩
        simp only [hrest, hcons, ↓reduceIte, Function.update_of_ne (Ne.symm huv_e)]

/-- Specialization to constant weight `1`: replacing every edge in `L` by `k` parallel length-3
paths counts perfect matchings with edges in `L` weighted by `(k : R)` and all others by `1`. -/
theorem perfMatchWeighted_fanMultiGraph {R : Type*} [CommRing R] [Finite V]
    (G : SimpleGraph V) (L : List (V × V)) (k : ℕ)
    (hL_adj : ∀ p ∈ L, G.Adj p.1 p.2)
    (hL_uniq : L.Pairwise fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2)) :
    perfMatchWeighted (fanMultiGraph G L k) (fun _ ↦ (1 : R)) =
      perfMatchWeighted G
        (let : DecidableEq V := Classical.decEq V
         fun e ↦ if ∃ p ∈ L, s(p.1, p.2) = e then (k : R) else 1) := by
  have h1 : (fun _ : Sym2 (V ⊕ Fin L.length × Fin k × Fin 2) ↦ (1 : R)) =
      fanMultiWeight (fun _ ↦ (1 : R)) L k := by
    ext e; induction e using Sym2.ind with
    | _ x y => cases x <;> cases y <;> rfl
  rw [h1, perfMatchWeighted_fanMultiGraph_weight G (fun _ ↦ (1 : R)) L k hL_adj hL_uniq]

/-- Replacing a single non-blowup-incident edge `s(u, v)` in a ring blowup by `k` parallel
length-3 paths preserves the ring blowup structure and keeps all non-blowup vertices non-blowup. -/
private lemma replaceEdgeWithFan_ringBlowup {V W : Type} [Finite W]
    {G : SimpleGraph V} {Q_hat : SimpleGraph W} {B : List W}
    (hplane : IsOuterPlaneGraph Q_hat B)
    (f : G.Copy (blowupGraph Q_hat {w | w ∈ B}))
    {u v : V} (huv : G.Adj u v)
    (hu : ¬ IsBlowupVert (f u)) (hv : ¬ IsBlowupVert (f v)) (k : ℕ) :
    ∃ (W' : Type) (_ : Finite W') (Q' : SimpleGraph W') (B' : List W')
      (f' : (replaceEdgeWithFan G u v k).Copy (blowupGraph Q' {w | w ∈ B'})),
      IsOuterPlaneGraph Q' B' ∧
        ∀ x : V, ¬ IsBlowupVert (f x) → ¬ IsBlowupVert (f' (.inl x)) := by
  let pu : W := blowupProj (f u)
  let pv : W := blowupProj (f v)
  have hpu : pu ∉ B := hu
  have hpv : pv ∉ B := hv
  have hfu_eq : f u = Sum.inl pu := by
    cases h : f u with
    | inl a => simp only [pu, h, blowupProj_inl]
    | inr a =>
      exfalso
      have ha : pu = a.1 := by simp only [pu, h, blowupProj_inr]
      exact hpu (ha ▸ a.2)
  have hfv_eq : f v = Sum.inl pv := by
    cases h : f v with
    | inl a => simp only [pv, h, blowupProj_inl]
    | inr a =>
      exfalso
      have ha : pv = a.1 := by simp only [pv, h, blowupProj_inr]
      exact hpv (ha ▸ a.2)
  have hQ_adj : Q_hat.Adj pu pv := by
    have hadj := f.toHom.map_rel huv
    rw [blowupGraph_adj] at hadj
    rcases hadj.2 with heq | hq
    · exfalso
      exact hadj.1 (hfu_eq.trans ((congrArg Sum.inl heq).trans hfv_eq.symm))
    · exact hq
  let W' := W ⊕ Fin k × Fin 2
  let Q' := replaceEdgeWithFan Q_hat pu pv k
  let B' : List W' := B.map Sum.inl
  have hplane' : IsOuterPlaneGraph Q' B' := hplane.replaceEdgeWithFan hQ_adj k
  let mapVert : V ⊕ Fin k × Fin 2 → BlowupVert {w : W' | w ∈ B'} := fun x ↦ match x with
    | .inl a =>
        match f a with
        | .inl w => .inl (.inl w)
        | .inr ⟨w, hw⟩ => .inr ⟨.inl w, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
    | .inr (t, b) => .inl (.inr (t, b))
  have hproj : ∀ x : V, blowupProj (mapVert (.inl x)) = .inl (blowupProj (f x)) := fun x ↦ by
    dsimp only [mapVert]; cases f x <;> rfl
  have hmap_inj : Function.Injective mapVert := by
    rintro (a | ⟨t₁, b₁⟩) (c | ⟨t₂, b₂⟩) h
    · dsimp only [mapVert] at h
      have hfac : f a = f c := by
        cases ha : f a <;> cases hc : f c <;> simp only [ha, hc] at h ⊢
        · exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (congrArg Subtype.val (Sum.inr.inj h))))
      exact congrArg Sum.inl (f.injective hfac)
    · dsimp only [mapVert] at h
      cases hfa : f a <;> simp only [hfa] at h
      · cases Sum.inl.inj h
      · cases h
    · dsimp only [mapVert] at h
      cases hfc : f c <;> simp only [hfc] at h
      · cases Sum.inl.inj h
      · cases h
    · dsimp only [mapVert] at h
      have hp := Sum.inr.inj (Sum.inl.inj h)
      exact congrArg Sum.inr hp
  have hmap_adj : ∀ {x y}, (replaceEdgeWithFan G u v k).Adj x y →
      (blowupGraph Q' {w | w ∈ B'}).Adj (mapVert x) (mapVert y) := by
    rintro (a | ⟨t₁, b₁⟩) (c | ⟨t₂, b₂⟩) h
    · refine ⟨fun heq ↦ G.loopless.irrefl a (by
        have := Sum.inl.inj (hmap_inj heq); subst this; exact h.1), ?_⟩
      rw [hproj a, hproj c]
      have hadj := f.toHom.map_rel h.1
      rw [blowupGraph_adj] at hadj
      rcases hadj.2 with heq | hq
      · exact Or.inl (congrArg Sum.inl heq)
      · right
        refine ⟨hq, fun hs ↦ h.2 ?_⟩
        -- If `s(blowupProj (f a), blowupProj (f c)) = s(pu, pv)`, then since `pu, pv ∉ B`,
        -- `f a` and `f c` equal `f u` and `f v` in some order!
        rcases Sym2.eq_iff.mp hs with ⟨ha, hc⟩ | ⟨ha, hc⟩
        · have hfa : f a = f u := blowupProj_injective_of_notMem (by rw [ha]; exact hpu) ha
          have hfc : f c = f v := blowupProj_injective_of_notMem (by rw [hc]; exact hpv) hc
          rw [f.injective hfa, f.injective hfc]
        · have hfa : f a = f v := blowupProj_injective_of_notMem (by rw [ha]; exact hpv) ha
          have hfc : f c = f u := blowupProj_injective_of_notMem (by rw [hc]; exact hpu) hc
          rw [f.injective hfa, f.injective hfc, Sym2.eq_swap]
    · refine ⟨(fun heq ↦ by
        have hne : (Sum.inl a : V ⊕ Fin k × Fin 2) = Sum.inr (t₂, b₂) := hmap_inj heq
        cases hne), Or.inr ?_⟩
      rw [hproj a]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · refine ⟨(fun heq ↦ by
        have hne : (Sum.inr (t₁, b₁) : V ⊕ Fin k × Fin 2) = Sum.inl c := hmap_inj heq
        cases hne), Or.inr ?_⟩
      rw [hproj c]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · refine ⟨(fun heq ↦ h.2 (by
        have h1 : (Sum.inr (t₁, b₁) : V ⊕ Fin k × Fin 2) = Sum.inr (t₂, b₂) := hmap_inj heq
        exact (Prod.mk.inj (Sum.inr.inj h1)).2)), Or.inr ?_⟩
      exact h
  refine ⟨W', inferInstance, Q', B', ⟨⟨mapVert, hmap_adj⟩, hmap_inj⟩, hplane', fun x hx ↦ ?_⟩
  change blowupProj (mapVert (.inl x)) ∉ B'
  rw [hproj x]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨w, hwB, hwEq⟩
  exact hx (by change blowupProj (f x) ∈ B; exact (Sum.inl.inj hwEq) ▸ hwB)

/-- Replacing any list `L` of non-blowup-incident edges in a ring blowup simultaneously by `k`
parallel length-3 paths yields a ring blowup (`IsRingBlowup`). -/
theorem isRingBlowup_fanMultiGraph {V : Type}
    {G : SimpleGraph V} {W : Type} [Finite W] {Q_hat : SimpleGraph W} {B : List W}
    (hplane : IsOuterPlaneGraph Q_hat B)
    (f : G.Copy (blowupGraph Q_hat {w | w ∈ B}))
    (L : List (V × V)) (k : ℕ)
    (hL_adj : ∀ p ∈ L, G.Adj p.1 p.2)
    (hL_uniq : L.Pairwise fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2))
    (hL_nb : ∀ p ∈ L, ¬ IsBlowupVert (f p.1) ∧ ¬ IsBlowupVert (f p.2)) :
    IsRingBlowup (fanMultiGraph G L k) := by
  suffices hstrong :
      ∃ (W' : Type) (_ : Finite W') (Q' : SimpleGraph W') (B' : List W')
        (f' : (fanMultiGraph G L k).Copy (blowupGraph Q' {w | w ∈ B'})),
        IsOuterPlaneGraph Q' B' ∧
          ∀ x : V, ¬ IsBlowupVert (f x) → ¬ IsBlowupVert (f' (.inl x)) by
    obtain ⟨W', hfin, Q', B', f', hpl, _⟩ := hstrong
    exact ⟨W', hfin, Q', B', hpl, ⟨f'⟩⟩
  induction L with
  | nil =>
    let iso := fanMultiGraph_nil_iso G k
    refine ⟨W, inferInstance, Q_hat, B, f.comp iso.toCopy, hplane, fun x hx ↦ hx⟩
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    rw [List.pairwise_cons] at hL_uniq
    have huv : G.Adj u v := hL_adj (u, v) List.mem_cons_self
    have hrest_adj : ∀ p ∈ rest, G.Adj p.1 p.2 := fun p hp ↦ hL_adj p (List.mem_cons_of_mem _ hp)
    have hrest_nb : ∀ p ∈ rest, ¬ IsBlowupVert (f p.1) ∧ ¬ IsBlowupVert (f p.2) :=
      fun p hp ↦ hL_nb p (List.mem_cons_of_mem _ hp)
    obtain ⟨W₁, hfin₁, Q₁, B₁, f₁, hpl₁, hnb₁⟩ := ih hrest_adj hL_uniq.2 hrest_nb
    have hfan_adj : (fanMultiGraph G rest k).Adj (.inl u) (.inl v) :=
      ⟨huv, fun p hp ↦ hL_uniq.1 p hp⟩
    have hnb_uv := hL_nb (u, v) List.mem_cons_self
    obtain ⟨W₂, hfin₂, Q₂, B₂, f₂, hpl₂, hnb₂⟩ :=
      replaceEdgeWithFan_ringBlowup hpl₁ f₁ hfan_adj (hnb₁ u hnb_uv.1) (hnb₁ v hnb_uv.2) k
    let iso := fanMultiGraph_cons_iso G u v rest k
    refine ⟨W₂, hfin₂, Q₂, B₂, f₂.comp iso.toCopy, hpl₂, fun x hx ↦ ?_⟩
    exact hnb₂ (.inl x) (hnb₁ x hx)

end MultiFan

/-! ### 3. Edge-Weight Polynomial and Flat Table Construction for Signed Graphs -/

section SignedTableFan

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Symmetric signed entry on `ℕ` indices matching `signedEntry A`. -/
def signedEntryNat (A : SignedGraph) (i j : ℕ) : ℤ :=
  if i = j then 0
  else if i < j then (A.getD i []).getD j 0
  else (A.getD j []).getD i 0

private lemma signedEntryNat_eq (A : SignedGraph) (i j : Fin A.length) :
    signedEntryNat A i.1 j.1 = signedEntry A i j := by
  unfold signedEntryNat; rw [signedEntry_eq]
  have hi : A.getD i.1 [] = A[i] := by simp [List.getD_eq_getElem?_getD, i.2]
  have hj : A.getD j.1 [] = A[j] := by simp [List.getD_eq_getElem?_getD, j.2]
  by_cases h : i = j
  · subst h; simp
  · have hval : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
    simp only [h, hval, hi, hj, ↓reduceIte, Fin.lt_def]

/-- List of ordered pairs `(i, j)` (`i < j < A.length`) whose entry in `A` equals `-1`. -/
def signedNegEdges (A : SignedGraph) : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun i ↦
    ((List.range A.length).filter fun j ↦ decide (i < j) && decide (signedEntryNat A i j = -1)).map
      fun j ↦ (i, j)

/-- Adjacency predicate on `ℕ` for replacing every `-1` edge in `L = signedNegEdges A` by `k`
parallel length-3 paths (and keeping all positive edges). -/
def replaceNegAdjBool (A : SignedGraph) (L : List (ℕ × ℕ)) (k u v : ℕ) : Bool :=
  let n := A.length
  if u < n then
    if v < n then
      decide (u ≠ v) && decide (signedEntryNat A u v ≠ 0) && decide (signedEntryNat A u v ≠ -1)
    else
      let q := v - n
      let idx := q / (2 * k)
      let b := q % 2
      let p := L.getD idx (0, 0)
      (b == 0 && p.1 == u) || (b == 1 && p.2 == u)
  else if v < n then
    let q := u - n
    let idx := q / (2 * k)
    let b := q % 2
    let p := L.getD idx (0, 0)
    (b == 0 && p.1 == v) || (b == 1 && p.2 == v)
  else
    let q₁ := u - n
    let idx₁ := q₁ / (2 * k)
    let t₁ := (q₁ / 2) % k
    let b₁ := q₁ % 2
    let q₂ := v - n
    let idx₂ := q₂ / (2 * k)
    let t₂ := (q₂ / 2) % k
    let b₂ := q₂ % 2
    idx₁ == idx₂ && t₁ == t₂ && b₁ != b₂

/-- Dense unweighted Boolean adjacency table obtained from `A : SignedGraph` by replacing every
`-1` edge by `k` parallel length-3 paths. -/
def replaceNegTable (A : SignedGraph) (k : ℕ) : UnweightedGraph :=
  let L := signedNegEdges A
  let N := A.length + 2 * k * L.length
  (List.range N).map fun u ↦ (List.range N).map fun v ↦ replaceNegAdjBool A L k u v

/-- The edge-weight polynomial `P(x) ∈ ℤ[X]` obtained from `A : SignedGraph` by replacing every
`-1` edge weight with the indeterminate `X`. -/
noncomputable def signedEdgePoly (A : SignedGraph) : Polynomial ℤ :=
  perfMatchWeighted (signedToSimpleGraph A)
    (fun e ↦ if signedWeight A e = -1 then Polynomial.X else Polynomial.C (signedWeight A e))

private lemma signedEdgePoly_eval (A : SignedGraph) (x : ℤ) :
    (signedEdgePoly A).eval x =
      perfMatchWeighted (signedToSimpleGraph A)
        (fun e ↦ if signedWeight A e = -1 then x else signedWeight A e) := by
  classical
  unfold signedEdgePoly; rw [perfMatchWeighted_eq, perfMatchWeighted_eq]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Polynomial.coe_evalRingHom]
  by_cases h : signedWeight A e = -1 <;> simp [h]

private lemma signedEdgePoly_eval_neg_one (A : SignedGraph) :
    (signedEdgePoly A).eval (-1 : ℤ) = perfMatchSignedTable A := by
  rw [signedEdgePoly_eval]
  rw [perfMatchSignedTable_eq, perfMatchWeightedInt_eq]
  congr 1
  ext e
  split_ifs with h
  · exact h.symm
  · rfl

private lemma signedEdgePoly_natDegree_le (A : SignedGraph) :
    (signedEdgePoly A).natDegree ≤ A.length / 2 := by
  classical
  unfold signedEdgePoly; rw [perfMatchWeighted_eq]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun M _ ↦ ?_⟩
  have hcard : 2 * M.1.edgeSet.toFinset.card = A.length := by
    have hhs := M.1.coe.sum_degrees_eq_twice_card_edges
    have hdeg1 : ∀ v : M.1.verts, M.1.coe.degree v = 1 := by
      intro ⟨v, hv⟩
      obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp M.2) v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hS : M.1.coe.neighborFinset ⟨v, hv⟩ = {⟨w, M.1.edge_vert hw.symm⟩} := by
        ext ⟨z, hz⟩
        simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.mk.injEq]
        exact ⟨fun h ↦ huniq z h, fun h ↦ h ▸ hw⟩
      have hSc : (M.1.coe.neighborFinset ⟨v, hv⟩).card = 1 := by
        rw [hS, Finset.card_singleton]
      convert hSc
    have hsum : ∑ v : M.1.verts, M.1.coe.degree v = A.length := by
      calc ∑ v : M.1.verts, M.1.coe.degree v = ∑ _v : M.1.verts, 1 :=
            Finset.sum_congr rfl fun v _ ↦ hdeg1 v
        _ = Fintype.card M.1.verts := by simp
        _ = A.length := by
            have hv : M.1.verts = Set.univ := Set.eq_univ_iff_forall.mpr M.2.2
            simp [hv]
    have hedge_eq : M.1.coe.edgeFinset.card = M.1.edgeSet.toFinset.card := by
      have hbij : M.1.coe.edgeFinset.image (Sym2.map Subtype.val) = M.1.edgeSet.toFinset := by
        ext e
        simp only [Finset.mem_image, mem_edgeFinset, Set.mem_toFinset]
        induction e using Sym2.ind with
        | _ a b =>
          constructor
          · rintro ⟨e', he', hmap⟩
            induction e' using Sym2.ind with
            | _ x y =>
              rw [Sym2.map_mk, Sym2.eq_iff] at hmap
              rw [mem_edgeSet] at he'
              rw [Subgraph.mem_edgeSet]
              rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · intro hab
            exact ⟨s(⟨a, M.1.edge_vert hab⟩, ⟨b, M.1.edge_vert hab.symm⟩), hab, rfl⟩
      rw [← hbij, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    calc 2 * M.1.edgeSet.toFinset.card = 2 * M.1.coe.edgeFinset.card := by rw [hedge_eq]
      _ = ∑ v : M.1.verts, M.1.coe.degree v := by convert hhs.symm
      _ = A.length := by convert hsum
  dsimp only [Function.comp_apply]
  have hnat : (∏ e ∈ M.1.edgeSet.toFinset,
          if signedWeight A e = -1 then (Polynomial.X : Polynomial ℤ)
          else Polynomial.C (signedWeight A e)).natDegree ≤ A.length / 2 :=
    calc (∏ e ∈ M.1.edgeSet.toFinset,
            if signedWeight A e = -1 then (Polynomial.X : Polynomial ℤ)
            else Polynomial.C (signedWeight A e)).natDegree
        ≤ ∑ e ∈ M.1.edgeSet.toFinset,
            (if signedWeight A e = -1 then (Polynomial.X : Polynomial ℤ)
             else Polynomial.C (signedWeight A e)).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _e ∈ M.1.edgeSet.toFinset, 1 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs <;> simp
      _ = M.1.edgeSet.toFinset.card := by simp
      _ ≤ A.length / 2 := by omega
  convert hnat

/-- Typed list of negative edges of `A : SignedGraph`. -/
private def signedNegPairs (A : SignedGraph) : List (Fin A.length × Fin A.length) :=
  (signedNegEdges A).pmap
    (fun p (hp : p.1 < A.length ∧ p.2 < A.length) ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩))
    (fun p hp ↦ by
      unfold signedNegEdges at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨i, hi, hp2⟩ := hp
      rw [List.mem_range] at hi
      rw [List.mem_map] at hp2
      obtain ⟨j, hj, rfl⟩ := hp2
      rw [List.mem_filter, List.mem_range] at hj
      exact ⟨hi, hj.1⟩)

private lemma signedNegPairs_spec (A : SignedGraph) :
    (signedNegPairs A).length = (signedNegEdges A).length ∧
    (∀ p ∈ signedNegPairs A,
      p.1.1 < p.2.1 ∧ signedEntry A p.1 p.2 = -1 ∧ (signedToSimpleGraph A).Adj p.1 p.2) ∧
    ((signedNegPairs A).Pairwise fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2)) ∧
    (∀ i j : Fin A.length,
      (∃ p ∈ signedNegPairs A, s(p.1, p.2) = s(i, j)) ↔ signedEntry A i j = -1) := by
  have hlen : (signedNegPairs A).length = (signedNegEdges A).length := List.length_pmap
  have hmem_raw : ∀ a b : ℕ, (a, b) ∈ signedNegEdges A ↔
      a < A.length ∧ b < A.length ∧ a < b ∧ signedEntryNat A a b = -1 := by
    intro a b
    unfold signedNegEdges
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, ⟨hj, hlt, he⟩, rfl, rfl⟩
      exact ⟨hi, hj, hlt, he⟩
    · rintro ⟨ha, hb, hlt, he⟩
      exact ⟨a, ha, b, ⟨hb, hlt, he⟩, rfl, rfl⟩
  have hmem_pairs : ∀ p : Fin A.length × Fin A.length,
      p ∈ signedNegPairs A ↔ p.1.1 < p.2.1 ∧ signedEntry A p.1 p.2 = -1 := by
    rintro ⟨i, j⟩
    unfold signedNegPairs
    rw [List.mem_pmap]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      obtain ⟨ha, hb, hlt, he⟩ := (hmem_raw a b).mp hab
      rcases Prod.mk.inj heq with ⟨hi, hj⟩
      have hi' : i.1 = a := by rw [← hi]
      have hj' : j.1 = b := by rw [← hj]
      rw [← signedEntryNat_eq, hi', hj']
      exact ⟨by omega, he⟩
    · rintro ⟨hlt, he⟩
      refine ⟨(i.1, j.1), (hmem_raw i.1 j.1).mpr ⟨i.2, j.2, hlt, ?_⟩, rfl⟩
      rwa [signedEntryNat_eq]
  have hadj : ∀ p ∈ signedNegPairs A,
      p.1.1 < p.2.1 ∧ signedEntry A p.1 p.2 = -1 ∧ (signedToSimpleGraph A).Adj p.1 p.2 := by
    intro p hp
    obtain ⟨hlt, he⟩ := (hmem_pairs p).mp hp
    refine ⟨hlt, he, fun h ↦ by have := congrArg Fin.val h; omega, by rw [he]; decide⟩
  have hnodup_raw : (signedNegEdges A).Nodup := by
    unfold signedNegEdges
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · exact (List.nodup_range.filter _).map fun a b h ↦ (Prod.mk.inj h).2
    · exact List.nodup_range.imp fun {a b} hab x hxa hxb ↦ by
        rw [List.mem_map] at hxa hxb
        obtain ⟨_, _, rfl⟩ := hxa
        obtain ⟨_, _, hEq⟩ := hxb
        exact hab (Prod.mk.inj hEq).1.symm
  have hnodup_pairs : (signedNegPairs A).Nodup :=
    hnodup_raw.pmap fun a _ b _ h ↦ Prod.ext (congrArg Fin.val (Prod.mk.inj h).1)
      (congrArg Fin.val (Prod.mk.inj h).2)
  have hpw : (signedNegPairs A).Pairwise fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hsym
    have hpi := (hmem_pairs _).mp (List.getElem_mem hi)
    have hpj := (hmem_pairs _).mp (List.getElem_mem hj)
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : (signedNegPairs A)[i] = (signedNegPairs A)[j] := Prod.ext h1 h2
      have := (List.Nodup.getElem_inj_iff hnodup_pairs).mp heq
      omega
    · have : (signedNegPairs A)[i].1.1 = (signedNegPairs A)[j].2.1 := congrArg Fin.val h1
      have : (signedNegPairs A)[i].2.1 = (signedNegPairs A)[j].1.1 := congrArg Fin.val h2
      omega
  have hiff : ∀ i j : Fin A.length,
      (∃ p ∈ signedNegPairs A, s(p.1, p.2) = s(i, j)) ↔ signedEntry A i j = -1 := by
    intro i j
    constructor
    · rintro ⟨p, hp, hsym⟩
      obtain ⟨-, he, -⟩ := hadj p hp
      have : signedWeight A s(i, j) = signedWeight A s(p.1, p.2) :=
        congrArg (signedWeight A) hsym.symm
      simpa [signedWeight_mk, he] using this
    · intro he
      by_cases hij : i = j
      · subst hij; simp [signedEntry_eq] at he
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact ⟨(i, j), (hmem_pairs (i, j)).mpr ⟨hlt, he⟩, rfl⟩
        · have he' : signedEntry A j i = -1 := by
            rw [← signedWeight_mk, Sym2.eq_swap, signedWeight_mk]; exact he
          exact ⟨(j, i), (hmem_pairs (j, i)).mpr ⟨hgt, he'⟩, Sym2.eq_swap⟩
  exact ⟨hlen, hadj, hpw, hiff⟩

private def fanTableEquiv (n Llen k : ℕ) :
    Fin n ⊕ Fin Llen × Fin k × Fin 2 ≃ Fin (n + 2 * k * Llen) where
  toFun x := match x with
    | .inl u => ⟨u.1, by omega⟩
    | .inr (idx, t, b) =>
        ⟨n + (idx.1 * k + t.1) * 2 + b.1, by
          have h1 := idx.2; have h2 := t.2; have h3 := b.2; nlinarith⟩
  invFun u :=
    if h : u.1 < n then .inl ⟨u.1, h⟩
    else
      let q := u.1 - n
      have hq : q < 2 * k * Llen := by omega
      have hk : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        subst hk'; simp at hq
      have h2k : 0 < 2 * k := by omega
      .inr (⟨q / (2 * k), by rw [Nat.div_lt_iff_lt_mul h2k]; linarith⟩,
            ⟨(q / 2) % k, Nat.mod_lt _ hk⟩,
            ⟨q % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv := by
    rintro (⟨u, hu⟩ | ⟨⟨idx, hi⟩, ⟨t, ht⟩, ⟨b, hb⟩⟩)
    · simp [hu]
    · have hk : 0 < k := by omega
      have hnot : ¬ (n + (idx * k + t) * 2 + b < n) := by omega
      simp only [hnot, ↓reduceDIte]
      have hq : n + (idx * k + t) * 2 + b - n = (idx * k + t) * 2 + b := by omega
      have hdiv2 : ((idx * k + t) * 2 + b) / 2 = idx * k + t := by
        rw [mul_comm (idx * k + t) 2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]
      have hmod2 : ((idx * k + t) * 2 + b) % 2 = b := by
        rw [mul_comm (idx * k + t) 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hdiv2k : ((idx * k + t) * 2 + b) / (2 * k) = idx := by
        rw [show (idx * k + t) * 2 + b = (2 * k) * idx + (t * 2 + b) by ring,
          Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by nlinarith), add_zero]
      have hmodk : (idx * k + t) % k = t := by
        rw [mul_comm idx k, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      simp only [hq, hdiv2, hmod2, hdiv2k, hmodk]
  right_inv := by
    rintro ⟨u, hu⟩
    by_cases h : u < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only
      set q := u - n
      have hq_def : u = n + q := by omega
      have hq2 : q = (q / 2) * 2 + q % 2 := by have := Nat.div_add_mod q 2; linarith
      have hq2k : q / 2 = (q / (2 * k)) * k + (q / 2) % k := by
        have h1 : q / (2 * k) = (q / 2) / k := by rw [Nat.div_div_eq_div_mul]
        rw [h1]
        have := Nat.div_add_mod (q / 2) k; linarith
      nlinarith

private lemma replaceNegTable_length (A : SignedGraph) (k : ℕ) :
    (replaceNegTable A k).length = A.length + 2 * k * (signedNegEdges A).length := by
  simp [replaceNegTable]

private lemma fanMultiGraph_iso_replaceNegTable (A : SignedGraph) (k : ℕ) :
    Nonempty (fanMultiGraph (signedToSimpleGraph A) (signedNegPairs A) k ≃g
      toSimpleGraph (replaceNegTable A k)) := by
  have hsp := signedNegPairs_spec A
  let eFin : Fin (A.length + 2 * k * (signedNegPairs A).length) ≃
      Fin (replaceNegTable A k).length :=
    finCongr (by rw [replaceNegTable_length, hsp.1])
  let e : (Fin A.length ⊕ Fin (signedNegPairs A).length × Fin k × Fin 2) ≃
      Fin (replaceNegTable A k).length :=
    (fanTableEquiv A.length (signedNegPairs A).length k).trans eFin
  set L := signedNegEdges A
  have hget : ∀ a b : Fin (replaceNegTable A k).length,
      (replaceNegTable A k)[a].getD b false = replaceNegAdjBool A L k a.1 b.1 := by
    intro a b
    have hb : b.1 < A.length + 2 * k * L.length := by rw [← replaceNegTable_length A k]; exact b.2
    change (replaceNegTable A k)[a.1].getD b.1 false = replaceNegAdjBool A L k a.1 b.1
    simp only [replaceNegTable, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [L, hb])]
    simp [L]
  have hsym : ∀ a b, replaceNegAdjBool A L k a b = replaceNegAdjBool A L k b a := by
    intro a b
    unfold replaceNegAdjBool; dsimp only
    split_ifs
    · have hse : signedEntryNat A a b = signedEntryNat A b a := by
        unfold signedEntryNat
        by_cases h : a = b
        · subst h; simp
        · rcases lt_or_gt_of_ne h with hlt | hgt
          · simp [h, Ne.symm h, hlt, not_lt.mpr hlt.le]
          · simp [h, Ne.symm h, hgt, not_lt.mpr hgt.le]
      simp [hse, ne_comm]
    · rfl
    · rfl
    · apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩
  have hloopless : ∀ a, replaceNegAdjBool A L k a a = false := by
    intro a
    unfold replaceNegAdjBool; dsimp only
    split_ifs <;> simp
  have hpair_getD : ∀ idx : Fin (signedNegPairs A).length,
      L.getD idx.1 (0, 0) = ((signedNegPairs A)[idx].1.1, (signedNegPairs A)[idx].2.1) := by
    intro idx
    have hlt : idx.1 < L.length := by rw [← hsp.1]; exact idx.2
    rw [List.getD_eq_getElem _ _ hlt]
    change (signedNegEdges A)[idx.1] =
      ((signedNegPairs A)[idx.1].1.1, (signedNegPairs A)[idx.1].2.1)
    simp only [signedNegPairs, List.getElem_pmap]
  have hdecomp : ∀ (idx : Fin (signedNegPairs A).length) (t : Fin k) (b : Fin 2),
      let z := (e (.inr (idx, t, b))).1
      ¬ (z < A.length) ∧
      (z - A.length) / (2 * k) = idx.1 ∧
      ((z - A.length) / 2) % k = t.1 ∧
      (z - A.length) % 2 = b.1 := by
    intro idx t b
    have hk : 0 < k := Fin.pos t
    have hz : (e (.inr (idx, t, b))).1 = A.length + (idx.1 * k + t.1) * 2 + b.1 := rfl
    have hq : (e (.inr (idx, t, b))).1 - A.length = (idx.1 * k + t.1) * 2 + b.1 := by omega
    have ht := t.2; have hb := b.2
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [hq, show (idx.1 * k + t.1) * 2 + b.1 = (2 * k) * idx.1 + (t.1 * 2 + b.1) by ring,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by nlinarith), add_zero]
    · rw [hq, mul_comm (idx.1 * k + t.1) 2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb,
        add_zero, mul_comm idx.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    · rw [hq, mul_comm (idx.1 * k + t.1) 2, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  change (e x ≠ e y ∧ ((replaceNegTable A k)[e x].getD (e y) false = true ∨
      (replaceNegTable A k)[e y].getD (e x) false = true)) ↔
    (fanMultiGraph (signedToSimpleGraph A) (signedNegPairs A) k).Adj x y
  rw [hget (e x) (e y), hget (e y) (e x), hsym (e y).1 (e x).1, or_self]
  have hiff : (e x ≠ e y ∧ replaceNegAdjBool A L k (e x).1 (e y).1 = true) ↔
      replaceNegAdjBool A L k (e x).1 (e y).1 = true :=
    ⟨And.right, fun h ↦ ⟨fun heq ↦ by rw [heq, hloopless] at h; exact Bool.false_ne_true h, h⟩⟩
  rw [hiff]
  rcases x with u | ⟨i₁, t₁, b₁⟩ <;> rcases y with v | ⟨i₂, t₂, b₂⟩
  · have hu : (e (.inl u)).1 = u.1 := rfl
    have hv : (e (.inl v)).1 = v.1 := rfl
    simp only [replaceNegAdjBool, hu, hv, u.2, v.2, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, signedEntryNat_eq, fanMultiGraph, signedToSimpleGraph_adj]
    constructor
    · rintro ⟨⟨hne, hnz⟩, hnm⟩
      refine ⟨⟨fun h ↦ hne (congrArg Fin.val h), hnz⟩, fun p hp hsym ↦ hnm ?_⟩
      exact (hsp.2.2.2 u v).mp ⟨p, hp, hsym.symm⟩
    · rintro ⟨⟨hne, hnz⟩, hnot⟩
      refine ⟨⟨Fin.val_ne_of_ne hne, hnz⟩, fun hm ↦ ?_⟩
      obtain ⟨p, hp, hsym⟩ := (hsp.2.2.2 u v).mpr hm
      exact hnot p hp hsym.symm
  · obtain ⟨hnot, hidx, _, hb⟩ := hdecomp i₂ t₂ b₂
    have hu : (e (.inl u)).1 = u.1 := rfl
    simp only [replaceNegAdjBool, hu, u.2, ↓reduceIte, hnot, hidx, hb, hpair_getD,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, fanMultiGraph]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h0⟩
      · exact Or.inr ⟨Fin.ext h1.symm, Fin.ext h0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨hnot, hidx, _, hb⟩ := hdecomp i₁ t₁ b₁
    have hv : (e (.inl v)).1 = v.1 := rfl
    simp only [replaceNegAdjBool, hv, v.2, ↓reduceIte, hnot, hidx, hb, hpair_getD,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, fanMultiGraph]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact Or.inl ⟨Fin.ext h1.symm, Fin.ext h0⟩
      · exact Or.inr ⟨Fin.ext h1.symm, Fin.ext h0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨hnot₁, hidx₁, ht₁, hb₁⟩ := hdecomp i₁ t₁ b₁
    obtain ⟨hnot₂, hidx₂, ht₂, hb₂⟩ := hdecomp i₂ t₂ b₂
    simp only [replaceNegAdjBool, hnot₁, hnot₂, ↓reduceIte, hidx₁, ht₁, hb₁, hidx₂, ht₂, hb₂,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, fanMultiGraph]
    constructor
    · rintro ⟨⟨hi, ht⟩, hb⟩
      exact ⟨Fin.ext hi, Fin.ext ht, fun h ↦ hb (congrArg Fin.val h)⟩
    · rintro ⟨rfl, rfl, hb⟩
      exact ⟨⟨rfl, rfl⟩, Fin.val_ne_of_ne hb⟩

/-- For any `A : SignedRingBlowupGraph` and any `k : ℕ`, `replaceNegTable A.1 k` is a ring blowup
whose unweighted `#PerfMatch` equals `(signedEdgePoly A.1).eval (k : ℤ)`. -/
theorem replaceNegTable_spec (A : SignedRingBlowupGraph) (k : ℕ) :
    IsRingBlowup (toSimpleGraph (replaceNegTable A.1 k)) ∧
      ((perfMatchTable (replaceNegTable A.1 k) : ℕ) : ℤ) = (signedEdgePoly A.1).eval (k : ℤ) := by
  have hsp := signedNegPairs_spec A.1
  obtain ⟨eIso⟩ := fanMultiGraph_iso_replaceNegTable A.1 k
  obtain ⟨hvals, W, hfin, Q_hat, B, f, hplane, hnb⟩ := A.2
  have hring : IsRingBlowup (toSimpleGraph (replaceNegTable A.1 k)) := by
    have hfan := isRingBlowup_fanMultiGraph hplane f (signedNegPairs A.1) k
      (fun p hp ↦ (hsp.2.1 p hp).2.2) hsp.2.2.1
      (fun p hp ↦ hnb p.1 p.2 (hsp.2.1 p hp).2.1)
    exact hfan.of_copy eIso.symm.toCopy
  have heval : ((perfMatchTable (replaceNegTable A.1 k) : ℕ) : ℤ) =
      (signedEdgePoly A.1).eval (k : ℤ) := by
    rw [perfMatchTable_eq, ← perfMatchWeighted_one_eq_count (R := ℤ),
      ← perfMatchWeighted_iso eIso (wG := fun _ ↦ (1 : ℤ)) (wH := fun _ ↦ (1 : ℤ))
        (fun _ _ _ ↦ rfl),
      perfMatchWeighted_fanMultiGraph (signedToSimpleGraph A.1) (signedNegPairs A.1) k
        (fun p hp ↦ (hsp.2.1 p hp).2.2) hsp.2.2.1,
      signedEdgePoly_eval]
    -- On every edge `e` of `signedToSimpleGraph A.1`, the two weights agree (since entries are
    -- `±1`).
    classical
    rw [perfMatchWeighted_eq, perfMatchWeighted_eq]
    refine Finset.sum_congr rfl fun M _ ↦ Finset.prod_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Set.mem_toFinset, Subgraph.mem_edgeSet] at he
      have hadj := M.1.adj_sub he
      have hnz : signedEntry A.1 i j ≠ 0 := hadj.2
      have h1m1 : signedEntry A.1 i j = 1 ∨ signedEntry A.1 i j = -1 := by
        rcases hvals i j with h0 | h1 | hm1
        · exact (hnz h0).elim
        · exact Or.inl h1
        · exact Or.inr hm1
      rw [signedWeight_mk]
      rcases h1m1 with h1 | hm1
      · have hnot : ¬ ∃ p ∈ signedNegPairs A.1, s(p.1, p.2) = s(i, j) := by
          rw [hsp.2.2.2]; omega
        simp only [hnot, ↓reduceIte, h1]; norm_num
      · have hex : ∃ p ∈ signedNegPairs A.1, s(p.1, p.2) = s(i, j) :=
          (hsp.2.2.2 i j).mpr hm1
        simp only [hex, hm1, ↓reduceIte]
  exact ⟨hring, heval⟩

end SignedTableFan

/-! ### 4. Polynomial-Time Turing Reduction (Lemma 10) -/

section LemmaTen

open Turing.MultiTapeTM.ComputableInPolyTime

/-- Query list for Lemma 10: `k = 0, 1, …, ⌊n/2⌋`, producing unweighted `RingBlowupGraph`s. -/
def weightRemovalQueries (A : SignedRingBlowupGraph) : List RingBlowupGraph :=
  (List.range (A.1.length / 2 + 1)).map fun k ↦
    ⟨replaceNegTable A.1 k, (replaceNegTable_spec A k).1⟩

/-- Unary bit-length upper bound for every oracle answer in `weightRemovalQueries A`. -/
def weightRemovalBound (A : SignedRingBlowupGraph) : ℕ :=
  let n := A.1.length
  let N := n + 2 * (n / 2) * (n * n)
  N * N + 1

/-- Exact integer-valued interpolation combination `p(-1) = ∑_{k=0}^d (-1)^k C(d+1, k+1) p(k)`. -/
def weightRemovalCombineInt (p : SignedRingBlowupGraph × List ℕ) : ℤ :=
  let d := p.1.1.length / 2
  ((List.range (d + 1)).map fun k ↦
    let term : ℤ := (((d + 1).choose (k + 1) * p.2.getD k 0 : ℕ) : ℤ)
    if k % 2 = 0 then term else -term).sum

/-- Non-negative (`ℕ`-truncated) combination for `CountingTuringReducible`. -/
def weightRemovalCombineNat (p : SignedRingBlowupGraph × List ℕ) : ℕ :=
  (weightRemovalCombineInt p).toNat

private theorem list_sum_map_range_eq_finset_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem weightRemovalCombineInt_eq (A : SignedRingBlowupGraph) :
    weightRemovalCombineInt (A, (weightRemovalQueries A).map (fun G ↦ perfMatchTable G.1)) =
      perfMatchSignedTable A.1 := by
  set d := A.1.length / 2
  have hpoly :=
    poly_eval_neg_one_eq_sum_choose (signedEdgePoly A.1) d (signedEdgePoly_natDegree_le A.1)
  rw [signedEdgePoly_eval_neg_one] at hpoly
  rw [hpoly]
  unfold weightRemovalCombineInt
  dsimp only
  rw [list_sum_map_range_eq_finset_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < d + 1 := Finset.mem_range.mp hk
  have hget : ((weightRemovalQueries A).map (fun G ↦ perfMatchTable G.1)).getD k 0 =
      perfMatchTable (replaceNegTable A.1 k) := by
    unfold weightRemovalQueries
    rw [List.map_map]
    have hlen : k < ((List.range (d + 1)).map
        ((fun G : RingBlowupGraph ↦ perfMatchTable G.1) ∘
          fun k ↦ ⟨replaceNegTable A.1 k, (replaceNegTable_spec A k).1⟩)).length := by
      simp [d, hk_lt]
    rw [List.getD_eq_getElem _ _ hlen]
    simp [d]
  rw [hget, Nat.cast_mul, (replaceNegTable_spec A k).2]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : k % 2 = 0 := by omega
    have hpow : (-1 : ℤ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
    simp [d, hmod, hpow]
  · have hmod : k % 2 ≠ 0 := by omega
    have hpow : (-1 : ℤ) ^ k = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
    simp [d, hmod, hpow]

private theorem weightRemovalBound_spec (A : SignedRingBlowupGraph) :
    ∀ G ∈ weightRemovalQueries A, (perfMatchTable G.1).size ≤ weightRemovalBound A := by
  intro G hG
  unfold weightRemovalQueries at hG
  rw [List.mem_map] at hG
  obtain ⟨k, hk, rfl⟩ := hG
  rw [List.mem_range] at hk
  set n := A.1.length
  have hL_le : (signedNegEdges A.1).length ≤ n * n := by
    unfold signedNegEdges
    rw [List.length_flatMap]
    have h1 : ∀ i ∈ List.range n,
        (((List.range n).filter fun j ↦ decide (i < j) && decide (signedEntryNat A.1 i j = -1)).map
          fun j ↦ (i, j)).length ≤ n := fun i _ ↦ by
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hsum : ((List.range n).map fun i ↦
        (((List.range n).filter fun j ↦ decide (i < j) && decide (signedEntryNat A.1 i j = -1)).map
          fun j ↦ (i, j)).length).sum ≤ ((List.range n).map fun _ ↦ n).sum := by
      exact List.sum_le_sum fun i hi ↦ h1 i hi
    simpa [List.sum_replicate, smul_eq_mul] using hsum
  have hN_le : (replaceNegTable A.1 k).length ≤ n + 2 * (n / 2) * (n * n) := by
    rw [replaceNegTable_length]
    have hk_le : k ≤ n / 2 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk_le) hL_le) n
  have hcard : perfMatchTable (replaceNegTable A.1 k) ≤
      2 ^ ((replaceNegTable A.1 k).length * (replaceNegTable A.1 k).length) := by
    classical
    rw [perfMatchTable_eq, perfMatchCount_eq]
    rw [Nat.card_eq_fintype_card]
    let f : {M : (toSimpleGraph (replaceNegTable A.1 k)).Subgraph // M.IsPerfectMatching} →
        (Fin (replaceNegTable A.1 k).length × Fin (replaceNegTable A.1 k).length → Bool) :=
      fun M p ↦ decide (M.1.Adj p.1 p.2)
    have hfinj : Function.Injective f := by
      rintro ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩ h
      apply Subtype.ext; ext u v
      · simp [hM₁.2 u, hM₂.2 u]
      · exact decide_eq_decide.mp (congrFun h (u, v))
    calc Fintype.card _ ≤ Fintype.card _ := Fintype.card_le_of_injective f hfinj
      _ = 2 ^ ((replaceNegTable A.1 k).length * (replaceNegTable A.1 k).length) := by
          rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hlt : perfMatchTable (replaceNegTable A.1 k) < 2 ^ weightRemovalBound A := by
    calc perfMatchTable (replaceNegTable A.1 k)
        ≤ 2 ^ ((replaceNegTable A.1 k).length * (replaceNegTable A.1 k).length) := hcard
      _ < 2 ^ weightRemovalBound A := by
          apply Nat.pow_lt_pow_right (by omega)
          unfold weightRemovalBound
          exact Nat.lt_succ_of_le (Nat.mul_le_mul hN_le hN_le)
  exact Nat.size_le.mpr hlt

/-! #### Polynomial-Time Certificates for Lemma 10 -/

private theorem computableInPolyTime_signedEntryNat :
    ComputableInPolyTime (fun p : (SignedGraph × ℕ) × ℕ ↦ signedEntryNat p.1.1 p.1.2 p.2)
      (encPair (encPair encIntTable encUnary) encUnary) encIntBin := by
  unfold signedEntryNat
  fun_prop

private theorem computableInPolyTime_signedNegEdges :
    ComputableInPolyTime signedNegEdges encIntTable (encList (encPair encUnary encUnary)) := by
  have hse := computableInPolyTime_signedEntryNat
  unfold signedNegEdges
  refine flatMapWithInput (range.comp (by fun_prop)) ?_
  refine mapWithInput (filterWithInput (range.comp (by fun_prop)) ?_) (by fun_prop)
  fun_prop

private theorem computableInPolyTime_replaceNegAdjBool :
    ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        replaceNegAdjBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encIntTable (encList (encPair encUnary encUnary)))
        encUnary) encUnary) encUnary) encBool := by
  let encP := encPair (encPair (encPair (encPair encIntTable
    (encList (encPair encUnary encUnary))) encUnary) encUnary) encUnary
  let encL := encList (encPair encUnary encUnary)
  have hA : ComputableInPolyTime (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1)
      encP encIntTable :=
    (fst encIntTable encL).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary)))
  have hL : ComputableInPolyTime (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2)
      encP encL :=
    (snd encIntTable encL).comp ((fst _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary)))
  have hk : ComputableInPolyTime (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      encP encUnary :=
    (snd _ encUnary).comp ((fst _ encUnary).comp (fst _ encUnary))
  have hu : ComputableInPolyTime (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.2)
      encP encUnary :=
    (snd _ encUnary).comp (fst _ encUnary)
  have hv : ComputableInPolyTime (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.2)
      encP encUnary :=
    snd _ encUnary
  have hn : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1.length) encP encUnary :=
    (length (encList encIntBin)).comp hA
  have h2k : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ 2 * p.1.1.2) encP encUnary :=
    unary_mul' (const 2) hk
  have hse : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        signedEntryNat p.1.1.1.1 p.1.2 p.2) encP encIntBin :=
    computableInPolyTime_signedEntryNat.comp ((hA.prod hu).prod hv)
  have hnotB : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool := of_finite _
  have handB : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := of_finite _
  have horB : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 || p.2)
      (encPair encBool encBool) encBool := of_finite _
  have hbr1 : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        decide (p.1.2 ≠ p.2) && decide (signedEntryNat p.1.1.1.1 p.1.2 p.2 ≠ 0) &&
          decide (signedEntryNat p.1.1.1.1 p.1.2 p.2 ≠ -1)) encP encBool := by
    have h1 := hnotB.comp (unary_eq' hu hv)
    have h2 := hnotB.comp (intBin_isZero.comp hse)
    have h3 := hnotB.comp (intBin_isZero.comp (intBin_sub' hse (const (-1))))
    exact (handB.comp ((handB.comp (h1.prod h2)).prod h3)).of_enc_eq fun p ↦ by
      congr 1
      dsimp only [Function.comp_apply]
      by_cases c1 : p.1.2 = p.2 <;>
        by_cases c2 : signedEntryNat p.1.1.1.1 p.1.2 p.2 = 0 <;>
        by_cases c3 : signedEntryNat p.1.1.1.1 p.1.2 p.2 = -1 <;>
        simp [c1, c2, c3]
      omega
  have hqv : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.2 - p.1.1.1.1.length)
      encP encUnary :=
    unary_sub' hv hn
  have hqu : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦ p.1.2 - p.1.1.1.1.length)
      encP encUnary :=
    unary_sub' hu hn
  have hidx_v := unary_div' hqv h2k
  have hbv := unary_mod' hqv (const 2)
  have hpv := listGetDWithInput hL hidx_v (0, 0)
  have hbr2 : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        let q := p.2 - p.1.1.1.1.length
        let pr := p.1.1.1.2.getD (q / (2 * p.1.1.2)) (0, 0)
        (q % 2 == 0 && pr.1 == p.1.2) || (q % 2 == 1 && pr.2 == p.1.2)) encP encBool :=
    (horB.comp
      ((handB.comp ((unary_eq' hbv (const 0)).prod (unary_eq' ((fst _ _).comp hpv) hu))).prod
       (handB.comp ((unary_eq' hbv (const 1)).prod (unary_eq' ((snd _ _).comp hpv) hu))))).of_enc_eq
      fun p ↦ by congr 1
  have hidx_u := unary_div' hqu h2k
  have hbu := unary_mod' hqu (const 2)
  have hpu := listGetDWithInput hL hidx_u (0, 0)
  have hbr3 : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        let q := p.1.2 - p.1.1.1.1.length
        let pr := p.1.1.1.2.getD (q / (2 * p.1.1.2)) (0, 0)
        (q % 2 == 0 && pr.1 == p.2) || (q % 2 == 1 && pr.2 == p.2)) encP encBool :=
    (horB.comp
      ((handB.comp ((unary_eq' hbu (const 0)).prod (unary_eq' ((fst _ _).comp hpu) hv))).prod
       (handB.comp ((unary_eq' hbu (const 1)).prod (unary_eq' ((snd _ _).comp hpu) hv))))).of_enc_eq
      fun p ↦ by congr 1
  have htu := unary_mod' (unary_div' hqu (const 2)) hk
  have htv := unary_mod' (unary_div' hqv (const 2)) hk
  have hbr4 : ComputableInPolyTime
      (fun p : (((SignedGraph × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ ↦
        let q₁ := p.1.2 - p.1.1.1.1.length
        let q₂ := p.2 - p.1.1.1.1.length
        q₁ / (2 * p.1.1.2) == q₂ / (2 * p.1.1.2) &&
          (q₁ / 2) % p.1.1.2 == (q₂ / 2) % p.1.1.2 && q₁ % 2 != q₂ % 2) encP encBool :=
    (handB.comp
      ((handB.comp ((unary_eq' hidx_u hidx_v).prod (unary_eq' htu htv))).prod
       (hnotB.comp (unary_eq' hbu hbv)))).of_enc_eq fun p ↦ by
        congr 1
  have hinner1 := ite_decide (unary_lt' hv hn) hbr1 hbr2
  have hinner2 := ite_decide (unary_lt' hv hn) hbr3 hbr4
  exact (ite_decide (unary_lt' hu hn) hinner1 hinner2).of_enc_eq fun p ↦ by
    congr 1

theorem computableInPolyTime_replaceNegTable :
    ComputableInPolyTime (fun p : SignedGraph × ℕ ↦ replaceNegTable p.1 p.2)
      (encPair encIntTable encUnary) encBoolTable := by
  have hbase : ComputableInPolyTime
      (fun p : SignedGraph × ℕ ↦ ((p.1, signedNegEdges p.1), p.2))
      (encPair encIntTable encUnary)
      (encPair (encPair encIntTable (encList (encPair encUnary encUnary))) encUnary) :=
    (((fst encIntTable encUnary).prod (computableInPolyTime_signedNegEdges.comp (fst _ _))).prod
      (snd _ _))
  have hbuild : ComputableInPolyTime
      (fun q : (SignedGraph × List (ℕ × ℕ)) × ℕ ↦
        let N := q.1.1.length + 2 * q.2 * q.1.2.length
        (List.range N).map fun u ↦ (List.range N).map fun v ↦
          replaceNegAdjBool q.1.1 q.1.2 q.2 u v)
      (encPair (encPair encIntTable (encList (encPair encUnary encUnary))) encUnary)
      encBoolTable := by
    let encQ := encPair (encPair encIntTable (encList (encPair encUnary encUnary))) encUnary
    have hN : ComputableInPolyTime
        (fun q : (SignedGraph × List (ℕ × ℕ)) × ℕ ↦ q.1.1.length + 2 * q.2 * q.1.2.length)
        encQ encUnary :=
      unary_add' ((length (encList encIntBin)).comp ((fst _ _).comp (fst _ _)))
        (unary_mul' (unary_mul' (const 2) (snd _ _))
          ((length (encPair encUnary encUnary)).comp ((snd _ _).comp (fst _ _))))
    refine mapWithInput (range.comp hN) ?_
    refine mapWithInput (range.comp (hN.comp (fst _ _))) ?_
    exact computableInPolyTime_replaceNegAdjBool
  exact (hbuild.comp hbase).of_enc_eq fun p ↦ rfl

private theorem computableInPolyTime_weightRemovalQueries :
    ComputableInPolyTime weightRemovalQueries
      encSignedRingBlowupGraph (encList encRingBlowupGraph) := by
  have hraw : ComputableInPolyTime
      (fun A : SignedGraph ↦ (List.range (A.length / 2 + 1)).map fun k ↦ replaceNegTable A k)
      encIntTable (encList encBoolTable) :=
    mapWithInput (range.comp (unary_add' (unary_div' (length (encList encIntBin)) (const 2))
      (const 1))) computableInPolyTime_replaceNegTable
  have hsub : ComputableInPolyTime (fun A : SignedRingBlowupGraph ↦ A.1)
      encSignedRingBlowupGraph encIntTable :=
    (ComputableInPolyTime.id' (encIn := encSignedRingBlowupGraph)).of_enc_eq fun _ ↦ rfl
  refine (hraw.comp hsub).of_enc_eq fun A ↦ ?_
  change ((weightRemovalQueries A).flatMap (frame ∘ encRingBlowupGraph)) =
    (((List.range (A.1.length / 2 + 1)).map fun k ↦ replaceNegTable A.1 k).flatMap
      (frame ∘ encBoolTable))
  unfold weightRemovalQueries
  rw [List.flatMap_map, List.flatMap_map]
  rfl

private theorem computableInPolyTime_weightRemovalBound :
    ComputableInPolyTime weightRemovalBound encSignedRingBlowupGraph encUnary := by
  have hsub : ComputableInPolyTime (fun A : SignedRingBlowupGraph ↦ A.1)
      encSignedRingBlowupGraph encIntTable :=
    (ComputableInPolyTime.id' (encIn := encSignedRingBlowupGraph)).of_enc_eq fun _ ↦ rfl
  have hn : ComputableInPolyTime (fun A : SignedGraph ↦ A.length) encIntTable encUnary :=
    length (encList encIntBin)
  have hN : ComputableInPolyTime
      (fun A : SignedGraph ↦ A.length + 2 * (A.length / 2) * (A.length * A.length))
      encIntTable encUnary :=
    unary_add' hn (unary_mul' (unary_mul' (const 2) (unary_div' hn (const 2))) (unary_mul' hn hn))
  have hraw : ComputableInPolyTime
      (fun A : SignedGraph ↦
        let n := A.length
        let N := n + 2 * (n / 2) * (n * n)
        N * N + 1)
      encIntTable encUnary :=
    unary_add' (unary_mul' hN hN) (const 1)
  exact (hraw.comp hsub).of_enc_eq fun A ↦ rfl

private theorem computableInPolyTime_weightRemovalCombineInt :
    ComputableInPolyTime weightRemovalCombineInt
      (encPair encSignedRingBlowupGraph (encList encNat)) encIntBin := by
  have hsub : ComputableInPolyTime
      (fun p : SignedRingBlowupGraph × List ℕ ↦ (p.1.1, p.2))
      (encPair encSignedRingBlowupGraph (encList encNat))
      (encPair encIntTable (encList encNat)) :=
    ((ComputableInPolyTime.fst encSignedRingBlowupGraph (encList encNat)).of_enc_eq
      fun _ ↦ rfl).prod (ComputableInPolyTime.snd _ _)
  have hraw : ComputableInPolyTime
      (fun p : SignedGraph × List ℕ ↦
        let d := p.1.length / 2
        ((List.range (d + 1)).map fun k ↦
          let term : ℤ := (((d + 1).choose (k + 1) * p.2.getD k 0 : ℕ) : ℤ)
          if k % 2 = 0 then term else -term).sum)
      (encPair encIntTable (encList encNat)) encIntBin := by
    refine intBin_sum.comp ?_
    let encP := encPair encIntTable (encList encNat)
    have hd1 : ComputableInPolyTime (fun p : SignedGraph × List ℕ ↦ p.1.length / 2 + 1)
        encP encUnary :=
      unary_add' (unary_div' ((length (encList encIntBin)).comp (fst _ _)) (const 2)) (const 1)
    refine mapWithInput (range.comp hd1) ?_
    have hk : ComputableInPolyTime (fun q : (SignedGraph × List ℕ) × ℕ ↦ q.2)
        (encPair encP encUnary) encUnary :=
      snd _ _
    have hch : ComputableInPolyTime
        (fun q : (SignedGraph × List ℕ) × ℕ ↦ (q.1.1.length / 2 + 1).choose (q.2 + 1))
        (encPair encP encUnary) encNat :=
      binary_choose' (hd1.comp (fst _ _)) (unary_add' hk (const 1))
    have hval : ComputableInPolyTime
        (fun q : (SignedGraph × List ℕ) × ℕ ↦ q.1.2.getD q.2 0)
        (encPair encP encUnary) encNat :=
      listGetDWithInput ((snd _ _).comp (fst _ _)) hk 0
    have hterm : ComputableInPolyTime
        (fun q : (SignedGraph × List ℕ) × ℕ ↦
          (((q.1.1.length / 2 + 1).choose (q.2 + 1) * q.1.2.getD q.2 0 : ℕ) : ℤ))
        (encPair encP encUnary) encIntBin :=
      intBin_natCast.comp (binary_mul' hch hval)
    exact ite_decide (unary_eq' (unary_mod' hk (const 2)) (const 0)) hterm (intBin_neg.comp hterm)
  exact (hraw.comp hsub).of_enc_eq fun p ↦ rfl

private theorem computableInPolyTime_weightRemovalCombineNat :
    ComputableInPolyTime weightRemovalCombineNat
      (encPair encSignedRingBlowupGraph (encList encNat)) encNat :=
  intBin_toNat.comp computableInPolyTime_weightRemovalCombineInt

/-- **Lemma 10** (`lem: remove weights`, signed `ℤ`-valued oracle program form):
`#PerfMatch` on `±1`-weighted ring blowups (with no `-1` edge incident to a blowup vertex) is
computable in polynomial time with an oracle for unweighted `#PerfMatch` on ring blowups. -/
theorem lemma_removeWeights_int :
    PolyTimeOracleProgram encSignedRingBlowupGraph encIntBin
      (AnswersBits encRingBlowupGraph (fun G ↦ perfMatchTable G.1))
      (· = fun A ↦ perfMatchSignedTable A.1) := by
  classical
  let encodeZ : ℤ → ℕ := fun z ↦ if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat + 1
  let decodeZ : ℕ → ℤ := fun m ↦ if m % 2 = 0 then ((m / 2 : ℕ) : ℤ) else -((m / 2 : ℕ) : ℤ)
  have hdec_enc : ∀ z : ℤ, decodeZ (encodeZ z) = z := by
    intro z
    dsimp only [encodeZ, decodeZ]
    split_ifs with h hmod hmod
    · have hdiv : (2 * z.toNat) / 2 = z.toNat := by omega
      rw [hdiv, Int.toNat_of_nonneg h]
    · omega
    · omega
    · have hdiv : (2 * (-z).toNat + 1) / 2 = (-z).toNat := by omega
      rw [hdiv, Int.toNat_of_nonneg (by omega : 0 ≤ -z), neg_neg]
  have henc_poly : ComputableInPolyTime encodeZ encIntBin encNat := by
    unfold encodeZ
    exact ite_decide (intBin_le' (const 0) (id' (encIn := encIntBin)))
      (binary_mul' (const 2) intBin_toNat)
      (binary_add' (binary_mul' (const 2) (intBin_toNat.comp intBin_neg)) (const 1))
  have hdec_poly : ComputableInPolyTime decodeZ encNat encIntBin := by
    unfold decodeZ
    have hmod2 : ComputableInPolyTime (fun m : ℕ ↦ m % 2) encNat encNat :=
      binary_mod.comp ((id' (encIn := encNat)).prod (const 2))
    have hdiv2 : ComputableInPolyTime (fun m : ℕ ↦ m / 2) encNat encNat :=
      binary_div.comp ((id' (encIn := encNat)).prod (const 2))
    have hcond : ComputableInPolyTime (fun m : ℕ ↦ decide (m % 2 = 0)) encNat encBool :=
      (intBin_isZero.comp (intBin_natCast.comp hmod2)).of_enc_eq fun m ↦ by
        congr 1; simp; omega
    exact ite_decide hcond (intBin_natCast.comp hdiv2) (intBin_neg.comp (intBin_natCast.comp hdiv2))
  have hnat : CountingTuringReducible encSignedRingBlowupGraph encRingBlowupGraph
      (fun A ↦ encodeZ (perfMatchSignedTable A.1)) (fun G ↦ perfMatchTable G.1) :=
    PolyTimeOracleProgram.of_batchNatBits
      weightRemovalQueries weightRemovalBound
      (fun p ↦ encodeZ (weightRemovalCombineInt p))
      computableInPolyTime_weightRemovalQueries
      computableInPolyTime_weightRemovalBound
      (henc_poly.comp computableInPolyTime_weightRemovalCombineInt)
      weightRemovalBound_spec
      (fun A ↦ congrArg encodeZ (weightRemovalCombineInt_eq A))
  obtain ⟨progNat, hprogNat, hspecNat⟩ := hnat
  refine ⟨fun A ↦ decodeZ <$> progNat A, ?_, fun O hO ↦ funext fun A ↦ ?_⟩
  · simpa only [Cslib.OracleComp.interpret_map] using hprogNat.map hdec_poly
  · rw [Cslib.OracleComp.interpret_map]
    change decodeZ (Cslib.OracleComp.interpret (m := Id) (languageOracle O) (progNat A)) =
      perfMatchSignedTable A.1
    rw [congrFun (hspecNat O hO) A, hdec_enc]

/-- **Lemma 10** (`lem: remove weights`, `CountingTuringReducible` form for non-negative counts):
`#PerfMatch` on `±1`-weighted ring blowups (with no `-1` edge incident to blowup vertices)
reduces by a polynomial-time counting Turing reduction to unweighted `#PerfMatch` on ring
blowups. -/
theorem lemma_removeWeights :
    CountingTuringReducible encSignedRingBlowupGraph encRingBlowupGraph
      (fun A ↦ (perfMatchSignedTable A.1).toNat) (fun G ↦ perfMatchTable G.1) :=
  PolyTimeOracleProgram.of_batchNatBits
    weightRemovalQueries weightRemovalBound weightRemovalCombineNat
    computableInPolyTime_weightRemovalQueries
    computableInPolyTime_weightRemovalBound
    computableInPolyTime_weightRemovalCombineNat
    weightRemovalBound_spec
    (fun A ↦ congrArg Int.toNat (weightRemovalCombineInt_eq A))

end LemmaTen

end Papers.arxiv_2108_12879
