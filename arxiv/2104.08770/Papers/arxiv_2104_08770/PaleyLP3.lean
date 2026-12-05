module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cizma, Nati Linial, "Irreducible
   nonmetrizable path systems in graphs", arXiv:2104.08770, https://arxiv.org/abs/2104.08770,
   DOI: https://doi.org/10.1002/jgt.22854. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08770.CharacterSums
public import Papers.arxiv_2104_08770.LinearSystem
public import Papers.arxiv_2104_08770.PaleySystem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Paley LP Subsystem and Strong Connectivity

This module constructs the linear inequality subsystem `\eqref{eq:LP3}` on
`R' = R \ {(p + 3) / 2, (p - 3) / 2}` for `paleyPathSystem` (`arXiv:2104.08770`, Section 2):

1. **Subset `R'` and linear inequality constraints (``)**:
   `PaleyRPrime`, `PaleyLP3Idx`, `paleyLP3Coeff`, `paleyLP3Lhs`, `paleyLP3Rhs₁`, `paleyLP3Rhs₂`,
   and the associated digraph `paleyLP3Digraph`.
2. **Cyclic averaging reduction**:
   `cyclicAvgWeight`, proving that if `paleyPathSystem` is metrizable via `w`, then
   `cyclicAvgWeight w` yields a feasible solution to `\eqref{eq:LP3}`
   (`metrizable_imp_paleyLP3_feasible`).
3. **Strong connectivity (``)**:
   - Analytic regime (`77 ≤ p`, covering `p ≥ 1711` and `p ≥ 379`): using
     `card_commonNeighborsDiff_sub_le_sharp` for `4 * a ≠ b`, and repairing the `4 * a = b` step
     via a 4-step path through `c ∈ {-1, 1, 4} ⊆ R'` avoiding `4 * a` and `b / 4`.
   - Finite small primes `p = 29` and `p = 53`: explicit closed spanning walks in
     `paleyLP3Digraph`.
   - Unconditional strong connectivity `paleyLP3_isStronglyConnected` for every prime `p > 5` with
     `-1 ∈ R` and `2, 3 ∈ N`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_08770.PaleyRPrime`
- `Papers.arxiv_2104_08770.paleyRPrime_iff_ne_half`
- `Papers.arxiv_2104_08770.PaleyLP3Idx`
- `Papers.arxiv_2104_08770.paleyLP3Digraph`
- `Papers.arxiv_2104_08770.cyclicAvgWeight`
- `Papers.arxiv_2104_08770.metrizable_imp_paleyLP3_feasible`
- `Papers.arxiv_2104_08770.paleyLP3_isStronglyConnected_of_ge_77`
- `Papers.arxiv_2104_08770.paleyLP3_isStronglyConnected_29`
- `Papers.arxiv_2104_08770.paleyLP3_isStronglyConnected_53`
- `Papers.arxiv_2104_08770.paleyLP3_isStronglyConnected`

## Source correspondence

- `PaleySystems.tex`:
  - Section 2 (lines 195–207, 223–229, ``): `cyclicAvgWeight`, `PaleyRPrime`,
    `PaleyLP3Idx`, `metrizable_imp_paleyLP3_feasible`.
  - Section 2 (``, lines 258–273): `paleyLP3Digraph`,
    `paleyLP3_isStronglyConnected_of_ge_77`, `paleyLP3_isStronglyConnected_29`,
    `paleyLP3_isStronglyConnected_53`, `paleyLP3_isStronglyConnected`.

## Formalization Notes

In `` (`PaleySystems.tex`, line 271), the claim that `4a = b` admits a
2-step path through any `β ∈ R' \ {a, b}` fails for every Paley prime `p > 5` with `-1 ∈ R` and
`2, 3 ∈ N` (including `p ≥ 1711`), e.g. at `(a, b) = (-1, -4)` (`not_two_step_path_four_mul` in
`Main.lean`); we establish a 4-step path via `c ∈ {-1, 1, 4}` when `77 ≤ p` and cover `p = 29, 53`
directly.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2104_08770

section LP3Definitions

/-- Membership predicate for `R' = R \ {(p + 3) / 2, (p - 3) / 2}` in `ZMod p`. -/
@[expose]
def PaleyRPrime (p : ℕ) (a : ZMod p) : Prop :=
  a ≠ 0 ∧ IsSquare a ∧ 2 * a ≠ 3 ∧ 2 * a ≠ -3

/-- Definitional unfolding of `PaleyRPrime`. -/
lemma paleyRPrime_def (p : ℕ) (a : ZMod p) :
    PaleyRPrime p a = (a ≠ 0 ∧ IsSquare a ∧ 2 * a ≠ 3 ∧ 2 * a ≠ -3) := rfl

/-- Characterization of `PaleyRPrime`. -/
@[simp]
lemma paleyRPrime_iff (p : ℕ) (a : ZMod p) :
    PaleyRPrime p a ↔ a ≠ 0 ∧ IsSquare a ∧ 2 * a ≠ 3 ∧ 2 * a ≠ -3 := Iff.rfl

private lemma nat_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn0 hnp

private lemma two_ne_zero_of_prime_ge5 {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    (2 : ZMod p) ≠ 0 := by
  simpa using nat_ne_zero_of_lt (p := p) 2 (by omega) (by omega)

/-- Equivalence between `2 * a ≠ ±3` and `a ≠ (p ± 3) / 2` in `ZMod p`. -/
theorem paleyRPrime_iff_ne_half {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (a : ZMod p) :
    PaleyRPrime p a ↔
      a ≠ 0 ∧ IsSquare a ∧ a ≠ (((p + 3 : ℕ) : ZMod p) / 2) ∧
        a ≠ (((p - 3 : ℕ) : ZMod p) / 2) := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_prime_ge5 hp5
  have h3p : (((p + 3 : ℕ) : ZMod p)) = (3 : ZMod p) := by
    push_cast; simp
  have h3m : (((p - 3 : ℕ) : ZMod p)) = (-3 : ZMod p) := by
    have hle : 3 ≤ p := by omega
    calc (((p - 3 : ℕ) : ZMod p)) = ((p : ZMod p) - 3) := by rw [Nat.cast_sub hle]; norm_num
      _ = -3 := by simp
  rw [paleyRPrime_iff, h3p, h3m]
  have hiff1 : 2 * a ≠ 3 ↔ a ≠ (3 : ZMod p) / 2 :=
    not_congr ⟨fun h ↦ eq_div_of_mul_eq h2ne (by rw [mul_comm, h]),
      fun h ↦ by rw [h, mul_div_cancel₀ _ h2ne]⟩
  have hiff2 : 2 * a ≠ -3 ↔ a ≠ (-3 : ZMod p) / 2 :=
    not_congr ⟨fun h ↦ eq_div_of_mul_eq h2ne (by rw [mul_comm, h]),
      fun h ↦ by rw [h, mul_div_cancel₀ _ h2ne]⟩
  rw [hiff1, hiff2]

/-- `1` belongs to `R'` for every prime `p ≥ 29`. -/
lemma paleyRPrime_one {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p) : PaleyRPrime p 1 := by
  refine ⟨one_ne_zero, IsSquare.one, ?_, ?_⟩
  · intro h
    have h1 : (1 : ZMod p) = 0 := by linear_combination -h
    exact one_ne_zero h1
  · intro h
    have h5 : (5 : ZMod p) = 0 := by linear_combination h
    exact nat_ne_zero_of_lt 5 (by omega) (by omega) h5

/-- `-1` belongs to `R'` for every prime `p ≥ 29` with `-1 ∈ R`. -/
lemma paleyRPrime_neg_one {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    (hneg1 : IsSquare (-1 : ZMod p)) : PaleyRPrime p (-1) := by
  refine ⟨neg_ne_zero.mpr one_ne_zero, hneg1, ?_, ?_⟩
  · intro h
    have h5 : (5 : ZMod p) = 0 := by linear_combination -h
    exact nat_ne_zero_of_lt 5 (by omega) (by omega) h5
  · intro h
    have h1 : (1 : ZMod p) = 0 := by linear_combination h
    exact one_ne_zero h1

/-- `4` belongs to `R'` for every prime `p ≥ 29`. -/
lemma paleyRPrime_four {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p) : PaleyRPrime p 4 := by
  have h4ne : (4 : ZMod p) ≠ 0 := by
    simpa using nat_ne_zero_of_lt (p := p) 4 (by omega) (by omega)
  refine ⟨h4ne, ⟨2, by norm_num⟩, ?_, ?_⟩
  · intro h
    have h5 : (5 : ZMod p) = 0 := by linear_combination h
    exact nat_ne_zero_of_lt 5 (by omega) (by omega) h5
  · intro h
    have h11 : (11 : ZMod p) = 0 := by linear_combination h
    exact nat_ne_zero_of_lt 11 (by omega) (by omega) h11

/-- Nonemptiness of `{x : ZMod p // PaleyRPrime p x}` for primes `p ≥ 29`. -/
lemma nonempty_rPrime {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p) :
    Nonempty {x : ZMod p // PaleyRPrime p x} :=
  ⟨⟨1, paleyRPrime_one hp29⟩⟩

/-- Constraint index type for the subsystem `\eqref{eq:LP3}` (`I_{a; b,c}` and `I_1`). -/
inductive PaleyLP3Idx (p : ℕ) : Type
  /-- Constraint `2 * x_a ≤ x_b + x_c` where `a, b, c ∈ R'` and `2a = b + c`. -/
  | typeI (a b c : {x : ZMod p // PaleyRPrime p x}) (h : 2 * a.1 = b.1 + c.1) : PaleyLP3Idx p
  /-- Constraint `3 * x_1 ≤ x_b + x_c` where `b, c ∈ R'` and `3 = b + c`. -/
  | typeII (b c : {x : ZMod p // PaleyRPrime p x}) (h : b.1 + c.1 = 3) : PaleyLP3Idx p

/-- Left-hand coefficient (`2` or `3`) for each constraint in `PaleyLP3Idx p`. -/
def paleyLP3Coeff {p : ℕ} : PaleyLP3Idx p → ℝ
  | .typeI _ _ _ _ => 2
  | .typeII _ _ _ => 3

/-- Left-hand variable index (`a` or `1`) for each constraint in `PaleyLP3Idx p`. -/
def paleyLP3Lhs {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p) :
    PaleyLP3Idx p → {x : ZMod p // PaleyRPrime p x}
  | .typeI a _ _ _ => a
  | .typeII _ _ _ => ⟨1, paleyRPrime_one hp29⟩

/-- First right-hand variable index (`b`) for each constraint in `PaleyLP3Idx p`. -/
def paleyLP3Rhs₁ {p : ℕ} : PaleyLP3Idx p → {x : ZMod p // PaleyRPrime p x}
  | .typeI _ b _ _ => b
  | .typeII b _ _ => b

/-- Second right-hand variable index (`c`) for each constraint in `PaleyLP3Idx p`. -/
def paleyLP3Rhs₂ {p : ℕ} : PaleyLP3Idx p → {x : ZMod p // PaleyRPrime p x}
  | .typeI _ _ c _ => c
  | .typeII _ c _ => c

/-- Every constraint of `\eqref{eq:LP3}` has coefficient at least `2`. -/
lemma two_le_paleyLP3Coeff {p : ℕ} (m : PaleyLP3Idx p) : 2 ≤ paleyLP3Coeff m := by
  cases m <;> norm_num [paleyLP3Coeff]

/-- `\eqref{eq:LP3}` contains a constraint of coefficient `3 ≠ 2`, namely `3 = 4 + (-1)`. -/
lemma exists_paleyLP3Coeff_eq_three {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    (hneg1 : IsSquare (-1 : ZMod p)) :
    ∃ m : PaleyLP3Idx p, paleyLP3Coeff m = 3 :=
  ⟨.typeII ⟨4, paleyRPrime_four hp29⟩ ⟨-1, paleyRPrime_neg_one hp29 hneg1⟩ (by ring), rfl⟩

/-- The directed graph `\vec{D}` associated to the linear inequality subsystem `\eqref{eq:LP3}` on
`{x : ZMod p // PaleyRPrime p x}`. -/
def paleyLP3Digraph {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p) :
    Digraph {x : ZMod p // PaleyRPrime p x} :=
  ineqDigraph (paleyLP3Lhs hp29) paleyLP3Rhs₁ paleyLP3Rhs₂

/-- Definitional unfolding of `paleyLP3Digraph`. -/
lemma paleyLP3Digraph_def {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p) :
    paleyLP3Digraph hp29 = ineqDigraph (paleyLP3Lhs hp29) paleyLP3Rhs₁ paleyLP3Rhs₂ := by
  rfl

/-- Directed adjacency in `paleyLP3Digraph` via a type-I constraint `2a = b + (2a - b)`. -/
lemma paleyLP3Digraph_adj_of_typeI {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    {a b : {x : ZMod p // PaleyRPrime p x}} (hc : PaleyRPrime p (2 * a.1 - b.1)) :
    (paleyLP3Digraph hp29).Adj a b := by
  rw [paleyLP3Digraph_def]
  exact ineqDigraph_adj_left (paleyLP3Lhs hp29) paleyLP3Rhs₁ paleyLP3Rhs₂
    (.typeI a b ⟨2 * a.1 - b.1, hc⟩ (by ring))

/-- Directed adjacency in `paleyLP3Digraph` from `1` via a type-II constraint `3 = b + (3 - b)`. -/
lemma paleyLP3Digraph_adj_of_typeII {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    {a b : {x : ZMod p // PaleyRPrime p x}} (ha : a.1 = 1)
    (hc : PaleyRPrime p (3 - b.1)) :
    (paleyLP3Digraph hp29).Adj a b := by
  rw [paleyLP3Digraph_def]
  have ha_sub : a = ⟨1, paleyRPrime_one hp29⟩ := Subtype.ext ha
  rw [ha_sub]
  exact ineqDigraph_adj_left (paleyLP3Lhs hp29) paleyLP3Rhs₁ paleyLP3Rhs₂
    (.typeII b ⟨3 - b.1, hc⟩ (by ring))

/-- Exact characterization of directed adjacency in `paleyLP3Digraph`. -/
theorem paleyLP3Digraph_adj_iff {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    (u v : {x : ZMod p // PaleyRPrime p x}) :
    (paleyLP3Digraph hp29).Adj u v ↔
      PaleyRPrime p (2 * u.1 - v.1) ∨ (u.1 = 1 ∧ PaleyRPrime p (3 - v.1)) := by
  constructor
  · intro h
    rw [paleyLP3Digraph_def, ineqDigraph_adj] at h
    obtain ⟨m, hl, hr⟩ := h
    cases m with
    | typeI a b c hm =>
      dsimp only [paleyLP3Lhs, paleyLP3Rhs₁, paleyLP3Rhs₂] at hl hr
      subst hl
      rcases hr with rfl | rfl
      · left; simpa [show 2 * a.1 - b.1 = c.1 by rw [hm]; ring] using c.2
      · left; simpa [show 2 * a.1 - c.1 = b.1 by rw [hm]; ring] using b.2
    | typeII b c hm =>
      dsimp only [paleyLP3Lhs, paleyLP3Rhs₁, paleyLP3Rhs₂] at hl hr
      refine .inr ⟨congrArg Subtype.val hl.symm, ?_⟩
      rcases hr with rfl | rfl
      · simpa [show 3 - b.1 = c.1 by rw [← hm]; ring] using c.2
      · simpa [show 3 - c.1 = b.1 by rw [← hm]; ring] using b.2
  · rintro (h1 | ⟨hu1, h2⟩)
    · exact paleyLP3Digraph_adj_of_typeI hp29 h1
    · exact paleyLP3Digraph_adj_of_typeII hp29 hu1 h2

end LP3Definitions

section CyclicAveraging

/-- The cyclic-shift-averaged edge weight `\tilde{w}(e) = ∑_{x ∈ 𝔽_p} w(φ_x(e))`. -/
def cyclicAvgWeight {p : ℕ} [NeZero p] (w : Sym2 (ZMod p) → ℝ) (e : Sym2 (ZMod p)) : ℝ :=
  ∑ x : ZMod p, w (Sym2.map (· + x) e)

/-- Definitional unfolding of `cyclicAvgWeight`. -/
lemma cyclicAvgWeight_def {p : ℕ} [NeZero p] (w : Sym2 (ZMod p) → ℝ) (e : Sym2 (ZMod p)) :
    cyclicAvgWeight w e = ∑ x : ZMod p, w (Sym2.map (· + x) e) := by
  rfl

/-- Evaluation of `cyclicAvgWeight`. -/
@[simp]
lemma cyclicAvgWeight_apply {p : ℕ} [NeZero p] (w : Sym2 (ZMod p) → ℝ) (e : Sym2 (ZMod p)) :
    cyclicAvgWeight w e = ∑ x : ZMod p, w (Sym2.map (· + x) e) := by
  rfl

/-- Translation invariance of `cyclicAvgWeight`. -/
lemma cyclicAvgWeight_shift {p : ℕ} [NeZero p] (w : Sym2 (ZMod p) → ℝ) (u v t : ZMod p) :
    cyclicAvgWeight w s(u + t, v + t) = cyclicAvgWeight w s(u, v) := by
  simp only [cyclicAvgWeight_apply, Sym2.map_mk]
  have hrew : (∑ x : ZMod p, w s(u + t + x, v + t + x)) =
      ∑ x : ZMod p, w s(u + (t + x), v + (t + x)) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [add_assoc u t x, add_assoc v t x]
  rw [hrew]
  exact Fintype.sum_equiv (Equiv.addLeft t) _ (fun y ↦ w s(u + y, v + y)) fun _ ↦ rfl

/-- In `cyclicAvgWeight`, any edge `s(u, v)` has the same weight as `s(0, v - u)`. -/
lemma cyclicAvgWeight_sub {p : ℕ} [NeZero p] (w : Sym2 (ZMod p) → ℝ) (u v : ZMod p) :
    cyclicAvgWeight w s(u, v) = cyclicAvgWeight w s(0, v - u) := by
  have h := cyclicAvgWeight_shift w 0 (v - u) u
  simpa only [zero_add, sub_add_cancel] using h

private lemma sym2_map_shift_mem_edgeSet {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) {e : Sym2 (ZMod p)}
    (he : e ∈ (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).edgeSet)
    (x : ZMod p) :
    Sym2.map (· + x) e ∈
      (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at he
  rw [Sym2.map_mk, mem_edgeSet]
  exact (paleyShiftIso hp5 hneg1 x).map_adj_iff.mpr he

private lemma cyclicAvgWeight_pos {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) {w : Sym2 (ZMod p) → ℝ}
    (hw : ∀ e ∈ (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).edgeSet, 0 < w e)
    {e : Sym2 (ZMod p)}
    (he : e ∈ (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).edgeSet) :
    0 < cyclicAvgWeight w e := by
  rw [cyclicAvgWeight_apply]
  exact Finset.sum_pos (fun x _ ↦ hw _ (sym2_map_shift_mem_edgeSet hp5 hneg1 he x))
    Finset.univ_nonempty

private lemma walkWeight_cyclicAvgWeight_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (w : Sym2 (ZMod p) → ℝ) {u v : ZMod p}
    (r : (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Walk u v) :
    walkWeight (cyclicAvgWeight w) r =
      ∑ x : ZMod p, walkWeight w (r.map (paleyShiftIso hp5 hneg1 x).toHom) := by
  have hfn : cyclicAvgWeight w = fun e ↦ ∑ x : ZMod p, w (Sym2.map (· + x) e) := by
    ext e; exact cyclicAvgWeight_apply w e
  rw [hfn, walkWeight_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [walkWeight_map]
  rfl

private lemma cyclicAvgWeight_minimizes {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {w : Sym2 (ZMod p) → ℝ}
    (hmin : ∀ (u v : ZMod p)
      (q : (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Path u v),
      walkWeight w ((paleyPathSystem hp5 hneg1 h2 h3).path u v).1 ≤ walkWeight w q.1)
    (u v : ZMod p)
    (q : (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Path u v) :
    walkWeight (cyclicAvgWeight w) ((paleyPathSystem hp5 hneg1 h2 h3).path u v).1 ≤
      walkWeight (cyclicAvgWeight w) q.1 := by
  rw [walkWeight_cyclicAvgWeight_eq hp5 hneg1, walkWeight_cyclicAvgWeight_eq hp5 hneg1]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [paleyPathSystem_shift]
  have hnodup : (q.1.map (paleyShiftIso hp5 hneg1 x).toHom).support.Nodup := by
    rw [Walk.support_map]
    exact q.2.support_nodup.map (add_left_injective x)
  exact hmin (u + x) (v + x) ⟨q.1.map (paleyShiftIso hp5 hneg1 x).toHom,
    (Walk.isPath_def _).mpr hnodup⟩

private lemma paleyGraph_adj_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) {a : ZMod p} (ha0 : a ≠ 0) (hasq : IsSquare a) :
    (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Adj 0 a := by
  rw [FiniteField.paleyGraph_adj_iff]
  refine ⟨ha0.symm, ?_⟩
  simpa only [zero_sub, neg_one_mul] using hneg1.mul hasq

private lemma two_path_of_add {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) {b c t : ZMod p} (hb0 : b ≠ 0) (hbsq : IsSquare b)
    (hc0 : c ≠ 0) (hcsq : IsSquare c) (ht0 : t ≠ 0) (hadd : b + c = t) :
    ∃ q : (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Path 0 t,
      q.1.support = [0, b, t] := by
  let G := FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)
  have h1 : G.Adj 0 b := paleyGraph_adj_zero hp5 hneg1 hb0 hbsq
  have hbt_ne : b ≠ t := fun h ↦ hc0 (by rw [h] at hadd; simpa using hadd)
  have h2 : G.Adj b t := by
    rw [FiniteField.paleyGraph_adj_iff]
    have hbt : b - t = -c := by rw [← hadd]; ring
    refine ⟨hbt_ne, ?_⟩
    rw [hbt]
    simpa only [neg_one_mul] using hneg1.mul hcsq
  have hnodup : ([0, b, t] : List (ZMod p)).Nodup := by
    simp [hb0.symm, ht0.symm, hbt_ne]
  let w : G.Walk 0 t := Walk.cons h1 (Walk.cons h2 Walk.nil)
  have hsupp : w.support = [0, b, t] := rfl
  exact ⟨⟨w, (Walk.isPath_def _).mpr (hsupp ▸ hnodup)⟩, hsupp⟩

/-- If `paleyPathSystem` is metrizable, then the cyclic-averaged edge weight gives a feasible
solution to the linear inequality subsystem `\eqref{eq:LP3}`. -/
theorem metrizable_imp_paleyLP3_feasible {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    (paleyPathSystem hp5 hneg1 h2 h3).IsMetrizable →
      ∃ x : {u : ZMod p // PaleyRPrime p u} → ℝ,
        IsIneqFeasible paleyLP3Coeff
          (paleyLP3Lhs (paleyPrime_ge_29 hp5 hneg1 h2 h3))
          paleyLP3Rhs₁ paleyLP3Rhs₂ x := by
  rintro ⟨w, hw_pos, hw_min⟩
  have hp29 : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_prime_ge5 hp5
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using nat_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
  let wt := cyclicAvgWeight w
  have hwt_pos : ∀ e ∈ (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).edgeSet,
      0 < wt e := fun e he ↦ cyclicAvgWeight_pos hp5 hneg1 hw_pos he
  have hwt_min := cyclicAvgWeight_minimizes hp5 hneg1 h2 h3 hw_min
  let x : {u : ZMod p // PaleyRPrime p u} → ℝ := fun u ↦ cyclicAvgWeight w s(0, u.1)
  refine ⟨x, (isIneqFeasible_iff _ _ _ _ _).mpr
    ⟨fun u ↦ hwt_pos _ (paleyGraph_adj_zero hp5 hneg1 u.2.1 u.2.2.1), fun m ↦ ?_⟩⟩
  cases m with
  | typeI a b c h =>
    have ha0 : a.1 ≠ 0 := a.2.1
    have h2a_ne : 2 * a.1 ≠ 0 := mul_ne_zero h2ne ha0
    have h2a_nsq : ¬ IsSquare (2 * a.1) := by
      rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul,
        quadraticChar_neg_one_iff_not_isSquare.mpr h2,
        (quadraticChar_one_iff_isSquare ha0).mpr a.2.2.1]
      norm_num
    have h2a_ne_neg3 : (0 : ZMod p) - 2 * a.1 ≠ 3 := fun h0 ↦
      a.2.2.2.2 (neg_eq_iff_eq_neg.mp (by rwa [zero_sub] at h0))
    have hLHS : walkWeight (cyclicAvgWeight w)
          ((paleyPathSystem hp5 hneg1 h2 h3).path 0 (2 * a.1)).1 = 2 * x a := by
      rw [paleyPathSystem_walkWeight_of_nonSquare hp5 hneg1 h2 h3 _ (Ne.symm h2a_ne)
        (by simpa only [sub_zero] using h2a_nsq)
        (by simpa only [sub_zero] using a.2.2.2.1) h2a_ne_neg3]
      have hmid : (0 + 2 * a.1) / 2 = a.1 := by
        rw [zero_add, mul_div_cancel_left₀ _ h2ne]
      rw [hmid, cyclicAvgWeight_sub w a.1 (2 * a.1), show 2 * a.1 - a.1 = a.1 by ring]
      dsimp only [x]
      ring
    obtain ⟨q, hq_supp⟩ := two_path_of_add hp5 hneg1 b.2.1 b.2.2.1 c.2.1 c.2.2.1
      h2a_ne h.symm
    have hRHS : walkWeight (cyclicAvgWeight w) q.1 = x b + x c := by
      rw [walkWeight_of_support_three _ q.1 hq_supp, cyclicAvgWeight_sub w b.1 (2 * a.1),
        show 2 * a.1 - b.1 = c.1 by rw [h]; ring]
    have hm := hwt_min 0 (2 * a.1) q
    rw [hLHS, hRHS] at hm
    exact hm
  | typeII b c h =>
    have hLHS : walkWeight (cyclicAvgWeight w)
          ((paleyPathSystem hp5 hneg1 h2 h3).path 0 3).1 = 3 * x ⟨1, paleyRPrime_one hp29⟩ := by
      rw [paleyPathSystem_walkWeight_of_sub_eq_three hp5 hneg1 h2 h3 _ (by ring)]
      simp only [zero_add]
      rw [cyclicAvgWeight_sub w 1 2, cyclicAvgWeight_sub w 2 3,
        show (2 : ZMod p) - 1 = 1 by ring, show (3 : ZMod p) - 2 = 1 by ring]
      dsimp only [x]
      ring
    obtain ⟨q, hq_supp⟩ := two_path_of_add hp5 hneg1 b.2.1 b.2.2.1 c.2.1 c.2.2.1 h3ne h
    have hRHS : walkWeight (cyclicAvgWeight w) q.1 = x b + x c := by
      rw [walkWeight_of_support_three _ q.1 hq_supp, cyclicAvgWeight_sub w b.1 3,
        show (3 : ZMod p) - b.1 = c.1 by rw [← h]; ring]
    have hm := hwt_min 0 3 q
    rw [hLHS, hRHS] at hm
    exact hm

end CyclicAveraging

section StrongConnectivity

private lemma two_step_of_ne_four_mul {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hp77 : 77 ≤ p) (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (a b : {x : ZMod p // PaleyRPrime p x}) (h4ab : 4 * a.1 ≠ b.1) :
    ∃ β : {x : ZMod p // PaleyRPrime p x},
      (paleyLP3Digraph (by omega : 29 ≤ p)).Adj a β ∧
        (paleyLP3Digraph (by omega : 29 ≤ p)).Adj β b := by
  classical
  have hp29 : 29 ≤ p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_prime_ge5 hp5
  have hp4 : Fintype.card (ZMod p) % 4 = 1 := paleyCardModFour hp5 hneg1
  let S := commonNeighborsDiff hp4 (2 * a.1) 0 (b.1 / 2)
  have hxy : 2 * a.1 ≠ (0 : ZMod p) := mul_ne_zero h2ne a.2.1
  have hyz : (0 : ZMod p) ≠ b.1 / 2 := Ne.symm (div_ne_zero b.2.1 h2ne)
  have hxz : 2 * a.1 ≠ b.1 / 2 := fun h ↦ h4ab (by
    calc 4 * a.1 = 2 * (2 * a.1) := by ring
      _ = 2 * (b.1 / 2) := by rw [h]
      _ = b.1 := mul_div_cancel₀ b.1 h2ne)
  have hbound := card_commonNeighborsDiff_sub_le_sharp hp4 hxy hxz hyz
  have hsqrt_lt : 2 * Real.sqrt p < (p : ℝ) - 57 := by
    have hp_real : (77 : ℝ) ≤ p := by exact_mod_cast hp77
    have hp0 : (0 : ℝ) ≤ p := by linarith
    have hsq : (2 * Real.sqrt p) ^ 2 < ((p : ℝ) - 57) ^ 2 := by
      calc (2 * Real.sqrt p) ^ 2 = 4 * (Real.sqrt p) ^ 2 := by ring
        _ = 4 * (p : ℝ) := by rw [Real.sq_sqrt hp0]
        _ < ((p : ℝ) - 57) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg p]
  have hS_gt6 : (6 : ℝ) < (#S : ℝ) := by
    rw [abs_le] at hbound
    linarith
  have hS_card : 7 ≤ #S := by
    by_contra hlt
    have hle6 : (#S : ℝ) ≤ 6 := by exact_mod_cast (by omega : #S ≤ 6)
    linarith
  let h32 : ZMod p := (3 : ZMod p) / 2
  let hm32 : ZMod p := (-3 : ZMod p) / 2
  let bad : Finset (ZMod p) :=
    {h32, hm32, 2 * a.1 - h32, 2 * a.1 - hm32, (b.1 + h32) / 2, (b.1 + hm32) / 2}
  have hbad_card : #bad ≤ 6 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hdiff_ne : (S \ bad).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter S bad
    have hinter : #(S ∩ bad) ≤ #bad := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨β, hβ_mem⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at hβ_mem
  rcases hβ_mem with ⟨hβS, hβBad⟩
  rw [mem_commonNeighborsDiff_iff, FiniteField.paleyGraph_adj_iff,
    FiniteField.paleyGraph_adj_iff, FiniteField.paleyGraph_adj_iff] at hβS
  rcases hβS with ⟨⟨h2a_ne_β, h2a_sq⟩, ⟨h0_ne_β, h0_sq⟩, hb2_nadj⟩
  have hβ0 : β ≠ 0 := h0_ne_β.symm
  have hβsq : IsSquare β := by
    rw [zero_sub] at h0_sq
    simpa only [neg_one_mul, neg_neg] using hneg1.mul h0_sq
  have hnot_bad : ∀ x ∈ bad, β ≠ x := fun x hx heq ↦ hβBad (heq ▸ hx)
  have h2β_ne3 : 2 * β ≠ 3 := fun h ↦ hnot_bad h32 (by simp [bad])
    (eq_div_of_mul_eq h2ne (by rw [mul_comm, h]))
  have h2β_nem3 : 2 * β ≠ -3 := fun h ↦ hnot_bad hm32 (by simp [bad])
    (eq_div_of_mul_eq h2ne (by rw [mul_comm, h]))
  have hβR' : PaleyRPrime p β := ⟨hβ0, hβsq, h2β_ne3, h2β_nem3⟩
  have hα0 : 2 * a.1 - β ≠ 0 := sub_ne_zero.mpr h2a_ne_β
  have hα_ne3 : 2 * (2 * a.1 - β) ≠ 3 := fun h ↦ hnot_bad (2 * a.1 - h32) (by simp [bad]) (by
    have h3 : 2 * (2 * a.1 - β) = 2 * h32 := by
      rw [h]; simp only [h32, mul_div_cancel₀ _ h2ne]
    have heq : 2 * a.1 - β = h32 := mul_left_cancel₀ h2ne h3
    calc β = 2 * a.1 - (2 * a.1 - β) := by ring
      _ = 2 * a.1 - h32 := by rw [heq])
  have hα_nem3 : 2 * (2 * a.1 - β) ≠ -3 := fun h ↦ hnot_bad (2 * a.1 - hm32) (by simp [bad]) (by
    have h3 : 2 * (2 * a.1 - β) = 2 * hm32 := by
      rw [h]; simp only [hm32, mul_div_cancel₀ _ h2ne]
    have heq : 2 * a.1 - β = hm32 := mul_left_cancel₀ h2ne h3
    calc β = 2 * a.1 - (2 * a.1 - β) := by ring
      _ = 2 * a.1 - hm32 := by rw [heq])
  have hαR' : PaleyRPrime p (2 * a.1 - β) := ⟨hα0, h2a_sq, hα_ne3, hα_nem3⟩
  have hβ_ne_b2 : β ≠ b.1 / 2 := by
    intro heq
    have hsq_b2 : IsSquare (b.1 / 2) := heq ▸ hβsq
    have hq : quadraticChar (ZMod p) (b.1 / 2) = 1 :=
      (quadraticChar_one_iff_isSquare (div_ne_zero b.2.1 h2ne)).mpr hsq_b2
    have h2inv : quadraticChar (ZMod p) (2 : ZMod p)⁻¹ = -1 := by
      have hmul : quadraticChar (ZMod p) (2 : ZMod p) *
          quadraticChar (ZMod p) (2 : ZMod p)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ h2ne, map_one]
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr h2] at hmul
      linarith
    rw [div_eq_mul_inv, map_mul, (quadraticChar_one_iff_isSquare b.2.1).mpr b.2.2.1,
      h2inv] at hq
    norm_num at hq
  have hγ0 : 2 * β - b.1 ≠ 0 := fun h ↦
    hβ_ne_b2 (eq_div_of_mul_eq h2ne (by rw [mul_comm]; simpa using eq_add_of_sub_eq h))
  have hγ_nsq_div : ¬ IsSquare (b.1 / 2 - β) := fun hsq ↦
    hb2_nadj ⟨fun h ↦ hβ_ne_b2 h.symm, hsq⟩
  have hγ_sq : IsSquare (2 * β - b.1) := by
    have heq : 2 * β - b.1 = (-2) * (b.1 / 2 - β) := by
      calc 2 * β - b.1 = 2 * β - 2 * (b.1 / 2) := by rw [mul_div_cancel₀ b.1 h2ne]
        _ = (-2) * (b.1 / 2 - β) := by ring
    have hdiff_ne : b.1 / 2 - β ≠ 0 := sub_ne_zero.mpr hβ_ne_b2.symm
    rw [heq, ← quadraticChar_one_iff_isSquare (mul_ne_zero (neg_ne_zero.mpr h2ne) hdiff_ne),
      map_mul, show (-2 : ZMod p) = -1 * 2 by ring, map_mul,
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hneg1,
      quadraticChar_neg_one_iff_not_isSquare.mpr h2,
      quadraticChar_neg_one_iff_not_isSquare.mpr hγ_nsq_div]
    norm_num
  have hγ_ne3 : 2 * (2 * β - b.1) ≠ 3 := fun h ↦
    hnot_bad ((b.1 + h32) / 2) (by simp [bad]) (by
      have h4 : 2 * (2 * β) = 2 * (b.1 + h32) := by
        calc 2 * (2 * β) = 2 * (2 * β - b.1) + 2 * b.1 := by ring
          _ = 3 + 2 * b.1 := by rw [h]
          _ = 2 * (b.1 + h32) := by simp only [h32, mul_add, mul_div_cancel₀ _ h2ne]; ring
      exact eq_div_of_mul_eq h2ne (by rw [mul_comm]; exact mul_left_cancel₀ h2ne h4))
  have hγ_nem3 : 2 * (2 * β - b.1) ≠ -3 := fun h ↦
    hnot_bad ((b.1 + hm32) / 2) (by simp [bad]) (by
      have h4 : 2 * (2 * β) = 2 * (b.1 + hm32) := by
        calc 2 * (2 * β) = 2 * (2 * β - b.1) + 2 * b.1 := by ring
          _ = -3 + 2 * b.1 := by rw [h]
          _ = 2 * (b.1 + hm32) := by simp only [hm32, mul_add, mul_div_cancel₀ _ h2ne]; ring
      exact eq_div_of_mul_eq h2ne (by rw [mul_comm]; exact mul_left_cancel₀ h2ne h4))
  have hγR' : PaleyRPrime p (2 * β - b.1) := ⟨hγ0, hγ_sq, hγ_ne3, hγ_nem3⟩
  exact ⟨⟨β, hβR'⟩, paleyLP3Digraph_adj_of_typeI hp29 hαR',
    paleyLP3Digraph_adj_of_typeI hp29 hγR'⟩

/-- **Strong connectivity of `\eqref{eq:LP3}` for `77 ≤ p`**: for `4a ≠ b` there is a 2-step
path via `commonNeighborsDiff`, and for `4a = b` there is a 4-step path via a vertex
`c ∈ {-1, 1, 4} ⊆ R'` satisfying `4a ≠ c` and `4c ≠ b`. -/
theorem paleyLP3_isStronglyConnected_of_ge_77 {p : ℕ} [Fact p.Prime] (hp77 : 77 ≤ p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p)) :
    (paleyLP3Digraph (by omega : 29 ≤ p)).IsStronglyConnected := by
  have hp5 : 5 < p := by omega
  have hp29 : 29 ≤ p := by omega
  intro a b
  by_cases h4ab : 4 * a.1 ≠ b.1
  · obtain ⟨β, h1, h2'⟩ := two_step_of_ne_four_mul hp5 hp77 hneg1 h2 a b h4ab
    exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2')
  · push Not at h4ab
    let c1 : {x : ZMod p // PaleyRPrime p x} := ⟨1, paleyRPrime_one hp29⟩
    let cm1 : {x : ZMod p // PaleyRPrime p x} := ⟨-1, paleyRPrime_neg_one hp29 hneg1⟩
    let c4 : {x : ZMod p // PaleyRPrime p x} := ⟨4, paleyRPrime_four hp29⟩
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_prime_ge5 hp5
    have h3ne : (3 : ZMod p) ≠ 0 := by
      simpa using nat_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
    have h5ne : (5 : ZMod p) ≠ 0 := by
      simpa using nat_ne_zero_of_lt (p := p) 5 (by omega) (by omega)
    have h8ne : (8 : ZMod p) ≠ 0 := by
      simpa using nat_ne_zero_of_lt (p := p) 8 (by omega) (by omega)
    have h20ne : (20 : ZMod p) ≠ 0 := by
      simpa using nat_ne_zero_of_lt (p := p) 20 (by omega) (by omega)
    have h_choose : ∃ c : {x : ZMod p // PaleyRPrime p x}, 4 * a.1 ≠ c.1 ∧ 4 * c.1 ≠ b.1 := by
      by_cases hc1a : 4 * a.1 = c1.1
      · by_cases hcm1b : 4 * cm1.1 = b.1
        · refine ⟨c4, fun h ↦ ?_, fun h ↦ ?_⟩
          · have h14 : (1 : ZMod p) = 4 := hc1a.symm.trans h
            exact h3ne (by calc (3 : ZMod p) = 4 - 1 := by norm_num
              _ = 4 - 4 := by rw [← h14]
              _ = 0 := sub_self 4)
          · have heq : (4 : ZMod p) * 4 = 4 * (-1) := h.trans hcm1b.symm
            exact h20ne (by calc (20 : ZMod p) = (4 : ZMod p) * 4 - 4 * (-1) := by ring
              _ = 0 := by rw [heq, sub_self])
        · refine ⟨cm1, fun h ↦ ?_, hcm1b⟩
          have h1m1 : (1 : ZMod p) = -1 := hc1a.symm.trans h
          exact h2ne (by calc (2 : ZMod p) = 1 - (-1) := by norm_num
            _ = 1 - 1 := by rw [← h1m1]
            _ = 0 := sub_self 1)
      · by_cases hc1b : 4 * c1.1 = b.1
        · refine ⟨cm1, fun h ↦ ?_, fun h ↦ ?_⟩
          · have hb4 : b.1 = 4 := by simpa [c1] using hc1b.symm
            have h4a4 : 4 * a.1 = 4 := h4ab.trans hb4
            have h4am1 : 4 * a.1 = -1 := h
            have heq : (4 : ZMod p) = -1 := h4a4.symm.trans h4am1
            exact h5ne (by calc (5 : ZMod p) = (4 : ZMod p) - (-1) := by norm_num
              _ = (4 : ZMod p) - 4 := by rw [← heq]
              _ = 0 := sub_self _)
          · have heq : (4 : ZMod p) * 1 = 4 * (-1) := hc1b.trans h.symm
            exact h8ne (by calc (8 : ZMod p) = (4 : ZMod p) * 1 - 4 * (-1) := by norm_num
              _ = 0 := by rw [heq, sub_self])
        · exact ⟨c1, hc1a, hc1b⟩
    obtain ⟨c, hac, hcb⟩ := h_choose
    obtain ⟨β₁, h1, h2'⟩ := two_step_of_ne_four_mul hp5 hp77 hneg1 h2 a c hac
    obtain ⟨β₂, h3', h4'⟩ := two_step_of_ne_four_mul hp5 hp77 hneg1 h2 c b hcb
    exact ((Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2')).trans
      ((Relation.ReflTransGen.single h3').trans (Relation.ReflTransGen.single h4'))

private lemma head_reach_of_isChain {V : Type*} {r : V → V → Prop} :
    ∀ (l : List V) (hne : l ≠ []), l.IsChain r → ∀ x ∈ l, Relation.ReflTransGen r (l.head hne) x
  | [], hne, _, _, _ => (hne rfl).elim
  | a :: t, _, hc, x, hx => by
    simp only [List.head_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hxt
    · exact .refl
    · cases t with
      | nil => simp at hxt
      | cons b t' =>
        have hc' := List.isChain_cons_cons.mp hc
        exact (Relation.ReflTransGen.single hc'.1).trans
          (head_reach_of_isChain (b :: t') (List.cons_ne_nil _ _) hc'.2 x hxt)

private lemma reach_getLast_of_isChain {V : Type*} {r : V → V → Prop} :
    ∀ (l : List V) (hne : l ≠ []), l.IsChain r →
      ∀ x ∈ l, Relation.ReflTransGen r x (l.getLast hne)
  | [], hne, _ => (hne rfl).elim
  | [a], _, _ => fun x hx ↦ by
    simp only [List.mem_singleton] at hx
    subst hx
    exact .refl
  | _ :: b :: t, _, hc => fun x hx ↦ by
    have hc' := List.isChain_cons_cons.mp hc
    have ih := reach_getLast_of_isChain (b :: t) (List.cons_ne_nil _ _) hc'.2
    simp only [List.getLast_cons (List.cons_ne_nil b t)]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · exact (Relation.ReflTransGen.single hc'.1).trans (ih b (by simp))
    · exact ih x (List.mem_cons.mpr hxt)

private lemma stronglyConnected_of_closed_walk {V : Type*} (D : Digraph V) (w : List V)
    (hne : w ≠ []) (hclosed : w.head hne = w.getLast hne) (hchain : w.IsChain D.Adj)
    (hcover : ∀ v : V, v ∈ w) : D.IsStronglyConnected := by
  intro u v
  have h1 := reach_getLast_of_isChain w hne hchain u (hcover u)
  have h2 := head_reach_of_isChain w hne hchain v (hcover v)
  rw [← hclosed] at h1
  exact h1.trans h2

private def certNodeOk (p : ℕ) (e : ZMod p × ZMod p × Bool × ZMod p) : Bool :=
  (e.2.1 * e.2.1 == e.1) && (e.1 != 0) && (2 * e.1 != 3) && (2 * e.1 != -3)

private def certEdgeOk (p : ℕ) (e₁ e₂ : ZMod p × ZMod p × Bool × ZMod p) : Bool :=
  let c := if e₁.2.2.1 then 3 - e₂.1 else 2 * e₁.1 - e₂.1
  ((!e₁.2.2.1) || (e₁.1 == 1)) && (e₁.2.2.2 * e₁.2.2.2 == c) && (c != 0) && (2 * c != 3) &&
    (2 * c != -3)

private lemma paleyRPrime_of_certNodeOk {p : ℕ} {e : ZMod p × ZMod p × Bool × ZMod p}
    (h : certNodeOk p e = true) : PaleyRPrime p e.1 := by
  simp only [certNodeOk, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hsq, h0⟩, h3⟩, hm3⟩
  exact ⟨h0, ⟨e.2.1, hsq.symm⟩, h3, hm3⟩

private lemma adj_of_certEdgeOk {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    {e₁ e₂ : ZMod p × ZMod p × Bool × ZMod p} (h1 : PaleyRPrime p e₁.1)
    (h2 : PaleyRPrime p e₂.1) (he : certEdgeOk p e₁ e₂ = true) :
    (paleyLP3Digraph hp29).Adj ⟨e₁.1, h1⟩ ⟨e₂.1, h2⟩ := by
  simp only [certEdgeOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, ne_eq] at he
  rcases he with ⟨⟨⟨⟨hb, hsq⟩, hc0⟩, hc3⟩, hcm3⟩
  cases hb_val : e₁.2.2.1
  · simp only [hb_val, Bool.false_eq_true] at hsq hc0 hc3 hcm3
    exact paleyLP3Digraph_adj_of_typeI hp29 ⟨hc0, ⟨e₁.2.2.2, hsq.symm⟩, hc3, hcm3⟩
  · simp only [hb_val, ↓reduceIte, Bool.true_eq_false, false_or] at hb hsq hc0 hc3 hcm3
    exact paleyLP3Digraph_adj_of_typeII hp29 hb ⟨hc0, ⟨e₁.2.2.2, hsq.symm⟩, hc3, hcm3⟩

private lemma strongConn_of_cert {p : ℕ} [Fact p.Prime] (hp29 : 29 ≤ p)
    (cert : List (ZMod p × ZMod p × Bool × ZMod p)) (hne : cert ≠ [])
    (hhead : (cert.head hne).1 = (cert.getLast hne).1)
    (hnodes : cert.all (certNodeOk p) = true)
    (hedges : cert.IsChain (fun e₁ e₂ ↦ certEdgeOk p e₁ e₂ = true))
    (hcover : ∀ r : ZMod p,
      r * r = 0 ∨ 2 * (r * r) = 3 ∨ 2 * (r * r) = -3 ∨ (r * r) ∈ cert.map Prod.fst) :
    (paleyLP3Digraph hp29).IsStronglyConnected := by
  classical
  let toVar : (ZMod p × ZMod p × Bool × ZMod p) → {x : ZMod p // PaleyRPrime p x} := fun e ↦
    if h : PaleyRPrime p e.1 then ⟨e.1, h⟩ else ⟨1, paleyRPrime_one hp29⟩
  have htoVar_val : ∀ e ∈ cert, (toVar e).1 = e.1 := fun e he ↦ by
    have hr := paleyRPrime_of_certNodeOk (List.all_eq_true.mp hnodes e he)
    dsimp only [toVar]
    split_ifs
    rfl
  let w : List {x : ZMod p // PaleyRPrime p x} := cert.map toVar
  have hw_ne : w ≠ [] := by simp [w, hne]
  have hw_closed : w.head hw_ne = w.getLast hw_ne := by
    apply Subtype.ext
    rw [List.head_map, List.getLast_map, htoVar_val _ (List.head_mem hne),
      htoVar_val _ (List.getLast_mem hne)]
    exact hhead
  have hw_chain : w.IsChain (paleyLP3Digraph hp29).Adj := by
    have aux : ∀ (l : List (ZMod p × ZMod p × Bool × ZMod p)),
        (∀ e ∈ l, certNodeOk p e = true) →
        l.IsChain (fun e₁ e₂ ↦ certEdgeOk p e₁ e₂ = true) →
        (l.map toVar).IsChain (paleyLP3Digraph hp29).Adj := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hl hc
        cases t with
        | nil => simp
        | cons b t' =>
          have hc' := List.isChain_cons_cons.mp hc
          have ha_r := paleyRPrime_of_certNodeOk (hl a (by simp))
          have hb_r := paleyRPrime_of_certNodeOk (hl b (by simp))
          have hta : toVar a = ⟨a.1, ha_r⟩ := by dsimp only [toVar]; split_ifs; rfl
          have htb : toVar b = ⟨b.1, hb_r⟩ := by dsimp only [toVar]; split_ifs; rfl
          rw [List.map_cons, List.map_cons, hta, htb]
          refine List.isChain_cons_cons.mpr ⟨adj_of_certEdgeOk hp29 ha_r hb_r hc'.1, ?_⟩
          have htail := ih (fun e he ↦ hl e (List.mem_cons_of_mem a he)) hc'.2
          rwa [List.map_cons, htb] at htail
    exact aux cert (List.all_eq_true.mp hnodes) hedges
  have hw_cover : ∀ v : {x : ZMod p // PaleyRPrime p x}, v ∈ w := by
    intro ⟨x, hx0, hxsq, hx3, hxm3⟩
    rw [isSquare_iff_exists_sq] at hxsq
    obtain ⟨r, rfl⟩ := hxsq
    have hcov := hcover r
    have hmem : r * r ∈ cert.map Prod.fst :=
      (((hcov.resolve_left (by simpa [sq] using hx0)).resolve_left
        (by simpa [sq] using hx3)).resolve_left (by simpa [sq] using hxm3))
    obtain ⟨e, he_cert, he_eq⟩ := List.mem_map.mp hmem
    refine List.mem_map.mpr ⟨e, he_cert, Subtype.ext ?_⟩
    rw [htoVar_val e he_cert]
    simpa [sq] using he_eq
  exact stronglyConnected_of_closed_walk (paleyLP3Digraph hp29) w hw_ne hw_closed hw_chain hw_cover

private def cert29 : List (ZMod 29 × ZMod 29 × Bool × ZMod 29) :=
  [ (1, 28, true, 17), (4, 27, false, 28), (7, 23, false, 26), (5, 18, false, 27),
    (6, 21, false, 23), (5, 18, false, 28), (9, 26, false, 24), (22, 15, false, 16),
    (20, 22, false, 27), (7, 23, false, 22), (23, 20, false, 15), (24, 16, false, 20),
    (25, 24, false, 15), (28, 17, false, 20), (4, 27, false, 23), (1, 28, false, 1) ]

private def cert53 : List (ZMod 53 × ZMod 53 × Bool × ZMod 53) :=
  [ (1, 52, true, 30), (4, 51, false, 31), (1, 52, false, 46), (6, 35, false, 45),
    (1, 52, true, 46), (7, 31, false, 38), (1, 52, true, 43), (9, 50, false, 32),
    (1, 52, true, 29), (10, 40, false, 50), (11, 45, false, 50), (13, 38, false, 45),
    (15, 42, false, 33), (1, 52, true, 27), (16, 49, false, 42), (17, 32, false, 40),
    (24, 36, false, 28), (6, 35, false, 47), (29, 33, false, 30), (6, 35, false, 33),
    (36, 47, false, 42), (4, 51, false, 36), (37, 39, false, 47), (38, 41, false, 47),
    (40, 27, false, 41), (42, 28, false, 36), (7, 31, false, 36), (43, 34, false, 28),
    (44, 37, false, 28), (46, 29, false, 41), (1, 52, true, 50), (47, 43, false, 27),
    (1, 52, true, 31), (49, 46, false, 29), (52, 30, false, 43), (4, 51, false, 31),
    (1, 52, false, 1) ]

/-- Strong connectivity of `\eqref{eq:LP3}` for `p = 29` via an explicit 15-step spanning closed
walk in `paleyLP3Digraph`. -/
theorem paleyLP3_isStronglyConnected_29 :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    (paleyLP3Digraph (p := 29) (by decide : 29 ≤ 29)).IsStronglyConnected := by
  intro _
  have hcover : ∀ r : ZMod 29,
      r * r = 0 ∨ 2 * (r * r) = 3 ∨ 2 * (r * r) = -3 ∨ (r * r) ∈ cert29.map Prod.fst := by
    decide
  exact strongConn_of_cert (by decide : 29 ≤ 29) cert29 (by decide) (by decide)
    (by decide) (by decide) hcover

/-- Strong connectivity of `\eqref{eq:LP3}` for `p = 53` via an explicit 36-step spanning closed
walk in `paleyLP3Digraph`. -/
theorem paleyLP3_isStronglyConnected_53 :
    have : Fact (Nat.Prime 53) := ⟨by decide⟩
    (paleyLP3Digraph (p := 53) (by decide : 29 ≤ 53)).IsStronglyConnected := by
  intro _
  have hcover : ∀ r : ZMod 53,
      r * r = 0 ∨ 2 * (r * r) = 3 ∨ 2 * (r * r) = -3 ∨ (r * r) ∈ cert53.map Prod.fst := by
    decide
  exact strongConn_of_cert (by decide : 29 ≤ 53) cert53 (by decide) (by decide)
    (by decide) (by decide) hcover

/-- Unconditional strong connectivity of `\eqref{eq:LP3}` (``) for all
primes `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`. -/
theorem paleyLP3_isStronglyConnected {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    (paleyLP3Digraph (paleyPrime_ge_29 hp5 hneg1 h2 h3)).IsStronglyConnected := by
  by_cases hp77 : 77 ≤ p
  · exact paleyLP3_isStronglyConnected_of_ge_77 hp77 hneg1 h2
  · have hmod : p % 24 = 5 := (paleyPrime_mod_24_eq_5_iff hp5).mp ⟨hneg1, h2, h3⟩
    have hp29 : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
    rcases (by omega : p = 29 ∨ p = 53 ∨ p = 77) with rfl | rfl | rfl
    · exact paleyLP3_isStronglyConnected_29
    · exact paleyLP3_isStronglyConnected_53
    · exfalso
      have hp_prime : Nat.Prime 77 := Fact.out
      exact absurd hp_prime (by decide)

end StrongConnectivity

end Papers.arxiv_2104_08770
