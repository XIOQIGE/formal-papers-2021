module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Larson, "Connectedness of graphs
   arising from the dual Steenrod algebra", arXiv:2106.03729, https://arxiv.org/abs/2106.03729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CharacteristicClass.MilnorHopf
public import PaperLib.Combinatorics.Digraph.Unilateral

import Mathlib.Data.Nat.Bitwise

/-!
# Wood's Graph and Digraph Construction on Finite Quotients of the Dual Steenrod Algebra

For every integer $n \ge 0$, R. M. W. Wood associates to each Milnor basis monomial
$x = \xi_1^{r_1} \xi_2^{r_2} \cdots \xi_{n+1}^{r_{n+1}}$ in the truncated mod-$2$ dual Steenrod
quotient $\mathcal{A}_*(n) = \mathcal{A}_* / I(n)$ a finite simple graph on the $(n + 2)$-element
power-of-two vertex set $\{2^0, 2^1, \dots, 2^{n+1}\}$, together with C. Yearwood's canonical
orientation directing every edge toward the larger power of $2$. This module formalizes the vertex
carrier, dyadic exponent expansions, Wood's undirected and directed graphs, edge-counting identities
via binary digit sums, single-edge monomials $\xi_i^{2^j}$, the top class $\Delta$, bijectivity onto
all simple graphs on $\{2^0, \dots, 2^{n+1}\}$, carry-free disjoint-edge products, dyadic
divisibility, Yearwood's truncated graph algebra isomorphism, and the concrete examples of Section 2
of `arXiv:2106.03729v1`.

## Main declarations

- `Papers.«arxiv-2106.03729».woodVertexFinset`, `WoodVertex`, `woodVert`,
  `woodVertOrderIso`, `woodVertIdx`
- `Papers.«arxiv-2106.03729».dyadicCoeff`, `exp_val_eq_sum_dyadicCoeff`,
  `exp_val_eq_sum_dyadicCoeff_range`, `truncMonomial_eq_prod_dyadicCoeff`,
  `digits_two_sum_eq_count_one`, `digits_two_sum_exp_eq_sum_dyadicCoeff`
- `Papers.«arxiv-2106.03729».woodGraph`, `woodDigraph`, `isOrientationOf_woodDigraph`,
  `toSimpleGraphInclusive_woodDigraph`, `isAcyclic_woodDigraph`,
  `not_isStronglyConnected_woodDigraph`, `arcCount_woodDigraph`, `card_edgeFinset_woodGraph`
- `Papers.«arxiv-2106.03729».edgeExp`, `truncMonomial_edgeExp`, `woodGraph_edgeExp`,
  `woodDigraph_edgeExp`, `topExp`, `topClass`, `IsWoodMonomial`, `woodExpEquivGraph`,
  `woodMonomialEquivGraph`
- `Papers.«arxiv-2106.03729».truncMonomial_mul_eq_ite`,
  `exists_truncMonomial_mul_of_disjoint_woodGraph`,
  `exists_truncMonomial_prod_of_pairwiseDisjoint_woodGraph`, `IsDyadicFactor`,
  `truncMonomial_dvd_iff`, `woodShiftGraph`, `woodCarryMul`, `WoodGraphAlgebra`,
  `truncLinearEquivGraphFinsupp`, `woodGraphAlgebraEquiv`
- `Papers.«arxiv-2106.03729».exEdge2a`, `exEdge2b`, `exMult2a`, `exMult2b`,
  `topClass_three_and_card_edges`

## Source correspondence

- `main.tex` (`arXiv:2106.03729v1`, Sections 1–2 and Equation (8)):
  - `\label{Eqn:Dyadic}`: `dyadicCoeff`, `exp_val_eq_sum_dyadicCoeff`,
    `exp_val_eq_sum_dyadicCoeff_range`, `digits_two_sum_eq_count_one`,
    `digits_two_sum_exp_eq_sum_dyadicCoeff`.
  - `\label{Eqn:Xfactor}`: `truncMonomial_eq_prod_dyadicCoeff`.
  - `\label{Subsec:WoodConstr}`: `woodVertexFinset`, `WoodVertex`, `woodVert`, `woodVertOrderIso`,
    `woodVertIdx`, `woodGraph`, `woodDigraph`, `isOrientationOf_woodDigraph`,
    `isAcyclic_woodDigraph`, `arcCount_woodDigraph`, `card_edgeFinset_woodGraph`, `edgeExp`,
    `topExp`, `topClass`, `IsWoodMonomial`, `woodExpEquivGraph`, `woodMonomialEquivGraph`,
    `truncMonomial_mul_eq_ite`, `exists_truncMonomial_mul_of_disjoint_woodGraph`, `IsDyadicFactor`.
  - Remark 2.1 (Yearwood's truncated graph algebra): `woodShiftGraph`, `woodCarryMul`,
    `woodCarryMul_woodGraph`, `WoodGraphAlgebra`, `truncLinearEquivGraphFinsupp`,
    `woodGraphAlgebraEquiv`.
  - Remark 2.2 (impossibility of strong connectivity): `not_isStronglyConnected_woodDigraph`.
  - `\label{Ex:Edges}`, `\label{Ex:MultEdges}`, `\label{Ex:Extremes}`: `exEdge2a`, `exEdge2b`,
    `exMult2a`, `exMult2b`, `woodGraph_zero`, `woodGraph_topExp`, `topClass_three_and_card_edges`.
-/

public section

namespace Papers.arxiv_2106_03729

open PaperLib.AlgebraicTopology.SteenrodHomology
open Finset

/-! ### 1. Binary Digit Helpers -/

section BinaryHelpers

private def ofBitFun (K : ℕ) (f : ℕ → Bool) : ℕ := ∑ q ∈ Finset.range K, (f q).toNat * 2 ^ q
private lemma ofBitFun_succ (k : ℕ) (f : ℕ → Bool) :
    ofBitFun (k + 1) f = Nat.bit (f 0) (ofBitFun k fun i ↦ f (i + 1)) := by
  rw [ofBitFun, Finset.sum_range_succ']
  have hmul : (∑ i ∈ Finset.range k, (f (i + 1)).toNat * 2 ^ (i + 1)) =
      2 * ofBitFun k (fun i ↦ f (i + 1)) := by
    rw [ofBitFun, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, pow_zero, mul_one]; cases f 0 <;> simp [Nat.bit]
private lemma ofBitFun_lt_two_pow (K : ℕ) (f : ℕ → Bool) : ofBitFun K f < 2 ^ K := by
  induction K generalizing f with
  | zero => simp [ofBitFun]
  | succ k ih =>
    rw [ofBitFun_succ, pow_succ]; have hlt := ih (fun i ↦ f (i + 1))
    cases f 0 <;> simp [Nat.bit] <;> omega
private lemma testBit_ofBitFun (K : ℕ) (f : ℕ → Bool) (q : ℕ) :
    (ofBitFun K f).testBit q = (decide (q < K) && f q) := by
  induction K generalizing f q with
  | zero => simp [ofBitFun]
  | succ k ih =>
    rw [ofBitFun_succ]; cases q with
    | zero => simp
    | succ q => rw [Nat.testBit_bit_succ, ih]; simp
private lemma eq_ofBitFun_of_lt_two_pow {K m : ℕ} (hm : m < 2 ^ K) : m = ofBitFun K m.testBit := by
  refine Nat.eq_of_testBit_eq fun q ↦ ?_
  rw [testBit_ofBitFun]; rcases lt_or_ge q K with hlt | hge
  · simp [hlt]
  · simp [Nat.not_lt.mpr hge,
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge))]
private lemma eq_of_testBit_lt_two_pow {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K)
    (h : ∀ q < K, a.testBit q = b.testBit q) : a = b := by
  rw [eq_ofBitFun_of_lt_two_pow ha, eq_ofBitFun_of_lt_two_pow hb]
  exact Finset.sum_congr rfl fun q hq ↦ by rw [h q (Finset.mem_range.mp hq)]
private lemma digits_two_sum_eq_sum_testBit {K m : ℕ} (hm : m < 2 ^ K) :
    (Nat.digits 2 m).sum = ∑ q ∈ Finset.range K, (m.testBit q).toNat := by
  induction K generalizing m with
  | zero => have hm0 : m = 0 := by omega
            subst hm0; simp
  | succ k ih =>
    rw [Finset.sum_range_succ']; by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) hm0, List.sum_cons]
      have hdiv : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
      rw [ih hdiv, add_comm]; congr 1
      · exact Finset.sum_congr rfl fun q _ ↦ by rw [Nat.testBit_add_one]
      · rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
private lemma add_eq_xor_add_two_mul_and (a : ℕ) : ∀ b : ℕ, a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.binaryRec with
  | zero => simp
  | bit ba a iha =>
    intro b; induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b _ =>
      rw [Nat.xor_bit, Nat.land_bit]; have h := iha b; cases ba <;> cases bb <;> simp <;> omega

end BinaryHelpers

/-! ### 2. Vertex Carrier $\{2^0, 2^1, \dots, 2^{n+1}\}$ -/

/-- The finite set $\{2^0, 2^1, \dots, 2^{n+1}\} \subset \mathbb{N}$ of $n + 2$ power-of-two
vertices underlying Wood's graph construction for $\mathcal{A}_*(n)$. -/
def woodVertexFinset (n : ℕ) : Finset ℕ := (Finset.range (n + 2)).image (2 ^ ·)
lemma woodVertexFinset_def (n : ℕ) : woodVertexFinset n = (Finset.range (n + 2)).image (2 ^ ·) := by
  rfl
@[simp, grind =] theorem mem_woodVertexFinset_iff {n m : ℕ} :
    m ∈ woodVertexFinset n ↔ ∃ j < n + 2, 2 ^ j = m := by simp [woodVertexFinset_def]
@[simp] theorem card_woodVertexFinset (n : ℕ) : #(woodVertexFinset n) = n + 2 := by
  rw [woodVertexFinset_def, Finset.card_image_of_injective _ (Nat.pow_right_injective (by decide)),
    Finset.card_range]

/-- The finite ordered vertex type $\{2^0, 2^1, \dots, 2^{n+1}\}$ of Wood's graphs in
$\mathcal{A}_*(n)$. -/
abbrev WoodVertex (n : ℕ) : Type := ↥(woodVertexFinset n)
/-- `WoodVertex n` has cardinality $n + 2$. -/
theorem card_woodVertex (n : ℕ) : Fintype.card (WoodVertex n) = n + 2 := by
  rw [Fintype.card_coe, card_woodVertexFinset]
/-- Every vertex carrier `WoodVertex n` has at least two distinct vertices ($1$ and $2$). -/
scoped instance instNontrivialWoodVertex (n : ℕ) : Nontrivial (WoodVertex n) :=
  ⟨⟨1, mem_woodVertexFinset_iff.mpr ⟨0, by omega, rfl⟩⟩,
    ⟨2, mem_woodVertexFinset_iff.mpr ⟨1, by omega, rfl⟩⟩,
    fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩

/-- The $j$-th vertex $2^j \in \mathrm{WoodVertex}(n)$ for $j \in \{0, \dots, n + 1\}$. -/
def woodVert (n : ℕ) (j : Fin (n + 2)) : WoodVertex n :=
  ⟨2 ^ j.val, mem_woodVertexFinset_iff.mpr ⟨j.val, j.isLt, rfl⟩⟩
lemma woodVert_def (n : ℕ) (j : Fin (n + 2)) :
    woodVert n j = ⟨2 ^ j.val, mem_woodVertexFinset_iff.mpr ⟨j.val, j.isLt, rfl⟩⟩ := by rfl
@[simp, grind =] theorem woodVert_val (n : ℕ) (j : Fin (n + 2)) : (woodVert n j).val = 2 ^ j.val :=
  by rfl
/-- The vertex parameterization $j \mapsto 2^j$ is injective. -/
theorem woodVert_injective (n : ℕ) : Function.Injective (woodVert n) := fun _ _ h ↦
  Fin.ext (Nat.pow_right_injective (by decide) (congrArg Subtype.val h))
@[simp] theorem woodVert_inj {n : ℕ} {j k : Fin (n + 2)} : woodVert n j = woodVert n k ↔ j = k :=
  (woodVert_injective n).eq_iff
@[simp] theorem woodVert_lt_woodVert_iff {n : ℕ} {j k : Fin (n + 2)} :
    woodVert n j < woodVert n k ↔ j < k := Nat.pow_lt_pow_iff_right (by decide)
@[simp] theorem woodVert_le_woodVert_iff {n : ℕ} {j k : Fin (n + 2)} :
    woodVert n j ≤ woodVert n k ↔ j ≤ k := Nat.pow_le_pow_iff_right (by decide)

private lemma log_two_woodVertex_lt {n : ℕ} (v : WoodVertex n) : Nat.log 2 v.val < n + 2 := by
  obtain ⟨j, hj, hv⟩ := mem_woodVertexFinset_iff.mp v.prop; rwa [← hv, Nat.log_pow (by decide)]
private lemma two_pow_log_two_woodVertex {n : ℕ} (v : WoodVertex n) :
    2 ^ Nat.log 2 v.val = v.val := by
  obtain ⟨j, _, hv⟩ := mem_woodVertexFinset_iff.mp v.prop; rw [← hv, Nat.log_pow (by decide)]

/-- Order isomorphism $\{0, \dots, n + 1\} \simeq_o \{2^0, \dots, 2^{n+1}\}$ given by
$j \mapsto 2^j$ with inverse $v \mapsto \log_2(v)$. -/
def woodVertOrderIso (n : ℕ) : Fin (n + 2) ≃o WoodVertex n where
  toFun := woodVert n
  invFun v := ⟨Nat.log 2 v.val, log_two_woodVertex_lt v⟩
  left_inv j := Fin.ext (Nat.log_pow (by decide : 1 < 2) j.val)
  right_inv v := Subtype.ext (two_pow_log_two_woodVertex v)
  map_rel_iff' := woodVert_le_woodVert_iff
@[simp] theorem woodVertOrderIso_apply (n : ℕ) (j : Fin (n + 2)) :
    woodVertOrderIso n j = woodVert n j := by rfl

/-- Exponent index $\mathrm{idx}(2^j) = j \in \mathrm{Fin}(n + 2)$ of a vertex
$v \in \mathrm{WoodVertex}(n)$. -/
def woodVertIdx {n : ℕ} (v : WoodVertex n) : Fin (n + 2) := (woodVertOrderIso n).symm v
lemma woodVertIdx_def {n : ℕ} (v : WoodVertex n) :
    woodVertIdx v = (woodVertOrderIso n).symm v := by rfl
@[simp] theorem woodVertIdx_woodVert (n : ℕ) (j : Fin (n + 2)) :
    woodVertIdx (woodVert n j) = j := by
  rw [woodVertIdx_def, ← woodVertOrderIso_apply]; exact (woodVertOrderIso n).symm_apply_apply j
@[simp] theorem woodVert_woodVertIdx {n : ℕ} (v : WoodVertex n) :
    woodVert n (woodVertIdx v) = v := by
  rw [← woodVertOrderIso_apply, woodVertIdx_def]; exact (woodVertOrderIso n).apply_symm_apply v
@[simp] theorem two_pow_woodVertIdx {n : ℕ} (v : WoodVertex n) :
    2 ^ (woodVertIdx v).val = v.val := by rw [← woodVert_val, woodVert_woodVertIdx]
/-- `woodVertIdx` is injective. -/
theorem woodVertIdx_injective (n : ℕ) : Function.Injective (woodVertIdx (n := n)) := fun u v h ↦ by
  rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v, h]
@[simp] theorem woodVertIdx_inj {n : ℕ} {u v : WoodVertex n} :
    woodVertIdx u = woodVertIdx v ↔ u = v := (woodVertIdx_injective n).eq_iff
@[simp] theorem woodVertIdx_lt_iff {n : ℕ} {u v : WoodVertex n} :
    woodVertIdx u < woodVertIdx v ↔ u < v := by
  rw [woodVertIdx_def, woodVertIdx_def]; exact (woodVertOrderIso n).symm.lt_iff_lt
@[simp] theorem woodVertIdx_le_iff {n : ℕ} {u v : WoodVertex n} :
    woodVertIdx u ≤ woodVertIdx v ↔ u ≤ v := by
  rw [woodVertIdx_def, woodVertIdx_def]; exact (woodVertOrderIso n).symm.le_iff_le

/-! ### 3. Dyadic Expansion Coefficients and Binary Digit Sums -/

/-- Dyadic expansion coefficient $a_{p, q} \in \{0, 1\}$ of $r \in E(n)$: for $0 \le q < p \le
n + 1$, $a_{p, q}$ is the coefficient of $2^q$ in the binary expansion of $r_{p - q}$, and $0$
otherwise. -/
def dyadicCoeff {n : ℕ} (r : TruncatedExp n) (p q : ℕ) : ℕ :=
  if h : q < p ∧ p ≤ n + 1 then ((r ⟨p - q - 1, by omega⟩).val.testBit q).toNat else 0
lemma dyadicCoeff_def {n : ℕ} (r : TruncatedExp n) (p q : ℕ) :
    dyadicCoeff r p q =
      if h : q < p ∧ p ≤ n + 1 then ((r ⟨p - q - 1, by omega⟩).val.testBit q).toNat else 0 := by rfl

section DyadicCoeffAPI
variable {n : ℕ} {r : TruncatedExp n} {p q : ℕ}

/-- Evaluation of `dyadicCoeff r p q` inside the valid range $q < p \le n + 1$. -/
theorem dyadicCoeff_of_lt (hpq : q < p) (hp : p ≤ n + 1) :
    dyadicCoeff r p q = ((r ⟨p - q - 1, by omega⟩).val.testBit q).toNat := by
  rw [dyadicCoeff_def, dite_eq_left ⟨hpq, hp⟩]
/-- `dyadicCoeff r p q` vanishes on and below the diagonal ($p \le q$). -/
theorem dyadicCoeff_eq_zero_of_le (h : p ≤ q) : dyadicCoeff r p q = 0 := by
  rw [dyadicCoeff_def, dite_eq_right fun h' ↦ (not_lt_of_ge h) h'.1]
/-- `dyadicCoeff r p q` vanishes above the truncation threshold ($n + 1 < p$). -/
theorem dyadicCoeff_eq_zero_of_gt (h : n + 1 < p) : dyadicCoeff r p q = 0 := by
  rw [dyadicCoeff_def, dite_eq_right fun h' ↦ (not_lt_of_ge h'.2) h]
/-- Every dyadic coefficient `dyadicCoeff r p q` is either $0$ or $1$. -/
theorem dyadicCoeff_zero_or_one (r : TruncatedExp n) (p q : ℕ) :
    dyadicCoeff r p q = 0 ∨ dyadicCoeff r p q = 1 := by
  rw [dyadicCoeff_def]; split_ifs with h
  · cases (r ⟨p - q - 1, by omega⟩).val.testBit q <;> simp
  · exact .inl rfl
/-- Every dyadic coefficient `dyadicCoeff r p q` is bounded above by $1$. -/
theorem dyadicCoeff_le_one (r : TruncatedExp n) (p q : ℕ) : dyadicCoeff r p q ≤ 1 := by
  rcases dyadicCoeff_zero_or_one r p q with h | h <;> omega
/-- For $q < p \le n + 1$, `dyadicCoeff r p q = 1` holds iff bit $q$ of $r_{p - q}$ is `true`. -/
theorem dyadicCoeff_eq_one_iff (hpq : q < p) (hp : p ≤ n + 1) :
    dyadicCoeff r p q = 1 ↔ (r ⟨p - q - 1, by omega⟩).val.testBit q = true := by
  rw [dyadicCoeff_of_lt hpq hp]; cases (r ⟨p - q - 1, by omega⟩).val.testBit q <;> simp
/-- For $q < p \le n + 1$, `dyadicCoeff r p q = 0` holds iff bit $q$ of $r_{p - q}$ is `false`. -/
theorem dyadicCoeff_eq_zero_iff_of_lt (hpq : q < p) (hp : p ≤ n + 1) :
    dyadicCoeff r p q = 0 ↔ (r ⟨p - q - 1, by omega⟩).val.testBit q = false := by
  rw [dyadicCoeff_of_lt hpq hp]; cases (r ⟨p - q - 1, by omega⟩).val.testBit q <;> simp
@[simp] theorem dyadicCoeff_zero (p q : ℕ) : dyadicCoeff (0 : TruncatedExp n) p q = 0 := by
  rw [dyadicCoeff_def]; split_ifs <;> simp

end DyadicCoeffAPI

/-- Ascending dyadic expansion of each exponent $(r_i)_{0 \le i \le n}$:
$r_{i+1} = \sum_{q=0}^{n - i} a_{q + i + 1, q} 2^q$. -/
theorem exp_val_eq_sum_dyadicCoeff_range {n : ℕ} (r : TruncatedExp n) (i : Fin (n + 1)) :
    (r i).val = ∑ q ∈ Finset.range (n + 1 - i.val), dyadicCoeff r (q + i.val + 1) q * 2 ^ q := by
  conv_lhs => rw [eq_ofBitFun_of_lt_two_pow (r i).isLt]
  rw [ofBitFun]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range] at hq; rw [dyadicCoeff_of_lt (by omega) (by omega)]
  have hidx : (⟨q + i.val + 1 - q - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
  rw [hidx]

/-- Descending dyadic expansion of each exponent $(r_i)_{0 \le i \le n}$:
$r_{i+1} = \sum_{m=0}^{n - i} a_{n + 1 - m, n - i - m} 2^{n - i - m}$. -/
theorem exp_val_eq_sum_dyadicCoeff {n : ℕ} (r : TruncatedExp n) (i : Fin (n + 1)) :
    (r i).val =
      ∑ m ∈ Finset.range (n + 1 - i.val),
        dyadicCoeff r (n + 1 - m) (n + 1 - (i.val + 1) - m) * 2 ^ (n + 1 - (i.val + 1) - m) := by
  rw [exp_val_eq_sum_dyadicCoeff_range r i, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [show n + 1 - i.val - 1 - m + i.val + 1 = n + 1 - m by omega,
    show n + 1 - i.val - 1 - m = n + 1 - (i.val + 1) - m by omega]

/-- Complete Frobenius-factorization of a truncated Milnor monomial into powers $\xi_i^{2^q}$
governed by `dyadicCoeff`. -/
theorem truncMonomial_eq_prod_dyadicCoeff {n : ℕ} (r : TruncatedExp n) :
    truncMonomial n r =
      ∏ i : Fin (n + 1), ∏ m ∈ Finset.range (n + 1 - i.val),
        xiTrunc n (i.val + 1) ^
          (dyadicCoeff r (n + 1 - m) (n + 1 - (i.val + 1) - m) *
            2 ^ (n + 1 - (i.val + 1) - m)) := by
  rw [truncMonomial_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Finset.prod_pow_eq_pow_sum, ← exp_val_eq_sum_dyadicCoeff r i]

/-- For every natural number $m$, the sum of its base-$2$ digits equals `(Nat.digits 2 m).count 1`.
-/
theorem digits_two_sum_eq_count_one (m : ℕ) :
    (Nat.digits 2 m).sum = (Nat.digits 2 m).count 1 := by
  have hbound : ∀ d ∈ Nat.digits 2 m, d < 2 := fun _ hd ↦ Nat.digits_lt_base' hd
  generalize Nat.digits 2 m = l at hbound
  induction l with
  | nil => rfl
  | cons d tl ih =>
    have hd : d < 2 := hbound d List.mem_cons_self
    rw [List.sum_cons, ih fun x hx ↦ hbound x (List.mem_cons_of_mem d hx), List.count_cons]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [add_comm]

/-- The binary digit sum $\alpha(r_{i+1})$ equals the sum of the dyadic coefficients along the
$(i + 1)$-th superdiagonal. -/
theorem digits_two_sum_exp_eq_sum_dyadicCoeff {n : ℕ} (r : TruncatedExp n) (i : Fin (n + 1)) :
    (Nat.digits 2 (r i).val).sum =
      ∑ q ∈ Finset.range (n + 1 - i.val), dyadicCoeff r (q + i.val + 1) q := by
  rw [digits_two_sum_eq_sum_testBit (r i).isLt]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range] at hq; rw [dyadicCoeff_of_lt (by omega) (by omega)]
  have hidx : (⟨q + i.val + 1 - q - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
  rw [hidx]

/-! ### 4. Wood's Graph `woodGraph` and Directed Graph `woodDigraph` -/

/-- Wood's simple graph on $\{2^0, 2^1, \dots, 2^{n+1}\}$ associated to $r \in E(n)$: distinct
vertices $2^j$ and $2^k$ are adjacent when $a_{\max(j, k), \min(j, k)} = 1$. -/
def woodGraph {n : ℕ} (r : TruncatedExp n) : SimpleGraph (WoodVertex n) where
  Adj u v :=
    u ≠ v ∧ dyadicCoeff r (max (woodVertIdx u).val (woodVertIdx v).val)
      (min (woodVertIdx u).val (woodVertIdx v).val) = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
lemma woodGraph_def {n : ℕ} (r : TruncatedExp n) :
    woodGraph r =
      { Adj := fun u v ↦
          u ≠ v ∧ dyadicCoeff r (max (woodVertIdx u).val (woodVertIdx v).val)
            (min (woodVertIdx u).val (woodVertIdx v).val) = 1
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
/-- Decidable adjacency instance for `woodGraph r`. -/
instance instDecidableRelWoodGraphAdj {n : ℕ} (r : TruncatedExp n) :
    DecidableRel (woodGraph r).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ dyadicCoeff r (max (woodVertIdx u).val (woodVertIdx v).val)
    (min (woodVertIdx u).val (woodVertIdx v).val) = 1))
@[simp, grind =] theorem woodGraph_adj {n : ℕ} (r : TruncatedExp n) (u v : WoodVertex n) :
    (woodGraph r).Adj u v ↔
      u ≠ v ∧ dyadicCoeff r (max (woodVertIdx u).val (woodVertIdx v).val)
        (min (woodVertIdx u).val (woodVertIdx v).val) = 1 := by rfl
/-- Adjacency of `woodVert n j` and `woodVert n k` in `woodGraph r`. -/
theorem woodGraph_adj_woodVert {n : ℕ} (r : TruncatedExp n) (j k : Fin (n + 2)) :
    (woodGraph r).Adj (woodVert n j) (woodVert n k) ↔
      j ≠ k ∧ dyadicCoeff r (max j.val k.val) (min j.val k.val) = 1 := by simp [woodGraph_adj]
/-- For $j < k$, `woodVert n j` and `woodVert n k` are adjacent in `woodGraph r` iff
`dyadicCoeff r k.val j.val = 1`. -/
theorem woodGraph_adj_woodVert_of_lt {n : ℕ} (r : TruncatedExp n) {j k : Fin (n + 2)}
    (hjk : j < k) :
    (woodGraph r).Adj (woodVert n j) (woodVert n k) ↔ dyadicCoeff r k.val j.val = 1 := by
  have hle : j.val ≤ k.val := hjk.le
  rw [woodGraph_adj_woodVert, max_eq_right hle, min_eq_left hle]; exact and_iff_right hjk.ne

/-- Yearwood's directed graph $x^{\mathrm{dir}}$ on $\{2^0, 2^1, \dots, 2^{n+1}\}$ associated to
$r \in E(n)$, orienting every edge of `woodGraph r` toward the strictly larger vertex. -/
def woodDigraph {n : ℕ} (r : TruncatedExp n) : Digraph (WoodVertex n) where
  Adj u v := u < v ∧ dyadicCoeff r (woodVertIdx v).val (woodVertIdx u).val = 1
lemma woodDigraph_def {n : ℕ} (r : TruncatedExp n) :
    woodDigraph r = ⟨fun u v ↦ u < v ∧ dyadicCoeff r (woodVertIdx v).val (woodVertIdx u).val = 1⟩ :=
  by rfl
/-- Decidable adjacency instance for `woodDigraph r`. -/
instance instDecidableRelWoodDigraphAdj {n : ℕ} (r : TruncatedExp n) :
    DecidableRel (woodDigraph r).Adj := fun u v ↦
  inferInstanceAs (Decidable (u < v ∧ dyadicCoeff r (woodVertIdx v).val (woodVertIdx u).val = 1))
@[simp, grind =] theorem woodDigraph_adj {n : ℕ} (r : TruncatedExp n) (u v : WoodVertex n) :
    (woodDigraph r).Adj u v ↔ u < v ∧ dyadicCoeff r (woodVertIdx v).val (woodVertIdx u).val = 1 :=
  by rfl
/-- Directed adjacency of `woodVert n j` and `woodVert n k` in `woodDigraph r`. -/
theorem woodDigraph_adj_woodVert {n : ℕ} (r : TruncatedExp n) (j k : Fin (n + 2)) :
    (woodDigraph r).Adj (woodVert n j) (woodVert n k) ↔ j < k ∧ dyadicCoeff r k.val j.val = 1 := by
  simp [woodDigraph_adj]
/-- Every directed arc of `woodDigraph r` points from a smaller vertex to a strictly larger vertex.
-/
theorem woodDigraph_adj_imp_lt {n : ℕ} {r : TruncatedExp n} {u v : WoodVertex n}
    (h : (woodDigraph r).Adj u v) : u < v := h.1

/-- `woodDigraph r` is an orientation of `woodGraph r`. -/
theorem isOrientationOf_woodDigraph {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).IsOrientationOf (woodGraph r) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, woodDigraph_adj, iff_false]
    rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact lt_asymm h1 h2
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, woodDigraph_adj,
      woodGraph_adj]
    refine ⟨?_, fun ⟨hne, hc⟩ ↦ ?_⟩
    · rintro (⟨huv, hc⟩ | ⟨hvu, hc⟩)
      · have hidx : (woodVertIdx u).val ≤ (woodVertIdx v).val := woodVertIdx_le_iff.mpr huv.le
        exact ⟨huv.ne, by rwa [max_eq_right hidx, min_eq_left hidx]⟩
      · have hidx : (woodVertIdx v).val ≤ (woodVertIdx u).val := woodVertIdx_le_iff.mpr hvu.le
        exact ⟨hvu.ne', by rwa [max_eq_left hidx, min_eq_right hidx]⟩
    · rcases lt_or_gt_of_ne hne with huv | hvu
      · have hidx : (woodVertIdx u).val ≤ (woodVertIdx v).val := woodVertIdx_le_iff.mpr huv.le
        exact .inl ⟨huv, by rwa [max_eq_right hidx, min_eq_left hidx] at hc⟩
      · have hidx : (woodVertIdx v).val ≤ (woodVertIdx u).val := woodVertIdx_le_iff.mpr hvu.le
        exact .inr ⟨hvu, by rwa [max_eq_left hidx, min_eq_right hidx] at hc⟩
@[simp] theorem toSimpleGraphInclusive_woodDigraph {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).toSimpleGraphInclusive = woodGraph r :=
  (isOrientationOf_woodDigraph r).toSimpleGraphInclusive_eq

/-- Every Wood digraph `woodDigraph r` is acyclic. -/
theorem isAcyclic_woodDigraph {n : ℕ} (r : TruncatedExp n) : (woodDigraph r).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h.1⟩

/-- No Wood digraph `woodDigraph r` is strongly connected, since all edges are oriented toward
strictly larger powers of $2$ and `WoodVertex n` has at least two vertices. -/
theorem not_isStronglyConnected_woodDigraph {n : ℕ} (r : TruncatedExp n) :
    ¬ (woodDigraph r).IsStronglyConnected := by
  intro hsc
  let u : WoodVertex n := woodVert n ⟨0, by omega⟩
  let v : WoodVertex n := woodVert n ⟨1, by omega⟩
  have heq := (isAcyclic_woodDigraph r).eq_of_reflTransGen
    (hsc.reflTransGen u v) (hsc.reflTransGen v u)
  have hval : (0 : ℕ) = 1 := congrArg Fin.val (woodVert_inj.mp heq)
  omega

/-- The number of directed arcs in `woodDigraph r` equals the total number of $1$s across the
binary expansions of $r_1, \dots, r_{n+1}$. -/
theorem arcCount_woodDigraph {n : ℕ} (r : TruncatedExp n) :
    (woodDigraph r).arcCount = ∑ i : Fin (n + 1), (Nat.digits 2 (r i).val).sum := by
  rw [Digraph.arcCount_eq_card_filter]
  have hsum : (∑ i : Fin (n + 1), (Nat.digits 2 (r i).val).sum) =
      #((Finset.univ : Finset (Fin (n + 1))).sigma fun i ↦
        (Finset.range (n + 1 - i.val)).filter fun q ↦ dyadicCoeff r (q + i.val + 1) q = 1) := by
    rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [digits_two_sum_exp_eq_sum_dyadicCoeff, Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases dyadicCoeff_zero_or_one r (q + i.val + 1) q with h | h <;> simp [h]
  rw [hsum]
  refine Finset.card_bij
    (fun p _ ↦ ⟨⟨(woodVertIdx p.2).val - (woodVertIdx p.1).val - 1, by
        have := (woodVertIdx p.2).isLt; omega⟩, (woodVertIdx p.1).val⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, woodDigraph_adj] at hp
    have hlt : (woodVertIdx p.1).val < (woodVertIdx p.2).val := woodVertIdx_lt_iff.mpr hp.1
    have hp2_lt : (woodVertIdx p.2).val < n + 2 := (woodVertIdx p.2).isLt
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range, true_and]
    exact ⟨by omega, by
      rw [show (woodVertIdx p.1).val + ((woodVertIdx p.2).val - (woodVertIdx p.1).val - 1) + 1 =
          (woodVertIdx p.2).val by omega]; exact hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, woodDigraph_adj] at hp₁ hp₂
    have hlt₁ : (woodVertIdx p₁.1).val < (woodVertIdx p₁.2).val := woodVertIdx_lt_iff.mpr hp₁.1
    have hlt₂ : (woodVertIdx p₂.1).val < (woodVertIdx p₂.2).val := woodVertIdx_lt_iff.mpr hp₂.1
    have hfst : (woodVertIdx p₁.2).val - (woodVertIdx p₁.1).val - 1 =
        (woodVertIdx p₂.2).val - (woodVertIdx p₂.1).val - 1 := congrArg (fun x ↦ x.1.val) heq
    have hsnd : (woodVertIdx p₁.1).val = (woodVertIdx p₂.1).val := congrArg Sigma.snd heq
    exact Prod.ext (woodVertIdx_injective n (Fin.ext hsnd))
      (woodVertIdx_injective n (Fin.ext (by omega)))
  · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range,
      true_and] at hs
    have hi := s.1.isLt
    refine ⟨(woodVert n ⟨s.2, by omega⟩, woodVert n ⟨s.2 + s.1.val + 1, by omega⟩), ?_,
      Sigma.ext (Fin.ext (by simp; omega)) (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, woodDigraph_adj_woodVert]
    exact ⟨by change s.2 < s.2 + s.1.val + 1; omega, hs.2⟩

/-- The number of edges of `woodGraph r` equals $\sum_{i=1}^{n+1} \alpha(r_i)$. -/
theorem card_edgeFinset_woodGraph {n : ℕ} (r : TruncatedExp n) :
    #(woodGraph r).edgeFinset = ∑ i : Fin (n + 1), (Nat.digits 2 (r i).val).sum := by
  rw [← (isOrientationOf_woodDigraph r).arcCount_eq_card_edgeFinset, arcCount_woodDigraph]

/-! ### 5. Single-Edge Monomials $\xi_i^{2^j}$, Top Class $\Delta$, and Graph Bijections -/

/-- Truncated exponent tuple of the single-edge monomial $\xi_i^{2^j} \in \mathcal{A}_*(n)$ for
$1 \le i$ and $i + j \le n + 1$. -/
def edgeExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) : TruncatedExp n :=
  fun a ↦ if h : a.val = i - 1 then ⟨2 ^ j, Nat.pow_lt_pow_right (by decide) (by omega)⟩ else 0
lemma edgeExp_def (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    edgeExp n i j hi hij =
      fun a ↦ if h : a.val = i - 1 then ⟨2 ^ j, Nat.pow_lt_pow_right (by decide) (by omega)⟩
        else 0 := by rfl
/-- Dyadic coefficients of `edgeExp n i j hi hij`: equal to $1$ solely at $(i + j, j)$. -/
theorem dyadicCoeff_edgeExp {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1) (p q : ℕ) :
    dyadicCoeff (edgeExp n i j hi hij) p q = if p = i + j ∧ q = j then 1 else 0 := by
  rw [dyadicCoeff_def]; split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h2; simp [edgeExp_def]
  · simp only [edgeExp_def]; split_ifs with h3
    · simp [Nat.testBit_two_pow_of_ne (show j ≠ q from fun hqj ↦ h2 ⟨by omega, hqj.symm⟩)]
    · simp
  · exfalso; omega
  · rfl
@[simp] theorem truncMonomial_edgeExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    truncMonomial n (edgeExp n i j hi hij) = xiTrunc n i ^ (2 ^ j) := by
  rw [truncMonomial_def, Finset.prod_eq_single ⟨i - 1, by omega⟩]
  · simp [edgeExp_def, Nat.sub_add_cancel hi]
  · intro a _ hne; simp [edgeExp_def, show a.val ≠ i - 1 from fun heq ↦ hne (Fin.ext heq)]
  · exact fun hnot ↦ (hnot (Finset.mem_univ _)).elim
/-- Adjacency characterization for Wood's digraph of the single-edge monomial $\xi_i^{2^j}$. -/
theorem woodDigraph_edgeExp_adj {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1)
    (u v : WoodVertex n) :
    (woodDigraph (edgeExp n i j hi hij)).Adj u v ↔
      u = woodVert n ⟨j, by omega⟩ ∧ v = woodVert n ⟨i + j, by omega⟩ := by
  rw [woodDigraph_adj, dyadicCoeff_edgeExp hi hij]; refine ⟨fun ⟨_, hc⟩ ↦ ?_, ?_⟩
  · by_cases h : (woodVertIdx v).val = i + j ∧ (woodVertIdx u).val = j
    · exact ⟨by rw [← woodVert_woodVertIdx u]; congr 1; exact Fin.ext h.2,
        by rw [← woodVert_woodVertIdx v]; congr 1; exact Fin.ext h.1⟩
    · rw [ite_eq_right h] at hc; cases hc
  · rintro ⟨rfl, rfl⟩; simp only [woodVert_lt_woodVert_iff, woodVertIdx_woodVert]
    exact ⟨by change j < i + j; omega, by simp⟩
/-- Wood's digraph of $\xi_i^{2^j}$ has the single directed arc $(2^j, 2^{i+j})$. -/
theorem woodDigraph_edgeExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    (woodDigraph (edgeExp n i j hi hij)).arcSet =
      {(woodVert n ⟨j, by omega⟩, woodVert n ⟨i + j, by omega⟩)} := by
  ext ⟨u, v⟩; rw [Digraph.mem_arcSet_iff, woodDigraph_edgeExp_adj]; simp
/-- Wood's graph of $\xi_i^{2^j}$ is the single-edge simple graph connecting $2^j$ and $2^{i+j}$. -/
theorem woodGraph_edgeExp (n i j : ℕ) (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    woodGraph (edgeExp n i j hi hij) =
      SimpleGraph.edge (woodVert n ⟨j, by omega⟩) (woodVert n ⟨i + j, by omega⟩) := by
  ext u v; rw [woodGraph_adj, SimpleGraph.edge_adj, dyadicCoeff_edgeExp hi hij]
  refine ⟨fun ⟨hne, hc⟩ ↦ ?_, ?_⟩
  · by_cases h : max (woodVertIdx u).val (woodVertIdx v).val = i + j ∧
        min (woodVertIdx u).val (woodVertIdx v).val = j
    · obtain ⟨hmax, hmin⟩ := h; refine ⟨?_, hne⟩
      rcases le_total (woodVertIdx u).val (woodVertIdx v).val with hle | hle
      · rw [max_eq_right hle] at hmax; rw [min_eq_left hle] at hmin
        exact .inl ⟨by rw [← woodVert_woodVertIdx u]; congr 1; exact Fin.ext hmin,
          by rw [← woodVert_woodVertIdx v]; congr 1; exact Fin.ext hmax⟩
      · rw [max_eq_left hle] at hmax; rw [min_eq_right hle] at hmin
        exact .inr ⟨by rw [← woodVert_woodVertIdx u]; congr 1; exact Fin.ext hmax,
          by rw [← woodVert_woodVertIdx v]; congr 1; exact Fin.ext hmin⟩
    · rw [ite_eq_right h] at hc; cases hc
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ <;> refine ⟨hne, ?_⟩ <;>
      rw [woodVertIdx_woodVert, woodVertIdx_woodVert]
    · change (if max j (i + j) = i + j ∧ min j (i + j) = j then 1 else 0) = 1
      rw [max_eq_right (by omega), min_eq_left (by omega)]; simp
    · change (if max (i + j) j = i + j ∧ min (i + j) j = j then 1 else 0) = 1
      rw [max_eq_left (by omega), min_eq_right (by omega)]; simp

@[simp] theorem woodGraph_zero (n : ℕ) : woodGraph (0 : TruncatedExp n) = ⊥ := by ext; simp
@[simp] theorem woodDigraph_zero (n : ℕ) : woodDigraph (0 : TruncatedExp n) = ⊥ := by ext; simp

/-- Maximal exponent tuple $r_i = 2^{n+2-i} - 1$ of the top-degree class $\Delta \in
\mathcal{A}_*(n)$. -/
def topExp (n : ℕ) : TruncatedExp n :=
  fun i ↦ ⟨2 ^ (n + 1 - i.val) - 1, Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one⟩
lemma topExp_def (n : ℕ) :
    topExp n = fun i ↦ ⟨2 ^ (n + 1 - i.val) - 1, Nat.sub_lt (Nat.two_pow_pos _) zero_lt_one⟩ := by
  rfl
@[simp] theorem topExp_val (n : ℕ) (i : Fin (n + 1)) :
    (topExp n i).val = 2 ^ (n + 1 - i.val) - 1 := by rfl
/-- Wood's top-degree class $\Delta = \xi_1^{2^{n+1}-1} \xi_2^{2^n-1} \cdots \xi_{n+1} \in
\mathcal{A}_*(n)$. -/
noncomputable def topClass (n : ℕ) : Truncated n := truncMonomial n (topExp n)
lemma topClass_def (n : ℕ) : topClass n = truncMonomial n (topExp n) := by rfl
/-- Every valid dyadic coefficient ($q < p \le n + 1$) of `topExp n` equals $1$. -/
theorem dyadicCoeff_topExp {n p q : ℕ} (hpq : q < p) (hp : p ≤ n + 1) :
    dyadicCoeff (topExp n) p q = 1 := by
  rw [dyadicCoeff_eq_one_iff hpq hp, topExp_val, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]; omega

private lemma simpleGraph_woodVertex_ext {n : ℕ} {G H : SimpleGraph (WoodVertex n)}
    (h : ∀ (i : Fin (n + 1)) (q : ℕ) (hq : q < n + 1 - i.val),
      G.Adj (woodVert n ⟨q, by omega⟩) (woodVert n ⟨q + i.val + 1, by omega⟩) ↔
        H.Adj (woodVert n ⟨q, by omega⟩) (woodVert n ⟨q + i.val + 1, by omega⟩)) : G = H := by
  ext u v; rcases eq_or_ne u v with rfl | hne
  · simp
  · wlog huv : u < v generalizing u v
    · rw [SimpleGraph.adj_comm G, SimpleGraph.adj_comm H]
      exact this v u hne.symm (lt_of_le_of_ne (not_lt.mp huv) hne.symm)
    · rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
      set j := woodVertIdx u; set k := woodVertIdx v
      have hjk : j.val < k.val := woodVertIdx_lt_iff.mpr huv
      have hk := k.isLt
      let i : Fin (n + 1) := ⟨k.val - j.val - 1, by omega⟩
      have hq : j.val < n + 1 - i.val := by dsimp [i]; omega
      have hk_eq : (⟨j.val + i.val + 1, by omega⟩ : Fin (n + 2)) = k :=
        Fin.ext (by dsimp [i]; omega)
      simpa [hk_eq] using h i j.val hq
private lemma woodGraph_adj_superdiag_iff {n : ℕ} (r : TruncatedExp n) (i : Fin (n + 1))
    {q : ℕ} (hq : q < n + 1 - i.val) :
    (woodGraph r).Adj (woodVert n ⟨q, by omega⟩) (woodVert n ⟨q + i.val + 1, by omega⟩) ↔
      (r i).val.testBit q = true := by
  have hi := i.isLt
  rw [woodGraph_adj_woodVert_of_lt r (by change q < q + i.val + 1; omega),
    dyadicCoeff_eq_one_iff (by dsimp; omega) (by dsimp; omega)]
  have hidx : (⟨q + i.val + 1 - q - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
  rw [hidx]

@[simp] theorem woodGraph_topExp (n : ℕ) : woodGraph (topExp n) = ⊤ := by
  refine simpleGraph_woodVertex_ext fun i q hq ↦ ?_
  have hi := i.isLt
  rw [woodGraph_adj_superdiag_iff (topExp n) i hq, topExp_val, Nat.testBit_two_pow_sub_one,
    SimpleGraph.top_adj, ne_eq, woodVert_inj]
  simp [hq, show (⟨q, by omega⟩ : Fin (n + 2)) ≠ ⟨q + i.val + 1, by omega⟩ from
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega]
/-- In Wood's digraph of the top class $\Delta$, $u$ has an arc to $v$ if and only if $u < v$. -/
theorem woodDigraph_topExp_adj {n : ℕ} (u v : WoodVertex n) :
    (woodDigraph (topExp n)).Adj u v ↔ u < v := by
  rw [woodDigraph_adj, and_iff_left_iff_imp]; intro huv
  exact dyadicCoeff_topExp (woodVertIdx_lt_iff.mpr huv) (Nat.le_of_lt_succ (woodVertIdx v).isLt)

/-- Predicate selecting the Milnor basis monomials $\xi_1^{r_1} \cdots \xi_{n+1}^{r_{n+1}}$ inside
$\mathcal{A}_*(n)$. -/
def IsWoodMonomial (n : ℕ) (x : Truncated n) : Prop := ∃ r : TruncatedExp n, truncMonomial n r = x
lemma isWoodMonomial_def (n : ℕ) (x : Truncated n) :
    IsWoodMonomial n x = ∃ r : TruncatedExp n, truncMonomial n r = x := by rfl
@[simp, grind =] theorem isWoodMonomial_iff {n : ℕ} {x : Truncated n} :
    IsWoodMonomial n x ↔ ∃ r : TruncatedExp n, truncMonomial n r = x := by rfl
/-- Every `truncMonomial n r` satisfies `IsWoodMonomial n`. -/
theorem isWoodMonomial_truncMonomial (n : ℕ) (r : TruncatedExp n) :
    IsWoodMonomial n (truncMonomial n r) := ⟨r, rfl⟩
/-- The multiplicative identity $1 \in \mathcal{A}_*(n)$ is a Wood monomial. -/
theorem isWoodMonomial_one (n : ℕ) : IsWoodMonomial n 1 := ⟨0, truncMonomial_zero n⟩
/-- The top class $\Delta \in \mathcal{A}_*(n)$ is a Wood monomial. -/
theorem isWoodMonomial_topClass (n : ℕ) : IsWoodMonomial n (topClass n) := ⟨topExp n, rfl⟩
/-- Every nonzero Frobenius generator power $\xi_i^{2^j} \in \mathcal{A}_*(n)$ ($1 \le i$,
$i + j \le n + 1$) is a Wood monomial. -/
theorem isWoodMonomial_xiTrunc_pow_two_pow {n i j : ℕ} (hi : 1 ≤ i) (hij : i + j ≤ n + 1) :
    IsWoodMonomial n (xiTrunc n i ^ (2 ^ j)) :=
  ⟨edgeExp n i j hi hij, truncMonomial_edgeExp n i j hi hij⟩

private noncomputable def expOfWoodGraph (n : ℕ) (G : SimpleGraph (WoodVertex n)) :
    TruncatedExp n := by
  classical
  exact fun i ↦ ⟨ofBitFun (n + 1 - i.val) fun q ↦ if hq : q < n + 1 - i.val then
      decide (G.Adj (woodVert n ⟨q, by omega⟩) (woodVert n ⟨q + i.val + 1, by omega⟩)) else false,
    ofBitFun_lt_two_pow _ _⟩

/-- Bijection between truncated Milnor exponent tuples $E(n)$ and simple graphs on
$\{2^0, 2^1, \dots, 2^{n+1}\}$. -/
noncomputable def woodExpEquivGraph (n : ℕ) : TruncatedExp n ≃ SimpleGraph (WoodVertex n) where
  toFun := woodGraph
  invFun := expOfWoodGraph n
  left_inv r := by
    classical
    funext i; apply Fin.ext; change ofBitFun (n + 1 - i.val) _ = (r i).val
    conv_rhs => rw [eq_ofBitFun_of_lt_two_pow (r i).isLt]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    simp only [hq, ↓reduceDIte, woodGraph_adj_superdiag_iff r i hq]
    cases (r i).val.testBit q <;> simp
  right_inv G := by
    classical
    refine simpleGraph_woodVertex_ext fun i q hq ↦ ?_
    rw [woodGraph_adj_superdiag_iff _ i hq]
    change (ofBitFun (n + 1 - i.val) _).testBit q = true ↔ _
    rw [testBit_ofBitFun]; simp [hq]
@[simp] theorem woodExpEquivGraph_apply (n : ℕ) (r : TruncatedExp n) :
    woodExpEquivGraph n r = woodGraph r := by rfl
@[simp] theorem woodGraph_woodExpEquivGraph_symm (n : ℕ) (G : SimpleGraph (WoodVertex n)) :
    woodGraph ((woodExpEquivGraph n).symm G) = G := (woodExpEquivGraph n).apply_symm_apply G
@[simp] theorem woodExpEquivGraph_symm_woodGraph (n : ℕ) (r : TruncatedExp n) :
    (woodExpEquivGraph n).symm (woodGraph r) = r := (woodExpEquivGraph n).symm_apply_apply r
/-- `woodGraph` is injective on `TruncatedExp n`. -/
theorem woodGraph_injective (n : ℕ) : Function.Injective (woodGraph (n := n)) :=
  (woodExpEquivGraph n).injective
/-- `woodGraph` is surjective onto `SimpleGraph (WoodVertex n)`. -/
theorem woodGraph_surjective (n : ℕ) : Function.Surjective (woodGraph (n := n)) :=
  (woodExpEquivGraph n).surjective
/-- `woodGraph` is a bijection between `TruncatedExp n` and `SimpleGraph (WoodVertex n)`. -/
theorem woodGraph_bijective (n : ℕ) : Function.Bijective (woodGraph (n := n)) :=
  (woodExpEquivGraph n).bijective
@[simp] theorem woodGraph_inj {n : ℕ} {r s : TruncatedExp n} : woodGraph r = woodGraph s ↔ r = s :=
  (woodGraph_injective n).eq_iff
@[simp] theorem woodDigraph_inj {n : ℕ} {r s : TruncatedExp n} :
    woodDigraph r = woodDigraph s ↔ r = s :=
  ⟨fun h ↦ woodGraph_inj.mp (by
      rw [← toSimpleGraphInclusive_woodDigraph r, ← toSimpleGraphInclusive_woodDigraph s, h]),
    fun h ↦ h ▸ rfl⟩

/-- Canonical bijection between the set of Milnor basis monomials in $\mathcal{A}_*(n)$ and all
simple graphs on $\{2^0, 2^1, \dots, 2^{n+1}\}$. -/
noncomputable def woodMonomialEquivGraph (n : ℕ) :
    {x : Truncated n // IsWoodMonomial n x} ≃ SimpleGraph (WoodVertex n) :=
  ((Equiv.ofInjective (truncMonomial n) (truncMonomial_injective n)).trans
    (Equiv.subtypeEquivRight fun _ ↦ .rfl)).symm.trans (woodExpEquivGraph n)
@[simp] theorem woodMonomialEquivGraph_truncMonomial (n : ℕ) (r : TruncatedExp n) :
    woodMonomialEquivGraph n ⟨truncMonomial n r, isWoodMonomial_truncMonomial n r⟩ =
      woodGraph r := by
  change woodGraph ((Equiv.ofInjective (truncMonomial n) (truncMonomial_injective n)).symm
    ⟨truncMonomial n r, r, rfl⟩) = woodGraph r
  rw [Equiv.ofInjective_symm_apply]
@[simp] theorem woodMonomialEquivGraph_symm_coe (n : ℕ) (G : SimpleGraph (WoodVertex n)) :
    ((woodMonomialEquivGraph n).symm G : Truncated n) =
      truncMonomial n ((woodExpEquivGraph n).symm G) := by rfl

/-! ### 6. Monomial Products, Carry-Free Edge Unions, and Dyadic Divisibility -/

/-- Exact product formula for two truncated Milnor monomials in $\mathcal{A}_*(n)$: their product
is $\tilde{\xi}_n^{r + s}$ if $r_i + s_i < 2^{n+1-i}$ for every $i$, and $0$ otherwise. -/
theorem truncMonomial_mul_eq_ite {n : ℕ} (r s : TruncatedExp n) :
    truncMonomial n r * truncMonomial n s =
      if h : ∀ i : Fin (n + 1), (r i).val + (s i).val < 2 ^ (n + 1 - i.val) then
        truncMonomial n (fun i ↦ ⟨(r i).val + (s i).val, h i⟩)
      else 0 := by
  rw [truncMonomial_def, truncMonomial_def, ← Finset.prod_mul_distrib]
  have hpow :
      (∏ i : Fin (n + 1), xiTrunc n (i.val + 1) ^ (r i).val * xiTrunc n (i.val + 1) ^ (s i).val) =
        ∏ i : Fin (n + 1), xiTrunc n (i.val + 1) ^ ((r i).val + (s i).val) :=
    Finset.prod_congr rfl fun _ _ ↦ (pow_add _ _ _).symm
  rw [hpow]; split_ifs with h
  · rw [truncMonomial_def]
  · push Not at h; obtain ⟨i₀, hi₀⟩ := h; have hi₀_lt := i₀.isLt
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (xiTrunc_pow_eq_zero_of_ge (Nat.succ_pos i₀.val) (by omega)
        (by rw [show n + 2 - (i₀.val + 1) = n + 1 - i₀.val by omega]; exact hi₀))

/-- `woodGraph r` and `woodGraph s` are edge-disjoint iff `woodDigraph r` and `woodDigraph s` are
arc-disjoint. -/
theorem disjoint_woodGraph_iff_disjoint_woodDigraph {n : ℕ} {r s : TruncatedExp n} :
    Disjoint (woodGraph r) (woodGraph s) ↔ Disjoint (woodDigraph r) (woodDigraph s) := by
  rw [disjoint_iff, disjoint_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ simpleGraph_woodVertex_ext fun i q hq ↦ ?_⟩
  · ext u v; simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]; rintro ⟨hr, hs⟩
    have hgr : (woodGraph r ⊓ woodGraph s).Adj u v :=
      ⟨(isOrientationOf_woodDigraph r).adj_of_adj hr,
        (isOrientationOf_woodDigraph s).adj_of_adj hs⟩
    rw [h] at hgr; exact hgr
  · simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]; rintro ⟨hr, hs⟩
    have hlt : (⟨q, by omega⟩ : Fin (n + 2)) < ⟨q + i.val + 1, by omega⟩ := by
      change q < q + i.val + 1; omega
    have hd : (woodDigraph r ⊓ woodDigraph s).Adj (woodVert n ⟨q, by omega⟩)
        (woodVert n ⟨q + i.val + 1, by omega⟩) :=
      ⟨(woodDigraph_adj_woodVert _ _ _).mpr ⟨hlt, (woodGraph_adj_woodVert_of_lt r hlt).mp hr⟩,
        (woodDigraph_adj_woodVert _ _ _).mpr ⟨hlt, (woodGraph_adj_woodVert_of_lt s hlt).mp hs⟩⟩
    rw [h] at hd; exact hd

/-- Edge-disjointness of `woodGraph r` and `woodGraph s` is equivalent to bitwise disjointness of
every exponent pair $(r_i, s_i)$. -/
theorem disjoint_woodGraph_iff_forall_testBit {n : ℕ} {r s : TruncatedExp n} :
    Disjoint (woodGraph r) (woodGraph s) ↔
      ∀ (i : Fin (n + 1)) (q : ℕ), ¬ ((r i).val.testBit q = true ∧ (s i).val.testBit q = true) := by
  rw [disjoint_iff]
  refine ⟨fun h i q ⟨hr, hs⟩ ↦ ?_, fun h ↦ simpleGraph_woodVertex_ext fun i q hq ↦ ?_⟩
  · have hq : q < n + 1 - i.val := by
      by_contra! hge
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (r i).isLt (Nat.pow_le_pow_right (by decide) hge))).symm.trans hr)
    have hboth : (woodGraph r ⊓ woodGraph s).Adj (woodVert n ⟨q, by omega⟩)
        (woodVert n ⟨q + i.val + 1, by omega⟩) :=
      ⟨(woodGraph_adj_superdiag_iff r i hq).mpr hr, (woodGraph_adj_superdiag_iff s i hq).mpr hs⟩
    rw [h] at hboth; exact hboth
  · simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, woodGraph_adj_superdiag_iff _ i hq,
      iff_false]
    exact h i q

private lemma add_eq_ofBitFun_or_of_disjoint {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K)
    (hdisj : ∀ q, ¬ (a.testBit q = true ∧ b.testBit q = true)) :
    a + b = ofBitFun K fun q ↦ a.testBit q || b.testBit q := by
  conv_lhs => rw [eq_ofBitFun_of_lt_two_pow ha, eq_ofBitFun_of_lt_two_pow hb]
  simp only [ofBitFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hq := hdisj q; cases h1 : a.testBit q <;> cases h2 : b.testBit q <;> simp_all

/-- **Carry-free product law**: when `woodGraph r` and `woodGraph s` are edge-disjoint, the product
`truncMonomial n r * truncMonomial n s` is a Wood monomial whose graph and digraph are the unions
`woodGraph r ⊔ woodGraph s` and `woodDigraph r ⊔ woodDigraph s`. -/
theorem exists_truncMonomial_mul_of_disjoint_woodGraph {n : ℕ} {r s : TruncatedExp n}
    (h : Disjoint (woodGraph r) (woodGraph s)) :
    ∃ t : TruncatedExp n,
      truncMonomial n r * truncMonomial n s = truncMonomial n t ∧
        woodGraph t = woodGraph r ⊔ woodGraph s ∧
        woodDigraph t = woodDigraph r ⊔ woodDigraph s := by
  have hbits := disjoint_woodGraph_iff_forall_testBit.mp h
  have hor : ∀ i : Fin (n + 1),
      (r i).val + (s i).val = ofBitFun (n + 1 - i.val) fun q ↦
        (r i).val.testBit q || (s i).val.testBit q :=
    fun i ↦ add_eq_ofBitFun_or_of_disjoint (r i).isLt (s i).isLt (hbits i)
  have hlt : ∀ i : Fin (n + 1), (r i).val + (s i).val < 2 ^ (n + 1 - i.val) := fun i ↦ by
    rw [hor i]; exact ofBitFun_lt_two_pow _ _
  let t : TruncatedExp n := fun i ↦ ⟨(r i).val + (s i).val, hlt i⟩
  have hG : woodGraph t = woodGraph r ⊔ woodGraph s := by
    refine simpleGraph_woodVertex_ext fun i q hq ↦ ?_
    simp only [SimpleGraph.sup_adj, woodGraph_adj_superdiag_iff _ i hq]
    change ((r i).val + (s i).val).testBit q = true ↔ _
    rw [hor i, testBit_ofBitFun]; simp [hq]
  refine ⟨t, by rw [truncMonomial_mul_eq_ite, dite_eq_left hlt], hG, ?_⟩
  ext u v; simp only [Digraph.sup_adj, woodDigraph_adj]
  by_cases huv : u < v
  · obtain ⟨j, rfl⟩ := (woodVertOrderIso n).surjective u
    obtain ⟨k, rfl⟩ := (woodVertOrderIso n).surjective v
    rw [woodVertOrderIso_apply, woodVertOrderIso_apply] at huv ⊢
    have hjk : j < k := woodVert_lt_woodVert_iff.mp huv
    simp only [huv, woodVertIdx_woodVert, true_and, ← woodGraph_adj_woodVert_of_lt _ hjk, hG,
      SimpleGraph.sup_adj]
  · simp [huv]

/-- Iterated carry-free product law over a finite family of pairwise edge-disjoint Wood graphs. -/
theorem exists_truncMonomial_prod_of_pairwiseDisjoint_woodGraph {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → TruncatedExp n)
    (hdisj : (s : Set ι).PairwiseDisjoint fun a ↦ woodGraph (f a)) :
    ∃ t : TruncatedExp n,
      (∏ a ∈ s, truncMonomial n (f a)) = truncMonomial n t ∧
        woodGraph t = s.sup (fun a ↦ woodGraph (f a)) ∧
        woodDigraph t = s.sup (fun a ↦ woodDigraph (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert a s' ha ih =>
    obtain ⟨t', hprod', hG', hD'⟩ := ih (hdisj.subset (Finset.subset_insert a s'))
    have hdisj_at' : Disjoint (woodGraph (f a)) (woodGraph t') := by
      rw [hG', Finset.disjoint_sup_right]
      exact fun b hb ↦ hdisj (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hb)
        (fun heq ↦ ha (heq ▸ hb))
    obtain ⟨t, hmul, hG, hD⟩ := exists_truncMonomial_mul_of_disjoint_woodGraph hdisj_at'
    exact ⟨t, by rw [Finset.prod_insert ha, hprod', hmul],
      by rw [Finset.sup_insert, hG, hG'], by rw [Finset.sup_insert, hD, hD']⟩

/-- Dyadic factor relation on $E(n)$: `IsDyadicFactor m r` holds when every $1$-bit in the binary
expansion of each $m_i$ also appears as a $1$-bit in $r_i$. -/
def IsDyadicFactor {n : ℕ} (m r : TruncatedExp n) : Prop :=
  ∀ i : Fin (n + 1), ∀ q : ℕ, (m i).val.testBit q = true → (r i).val.testBit q = true
lemma isDyadicFactor_def {n : ℕ} (m r : TruncatedExp n) :
    IsDyadicFactor m r =
      ∀ i : Fin (n + 1), ∀ q : ℕ, (m i).val.testBit q = true → (r i).val.testBit q = true := by rfl
@[simp, grind =] theorem isDyadicFactor_iff {n : ℕ} {m r : TruncatedExp n} :
    IsDyadicFactor m r ↔
      ∀ i : Fin (n + 1), ∀ q : ℕ, (m i).val.testBit q = true → (r i).val.testBit q = true := by rfl

/-- `IsDyadicFactor m r` is equivalent to subgraph inclusion `woodGraph m ≤ woodGraph r`. -/
theorem isDyadicFactor_iff_woodGraph_le {n : ℕ} {m r : TruncatedExp n} :
    IsDyadicFactor m r ↔ woodGraph m ≤ woodGraph r := by
  rw [← inf_eq_left]
  refine ⟨fun h ↦ simpleGraph_woodVertex_ext fun i q hq ↦ ?_, fun h i q hbit ↦ ?_⟩
  · simp only [SimpleGraph.inf_adj, woodGraph_adj_superdiag_iff _ i hq, and_iff_left_iff_imp]
    exact h i q
  · have hq : q < n + 1 - i.val := by
      by_contra! hge
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (m i).isLt (Nat.pow_le_pow_right (by decide) hge))).symm.trans hbit)
    have hm_adj := (woodGraph_adj_superdiag_iff m i hq).mpr hbit
    rw [← h] at hm_adj; exact (woodGraph_adj_superdiag_iff r i hq).mp hm_adj.2

/-- `IsDyadicFactor m r` is equivalent to spanning subdigraph inclusion
`woodDigraph m ≤ woodDigraph r`. -/
theorem isDyadicFactor_iff_woodDigraph_le {n : ℕ} {m r : TruncatedExp n} :
    IsDyadicFactor m r ↔ woodDigraph m ≤ woodDigraph r := by
  rw [isDyadicFactor_iff_woodGraph_le]; refine ⟨fun h u v hadj ↦ ?_, fun h ↦ ?_⟩
  · have hidx : (woodVertIdx u).val ≤ (woodVertIdx v).val := woodVertIdx_le_iff.mpr hadj.1.le
    have hgr := h ⟨hadj.1.ne, by rw [max_eq_right hidx, min_eq_left hidx]; exact hadj.2⟩
    exact ⟨hadj.1, by have := hgr.2; rwa [max_eq_right hidx, min_eq_left hidx] at this⟩
  · rw [← toSimpleGraphInclusive_woodDigraph m, ← toSimpleGraphInclusive_woodDigraph r]
    exact Digraph.toSimpleGraphInclusive_mono h

/-- Exact ring divisibility criterion between truncated Milnor monomials in $\mathcal{A}_*(n)$:
`truncMonomial n m ∣ truncMonomial n r` holds if and only if $m_i \le r_i$ for every $i$. -/
theorem truncMonomial_dvd_iff {n : ℕ} {m r : TruncatedExp n} :
    truncMonomial n m ∣ truncMonomial n r ↔ ∀ i : Fin (n + 1), (m i).val ≤ (r i).val := by
  constructor
  · rintro ⟨y, hy⟩ i
    have hsum : y = (truncCoordEquiv n).symm (truncCoordEquiv n y) :=
      ((truncCoordEquiv n).symm_apply_apply y).symm
    rw [truncCoordEquiv_symm_apply] at hsum; rw [hsum, Finset.mul_sum] at hy
    have hcoord := congrFun (congrArg (truncCoordEquiv n) hy) r
    rw [truncCoordEquiv_truncMonomial, ite_eq_left rfl, map_sum, Finset.sum_apply] at hcoord
    by_contra! hgt
    have hzero : (∑ s : TruncatedExp n,
        truncCoordEquiv n (truncMonomial n m * (truncCoordEquiv n y s • truncMonomial n s)) r) =
          0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [mul_smul_comm, LinearEquiv.map_smul, Pi.smul_apply, truncMonomial_mul_eq_ite]
      split_ifs with hlt
      · rw [truncCoordEquiv_truncMonomial, ite_eq_right (fun heq ↦ by
          have hi := congrArg (fun f ↦ (f i).val) heq; dsimp at hi; omega), smul_zero]
      · simp
    exact one_ne_zero (hcoord.trans hzero)
  · intro hle
    let s : TruncatedExp n :=
      fun i ↦ ⟨(r i).val - (m i).val, lt_of_le_of_lt (Nat.sub_le _ _) (r i).isLt⟩
    have hadd : ∀ i : Fin (n + 1), (m i).val + (s i).val < 2 ^ (n + 1 - i.val) := fun i ↦ by
      dsimp [s]; rw [Nat.add_sub_cancel' (hle i)]; exact (r i).isLt
    refine ⟨truncMonomial n s, ?_⟩
    rw [truncMonomial_mul_eq_ite, dite_eq_left hadd]
    congr 1; funext i; exact Fin.ext (by dsimp [s]; exact (Nat.add_sub_cancel' (hle i)).symm)

/-- Every dyadic factor $m$ of $r$ divides $r$ in $\mathcal{A}_*(n)$. -/
theorem IsDyadicFactor.truncMonomial_dvd {n : ℕ} {m r : TruncatedExp n}
    (h : IsDyadicFactor m r) : truncMonomial n m ∣ truncMonomial n r := by
  rw [truncMonomial_dvd_iff]; intro i
  rw [eq_ofBitFun_of_lt_two_pow (m i).isLt, eq_ofBitFun_of_lt_two_pow (r i).isLt]
  refine Finset.sum_le_sum fun q _ ↦ Nat.mul_le_mul_right _ ?_
  have himp := h i q; cases h1 : (m i).val.testBit q <;> cases h2 : (r i).val.testBit q <;> simp_all

/-! ### 7. Yearwood's Truncated Graph Algebra -/

/-- $\mathbb{F}_2$-linear equivalence identifying $\mathcal{A}_*(n)$ with formal $\mathbb{F}_2$-sums
of simple graphs on $\{2^0, 2^1, \dots, 2^{n+1}\}$. -/
noncomputable def truncLinearEquivGraphFinsupp (n : ℕ) :
    Truncated n ≃ₗ[ZMod 2] (SimpleGraph (WoodVertex n) →₀ ZMod 2) :=
  (truncBasis n).repr.trans (Finsupp.domLCongr (woodExpEquivGraph n))
@[simp] theorem truncLinearEquivGraphFinsupp_truncMonomial (n : ℕ) (r : TruncatedExp n) :
    truncLinearEquivGraphFinsupp n (truncMonomial n r) = Finsupp.single (woodGraph r) 1 := by
  simp [truncLinearEquivGraphFinsupp, ← truncBasis_apply]
@[simp] theorem truncLinearEquivGraphFinsupp_symm_single (n : ℕ) (G : SimpleGraph (WoodVertex n))
    (c : ZMod 2) :
    (truncLinearEquivGraphFinsupp n).symm (Finsupp.single G c) =
      c • truncMonomial n ((woodExpEquivGraph n).symm G) := by
  simp [truncLinearEquivGraphFinsupp, Finsupp.domLCongr_symm]

/-- Edge-shift operator on `SimpleGraph (WoodVertex n)` sending each edge $\{2^j, 2^k\}$
($0 \le j, k \le n$) to $\{2^{j+1}, 2^{k+1}\}$. -/
def woodShiftGraph {n : ℕ} (H : SimpleGraph (WoodVertex n)) : SimpleGraph (WoodVertex n) where
  Adj u v :=
    u ≠ v ∧ 0 < (woodVertIdx u).val ∧ 0 < (woodVertIdx v).val ∧
      H.Adj (woodVert n ⟨(woodVertIdx u).val - 1, by have := (woodVertIdx u).isLt; omega⟩)
        (woodVert n ⟨(woodVertIdx v).val - 1, by have := (woodVertIdx v).isLt; omega⟩)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
lemma woodShiftGraph_def {n : ℕ} (H : SimpleGraph (WoodVertex n)) :
    woodShiftGraph H =
      { Adj := fun u v ↦
          u ≠ v ∧ 0 < (woodVertIdx u).val ∧ 0 < (woodVertIdx v).val ∧
            H.Adj (woodVert n ⟨(woodVertIdx u).val - 1, by have := (woodVertIdx u).isLt; omega⟩)
              (woodVert n ⟨(woodVertIdx v).val - 1, by have := (woodVertIdx v).isLt; omega⟩)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

private noncomputable def woodCarryStep {n : ℕ} :
    ℕ → SimpleGraph (WoodVertex n) → SimpleGraph (WoodVertex n) →
      Option (SimpleGraph (WoodVertex n))
  | 0, G, H => some (G ⊔ H)
  | fuel + 1, G, H => by
      classical
      exact if G ⊓ H = ⊥ then some (G ⊔ H)
        else if ∀ u : WoodVertex n, ¬ (G ⊓ H).Adj u (woodVert n (Fin.last (n + 1))) then
          woodCarryStep fuel (symmDiff G H) (woodShiftGraph (G ⊓ H))
        else none
/-- Iterative overlay-delete-carry graph product on `SimpleGraph (WoodVertex n)`. -/
noncomputable def woodCarryMul {n : ℕ} (G H : SimpleGraph (WoodVertex n)) :
    Option (SimpleGraph (WoodVertex n)) := woodCarryStep (n + 1) G H

private lemma exp_symm_symmDiff_and_inf {n : ℕ} (r s : TruncatedExp n) (i : Fin (n + 1)) :
    (((woodExpEquivGraph n).symm (symmDiff (woodGraph r) (woodGraph s))) i).val =
        (r i).val ^^^ (s i).val ∧
      (((woodExpEquivGraph n).symm (woodGraph r ⊓ woodGraph s)) i).val =
        (r i).val &&& (s i).val := by
  set x := (woodExpEquivGraph n).symm (symmDiff (woodGraph r) (woodGraph s))
  set c := (woodExpEquivGraph n).symm (woodGraph r ⊓ woodGraph s)
  have hxG : woodGraph x = symmDiff (woodGraph r) (woodGraph s) :=
    woodGraph_woodExpEquivGraph_symm n _
  have hcG : woodGraph c = woodGraph r ⊓ woodGraph s := woodGraph_woodExpEquivGraph_symm n _
  have hxb : (r i).val ^^^ (s i).val < 2 ^ (n + 1 - i.val) :=
    Nat.xor_lt_two_pow (r i).isLt (s i).isLt
  have hcb : (r i).val &&& (s i).val < 2 ^ (n + 1 - i.val) :=
    lt_of_le_of_lt Nat.and_le_left (r i).isLt
  refine ⟨eq_of_testBit_lt_two_pow (x i).isLt hxb fun q hq ↦ ?_,
    eq_of_testBit_lt_two_pow (c i).isLt hcb fun q hq ↦ ?_⟩
  · rw [Nat.testBit_xor]
    have hx := woodGraph_adj_superdiag_iff x i hq
    rw [hxG, _root_.symmDiff_def] at hx
    simp only [SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, woodGraph_adj_superdiag_iff _ i hq] at hx
    cases h1 : (x i).val.testBit q <;> cases h2 : (r i).val.testBit q <;>
      cases h3 : (s i).val.testBit q <;> simp_all
  · rw [Nat.testBit_land]
    have hc := woodGraph_adj_superdiag_iff c i hq
    rw [hcG, SimpleGraph.inf_adj, woodGraph_adj_superdiag_iff _ i hq,
      woodGraph_adj_superdiag_iff _ i hq] at hc
    cases h1 : (c i).val.testBit q <;> cases h2 : (r i).val.testBit q <;>
      cases h3 : (s i).val.testBit q <;> simp_all

private lemma exp_symm_woodShiftGraph {n : ℕ} (c : TruncatedExp n)
    (hlast : ∀ u : WoodVertex n, ¬ (woodGraph c).Adj u (woodVert n (Fin.last (n + 1))))
    (i : Fin (n + 1)) :
    (((woodExpEquivGraph n).symm (woodShiftGraph (woodGraph c))) i).val = 2 * (c i).val := by
  have hi := i.isLt
  set s' := (woodExpEquivGraph n).symm (woodShiftGraph (woodGraph c))
  have hs'G : woodGraph s' = woodShiftGraph (woodGraph c) := woodGraph_woodExpEquivGraph_symm n _
  have h2lt : 2 * (c i).val < 2 ^ (n + 1 - i.val) := by
    have hmsb : (c i).val.testBit (n - i.val) = false := by
      cases hb : (c i).val.testBit (n - i.val)
      · rfl
      · exfalso
        have hl : (⟨(n - i.val) + i.val + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
          Fin.ext (by simp; omega)
        have hadj := (woodGraph_adj_superdiag_iff c i (by omega)).mpr hb
        rw [hl] at hadj; exact hlast _ hadj
    have hsplit : n + 1 - i.val = (n - i.val) + 1 := by omega
    have hval : (c i).val = ofBitFun ((n - i.val) + 1) (c i).val.testBit :=
      hsplit ▸ eq_ofBitFun_of_lt_two_pow (c i).isLt
    rw [ofBitFun, Finset.sum_range_succ, hmsb] at hval
    simp only [Bool.toNat_false, zero_mul, add_zero] at hval
    have hsub : (c i).val < 2 ^ (n - i.val) := hval ▸ ofBitFun_lt_two_pow (n - i.val) _
    have hp : 2 ^ (n + 1 - i.val) = 2 * 2 ^ (n - i.val) := by rw [hsplit, pow_succ']
    omega
  refine eq_of_testBit_lt_two_pow (s' i).isLt h2lt fun q hq ↦ ?_
  change (s' i).val.testBit q = (Nat.bit false (c i).val).testBit q
  have hs := woodGraph_adj_superdiag_iff s' i hq
  rw [hs'G, woodShiftGraph_def] at hs; dsimp only at hs
  simp only [ne_eq, woodVert_inj, woodVertIdx_woodVert] at hs
  have hne : (⟨q, by omega⟩ : Fin (n + 2)) ≠ ⟨q + i.val + 1, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  rcases q with _ | q'
  · simp only [lt_self_iff_false, false_and, and_false, false_iff, Bool.not_eq_true] at hs
    exact hs.trans (Nat.testBit_bit_zero false _).symm
  · rw [Nat.testBit_bit_succ]; simp only [hne, not_false_eq_true, Nat.succ_pos, true_and] at hs
    have h1 : (⟨q' + 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨q', by omega⟩ := rfl
    have h2 : (⟨q' + 1 + i.val + 1 - 1, by omega⟩ : Fin (n + 2)) = ⟨q' + i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, woodGraph_adj_superdiag_iff c i (by omega)] at hs
    exact Bool.eq_iff_iff.mpr hs.symm

private lemma woodCarryStep_woodGraph {n : ℕ} :
    ∀ (fuel k : ℕ) (_ : fuel + k = n + 1) (r s : TruncatedExp n)
      (_ : ∀ (i : Fin (n + 1)) {q : ℕ}, q < k → (s i).val.testBit q = false),
      woodCarryStep fuel (woodGraph r) (woodGraph s) =
        if h : ∀ i : Fin (n + 1), (r i).val + (s i).val < 2 ^ (n + 1 - i.val) then
          some (woodGraph fun i ↦ ⟨(r i).val + (s i).val, h i⟩)
        else none
  | 0, k, hk, r, s, hlow => by
    have hs0 : s = 0 := by
      funext i; apply Fin.ext; rw [eq_ofBitFun_of_lt_two_pow (s i).isLt]
      exact Finset.sum_eq_zero fun q hq ↦ by
        rw [Finset.mem_range] at hq; rw [hlow i (by omega)]; simp
    subst hs0
    have hlt : ∀ i : Fin (n + 1),
        (r i).val + ((0 : TruncatedExp n) i).val < 2 ^ (n + 1 - i.val) := fun _ ↦ by simp
    have heq : (fun i : Fin (n + 1) ↦ (⟨(r i).val + ((0 : TruncatedExp n) i).val, hlt i⟩ :
        Fin (2 ^ (n + 1 - i.val)))) = r := by funext i; exact Fin.ext (by simp)
    rw [woodCarryStep, woodGraph_zero, sup_bot_eq, dite_eq_left hlt, heq]
  | fuel + 1, k, hk, r, s, hlow => by
    classical
    rw [woodCarryStep]; by_cases hdisj : woodGraph r ⊓ woodGraph s = ⊥
    · rw [ite_eq_left hdisj]
      obtain ⟨t, hmul, hG, _⟩ :=
        exists_truncMonomial_mul_of_disjoint_woodGraph (disjoint_iff.mpr hdisj)
      rw [truncMonomial_mul_eq_ite] at hmul; split_ifs at hmul with hlt
      · rw [dite_eq_left hlt, truncMonomial_injective n hmul, hG]
      · exact (truncMonomial_ne_zero n t hmul.symm).elim
    · rw [ite_eq_right hdisj]
      set c := (woodExpEquivGraph n).symm (woodGraph r ⊓ woodGraph s)
      have hcG : woodGraph c = woodGraph r ⊓ woodGraph s := woodGraph_woodExpEquivGraph_symm n _
      by_cases hlast : ∀ u : WoodVertex n, ¬ (woodGraph r ⊓ woodGraph s).Adj u
          (woodVert n (Fin.last (n + 1)))
      · rw [ite_eq_left hlast]
        set x := (woodExpEquivGraph n).symm (symmDiff (woodGraph r) (woodGraph s))
        set s' := (woodExpEquivGraph n).symm (woodShiftGraph (woodGraph c))
        have hs'_val := exp_symm_woodShiftGraph c (hcG.symm ▸ hlast)
        have hlow' : ∀ (i : Fin (n + 1)) {q : ℕ}, q < k + 1 → (s' i).val.testBit q = false := by
          intro i q hq; rw [hs'_val i]; change (Nat.bit false (c i).val).testBit q = false
          cases q with
          | zero => exact Nat.testBit_bit_zero false _
          | succ q' =>
            rw [Nat.testBit_bit_succ, (exp_symm_symmDiff_and_inf r s i).2, Nat.testBit_land,
              hlow i (by omega), Bool.and_false]
        have hsum_eq : ∀ i : Fin (n + 1), (x i).val + (s' i).val = (r i).val + (s i).val :=
          fun i ↦ by rw [(exp_symm_symmDiff_and_inf r s i).1, hs'_val i,
            (exp_symm_symmDiff_and_inf r s i).2, ← add_eq_xor_add_two_mul_and]
        rw [← woodGraph_woodExpEquivGraph_symm n (symmDiff (woodGraph r) (woodGraph s)), ← hcG,
          ← woodGraph_woodExpEquivGraph_symm n (woodShiftGraph (woodGraph c)),
          woodCarryStep_woodGraph fuel (k + 1) (by omega) x s' hlow']
        by_cases hlt : ∀ i : Fin (n + 1), (r i).val + (s i).val < 2 ^ (n + 1 - i.val)
        · have hlt' : ∀ i : Fin (n + 1), (x i).val + (s' i).val < 2 ^ (n + 1 - i.val) :=
            fun i ↦ (hsum_eq i).symm ▸ hlt i
          rw [dite_eq_left hlt, dite_eq_left hlt']; congr 2; funext i; exact Fin.ext (hsum_eq i)
        · rw [dite_eq_right hlt, dite_eq_right fun h' ↦ hlt fun i ↦ hsum_eq i ▸ h' i]
      · rw [ite_eq_right hlast, dite_eq_right fun hlt ↦ ?_]
        push Not at hlast; obtain ⟨u, hc_adj⟩ := hlast
        have hu_lt : (woodVertIdx u).val < n + 1 := by
          have := (woodVertIdx u).isLt
          have hne : (woodVertIdx u).val ≠ n + 1 := fun heq ↦ hc_adj.1.1 (by
            rw [← woodVert_woodVertIdx u]; congr 1; exact Fin.ext heq)
          omega
        let i₀ : Fin (n + 1) := ⟨n - (woodVertIdx u).val, by omega⟩
        have hc_bit : (c i₀).val.testBit (woodVertIdx u).val = true := by
          refine (woodGraph_adj_superdiag_iff c i₀ (by dsimp [i₀]; omega)).mp ?_
          rw [woodVert_woodVertIdx u, show woodVert n ⟨(woodVertIdx u).val + i₀.val + 1,
            by dsimp [i₀]; omega⟩ = woodVert n (Fin.last (n + 1)) from
            congrArg (woodVert n) (Fin.ext (by dsimp [i₀]; omega)), hcG]
          exact hc_adj
        rw [(exp_symm_symmDiff_and_inf r s i₀).2, Nat.testBit_land, Bool.and_eq_true] at hc_bit
        have hr_ge := Nat.ge_two_pow_of_testBit hc_bit.1
        have hs_ge := Nat.ge_two_pow_of_testBit hc_bit.2
        have hbound := hlt i₀
        have hpow : 2 ^ (n + 1 - i₀.val) = 2 * 2 ^ (woodVertIdx u).val := by
          rw [show n + 1 - i₀.val = (woodVertIdx u).val + 1 by dsimp [i₀]; omega, pow_succ']
        omega

/-- **Yearwood's graph-carry correspondence**: `woodCarryMul` on `woodGraph r` and `woodGraph s`
agrees with dyadic exponent addition with truncation overflow. -/
theorem woodCarryMul_woodGraph {n : ℕ} (r s : TruncatedExp n) :
    woodCarryMul (woodGraph r) (woodGraph s) =
      if h : ∀ i : Fin (n + 1), (r i).val + (s i).val < 2 ^ (n + 1 - i.val) then
        some (woodGraph fun i ↦ ⟨(r i).val + (s i).val, h i⟩)
      else none :=
  woodCarryStep_woodGraph (n + 1) 0 (by omega) r s fun _ _ hq ↦ (Nat.not_lt_zero _ hq).elim

/-- Yearwood's truncated graph algebra on $\{2^0, 2^1, \dots, 2^{n+1}\}$: finite formal
$\mathbb{F}_2$-linear combinations of simple graphs endowed with carry-multiplication
`woodCarryMul`. -/
@[ext]
structure WoodGraphAlgebra (n : ℕ) where
  /-- Underlying formal $\mathbb{F}_2$-linear combination of simple graphs on `WoodVertex n`. -/
  toFinsupp : SimpleGraph (WoodVertex n) →₀ ZMod 2

namespace WoodGraphAlgebra
section Instances
variable {n : ℕ}

/-- Carry-product of two weighted graph basis elements in `WoodGraphAlgebra n`. -/
noncomputable def basisMul (G H : SimpleGraph (WoodVertex n)) (c d : ZMod 2) :
    SimpleGraph (WoodVertex n) →₀ ZMod 2 :=
  match woodCarryMul G H with
  | some K => Finsupp.single K (c * d)
  | none => 0

/-- Additive commutative group structure on `WoodGraphAlgebra n`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WoodGraphAlgebra n) where
  add a b := ⟨a.1 + b.1⟩
  zero := ⟨0⟩
  neg a := ⟨-a.1⟩
  sub a b := ⟨a.1 - b.1⟩
  nsmul k a := ⟨k • a.1⟩
  zsmul k a := ⟨k • a.1⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext1; exact zero_smul _ _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul_zero' _ := by ext1; exact zero_smul _ _
  zsmul_succ' _ _ := by ext1; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext1; exact SubNegMonoid.zsmul_neg' _ _

/-- `ZMod 2`-module structure on `WoodGraphAlgebra n`. -/
noncomputable instance instModuleZMod : Module (ZMod 2) (WoodGraphAlgebra n) where
  smul c a := ⟨c • a.1⟩
  one_smul _ := by ext1; exact one_smul _ _
  mul_smul _ _ _ := by ext1; exact mul_smul _ _ _
  smul_zero _ := by ext1; exact smul_zero _
  smul_add _ _ _ := by ext1; exact smul_add _ _ _
  add_smul _ _ _ := by ext1; exact add_smul _ _ _
  zero_smul _ := by ext1; exact zero_smul _ _

/-- Multiplicative identity of `WoodGraphAlgebra n` (the empty graph $\bot$). -/
noncomputable instance instOne : One (WoodGraphAlgebra n) := ⟨⟨Finsupp.single ⊥ 1⟩⟩
/-- Bilinear graph-carry multiplication on `WoodGraphAlgebra n`. -/
noncomputable instance instMul : Mul (WoodGraphAlgebra n) :=
  ⟨fun a b ↦ ⟨a.1.sum fun G c ↦ b.1.sum fun H d ↦ basisMul G H c d⟩⟩

private noncomputable def toTrunc (a : WoodGraphAlgebra n) : Truncated n :=
  (truncLinearEquivGraphFinsupp n).symm a.toFinsupp
private lemma toTrunc_injective : Function.Injective (toTrunc (n := n)) := fun _ _ h ↦
  WoodGraphAlgebra.ext ((truncLinearEquivGraphFinsupp n).symm.injective h)
private lemma toTrunc_zero : toTrunc (0 : WoodGraphAlgebra n) = 0 :=
  map_zero (truncLinearEquivGraphFinsupp n).symm
private lemma toTrunc_add (a b : WoodGraphAlgebra n) : toTrunc (a + b) = toTrunc a + toTrunc b :=
  map_add (truncLinearEquivGraphFinsupp n).symm a.1 b.1
private lemma toTrunc_smul (c : ZMod 2) (a : WoodGraphAlgebra n) :
    toTrunc (c • a) = c • toTrunc a := map_smul (truncLinearEquivGraphFinsupp n).symm c a.1
private lemma toTrunc_one : toTrunc (1 : WoodGraphAlgebra n) = 1 := by
  change (truncLinearEquivGraphFinsupp n).symm (Finsupp.single ⊥ 1) = 1
  rw [truncLinearEquivGraphFinsupp_symm_single, one_smul, ← woodGraph_zero n,
    woodExpEquivGraph_symm_woodGraph, truncMonomial_zero]
private lemma basisMul_zero_left (G H : SimpleGraph (WoodVertex n)) (d : ZMod 2) :
    basisMul G H 0 d = 0 := by simp only [basisMul, zero_mul]; cases woodCarryMul G H <;> simp
private lemma basisMul_zero_right (G : SimpleGraph (WoodVertex n)) (c : ZMod 2)
    (H : SimpleGraph (WoodVertex n)) :
    basisMul G H c 0 = 0 := by simp only [basisMul, mul_zero]; cases woodCarryMul G H <;> simp

private lemma toTrunc_mul (a b : WoodGraphAlgebra n) :
    toTrunc (a * b) = toTrunc a * toTrunc b := by
  change (truncLinearEquivGraphFinsupp n).symm
      (a.1.sum fun G c ↦ b.1.sum fun H d ↦ basisMul G H c d) =
    (truncLinearEquivGraphFinsupp n).symm a.1 * (truncLinearEquivGraphFinsupp n).symm b.1
  have hsingle : ∀ (G H : SimpleGraph (WoodVertex n)) (c d : ZMod 2),
      (truncLinearEquivGraphFinsupp n).symm (basisMul G H c d) =
        (truncLinearEquivGraphFinsupp n).symm (Finsupp.single G c) *
          (truncLinearEquivGraphFinsupp n).symm (Finsupp.single H d) := by
    intro G H c d
    obtain ⟨r, rfl⟩ := woodGraph_surjective n G; obtain ⟨s, rfl⟩ := woodGraph_surjective n H
    rw [truncLinearEquivGraphFinsupp_symm_single, truncLinearEquivGraphFinsupp_symm_single,
      woodExpEquivGraph_symm_woodGraph, woodExpEquivGraph_symm_woodGraph,
      smul_mul_assoc, mul_smul_comm, smul_smul, truncMonomial_mul_eq_ite]
    simp only [basisMul, woodCarryMul_woodGraph]; split_ifs with hlt
    · rw [truncLinearEquivGraphFinsupp_symm_single, woodExpEquivGraph_symm_woodGraph]
    · simp
  classical
  induction a.1 using Finsupp.induction with
  | zero => simp
  | @single_add G c f hG hc ih =>
    have h0L : ∀ G', (b.1.sum fun H d ↦ basisMul G' H 0 d) = 0 := fun _ ↦ by
      simp [basisMul_zero_left]
    rw [Finsupp.sum_add_index' h0L (fun G' c₁ c₂ ↦ by
      simp only [Finsupp.sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun H _ ↦ by
        simp only [basisMul]; cases woodCarryMul G' H <;> simp [add_mul])]
    rw [map_add, map_add, add_mul, ih, Finsupp.sum_single_index (h0L G)]; congr 1
    induction b.1 using Finsupp.induction with
    | zero => simp
    | @single_add H d g hH hd ihb =>
      rw [Finsupp.sum_add_index' (basisMul_zero_right G c) (fun H' d₁ d₂ ↦ by
        simp only [basisMul]; cases woodCarryMul G H' <;> simp [mul_add])]
      rw [map_add, map_add, mul_add, ihb,
        Finsupp.sum_single_index (h := fun H' d' ↦ basisMul G H' c d') (basisMul_zero_right G c H),
        hsingle]

/-- Commutative ring structure on Yearwood's truncated graph algebra `WoodGraphAlgebra n`. -/
noncomputable instance instCommRing : CommRing (WoodGraphAlgebra n) where
  __ := instAddCommGroup
  __ := instOne
  __ := instMul
  left_distrib a b c := by
    apply toTrunc_injective; rw [toTrunc_mul, toTrunc_add, toTrunc_add, toTrunc_mul, toTrunc_mul,
      mul_add]
  right_distrib a b c := by
    apply toTrunc_injective; rw [toTrunc_mul, toTrunc_add, toTrunc_add, toTrunc_mul, toTrunc_mul,
      add_mul]
  zero_mul a := by apply toTrunc_injective; rw [toTrunc_mul, toTrunc_zero, zero_mul]
  mul_zero a := by apply toTrunc_injective; rw [toTrunc_mul, toTrunc_zero, mul_zero]
  mul_assoc a b c := by
    apply toTrunc_injective; rw [toTrunc_mul, toTrunc_mul, toTrunc_mul, toTrunc_mul, mul_assoc]
  one_mul a := by apply toTrunc_injective; rw [toTrunc_mul, toTrunc_one, one_mul]
  mul_one a := by apply toTrunc_injective; rw [toTrunc_mul, toTrunc_one, mul_one]
  mul_comm a b := by apply toTrunc_injective; rw [toTrunc_mul, toTrunc_mul, mul_comm]

/-- Canonical $\mathbb{F}_2$-algebra structure on `WoodGraphAlgebra n`. -/
noncomputable instance instAlgebraZMod : Algebra (ZMod 2) (WoodGraphAlgebra n) :=
  Algebra.ofModule
    (fun c a b ↦ by
      apply toTrunc_injective; rw [toTrunc_smul, toTrunc_mul, toTrunc_mul, toTrunc_smul,
        smul_mul_assoc])
    (fun c a b ↦ by
      apply toTrunc_injective; rw [toTrunc_smul, toTrunc_mul, toTrunc_mul, toTrunc_smul,
        mul_smul_comm])

/-- Basis embedding of a single simple graph $G$ into `WoodGraphAlgebra n`. -/
noncomputable def ofGraph (G : SimpleGraph (WoodVertex n)) : WoodGraphAlgebra n :=
  ⟨Finsupp.single G 1⟩
lemma ofGraph_def (G : SimpleGraph (WoodVertex n)) : ofGraph G = ⟨Finsupp.single G 1⟩ := by rfl

end Instances
end WoodGraphAlgebra

/-- **Yearwood's truncated graph algebra isomorphism**: `WoodGraphAlgebra n` equipped with
`woodCarryMul` is isomorphic as an $\mathbb{F}_2$-algebra to $\mathcal{A}_*(n)$. -/
noncomputable def woodGraphAlgebraEquiv (n : ℕ) : WoodGraphAlgebra n ≃ₐ[ZMod 2] Truncated n :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun a ↦ (truncLinearEquivGraphFinsupp n).symm a.toFinsupp
      invFun := fun x ↦ ⟨truncLinearEquivGraphFinsupp n x⟩
      left_inv := fun a ↦
        WoodGraphAlgebra.ext ((truncLinearEquivGraphFinsupp n).apply_symm_apply a.toFinsupp)
      right_inv := fun x ↦ (truncLinearEquivGraphFinsupp n).symm_apply_apply x
      map_add' := WoodGraphAlgebra.toTrunc_add
      map_smul' := WoodGraphAlgebra.toTrunc_smul }
    WoodGraphAlgebra.toTrunc_one WoodGraphAlgebra.toTrunc_mul
@[simp] theorem woodGraphAlgebraEquiv_ofGraph (n : ℕ) (G : SimpleGraph (WoodVertex n)) :
    woodGraphAlgebraEquiv n (WoodGraphAlgebra.ofGraph G) =
      truncMonomial n ((woodExpEquivGraph n).symm G) := by
  change (truncLinearEquivGraphFinsupp n).symm (Finsupp.single G 1) = _
  rw [truncLinearEquivGraphFinsupp_symm_single, one_smul]
@[simp] theorem woodGraphAlgebraEquiv_symm_truncMonomial (n : ℕ) (r : TruncatedExp n) :
    (woodGraphAlgebraEquiv n).symm (truncMonomial n r) = WoodGraphAlgebra.ofGraph (woodGraph r) :=
  WoodGraphAlgebra.ext (truncLinearEquivGraphFinsupp_truncMonomial n r)

/-! ### 8. Concrete Examples in $\mathcal{A}_*(2)$ and $\mathcal{A}_*(3)$ -/

/-- Exponent tuple of $\xi_2 \in \mathcal{A}_*(2)$. -/
def exEdge2a : TruncatedExp 2 := edgeExp 2 2 0 (by decide) (by decide)
@[simp] theorem truncMonomial_exEdge2a : truncMonomial 2 exEdge2a = xiTrunc 2 2 := by
  simp [exEdge2a]
/-- Wood's graph of $\xi_2 \in \mathcal{A}_*(2)$ is the single edge connecting $1$ and $4$. -/
theorem woodGraph_exEdge2a :
    woodGraph exEdge2a = SimpleGraph.edge (woodVert 2 0) (woodVert 2 2) :=
  woodGraph_edgeExp 2 2 0 (by decide) (by decide)

/-- Exponent tuple of $\xi_3^2 \in \mathcal{A}_*(3)$. -/
def exEdge2b : TruncatedExp 3 := edgeExp 3 3 1 (by decide) (by decide)
@[simp] theorem truncMonomial_exEdge2b : truncMonomial 3 exEdge2b = xiTrunc 3 3 ^ 2 := by
  simp [exEdge2b]
/-- Wood's graph of $\xi_3^2 \in \mathcal{A}_*(3)$ is the single edge connecting $2$ and $16$. -/
theorem woodGraph_exEdge2b :
    woodGraph exEdge2b = SimpleGraph.edge (woodVert 3 1) (woodVert 3 4) :=
  woodGraph_edgeExp 3 3 1 (by decide) (by decide)

/-- Exponent tuple $(6, 1, 1)$ of $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$. -/
def exMult2a : TruncatedExp 2
  | ⟨0, _⟩ => ⟨6, by norm_num⟩
  | ⟨1, _⟩ => ⟨1, by norm_num⟩
  | ⟨2, _⟩ => ⟨1, by norm_num⟩
@[simp] theorem truncMonomial_exMult2a :
    truncMonomial 2 exMult2a = xiTrunc 2 1 ^ 6 * xiTrunc 2 2 * xiTrunc 2 3 := by
  rw [truncMonomial_def, Fin.prod_univ_three]; simp [exMult2a, mul_assoc]
/-- The directed arc set of $(\xi_1^6 \xi_2 \xi_3)^{\mathrm{dir}}$ in $\mathcal{A}_*(2)$ consists of
$(1, 4), (1, 8), (2, 4), (4, 8)$. -/
theorem arcSet_woodDigraph_exMult2a :
    (woodDigraph exMult2a).arcSet =
      {(woodVert 2 0, woodVert 2 2), (woodVert 2 0, woodVert 2 3),
        (woodVert 2 1, woodVert 2 2), (woodVert 2 2, woodVert 2 3)} := by
  ext ⟨u, v⟩; rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
  generalize woodVertIdx u = j, woodVertIdx v = k
  simp only [Digraph.mem_arcSet_iff, woodDigraph_adj_woodVert, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, woodVert_inj]
  revert j k; decide
/-- The undirected edge set of $\xi_1^6 \xi_2 \xi_3 \in \mathcal{A}_*(2)$ consists of
$\{1, 4\}, \{1, 8\}, \{2, 4\}, \{4, 8\}$. -/
theorem edgeFinset_woodGraph_exMult2a :
    (woodGraph exMult2a).edgeFinset =
      {s(woodVert 2 0, woodVert 2 2), s(woodVert 2 0, woodVert 2 3),
        s(woodVert 2 1, woodVert 2 2), s(woodVert 2 2, woodVert 2 3)} := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
  generalize woodVertIdx u = j, woodVertIdx v = k
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, woodGraph_adj_woodVert,
    Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk, woodVert_inj]
  revert j k; decide

/-- Exponent tuple $(15, 0, 2, 0)$ of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$. -/
def exMult2b : TruncatedExp 3
  | ⟨0, _⟩ => ⟨15, by norm_num⟩
  | ⟨1, _⟩ => ⟨0, by norm_num⟩
  | ⟨2, _⟩ => ⟨2, by norm_num⟩
  | ⟨3, _⟩ => ⟨0, by norm_num⟩
@[simp] theorem truncMonomial_exMult2b :
    truncMonomial 3 exMult2b = xiTrunc 3 1 ^ 15 * xiTrunc 3 3 ^ 2 := by
  rw [truncMonomial_def, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [exMult2b]
/-- The directed arc set of $(\xi_1^{15} \xi_3^2)^{\mathrm{dir}}$ in $\mathcal{A}_*(3)$ consists of
$(1, 2), (2, 4), (4, 8), (8, 16), (2, 16)$. -/
theorem arcSet_woodDigraph_exMult2b :
    (woodDigraph exMult2b).arcSet =
      {(woodVert 3 0, woodVert 3 1), (woodVert 3 1, woodVert 3 2),
        (woodVert 3 2, woodVert 3 3), (woodVert 3 3, woodVert 3 4),
        (woodVert 3 1, woodVert 3 4)} := by
  ext ⟨u, v⟩; rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
  generalize woodVertIdx u = j, woodVertIdx v = k
  simp only [Digraph.mem_arcSet_iff, woodDigraph_adj_woodVert, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, woodVert_inj]
  revert j k; decide
/-- The undirected edge set of $\xi_1^{15} \xi_3^2 \in \mathcal{A}_*(3)$ consists of
$\{1, 2\}, \{2, 4\}, \{4, 8\}, \{8, 16\}, \{2, 16\}$. -/
theorem edgeFinset_woodGraph_exMult2b :
    (woodGraph exMult2b).edgeFinset =
      {s(woodVert 3 0, woodVert 3 1), s(woodVert 3 1, woodVert 3 2),
        s(woodVert 3 2, woodVert 3 3), s(woodVert 3 3, woodVert 3 4),
        s(woodVert 3 1, woodVert 3 4)} := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  rw [← woodVert_woodVertIdx u, ← woodVert_woodVertIdx v]
  generalize woodVertIdx u = j, woodVertIdx v = k
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, woodGraph_adj_woodVert,
    Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk, woodVert_inj]
  revert j k; decide

/-- In $\mathcal{A}_*(3)$, the top class $\Delta$ equals $\xi_1^{15} \xi_2^7 \xi_3^3 \xi_4$ and its
Wood graph is the complete graph on $5$ vertices with $10$ edges. -/
theorem topClass_three_and_card_edges :
    topClass 3 = xiTrunc 3 1 ^ 15 * xiTrunc 3 2 ^ 7 * xiTrunc 3 3 ^ 3 * xiTrunc 3 4 ∧
      #(woodGraph (topExp 3)).edgeFinset = 10 := by
  refine ⟨?_, ?_⟩
  · rw [topClass_def, truncMonomial_def,
      show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp [mul_assoc]
  · rw [card_edgeFinset_woodGraph, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    decide

end Papers.arxiv_2106_03729
