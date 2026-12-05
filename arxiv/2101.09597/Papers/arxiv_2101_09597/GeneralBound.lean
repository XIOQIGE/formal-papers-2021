module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Giorgis Petridis, "Almost
   orthogonal subsets of vector spaces over finite fields", arXiv:2101.09597,
   https://arxiv.org/abs/2101.09597, DOI: https://doi.org/10.1016/j.ejc.2022.103515. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2101_09597.CharacterSums
public import Papers.arxiv_2101_09597.Defs
public import Papers.arxiv_2101_09597.GraphTheory

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Upper Bound for $(k, 2)$-Orthogonal Sets over Finite Fields

This module formalizes the general Turán–character-sum upper bound for $(k, 2)$-orthogonal
subsets of $\mathbb{F}_q^n$ from `arXiv:2101.09597` (Ali Mohammadi and Giorgis Petridis,
*Almost orthogonal subsets of vector spaces over finite fields*), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2101_09597.thm_k2OS_unrestricted_counterexample`: genuine-carrier
  counterexample over $\mathbb{F}_3^2$ with $q = 3$, $k = 5$, the standard dot-product form, and
  $S = \{(1, 0)\}$, showing that the divided bound fails when $k > q$.
* `Papers.arxiv_2101_09597.natCard_edgeSet_nonOrthGraph_le`,
  `Papers.arxiv_2101_09597.le_natCard_edgeSet_compl_nonOrthGraph`,
  `Papers.arxiv_2101_09597.two_mul_natCard_edgeSet_compl_le_orthPairCount`, and
  `Papers.arxiv_2101_09597.le_orthPairCount_self_of_isKLOrthogonal`: Turán and complement-edge
  estimates on `nonOrthGraph B S` and `orthPairCount B S S`.
* `Papers.arxiv_2101_09597.sq_card_div_sub_le_card_mul_sqrt_of_isKLOrthogonal`,
  `Papers.arxiv_2101_09597.sq_card_div_sub_le_card_mul_rpow_of_isKLOrthogonal`,
  `Papers.arxiv_2101_09597.sub_add_one_mul_card_le_sqrt_of_isKLOrthogonal`, and
  `Papers.arxiv_2101_09597.sub_add_one_mul_card_le_of_isKLOrthogonal`: unconditional
  division-free quadratic and linear bounds valid for all finite fields and all $k \ge 2$.
* `Papers.arxiv_2101_09597.card_le_div_of_isKLOrthogonal_k_two`,
  `Papers.arxiv_2101_09597.card_le_sqrt_of_isKLOrthogonal_k_two`,
  `Papers.arxiv_2101_09597.card_le_of_isKLOrthogonal_k_two`, and
  `Papers.arxiv_2101_09597.maxKLOrthogonalCard_k_two_le`: the repaired general upper bound for
  $2 \le k \le q$ and its extremal consequence for $\mathcal{S}_{k,2}$.

## Source correspondence

* Section 2, Theorem 2.3 `` (`main.tex` lines 313–324):
  `thm_k2OS_unrestricted_counterexample`, `card_le_of_isKLOrthogonal_k_two`,
  `maxKLOrthogonalCard_k_two_le`.
* Section 7 (`main.tex` lines 1244–1261): `natCard_edgeSet_nonOrthGraph_le`,
  `le_natCard_edgeSet_compl_nonOrthGraph`, `two_mul_natCard_edgeSet_compl_le_orthPairCount`,
  `le_orthPairCount_self_of_isKLOrthogonal`,
  `sq_card_div_sub_le_card_mul_sqrt_of_isKLOrthogonal`,
  `sq_card_div_sub_le_card_mul_rpow_of_isKLOrthogonal`,
  `sub_add_one_mul_card_le_of_isKLOrthogonal`, `card_le_div_of_isKLOrthogonal_k_two`.

## Formalization Notes

* Theorem 2.3 `` (`main.tex` lines 313–319 & 1257–1260): the proof establishes
  the unconditional inequality $|S|^2 / (k - 1) - |S|^2 / q - |S| \le |S| q^{n/2}$ (equivalently,
  $(q - k + 1)|S| \le q(k - 1)(q^{n/2} + 1)$) for all $k \ge 2$, then divides by
  $1/(k - 1) - 1/q = (q - k + 1)/(q(k - 1))$. That coefficient is positive iff $k \le q$: at
  $k = q + 1$ the denominator $q - k + 1$ vanishes, and for $k \ge q + 2$ it is negative so
  dividing reverses the inequality (e.g., $q = 3$, $n = 2$, $k = 5$, $S = \{(1, 0)\}$ gives
  $|S| = 1$ whereas $(4 + 16/(-1))(3 + 1) = -48$, certified by
  `thm_k2OS_unrestricted_counterexample`). Adding $k \le q$ repairs Theorem 2.3 sharply
  (`card_le_of_isKLOrthogonal_k_two`), and the proof holds over arbitrary finite fields.
-/

public section

namespace Papers.arxiv_2101_09597

open LinearMap (BilinForm)

/-! ### Counterexample to the unrestricted divided bound when $k > q$ -/

/-- Counterexample showing that without $k \le |F|$, the divided bound
$|S| \le (k - 1 + (k - 1)^2 / (|F| - k + 1))(|F|^{n/2} + 1)$ fails under all standing
assumptions: for $F = \mathbb{Z}/3\mathbb{Z}$ ($q = 3$ an odd prime power), $n = 2$, $k = 5$,
the symmetric non-degenerate dot-product form, and $S = \{(1, 0)\}$, $S$ is $(5, 2)$-orthogonal
and $q - k + 1 = -1 \ne 0$, yet $|S| = 1$ while the right-hand side equals $-48$. -/
theorem thm_k2OS_unrestricted_counterexample :
    let S : Finset (Fin 2 → ZMod 3) := {![1, 0]}
    IsPrimePow (Fintype.card (ZMod 3)) ∧ Odd (Fintype.card (ZMod 3)) ∧ 2 ≤ (5 : ℕ) ∧
      (dotProductForm (ZMod 3) 2).IsSymm ∧ (dotProductForm (ZMod 3) 2).Nondegenerate ∧
      IsKLOrthogonal (dotProductForm (ZMod 3) 2) 5 2 (S : Set (Fin 2 → ZMod 3)) ∧
      ((Fintype.card (ZMod 3) : ℝ) - 5 + 1 ≠ 0) ∧
      ¬ ((S.card : ℝ) ≤
        ((5 : ℝ) - 1 + ((5 : ℝ) - 1) ^ 2 / ((Fintype.card (ZMod 3) : ℝ) - 5 + 1)) *
          ((Fintype.card (ZMod 3) : ℝ) ^ ((2 : ℝ) / 2) + 1)) := by
  dsimp only
  have hcardF : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨by rw [hcardF]; exact Nat.prime_three.isPrimePow, by rw [hcardF]; decide, by decide,
    isSymm_dotProductForm 2, nondegenerate_dotProductForm (ZMod 3) 2, ?_,
    by rw [hcardF]; norm_num, by rw [Finset.card_singleton, hcardF]; norm_num⟩
  rw [isKLOrthogonal_iff]
  refine ⟨fun v hv hv0 ↦ ?_, fun T hTS hTcard ↦ ?_⟩
  · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hv
    subst hv; exact one_ne_zero (congr_fun hv0 0)
  · have hle := Finset.card_le_card (Finset.coe_subset.mp hTS)
    rw [Finset.card_singleton] at hle; omega

/-! ### Non-orthogonality graph edge bounds and ordered orthogonal pairs -/

private lemma two_mul_card_edgeFinset_add_compl {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card =
      Fintype.card W * (Fintype.card W - 1) := by
  classical
  rw [SimpleGraph.two_mul_card_edgeFinset, SimpleGraph.two_mul_card_edgeFinset]
  let E₁ : Finset (W × W) := Finset.univ.filter fun p ↦ G.Adj p.1 p.2
  let E₂ : Finset (W × W) := Finset.univ.filter fun p ↦ Gᶜ.Adj p.1 p.2
  change E₁.card + E₂.card = Fintype.card W * (Fintype.card W - 1)
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.compl_adj] at hp1 hp2
    exact hp2.2 hp1
  have hunion : E₁ ∪ E₂ = (Finset.univ : Finset W).offDiag := by
    ext ⟨x, y⟩
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.compl_adj, Finset.mem_offDiag]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ha.ne) And.left, fun hne ↦
      if hadj : G.Adj x y then Or.inl hadj else Or.inr ⟨hne, hadj⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card, Finset.card_univ]
  rcases Fintype.card W with _ | m
  · rfl
  · have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_sub_cancel]

private lemma card_edgeFinset_compl_eq_real {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (Gᶜ.edgeFinset.card : ℝ) =
      (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1) / 2 - (G.edgeFinset.card : ℝ) := by
  have hreal : (2 : ℝ) * (G.edgeFinset.card : ℝ) + 2 * (Gᶜ.edgeFinset.card : ℝ) =
      ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_edgeFinset_add_compl G
  have hcast : ((Fintype.card W * (Fintype.card W - 1) : ℕ) : ℝ) =
      (Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1) := by
    rcases eq_or_ne (Fintype.card W) 0 with h0 | hne
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hne), Nat.cast_one]
  rw [hcast] at hreal; linarith

private lemma cast_sub_one_pos {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (k : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- For $k \ge 2$ and any finite $(k, 2)$-orthogonal subset $S$ with respect to a symmetric
bilinear form $B$, `nonOrthGraph B S` has at most $\frac{k - 2}{k - 1}\frac{|S|^2}{2}$ edges. -/
theorem natCard_edgeSet_nonOrthGraph_le {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} (hB : B.IsSymm) {S : Finset V} {k : ℕ} (hk : 2 ≤ k)
    (hS : IsKLOrthogonal B k 2 (S : Set V)) :
    (Nat.card (nonOrthGraph B S).edgeSet : ℝ) ≤
      ((k : ℝ) - 2) / ((k : ℝ) - 1) * ((S.card : ℝ) ^ 2 / 2) := by
  classical
  have hcf : (nonOrthGraph B S).CliqueFree ((k - 1) + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact cliqueFree_nonOrthGraph_of_isKLOrthogonal hB hS
  have hturan := card_edgeFinset_le_of_cliqueFree (nonOrthGraph B S) (by omega : 1 ≤ k - 1) hcf
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  rw [Fintype.card_coe, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hturan
  refine hturan.trans_eq ?_
  congr 1; field_simp [(cast_sub_one_pos hk).ne']; ring

/-- For $k \ge 2$ and any finite $(k, 2)$-orthogonal subset $S$ with respect to a symmetric
bilinear form $B$, `(nonOrthGraph B S)ᶜ` has at least $\frac{|S|^2}{2(k - 1)} - \frac{|S|}{2}$
edges. -/
theorem le_natCard_edgeSet_compl_nonOrthGraph {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} (hB : B.IsSymm) {S : Finset V} {k : ℕ} (hk : 2 ≤ k)
    (hS : IsKLOrthogonal B k 2 (S : Set V)) :
    (S.card : ℝ) ^ 2 / (2 * ((k : ℝ) - 1)) - (S.card : ℝ) / 2 ≤
      (Nat.card (nonOrthGraph B S)ᶜ.edgeSet : ℝ) := by
  classical
  have hedge := natCard_edgeSet_nonOrthGraph_le hB hk hS
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at hedge ⊢
  rw [card_edgeFinset_compl_eq_real (nonOrthGraph B S), Fintype.card_coe]
  have hident : (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 -
      ((k : ℝ) - 2) / ((k : ℝ) - 1) * ((S.card : ℝ) ^ 2 / 2) =
      (S.card : ℝ) ^ 2 / (2 * ((k : ℝ) - 1)) - (S.card : ℝ) / 2 := by
    field_simp [(cast_sub_one_pos hk).ne']; ring
  linarith

/-- For a symmetric bilinear form $B$ and finite subset $S$, every edge of `(nonOrthGraph B S)ᶜ`
contributes two ordered orthogonal pairs to `orthPairCount B S S`. -/
theorem two_mul_natCard_edgeSet_compl_le_orthPairCount {F V : Type*} [CommRing F]
    [AddCommGroup V] [Module F V] {B : BilinForm F V} (hB : B.IsSymm) (S : Finset V) :
    2 * Nat.card (nonOrthGraph B S)ᶜ.edgeSet ≤ orthPairCount B S S := by
  classical
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, SimpleGraph.two_mul_card_edgeFinset,
    orthPairCount_def]
  let emb : S × S ↪ V × V := ⟨fun p ↦ (p.1.1, p.2.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    injection h with ha hb; exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)⟩
  rw [← Finset.card_map emb]
  refine Finset.card_le_card fun q hq ↦ ?_
  rcases Finset.mem_map.mp hq with ⟨⟨x, y⟩, hxy, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj,
    nonOrthGraph_adj_iff hB] at hxy
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨x.2, y.2⟩,
    not_not.mp fun hne0 ↦ hxy.2 ⟨hxy.1, hne0⟩⟩

/-- Combining Turán's bound on `nonOrthGraph B S` with `2 |E(G^c)| ≤ O(S, S)` yields
$\frac{|S|^2}{k - 1} - |S| \le O(S, S)$ for every finite $(k, 2)$-orthogonal set $S$. -/
theorem le_orthPairCount_self_of_isKLOrthogonal {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {B : BilinForm F V} (hB : B.IsSymm) {S : Finset V} {k : ℕ} (hk : 2 ≤ k)
    (hS : IsKLOrthogonal B k 2 (S : Set V)) :
    (S.card : ℝ) ^ 2 / ((k : ℝ) - 1) - (S.card : ℝ) ≤ (orthPairCount B S S : ℝ) := by
  have hcompl := le_natCard_edgeSet_compl_nonOrthGraph hB hk hS
  have horth :
      (2 : ℝ) * (Nat.card (nonOrthGraph B S)ᶜ.edgeSet : ℝ) ≤ (orthPairCount B S S : ℝ) := by
    exact_mod_cast two_mul_natCard_edgeSet_compl_le_orthPairCount hB S
  have htwice : 2 * ((S.card : ℝ) ^ 2 / (2 * ((k : ℝ) - 1)) - (S.card : ℝ) / 2) =
      (S.card : ℝ) ^ 2 / ((k : ℝ) - 1) - (S.card : ℝ) := by
    field_simp [(cast_sub_one_pos hk).ne']
  linarith

/-! ### Division-free bounds and the repaired general $(k, 2)$-orthogonal bound -/

private lemma sqrt_pow_eq_rpow_half {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = x ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; ring

/-- Unconditional quadratic-linear inequality for $(k, 2)$-orthogonal sets in $F^n$: for any
finite field $F$, $k \ge 2$, non-degenerate symmetric bilinear form $B$ on $F^n$, and
$(k, 2)$-orthogonal set $S \subseteq F^n$,
$\frac{|S|^2}{k - 1} - \frac{|S|^2}{|F|} - |S| \le |S|\sqrt{|F|^n}$. -/
theorem sq_card_div_sub_le_card_mul_sqrt_of_isKLOrthogonal {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    (S.card : ℝ) ^ 2 / ((k : ℝ) - 1) - (S.card : ℝ) ^ 2 / (Fintype.card F : ℝ) - (S.card : ℝ) ≤
      (S.card : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ n) := by
  have hlow := le_orthPairCount_self_of_isKLOrthogonal hBsymm hk hS
  have hdisc := (abs_le.mp (abs_orthPairCount_sub_le hBnd S S)).2
  have hsqrt :
      Real.sqrt ((S.card : ℝ) * (S.card : ℝ) * (Fintype.card F : ℝ) ^ n) =
        (S.card : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ n) := by
    have hsq : (S.card : ℝ) * (S.card : ℝ) * (Fintype.card F : ℝ) ^ n =
        (S.card : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ n := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsqrt, show (S.card : ℝ) * (S.card : ℝ) = (S.card : ℝ) ^ 2 by ring] at hdisc
  linarith

/-- Real-exponent (`rpow`) formulation of `sq_card_div_sub_le_card_mul_sqrt_of_isKLOrthogonal`:
$\frac{|S|^2}{k - 1} - \frac{|S|^2}{|F|} - |S| \le |S| |F|^{n/2}$ for all $k \ge 2$. -/
theorem sq_card_div_sub_le_card_mul_rpow_of_isKLOrthogonal {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    (S.card : ℝ) ^ 2 / ((k : ℝ) - 1) - (S.card : ℝ) ^ 2 / (Fintype.card F : ℝ) - (S.card : ℝ) ≤
      (S.card : ℝ) * (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) := by
  rw [← sqrt_pow_eq_rpow_half (Nat.cast_nonneg _) n]
  exact sq_card_div_sub_le_card_mul_sqrt_of_isKLOrthogonal hk hBsymm hBnd hS

/-- Unconditional division-free upper bound valid for every finite field $F$ and all $k \ge 2$
(in `Real.sqrt` form): $(|F| - k + 1)|S| \le |F|(k - 1)(\sqrt{|F|^n} + 1)$. -/
theorem sub_add_one_mul_card_le_sqrt_of_isKLOrthogonal {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    ((Fintype.card F : ℝ) - (k : ℝ) + 1) * (S.card : ℝ) ≤
      (Fintype.card F : ℝ) * ((k : ℝ) - 1) * (Real.sqrt ((Fintype.card F : ℝ) ^ n) + 1) := by
  have hk1_pos := cast_sub_one_pos hk
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_ne S.card 0 with hS0 | hSne
  · rw [hS0, Nat.cast_zero, mul_zero]; positivity
  · have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSne)
    have hmul := mul_le_mul_of_nonneg_left
      (sq_card_div_sub_le_card_mul_sqrt_of_isKLOrthogonal hk hBsymm hBnd hS)
      (mul_pos hq_pos hk1_pos).le
    have hlhs : (Fintype.card F : ℝ) * ((k : ℝ) - 1) *
        ((S.card : ℝ) ^ 2 / ((k : ℝ) - 1) -
          (S.card : ℝ) ^ 2 / (Fintype.card F : ℝ) - (S.card : ℝ)) =
        (S.card : ℝ) * (((Fintype.card F : ℝ) - (k : ℝ) + 1) * (S.card : ℝ) -
          (Fintype.card F : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [hk1_pos.ne', hq_pos.ne']; ring
    have hrhs : (Fintype.card F : ℝ) * ((k : ℝ) - 1) *
        ((S.card : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ n)) =
        (S.card : ℝ) *
          ((Fintype.card F : ℝ) * ((k : ℝ) - 1) * Real.sqrt ((Fintype.card F : ℝ) ^ n)) := by
      ring
    rw [hlhs, hrhs] at hmul
    linarith [le_of_mul_le_mul_left hmul hS_pos]

/-- Unconditional division-free upper bound valid for every finite field $F$ and all $k \ge 2$
(in real-exponent form): $(|F| - k + 1)|S| \le |F|(k - 1)(|F|^{n/2} + 1)$. -/
theorem sub_add_one_mul_card_le_of_isKLOrthogonal {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) {B : BilinForm F (Fin n → F)} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    ((Fintype.card F : ℝ) - (k : ℝ) + 1) * (S.card : ℝ) ≤
      (Fintype.card F : ℝ) * ((k : ℝ) - 1) * ((Fintype.card F : ℝ) ^ ((n : ℝ) / 2) + 1) := by
  rw [← sqrt_pow_eq_rpow_half (Nat.cast_nonneg _) n]
  exact sub_add_one_mul_card_le_sqrt_of_isKLOrthogonal hk hBsymm hBnd hS

private lemma cast_sub_add_one_pos {k q : ℕ} (hkq : k ≤ q) : (0 : ℝ) < (q : ℝ) - (k : ℝ) + 1 := by
  have : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
  linarith

/-- Quotient form of the general $(k, 2)$-orthogonal upper bound for $2 \le k \le |F|$:
$|S| \le \frac{|F|(k - 1)}{|F| - k + 1}(|F|^{n/2} + 1)$. -/
theorem card_le_div_of_isKLOrthogonal_k_two {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    (S.card : ℝ) ≤
      (Fintype.card F : ℝ) * ((k : ℝ) - 1) / ((Fintype.card F : ℝ) - (k : ℝ) + 1) *
        ((Fintype.card F : ℝ) ^ ((n : ℝ) / 2) + 1) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (cast_sub_add_one_pos hkq), mul_comm (S.card : ℝ)]
  exact sub_add_one_mul_card_le_of_isKLOrthogonal hk hBsymm hBnd hS

/-- Repaired general upper bound for $(k, 2)$-orthogonal subsets of $F^n$ for $2 \le k \le |F|$:
$|S| \le \big(k - 1 + \frac{(k - 1)^2}{|F| - k + 1}\big)(|F|^{n/2} + 1)$. -/
theorem card_le_of_isKLOrthogonal_k_two {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    (S.card : ℝ) ≤
      ((k : ℝ) - 1 + ((k : ℝ) - 1) ^ 2 / ((Fintype.card F : ℝ) - (k : ℝ) + 1)) *
        ((Fintype.card F : ℝ) ^ ((n : ℝ) / 2) + 1) := by
  refine (card_le_div_of_isKLOrthogonal_k_two hk hkq hBsymm hBnd hS).trans_eq ?_
  congr 1; field_simp [(cast_sub_add_one_pos hkq).ne']; ring

/-- `Real.sqrt` formulation of `card_le_of_isKLOrthogonal_k_two` for $2 \le k \le |F|$:
$|S| \le \big(k - 1 + \frac{(k - 1)^2}{|F| - k + 1}\big)(\sqrt{|F|^n} + 1)$. -/
theorem card_le_sqrt_of_isKLOrthogonal_k_two {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) {S : Finset (Fin n → F)}
    (hS : IsKLOrthogonal B k 2 (S : Set (Fin n → F))) :
    (S.card : ℝ) ≤
      ((k : ℝ) - 1 + ((k : ℝ) - 1) ^ 2 / ((Fintype.card F : ℝ) - (k : ℝ) + 1)) *
        (Real.sqrt ((Fintype.card F : ℝ) ^ n) + 1) := by
  rw [sqrt_pow_eq_rpow_half (Nat.cast_nonneg _) n]
  exact card_le_of_isKLOrthogonal_k_two hk hkq hBsymm hBnd hS

/-- Extremal upper bound on $\mathcal{S}_{k,2}(B)$ for $2 \le k \le |F|$ and any non-degenerate
symmetric bilinear form $B$ on $F^n$:
$\mathcal{S}_{k,2}(B) \le \big(k - 1 + \frac{(k - 1)^2}{|F| - k + 1}\big)(|F|^{n/2} + 1)$. -/
theorem maxKLOrthogonalCard_k_two_le {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F) {B : BilinForm F (Fin n → F)}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) :
    (maxKLOrthogonalCard B k 2 : ℝ) ≤
      ((k : ℝ) - 1 + ((k : ℝ) - 1) ^ 2 / ((Fintype.card F : ℝ) - (k : ℝ) + 1)) *
        ((Fintype.card F : ℝ) ^ ((n : ℝ) / 2) + 1) := by
  set U : ℝ := ((k : ℝ) - 1 + ((k : ℝ) - 1) ^ 2 / ((Fintype.card F : ℝ) - (k : ℝ) + 1)) *
    ((Fintype.card F : ℝ) ^ ((n : ℝ) / 2) + 1)
  have hk1_pos := cast_sub_one_pos hk
  have hden_pos := cast_sub_add_one_pos hkq
  have hU_nonneg : 0 ≤ U := by dsimp [U]; positivity
  have hmax : maxKLOrthogonalCard B k 2 ≤ ⌊U⌋₊ :=
    (maxKLOrthogonalCard_le_iff (by omega : 1 ≤ k)).mpr fun S hS ↦
      Nat.le_floor (card_le_of_isKLOrthogonal_k_two hk hkq hBsymm hBnd hS)
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le hU_nonneg)

end Papers.arxiv_2101_09597
