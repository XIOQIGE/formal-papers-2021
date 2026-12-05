module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05742.DegreeBounds
public import Papers.arxiv_2107_05742.ExtremalExamples
public import Papers.arxiv_2107_05742.PendantBounds

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nordhaus–Gaddum Bounds for the Steiner $k$-Gutman Index in Terms of $n, m, \Delta, \delta$

Formalization of Section 3 Theorem 3.1 (``) and Corollary 3.1 (``) of
`arXiv:2107.05742` (`main.tex`), under standard Lean axioms inside
`Papers.arxiv_2107_05742`:

1. **Theorem 3.1 (1)**: sum upper bound $(n - 1)^2 \binom{n}{k} s_1^{k - 1}$ with
   $s_1 = \max\{\Delta, n - \delta - 1\}$, product upper bound
   $2m(n^2 - n - 2m)(n - 1)^2 \binom{n - 1}{k - 1}^2 \Delta^{k - 1}(n - \delta - 1)^{k - 1} / k^2$,
   and sharpness for connected $((n - 1)/2)$-regular graphs of odd order at $k = n$ (plus concrete
   `SimpleGraph.cycleGraph 5` witness).
2. **Theorem 3.1 (2)–(3)**: four-case Nordhaus–Gaddum sum and product lower bounds separated by
   $\delta \ge 2$ vs. $\delta = 1$ and $\Delta \le n - 3$ vs. $\Delta = n - 2$ (the individual
   branch theorems omit unused $\delta \ge 2$ or $\Delta \le n - 3$ hypotheses where the underlying
   minimum-degree bound holds unconditionally, while the unified piecewise theorems preserve the
   exact four-branch case split).
3. **Corollary 3.1 (1)–(2)**: edge-eliminated Nordhaus–Gaddum sum and product bounds in terms of
   $n, k, \Delta, \delta$, together with a counterexample on `SimpleGraph.pathGraph 5` at $k = 5$
   refuting the misprinted definition $s_1 = \min\{\Delta, n - \delta - 1\}$ in the upper bound.

## Main declarations

- `steinerGutmanIndex_add_compl_le_maxDegree_sum`, `steinerGutmanIndex_mul_compl_le_edge_maxDegree`
- `steinerGutmanIndex_add_compl_ge_minDegree_compl`,
  `steinerGutmanIndex_add_compl_ge_of_maxDegree_eq_sub_two`,
  `steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one`,
  `steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one_eq_sub_two`,
  `steinerGutmanIndex_add_compl_ge_piecewise`
- `steinerGutmanIndex_mul_compl_ge_minDegree_compl`,
  `steinerGutmanIndex_mul_compl_ge_of_maxDegree_eq_sub_two`,
  `steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one`,
  `steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one_eq_sub_two`,
  `steinerGutmanIndex_mul_compl_ge_piecewise`
- `steinerGutmanIndex_ng_sharp_of_isRegularOfDegree_half`, `cycleGraph_five_th3_2_sharpness`
- `steinerGutmanIndex_add_compl_cor`, `steinerGutmanIndex_mul_compl_cor`,
  `pathGraph_five_cor4_1_counterexample`

## Source correspondence

Corresponds to `main.tex`, Section 3 Theorem 3.1 (``,
`lines 473–680`) and Corollary 3.1 (``, `lines 685–719`).

## Formalization Notes

4. Printed `Corollary 3.1` (`line 704`) defines $s_1 = \min\{\Delta, n - \delta - 1\}$ instead of
   $s_1 = \max\{\Delta, n - \delta - 1\}$ as in Theorem 3.1. On `SimpleGraph.pathGraph 5` at
   $k = 5$, $\mathrm{SGut}_5(P_5) + \mathrm{SGut}_5(\overline{P_5}) = 32 + 288 = 320 > 256$
   (`pathGraph_five_cor4_1_counterexample`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

section NordhausGaddum

variable {V : Type*}

private lemma choose_mul_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n * (n - 1).choose (k - 1) = k * n.choose k := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h
  rw [h, mul_comm]

private lemma card_mul_minDegree_le_two_mul_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fintype.card V * G.minDegree ≤ 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc Fintype.card V * G.minDegree
      = ∑ _v : V, G.minDegree := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v

private lemma two_mul_edges_le_card_mul_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * #G.edgeFinset ≤ Fintype.card V * G.maxDegree := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, G.maxDegree := Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
    _ = Fintype.card V * G.maxDegree := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma card_mul_sub_maxDegree_le_two_mul_edges_compl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree + 1 ≤ Fintype.card V) :
    Fintype.card V * (Fintype.card V - G.maxDegree - 1) ≤
      Fintype.card V * (Fintype.card V - 1) - 2 * #G.edgeFinset := by
  have h1 := two_mul_edges_le_card_mul_maxDegree G
  have h2 : Fintype.card V * (Fintype.card V - G.maxDegree - 1) + Fintype.card V * G.maxDegree =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [← Nat.mul_add, show Fintype.card V - G.maxDegree - 1 + G.maxDegree =
      Fintype.card V - 1 by omega]
  omega

private lemma compl_upper_real [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex Gᶜ k : ℝ) ≤
      ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
        (Fintype.card V - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
        (Fintype.card V - G.minDegree - 1 : ℝ) ^ (k - 1) / k := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hub := steinerGutmanIndex_le_maxDegree_bound (G := Gᶜ) hGc (by omega) hk2 hkn
  have hedge : (2 * (#Gᶜ.edgeFinset : ℝ)) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ) := by
    have hnat := two_mul_card_edgeFinset_compl G
    have hle := two_mul_card_edgeFinset_le G
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_sub hle] at hc
    push_cast at hc
    rw [cast_sub_one_nat _ (by omega)] at hc
    exact hc
  have hmax : (Gᶜ.maxDegree : ℝ) = (Fintype.card V - G.minDegree - 1 : ℝ) := by
    have hle : G.minDegree + 1 ≤ Fintype.card V := by
      obtain ⟨v₀⟩ := hGc.nonempty
      have := (G.minDegree_le_degree v₀).trans (Nat.le_sub_one_of_lt (G.degree_lt_card_verts v₀))
      omega
    rw [G.maxDegree_compl, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  simpa only [mul_assoc, hedge, hmax] using hub

private lemma compl_lower_real [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hGc : Gᶜ.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
        (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
        (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) / k ≤
      (steinerGutmanIndex Gᶜ k : ℝ) := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hlb := minDegree_bound_le_steinerGutmanIndex (G := Gᶜ) hGc hk2 hkn
  have hedge : (2 * (#Gᶜ.edgeFinset : ℝ)) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ) := by
    have hnat := two_mul_card_edgeFinset_compl G
    have hle := two_mul_card_edgeFinset_le G
    have hc := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_sub hle] at hc
    push_cast at hc
    rw [cast_sub_one_nat _ (by omega)] at hc
    exact hc
  have hmin : (Gᶜ.minDegree : ℝ) = (Fintype.card V - G.maxDegree - 1 : ℝ) := by
    have : Nonempty V := hGc.nonempty
    have hle : G.maxDegree + 1 ≤ Fintype.card V := by
      obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
      have := hw ▸ Nat.le_sub_one_of_lt (G.degree_lt_card_verts w)
      omega
    rw [G.minDegree_compl, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  simpa only [mul_assoc, hedge, hmin] using hlb

/-- Nordhaus–Gaddum sum upper bound: for connected `G` and `Gᶜ` on `n = |V|` vertices and
`2 ≤ k ≤ n`, `SGut_k(G) + SGut_k(Gᶜ) ≤ (n - 1)^2 * C(n, k) * (max Δ (n - δ - 1))^(k - 1)`. -/
theorem steinerGutmanIndex_add_compl_le_maxDegree_sum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k ≤
      (Fintype.card V - 1) ^ 2 * (Fintype.card V).choose k *
        max G.maxDegree (Fintype.card V - G.minDegree - 1) ^ (k - 1) := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
  let s₁ := max G.maxDegree (Fintype.card V - G.minDegree - 1)
  have h1 : k * steinerGutmanIndex G k ≤
      2 * #G.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
        s₁ ^ (k - 1) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hr := (le_div_iff₀' hk0).mp
      (steinerGutmanIndex_le_maxDegree_bound hG (by omega) hk2 hkn)
    have hnat : k * steinerGutmanIndex G k ≤
        2 * #G.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
          G.maxDegree ^ (k - 1) := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [cast_sub_one_nat _ (by omega)]
      exact hr
    exact hnat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _))
  have h2 : k * steinerGutmanIndex Gᶜ k ≤
      2 * #Gᶜ.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
        s₁ ^ (k - 1) := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hr := (le_div_iff₀' hk0).mp
      (steinerGutmanIndex_le_maxDegree_bound (G := Gᶜ) hGc (by omega) hk2 hkn)
    have hnat : k * steinerGutmanIndex Gᶜ k ≤
        2 * #Gᶜ.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
          Gᶜ.maxDegree ^ (k - 1) := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [cast_sub_one_nat _ (by omega)]
      exact hr
    have hmax_le : Gᶜ.maxDegree ≤ s₁ := by
      rw [G.maxDegree_compl, Nat.sub_right_comm]
      exact le_max_right _ _
    exact hnat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax_le _))
  have hsum := Nat.add_le_add h1 h2
  have hedge_sum : 2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [two_mul_card_edgeFinset_compl G]
    have := two_mul_card_edgeFinset_le G
    omega
  have htot : k * (steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k) ≤
      k * ((Fintype.card V - 1) ^ 2 * (Fintype.card V).choose k * s₁ ^ (k - 1)) := by
    calc k * (steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k)
        = k * steinerGutmanIndex G k + k * steinerGutmanIndex Gᶜ k := mul_add _ _ _
      _ ≤ (2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset) * (Fintype.card V - 1) *
            (Fintype.card V - 1).choose (k - 1) * s₁ ^ (k - 1) := by
          calc k * steinerGutmanIndex G k + k * steinerGutmanIndex Gᶜ k
              ≤ _ := hsum
            _ = _ := by ring
      _ = (Fintype.card V * (Fintype.card V - 1).choose (k - 1)) * (Fintype.card V - 1) ^ 2 *
            s₁ ^ (k - 1) := by rw [hedge_sum]; ring
      _ = k * ((Fintype.card V - 1) ^ 2 * (Fintype.card V).choose k * s₁ ^ (k - 1)) := by
          rw [choose_mul_eq (by omega) hkn]; ring
  exact Nat.le_of_mul_le_mul_left htot (by omega)

/-- Nordhaus–Gaddum product upper bound in terms of `n`, `m`, `k`, `Δ`, and `δ` for connected
`G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_le_edge_maxDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) ≤
      2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset) *
        (Fintype.card V - 1 : ℝ) ^ 2 * ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 *
        (G.maxDegree : ℝ) ^ (k - 1) * (Fintype.card V - G.minDegree - 1 : ℝ) ^ (k - 1) /
        (k : ℝ) ^ 2 := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 := steinerGutmanIndex_le_maxDegree_bound hG (by omega) hk2 hkn
  have h2 := compl_upper_real hG hGc hk2 hkn
  have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _)
    (by
      have : (0 : ℝ) ≤ Fintype.card V - 1 := by
        rw [← cast_sub_one_nat _ (by omega)]; exact Nat.cast_nonneg _
      positivity)
  refine hmul.trans_eq ?_
  have hpoly : (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset := by ring
  rw [hpoly]
  ring

/-- Nordhaus–Gaddum sum lower bound in terms of `min δ (n - Δ - 1)`:
`(n - 1) * (k - 1) * C(n, k) * (min δ (n - Δ - 1))^(k - 1) ≤ SGut_k(G) + SGut_k(Gᶜ)` for any
connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_add_compl_ge_minDegree_compl [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (Fintype.card V - 1) * (k - 1) * (Fintype.card V).choose k *
        min G.minDegree (Fintype.card V - G.maxDegree - 1) ^ (k - 1) ≤
      steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  let t₁ := min G.minDegree (Fintype.card V - G.maxDegree - 1)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : 2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) * t₁ ^ (k - 1) ≤
      k * steinerGutmanIndex G k := by
    have hr := (div_le_iff₀' hk0).mp (minDegree_bound_le_steinerGutmanIndex hG hk2 hkn)
    have hnat :
        2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) *
            G.minDegree ^ (k - 1) ≤
          k * steinerGutmanIndex G k := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [cast_sub_one_nat k (by omega)]
      exact hr
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left _ _) _)).trans hnat
  have h2 :
      2 * #Gᶜ.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) * t₁ ^ (k - 1) ≤
        k * steinerGutmanIndex Gᶜ k := by
    have hr := (div_le_iff₀' hk0).mp (minDegree_bound_le_steinerGutmanIndex (G := Gᶜ) hGc hk2 hkn)
    have hnat :
        2 * #Gᶜ.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) *
            Gᶜ.minDegree ^ (k - 1) ≤
          k * steinerGutmanIndex Gᶜ k := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      rw [cast_sub_one_nat k (by omega)]
      exact hr
    have hmin_ge : t₁ ≤ Gᶜ.minDegree := by
      rw [G.minDegree_compl, Nat.sub_right_comm]
      exact min_le_right _ _
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmin_ge _)).trans hnat
  have hedge_sum : 2 * #G.edgeFinset + 2 * #Gᶜ.edgeFinset =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [two_mul_card_edgeFinset_compl G]
    have := two_mul_card_edgeFinset_le G
    omega
  have htot :
      k * ((Fintype.card V - 1) * (k - 1) * (Fintype.card V).choose k * t₁ ^ (k - 1)) ≤
        k * (steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k) := by
    calc k * ((Fintype.card V - 1) * (k - 1) * (Fintype.card V).choose k * t₁ ^ (k - 1))
        = (Fintype.card V - 1) * (k - 1) * (k * (Fintype.card V).choose k) * t₁ ^ (k - 1) := by
          ring
      _ = (Fintype.card V * (Fintype.card V - 1)) * (k - 1) *
            (Fintype.card V - 1).choose (k - 1) * t₁ ^ (k - 1) := by
          rw [← choose_mul_eq (by omega) hkn]; ring
      _ = 2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) * t₁ ^ (k - 1) +
            2 * #Gᶜ.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) *
              t₁ ^ (k - 1) := by
          rw [← hedge_sum]; ring
      _ ≤ k * steinerGutmanIndex G k + k * steinerGutmanIndex Gᶜ k := Nat.add_le_add h1 h2
      _ = k * (steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k) := (mul_add _ _ _).symm
  exact Nat.le_of_mul_le_mul_left htot (by omega)

/-- Nordhaus–Gaddum sum lower bound when `Δ = n - 2`:
`2m(k - 1) C(n - 1, k - 1) δ^(k - 1) / k + k * C(n, k) ≤ SGut_k(G) + SGut_k(Gᶜ)` for connected
`G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_add_compl_ge_of_maxDegree_eq_sub_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hΔ : G.maxDegree = Fintype.card V - 2) :
    2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
        (G.minDegree : ℝ) ^ (k - 1) / k + (k : ℝ) * ((Fintype.card V).choose k : ℝ) ≤
      (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 := minDegree_bound_le_steinerGutmanIndex hG hk2 hkn
  have hc_min : Gᶜ.minDegree = 1 := by rw [G.minDegree_compl, hΔ]; omega
  have h2 : (k : ℝ) * ((Fintype.card V).choose k : ℝ) ≤ (steinerGutmanIndex Gᶜ k : ℝ) := by
    exact_mod_cast
      card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hGc (by omega) hk2 hc_min
  exact add_le_add h1 h2

/-- Nordhaus–Gaddum sum lower bound when `δ = 1`: for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`,
`k * C(n, k) + (n(n - 1) - 2m)(k - 1) C(n - 1, k - 1)(n - Δ - 1)^(k - 1) / k` is at most
`SGut_k(G) + SGut_k(Gᶜ)`. -/
theorem steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hδ : G.minDegree = 1) :
    (k : ℝ) * ((Fintype.card V).choose k : ℝ) +
        ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
          (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
          (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) / k ≤
      (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 : (k : ℝ) * ((Fintype.card V).choose k : ℝ) ≤ (steinerGutmanIndex G k : ℝ) := by
    exact_mod_cast card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hG (by omega) hk2 hδ
  exact add_le_add h1 (compl_lower_real hGc hk2 hkn)

/-- Nordhaus–Gaddum sum lower bound when `δ = 1` and `Δ = n - 2`:
`2 * k * C(n, k) ≤ SGut_k(G) + SGut_k(Gᶜ)` for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one_eq_sub_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hδ : G.minDegree = 1) (hΔ : G.maxDegree = Fintype.card V - 2) :
    2 * k * (Fintype.card V).choose k ≤ steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 := card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hG (by omega) hk2 hδ
  have hc_min : Gᶜ.minDegree = 1 := by rw [G.minDegree_compl, hΔ]; omega
  have h2 := card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hGc (by omega) hk2 hc_min
  calc 2 * k * (Fintype.card V).choose k
      = k * (Fintype.card V).choose k + k * (Fintype.card V).choose k := by ring
    _ ≤ steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k := Nat.add_le_add h1 h2

/-- Unified four-branch piecewise Nordhaus–Gaddum sum lower bound on `SGut_k(G) + SGut_k(Gᶜ)`
for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_add_compl_ge_piecewise [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (if 2 ≤ G.minDegree then
        if G.maxDegree ≤ Fintype.card V - 3 then
          ((Fintype.card V - 1 : ℝ) * (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
            ((min G.minDegree (Fintype.card V - G.maxDegree - 1) : ℕ) : ℝ) ^ (k - 1))
        else
          (2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
            (G.minDegree : ℝ) ^ (k - 1) / k + (k : ℝ) * ((Fintype.card V).choose k : ℝ))
      else
        if G.maxDegree ≤ Fintype.card V - 3 then
          ((k : ℝ) * ((Fintype.card V).choose k : ℝ) +
            ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
              (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
              (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) / k)
        else
          (2 * (k : ℝ) * ((Fintype.card V).choose k : ℝ))) ≤
      (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
  by_cases hδ : 2 ≤ G.minDegree <;> by_cases hΔ : G.maxDegree ≤ Fintype.card V - 3
  · simp only [hδ, hΔ, ↓reduceIte]
    have hnat := steinerGutmanIndex_add_compl_ge_minDegree_compl hG hGc hk2 hkn
    have hr := Nat.cast_le (α := ℝ).mpr hnat
    push_cast at hr
    rw [cast_sub_one_nat _ (by omega), cast_sub_one_nat k (by omega), ← Nat.cast_min] at hr
    exact hr
  · have hΔ_eq : G.maxDegree = Fintype.card V - 2 := by omega
    simp only [hδ, hΔ, ↓reduceIte]
    exact steinerGutmanIndex_add_compl_ge_of_maxDegree_eq_sub_two hG hGc hk2 hkn hΔ_eq
  · have hδ_eq : G.minDegree = 1 := by omega
    simp only [hδ, hΔ, ↓reduceIte]
    exact steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one hG hGc hk2 hkn hδ_eq
  · have hδ_eq : G.minDegree = 1 := by omega
    have hΔ_eq : G.maxDegree = Fintype.card V - 2 := by omega
    simp only [hδ, hΔ, ↓reduceIte]
    exact_mod_cast
      steinerGutmanIndex_add_compl_ge_of_minDegree_eq_one_eq_sub_two hG hGc hk2 hkn hδ_eq hΔ_eq

/-- Nordhaus–Gaddum product lower bound in terms of `n`, `m`, `k`, `δ`, and `n - Δ - 1` for
connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_ge_minDegree_compl [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset) *
        (k - 1 : ℝ) ^ 2 * ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 *
        (G.minDegree : ℝ) ^ (k - 1) * (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) /
        (k : ℝ) ^ 2 ≤
      (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 := minDegree_bound_le_steinerGutmanIndex hG hk2 hkn
  have h2 := compl_lower_real hGc hk2 hkn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_nn : (0 : ℝ) ≤ k - 1 := by
    rw [← cast_sub_one_nat k (by omega)]; exact Nat.cast_nonneg _
  have hsub_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) -
      2 * (#G.edgeFinset : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (two_mul_card_edgeFinset_le G)
    push_cast at this
    rw [cast_sub_one_nat _ (by omega)] at this
    linarith
  have hminc_nn : (0 : ℝ) ≤ (Fintype.card V - G.maxDegree - 1 : ℝ) := by
    have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
    have hc : ((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ) =
        (Fintype.card V - G.maxDegree - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [← hc]
    exact Nat.cast_nonneg _
  have hmul := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  refine le_trans ?_ hmul
  have hpoly : (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset := by ring
  rw [hpoly]
  ring_nf
  exact le_rfl

/-- Nordhaus–Gaddum product lower bound when `Δ = n - 2`:
`2m(k - 1) C(n, k) C(n - 1, k - 1) δ^(k - 1) ≤ SGut_k(G) * SGut_k(Gᶜ)` for connected `G` and
`Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_ge_of_maxDegree_eq_sub_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hΔ : G.maxDegree = Fintype.card V - 2) :
    2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
        ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.minDegree : ℝ) ^ (k - 1) ≤
      (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 := minDegree_bound_le_steinerGutmanIndex hG hk2 hkn
  have hc_min : Gᶜ.minDegree = 1 := by rw [G.minDegree_compl, hΔ]; omega
  have h2 : (k : ℝ) * ((Fintype.card V).choose k : ℝ) ≤ (steinerGutmanIndex Gᶜ k : ℝ) := by
    exact_mod_cast
      card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hGc (by omega) hk2 hc_min
  have hmul := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) hmul
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]

/-- Nordhaus–Gaddum product lower bound when `δ = 1`:
`(n(n - 1) - 2m)(k - 1) C(n, k) C(n - 1, k - 1) (n - Δ - 1)^(k - 1) ≤ SGut_k(G) * SGut_k(Gᶜ)`
for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hδ : G.minDegree = 1) :
    ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
        (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
        ((Fintype.card V - 1).choose (k - 1) : ℝ) *
        (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) ≤
      (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 : (k : ℝ) * ((Fintype.card V).choose k : ℝ) ≤ (steinerGutmanIndex G k : ℝ) := by
    exact_mod_cast card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hG (by omega) hk2 hδ
  have h2 := compl_lower_real hGc hk2 hkn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_nn : (0 : ℝ) ≤ k - 1 := by
    rw [← cast_sub_one_nat k (by omega)]; exact Nat.cast_nonneg _
  have hsub_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) -
      2 * (#G.edgeFinset : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (two_mul_card_edgeFinset_le G)
    push_cast at this
    rw [cast_sub_one_nat _ (by omega)] at this
    linarith
  have hminc_nn : (0 : ℝ) ≤ (Fintype.card V - G.maxDegree - 1 : ℝ) := by
    have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
    have hc : ((Fintype.card V - 1 - G.maxDegree : ℕ) : ℝ) =
        (Fintype.card V - G.maxDegree - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [← hc]
    exact Nat.cast_nonneg _
  have hmul := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) hmul
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  field_simp [hk_ne]

/-- Nordhaus–Gaddum product lower bound when `δ = 1` and `Δ = n - 2`:
`k^2 * C(n, k)^2 ≤ SGut_k(G) * SGut_k(Gᶜ)` for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one_eq_sub_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hδ : G.minDegree = 1) (hΔ : G.maxDegree = Fintype.card V - 2) :
    k ^ 2 * (Fintype.card V).choose k ^ 2 ≤ steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k := by
  classical
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have h1 := card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hG (by omega) hk2 hδ
  have hc_min : Gᶜ.minDegree = 1 := by rw [G.minDegree_compl, hΔ]; omega
  have h2 := card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one hGc (by omega) hk2 hc_min
  calc k ^ 2 * (Fintype.card V).choose k ^ 2
      = (k * (Fintype.card V).choose k) * (k * (Fintype.card V).choose k) := by ring
    _ ≤ steinerGutmanIndex G k * steinerGutmanIndex Gᶜ k := Nat.mul_le_mul h1 h2

/-- Unified four-branch piecewise Nordhaus–Gaddum product lower bound on
`SGut_k(G) * SGut_k(Gᶜ)` for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_ge_piecewise [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (if 2 ≤ G.minDegree then
        if G.maxDegree ≤ Fintype.card V - 3 then
          (2 * (#G.edgeFinset : ℝ) *
              ((Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset) *
              (k - 1 : ℝ) ^ 2 * ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 *
              (G.minDegree : ℝ) ^ (k - 1) * (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) /
            (k : ℝ) ^ 2)
        else
          (2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
            ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.minDegree : ℝ) ^ (k - 1))
      else
        if G.maxDegree ≤ Fintype.card V - 3 then
          (((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
            (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
            ((Fintype.card V - 1).choose (k - 1) : ℝ) *
            (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1))
        else
          ((k : ℝ) ^ 2 * ((Fintype.card V).choose k : ℝ) ^ 2)) ≤
      (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
  by_cases hδ : 2 ≤ G.minDegree <;> by_cases hΔ : G.maxDegree ≤ Fintype.card V - 3
  · simp only [hδ, hΔ, ↓reduceIte]
    exact steinerGutmanIndex_mul_compl_ge_minDegree_compl hG hGc hk2 hkn
  · have hΔ_eq : G.maxDegree = Fintype.card V - 2 := by omega
    simp only [hδ, hΔ, ↓reduceIte]
    exact steinerGutmanIndex_mul_compl_ge_of_maxDegree_eq_sub_two hG hGc hk2 hkn hΔ_eq
  · have hδ_eq : G.minDegree = 1 := by omega
    simp only [hδ, hΔ, ↓reduceIte]
    exact steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one hG hGc hk2 hkn hδ_eq
  · have hδ_eq : G.minDegree = 1 := by omega
    have hΔ_eq : G.maxDegree = Fintype.card V - 2 := by omega
    simp only [hδ, hΔ, ↓reduceIte]
    exact_mod_cast
      steinerGutmanIndex_mul_compl_ge_of_minDegree_eq_one_eq_sub_two hG hGc hk2 hkn hδ_eq hΔ_eq

/-- For any connected `((n - 1) / 2)`-regular graph `G` of odd order `n = |V| ≥ 2` with `Gᶜ`
connected, taking `k = n` satisfies `2 ≤ δ`, `Δ ≤ n - 3`, and attains simultaneous equality in
all four Nordhaus–Gaddum bounds (sum upper, product upper, sum lower, and product lower). -/
theorem steinerGutmanIndex_ng_sharp_of_isRegularOfDegree_half [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected)
    (hn2 : 2 ≤ Fintype.card V) (hn : Odd (Fintype.card V))
    (hreg : G.IsRegularOfDegree ((Fintype.card V - 1) / 2)) :
    2 ≤ G.minDegree ∧ G.maxDegree ≤ Fintype.card V - 3 ∧
      steinerGutmanIndex G (Fintype.card V) + steinerGutmanIndex Gᶜ (Fintype.card V) =
        (Fintype.card V - 1) ^ 2 * (Fintype.card V).choose (Fintype.card V) *
          max G.maxDegree (Fintype.card V - G.minDegree - 1) ^ (Fintype.card V - 1) ∧
      (steinerGutmanIndex G (Fintype.card V) : ℝ) *
          (steinerGutmanIndex Gᶜ (Fintype.card V) : ℝ) =
        2 * (#G.edgeFinset : ℝ) *
            ((Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset) *
            (Fintype.card V - 1 : ℝ) ^ 2 *
            ((Fintype.card V - 1).choose (Fintype.card V - 1) : ℝ) ^ 2 *
            (G.maxDegree : ℝ) ^ (Fintype.card V - 1) *
            (Fintype.card V - G.minDegree - 1 : ℝ) ^ (Fintype.card V - 1) /
          (Fintype.card V : ℝ) ^ 2 ∧
      steinerGutmanIndex G (Fintype.card V) + steinerGutmanIndex Gᶜ (Fintype.card V) =
        (Fintype.card V - 1) * (Fintype.card V - 1) * (Fintype.card V).choose (Fintype.card V) *
          min G.minDegree (Fintype.card V - G.maxDegree - 1) ^ (Fintype.card V - 1) ∧
      (steinerGutmanIndex G (Fintype.card V) : ℝ) *
          (steinerGutmanIndex Gᶜ (Fintype.card V) : ℝ) =
        2 * (#G.edgeFinset : ℝ) *
            ((Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset) *
            (Fintype.card V - 1 : ℝ) ^ 2 *
            ((Fintype.card V - 1).choose (Fintype.card V - 1) : ℝ) ^ 2 *
            (G.minDegree : ℝ) ^ (Fintype.card V - 1) *
            (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (Fintype.card V - 1) /
          (Fintype.card V : ℝ) ^ 2 := by
  classical
  obtain ⟨m, hm⟩ := hn
  have : Nonempty V := hG.nonempty
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hm2 : 2 ≤ m := by omega
  have hhalf : (Fintype.card V - 1) / 2 = m := by omega
  have hreg_m : G.IsRegularOfDegree m := hhalf ▸ hreg
  have hc_reg : Gᶜ.IsRegularOfDegree m := fun v ↦ by
    rw [G.degree_compl v, hreg_m v]
    omega
  have hmin : G.minDegree = m := hreg_m.minDegree_eq
  have hmax : G.maxDegree = m := hreg_m.maxDegree_eq
  have hedge : 2 * #G.edgeFinset = Fintype.card V * m := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (Finset.sum_congr rfl fun v _ ↦ hreg_m v).trans
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have h1 := steinerGutmanIndex_card_of_isRegularOfDegree hG hreg_m
  have h2 := steinerGutmanIndex_card_of_isRegularOfDegree hGc hc_reg
  have hsub_n : Fintype.card V - m - 1 = m := by omega
  have hsub1 : Fintype.card V - 1 = 2 * m := by omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2, hmax, hmin, hsub_n, max_self, Nat.choose_self, mul_one, hm,
      show 2 * m + 1 - 1 = 2 * m by omega, pow_succ]
    ring
  · have hm_real : (m : ℝ) = ((Fintype.card V : ℝ) - 1) / 2 := by
      have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    have hmul_eq := steinerGutmanIndex_mul_compl_eq_of_isRegularOfDegree_half hG hGc ⟨m, hm⟩ hreg
    rw [hmul_eq, hmax, hmin]
    have hc_m : (Fintype.card V - m - 1 : ℝ) = (m : ℝ) := by
      have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    have hedge_r : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (m : ℝ) := by
      exact_mod_cast hedge
    have hdiff_r : (Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset =
        (Fintype.card V : ℝ) * (m : ℝ) := by
      rw [hedge_r, show (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 by exact_mod_cast hm]
      ring
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [hc_m, hdiff_r, hedge_r, Nat.choose_self, Nat.cast_one, one_pow, mul_one, hm_real]
    have hpow_split :
        ((Fintype.card V : ℝ) - 1) ^ (2 * Fintype.card V + 2) =
          ((Fintype.card V : ℝ) - 1) ^ 2 *
            (((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1) *
              ((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1) *
              ((Fintype.card V : ℝ) - 1) ^ 2) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have h2_split :
        (2 : ℝ) ^ (2 * Fintype.card V) =
          (2 : ℝ) ^ (Fintype.card V - 1) * (2 : ℝ) ^ (Fintype.card V - 1) * (2 : ℝ) ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow_split, h2_split, div_pow]
    field_simp [hn_ne]
  · rw [h1, h2, hmax, hmin, hsub_n, min_self, Nat.choose_self, mul_one, hm,
      show 2 * m + 1 - 1 = 2 * m by omega, pow_succ]
    ring
  · have hm_real : (m : ℝ) = ((Fintype.card V : ℝ) - 1) / 2 := by
      have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    have hmul_eq := steinerGutmanIndex_mul_compl_eq_of_isRegularOfDegree_half hG hGc ⟨m, hm⟩ hreg
    rw [hmul_eq, hmax, hmin]
    have hc_m : (Fintype.card V - m - 1 : ℝ) = (m : ℝ) := by
      have : (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    have hedge_r : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (m : ℝ) := by
      exact_mod_cast hedge
    have hdiff_r : (Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset =
        (Fintype.card V : ℝ) * (m : ℝ) := by
      rw [hedge_r, show (Fintype.card V : ℝ) = 2 * (m : ℝ) + 1 by exact_mod_cast hm]
      ring
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [hc_m, hdiff_r, hedge_r, Nat.choose_self, Nat.cast_one, one_pow, mul_one, hm_real]
    have hpow_split :
        ((Fintype.card V : ℝ) - 1) ^ (2 * Fintype.card V + 2) =
          ((Fintype.card V : ℝ) - 1) ^ 2 *
            (((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1) *
              ((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1) *
              ((Fintype.card V : ℝ) - 1) ^ 2) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    have h2_split :
        (2 : ℝ) ^ (2 * Fintype.card V) =
          (2 : ℝ) ^ (Fintype.card V - 1) * (2 : ℝ) ^ (Fintype.card V - 1) * (2 : ℝ) ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [hpow_split, h2_split, div_pow]
    field_simp [hn_ne]

/-- Concrete sharpness witness on `SimpleGraph.cycleGraph 5` at `k = 5` for the Nordhaus–Gaddum
degree bounds. -/
theorem cycleGraph_five_th3_2_sharpness :
    (cycleGraph 5).Connected ∧ (cycleGraph 5)ᶜ.Connected ∧
      Odd (Fintype.card (Fin 5)) ∧
      (cycleGraph 5).IsRegularOfDegree ((Fintype.card (Fin 5) - 1) / 2) ∧
      2 ≤ (cycleGraph 5).minDegree ∧ (cycleGraph 5).maxDegree ≤ Fintype.card (Fin 5) - 3 ∧
      steinerGutmanIndex (cycleGraph 5) 5 + steinerGutmanIndex (cycleGraph 5)ᶜ 5 =
        (Fintype.card (Fin 5) - 1) ^ 2 * (Fintype.card (Fin 5)).choose 5 *
          max (cycleGraph 5).maxDegree
            (Fintype.card (Fin 5) - (cycleGraph 5).minDegree - 1) ^ 4 := by
  have hC5 : (cycleGraph 5).Connected := connected_cycleGraph_add_one (n := 4)
  have hC5c : (cycleGraph 5)ᶜ.Connected := connected_cycleGraph_compl (by omega)
  have hodd : Odd (Fintype.card (Fin 5)) := by rw [Fintype.card_fin]; decide
  have hreg : (cycleGraph 5).IsRegularOfDegree ((Fintype.card (Fin 5) - 1) / 2) := by
    rw [Fintype.card_fin]; exact isRegularOfDegree_cycleGraph (by omega)
  have hs := steinerGutmanIndex_ng_sharp_of_isRegularOfDegree_half hC5 hC5c
    (by rw [Fintype.card_fin]; omega) hodd hreg
  refine ⟨hC5, hC5c, hodd, hreg, hs.1, hs.2.1, ?_⟩
  simpa [Fintype.card_fin] using hs.2.2.1

/-- Edge-eliminated Nordhaus–Gaddum upper and piecewise lower bounds on
`SGut_k(G) + SGut_k(Gᶜ)` in terms of `n`, `k`, `Δ`, and `δ` (using
$s_1 = \max\{\Delta, n - \delta - 1\}$) for connected `G` and `Gᶜ` with `2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_add_compl_cor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) ≤
        (Fintype.card V - 1 : ℝ) ^ 2 * ((Fintype.card V).choose k : ℝ) *
          ((max G.maxDegree (Fintype.card V - G.minDegree - 1) : ℕ) : ℝ) ^ (k - 1) ∧
      (if 2 ≤ G.minDegree then
          if G.maxDegree ≤ Fintype.card V - 3 then
            ((Fintype.card V - 1 : ℝ) * (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
              ((min G.minDegree (Fintype.card V - G.maxDegree - 1) : ℕ) : ℝ) ^ (k - 1))
          else
            ((Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                (G.minDegree : ℝ) ^ k / k +
              (k : ℝ) * ((Fintype.card V).choose k : ℝ))
        else
          if G.maxDegree ≤ Fintype.card V - 3 then
            ((k : ℝ) * ((Fintype.card V).choose k : ℝ) +
              (Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                (Fintype.card V - G.maxDegree - 1 : ℝ) ^ k / k)
          else
            (2 * (k : ℝ) * ((Fintype.card V).choose k : ℝ))) ≤
        (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
  constructor
  · have hr := Nat.cast_le (α := ℝ).mpr
      (steinerGutmanIndex_add_compl_le_maxDegree_sum hG hGc hk2 hkn)
    push_cast at hr
    rw [← Nat.cast_max, cast_sub_one_nat _ (by omega)] at hr
    exact hr
  · have hp := steinerGutmanIndex_add_compl_ge_piecewise hG hGc hk2 hkn
    have hkm1 : (G.minDegree : ℝ) ^ k = (G.minDegree : ℝ) * (G.minDegree : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hkm1_c : (Fintype.card V - G.maxDegree - 1 : ℝ) ^ k =
        (Fintype.card V - G.maxDegree - 1 : ℝ) *
          (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hnd_le : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast card_mul_minDegree_le_two_mul_edges G
    have hnc_le :
        (Fintype.card V : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ) ≤
          (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ) := by
      have hnat := card_mul_sub_maxDegree_le_two_mul_edges_compl G (by omega)
      have hr := Nat.cast_le (α := ℝ).mpr hnat
      rw [Nat.cast_sub (two_mul_card_edgeFinset_le G)] at hr
      push_cast at hr
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V - G.maxDegree),
        Nat.cast_sub (by omega : G.maxDegree ≤ Fintype.card V),
        Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hr
      exact hr
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1_nn : (0 : ℝ) ≤ k - 1 := by
      rw [← cast_sub_one_nat k (by omega)]; exact Nat.cast_nonneg _
    have hminc_nn : (0 : ℝ) ≤ Fintype.card V - G.maxDegree - 1 := by
      have h' : ((Fintype.card V - G.maxDegree - 1 : ℕ) : ℝ) =
          (Fintype.card V - G.maxDegree - 1 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [← h']
      exact Nat.cast_nonneg _
    by_cases hδ : 2 ≤ G.minDegree <;> by_cases hΔ : G.maxDegree ≤ Fintype.card V - 3
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢; exact hp
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢
      refine le_trans ?_ hp
      have hcmp :
          (Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
              (G.minDegree : ℝ) ^ k / k ≤
            2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
              (G.minDegree : ℝ) ^ (k - 1) / k := by
        rw [hkm1]
        have hmul := mul_le_mul_of_nonneg_right hnd_le
          (by positivity : 0 ≤ (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
            (G.minDegree : ℝ) ^ (k - 1))
        calc (Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                ((G.minDegree : ℝ) * (G.minDegree : ℝ) ^ (k - 1)) / k
            = ((Fintype.card V : ℝ) * (G.minDegree : ℝ)) *
                ((k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                  (G.minDegree : ℝ) ^ (k - 1)) / k := by ring
          _ ≤ (2 * (#G.edgeFinset : ℝ)) *
                ((k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                  (G.minDegree : ℝ) ^ (k - 1)) / k :=
              div_le_div_of_nonneg_right hmul hk0.le
          _ = _ := by ring
      linarith
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢
      refine le_trans ?_ hp
      have hcmp :
          (Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
              (Fintype.card V - G.maxDegree - 1 : ℝ) ^ k / k ≤
            ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
              (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
              (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) / k := by
        rw [hkm1_c]
        have hmul := mul_le_mul_of_nonneg_right hnc_le
          (by positivity : 0 ≤ (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
            (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1))
        calc (Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                ((Fintype.card V - G.maxDegree - 1 : ℝ) *
                  (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1)) / k
            = ((Fintype.card V : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ)) *
                ((k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                  (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1)) / k := by ring
          _ ≤ ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)) *
                ((k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
                  (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1)) / k :=
              div_le_div_of_nonneg_right hmul hk0.le
          _ = _ := by ring
      linarith
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢; exact hp

/-- Edge-eliminated Nordhaus–Gaddum upper and piecewise lower bounds on
`SGut_k(G) * SGut_k(Gᶜ)` in terms of `n`, `k`, `Δ`, and `δ` for connected `G` and `Gᶜ` with
`2 ≤ k ≤ n`. -/
theorem steinerGutmanIndex_mul_compl_cor [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) ≤
        (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 *
          (G.maxDegree : ℝ) ^ (k - 1) * (Fintype.card V - G.minDegree - 1 : ℝ) ^ (k - 1) *
          (Fintype.card V - 1 : ℝ) ^ 4 / (4 * (k : ℝ) ^ 2) ∧
      (if 2 ≤ G.minDegree then
          if G.maxDegree ≤ Fintype.card V - 3 then
            ((Fintype.card V : ℝ) ^ 2 * (k - 1 : ℝ) ^ 2 *
              ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 *
              (G.minDegree : ℝ) ^ k * (Fintype.card V - G.maxDegree - 1 : ℝ) ^ k / (k : ℝ) ^ 2)
          else
            ((Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
              ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.minDegree : ℝ) ^ k)
        else
          if G.maxDegree ≤ Fintype.card V - 3 then
            ((Fintype.card V : ℝ) * (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
              ((Fintype.card V - 1).choose (k - 1) : ℝ) *
              (Fintype.card V - G.maxDegree - 1 : ℝ) ^ k)
          else
            ((k : ℝ) ^ 2 * ((Fintype.card V).choose k : ℝ) ^ 2)) ≤
        (steinerGutmanIndex G k : ℝ) * (steinerGutmanIndex Gᶜ k : ℝ) := by
  have : Nonempty V := hG.nonempty
  have hn2 : 2 ≤ Fintype.card V := hk2.trans hkn
  have hn4 := four_le_card_of_connected_of_compl_connected hG hGc hn2
  have hdeg := one_le_minDegree_and_maxDegree_le_card_sub_two hG hGc hn2
  have hmm : G.minDegree ≤ G.maxDegree := G.minDegree_le_maxDegree
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_nn : (0 : ℝ) ≤ k - 1 := by
    rw [← cast_sub_one_nat k (by omega)]; exact Nat.cast_nonneg _
  have hn1_nn : (0 : ℝ) ≤ Fintype.card V - 1 := by
    rw [← cast_sub_one_nat _ (by omega)]; exact Nat.cast_nonneg _
  have hmaxc_nn : (0 : ℝ) ≤ Fintype.card V - G.minDegree - 1 := by
    have h' : ((Fintype.card V - G.minDegree - 1 : ℕ) : ℝ) =
        (Fintype.card V - G.minDegree - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h']
    exact Nat.cast_nonneg _
  have hminc_nn : (0 : ℝ) ≤ Fintype.card V - G.maxDegree - 1 := by
    have h' : ((Fintype.card V - G.maxDegree - 1 : ℕ) : ℝ) =
        (Fintype.card V - G.maxDegree - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h']
    exact Nat.cast_nonneg _
  constructor
  · have hu := steinerGutmanIndex_mul_compl_le_edge_maxDegree hG hGc hk2 hkn
    refine hu.trans ?_
    have hamgm :
        2 * (#G.edgeFinset : ℝ) *
            ((Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * #G.edgeFinset) ≤
          (Fintype.card V : ℝ) ^ 2 * (Fintype.card V - 1 : ℝ) ^ 2 / 4 := by
      linarith [sq_nonneg (2 * (#G.edgeFinset : ℝ) -
        ((Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ)))]
    have hc : 0 ≤ ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 * (G.maxDegree : ℝ) ^ (k - 1) *
        (Fintype.card V - G.minDegree - 1 : ℝ) ^ (k - 1) * (Fintype.card V - 1 : ℝ) ^ 2 := by
      positivity
    have hmul := mul_le_mul_of_nonneg_right hamgm hc
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
    refine le_trans ?_ (hdiv.trans_eq ?_)
    · apply le_of_eq; ring
    · ring
  · have hp := steinerGutmanIndex_mul_compl_ge_piecewise hG hGc hk2 hkn
    have hkm1 : (G.minDegree : ℝ) ^ k = (G.minDegree : ℝ) * (G.minDegree : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hkm1_c : (Fintype.card V - G.maxDegree - 1 : ℝ) ^ k =
        (Fintype.card V - G.maxDegree - 1 : ℝ) *
          (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hnd_le : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast card_mul_minDegree_le_two_mul_edges G
    have hnc_le :
        (Fintype.card V : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ) ≤
          (Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * (#G.edgeFinset : ℝ) := by
      have hnat := card_mul_sub_maxDegree_le_two_mul_edges_compl G (by omega)
      have hr := Nat.cast_le (α := ℝ).mpr hnat
      rw [Nat.cast_sub (two_mul_card_edgeFinset_le G)] at hr
      push_cast at hr
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V - G.maxDegree),
        Nat.cast_sub (by omega : G.maxDegree ≤ Fintype.card V),
        Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hr
      calc (Fintype.card V : ℝ) * (Fintype.card V - G.maxDegree - 1 : ℝ)
          ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) - 2 * (#G.edgeFinset : ℝ) := hr
        _ = (Fintype.card V : ℝ) ^ 2 - Fintype.card V - 2 * (#G.edgeFinset : ℝ) := by ring
    by_cases hδ : 2 ≤ G.minDegree <;> by_cases hΔ : G.maxDegree ≤ Fintype.card V - 3
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢
      refine le_trans ?_ hp
      have hmul2 := mul_le_mul hnd_le hnc_le (by positivity) (by positivity)
      have hpow_mul := mul_le_mul_of_nonneg_right hmul2
        (by positivity : 0 ≤ (k - 1 : ℝ) ^ 2 * ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ 2 *
          (G.minDegree : ℝ) ^ (k - 1) * (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1))
      have hdiv := div_le_div_of_nonneg_right hpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
      refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
      · rw [hkm1, hkm1_c]; ring
      · ring
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢
      refine le_trans ?_ hp
      have hmul := mul_le_mul_of_nonneg_right hnd_le
        (by positivity : 0 ≤ (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
          ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.minDegree : ℝ) ^ (k - 1))
      refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
      · rw [hkm1]; ring
      · ring
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢
      refine le_trans ?_ hp
      have hmul := mul_le_mul_of_nonneg_right hnc_le
        (by positivity : 0 ≤ (k - 1 : ℝ) * ((Fintype.card V).choose k : ℝ) *
          ((Fintype.card V - 1).choose (k - 1) : ℝ) *
          (Fintype.card V - G.maxDegree - 1 : ℝ) ^ (k - 1))
      refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
      · rw [hkm1_c]; ring
      · ring
    · simp only [hδ, hΔ, ↓reduceIte] at hp ⊢; exact hp

/-- Counterexample on `SimpleGraph.pathGraph 5` at `k = 5` showing that replacing
`max Δ (n - δ - 1)` by `min Δ (n - δ - 1)` in the edge-eliminated Nordhaus–Gaddum sum upper bound
fails: `SGut_5(P_5) + SGut_5(P_5ᶜ) = 320 > 256`, while `max` gives `1296 ≥ 320`. -/
theorem pathGraph_five_cor4_1_counterexample :
    (pathGraph 5).Connected ∧ (pathGraph 5)ᶜ.Connected ∧ 4 ≤ Fintype.card (Fin 5) ∧
      (pathGraph 5).minDegree = 1 ∧ (pathGraph 5).maxDegree = 2 ∧
      steinerGutmanIndex (pathGraph 5) 5 = 32 ∧
      steinerGutmanIndex (pathGraph 5)ᶜ 5 = 288 ∧
      steinerGutmanIndex (pathGraph 5) 5 + steinerGutmanIndex (pathGraph 5)ᶜ 5 = 320 ∧
      (Fintype.card (Fin 5) - 1) ^ 2 * (Fintype.card (Fin 5)).choose 5 *
          min (pathGraph 5).maxDegree
            (Fintype.card (Fin 5) - (pathGraph 5).minDegree - 1) ^ 4 = 256 ∧
      (Fintype.card (Fin 5) - 1) ^ 2 * (Fintype.card (Fin 5)).choose 5 *
          max (pathGraph 5).maxDegree
            (Fintype.card (Fin 5) - (pathGraph 5).minDegree - 1) ^ 4 = 1296 := by
  have hG : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hGc : (pathGraph 5)ᶜ.Connected := by
    have h02 : (pathGraph 5)ᶜ.Adj 0 2 := by decide
    have h24 : (pathGraph 5)ᶜ.Adj 2 4 := by decide
    have h41 : (pathGraph 5)ᶜ.Adj 4 1 := by decide
    have h13 : (pathGraph 5)ᶜ.Adj 1 3 := by decide
    have hreach : ∀ v : Fin 5, (pathGraph 5)ᶜ.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact Reachable.refl 0
      · exact h02.reachable.trans (h24.reachable.trans h41.reachable)
      · exact h02.reachable
      · exact h02.reachable.trans (h24.reachable.trans (h41.reachable.trans h13.reachable))
      · exact h02.reachable.trans h24.reachable
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  have hd0 : (pathGraph 5).degree 0 = 1 := degree_pathGraph_zero (by decide)
  have hd1 : (pathGraph 5).degree 1 = 2 :=
    degree_pathGraph_interior (n := 5) 1 (by decide) (by decide)
  have hd2 : (pathGraph 5).degree 2 = 2 :=
    degree_pathGraph_interior (n := 5) 2 (by decide) (by decide)
  have hd3 : (pathGraph 5).degree 3 = 2 :=
    degree_pathGraph_interior (n := 5) 3 (by decide) (by decide)
  have hd4 : (pathGraph 5).degree 4 = 1 := degree_pathGraph_last (by decide)
  have hmin : (pathGraph 5).minDegree = 1 := le_antisymm
    (((pathGraph 5).minDegree_le_degree 0).trans_eq hd0)
    ((pathGraph 5).le_minDegree_of_forall_le_degree 1
      fun v ↦ by fin_cases v <;> simp [hd0, hd1, hd2, hd3, hd4])
  have hmax : (pathGraph 5).maxDegree = 2 := le_antisymm
    ((pathGraph 5).maxDegree_le_of_forall_degree_le 2
      fun v ↦ by fin_cases v <;> simp [hd0, hd1, hd2, hd3, hd4])
    (hd1 ▸ (pathGraph 5).degree_le_maxDegree 1)
  have hsg1 : steinerGutmanIndex (pathGraph 5) 5 = 32 := by
    have h := steinerGutmanIndex_pathGraph (n := 5) (k := 5) (by decide) (by decide)
    norm_num at h
    exact h
  have hsg2 : steinerGutmanIndex (pathGraph 5)ᶜ 5 = 288 := by
    have hc := steinerGutmanIndex_card_of_connected hGc
    rw [Fintype.card_fin] at hc
    rw [hc, Fin.prod_univ_five]
    simp_rw [(pathGraph 5).degree_compl, Fintype.card_fin, hd0, hd1, hd2, hd3, hd4]
    norm_num
  refine ⟨hG, hGc, by simp, hmin, hmax, hsg1, hsg2, by rw [hsg1, hsg2], ?_, ?_⟩
  · rw [hmin, hmax, Fintype.card_fin]; decide
  · rw [hmin, hmax, Fintype.card_fin]; decide

end NordhausGaddum

end Papers.arxiv_2107_05742

end
