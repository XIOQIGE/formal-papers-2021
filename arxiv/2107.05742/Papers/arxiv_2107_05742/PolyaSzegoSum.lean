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

public import Papers.arxiv_2107_05742.Defs
public import Papers.arxiv_2107_05742.PolyaSzego
public import Papers.arxiv_2107_05742.PolyaSzegoProductLower

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum Nordhaus–Gaddum Bounds for the Steiner $k$-Gutman Index

Formalization of Theorem 3.3 (``) of `arXiv:2107.05742`
(`main.tex`), under standard Lean axioms inside
`Papers.arxiv_2107_05742`:

1. `steinerGutmanIndex_add_compl_ge_of_add_le` and `steinerGutmanIndex_add_compl_ge_of_le_add`:
   AM–GM sum Nordhaus–Gaddum lower bounds separated by $\Delta + \delta \le n - 1$ and
   $\Delta + \delta \ge n - 1$.
2. `steinerGutmanIndex_add_compl_eq_minDegree_bound_iff` and
   `steinerGutmanIndex_add_compl_eq_maxDegree_bound_iff`: repaired equality characterizations, plus
   the `SimpleGraph.pathGraph 4` counterexample `pathGraph_four_add_compl_counterexample` at
   $k = 4$.
3. `steinerGutmanIndex_add_compl_le_pow_sum` and `steinerGutmanIndex_add_compl_eq_pow_sum_iff`:
   AM–GM sum Nordhaus–Gaddum upper bound and its equality characterization.

## Main declarations

- `steinerGutmanIndex_add_compl_ge_of_add_le`, `steinerGutmanIndex_add_compl_ge_of_le_add`
- `pathGraph_four_add_compl_counterexample`
- `steinerGutmanIndex_add_compl_eq_minDegree_bound_iff`,
  `steinerGutmanIndex_add_compl_eq_maxDegree_bound_iff`
- `steinerGutmanIndex_add_compl_le_pow_sum`, `steinerGutmanIndex_add_compl_eq_pow_sum_iff`

## Source correspondence

Corresponds to `main.tex`, Section 3 Theorem 3.3
(``, `lines 828–890`).

## Formalization Notes

6. Printed `Theorem 3.3` asserts in the lower-bound equality condition that equality holds only
   when $n$ is odd and $G$ is $(n - 1)/2$-regular. When $k = n$ is even, $\Delta + \delta = n - 1$,
   every vertex has degree $\delta$ or $\Delta$, and half the vertices have degree $\delta$, both
   lower bounds are attained, as shown by `SimpleGraph.pathGraph 4` at $k = 4$
   (`pathGraph_four_add_compl_counterexample`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

section SumBounds

variable {V : Type*}

private lemma prod_pow_cancel_eq {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (heq : a ^ x * b ^ y = b ^ x * a ^ y) : x = y := by
  rcases le_total x y with hxy | hyx
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hxy
    have h1 : (a ^ x * b ^ x) * b ^ c = (a ^ x * b ^ x) * a ^ c := by
      rw [pow_add, pow_add] at heq
      linarith
    have hpow := Nat.mul_left_cancel (mul_pos (pow_pos ha x) (pow_pos hb x)) h1
    by_contra hne
    have hlt := Nat.pow_lt_pow_left hab (by omega : c ≠ 0)
    omega
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hyx
    have h1 : (a ^ y * b ^ y) * a ^ c = (a ^ y * b ^ y) * b ^ c := by
      rw [pow_add, pow_add] at heq
      linarith
    have hpow := Nat.mul_left_cancel (mul_pos (pow_pos ha y) (pow_pos hb y)) h1
    by_contra hne
    have hlt := Nat.pow_lt_pow_left hab (by omega : c ≠ 0)
    omega

private lemma rpow_half_eq_sqrt_pow (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ ((k : ℝ) / 2) = Real.sqrt (x ^ k) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div]

private lemma sum_compl_amgm_term [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {k d₀ : ℕ} (hd₀_le : d₀ + 1 ≤ Fintype.card V)
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v))
    {S : Finset V} (hS : S ∈ (Finset.univ : Finset V).powersetCard k) :
    2 * (d₀ : ℝ) ^ ((k : ℝ) / 2) * (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) ≤
        2 * Real.sqrt ((∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ))) ∧
      2 * Real.sqrt ((∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ))) ≤
        ∏ v ∈ S, (G.degree v : ℝ) + ∏ v ∈ S, (Gᶜ.degree v : ℝ) := by
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsub_eq := cast_sub_sub_one (Fintype.card V) d₀ hd₀_le
  have hx0 : 0 ≤ ∏ v ∈ S, (G.degree v : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hy0 : 0 ≤ ∏ v ∈ S, (Gᶜ.degree v : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hxy_ge : ((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k ≤
      (∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ)) := by
    rw [← Finset.prod_mul_distrib, hsub_eq, ← hScard, ← Finset.prod_const]
    refine prod_le_prod_nonneg_real S (fun _ _ ↦ by positivity) fun v _ ↦ ?_
    rw [G.degree_compl v]
    exact_mod_cast hd₀ v
  have hb_eq : 2 * (d₀ : ℝ) ^ ((k : ℝ) / 2) * (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) =
      2 * Real.sqrt (((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k) := by
    rw [mul_pow, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) k),
      ← rpow_half_eq_sqrt_pow _ (Nat.cast_nonneg _) k,
      ← rpow_half_eq_sqrt_pow _ (by rw [hsub_eq]; exact Nat.cast_nonneg _) k, mul_assoc]
  have hamgm : 2 * Real.sqrt ((∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ))) ≤
      ∏ v ∈ S, (G.degree v : ℝ) + ∏ v ∈ S, (Gᶜ.degree v : ℝ) := by
    have hsq := sq_nonneg (Real.sqrt (∏ v ∈ S, (G.degree v : ℝ)) -
      Real.sqrt (∏ v ∈ S, (Gᶜ.degree v : ℝ)))
    rw [sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0, mul_assoc, ← Real.sqrt_mul hx0] at hsq
    linarith
  exact ⟨hb_eq ▸ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy_ge) (by norm_num), hamgm⟩

private lemma steinerGutmanIndex_add_compl_ge_base [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected)
    {k d₀ : ℕ} (hk2 : 2 ≤ k) (hd₀_le : d₀ + 1 ≤ Fintype.card V)
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v)) :
    2 * (k - 1 : ℝ) * (d₀ : ℝ) ^ ((k : ℝ) / 2) *
        (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ) ≤
      (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  classical
  let P := (Finset.univ : Finset V).powersetCard k
  have hk1_cast := cast_sub_one_nat k (by omega)
  have h1 :
      (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) ≤ (steinerGutmanIndex G k : ℝ) := by
    have hc :=
      Nat.cast_le (α := ℝ).mpr (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k)
    push_cast at hc
    rwa [hk1_cast] at hc
  have h2 :
      (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ) ≤ (steinerGutmanIndex Gᶜ k : ℝ) := by
    have hc :=
      Nat.cast_le (α := ℝ).mpr (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hGc k)
    push_cast at hc
    rwa [hk1_cast] at hc
  have hP_card : (#P : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    simp [P, Finset.card_powersetCard, Finset.card_univ]
  calc 2 * (k - 1 : ℝ) * (d₀ : ℝ) ^ ((k : ℝ) / 2) *
          (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ)
      = (k - 1 : ℝ) * ∑ _S ∈ P,
          (2 * (d₀ : ℝ) ^ ((k : ℝ) / 2) * (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hP_card]
        ring
    _ ≤ (k - 1 : ℝ) * ∑ S ∈ P, (∏ v ∈ S, (G.degree v : ℝ) + ∏ v ∈ S, (Gᶜ.degree v : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S hS ↦
          (sum_compl_amgm_term hd₀_le hd₀ hS).1.trans (sum_compl_amgm_term hd₀_le hd₀ hS).2)
          (by rw [← hk1_cast]; exact Nat.cast_nonneg _)
    _ = (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) +
          (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := add_le_add h1 h2

/-- Sum Nordhaus–Gaddum lower bound on
`(steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ)` when
`G.maxDegree + G.minDegree ≤ Fintype.card V - 1`. -/
theorem steinerGutmanIndex_add_compl_ge_of_add_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : G.maxDegree + G.minDegree ≤ Fintype.card V - 1) :
    2 * (k - 1 : ℝ) * (G.minDegree : ℝ) ^ ((k : ℝ) / 2) *
        (Fintype.card V - G.minDegree - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ) ≤
      (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  have ⟨hn4, _, hmm, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  exact steinerGutmanIndex_add_compl_ge_base hG hGc hk2 (by omega) fun v ↦
    degree_mul_compl_ge_minDegree (by omega) (G.minDegree_le_degree v) (G.degree_le_maxDegree v)
      (by omega) hadd

/-- Sum Nordhaus–Gaddum lower bound on
`(steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ)` when
`Fintype.card V - 1 ≤ G.maxDegree + G.minDegree`. -/
theorem steinerGutmanIndex_add_compl_ge_of_le_add [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : Fintype.card V - 1 ≤ G.maxDegree + G.minDegree) :
    2 * (k - 1 : ℝ) * (G.maxDegree : ℝ) ^ ((k : ℝ) / 2) *
        (Fintype.card V - G.maxDegree - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ) ≤
      (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) := by
  have ⟨hn4, _, _, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  exact steinerGutmanIndex_add_compl_ge_base hG hGc hk2 (by omega) fun v ↦
    degree_mul_compl_ge_maxDegree (by omega) (G.minDegree_le_degree v) (G.degree_le_maxDegree v)
      (by omega) hadd

/-- Counterexample on `SimpleGraph.pathGraph 4` at `k = 4` showing that equality in both branches
of the sum Nordhaus–Gaddum lower bound can hold for even order and non-regular graphs. -/
theorem pathGraph_four_add_compl_counterexample :
    (pathGraph 4).Connected ∧ (pathGraph 4)ᶜ.Connected ∧
      (steinerGutmanIndex (pathGraph 4) 4 : ℝ) + (steinerGutmanIndex (pathGraph 4)ᶜ 4 : ℝ) = 24 ∧
      2 * (4 - 1 : ℝ) * ((pathGraph 4).minDegree : ℝ) ^ ((4 : ℝ) / 2) *
          (Fintype.card (Fin 4) - (pathGraph 4).minDegree - 1 : ℝ) ^ ((4 : ℝ) / 2) *
          ((Fintype.card (Fin 4)).choose 4 : ℝ) = 24 ∧
      2 * (4 - 1 : ℝ) * ((pathGraph 4).maxDegree : ℝ) ^ ((4 : ℝ) / 2) *
          (Fintype.card (Fin 4) - (pathGraph 4).maxDegree - 1 : ℝ) ^ ((4 : ℝ) / 2) *
          ((Fintype.card (Fin 4)).choose 4 : ℝ) = 24 ∧
      ¬ Odd (Fintype.card (Fin 4)) ∧ ¬ (pathGraph 4).IsRegularOfDegree ((4 - 1) / 2) := by
  obtain ⟨_, hd1, _, _, hmin, hmax⟩ := pathGraph_four_degrees
  obtain ⟨hs1, hs2⟩ := pathGraph_four_steinerGutman
  refine ⟨connected_pathGraph_add_one 3, connected_pathGraph_four_compl,
    by rw [hs1, hs2]; norm_num, by rw [hmin, Fintype.card_fin]; norm_num,
    by rw [hmax, Fintype.card_fin]; norm_num, by rw [Fintype.card_fin]; decide,
    fun hreg ↦ by have := hreg 1; rw [hd1] at this; omega⟩

private lemma steinerGutmanIndex_add_compl_eq_base_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k d₀ : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hd₀_pos : 0 < d₀) (hd₀_le : d₀ + 2 ≤ Fintype.card V)
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v)) :
    (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) =
        2 * (k - 1 : ℝ) * (d₀ : ℝ) ^ ((k : ℝ) / 2) *
          (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ) ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        ∏ v ∈ S, G.degree v = ∏ v ∈ S, (Fintype.card V - 1 - G.degree v)) ∧
      (∀ v : V,
        G.degree v * (Fintype.card V - 1 - G.degree v) = d₀ * (Fintype.card V - 1 - d₀)) := by
  classical
  have ⟨hn4, _, _, _, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have hk1_cast := cast_sub_one_nat k (by omega)
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by
    rw [← hk1_cast]
    exact_mod_cast (by omega : 0 < k - 1)
  have h1 : (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) ≤ (steinerGutmanIndex G k : ℝ) := by
    have hc :=
      Nat.cast_le (α := ℝ).mpr (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k)
    push_cast at hc
    rwa [hk1_cast] at hc
  have h2 :
      (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ) ≤ (steinerGutmanIndex Gᶜ k : ℝ) := by
    have hc :=
      Nat.cast_le (α := ℝ).mpr (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hGc k)
    push_cast at hc
    rwa [hk1_cast] at hc
  have hsub_eq := cast_sub_sub_one (Fintype.card V) d₀ (by omega)
  let b : ℝ := 2 * (d₀ : ℝ) ^ ((k : ℝ) / 2) * (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2)
  have h_b_le :
      ∀ S ∈ P, b ≤ 2 * Real.sqrt ((∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ))) :=
    fun S hS ↦ (sum_compl_amgm_term (by omega) hd₀ hS).1
  have h_amgm :
      ∀ S ∈ P, 2 * Real.sqrt ((∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ))) ≤
        ∏ v ∈ S, (G.degree v : ℝ) + ∏ v ∈ S, (Gᶜ.degree v : ℝ) :=
    fun S hS ↦ (sum_compl_amgm_term (by omega) hd₀ hS).2
  have hP_card : (#P : ℝ) = ((Fintype.card V).choose k : ℝ) := by
    simp [P, Finset.card_powersetCard, Finset.card_univ]
  have hRHS_eq :
      2 * (k - 1 : ℝ) * (d₀ : ℝ) ^ ((k : ℝ) / 2) *
          (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ) =
        (k - 1 : ℝ) * ∑ _S ∈ P, b := by
    rw [Finset.sum_const, nsmul_eq_mul, hP_card]
    dsimp [b]
    ring
  constructor
  · intro heq
    rw [hRHS_eq] at heq
    have hmul_tot := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum h_b_le).trans (Finset.sum_le_sum h_amgm)) hk1_pos.le
    rw [Finset.sum_add_distrib, mul_add] at hmul_tot
    have h_mid1 :
        (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (G.degree v : ℝ) = (steinerGutmanIndex G k : ℝ) := by
      linarith
    have h_mid2 :
        (k - 1 : ℝ) * ∑ S ∈ P, ∏ v ∈ S, (Gᶜ.degree v : ℝ) = (steinerGutmanIndex Gᶜ k : ℝ) := by
      linarith
    have hSG_nat : steinerGutmanIndex G k = (k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v := by
      exact_mod_cast (show ((steinerGutmanIndex G k : ℕ) : ℝ) =
          (((k - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v : ℕ) : ℝ) by
        push_cast
        rw [hk1_cast]
        exact h_mid1.symm)
    have hSGc_nat : steinerGutmanIndex Gᶜ k = (k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v := by
      exact_mod_cast (show ((steinerGutmanIndex Gᶜ k : ℕ) : ℝ) =
          (((k - 1) * ∑ S ∈ P, ∏ v ∈ S, Gᶜ.degree v : ℕ) : ℝ) by
        push_cast
        rw [hk1_cast]
        exact h_mid2.symm)
    have h_all : ∑ _S ∈ P, b = ∑ S ∈ P, (∏ v ∈ S, (G.degree v : ℝ) + ∏ v ∈ S, (Gᶜ.degree v : ℝ)) :=
      mul_left_cancel₀ hk1_pos.ne' (by rw [Finset.sum_add_distrib, mul_add, h_mid1, h_mid2, heq])
    have hall_b := (sum_eq_sum_iff_of_le_real P h_b_le).mp
      (by linarith [Finset.sum_le_sum h_b_le, Finset.sum_le_sum h_amgm])
    have hall_amgm := (sum_eq_sum_iff_of_le_real P h_amgm).mp
      (by linarith [Finset.sum_le_sum h_b_le, Finset.sum_le_sum h_amgm])
    have hprod_eq : ∀ S ∈ P, ∏ v ∈ S, G.degree v = ∏ v ∈ S, (Fintype.card V - 1 - G.degree v) := by
      intro S hS
      have hS_eq := hall_amgm S hS
      have hx0 : 0 ≤ ∏ v ∈ S, (G.degree v : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hy0 : 0 ≤ ∏ v ∈ S, (Gᶜ.degree v : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hsq : (Real.sqrt (∏ v ∈ S, (G.degree v : ℝ)) -
          Real.sqrt (∏ v ∈ S, (Gᶜ.degree v : ℝ))) ^ 2 = 0 := by
        rw [sub_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0, mul_assoc, ← Real.sqrt_mul hx0]
        linarith
      have hsr : Real.sqrt (∏ v ∈ S, (G.degree v : ℝ)) = Real.sqrt (∏ v ∈ S, (Gᶜ.degree v : ℝ)) :=
        by linarith [sq_eq_zero_iff.mp hsq]
      have hsq2 := congrArg (· ^ 2) hsr
      rw [Real.sq_sqrt hx0, Real.sq_sqrt hy0] at hsq2
      have hnat : ∏ v ∈ S, G.degree v = ∏ v ∈ S, Gᶜ.degree v := by exact_mod_cast hsq2
      rwa [prod_compl_eq_prod_sub] at hnat
    have hall_prod : ∀ S ∈ P,
        ∏ v ∈ S, G.degree v * (Fintype.card V - 1 - G.degree v) =
          ∏ _v ∈ S, (d₀ * (Fintype.card V - 1 - d₀)) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hb_eq : b = 2 * Real.sqrt (((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k) := by
        dsimp [b]
        rw [mul_pow, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) k),
          ← rpow_half_eq_sqrt_pow _ (Nat.cast_nonneg _) k,
          ← rpow_half_eq_sqrt_pow _ (by rw [hsub_eq]; exact Nat.cast_nonneg _) k, mul_assoc]
      have hS_b := hall_b S hS
      rw [hb_eq] at hS_b
      have hsq_eq := congrArg (· ^ 2) (by linarith :
        Real.sqrt (((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k) =
          Real.sqrt ((∏ w ∈ S, (G.degree w : ℝ)) * (∏ w ∈ S, (Gᶜ.degree w : ℝ))))
      have hmul_compl :
          (∏ w ∈ S, (G.degree w : ℝ)) * (∏ w ∈ S, (Gᶜ.degree w : ℝ)) =
            ∏ w ∈ S, ((G.degree w : ℝ) * ((Fintype.card V - 1 - G.degree w : ℕ) : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ ↦ by rw [G.degree_compl w]
      rw [Real.sq_sqrt (by rw [hsub_eq]; positivity),
        Real.sq_sqrt (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)),
        hmul_compl, hsub_eq, ← hScard, ← Finset.prod_const] at hsq_eq
      exact_mod_cast hsq_eq.symm
    exact ⟨fun S hS ↦ ⟨(steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mp
        hSG_nat S hS,
      (steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hGc hk2 hkn).mp hSGc_nat S hS⟩,
      hprod_eq, forall_degree_mul_compl_eq_of_forall_prod_eq G (by omega) hkn hd₀_pos (by omega) hd₀
        hall_prod⟩
  · rintro ⟨hdist, hprod_eq, hall_deg⟩
    have hSG_eq := (steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mpr
      fun S hS ↦ (hdist S hS).1
    have hSGc_eq := (steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hGc hk2 hkn).mpr
      fun S hS ↦ (hdist S hS).2
    rw [hSG_eq, hSGc_eq, hRHS_eq]
    push_cast
    rw [hk1_cast, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun S hS ↦ ?_)
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hprod_r : ∏ v ∈ S, (G.degree v : ℝ) = ∏ v ∈ S, (Gᶜ.degree v : ℝ) := by
      exact_mod_cast (by rw [prod_compl_eq_prod_sub]; exact hprod_eq S hS :
        ∏ v ∈ S, G.degree v = ∏ v ∈ S, Gᶜ.degree v)
    have hprod_mul : (∏ v ∈ S, (G.degree v : ℝ)) ^ 2 =
        ((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k := by
      calc (∏ v ∈ S, (G.degree v : ℝ)) ^ 2
          = (∏ v ∈ S, (G.degree v : ℝ)) * (∏ v ∈ S, (Gᶜ.degree v : ℝ)) := by rw [sq, hprod_r]
        _ = ∏ v ∈ S, ((G.degree v : ℝ) * ((Fintype.card V - 1 - G.degree v : ℕ) : ℝ)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun v _ ↦ by rw [G.degree_compl v]
        _ = ∏ _v ∈ S, ((d₀ : ℝ) * ((Fintype.card V - 1 - d₀ : ℕ) : ℝ)) :=
            Finset.prod_congr rfl fun v _ ↦ by exact_mod_cast hall_deg v
        _ = ((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k := by
            rw [Finset.prod_const, hScard, ← hsub_eq]
    have hb_sq : b ^ 2 = 4 * ((d₀ : ℝ) * (Fintype.card V - d₀ - 1 : ℝ)) ^ k := by
      dsimp [b]
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
        ← Real.rpow_mul_natCast (by rw [hsub_eq]; exact Nat.cast_nonneg _),
        show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast, mul_pow]
      ring
    have hb_nonneg : 0 ≤ b := by dsimp [b]; rw [hsub_eq]; positivity
    have h2p_nonneg : 0 ≤ 2 * ∏ v ∈ S, (G.degree v : ℝ) :=
      mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have h_eq_b := (sq_eq_sq₀ h2p_nonneg hb_nonneg).mp (by rw [hb_sq]; linarith [hprod_mul])
    linarith [hprod_r, h_eq_b]

private lemma filter_min_max_prod [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsum : G.maxDegree + G.minDegree = Fintype.card V - 1)
    (hlt : G.minDegree < G.maxDegree)
    (hmem : ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree) :
    ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card +
        ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.maxDegree).card = Fintype.card V ∧
      ∏ v : V, G.degree v =
        G.minDegree ^ ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card *
          G.maxDegree ^ ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.maxDegree).card ∧
      ∏ v : V, (Fintype.card V - 1 - G.degree v) =
        G.maxDegree ^ ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card *
          G.minDegree ^
            ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.maxDegree).card := by
  classical
  let A := (Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree
  let B := (Finset.univ : Finset V).filter fun v ↦ G.degree v = G.maxDegree
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hmem v⟩
  refine ⟨by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ], ?_, ?_⟩
  · conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj]
    congr 1
    · exact (Finset.prod_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2).trans
        (Finset.prod_const G.minDegree)
    · exact (Finset.prod_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2).trans
        (Finset.prod_const G.maxDegree)
  · conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj]
    congr 1
    · exact (Finset.prod_congr rfl fun v hv ↦ by
        rw [(Finset.mem_filter.mp hv).2]; omega).trans (Finset.prod_const G.maxDegree)
    · exact (Finset.prod_congr rfl fun v hv ↦ by
        rw [(Finset.mem_filter.mp hv).2]; omega).trans (Finset.prod_const G.minDegree)

private lemma sum_compl_bound_aux [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k d₀ : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hd₀_pos : 0 < d₀) (hd₀_le : d₀ + 2 ≤ Fintype.card V)
    (hd₀_reg : ∀ m, G.IsRegularOfDegree m → d₀ = m)
    (hadd_imp : ¬ G.IsRegular →
      (∀ v : V, G.degree v * (Fintype.card V - 1 - G.degree v) = d₀ * (Fintype.card V - 1 - d₀)) →
        G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
          ∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree)
    (hadd_rev : G.maxDegree + G.minDegree = Fintype.card V - 1 →
      (∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree) →
        ∀ v : V, G.degree v * (Fintype.card V - 1 - G.degree v) = d₀ * (Fintype.card V - 1 - d₀))
    (hd₀ : ∀ v : V,
      d₀ * (Fintype.card V - 1 - d₀) ≤ G.degree v * (Fintype.card V - 1 - G.degree v)) :
    (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) =
        2 * (k - 1 : ℝ) * (d₀ : ℝ) ^ ((k : ℝ) / 2) *
          (Fintype.card V - d₀ - 1 : ℝ) ^ ((k : ℝ) / 2) * ((Fintype.card V).choose k : ℝ) ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      ((Odd (Fintype.card V) ∧ G.IsRegularOfDegree ((Fintype.card V - 1) / 2)) ∨
        (k = Fintype.card V ∧ Even (Fintype.card V) ∧
          G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
          (∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree) ∧
          ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card =
            Fintype.card V / 2)) := by
  classical
  have ⟨hn4, hmin_pos, hmm, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_pos hkn
  rw [steinerGutmanIndex_add_compl_eq_base_iff hG hGc hk2 hkn hd₀_pos hd₀_le hd₀]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hprod, hall_deg⟩
    have hreg_case : G.IsRegular →
        Odd (Fintype.card V) ∧ G.IsRegularOfDegree ((Fintype.card V - 1) / 2) := fun ⟨d, hd⟩ ↦ by
      obtain ⟨S₀, hS₀⟩ := hPne
      have hp : d ^ S₀.card = (Fintype.card V - 1 - d) ^ S₀.card := by
        have h1 : ∏ _v ∈ S₀, d = d ^ S₀.card := Finset.prod_const d
        have h2 : ∏ _v ∈ S₀, (Fintype.card V - 1 - d) = (Fintype.card V - 1 - d) ^ S₀.card :=
          Finset.prod_const (Fintype.card V - 1 - d)
        rw [← h1, ← h2]
        exact (Finset.prod_congr rfl fun v _ ↦ (hd v).symm).trans
          ((hprod S₀ hS₀).trans (Finset.prod_congr rfl fun v _ ↦ by rw [hd v]))
      rw [(Finset.mem_powersetCard.mp hS₀).2] at hp
      have hdn := Nat.pow_left_injective (by omega : k ≠ 0) hp
      obtain ⟨v₀⟩ := hG.nonempty
      have hd_le : d ≤ Fintype.card V - 1 := by
        rw [← hd v₀]
        exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts v₀)
      exact ⟨⟨d, by omega⟩, fun v ↦ by rw [hd v]; omega⟩
    rcases lt_or_eq_of_le hkn with hlt | rfl
    · exact Or.inl (hreg_case (isRegular_of_cross_prod_eq_of_lt_card hG hGc hk2 hlt
        fun S₁ hS₁ S₂ hS₂ ↦ by rw [← hprod S₁ hS₁, ← hprod S₂ hS₂, mul_comm]))
    · by_cases hreg : G.IsRegular
      · exact Or.inl (hreg_case hreg)
      · right
        obtain ⟨hsum, hdeg_mem⟩ := hadd_imp hreg hall_deg
        have hlt_mm : G.minDegree < G.maxDegree :=
          lt_of_le_of_ne hmm fun h ↦ hreg ((isRegular_iff_minDegree_eq_maxDegree G).mpr h)
        obtain ⟨hcard_ab, hp1, hp2⟩ := filter_min_max_prod G hsum hlt_mm hdeg_mem
        have hp_univ := hprod Finset.univ
          (Finset.mem_powersetCard.mpr ⟨Finset.Subset.rfl, Finset.card_univ⟩)
        rw [hp1, hp2] at hp_univ
        have hA_eq_B := prod_pow_cancel_eq hmin_pos (by omega) hlt_mm hp_univ
        exact ⟨rfl, ⟨((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card,
          by omega⟩, hsum, hdeg_mem, by omega⟩
  · rintro (⟨hodd, hreg⟩ | ⟨rfl, heven, hsum, hdeg_mem, hcardA⟩)
    · obtain ⟨m, hm⟩ := hodd
      have hdeg_m : G.IsRegularOfDegree m := fun v ↦ by have := hreg v; omega
      have hdm : d₀ = m := hd₀_reg m hdeg_m
      exact ⟨fun S _ ↦ Finset.prod_congr rfl fun v _ ↦ by rw [hdeg_m v]; omega,
        fun v ↦ by rw [hdeg_m v, hdm]⟩
    · have hlt_mm : G.minDegree < G.maxDegree := by
        rcases lt_or_eq_of_le hmm with h | h
        · exact h
        · exfalso; obtain ⟨m, hm⟩ := heven; omega
      obtain ⟨hcard_ab, hp1, hp2⟩ := filter_min_max_prod G hsum hlt_mm hdeg_mem
      have hcardB : ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.maxDegree).card =
          Fintype.card V / 2 := by
        obtain ⟨m, hm⟩ := heven
        rw [hm] at hcardA hcard_ab ⊢
        omega
      refine ⟨fun S hS ↦ ?_, hadd_rev hsum hdeg_mem⟩
      have hPuniv : P = {Finset.univ} := by
        dsimp [P]
        rw [← Finset.card_univ]
        exact Finset.powersetCard_self Finset.univ
      obtain rfl : S = Finset.univ := Finset.mem_singleton.mp (hPuniv ▸ hS)
      rw [hp1, hp2, hcardA, hcardB, mul_comm]

/-- Sharp equality characterization for the `G.minDegree` branch of the sum Nordhaus–Gaddum
lower bound. -/
theorem steinerGutmanIndex_add_compl_eq_minDegree_bound_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : G.maxDegree + G.minDegree ≤ Fintype.card V - 1) :
    (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) =
        2 * (k - 1 : ℝ) * (G.minDegree : ℝ) ^ ((k : ℝ) / 2) *
          (Fintype.card V - G.minDegree - 1 : ℝ) ^ ((k : ℝ) / 2) *
           ((Fintype.card V).choose k : ℝ) ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      ((Odd (Fintype.card V) ∧ G.IsRegularOfDegree ((Fintype.card V - 1) / 2)) ∨
        (k = Fintype.card V ∧ Even (Fintype.card V) ∧
          G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
          (∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree) ∧
          ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card =
            Fintype.card V / 2)) := by
  have : Nonempty V := hG.nonempty
  have ⟨hn4, hmin_pos, _, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  refine sum_compl_bound_aux hG hGc hk2 hkn hmin_pos (by omega)
    (fun _ hm ↦ hm.minDegree_eq)
    (fun hnonreg hall ↦ forall_degree_mul_compl_eq_minDegree_imp hadd hnonreg hall)
    (fun hsum hmem v ↦ (degree_mul_compl_eq_minDegree_iff (by omega) (G.minDegree_le_degree v)
      (G.degree_le_maxDegree v) (by omega) hadd).mpr ?_)
    (fun v ↦ degree_mul_compl_ge_minDegree (by omega) (G.minDegree_le_degree v)
      (G.degree_le_maxDegree v) (by omega) hadd)
  rcases hmem v with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hsum, h⟩

/-- Sharp equality characterization for the `G.maxDegree` branch of the sum Nordhaus–Gaddum
lower bound. -/
theorem steinerGutmanIndex_add_compl_eq_maxDegree_bound_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V)
    (hadd : Fintype.card V - 1 ≤ G.maxDegree + G.minDegree) :
    (steinerGutmanIndex G k : ℝ) + (steinerGutmanIndex Gᶜ k : ℝ) =
        2 * (k - 1 : ℝ) * (G.maxDegree : ℝ) ^ ((k : ℝ) / 2) *
          (Fintype.card V - G.maxDegree - 1 : ℝ) ^ ((k : ℝ) / 2) *
          ((Fintype.card V).choose k : ℝ) ↔
      (∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        steinerDist G S = k - 1 ∧ steinerDist Gᶜ S = k - 1) ∧
      ((Odd (Fintype.card V) ∧ G.IsRegularOfDegree ((Fintype.card V - 1) / 2)) ∨
        (k = Fintype.card V ∧ Even (Fintype.card V) ∧
          G.maxDegree + G.minDegree = Fintype.card V - 1 ∧
          (∀ v : V, G.degree v = G.minDegree ∨ G.degree v = G.maxDegree) ∧
          ((Finset.univ : Finset V).filter fun v ↦ G.degree v = G.minDegree).card =
            Fintype.card V / 2)) := by
  have : Nonempty V := hG.nonempty
  have ⟨hn4, _, hmm, hΔ, _, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  refine sum_compl_bound_aux hG hGc hk2 hkn (by omega) (by omega)
    (fun _ hm ↦ hm.maxDegree_eq)
    (fun hnonreg hall ↦ forall_degree_mul_compl_eq_maxDegree_imp hadd hnonreg hall)
    (fun hsum hmem v ↦ (degree_mul_compl_eq_maxDegree_iff (by omega) (G.minDegree_le_degree v)
      (G.degree_le_maxDegree v) (by omega) hadd).mpr ?_)
    (fun v ↦ degree_mul_compl_ge_maxDegree (by omega) (G.minDegree_le_degree v)
      (G.degree_le_maxDegree v) (by omega) hadd)
  rcases hmem v with h | h
  · exact Or.inr ⟨hsum, h⟩
  · exact Or.inl h

private lemma sum_prod_degree_le_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v ≤
      G.maxDegree ^ k * (Fintype.card V).choose k := by
  calc ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v
      ≤ ∑ _S ∈ (Finset.univ : Finset V).powersetCard k, G.maxDegree ^ k :=
        Finset.sum_le_sum fun S hS ↦ by
          calc ∏ v ∈ S, G.degree v
              ≤ ∏ _v ∈ S, G.maxDegree := Finset.prod_le_prod fun v _ ↦ G.degree_le_maxDegree v
            _ = G.maxDegree ^ k := by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    _ = G.maxDegree ^ k * (Fintype.card V).choose k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_powersetCard, Finset.card_univ]

private lemma sum_prod_compl_degree_le_minDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, Gᶜ.degree v ≤
      (Fintype.card V - G.minDegree - 1) ^ k * (Fintype.card V).choose k := by
  calc ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, Gᶜ.degree v
      ≤ ∑ _S ∈ (Finset.univ : Finset V).powersetCard k, (Fintype.card V - G.minDegree - 1) ^ k :=
        Finset.sum_le_sum fun S hS ↦ by
          calc ∏ v ∈ S, Gᶜ.degree v
              ≤ ∏ _v ∈ S, (Fintype.card V - G.minDegree - 1) :=
                Finset.prod_le_prod fun v _ ↦ by
                  rw [G.degree_compl v]
                  have := G.minDegree_le_degree v
                  omega
            _ = (Fintype.card V - G.minDegree - 1) ^ k := by
                rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    _ = _ := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_powersetCard, Finset.card_univ]

/-- Sum Nordhaus–Gaddum upper bound on `steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k`. -/
theorem steinerGutmanIndex_add_compl_le_pow_sum [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ} :
    steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k ≤
      (Fintype.card V - 1) * (G.maxDegree ^ k + (Fintype.card V - G.minDegree - 1) ^ k) *
        (Fintype.card V).choose k := by
  classical
  calc steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k
      ≤ (Fintype.card V - 1) *
            ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v +
          (Fintype.card V - 1) *
            ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, Gᶜ.degree v :=
        add_le_add (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k)
          (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hGc k)
    _ ≤ (Fintype.card V - 1) * (G.maxDegree ^ k * (Fintype.card V).choose k) +
          (Fintype.card V - 1) *
            ((Fintype.card V - G.minDegree - 1) ^ k * (Fintype.card V).choose k) :=
        add_le_add (Nat.mul_le_mul_left _ (sum_prod_degree_le_maxDegree G k))
          (Nat.mul_le_mul_left _ (sum_prod_compl_degree_le_minDegree G k))
    _ = _ := by ring

/-- Equality characterization for the sum Nordhaus–Gaddum upper bound. -/
theorem steinerGutmanIndex_add_compl_eq_pow_sum_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hGc : Gᶜ.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    steinerGutmanIndex G k + steinerGutmanIndex Gᶜ k =
        (Fintype.card V - 1) * (G.maxDegree ^ k + (Fintype.card V - G.minDegree - 1) ^ k) *
          (Fintype.card V).choose k ↔
      G.IsRegular ∧ k = Fintype.card V := by
  classical
  have ⟨hn4, _, _, _, hdeg_pos, _⟩ := card_verts_and_degrees_pos hG hGc hk2 hkn
  let P := (Finset.univ : Finset V).powersetCard k
  have h1 := steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k
  have h2 := steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hGc k
  have hm1 := Nat.mul_le_mul_left (Fintype.card V - 1) (sum_prod_degree_le_maxDegree G k)
  have hm2 := Nat.mul_le_mul_left (Fintype.card V - 1) (sum_prod_compl_degree_le_minDegree G k)
  constructor
  · intro heq
    have h1_eq : steinerGutmanIndex G k = (Fintype.card V - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v := by
      nlinarith
    have hk_eq : k = Fintype.card V :=
      (steinerGutmanIndex_eq_card_verts_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mp h1_eq
    subst hk_eq
    have hPuniv : P = {Finset.univ} := by
      dsimp [P]
      rw [← Finset.card_univ]
      exact Finset.powersetCard_self Finset.univ
    have hmul_eq : (Fintype.card V - 1) * ∑ S ∈ P, ∏ v ∈ S, G.degree v =
        (Fintype.card V - 1) *
          (G.maxDegree ^ Fintype.card V * (Fintype.card V).choose (Fintype.card V)) := by
      nlinarith
    have hs1_eq := Nat.mul_left_cancel (by omega : 0 < Fintype.card V - 1) hmul_eq
    rw [hPuniv, Finset.sum_singleton, Nat.choose_self, mul_one] at hs1_eq
    have hprod_eq : ∏ v : V, G.degree v = ∏ _v : V, G.maxDegree := by
      rw [hs1_eq, Finset.prod_const, Finset.card_univ]
    exact ⟨⟨G.maxDegree, fun v ↦ eq_of_prod_eq_of_le_nat Finset.univ (fun w _ ↦ hdeg_pos w)
      (fun w _ ↦ G.degree_le_maxDegree w) hprod_eq (Finset.mem_univ v)⟩, rfl⟩
  · rintro ⟨hreg, rfl⟩
    have hmin_eq := hreg.isRegularOfDegree_minDegree
    have hmax_eq : G.minDegree = G.maxDegree := (isRegular_iff_minDegree_eq_maxDegree G).mp hreg
    have hc_reg : Gᶜ.IsRegularOfDegree (Fintype.card V - G.minDegree - 1) := fun v ↦ by
      rw [G.degree_compl v, hmin_eq v]
      omega
    rw [steinerGutmanIndex_card_of_isRegularOfDegree hG hmin_eq,
      steinerGutmanIndex_card_of_isRegularOfDegree hGc hc_reg,
      Nat.choose_self, mul_one, hmax_eq]
    ring

end SumBounds

end Papers.arxiv_2107_05742

end
