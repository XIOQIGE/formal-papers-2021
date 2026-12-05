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

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Count and Degree-Extremal Bounds for the Steiner $k$-Gutman Index

Formalization of Section 2 Lemma 2.2 (``) and the upper and $\delta \ge 2$ lower
parts of Proposition 2.1 (``) of `arXiv:2107.05742`
(`main.tex`), under standard Lean axioms inside
`Papers.arxiv_2107_05742`:

1. **Lemma 2.2**: upper bound `(n - 1) * (2m / k)^k * C(n - 1, k - 1)^k` and lower bounds for
   $\delta \ge 2$ and $\delta = 1$.
2. **Proposition 2.1 (upper bound)**: `2m(n - 1) C(n - 1, k - 1) \Delta^{k - 1} / k`, with equality
   if and only if `G` is regular and `k = n`.
3. **Proposition 2.1 ($\delta \ge 2$ lower bound)**: `2m(k - 1) C(n - 1, k - 1) \delta^{k - 1} / k`,
   with equality if and only if `G` is regular and `(n - k + 1)`-vertex-connected.

## Main declarations

- `steinerGutmanIndex_le_pow_two_mul_card_edgeFinset`,
  `two_mul_card_edgeFinset_mul_le_steinerGutmanIndex_of_two_le_minDegree`,
  `card_sub_one_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one`
- `steinerGutmanIndex_le_maxDegree_bound`, `steinerGutmanIndex_eq_maxDegree_bound_iff`
- `minDegree_bound_le_steinerGutmanIndex`,
  `steinerGutmanIndex_eq_minDegree_bound_iff_of_two_le_minDegree`

## Source correspondence

Corresponds to `main.tex`, Section 2 Lemma 2.2 (``,
`lines 296–308`) and Proposition 2.1 (``, `lines 313–333, 336–416, 437–449`).

## Formalization Notes

None for these parts.
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

/-! ### 1. Edge-Count and Order Bounds (Lemma 2.2) -/

section EdgeOrderBounds

variable {V : Type*}

private lemma sum_pow_le_pow_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ s, f i ^ k ≤ (∑ i ∈ s, f i) ^ k := by
  classical
  have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ k + b ^ k ≤ (a + b) ^ k := by
    intro a b ha hb
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 := pow_le_pow_left₀ ha (le_add_of_nonneg_right hb) m
    have h2 := pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) m
    calc a ^ (m + 1) + b ^ (m + 1) = a * a ^ m + b * b ^ m := by ring
      _ ≤ a * (a + b) ^ m + b * (a + b) ^ m :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = (a + b) ^ (m + 1) := by ring
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [zero_pow (by omega)]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl (ih hfs)).trans (hadd _ _ hfa (Finset.sum_nonneg hfs))

private lemma sum_le_prod_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hs : 2 ≤ s.card) (hf : ∀ i ∈ s, 2 ≤ f i) : ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 2 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.card_insert_of_notMem ha] at hs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rcases eq_or_lt_of_le (by omega : 1 ≤ s.card) with hs1 | hs2
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs1.symm
      have hfb := hfs b (Finset.mem_singleton_self b)
      simp only [Finset.sum_singleton, Finset.prod_singleton]
      nlinarith
    · have ihs := ih hs2 hfs
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hprod2 : 2 ≤ ∏ i ∈ s, f i := (hfs b hb).trans
        ((Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i hi ↦
          by have := hfs i (Finset.erase_subset _ _ hi); omega)).trans_eq
          (Finset.mul_prod_erase s f hb))
      nlinarith

/-- Upper bound on `steinerGutmanIndex G k` in terms of `|V|`, `#G.edgeFinset`, and `k`. -/
theorem steinerGutmanIndex_le_pow_two_mul_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) ≤
      (Fintype.card V - 1 : ℝ) * (2 * (#G.edgeFinset : ℝ) / k) ^ k *
        ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ k := by
  classical
  have hn1 : 1 ≤ Fintype.card V := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1R : (steinerGutmanIndex G k : ℝ) ≤
      (Fintype.card V - 1 : ℝ) *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, (G.degree v : ℝ) := by
    have hc : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V - 1 : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have := Nat.cast_le (α := ℝ).mpr
      (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k)
    push_cast at this
    rwa [hc] at this
  have hamgm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
      ∏ v ∈ S, (G.degree v : ℝ) ≤ ((∑ v ∈ S, (G.degree v : ℝ)) / k) ^ k := fun S hS ↦ by
    have hSk := (Finset.mem_powersetCard.mp hS).2
    have hgm := Real.geom_mean_le_arith_mean_weighted S (fun _ ↦ (1 : ℝ) / k)
      (fun v ↦ (G.degree v : ℝ)) (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, hSk, nsmul_eq_mul, mul_one_div_cancel hk0.ne'])
      (fun _ _ ↦ Nat.cast_nonneg _)
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hgm k
    have hprod_lhs : (∏ v ∈ S, (G.degree v : ℝ) ^ ((1 : ℝ) / k)) ^ k =
        ∏ v ∈ S, (G.degree v : ℝ) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel hk0.ne', Real.rpow_one]
    have hrhs : ∑ v ∈ S, (1 : ℝ) / k * (G.degree v : ℝ) = (∑ v ∈ S, (G.degree v : ℝ)) / k := by
      rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
    rwa [hprod_lhs, hrhs] at hpow
  have hsum_deg :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, (G.degree v : ℝ) ≤
        (2 * (#G.edgeFinset : ℝ) / k) ^ k * ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ k :=
    calc ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, (G.degree v : ℝ)
        ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            ((∑ v ∈ S, (G.degree v : ℝ)) / k) ^ k := Finset.sum_le_sum hamgm
      _ = (∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            (∑ v ∈ S, (G.degree v : ℝ)) ^ k) / (k : ℝ) ^ k := by simp_rw [div_pow, ← Finset.sum_div]
      _ ≤ (∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            ∑ v ∈ S, (G.degree v : ℝ)) ^ k / (k : ℝ) ^ k := by
          gcongr
          exact sum_pow_le_pow_sum_real _ _
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by omega)
      _ = (2 * (#G.edgeFinset : ℝ) / k) ^ k *
            ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ k := by
          have := congrArg (Nat.cast (R := ℝ)) (sum_powersetCard_sum_degree G (by omega) hkn)
          push_cast at this
          rw [this]
          ring
  refine h1R.trans ?_
  have hnonneg : (0 : ℝ) ≤ Fintype.card V - 1 := sub_nonneg.mpr (by exact_mod_cast hn1)
  calc (Fintype.card V - 1 : ℝ) *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, (G.degree v : ℝ)
      ≤ (Fintype.card V - 1 : ℝ) * ((2 * (#G.edgeFinset : ℝ) / k) ^ k *
          ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hsum_deg hnonneg
    _ = (Fintype.card V - 1 : ℝ) * (2 * (#G.edgeFinset : ℝ) / k) ^ k *
          ((Fintype.card V - 1).choose (k - 1) : ℝ) ^ k := by ring

/-- Lower bound on `steinerGutmanIndex G k` when `2 ≤ G.minDegree`. -/
theorem two_mul_card_edgeFinset_mul_le_steinerGutmanIndex_of_two_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hδ : 2 ≤ G.minDegree) :
    2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) ≤
      steinerGutmanIndex G k := by
  have h2 : ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v ≤
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v :=
    Finset.sum_le_sum fun S hS ↦ sum_le_prod_of_two_le S (fun v ↦ G.degree v)
      ((Finset.mem_powersetCard.mp hS).2 ▸ hk2) fun v _ ↦ hδ.trans (G.minDegree_le_degree v)
  calc 2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1)
      = (k - 1) * (2 * #G.edgeFinset * (Fintype.card V - 1).choose (k - 1)) := by ring
    _ = (k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v := by
        rw [sum_powersetCard_sum_degree G (by omega) hkn]
    _ ≤ (k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v :=
        Nat.mul_le_mul_left _ h2
    _ ≤ steinerGutmanIndex G k := card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k

/-- Lower bound on `steinerGutmanIndex G k` when `G.minDegree = 1`. -/
theorem card_sub_one_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) (hδ : G.minDegree = 1) :
    (k - 1) * (Fintype.card V).choose k ≤ steinerGutmanIndex G k := by
  have hδ1 : 1 ≤ G.minDegree := by omega
  calc (k - 1) * (Fintype.card V).choose k
      = (k - 1) * ∑ _S ∈ (Finset.univ : Finset V).powersetCard k, 1 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_one]
    _ ≤ (k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun S _ ↦
          Finset.one_le_prod fun v _ ↦ hδ1.trans (G.minDegree_le_degree v))
    _ ≤ steinerGutmanIndex G k := card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k

end EdgeOrderBounds

/-! ### 2. Degree-Extremal Upper and Minimum-Degree Lower Bounds (Prop. 2.1) -/

section DegreeExtremalBounds

variable {V : Type*}

private lemma k_mul_prod_degree_le_sum_mul_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) {S : Finset V} (hSk : S.card = k) :
    k * ∏ v ∈ S, G.degree v ≤ (∑ v ∈ S, G.degree v) * G.maxDegree ^ (k - 1) := by
  classical
  obtain ⟨v₀, hv₀, hv₀min⟩ :=
    S.exists_min_image (fun v ↦ G.degree v) (Finset.card_pos.mp (by omega))
  have hprod : ∏ v ∈ S, G.degree v ≤ G.degree v₀ * G.maxDegree ^ (k - 1) := by
    rw [← Finset.mul_prod_erase S _ hv₀]
    exact Nat.mul_le_mul_left _ ((Finset.prod_le_prod fun v _ ↦ G.degree_le_maxDegree v).trans_eq
      (by rw [Finset.prod_const, Finset.card_erase_of_mem hv₀, hSk]))
  have hsum : k * G.degree v₀ ≤ ∑ v ∈ S, G.degree v := by
    calc k * G.degree v₀ = ∑ _v ∈ S, G.degree v₀ := by rw [Finset.sum_const, hSk, smul_eq_mul]
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v hv ↦ hv₀min v hv
  calc k * ∏ v ∈ S, G.degree v ≤ k * (G.degree v₀ * G.maxDegree ^ (k - 1)) :=
        Nat.mul_le_mul_left _ hprod
    _ = (k * G.degree v₀) * G.maxDegree ^ (k - 1) := by ring
    _ ≤ (∑ v ∈ S, G.degree v) * G.maxDegree ^ (k - 1) := Nat.mul_le_mul_right _ hsum

private lemma k_mul_card_sub_one_sum_le_maxDegree_nat [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    k * ((Fintype.card V - 1) *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) ≤
      2 * #G.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
        G.maxDegree ^ (k - 1) := by
  have hsum : k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v ≤
      (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v) *
        G.maxDegree ^ (k - 1) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun S hS ↦
      k_mul_prod_degree_le_sum_mul_maxDegree G hk1 (Finset.mem_powersetCard.mp hS).2
  rw [sum_powersetCard_sum_degree G hk1 hkn] at hsum
  calc k * ((Fintype.card V - 1) *
        ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v)
      = (Fintype.card V - 1) *
          (k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) := by ring
    _ ≤ (Fintype.card V - 1) * (2 * #G.edgeFinset * (Fintype.card V - 1).choose (k - 1) *
          G.maxDegree ^ (k - 1)) := Nat.mul_le_mul_left _ hsum
    _ = 2 * #G.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
          G.maxDegree ^ (k - 1) := by ring

/-- Sharp upper bound on `steinerGutmanIndex G k` in terms of `n`, `m`, `k`, and `G.maxDegree`. -/
theorem steinerGutmanIndex_le_maxDegree_bound [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) ≤
      2 * (#G.edgeFinset : ℝ) * (Fintype.card V - 1 : ℝ) *
        ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.maxDegree : ℝ) ^ (k - 1) / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnat := (Nat.mul_le_mul_left k
    (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k)).trans
    (k_mul_card_sub_one_sum_le_maxDegree_nat G (by omega) hkn)
  have hc : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V - 1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hR := Nat.cast_le (α := ℝ).mpr hnat
  push_cast at hR
  rw [hc] at hR
  exact (le_div_iff₀' hk0).mpr hR

/-- Equality holds in the maximum-degree upper bound if and only if `G` is regular and
`k = Fintype.card V`. -/
theorem steinerGutmanIndex_eq_maxDegree_bound_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    (steinerGutmanIndex G k : ℝ) =
        2 * (#G.edgeFinset : ℝ) * (Fintype.card V - 1 : ℝ) *
          ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.maxDegree : ℝ) ^ (k - 1) / k ↔
      G.IsRegular ∧ k = Fintype.card V := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V - 1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hiff_nat :
      ((steinerGutmanIndex G k : ℝ) =
        2 * (#G.edgeFinset : ℝ) * (Fintype.card V - 1 : ℝ) *
          ((Fintype.card V - 1).choose (k - 1) : ℝ) * (G.maxDegree : ℝ) ^ (k - 1) / k) ↔
      k * steinerGutmanIndex G k =
        2 * #G.edgeFinset * (Fintype.card V - 1) * (Fintype.card V - 1).choose (k - 1) *
          G.maxDegree ^ (k - 1) := by
    rw [eq_div_iff hk0.ne', mul_comm (steinerGutmanIndex G k : ℝ) (k : ℝ), ← hc]
    exact_mod_cast Iff.rfl
  rw [hiff_nat]
  constructor
  · intro heq
    have h1 := Nat.mul_le_mul_left k
      (steinerGutmanIndex_le_card_verts_sub_one_mul_sum_prod_degree hG k)
    have heq1 : k * steinerGutmanIndex G k =
        k * ((Fintype.card V - 1) *
          ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) :=
      le_antisymm h1 (heq ▸ k_mul_card_sub_one_sum_le_maxDegree_nat G (by omega) hkn)
    have hkn_eq : k = Fintype.card V :=
      (steinerGutmanIndex_eq_card_verts_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mp
        (Nat.mul_left_cancel (by omega) heq1)
    subst hkn_eq
    refine ⟨?_, rfl⟩
    have : Nonempty V := hG.nonempty
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    have hpow_pos : 0 < G.maxDegree ^ (Fintype.card V - 1) := pow_pos
      (lt_of_lt_of_le (degree_pos_of_connected hG (by omega) v₀) (G.degree_le_maxDegree v₀)) _
    have heq2 : Fintype.card V * ((Fintype.card V - 1) * ∏ v : V, G.degree v) =
        (∑ v : V, G.degree v) * (Fintype.card V - 1) * G.maxDegree ^ (Fintype.card V - 1) := by
      simpa [← Finset.card_univ, Finset.powersetCard_self, Finset.sum_singleton,
        Nat.choose_self, G.sum_degrees_eq_twice_card_edges] using heq1.symm.trans heq
    have hprod_le : ∏ v : V, G.degree v ≤ G.degree v₀ * G.maxDegree ^ (Fintype.card V - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
      exact Nat.mul_le_mul_left _ ((Finset.prod_le_prod fun v _ ↦ G.degree_le_maxDegree v).trans_eq
        (by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
          Finset.card_univ]))
    have hsum_ge : Fintype.card V * G.degree v₀ ≤ ∑ v : V, G.degree v := by
      calc Fintype.card V * G.degree v₀ = ∑ _v : V, G.degree v₀ := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hv₀ ▸ G.minDegree_le_degree v
    have hmul_le := Nat.mul_le_mul_left
      ((Fintype.card V - 1) * G.maxDegree ^ (Fintype.card V - 1)) hsum_ge
    have hmul_ge : (Fintype.card V - 1) * G.maxDegree ^ (Fintype.card V - 1) *
        (∑ v : V, G.degree v) ≤
        (Fintype.card V - 1) * G.maxDegree ^ (Fintype.card V - 1) *
        (Fintype.card V * G.degree v₀) :=
      calc (Fintype.card V - 1) * G.maxDegree ^ (Fintype.card V - 1) * (∑ v : V, G.degree v)
          = Fintype.card V * ((Fintype.card V - 1) * ∏ v : V, G.degree v) := by rw [heq2]; ring
        _ ≤ Fintype.card V * ((Fintype.card V - 1) *
              (G.degree v₀ * G.maxDegree ^ (Fintype.card V - 1))) := by gcongr
        _ = (Fintype.card V - 1) * G.maxDegree ^ (Fintype.card V - 1) *
              (Fintype.card V * G.degree v₀) := by ring
    have hsum_eq : ∑ _v ∈ (Finset.univ : Finset V), G.degree v₀ =
        ∑ v ∈ (Finset.univ : Finset V), G.degree v := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact (Nat.mul_left_cancel (Nat.mul_pos (by omega) hpow_pos)
        (le_antisymm hmul_ge hmul_le)).symm
    have hall := (Finset.sum_eq_sum_iff_of_le fun v _ ↦ hv₀ ▸ G.minDegree_le_degree v).mp hsum_eq
    exact ⟨G.degree v₀, fun v ↦ (hall v (Finset.mem_univ v)).symm⟩
  · rintro ⟨hreg, rfl⟩
    have : Nonempty V := hG.nonempty
    have hregd := hreg.isRegularOfDegree_minDegree
    have hmax := ((isRegular_iff_minDegree_eq_maxDegree G).mp hreg).symm
    have hedge : 2 * #G.edgeFinset = Fintype.card V * G.minDegree := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact (Finset.sum_congr rfl fun v _ ↦ hregd v).trans
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    rw [steinerGutmanIndex_card_of_isRegularOfDegree hG hregd, hmax, hedge, Nat.choose_self]
    calc Fintype.card V * (G.minDegree ^ Fintype.card V * (Fintype.card V - 1))
        = Fintype.card V * (G.minDegree ^ (Fintype.card V - 1 + 1) * (Fintype.card V - 1)) := by
          rw [Nat.sub_add_cancel (by omega)]
      _ = Fintype.card V * G.minDegree * (Fintype.card V - 1) * 1 *
            G.minDegree ^ (Fintype.card V - 1) := by rw [pow_succ]; ring

private lemma sum_mul_minDegree_le_k_mul_prod_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) {S : Finset V} (hSk : S.card = k) :
    (∑ v ∈ S, G.degree v) * G.minDegree ^ (k - 1) ≤ k * ∏ v ∈ S, G.degree v := by
  classical
  obtain ⟨v₀, hv₀, hv₀max⟩ :=
    S.exists_max_image (fun v ↦ G.degree v) (Finset.card_pos.mp (by omega))
  have hsum : ∑ v ∈ S, G.degree v ≤ k * G.degree v₀ :=
    (Finset.sum_le_sum fun v hv ↦ hv₀max v hv).trans_eq
      (by rw [Finset.sum_const, hSk, smul_eq_mul])
  have hprod : G.degree v₀ * G.minDegree ^ (k - 1) ≤ ∏ v ∈ S, G.degree v := by
    rw [← Finset.mul_prod_erase S _ hv₀]
    have hpow : G.minDegree ^ (k - 1) = ∏ _v ∈ S.erase v₀, G.minDegree := by
      rw [Finset.prod_const, Finset.card_erase_of_mem hv₀, hSk]
    exact Nat.mul_le_mul_left _
      (hpow.trans_le (Finset.prod_le_prod fun v _ ↦ G.minDegree_le_degree v))
  calc (∑ v ∈ S, G.degree v) * G.minDegree ^ (k - 1)
      ≤ (k * G.degree v₀) * G.minDegree ^ (k - 1) := Nat.mul_le_mul_right _ hsum
    _ = k * (G.degree v₀ * G.minDegree ^ (k - 1)) := by ring
    _ ≤ k * ∏ v ∈ S, G.degree v := Nat.mul_le_mul_left _ hprod

private lemma minDegree_mul_choose_le_k_mul_sub_one_sum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) * G.minDegree ^ (k - 1) ≤
      k * ((k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) := by
  have hsum : (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v) *
        G.minDegree ^ (k - 1) ≤
      k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS ↦
      sum_mul_minDegree_le_k_mul_prod_degree G hk1 (Finset.mem_powersetCard.mp hS).2
  rw [sum_powersetCard_sum_degree G hk1 hkn] at hsum
  calc 2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) * G.minDegree ^ (k - 1)
      = (k - 1) * (2 * #G.edgeFinset * (Fintype.card V - 1).choose (k - 1) *
          G.minDegree ^ (k - 1)) := by ring
    _ ≤ (k - 1) * (k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) :=
        Nat.mul_le_mul_left _ hsum
    _ = k * ((k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) := by
        ring

/-- Sharp lower bound on `steinerGutmanIndex G k` in terms of `n`, `m`, `k`, and `G.minDegree`
for any connected graph with `2 ≤ k ≤ Fintype.card V`. -/
theorem minDegree_bound_le_steinerGutmanIndex [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
        (G.minDegree : ℝ) ^ (k - 1) / k ≤
      (steinerGutmanIndex G k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnat := (minDegree_mul_choose_le_k_mul_sub_one_sum G (by omega) hkn).trans
    (Nat.mul_le_mul_left k (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k))
  have hkc : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hR := Nat.cast_le (α := ℝ).mpr hnat
  push_cast at hR
  rw [hkc] at hR
  exact (div_le_iff₀' hk0).mpr hR

/-- When `2 ≤ G.minDegree`, equality holds in the minimum-degree lower bound if and only if
`G` is regular and `(Fintype.card V - k + 1)`-vertex-connected. -/
theorem steinerGutmanIndex_eq_minDegree_bound_iff_of_two_le_minDegree [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hδ : 2 ≤ G.minDegree) :
    (steinerGutmanIndex G k : ℝ) =
        2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
          (G.minDegree : ℝ) ^ (k - 1) / k ↔
      G.IsRegular ∧ G.IsVertexConnected ((Fintype.card V - k + 1 : ℕ) : ℕ∞) := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkc : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hiff_nat :
      ((steinerGutmanIndex G k : ℝ) =
        2 * (#G.edgeFinset : ℝ) * (k - 1 : ℝ) * ((Fintype.card V - 1).choose (k - 1) : ℝ) *
          (G.minDegree : ℝ) ^ (k - 1) / k) ↔
      k * steinerGutmanIndex G k =
        2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) *
          G.minDegree ^ (k - 1) := by
    rw [eq_div_iff hk0.ne', mul_comm (steinerGutmanIndex G k : ℝ) (k : ℝ), ← hkc]
    exact_mod_cast Iff.rfl
  rw [hiff_nat]
  constructor
  · intro heq
    have h1 := Nat.mul_le_mul_left k (card_sub_one_mul_sum_prod_degree_le_steinerGutmanIndex hG k)
    have heq1 :
        k * ((k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v) =
          k * steinerGutmanIndex G k :=
      le_antisymm h1 (heq.symm ▸ minDegree_mul_choose_le_k_mul_sub_one_sum G (by omega) hkn)
    have hdist_eq : steinerGutmanIndex G k =
        (k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v :=
      (Nat.mul_left_cancel (by omega) heq1).symm
    have hvc := (forall_steinerDist_eq_iff_isVertexConnected hG hk2 hkn).mp
      ((steinerGutmanIndex_eq_card_sub_one_mul_sum_prod_degree_iff hG hk2 hkn).mp hdist_eq)
    have heq2 : (∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∑ v ∈ S, G.degree v) *
          G.minDegree ^ (k - 1) =
        k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v := by
      rw [sum_powersetCard_sum_degree G (by omega) hkn]
      have hmul : (k - 1) * (k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
            ∏ v ∈ S, G.degree v) =
          (k - 1) * (2 * #G.edgeFinset * (Fintype.card V - 1).choose (k - 1) *
            G.minDegree ^ (k - 1)) := by
        calc (k - 1) * (k * ∑ S ∈ (Finset.univ : Finset V).powersetCard k, ∏ v ∈ S, G.degree v)
            = k * ((k - 1) * ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
                ∏ v ∈ S, G.degree v) := by ring
          _ = 2 * #G.edgeFinset * (k - 1) * (Fintype.card V - 1).choose (k - 1) *
                G.minDegree ^ (k - 1) := heq1.trans heq
          _ = (k - 1) * (2 * #G.edgeFinset * (Fintype.card V - 1).choose (k - 1) *
                G.minDegree ^ (k - 1)) := by ring
      exact (Nat.mul_left_cancel (by omega : 0 < k - 1) hmul).symm
    rw [Finset.sum_mul, Finset.mul_sum] at heq2
    have hterm := (Finset.sum_eq_sum_iff_of_le fun S hS ↦
      sum_mul_minDegree_le_k_mul_prod_degree G (by omega)
        (Finset.mem_powersetCard.mp hS).2).mp heq2
    have hconst : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
        ∀ u ∈ S, ∀ v ∈ S, G.degree u = G.degree v := fun S hS u hu v hv ↦ by
      have hSk := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨v₀, hv₀, hv₀max⟩ := S.exists_max_image (fun x ↦ G.degree x)
        (Finset.card_pos.mp (by omega))
      have h1S : (∑ x ∈ S, G.degree x) * G.minDegree ^ (k - 1) ≤
          (k * G.degree v₀) * G.minDegree ^ (k - 1) := by
        gcongr
        calc ∑ x ∈ S, G.degree x ≤ ∑ _x ∈ S, G.degree v₀ :=
              Finset.sum_le_sum fun x hx ↦ hv₀max x hx
          _ = k * G.degree v₀ := by rw [Finset.sum_const, hSk, smul_eq_mul]
      have h2S : (k * G.degree v₀) * G.minDegree ^ (k - 1) ≤ k * ∏ x ∈ S, G.degree x := by
        have hpow : G.minDegree ^ (k - 1) = ∏ _x ∈ S.erase v₀, G.minDegree := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hv₀, hSk]
        have hprod : G.degree v₀ * G.minDegree ^ (k - 1) ≤ ∏ x ∈ S, G.degree x := by
          rw [← Finset.mul_prod_erase S _ hv₀]
          exact Nat.mul_le_mul_left _
            (hpow.trans_le (Finset.prod_le_prod fun x _ ↦ G.minDegree_le_degree x))
        calc (k * G.degree v₀) * G.minDegree ^ (k - 1)
            = k * (G.degree v₀ * G.minDegree ^ (k - 1)) := by ring
          _ ≤ k * ∏ x ∈ S, G.degree x := Nat.mul_le_mul_left _ hprod
      have hsum_eq : ∑ x ∈ S, G.degree x = ∑ _x ∈ S, G.degree v₀ := by
        rw [Finset.sum_const, hSk, smul_eq_mul]
        exact Nat.mul_right_cancel (pow_pos (by omega) _) (le_antisymm h1S (hterm S hS ▸ h2S))
      have hle_eq := (Finset.sum_eq_sum_iff_of_le fun x hx ↦ hv₀max x hx).mp hsum_eq
      exact (hle_eq u hu).trans (hle_eq v hv).symm
    obtain ⟨w₀⟩ := hG.nonempty
    refine ⟨⟨G.degree w₀, fun v ↦ ?_⟩, hvc⟩
    have hcard_ge : k - ({w₀, v} : Finset V).card ≤ (Finset.univ \ {w₀, v}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have : ({w₀, v} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_ge
    have hSk : (({w₀, v} : Finset V) ∪ T).card = k := by
      rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hTsub), hTcard]
      have : ({w₀, v} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    exact hconst _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩)
      v (Finset.mem_union_left _ (by simp)) w₀ (Finset.mem_union_left _ (by simp))
  · rintro ⟨hreg, hvc⟩
    have : Nonempty V := hG.nonempty
    have hregd := hreg.isRegularOfDegree_minDegree
    have hdist := (forall_steinerDist_eq_iff_isVertexConnected hG hk2 hkn).mpr hvc
    have hsgut :
        steinerGutmanIndex G k = (k - 1) * (Fintype.card V).choose k * G.minDegree ^ k := by
      rw [steinerGutmanIndex_def]
      have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
          (∏ v ∈ S, G.degree v) * steinerDist G S = G.minDegree ^ k * (k - 1) := fun S hS ↦ by
        have hprod : ∏ v ∈ S, G.degree v = G.minDegree ^ k :=
          (Finset.prod_congr rfl fun v _ ↦ hregd v).trans
            (by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2])
        rw [hprod, hdist S hS]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, smul_eq_mul]
      ring
    have hedge : 2 * #G.edgeFinset = Fintype.card V * G.minDegree := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact (Finset.sum_congr rfl fun v _ ↦ hregd v).trans
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    have hchoose : k * (Fintype.card V).choose k =
        Fintype.card V * (Fintype.card V - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (Fintype.card V - 1) (k - 1)
      rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega,
        show k - 1 + 1 = k by omega] at h
      rw [mul_comm k _, h, mul_comm]
    rw [hsgut, hedge]
    calc k * ((k - 1) * (Fintype.card V).choose k * G.minDegree ^ k)
        = (k - 1) * (k * (Fintype.card V).choose k) * G.minDegree ^ k := by ring
      _ = (k - 1) * (Fintype.card V * (Fintype.card V - 1).choose (k - 1)) *
            G.minDegree ^ ((k - 1) + 1) := by rw [hchoose, show k - 1 + 1 = k by omega]
      _ = Fintype.card V * G.minDegree * (k - 1) * (Fintype.card V - 1).choose (k - 1) *
            G.minDegree ^ (k - 1) := by rw [pow_succ]; ring

end DegreeExtremalBounds

end Papers.arxiv_2107_05742

end
