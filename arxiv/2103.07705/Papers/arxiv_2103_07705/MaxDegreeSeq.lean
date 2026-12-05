module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07705.ExtremalGraphs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unicyclic Graphs with Fixed Maximum Degree: Sequences and Majorization

Foundational degree-sequence setup and majorization bounds (under standard Lean axioms) for
Section 4 of Martínez-Pérez and Rodríguez, *Upper and lower bounds for topological indices on
unicyclic graphs* (`arXiv:2103.07705v1`, lines 661–773):

1. **Degree sequences `S_{2n}^\Delta` and `\Delta = 2` reduction**: `IsInS2nDelta`,
   `IsUnicyclic.sortedDegSeqNat_mem_S2nDelta`, `IsUnicyclic.iso_cycleGraph_of_maxDegree_eq_two`.
2. **Extremal sequences `y`, `z` and majorization**: `ySeqNat`, `ySeq`, `zSeqNat`, `zSeq`,
   sum/product evaluation formulas, `IsUnicyclic.ySeq_majorizedBy_sortedDegSeq` (`l:min uni D`),
   and `IsUnicyclic.sortedDegSeq_majorizedBy_zSeq` (`l:max uni D`).

## Main declarations

* `Papers.arxiv_2103_07705.IsInS2nDelta`,
  `Papers.arxiv_2103_07705.IsUnicyclic.sortedDegSeqNat_mem_S2nDelta`,
  `Papers.arxiv_2103_07705.IsUnicyclic.iso_cycleGraph_of_maxDegree_eq_two`
* `Papers.arxiv_2103_07705.ySeqNat`, `Papers.arxiv_2103_07705.ySeq`,
  `Papers.arxiv_2103_07705.zSeqNat`, `Papers.arxiv_2103_07705.zSeq`,
  `Papers.arxiv_2103_07705.sum_ySeq_comp`, `Papers.arxiv_2103_07705.prod_ySeq_comp`,
  `Papers.arxiv_2103_07705.sum_zSeq_comp_case1`, `Papers.arxiv_2103_07705.prod_zSeq_comp_case1`,
  `Papers.arxiv_2103_07705.sum_zSeq_comp_case2`, `Papers.arxiv_2103_07705.prod_zSeq_comp_case2`,
  `Papers.arxiv_2103_07705.IsUnicyclic.ySeq_majorizedBy_sortedDegSeq`,
  `Papers.arxiv_2103_07705.IsUnicyclic.sortedDegSeq_majorizedBy_zSeq`

## Source correspondence

Corresponds to Section 4 setup, the unnumbered `\Delta = 2` remark, and Lemmas `l:min uni D` and
`l:max uni D` in Martínez-Pérez and Rodríguez (`arXiv:2103.07705`, lines 661–773).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2103_07705

/-! ### 1. `S_{2n}^\Delta` and the `\Delta = 2` Reduction -/

/-- The set `S_{2n}^\Delta` of tuples in `S_{2n}` whose largest coordinate equals `Δ`. -/
def IsInS2nDelta {n : ℕ} (Δ : ℕ) (x : Fin n → ℕ) : Prop :=
  IsInS2n x ∧ ∃ h0 : 0 < n, x ⟨0, h0⟩ = Δ

/-- Definitional unfolding of `IsInS2nDelta`. -/
theorem isInS2nDelta_def {n : ℕ} (Δ : ℕ) (x : Fin n → ℕ) :
    IsInS2nDelta Δ x ↔ IsInS2n x ∧ ∃ h0 : 0 < n, x ⟨0, h0⟩ = Δ := Iff.rfl

/-- Equivalence characterization of `IsInS2nDelta`. -/
@[simp, grind =]
theorem isInS2nDelta_iff {n : ℕ} {Δ : ℕ} {x : Fin n → ℕ} :
    IsInS2nDelta Δ x ↔ IsInS2n x ∧ ∃ h0 : 0 < n, x ⟨0, h0⟩ = Δ := Iff.rfl

/-- Every tuple in `S_{2n}^\Delta` belongs to `S_{2n}`. -/
theorem IsInS2nDelta.isInS2n {n Δ : ℕ} {x : Fin n → ℕ} (hx : IsInS2nDelta Δ x) : IsInS2n x := hx.1

/-- The first coordinate of any tuple in `S_{2n}^\Delta` equals `Δ`. -/
theorem IsInS2nDelta.zero_eq {n Δ : ℕ} {x : Fin n → ℕ} (hx : IsInS2nDelta Δ x) (h0 : 0 < n) :
    x ⟨0, h0⟩ = Δ := hx.2.choose_spec

/-- Every coordinate of a tuple in `S_{2n}^\Delta` is at most `Δ`. -/
theorem IsInS2nDelta.le_head {n Δ : ℕ} {x : Fin n → ℕ} (hx : IsInS2nDelta Δ x) (i : Fin n) :
    x i ≤ Δ :=
  (hx.1.2.1 (Fin.le_def.mpr (Nat.zero_le _))).trans_eq (hx.zero_eq (Fin.pos i))

/-- The `ℕ`-valued sorted degree sequence of a unicyclic graph belongs to `S_{2n}^\Delta`. -/
theorem IsUnicyclic.sortedDegSeqNat_mem_S2nDelta {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    IsInS2nDelta G.maxDegree (sortedDegSeqNat G) := by
  have : Nonempty V := hG.1.nonempty
  exact ⟨IsUnicyclic.sortedDegSeq_mem_S2n hG, Fintype.card_pos, sortedDegSeqNat_zero_eq_maxDegree G⟩

/-- A unicyclic graph with maximum degree `2` is isomorphic to `SimpleGraph.cycleGraph n`. -/
theorem IsUnicyclic.iso_cycleGraph_of_maxDegree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hΔ : G.maxDegree = 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
  have hle : ∀ v : V, G.degree v ≤ 2 := fun v ↦ hΔ ▸ G.degree_le_maxDegree v
  have hge : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    by_contra hlt
    have hsum : ∑ u : V, G.degree u < ∑ _u : V, 2 :=
      Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨v, Finset.mem_univ v, by omega⟩
    have hdegsum := IsUnicyclic.sum_degree_eq hG
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum; omega
  have hedges : G.edgeSet.ncard ≤ Fintype.card V := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hG.2]
  exact (SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_two_le_degree_of_ncard_edgeSet_le
    hG.1 hge hedges).2

/-! ### 2. Private Filtering, Prefix-Sum, and Partition Helpers -/

private lemma card_filter_Ico (n a b : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  refine Eq.trans ?_ (Fintype.card_fin (b - a))
  refine Finset.card_bij (fun i hi ↦ ⟨i.val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j _ ↦ ?_)
  · have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
    have hv := congrArg Fin.val h; exact Fin.ext (by dsimp only at hv; omega)
  · have hj := j.isLt
    exact ⟨⟨a + j.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
      Fin.ext (by dsimp only; omega)⟩

private lemma card_filter_ge (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val).card = n - k := by
  simpa [Fin.isLt] using card_filter_Ico n k n hk le_rfl

private lemma filter_lt_eq_map {n m : ℕ} (hm : m ≤ n) :
    Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
      Finset.univ.map ⟨fun j : Fin m ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩

@[to_additive]
private lemma prod_fin_split_head {M : Type*} [CommMonoid M] {n m : ℕ} (hm : m ≤ n)
    (g : Fin n → M) :
    ∏ i : Fin n, g i = (∏ j : Fin m, g ⟨j.val, by omega⟩) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), g i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < m),
    filter_lt_eq_map hm, Finset.prod_map]
  have htail : (Finset.univ.filter fun i : Fin n ↦ ¬i.val < m) =
      Finset.univ.filter fun i : Fin n ↦ m ≤ i.val := by ext i; simp
  rw [htail]; rfl

private def prefixSumNat {n : ℕ} (k : ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < k then x i else 0

private lemma prefixSum_natCast {n : ℕ} (k : ℕ) (x : Fin n → ℕ) :
    TauCeti.prefixSum k (fun i ↦ (x i : ℝ)) = (prefixSumNat k x : ℝ) := by
  rw [TauCeti.prefixSum_def, Finset.sum_filter, prefixSumNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

private lemma prefixSumNat_add_tail {n : ℕ} (k : ℕ) (x : Fin n → ℕ) :
    prefixSumNat k x + (∑ i : Fin n, if k ≤ i.val then x i else 0) = ∑ i : Fin n, x i := by
  rw [prefixSumNat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i.val < k <;> simp [hik, show (k ≤ i.val ↔ ¬i.val < k) by omega]

private lemma prefixSumNat_split_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : Fin n → ℕ) :
    prefixSumNat k a = a ⟨0, by omega⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < k), a i := by
  rw [prefixSumNat, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin n ↦ i.val = 0)]
  have h0 : (Finset.univ.filter fun i : Fin n ↦ i.val < k).filter (fun i : Fin n ↦ i.val = 0) =
      {⟨0, by omega⟩} := by ext i; simp [Fin.ext_iff]; omega
  have h1 : (Finset.univ.filter fun i : Fin n ↦ i.val < k).filter (fun i : Fin n ↦ ¬i.val = 0) =
      Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < k := by ext i; simp; omega
  rw [h0, h1, Finset.sum_singleton]

private lemma majorizedBy_natCast_of_antitone {n : ℕ} {a b : Fin n → ℕ}
    (ha : Antitone a) (hb : Antitone b) (hsum : ∑ i, a i = ∑ i, b i)
    (hle : ∀ k : ℕ, prefixSumNat k a ≤ prefixSumNat k b) :
    TauCeti.MajorizedBy (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  have haR : Antitone (fun i ↦ (a i : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr (ha h)
  have hbR : Antitone (fun i ↦ (b i : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr (hb h)
  refine ⟨fun k ↦ ?_, by exact_mod_cast hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone haR, TauCeti.decSort_eq_self_of_antitone hbR,
    prefixSum_natCast, prefixSum_natCast]
  exact Nat.cast_le.mpr (hle k)

/-! ### 3. Extremal Sequences `y` and `z` and Majorization Bounds -/

/-- The `ℕ`-valued lower extremal sequence `y = (Δ, 2, ..., 2, 1, ..., 1)` in `S_{2n}^\Delta`. -/
def ySeqNat (n Δ : ℕ) (i : Fin n) : ℕ :=
  if i.val = 0 then Δ else if i.val ≤ n - Δ + 1 then 2 else 1

/-- The `ℝ`-valued lower extremal sequence `y` in `Fin n → ℝ`. -/
def ySeq (n Δ : ℕ) (i : Fin n) : ℝ := (ySeqNat n Δ i : ℝ)

/-- Definitional unfolding of `ySeqNat`. -/
theorem ySeqNat_def (n Δ : ℕ) (i : Fin n) :
    ySeqNat n Δ i = if i.val = 0 then Δ else if i.val ≤ n - Δ + 1 then 2 else 1 := rfl

/-- Definitional unfolding of `ySeq`. -/
theorem ySeq_def (n Δ : ℕ) (i : Fin n) : ySeq n Δ i = (ySeqNat n Δ i : ℝ) := rfl

/-- First coordinate of `ySeqNat n Δ`. -/
@[simp, grind =]
theorem ySeqNat_zero {n Δ : ℕ} (h0 : 0 < n) : ySeqNat n Δ ⟨0, h0⟩ = Δ := rfl

/-- First coordinate of `ySeq n Δ`. -/
@[simp, grind =]
theorem ySeq_zero {n Δ : ℕ} (h0 : 0 < n) : ySeq n Δ ⟨0, h0⟩ = (Δ : ℝ) := rfl

/-- `ySeqNat n Δ` is nonincreasing (`Antitone`) for `2 ≤ Δ`. -/
theorem ySeqNat_antitone {n Δ : ℕ} (hΔ : 2 ≤ Δ) : Antitone (ySeqNat n Δ) := fun i j hij ↦ by
  dsimp only [ySeqNat]; have hijv : i.val ≤ j.val := hij; split_ifs <;> omega

/-- `ySeq n Δ` is nonincreasing (`Antitone`) for `2 ≤ Δ`. -/
theorem ySeq_antitone {n Δ : ℕ} (hΔ : 2 ≤ Δ) : Antitone (ySeq n Δ) :=
  fun _ _ hij ↦ Nat.cast_le.mpr (ySeqNat_antitone hΔ hij)

@[to_additive]
private lemma prod_ySeq_aux {M : Type*} [CommMonoid M] {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ)
    (hΔ2 : Δ ≤ n - 1) (g : ℕ → M) :
    ∏ i : Fin n, g (ySeqNat n Δ i) = g Δ * g 2 ^ (n - Δ + 1) * g 1 ^ (Δ - 2) := by
  rw [prod_fin_split_head (m := n - Δ + 2) (by omega), Fin.prod_univ_succ]
  have h1 : ∏ j : Fin (n - Δ + 1), g (ySeqNat n Δ ⟨j.succ.val, by omega⟩) =
      g 2 ^ (n - Δ + 1) := by
    calc ∏ j : Fin (n - Δ + 1), g (ySeqNat n Δ ⟨j.succ.val, by omega⟩)
        = ∏ _j : Fin (n - Δ + 1), g 2 := Finset.prod_congr rfl fun j _ ↦ by
          have hj := j.isLt; dsimp [ySeqNat]; split_ifs <;> first | rfl | omega
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - Δ + 2 ≤ i.val), g (ySeqNat n Δ i) =
      g 1 ^ (Δ - 2) := by
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - Δ + 2 ≤ i.val), g (ySeqNat n Δ i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ n - Δ + 2 ≤ i.val), g 1 :=
          Finset.prod_congr rfl fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            dsimp only [ySeqNat]; split_ifs <;> first | rfl | omega
      _ = _ := by rw [Finset.prod_const, card_filter_ge n (n - Δ + 2) (by omega),
          show n - (n - Δ + 2) = Δ - 2 by omega]
  have h0 : g (ySeqNat n Δ ⟨0, by omega⟩) = g Δ := by simp [ySeqNat]
  change g (ySeqNat n Δ ⟨0, _⟩) * _ * _ = _; rw [h0, h1, h2, mul_assoc]

/-- Sum of `g ∘ ySeqNat n Δ` in `ℕ` for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem sum_ySeq_nat {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) (g : ℕ → ℕ) :
    ∑ i : Fin n, g (ySeqNat n Δ i) = g Δ + (n - Δ + 1) * g 2 + (Δ - 2) * g 1 := by
  simpa [smul_eq_mul] using sum_ySeq_aux hn hΔ1 hΔ2 g

/-- Sum of `f ∘ ySeq n Δ` for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem sum_ySeq_comp {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (ySeq n Δ i) =
      f (Δ : ℝ) + ((n : ℝ) - (Δ : ℝ) + 1) * f 2 + ((Δ : ℝ) - 2) * f 1 := by
  simpa [ySeq, nsmul_eq_mul, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ n),
    Nat.cast_sub (by omega : 2 ≤ Δ)] using sum_ySeq_aux hn hΔ1 hΔ2 (fun k ↦ f (k : ℝ))

/-- Product of `f ∘ ySeq n Δ` for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem prod_ySeq_comp {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) (f : ℝ → ℝ) :
    ∏ i : Fin n, f (ySeq n Δ i) = f (Δ : ℝ) * f 2 ^ (n - Δ + 1) * f 1 ^ (Δ - 2) := by
  simpa [ySeq] using prod_ySeq_aux hn hΔ1 hΔ2 (fun k ↦ f (k : ℝ))

/-- For `n ≥ 4` and `3 ≤ Δ ≤ n - 1`, `ySeqNat n Δ` belongs to `S_{2n}^\Delta`. -/
theorem ySeqNat_mem_S2nDelta {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    IsInS2nDelta Δ (ySeqNat n Δ) := by
  have hsum : ∑ i : Fin n, ySeqNat n Δ i = 2 * n := by
    have hs := sum_ySeq_aux hn hΔ1 hΔ2 id; simp only [id_eq, smul_eq_mul] at hs; omega
  refine ⟨⟨by omega, ySeqNat_antitone (by omega), fun i ↦ ?_, hsum⟩, by omega, by simp [ySeqNat]⟩
  dsimp only [ySeqNat]; split_ifs <;> omega

/-- The `ℕ`-valued upper extremal sequence `z` in `S_{2n}^\Delta`. -/
def zSeqNat (n Δ : ℕ) (i : Fin n) : ℕ :=
  let q := n / (Δ - 1)
  if q = 1 ∨ n = 2 * Δ - 2 then
    if i.val = 0 then Δ else if i.val = 1 then n - Δ + 1 else if i.val = 2 then 2 else 1
  else
    if i.val < q then Δ else if i.val = q then n - q * (Δ - 1) + 1 else 1

/-- The `ℝ`-valued upper extremal sequence `z` in `Fin n → ℝ`. -/
def zSeq (n Δ : ℕ) (i : Fin n) : ℝ := (zSeqNat n Δ i : ℝ)

/-- Definitional unfolding of `zSeqNat`. -/
theorem zSeqNat_def (n Δ : ℕ) (i : Fin n) :
    zSeqNat n Δ i = let q := n / (Δ - 1)
      if q = 1 ∨ n = 2 * Δ - 2 then
        if i.val = 0 then Δ else if i.val = 1 then n - Δ + 1 else if i.val = 2 then 2 else 1
      else if i.val < q then Δ else if i.val = q then n - q * (Δ - 1) + 1 else 1 := rfl

/-- Definitional unfolding of `zSeq`. -/
theorem zSeq_def (n Δ : ℕ) (i : Fin n) : zSeq n Δ i = (zSeqNat n Δ i : ℝ) := rfl

private lemma zSeq_quot_bounds {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    1 ≤ n / (Δ - 1) ∧ (n / (Δ - 1)) * (Δ - 1) ≤ n ∧ n < (n / (Δ - 1) + 1) * (Δ - 1) := by
  have hd : 0 < Δ - 1 := by omega
  exact ⟨Nat.div_pos (by omega) hd, Nat.div_mul_le_self n (Δ - 1), by
    have hm := Nat.lt_div_mul_add (a := n) hd; linarith⟩

/-- Degree bounds in Case 1 (`q = 1` or `n = 2Δ - 2`): `2 ≤ n - Δ + 1 ≤ Δ - 1`. -/
theorem zSeq_case1_bounds {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hcase : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) : 2 ≤ n - Δ + 1 ∧ n - Δ + 1 ≤ Δ - 1 := by
  rcases hcase with hq | hn2
  · have ⟨_, _, h3⟩ := zSeq_quot_bounds hn hΔ1 hΔ2; rw [hq] at h3; omega
  · omega

/-- Quotient and remainder bounds in Case 2 (`q ≥ 2` and `n ≠ 2Δ - 2`). -/
theorem zSeq_case2_bounds {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hcase : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) :
    2 ≤ n / (Δ - 1) ∧ n / (Δ - 1) + 1 < n ∧ 1 ≤ n - (n / (Δ - 1)) * (Δ - 1) + 1 ∧
      n - (n / (Δ - 1)) * (Δ - 1) + 1 ≤ Δ - 1 ∧
      (n - (n / (Δ - 1)) * (Δ - 1) + 1 = 1 → 3 ≤ n / (Δ - 1)) := by
  have ⟨_, hqle, hqlt⟩ := zSeq_quot_bounds hn hΔ1 hΔ2
  have hq2 : 2 ≤ n / (Δ - 1) := by have : n / (Δ - 1) ≠ 1 := fun h ↦ hcase (Or.inl h); omega
  have hmul : 2 * (n / (Δ - 1)) ≤ (n / (Δ - 1)) * (Δ - 1) := by
    calc 2 * (n / (Δ - 1)) = (n / (Δ - 1)) * 2 := by ring
      _ ≤ (n / (Δ - 1)) * (Δ - 1) := Nat.mul_le_mul_left _ (by omega)
  have hr_le : n - (n / (Δ - 1)) * (Δ - 1) + 1 ≤ Δ - 1 := by
    have : (n / (Δ - 1) + 1) * (Δ - 1) = (n / (Δ - 1)) * (Δ - 1) + (Δ - 1) := by ring
    omega
  have hr1 : n - (n / (Δ - 1)) * (Δ - 1) + 1 = 1 → 3 ≤ n / (Δ - 1) := fun hr ↦ by
    by_contra hlt; have hqeq : n / (Δ - 1) = 2 := by omega
    rw [hqeq] at hr hqle; exact hcase (Or.inr (by omega))
  exact ⟨hq2, by omega, by omega, hr_le, hr1⟩

/-- `zSeqNat n Δ` is nonincreasing for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem zSeqNat_antitone {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    Antitone (zSeqNat n Δ) := by
  intro i j hij; have hijv : i.val ≤ j.val := hij; dsimp only [zSeqNat]
  by_cases hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
  · have hs := zSeq_case1_bounds hn hΔ1 hΔ2 hc
    rw [ite_eq_left hc, ite_eq_left hc]; split_ifs <;> omega
  · have hb := zSeq_case2_bounds hn hΔ1 hΔ2 hc
    rw [ite_eq_right hc, ite_eq_right hc]; split_ifs <;> omega

/-- `zSeq n Δ` is nonincreasing for `n ≥ 4` and `3 ≤ Δ ≤ n - 1`. -/
theorem zSeq_antitone {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    Antitone (zSeq n Δ) :=
  fun _ _ hij ↦ Nat.cast_le.mpr (zSeqNat_antitone hn hΔ1 hΔ2 hij)

@[to_additive]
private lemma prod_zSeq_case1_aux {M : Type*} [CommMonoid M] {n Δ : ℕ} (hn : 4 ≤ n)
    (hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) (g : ℕ → M) :
    ∏ i : Fin n, g (zSeqNat n Δ i) = g Δ * g (n - Δ + 1) * g 2 * g 1 ^ (n - 3) := by
  rw [prod_fin_split_head (m := 3) (by omega), Fin.prod_univ_three]
  have htail : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.val), g (zSeqNat n Δ i) =
      g 1 ^ (n - 3) := by
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.val), g (zSeqNat n Δ i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.val), g 1 :=
          Finset.prod_congr rfl fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; dsimp only [zSeqNat]; rw [ite_eq_left hc]
            split_ifs <;> first | rfl | omega
      _ = _ := by rw [Finset.prod_const, card_filter_ge n 3 (by omega)]
  change g (zSeqNat n Δ ⟨0, _⟩) * g (zSeqNat n Δ ⟨1, _⟩) * g (zSeqNat n Δ ⟨2, _⟩) * _ = _
  rw [htail]; dsimp only [zSeqNat]
  simp only [ite_eq_left hc, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]

@[to_additive]
private lemma prod_zSeq_case2_aux {M : Type*} [CommMonoid M] {n Δ : ℕ} (hn : 4 ≤ n)
    (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) (hc : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) (g : ℕ → M) :
    let q := n / (Δ - 1)
    ∏ i : Fin n, g (zSeqNat n Δ i) = g Δ ^ q * g (n - q * (Δ - 1) + 1) * g 1 ^ (n - q - 1) := by
  dsimp only; have ⟨hq2, hqn, _, _, _⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc
  rw [prod_fin_split_head (m := n / (Δ - 1) + 1) (by omega), Fin.prod_univ_castSucc]
  have hhead : ∏ j : Fin (n / (Δ - 1)), g (zSeqNat n Δ ⟨j.castSucc.val, by omega⟩) =
      g Δ ^ (n / (Δ - 1)) := by
    calc ∏ j : Fin (n / (Δ - 1)), g (zSeqNat n Δ ⟨j.castSucc.val, by omega⟩)
        = ∏ _j : Fin (n / (Δ - 1)), g Δ := Finset.prod_congr rfl fun j _ ↦ by
          have hj := j.isLt; dsimp only [zSeqNat]; simp only [Fin.val_castSucc]
          rw [ite_eq_right hc]; split_ifs; rfl
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmid : g (zSeqNat n Δ ⟨(Fin.last (n / (Δ - 1))).val, by omega⟩) =
      g (n - (n / (Δ - 1)) * (Δ - 1) + 1) := by
    have hv : (Fin.last (n / (Δ - 1))).val = n / (Δ - 1) := Fin.val_last _
    dsimp only [zSeqNat]; rw [ite_eq_right hc]; split_ifs <;> first | rfl | omega
  have htail : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / (Δ - 1) + 1 ≤ i.val),
      g (zSeqNat n Δ i) = g 1 ^ (n - n / (Δ - 1) - 1) := by
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n / (Δ - 1) + 1 ≤ i.val), g (zSeqNat n Δ i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ n / (Δ - 1) + 1 ≤ i.val), g 1 :=
          Finset.prod_congr rfl fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; dsimp only [zSeqNat]; rw [ite_eq_right hc]
            split_ifs <;> first | rfl | omega
      _ = _ := by rw [Finset.prod_const, card_filter_ge n (n / (Δ - 1) + 1) (by omega),
          show n - (n / (Δ - 1) + 1) = n - n / (Δ - 1) - 1 by omega]
  change (∏ j : Fin (n / (Δ - 1)), g (zSeqNat n Δ ⟨j.castSucc.val, _⟩)) *
    g (zSeqNat n Δ ⟨(Fin.last (n / (Δ - 1))).val, _⟩) * _ = _
  rw [hhead, hmid, htail]

/-- Sum of `g ∘ zSeqNat n Δ` in `ℕ` in Case 1 (`q = 1 ∨ n = 2Δ - 2`). -/
theorem sum_zSeq_case1_nat {n Δ : ℕ} (hn : 4 ≤ n)
    (hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) (g : ℕ → ℕ) :
    ∑ i : Fin n, g (zSeqNat n Δ i) = g Δ + g (n - Δ + 1) + g 2 + (n - 3) * g 1 := by
  simpa [smul_eq_mul] using sum_zSeq_case1_aux hn hc g

/-- Sum of `g ∘ zSeqNat n Δ` in `ℕ` in Case 2 (`q ≥ 2` and `n ≠ 2Δ - 2`). -/
theorem sum_zSeq_case2_nat {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hc : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) (g : ℕ → ℕ) :
    let q := n / (Δ - 1)
    ∑ i : Fin n, g (zSeqNat n Δ i) = q * g Δ + g (n - q * (Δ - 1) + 1) + (n - q - 1) * g 1 := by
  simpa [smul_eq_mul] using sum_zSeq_case2_aux hn hΔ1 hΔ2 hc g

/-- Sum of `f ∘ zSeq n Δ` in Case 1 (`q = 1 ∨ n = 2 * Δ - 2`). -/
theorem sum_zSeq_comp_case1 {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (zSeq n Δ i) =
      f (Δ : ℝ) + f ((n : ℝ) - (Δ : ℝ) + 1) + f 2 + ((n : ℝ) - 3) * f 1 := by
  simpa [zSeq, nsmul_eq_mul, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ n),
    Nat.cast_sub (by omega : 3 ≤ n)] using sum_zSeq_case1_aux hn hc (fun k ↦ f (k : ℝ))

/-- Product of `f ∘ zSeq n Δ` in Case 1 (`q = 1 ∨ n = 2 * Δ - 2`). -/
theorem prod_zSeq_comp_case1 {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2) (f : ℝ → ℝ) :
    ∏ i : Fin n, f (zSeq n Δ i) =
      f (Δ : ℝ) * f ((n : ℝ) - (Δ : ℝ) + 1) * f 2 * f 1 ^ (n - 3) := by
  simpa [zSeq, Nat.cast_add, Nat.cast_sub (by omega : Δ ≤ n)] using
    prod_zSeq_case1_aux hn hc (fun k ↦ f (k : ℝ))

/-- Sum of `f ∘ zSeq n Δ` in Case 2 (`2 ≤ q ∧ n ≠ 2 * Δ - 2`). -/
theorem sum_zSeq_comp_case2 {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hc : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) (f : ℝ → ℝ) :
    let q := n / (Δ - 1)
    ∑ i : Fin n, f (zSeq n Δ i) =
      (q : ℝ) * f (Δ : ℝ) + f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) +
        ((n : ℝ) - (q : ℝ) - 1) * f 1 := by
  have ⟨hq2, hqn, _, _, _⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc
  have hqle : (n / (Δ - 1)) * (Δ - 1) ≤ n := Nat.div_mul_le_self n (Δ - 1)
  simpa [zSeq, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqle,
    Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_sub (by omega : n / (Δ - 1) ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n - n / (Δ - 1)), sub_sub] using
    sum_zSeq_case2_aux hn hΔ1 hΔ2 hc (fun k ↦ f (k : ℝ))

/-- Product of `f ∘ zSeq n Δ` in Case 2 (`2 ≤ q ∧ n ≠ 2 * Δ - 2`). -/
theorem prod_zSeq_comp_case2 {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1)
    (hc : ¬(n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2)) (f : ℝ → ℝ) :
    let q := n / (Δ - 1)
    ∏ i : Fin n, f (zSeq n Δ i) =
      f (Δ : ℝ) ^ q * f ((n : ℝ) - (q : ℝ) * ((Δ : ℝ) - 1) + 1) * f 1 ^ (n - q - 1) := by
  have hqle : (n / (Δ - 1)) * (Δ - 1) ≤ n := Nat.div_mul_le_self n (Δ - 1)
  simpa [zSeq, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hqle,
    Nat.cast_sub (by omega : 1 ≤ Δ)] using
    prod_zSeq_case2_aux hn hΔ1 hΔ2 hc (fun k ↦ f (k : ℝ))

/-- For `n ≥ 4` and `3 ≤ Δ ≤ n - 1`, `zSeqNat n Δ` belongs to `S_{2n}^\Delta`. -/
theorem zSeqNat_mem_S2nDelta {n Δ : ℕ} (hn : 4 ≤ n) (hΔ1 : 3 ≤ Δ) (hΔ2 : Δ ≤ n - 1) :
    IsInS2nDelta Δ (zSeqNat n Δ) := by
  have hpos : 0 < n := by omega
  have h0 : zSeqNat n Δ ⟨0, hpos⟩ = Δ := by
    dsimp only [zSeqNat]; by_cases hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
    · rw [ite_eq_left hc]; rfl
    · have ⟨hq2, _⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc
      rw [ite_eq_right hc, ite_eq_left (show 0 < n / (Δ - 1) by omega)]
  have hsum : ∑ i : Fin n, zSeqNat n Δ i = 2 * n := by
    by_cases hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
    · have hs := sum_zSeq_case1_aux hn hc id; simp only [id_eq, smul_eq_mul] at hs; omega
    · have ⟨hq2, hqn, _, _, _⟩ := zSeq_case2_bounds hn hΔ1 hΔ2 hc
      have hqle : (n / (Δ - 1)) * (Δ - 1) ≤ n := Nat.div_mul_le_self n (Δ - 1)
      have hs := sum_zSeq_case2_aux hn hΔ1 hΔ2 hc id; simp only [id_eq, smul_eq_mul] at hs
      have hcalc : (n / (Δ - 1)) * Δ = (n / (Δ - 1)) * (Δ - 1) + n / (Δ - 1) := by
        calc (n / (Δ - 1)) * Δ = (n / (Δ - 1)) * ((Δ - 1) + 1) := by congr 1; omega
          _ = (n / (Δ - 1)) * (Δ - 1) + n / (Δ - 1) := by ring
      omega
  refine ⟨⟨by omega, zSeqNat_antitone hn hΔ1 hΔ2, fun i ↦ ?_, hsum⟩, hpos, h0⟩
  by_cases hc : n / (Δ - 1) = 1 ∨ n = 2 * Δ - 2
  · have := zSeq_case1_bounds hn hΔ1 hΔ2 hc; dsimp only [zSeqNat]; rw [ite_eq_left hc]
    split_ifs <;> omega
  · have := zSeq_case2_bounds hn hΔ1 hΔ2 hc; dsimp only [zSeqNat]; rw [ite_eq_right hc]
    split_ifs <;> omega

/-- For every unicyclic graph `G` with `n ≥ 4` vertices and maximum degree `Δ ≥ 3`,
`ySeq n Δ ≺ sortedDegSeq G`. -/
theorem IsUnicyclic.ySeq_majorizedBy_sortedDegSeq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    TauCeti.MajorizedBy (ySeq (Fintype.card V) G.maxDegree) (sortedDegSeq G) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hy := ySeqNat_mem_S2nDelta hn hΔ hΔ2
  have hx := IsUnicyclic.sortedDegSeqNat_mem_S2nDelta hG
  have htail_eq_one : ∀ i : Fin (Fintype.card V),
      Fintype.card V - G.maxDegree + 2 ≤ i.val → sortedDegSeqNat G i = 1 := fun i hi ↦ by
    by_contra hne1
    have h2 : 2 ≤ sortedDegSeqNat G i := by have := hx.1.2.2.1 i; omega
    let f : Fin (Fintype.card V) → ℕ :=
      fun j ↦ if j.val = 0 then G.maxDegree else if j.val ≤ Fintype.card V - G.maxDegree + 2
        then 2 else 1
    have hle : ∀ j : Fin (Fintype.card V), f j ≤ sortedDegSeqNat G j := fun j ↦ by
      dsimp only [f]; split_ifs with h0 hmid
      · have hj0 : j = ⟨0, Fin.pos j⟩ := Fin.ext h0; rw [hj0, hx.zero_eq (Fin.pos j)]
      · exact le_trans h2 (hx.1.2.1 (Fin.le_def.mpr (by omega)))
      · exact hx.1.2.2.1 j
    have hsumf : ∑ j : Fin (Fintype.card V), f j = 2 * Fintype.card V + 1 := by
      rw [sum_fin_split_head (m := Fintype.card V - G.maxDegree + 3) (by omega), Fin.sum_univ_succ]
      have h1 : ∑ j : Fin (Fintype.card V - G.maxDegree + 2), f ⟨j.succ.val, by omega⟩ =
          2 * (Fintype.card V - G.maxDegree + 2) := by
        have hs : ∑ j : Fin (Fintype.card V - G.maxDegree + 2), f ⟨j.succ.val, by omega⟩ =
            ∑ _j : Fin (Fintype.card V - G.maxDegree + 2), 2 := Finset.sum_congr rfl fun j _ ↦ by
          have hj := j.isLt; dsimp [f]; split_ifs <;> first | rfl | omega
        rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have h2' : ∑ j ∈ Finset.univ.filter
            (fun j : Fin (Fintype.card V) ↦ Fintype.card V - G.maxDegree + 3 ≤ j.val), f j =
          G.maxDegree - 3 := by
        have hs : ∑ j ∈ Finset.univ.filter
              (fun j : Fin (Fintype.card V) ↦ Fintype.card V - G.maxDegree + 3 ≤ j.val), f j =
            ∑ _j ∈ Finset.univ.filter
              (fun j : Fin (Fintype.card V) ↦ Fintype.card V - G.maxDegree + 3 ≤ j.val), 1 :=
          Finset.sum_congr rfl fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2; dsimp only [f]; split_ifs <;> first | rfl | omega
        rw [hs, Finset.sum_const, card_filter_ge (Fintype.card V)
          (Fintype.card V - G.maxDegree + 3) (by omega), smul_eq_mul]; omega
      have h0 : f ⟨0, by omega⟩ = G.maxDegree := by simp [f]
      change f ⟨0, _⟩ + _ + _ = _; rw [h0, h1, h2']; omega
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle j
    rw [hsumf, hx.1.2.2.2] at hsum_le; omega
  rw [sortedDegSeq_eq_natCast]
  refine majorizedBy_natCast_of_antitone hy.1.2.1 hx.1.2.1 (hy.1.2.2.2.trans hx.1.2.2.2.symm) ?_
  intro k; rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [prefixSumNat]
  · by_cases hk_big : Fintype.card V - G.maxDegree + 2 ≤ k
    · have htail : ∑ i : Fin (Fintype.card V),
          (if k ≤ i.val then ySeqNat (Fintype.card V) G.maxDegree i else 0) =
          ∑ i : Fin (Fintype.card V), (if k ≤ i.val then sortedDegSeqNat G i else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hik
        · have hy1 : ySeqNat (Fintype.card V) G.maxDegree i = 1 := by
            dsimp only [ySeqNat]; split_ifs <;> first | rfl | omega
          rw [hy1, htail_eq_one i (by omega)]
        · rfl
      have hs1 := prefixSumNat_add_tail k (ySeqNat (Fintype.card V) G.maxDegree)
      have hs2 := prefixSumNat_add_tail k (sortedDegSeqNat G)
      rw [hy.1.2.2.2] at hs1; rw [hx.1.2.2.2] at hs2; omega
    · have hk_lt : k < Fintype.card V - G.maxDegree + 2 := by omega
      have hy_pref : prefixSumNat k (ySeqNat (Fintype.card V) G.maxDegree) =
          G.maxDegree + 2 * (k - 1) := by
        rw [prefixSumNat_split_zero hkpos (by omega), show ySeqNat _ _ ⟨0, by omega⟩ = G.maxDegree
          by simp [ySeqNat]]
        have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val ∧ i.val < k),
            ySeqNat (Fintype.card V) G.maxDegree i =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val ∧ i.val < k),
              2 := Finset.sum_congr rfl fun i hi ↦ by
          have := (Finset.mem_filter.mp hi).2
          dsimp only [ySeqNat]; split_ifs <;> first | rfl | omega
        rw [hs, Finset.sum_const, card_filter_Ico (Fintype.card V) 1 k hkpos (by omega),
          smul_eq_mul]; omega
      rw [hy_pref]; by_contra hlt; push Not at hlt; have hk_idx : k - 1 < Fintype.card V := by omega
      have hxk_lt2 : sortedDegSeqNat G ⟨k - 1, hk_idx⟩ < 2 := by
        by_contra hge2
        have hge : G.maxDegree + 2 * (k - 1) ≤ prefixSumNat k (sortedDegSeqNat G) := by
          rw [prefixSumNat_split_zero hkpos (by omega), hx.zero_eq (by omega)]
          have hsum2 : ∑ _i ∈ Finset.univ.filter
                (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val ∧ i.val < k), 2 ≤
              ∑ i ∈ Finset.univ.filter
                (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val ∧ i.val < k), sortedDegSeqNat G i :=
            Finset.sum_le_sum fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2
              have := hx.1.2.1 (show i ≤ ⟨k - 1, hk_idx⟩ from
                Fin.le_def.mpr (by dsimp only; omega))
              omega
          rw [Finset.sum_const, card_filter_Ico (Fintype.card V) 1 k hkpos (by omega),
            smul_eq_mul] at hsum2; omega
        omega
      have htail1 : ∑ i : Fin (Fintype.card V), (if k ≤ i.val then sortedDegSeqNat G i else 0) =
          Fintype.card V - k := by
        have hs : ∑ i : Fin (Fintype.card V), (if k ≤ i.val then sortedDegSeqNat G i else 0) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ k ≤ i.val), 1 := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have := (Finset.mem_filter.mp hi).2
          have := hx.1.2.1 (show ⟨k - 1, hk_idx⟩ ≤ i from Fin.le_def.mpr (by dsimp only; omega))
          have := hx.1.2.2.1 i; omega
        rw [hs, Finset.sum_const, card_filter_ge (Fintype.card V) k (by omega),
          smul_eq_mul, mul_one]
      have hs2 := prefixSumNat_add_tail k (sortedDegSeqNat G)
      rw [htail1, hx.1.2.2.2] at hs2; omega

/-- For every unicyclic graph `G` with `n ≥ 4` vertices and maximum degree `Δ ≥ 3`,
`sortedDegSeq G ≺ zSeq n Δ`. -/
theorem IsUnicyclic.sortedDegSeq_majorizedBy_zSeq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hΔ : 3 ≤ G.maxDegree) :
    TauCeti.MajorizedBy (sortedDegSeq G) (zSeq (Fintype.card V) G.maxDegree) := by
  have hΔ2 : G.maxDegree ≤ Fintype.card V - 1 := maxDegree_le_card_sub_one G
  have hx := IsUnicyclic.sortedDegSeqNat_mem_S2nDelta hG
  have hz := zSeqNat_mem_S2nDelta hn hΔ hΔ2
  rw [sortedDegSeq_eq_natCast]
  refine majorizedBy_natCast_of_antitone hx.1.2.1 hz.1.2.1 (hx.1.2.2.2.trans hz.1.2.2.2.symm) ?_
  intro k
  by_cases hc : Fintype.card V / (G.maxDegree - 1) = 1 ∨ Fintype.card V = 2 * G.maxDegree - 2
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [prefixSumNat]
    · by_cases hk1 : k = 1
      · subst hk1
        have h1 : ∀ a : Fin (Fintype.card V) → ℕ, prefixSumNat 1 a = a ⟨0, by omega⟩ := fun a ↦ by
          rw [prefixSumNat, ← Finset.sum_filter]
          have hs : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val < 1) =
              {⟨0, by omega⟩} := by ext i; simp [Fin.ext_iff]
          rw [hs, Finset.sum_singleton]
        rw [h1, h1, hx.zero_eq (by omega), hz.zero_eq (by omega)]
      · have htail : ∑ i : Fin (Fintype.card V),
            (if k ≤ i.val then zSeqNat (Fintype.card V) G.maxDegree i else 0) ≤
            ∑ i : Fin (Fintype.card V), (if k ≤ i.val then sortedDegSeqNat G i else 0) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs with hik
          · dsimp only [zSeqNat]
            rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega)]
            split_ifs with h2
            · exact IsUnicyclic.two_le_sortedDegSeqNat_of_lt_three hG i (by omega)
            · exact hx.1.2.2.1 i
          · exact le_rfl
        have hs1 := prefixSumNat_add_tail k (sortedDegSeqNat G)
        have hs2 := prefixSumNat_add_tail k (zSeqNat (Fintype.card V) G.maxDegree)
        rw [hx.1.2.2.2] at hs1; rw [hz.1.2.2.2] at hs2; omega
  · by_cases hkq : k ≤ Fintype.card V / (G.maxDegree - 1)
    · simp only [prefixSumNat]; refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hik
      · dsimp only [zSeqNat]; rw [ite_eq_right hc, ite_eq_left (by omega)]; exact hx.le_head i
      · exact le_rfl
    · have htail : ∑ i : Fin (Fintype.card V),
          (if k ≤ i.val then zSeqNat (Fintype.card V) G.maxDegree i else 0) ≤
          ∑ i : Fin (Fintype.card V), (if k ≤ i.val then sortedDegSeqNat G i else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs with hik
        · dsimp only [zSeqNat]
          rw [ite_eq_right hc, ite_eq_right (show ¬i.val < Fintype.card V / (G.maxDegree - 1)
            by omega), ite_eq_right (show i.val ≠ Fintype.card V / (G.maxDegree - 1) by omega)]
          exact hx.1.2.2.1 i
        · exact le_rfl
      have hs1 := prefixSumNat_add_tail k (sortedDegSeqNat G)
      have hs2 := prefixSumNat_add_tail k (zSeqNat (Fintype.card V) G.maxDegree)
      rw [hx.1.2.2.2] at hs1; rw [hz.1.2.2.2] at hs2; omega

end Papers.arxiv_2103_07705
