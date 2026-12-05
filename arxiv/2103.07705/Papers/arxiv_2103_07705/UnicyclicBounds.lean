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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2103_07705.ConvexHelpers
public import Papers.arxiv_2103_07705.ExtremalGraphs

/-!
# Extremal Bounds for Topological Indices on Unicyclic Graphs

Formalization (in Lean 4 with standard Lean axioms) of Section 3 of Martínez-Pérez and Rodríguez,
*Upper and lower bounds for topological indices on unicyclic graphs* (`arXiv:2103.07705v1`):
majorization bounds on sorted unicyclic degree sequences, sharp bounds and extremal graph
characterizations for $I_f(G)$ and $II_f(G)$, variable first Zagreb index $M_1^\alpha(G)$
(including $M_1$, $F$, $ID$, and $M_1^\alpha(G) = O(n)$ for $\alpha < 1$), variable sum exdeg index
$SEI_a(G)$, modified Narumi–Katayama index $NK^*(G)$, and Narumi–Katayama index $NK(G)$.

## Main declarations

* `Papers.arxiv_2103_07705.IsUnicyclic.const_two_majorizedBy_sortedDegSeq`,
  `Papers.arxiv_2103_07705.IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar`,
  `Papers.arxiv_2103_07705.IsUnicyclic.sortedDegSeq_majorizedBy_bounds`
* `Papers.arxiv_2103_07705.IsUnicyclic.addVertexIndex_bounds_of_convexOn`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConvexOn`,
  `Papers.arxiv_2103_07705.IsUnicyclic.addVertexIndex_bounds_of_concaveOn`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConcaveOn`
* `Papers.arxiv_2103_07705.IsUnicyclic.mulVertexIndex_bounds_of_log_convexOn`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConvexOn`,
  `Papers.arxiv_2103_07705.IsUnicyclic.mulVertexIndex_bounds_of_log_concaveOn`,
  `Papers.arxiv_2103_07705.IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConcaveOn`
* `Papers.arxiv_2103_07705.IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt`,
  `Papers.arxiv_2103_07705.IsUnicyclic.genZerothOrderRandicIndex_bounds_of_mem_Ioo`
* `Papers.arxiv_2103_07705.IsUnicyclic.firstZagrebIndex_bounds`,
  `Papers.arxiv_2103_07705.IsUnicyclic.forgottenIndex_bounds`,
  `Papers.arxiv_2103_07705.IsUnicyclic.inverseDegree_bounds`,
  `Papers.arxiv_2103_07705.IsUnicyclic.zagreb_forgotten_inverseDegree_bounds`
* `Papers.arxiv_2103_07705.exists_const_genZerothOrderRandicIndex_le_mul_card`,
  `Papers.arxiv_2103_07705.genZerothOrderRandicIndex_isBigO`
* `Papers.arxiv_2103_07705.IsUnicyclic.variableSumExdegIndex_bounds`,
  `Papers.arxiv_2103_07705.IsUnicyclic.mulSecondZagrebIndex_bounds`,
  `Papers.arxiv_2103_07705.IsUnicyclic.narumiKatayama_bounds`

## Source correspondence

Read against Section 3 (``, lines 326–655) of `arXiv:2103.07705`:
* ``: `IsUnicyclic.const_two_majorizedBy_sortedDegSeq`,
  `IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar`,
  `IsUnicyclic.sortedDegSeq_majorizedBy_bounds`.
* `` / ``: `IsUnicyclic.addVertexIndex_bounds_of_convexOn`,
  `IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConvexOn`,
  `IsUnicyclic.addVertexIndex_bounds_of_concaveOn`,
  `IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConcaveOn`.
* `` / ``: `IsUnicyclic.mulVertexIndex_bounds_of_log_convexOn`,
  `IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConvexOn`,
  `IsUnicyclic.mulVertexIndex_bounds_of_log_concaveOn`,
  `IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConcaveOn`.
* `` / ``:
  `IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt`,
  `IsUnicyclic.genZerothOrderRandicIndex_bounds_of_mem_Ioo`.
* ``: `IsUnicyclic.firstZagrebIndex_bounds`, `IsUnicyclic.forgottenIndex_bounds`,
  `IsUnicyclic.inverseDegree_bounds`, `IsUnicyclic.zagreb_forgotten_inverseDegree_bounds`.
* Unlabelled Corollary (lines 564–569, $M_1^\alpha(G) = O(n)$):
  `exists_const_genZerothOrderRandicIndex_le_mul_card`, `genZerothOrderRandicIndex_isBigO`.
* `` / `` / ``:
  `IsUnicyclic.variableSumExdegIndex_bounds`, `IsUnicyclic.mulSecondZagrebIndex_bounds`,
  `IsUnicyclic.narumiKatayama_bounds`.

## Formalization Notes

None.
-/

public section

open scoped Asymptotics Finset

namespace Papers.arxiv_2103_07705

/-! ### 1. Private Helpers for Extremal Degree Sequences and Karamata Duals -/

section Helpers

private abbrev unicyclicLowerSeq (n : ℕ) : Fin n → ℝ := fun _ ↦ 2

private abbrev unicyclicUpperSeq (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1

private lemma unicyclicLowerSeq_antitone (n : ℕ) : Antitone (unicyclicLowerSeq n) :=
  antitone_const

private lemma unicyclicUpperSeq_antitone {n : ℕ} (hn : 4 ≤ n) :
    Antitone (unicyclicUpperSeq n) := by
  intro i j hij
  dsimp only [unicyclicUpperSeq]
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  split_ifs <;> try exact le_rfl
  all_goals first | omega | linarith

private lemma unicyclicUpperSeq_mem_Ici_one {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    unicyclicUpperSeq n i ∈ Set.Ici (1 : ℝ) := by
  change (1 : ℝ) ≤ if i.val = 0 then (n : ℝ) - 1 else if i.val < 3 then 2 else 1
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  split_ifs <;> linarith

private lemma sum_unicyclicLowerSeq (n : ℕ) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (unicyclicLowerSeq n i) = (n : ℝ) * f 2 := by simp [unicyclicLowerSeq]

private lemma sum_unicyclicLowerSeq_id (n : ℕ) :
    ∑ i : Fin n, unicyclicLowerSeq n i = 2 * (n : ℝ) := by simp [unicyclicLowerSeq, mul_comm]

private lemma prod_unicyclicLowerSeq (n : ℕ) (f : ℝ → ℝ) :
    ∏ i : Fin n, f (unicyclicLowerSeq n i) = f 2 ^ n := by simp [unicyclicLowerSeq]

private lemma sum_unicyclicUpperSeq {n : ℕ} (hn : 4 ≤ n) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (unicyclicUpperSeq n i) =
      f ((n : ℝ) - 1) + 2 * f 2 + ((n : ℝ) - 3) * f 1 := by
  have hcard := card_unicyclicStar (n := n) (by omega)
  have h1 := addVertexIndex_eq_sum_sortedDegSeq (unicyclicStar n) f
  rw [addVertexIndex_unicyclicStar (by omega) f, sortedDegSeq_unicyclicStar hn] at h1
  exact (Fintype.sum_equiv (finCongr hcard) _ _ fun _ ↦ rfl).symm.trans h1.symm

private lemma sum_unicyclicUpperSeq_id {n : ℕ} (hn : 4 ≤ n) :
    ∑ i : Fin n, unicyclicUpperSeq n i = 2 * (n : ℝ) := by
  have h := sum_unicyclicUpperSeq hn (fun x ↦ x)
  change (∑ i : Fin n, unicyclicUpperSeq n i) = ((n : ℝ) - 1) + 2 * 2 + ((n : ℝ) - 3) * 1 at h
  linarith

private lemma prod_unicyclicUpperSeq {n : ℕ} (hn : 4 ≤ n) (f : ℝ → ℝ) :
    ∏ i : Fin n, f (unicyclicUpperSeq n i) =
      f ((n : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (n - 3) := by
  have hcard := card_unicyclicStar (n := n) (by omega)
  have h1 := mulVertexIndex_eq_prod_sortedDegSeq (unicyclicStar n) f
  rw [mulVertexIndex_unicyclicStar (by omega) f, sortedDegSeq_unicyclicStar hn] at h1
  exact (Fintype.prod_equiv (finCongr hcard) _ _ fun _ ↦ rfl).symm.trans h1.symm

private lemma sum_comp_eq_iff_eq_of_antitone_strictConcaveOn {n : ℕ} {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hx : Antitone x)
    (hy_anti : Antitone y) (hf : StrictConcaveOn ℝ I f) (hy : ∀ i, y i ∈ I) :
    ∑ i, f (x i) = ∑ i, f (y i) ↔ x = y := by
  have hneg := hxy.sum_comp_eq_iff_eq_of_antitone_strictConvexOn hx hy_anti hf.neg hy
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib, neg_inj] using hneg

private lemma prod_comp_eq_iff_eq_of_antitone_log_strictConvexOn {n : ℕ} {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hx : Antitone x)
    (hy_anti : Antitone y) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ x = y := by
  rw [prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn hxy hf hf_pos hy,
    TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy_anti]

private lemma prod_comp_eq_iff_eq_of_antitone_log_strictConcaveOn {n : ℕ} {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hx : Antitone x)
    (hy_anti : Antitone y) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ x = y := by
  rw [prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn hxy hf hf_pos hy,
    TauCeti.decSort_eq_self_of_antitone hx, TauCeti.decSort_eq_self_of_antitone hy_anti]

private lemma iso_cycleGraph_iff_sortedDegSeq_eq_lower {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) ↔
      sortedDegSeq G = unicyclicLowerSeq (Fintype.card V) :=
  iso_cycleGraph_iff_sortedDegSeq_eq hG

private lemma iso_unicyclicStar_iff_sortedDegSeq_eq_upper {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ Fintype.card V) :
    Nonempty (G ≃g unicyclicStar (Fintype.card V)) ↔
      sortedDegSeq G = unicyclicUpperSeq (Fintype.card V) :=
  iso_unicyclicStar_iff_sortedDegSeq_eq_card hn

private lemma rpow_nat_sub_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : x ^ ((n : ℝ) - 1) = x ^ (n - 1) := by
  rw [← Nat.cast_one, ← Nat.cast_sub hn, Real.rpow_natCast]

private lemma rpow_two (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2

private lemma rpow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast Real.rpow_natCast x 3

private lemma rpow_upper_eq (n : ℕ) (α : ℝ) :
    ((n : ℝ) - 1) ^ α + 2 * (2 : ℝ) ^ α + ((n : ℝ) - 3) * (1 : ℝ) ^ α =
      ((n : ℝ) - 1) ^ α + (2 : ℝ) ^ (α + 1) + (n : ℝ) - 3 := by
  rw [Real.one_rpow, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  ring

end Helpers

/-! ### 2. Majorization Bounds on Sorted Unicyclic Degree Sequences -/

section MajorizationBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lower majorization bound for unicyclic graphs: `(2, ..., 2) ≺ x_G`. -/
theorem IsUnicyclic.const_two_majorizedBy_sortedDegSeq (hG : G.IsUnicyclic) :
    TauCeti.MajorizedBy (fun _ : Fin (Fintype.card V) ↦ (2 : ℝ)) (sortedDegSeq G) := by
  let n := Fintype.card V
  have hsum : ∑ i : Fin n, unicyclicLowerSeq n i = ∑ i : Fin n, sortedDegSeq G i := by
    rw [sum_unicyclicLowerSeq_id, IsUnicyclic.sum_sortedDegSeq_eq hG]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone (unicyclicLowerSeq_antitone n),
    TauCeti.decSort_eq_self_of_antitone (sortedDegSeq_antitone G)]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rcases le_or_gt n k with hnk | hkn
    · rw [TauCeti.prefixSum_of_le hnk, TauCeti.prefixSum_of_le hnk, hsum]
    · let i₀ : Fin n := ⟨k - 1, by omega⟩
      by_cases h2 : 2 ≤ sortedDegSeqNat G i₀
      · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ i₀ := Fin.le_def.mpr (by
          have := (Finset.mem_filter.mp hi).2; dsimp only [i₀]; omega)
        have hle : 2 ≤ sortedDegSeqNat G i := h2.trans (sortedDegSeqNat_antitone G hik)
        rw [sortedDegSeq_eq_natCast]
        dsimp only [unicyclicLowerSeq]
        exact_mod_cast hle
      · have h1 : 1 ≤ sortedDegSeqNat G i₀ :=
          (IsUnicyclic.sortedDegSeq_mem_S2n hG).2.2.1 i₀
        have heq1 : sortedDegSeqNat G i₀ = 1 := by omega
        refine TauCeti.prefixSum_le_of_sum_le hsum.le fun i hi ↦ ?_
        have hki : i₀ ≤ i := Fin.le_def.mpr (by dsimp only [i₀]; omega)
        have hle1 : sortedDegSeqNat G i ≤ 1 :=
          (sortedDegSeqNat_antitone G hki).trans_eq heq1
        rw [sortedDegSeq_eq_natCast]
        dsimp only [unicyclicLowerSeq]
        exact_mod_cast (hle1.trans (by decide : 1 ≤ 2))

/-- Upper majorization bound for unicyclic graphs on `n ≥ 4` vertices:
`x_G ≺ (n - 1, 2, 2, 1, ..., 1)`. -/
theorem IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) :
    TauCeti.MajorizedBy (sortedDegSeq G)
      (fun i : Fin (Fintype.card V) ↦
        if i.val = 0 then (Fintype.card V : ℝ) - 1 else if i.val < 3 then 2 else 1) := by
  let n := Fintype.card V
  have hsum : ∑ i : Fin n, sortedDegSeq G i = ∑ i : Fin n, unicyclicUpperSeq n i := by
    rw [IsUnicyclic.sum_sortedDegSeq_eq hG, sum_unicyclicUpperSeq_id hn]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone (sortedDegSeq_antitone G),
    TauCeti.decSort_eq_self_of_antitone (unicyclicUpperSeq_antitone hn)]
  have hge3 : ∀ m : ℕ, 3 ≤ m →
      TauCeti.prefixSum m (sortedDegSeq G) ≤ TauCeti.prefixSum m (unicyclicUpperSeq n) := by
    intro m hm
    refine TauCeti.prefixSum_le_of_sum_le hsum.le fun i hi ↦ ?_
    have hi0 : i.val ≠ 0 := by omega
    have hi3 : ¬i.val < 3 := by omega
    dsimp only [unicyclicUpperSeq]
    rw [ite_eq_right hi0, ite_eq_right hi3]
    exact IsUnicyclic.one_le_sortedDegSeq hG i
  rcases k with _ | _ | _ | k
  · simp
  · have hpos : 0 < n := by omega
    rw [TauCeti.prefixSum_succ hpos, TauCeti.prefixSum_zero, zero_add,
      TauCeti.prefixSum_succ hpos, TauCeti.prefixSum_zero, zero_add,
      @sortedDegSeq_zero_eq_maxDegree _ _ (Fintype.card_pos_iff.mp hpos) G _]
    dsimp only [unicyclicUpperSeq]
    simp only [↓reduceIte]
    have hmax : (G.maxDegree : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (maxDegree_le_card_sub_one G)
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hmax
  · have h3 := hge3 3 le_rfl
    have hlt2 : 2 < n := by omega
    rw [TauCeti.prefixSum_succ hlt2, TauCeti.prefixSum_succ hlt2] at h3
    have hx2 : 2 ≤ sortedDegSeq G ⟨2, hlt2⟩ :=
      IsUnicyclic.two_le_sortedDegSeq_of_lt_three hG ⟨2, hlt2⟩ (by dsimp only; omega)
    have hu2 : unicyclicUpperSeq n ⟨2, hlt2⟩ = 2 := by
      change (if (2 : ℕ) = 0 then (n : ℝ) - 1 else if (2 : ℕ) < 3 then 2 else 1) = 2
      norm_num
    linarith
  · exact hge3 (k + 3) (by omega)

/-- Two-sided majorization bounds for unicyclic graphs on `n ≥ 4` vertices. -/
theorem IsUnicyclic.sortedDegSeq_majorizedBy_bounds (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) :
    TauCeti.MajorizedBy (fun _ : Fin (Fintype.card V) ↦ (2 : ℝ)) (sortedDegSeq G) ∧
      TauCeti.MajorizedBy (sortedDegSeq G)
        (fun i : Fin (Fintype.card V) ↦
          if i.val = 0 then (Fintype.card V : ℝ) - 1 else if i.val < 3 then 2 else 1) :=
  ⟨IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG,
    IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn⟩

end MajorizationBounds

/-! ### 3. General Additive and Multiplicative Vertex-Degree Index Bounds -/

section GeneralIndexBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sharp bounds and attainment for `I_f(G)` when `f` is convex on `[1, ∞)` (`n ≥ 4`). -/
theorem IsUnicyclic.addVertexIndex_bounds_of_convexOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) f) :
    ((Fintype.card V : ℝ) * f 2 ≤ addVertexIndex G f ∧
      addVertexIndex G f ≤
        f ((Fintype.card V : ℝ) - 1) + 2 * f 2 + ((Fintype.card V : ℝ) - 3) * f 1) ∧
    ((SimpleGraph.cycleGraph (Fintype.card V)).IsUnicyclic ∧
      addVertexIndex (SimpleGraph.cycleGraph (Fintype.card V)) f = (Fintype.card V : ℝ) * f 2) ∧
    ((unicyclicStar (Fintype.card V)).IsUnicyclic ∧
      addVertexIndex (unicyclicStar (Fintype.card V)) f =
        f ((Fintype.card V : ℝ) - 1) + 2 * f 2 + ((Fintype.card V : ℝ) - 3) * f 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨cycleGraph_isUnicyclic (by omega), addVertexIndex_cycleGraph (by omega) f⟩,
    ⟨unicyclicStar_isUnicyclic, addVertexIndex_unicyclicStar (by omega) f⟩⟩
  · rw [← sum_unicyclicLowerSeq (Fintype.card V) f, addVertexIndex_eq_sum_sortedDegSeq]
    exact (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG).sum_comp_le_of_convexOn hf
      (IsUnicyclic.one_le_sortedDegSeq hG)
  · rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_unicyclicUpperSeq hn f]
    exact (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn).sum_comp_le_of_convexOn hf
      (unicyclicUpperSeq_mem_Ici_one hn)

/-- Equality characterizations for `I_f(G)` when `f` is strictly convex on `[1, ∞)` (`n ≥ 4`). -/
theorem IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConvexOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Set.Ici (1 : ℝ)) f) :
    (addVertexIndex G f = (Fintype.card V : ℝ) * f 2 ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (addVertexIndex G f =
        f ((Fintype.card V : ℝ) - 1) + 2 * f 2 + ((Fintype.card V : ℝ) - 3) * f 1 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  refine ⟨?_, ?_⟩
  · rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_unicyclicLowerSeq (Fintype.card V) f, eq_comm,
      (IsUnicyclic.const_two_majorizedBy_sortedDegSeq
        hG).sum_comp_eq_iff_eq_of_antitone_strictConvexOn (unicyclicLowerSeq_antitone _)
        (sortedDegSeq_antitone G) hf (IsUnicyclic.one_le_sortedDegSeq hG),
      eq_comm, ← iso_cycleGraph_iff_sortedDegSeq_eq_lower hG]
  · rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_unicyclicUpperSeq hn f,
      (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG
        hn).sum_comp_eq_iff_eq_of_antitone_strictConvexOn (sortedDegSeq_antitone G)
        (unicyclicUpperSeq_antitone hn) hf (unicyclicUpperSeq_mem_Ici_one hn),
      ← iso_unicyclicStar_iff_sortedDegSeq_eq_upper hn]

/-- Sharp bounds and attainment for `I_f(G)` when `f` is concave on `[1, ∞)` (`n ≥ 4`). -/
theorem IsUnicyclic.addVertexIndex_bounds_of_concaveOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici (1 : ℝ)) f) :
    (f ((Fintype.card V : ℝ) - 1) + 2 * f 2 + ((Fintype.card V : ℝ) - 3) * f 1 ≤
        addVertexIndex G f ∧ addVertexIndex G f ≤ (Fintype.card V : ℝ) * f 2) ∧
    ((unicyclicStar (Fintype.card V)).IsUnicyclic ∧
      addVertexIndex (unicyclicStar (Fintype.card V)) f =
        f ((Fintype.card V : ℝ) - 1) + 2 * f 2 + ((Fintype.card V : ℝ) - 3) * f 1) ∧
    ((SimpleGraph.cycleGraph (Fintype.card V)).IsUnicyclic ∧
      addVertexIndex (SimpleGraph.cycleGraph (Fintype.card V)) f =
        (Fintype.card V : ℝ) * f 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨unicyclicStar_isUnicyclic, addVertexIndex_unicyclicStar (by omega) f⟩,
    ⟨cycleGraph_isUnicyclic (by omega), addVertexIndex_cycleGraph (by omega) f⟩⟩
  · rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_unicyclicUpperSeq hn f]
    exact (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn).sum_comp_ge_of_concaveOn hf
      (unicyclicUpperSeq_mem_Ici_one hn)
  · rw [← sum_unicyclicLowerSeq (Fintype.card V) f, addVertexIndex_eq_sum_sortedDegSeq]
    exact (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG).sum_comp_ge_of_concaveOn hf
      (IsUnicyclic.one_le_sortedDegSeq hG)

/-- Equality characterizations for `I_f(G)` when `f` is strictly concave on `[1, ∞)` (`n ≥ 4`). -/
theorem IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConcaveOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) f) :
    (addVertexIndex G f =
        f ((Fintype.card V : ℝ) - 1) + 2 * f 2 + ((Fintype.card V : ℝ) - 3) * f 1 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) ∧
    (addVertexIndex G f = (Fintype.card V : ℝ) * f 2 ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) := by
  refine ⟨?_, ?_⟩
  · rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_unicyclicUpperSeq hn f,
      sum_comp_eq_iff_eq_of_antitone_strictConcaveOn
        (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn) (sortedDegSeq_antitone G)
        (unicyclicUpperSeq_antitone hn) hf (unicyclicUpperSeq_mem_Ici_one hn),
      ← iso_unicyclicStar_iff_sortedDegSeq_eq_upper hn]
  · rw [addVertexIndex_eq_sum_sortedDegSeq, ← sum_unicyclicLowerSeq (Fintype.card V) f, eq_comm,
      sum_comp_eq_iff_eq_of_antitone_strictConcaveOn
        (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG) (unicyclicLowerSeq_antitone _)
        (sortedDegSeq_antitone G) hf (IsUnicyclic.one_le_sortedDegSeq hG),
      eq_comm, ← iso_cycleGraph_iff_sortedDegSeq_eq_lower hG]

/-- Sharp bounds and attainment for `II_f(G)` when `f > 0` and `log ∘ f` is convex (`n ≥ 4`). -/
theorem IsUnicyclic.mulVertexIndex_bounds_of_log_convexOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : ConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    (f 2 ^ Fintype.card V ≤ mulVertexIndex G f ∧
      mulVertexIndex G f ≤
        f ((Fintype.card V : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (Fintype.card V - 3)) ∧
    ((SimpleGraph.cycleGraph (Fintype.card V)).IsUnicyclic ∧
      mulVertexIndex (SimpleGraph.cycleGraph (Fintype.card V)) f = f 2 ^ Fintype.card V) ∧
    ((unicyclicStar (Fintype.card V)).IsUnicyclic ∧
      mulVertexIndex (unicyclicStar (Fintype.card V)) f =
        f ((Fintype.card V : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (Fintype.card V - 3)) := by
  refine ⟨⟨?_, ?_⟩, ⟨cycleGraph_isUnicyclic (by omega), mulVertexIndex_cycleGraph (by omega) f⟩,
    ⟨unicyclicStar_isUnicyclic, mulVertexIndex_unicyclicStar (by omega) f⟩⟩
  · rw [← prod_unicyclicLowerSeq (Fintype.card V) f, mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_le_of_log_convexOn (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG)
      hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG)
  · rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_unicyclicUpperSeq hn f]
    exact prod_comp_le_of_log_convexOn (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn)
      hf hf_pos (unicyclicUpperSeq_mem_Ici_one hn)

/-- Equality characterizations for `II_f(G)` when `log ∘ f` is strictly convex (`n ≥ 4`). -/
theorem IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConvexOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    (mulVertexIndex G f = f 2 ^ Fintype.card V ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (mulVertexIndex G f =
        f ((Fintype.card V : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (Fintype.card V - 3) ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  refine ⟨?_, ?_⟩
  · rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_unicyclicLowerSeq (Fintype.card V) f, eq_comm,
      prod_comp_eq_iff_eq_of_antitone_log_strictConvexOn
        (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG) (unicyclicLowerSeq_antitone _)
        (sortedDegSeq_antitone G) hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG),
      eq_comm, ← iso_cycleGraph_iff_sortedDegSeq_eq_lower hG]
  · rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_unicyclicUpperSeq hn f,
      prod_comp_eq_iff_eq_of_antitone_log_strictConvexOn
        (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn) (sortedDegSeq_antitone G)
        (unicyclicUpperSeq_antitone hn) hf hf_pos (unicyclicUpperSeq_mem_Ici_one hn),
      ← iso_unicyclicStar_iff_sortedDegSeq_eq_upper hn]

/-- Sharp bounds and attainment for `II_f(G)` when `f > 0` and `log ∘ f` is concave (`n ≥ 4`). -/
theorem IsUnicyclic.mulVertexIndex_bounds_of_log_concaveOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : ConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    (f ((Fintype.card V : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (Fintype.card V - 3) ≤
        mulVertexIndex G f ∧ mulVertexIndex G f ≤ f 2 ^ Fintype.card V) ∧
    ((unicyclicStar (Fintype.card V)).IsUnicyclic ∧
      mulVertexIndex (unicyclicStar (Fintype.card V)) f =
        f ((Fintype.card V : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (Fintype.card V - 3)) ∧
    ((SimpleGraph.cycleGraph (Fintype.card V)).IsUnicyclic ∧
      mulVertexIndex (SimpleGraph.cycleGraph (Fintype.card V)) f = f 2 ^ Fintype.card V) := by
  refine ⟨⟨?_, ?_⟩, ⟨unicyclicStar_isUnicyclic, mulVertexIndex_unicyclicStar (by omega) f⟩,
    ⟨cycleGraph_isUnicyclic (by omega), mulVertexIndex_cycleGraph (by omega) f⟩⟩
  · rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_unicyclicUpperSeq hn f]
    exact prod_comp_ge_of_log_concaveOn (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn)
      hf hf_pos (unicyclicUpperSeq_mem_Ici_one hn)
  · rw [← prod_unicyclicLowerSeq (Fintype.card V) f, mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_ge_of_log_concaveOn (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG)
      hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG)

/-- Equality characterizations for `II_f(G)` when `log ∘ f` is strictly concave (`n ≥ 4`). -/
theorem IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConcaveOn (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < f t)
    (hf : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ f)) :
    (mulVertexIndex G f =
        f ((Fintype.card V : ℝ) - 1) * f 2 ^ 2 * f 1 ^ (Fintype.card V - 3) ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) ∧
    (mulVertexIndex G f = f 2 ^ Fintype.card V ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) := by
  refine ⟨?_, ?_⟩
  · rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_unicyclicUpperSeq hn f,
      prod_comp_eq_iff_eq_of_antitone_log_strictConcaveOn
        (IsUnicyclic.sortedDegSeq_majorizedBy_unicyclicStar hG hn) (sortedDegSeq_antitone G)
        (unicyclicUpperSeq_antitone hn) hf hf_pos (unicyclicUpperSeq_mem_Ici_one hn),
      ← iso_unicyclicStar_iff_sortedDegSeq_eq_upper hn]
  · rw [mulVertexIndex_eq_prod_sortedDegSeq, ← prod_unicyclicLowerSeq (Fintype.card V) f, eq_comm,
      prod_comp_eq_iff_eq_of_antitone_log_strictConcaveOn
        (IsUnicyclic.const_two_majorizedBy_sortedDegSeq hG) (unicyclicLowerSeq_antitone _)
        (sortedDegSeq_antitone G) hf hf_pos (IsUnicyclic.one_le_sortedDegSeq hG),
      eq_comm, ← iso_cycleGraph_iff_sortedDegSeq_eq_lower hG]

end GeneralIndexBounds

/-! ### 4. Variable First Zagreb Index and Classical Specializations -/

section ZagrebAndSpecializations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sharp bounds and extremal characterizations for `M_1^\alpha(G)` when
`\alpha < 0` or `\alpha > 1`. -/
theorem IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt
    (hG : G.IsUnicyclic) (hn : 4 ≤ Fintype.card V) {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    ((Fintype.card V : ℝ) * (2 : ℝ) ^ α ≤ G.genZerothOrderRandicIndex α ∧
      G.genZerothOrderRandicIndex α ≤
        ((Fintype.card V : ℝ) - 1) ^ α + (2 : ℝ) ^ (α + 1) + (Fintype.card V : ℝ) - 3) ∧
    (G.genZerothOrderRandicIndex α = (Fintype.card V : ℝ) * (2 : ℝ) ^ α ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (G.genZerothOrderRandicIndex α =
        ((Fintype.card V : ℝ) - 1) ^ α + (2 : ℝ) ^ (α + 1) + (Fintype.card V : ℝ) - 3 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  have h := (IsUnicyclic.addVertexIndex_bounds_of_convexOn hG hn
    (strictConvexOn_rpow_Ici_one hα).convexOn).1
  have hs := IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConvexOn hG hn
    (strictConvexOn_rpow_Ici_one hα)
  rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_upper_eq] at h hs
  exact ⟨h, hs⟩

/-- Sharp bounds and extremal characterizations for `M_1^\alpha(G)` when `0 < \alpha < 1`. -/
theorem IsUnicyclic.genZerothOrderRandicIndex_bounds_of_mem_Ioo
    (hG : G.IsUnicyclic) (hn : 4 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (((Fintype.card V : ℝ) - 1) ^ α + (2 : ℝ) ^ (α + 1) + (Fintype.card V : ℝ) - 3 ≤
        G.genZerothOrderRandicIndex α ∧
      G.genZerothOrderRandicIndex α ≤ (Fintype.card V : ℝ) * (2 : ℝ) ^ α) ∧
    (G.genZerothOrderRandicIndex α =
        ((Fintype.card V : ℝ) - 1) ^ α + (2 : ℝ) ^ (α + 1) + (Fintype.card V : ℝ) - 3 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) ∧
    (G.genZerothOrderRandicIndex α = (Fintype.card V : ℝ) * (2 : ℝ) ^ α ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) := by
  have h := (IsUnicyclic.addVertexIndex_bounds_of_concaveOn hG hn
    (strictConcaveOn_rpow_Ici_one hα0 hα1).concaveOn).1
  have hs := IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConcaveOn hG hn
    (strictConcaveOn_rpow_Ici_one hα0 hα1)
  rw [← genZerothOrderRandicIndex_eq_addVertexIndex, rpow_upper_eq] at h hs
  exact ⟨h, hs⟩

/-- Sharp bounds and extremal characterizations for the first Zagreb index `M_1(G)` (`n ≥ 4`). -/
theorem IsUnicyclic.firstZagrebIndex_bounds (hG : G.IsUnicyclic) (hn : 4 ≤ Fintype.card V) :
    (4 * (Fintype.card V : ℝ) ≤ G.firstZagrebIndex ∧
      G.firstZagrebIndex ≤ (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 6) ∧
    (G.firstZagrebIndex = 4 * (Fintype.card V : ℝ) ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (G.firstZagrebIndex = (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 6 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  have h := IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt hG hn
    (Or.inr (by norm_num : (1 : ℝ) < 2))
  rwa [← firstZagrebIndex_eq_genZerothOrderRandicIndex,
    show (Fintype.card V : ℝ) * (2 : ℝ) ^ (2 : ℝ) = 4 * (Fintype.card V : ℝ) by rw [rpow_two]; ring,
    show ((Fintype.card V : ℝ) - 1) ^ (2 : ℝ) + (2 : ℝ) ^ ((2 : ℝ) + 1) + (Fintype.card V : ℝ) - 3 =
      (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 6 by
        rw [rpow_two, show (2 : ℝ) ^ ((2 : ℝ) + 1) = 8 by norm_num]; ring] at h

/-- Sharp bounds and extremal characterizations for the forgotten index `F(G)` (`n ≥ 4`). -/
theorem IsUnicyclic.forgottenIndex_bounds (hG : G.IsUnicyclic) (hn : 4 ≤ Fintype.card V) :
    (8 * (Fintype.card V : ℝ) ≤ G.forgottenIndex ∧
      G.forgottenIndex ≤ ((Fintype.card V : ℝ) - 1) ^ 3 + (Fintype.card V : ℝ) + 13) ∧
    (G.forgottenIndex = 8 * (Fintype.card V : ℝ) ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (G.forgottenIndex = ((Fintype.card V : ℝ) - 1) ^ 3 + (Fintype.card V : ℝ) + 13 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  have h := IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt hG hn
    (Or.inr (by norm_num : (1 : ℝ) < 3))
  rwa [← forgottenIndex_eq_genZerothOrderRandicIndex,
    show (Fintype.card V : ℝ) * (2 : ℝ) ^ (3 : ℝ) = 8 * (Fintype.card V : ℝ) by
      rw [rpow_three]; ring,
    show ((Fintype.card V : ℝ) - 1) ^ (3 : ℝ) + (2 : ℝ) ^ ((3 : ℝ) + 1) + (Fintype.card V : ℝ) - 3 =
      ((Fintype.card V : ℝ) - 1) ^ 3 + (Fintype.card V : ℝ) + 13 by
        rw [rpow_three, show (2 : ℝ) ^ ((3 : ℝ) + 1) = 16 by norm_num]; ring] at h

/-- Sharp bounds and extremal characterizations for the inverse degree `ID(G)` (`n ≥ 4`). -/
theorem IsUnicyclic.inverseDegree_bounds (hG : G.IsUnicyclic) (hn : 4 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) / 2 ≤ inverseDegree G ∧
      inverseDegree G ≤ 1 / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2) ∧
    (inverseDegree G = (Fintype.card V : ℝ) / 2 ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (inverseDegree G = 1 / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  have h := IsUnicyclic.genZerothOrderRandicIndex_bounds_of_lt_zero_or_one_lt hG hn
    (Or.inl (by norm_num : (-1 : ℝ) < 0))
  rwa [← inverseDegree_def,
    show (Fintype.card V : ℝ) * (2 : ℝ) ^ (-1 : ℝ) = (Fintype.card V : ℝ) / 2 by
      rw [Real.rpow_neg_one]; ring,
    show ((Fintype.card V : ℝ) - 1) ^ (-1 : ℝ) + (2 : ℝ) ^ ((-1 : ℝ) + 1) +
      (Fintype.card V : ℝ) - 3 = 1 / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 by
        rw [Real.rpow_neg_one, one_div, show (2 : ℝ) ^ ((-1 : ℝ) + 1) = 1 by norm_num]; ring] at h

/-- Combined sharp bounds and extremal characterizations for `M_1(G)`, `F(G)`, and `ID(G)`. -/
theorem IsUnicyclic.zagreb_forgotten_inverseDegree_bounds (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) :
    ((4 * (Fintype.card V : ℝ) ≤ G.firstZagrebIndex ∧
        G.firstZagrebIndex ≤ (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 6) ∧
      (G.firstZagrebIndex = 4 * (Fintype.card V : ℝ) ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
      (G.firstZagrebIndex = (Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) + 6 ↔
        Nonempty (G ≃g unicyclicStar (Fintype.card V)))) ∧
    ((8 * (Fintype.card V : ℝ) ≤ G.forgottenIndex ∧
        G.forgottenIndex ≤ ((Fintype.card V : ℝ) - 1) ^ 3 + (Fintype.card V : ℝ) + 13) ∧
      (G.forgottenIndex = 8 * (Fintype.card V : ℝ) ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
      (G.forgottenIndex = ((Fintype.card V : ℝ) - 1) ^ 3 + (Fintype.card V : ℝ) + 13 ↔
        Nonempty (G ≃g unicyclicStar (Fintype.card V)))) ∧
    (((Fintype.card V : ℝ) / 2 ≤ inverseDegree G ∧
        inverseDegree G ≤ 1 / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2) ∧
      (inverseDegree G = (Fintype.card V : ℝ) / 2 ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
      (inverseDegree G = 1 / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 ↔
        Nonempty (G ≃g unicyclicStar (Fintype.card V)))) :=
  ⟨IsUnicyclic.firstZagrebIndex_bounds hG hn, IsUnicyclic.forgottenIndex_bounds hG hn,
    IsUnicyclic.inverseDegree_bounds hG hn⟩

end ZagrebAndSpecializations

/-! ### 5. Linear Growth Bound `M_1^\alpha(G) = O(n)` for `\alpha < 1` -/

section LinearGrowth

/-- Uniform linear upper bound for `M_1^\alpha(G)` when `\alpha < 1` across all unicyclic graphs. -/
theorem exists_const_genZerothOrderRandicIndex_le_mul_card {α : ℝ} (hα : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsUnicyclic →
      |G.genZerothOrderRandicIndex α| ≤ C * (Fintype.card V : ℝ) := by
  have h2α : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  refine ⟨1 + (2 : ℝ) ^ α, by linarith, fun {V} _ G _ hG ↦ ?_⟩
  have hnonneg : 0 ≤ G.genZerothOrderRandicIndex α := by
    rw [SimpleGraph.genZerothOrderRandicIndex_eq_sum]
    exact Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α
  rw [abs_of_nonneg hnonneg]
  have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt α 0 with hα0 | hα0
  · have hle_n : G.genZerothOrderRandicIndex α ≤ (Fintype.card V : ℝ) := by
      rw [SimpleGraph.genZerothOrderRandicIndex_eq_sum]
      calc ∑ v : V, (G.degree v : ℝ) ^ α
          ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
            have hv : (1 : ℝ) ≤ (G.degree v : ℝ) :=
              Nat.one_le_cast.mpr (IsUnicyclic.one_le_degree hG v)
            simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hv hα0
        _ = (Fintype.card V : ℝ) := by simp
    nlinarith
  · have hle_2n : G.genZerothOrderRandicIndex α ≤ (Fintype.card V : ℝ) * (2 : ℝ) ^ α := by
      rcases eq_or_lt_of_le (IsUnicyclic.three_le_card hG) with h3_eq | h4
      · rw [genZerothOrderRandicIndex_eq_addVertexIndex,
          IsUnicyclic.addVertexIndex_of_card_eq_three hG h3_eq.symm, ← h3_eq]
        norm_num
      · exact (IsUnicyclic.genZerothOrderRandicIndex_bounds_of_mem_Ioo hG h4 hα0 hα).1.2
    nlinarith

/-- Asymptotic `O(n)` bound for `M_1^\alpha(G_n)` when `\alpha < 1` along eventually unicyclic
sequences `(G_n)`. -/
theorem genZerothOrderRandicIndex_isBigO {α : ℝ} (hα : α < 1)
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hG : ∀ᶠ n in Filter.atTop, (G n).IsUnicyclic) :
    (fun n : ℕ ↦ (G n).genZerothOrderRandicIndex α) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_const_genZerothOrderRandicIndex_le_mul_card hα
  refine Asymptotics.IsBigO.of_bound C (hG.mono fun n hn ↦ ?_)
  simpa only [Real.norm_eq_abs, Nat.abs_cast, Fintype.card_fin] using hC (G n) hn

end LinearGrowth

/-! ### 6. Variable Sum Exdeg, Modified Narumi–Katayama, and Narumi–Katayama Bounds -/

section FurtherIndices

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sharp bounds and extremal characterizations for `SEI_a(G)` (`a > 1` or `0 < a ≤ e^{-2}`). -/
theorem IsUnicyclic.variableSumExdegIndex_bounds (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {a : ℝ} (ha : 1 < a ∨ (0 < a ∧ a ≤ Real.exp (-2))) :
    ((Fintype.card V : ℝ) * (2 * a ^ 2) ≤ G.variableSumExdegIndex a ∧
      G.variableSumExdegIndex a ≤
        ((Fintype.card V : ℝ) - 1) * a ^ (Fintype.card V - 1) +
          4 * a ^ 2 + ((Fintype.card V : ℝ) - 3) * a) ∧
    (G.variableSumExdegIndex a = (Fintype.card V : ℝ) * (2 * a ^ 2) ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (G.variableSumExdegIndex a =
        ((Fintype.card V : ℝ) - 1) * a ^ (Fintype.card V - 1) +
          4 * a ^ 2 + ((Fintype.card V : ℝ) - 3) * a ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  have h := (IsUnicyclic.addVertexIndex_bounds_of_convexOn hG hn
    (strictConvexOn_mul_rpow_Ici_one ha).convexOn).1
  have hs := IsUnicyclic.strict_addVertexIndex_eq_iff_of_strictConvexOn hG hn
    (strictConvexOn_mul_rpow_Ici_one ha)
  rw [← variableSumExdegIndex_eq_addVertexIndex,
    show (Fintype.card V : ℝ) * ((2 : ℝ) * a ^ (2 : ℝ)) = (Fintype.card V : ℝ) * (2 * a ^ 2) by
      rw [rpow_two],
    show ((Fintype.card V : ℝ) - 1) * a ^ ((Fintype.card V : ℝ) - 1) +
      2 * ((2 : ℝ) * a ^ (2 : ℝ)) + ((Fintype.card V : ℝ) - 3) * (1 * a ^ (1 : ℝ)) =
      ((Fintype.card V : ℝ) - 1) * a ^ (Fintype.card V - 1) +
        4 * a ^ 2 + ((Fintype.card V : ℝ) - 3) * a by
          rw [rpow_nat_sub_one (by omega), rpow_two, Real.rpow_one]; ring] at h hs
  exact ⟨h, hs⟩

/-- Sharp bounds and extremal characterizations for `NK^*(G)` on unicyclic graphs (`n ≥ 4`). -/
theorem IsUnicyclic.mulSecondZagrebIndex_bounds (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) :
    ((4 : ℝ) ^ Fintype.card V ≤ G.mulSecondZagrebIndex ∧
      G.mulSecondZagrebIndex ≤ 16 * ((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1)) ∧
    (G.mulSecondZagrebIndex = (4 : ℝ) ^ Fintype.card V ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) ∧
    (G.mulSecondZagrebIndex = 16 * ((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1) ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) := by
  have hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < t ^ t :=
    fun t ht ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) t
  have h := (IsUnicyclic.mulVertexIndex_bounds_of_log_convexOn hG hn hf_pos
    strictConvexOn_log_rpow_self_Ici_one.convexOn).1
  have hs := IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConvexOn hG hn hf_pos
    strictConvexOn_log_rpow_self_Ici_one
  rw [← mulSecondZagrebIndex_real_eq_mulVertexIndex,
    show ((2 : ℝ) ^ (2 : ℝ)) ^ Fintype.card V = (4 : ℝ) ^ Fintype.card V by rw [rpow_two]; norm_num,
    show ((Fintype.card V : ℝ) - 1) ^ ((Fintype.card V : ℝ) - 1) * ((2 : ℝ) ^ (2 : ℝ)) ^ 2 *
      ((1 : ℝ) ^ (1 : ℝ)) ^ (Fintype.card V - 3) =
      16 * ((Fintype.card V : ℝ) - 1) ^ (Fintype.card V - 1) by
        rw [rpow_nat_sub_one (by omega), rpow_two, Real.one_rpow, one_pow]; ring] at h hs
  exact ⟨h, hs⟩

/-- Sharp bounds and extremal characterizations for `NK(G)` on unicyclic graphs (`n ≥ 4`). -/
theorem IsUnicyclic.narumiKatayama_bounds (hG : G.IsUnicyclic) (hn : 4 ≤ Fintype.card V) :
    (4 * ((Fintype.card V : ℝ) - 1) ≤ narumiKatayama G ∧
      narumiKatayama G ≤ (2 : ℝ) ^ Fintype.card V) ∧
    (narumiKatayama G = 4 * ((Fintype.card V : ℝ) - 1) ↔
      Nonempty (G ≃g unicyclicStar (Fintype.card V))) ∧
    (narumiKatayama G = (2 : ℝ) ^ Fintype.card V ↔
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V))) := by
  have hf_pos : ∀ t ∈ Set.Ici (1 : ℝ), 0 < (id : ℝ → ℝ) t := fun _ ht ↦ zero_lt_one.trans_le ht
  have h := (IsUnicyclic.mulVertexIndex_bounds_of_log_concaveOn hG hn hf_pos
    strictConcaveOn_log_comp_id_Ici_one.concaveOn).1
  have hs := IsUnicyclic.strict_mulVertexIndex_eq_iff_of_log_strictConcaveOn hG hn hf_pos
    strictConcaveOn_log_comp_id_Ici_one
  simp only [id_eq, one_pow, mul_one, ← narumiKatayama_eq_mulVertexIndex] at h hs
  rw [show ((Fintype.card V : ℝ) - 1) * (2 : ℝ) ^ 2 =
    4 * ((Fintype.card V : ℝ) - 1) by ring] at h hs
  exact ⟨h, hs⟩

end FurtherIndices

end Papers.arxiv_2103_07705
