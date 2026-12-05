module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Deviation estimates for
Eulerian edit numbers of random graphs", arXiv:2103.00770 (v1), https://arxiv.org/abs/2103.00770.
Original paper copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Papers.arxiv_2103_00770.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Odd-Degree Vertex Mean and Central Moment Estimates in `G(Fin n, p)`

This module formalizes the odd-degree vertex probability, exact mean, and even central moment
estimates for the binomial Erdős–Rényi random graph `G(Fin n, p)` on `n` vertices.

## Main declarations

- `Papers.arxiv_2103_00770.odd_degree_prob_binomialRandom`: exact single-vertex odd-degree
  probability `(1 - (1 - 2 * p) ^ (n - 1)) / 2` in `G(Fin n, p)` for `1 ≤ n`.
- `Papers.arxiv_2103_00770.integral_oddDegreeCount_binomialRandom`: exact expected number of
  odd-degree vertices `n * ((1 - (1 - 2 * p) ^ (n - 1)) / 2)` in `G(Fin n, p)` for `1 ≤ n`.
- `Papers.arxiv_2103_00770.oddDegreeCount_mean_and_central_moment_bound`: asymptotic
  `n / 2 ± 1 / n ^ q` mean bounds and `D * n ^ (q / 2)` even central moment bound for
  `oddDegreeCount` in the edge-probability regime `(log n) ^ 2 / n ≤ p ≤ 1 - (log n) ^ 2 / n`.

## Source correspondence

- `prelim` (``): `Papers.arxiv_2103_00770.odd_degree_prob_binomialRandom`,
  `Papers.arxiv_2103_00770.integral_oddDegreeCount_binomialRandom`.
- `prelim` (``, ``, ``, ``,
  ``, ``, ``):
  `Papers.arxiv_2103_00770.oddDegreeCount_mean_and_central_moment_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_00770

open SimpleGraph

open MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Binomial parity sums, single-vertex odd-degree probability, and exact mean -/

section ParitySumsAndMean

private lemma pow_even_odd_sum {α : Type*} (U : Finset α) (p : ℝ) :
    (∑ A ∈ U.powerset.filter (fun A ↦ Even A.card), p ^ A.card * (1 - p) ^ (U.card - A.card) =
        (1 + (1 - 2 * p) ^ U.card) / 2) ∧
      (∑ A ∈ U.powerset.filter (fun A ↦ Odd A.card), p ^ A.card * (1 - p) ^ (U.card - A.card) =
        (1 - (1 - 2 * p) ^ U.card) / 2) := by
  classical
  have h1 : ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
    rw [Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]
  have h2 : ∑ A ∈ U.powerset, (-p) ^ A.card * (1 - p) ^ (U.card - A.card) =
      (1 - 2 * p) ^ U.card := by
    rw [Finset.sum_pow_mul_eq_add_pow]
    congr 1
    ring
  have hsplit1 :
      ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) =
        (∑ A ∈ U.powerset.filter (fun A ↦ Even A.card), p ^ A.card * (1 - p) ^ (U.card - A.card)) +
          ∑ A ∈ U.powerset.filter (fun A ↦ Odd A.card),
            p ^ A.card * (1 - p) ^ (U.card - A.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun A : Finset α ↦ Even A.card)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp [Nat.not_even_iff_odd]
  have hsplit2 :
      ∑ A ∈ U.powerset, (-p) ^ A.card * (1 - p) ^ (U.card - A.card) =
        (∑ A ∈ U.powerset.filter (fun A ↦ Even A.card), p ^ A.card * (1 - p) ^ (U.card - A.card)) -
          ∑ A ∈ U.powerset.filter (fun A ↦ Odd A.card),
            p ^ A.card * (1 - p) ^ (U.card - A.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun A : Finset α ↦ Even A.card)]
    have hev_eq :
        ∑ A ∈ U.powerset.filter (fun A ↦ Even A.card), (-p) ^ A.card * (1 - p) ^ (U.card - A.card) =
          ∑ A ∈ U.powerset.filter (fun A ↦ Even A.card),
            p ^ A.card * (1 - p) ^ (U.card - A.card) :=
      Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2.neg_pow]
    have hodd_eq :
        ∑ A ∈ U.powerset.filter (fun A ↦ ¬Even A.card),
            (-p) ^ A.card * (1 - p) ^ (U.card - A.card) =
          -∑ A ∈ U.powerset.filter (fun A ↦ Odd A.card),
            p ^ A.card * (1 - p) ^ (U.card - A.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr ?_ fun A hA ↦ ?_
      · ext A; simp [Nat.not_even_iff_odd]
      · rw [(Finset.mem_filter.mp hA).2.neg_pow]; ring
    rw [hev_eq, hodd_eq, ← sub_eq_add_neg]
  constructor <;> linarith

private def starGraphAux {V : Type*} [DecidableEq V] (v : V) (s : Finset V) : SimpleGraph V :=
  fromEdgeSet ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))

private lemma edgeSet_starGraphAux {V : Type*} [DecidableEq V] (v : V) {s : Finset V} (hv : v ∉ s) :
    (starGraphAux v s).edgeSet = ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have hdisj : Disjoint ((s.image fun w ↦ s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))
      Sym2.diagSet := Set.disjoint_left.mpr fun e he hdiag ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact hv ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hw)
  rw [starGraphAux, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]

private lemma starGraphAux_edge_ncard {V : Type*} [DecidableEq V] (v : V) {s : Finset V}
    (hv : v ∉ s) :
    (starGraphAux v s).edgeSet.ncard = s.card := by
  rw [edgeSet_starGraphAux v hv, Set.ncard_coe_finset]
  exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- For `1 ≤ n`, any vertex `v : Fin n`, and edge probability `p : unitInterval`, the probability
under `G(Fin n, p)` that `v` has odd degree equals `(1 - (1 - 2 * p) ^ (n - 1)) / 2`. -/
theorem odd_degree_prob_binomialRandom {n : ℕ} (hn : 1 ≤ n) (v : Fin n) (p : unitInterval) :
    (G(Fin n, p)).real {H : SimpleGraph (Fin n) | Odd (H.neighborSet v).ncard} =
      (1 - (1 - 2 * (p : ℝ)) ^ (n - 1)) / 2 := by
  classical
  let U : Finset (Fin n) := Finset.univ.erase v
  have hU : U.card = n - 1 := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  let P : Finset (Finset (Fin n)) := U.powerset.filter (fun s ↦ Odd s.card)
  have hpart : {H : SimpleGraph (Fin n) | Odd (H.neighborSet v).ncard} =
      ⋃ s ∈ P, {H : SimpleGraph (Fin n) | H.neighborFinset v = s} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, P, U]
    constructor
    · intro hodd
      refine ⟨H.neighborFinset v, ⟨fun w hw ↦ Finset.mem_erase.mpr
        ⟨(H.ne_of_adj ((H.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩, ?_⟩, rfl⟩
      rwa [H.card_neighborFinset_eq_degree, ← H.ncard_neighborSet]
    · rintro ⟨s, ⟨_, hs_odd⟩, hns⟩
      rwa [H.ncard_neighborSet, ← H.card_neighborFinset_eq_degree, hns]
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n)))
      (fun s ↦ {H : SimpleGraph (Fin n) | H.neighborFinset v = s}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ s ∈ P,
      (G(Fin n, p)).real {H : SimpleGraph (Fin n) | H.neighborFinset v = s} =
        (p : ℝ) ^ s.card * (1 - (p : ℝ)) ^ (U.card - s.card) := by
    intro s hs
    have hsU : s ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hvs : v ∉ s := fun hv ↦ (Finset.mem_erase.mp (hsU hv)).1 rfl
    have hvUs : v ∉ U \ s := fun hv ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv).1).1 rfl
    have heq : {H : SimpleGraph (Fin n) | H.neighborFinset v = s} =
        {H : SimpleGraph (Fin n) |
          starGraphAux v s ≤ H ∧ Disjoint (starGraphAux v (U \ s)).edgeSet H.edgeSet} := by
      ext H
      simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_neighborFinset, ← edgeSet_subset_edgeSet,
        edgeSet_starGraphAux v hvs, edgeSet_starGraphAux v hvUs, Set.subset_def, Set.disjoint_left,
        Finset.mem_coe, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        mem_edgeSet]
      exact ⟨fun hH ↦ ⟨fun w hw ↦ (hH w).mpr hw, fun w hw hadj ↦ (Finset.mem_sdiff.mp hw).2
          ((hH w).mp hadj)⟩,
        fun ⟨hsub, hd⟩ w ↦ ⟨fun hadj ↦ by_contra fun hws ↦ hd w (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨(H.ne_of_adj hadj).symm, Finset.mem_univ w⟩, hws⟩) hadj,
          fun hws ↦ hsub w hws⟩⟩
    have hdisjH : Disjoint (starGraphAux v s).edgeSet (starGraphAux v (U \ s)).edgeSet := by
      rw [edgeSet_starGraphAux v hvs, edgeSet_starGraphAux v hvUs, Set.disjoint_left]
      rintro e he₁ he₂
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
      obtain ⟨w₂, hw₂, hs'⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
      rcases Sym2.eq_iff.mp hs' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact (Finset.mem_sdiff.mp hw₂).2 hw₁
      · exact hvs hw₁
    rw [heq, binomialRandom_real_le_inter_disjoint p (Set.toFinite _) (Set.toFinite _) hdisjH,
      starGraphAux_edge_ncard v hvs, starGraphAux_edge_ncard v hvUs,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hsU]
  rw [Finset.sum_congr rfl hterm, (pow_even_odd_sum U (p : ℝ)).2, hU]

/-- For `1 ≤ n` and edge probability `p : unitInterval`, the expected number of odd-degree vertices
in `G(Fin n, p)` equals `n * ((1 - (1 - 2 * p) ^ (n - 1)) / 2)`. -/
theorem integral_oddDegreeCount_binomialRandom {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    ∫ H : SimpleGraph (Fin n), (oddDegreeCount H : ℝ) ∂G(Fin n, p) =
      (n : ℝ) * ((1 - (1 - 2 * (p : ℝ)) ^ (n - 1)) / 2) := by
  classical
  let ind (v : Fin n) : SimpleGraph (Fin n) → ℝ :=
    ({H : SimpleGraph (Fin n) | Odd (H.neighborSet v).ncard}).indicator 1
  have hpt : ∀ H : SimpleGraph (Fin n), (oddDegreeCount H : ℝ) = ∑ v : Fin n, ind v H := fun H ↦ by
    rw [oddDegreeCount_eq_card_filter H, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : Odd (H.degree v)
    · simp [ind, hv]
    · simp [ind, hv]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      ∫ H : SimpleGraph (Fin n), ind v H ∂G(Fin n, p) =
        (1 - (1 - 2 * (p : ℝ)) ^ (n - 1)) / 2 := fun v _ ↦ by
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    exact odd_degree_prob_binomialRandom hn v p
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end ParitySumsAndMean

/-! ### 2. Joint odd-degree moments and near-independence -/

section JointOddMoments

private def powersetExpAux {α : Type*} (U : Finset α) (p : ℝ) (g : Finset α → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) * g A

private lemma powersetExpAux_const_one {α : Type*} (U : Finset α) (p : ℝ) :
    powersetExpAux U p (fun _ ↦ 1) = 1 := by
  unfold powersetExpAux
  simp only [mul_one]
  rw [Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

private lemma powersetExpAux_union {α : Type*} [DecidableEq α] {U₁ U₂ : Finset α}
    (hdisj : Disjoint U₁ U₂) (p : ℝ) (g : Finset α → ℝ) :
    powersetExpAux (U₁ ∪ U₂) p g =
      powersetExpAux U₁ p (fun A₁ ↦ powersetExpAux U₂ p (fun A₂ ↦ g (A₁ ∪ A₂))) := by
  unfold powersetExpAux
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x : Finset α × Finset α ↦ fun _ ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨A₁, A₂⟩ hmem
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hmem
    exact Finset.mem_powerset.mpr (Finset.union_subset_union hmem.1 hmem.2)
  · rintro ⟨A₁, A₂⟩ h₁ ⟨B₁, B₂⟩ h₂ heq
    dsimp only at heq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at h₁ h₂
    dsimp only at h₁ h₂
    have hA₁_eq : A₁ = B₁ := by
      have heq1 : (A₁ ∪ A₂) ∩ U₁ = (B₁ ∪ B₂) ∩ U₁ := congrArg (· ∩ U₁) heq
      have hdA₂ : ∀ x ∈ A₂, x ∉ U₁ :=
        Finset.disjoint_left.mp (Disjoint.mono_left h₁.2 hdisj.symm)
      have hdB₂ : ∀ x ∈ B₂, x ∉ U₁ :=
        Finset.disjoint_left.mp (Disjoint.mono_left h₂.2 hdisj.symm)
      have hl : (A₁ ∪ A₂) ∩ U₁ = A₁ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxU⟩ ↦ hx.resolve_right fun hx2 ↦ hdA₂ x hx2 hxU,
          fun hx ↦ ⟨Or.inl hx, h₁.1 hx⟩⟩
      have hr : (B₁ ∪ B₂) ∩ U₁ = B₁ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxU⟩ ↦ hx.resolve_right fun hx2 ↦ hdB₂ x hx2 hxU,
          fun hx ↦ ⟨Or.inl hx, h₂.1 hx⟩⟩
      rwa [hl, hr] at heq1
    have hA₂_eq : A₂ = B₂ := by
      have heq2 : (A₁ ∪ A₂) ∩ U₂ = (B₁ ∪ B₂) ∩ U₂ := congrArg (· ∩ U₂) heq
      have hdA₁ : ∀ x ∈ A₁, x ∉ U₂ :=
        Finset.disjoint_left.mp (Disjoint.mono_left h₁.1 hdisj)
      have hdB₁ : ∀ x ∈ B₁, x ∉ U₂ :=
        Finset.disjoint_left.mp (Disjoint.mono_left h₂.1 hdisj)
      have hl : (A₁ ∪ A₂) ∩ U₂ = A₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxU⟩ ↦ hx.resolve_left fun hx1 ↦ hdA₁ x hx1 hxU,
          fun hx ↦ ⟨Or.inr hx, h₁.2 hx⟩⟩
      have hr : (B₁ ∪ B₂) ∩ U₂ = B₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxU⟩ ↦ hx.resolve_left fun hx1 ↦ hdB₁ x hx1 hxU,
          fun hx ↦ ⟨Or.inr hx, h₂.2 hx⟩⟩
      rwa [hl, hr] at heq2
    exact Prod.ext hA₁_eq hA₂_eq
  · intro A hA
    have hAU : A ⊆ U₁ ∪ U₂ := Finset.mem_powerset.mp hA
    refine ⟨(A ∩ U₁, A ∩ U₂), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
       Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    exact ⟨fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ h.1),
      fun hx ↦ (Finset.mem_union.mp (hAU hx)).elim (fun h ↦ Or.inl ⟨hx, h⟩)
        (fun h ↦ Or.inr ⟨hx, h⟩)⟩
  · rintro ⟨A₁, A₂⟩ hmem
    dsimp only
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hmem
    dsimp only at hmem
    have hdA : Disjoint A₁ A₂ := Disjoint.mono hmem.1 hmem.2 hdisj
    have hc1 : A₁.card ≤ U₁.card := Finset.card_le_card hmem.1
    have hc2 : A₂.card ≤ U₂.card := Finset.card_le_card hmem.2
    have hsub : (U₁ ∪ U₂).card - (A₁ ∪ A₂).card =
        (U₁.card - A₁.card) + (U₂.card - A₂.card) := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdA]
      omega
    rw [hsub, Finset.card_union_of_disjoint hdA, pow_add, pow_add]
    ring

private lemma powersetExpAux_biUnion_prod {α ι : Type*} [DecidableEq α]
    (B : Finset ι) (U : ι → Finset α)
    (hdisj : (B : Set ι).PairwiseDisjoint U) (p : ℝ) (f : ι → Finset α → ℝ) :
    powersetExpAux (B.biUnion U) p (fun A ↦ ∏ i ∈ B, f i (A ∩ U i)) =
      ∏ i ∈ B, powersetExpAux (U i) p (f i) := by
  classical
  induction B using Finset.induction with
  | empty =>
    simp [powersetExpAux_const_one]
  | @insert a B ha ih =>
    have hdisjB : (B : Set ι).PairwiseDisjoint U :=
      hdisj.subset (Finset.subset_insert a B)
    have hdisj_a : Disjoint (U a) (B.biUnion U) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a B) (Finset.mem_insert_of_mem hb)
        (fun h ↦ ha (h ▸ hb))
    rw [Finset.biUnion_insert, powersetExpAux_union hdisj_a, Finset.prod_insert ha, ← ih hdisjB]
    have hinner : ∀ A₁ ∈ (U a).powerset,
        powersetExpAux (B.biUnion U) p
            (fun A₂ ↦ ∏ i ∈ insert a B, f i ((A₁ ∪ A₂) ∩ U i)) =
          f a A₁ * powersetExpAux (B.biUnion U) p (fun A₂ ↦ ∏ i ∈ B, f i (A₂ ∩ U i)) := by
      intro A₁ hA₁
      have hA₁U : A₁ ⊆ U a := Finset.mem_powerset.mp hA₁
      unfold powersetExpAux
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₂ hA₂ ↦ ?_
      dsimp only
      have hA₂U : A₂ ⊆ B.biUnion U := Finset.mem_powerset.mp hA₂
      rw [Finset.prod_insert ha]
      have ha_inter : (A₁ ∪ A₂) ∩ U a = A₁ := by
        have hd2 : ∀ x ∈ A₂, x ∉ U a :=
          Finset.disjoint_left.mp (Disjoint.mono_left hA₂U hdisj_a.symm)
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxU⟩ ↦ hx.resolve_right fun hx2 ↦ hd2 x hx2 hxU,
          fun hx ↦ ⟨Or.inl hx, hA₁U hx⟩⟩
      have hb_inter : ∀ b ∈ B, (A₁ ∪ A₂) ∩ U b = A₂ ∩ U b := by
        intro b hb
        have hd1 : ∀ x ∈ A₁, x ∉ U b := Finset.disjoint_left.mp (Disjoint.mono_left hA₁U
          (hdisj (Finset.mem_insert_self a B) (Finset.mem_insert_of_mem hb)
            (fun h ↦ ha (h ▸ hb))))
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨hx, hxU⟩ ↦ ⟨hx.resolve_left fun hx1 ↦ hd1 x hx1 hxU, hxU⟩,
          fun ⟨hx, hxU⟩ ↦ ⟨Or.inr hx, hxU⟩⟩
      rw [ha_inter, Finset.prod_congr rfl fun b hb ↦ by rw [hb_inter b hb]]
      ring
    unfold powersetExpAux
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A₁ hA₁ ↦ ?_
    dsimp only
    change _ * powersetExpAux (B.biUnion U) p
        (fun A₂ ↦ ∏ i ∈ insert a B, f i ((A₁ ∪ A₂) ∩ U i)) =
      _ * powersetExpAux (B.biUnion U) p (fun A₂ ↦ ∏ i ∈ B, f i (A₂ ∩ U i))
    rw [hinner A₁ hA₁]
    ring

private def nonDiagEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (¬ ·.IsDiag)

private lemma card_nonDiagEdges (n : ℕ) : (nonDiagEdges n).card = n.choose 2 := by
  rw [nonDiagEdges, ← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 (Fin n))).filter
    (¬ ·.IsDiag)) (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp),
    Sym2.card_subtype_not_diag, Fintype.card_fin]

private noncomputable def graphEquivPowersetNonDiag (n : ℕ) :
    SimpleGraph (Fin n) ≃ (nonDiagEdges n).powerset where
  toFun H :=
    let _ := Classical.decPred (· ∈ H.edgeSet)
    ⟨H.edgeFinset, Finset.mem_powerset.mpr fun e he ↦ by
      simpa [nonDiagEdges] using H.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩
  invFun E := fromEdgeSet (E.1 : Set (Sym2 (Fin n)))
  left_inv H := by
    classical
    simp
  right_inv E := Subtype.ext <| by
    classical
    ext e
    simp only [mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    have hx := Finset.mem_powerset.mp E.2 he
    simpa [nonDiagEdges] using hx

private lemma integral_binomialRandom_eq_powersetExpAux {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ H : SimpleGraph (Fin n), f H ∂G(Fin n, p) =
      powersetExpAux (nonDiagEdges n) (p : ℝ)
        (fun A ↦ f (fromEdgeSet (A : Set (Sym2 (Fin n))))) := by
  classical
  rw [integral_fintype (f := f) Integrable.of_finite, powersetExpAux]
  simp_rw [smul_eq_mul]
  let g : Finset (Sym2 (Fin n)) → ℝ := fun A ↦
    (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ ((nonDiagEdges n).card - A.card) *
      f (fromEdgeSet (A : Set (Sym2 (Fin n))))
  refine (Fintype.sum_equiv (graphEquivPowersetNonDiag n) _ (fun E ↦ g E.1) fun H ↦ ?_).trans
    (Finset.sum_coe_sort (nonDiagEdges n).powerset g)
  have hcard : (graphEquivPowersetNonDiag n H).1.card = H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [graphEquivPowersetNonDiag]
  have hleft : fromEdgeSet ((graphEquivPowersetNonDiag n H).1 : Set (Sym2 (Fin n))) = H :=
    (graphEquivPowersetNonDiag n).left_inv H
  dsimp only [g]
  rw [hleft, binomialRandom_real_singleton, Fintype.card_fin, card_nonDiagEdges, hcard]

private noncomputable def oddInd {n : ℕ} (v : Fin n) (H : SimpleGraph (Fin n)) : ℝ :=
  ({H' : SimpleGraph (Fin n) | Odd (H'.neighborSet v).ncard}).indicator 1 H

private lemma oddInd_eq_ite {n : ℕ} (v : Fin n) (H : SimpleGraph (Fin n)) :
    oddInd v H = if Odd (H.neighborSet v).ncard then 1 else 0 := by
  classical
  unfold oddInd
  by_cases h : Odd (H.neighborSet v).ncard
  · rw [Set.indicator_of_mem h, Pi.one_apply, ite_eq_left h]
  · rw [Set.indicator_of_notMem h, ite_eq_right h]

private lemma oddInd_zero_or_one {n : ℕ} (v : Fin n) (H : SimpleGraph (Fin n)) :
    oddInd v H = 0 ∨ oddInd v H = 1 := by
  rw [oddInd_eq_ite]
  split_ifs <;> simp

private lemma oddInd_nonneg {n : ℕ} (v : Fin n) (H : SimpleGraph (Fin n)) :
    0 ≤ oddInd v H := by
  rcases oddInd_zero_or_one v H with h | h <;> linarith

private lemma oddInd_le_one {n : ℕ} (v : Fin n) (H : SimpleGraph (Fin n)) :
    oddInd v H ≤ 1 := by
  rcases oddInd_zero_or_one v H with h | h <;> linarith

private lemma prod_half_add_sub_pow_bound {ι : Type*} (B : Finset ι)
    {δ : ι → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hδ : ∀ i ∈ B, |δ i| ≤ ε) :
    |(∏ i ∈ B, ((1 : ℝ) / 2 + δ i)) - (1 / 2 : ℝ) ^ B.card| ≤ (2 : ℝ) ^ B.card * ε := by
  classical
  induction B using Finset.induction with
  | empty =>
    simp [hε0]
  | @insert a B ha ih =>
    have hδB : ∀ i ∈ B, |δ i| ≤ ε := fun i hi ↦ hδ i (Finset.mem_insert_of_mem hi)
    have hδa : |δ a| ≤ ε := hδ a (Finset.mem_insert_self a B)
    have ih' := ih hδB
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', pow_succ']
    set P := ∏ i ∈ B, ((1 : ℝ) / 2 + δ i)
    set Q := (1 / 2 : ℝ) ^ B.card
    have hP_abs : |P| ≤ 1 := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
      have hi_le := hδB i hi
      rw [abs_le] at hi_le ⊢
      constructor <;> linarith
    have hdecomp : (1 / 2 + δ a) * P - 1 / 2 * Q = 1 / 2 * (P - Q) + δ a * P := by ring
    rw [hdecomp]
    calc
      |1 / 2 * (P - Q) + δ a * P|
          ≤ |1 / 2 * (P - Q)| + |δ a * P| := abs_add_le _ _
      _ = 1 / 2 * |P - Q| + |δ a| * |P| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ 1 / 2 * ((2 : ℝ) ^ B.card * ε) + ε * 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left ih' (by norm_num)) ?_
          exact mul_le_mul hδa hP_abs (abs_nonneg P) hε0
      _ ≤ 2 * (2 : ℝ) ^ B.card * ε := by
          have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ B.card := one_le_pow₀ (by norm_num)
          nlinarith

private lemma joint_oddInd_moment_approx {n : ℕ} (S : Finset (Fin n)) (p : unitInterval) :
    |(∫ H : SimpleGraph (Fin n), (∏ v ∈ S, oddInd v H) ∂G(Fin n, p)) - (1 / 2 : ℝ) ^ S.card| ≤
      (2 : ℝ) ^ S.card * (|(1 - 2 * (p : ℝ)) ^ (n - S.card)| / 2) := by
  classical
  set ε : ℝ := |(1 - 2 * (p : ℝ)) ^ (n - S.card)| / 2
  have h1m2p : |1 - 2 * (p : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.2.1, p.2.2]
  have hpow1 : |(1 - 2 * (p : ℝ)) ^ (n - S.card)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h1m2p
  have hε0 : 0 ≤ ε := by positivity
  have hε_half : ε ≤ 1 / 2 := by
    dsimp [ε]
    linarith
  let E_in : Finset (Sym2 (Fin n)) :=
    (nonDiagEdges n).filter (fun e ↦ ∀ x ∈ e, x ∈ S)
  let E_star (v : Fin n) : Finset (Sym2 (Fin n)) :=
    (Sᶜ : Finset (Fin n)).image (fun w ↦ s(v, w))
  let E_cut : Finset (Sym2 (Fin n)) := S.biUnion E_star
  let E_out : Finset (Sym2 (Fin n)) :=
    (nonDiagEdges n).filter (fun e ↦ ∀ x ∈ e, x ∉ S)
  have hstar_card : ∀ v ∈ S, (E_star v).card = n - S.card := by
    intro v hv
    have hinj : Set.InjOn (fun w : Fin n ↦ s(v, w)) ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
      intro w₁ hw₁ w₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hw₁v⟩
      · rfl
      · exact ((Finset.mem_compl.mp (Finset.mem_coe.mp hw₁)) (hw₁v ▸ hv)).elim
    rw [Finset.card_image_of_injOn hinj, Finset.card_compl, Fintype.card_fin]
  have hstar_disj : (S : Set (Fin n)).PairwiseDisjoint E_star := by
    intro v₁ hv₁ v₂ _ hne
    change Disjoint (E_star v₁) (E_star v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨w₂, hw₂, hs⟩ := Finset.mem_image.mp he₂
    rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact (Finset.mem_compl.mp hw₂) hv₁
  have hcut_sub : E_cut ⊆ nonDiagEdges n := by
    intro e he
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hev
    rw [nonDiagEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Sym2.mk_isDiag_iff]
    intro hvw
    exact (Finset.mem_compl.mp hw) (hvw ▸ hv)
  have hdisj_in_cut : Disjoint E_in E_cut := by
    rw [Finset.disjoint_left]
    intro e hein hecut
    obtain ⟨v, _, hev⟩ := Finset.mem_biUnion.mp hecut
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hev
    exact (Finset.mem_compl.mp hw) ((Finset.mem_filter.mp hein).2 w (Sym2.mem_mk_right v w))
  have hdisj_in_out : Disjoint E_in E_out := by
    rw [Finset.disjoint_left]
    intro e hein heout
    induction e using Sym2.ind with | _ u v =>
    exact (Finset.mem_filter.mp heout).2 u (Sym2.mem_mk_left u v)
      ((Finset.mem_filter.mp hein).2 u (Sym2.mem_mk_left u v))
  have hdisj_cut_out : Disjoint E_cut E_out := by
    rw [Finset.disjoint_left]
    intro e hecut heout
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp hecut
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hev
    exact (Finset.mem_filter.mp heout).2 v (Sym2.mem_mk_left v w) hv
  have hunion_all : nonDiagEdges n = (E_in ∪ E_cut) ∪ E_out := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, E_in, E_out, E_cut, E_star, Finset.mem_filter,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_compl]
    constructor
    · intro hnd
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · refine Or.inl (Or.inl ⟨hnd, fun x hx ↦ ?_⟩)
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
      · exact Or.inl (Or.inr ⟨u, hu, v, hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨v, hv, u, hu, Sym2.eq_swap⟩)
      · refine Or.inr ⟨hnd, fun x hx ↦ ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · rintro ((⟨hnd, _⟩ | hcut) | ⟨hnd, _⟩)
      · exact hnd
      · exact hcut_sub (by simpa [E_cut, E_star] using hcut)
      · exact hnd
  have hdeg_split : ∀ (A_in A_cut A_out : Finset (Sym2 (Fin n))),
      A_in ⊆ E_in → A_cut ⊆ E_cut → A_out ⊆ E_out → ∀ v ∈ S,
        ((fromEdgeSet (((A_in ∪ A_cut) ∪ A_out : Finset (Sym2 (Fin n))) :
            Set (Sym2 (Fin n)))).neighborSet v).ncard =
          (S.filter (fun w ↦ s(v, w) ∈ A_in)).card + (A_cut ∩ E_star v).card := by
    intro A_in A_cut A_out hAin hAcut hAout v hv
    let A := (A_in ∪ A_cut) ∪ A_out
    have hA_nd : ∀ e ∈ A, ¬ e.IsDiag := by
      intro e he
      have he_nd : e ∈ nonDiagEdges n := by
        rw [hunion_all]
        exact Finset.union_subset_union (Finset.union_subset_union hAin hAcut) hAout he
      exact (Finset.mem_filter.mp he_nd).2
    let H := fromEdgeSet (A : Set (Sym2 (Fin n)))
    have hadj : ∀ w : Fin n, H.Adj v w ↔ s(v, w) ∈ A := by
      intro w
      rw [fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hvw ↦ hA_nd s(v, w) h (Sym2.mk_isDiag_iff.mpr hvw)⟩⟩
    let F₁ : Finset (Fin n) := S.filter (fun w ↦ s(v, w) ∈ A_in)
    let F₂ : Finset (Fin n) := (Sᶜ : Finset (Fin n)).filter (fun w ↦ s(v, w) ∈ A_cut ∩ E_star v)
    have hns : H.neighborSet v = ((F₁ ∪ F₂ : Finset (Fin n)) : Set (Fin n)) := by
      ext w
      simp only [F₁, F₂, mem_neighborSet, hadj, Finset.coe_union, Set.mem_union, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_compl, Finset.mem_inter]
      by_cases hwS : w ∈ S
      · simp only [hwS, true_and, not_true_eq_false, false_and, or_false]
        refine ⟨fun hA ↦ ?_, fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h)⟩
        rcases Finset.mem_union.mp hA with h12 | hout
        · rcases Finset.mem_union.mp h12 with hin | hcut
          · exact hin
          · exfalso
            obtain ⟨u, _, heu⟩ := Finset.mem_biUnion.mp (hAcut hcut)
            obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp heu
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (Finset.mem_compl.mp hz) hwS
            · exact (Finset.mem_compl.mp hz) hv
        · exfalso
          exact (Finset.mem_filter.mp (hAout hout)).2 v (Sym2.mem_mk_left v w) hv
      · simp only [hwS, false_and, not_false_eq_true, true_and, false_or]
        refine ⟨fun hA ↦ ?_, fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h.1)⟩
        rcases Finset.mem_union.mp hA with h12 | hout
        · rcases Finset.mem_union.mp h12 with hin | hcut
          · exfalso
            exact hwS ((Finset.mem_filter.mp (hAin hin)).2 w (Sym2.mem_mk_right v w))
          · exact ⟨hcut, Finset.mem_image.mpr ⟨w, Finset.mem_compl.mpr hwS, rfl⟩⟩
        · exfalso
          exact (Finset.mem_filter.mp (hAout hout)).2 v (Sym2.mem_mk_left v w) hv
    have hd_w : Disjoint F₁ F₂ :=
      Disjoint.mono (Finset.filter_subset _ S) (Finset.filter_subset _ Sᶜ) disjoint_compl_right
    have hcard_star : F₂.card = (A_cut ∩ E_star v).card := by
      refine Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_
      · intro w hw
        exact (Finset.mem_filter.mp hw).2
      · intro w₁ hw₁ w₂ _ heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hw₁v⟩
        · rfl
        · exact ((Finset.mem_compl.mp (Finset.mem_filter.mp hw₁).1) (hw₁v ▸ hv)).elim
      · intro e he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp he).2
        exact ⟨w, Finset.mem_filter.mpr ⟨hw, he⟩, rfl⟩
    rw [hns, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd_w, hcard_star]
  rw [integral_binomialRandom_eq_powersetExpAux, hunion_all,
    powersetExpAux_union (Finset.disjoint_union_left.mpr ⟨hdisj_in_out, hdisj_cut_out⟩)]
  have hinner_out : ∀ A₁ ∈ (E_in ∪ E_cut).powerset,
      powersetExpAux E_out (p : ℝ)
          (fun A₂ ↦ ∏ v ∈ S,
            oddInd v (fromEdgeSet ((A₁ ∪ A₂ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))) =
        ∏ v ∈ S, oddInd v (fromEdgeSet (A₁ : Set (Sym2 (Fin n)))) := by
    intro A₁ hA₁
    have hA₁_sub : A₁ ⊆ E_in ∪ E_cut := Finset.mem_powerset.mp hA₁
    have hconst : ∀ A₂ ∈ E_out.powerset,
        (∏ v ∈ S, oddInd v
            (fromEdgeSet ((A₁ ∪ A₂ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))) =
          ∏ v ∈ S, oddInd v (fromEdgeSet (A₁ : Set (Sym2 (Fin n)))) := by
      intro A₂ hA₂
      have hA₂_sub : A₂ ⊆ E_out := Finset.mem_powerset.mp hA₂
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hsplit1 := hdeg_split (A₁ ∩ E_in) (A₁ ∩ E_cut) A₂ Finset.inter_subset_right
        Finset.inter_subset_right hA₂_sub v hv
      have hsplit0 := hdeg_split (A₁ ∩ E_in) (A₁ ∩ E_cut) ∅ Finset.inter_subset_right
        Finset.inter_subset_right (Finset.empty_subset _) v hv
      have hA₁_eq : (A₁ ∩ E_in) ∪ (A₁ ∩ E_cut) = A₁ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ h.1),
          fun hx ↦ (Finset.mem_union.mp (hA₁_sub hx)).elim (fun h ↦ Or.inl ⟨hx, h⟩)
            (fun h ↦ Or.inr ⟨hx, h⟩)⟩
      rw [hA₁_eq] at hsplit1 hsplit0
      rw [Finset.union_empty] at hsplit0
      rw [oddInd_eq_ite, oddInd_eq_ite, hsplit1, hsplit0]
    unfold powersetExpAux
    have hsum_eq :
        ∑ A₂ ∈ E_out.powerset,
            (p : ℝ) ^ A₂.card * (1 - (p : ℝ)) ^ (E_out.card - A₂.card) *
              (∏ v ∈ S, oddInd v
                (fromEdgeSet ((A₁ ∪ A₂ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))) =
          ∑ A₂ ∈ E_out.powerset,
            (p : ℝ) ^ A₂.card * (1 - (p : ℝ)) ^ (E_out.card - A₂.card) *
              (∏ v ∈ S, oddInd v (fromEdgeSet (A₁ : Set (Sym2 (Fin n))))) :=
      Finset.sum_congr rfl fun A₂ hA₂ ↦ by rw [hconst A₂ hA₂]
    dsimp only
    rw [hsum_eq, ← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]
  have hsum1 :
      powersetExpAux (E_in ∪ E_cut) (p : ℝ)
          (fun A₁ ↦ powersetExpAux E_out (p : ℝ)
            (fun A₂ ↦ ∏ v ∈ S,
              oddInd v (fromEdgeSet ((A₁ ∪ A₂ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))))) =
        powersetExpAux E_in (p : ℝ)
          (fun A_in ↦ powersetExpAux E_cut (p : ℝ)
            (fun A_cut ↦ ∏ v ∈ S,
              oddInd v (fromEdgeSet ((A_in ∪ A_cut : Finset (Sym2 (Fin n))) :
                Set (Sym2 (Fin n)))))) := by
    have hstep1 :
        powersetExpAux (E_in ∪ E_cut) (p : ℝ)
            (fun A₁ ↦ powersetExpAux E_out (p : ℝ)
              (fun A₂ ↦ ∏ v ∈ S,
                oddInd v (fromEdgeSet ((A₁ ∪ A₂ : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))))) =
          powersetExpAux (E_in ∪ E_cut) (p : ℝ)
            (fun A₁ ↦ ∏ v ∈ S, oddInd v (fromEdgeSet (A₁ : Set (Sym2 (Fin n))))) := by
      unfold powersetExpAux
      exact Finset.sum_congr rfl fun A₁ hA₁ ↦ by
        dsimp only
        change _ * powersetExpAux E_out (p : ℝ) _ = _
        rw [hinner_out A₁ hA₁]
    rw [hstep1, powersetExpAux_union hdisj_in_cut]
  rw [hsum1]
  let g_in (A_in : Finset (Sym2 (Fin n))) : ℝ :=
    powersetExpAux E_cut (p : ℝ)
      (fun A_cut ↦ ∏ v ∈ S,
        oddInd v (fromEdgeSet ((A_in ∪ A_cut : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))))
  have hg_bound : ∀ A_in ∈ E_in.powerset, |g_in A_in - (1 / 2 : ℝ) ^ S.card| ≤
      (2 : ℝ) ^ S.card * ε := by
    intro A_in hAin
    have hAin_sub : A_in ⊆ E_in := Finset.mem_powerset.mp hAin
    let par (v : Fin n) : ℕ := (S.filter (fun w ↦ s(v, w) ∈ A_in)).card
    let f_star (v : Fin n) (B : Finset (Sym2 (Fin n))) : ℝ :=
      if Odd (par v + B.card) then 1 else 0
    have hcut_eq : g_in A_in =
        powersetExpAux (S.biUnion E_star) (p : ℝ)
          (fun A_cut ↦ ∏ v ∈ S, f_star v (A_cut ∩ E_star v)) := by
      dsimp only [g_in, E_cut]
      unfold powersetExpAux
      refine Finset.sum_congr rfl fun A_cut hAcut ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hsp := hdeg_split A_in A_cut ∅ hAin_sub (Finset.mem_powerset.mp hAcut)
        (Finset.empty_subset _) v hv
      rw [Finset.union_empty] at hsp
      rw [oddInd_eq_ite, hsp]
    rw [hcut_eq, powersetExpAux_biUnion_prod S E_star hstar_disj]
    let δ (v : Fin n) : ℝ :=
      if Odd (par v) then ((1 - 2 * (p : ℝ)) ^ (n - S.card)) / 2
      else -(((1 - 2 * (p : ℝ)) ^ (n - S.card)) / 2)
    have hfactor : ∀ v ∈ S, powersetExpAux (E_star v) (p : ℝ) (f_star v) = 1 / 2 + δ v := by
      intro v hv
      have hc := hstar_card v hv
      have hp_eo := pow_even_odd_sum (E_star v) (p : ℝ)
      unfold powersetExpAux
      by_cases hpar : Odd (par v)
      · have hfilt : ∑ B ∈ (E_star v).powerset,
            (p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ ((E_star v).card - B.card) * f_star v B =
          ∑ B ∈ (E_star v).powerset.filter (fun B ↦ Even B.card),
            (p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ ((E_star v).card - B.card) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          have hiff : Odd (par v + B.card) ↔ Even B.card := by
            rw [Nat.odd_add]
            exact ⟨fun h ↦ h.mp hpar, fun h ↦ ⟨fun _ ↦ h, fun heB ↦ hpar⟩⟩
          by_cases heB : Even B.card
          · simp [f_star, hiff.mpr heB, heB]
          · simp [f_star, mt hiff.mp heB, heB]
        rw [hfilt, hp_eo.1, hc]
        simp [δ, hpar]
        ring
      · have hfilt : ∑ B ∈ (E_star v).powerset,
            (p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ ((E_star v).card - B.card) * f_star v B =
          ∑ B ∈ (E_star v).powerset.filter (fun B ↦ Odd B.card),
            (p : ℝ) ^ B.card * (1 - (p : ℝ)) ^ ((E_star v).card - B.card) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          have hiff : Odd (par v + B.card) ↔ Odd B.card := by
            rw [Nat.odd_add]
            exact ⟨fun h ↦ by by_contra hno; exact hpar (h.mpr (Nat.not_odd_iff_even.mp hno)),
              fun h ↦ ⟨fun hpo ↦ (hpar hpo).elim,
                fun heB ↦ ((Nat.not_even_iff_odd.mpr h) heB).elim⟩⟩
          by_cases hoB : Odd B.card
          · simp [f_star, hiff.mpr hoB, hoB]
          · simp [f_star, mt hiff.mp hoB, hoB]
        rw [hfilt, hp_eo.2, hc]
        simp [δ, hpar]
        ring
    rw [Finset.prod_congr rfl hfactor]
    refine prod_half_add_sub_pow_bound S hε0 hε_half fun v _ ↦ ?_
    dsimp only [δ, ε]
    split_ifs
    · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    · rw [abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have havg : powersetExpAux E_in (p : ℝ) g_in - (1 / 2 : ℝ) ^ S.card =
      ∑ A_in ∈ E_in.powerset,
        (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) *
          (g_in A_in - (1 / 2 : ℝ) ^ S.card) := by
    have h1 := powersetExpAux_const_one E_in (p : ℝ)
    unfold powersetExpAux at h1 ⊢
    simp only [mul_one] at h1
    calc
      (∑ A_in ∈ E_in.powerset,
          (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) * g_in A_in) -
          (1 / 2 : ℝ) ^ S.card
          = (∑ A_in ∈ E_in.powerset,
              (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) * g_in A_in) -
              (∑ A_in ∈ E_in.powerset,
                (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card)) *
                (1 / 2 : ℝ) ^ S.card := by rw [h1, one_mul]
      _ = _ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change |powersetExpAux E_in (p : ℝ) g_in - (1 / 2 : ℝ) ^ S.card| ≤ (2 : ℝ) ^ S.card * ε
  rw [havg]
  calc
    |∑ A_in ∈ E_in.powerset,
        (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) *
          (g_in A_in - (1 / 2 : ℝ) ^ S.card)|
        ≤ ∑ A_in ∈ E_in.powerset,
            |(p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) *
              (g_in A_in - (1 / 2 : ℝ) ^ S.card)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A_in ∈ E_in.powerset,
          (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) *
            |g_in A_in - (1 / 2 : ℝ) ^ S.card| := by
        refine Finset.sum_congr rfl fun A_in _ ↦ ?_
        have hw_nn : 0 ≤ (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) :=
          mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        rw [abs_mul, abs_of_nonneg hw_nn]
    _ ≤ ∑ A_in ∈ E_in.powerset,
          (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) *
            ((2 : ℝ) ^ S.card * ε) := by
        refine Finset.sum_le_sum fun A_in hAin ↦ ?_
        have hw_nn : 0 ≤ (p : ℝ) ^ A_in.card * (1 - (p : ℝ)) ^ (E_in.card - A_in.card) :=
          mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        exact mul_le_mul_of_nonneg_left (hg_bound A_in hAin) hw_nn
    _ = (2 : ℝ) ^ S.card * ε := by
        rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, one_mul]

end JointOddMoments

/-! ### 3. Exponential decay, tuple splitting, and central moment bound -/

section CentralMomentBound

private lemma abs_one_sub_two_mul_pow_le_inv_pow {q b n : ℕ} (hbq : b ≤ q) (hn2q : 2 * q ≤ n)
    (hn2 : 2 ≤ n) (hlog : ((q + 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ)) {p : unitInterval}
    (hp_lo : (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ))
    (hp_hi : (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) :
    |(1 - 2 * (p : ℝ)) ^ (n - b)| ≤ 1 / (n : ℝ) ^ (q + 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have h_abs : |1 - 2 * (p : ℝ)| ≤ 1 - 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
    rw [abs_le]
    constructor <;> linarith
  have h_exp1 : 1 - 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ≤
      Real.exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))]
  have hnb_ge : (n : ℝ) / 2 ≤ ((n - b : ℕ) : ℝ) := by
    have hbn : b ≤ n := by omega
    have h2b : 2 * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * b ≤ n)
    rw [Nat.cast_sub hbn]
    linarith
  have hpow_exp :
      |(1 - 2 * (p : ℝ)) ^ (n - b)| ≤
        Real.exp (-(((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))) := by
    rw [abs_pow]
    calc
      |1 - 2 * (p : ℝ)| ^ (n - b)
          ≤ (Real.exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))) ^ (n - b) :=
        pow_le_pow_left₀ (abs_nonneg _) (h_abs.trans h_exp1) (n - b)
      _ = Real.exp (((n - b : ℕ) : ℝ) * (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))) :=
        (Real.exp_nat_mul _ (n - b)).symm
      _ = Real.exp (-(((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))) := by
        congr 1; ring
  have hexp_arg :
      ((q + 2 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        ((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) := by
    have h1 : (Real.log (n : ℝ)) ^ 2 ≤
        ((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) := by
      have hnn : 0 ≤ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by positivity
      have hm := mul_le_mul_of_nonneg_right hnb_ge hnn
      have hsimp : ((n : ℝ) / 2) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) =
          (Real.log (n : ℝ)) ^ 2 := by field_simp [hn_pos.ne']
      linarith
    have h2 : ((q + 2 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlog hlog_pos.le
    exact h2.trans h1
  have hden : (n : ℝ) ^ (q + 2) ≤
      Real.exp (((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))) := by
    calc
      (n : ℝ) ^ (q + 2) = (Real.exp (Real.log (n : ℝ))) ^ (q + 2) := by rw [Real.exp_log hn_pos]
      _ = Real.exp (((q + 2 : ℕ) : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hexp_arg
  calc
    |(1 - 2 * (p : ℝ)) ^ (n - b)|
        ≤ Real.exp (-(((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))) := hpow_exp
    _ = (Real.exp (((n - b : ℕ) : ℝ) * (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))))⁻¹ :=
        Real.exp_neg _
    _ ≤ ((n : ℝ) ^ (q + 2))⁻¹ := inv_anti₀ (pow_pos hn_pos _) hden
    _ = 1 / (n : ℝ) ^ (q + 2) := (one_div _).symm

private lemma prod_oddInd_image_eq {n q : ℕ} (A : Finset (Fin q)) (f : Fin q → Fin n)
    (H : SimpleGraph (Fin n)) :
    (∏ j ∈ A, oddInd (f j) H) = ∏ u ∈ A.image f, oddInd u H := by
  classical
  by_cases hall : ∀ j ∈ A, oddInd (f j) H = 1
  · rw [Finset.prod_eq_one hall]
    symm
    refine Finset.prod_eq_one fun u hu ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact hall j hj
  · push Not at hall
    obtain ⟨j₀, hj₀, hne1⟩ := hall
    have hj0_zero : oddInd (f j₀) H = 0 :=
      (oddInd_zero_or_one (f j₀) H).resolve_right hne1
    rw [Finset.prod_eq_zero hj₀ hj0_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem f hj₀) hj0_zero

private lemma singleton_tuple_moment_bound {q n : ℕ} (hq1 : 1 ≤ q)
    (p : unitInterval) {f : Fin q → Fin n} {j₀ : Fin q}
    (hj₀ : ∀ j : Fin q, j ≠ j₀ → f j ≠ f j₀) :
    let ν := (1 - (1 - 2 * (p : ℝ)) ^ (n - 1)) / 2
    |∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p)| ≤
      (2 : ℝ) ^ (2 * q + 1) *
        (∑ b ∈ Finset.range (q + 1), |(1 - 2 * (p : ℝ)) ^ (n - b)| / 2) := by
  classical
  intro ν
  set M : ℝ := ∑ b ∈ Finset.range (q + 1), |(1 - 2 * (p : ℝ)) ^ (n - b)| / 2
  have h1m2p : |1 - 2 * (p : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.2.1, p.2.2]
  have hpow1_le : |(1 - 2 * (p : ℝ)) ^ (n - 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h1m2p
  have hpow1_bounds := abs_le.mp hpow1_le
  have hν0 : 0 ≤ ν := by
    dsimp [ν]
    linarith [hpow1_bounds.2]
  have hν1 : ν ≤ 1 := by
    dsimp [ν]
    linarith [hpow1_bounds.1]
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hε₁_le_M : |(1 - 2 * (p : ℝ)) ^ (n - 1)| / 2 ≤ M :=
    Finset.single_le_sum (f := fun b ↦ |(1 - 2 * (p : ℝ)) ^ (n - b)| / 2)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 1 < q + 1))
  let R : Finset (Fin q) := Finset.univ.erase j₀
  have hR_card : R.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hpt : ∀ H : SimpleGraph (Fin n),
      (∏ j : Fin q, (oddInd (f j) H - ν)) =
        ∑ A ∈ R.powerset, (-ν) ^ (R \ A).card *
          ((∏ u ∈ insert (f j₀) (A.image f), oddInd u H) -
            ν * (∏ u ∈ A.image f, oddInd u H)) := fun H ↦ by
    have hsplit : (∏ j : Fin q, (oddInd (f j) H - ν)) =
        (oddInd (f j₀) H - ν) * ∏ j ∈ R, (oddInd (f j) H + (-ν)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ oddInd (f j) H - ν) (Finset.mem_univ j₀)]
      congr 1
    rw [hsplit, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hnotMem : f j₀ ∉ A.image f := by
      intro hmem
      obtain ⟨j, hjA, hfj⟩ := Finset.mem_image.mp hmem
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_powerset.mp hA hjA)).1
      exact hj₀ j hjne hfj
    rw [Finset.prod_const, prod_oddInd_image_eq A f H, Finset.prod_insert hnotMem]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hjoint_close : ∀ (S : Finset (Fin n)), S.card ≤ q →
      |(∫ H : SimpleGraph (Fin n), (∏ u ∈ S, oddInd u H) ∂G(Fin n, p)) - ν ^ S.card| ≤
        2 * (2 : ℝ) ^ S.card * M := by
    intro S hSq
    have h1 := joint_oddInd_moment_approx S p
    set ε₁ : ℝ := |(1 - 2 * (p : ℝ)) ^ (n - 1)| / 2
    have hε₁0 : 0 ≤ ε₁ := by positivity
    have hε₁_half : ε₁ ≤ 1 / 2 := by dsimp [ε₁]; linarith
    have hν_eq : ν = (1 : ℝ) / 2 + (-(1 - 2 * (p : ℝ)) ^ (n - 1) / 2) := by
      dsimp [ν]; ring
    have h2 : |ν ^ S.card - (1 / 2 : ℝ) ^ S.card| ≤ (2 : ℝ) ^ S.card * ε₁ := by
      have hp := prod_half_add_sub_pow_bound (Finset.range S.card)
        (δ := fun _ ↦ -(1 - 2 * (p : ℝ)) ^ (n - 1) / 2) hε₁0 hε₁_half (fun _ _ ↦ by
          dsimp [ε₁]
          rw [neg_div, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
      rw [Finset.prod_const, Finset.card_range, ← hν_eq] at hp
      exact hp
    have hS_le_M : |(1 - 2 * (p : ℝ)) ^ (n - S.card)| / 2 ≤ M :=
      Finset.single_le_sum (f := fun b ↦ |(1 - 2 * (p : ℝ)) ^ (n - b)| / 2)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : S.card < q + 1))
    have htri : |(∫ H : SimpleGraph (Fin n), (∏ u ∈ S, oddInd u H) ∂G(Fin n, p)) - ν ^ S.card| ≤
        |(∫ H : SimpleGraph (Fin n), (∏ u ∈ S, oddInd u H) ∂G(Fin n, p)) - (1 / 2 : ℝ) ^ S.card| +
          |ν ^ S.card - (1 / 2 : ℝ) ^ S.card| := by
      have heq : (∫ H : SimpleGraph (Fin n), (∏ u ∈ S, oddInd u H) ∂G(Fin n, p)) - ν ^ S.card =
          ((∫ H : SimpleGraph (Fin n), (∏ u ∈ S, oddInd u H) ∂G(Fin n, p)) - (1 / 2 : ℝ) ^ S.card) -
            (ν ^ S.card - (1 / 2 : ℝ) ^ S.card) := by ring
      rw [heq]
      exact abs_sub _ _
    have hm1 := mul_le_mul_of_nonneg_left hS_le_M (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.card)
    have hm2 := mul_le_mul_of_nonneg_left hε₁_le_M (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S.card)
    linarith
  have hterm_bound : ∀ A ∈ R.powerset,
      |∫ H : SimpleGraph (Fin n), (-ν) ^ (R \ A).card *
          ((∏ u ∈ insert (f j₀) (A.image f), oddInd u H) -
            ν * (∏ u ∈ A.image f, oddInd u H)) ∂G(Fin n, p)| ≤
        (2 : ℝ) ^ (q + 2) * M := by
    intro A hA
    have hAR : A ⊆ R := Finset.mem_powerset.mp hA
    have hnotMem : f j₀ ∉ A.image f := by
      intro hmem
      obtain ⟨j, hjA, hfj⟩ := Finset.mem_image.mp hmem
      exact hj₀ j (Finset.mem_erase.mp (hAR hjA)).1 hfj
    let S₀ : Finset (Fin n) := A.image f
    let S₁ : Finset (Fin n) := insert (f j₀) S₀
    have hS₀_card : S₀.card ≤ q - 1 :=
      (Finset.card_image_le).trans ((Finset.card_le_card hAR).trans_eq hR_card)
    have hS₁_card_eq : S₁.card = S₀.card + 1 := Finset.card_insert_of_notMem hnotMem
    have hS₁_card : S₁.card ≤ q := by omega
    have hS₀_card_q : S₀.card ≤ q := by omega
    rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, abs_mul]
    have hpow_ν : |(-ν) ^ (R \ A).card| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg hν0]
      exact pow_le_one₀ hν0 hν1
    set E₁ := ∫ H : SimpleGraph (Fin n), (∏ u ∈ S₁, oddInd u H) ∂G(Fin n, p)
    set E₀ := ∫ H : SimpleGraph (Fin n), (∏ u ∈ S₀, oddInd u H) ∂G(Fin n, p)
    have hdiff_tri : |E₁ - ν * E₀| ≤ |E₁ - ν ^ S₁.card| + ν * |E₀ - ν ^ S₀.card| := by
      have hpow_succ : ν ^ S₁.card = ν * ν ^ S₀.card := by rw [hS₁_card_eq, pow_succ']
      have hsplit : E₁ - ν * E₀ = (E₁ - ν ^ S₁.card) - ν * (E₀ - ν ^ S₀.card) := by
        rw [hpow_succ]; ring
      rw [hsplit]
      calc
        |(E₁ - ν ^ S₁.card) - ν * (E₀ - ν ^ S₀.card)|
            ≤ |E₁ - ν ^ S₁.card| + |ν * (E₀ - ν ^ S₀.card)| := abs_sub _ _
        _ = |E₁ - ν ^ S₁.card| + ν * |E₀ - ν ^ S₀.card| := by rw [abs_mul, abs_of_nonneg hν0]
    have hc1 := hjoint_close S₁ hS₁_card
    have hc0 := hjoint_close S₀ hS₀_card_q
    have h2S₁ : (2 : ℝ) ^ S₁.card ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hS₁_card
    have h2S₀ : (2 : ℝ) ^ S₀.card ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hS₀_card_q
    have hc1' : |E₁ - ν ^ S₁.card| ≤ 2 * (2 : ℝ) ^ q * M := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2S₁ (by norm_num : (0 : ℝ) ≤ 2)) hM_nn
      linarith
    have hc0' : ν * |E₀ - ν ^ S₀.card| ≤ 2 * (2 : ℝ) ^ q * M := by
      have hm0 : |E₀ - ν ^ S₀.card| ≤ 2 * (2 : ℝ) ^ q * M := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2S₀ (by norm_num : (0 : ℝ) ≤ 2)) hM_nn
        linarith
      calc
        ν * |E₀ - ν ^ S₀.card| ≤ 1 * (2 * (2 : ℝ) ^ q * M) :=
          mul_le_mul hν1 hm0 (abs_nonneg _) zero_le_one
        _ = 2 * (2 : ℝ) ^ q * M := one_mul _
    have hcomb : |E₁ - ν * E₀| ≤ (2 : ℝ) ^ (q + 2) * M := by
      have h4 : 2 * (2 : ℝ) ^ q * M + 2 * (2 : ℝ) ^ q * M = (2 : ℝ) ^ (q + 2) * M := by
        rw [pow_add]
        ring
      linarith
    calc
      |(-ν) ^ (R \ A).card| * |E₁ - ν * E₀|
          ≤ 1 * ((2 : ℝ) ^ (q + 2) * M) :=
        mul_le_mul hpow_ν hcomb (abs_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ (q + 2) * M := one_mul _
  calc
    |∑ A ∈ R.powerset,
        ∫ H : SimpleGraph (Fin n), (-ν) ^ (R \ A).card *
          ((∏ u ∈ insert (f j₀) (A.image f), oddInd u H) -
            ν * (∏ u ∈ A.image f, oddInd u H)) ∂G(Fin n, p)|
        ≤ ∑ A ∈ R.powerset,
            |∫ H : SimpleGraph (Fin n), (-ν) ^ (R \ A).card *
              ((∏ u ∈ insert (f j₀) (A.image f), oddInd u H) -
                ν * (∏ u ∈ A.image f, oddInd u H)) ∂G(Fin n, p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ R.powerset, (2 : ℝ) ^ (q + 2) * M :=
      Finset.sum_le_sum hterm_bound
    _ = (R.powerset.card : ℝ) * ((2 : ℝ) ^ (q + 2) * M) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (2 * q + 1) * M := by
      rw [Finset.card_powerset, hR_card, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add]
      have hexp : q - 1 + (q + 2) = 2 * q + 1 := by omega
      rw [hexp]

private lemma card_noSingleton_tuples_le {q n : ℕ} (hqn : q / 2 ≤ n) :
    ((Finset.univ : Finset (Fin q → Fin n)).filter
      (fun f ↦ ∀ j₀ : Fin q, ∃ j : Fin q, j ≠ j₀ ∧ f j = f j₀)).card ≤
      n.choose (q / 2) * (q / 2) ^ q := by
  classical
  let I₂ := (Finset.univ : Finset (Fin q → Fin n)).filter
    (fun f ↦ ∀ j₀ : Fin q, ∃ j : Fin q, j ≠ j₀ ∧ f j = f j₀)
  let P := (Finset.univ : Finset (Fin n)).powersetCard (q / 2)
  have hsub : I₂ ⊆ P.biUnion (fun B ↦ Fintype.piFinset (fun _ : Fin q ↦ B)) := by
    intro f hf
    have hf_prop : ∀ j₀ : Fin q, ∃ j : Fin q, j ≠ j₀ ∧ f j = f j₀ :=
      (Finset.mem_filter.mp hf).2
    let img := (Finset.univ : Finset (Fin q)).image f
    have hfib_two :
        ∀ v ∈ img, 2 ≤ ((Finset.univ : Finset (Fin q)).filter (fun j ↦ f j = v)).card := by
      intro v hv
      obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j₁, hjne, hfeq⟩ := hf_prop j₀
      exact Finset.one_lt_card.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq⟩,
        j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hjne⟩
    have himg_card : img.card ≤ q / 2 := by
      have hsum := Finset.card_eq_sum_card_image f Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      have h2m : ∑ _v ∈ img, 2 ≤ ∑ v ∈ img,
          ((Finset.univ : Finset (Fin q)).filter (fun j ↦ f j = v)).card :=
        Finset.sum_le_sum hfib_two
      rw [Finset.sum_const, smul_eq_mul, ← hsum] at h2m
      omega
    have hrem : q / 2 - img.card ≤ ((Finset.univ : Finset (Fin n)) \ img).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨C, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hrem
    let B := img ∪ C
    have hdisj : Disjoint img C :=
      Disjoint.mono_right hC_sub disjoint_sdiff_self_right
    have hB_card : B.card = q / 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hC_card]
      omega
    have hB_mem : B ∈ P :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩
    refine Finset.mem_biUnion.mpr ⟨B, hB_mem, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    exact Finset.mem_union_left C (Finset.mem_image_of_mem f (Finset.mem_univ j))
  calc
    I₂.card ≤ (P.biUnion (fun B ↦ Fintype.piFinset (fun _ : Fin q ↦ B))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ B ∈ P, (Fintype.piFinset (fun _ : Fin q ↦ B)).card := Finset.card_biUnion_le
    _ = ∑ _B ∈ P, (q / 2) ^ q := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hB).2]
    _ = n.choose (q / 2) * (q / 2) ^ q := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

/-- For every even integer `q ≥ 2`, there exist constants `D > 0` and `n₀ : ℕ` such that for all
`n ≥ n₀` and all edge probabilities `p : unitInterval` satisfying
`(log n) ^ 2 / n ≤ p ≤ 1 - (log n) ^ 2 / n`, the expected odd-degree vertex count `μ` in
`G(Fin n, p)` lies in `[n / 2 - 1 / n ^ q, n / 2 + 1 / n ^ q]` and its `q`-th central moment is at
most `D * n ^ (q / 2)`. -/
theorem oddDegreeCount_mean_and_central_moment_bound {q : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q) :
    ∃ (D : ℝ) (n₀ : ℕ), 0 < D ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n → ∀ (p : unitInterval),
        (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ (p : ℝ) →
        (p : ℝ) ≤ 1 - (Real.log (n : ℝ)) ^ 2 / (n : ℝ) →
        let μ := ∫ H : SimpleGraph (Fin n), (oddDegreeCount H : ℝ) ∂G(Fin n, p)
        (n : ℝ) / 2 - 1 / (n : ℝ) ^ q ≤ μ ∧
        μ ≤ (n : ℝ) / 2 + 1 / (n : ℝ) ^ q ∧
        ∫ H : SimpleGraph (Fin n), ((oddDegreeCount H : ℝ) - μ) ^ q ∂G(Fin n, p) ≤
          D * (n : ℝ) ^ ((q : ℝ) / 2) := by
  classical
  let D : ℝ := ((q / 2 : ℕ) : ℝ) ^ q + (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ)
  have hD_pos : 0 < D := by
    have hq_div_pos : 0 < q / 2 := by omega
    have h1 : (0 : ℝ) < ((q / 2 : ℕ) : ℝ) ^ q := pow_pos (Nat.cast_pos.mpr hq_div_pos) q
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) := by positivity
    dsimp [D]
    linarith
  let n₀ : ℕ := max (2 * q) (Nat.ceil (Real.exp ((q + 2 : ℕ) : ℝ)))
  refine ⟨D, n₀, hD_pos, ?_⟩
  intro n hn₀ p hp_lo hp_hi μ
  have hn2q : 2 * q ≤ n := (le_max_left _ _).trans hn₀
  have hn_ceil : Nat.ceil (Real.exp ((q + 2 : ℕ) : ℝ)) ≤ n := (le_max_right _ _).trans hn₀
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hq1 : 1 ≤ q := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : ((q + 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
    have hexp_le : Real.exp ((q + 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_ceil)
    calc
      ((q + 2 : ℕ) : ℝ) = Real.log (Real.exp ((q + 2 : ℕ) : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  have hμ_eq : μ = (n : ℝ) * ((1 - (1 - 2 * (p : ℝ)) ^ (n - 1)) / 2) :=
    integral_oddDegreeCount_binomialRandom hn1 p
  have hε1 : |(1 - 2 * (p : ℝ)) ^ (n - 1)| ≤ 1 / (n : ℝ) ^ (q + 2) :=
    abs_one_sub_two_mul_pow_le_inv_pow hq1 hn2q hn2 hlog hp_lo hp_hi
  have hmean_diff : |μ - (n : ℝ) / 2| ≤ 1 / (n : ℝ) ^ q := by
    have hsub : μ - (n : ℝ) / 2 = -((n : ℝ) * ((1 - 2 * (p : ℝ)) ^ (n - 1) / 2)) := by
      rw [hμ_eq]; ring
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg hn_pos.le, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (n : ℝ) * (|(1 - 2 * (p : ℝ)) ^ (n - 1)| / 2)
          ≤ (n : ℝ) * ((1 / (n : ℝ) ^ (q + 2)) / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            linarith
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ (q + 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
            have hinv_nn : 0 ≤ 1 / (n : ℝ) ^ (q + 2) := by positivity
            linarith
      _ = 1 / (n : ℝ) ^ (q + 1) := by
            rw [pow_succ _ (q + 1)]
            field_simp [hn_pos.ne']
      _ ≤ 1 / (n : ℝ) ^ q := by
            refine one_div_le_one_div_of_le (pow_pos hn_pos q) ?_
            exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega)
  have hμ_lo : (n : ℝ) / 2 - 1 / (n : ℝ) ^ q ≤ μ := by linarith [(abs_le.mp hmean_diff).1]
  have hμ_hi : μ ≤ (n : ℝ) / 2 + 1 / (n : ℝ) ^ q := by linarith [(abs_le.mp hmean_diff).2]
  refine ⟨hμ_lo, hμ_hi, ?_⟩
  set ν : ℝ := (1 - (1 - 2 * (p : ℝ)) ^ (n - 1)) / 2
  have h1m2p : |1 - 2 * (p : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [p.2.1, p.2.2]
  have hpow1_le : |(1 - 2 * (p : ℝ)) ^ (n - 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h1m2p
  have hpow1_bounds := abs_le.mp hpow1_le
  have hν0 : 0 ≤ ν := by
    dsimp [ν]
    linarith [hpow1_bounds.2]
  have hν1 : ν ≤ 1 := by
    dsimp [ν]
    linarith [hpow1_bounds.1]
  have hT_sub : ∀ H : SimpleGraph (Fin n),
      (oddDegreeCount H : ℝ) - μ = ∑ v : Fin n, (oddInd v H - ν) := fun H ↦ by
    have hcnt : (oddDegreeCount H : ℝ) = ∑ v : Fin n, oddInd v H := by
      rw [oddDegreeCount_eq_card_filter H, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [oddInd_eq_ite, H.ncard_neighborSet]
      by_cases hv : Odd (H.degree v) <;> simp [hv]
    rw [hcnt, hμ_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hexpand : ∀ H : SimpleGraph (Fin n),
      ((oddDegreeCount H : ℝ) - μ) ^ q =
        ∑ f : Fin q → Fin n, ∏ j : Fin q, (oddInd (f j) H - ν) := fun H ↦ by
    rw [hT_sub H, Finset.sum_pow', Fintype.piFinset_univ]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  let P_sing (f : Fin q → Fin n) : Prop := ∃ j₀ : Fin q, ∀ j : Fin q, j ≠ j₀ → f j ≠ f j₀
  let I₁ := (Finset.univ : Finset (Fin q → Fin n)).filter P_sing
  let I₂ := (Finset.univ : Finset (Fin q → Fin n)).filter (fun f ↦ ¬ P_sing f)
  have hsplit_tuples :
      ∑ f : Fin q → Fin n,
          ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p) =
        (∑ f ∈ I₁, ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p)) +
          ∑ f ∈ I₂, ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ P_sing _).symm
  rw [hsplit_tuples]
  set M : ℝ := ∑ b ∈ Finset.range (q + 1), |(1 - 2 * (p : ℝ)) ^ (n - b)| / 2
  have hM_bound : M ≤ ((q + 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ (q + 2)) := by
    calc
      M ≤ ∑ _b ∈ Finset.range (q + 1), 1 / (n : ℝ) ^ (q + 2) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hbq : b ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            have heb := abs_one_sub_two_mul_pow_le_inv_pow hbq hn2q hn2 hlog hp_lo hp_hi
            linarith [abs_nonneg ((1 - 2 * (p : ℝ)) ^ (n - b))]
      _ = ((q + 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ (q + 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hI₁_bound :
      ∑ f ∈ I₁, ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p) ≤
        (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) := by
    calc
      ∑ f ∈ I₁, ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p)
          ≤ ∑ f ∈ I₁,
              |∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p)| :=
        Finset.sum_le_sum fun _ _ ↦ le_abs_self _
      _ ≤ ∑ _f ∈ I₁, (2 : ℝ) ^ (2 * q + 1) * M := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hf).2
        exact singleton_tuple_moment_bound hq1 p hj₀
      _ = (I₁.card : ℝ) * ((2 : ℝ) ^ (2 * q + 1) * M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ q) * ((2 : ℝ) ^ (2 * q + 1) * M) := by
        have hcard_le : (I₁.card : ℝ) ≤ (n : ℝ) ^ q := by
          have hc : I₁.card ≤ n ^ q := by
            calc
              I₁.card ≤ (Finset.univ : Finset (Fin q → Fin n)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
              _ = n ^ q := by simp
          exact_mod_cast hc
        exact mul_le_mul_of_nonneg_right hcard_le
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
      _ ≤ ((n : ℝ) ^ q) *
            ((2 : ℝ) ^ (2 * q + 1) * (((q + 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ (q + 2)))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_bound (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) * ((n : ℝ) ^ q / (n : ℝ) ^ (q + 2)) := by
        ring
      _ ≤ (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (pow_pos hn_pos (q + 2))]
        exact pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
      _ = (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) := mul_one _
  have hI₂_eq : I₂ = (Finset.univ : Finset (Fin q → Fin n)).filter
      (fun f ↦ ∀ j₀ : Fin q, ∃ j : Fin q, j ≠ j₀ ∧ f j = f j₀) := by
    ext f
    simp only [I₂, P_sing, Finset.mem_filter, Finset.mem_univ, true_and]
    push Not
    rfl
  have hpt_one : ∀ (f : Fin q → Fin n),
      ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p) ≤ 1 := by
    intro f
    have hprod_le : ∀ H : SimpleGraph (Fin n), ∏ j : Fin q, (oddInd (f j) H - ν) ≤ 1 := fun H ↦ by
      have habs : |∏ j : Fin q, (oddInd (f j) H - ν)| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        rw [abs_le]
        constructor <;> linarith [oddInd_nonneg (f j) H, oddInd_le_one (f j) H]
      exact (le_abs_self _).trans habs
    calc
      ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p)
          ≤ ∫ _H : SimpleGraph (Fin n), (1 : ℝ) ∂G(Fin n, p) :=
        integral_mono Integrable.of_finite (integrable_const 1) hprod_le
      _ = 1 := by simp
  have hI₂_bound :
      ∑ f ∈ I₂, ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p) ≤
        ((q / 2 : ℕ) : ℝ) ^ q * (n : ℝ) ^ (q / 2) := by
    have hcard : I₂.card ≤ n.choose (q / 2) * (q / 2) ^ q := by
      rw [hI₂_eq]
      exact card_noSingleton_tuples_le (by omega)
    have hchoose : n.choose (q / 2) ≤ n ^ (q / 2) := Nat.choose_le_pow n (q / 2)
    have hcard_pow : I₂.card ≤ (q / 2) ^ q * n ^ (q / 2) := by
      calc
        I₂.card ≤ n.choose (q / 2) * (q / 2) ^ q := hcard
        _ ≤ n ^ (q / 2) * (q / 2) ^ q := Nat.mul_le_mul_right _ hchoose
        _ = (q / 2) ^ q * n ^ (q / 2) := Nat.mul_comm _ _
    calc
      ∑ f ∈ I₂, ∫ H : SimpleGraph (Fin n), (∏ j : Fin q, (oddInd (f j) H - ν)) ∂G(Fin n, p)
          ≤ ∑ _f ∈ I₂, (1 : ℝ) := Finset.sum_le_sum fun f _ ↦ hpt_one f
      _ = (I₂.card : ℝ) := by simp
      _ ≤ ((q / 2 : ℕ) : ℝ) ^ q * (n : ℝ) ^ (q / 2) := by exact_mod_cast hcard_pow
  have hrpow_eq : (n : ℝ) ^ ((q : ℝ) / 2) = (n : ℝ) ^ (q / 2 : ℕ) := by
    obtain ⟨m, rfl⟩ := hq_even.exists_two_nsmul
    rw [smul_eq_mul]
    have hdiv_nat : (2 * m) / 2 = m := by omega
    have hdiv_real : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
    rw [hdiv_nat, hdiv_real, Real.rpow_natCast]
  have hn_pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (q / 2 : ℕ) :=
    one_le_pow₀ (by exact_mod_cast hn1)
  rw [hrpow_eq]
  dsimp only [D]
  have h1_mul : (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * q + 1) * ((q + 1 : ℕ) : ℝ) * (n : ℝ) ^ (q / 2 : ℕ) :=
    le_mul_of_one_le_right (by positivity) hn_pow_ge1
  linarith

end CentralMomentBound

end Papers.arxiv_2103_00770
