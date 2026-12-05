module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.RucinskiMoments

/-!
# Ruciński's Theorem, Case 3: Asymptotic Normality for Sparse `a = 0`

Formalizes Case 3 (`p (ψ k) → 0` and `n * p^{d(G₀)} → ∞`) of Ruciński's subgraph-count central
limit theorem under standard Lean axioms, establishing uniform centered-product asymptotics on
`graphGoodTuple`, compounded gluing variance lower bounds, non-paired tuple negligibility via
pulled-back overlap subgraphs `pulledSubgraph`, and convergence in distribution of standardized
`graphSubCount` to `gaussianReal 0 1`.

## Main declarations

* `abs_integral_prod_subEdgeCentered_sub_pow_le`: uniform centered-product expectation bound on
  `graphGoodTuple G₀ n k`.
* `tendstoInDistribution_stdRV_graphSubCount_of_tendsto_zero`: standard normal convergence along
  any subsequence `ψ` with `p (ψ k) → 0` under `n * p^{d(G₀)} → ∞`.

## Source correspondence

* `solutions-systems-draft_06.tex`, `\label{thm:rucinski}`,
  adapted from the sparse-regime Case 3 (`\label{proof: casea=0}`) argument of Section 3.

## Source notes

No source divergences.
-/

public section

namespace Papers.arxiv_2111_03526

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Finset Nat ProbabilityTheory Topology

/-! ### 1. Tuple deletion and uniform centered-product asymptotic -/

section CenteredProductAsymptotic

private lemma exists_erase_minDeg_ge_one {k : ℕ} (R : Fin k → Fin k → Prop)
    (hR_sym : ∀ i j, R i j → R j i) (hmin : ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ R i j)
    (hnot : ¬ ∀ i : Fin k, ∃! j : Fin k, j ≠ i ∧ R i j) :
    ∃ i : Fin k, ∀ u : Fin k, u ≠ i → ∃ v : Fin k, v ≠ i ∧ v ≠ u ∧ R u v := by
  by_cases hleaf : ∃ i : Fin k, (∃! u : Fin k, u ≠ i ∧ R i u) ∧
      ∀ u : Fin k, u ≠ i → R i u →
        ∃ v₁ v₂ : Fin k, v₁ ≠ v₂ ∧ v₁ ≠ u ∧ v₂ ≠ u ∧ R u v₁ ∧ R u v₂
  · obtain ⟨i, ⟨u, ⟨hui, hRiu⟩, huniq⟩, hdeg⟩ := hleaf
    obtain ⟨v₁, v₂, hv12, hv1u, hv2u, hRuv1, hRuv2⟩ := hdeg u hui hRiu
    refine ⟨i, fun w hwi ↦ ?_⟩
    by_cases hwu : w = u
    · subst hwu; by_cases hv1i : v₁ = i
      · exact ⟨v₂, fun h ↦ hv12 (hv1i.trans h.symm), hv2u, hRuv2⟩
      · exact ⟨v₁, hv1i, hv1u, hRuv1⟩
    · obtain ⟨v, hvw, hRwv⟩ := hmin w
      exact ⟨v, fun hvi ↦ hwu (huniq w ⟨hwi, hvi ▸ hR_sym w v hRwv⟩), hvw, hRwv⟩
  · push Not at hnot hleaf; obtain ⟨a, ha_not⟩ := hnot; obtain ⟨b₁, hb1a, hRab1⟩ := hmin a
    obtain ⟨b₂, hb21, hb2a, hRab2⟩ : ∃ b₂ : Fin k, b₂ ≠ b₁ ∧ b₂ ≠ a ∧ R a b₂ := by
      by_contra hno; push Not at hno
      exact ha_not ⟨b₁, ⟨hb1a, hRab1⟩, fun b ⟨hba, hRab⟩ ↦ by_contra fun hne ↦ hno b hne hba hRab⟩
    refine ⟨a, fun w hwa ↦ ?_⟩; by_contra hnone; push Not at hnone
    obtain ⟨u, huw, hRwu, hu_imp⟩ := hleaf w (by
      obtain ⟨v₀, hv0w, hRwv0⟩ := hmin w
      have hv0a : v₀ = a := by_contra fun hne ↦ hnone v₀ hne hv0w hRwv0
      subst hv0a
      exact ⟨v₀, ⟨hwa.symm, hRwv0⟩, fun u ⟨huw, hRwu⟩ ↦ by_contra fun hua ↦ hnone u hua huw hRwu⟩)
    have hua : u = a := by_contra fun hne ↦ hnone u hne huw hRwu
    subst hua; exact hu_imp b₁ b₂ hb21.symm hb1a hb2a hRab1 hRab2

private lemma graphGoodTuple_removeNth_mem_of_not_mem_graphPairedTuple
    {W : Type*} {G₀ : SimpleGraph W} {n t : ℕ}
    {χ : Fin (t + 1) → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hχ : χ ∈ graphNonPairedTuple G₀ n (t + 1)) :
    ∃ i : Fin (t + 1), (fun a ↦ χ (i.succAbove a)) ∈ graphGoodTuple G₀ n t := by
  obtain ⟨hgood, hnp⟩ := mem_graphNonPairedTuple.mp hχ
  rw [mem_graphGoodTuple] at hgood; rw [mem_graphPairedTuple] at hnp
  obtain ⟨i, hi⟩ := exists_erase_minDeg_ge_one
    (fun i j ↦ ¬ Disjoint (subEdgeFinset (χ i)) (subEdgeFinset (χ j)))
    (fun _ _ h hdj ↦ h hdj.symm) hgood.2 fun h ↦ hnp ⟨hgood.1, h⟩
  refine ⟨i, mem_graphGoodTuple.mpr ⟨fun a ↦ hgood.1 (i.succAbove a), fun a ↦ ?_⟩⟩
  obtain ⟨v, hvi, hva, hnd⟩ := hi (i.succAbove a) (i.succAbove_ne a)
  obtain ⟨b', hb'⟩ := (Fin.eq_self_or_eq_succAbove i v).resolve_left hvi
  exact ⟨b', fun heq ↦ hva (hb'.trans (congrArg i.succAbove heq)), hb' ▸ hnd⟩

private lemma card_biUnion_add_one_le_sum_of_not_disjoint {ι : Type*}
    (s : Finset ι) (f : ι → Finset ℤ) {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hnd : ¬ Disjoint (f a) (f b)) : #(s.biUnion f) + 1 ≤ ∑ i ∈ s, #(f i) := by
  classical
  let s' := (s.erase a).erase b
  have h1 : #(s.biUnion f) ≤ #(f a ∪ f b) + #(s'.biUnion f) :=
    (Finset.card_le_card (fun z hz ↦ by
      obtain ⟨i, his, hzi⟩ := Finset.mem_biUnion.mp hz
      by_cases hia : i = a; · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hia ▸ hzi))
      · by_cases hib : i = b; · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hib ▸ hzi))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_erase.mpr ⟨hib, Finset.mem_erase.mpr ⟨hia, his⟩⟩, hzi⟩) :
      s.biUnion f ⊆ (f a ∪ f b) ∪ s'.biUnion f)).trans (Finset.card_union_le _ _)
  have hinter : 1 ≤ #(f a ∩ f b) := Nat.one_le_iff_ne_zero.mpr
    (Finset.card_ne_zero.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd))
  have hc := Finset.card_union_add_card_inter (f a) (f b)
  have h3 : #(s'.biUnion f) ≤ ∑ i ∈ s', #(f i) := Finset.card_biUnion_le
  have hsum : ∑ i ∈ s, #(f i) = #(f a) + #(f b) + ∑ i ∈ s', #(f i) := by
    rw [← Finset.add_sum_erase s (fun i ↦ #(f i)) ha, ← Finset.add_sum_erase (s.erase a)
      (fun i ↦ #(f i)) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)]
    ring
  omega

private lemma card_biUnion_add_one_le_card_biUnion_add_sum {k : ℕ} (V : Fin k → Finset ℤ)
    (hgood : ∀ i : Fin k, ∃ j : Fin k, j ≠ i ∧ ¬ Disjoint (V i) (V j))
    {I : Finset (Fin k)} (hI : I ≠ Finset.univ) :
    #(Finset.univ.biUnion V) + 1 ≤ #(I.biUnion V) + ∑ j ∈ Iᶜ, #(V j) := by
  classical
  have hIc : Iᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ hI <| by
    ext i; have hni : i ∉ Iᶜ := h0 ▸ Finset.notMem_empty i; simp_all
  have huniv_sub : Finset.univ.biUnion V ⊆ I.biUnion V ∪ Iᶜ.biUnion V := fun z hz ↦ by
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    exact (Classical.em (i ∈ I)).elim
      (fun hi ↦ Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hzi⟩))
      (fun hi ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_compl.mpr hi, hzi⟩))
  by_cases hcross : ∃ j₀ ∈ Iᶜ, ∃ i₀ ∈ I, ¬ Disjoint (V j₀) (V i₀)
  · obtain ⟨j₀, hj₀, i₀, hi₀, hnd⟩ := hcross; obtain ⟨z, hzj, hzi⟩ := Finset.not_disjoint_iff.mp hnd
    have hinter : 1 ≤ #(I.biUnion V ∩ Iᶜ.biUnion V) := Nat.one_le_iff_ne_zero.mpr
      (Finset.card_ne_zero.mpr (Finset.not_disjoint_iff_nonempty_inter.mp
        (Finset.not_disjoint_iff.mpr ⟨z, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hzi⟩,
          Finset.mem_biUnion.mpr ⟨j₀, hj₀, hzj⟩⟩)))
    have hc_u := Finset.card_union_add_card_inter (I.biUnion V) (Iᶜ.biUnion V)
    have hle1 := Finset.card_le_card huniv_sub
    have hle2 : #(Iᶜ.biUnion V) ≤ ∑ j ∈ Iᶜ, #(V j) := Finset.card_biUnion_le; omega
  · push Not at hcross; obtain ⟨j₀, hj₀⟩ := hIc; obtain ⟨j₁, hjne, hjnd⟩ := hgood j₀
    have hj₁ : j₁ ∈ Iᶜ := Finset.mem_compl.mpr fun hj1I ↦ absurd (hcross j₀ hj₀ j₁ hj1I) hjnd
    have h1 := card_biUnion_add_one_le_sum_of_not_disjoint Iᶜ V hj₀ hj₁ hjne.symm hjnd
    have h2 := (Finset.card_le_card huniv_sub).trans (Finset.card_union_le _ _); omega

/-- Uniform centered-product asymptotic on `graphGoodTuple G₀ n k`: the expectation of
`∏ i, subEdgeCentered p (subEdgeInt (χ i))` differs from `p ^ #⋃ i, subEdgeInt (χ i)` by at
most `2 ^ k * p * p ^ #⋃ i, subEdgeInt (χ i)`. -/
theorem abs_integral_prod_subEdgeCentered_sub_pow_le
    {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ} (p : unitInterval)
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : χ ∈ graphGoodTuple G₀ n k) :
    |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p -
        (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i))| ≤
      (2 : ℝ) ^ k * (p : ℝ) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i)) := by
  classical
  have hχ_mem := mem_graphGoodTuple.mp hχ
  have hsub_n (i : Fin k) : (subEdgeInt (χ i) : Set ℤ) ⊆ (intInterval (edgeCard n) : Set ℤ) :=
    subEdgeInt_subset_intInterval (χ i)
  have hexp (S : Set ℤ) : (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) =
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Iᶜ, (-(p : ℝ) ^ #(subEdgeInt (χ j)))) *
          ∏ i ∈ I, subsetIndicator (subEdgeInt (χ i)) S := by
    rw [show (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) = ∏ i : Fin k,
        (subsetIndicator (subEdgeInt (χ i)) S + (-(p : ℝ) ^ #(subEdgeInt (χ i)))) from
      Finset.prod_congr rfl fun i _ ↦ by rw [subEdgeCentered_def, sub_eq_add_neg], Finset.prod_add]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, mul_comm]
  have hint_eq :
      ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p =
        ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ j ∈ Iᶜ, (-(p : ℝ) ^ #(subEdgeInt (χ j)))) *
            (p : ℝ) ^ #(I.biUnion fun i ↦ subEdgeInt (χ i)) := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun I _ ↦ Integrable.const_mul (Integrable.of_bound
      ((Finset.measurable_prod I fun i _ ↦
        measurable_subsetIndicator (subEdgeInt (χ i))).aestronglyMeasurable) 1
      (ae_of_all _ fun S ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          rw [abs_of_nonneg (subsetIndicator_nonneg _ _)]; exact subsetIndicator_le_one _ _)) _]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [integral_const_mul, integral_prod_subsetIndicator p I fun i _ ↦ hsub_n i]
  let U := Finset.univ.biUnion fun i : Fin k ↦ subEdgeInt (χ i)
  rw [hint_eq, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.rfl)),
    show (∏ j ∈ (Finset.univ : Finset (Fin k))ᶜ, (-(p : ℝ) ^ #(subEdgeInt (χ j)))) *
      (p : ℝ) ^ #((Finset.univ : Finset (Fin k)).biUnion fun i ↦ subEdgeInt (χ i)) =
      (p : ℝ) ^ #U by rw [Finset.compl_univ, Finset.prod_empty, one_mul], add_sub_cancel_left]
  have hgood_int : ∀ i : Fin k, ∃ j : Fin k,
      j ≠ i ∧ ¬ Disjoint (subEdgeInt (χ i)) (subEdgeInt (χ j)) := fun i ↦ by
    obtain ⟨j, hji, hnd⟩ := hχ_mem.2 i
    exact ⟨j, hji, fun hdj ↦ hnd (disjoint_subEdgeInt_iff.mp hdj)⟩
  have hterm_le : ∀ I ∈ (Finset.univ : Finset (Fin k)).powerset.erase Finset.univ,
      |(∏ j ∈ Iᶜ, (-(p : ℝ) ^ #(subEdgeInt (χ j)))) *
        (p : ℝ) ^ #(I.biUnion fun i ↦ subEdgeInt (χ i))| ≤ (p : ℝ) * (p : ℝ) ^ #U :=
    fun I hI ↦ by
      rw [abs_mul, Finset.abs_prod, abs_of_nonneg (pow_nonneg p.2.1 _),
        show (∏ j ∈ Iᶜ, |-(p : ℝ) ^ #(subEdgeInt (χ j))|) =
            (p : ℝ) ^ (∑ j ∈ Iᶜ, #(subEdgeInt (χ j))) by
          rw [show (∏ j ∈ Iᶜ, |-(p : ℝ) ^ #(subEdgeInt (χ j))|) =
              ∏ j ∈ Iᶜ, (p : ℝ) ^ #(subEdgeInt (χ j)) from Finset.prod_congr rfl fun j _ ↦ by
                rw [abs_neg, abs_of_nonneg (pow_nonneg p.2.1 _)], Finset.prod_pow_eq_pow_sum],
        ← pow_add, ← pow_succ']
      have hexp_ge := card_biUnion_add_one_le_card_biUnion_add_sum (fun i ↦ subEdgeInt (χ i))
        hgood_int (Finset.mem_erase.mp hI).1
      exact pow_le_pow_of_le_one p.2.1 p.2.2 (by dsimp [U]; omega)
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_sum hterm_le).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg p.2.1 (pow_nonneg p.2.1 _))
  exact_mod_cast (Finset.card_erase_le.trans_eq
    (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]))

private lemma integral_prod_subEdgeCentered_bounds_of_le
    {W : Type*} {G₀ : SimpleGraph W} {n k : ℕ} {p : unitInterval}
    (hp : (2 : ℝ) ^ k * (p : ℝ) ≤ 1 / 2)
    {χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph} (hχ : χ ∈ graphGoodTuple G₀ n k) :
    (1 / 2 : ℝ) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i)) ≤
        ∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p ∧
      |∫ S, (∏ i : Fin k, subEdgeCentered p (subEdgeInt (χ i)) S) ∂randIntSet (edgeCard n) p| ≤
        (3 / 2 : ℝ) * (p : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i)) := by
  have habs := abs_integral_prod_subEdgeCentered_sub_pow_le p hχ
  have herr := mul_le_mul_of_nonneg_right hp
    (pow_nonneg p.2.1 #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i)))
  rw [abs_le] at habs
  exact ⟨by linarith [habs.1], abs_le.mpr ⟨by linarith [habs.1], by linarith [habs.2]⟩⟩

end CenteredProductAsymptotic

/-! ### 2. Variance lower bound and threshold propagation -/

section VarianceLowerBound

private lemma variance_graphSubCount_ge_pair_glue_lb
    {W : Type*} [Fintype W] (G₀ : SimpleGraph W)
    (K : G₀.Subgraph) (hK : K.edgeSet.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : unitInterval,
      c * (n : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) *
        (p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ)) ≤
        Var[graphSubCount n G₀; randIntSet (edgeCard n) p] := by
  classical
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_pair_glue G₀ K
  have hKe_pos : 1 ≤ Nat.card K.edgeSet := by
    have : Nonempty K.edgeSet := hK.to_subtype
    exact Nat.card_pos
  refine ⟨c, hc0, N₀, fun n hn p ↦ ?_⟩
  let S₂ := (Fintype.piFinset fun _ : Fin 2 ↦ copySubgraphs n G₀).filter fun y ↦
    Nat.card K.edgeSet ≤ #(subEdgeFinset (y 0) ∩ subEdgeFinset (y 1)) ∧
      #(subVertFinset (y 0) ∪ subVertFinset (y 1)) = 2 * Fintype.card W - Nat.card K.verts
  have hS₂_sub : S₂ ⊆ graphGoodTuple G₀ n 2 := fun y hy ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
    have hnd : ¬ Disjoint (subEdgeFinset (y 0)) (subEdgeFinset (y 1)) := by
      rw [Finset.not_disjoint_iff_nonempty_inter, ← Finset.card_pos]
      omega
    refine mem_graphGoodTuple.mpr ⟨hy.1, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨1, by decide, hnd⟩
    · exact ⟨0, by decide, fun h ↦ hnd h.symm⟩
  have hcov_lb : ∀ y ∈ S₂,
      (p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ)) ≤
        pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1)) := fun y hy ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
    have h0 := card_subEdgeFinset (hy.1 0)
    have h1 := card_subEdgeFinset (hy.1 1)
    have hcu := Finset.card_union_add_card_inter (subEdgeFinset (y 0)) (subEdgeFinset (y 1))
    have hu_le : #(subEdgeInt (y 0) ∪ subEdgeInt (y 1)) ≤
        2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet := by
      rw [card_union_subEdgeInt]
      have hinter := hy.2.1
      omega
    have hi_ge : 1 ≤ #(subEdgeInt (y 0) ∩ subEdgeInt (y 1)) := by
      rw [card_inter_subEdgeInt]
      omega
    rw [pairCov_eq_pow_mul_one_sub]
    have hp_inter : (p : ℝ) ^ #(subEdgeInt (y 0) ∩ subEdgeInt (y 1)) ≤ (p : ℝ) := by
      simpa only [pow_one] using pow_le_pow_of_le_one p.2.1 p.2.2 hi_ge
    exact mul_le_mul (pow_le_pow_of_le_one p.2.1 p.2.2 hu_le) (sub_le_sub_left hp_inter 1)
      (sub_nonneg.mpr p.2.2) (pow_nonneg p.2.1 _)
  have hS₂_card := hN₀ n hn
  have hnn : 0 ≤ (p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ)) :=
    mul_nonneg (pow_nonneg p.2.1 _) (sub_nonneg.mpr p.2.2)
  calc c * (n : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) *
        (p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ))
      = (c * (n : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts)) *
          ((p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ))) := by ring
    _ ≤ (#S₂ : ℝ) *
          ((p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ))) :=
        mul_le_mul_of_nonneg_right hS₂_card hnn
    _ = ∑ _y ∈ S₂, (p : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) * (1 - (p : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ S₂, pairCov p (subEdgeInt (y 0)) (subEdgeInt (y 1)) :=
        Finset.sum_le_sum hcov_lb
    _ ≤ Var[graphSubCount n G₀; randIntSet (edgeCard n) p] :=
        sum_le_variance_graphSubCount p hS₂_sub

private lemma tendsto_pow_card_verts_mul_pow_card_edgeSet
    {W : Type*} [Finite W] {G₀ : SimpleGraph W} {p : ℕ → unitInterval}
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀) atTop atTop)
    {K : G₀.Subgraph} (hK : K.edgeSet.Nonempty) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ Nat.card K.verts * (p n : ℝ) ^ Nat.card K.edgeSet)
      atTop atTop := by
  have ⟨e₀, he₀⟩ := hK
  have hKv_ne : K.verts.Nonempty := by
    induction e₀ using Sym2.ind with | _ u v =>
    exact ⟨u, K.edge_vert he₀⟩
  have hG_ne : G₀.edgeSet.Nonempty := ⟨e₀, K.edgeSet_subset he₀⟩
  have hd_pos : 0 < subgraphDensity G₀ := subgraphDensity_pos_iff.mpr hG_ne
  have hv_pos : 0 < Nat.card K.verts := by
    have : Nonempty K.verts := hKv_ne.to_subtype
    exact Nat.card_pos
  have he_pos : 0 < Nat.card K.edgeSet := by
    have : Nonempty K.edgeSet := ⟨⟨e₀, he₀⟩⟩
    exact Nat.card_pos
  have hdiv : (Nat.card K.edgeSet : ℝ) / (Nat.card K.verts : ℝ) ≤ subgraphDensity G₀ :=
    div_le_subgraphDensity K hKv_ne
  have hexp_le : (Nat.card K.edgeSet : ℝ) ≤ subgraphDensity G₀ * (Nat.card K.verts : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hv_pos)).mp hdiv
  have hle : ∀ n : ℕ, ((n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀) ^ Nat.card K.verts ≤
      (n : ℝ) ^ Nat.card K.verts * (p n : ℝ) ^ Nat.card K.edgeSet := fun n ↦ by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg n) _)
    rcases eq_or_lt_of_le (p n).2.1 with hp0 | hp_pos
    · rw [← hp0, Real.zero_rpow hd_pos.ne', zero_pow hv_pos.ne', zero_pow he_pos.ne']
    · rw [← Real.rpow_natCast ((p n : ℝ) ^ subgraphDensity G₀) (Nat.card K.verts),
        ← Real.rpow_mul (p n).2.1, ← Real.rpow_natCast (p n : ℝ) (Nat.card K.edgeSet)]
      exact Real.rpow_le_rpow_of_exponent_ge hp_pos (p n).2.2 hexp_le
  exact tendsto_atTop_mono hle ((Filter.tendsto_pow_atTop hv_pos.ne').comp hdens)

private lemma tendsto_variance_graphSubCount_atTop_of_tendsto_zero
    {W : Type*} [Finite W] [Nonempty W] {G₀ : SimpleGraph W}
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {p : ℕ → unitInterval}
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0))
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀) atTop atTop) :
    Tendsto (fun k ↦ Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
      atTop atTop := by
  let _ : Fintype W := Fintype.ofFinite W
  let K₀ : G₀.Subgraph := ⊤
  have hK₀ : K₀.edgeSet.Nonempty := by
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨u, hwu⟩ := hno w
    exact ⟨s(w, u), by simp [K₀, hwu]⟩
  have hKv : Nat.card K₀.verts = Fintype.card W := by
    rw [Subgraph.verts_top]
    exact (Nat.card_congr (Equiv.Set.univ W)).trans Nat.card_eq_fintype_card
  have hKe : Nat.card K₀.edgeSet = Nat.card G₀.edgeSet := by
    rw [Subgraph.edgeSet_top]
  obtain ⟨c, hc0, N₀, hN₀⟩ := variance_graphSubCount_ge_pair_glue_lb G₀ K₀ hK₀
  have htend_top : Tendsto (fun k ↦
      (ψ k : ℝ) ^ Fintype.card W * (p (ψ k) : ℝ) ^ Nat.card G₀.edgeSet) atTop atTop := by
    simpa [hKv, hKe, Function.comp_def] using
      (tendsto_pow_card_verts_mul_pow_card_edgeSet hdens hK₀).comp hψ.tendsto_atTop
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (half_pos hc0) htend_top)
  filter_upwards [hp0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hψ.tendsto_atTop.eventually_ge_atTop N₀] with k hpk hNk
  have hlb := hN₀ (ψ k) hNk (p (ψ k))
  rw [hKv, hKe, show 2 * Fintype.card W - Fintype.card W = Fintype.card W by omega,
    show 2 * Nat.card G₀.edgeSet - Nat.card G₀.edgeSet = Nat.card G₀.edgeSet by omega] at hlb
  have hnn := mul_nonneg (mul_nonneg hc0.le (pow_nonneg (Nat.cast_nonneg (ψ k)) (Fintype.card W)))
    (pow_nonneg (p (ψ k)).2.1 (Nat.card G₀.edgeSet))
  linarith [mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (p (ψ k) : ℝ) by linarith) hnn]

end VarianceLowerBound

/-! ### 3. Non-paired deletion bound via pulled-back overlap subgraphs -/

section NonPairedDeletionBound

private noncomputable def graphTupleUnion {n k : ℕ}
    (χ : Fin k → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finset ((⊤ : SimpleGraph (Fin n)).edgeSet) :=
  Finset.univ.biUnion fun i ↦ subEdgeFinset (χ i)

private lemma graphTupleUnion_insertNth {n t : ℕ} (i : Fin (t + 1))
    (H : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (υ : Fin t → (⊤ : SimpleGraph (Fin n)).Subgraph) :
    graphTupleUnion (i.insertNth H υ) = graphTupleUnion υ ∪ subEdgeFinset H := by
  ext e
  simp only [graphTupleUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ ↦ (Fin.eq_self_or_eq_succAbove i a).elim
      (fun h ↦ Or.inr (by simpa [h] using ha)) fun ⟨b, hb⟩ ↦ Or.inl ⟨b, by simpa [hb] using ha⟩,
    fun h ↦ h.elim (fun ⟨b, hb⟩ ↦ ⟨i.succAbove b, by simpa using hb⟩)
      fun hH ↦ ⟨i, by simpa using hH⟩⟩

private lemma card_graphTupleUnion_le {W : Type*} {G₀ : SimpleGraph W} {n t : ℕ}
    {υ : Fin t → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hυ : ∀ a : Fin t, υ a ∈ copySubgraphs n G₀) :
    #(graphTupleUnion υ) ≤ t * Nat.card G₀.edgeSet :=
  Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun a _ ↦
    (card_subEdgeFinset (hυ a)).le).trans_eq (by simp)

private noncomputable def nonemptyEdgeSubgraphs {W : Type*} [Finite W] (G₀ : SimpleGraph W) :
    Finset G₀.Subgraph :=
  @Finset.filter _ (fun K : G₀.Subgraph ↦ K.edgeSet.Nonempty) (Classical.decPred _)
    (@Finset.univ _ (Fintype.ofFinite _))

private lemma mem_nonemptyEdgeSubgraphs {W : Type*} [Finite W] {G₀ : SimpleGraph W}
    {K : G₀.Subgraph} : K ∈ nonemptyEdgeSubgraphs G₀ ↔ K.edgeSet.Nonempty := by
  classical
  rw [nonemptyEdgeSubgraphs, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

private noncomputable def graphCase3ErrFactor {W : Type*} [Fintype W] (G₀ : SimpleGraph W)
    (p : unitInterval) (n t : ℕ) : ℝ :=
  ((t + 1 : ℝ) * ((2 * t * Nat.card G₀.edgeSet : ℕ) : ℝ) ^ Fintype.card W) *
    ∑ K_sub ∈ nonemptyEdgeSubgraphs G₀,
      (n : ℝ) ^ (Fintype.card W - Nat.card K_sub.verts) *
        (p : ℝ) ^ (Nat.card G₀.edgeSet - Nat.card K_sub.edgeSet)

private lemma graphCase3ErrFactor_nonneg {W : Type*} [Fintype W] (G₀ : SimpleGraph W)
    (p : unitInterval) (n t : ℕ) : 0 ≤ graphCase3ErrFactor G₀ p n t :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg p.2.1 _))

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_rfl]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ ↦ hf a]

private lemma sum_le_sum_of_maps_inj {α β : Type*} (s : Finset α) (t : Finset β)
    (fn : α → β) (f : α → ℝ) (g : β → ℝ)
    (hmaps : Set.MapsTo fn s t) (hinj : Set.InjOn fn s)
    (hle : ∀ a ∈ s, f a ≤ g (fn a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  exact (Finset.sum_le_sum hle).trans_eq (Finset.sum_image hinj).symm |>.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun a ha ↦ hmaps ha)
      fun b hb _ ↦ hg b hb)

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) (f : α → ℕ → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_graphNonPairedTuple_pow_le {W : Type*} [Fintype W] [Nonempty W]
    {G₀ : SimpleGraph W} (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    (p : unitInterval) (n t : ℕ) (ht : 2 ≤ t) :
    (∑ χ ∈ graphNonPairedTuple G₀ n (t + 1), (p : ℝ) ^ #(graphTupleUnion χ)) ≤
      (∑ υ ∈ graphGoodTuple G₀ n t, (p : ℝ) ^ #(graphTupleUnion υ)) *
        graphCase3ErrFactor G₀ p n t := by
  classical
  let sdiff := graphNonPairedTuple G₀ n (t + 1)
  let drop (i : Fin (t + 1)) (χ : Fin (t + 1) → (⊤ : SimpleGraph (Fin n)).Subgraph)
      (a : Fin t) := χ (i.succAbove a)
  have hsdiff_sub : sdiff ⊆ Finset.univ.biUnion fun i : Fin (t + 1) ↦
      sdiff.filter fun χ ↦ drop i χ ∈ graphGoodTuple G₀ n t := fun χ hχ ↦ by
    obtain ⟨i, hi⟩ := graphGoodTuple_removeNth_mem_of_not_mem_graphPairedTuple hχ
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hχ, hi⟩⟩
  let errSum : ℝ := ∑ K_sub ∈ nonemptyEdgeSubgraphs G₀,
    (n : ℝ) ^ (Fintype.card W - Nat.card K_sub.verts) *
      (p : ℝ) ^ (Nat.card G₀.edgeSet - Nat.card K_sub.edgeSet)
  have hge0 : 1 ≤ Nat.card G₀.edgeSet := one_le_card_edgeSet_of_no_isolated hno
  have hfiber_i (i : Fin (t + 1)) :
      (∑ χ ∈ sdiff.filter (fun χ ↦ drop i χ ∈ graphGoodTuple G₀ n t),
          (p : ℝ) ^ #(graphTupleUnion χ)) ≤
        (∑ υ ∈ graphGoodTuple G₀ n t, (p : ℝ) ^ #(graphTupleUnion υ)) *
          (((2 * t * Nat.card G₀.edgeSet : ℕ) : ℝ) ^ Fintype.card W * errSum) := by
    let Fi := sdiff.filter fun χ ↦ drop i χ ∈ graphGoodTuple G₀ n t
    rw [(Finset.sum_fiberwise_of_maps_to (fun χ hχ ↦ (Finset.mem_filter.mp hχ).2) _).symm,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun υ hυ ↦ ?_
    let Z := graphTupleUnion υ
    let candH := (copySubgraphs n G₀).filter fun H ↦ ¬ Disjoint (subEdgeFinset H) Z
    have hrec_eq (χ : Fin (t + 1) → (⊤ : SimpleGraph (Fin n)).Subgraph) (h : drop i χ = υ) :
        χ = i.insertNth (χ i) υ := Fin.eq_insertNth_iff.mpr ⟨rfl, h⟩
    have hstep1 : (∑ χ ∈ Fi.filter (fun χ ↦ drop i χ = υ), (p : ℝ) ^ #(graphTupleUnion χ)) ≤
        ∑ H ∈ candH, (p : ℝ) ^ #(Z ∪ subEdgeFinset H) :=
      sum_le_sum_of_maps_inj _ candH (fun χ ↦ χ i) _ _
        (fun χ hχ ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at hχ ⊢
          have hg := mem_graphGoodTuple.mp
            (mem_graphNonPairedTuple.mp (Finset.mem_filter.mp hχ.1).1).1
          refine ⟨hg.1 i, fun hdj ↦ ?_⟩
          obtain ⟨j, hji, hnd⟩ := hg.2 i
          obtain ⟨b', rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left hji
          rw [show χ (i.succAbove b') = υ b' from congrFun hχ.2 b'] at hnd
          exact hnd (hdj.mono_right (Finset.subset_biUnion_of_mem
            (fun b' ↦ subEdgeFinset (υ b')) (Finset.mem_univ b'))))
        (fun χ₁ h₁ χ₂ h₂ heq ↦ by
          rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
          have heq' : χ₁ i = χ₂ i := heq
          rw [hrec_eq χ₁ h₁.2, hrec_eq χ₂ h₂.2, heq'])
        (fun χ hχ ↦ by
          rw [hrec_eq χ (Finset.mem_filter.mp hχ).2, graphTupleUnion_insertNth,
            Fin.insertNth_apply_same])
        fun _ _ ↦ pow_nonneg p.2.1 _
    let pullOf (H : (⊤ : SimpleGraph (Fin n)).Subgraph) : G₀.Subgraph :=
      if hH : H ∈ copySubgraphs n G₀ then pulledSubgraph Z H hH else ⊥
    have hpull_maps : Set.MapsTo pullOf candH (nonemptyEdgeSubgraphs G₀) := fun H hH ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hH
      rw [Finset.mem_coe, mem_nonemptyEdgeSubgraphs]
      dsimp only [pullOf]
      rw [dite_eq_left hH.1]
      have hpos : 0 < Nat.card (pulledSubgraph Z H hH.1).edgeSet := by
        rw [card_edgeSet_pulledSubgraph Z hH.1, Finset.card_pos]
        exact Finset.not_disjoint_iff_nonempty_inter.mp hH.2
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      simp [hem] at hpos
    have hZ_le : #Z ≤ t * Nat.card G₀.edgeSet :=
      card_graphTupleUnion_le (mem_graphGoodTuple.mp hυ).1
    have hstep2 : (∑ H ∈ candH, (p : ℝ) ^ #(Z ∪ subEdgeFinset H)) ≤
        (p : ℝ) ^ #Z * (((2 * t * Nat.card G₀.edgeSet : ℕ) : ℝ) ^ Fintype.card W * errSum) := by
      rw [← Finset.sum_fiberwise_of_maps_to hpull_maps (fun H ↦ (p : ℝ) ^ #(Z ∪ subEdgeFinset H)),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun K_sub _ ↦ ?_
      let candHK := candH.filter fun H ↦ pullOf H = K_sub
      have hterm_eq : ∀ H ∈ candHK,
          (p : ℝ) ^ #(Z ∪ subEdgeFinset H) =
            (p : ℝ) ^ #Z * (p : ℝ) ^ (Nat.card G₀.edgeSet - Nat.card K_sub.edgeSet) :=
        fun H hH ↦ by
          have hH' := Finset.mem_filter.mp hH
          have hHc := (Finset.mem_filter.mp hH'.1).1
          have hpull : pulledSubgraph Z H hHc = K_sub := by
            have := hH'.2
            dsimp only [pullOf] at this
            rwa [dite_eq_left hHc] at this
          have hcu := Finset.card_union_add_card_inter Z (subEdgeFinset H)
          have hinter : #(Z ∩ subEdgeFinset H) = Nat.card K_sub.edgeSet := by
            rw [Finset.inter_comm, ← card_edgeSet_pulledSubgraph Z hHc, hpull]
          have hsub_e := card_subEdgeFinset hHc
          have hKe_le : Nat.card K_sub.edgeSet ≤ Nat.card G₀.edgeSet :=
            Nat.card_mono (Set.toFinite G₀.edgeSet) K_sub.edgeSet_subset
          rw [show #(Z ∪ subEdgeFinset H) = #Z + (Nat.card G₀.edgeSet - Nat.card K_sub.edgeSet)
            by omega, pow_add]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc (#candHK : ℝ), mul_comm (#candHK : ℝ) ((p : ℝ) ^ #Z), mul_assoc,
        ← mul_assoc (((2 * t * Nat.card G₀.edgeSet : ℕ) : ℝ) ^ Fintype.card W)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 _))
        (pow_nonneg p.2.1 _)
      have hcard_le : #candHK ≤ (2 * t * Nat.card G₀.edgeSet) ^ Fintype.card W *
          n ^ (Fintype.card W - Nat.card K_sub.verts) := by
        have hsub : candHK ⊆ @Finset.filter _ (fun H ↦
            ∃ hH : H ∈ copySubgraphs n G₀, pulledSubgraph Z H hH = K_sub)
            (Classical.decPred _) (copySubgraphs n G₀) := fun H hH ↦ by
          have hH' := Finset.mem_filter.mp hH
          have hHc := (Finset.mem_filter.mp hH'.1).1
          have hpull : pulledSubgraph Z H hHc = K_sub := by
            have := hH'.2
            dsimp only [pullOf] at this
            rwa [dite_eq_left hHc] at this
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨hHc, hHc, hpull⟩
        have h1 := (Finset.card_le_card hsub).trans
          (card_filter_copySubgraphs_pulledSubgraph_le G₀ Z K_sub)
        have h2Z : 2 * #Z ≤ 2 * t * Nat.card G₀.edgeSet := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hZ_le
        have hpos_base : 0 < 2 * t * Nat.card G₀.edgeSet := Nat.mul_pos (by omega) hge0
        have hKv_le : Nat.card K_sub.verts ≤ Fintype.card W := by
          have hle := Nat.card_mono (Set.toFinite (Set.univ : Set W))
            (Set.subset_univ K_sub.verts)
          rwa [(Nat.card_congr (Equiv.Set.univ W)).trans Nat.card_eq_fintype_card] at hle
        have hpow_le : (2 * #Z) ^ Nat.card K_sub.verts ≤
            (2 * t * Nat.card G₀.edgeSet) ^ Fintype.card W :=
          (Nat.pow_le_pow_left h2Z _).trans (Nat.pow_le_pow_right hpos_base hKv_le)
        exact h1.trans (Nat.mul_le_mul_right _ hpow_le)
      exact_mod_cast hcard_le
    exact hstep1.trans hstep2
  calc ∑ χ ∈ sdiff, (p : ℝ) ^ #(graphTupleUnion χ)
      ≤ ∑ i : Fin (t + 1), ∑ χ ∈ sdiff.filter (fun χ ↦ drop i χ ∈ graphGoodTuple G₀ n t),
          (p : ℝ) ^ #(graphTupleUnion χ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub fun _ _ _ ↦ pow_nonneg p.2.1 _).trans
          (sum_biUnion_le_sum _ _ _ fun _ ↦ pow_nonneg p.2.1 _)
    _ ≤ ∑ _i : Fin (t + 1),
          (∑ υ ∈ graphGoodTuple G₀ n t, (p : ℝ) ^ #(graphTupleUnion υ)) *
            (((2 * t * Nat.card G₀.edgeSet : ℕ) : ℝ) ^ Fintype.card W * errSum) :=
        Finset.sum_le_sum fun i _ ↦ hfiber_i i
    _ = (∑ υ ∈ graphGoodTuple G₀ n t, (p : ℝ) ^ #(graphTupleUnion υ)) *
          graphCase3ErrFactor G₀ p n t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [graphCase3ErrFactor, errSum]
        push_cast
        ring

private lemma tendsto_graphTerm_div_sqrt_variance_zero
    {W : Type*} [Fintype W] (G₀ : SimpleGraph W)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {p : ℕ → unitInterval}
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0))
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀) atTop atTop)
    {K : G₀.Subgraph} (hK : K.edgeSet.Nonempty) :
    Tendsto (fun k ↦
      ((ψ k : ℝ) ^ (Fintype.card W - Nat.card K.verts) *
        (p (ψ k) : ℝ) ^ (Nat.card G₀.edgeSet - Nat.card K.edgeSet)) /
      Real.sqrt Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
      atTop (𝓝 0) := by
  have ⟨e₀, he₀⟩ := hK
  have hKv_ne : K.verts.Nonempty := by
    induction e₀ using Sym2.ind with | _ u v =>
    exact ⟨u, K.edge_vert he₀⟩
  have hvK_pos : 0 < Nat.card K.verts := by
    have : Nonempty K.verts := hKv_ne.to_subtype
    exact Nat.card_pos
  have heK_pos : 0 < Nat.card K.edgeSet := by
    have : Nonempty K.edgeSet := ⟨⟨e₀, he₀⟩⟩
    exact Nat.card_pos
  have hvK_le : Nat.card K.verts ≤ Fintype.card W := by
    have hle := Nat.card_mono (Set.toFinite (Set.univ : Set W)) (Set.subset_univ K.verts)
    rwa [(Nat.card_congr (Equiv.Set.univ W)).trans Nat.card_eq_fintype_card] at hle
  have heK_le : Nat.card K.edgeSet ≤ Nat.card G₀.edgeSet :=
    Nat.card_mono (Set.toFinite G₀.edgeSet) K.edgeSet_subset
  obtain ⟨c, hc0, N₀, hN₀⟩ := variance_graphSubCount_ge_pair_glue_lb G₀ K hK
  have hdens_K : Tendsto (fun k ↦
      (ψ k : ℝ) ^ Nat.card K.verts * (p (ψ k) : ℝ) ^ Nat.card K.edgeSet) atTop atTop :=
    (tendsto_pow_card_verts_mul_pow_card_edgeSet hdens hK).comp hψ.tendsto_atTop
  let num (k : ℕ) : ℝ :=
    (ψ k : ℝ) ^ (Fintype.card W - Nat.card K.verts) *
      (p (ψ k) : ℝ) ^ (Nat.card G₀.edgeSet - Nat.card K.edgeSet)
  let sV (k : ℕ) : ℝ :=
    Real.sqrt Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
  have hsq_tend : Tendsto (fun k ↦ (num k / sV k) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (2 / c : ℝ))).div_atTop hdens_K)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hp0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hψ.tendsto_atTop.eventually_ge_atTop N₀, hdens_K.eventually_gt_atTop 0] with k hpk hNk hdk
    have hprod_eq : (num k) ^ 2 *
        ((ψ k : ℝ) ^ Nat.card K.verts * (p (ψ k) : ℝ) ^ Nat.card K.edgeSet) =
        (ψ k : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) *
          (p (ψ k) : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) := by
      dsimp only [num]
      rw [mul_pow, ← pow_mul', ← pow_mul', mul_mul_mul_comm, ← pow_add, ← pow_add,
        show 2 * (Fintype.card W - Nat.card K.verts) + Nat.card K.verts =
          2 * Fintype.card W - Nat.card K.verts by omega,
        show 2 * (Nat.card G₀.edgeSet - Nat.card K.edgeSet) + Nat.card K.edgeSet =
          2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet by omega]
    have hp_pos : 0 < (p (ψ k) : ℝ) := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (p (ψ k)).2.1, zero_pow heK_pos.ne', mul_zero] at hdk
      exact lt_irrefl 0 hdk
    have hn_pos : 0 < (ψ k : ℝ) := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _), zero_pow hvK_pos.ne', zero_mul] at hdk
      exact lt_irrefl 0 hdk
    have hvar_pos :
        0 < Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] :=
      lt_of_lt_of_le
        (mul_pos (mul_pos (mul_pos hc0 (pow_pos hn_pos _)) (pow_pos hp_pos _)) (by linarith))
        (hN₀ (ψ k) hNk (p (ψ k)))
    rw [div_pow, Real.sq_sqrt hvar_pos.le, div_le_div_iff₀ hvar_pos hdk, hprod_eq]
    have hhalf_le : (c / 2) * ((ψ k : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) *
          (p (ψ k) : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet)) ≤
        Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] := by
      have hnn := mul_nonneg (mul_nonneg hc0.le
          (pow_nonneg (Nat.cast_nonneg (ψ k)) (2 * Fintype.card W - Nat.card K.verts)))
        (pow_nonneg (p (ψ k)).2.1 (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet))
      linarith [hN₀ (ψ k) hNk (p (ψ k)),
        mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (p (ψ k) : ℝ) by linarith) hnn]
    rw [show (ψ k : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) *
          (p (ψ k) : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet) =
        (2 / c) * ((c / 2) * ((ψ k : ℝ) ^ (2 * Fintype.card W - Nat.card K.verts) *
          (p (ψ k) : ℝ) ^ (2 * Nat.card G₀.edgeSet - Nat.card K.edgeSet))) by
      field_simp [hc0.ne']]
    exact mul_le_mul_of_nonneg_left hhalf_le (div_pos zero_lt_two hc0).le
  have hsqrt_eq : ∀ k, num k / sV k = Real.sqrt ((num k / sV k) ^ 2) := fun k ↦
    (Real.sqrt_sq (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (p (ψ k)).2.1 _)) (Real.sqrt_nonneg _))).symm
  have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  rw [Real.sqrt_zero] at hlim
  exact hlim.congr fun k ↦ by dsimp only [num, sV]; exact (hsqrt_eq k).symm

end NonPairedDeletionBound

/-! ### 4. Four-tuple overlap bound, moment induction, and Case 3 Gaussian limit -/

section Case3MomentLimit

private def mkFourSub {n : ℕ}
    (q : (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) ×
      (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph)) :
    Fin 4 → (⊤ : SimpleGraph (Fin n)).Subgraph :=
  ![q.1 0, q.1 1, q.2 0, q.2 1]

private lemma mkFourSub_mem_graphNonPairedTuple {W : Type*} {G₀ : SimpleGraph W} {n : ℕ}
    {q : (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) ×
      (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph)}
    (hq1 : q.1 ∈ graphGoodTuple G₀ n 2) (hq2 : q.2 ∈ graphGoodTuple G₀ n 2)
    (hnd : ¬ Disjoint (subEdgeInt (q.1 0) ∪ subEdgeInt (q.1 1))
      (subEdgeInt (q.2 0) ∪ subEdgeInt (q.2 1))) :
    mkFourSub q ∈ graphNonPairedTuple G₀ n 4 := by
  have h1 := mem_graphGoodTuple.mp hq1
  have h2 := mem_graphGoodTuple.mp hq2
  have h01 : ¬ Disjoint (subEdgeFinset (q.1 0)) (subEdgeFinset (q.1 1)) := by
    obtain ⟨j, hj, h⟩ := h1.2 0
    fin_cases j <;> [exact absurd rfl hj; exact h]
  have h23 : ¬ Disjoint (subEdgeFinset (q.2 0)) (subEdgeFinset (q.2 1)) := by
    obtain ⟨j, hj, h⟩ := h2.2 0
    fin_cases j <;> [exact absurd rfl hj; exact h]
  rw [mem_graphNonPairedTuple, mem_graphGoodTuple, mem_graphPairedTuple]
  refine ⟨⟨fun i ↦ by fin_cases i <;> [exact h1.1 0; exact h1.1 1; exact h2.1 0; exact h2.1 1],
    fun i ↦ by
      fin_cases i <;>
        [exact ⟨1, by decide, h01⟩; exact ⟨0, by decide, fun h ↦ h01 h.symm⟩;
         exact ⟨3, by decide, h23⟩; exact ⟨2, by decide, fun h ↦ h23 h.symm⟩]⟩, ?_⟩
  rintro ⟨_, huniq⟩
  apply hnd
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨by_contra fun h ↦ absurd ((huniq 0).unique
      ⟨(by decide : (2 : Fin 4) ≠ 0), mt disjoint_subEdgeInt_iff.mpr h⟩
      ⟨(by decide : (1 : Fin 4) ≠ 0), h01⟩) (by decide),
    by_contra fun h ↦ absurd ((huniq 0).unique
      ⟨(by decide : (3 : Fin 4) ≠ 0), mt disjoint_subEdgeInt_iff.mpr h⟩
      ⟨(by decide : (1 : Fin 4) ≠ 0), h01⟩) (by decide)⟩,
    ⟨by_contra fun h ↦ absurd ((huniq 1).unique
      ⟨(by decide : (2 : Fin 4) ≠ 1), mt disjoint_subEdgeInt_iff.mpr h⟩
      ⟨(by decide : (0 : Fin 4) ≠ 1), fun h' ↦ h01 h'.symm⟩) (by decide),
    by_contra fun h ↦ absurd ((huniq 1).unique
      ⟨(by decide : (3 : Fin 4) ≠ 1), mt disjoint_subEdgeInt_iff.mpr h⟩
      ⟨(by decide : (0 : Fin 4) ≠ 1), fun h' ↦ h01 h'.symm⟩) (by decide)⟩⟩

private lemma card_graphTupleUnion_mkFourSub {n : ℕ}
    (q : (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) ×
      (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph)) :
    #(graphTupleUnion (mkFourSub q)) =
      #((subEdgeInt (q.1 0) ∪ subEdgeInt (q.1 1)) ∪
        (subEdgeInt (q.2 0) ∪ subEdgeInt (q.2 1))) := by
  have hun : (Finset.univ : Finset (Fin 4)).biUnion (fun i ↦ subEdgeInt (mkFourSub q i)) =
      (subEdgeInt (q.1 0) ∪ subEdgeInt (q.1 1)) ∪ (subEdgeInt (q.2 0) ∪ subEdgeInt (q.2 1)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [mkFourSub], fun h ↦ by
      rcases h with (h | h) | (h | h) <;>
        [exact ⟨0, by simpa [mkFourSub] using h⟩; exact ⟨1, by simpa [mkFourSub] using h⟩;
         exact ⟨2, by simpa [mkFourSub] using h⟩; exact ⟨3, by simpa [mkFourSub] using h⟩]⟩
  rw [← hun, card_biUnion_subEdgeInt]
  rfl

private lemma graph_overlap_four_tuple_bound {W : Type*} (G₀ : SimpleGraph W)
    (n : ℕ) (p : unitInterval) :
    (∑ y₁ ∈ graphGoodTuple G₀ n 2, ∑ y₂ ∈ graphGoodTuple G₀ n 2,
      if Disjoint (subEdgeInt (y₁ 0) ∪ subEdgeInt (y₁ 1))
          (subEdgeInt (y₂ 0) ∪ subEdgeInt (y₂ 1)) then (0 : ℝ)
      else pairCov p (subEdgeInt (y₁ 0)) (subEdgeInt (y₁ 1)) *
        pairCov p (subEdgeInt (y₂ 0)) (subEdgeInt (y₂ 1))) ≤
      ∑ χ ∈ graphNonPairedTuple G₀ n 4, (p : ℝ) ^ #(graphTupleUnion χ) := by
  classical
  let s := graphGoodTuple G₀ n 2
  let V : (Fin 2 → (⊤ : SimpleGraph (Fin n)).Subgraph) → Finset ℤ :=
    fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1)
  let ovlPairs := (s ×ˢ s).filter fun q ↦ ¬ Disjoint (V q.1) (V q.2)
  rw [show (∑ y₁ ∈ s, ∑ y₂ ∈ s, if Disjoint (V y₁) (V y₂) then (0 : ℝ)
        else pairCov p (subEdgeInt (y₁ 0)) (subEdgeInt (y₁ 1)) *
          pairCov p (subEdgeInt (y₂ 0)) (subEdgeInt (y₂ 1))) =
      ∑ q ∈ ovlPairs, pairCov p (subEdgeInt (q.1 0)) (subEdgeInt (q.1 1)) *
        pairCov p (subEdgeInt (q.2 0)) (subEdgeInt (q.2 1)) by
    rw [← Finset.sum_product', Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> rfl]
  refine sum_le_sum_of_maps_inj ovlPairs _ (mkFourSub (n := n)) _ _
    (fun q hq ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      exact Finset.mem_coe.mpr (mkFourSub_mem_graphNonPairedTuple hq.1.1 hq.1.2 hq.2))
    (fun q₁ _ q₂ _ heq ↦ Prod.ext
      (funext fun i ↦ by
        fin_cases i
        · exact congrFun heq 0
        · exact congrFun heq 1)
      (funext fun i ↦ by
        fin_cases i
        · exact congrFun heq 2
        · exact congrFun heq 3))
    (fun q _ ↦ by
      rw [card_graphTupleUnion_mkFourSub]
      exact (pow_add (p : ℝ) #(V q.1) #(V q.2) ▸ mul_le_mul
        (pairCov_le_pow_union p _ _) (pairCov_le_pow_union p _ _)
        (pairCov_nonneg p _ _) (pow_nonneg p.2.1 _)).trans
        (pow_le_pow_of_le_one p.2.1 p.2.2 (Finset.card_union_le (V q.1) (V q.2))))
    fun _ _ ↦ pow_nonneg p.2.1 _

private lemma tendsto_graphBsum_div_pow_sqrt_zero
    {W : Type*} [Fintype W] [Nonempty W] {G₀ : SimpleGraph W}
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u) {u : ℕ} (hu : 2 ≤ u)
    {ψ : ℕ → ℕ} {p : ℕ → unitInterval} {Cu : ℝ}
    (hv_pos : ∀ᶠ k in atTop,
      0 < Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
    (herr : Tendsto (fun k ↦ graphCase3ErrFactor G₀ (p (ψ k)) (ψ k) u /
      Real.sqrt Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))])
      atTop (𝓝 0))
    (hS : ∀ᶠ k in atTop,
      (∑ υ ∈ graphGoodTuple G₀ (ψ k) u, (p (ψ k) : ℝ) ^ #(graphTupleUnion υ)) ≤
        Cu * (Real.sqrt Var[graphSubCount (ψ k) G₀;
          randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ u) :
    Tendsto (fun k ↦
      (∑ χ ∈ graphNonPairedTuple G₀ (ψ k) (u + 1), (p (ψ k) : ℝ) ^ #(graphTupleUnion χ)) /
        (Real.sqrt Var[graphSubCount (ψ k) G₀;
          randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ (u + 1))
      atTop (𝓝 0) := by
  let sV (k : ℕ) :=
    Real.sqrt Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul herr : Tendsto (fun k ↦ Cu * _) atTop (𝓝 0))
    (Eventually.of_forall fun k ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (p (ψ k)).2.1 _)
      (pow_nonneg (Real.sqrt_nonneg _) _)) ?_
  filter_upwards [hS, hv_pos] with k hk_S hvk
  have hsqrt_pos : 0 < sV k := Real.sqrt_pos.mpr hvk
  change _ / (sV k) ^ (u + 1) ≤ Cu * (_ / sV k)
  rw [pow_succ]
  refine (div_le_div_of_nonneg_right (sum_graphNonPairedTuple_pow_le hno (p (ψ k)) (ψ k) u hu)
    (mul_pos (pow_pos hsqrt_pos _) hsqrt_pos).le).trans ?_
  rw [← div_mul_div_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hsqrt_pos _)).mpr hk_S)
    (div_nonneg (graphCase3ErrFactor_nonneg _ _ _ _) hsqrt_pos.le)

private lemma case3_graph_moment_induction
    {W : Type*} [Finite W] [Nonempty W] (G₀ : SimpleGraph W)
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (p : ℕ → unitInterval)
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0))
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀) atTop atTop) :
    ∀ ℓ : ℕ,
      (Even ℓ → Tendsto (fun k ↦
        centralMoment (graphSubCount (ψ k) G₀) ℓ (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
          Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))] ^ (ℓ / 2))
        atTop (𝓝 ((ℓ ! : ℝ) / ((2 : ℝ) ^ (ℓ / 2) * ((ℓ / 2)! : ℝ))))) ∧
      (Odd ℓ → Tendsto (fun k ↦
        centralMoment (graphSubCount (ψ k) G₀) ℓ (randIntSet (edgeCard (ψ k)) (p (ψ k))) /
          (Real.sqrt Var[graphSubCount (ψ k) G₀;
            randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ ℓ)
        atTop (𝓝 0)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
        (∑ χ ∈ graphGoodTuple G₀ (ψ k) ℓ, (p (ψ k) : ℝ) ^ #(graphTupleUnion χ)) ≤
          C * (Real.sqrt Var[graphSubCount (ψ k) G₀;
            randIntSet (edgeCard (ψ k)) (p (ψ k))]) ^ ℓ) := by
  let _ : Fintype W := Fintype.ofFinite W
  let μ (ℓ k : ℕ) :=
    centralMoment (graphSubCount (ψ k) G₀) ℓ (randIntSet (edgeCard (ψ k)) (p (ψ k)))
  let v (k : ℕ) := Var[graphSubCount (ψ k) G₀; randIntSet (edgeCard (ψ k)) (p (ψ k))]
  let Ssum (ℓ k : ℕ) :=
    ∑ χ ∈ graphGoodTuple G₀ (ψ k) ℓ, (p (ψ k) : ℝ) ^ #(graphTupleUnion χ)
  let Bsum (ℓ k : ℕ) :=
    ∑ χ ∈ graphNonPairedTuple G₀ (ψ k) ℓ, (p (ψ k) : ℝ) ^ #(graphTupleUnion χ)
  have hv_top := tendsto_variance_graphSubCount_atTop_of_tendsto_zero hno hψ hp0 hdens
  have hv_pos : ∀ᶠ k in atTop, 0 < v k := hv_top.eventually_gt_atTop 0
  have hbounds (ℓ : ℕ) : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * Ssum ℓ k ≤ μ ℓ k ∧ |μ ℓ k| ≤ (3 / 2 : ℝ) * Ssum ℓ k := by
    filter_upwards [(show Tendsto (fun k ↦ (2 : ℝ) ^ ℓ * (p (ψ k) : ℝ)) atTop (𝓝 0) from by
        simpa using tendsto_const_nhds.mul hp0).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hpk
    rw [show μ ℓ k = ∑ χ ∈ graphGoodTuple G₀ (ψ k) ℓ,
        ∫ S, (∏ i : Fin ℓ, subEdgeCentered (p (ψ k)) (subEdgeInt (χ i)) S)
          ∂randIntSet (edgeCard (ψ k)) (p (ψ k)) from
      centralMoment_graphSubCount_eq_sum G₀ (ψ k) ℓ (p (ψ k))]
    have hpt (χ : Fin ℓ → (⊤ : SimpleGraph (Fin (ψ k))).Subgraph)
        (hχ : χ ∈ graphGoodTuple G₀ (ψ k) ℓ) :=
      integral_prod_subEdgeCentered_bounds_of_le hpk hχ
    have hS_eq : Ssum ℓ k = ∑ χ ∈ graphGoodTuple G₀ (ψ k) ℓ,
        (p (ψ k) : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i)) :=
      Finset.sum_congr rfl fun χ _ ↦ by
        rw [card_biUnion_subEdgeInt Finset.univ (fun i ↦ χ i)]; rfl
    rw [hS_eq]
    refine ⟨(by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun χ hχ ↦ (hpt χ hχ).1),
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun χ hχ ↦ (hpt χ hχ).2).trans_eq (by rw [Finset.mul_sum])⟩
  have herr_tend (u : ℕ) :
      Tendsto (fun k ↦ graphCase3ErrFactor G₀ (p (ψ k)) (ψ k) u / Real.sqrt (v k))
        atTop (𝓝 0) := by
    rw [show (fun k ↦ graphCase3ErrFactor G₀ (p (ψ k)) (ψ k) u / Real.sqrt (v k)) =
        fun k ↦ ((u + 1 : ℝ) * ((2 * u * Nat.card G₀.edgeSet : ℕ) : ℝ) ^ Fintype.card W) *
          ∑ K_sub ∈ nonemptyEdgeSubgraphs G₀,
            ((ψ k : ℝ) ^ (Fintype.card W - Nat.card K_sub.verts) *
              (p (ψ k) : ℝ) ^ (Nat.card G₀.edgeSet - Nat.card K_sub.edgeSet)) /
              Real.sqrt (v k) from funext fun k ↦ by
        simp only [graphCase3ErrFactor, mul_div_assoc, Finset.sum_div]]
    simpa using tendsto_const_nhds.mul (tendsto_sum_zero (nonemptyEdgeSubgraphs G₀) _
      fun K_sub hK_mem ↦ tendsto_graphTerm_div_sqrt_variance_zero G₀ hψ hp0 hdens
        (mem_nonemptyEdgeSubgraphs.mp hK_mem))
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    rcases ℓ with _ | _ | _ | t
    · have hμ0 : ∀ k, μ 0 k = 1 := fun k ↦ by
        simp only [μ, centralMoment, pow_zero, Pi.one_apply, integral_const, smul_eq_mul,
          mul_one, Measure.real, measure_univ, ENNReal.toReal_one]
      have h0 : ∀ k, μ 0 k / (v k) ^ (0 / 2) = 1 := fun k ↦ by
        rw [hμ0 k, show (0 / 2 : ℕ) = 0 from rfl, pow_zero, div_one]
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide), ⟨2, by norm_num, ?_⟩⟩
      · change Tendsto (fun k ↦ μ 0 k / (v k) ^ (0 / 2)) atTop
          (𝓝 ((0 ! : ℝ) / ((2 : ℝ) ^ (0 / 2) * ((0 / 2)! : ℝ))))
        simp_rw [h0]; norm_num
      · filter_upwards [hbounds 0] with k hk; linarith [hk.1, hμ0 k]
    · rw [show (0 + 1 : ℕ) = 1 from rfl]
      have hμ1 : ∀ k, μ 1 k / (Real.sqrt (v k)) ^ 1 = 0 := fun k ↦ by
        simp only [μ, v]
        rw [centralMoment_graphSubCount_eq_sum, graphGoodTuple_one, Finset.sum_empty, zero_div]
      refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_, ⟨0, le_rfl, ?_⟩⟩
      · change Tendsto (fun k ↦ μ 1 k / (Real.sqrt (v k)) ^ 1) atTop (𝓝 0)
        simp_rw [hμ1]
        exact tendsto_const_nhds
      filter_upwards with k
      simp [graphGoodTuple_one]
    · rw [show (0 + 1 + 1 : ℕ) = 2 from rfl]
      refine ⟨fun _ ↦ tendsto_const_nhds.congr' ?_, fun h ↦ absurd h (by decide),
        ⟨2, by norm_num, ?_⟩⟩
      · filter_upwards [hv_pos] with k hvk
        change ((2 ! : ℝ) / ((2 : ℝ) ^ (2 / 2) * ((2 / 2)! : ℝ))) = μ 2 k / (v k) ^ 1
        rw [show μ 2 k = v k from
            centralMoment_two_eq_variance (measurable_graphSubCount (ψ k) G₀).aemeasurable,
          show v k ^ 1 = v k from pow_one _, div_self hvk.ne']
        norm_num
      · filter_upwards [hbounds 2, hv_pos] with k hk hvk
        have hμ2 : μ 2 k = v k :=
          centralMoment_two_eq_variance (measurable_graphSubCount (ψ k) G₀).aemeasurable
        rw [Real.sq_sqrt hvk.le, ← hμ2]; linarith [hk.1]
    · obtain ⟨_, _, Cprev, _, hCprev⟩ := ih (t + 2) (by omega)
      have hB_zero := tendsto_graphBsum_div_pow_sqrt_zero hno (by omega : 2 ≤ t + 2) hv_pos
        (herr_tend (t + 2)) hCprev
      rcases Nat.even_or_odd (t + 3) with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hs_ge : 2 ≤ s := by omega
        have hk_eq : t + 3 = 2 * s := by omega
        rw [show t + 1 + 1 + 1 = 2 * s from hk_eq]
        let Dsum (k : ℕ) := disjointPairProdSum (graphGoodTuple G₀ (ψ k) 2)
          (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
          (fun y ↦ pairCov (p (ψ k)) (subEdgeInt (y 0)) (subEdgeInt (y 1))) s
        let Rsum (k : ℕ) := ∑ χ ∈ graphNonPairedTuple G₀ (ψ k) (2 * s),
          ∫ S, (∏ i : Fin (2 * s), subEdgeCentered (p (ψ k)) (subEdgeInt (χ i)) S)
            ∂randIntSet (edgeCard (ψ k)) (p (ψ k))
        have hmain_even : Tendsto (fun k ↦ μ (2 * s) k / (v k) ^ (2 * s / 2))
            atTop (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ (2 * s / 2) * ((2 * s / 2)! : ℝ)))) := by
          obtain ⟨_, _, C3, _, hC3⟩ := ih 3 (by omega)
          have hB4_zero : Tendsto (fun k ↦ Bsum 4 k / (v k) ^ 2) atTop (𝓝 0) := by
            refine (tendsto_graphBsum_div_pow_sqrt_zero hno (by omega : 2 ≤ 3) hv_pos
              (herr_tend 3) hC3).congr' ?_
            filter_upwards [hv_pos] with k hvk
            rw [show (Real.sqrt (v k)) ^ 4 = (v k) ^ 2 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hvk.le]]
          have hdisj_one : Tendsto (fun k ↦ Dsum k / (v k) ^ s) atTop (𝓝 1) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
              simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hB4_zero) :
              Tendsto (fun k ↦ 1 - (s : ℝ) ^ 2 * (Bsum 4 k / (v k) ^ 2)) atTop (𝓝 1))
              tendsto_const_nhds ?_ ?_
            · filter_upwards [hv_pos] with k hvk
              have hdiff := pow_sub_disjointPairProdSum_le (graphGoodTuple G₀ (ψ k) 2)
                (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
                (fun y _ ↦ pairCov_nonneg (p (ψ k)) (subEdgeInt (y 0)) (subEdgeInt (y 1))) s
              rw [(variance_graphSubCount_eq_sum G₀ (ψ k) (p (ψ k))).symm] at hdiff
              have hle1 := hdiff.trans (mul_le_mul_of_nonneg_left
                (graph_overlap_four_tuple_bound G₀ (ψ k) (p (ψ k)))
                (mul_nonneg (sq_nonneg _) (pow_nonneg hvk.le _)))
              have hdiv_le : ((v k) ^ s - Dsum k) / (v k) ^ s ≤
                  (s : ℝ) ^ 2 * (Bsum 4 k / (v k) ^ 2) := by
                refine (div_le_div_of_nonneg_right hle1 (pow_pos hvk _).le).trans_eq ?_
                dsimp only [Bsum]
                rw [show (v k) ^ s = (v k) ^ (s - 2) * (v k) ^ 2 by
                    rw [← pow_add, Nat.sub_add_cancel hs_ge],
                  mul_assoc ((s : ℝ) ^ 2), mul_div_assoc ((s : ℝ) ^ 2),
                  mul_div_mul_left _ _ (pow_pos hvk (s - 2)).ne']
              rw [sub_div, div_self (pow_pos hvk s).ne'] at hdiv_le
              linarith
            · filter_upwards [hv_pos] with k hvk
              have hle := disjointPairProdSum_le_pow (graphGoodTuple G₀ (ψ k) 2)
                (fun y ↦ subEdgeInt (y 0) ∪ subEdgeInt (y 1))
                (fun y _ ↦ pairCov_nonneg (p (ψ k)) (subEdgeInt (y 0)) (subEdgeInt (y 1))) s
              rw [(variance_graphSubCount_eq_sum G₀ (ψ k) (p (ψ k))).symm] at hle
              exact (div_le_one (pow_pos hvk s)).mpr hle
          have hrem_zero : Tendsto (fun k ↦ Rsum k / (v k) ^ s) atTop (𝓝 0) := by
            have hdom : Tendsto (fun k ↦ (3 / 2 : ℝ) *
                (Bsum (2 * s) k / (Real.sqrt (v k)) ^ (2 * s))) atTop (𝓝 0) := by
              rw [← hk_eq]
              simpa using tendsto_const_nhds.mul hB_zero
            have hp_le : ∀ᶠ k in atTop, (2 : ℝ) ^ (2 * s) * (p (ψ k) : ℝ) ≤ 1 / 2 :=
              (show Tendsto (fun k ↦ (2 : ℝ) ^ (2 * s) * (p (ψ k) : ℝ)) atTop (𝓝 0) from by
                simpa using tendsto_const_nhds.mul hp0).eventually
                (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
              (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            filter_upwards [hp_le, hv_pos] with k hpk hvk
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hvk s),
              show (v k) ^ s = (Real.sqrt (v k)) ^ (2 * s) by rw [pow_mul, Real.sq_sqrt hvk.le]]
            have hsum_abs : |Rsum k| ≤ (3 / 2 : ℝ) * Bsum (2 * s) k := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              have hpt_abs := Finset.sum_le_sum fun χ hχ ↦
                (integral_prod_subEdgeCentered_bounds_of_le hpk
                  (graphNonPairedTuple_subset_graphGoodTuple G₀ (ψ k) (2 * s) hχ)).2
              refine hpt_abs.trans_eq ?_
              have hB_eq : Bsum (2 * s) k = ∑ χ ∈ graphNonPairedTuple G₀ (ψ k) (2 * s),
                  (p (ψ k) : ℝ) ^ #(Finset.univ.biUnion fun i ↦ subEdgeInt (χ i)) :=
                Finset.sum_congr rfl fun χ _ ↦ by
                  rw [card_biUnion_subEdgeInt Finset.univ (fun i ↦ χ i)]; rfl
              rw [hB_eq, Finset.mul_sum]
            exact (div_le_div_of_nonneg_right hsum_abs
              (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq (mul_div_assoc _ _ _)
          have hsplit_eq : ∀ k, μ (2 * s) k / (v k) ^ s =
              (#(fpfInvolutionFinset (2 * s)) : ℝ) * (Dsum k / (v k) ^ s) +
                Rsum k / (v k) ^ s := fun k ↦ by
            dsimp [μ, Dsum, Rsum]
            rw [centralMoment_graphSubCount_eq_sum,
              ← sum_graphPairedTuple_add_nonPaired G₀ (ψ k) (2 * s),
              sum_graphPairedTuple_integral_eq, add_div, mul_div_assoc]
          rw [Nat.mul_div_cancel_left s zero_lt_two]
          change Tendsto (fun k ↦ μ (2 * s) k / (v k) ^ s) atTop
            (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ))))
          simp_rw [hsplit_eq]
          exact (by simpa [card_fpfInvolutionFinset_two_mul_real s] using
            (tendsto_const_nhds.mul hdisj_one).add hrem_zero : Tendsto (fun k ↦
              (#(fpfInvolutionFinset (2 * s)) : ℝ) * (Dsum k / (v k) ^ s) +
                Rsum k / (v k) ^ s)
              atTop (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)))))
        refine ⟨fun _ ↦ hmain_even, fun hodd ↦ absurd hodd (by simp),
          ⟨2 * (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)) + 1), by positivity, ?_⟩⟩
        have hmain' : Tendsto (fun k ↦ μ (2 * s) k / (v k) ^ s) atTop
            (𝓝 (((2 * s)! : ℝ) / ((2 : ℝ) ^ s * (s ! : ℝ)))) := by
          simpa [Nat.mul_div_cancel_left s zero_lt_two] using hmain_even
        filter_upwards [hbounds (2 * s), hv_pos,
          hmain'.eventually (eventually_le_nhds (lt_add_one _))] with k hk hvk hle
        change Ssum (2 * s) k ≤ _ * (Real.sqrt (v k)) ^ (2 * s)
        rw [pow_mul, Real.sq_sqrt hvk.le]
        linarith [hk.1, (div_le_iff₀ (pow_pos hvk s)).mp hle]
      · have hk_eq : t + 3 = 2 * s + 1 := by omega
        have hS_eq_B : ∀ k, Ssum (t + 3) k = Bsum (t + 3) k := fun k ↦ by
          dsimp only [Ssum, Bsum]
          rw [← sum_graphPairedTuple_add_nonPaired G₀ (ψ k) (t + 3), hk_eq,
            graphPairedTuple_odd, Finset.sum_empty, zero_add]
        have hS_zero : Tendsto (fun k ↦ Ssum (t + 3) k / (Real.sqrt (v k)) ^ (t + 3))
            atTop (𝓝 0) := by
          simpa [hS_eq_B] using hB_zero
        refine ⟨fun hev ↦ absurd hev (by rw [hk_eq]; exact Nat.not_even_bit1 s), fun _ ↦ ?_,
          ⟨1, zero_le_one, ?_⟩⟩
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
            simpa using tendsto_const_nhds.mul hS_zero :
            Tendsto (fun k ↦ (3 / 2 : ℝ) * _) atTop (𝓝 0))
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          filter_upwards [hbounds (t + 3), hv_pos] with k hk hvk
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Real.sqrt_pos.mpr hvk) _)]
          exact (div_le_div_of_nonneg_right hk.2
            (pow_nonneg (Real.sqrt_nonneg _) _)).trans_eq (by ring)
        · filter_upwards [hS_zero.eventually (eventually_le_nhds zero_lt_one), hv_pos]
            with k hk hvk
          simpa [one_mul] using (div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hvk) (t + 3))).mp hk

/-- **Ruciński's theorem, Case 3 (`a = 0`):** along any strictly increasing subsequence `ψ`
where `(p (ψ k) : ℝ) → 0`, if `G₀` is finite, nonempty, and isolated-free and
`(n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀ → ∞`, then the standardized subgraph copy count
`stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k)))` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_graphSubCount_of_tendsto_zero
    {W : Type*} [Finite W] [Nonempty W] (G₀ : SimpleGraph W)
    (hno : ∀ w : W, ∃ u : W, G₀.Adj w u)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (p : ℕ → unitInterval)
    (hp0 : Tendsto (fun k ↦ (p (ψ k) : ℝ)) atTop (𝓝 0))
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G₀) atTop atTop) :
    TendstoInDistribution
      (fun k ↦ stdRV (graphSubCount (ψ k) G₀) (randIntSet (edgeCard (ψ k)) (p (ψ k))))
      atTop id (fun k ↦ randIntSet (edgeCard (ψ k)) (p (ψ k))) (gaussianReal 0 1) := by
  have hv_top := tendsto_variance_graphSubCount_atTop_of_tendsto_zero hno hψ hp0 hdens
  have hmom := case3_graph_moment_induction G₀ hno hψ p hp0 hdens
  exact tendstoInDistribution_stdRV_graphSubCount_of_moment_goal G₀ ψ p
    (hv_top.eventually_gt_atTop 0)
    (fun t ↦ by simpa [Nat.mul_div_cancel_left t zero_lt_two] using (hmom (2 * t)).1 ⟨t, two_mul t⟩)
    (fun t ↦ (hmom (2 * t + 1)).2.1 ⟨t, rfl⟩)

end Case3MomentLimit

end Papers.arxiv_2111_03526
