module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.SlabRenormalizationBlockBase

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Macro-Block Peierls Renormalization on `bccHalfSlab d 2 (2 * lStar)`

This module completes the oriented-contour Peierls renormalization step for **Proposition 3.1**:
- 16-coloring `color16` on $\mathbb{N}^2$ (controlling both level parity `(z.1 + z.2) % 2` and
  horizontal offset `z.1 % 8`) and its pigeonhole fiber lower bound.
- Monochrome strong induction bounding $\mathbb{P}_q(\forall z \in S,\, \mathrm{goodSite}(z) = 0)
  \le (2\eta^*)^{|S|}$ by conditioning on deterministic height-minimal anchor choices `seedSite`
  over the top diagonal $S_{\mathrm{top}}$ and using edge-disjoint factorization on
  `Option ↥S_top`.
- Dual-contour Peierls sum over `anchorDualContours (m + 2)` proving
  $1 / 2 \le \mathbb{P}_q(\mathrm{goodSite}^{-1}(\mathrm{orientedInfEvent}))$.
- Extraction of strictly positive survival probability for `bccBackbendCluster` in
  `bccHalfSlab d 2 (2 * lStar)` from `bccSeedBox d rStar`.

## Main declarations

- `prob_goodSite_orientedInfEvent_ge_half`: Peierls contour lower bound $1/2$ for the macro
  oriented wet cluster of `goodSite`.
- `bccHalfSlab_two_survival_pos_of_coupling`: positive infinite-cluster probability in
  `bccHalfSlab d 2 (2 * lStar)` from `bccSeedBox d rStar` under strict-top coupling at $q$.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- Section A.1: Peierls
  16-coloring, conditional factorization over top-diagonal anchors, and dual-contour union bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Contour Finiteness and 16-Color Macro-Lattice Pigeonhole -/

section ContourAndColoring

private lemma chain_coord_bound : ∀ (l : List (ℤ × ℤ)) (u : ℤ × ℤ),
    l.head? = some u →
    List.IsChain (fun a b : ℤ × ℤ ↦ (b.1 - a.1).natAbs + (b.2 - a.2).natAbs = 1) l →
    ∀ p ∈ l, (p.1 - u.1).natAbs ≤ l.length ∧ (p.2 - u.2).natAbs ≤ l.length
  | [], _, h, _, _, _ => by simp at h
  | a :: rest, u, h, hc, p, hp => by
    simp only [List.head?_cons, Option.some.injEq] at h; subst h
    rcases List.mem_cons.mp hp with rfl | hrest
    · simp
    · cases rest with
      | nil => simp at hrest
      | cons b bs =>
        rw [List.isChain_cons_cons] at hc
        have hstep := hc.1
        have ih := chain_coord_bound (b :: bs) b rfl hc.2 p hrest
        simp only [List.length_cons] at ih ⊢
        omega

private lemma finite_anchorDualContours' (k : ℕ) : (anchorDualContours k).Finite := by
  let B : Finset ℤ := Finset.Icc (-(2 * (k : ℤ) + 2)) (2 * (k : ℤ) + 2)
  let T := Fin (2 * k + 1) → ↥(B : Set ℤ) × ↥(B : Set ℤ)
  have hmem_B {c : List (ℤ × ℤ)} (hc : c ∈ anchorDualContours k) (i : Fin (2 * k + 1)) :
      (c[i.1]'(by rw [(mem_anchorDualContours_iff.mp hc).1]; exact i.2)).1 ∈ B ∧
      (c[i.1]'(by rw [(mem_anchorDualContours_iff.mp hc).1]; exact i.2)).2 ∈ B := by
    obtain ⟨hlen, hhd, _, _, _, hchain, _⟩ := mem_anchorDualContours_iff.mp hc
    have hi : i.1 < c.length := by rw [hlen]; exact i.2
    have hb := chain_coord_bound c (0, 1) hhd hchain (c[i.1]'hi) (List.getElem_mem hi)
    rw [hlen] at hb
    simp only [B, Finset.mem_Icc]
    omega
  let f : anchorDualContours k → T := fun c i ↦
    let p := c.1[i.1]'(by rw [(mem_anchorDualContours_iff.mp c.2).1]; exact i.2)
    (⟨p.1, Finset.mem_coe.mpr (hmem_B c.2 i).1⟩, ⟨p.2, Finset.mem_coe.mpr (hmem_B c.2 i).2⟩)
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    apply Subtype.ext
    have h1 := (mem_anchorDualContours_iff.mp c₁.2).1
    have h2 := (mem_anchorDualContours_iff.mp c₂.2).1
    refine List.ext_getElem (h1.trans h2.symm) fun i hi₁ _ ↦ ?_
    have hi : i < 2 * k + 1 := h1 ▸ hi₁
    have hfi := congrFun heq ⟨i, hi⟩
    exact Prod.ext (congrArg (fun q ↦ q.1.1) hfi) (congrArg (fun q ↦ q.2.1) hfi)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

private def color16 (z : ℕ × ℕ) : Fin 16 :=
  ⟨((z.1 + z.2) % 2) * 8 + z.1 % 8, by omega⟩

private lemma color16_eq_iff {w u : ℕ × ℕ} :
    color16 w = color16 u ↔ (w.1 + w.2) % 2 = (u.1 + u.2) % 2 ∧ w.1 % 8 = u.1 % 8 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp [color16] at hv
    omega
  · intro ⟨h1, h2⟩
    exact Fin.ext (by dsimp [color16]; omega)

private lemma exists_color16_card_ge (S : Finset (ℕ × ℕ)) :
    ∃ c : Fin 16, S.card ≤ 16 * (S.filter fun z ↦ color16 z = c).card := by
  by_contra hall
  push Not at hall
  have hsum : S.card =
      ∑ c ∈ (Finset.univ : Finset (Fin 16)), (S.filter fun z ↦ color16 z = c).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hlt : ∑ c ∈ (Finset.univ : Finset (Fin 16)),
        16 * (S.filter fun z ↦ color16 z = c).card <
      ∑ _c ∈ (Finset.univ : Finset (Fin 16)), S.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ hall c
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hlt
  omega

end ContourAndColoring

/-! ### 2. Peierls Block Bound and Half-Slab Survival -/

section PeierlsBound

/-- Under the local seed-to-seed strict-top coupling at $q$ with error budget
$1 - (1/32)^{32}/2 \le (1 - \epsilon^*)^{2 i^*}$, the oriented macro site process `goodSite`
percolates with probability at least $1 / 2$. -/
theorem prob_goodSite_orientedInfEvent_ge_half {d kHat rStar lStar sStar iStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hl_pos : 0 < lStar) (hs : 0 < sStar) (hi : 2 ≤ iStar)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (heta : 1 - (1 / 32 : ℝ) ^ 32 / 2 ≤ (1 - epsStar) ^ (2 * iStar)) :
    (1 / 2 : ℝ) ≤ ((bccGraph d).bondMeasure q).real
      (goodSite d kHat rStar lStar sStar iStar hl2 β ⁻¹' orientedInfEvent) := by
  classical
  let μ := (bccGraph d).bondMeasure q
  let eps0 : ℝ := 1 / 32
  let etaStar : ℝ := (1 / 32 : ℝ) ^ 32 / 2
  have hi1 : 1 ≤ iStar := by omega
  have heps0_pos : 0 < eps0 := by dsimp [eps0]; norm_num
  have heta_pos : 0 < etaStar := by dsimp [etaStar]; positivity
  -- Step 1: Monochrome strong induction on finite sets of sites sharing `color16 z = c`.
  have hmono_bound : ∀ n : ℕ, ∀ S : Finset (ℕ × ℕ), S.card ≤ n →
      ∀ c : Fin 16, (∀ z ∈ S, color16 z = c) →
      μ.real {ω | ∀ z ∈ S, goodSite d kHat rStar lStar sStar iStar hl2 β ω z = false} ≤
        (2 * etaStar) ^ S.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hS_card c hcol
      by_cases hS : S = ∅
      · subst hS
        simp only [Finset.card_empty, pow_zero]
        exact measureReal_le_one
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        let mMax : ℕ := S.sup fun z ↦ z.1 + z.2
        let S_top : Finset (ℕ × ℕ) := S.filter fun z ↦ z.1 + z.2 = mMax
        let S_rest : Finset (ℕ × ℕ) := S.filter fun z ↦ z.1 + z.2 < mMax
        obtain ⟨u0, hu0_mem, hu0_eq⟩ := Finset.exists_mem_eq_sup S hSne fun z ↦ z.1 + z.2
        have hu0_top : u0 ∈ S_top := Finset.mem_filter.mpr ⟨hu0_mem, hu0_eq.symm⟩
        have hdisj_TR : Disjoint S_rest S_top :=
          Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ by omega
        have hunion_TR : S_rest ∪ S_top = S := by
          ext z
          simp only [Finset.mem_union, Finset.mem_filter, S_rest, S_top]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            have hle : z.1 + z.2 ≤ mMax := Finset.le_sup (f := fun z : ℕ × ℕ ↦ z.1 + z.2) hz
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact Or.inl ⟨hz, hlt⟩
            · exact Or.inr ⟨hz, heq⟩
        have hcard_sum : S_rest.card + S_top.card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj_TR, hunion_TR]
        have htop_pos : 0 < S_top.card := Finset.card_pos.mpr ⟨u0, hu0_top⟩
        have hrest_lt : S_rest.card < n := by omega
        let AncProd : Type := (u : ↥S_top) → ↥(anchorFin d kHat lStar sStar iStar u.1)
        let PastEv (yv : AncProd) : Set (BCCBondConfig d) :=
          (⋂ w ∈ S_rest, {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω w = false}) ∩
            ⋂ u : ↥S_top, {ω | seedSite d kHat rStar lStar sStar iStar hl2 β u.1 ω = (yv u).1}
        let FutEv (yv : AncProd) : Set (BCCBondConfig d) :=
          ⋂ u : ↥S_top, (origStep d kHat rStar lStar sStar iStar hl2 β u.1 (yv u).1)ᶜ
        let PastRegion (yv : AncProd) : Set (BCCVertex d) :=
          {v | bccLastCoord d v ≤ 2 * (mMax : ℤ) * iStar * sStar} ∪
            ⋃ u : ↥S_top, pastAmbient d lStar sStar iStar u.1 (yv u).1
        have hPast_meas (yv : AncProd) : MeasurableSet (PastEv yv) :=
          (MeasurableSet.biInter S_rest.countable_toSet fun w _ ↦
            measurableSet_goodSite_eq_false hd hl2 hs_dvd β w).inter
            (MeasurableSet.iInter fun u ↦
              measurableSet_seedSite_eq d kHat rStar lStar sStar iStar hl2 β u.1 (yv u).1)
        have hFut_meas (yv : AncProd) (u : ↥S_top) :
            MeasurableSet (origStep d kHat rStar lStar sStar iStar hl2 β u.1 (yv u).1)ᶜ :=
          (measurableSet_origStep hd hl2 β u.1 (yv u).1).compl
        have hPast_dep (yv : AncProd) :
            DependsOnEdges (bccVertexEdges (PastRegion yv)) (PastEv yv) := by
          refine DependsOnEdges.inter ?_ ?_
          · refine DependsOnEdges.iInter fun w ↦ DependsOnEdges.iInter fun hw ↦ ?_
            have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
            have hw_lt : w.1 + w.2 < mMax := (Finset.mem_filter.mp hw).2
            have hmod : (w.1 + w.2) % 2 = mMax % 2 := by
              rw [show mMax = u0.1 + u0.2 from hu0_eq]
              exact (color16_eq_iff.mp ((hcol w hwS).trans (hcol u0 hu0_mem).symm)).1
            have hle2 : w.1 + w.2 + 2 ≤ mMax := by omega
            have hsub : lowRegion d sStar iStar w ⊆ PastRegion yv :=
              (lowRegion_subset_level_le hi1 hle2).trans Set.subset_union_left
            exact (dependsOnEdges_goodSite_eq_false hd hl2 hs hi1 β w).mono
              (bccVertexEdges_mono hsub)
          · refine DependsOnEdges.iInter fun u ↦ ?_
            have hsub : pastAmbient d lStar sStar iStar u.1 (yv u).1 ⊆ PastRegion yv :=
              (Set.subset_iUnion (fun u' : ↥S_top ↦
                pastAmbient d lStar sStar iStar u'.1 (yv u').1) u).trans Set.subset_union_right
            exact (dependsOnEdges_seedSite_eq hd hl2 hi1 β u.1 (yv u).1).mono
              (bccVertexEdges_mono hsub)
        have hPast_disj :
            Set.PairwiseDisjoint (↑(Finset.univ : Finset AncProd) : Set AncProd) PastEv := by
          intro yv₁ _ yv₂ _ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro ω h₁ h₂
          apply hne
          funext u
          exact Subtype.ext ((Set.mem_iInter.mp h₁.2 u).symm.trans (Set.mem_iInter.mp h₂.2 u))
        have hPast_union :
            (⋃ yv ∈ (Finset.univ : Finset AncProd), PastEv yv) =
              {ω | ∀ w ∈ S_rest, goodSite d kHat rStar lStar sStar iStar hl2 β ω w = false} := by
          ext ω
          simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, PastEv,
            Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, hrest, _⟩ w hw
            exact hrest w hw
          · intro hrest
            exact ⟨fun u ↦ ⟨seedSite d kHat rStar lStar sStar iStar hl2 β u.1 ω,
              seedSite_mem hd hl2 hs_dvd β u.1 ω⟩, hrest, fun _ ↦ rfl⟩
        have hPast_sum : ∑ yv ∈ (Finset.univ : Finset AncProd), μ.real (PastEv yv) =
            μ.real {ω | ∀ w ∈ S_rest,
              goodSite d kHat rStar lStar sStar iStar hl2 β ω w = false} := by
          rw [← hPast_union, measureReal_biUnion_finset
            (fun a ha b hb h ↦ hPast_disj ha hb h) (fun yv _ ↦ hPast_meas yv)]
        have hdisj_opt (yv : AncProd) :
            (↑(Finset.univ : Finset (Option ↥S_top)) : Set (Option ↥S_top)).PairwiseDisjoint
              (fun idx ↦ match idx with
                | none => bccVertexEdges (PastRegion yv)
                | some u => bccVertexEdges (futWedge d lStar sStar iStar hl2 u.1 (yv u).1)) := by
          intro a _ b _ hab
          have hPF (u : ↥S_top) :
              Disjoint (bccVertexEdges (PastRegion yv))
                (bccVertexEdges (futWedge d lStar sStar iStar hl2 u.1 (yv u).1)) := by
            have hsub : PastRegion yv ∩ futWedge d lStar sStar iStar hl2 u.1 (yv u).1 ⊆
                {v | bccLastCoord d v ≤ bccLastCoord d (yv u).1} := by
              intro v ⟨hvP, hvF⟩
              have hu_sum : u.1.1 + u.1.2 = mMax := (Finset.mem_filter.mp u.2).2
              have hy_lo : 2 * (mMax : ℤ) * iStar * sStar ≤ bccLastCoord d (yv u).1 := by
                have hbnd := (bccLastCoord_anchorFin_bounds hd hl2 (yv u).2).1
                rwa [← hu_sum]
              rcases hvP with hv_low | hv_u'
              · exact le_trans hv_low hy_lo
              · rw [Set.mem_iUnion] at hv_u'
                obtain ⟨u', hv_pa⟩ := hv_u'
                rcases mem_pastAmbient_iff.mp hv_pa with hv_u'low | ⟨hv_box, hv_ht⟩
                · have hu'_sum : (u'.1.1 : ℤ) + (u'.1.2 : ℤ) = (mMax : ℤ) := by
                    exact_mod_cast (Finset.mem_filter.mp u'.2).2
                  rw [hu'_sum] at hv_u'low
                  exact le_trans hv_u'low hy_lo
                · by_cases hu_eq : u' = u
                  · subst hu_eq; exact hv_ht
                  · exfalso
                    have hne_pair : u'.1 ≠ u.1 := fun h ↦ hu_eq (Subtype.ext h)
                    have hsum_eq : u'.1.1 + u'.1.2 = u.1.1 + u.1.2 :=
                      (Finset.mem_filter.mp u'.2).2.trans (Finset.mem_filter.mp u.2).2.symm
                    have hmod_eq : u'.1.1 % 8 = u.1.1 % 8 :=
                      (color16_eq_iff.mp ((hcol u'.1 (Finset.mem_filter.mp u'.2).1).trans
                        (hcol u.1 (Finset.mem_filter.mp u.2).1).symm)).2
                    exact Set.disjoint_left.mp
                      (disjoint_futBoxAround_futWedge_of_color16 hd hl_pos hi1 hl2 hne_pair
                        hsum_eq hmod_eq (yv u).1) hv_box hvF
            have hfut_ge : futWedge d lStar sStar iStar hl2 u.1 (yv u).1 ⊆
                {v | bccLastCoord d (yv u).1 ≤ bccLastCoord d v} := by
              rw [futWedge_eq_bccAxisBox hd hl2 u.1 (yv u).1]
              intro v hv
              exact (mem_bccAxisBox_iff.mp hv).2.2.1
            rw [Set.disjoint_left]
            intro ⟨s, hs_edge⟩ heP heF
            induction s using Sym2.ind with
            | _ a b =>
              have hadj : (bccGraph d).Adj a b := (bccGraph d).mem_edgeSet.mp hs_edge
              have hPab := (mem_bccVertexEdges_iff hadj).mp heP
              have hFab := (mem_bccVertexEdges_iff hadj).mp heF
              have heI : (⟨s(a, b), hs_edge⟩ : (bccGraph d).edgeSet) ∈
                  bccVertexEdges (PastRegion yv ∩ futWedge d lStar sStar iStar hl2 u.1 (yv u).1) :=
                (mem_bccVertexEdges_iff hadj).mpr ⟨⟨hPab.1, hFab.1⟩, ⟨hPab.2, hFab.2⟩⟩
              exact Set.disjoint_left.mp
                (disjoint_bccVertexEdges_lastCoord_le_ge (by omega) (bccLastCoord d (yv u).1))
                (bccVertexEdges_mono hsub heI) (bccVertexEdges_mono hfut_ge heF)
          have hFF {u₁ u₂ : ↥S_top} (hne : u₁ ≠ u₂) :
              Disjoint (bccVertexEdges (futWedge d lStar sStar iStar hl2 u₁.1 (yv u₁).1))
                (bccVertexEdges (futWedge d lStar sStar iStar hl2 u₂.1 (yv u₂).1)) := by
            refine disjoint_bccVertexEdges_of_disjoint ?_
            have hne_pair : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
            have hsum_eq : u₁.1.1 + u₁.1.2 = u₂.1.1 + u₂.1.2 :=
              (Finset.mem_filter.mp u₁.2).2.trans (Finset.mem_filter.mp u₂.2).2.symm
            have hmod_eq : u₁.1.1 % 8 = u₂.1.1 % 8 :=
              (color16_eq_iff.mp ((hcol u₁.1 (Finset.mem_filter.mp u₁.2).1).trans
                (hcol u₂.1 (Finset.mem_filter.mp u₂.2).1).symm)).2
            exact (disjoint_futBoxAround_futWedge_of_color16 hd hl_pos hi1 hl2 hne_pair
              hsum_eq hmod_eq (yv u₂).1).mono_left
              (futWedge_subset_futBoxAround hd hl2 u₁.1 (yv u₁).1)
          rcases a with _ | u₁ <;> rcases b with _ | u₂
          · exact absurd rfl hab
          · exact hPF u₂
          · exact (hPF u₁).symm
          · exact hFF fun h ↦ hab (congrArg some h)
        let Slice (yv : AncProd) : Set (BCCBondConfig d) := PastEv yv ∩ FutEv yv
        have hSlice_meas (yv : AncProd) : MeasurableSet (Slice yv) :=
          (hPast_meas yv).inter (MeasurableSet.iInter fun u ↦ hFut_meas yv u)
        have hSlice_disj :
            Set.PairwiseDisjoint (↑(Finset.univ : Finset AncProd) : Set AncProd) Slice :=
          fun a ha b hb h ↦ (hPast_disj ha hb h).mono Set.inter_subset_left Set.inter_subset_left
        have hSlice_prob (yv : AncProd) :
            μ.real (Slice yv) ≤ μ.real (PastEv yv) * (2 * etaStar) ^ S_top.card := by
          let Ev : Option ↥S_top → Set (BCCBondConfig d)
            | none => PastEv yv
            | some u => (origStep d kHat rStar lStar sStar iStar hl2 β u.1 (yv u).1)ᶜ
          have hSlice_eq : Slice yv = ⋂ idx ∈ (Finset.univ : Finset (Option ↥S_top)), Ev idx := by
            ext ω
            simp only [Slice, FutEv, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ,
              forall_true_left, Option.forall]
            rfl
          rw [hSlice_eq, bondMeasure_real_biInter_eq_prod_of_dependsOnEdges_disjoint
            (s := (Finset.univ : Finset (Option ↥S_top))) (hdisj_opt yv)
            (fun idx _ ↦ by
              cases idx with | none => exact hPast_meas yv | some u => exact hFut_meas yv u)
            (fun idx _ ↦ by
              cases idx with
              | none => exact hPast_dep yv
              | some u => exact (dependsOnEdges_origStep hd hl2 hs β u.1 (yv u).1).compl)]
          rw [Fintype.prod_option]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          calc ∏ u : ↥S_top, μ.real (origStep d kHat rStar lStar sStar iStar hl2 β u.1 (yv u).1)ᶜ
              ≤ ∏ _u : ↥S_top, (2 * etaStar) := Finset.prod_le_prod₀
                  (fun _ _ ↦ measureReal_nonneg)
                  (fun u _ ↦ (prob_origStep_compl_lt hd hk hs hcyc hl_dvd hs_dvd hi1 heps0 heps1
                    hcoupling heta hl2 (yv u).2).le)
            _ = (2 * etaStar) ^ S_top.card := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        have hAll_sub : {ω | ∀ z ∈ S, goodSite d kHat rStar lStar sStar iStar hl2 β ω z = false} ⊆
            ⋃ yv ∈ (Finset.univ : Finset AncProd), Slice yv := by
          intro ω hω
          refine Set.mem_iUnion₂.mpr ⟨fun u ↦ ⟨seedSite d kHat rStar lStar sStar iStar hl2 β u.1 ω,
            seedSite_mem hd hl2 hs_dvd β u.1 ω⟩, Finset.mem_univ _, ?_⟩
          refine ⟨⟨Set.mem_iInter₂.mpr fun w hw ↦ hω w (Finset.mem_filter.mp hw).1,
            Set.mem_iInter.mpr fun _ ↦ rfl⟩, Set.mem_iInter.mpr fun u ↦ ?_⟩
          have hbad := hω u.1 (Finset.mem_filter.mp u.2).1
          exact goodSite_eq_false_iff.mp hbad
        have hih := ih S_rest.card hrest_lt S_rest le_rfl c fun w hw ↦
          hcol w (Finset.mem_filter.mp hw).1
        calc μ.real {ω | ∀ z ∈ S, goodSite d kHat rStar lStar sStar iStar hl2 β ω z = false}
            ≤ μ.real (⋃ yv ∈ (Finset.univ : Finset AncProd), Slice yv) :=
              measureReal_mono hAll_sub (measure_ne_top μ _)
          _ = ∑ yv ∈ (Finset.univ : Finset AncProd), μ.real (Slice yv) :=
              measureReal_biUnion_finset hSlice_disj fun yv _ ↦ hSlice_meas yv
          _ ≤ ∑ yv ∈ (Finset.univ : Finset AncProd),
                μ.real (PastEv yv) * (2 * etaStar) ^ S_top.card :=
              Finset.sum_le_sum fun yv _ ↦ hSlice_prob yv
          _ = μ.real {ω | ∀ w ∈ S_rest,
                goodSite d kHat rStar lStar sStar iStar hl2 β ω w = false} *
                (2 * etaStar) ^ S_top.card := by
              rw [← Finset.sum_mul, hPast_sum]
          _ ≤ (2 * etaStar) ^ S_rest.card * (2 * etaStar) ^ S_top.card :=
              mul_le_mul_of_nonneg_right hih (pow_nonneg (by positivity) _)
          _ = (2 * etaStar) ^ S.card := by rw [← pow_add, hcard_sum]
  -- Step 2: Peierls contour sum over `anchorDualContours (m + 2)`.
  let S_inf : Set (BCCBondConfig d) :=
    goodSite d kHat rStar lStar sStar iStar hl2 β ⁻¹' orientedInfEvent
  have hSinf_meas : MeasurableSet S_inf :=
    (measurable_goodSite hd hl2 hs_dvd β) measurableSet_orientedInfEvent
  let closedEv (S : Finset (ℕ × ℕ)) : Set (BCCBondConfig d) :=
    {ω | ∀ z ∈ S, goodSite d kHat rStar lStar sStar iStar hl2 β ω z = false}
  let rowEv (m : ℕ) : Set (BCCBondConfig d) :=
    ⋃ c ∈ anchorDualContours (m + 2), closedEv (contourClosedSites c)
  have hcov : S_infᶜ ⊆ {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω (0, 0) = false} ∪
      ⋃ m : ℕ, rowEv m := by
    intro ω hω
    cases h0 : goodSite d kHat rStar lStar sStar iStar hl2 β ω (0, 0)
    · exact Or.inl h0
    · obtain ⟨k, c, hk2, hc, hcl⟩ := exists_anchorDualContour_closed_of_finite_orientedWetCluster
        h0 (Set.not_infinite.mp (by simpa [S_inf, mem_orientedInfEvent_iff] using hω))
      exact Or.inr (Set.mem_iUnion.mpr ⟨k - 2, Set.mem_iUnion₂.mpr
        ⟨c, by rwa [show k - 2 + 2 = k by omega], hcl⟩⟩)
  have h2η_eq : 2 * etaStar = eps0 ^ 32 := by dsimp only [etaStar, eps0]; ring
  have hrow_prob (m : ℕ) :
      μ (rowEv m) ≤ ENNReal.ofReal ((1 / 4 : ℝ) * (16 * eps0) ^ (m + 2)) := by
    let F := (finite_anchorDualContours' (m + 2)).toFinset
    rw [show rowEv m = ⋃ c ∈ F, closedEv (contourClosedSites c) by simp [rowEv, F]]
    refine (measure_biUnion_finset_le F fun c ↦ closedEv (contourClosedSites c)).trans
      ((Finset.sum_le_sum fun c hcF ↦ (?_ : μ _ ≤ ENNReal.ofReal (eps0 ^ (m + 2)))).trans ?_)
    · have hc_mem : c ∈ anchorDualContours (m + 2) := (Set.Finite.mem_toFinset _).mp hcF
      obtain ⟨col, hcol_card⟩ := exists_color16_card_ge (contourClosedSites c)
      let S_col := (contourClosedSites c).filter fun z ↦ color16 z = col
      have hsub : closedEv (contourClosedSites c) ⊆ closedEv S_col :=
        fun ω h z hz ↦ h z (Finset.mem_filter.mp hz).1
      have hcard_ge : m + 2 ≤ 32 * S_col.card := by
        have h1 := le_two_mul_card_contourClosedSites hc_mem
        dsimp only [S_col] at hcol_card ⊢; omega
      have hbound : μ.real (closedEv (contourClosedSites c)) ≤ eps0 ^ (m + 2) := by
        calc μ.real (closedEv (contourClosedSites c))
            ≤ μ.real (closedEv S_col) := measureReal_mono hsub (measure_ne_top μ _)
          _ ≤ (2 * etaStar) ^ S_col.card :=
              hmono_bound S_col.card S_col le_rfl col fun z hz ↦ (Finset.mem_filter.mp hz).2
          _ = eps0 ^ (32 * S_col.card) := by rw [h2η_eq, pow_mul]
          _ ≤ eps0 ^ (m + 2) := pow_le_pow_of_le_one heps0_pos.le (by norm_num [eps0])
              hcard_ge
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hbound
    · rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hcard : F.card ≤ 4 ^ (2 * (m + 2) - 1) :=
        Set.ncard_coe_finset F ▸ (Set.Finite.coe_toFinset _).symm ▸ ncard_anchorDualContours_le _
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (pow_nonneg heps0_pos.le _)).trans_eq ?_)
      push_cast
      rw [show (4 : ℝ) ^ (2 * (m + 2) - 1) = (1 / 4 : ℝ) * (16 : ℝ) ^ (m + 2) by
        rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, show (16 : ℝ) = 4 ^ 2 by norm_num,
          ← pow_mul, show 2 * (m + 2) = 2 * m + 3 + 1 by omega, pow_succ']; ring, mul_pow]
      ring
  have h0_prob :
      μ {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω (0, 0) = false} ≤
        ENNReal.ofReal (2 * etaStar) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hmono_bound 1 {(0, 0)} (by simp) (color16 (0, 0)) (by simp)
    simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using h1
  have h16e : (16 : ℝ) * eps0 = 1 / 2 := by dsimp [eps0]; norm_num
  have hsumm : Summable fun m : ℕ ↦ (1 / 4 : ℝ) * (16 * eps0) ^ (m + 2) := by
    rw [h16e]
    exact ((summable_nat_add_iff 2).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left (1 / 4 : ℝ)
  have htsum_eq : (∑' m : ℕ, (1 / 4 : ℝ) * (16 * eps0) ^ (m + 2)) = 1 / 8 := by
    rw [h16e, tsum_mul_left]
    have hpow : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) =
        fun m : ℕ ↦ (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m := by
      funext m; rw [pow_add, mul_comm]
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hunion_le : μ (⋃ m : ℕ, rowEv m) ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    refine (measure_iUnion_le rowEv).trans ((tsum_le_tsum hrow_prob).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm, htsum_eq]
  have h2eta_le : 2 * etaStar ≤ 1 / 32 := by
    rw [h2η_eq]
    exact (pow_le_pow_of_le_one heps0_pos.le (by norm_num [eps0])
      (by omega : 1 ≤ 32)).trans_eq (by norm_num [eps0])
  have hcompl_le : μ S_infᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    calc μ S_infᶜ
        ≤ μ ({ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω (0, 0) = false} ∪
              ⋃ m : ℕ, rowEv m) := measure_mono hcov
      _ ≤ μ {ω | goodSite d kHat rStar lStar sStar iStar hl2 β ω (0, 0) = false} +
            μ (⋃ m : ℕ, rowEv m) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * etaStar) + ENNReal.ofReal (1 / 8 : ℝ) := add_le_add h0_prob hunion_le
      _ = ENNReal.ofReal (2 * etaStar + 1 / 8) :=
          (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hcompl_real : μ.real S_infᶜ ≤ 1 / 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hcompl_le
  rw [probReal_compl_eq_one_sub hSinf_meas] at hcompl_real
  linarith

/-- Under the local seed-to-seed strict-top coupling at $q$ with $1 - (1/32)^{32}/2 \le
(1 - \epsilon^*)^4$, the $\beta$-backbend cluster of $B([-r^*, r^*]^{d-1} \times 0)$ inside
the $2$-dimensional half-slab $\mathbb{Q}_{2l^*}^2$ is infinite with positive probability. -/
theorem bccHalfSlab_two_survival_pos_of_coupling {d kHat rStar lStar sStar : ℕ}
    (hd : 2 ≤ d) (hk : 0 < kHat) (hl_pos : 0 < lStar) (hs : 0 < sStar) (hrl : rStar ≤ 2 * lStar)
    (hl2 : (2 : ℤ) ∣ (lStar : ℤ)) (hl_dvd : (2 * kHat) ∣ lStar) (hs_dvd : (2 * kHat) ∣ sStar)
    {β : BackbendSeq} (hcyc : IsKCyclic kHat β)
    {q : unitInterval} {epsStar : ℝ} (heps0 : 0 < epsStar) (heps1 : epsStar < 1)
    (hcoupling : ∀ x ∈ bccAxisBox d lStar 0 0 0 0, 1 - epsStar < ((bccGraph d).bondMeasure q).real
      {ω | ∃ z ∈ bccAxisBox d lStar lStar (2 * lStar) sStar (2 * sStar),
        (2 * kHat : ℤ) ∣ bccLastCoord d z ∧ bccTranslateSet (bccSeedBox d rStar) z ⊆
          bccStrictTopCluster ω β
            (bccAxisBox d (2 * lStar) (-lStar) (3 * lStar) 0 (bccLastCoord d z))
            (bccTranslateSet (bccSeedBox d rStar) x)})
    (heta : 1 - (1 / 32 : ℝ) ^ 32 / 2 ≤ (1 - epsStar) ^ 4) :
    0 < ((bccGraph d).bondMeasure q).real
      {ω | (bccBackbendCluster ω β (bccHalfSlab d 2 (2 * lStar))
        (bccSeedBox d rStar)).Infinite} := by
  have hge := prob_goodSite_orientedInfEvent_ge_half (iStar := 2) hd hk hl_pos hs le_rfl hl2
    hl_dvd hs_dvd hcyc heps0 heps1 hcoupling heta
  have hsub : goodSite d kHat rStar lStar sStar 2 hl2 β ⁻¹' orientedInfEvent ⊆
      {ω | (bccBackbendCluster ω β (bccHalfSlab d 2 (2 * lStar))
        (bccSeedBox d rStar)).Infinite} := fun _ hω ↦
    infinite_backbendCluster_of_orientedInf hd hs le_rfl hrl hl2 hs_dvd hcyc hω
  exact lt_of_lt_of_le (by norm_num)
    (hge.trans (measureReal_mono hsub (measure_ne_top _ _)))

end PeierlsBound

end Papers.arxiv_2108_10025
