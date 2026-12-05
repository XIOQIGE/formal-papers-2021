module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "The chromatic number of a
   two families of generalized Kneser graphs related to finite generalized quadrangles and
   finite projective 3-spaces", arXiv:2102.06688, https://arxiv.org/abs/2102.06688. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06688.GQMaximal

/-!
# Main Theorems for Finite Thick Generalized Quadrangles (Corollary 2.2 and Theorem 1.3)

This module proves Corollary 2.2 and Theorem 1.3 (`mainGQ`) of Metsch (`arXiv:2102.06688`) for the
chamber opposition graph `gqOppGraph blocks` of a finite thick generalized quadrangle of order
`(s, t)` (`s, t ≥ 2`).
-/

namespace Papers.arxiv_2102_06688

open BlockIncidence

public section

variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

private lemma exists_le_maximal_indep [IsGeneralizedQuadrangle blocks s t]
    {X : Set (GQChamber blocks)} (hX : (gqOppGraph blocks).IsIndepSet X) :
    ∃ M : Set (GQChamber blocks), X ⊆ M ∧ Maximal (gqOppGraph blocks).IsIndepSet M := by
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  have _ : Finite (GQChamber blocks) := inferInstance
  exact Finite.exists_le_maximal hX

private lemma isIndepSet_ncard_le_gq [IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) {X : Set (GQChamber blocks)}
    (hX : (gqOppGraph blocks).IsIndepSet X) :
    X.ncard ≤ (s + 1) * (t + 1) := by
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  have _ : Finite (GQChamber blocks) := inferInstance
  obtain ⟨M, hXM, hM⟩ := exists_le_maximal_indep (s := s) (t := t) hX
  have hle : X.ncard ≤ M.ncard := Set.ncard_le_ncard hXM (Set.toFinite _)
  have hMle := (theorem_2_1_gq_maximal hs ht hM).1
  rw [Nat.mul_comm] at hMle
  exact hle.trans hMle

/-- **Corollary 2.2(a)**: The independence number of the chamber opposition graph of a finite
thick generalized quadrangle of order `(s, t)` is `(s + 1)(t + 1)`. -/
theorem corollary_2_2_a [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (gqOppGraph blocks).indepNum = (s + 1) * (t + 1) := by
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  have _ : Finite (GQChamber blocks) := inferInstance
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (gqOppGraph blocks).exists_isNIndepSet_indepNum
    rw [← hS.2, ← Set.ncard_coe_finset S]
    exact isIndepSet_ncard_le_gq hs ht hS.1
  · obtain ⟨l₀, _⟩ := hQ.lines_nonempty
    have hcard_l : 0 < (blocks l₀).card := by rw [hQ.card_lines l₀]; omega
    obtain ⟨p₀, _⟩ := Finset.card_pos.mp hcard_l
    let S : Finset (GQChamber blocks) := (Set.toFinite (gqPointStar blocks p₀)).toFinset
    have hS_coe : (S : Set (GQChamber blocks)) = gqPointStar blocks p₀ :=
      Set.Finite.coe_toFinset _
    have hS_indep : (gqOppGraph blocks).IsIndepSet (S : Set (GQChamber blocks)) :=
      hS_coe ▸ isIndepSet_gqPointStar blocks p₀
    have hS_card : S.card = (s + 1) * (t + 1) := by
      rw [← Set.ncard_coe_finset, hS_coe, ncard_gqPointStar (s := s) (t := t) p₀]
    rw [← hS_card]
    exact hS_indep.card_le_indepNum

private lemma le_of_colorable_gq [IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) {c : ℕ} (hc : (gqOppGraph blocks).Colorable c) :
    s * t + 1 ≤ c := by
  classical
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  have _ : Finite (GQChamber blocks) := inferInstance
  have _ : Fintype (GQChamber blocks) := Fintype.ofFinite _
  obtain ⟨φ⟩ := hc
  let F : Fin c → Finset (GQChamber blocks) := fun i => Finset.univ.filter (fun x => φ x = i)
  have hcover : (Finset.univ : Finset (GQChamber blocks)) ⊆ Finset.univ.biUnion F := by
    intro x _
    exact Finset.mem_biUnion.mpr
      ⟨φ x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hle_sum : (Finset.univ : Finset (GQChamber blocks)).card ≤ ∑ i : Fin c, (F i).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hFi_le : ∀ i : Fin c, (F i).card ≤ (s + 1) * (t + 1) := by
    intro i
    rw [← Set.ncard_coe_finset]
    apply isIndepSet_ncard_le_gq hs ht
    intro x hx y hy _ hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact φ.valid hadj (hx.2.trans hy.2.symm)
  have hsum_le : ∑ i : Fin c, (F i).card ≤ c * ((s + 1) * (t + 1)) := by
    calc ∑ i : Fin c, (F i).card
        ≤ ∑ _i : Fin c, ((s + 1) * (t + 1)) := Finset.sum_le_sum fun i _ => hFi_le i
      _ = c * ((s + 1) * (t + 1)) := by simp
  have huniv : (Finset.univ : Finset (GQChamber blocks)).card =
      (s + 1) * (t + 1) * (s * t + 1) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_gqChamber (blocks := blocks) (s := s) (t := t)]
  have htot : (s * t + 1) * ((s + 1) * (t + 1)) ≤ c * ((s + 1) * (t + 1)) := by
    nlinarith [hle_sum, hsum_le, huniv]
  exact Nat.le_of_mul_le_mul_right htot (by positivity)

/-- **Corollary 2.2(b)**: The chromatic number of the chamber opposition graph of a finite
thick generalized quadrangle of order `(s, t)` is at least `s * t + 1`. -/
theorem corollary_2_2_b [IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ((s * t + 1 : ℕ) : ℕ∞) ≤ (gqOppGraph blocks).chromaticNumber := by
  cases hchi : (gqOppGraph blocks).chromaticNumber with
  | top => exact le_top
  | coe c =>
    have hcol : (gqOppGraph blocks).Colorable c :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp hchi.le
    exact_mod_cast le_of_colorable_gq hs ht hcol

private lemma colorable_of_exists_isOvoid [IsGeneralizedQuadrangle blocks s t]
    {O : Finset P} (hO : IsOvoid blocks O) :
    (gqOppGraph blocks).Colorable (s * t + 1) := by
  classical
  have hOcard : O.card = s * t + 1 := IsGeneralizedQuadrangle.card_eq_of_isOvoid hO
  let e : O ≃ Fin (s * t + 1) := Fintype.equivFinOfCardEq (by simp [hOcard])
  have hcov : ∀ c : GQChamber blocks, ∃ p : O, p.1 ∈ blocks c.line := by
    intro c
    obtain ⟨p, ⟨hpO, hpl⟩, _⟩ := hO c.line
    exact ⟨⟨p, hpO⟩, hpl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun c => e (Classical.choose (hcov c))) ?_⟩
  intro c₁ c₂ hadj hcol
  have hp : Classical.choose (hcov c₁) = Classical.choose (hcov c₂) := e.injective hcol
  have h1 := Classical.choose_spec (hcov c₁)
  have h2 := Classical.choose_spec (hcov c₂)
  rw [← hp] at h2
  rw [gqOppGraph_adj] at hadj
  exact Finset.disjoint_left.mp hadj.1 h1 h2

private lemma colorable_of_exists_isSpread [IsGeneralizedQuadrangle blocks s t]
    {S : Finset L} (hS : IsSpread blocks S) :
    (gqOppGraph blocks).Colorable (s * t + 1) := by
  classical
  have hScard : S.card = s * t + 1 := IsGeneralizedQuadrangle.card_eq_of_isSpread hS
  let e : S ≃ Fin (s * t + 1) := Fintype.equivFinOfCardEq (by simp [hScard])
  have hcov : ∀ c : GQChamber blocks, ∃ l : S, c.point ∈ blocks l.1 := by
    intro c
    obtain ⟨l, ⟨hlS, hcl⟩, _⟩ := hS c.point
    exact ⟨⟨l, hlS⟩, hcl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun c => e (Classical.choose (hcov c))) ?_⟩
  intro c₁ c₂ hadj hcol
  have hl : Classical.choose (hcov c₁) = Classical.choose (hcov c₂) := e.injective hcol
  have h1 := Classical.choose_spec (hcov c₁)
  have h2 := Classical.choose_spec (hcov c₂)
  rw [← hl] at h2
  rw [gqOppGraph_adj] at hadj
  exact hadj.2 ⟨(Classical.choose (hcov c₁)).1, h1, h2⟩

/-- **Corollary 2.2(c)**: The chromatic number of the chamber opposition graph of a finite
thick generalized quadrangle of order `(s, t)` equals `s * t + 1` if and only if the quadrangle
possesses an ovoid or a spread. -/
theorem corollary_2_2_c [hQ : IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (gqOppGraph blocks).chromaticNumber = ((s * t + 1 : ℕ) : ℕ∞) ↔
      (∃ O : Finset P, IsOvoid blocks O) ∨ (∃ S : Finset L, IsSpread blocks S) := by
  classical
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  have _ : Finite (GQChamber blocks) := inferInstance
  have _ : Fintype (GQChamber blocks) := Fintype.ofFinite _
  constructor
  · intro hchi
    by_cases h22 : s = 2 ∧ t = 2
    · rcases h22 with ⟨rfl, rfl⟩
      exact Or.inl (IsGeneralizedQuadrangle.exists_isOvoid_of_two_two (blocks := blocks))
    · have hcol : (gqOppGraph blocks).Colorable (s * t + 1) := by
        have hle : (gqOppGraph blocks).chromaticNumber ≤ ((s * t + 1 : ℕ) : ℕ∞) := hchi.le
        exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
      obtain ⟨φ⟩ := hcol
      let F : Fin (s * t + 1) → Set (GQChamber blocks) := fun i => {x | φ x = i}
      have hFi_indep : ∀ i, (gqOppGraph blocks).IsIndepSet (F i) := fun i x hx y hy _ hadj =>
        φ.valid hadj (hx.trans hy.symm)
      have hFi_le : ∀ i, (F i).ncard ≤ (s + 1) * (t + 1) := fun i =>
        isIndepSet_ncard_le_gq hs ht (hFi_indep i)
      have hFi_disj : ∀ i j, i ≠ j → Disjoint (F i) (F j) := fun i j hij =>
        Set.disjoint_left.mpr fun x hxi hxj => hij (hxi.symm.trans hxj)
      have hsum_eq : ∑ i : Fin (s * t + 1), (F i).ncard =
          (s + 1) * (t + 1) * (s * t + 1) := by
        have hcard_eq : ∀ i : Fin (s * t + 1),
            (F i).ncard = (Finset.univ.filter (fun x : GQChamber blocks => φ x = i)).card := by
          intro i
          rw [← Set.ncard_coe_finset]
          congr 1; ext x; simp [F]
        simp_rw [hcard_eq]
        rw [← Finset.card_biUnion (fun i _ j _ hij => Finset.disjoint_left.mpr fun x hxi hxj =>
          hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2))]
        have hbi : (Finset.univ.biUnion
            (fun i : Fin (s * t + 1) => Finset.univ.filter (fun x : GQChamber blocks => φ x = i))) =
            Finset.univ := by
          ext x; simp
        rw [hbi, Finset.card_univ, ← Nat.card_eq_fintype_card,
          natCard_gqChamber (blocks := blocks) (s := s) (t := t)]
      have hFi_eq : ∀ i : Fin (s * t + 1), (F i).ncard = (s + 1) * (t + 1) := by
        intro i
        by_contra hne
        have hlt : (F i).ncard < (s + 1) * (t + 1) := lt_of_le_of_ne (hFi_le i) hne
        have hstrict : ∑ j : Fin (s * t + 1), (F j).ncard <
            ∑ _j : Fin (s * t + 1), ((s + 1) * (t + 1)) :=
          Finset.sum_lt_sum (fun j _ => hFi_le j) ⟨i, Finset.mem_univ i, hlt⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
        nlinarith [hsum_eq, hstrict]
      have hFi_star : ∀ i : Fin (s * t + 1),
          (∃ p : P, F i = gqPointStar blocks p) ∨ (∃ l : L, F i = gqLineStar blocks l) := by
        intro i
        obtain ⟨M, hFM, hM⟩ := exists_le_maximal_indep (s := s) (t := t) (hFi_indep i)
        have hM_le := (theorem_2_1_gq_maximal hs ht hM).1
        have hF_le_M : (F i).ncard ≤ M.ncard := Set.ncard_le_ncard hFM (Set.toFinite _)
        have hM_eq : M.ncard = (t + 1) * (s + 1) := by
          have := hFi_eq i; nlinarith
        have hF_eq_M : F i = M :=
          Set.eq_of_subset_of_ncard_le hFM (by rw [hFi_eq i, hM_eq, Nat.mul_comm]) (Set.toFinite _)
        rcases (theorem_2_1_gq_maximal hs ht hM).2.1 hM_eq with hp | hl | ⟨rfl, rfl, _⟩
        · exact Or.inl (hF_eq_M ▸ hp)
        · exact Or.inr (hF_eq_M ▸ hl)
        · exact False.elim (h22 ⟨rfl, rfl⟩)
      have hall_or : (∀ i : Fin (s * t + 1), ∃ p : P, F i = gqPointStar blocks p) ∨
          (∀ i : Fin (s * t + 1), ∃ l : L, F i = gqLineStar blocks l) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hboth
        rcases hFi_star i with ⟨p, hp⟩ | ⟨l, hl⟩
        · exact hi p hp
        · rcases hFi_star j with ⟨p, hp⟩ | ⟨l', hl'⟩
          · have hij : i ≠ j := fun h => hi p (h ▸ hp)
            have hdisj := hFi_disj i j hij
            rw [hl, hp] at hdisj
            obtain ⟨c, hcp, hcl⟩ := gqPointStar_inter_gqLineStar_nonempty (blocks := blocks)
              (s := s) (t := t) p l
            exact Set.disjoint_left.mp hdisj hcl hcp
          · exact hj l' hl'
      rcases hall_or with hpts | hlns
      · left
        choose x hx using hpts
        have hx_inj : Function.Injective x := fun i j hij => by
          by_contra hne
          have hdisj := hFi_disj i j hne
          rw [hx i, hx j, hij] at hdisj
          have hne_star : (gqPointStar blocks (x j)).Nonempty := by
            rw [← Set.ncard_pos (Set.toFinite _), ncard_gqPointStar (s := s) (t := t)]
            positivity
          obtain ⟨c, hc⟩ := hne_star
          exact Set.disjoint_left.mp hdisj hc hc
        let O : Finset P := Finset.univ.image x
        refine ⟨O, ?_⟩
        rw [← IsGeneralizedQuadrangle.isNIndepSet_iff_isOvoid (blocks := blocks) (s := s) (t := t)]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab hadj
          rw [Finset.mem_coe, Finset.mem_image] at ha hb
          obtain ⟨i, _, rfl⟩ := ha
          obtain ⟨j, _, rfl⟩ := hb
          have hij : i ≠ j := fun h => hab (by rw [h])
          have hdisj := hFi_disj i j hij
          rw [hx i, hx j] at hdisj
          exact ((disjoint_gqPointStar_iff (blocks := blocks)).mp hdisj)
            ((BlockIncidence.collinearityGraph_adj blocks _ _).mp hadj).2
        · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
      · right
        choose x hx using hlns
        have hx_inj : Function.Injective x := fun i j hij => by
          by_contra hne
          have hdisj := hFi_disj i j hne
          rw [hx i, hx j, hij] at hdisj
          have hne_star : (gqLineStar blocks (x j)).Nonempty := by
            rw [← Set.ncard_pos (Set.toFinite _), ncard_gqLineStar (s := s) (t := t)]
            positivity
          obtain ⟨c, hc⟩ := hne_star
          exact Set.disjoint_left.mp hdisj hc hc
        let S : Finset L := Finset.univ.image x
        have hS_disj : Set.PairwiseDisjoint (S : Set L) blocks := by
          intro l₁ hl₁ l₂ hl₂ hne
          rw [Finset.mem_coe, Finset.mem_image] at hl₁ hl₂
          obtain ⟨i, _, rfl⟩ := hl₁
          obtain ⟨j, _, rfl⟩ := hl₂
          have hij : i ≠ j := fun h => hne (by rw [h])
          have hdisj := hFi_disj i j hij
          rw [hx i, hx j] at hdisj
          exact (disjoint_gqLineStar_iff (blocks := blocks)).mp hdisj
        have hScard : S.card = s * t + 1 := by
          rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
        have _ : Fintype P := Fintype.ofFinite P
        have hbi_card : (S.biUnion blocks).card = Fintype.card P := by
          rw [Finset.card_biUnion hS_disj]
          have hsum : ∑ l ∈ S, (blocks l).card = S.card * (s + 1) := by
            simp_rw [hQ.card_lines, Finset.sum_const, smul_eq_mul]
          rw [hsum, hScard, ← Nat.card_eq_fintype_card]
          have hP := IsGeneralizedQuadrangle.card_points_eq (blocks := blocks) (s := s) (t := t)
          rw [← Nat.card_eq_fintype_card] at hP
          rw [hP, Nat.mul_comm]
        have hbi_eq : S.biUnion blocks = Finset.univ :=
          Finset.eq_univ_of_card _ hbi_card
        refine ⟨S, fun p => ?_⟩
        have hp : p ∈ S.biUnion blocks := by rw [hbi_eq]; exact Finset.mem_univ p
        obtain ⟨l, hlS, hpl⟩ := Finset.mem_biUnion.mp hp
        refine ⟨l, ⟨hlS, hpl⟩, fun l' ⟨hl'S, hpl'⟩ => ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hS_disj hl'S hlS hne) hpl' hpl
  · rintro (⟨O, hO⟩ | ⟨S, hS⟩)
    · exact le_antisymm
        (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_of_exists_isOvoid hO))
        (corollary_2_2_b hs ht)
    · exact le_antisymm
        (SimpleGraph.chromaticNumber_le_iff_colorable.mpr (colorable_of_exists_isSpread hS))
        (corollary_2_2_b hs ht)

/-- **Corollary 2.2** (combined statement, `main.tex` lines 158–166). -/
theorem corollary_2_2 [IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (gqOppGraph blocks).indepNum = (s + 1) * (t + 1) ∧
    ((s * t + 1 : ℕ) : ℕ∞) ≤ (gqOppGraph blocks).chromaticNumber ∧
    ((gqOppGraph blocks).chromaticNumber = ((s * t + 1 : ℕ) : ℕ∞) ↔
      (∃ O : Finset P, IsOvoid blocks O) ∨ (∃ S : Finset L, IsSpread blocks S)) :=
  ⟨corollary_2_2_a hs ht, corollary_2_2_b hs ht, corollary_2_2_c hs ht⟩

/-- **Theorem 1.3 (`mainGQ`)**: Independence number, classification of largest independent sets,
Hilton-Milner bound for non-maximum maximal independent sets, and chromatic number criterion for
the chamber opposition graph of any finite thick generalized quadrangle of order `(s, t)`. -/
theorem theorem_1_3_mainGQ [IsGeneralizedQuadrangle blocks s t]
    (hs : 2 ≤ s) (ht : 2 ≤ t) :
    (gqOppGraph blocks).indepNum = (s + 1) * (t + 1) ∧
    (∀ X : Set (GQChamber blocks),
      ((gqOppGraph blocks).IsIndepSet X ∧ X.ncard = (s + 1) * (t + 1)) ↔
        (∃ p : P, X = gqPointStar blocks p) ∨
        (∃ l : L, X = gqLineStar blocks l) ∨
        (s = 2 ∧ t = 2 ∧ ∃ T : Finset P,
          IsThreeByThreeGrid blocks T ∧ X = gqGridChamberSet blocks T)) ∧
    (∀ X : Set (GQChamber blocks),
      Maximal (gqOppGraph blocks).IsIndepSet X →
      X.ncard < (s + 1) * (t + 1) →
      X.ncard ≤ max (1 + s + 2 * t) (1 + t + 2 * s)) ∧
    (((∃ O : Finset P, IsOvoid blocks O) ∨ (∃ S : Finset L, IsSpread blocks S) →
        (gqOppGraph blocks).chromaticNumber = ((s * t + 1 : ℕ) : ℕ∞)) ∧
      (¬ ((∃ O : Finset P, IsOvoid blocks O) ∨ (∃ S : Finset L, IsSpread blocks S)) →
        ((s * t + 2 : ℕ) : ℕ∞) ≤ (gqOppGraph blocks).chromaticNumber)) := by
  have _ : Finite P := IsGeneralizedQuadrangle.finite_points (blocks := blocks) (s := s) (t := t)
  have _ : Finite (GQChamber blocks) := inferInstance
  refine ⟨corollary_2_2_a hs ht, ?_, ?_, (corollary_2_2_c hs ht).mpr, ?_⟩
  · intro X
    constructor
    · rintro ⟨hX, hcard⟩
      obtain ⟨M, hXM, hM⟩ := exists_le_maximal_indep (s := s) (t := t) hX
      have hM_le := (theorem_2_1_gq_maximal hs ht hM).1
      have hX_le_M : X.ncard ≤ M.ncard := Set.ncard_le_ncard hXM (Set.toFinite _)
      have hM_eq : M.ncard = (t + 1) * (s + 1) := by nlinarith
      have hX_eq_M : X = M :=
        Set.eq_of_subset_of_ncard_le hXM (by rw [hcard, hM_eq, Nat.mul_comm]) (Set.toFinite _)
      rw [hX_eq_M]
      exact (theorem_2_1_gq_maximal hs ht hM).2.1 hM_eq
    · rintro (⟨p, rfl⟩ | ⟨l, rfl⟩ | ⟨rfl, rfl, T, hT, rfl⟩)
      · exact ⟨isIndepSet_gqPointStar blocks p, ncard_gqPointStar (s := s) (t := t) p⟩
      · exact ⟨isIndepSet_gqLineStar blocks l, ncard_gqLineStar (s := s) (t := t) l⟩
      · exact ⟨isIndepSet_gqGridChamberSet hT, ncard_gqGridChamberSet hT⟩
  · intro X hX hlt
    exact (theorem_2_1_gq_maximal hs ht hX).2.2 (by rw [Nat.mul_comm]; exact ne_of_lt hlt)
  · intro hno
    have hge := corollary_2_2_b (blocks := blocks) (s := s) (t := t) hs ht
    have hne : (gqOppGraph blocks).chromaticNumber ≠ ((s * t + 1 : ℕ) : ℕ∞) :=
      fun heq => hno ((corollary_2_2_c hs ht).mp heq)
    have hgt : ((s * t + 1 : ℕ) : ℕ∞) < (gqOppGraph blocks).chromaticNumber :=
      lt_of_le_of_ne hge hne.symm
    cases hchi : (gqOppGraph blocks).chromaticNumber with
    | top => exact le_top
    | coe n =>
      rw [hchi] at hgt
      norm_cast at hgt ⊢

end

end Papers.arxiv_2102_06688
