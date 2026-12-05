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

public import Papers.arxiv_2102_06688.KleinQuadric
public import Papers.arxiv_2102_06688.PGStability

/-!
# Corollary 3.8: Chamber Stability on the Hyperbolic Quadric $Q^+(5, q)$

This module transports Theorem 3.1 (`theorem_3_1_stabilityA3`), Corollary 3.7
(`corollary_3_7_stability`), and Theorem 1.1(a) (`theorem_1_1_a`) from $\mathrm{PG}(3, F)$ to
the hyperbolic quadric $Q^+(5, F)$ via the characteristic-free Klein correspondence graph
isomorphism `kleinChamberGraphIso`, yielding Corollary 3.8 of Metsch (`arXiv:2102.06688`).
-/

namespace Papers.arxiv_2102_06688

public section

variable {F : Type*} [Field F]

/-- Transport of Erdős–Ko–Rado stability for `PG(3, F)` chambers to `Q⁺(5, F)` chambers via
`kleinChamberGraphIso`. -/
private lemma qPlusFive_stability_of_pg
    (hPG : ∀ X : Set (PGChamber F (Fin 4 → F)),
      (pgOppGraph F (Fin 4 → F)).IsIndepSet X →
      X.ncard ≤ (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ∧
        (X.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ↔
          (∃ P : Submodule F (Fin 4 → F), Module.finrank F P = 1 ∧ X = pgPointStar P) ∨
          (∃ π : Submodule F (Fin 4 → F), Module.finrank F π = 3 ∧ X = pgPlaneStar π)))
    {Y : Set (QPlusFiveChamber F)} (hY : (qPlusFiveOppGraph F).IsIndepSet Y) :
    Y.ncard ≤ (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ∧
      (Y.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ↔
        ∃ W : QPlusFivePlane F, Y = qPlusFivePlaneStar W) := by
  let e := kleinChamberGraphIso F
  let X : Set (PGChamber F (Fin 4 → F)) := e.symm '' Y
  have hX_indep : (pgOppGraph F (Fin 4 → F)).IsIndepSet X := by
    rintro x₁ ⟨y₁, hy₁, rfl⟩ x₂ ⟨y₂, hy₂, rfl⟩ hne hadj
    exact hY hy₁ hy₂ (fun h ↦ hne (congr_arg e.symm h)) (e.symm.map_rel_iff.mp hadj)
  have hY_eq : e '' X = Y := by
    ext y; refine ⟨fun ⟨_, ⟨y', hy', rfl⟩, hy⟩ ↦ hy ▸ by simpa [e] using hy',
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hcard : Y.ncard = X.ncard := by rw [← hY_eq, Set.ncard_image_of_injective _ e.injective]
  obtain ⟨hle, heq⟩ := hPG X hX_indep
  refine ⟨hcard ▸ hle, ?_⟩
  rw [hcard, heq]
  constructor
  · rintro (⟨P, hP, hX⟩ | ⟨π, hπ, hX⟩)
    · exact ⟨(kleinPointToLatin ⟨P, hP⟩).1,
        by rw [← hY_eq, hX]; exact image_pgPointStar_kleinChamberGraphIso F ⟨P, hP⟩⟩
    · exact ⟨(kleinPlaneToGreek ⟨π, hπ⟩).1,
        by rw [← hY_eq, hX]; exact image_pgPlaneStar_kleinChamberGraphIso F ⟨π, hπ⟩⟩
  · rintro ⟨W, hYW⟩
    rcases exists_pgStar_image_eq_qPlusFivePlaneStar F W with ⟨P, hP, himg⟩ | ⟨π, hπ, himg⟩
    · exact Or.inl ⟨P, hP, e.injective.image_injective (hY_eq.trans (hYW.trans himg.symm))⟩
    · exact Or.inr ⟨π, hπ, e.injective.image_injective (hY_eq.trans (hYW.trans himg.symm))⟩

variable [Finite F]

/-- Cardinality of a plane chamber set `qPlusFivePlaneStar W` over a finite field `F`. -/
theorem ncard_qPlusFivePlaneStar (W : QPlusFivePlane F) :
    (qPlusFivePlaneStar W).ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  rcases exists_pgStar_image_eq_qPlusFivePlaneStar F W with ⟨P, hP, himg⟩ | ⟨π, hπ, himg⟩
  · rw [← himg, Set.ncard_image_of_injective _ (kleinChamberGraphIso F).injective]
    exact ncard_pgPointStar (Module.finrank_fin_fun (R := F) (n := 4)) hP
  · rw [← himg, Set.ncard_image_of_injective _ (kleinChamberGraphIso F).injective]
    exact ncard_pgPlaneStar (Module.finrank_fin_fun (R := F) (n := 4)) hπ

/-- **Corollary 3.8** (Metsch, `arXiv:2102.06688`, Section 3): for a finite field $F$ with
$|F| \ge 43$, every set $X$ of mutually non-opposite chambers of the hyperbolic quadric
$Q^+(5, F)$ satisfies $|X| \le (q^2 + q + 1)(q + 1)^2$, with equality if and only if $X$
consists of all chambers whose point lies in a given plane $W$ of $Q^+(5, F)$. -/
theorem corollary_3_8_qPlusFive (hq : 43 ≤ Nat.card F)
    (X : Set (QPlusFiveChamber F))
    (hX : (qPlusFiveOppGraph F).IsIndepSet X) :
    X.ncard ≤ (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ∧
      (X.ncard = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 ↔
        ∃ W : QPlusFivePlane F, X = qPlusFivePlaneStar W) := by
  have hV : Module.finrank F (Fin 4 → F) = 4 := Module.finrank_fin_fun F
  exact qPlusFive_stability_of_pg
    (fun Y hY => ⟨isIndepSet_ncard_le_star_card hV hq hY,
      ⟨fun hcard => (theorem_1_1_a hV hq Y).mp ⟨hY, hcard⟩,
        fun hstar => ((theorem_1_1_a hV hq Y).mpr hstar).2⟩⟩)
    hX

/-- Independence number of the chamber opposition graph of $Q^+(5, F)$ for $|F| \ge 43$. -/
theorem indepNum_qPlusFiveOppGraph (hq : 43 ≤ Nat.card F) :
    (qPlusFiveOppGraph F).indepNum =
      (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
  have _ : Finite (QPlusFiveChamber F) :=
    Finite.of_equiv (PGChamber F (Fin 4 → F)) (kleinChamberGraphIso F).toEquiv
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (qPlusFiveOppGraph F).exists_isNIndepSet_indepNum
    rw [← hs.2, ← Set.ncard_coe_finset s]
    exact (corollary_3_8_qPlusFive hq (s : Set (QPlusFiveChamber F)) hs.1).1
  · have hV : Module.finrank F (Fin 4 → F) = 4 := Module.finrank_fin_fun F
    obtain ⟨P, _, hP⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin 4 → F))
      (h := 1) (by rw [finrank_top, hV]; omega)
    let W : QPlusFivePlane F := (kleinPointToLatin ⟨P, hP⟩).1
    let t : Finset (QPlusFiveChamber F) := (Set.toFinite (qPlusFivePlaneStar W)).toFinset
    have ht_coe : (t : Set (QPlusFiveChamber F)) = qPlusFivePlaneStar W :=
      Set.Finite.coe_toFinset _
    have ht_indep : (qPlusFiveOppGraph F).IsIndepSet (t : Set (QPlusFiveChamber F)) := by
      rw [ht_coe, ← image_pgPointStar_kleinChamberGraphIso F ⟨P, hP⟩]
      intro a ha b hb hab
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      intro hadj
      exact isIndepSet_pgPointStar hP hx hy (fun h => hab (by rw [h]))
        ((kleinChamberGraphIso F).map_adj_iff.mp hadj)
    have ht_card : t.card = (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) ^ 2 := by
      rw [← Set.ncard_coe_finset, ht_coe, ncard_qPlusFivePlaneStar W]
    rw [← ht_card]
    exact ht_indep.card_le_indepNum

/-- Maximal-independent-set stability dichotomy on $Q^+(5, F)$ for $|F| \ge 43$: every maximal
independent set is either `qPlusFivePlaneStar W` for a plane $W$ of $Q^+(5, F)$ (cardinality
$(q^2 + q + 1)(q + 1)^2$) or has cardinality at most $9(q + 1)(5q^2 + 1)$. -/
theorem qPlusFive_stability (hq : 43 ≤ Nat.card F)
    (X : Set (QPlusFiveChamber F))
    (hX : Maximal (qPlusFiveOppGraph F).IsIndepSet X) :
    (∃ W : QPlusFivePlane F, X = qPlusFivePlaneStar W) ∨
      X.ncard ≤ 9 * (Nat.card F + 1) * (5 * Nat.card F ^ 2 + 1) := by
  have hV : Module.finrank F (Fin 4 → F) = 4 := Module.finrank_fin_fun F
  let e := kleinChamberGraphIso F
  let Y : Set (PGChamber F (Fin 4 → F)) := e.symm '' X
  have hY_indep : (pgOppGraph F (Fin 4 → F)).IsIndepSet Y := by
    intro a ha b hb hab
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    intro hadj
    exact hX.1 hx hy (fun h => hab (by rw [h])) ((e.symm.map_adj_iff).mp hadj)
  have hY_max : Maximal (pgOppGraph F (Fin 4 → F)).IsIndepSet Y := by
    refine ⟨hY_indep, fun Z hZ hYZ => ?_⟩
    have hXsub : X ⊆ e '' Z := by
      intro x hx
      exact ⟨e.symm x, hYZ ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩
    have heZ_indep : (qPlusFiveOppGraph F).IsIndepSet (e '' Z) := by
      intro a ha b hb hab
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨v, hv, rfl⟩
      intro hadj
      exact hZ hu hv (fun h => hab (by rw [h])) ((e.map_adj_iff).mp hadj)
    have heq := hX.2 heZ_indep hXsub
    intro z hz
    have hez : e z ∈ X := heq ⟨z, hz, rfl⟩
    exact ⟨e z, hez, e.symm_apply_apply z⟩
  have hcard : Y.ncard = X.ncard := Set.ncard_image_of_injective X e.symm.injective
  have hX_img : X = e '' Y := by
    ext c
    constructor
    · intro hc
      exact ⟨e.symm c, ⟨c, hc, rfl⟩, e.apply_symm_apply c⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      simpa [e.apply_symm_apply] using hd
  rcases theorem_3_1_stabilityA3 hV hq hY_max with ⟨P, hP, hYP⟩ | ⟨π, hπ, hYπ⟩ | hle
  · left
    refine ⟨(kleinPointToLatin ⟨P, hP⟩).1, ?_⟩
    rw [hX_img, hYP]
    exact image_pgPointStar_kleinChamberGraphIso F ⟨P, hP⟩
  · left
    refine ⟨(kleinPlaneToGreek ⟨π, hπ⟩).1, ?_⟩
    rw [hX_img, hYπ]
    exact image_pgPlaneStar_kleinChamberGraphIso F ⟨π, hπ⟩
  · right
    rwa [← hcard]

end

end Papers.arxiv_2102_06688
