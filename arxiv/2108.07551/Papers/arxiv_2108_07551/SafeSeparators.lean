module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "A heuristic for listing
   almost-clique minimal separators of a graph", arXiv:2108.07551,
   https://arxiv.org/abs/2108.07551. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07551.CliqueSeparators

/-!
# Safe Separators and Almost-Clique Minimal Separators

This module formalizes Section 2.6 of Hisao Tamaki,
*A heuristic for listing almost-clique minimal separators of a graph* (`arXiv:2108.07551`).

## Main results

* `counterexample_minor_safe_nonminimal`: counterexample on the connected 5-vertex star tree
  `K_{1,4}` showing that under the `N_G(C)`-rooted minor-safety definition (`main.tex:647-649`),
  a non-minimal separator can be minor-safe without being safe.
* `thm_minor_safe_of_fullComponent`, `thm_minor_safe_of_minimal`, `thm_strongly_minor_safe`:
  Bodlaender–Koster safe-separator theorems (`thm:minor-safe`, `main.tex:651-655`), proved both
  for `N_G(C)`-rooted minor-safe separators with a full component (in particular minimal
  separators) and for `S`-rooted (strongly) minor-safe separators.
* `safe_separator_treewidth_decomp`: treewidth decomposition across a safe separator
  (`main.tex:643-645`).
* `prop_almost_clique_sep_strongly_minor_safe`, `prop_almost_clique_sep`,
  `cor_almost_clique_sep_safe`: every almost-clique minimal separator is (strongly) minor-safe
  and hence safe for treewidth (`prop:almost-clique-sep`, `main.tex:145-148, 667-679`).
* `exists_optimal_td_inducing_almostCliqueMinSep`: every almost-clique minimal separator is
  induced by an optimal tree-decomposition (`main.tex:929-930`).
-/

public section

namespace Papers.arxiv_2108_07551

open SimpleGraph

/-! ### Section 2.6: Safe and Minor-Safe Separators -/

section MinorSafe

variable {V : Type*}

/-- Filling `S` into a clique does not change any edges inside `Sᶜ` or between `Sᶜ` and `S`. -/
theorem isComponentOf_fillClique_iff {G : SimpleGraph V} {S C : Set V} :
    IsComponentOf (fillClique G S) Sᶜ C ↔ IsComponentOf G Sᶜ C := by
  have hind : ∀ D : Set V, D ⊆ Sᶜ → (fillClique G S).induce D = G.induce D := by
    intro D hD
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, fillClique_adj_iff, or_iff_left_iff_imp]
    rintro ⟨_, huS, _⟩
    exact False.elim (hD hu huS)
  constructor <;> intro hC
  · rw [isComponentOf_iff]
    refine ⟨hC.subset, hind C hC.subset ▸ hC.connected, fun x hx y hy hadj ↦
      hC.not_adj hx hy (le_fillClique G S hadj)⟩
  · rw [isComponentOf_iff]
    refine ⟨hC.subset, (hind C hC.subset).symm ▸ hC.connected, fun x hx y hy hadj ↦ ?_⟩
    rw [fillClique_adj_iff] at hadj
    rcases hadj with hG | ⟨_, hxS, _⟩
    · exact hC.not_adj hx hy hG
    · exact hC.subset hx hxS

/-- Filling `S` into a clique preserves the external neighborhood of any subset `C ⊆ Sᶜ`. -/
theorem externalNeighborhood_fillClique_of_subset_compl {G : SimpleGraph V} {S C : Set V}
    (hC : C ⊆ Sᶜ) :
    externalNeighborhood (fillClique G S) C = externalNeighborhood G C := by
  ext v
  simp only [mem_externalNeighborhood_iff, fillClique_adj_iff]
  constructor
  · rintro ⟨hvC, u, huC, hG | ⟨_, huS, _⟩⟩
    · exact ⟨hvC, u, huC, hG⟩
    · exact False.elim (hC huC huS)
  · rintro ⟨hvC, u, huC, hG⟩
    exact ⟨hvC, u, huC, Or.inl hG⟩

/-- If `C` is a component of `G \ S` and `G \ C` admits a clique-minor rooted on `N_G(C)`,
then `(G ∪ K(S))[C ∪ N_G(C)]` is a minor of `G`. -/
theorem isMinor_fillClique_induce_of_rootedCliqueMinor {G : SimpleGraph V} {S C : Set V}
    (hC : IsComponentOf G Sᶜ C)
    (hminor : HasRootedCliqueMinor (G.induce Cᶜ) (Subtype.val ⁻¹' externalNeighborhood G C)) :
    IsMinor ((fillClique G S).induce (C ∪ externalNeighborhood G C)) G := by
  classical
  rw [hasRootedCliqueMinor_iff, isRootedMinor_iff] at hminor
  obtain ⟨B, hB⟩ := hminor
  rw [isRootedMinorModel_iff] at hB
  obtain ⟨hB, hroot⟩ := hB
  let N : Set V := externalNeighborhood G C
  let R : Set (Cᶜ : Set V) := Subtype.val ⁻¹' N
  have hN_sub_Cc : N ⊆ Cᶜ := fun v hv hvC ↦ (mem_externalNeighborhood_iff.mp hv).1 hvC
  let B' : (C ∪ N : Set V) → Set V := fun x ↦
    if hx : x.1 ∈ C then {x.1}
    else Subtype.val '' B ⟨⟨x.1, hN_sub_Cc (x.2.resolve_left hx)⟩, x.2.resolve_left hx⟩
  rw [isMinor_iff]
  refine ⟨B', (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro x
    by_cases hx : x.1 ∈ C
    · simp [B', hx]
    · simp only [B', hx, ↓reduceDIte]
      exact (hB.nonempty _).image _
  · intro x
    by_cases hx : x.1 ∈ C
    · have hBx : B' x = {x.1} := by simp [B', hx]
      rw [hBx]
      have : Nonempty ({x.1} : Set V) := ⟨⟨x.1, rfl⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
      have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
      subst this; exact Reachable.refl _
    · let r : R := ⟨⟨x.1, hN_sub_Cc (x.2.resolve_left hx)⟩, x.2.resolve_left hx⟩
      have hBx : B' x = Subtype.val '' B r := by simp [B', r, hx]
      rw [hBx]
      obtain ⟨y, hy⟩ := hB.nonempty r
      have : Nonempty (Subtype.val '' B r : Set V) := ⟨⟨y.1, y, hy, rfl⟩⟩
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨a, ha, ha_eq⟩ := u.2
      obtain ⟨b, hb, hb_eq⟩ := v.2
      obtain ⟨p⟩ := (hB.connected r).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      let f : (G.induce Cᶜ).induce (B r) →g G.induce (Subtype.val '' B r) :=
        ⟨fun z ↦ ⟨z.1.1, z.1, z.2, rfl⟩, fun h ↦ h⟩
      exact ⟨(p.map f).copy (Subtype.ext ha_eq) (Subtype.ext hb_eq)⟩
  · intro x y hxy
    rw [Set.disjoint_left]
    intro v hvx hvy
    by_cases hx : x.1 ∈ C <;> by_cases hy : y.1 ∈ C
    · simp only [B', hx, hy, ↓reduceDIte, Set.mem_singleton_iff] at hvx hvy
      exact hxy (Subtype.ext (hvx.symm.trans hvy))
    · simp only [B', hx, hy, ↓reduceDIte, Set.mem_singleton_iff, Set.mem_image] at hvx hvy
      obtain ⟨a, _, ha_eq⟩ := hvy
      exact a.2 (ha_eq.trans hvx ▸ hx)
    · simp only [B', hx, hy, ↓reduceDIte, Set.mem_singleton_iff, Set.mem_image] at hvx hvy
      obtain ⟨a, _, ha_eq⟩ := hvx
      exact a.2 (ha_eq.trans hvy ▸ hy)
    · simp only [B', hx, hy, ↓reduceDIte, Set.mem_image] at hvx hvy
      obtain ⟨a, ha, rfl⟩ := hvx
      obtain ⟨b, hb, hba⟩ := hvy
      have hne_r : (⟨⟨x.1, hN_sub_Cc (x.2.resolve_left hx)⟩, x.2.resolve_left hx⟩ : R) ≠
          ⟨⟨y.1, hN_sub_Cc (y.2.resolve_left hy)⟩, y.2.resolve_left hy⟩ := fun h ↦
        hxy (Subtype.ext (congrArg (fun z : R ↦ z.1.1) h))
      exact Set.disjoint_left.mp (hB.disjoint hne_r) ha (Subtype.ext hba ▸ hb)
  · intro x y hxy
    have hxy_fill : (fillClique G S).Adj x.1 y.1 := hxy
    by_cases hx : x.1 ∈ C
    · by_cases hy : y.1 ∈ C
      · have hG : G.Adj x.1 y.1 := by
          rw [fillClique_adj_iff] at hxy_fill
          exact hxy_fill.resolve_right fun h ↦ hC.subset hx h.2.1
        exact ⟨x.1, by simp [B', hx], y.1, by simp [B', hy], hG⟩
      · have hG : G.Adj x.1 y.1 := by
          rw [fillClique_adj_iff] at hxy_fill
          exact hxy_fill.resolve_right fun h ↦ hC.subset hx h.2.1
        let ry : R := ⟨⟨y.1, hN_sub_Cc (y.2.resolve_left hy)⟩, y.2.resolve_left hy⟩
        refine ⟨x.1, by simp [B', hx], y.1, ?_, hG⟩
        simp only [B', hy, ↓reduceDIte, Set.mem_image]
        exact ⟨ry.1, hroot ry, rfl⟩
    · by_cases hy : y.1 ∈ C
      · have hG : G.Adj x.1 y.1 := by
          rw [fillClique_adj_iff] at hxy_fill
          exact hxy_fill.resolve_right fun h ↦ hC.subset hy h.2.2
        let rx : R := ⟨⟨x.1, hN_sub_Cc (x.2.resolve_left hx)⟩, x.2.resolve_left hx⟩
        refine ⟨x.1, ?_, y.1, by simp [B', hy], hG⟩
        simp only [B', hx, ↓reduceDIte, Set.mem_image]
        exact ⟨rx.1, hroot rx, rfl⟩
      · let rx : R := ⟨⟨x.1, hN_sub_Cc (x.2.resolve_left hx)⟩, x.2.resolve_left hx⟩
        let ry : R := ⟨⟨y.1, hN_sub_Cc (y.2.resolve_left hy)⟩, y.2.resolve_left hy⟩
        have hne_r : rx ≠ ry := fun h ↦
          hxy.ne (Subtype.ext (congrArg (fun z : R ↦ z.1.1) h))
        obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj (show (⊤ : SimpleGraph R).Adj rx ry from hne_r)
        refine ⟨a.1, ?_, b.1, ?_, hab⟩
        · simp only [B', hx, ↓reduceDIte, Set.mem_image]; exact ⟨a, ha, rfl⟩
        · simp only [B', hy, ↓reduceDIte, Set.mem_image]; exact ⟨b, hb, rfl⟩

/-- Restricting a rooted clique-minor on `R₂` to a subset `R₁ ⊆ R₂` yields a rooted clique-minor
on `R₁`. -/
theorem hasRootedCliqueMinor_subset {G : SimpleGraph V} {R₁ R₂ : Set V} (hsub : R₁ ⊆ R₂)
    (h : HasRootedCliqueMinor G R₂) : HasRootedCliqueMinor G R₁ := by
  rw [hasRootedCliqueMinor_iff, isRootedMinor_iff] at h ⊢
  obtain ⟨B, hB⟩ := h
  rw [isRootedMinorModel_iff] at hB
  obtain ⟨hB, hroot⟩ := hB
  refine ⟨fun r ↦ B ⟨r.1, hsub r.2⟩, isRootedMinorModel_iff.mpr ⟨?_, fun r ↦ hroot ⟨r.1, hsub r.2⟩⟩⟩
  rw [isMinorModel_iff]
  refine ⟨fun r ↦ hB.nonempty _, fun r ↦ hB.connected _, fun a b hab ↦
    hB.disjoint (fun h ↦ hab (Subtype.ext (Subtype.mk.inj h))),
    fun a b hab ↦ hB.exists_adj (show (⊤ : SimpleGraph R₂).Adj _ _ from
      fun h ↦ hab (Subtype.ext (Subtype.mk.inj h)))⟩

/-- Every strongly (`S`-rooted) minor-safe separator is (`N_G(C)`-rooted) minor-safe. -/
theorem isMinorSafeSeparator_of_strongly {G : SimpleGraph V} {S : Set V}
    (h : IsStronglyMinorSafeSeparator G S) : IsMinorSafeSeparator G S := by
  rw [isStronglyMinorSafeSeparator_iff] at h
  rw [isMinorSafeSeparator_iff]
  refine ⟨h.1, fun C hC ↦ hasRootedCliqueMinor_subset
    (fun x hx ↦ hC.externalNeighborhood_subset hx) (h.2 C hC)⟩

/-- Core safe-separator theorem: if `S` is minor-safe in finite graph `G` and `|S| - 1 ≤ tw(G)`,
then `S` is safe (`tw(G) = tw(G ∪ K(S))`). -/
theorem isSafeSeparator_of_isMinorSafe_of_ncard_le [Finite V] {G : SimpleGraph V} {S : Set V}
    (hms : IsMinorSafeSeparator G S) (hcard : S.ncard - 1 ≤ G.treewidth) :
    IsSafeSeparator G S := by
  rw [isMinorSafeSeparator_iff] at hms
  rw [isSafeSeparator_iff]
  refine ⟨hms.1, le_antisymm (G.treewidth_mono (le_fillClique G S)) ?_⟩
  have hS_cs : IsCliqueSeparator (fillClique G S) S := by
    rw [isCliqueSeparator_iff]
    refine ⟨?_, isClique_fillClique G S⟩
    rw [isSeparator_iff]
    obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isSeparator_iff.mp hms.1
    exact ⟨C₁, C₂, isComponentOf_fillClique_iff.mpr hC₁,
      isComponentOf_fillClique_iff.mpr hC₂, hne⟩
  rw [prop_clique_sep hS_cs]
  refine max_le hcard ?_
  obtain ⟨C₀, _, hC₀, _, _⟩ := isSeparator_iff.mp hms.1
  have : Nonempty {C : Set V // IsComponentOf (fillClique G S) Sᶜ C} :=
    ⟨⟨C₀, isComponentOf_fillClique_iff.mpr hC₀⟩⟩
  refine ciSup_le fun ⟨C, hC_fill⟩ ↦ ?_
  have hC : IsComponentOf G Sᶜ C := isComponentOf_fillClique_iff.mp hC_fill
  have hN : externalNeighborhood (fillClique G S) C = externalNeighborhood G C :=
    externalNeighborhood_fillClique_of_subset_compl hC.subset
  have hmin := isMinor_fillClique_induce_of_rootedCliqueMinor hC (hms.2 C hC)
  have htw : ((fillClique G S).induce (C ∪ externalNeighborhood (fillClique G S) C)).treewidth =
      ((fillClique G S).induce (C ∪ externalNeighborhood G C)).treewidth := by
    rw [hN]
  rw [htw]
  exact hmin.treewidth_le

/-- **Theorem (`thm:minor-safe`, `main.tex:651-655`, Repair A — with a full component)**:
Under Tamaki's `N_G(C)`-rooted definition of minor-safety (`main.tex:647-649`), if `S` is
minor-safe and has at least one full component (in particular, if `S` is a minimal separator),
then `S` is safe for treewidth. -/
theorem thm_minor_safe_of_fullComponent [Finite V] {G : SimpleGraph V} {S : Set V}
    (hms : IsMinorSafeSeparator G S) (hfull : ∃ C : Set V, IsFullComponent G S C) :
    IsSafeSeparator G S := by
  obtain ⟨C, hC⟩ := hfull
  have hminC : HasRootedCliqueMinor (G.induce Cᶜ) (Subtype.val ⁻¹' S) := by
    have h := (isMinorSafeSeparator_iff.mp hms).2 C hC.isComponentOf
    rwa [hC.externalNeighborhood_eq] at h
  have htop_minor : IsMinor (⊤ : SimpleGraph (Subtype.val ⁻¹' S : Set (Cᶜ : Set V))) G := by
    obtain ⟨B, hB⟩ := isRootedMinor_iff.mp (hasRootedCliqueMinor_iff.mp hminC)
    exact ((isMinor_iff _ _).mpr ⟨B, (isRootedMinorModel_iff.mp hB).1⟩).trans (isMinor_induce G Cᶜ)
  have hcard : Nat.card (Subtype.val ⁻¹' S : Set (Cᶜ : Set V)) = S.ncard := by
    rw [Nat.card_coe_set_eq]
    have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set (Cᶜ : Set V)) = S := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hvS
        exact ⟨⟨v, fun hvC ↦ hC.isComponentOf.subset hvC hvS⟩, hvS, rfl⟩
    have hnc := Set.ncard_image_of_injective (Subtype.val ⁻¹' S : Set (Cᶜ : Set V))
      Subtype.val_injective
    rw [himg] at hnc
    exact hnc.symm
  have hle : S.ncard - 1 ≤ G.treewidth := by
    have htw := htop_minor.treewidth_le
    rw [treewidth_top, hcard] at htw
    exact htw
  exact isSafeSeparator_of_isMinorSafe_of_ncard_le hms hle

/-- **Theorem (`thm:minor-safe`, `main.tex:651-655`, minimal-separator form)**:
Every minor-safe minimal separator of a finite graph `G` is safe for treewidth. -/
theorem thm_minor_safe_of_minimal [Finite V] {G : SimpleGraph V} {S : Set V}
    (hms : IsMinorSafeSeparator G S) (hmin : IsMinimalSeparator G S) :
    IsSafeSeparator G S := by
  obtain ⟨C, _, hC, _, _⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hmin
  exact thm_minor_safe_of_fullComponent hms ⟨C, hC⟩

/-- **Theorem (`thm:minor-safe`, `main.tex:651-655`, Bodlaender–Koster `S`-rooted form)**:
For any separator `S` of a finite graph `G`, if for every component `C` of `S` in `G` the graph
`G \ C` has a clique-minor rooted on `S`, then `S` is safe for treewidth. -/
theorem thm_strongly_minor_safe [Finite V] {G : SimpleGraph V} {S : Set V}
    (hsms : IsStronglyMinorSafeSeparator G S) :
    IsSafeSeparator G S := by
  obtain ⟨C, _, hC, _, _⟩ := isSeparator_iff.mp (isStronglyMinorSafeSeparator_iff.mp hsms).1
  have hminC := (isStronglyMinorSafeSeparator_iff.mp hsms).2 C hC
  have htop_minor : IsMinor (⊤ : SimpleGraph (Subtype.val ⁻¹' S : Set (Cᶜ : Set V))) G := by
    obtain ⟨B, hB⟩ := isRootedMinor_iff.mp (hasRootedCliqueMinor_iff.mp hminC)
    exact ((isMinor_iff _ _).mpr ⟨B, (isRootedMinorModel_iff.mp hB).1⟩).trans (isMinor_induce G Cᶜ)
  have hcard : Nat.card (Subtype.val ⁻¹' S : Set (Cᶜ : Set V)) = S.ncard := by
    rw [Nat.card_coe_set_eq]
    have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set (Cᶜ : Set V)) = S := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hvS
        exact ⟨⟨v, fun hvC ↦ hC.subset hvC hvS⟩, hvS, rfl⟩
    have hnc := Set.ncard_image_of_injective (Subtype.val ⁻¹' S : Set (Cᶜ : Set V))
      Subtype.val_injective
    rw [himg] at hnc
    exact hnc.symm
  have hle : S.ncard - 1 ≤ G.treewidth := by
    have htw := htop_minor.treewidth_le
    rw [treewidth_top, hcard] at htw
    exact htw
  exact isSafeSeparator_of_isMinorSafe_of_ncard_le (isMinorSafeSeparator_of_strongly hsms) hle

/-- **Formalization-note counterexample (`thm:minor-safe`, `main.tex:647-655`)**:
The connected 5-vertex star tree `K_{1,4}` (center `0`, leaves `1, 2, 3, 4`) has treewidth `1`.
Its non-minimal separator `S = {0, 1, 2}` has components `{3}` and `{4}`, each with external
neighborhood `{0}` (a singleton, hence trivially admitting a rooted clique-minor in `G \ C`).
Thus `S` satisfies the literal `N_G(C)`-rooted minor-safety definition of `main.tex:647-649`,
yet `G ∪ K(S)` contains a triangle on `S`, so `tw(G ∪ K(S)) ≥ 2 > 1 = tw(G)` and `S` is not
safe. -/
theorem counterexample_minor_safe_nonminimal :
    ∃ (G : SimpleGraph (Fin 5)) (S : Set (Fin 5)),
      G.IsTree ∧
      IsMinorSafeSeparator G S ∧
      G.treewidth = 1 ∧
      2 ≤ (fillClique G S).treewidth ∧
      ¬ IsSafeSeparator G S := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
  let S : Set (Fin 5) := {0, 1, 2}
  have hG_tree : G.IsTree := by
    refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
    · by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb; exact Reachable.refl _
        · exact Adj.reachable (Or.inl ⟨rfl, hb⟩)
      · by_cases hb : b = 0
        · subst hb; exact Adj.reachable (Or.inr ⟨rfl, ha⟩)
        · exact (Adj.reachable (Or.inr ⟨rfl, ha⟩)).trans (Adj.reachable (Or.inl ⟨rfl, hb⟩))
    · -- A star has no cycles: every vertex on a cycle of length ≥ 3 other than 0 has degree 1.
      intro v c hc
      have hlen := hc.three_le_length
      have hdeg : ∀ u : Fin 5, u ≠ 0 → ∀ w : Fin 5, G.Adj u w → w = 0 := by
        intro u hu w hadj
        rcases hadj with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact False.elim (hu rfl)
        · rfl
      -- Look at the first three vertices of `c`: `v - b - d`.
      cases hc_eq : c with
      | nil => simp [hc_eq] at hlen
      | @cons _ b _ hab c₁ =>
        cases hc₁_eq : c₁ with
        | nil => simp [hc_eq, hc₁_eq] at hlen
        | @cons _ d _ hbd c₂ =>
          have hnodup := hc.support_nodup
          rw [hc_eq, hc₁_eq] at hnodup
          simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
          by_cases hb0 : b = 0
          · -- Then `v ≠ 0` and `d ≠ 0`; the step after `d` must go back to `0 = b`,
            -- contradicting `b ∉ c₂.support`.
            have hd0 : d ≠ 0 := fun h ↦ hbd.ne (hb0.trans h.symm)
            cases hc₂_eq : c₂ with
            | nil =>
              simp [hc_eq, hc₁_eq, hc₂_eq] at hlen
            | @cons _ e _ hde c₃ =>
              have he0 : e = 0 := hdeg d hd0 e hde
              rw [hc₂_eq] at hnodup
              simp only [Walk.support_cons, List.mem_cons, not_or] at hnodup
              exact hnodup.1.2 ((hb0.trans he0.symm) ▸ Walk.start_mem_support c₃)
          · have hv0 : v = 0 := hdeg b hb0 v hab.symm
            have hd0 : d = 0 := hdeg b hb0 d hbd
            have hvd : v = d := hv0.trans hd0.symm
            -- `c₂` ends at `v = d`, and `c` has length ≥ 3 so `c₂` is non-nil; thus `d` occurs
            -- both at the start and end of `c₂`, violating `support.tail.Nodup`.
            cases hc₂_eq : c₂ with
            | nil => simp [hc_eq, hc₁_eq, hc₂_eq] at hlen
            | @cons _ e _ hde c₃ =>
              have htail := hc.support_nodup
              rw [hc_eq, hc₁_eq, hc₂_eq] at htail
              simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at htail
              exact htail.2.1 (hvd ▸ Walk.end_mem_support c₃)
  have htw_G : G.treewidth = 1 := by
    rw [treewidth_eq_one_iff]
    refine ⟨hG_tree.isAcyclic, fun hbot ↦ ?_⟩
    have hadj : G.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
    rw [hbot] at hadj
    exact hadj
  have htw_fill : 2 ≤ (fillClique G S).treewidth := by
    have hcl : (fillClique G S).IsClique S := isClique_fillClique G S
    have hcard : S.ncard = 3 := by
      have : S = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by ext x; simp [S]
      rw [this, Set.ncard_coe_finset]
      decide
    have hle := ncard_sub_one_le_treewidth_of_isClique hcl
    omega
  have hcomp3 : IsComponentOf G Sᶜ ({3} : Set (Fin 5)) := by
    rw [isComponentOf_iff]
    refine ⟨fun x hx ↦ by simp [S, Set.mem_singleton_iff.mp hx], ?_, ?_⟩
    · have : Nonempty ({(3 : Fin 5)} : Set (Fin 5)) := ⟨⟨3, rfl⟩⟩
      exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
        subst this; exact Reachable.refl _⟩
    · intro x hx y hy hadj
      rw [Set.mem_singleton_iff] at hx; subst hx
      rcases hadj with ⟨h30, _⟩ | ⟨rfl, _⟩
      · exact absurd h30 (by decide)
      · exact hy.1 (by simp [S])
  have hcomp4 : IsComponentOf G Sᶜ ({4} : Set (Fin 5)) := by
    rw [isComponentOf_iff]
    refine ⟨fun x hx ↦ by simp [S, Set.mem_singleton_iff.mp hx], ?_, ?_⟩
    · have : Nonempty ({(4 : Fin 5)} : Set (Fin 5)) := ⟨⟨4, rfl⟩⟩
      exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
        subst this; exact Reachable.refl _⟩
    · intro x hx y hy hadj
      rw [Set.mem_singleton_iff] at hx; subst hx
      rcases hadj with ⟨h40, _⟩ | ⟨rfl, _⟩
      · exact absurd h40 (by decide)
      · exact hy.1 (by simp [S])
  have hms : IsMinorSafeSeparator G S := by
    rw [isMinorSafeSeparator_iff]
    refine ⟨isSeparator_iff.mpr ⟨{3}, {4}, hcomp3, hcomp4, by
      intro h; have : (3 : Fin 5) ∈ ({4} : Set (Fin 5)) := h ▸ rfl; exact absurd this (by decide)⟩,
      fun C hC ↦ ?_⟩
    -- Every component `C` of `Sᶜ = {3, 4}` is `{3}` or `{4}`, whose external neighborhood is `{0}`.
    have hsubN : externalNeighborhood G C ⊆ {0} := by
      intro v hv
      rw [mem_externalNeighborhood_iff] at hv
      obtain ⟨_, u, huC, huv⟩ := hv
      have hu0 : u ≠ 0 := fun h ↦ hC.subset huC (h ▸ by simp [S])
      rcases huv with ⟨hu0', _⟩ | ⟨rfl, _⟩
      · exact False.elim (hu0 hu0')
      · rfl
    rw [hasRootedCliqueMinor_iff, isRootedMinor_iff]
    refine ⟨fun r ↦ {r.1}, isRootedMinorModel_iff.mpr ⟨?_, fun _ ↦ rfl⟩⟩
    rw [isMinorModel_iff]
    refine ⟨fun _ ↦ Set.singleton_nonempty _, fun r ↦ ?_, fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · have : Nonempty ({r.1} : Set (Cᶜ : Set (Fin 5))) := ⟨⟨r.1, rfl⟩⟩
      exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have : x = y := by simp only [Set.mem_singleton_iff] at hx hy; rw [hx, hy]
        subst this; exact Reachable.refl _⟩
    · simp only [Set.disjoint_singleton]
      exact fun h ↦ hab (Subtype.ext h)
    · exfalso
      have ha0 : a.1.1 = 0 := Set.mem_singleton_iff.mp (hsubN a.2)
      have hb0 : b.1.1 = 0 := Set.mem_singleton_iff.mp (hsubN b.2)
      exact hab (Subtype.ext (Subtype.ext (ha0.trans hb0.symm)))
  refine ⟨G, S, hG_tree, hms, htw_G, htw_fill, fun hsafe ↦ ?_⟩
  have heq := (isSafeSeparator_iff.mp hsafe).2
  omega

/-- **Inline formula (`main.tex:643-645`)**:
If `S` is a safe separator of a finite graph `G`, then
`tw(G) = max (|S| - 1) (⨆ C, tw((G ∪ K(S))[C ∪ S]))`, where `C` ranges over all components of
`S` in `G`. -/
theorem safe_separator_treewidth_decomp [Finite V] {G : SimpleGraph V} {S : Set V}
    (hsafe : IsSafeSeparator G S) :
    G.treewidth =
      max (S.ncard - 1)
        (⨆ C : {C : Set V // IsComponentOf G Sᶜ C},
          ((fillClique G S).induce (C.1 ∪ S)).treewidth) := by
  have hsep := (isSafeSeparator_iff.mp hsafe).1
  have htw_eq := (isSafeSeparator_iff.mp hsafe).2
  rw [htw_eq]
  have hS_cs : IsCliqueSeparator (fillClique G S) S := by
    rw [isCliqueSeparator_iff]
    refine ⟨?_, isClique_fillClique G S⟩
    obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isSeparator_iff.mp hsep
    exact isSeparator_iff.mpr ⟨C₁, C₂, isComponentOf_fillClique_iff.mpr hC₁,
      isComponentOf_fillClique_iff.mpr hC₂, hne⟩
  obtain ⟨C₀, _, hC₀, _, _⟩ := isSeparator_iff.mp hsep
  have : Nonempty {C : Set V // IsComponentOf G Sᶜ C} := ⟨⟨C₀, hC₀⟩⟩
  have hbdd : BddAbove (Set.range fun C : {C : Set V // IsComponentOf G Sᶜ C} ↦
      ((fillClique G S).induce (C.1 ∪ S)).treewidth) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · rw [prop_clique_sep hS_cs]
    refine max_le (le_max_left _ _) ?_
    have : Nonempty {C : Set V // IsComponentOf (fillClique G S) Sᶜ C} :=
      ⟨⟨C₀, isComponentOf_fillClique_iff.mpr hC₀⟩⟩
    refine ciSup_le fun ⟨C, hC_fill⟩ ↦ ?_
    have hC : IsComponentOf G Sᶜ C := isComponentOf_fillClique_iff.mp hC_fill
    have hsub : C ∪ externalNeighborhood (fillClique G S) C ⊆ C ∪ S :=
      Set.union_subset_union_right C hC_fill.externalNeighborhood_subset
    have hmin : IsMinor ((fillClique G S).induce (C ∪ externalNeighborhood (fillClique G S) C))
        ((fillClique G S).induce (C ∪ S)) := by
      let f : (fillClique G S).induce (C ∪ externalNeighborhood (fillClique G S) C) ↪g
          (fillClique G S).induce (C ∪ S) :=
        ⟨⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
      exact f.isMinor
    exact hmin.treewidth_le.trans ((le_ciSup hbdd ⟨C, hC⟩).trans (le_max_right _ _))
  · refine max_le (ncard_sub_one_le_treewidth_of_isClique (isClique_fillClique G S)) ?_
    exact ciSup_le fun C ↦ treewidth_induce_le (fillClique G S) (C.1 ∪ S)

/-- **Proposition (`prop:almost-clique-sep`, `main.tex:667-679`, strong `S`-rooted form)**:
If `S` is an almost-clique minimal separator of `G`, then for every component `C` of `S` in `G`,
`G \ C` has a clique-minor rooted on `S`. -/
theorem prop_almost_clique_sep_strongly_minor_safe {G : SimpleGraph V} {S : Set V}
    (hS : IsAlmostCliqueMinimalSeparator G S) :
    IsStronglyMinorSafeSeparator G S := by
  classical
  obtain ⟨hac, hmin⟩ := isAlmostCliqueMinimalSeparator_iff.mp hS
  obtain ⟨v, hvS, hvcl⟩ := isAlmostClique_iff.mp hac
  obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hmin
  rw [isStronglyMinorSafeSeparator_iff]
  refine ⟨isSeparator_of_isMinimalSeparator hmin, fun C hC ↦ ?_⟩
  -- Pick a full component `C'` distinct from `C`.
  have hex_full : ∃ C' : Set V, IsFullComponent G S C' ∧ Disjoint C C' := by
    by_cases hC1 : C = C₁
    · exact ⟨C₂, hC₂, (hC₁.isComponentOf.eq_or_disjoint hC₂.isComponentOf).resolve_left hne
        |> fun h ↦ hC1 ▸ h⟩
    · exact ⟨C₁, hC₁, (hC.eq_or_disjoint hC₁.isComponentOf).resolve_left hC1⟩
  obtain ⟨C', hC', hdisjCC'⟩ := hex_full
  -- Contract `C'` into `v` inside `G \ C`: `B v = {v} ∪ C'`, `B u = {u}` for `u ≠ v`.
  let R : Set (Cᶜ : Set V) := Subtype.val ⁻¹' S
  let B : R → Set (Cᶜ : Set V) := fun r ↦
    if r.1.1 = v then {x : (Cᶜ : Set V) | x.1 = v ∨ x.1 ∈ C'} else {r.1}
  rw [hasRootedCliqueMinor_iff, isRootedMinor_iff]
  refine ⟨B, isRootedMinorModel_iff.mpr ⟨?_, fun r ↦ ?_⟩⟩
  · rw [isMinorModel_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      by_cases hrv : r.1.1 = v
      · exact ⟨r.1, by simp [B, hrv]⟩
      · exact ⟨r.1, by simp [B, hrv]⟩
    · intro r
      by_cases hrv : r.1.1 = v
      · let U : Set (Cᶜ : Set V) := {x : (Cᶜ : Set V) | x.1 = v ∨ x.1 ∈ C'}
        have hBr : B r = U := by simp [B, U, hrv]
        rw [hBr]
        have hvC : v ∉ C := fun hvC ↦ hC.subset hvC hvS
        have hv_mem : (⟨v, hvC⟩ : (Cᶜ : Set V)) ∈ U := Or.inl rfl
        have : Nonempty U := ⟨⟨⟨v, hvC⟩, hv_mem⟩⟩
        have hv_nbr : v ∈ externalNeighborhood G C' := hC'.externalNeighborhood_eq.symm ▸ hvS
        obtain ⟨_, w, hwC', hvw⟩ := mem_externalNeighborhood_iff.mp hv_nbr
        have hwC : w ∉ C := Set.disjoint_right.mp hdisjCC' hwC'
        have hreach_v : ∀ x : U,
            ((G.induce Cᶜ).induce U).Reachable ⟨⟨v, hvC⟩, hv_mem⟩ x := by
          rintro ⟨x, hx | hxC'⟩
          · have : x = ⟨v, hvC⟩ := Subtype.ext hx
            subst this; exact Reachable.refl _
          · have hvw_adj : ((G.induce Cᶜ).induce U).Adj
                ⟨⟨v, hvC⟩, hv_mem⟩ ⟨⟨w, hwC⟩, Or.inr hwC'⟩ := hvw.symm
            obtain ⟨p⟩ := hC'.isComponentOf.connected.preconnected ⟨w, hwC'⟩ ⟨x.1, hxC'⟩
            let f : G.induce C' →g (G.induce Cᶜ).induce U :=
              ⟨fun z ↦ ⟨⟨z.1, Set.disjoint_right.mp hdisjCC' z.2⟩, Or.inr z.2⟩, fun h ↦ h⟩
            exact (Adj.reachable hvw_adj).trans ⟨(p.map f).copy rfl (Subtype.ext (Subtype.ext rfl))⟩
        exact ⟨fun x y ↦ (hreach_v x).symm.trans (hreach_v y)⟩
      · have hBr : B r = {r.1} := by simp [B, hrv]
        rw [hBr]
        have : Nonempty ({r.1} : Set (Cᶜ : Set V)) := ⟨⟨r.1, rfl⟩⟩
        exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := by simp only [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
          subst this; exact Reachable.refl _⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      by_cases ha : a.1.1 = v <;> by_cases hb : b.1.1 = v
      · exact hab (Subtype.ext (Subtype.ext (ha.trans hb.symm)))
      · simp only [B, ha, hb, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hxa hxb
        subst hxb
        rcases hxa with hb_eq | hbC'
        · exact hb hb_eq
        · exact hC'.isComponentOf.subset hbC' b.2
      · simp only [B, ha, hb, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hxa hxb
        subst hxa
        rcases hxb with ha_eq | haC'
        · exact ha ha_eq
        · exact hC'.isComponentOf.subset haC' a.2
      · simp only [B, ha, hb, ↓reduceIte, Set.mem_singleton_iff] at hxa hxb
        exact hab (Subtype.ext (hxa.symm.trans hxb))
    · intro a b hab
      have hne_ab : a.1.1 ≠ b.1.1 := fun h ↦ hab (Subtype.ext (Subtype.ext h))
      by_cases ha : a.1.1 = v
      · have hb : b.1.1 ≠ v := fun h ↦ hne_ab (ha.trans h.symm)
        have hb_nbr : b.1.1 ∈ externalNeighborhood G C' := hC'.externalNeighborhood_eq.symm ▸ b.2
        obtain ⟨_, w, hwC', hwb⟩ := mem_externalNeighborhood_iff.mp hb_nbr
        have hwC : w ∉ C := Set.disjoint_right.mp hdisjCC' hwC'
        refine ⟨⟨w, hwC⟩, ?_, b.1, ?_, hwb⟩
        · simp [B, ha, hwC']
        · simp [B, hb]
      · by_cases hb : b.1.1 = v
        · have ha_nbr : a.1.1 ∈ externalNeighborhood G C' := hC'.externalNeighborhood_eq.symm ▸ a.2
          obtain ⟨_, w, hwC', hwa⟩ := mem_externalNeighborhood_iff.mp ha_nbr
          have hwC : w ∉ C := Set.disjoint_right.mp hdisjCC' hwC'
          refine ⟨a.1, ?_, ⟨w, hwC⟩, ?_, hwa.symm⟩
          · simp [B, ha]
          · simp [B, hb, hwC']
        · refine ⟨a.1, by simp [B, ha], b.1, by simp [B, hb], ?_⟩
          exact hvcl ⟨a.2, ha⟩ ⟨b.2, hb⟩ hne_ab
  · by_cases hrv : r.1.1 = v
    · simp [B, hrv]
    · simp [B, hrv]

/-- **Proposition (`prop:almost-clique-sep`, `main.tex:667-679`)**:
If `S` is an almost-clique minimal separator of a graph `G`, then `S` is minor-safe. -/
theorem prop_almost_clique_sep {G : SimpleGraph V} {S : Set V}
    (hS : IsAlmostCliqueMinimalSeparator G S) :
    IsMinorSafeSeparator G S :=
  isMinorSafeSeparator_of_strongly (prop_almost_clique_sep_strongly_minor_safe hS)

/-- **Corollary (Abstract `main.tex:145-148`, Intro `main.tex:247-248`)**:
Every almost-clique minimal separator `S` of a finite graph `G` is safe for treewidth:
`tw(G ∪ K(S)) = tw(G)`. -/
theorem cor_almost_clique_sep_safe [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsAlmostCliqueMinimalSeparator G S) :
    IsSafeSeparator G S :=
  thm_strongly_minor_safe (prop_almost_clique_sep_strongly_minor_safe hS)

/-- **Section 3.3 remark (`main.tex:929-930`)**:
For every almost-clique minimal separator `S` of a finite graph `G`, there exists a finite
tree-decomposition of `G` of width `≤ tw(G)` (hence optimal) that induces `S`. -/
theorem exists_optimal_td_inducing_almostCliqueMinSep [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsAlmostCliqueMinimalSeparator G S) :
    ∃ (I : Type) (_ : Finite I) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecompositionOfWidthLe T X G.treewidth ∧ InducesSeparator T X S := by
  classical
  have hsafe := cor_almost_clique_sep_safe hS
  have htw_eq : G.treewidth = (fillClique G S).treewidth := (isSafeSeparator_iff.mp hsafe).2
  let G' := fillClique G S
  have hmin := (isAlmostCliqueMinimalSeparator_iff.mp hS).2
  obtain ⟨C₁, C₂, hC₁, hC₂, hne⟩ := isMinimalSeparator_iff_exists_two_fullComponents.mp hmin
  let A : Set V := C₁
  let B : Set V := (C₁ ∪ S)ᶜ
  have hdisjAB : Disjoint A B := Set.disjoint_left.mpr fun _ h hB ↦ hB (Or.inl h)
  have hdisjAS : Disjoint A S :=
    Set.disjoint_left.mpr fun _ h hS_mem ↦ hC₁.isComponentOf.subset h hS_mem
  have hdisjBS : Disjoint B S := Set.disjoint_left.mpr fun _ hB hS_mem ↦ hB (Or.inr hS_mem)
  have hcov : A ∪ B ∪ S = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_compl_iff, B, Set.mem_univ, iff_true]; tauto
  have hanti : ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ B → ¬ G'.Adj x y := by
    intro x hxA y hyB hxy
    rw [fillClique_adj_iff] at hxy
    rcases hxy with hG | ⟨_, hxS, _⟩
    · exact hC₁.isComponentOf.not_adj hxA
        ⟨fun hyS ↦ hyB (Or.inr hyS), fun hyC₁ ↦ hyB (Or.inl hyC₁)⟩ hG
    · exact hC₁.isComponentOf.subset hxA hxS
  have htwA : (G'.induce (A ∪ S)).HasTreewidthLe G.treewidth := by
    rw [← treewidth_le_iff, htw_eq]
    exact treewidth_induce_le G' (A ∪ S)
  have htwB : (G'.induce (B ∪ S)).HasTreewidthLe G.treewidth := by
    rw [← treewidth_le_iff, htw_eq]
    exact treewidth_induce_le G' (B ∪ S)
  rw [hasTreewidthLe_iff] at htwA htwB
  obtain ⟨n₁, T₁, X₁, hTD₁, hwidth₁⟩ := htwA
  obtain ⟨n₂, T₂, X₂, hTD₂, hwidth₂⟩ := htwB
  have hS_clA : (G'.induce (A ∪ S)).IsClique {x : (A ∪ S : Set V) | x.1 ∈ S} :=
    fun x hx y hy hne_xy ↦ isClique_fillClique G S hx hy (fun h ↦ hne_xy (Subtype.ext h))
  have hS_clB : (G'.induce (B ∪ S)).IsClique {x : (B ∪ S : Set V) | x.1 ∈ S} :=
    fun x hx y hy hne_xy ↦ isClique_fillClique G S hx hy (fun h ↦ hne_xy (Subtype.ext h))
  obtain ⟨t₁, ht₁⟩ := hTD₁.exists_subset_bag_of_isClique (Set.toFinite _) hS_clA
  obtain ⟨t₂, ht₂⟩ := hTD₂.exists_subset_bag_of_isClique (Set.toFinite _) hS_clB
  -- Glue `T₁` and `T₂` along the single bridge edge `{Sum.inl t₁, Sum.inr t₂}`.
  let T : SimpleGraph (Fin n₁ ⊕ Fin n₂) :=
    { Adj := fun a b ↦
        (T₁ ⊕g T₂).Adj a b ∨ (a = Sum.inl t₁ ∧ b = Sum.inr t₂) ∨ (a = Sum.inr t₂ ∧ b = Sum.inl t₁)
      symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
        (fun h2 ↦ Or.inr (h2.elim (fun ⟨ha, hb⟩ ↦ Or.inr ⟨hb, ha⟩)
          (fun ⟨ha, hb⟩ ↦ Or.inl ⟨hb, ha⟩)))⟩
      loopless := ⟨fun a h ↦ by
        rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (T₁ ⊕g T₂).loopless.irrefl a h1
        · exact Sum.inl_ne_inr (h1.symm.trans h2)
        · exact Sum.inr_ne_inl (h1.symm.trans h2)⟩ }
  let X : Fin n₁ ⊕ Fin n₂ → Set V :=
    Sum.elim (fun i ↦ Subtype.val '' X₁ i) (fun j ↦ Subtype.val '' X₂ j)
  have hT_tree : T.IsTree := by
    have : Nonempty (Fin n₁ ⊕ Fin n₂) := ⟨Sum.inl t₁⟩
    refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
    · have hbridge : T.Reachable (Sum.inl t₁) (Sum.inr t₂) :=
        Adj.reachable (Or.inr (Or.inl ⟨rfl, rfl⟩))
      let inlHom : T₁ →g T := ⟨Sum.inl, fun h ↦ Or.inl (by simpa using h)⟩
      let inrHom : T₂ →g T := ⟨Sum.inr, fun h ↦ Or.inl (by simpa using h)⟩
      rcases a with i | j <;> rcases b with i' | j'
      · obtain ⟨q⟩ := hTD₁.isTree.1.preconnected i i'
        exact ⟨q.map inlHom⟩
      · obtain ⟨q₁⟩ := hTD₁.isTree.1.preconnected i t₁
        obtain ⟨q₂⟩ := hTD₂.isTree.1.preconnected t₂ j'
        exact Reachable.trans ⟨q₁.map inlHom⟩ (hbridge.trans ⟨q₂.map inrHom⟩)
      · obtain ⟨q₁⟩ := hTD₂.isTree.1.preconnected j t₂
        obtain ⟨q₂⟩ := hTD₁.isTree.1.preconnected t₁ i'
        exact Reachable.trans ⟨q₁.map inrHom⟩ (hbridge.symm.trans ⟨q₂.map inlHom⟩)
      · obtain ⟨q⟩ := hTD₂.isTree.1.preconnected j j'
        exact ⟨q.map inrHom⟩
    · -- Any cycle in `T` cannot cross the unique bridge edge `{inl t₁, inr t₂}` (a cut-edge),
      -- so it stays inside `T₁` or `T₂`, contradicting their acyclicity.
      intro v c hc
      have hbridge_not : s(Sum.inl t₁, Sum.inr t₂) ∉ c.edges := by
        intro hmem
        -- Any walk from `Sum.inl a` to `Sum.inr b` in `T` avoiding the bridge is impossible.
        have hno_cross : ∀ {x y : Fin n₁ ⊕ Fin n₂} (q : T.Walk x y),
            s(Sum.inl t₁, Sum.inr t₂) ∉ q.edges → (x.isLeft ↔ y.isLeft) := by
          intro x y q hq
          induction q with
          | nil => exact Iff.rfl
          | @cons a b d hab q' ih =>
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hq
            have hsame : a.isLeft ↔ b.isLeft := by
              rcases hab with hsum | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · cases a <;> cases b <;> simp_all
              · exact False.elim (hq.1 rfl)
              · exact False.elim (hq.1 Sym2.eq_swap)
            exact hsame.trans (ih hq.2)
        -- Rotating `c` to start at the bridge edge gives a trail from `inr t₂` back to `inl t₁`
        -- not reusing the bridge edge!
        have hrot := hc.edges_nodup
        -- Split `c` at `s(Sum.inl t₁, Sum.inr t₂)` by induction on `c`.
        have hsplit_edge : ∀ {u w : Fin n₁ ⊕ Fin n₂} (q : T.Walk u w),
            q.edges.Nodup → s(Sum.inl t₁, Sum.inr t₂) ∈ q.edges →
            (u.isLeft ↔ ¬ w.isLeft) := by
          intro u w q hnodup hmem_e
          induction q with
          | nil => simp at hmem_e
          | @cons a b d hab q' ih =>
            simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem_e
            rcases hmem_e with heq | hmem'
            · have hflip : a.isLeft ↔ ¬ b.isLeft := by
                rcases hab with hsum | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · cases a <;> cases b <;> simp_all
                · simp
                · simp
              have hrest := hno_cross q' (heq ▸ hnodup.1)
              exact hflip.trans (not_congr hrest)
            · have hsame : a.isLeft ↔ b.isLeft := by
                rcases hab with hsum | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · cases a <;> cases b <;> simp_all
                · exact False.elim (hnodup.1 (by simpa using hmem'))
                · exact False.elim (hnodup.1 (by simpa [Sym2.eq_swap] using hmem'))
              exact hsame.trans (ih hnodup.2 hmem')
        have hcontra := hsplit_edge c hrot hmem
        exact iff_not_self hcontra
      -- Since `c` never uses the bridge edge, all vertices of `c` stay on the same side.
      have hstay : ∀ {x y : Fin n₁ ⊕ Fin n₂} (q : T.Walk x y),
          s(Sum.inl t₁, Sum.inr t₂) ∉ q.edges →
          ∀ w ∈ q.support, w.isLeft = x.isLeft := by
        intro x y q hq w hw
        induction q with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hw
          rw [hw]
        | @cons a b d hab q' ih =>
          simp only [Walk.edges_cons, List.mem_cons, not_or] at hq
          simp only [Walk.support_cons, List.mem_cons] at hw
          have hsame : b.isLeft = a.isLeft := by
            rcases hab with hsum | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · cases a <;> cases b <;> simp_all
            · exact False.elim (hq.1 rfl)
            · exact False.elim (hq.1 Sym2.eq_swap)
          rcases hw with rfl | hw
          · rfl
          · exact (ih hq.2 hw).trans hsame
      cases v with
      | inl i =>
        have hlift : ∀ {a b : Fin n₁} (q : T.Walk (Sum.inl a) (Sum.inl b)),
            s(Sum.inl t₁, Sum.inr t₂) ∉ q.edges →
            ∃ q₁ : T₁.Walk a b, q₁.support.map Sum.inl = q.support ∧
              q₁.edges.map (Sym2.map Sum.inl) = q.edges := by
          intro a b q hq
          generalize hx : (Sum.inl a : Fin n₁ ⊕ Fin n₂) = x at q
          generalize hy : (Sum.inl b : Fin n₁ ⊕ Fin n₂) = y at q
          induction q generalizing a b with
          | nil =>
            have hab_eq : a = b := Sum.inl.inj (hx.trans hy.symm)
            subst hab_eq
            exact ⟨Walk.nil, by simp [hx], by simp⟩
          | @cons u w z huw q' ih =>
            subst hx
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hq
            rcases huw with hsum | ⟨h1, rfl⟩ | ⟨habs, _⟩
            · cases w with
              | inl w' =>
                have hadj₁ : T₁.Adj a w' := by simpa using hsum
                obtain ⟨q₁', hq₁_supp, hq₁_edges⟩ := ih rfl hy hq.2
                exact ⟨Walk.cons hadj₁ q₁', by simp [hq₁_supp], by simp [hq₁_edges]⟩
              | inr _ => simp at hsum
            · exact False.elim (hq.1 (by rw [h1]))
            · exact False.elim (Sum.inl_ne_inr habs)
        obtain ⟨c₁, hc₁_supp, hc₁_edges⟩ := hlift c hbridge_not
        have hc₁_cyc : c₁.IsCycle := by
          have hc₁_trail : c₁.IsTrail := by
            rw [Walk.isTrail_def]
            have h := hc.edges_nodup
            rw [← hc₁_edges] at h
            exact h.of_map _
          have hne_nil : c₁ ≠ Walk.nil := by
            intro hnil
            have hlen := hc.three_le_length
            have hlen_c : c.length = c₁.length := by
              have h := congrArg List.length hc₁_supp
              simp only [List.length_map, Walk.length_support] at h
              omega
            rw [hnil, Walk.length_nil] at hlen_c
            omega
          have hnodup : c₁.support.tail.Nodup := by
            have h := hc.support_nodup
            rw [← hc₁_supp, ← List.map_tail] at h
            exact h.of_map _
          exact ⟨⟨hc₁_trail, hne_nil⟩, hnodup⟩
        exact hTD₁.isTree.isAcyclic c₁ hc₁_cyc
      | inr j =>
        have hlift : ∀ {a b : Fin n₂} (q : T.Walk (Sum.inr a) (Sum.inr b)),
            s(Sum.inl t₁, Sum.inr t₂) ∉ q.edges →
            ∃ q₂ : T₂.Walk a b, q₂.support.map Sum.inr = q.support ∧
              q₂.edges.map (Sym2.map Sum.inr) = q.edges := by
          intro a b q hq
          generalize hx : (Sum.inr a : Fin n₁ ⊕ Fin n₂) = x at q
          generalize hy : (Sum.inr b : Fin n₁ ⊕ Fin n₂) = y at q
          induction q generalizing a b with
          | nil =>
            have hab_eq : a = b := Sum.inr.inj (hx.trans hy.symm)
            subst hab_eq
            exact ⟨Walk.nil, by simp [hx], by simp⟩
          | @cons u w z huw q' ih =>
            subst hx
            simp only [Walk.edges_cons, List.mem_cons, not_or] at hq
            rcases huw with hsum | ⟨habs, _⟩ | ⟨h1, rfl⟩
            · cases w with
              | inl _ => simp at hsum
              | inr w' =>
                have hadj₂ : T₂.Adj a w' := by simpa using hsum
                obtain ⟨q₂', hq₂_supp, hq₂_edges⟩ := ih rfl hy hq.2
                exact ⟨Walk.cons hadj₂ q₂', by simp [hq₂_supp], by simp [hq₂_edges]⟩
            · exact False.elim (Sum.inr_ne_inl habs)
            · exact False.elim (hq.1 (by rw [h1, Sym2.eq_swap]))
        obtain ⟨c₂, hc₂_supp, hc₂_edges⟩ := hlift c hbridge_not
        have hc₂_cyc : c₂.IsCycle := by
          have hc₂_trail : c₂.IsTrail := by
            rw [Walk.isTrail_def]
            have h := hc.edges_nodup
            rw [← hc₂_edges] at h
            exact h.of_map _
          have hne_nil : c₂ ≠ Walk.nil := by
            intro hnil
            have hlen := hc.three_le_length
            have hlen_c : c.length = c₂.length := by
              have h := congrArg List.length hc₂_supp
              simp only [List.length_map, Walk.length_support] at h
              omega
            rw [hnil, Walk.length_nil] at hlen_c
            omega
          have hnodup : c₂.support.tail.Nodup := by
            have h := hc.support_nodup
            rw [← hc₂_supp, ← List.map_tail] at h
            exact h.of_map _
          exact ⟨⟨hc₂_trail, hne_nil⟩, hnodup⟩
        exact hTD₂.isTree.isAcyclic c₂ hc₂_cyc
  refine ⟨Fin n₁ ⊕ Fin n₂, inferInstance, T, X, ?_, ?_⟩
  · rw [isTreeDecompositionOfWidthLe_iff]
    refine ⟨?_, ?_⟩
    · rw [isTreeDecomposition_iff]
      refine ⟨hT_tree, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        by_cases hv : v ∈ A ∪ S
        · obtain ⟨i, hi⟩ := hTD₁.exists_mem_of_vertex ⟨v, hv⟩
          exact ⟨Sum.inl i, ⟨⟨v, hv⟩, hi, rfl⟩⟩
        · have hvB : v ∈ B ∪ S := by
            have : v ∈ A ∪ B ∪ S := by rw [hcov]; trivial
            rcases this with (h | h) | h
            · exact False.elim (hv (Or.inl h))
            · exact Or.inl h
            · exact Or.inr h
          obtain ⟨j, hj⟩ := hTD₂.exists_mem_of_vertex ⟨v, hvB⟩
          exact ⟨Sum.inr j, ⟨⟨v, hvB⟩, hj, rfl⟩⟩
      · intro u v huv
        have huv' : G'.Adj u v := le_fillClique G S huv
        by_cases huA : u ∈ A
        · have hvAS : v ∈ A ∪ S := by
            have : v ∈ A ∪ B ∪ S := by rw [hcov]; trivial
            rcases this with (h | h) | h
            · exact Or.inl h
            · exact False.elim (hanti huA h huv')
            · exact Or.inr h
          obtain ⟨i, hui, hvi⟩ := hTD₁.exists_bag_of_adj
            (show (G'.induce (A ∪ S)).Adj ⟨u, Or.inl huA⟩ ⟨v, hvAS⟩ from huv')
          exact ⟨Sum.inl i, ⟨_, hui, rfl⟩, ⟨_, hvi, rfl⟩⟩
        · by_cases hvA : v ∈ A
          · have huAS : u ∈ A ∪ S := by
              have : u ∈ A ∪ B ∪ S := by rw [hcov]; trivial
              rcases this with (h | h) | h
              · exact Or.inl h
              · exact False.elim (hanti hvA h huv'.symm)
              · exact Or.inr h
            obtain ⟨i, hui, hvi⟩ := hTD₁.exists_bag_of_adj
              (show (G'.induce (A ∪ S)).Adj ⟨u, huAS⟩ ⟨v, Or.inl hvA⟩ from huv')
            exact ⟨Sum.inl i, ⟨_, hui, rfl⟩, ⟨_, hvi, rfl⟩⟩
          · have huBS : u ∈ B ∪ S := by
              have : u ∈ A ∪ B ∪ S := by rw [hcov]; trivial
              rcases this with (h | h) | h
              · exact False.elim (huA h)
              · exact Or.inl h
              · exact Or.inr h
            have hvBS : v ∈ B ∪ S := by
              have : v ∈ A ∪ B ∪ S := by rw [hcov]; trivial
              rcases this with (h | h) | h
              · exact False.elim (hvA h)
              · exact Or.inl h
              · exact Or.inr h
            obtain ⟨j, huj, hvj⟩ := hTD₂.exists_bag_of_adj
              (show (G'.induce (B ∪ S)).Adj ⟨u, huBS⟩ ⟨v, hvBS⟩ from huv')
            exact ⟨Sum.inr j, ⟨_, huj, rfl⟩, ⟨_, hvj, rfl⟩⟩
      · intro v ⟨a, ha⟩ ⟨b, hb⟩
        let inlFib : ∀ (hv : v ∈ A ∪ S),
            (T₁.induce {i | ⟨v, hv⟩ ∈ X₁ i}) →g (T.induce {t | v ∈ X t}) := fun hv ↦
          ⟨fun i ↦ ⟨Sum.inl i.1, ⟨⟨v, hv⟩, i.2, rfl⟩⟩, fun h ↦ Or.inl (by simpa using h)⟩
        let inrFib : ∀ (hv : v ∈ B ∪ S),
            (T₂.induce {j | ⟨v, hv⟩ ∈ X₂ j}) →g (T.induce {t | v ∈ X t}) := fun hv ↦
          ⟨fun j ↦ ⟨Sum.inr j.1, ⟨⟨v, hv⟩, j.2, rfl⟩⟩, fun h ↦ Or.inl (by simpa using h)⟩
        rcases a with i | j <;> rcases b with i' | j'
        · obtain ⟨x, hx, rfl⟩ := ha
          obtain ⟨y, hy, hyx⟩ := hb
          have hy' : x ∈ X₁ i' := Subtype.ext hyx ▸ hy
          obtain ⟨q⟩ := hTD₁.preconnected_fiber x ⟨i, hx⟩ ⟨i', hy'⟩
          exact ⟨(q.map (inlFib x.2)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
        · obtain ⟨x, hx, rfl⟩ := ha
          obtain ⟨y, hy, hyx⟩ := hb
          have hvS : x.1 ∈ S := by
            rcases x.2 with hxA | hxS
            · rcases y.2 with hyB | hyS
              · exact False.elim (Set.disjoint_left.mp hdisjAB hxA (hyx ▸ hyB))
              · exact hyx ▸ hyS
            · exact hxS
          have h1 : ⟨x.1, Or.inr hvS⟩ ∈ X₁ t₁ := ht₁ hvS
          have h2 : ⟨x.1, Or.inr hvS⟩ ∈ X₂ t₂ := ht₂ hvS
          have hx' : (⟨x.1, Or.inr hvS⟩ : (A ∪ S : Set V)) = x := Subtype.ext rfl
          have hy' : (⟨x.1, Or.inr hvS⟩ : (B ∪ S : Set V)) = y := Subtype.ext hyx.symm
          obtain ⟨q₁⟩ := hTD₁.preconnected_fiber x ⟨i, hx⟩ ⟨t₁, hx' ▸ h1⟩
          obtain ⟨q₂⟩ := hTD₂.preconnected_fiber ⟨x.1, Or.inr hvS⟩ ⟨t₂, h2⟩ ⟨j', hy'.symm ▸ hy⟩
          have hbr : (T.induce {t | x.1 ∈ X t}).Adj
              ⟨Sum.inl t₁, ⟨x, hx' ▸ h1, rfl⟩⟩ ⟨Sum.inr t₂, ⟨y, hy' ▸ h2, hyx⟩⟩ :=
            Or.inr (Or.inl ⟨rfl, rfl⟩)
          exact Reachable.trans
            ⟨(q₁.map (inlFib x.2)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
            ((Adj.reachable hbr).trans
              ⟨(q₂.map (inrFib (Or.inr hvS))).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩)
        · obtain ⟨x, hx, rfl⟩ := ha
          obtain ⟨y, hy, hyx⟩ := hb
          have hvS : x.1 ∈ S := by
            rcases x.2 with hxB | hxS
            · rcases y.2 with hyA | hyS
              · exact False.elim (Set.disjoint_left.mp hdisjAB (hyx ▸ hyA) hxB)
              · exact hyx ▸ hyS
            · exact hxS
          have h1 : ⟨x.1, Or.inr hvS⟩ ∈ X₁ t₁ := ht₁ hvS
          have h2 : ⟨x.1, Or.inr hvS⟩ ∈ X₂ t₂ := ht₂ hvS
          have hx' : (⟨x.1, Or.inr hvS⟩ : (B ∪ S : Set V)) = x := Subtype.ext rfl
          have hy' : (⟨x.1, Or.inr hvS⟩ : (A ∪ S : Set V)) = y := Subtype.ext hyx.symm
          obtain ⟨q₁⟩ := hTD₂.preconnected_fiber x ⟨j, hx⟩ ⟨t₂, hx' ▸ h2⟩
          obtain ⟨q₂⟩ := hTD₁.preconnected_fiber ⟨x.1, Or.inr hvS⟩ ⟨t₁, h1⟩ ⟨i', hy'.symm ▸ hy⟩
          have hbr : (T.induce {t | x.1 ∈ X t}).Adj
              ⟨Sum.inr t₂, ⟨x, hx' ▸ h2, rfl⟩⟩ ⟨Sum.inl t₁, ⟨y, hy' ▸ h1, hyx⟩⟩ :=
            Or.inr (Or.inr ⟨rfl, rfl⟩)
          exact Reachable.trans
            ⟨(q₁.map (inrFib x.2)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
            ((Adj.reachable hbr).trans
              ⟨(q₂.map (inlFib (Or.inr hvS))).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩)
        · obtain ⟨x, hx, rfl⟩ := ha
          obtain ⟨y, hy, hyx⟩ := hb
          have hy' : x ∈ X₂ j' := Subtype.ext hyx ▸ hy
          obtain ⟨q⟩ := hTD₂.preconnected_fiber x ⟨j, hx⟩ ⟨j', hy'⟩
          exact ⟨(q.map (inrFib x.2)).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
    · intro t
      refine ⟨Set.toFinite _, ?_⟩
      cases t with
      | inl i =>
        simp only [X, Sum.elim_inl, Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (hwidth₁ i).2
      | inr j =>
        simp only [X, Sum.elim_inr, Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (hwidth₂ j).2
  · rw [inducesSeparator_iff]
    refine ⟨Sum.inl t₁, Sum.inr t₂, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    ext v
    simp only [Set.mem_inter_iff, X, Sum.elim_inl, Sum.elim_inr, Set.mem_image]
    constructor
    · rintro ⟨⟨x, _, rfl⟩, ⟨y, _, hyx⟩⟩
      rcases x.2 with hxA | hxS
      · rcases y.2 with hyB | hyS
        · exact False.elim (Set.disjoint_left.mp hdisjAB hxA (hyx ▸ hyB))
        · exact hyx ▸ hyS
      · exact hxS
    · intro hvS
      exact ⟨⟨⟨v, Or.inr hvS⟩, ht₁ hvS, rfl⟩, ⟨⟨v, Or.inr hvS⟩, ht₂ hvS, rfl⟩⟩

end MinorSafe

end Papers.arxiv_2108_07551
