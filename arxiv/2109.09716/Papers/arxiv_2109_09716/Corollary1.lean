module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09716.Assertion3
public import Papers.arxiv_2109_09716.Proposition1

/-!
# Unlabelled Section 2 Proposition, Corollary 1 (``), and Finite Grothendieck Extension

Formalizes unconditionally under standard Lean axioms:

1. **Unlabelled Section 2 Proposition** (`scfps.tex`, lines 211–214): any separately continuous
   real-valued function on a finite product $\prod_{i=1}^n X_i$ in which $X_1, \dots, X_{n-1}$ are
   countably compact and $X_n$ is pseudocompact extends to a separately continuous function on
   $\prod_{i=1}^n \beta X_i$ (`extendsSeparatelyContinuousPi_of_countablyCompact_except`,
   `unlabelled_proposition_p2`).
2. **Corollary 1 (``, lines 216–219)**: $n = 3$ specialization for two countably compact
   spaces $X_1, X_2$ and one pseudocompact space $X_3$ (`corollary_c1`).
3. **Finite-product Grothendieck extension** (`extendsSeparatelyContinuousPi_of_countablyCompact`):
   immediate specialization when all factors in a finite product are countably compact.

## Main declarations

- `Papers.arxiv_2109_09716.extendsSeparatelyContinuousPi_of_countablyCompact_except`:
  finite-product extension with all but at most one factor countably compact and that factor
  pseudocompact.
- `Papers.arxiv_2109_09716.unlabelled_proposition_p2`: Unlabelled Section 2 Proposition.
- `Papers.arxiv_2109_09716.corollary_c1`: Section 2 Corollary 1 (``).
- `Papers.arxiv_2109_09716.extendsSeparatelyContinuousPi_of_countablyCompact`: finite-product
  Grothendieck extension.

## Source correspondence

- `scfps.tex`:
  - Section 1, Theorem 1(c) (``, lines 119, 127):
    `extendsSeparatelyContinuousPi_of_countablyCompact`.
  - Section 2, Unlabelled Proposition (lines 211–214): `unlabelled_proposition_p2`.
  - Section 2, Corollary 1 (``, lines 216–219): `corollary_c1`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section UnlabelledPropAndCorollary1

private lemma isPseudocompact_of_countablyCompactSpace' {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace X] : TopologicalSpace.IsPseudocompact X :=
  TopologicalSpace.isPseudocompact_iff.mpr fun f ↦
    ((CountablyCompactSpace.isCountablyCompact_univ.image f.continuous).isCompact.isBounded).subset
      (by simp)

private lemma countablyCompactSpace_of_mem_or_ne {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (kₙ : ι) (hcc : ∀ i, i ≠ kₙ → CountablyCompactSpace (X i))
    (B : Set ι) {i : ι} (hcond : i ∈ B ∨ i ≠ kₙ) :
    CountablyCompactSpace (betaFactor X B i) := by
  classical
  by_cases hiB : i ∈ B
  · have : CompactSpace (betaFactor X B i) :=
      (betaFactorHomeomorphOfMem X hiB).symm.compactSpace
    exact inferInstance
  · have hine : i ≠ kₙ := hcond.resolve_left hiB
    have : CountablyCompactSpace (X i) := hcc i hine
    refine ⟨?_⟩
    have hsurj : Function.Surjective (betaFactorHomeomorphOfNotMem X hiB).symm :=
      (betaFactorHomeomorphOfNotMem X hiB).symm.surjective
    rw [← Set.image_univ_of_surjective hsurj]
    exact CountablyCompactSpace.isCountablyCompact_univ.image
      (betaFactorHomeomorphOfNotMem X hiB).symm.continuous

private lemma continuous_of_mem_closure_range_of_countablyCompact_isPseudocompact
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [CountablyCompactSpace X₁] [TopologicalSpace.IsPseudocompact X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    {h : X₂ → ℝ} (hh : h ∈ closure (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂))) :
    Continuous h := by
  obtain ⟨g, hg_sc, hg_ext⟩ :=
    extendsSeparatelyContinuous₂_of_countablyCompact_isPseudocompact hΦ
  obtain ⟨gL, hgL_sc, hgL_ext⟩ := extends_left_of_extends_both ⟨g, hg_sc, hg_ext⟩
  have hK_cpt : IsCompact (closure (Set.range (curryPointwise₂ hΦ))) :=
    isCompact_closure_range_of_extends_left hΦ ⟨gL, hgL_sc, hgL_ext⟩
  have himg_cpt : IsCompact (DFunLike.coe '' closure (Set.range (curryPointwise₂ hΦ))) :=
    hK_cpt.image PointwiseContinuousMap.isInducing_coeFn.continuous
  have himg_closed : IsClosed (DFunLike.coe '' closure (Set.range (curryPointwise₂ hΦ))) :=
    himg_cpt.isClosed
  have hsub : (Set.range fun x₁ x₂ ↦ Φ (x₁, x₂)) ⊆
      DFunLike.coe '' closure (Set.range (curryPointwise₂ hΦ)) := by
    rintro _ ⟨x₁, rfl⟩
    refine ⟨curryPointwise₂ hΦ x₁, subset_closure ⟨x₁, rfl⟩, ?_⟩
    ext x₂
    exact curryPointwise₂_apply hΦ x₁ x₂
  have hh_mem : h ∈ DFunLike.coe '' closure (Set.range (curryPointwise₂ hΦ)) :=
    closure_minimal hsub himg_closed hh
  obtain ⟨f, -, rfl⟩ := hh_mem
  exact f.continuous

/-- Any separately continuous function on a finite product $\prod_{i \in \iota} X_i$ where all
factors except possibly one (`kₙ`) are countably compact and `X kₙ` is pseudocompact extends to a
separately continuous function on $\prod_{i \in \iota} \beta X_i$. -/
theorem extendsSeparatelyContinuousPi_of_countablyCompact_except {ι : Type*} [Finite ι]
    (kₙ : ι) {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (hcc : ∀ i, i ≠ kₙ → CountablyCompactSpace (X i))
    [TopologicalSpace.IsPseudocompact (X kₙ)] {Φ : (∀ i, X i) → ℝ}
    (hΦ : IsSeparatelyContinuousPi Φ) :
    ExtendsSeparatelyContinuousPi Φ := by
  classical
  by_cases hne : ∀ i, Nonempty (X i)
  · have : ∀ i, Nonempty (X i) := hne
    let B₀ : Set ι := {i : ι | i ≠ kₙ}
    have hstep : ∃ Ψ : (∀ i, betaFactor X B₀ i) → ℝ,
        IsSeparatelyContinuousPi Ψ ∧
          ∀ x : ∀ i, X i, Ψ (fun i ↦ toBetaFactor B₀ i (x i)) = Φ x := by
      refine Set.Finite.induction_on B₀ (Set.toFinite B₀)
        (motive := fun B _ ↦ B ⊆ B₀ →
          ∃ Ψ : (∀ i, betaFactor X B i) → ℝ,
            IsSeparatelyContinuousPi Ψ ∧
              ∀ x : ∀ i, X i, Ψ (fun i ↦ toBetaFactor B i (x i)) = Φ x) ?_ ?_ Subset.rfl
      · intro _
        let e : (∀ i, betaFactor X (∅ : Set ι) i) ≃ₜ (∀ i, X i) :=
          Homeomorph.piCongrRight fun i ↦ betaFactorHomeomorphOfNotMem X (Set.notMem_empty i)
        refine ⟨Φ ∘ e, fun i y ↦ ?_, fun x ↦ ?_⟩
        · have hslice := hΦ i (e y)
          have heq : (fun u : betaFactor X (∅ : Set ι) i ↦ Φ (e (singleUpdate y i u))) =
              fun u : betaFactor X (∅ : Set ι) i ↦
                Φ (singleUpdate (e y) i
                  (betaFactorHomeomorphOfNotMem X (Set.notMem_empty i) u)) := by
            ext u
            congr 1
            ext j
            by_cases hji : j = i
            · subst hji
              simp [e]
            · simp [e, hji]
          change Continuous fun u ↦ Φ (e (singleUpdate y i u))
          rw [heq]
          exact hslice.comp (betaFactorHomeomorphOfNotMem X (Set.notMem_empty i)).continuous
        · simp only [Function.comp_apply]
          congr 1
          ext i
          exact betaFactorHomeomorphOfNotMem_toBetaFactor (Set.notMem_empty i) (x i)
      · intro k₀ B hk₀ _ ih hsub_ins
        have hsubB : B ⊆ B₀ := Set.Subset.trans (Set.subset_insert k₀ B) hsub_ins
        have hk₀B₀ : k₀ ∈ B₀ := hsub_ins (Set.mem_insert k₀ B)
        have hk₀_ne : k₀ ≠ kₙ := hk₀B₀
        obtain ⟨Ψ, hΨ_sc, hΨ_ext⟩ := ih hsubB
        let Y := betaFactor X B
        have hcc_k₀ : CountablyCompactSpace (Y k₀) :=
          countablyCompactSpace_of_mem_or_ne kₙ hcc B (Or.inr hk₀_ne)
        have hne_Y : ∀ i, Nonempty (Y i) :=
          fun i ↦ ⟨toBetaFactor B i (Classical.arbitrary (X i))⟩
        let R := ∀ j : {j : ι // j ≠ k₀}, Y j.1
        let insertCoord : Y k₀ → R → ∀ i, Y i := fun y r i ↦
          if h : i = k₀ then h ▸ y else r ⟨i, h⟩
        let φ : Y k₀ → (R → ℝ) := fun y r ↦ Ψ (insertCoord y r)
        have hφ_cont : Continuous φ := by
          refine continuous_pi fun r ↦ ?_
          have hslice := hΨ_sc k₀ (insertCoord (Classical.arbitrary (Y k₀)) r)
          have heq : (fun y : Y k₀ ↦ Ψ (insertCoord y r)) =
              fun y : Y k₀ ↦
                Ψ (singleUpdate (insertCoord (Classical.arbitrary (Y k₀)) r) k₀ y) := by
            ext y
            congr 1
            ext i
            by_cases hik : i = k₀
            · subst hik
              simp [insertCoord]
            · simp [insertCoord, hik]
          change Continuous fun y : Y k₀ ↦ Ψ (insertCoord y r)
          rw [heq]
          exact hslice
        let C : Set (R → ℝ) := closure (Set.range φ)
        have hM : ∀ r : R, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Y k₀, φ y r ∈ Set.Icc (-M) M := by
          intro r
          have hcc_img : IsCountablyCompact (Set.range fun y : Y k₀ ↦ φ y r) := by
            rw [← Set.image_univ]
            exact CountablyCompactSpace.isCountablyCompact_univ.image
              ((continuous_apply r).comp hφ_cont)
          obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
            hcc_img.isCompact.isBounded
          refine ⟨max M 0, le_max_right M 0, fun y ↦ ?_⟩
          have hy : |φ y r| ≤ M := by
            simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨y, rfl⟩
          exact abs_le.mp (hy.trans (le_max_left M 0))
        choose M _ hMr using hM
        let box : Set (R → ℝ) := Set.univ.pi fun r ↦ Set.Icc (-M r) (M r)
        have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
        have hbox_closed : IsClosed box := isClosed_set_pi fun _ _ ↦ isClosed_Icc
        have hsub_box : Set.range φ ⊆ box := by
          rintro _ ⟨y, rfl⟩ r _
          exact hMr r y
        have hC_cpt : IsCompact C := hbox_cpt.of_isClosed_subset isClosed_closure
          (closure_minimal hsub_box hbox_closed)
        have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
        have : T2Space C := inferInstance
        let φ₀ : Y k₀ → C := fun y ↦ ⟨φ y, subset_closure ⟨y, rfl⟩⟩
        have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
        let hat_φ : StoneCech (Y k₀) → C := stoneCechExtend hφ₀_cont
        let g : StoneCech (Y k₀) × R → ℝ := fun p ↦ (hat_φ p.1).1 p.2
        have hg_k₀ : ∀ r : R, Continuous fun w : StoneCech (Y k₀) ↦ g (w, r) := fun r ↦
          ((continuous_apply r).comp continuous_subtype_val).comp
            (continuous_stoneCechExtend hφ₀_cont)
        have hg_other : ∀ (w : StoneCech (Y k₀)) (j : {j : ι // j ≠ k₀}) (r : R),
            Continuous fun u : Y j.1 ↦ g (w, singleUpdate r j u) := by
          intro w j r
          let sliceMap : (R → ℝ) → (Y j.1 → ℝ) := fun q u ↦ q (singleUpdate r j u)
          have hsliceMap_cont : Continuous sliceMap :=
            continuous_pi fun u ↦ continuous_apply (singleUpdate r j u)
          let f₀ : Y k₀ × Y j.1 → ℝ := fun p ↦ Ψ (insertCoord p.1 (singleUpdate r j p.2))
          have hf₀_sc : TopologicalSpace.SeparatelyContinuous f₀ := by
            refine ⟨fun u ↦ ?_, fun y ↦ ?_⟩
            · exact (continuous_apply (singleUpdate r j u)).comp hφ_cont
            · have hslice := hΨ_sc j.1 (insertCoord y r)
              have heq : (fun u : Y j.1 ↦ f₀ (y, u)) =
                  fun u : Y j.1 ↦ Ψ (singleUpdate (insertCoord y r) j.1 u) := by
                ext u
                dsimp only [f₀]
                congr 1
                ext i
                by_cases hik : i = k₀
                · subst hik
                  have hjk : i ≠ j.1 := j.2.symm
                  simp [insertCoord, hjk]
                · by_cases hij : i = j.1
                  · subst hij
                    simp [insertCoord, hik]
                  · have hne_j : (⟨i, hik⟩ : {j : ι // j ≠ k₀}) ≠ j :=
                      fun h ↦ hij (congrArg Subtype.val h)
                    simp [insertCoord, hik, hij, hne_j]
              rw [heq]
              exact hslice
          have hmem_cl : sliceMap (hat_φ w).1 ∈ closure (Set.range fun y u ↦ f₀ (y, u)) := by
            have himg : sliceMap '' Set.range φ ⊆ Set.range fun y u ↦ f₀ (y, u) := by
              rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
              exact ⟨y, rfl⟩
            exact closure_mono himg (mem_closure_image hsliceMap_cont.continuousAt (hat_φ w).2)
          by_cases hjkₙ : j.1 = kₙ
          · have hj_notB : j.1 ∉ B := fun hjB ↦ hsubB hjB hjkₙ
            have hps_Yj : TopologicalSpace.IsPseudocompact (Y j.1) := by
              have he : Y j.1 ≃ₜ X kₙ := by
                rw [hjkₙ]
                exact betaFactorHomeomorphOfNotMem X (hjkₙ ▸ hj_notB)
              exact he.isPseudocompact_iff.mpr inferInstance
            exact continuous_of_mem_closure_range_of_countablyCompact_isPseudocompact hf₀_sc
              hmem_cl
          · have hcc_Yj : CountablyCompactSpace (Y j.1) :=
              countablyCompactSpace_of_mem_or_ne kₙ hcc B (Or.inr hjkₙ)
            have hps_Yk₀ : TopologicalSpace.IsPseudocompact (Y k₀) :=
              isPseudocompact_of_countablyCompactSpace'
            exact continuous_of_mem_closure_range_of_pseudocompact_countablyCompact hf₀_sc hmem_cl
        let e₁ : (∀ i, betaFactor Y {k₀} i) ≃ₜ StoneCech (Y k₀) × R :=
          (splitCoordHomeomorph (betaFactor Y {k₀}) k₀).trans
            ((betaFactorHomeomorphOfMem Y (Set.mem_singleton k₀)).prodCongr
              (Homeomorph.piCongrRight fun j ↦
                betaFactorHomeomorphOfNotMem Y (by simpa using j.2)))
        let e₂ : (∀ i, betaFactor Y {k₀} i) ≃ₜ (∀ i, betaFactor X (insert k₀ B) i) :=
          Homeomorph.piCongrRight fun i ↦ betaFactorInsertHomeomorph X hk₀ i
        let Ψ' : (∀ i, betaFactor X (insert k₀ B) i) → ℝ := g ∘ e₁ ∘ e₂.symm
        refine ⟨Ψ', fun i z ↦ ?_, fun x ↦ ?_⟩
        · by_cases hik : i = k₀
          · subst hik
            let hcast : betaFactor X (insert i B) i ≃ₜ StoneCech (Y i) :=
              (betaFactorInsertHomeomorph X hk₀ i).symm.trans
                (betaFactorHomeomorphOfMem Y (Set.mem_singleton i))
            have heq : (fun u ↦ Ψ' (singleUpdate z i u)) =
                fun u ↦ g (hcast u, (e₁ (e₂.symm z)).2) := by
              ext u
              simp only [Ψ', Function.comp_apply]
              congr 1
              ext
              · change (betaFactorHomeomorphOfMem Y (Set.mem_singleton i))
                    ((betaFactorInsertHomeomorph X hk₀ i).symm (singleUpdate z i u i)) =
                  (betaFactorHomeomorphOfMem Y (Set.mem_singleton i))
                    ((betaFactorInsertHomeomorph X hk₀ i).symm u)
                rw [singleUpdate_self]
              · rename_i j
                change (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                    ((betaFactorInsertHomeomorph X hk₀ j.1).symm (singleUpdate z i u j.1)) =
                  (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                    ((betaFactorInsertHomeomorph X hk₀ j.1).symm (z j.1))
                rw [singleUpdate_of_ne z j.2]
            change Continuous fun u ↦ Ψ' (singleUpdate z i u)
            rw [heq]
            exact (hg_k₀ _).comp hcast.continuous
          · let hcast : betaFactor X (insert k₀ B) i ≃ₜ Y i :=
              (betaFactorInsertHomeomorph X hk₀ i).symm.trans
                (betaFactorHomeomorphOfNotMem Y (by simpa using hik))
            have heq : (fun u ↦ Ψ' (singleUpdate z i u)) =
                fun u ↦ g ((e₁ (e₂.symm z)).1,
                  singleUpdate (e₁ (e₂.symm z)).2 ⟨i, hik⟩ (hcast u)) := by
              ext u
              simp only [Ψ', Function.comp_apply]
              congr 1
              ext
              · change (betaFactorHomeomorphOfMem Y (Set.mem_singleton k₀))
                    ((betaFactorInsertHomeomorph X hk₀ k₀).symm (singleUpdate z i u k₀)) =
                  (betaFactorHomeomorphOfMem Y (Set.mem_singleton k₀))
                    ((betaFactorInsertHomeomorph X hk₀ k₀).symm (z k₀))
                rw [singleUpdate_of_ne z (Ne.symm hik)]
              · rename_i j
                change (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                    ((betaFactorInsertHomeomorph X hk₀ j.1).symm (singleUpdate z i u j.1)) =
                  singleUpdate (e₁ (e₂.symm z)).2 ⟨i, hik⟩ (hcast u) j
                by_cases hj : j.1 = i
                · have hj_eq : j = ⟨i, hik⟩ := Subtype.ext hj
                  subst hj_eq
                  rw [singleUpdate_self, singleUpdate_self]
                  rfl
                · have hne_j : j ≠ ⟨i, hik⟩ := fun h ↦ hj (congrArg Subtype.val h)
                  rw [singleUpdate_of_ne z hj, singleUpdate_of_ne _ hne_j]
                  rfl
            change Continuous fun u ↦ Ψ' (singleUpdate z i u)
            rw [heq]
            exact (hg_other _ ⟨i, hik⟩ _).comp hcast.continuous
        · have he₂_eq : e₂.symm (fun i ↦ toBetaFactor (insert k₀ B) i (x i)) =
              fun i ↦ toBetaFactor {k₀} i (toBetaFactor B i (x i)) := by
            apply e₂.injective
            rw [e₂.apply_symm_apply]
            ext i
            exact (betaFactorInsertHomeomorph_toBetaFactor hk₀ i (x i)).symm
          simp only [Ψ', Function.comp_apply, he₂_eq]
          have he₁_eq : e₁ (fun i ↦ toBetaFactor {k₀} i (toBetaFactor B i (x i))) =
              (stoneCechUnit (toBetaFactor B k₀ (x k₀)),
                fun j : {j : ι // j ≠ k₀} ↦ toBetaFactor B j.1 (x j.1)) := by
            ext
            · simp [e₁]
            · rename_i j
              change (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                  (toBetaFactor {k₀} j.1 (toBetaFactor B j.1 (x j.1))) =
                toBetaFactor B j.1 (x j.1)
              exact betaFactorHomeomorphOfNotMem_toBetaFactor (by simpa using j.2) _
          rw [he₁_eq]
          dsimp only [g]
          have hext : hat_φ (stoneCechUnit (toBetaFactor B k₀ (x k₀))) =
              φ₀ (toBetaFactor B k₀ (x k₀)) :=
            stoneCechExtend_stoneCechUnit hφ₀_cont _
          rw [hext]
          dsimp only [φ₀, φ]
          rw [← hΨ_ext x]
          congr 1
          ext i
          by_cases hik : i = k₀
          · subst hik
            simp [insertCoord]
          · simp [insertCoord, hik]
    obtain ⟨Ψ, hΨ_sc, hΨ_ext⟩ := hstep
    let Y := betaFactor X B₀
    have hne_Y : ∀ i, Nonempty (Y i) :=
      fun i ↦ ⟨toBetaFactor B₀ i (Classical.arbitrary (X i))⟩
    let R := ∀ j : {j : ι // j ≠ kₙ}, Y j.1
    let insertCoord : Y kₙ → R → ∀ i, Y i := fun y r i ↦
      if h : i = kₙ then h ▸ y else r ⟨i, h⟩
    let φ : Y kₙ → (R → ℝ) := fun y r ↦ Ψ (insertCoord y r)
    have e_kₙ : Y kₙ ≃ₜ X kₙ := betaFactorHomeomorphOfNotMem X (by simp [B₀])
    have hps_Ykₙ : TopologicalSpace.IsPseudocompact (Y kₙ) :=
      e_kₙ.isPseudocompact_iff.mpr inferInstance
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun r ↦ ?_
      have hslice := hΨ_sc kₙ (insertCoord (Classical.arbitrary (Y kₙ)) r)
      have heq : (fun y : Y kₙ ↦ Ψ (insertCoord y r)) =
          fun y : Y kₙ ↦ Ψ (singleUpdate (insertCoord (Classical.arbitrary (Y kₙ)) r) kₙ y) := by
        ext y
        congr 1
        ext i
        by_cases hik : i = kₙ
        · subst hik
          simp [insertCoord]
        · simp [insertCoord, hik]
      change Continuous fun y : Y kₙ ↦ Ψ (insertCoord y r)
      rw [heq]
      exact hslice
    let C : Set (R → ℝ) := closure (Set.range φ)
    have hM : ∀ r : R, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Y kₙ, φ y r ∈ Set.Icc (-M) M := by
      intro r
      obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
        (hps_Ykₙ.isBounded_range ⟨fun y ↦ φ y r, (continuous_apply r).comp hφ_cont⟩)
      refine ⟨max M 0, le_max_right M 0, fun y ↦ ?_⟩
      have hy : |φ y r| ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ⟨y, rfl⟩
      exact abs_le.mp (hy.trans (le_max_left M 0))
    choose M _ hMr using hM
    let box : Set (R → ℝ) := Set.univ.pi fun r ↦ Set.Icc (-M r) (M r)
    have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hbox_closed : IsClosed box := isClosed_set_pi fun _ _ ↦ isClosed_Icc
    have hsub_box : Set.range φ ⊆ box := by
      rintro _ ⟨y, rfl⟩ r _
      exact hMr r y
    have hC_cpt : IsCompact C := hbox_cpt.of_isClosed_subset isClosed_closure
      (closure_minimal hsub_box hbox_closed)
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
    have : T2Space C := inferInstance
    let φ₀ : Y kₙ → C := fun y ↦ ⟨φ y, subset_closure ⟨y, rfl⟩⟩
    have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
    let hat_φ : StoneCech (Y kₙ) → C := stoneCechExtend hφ₀_cont
    let g : StoneCech (Y kₙ) × R → ℝ := fun p ↦ (hat_φ p.1).1 p.2
    have hg_kₙ : ∀ r : R, Continuous fun w : StoneCech (Y kₙ) ↦ g (w, r) := fun r ↦
      ((continuous_apply r).comp continuous_subtype_val).comp
        (continuous_stoneCechExtend hφ₀_cont)
    have hg_other : ∀ (w : StoneCech (Y kₙ)) (j : {j : ι // j ≠ kₙ}) (r : R),
        Continuous fun u : Y j.1 ↦ g (w, singleUpdate r j u) := by
      intro w j r
      let sliceMap : (R → ℝ) → (Y j.1 → ℝ) := fun q u ↦ q (singleUpdate r j u)
      have hsliceMap_cont : Continuous sliceMap :=
        continuous_pi fun u ↦ continuous_apply (singleUpdate r j u)
      let f₀ : Y kₙ × Y j.1 → ℝ := fun p ↦ Ψ (insertCoord p.1 (singleUpdate r j p.2))
      have hf₀_sc : TopologicalSpace.SeparatelyContinuous f₀ := by
        refine ⟨fun u ↦ ?_, fun y ↦ ?_⟩
        · exact (continuous_apply (singleUpdate r j u)).comp hφ_cont
        · have hslice := hΨ_sc j.1 (insertCoord y r)
          have heq : (fun u : Y j.1 ↦ f₀ (y, u)) =
              fun u : Y j.1 ↦ Ψ (singleUpdate (insertCoord y r) j.1 u) := by
            ext u
            dsimp only [f₀]
            congr 1
            ext i
            by_cases hik : i = kₙ
            · subst hik
              have hjk : i ≠ j.1 := j.2.symm
              simp [insertCoord, hjk]
            · by_cases hij : i = j.1
              · subst hij
                simp [insertCoord, hik]
              · have hne_j : (⟨i, hik⟩ : {j : ι // j ≠ kₙ}) ≠ j :=
                  fun h ↦ hij (congrArg Subtype.val h)
                simp [insertCoord, hik, hij, hne_j]
          rw [heq]
          exact hslice
      have hmem_cl : sliceMap (hat_φ w).1 ∈ closure (Set.range fun y u ↦ f₀ (y, u)) := by
        have himg : sliceMap '' Set.range φ ⊆ Set.range fun y u ↦ f₀ (y, u) := by
          rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
          exact ⟨y, rfl⟩
        exact closure_mono himg (mem_closure_image hsliceMap_cont.continuousAt (hat_φ w).2)
      have hcc_Yj : CountablyCompactSpace (Y j.1) :=
        countablyCompactSpace_of_mem_or_ne kₙ hcc B₀ (Or.inr j.2)
      exact continuous_of_mem_closure_range_of_pseudocompact_countablyCompact hf₀_sc hmem_cl
    let e₁ : (∀ i, betaFactor Y {kₙ} i) ≃ₜ StoneCech (Y kₙ) × R :=
      (splitCoordHomeomorph (betaFactor Y {kₙ}) kₙ).trans
        ((betaFactorHomeomorphOfMem Y (Set.mem_singleton kₙ)).prodCongr
          (Homeomorph.piCongrRight fun j ↦
            betaFactorHomeomorphOfNotMem Y (by simpa using j.2)))
    let e₂ : (∀ i, betaFactor Y {kₙ} i) ≃ₜ (∀ i, betaFactor X (insert kₙ B₀) i) :=
      Homeomorph.piCongrRight fun i ↦
        betaFactorInsertHomeomorph X (by simp [B₀]) i
    have hB₀_univ : insert kₙ B₀ = Set.univ := by
      ext i
      simp [B₀, em]
    let e₃ : (∀ i, betaFactor X (insert kₙ B₀) i) ≃ₜ (∀ i, StoneCech (X i)) :=
      Homeomorph.piCongrRight fun i ↦
        betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ i)
    let hatΦ : (∀ i, StoneCech (X i)) → ℝ := fun z ↦ g (e₁ (e₂.symm (e₃.symm z)))
    refine ⟨hatΦ, fun i z ↦ ?_, fun x ↦ ?_⟩
    · by_cases hik : i = kₙ
      · subst hik
        let hcast : StoneCech (X i) ≃ₜ StoneCech (Y i) :=
          (betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ i)).symm.trans
            ((betaFactorInsertHomeomorph X (by simp [B₀]) i).symm.trans
              (betaFactorHomeomorphOfMem Y (Set.mem_singleton i)))
        have heq : (fun u ↦ hatΦ (singleUpdate z i u)) =
            fun u ↦ g (hcast u, (e₁ (e₂.symm (e₃.symm z))).2) := by
          ext u
          simp only [hatΦ]
          congr 1
          ext
          · change (betaFactorHomeomorphOfMem Y (Set.mem_singleton i))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) i).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ i)).symm
                    (singleUpdate z i u i))) =
              (betaFactorHomeomorphOfMem Y (Set.mem_singleton i))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) i).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ i)).symm u))
            rw [singleUpdate_self]
          · rename_i j
            change (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) j.1).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ j.1)).symm
                    (singleUpdate z i u j.1))) =
              (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) j.1).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ j.1)).symm
                    (z j.1)))
            rw [singleUpdate_of_ne z j.2]
        change Continuous fun u ↦ hatΦ (singleUpdate z i u)
        rw [heq]
        exact (hg_kₙ _).comp hcast.continuous
      · let hcast : StoneCech (X i) ≃ₜ Y i :=
          (betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ i)).symm.trans
            ((betaFactorInsertHomeomorph X (by simp [B₀]) i).symm.trans
              (betaFactorHomeomorphOfNotMem Y (by simpa using hik)))
        have heq : (fun u ↦ hatΦ (singleUpdate z i u)) =
            fun u ↦ g ((e₁ (e₂.symm (e₃.symm z))).1,
              singleUpdate (e₁ (e₂.symm (e₃.symm z))).2 ⟨i, hik⟩ (hcast u)) := by
          ext u
          simp only [hatΦ]
          congr 1
          ext
          · change (betaFactorHomeomorphOfMem Y (Set.mem_singleton kₙ))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) kₙ).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ kₙ)).symm
                    (singleUpdate z i u kₙ))) =
              (betaFactorHomeomorphOfMem Y (Set.mem_singleton kₙ))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) kₙ).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ kₙ)).symm
                    (z kₙ)))
            rw [singleUpdate_of_ne z (Ne.symm hik)]
          · rename_i j
            change (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
                ((betaFactorInsertHomeomorph X (by simp [B₀]) j.1).symm
                  ((betaFactorHomeomorphOfMem X (hB₀_univ.symm ▸ Set.mem_univ j.1)).symm
                    (singleUpdate z i u j.1))) =
              singleUpdate (e₁ (e₂.symm (e₃.symm z))).2 ⟨i, hik⟩ (hcast u) j
            by_cases hj : j.1 = i
            · have hj_eq : j = ⟨i, hik⟩ := Subtype.ext hj
              subst hj_eq
              rw [singleUpdate_self, singleUpdate_self]
              rfl
            · have hne_j : j ≠ ⟨i, hik⟩ := fun h ↦ hj (congrArg Subtype.val h)
              rw [singleUpdate_of_ne z hj, singleUpdate_of_ne _ hne_j]
              rfl
        change Continuous fun u ↦ hatΦ (singleUpdate z i u)
        rw [heq]
        exact (hg_other _ ⟨i, hik⟩ _).comp hcast.continuous
    · have he₃_eq : e₃.symm (fun i ↦ stoneCechUnit (x i)) =
          fun i ↦ toBetaFactor (insert kₙ B₀) i (x i) := by
        apply e₃.injective
        rw [e₃.apply_symm_apply]
        ext i
        simp [e₃]
      have he₂_eq : e₂.symm (fun i ↦ toBetaFactor (insert kₙ B₀) i (x i)) =
          fun i ↦ toBetaFactor {kₙ} i (toBetaFactor B₀ i (x i)) := by
        apply e₂.injective
        rw [e₂.apply_symm_apply]
        ext i
        exact (betaFactorInsertHomeomorph_toBetaFactor (by simp [B₀]) i (x i)).symm
      have he₁_eq : e₁ (fun i ↦ toBetaFactor {kₙ} i (toBetaFactor B₀ i (x i))) =
          (stoneCechUnit (toBetaFactor B₀ kₙ (x kₙ)),
            fun j : {j : ι // j ≠ kₙ} ↦ toBetaFactor B₀ j.1 (x j.1)) := by
        ext
        · simp [e₁]
        · rename_i j
          change (betaFactorHomeomorphOfNotMem Y (by simpa using j.2))
              (toBetaFactor {kₙ} j.1 (toBetaFactor B₀ j.1 (x j.1))) =
            toBetaFactor B₀ j.1 (x j.1)
          exact betaFactorHomeomorphOfNotMem_toBetaFactor (by simpa using j.2) _
      simp only [hatΦ]
      rw [he₃_eq, he₂_eq, he₁_eq]
      dsimp only [g]
      have hext : hat_φ (stoneCechUnit (toBetaFactor B₀ kₙ (x kₙ))) =
          φ₀ (toBetaFactor B₀ kₙ (x kₙ)) :=
        stoneCechExtend_stoneCechUnit hφ₀_cont _
      rw [hext]
      dsimp only [φ₀, φ]
      rw [← hΨ_ext x]
      congr 1
      ext i
      by_cases hik : i = kₙ
      · subst hik
        simp [insertCoord]
      · simp [insertCoord, hik]
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (X i₀) := hi₀
    have : IsEmpty (StoneCech (X i₀)) := isEmpty_stoneCech
    refine ⟨fun z ↦ isEmptyElim (z i₀), fun i z ↦ ?_, fun x ↦ isEmptyElim (x i₀)⟩
    exact continuous_iff_continuousAt.mpr fun _ ↦ isEmptyElim (z i₀)

/-- **Unlabelled Section 2 Proposition** (`scfps.tex`, lines 211–214): let
$X_1, \dots, X_{n-1}$ be countably compact spaces and let $X_n$ be a pseudocompact space. Then any
separately continuous function $\Phi : \prod_{i=1}^n X_i \to \mathbb{R}$ extends to a separately
continuous function on $\prod_{i=1}^n \beta X_i$. -/
theorem unlabelled_proposition_p2 {n : ℕ} {X : Fin n → Type*} [∀ i, TopologicalSpace (X i)]
    (hcc : ∀ i : Fin n, i.1 + 1 < n → CountablyCompactSpace (X i))
    (hps : ∀ i : Fin n, i.1 + 1 = n → TopologicalSpace.IsPseudocompact (X i))
    {Φ : (∀ i, X i) → ℝ} (hΦ : IsSeparatelyContinuousPi Φ) :
    ExtendsSeparatelyContinuousPi Φ := by
  cases n with
  | zero =>
    refine ⟨fun _ ↦ Φ finZeroElim, fun i ↦ Fin.elim0 i, fun x ↦ ?_⟩
    exact congrArg Φ (Subsingleton.elim _ _)
  | succ m =>
    let kₙ : Fin (m + 1) := Fin.last m
    have hcc' : ∀ i : Fin (m + 1), i ≠ kₙ → CountablyCompactSpace (X i) := fun i hi ↦ by
      apply hcc i
      have hlt : i.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hi (Fin.ext h))
      omega
    have : TopologicalSpace.IsPseudocompact (X kₙ) := hps kₙ (by simp [kₙ])
    exact extendsSeparatelyContinuousPi_of_countablyCompact_except kₙ hcc' hΦ

universe u₁ u₂ u₃ in
/-- **Corollary 1 (``, lines 216–219)**: if $X_1$ and $X_2$ are countably compact spaces
and $X_3$ is a pseudocompact space, then any separately continuous function
$\Phi : X_1 \times X_2 \times X_3 \to \mathbb{R}$ extends to a separately continuous function on
$\beta X_1 \times \beta X_2 \times \beta X_3$. -/
theorem corollary_c1 {X₁ : Type u₁} {X₂ : Type u₂} {X₃ : Type u₃}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    [CountablyCompactSpace X₁] [CountablyCompactSpace X₂] [TopologicalSpace.IsPseudocompact X₃]
    {Φ : X₁ × X₂ × X₃ → ℝ} (hΦ : IsSeparatelyContinuous₃ Φ) :
    ExtendsSeparatelyContinuous₃ Φ := by
  by_cases hne₁ : Nonempty X₁
  · by_cases hne₂ : Nonempty X₂
    · by_cases hne₃ : Nonempty X₃
      · have : Nonempty X₁ := hne₁
        have : Nonempty X₂ := hne₂
        have : Nonempty X₃ := hne₃
        let Y : Fin 3 → Type (max u₁ u₂ u₃) := fun i ↦ match i with
          | ⟨0, _⟩ => ULift.{max u₂ u₃, u₁} X₁
          | ⟨1, _⟩ => ULift.{max u₁ u₃, u₂} X₂
          | ⟨2, _⟩ => ULift.{max u₁ u₂, u₃} X₃
        let _ : ∀ i : Fin 3, TopologicalSpace (Y i) := fun i ↦ match i with
          | ⟨0, _⟩ => inferInstanceAs (TopologicalSpace (ULift X₁))
          | ⟨1, _⟩ => inferInstanceAs (TopologicalSpace (ULift X₂))
          | ⟨2, _⟩ => inferInstanceAs (TopologicalSpace (ULift X₃))
        let hccY : ∀ i : Fin 3, i ≠ (2 : Fin 3) → CountablyCompactSpace (Y i) := fun i hi ↦ by
          fin_cases i
          · change CountablyCompactSpace (ULift X₁)
            have he : ULift.{max u₂ u₃, u₁} X₁ ≃ₜ X₁ := Homeomorph.ulift
            refine ⟨?_⟩
            rw [← Set.image_univ_of_surjective he.symm.surjective]
            exact CountablyCompactSpace.isCountablyCompact_univ.image he.symm.continuous
          · change CountablyCompactSpace (ULift X₂)
            have he : ULift.{max u₁ u₃, u₂} X₂ ≃ₜ X₂ := Homeomorph.ulift
            refine ⟨?_⟩
            rw [← Set.image_univ_of_surjective he.symm.surjective]
            exact CountablyCompactSpace.isCountablyCompact_univ.image he.symm.continuous
          · exact False.elim (hi rfl)
        have hpsY2 : TopologicalSpace.IsPseudocompact (Y 2) := by
          change TopologicalSpace.IsPseudocompact (ULift.{max u₁ u₂, u₃} X₃)
          exact (Homeomorph.ulift : ULift.{max u₁ u₂, u₃} X₃ ≃ₜ X₃).isPseudocompact_iff.mpr
            inferInstance
        let e : (∀ i : Fin 3, Y i) ≃ₜ X₁ × X₂ × X₃ :=
          { toFun := fun y ↦ ((y 0).down, (y 1).down, (y 2).down)
            invFun := fun p i ↦ match i with
              | ⟨0, _⟩ => ULift.up p.1
              | ⟨1, _⟩ => ULift.up p.2.1
              | ⟨2, _⟩ => ULift.up p.2.2
            left_inv := fun y ↦ by
              ext i
              fin_cases i <;> rfl
            right_inv := fun ⟨_, _, _⟩ ↦ rfl
            continuous_toFun :=
              (continuous_uliftDown.comp (continuous_apply 0)).prodMk
                ((continuous_uliftDown.comp (continuous_apply 1)).prodMk
                  (continuous_uliftDown.comp (continuous_apply 2)))
            continuous_invFun := continuous_pi fun i ↦ by
              fin_cases i
              · exact continuous_uliftUp.comp continuous_fst
              · exact continuous_uliftUp.comp (continuous_fst.comp continuous_snd)
              · exact continuous_uliftUp.comp (continuous_snd.comp continuous_snd) }
        let Φ' : (∀ i : Fin 3, Y i) → ℝ := Φ ∘ e
        have hΦ'_sc : IsSeparatelyContinuousPi Φ' := fun i z ↦ by
          fin_cases i
          · have h := hΦ.1 (z 1).down (z 2).down
            have heq : (fun u : Y 0 ↦ Φ' (singleUpdate z 0 u)) =
                fun u : Y 0 ↦ Φ (u.down, (z 1).down, (z 2).down) := by
              ext u
              simp [Φ', e]
            change Continuous fun u ↦ Φ' (singleUpdate z 0 u)
            rw [heq]
            exact h.comp continuous_uliftDown
          · have h := hΦ.2.1 (z 0).down (z 2).down
            have heq : (fun u : Y 1 ↦ Φ' (singleUpdate z 1 u)) =
                fun u : Y 1 ↦ Φ ((z 0).down, u.down, (z 2).down) := by
              ext u
              simp [Φ', e]
            change Continuous fun u ↦ Φ' (singleUpdate z 1 u)
            rw [heq]
            exact h.comp continuous_uliftDown
          · have h := hΦ.2.2 (z 0).down (z 1).down
            have heq : (fun u : Y 2 ↦ Φ' (singleUpdate z 2 u)) =
                fun u : Y 2 ↦ Φ ((z 0).down, (z 1).down, u.down) := by
              ext u
              simp [Φ', e]
            change Continuous fun u ↦ Φ' (singleUpdate z 2 u)
            rw [heq]
            exact h.comp continuous_uliftDown
        obtain ⟨hatΦ', hhatΦ'_sc, hhatΦ'_ext⟩ :=
          extendsSeparatelyContinuousPi_of_countablyCompact_except (2 : Fin 3) hccY hΦ'_sc
        let b₀ : StoneCech X₁ ≃ₜ StoneCech (Y 0) :=
          TopologicalSpace.stoneCechCongr (Homeomorph.ulift.symm)
        let b₁ : StoneCech X₂ ≃ₜ StoneCech (Y 1) :=
          TopologicalSpace.stoneCechCongr (Homeomorph.ulift.symm)
        let b₂ : StoneCech X₃ ≃ₜ StoneCech (Y 2) :=
          TopologicalSpace.stoneCechCongr (Homeomorph.ulift.symm)
        let pack : StoneCech X₁ × StoneCech X₂ × StoneCech X₃ → ∀ i : Fin 3, StoneCech (Y i) :=
          fun p i ↦ match i with
            | ⟨0, _⟩ => b₀ p.1
            | ⟨1, _⟩ => b₁ p.2.1
            | ⟨2, _⟩ => b₂ p.2.2
        let y₁₀ : StoneCech X₁ := stoneCechUnit (Classical.arbitrary X₁)
        let y₂₀ : StoneCech X₂ := stoneCechUnit (Classical.arbitrary X₂)
        let y₃₀ : StoneCech X₃ := stoneCechUnit (Classical.arbitrary X₃)
        refine ⟨fun p ↦ hatΦ' (pack p), ⟨fun y₂ y₃ ↦ ?_, fun y₁ y₃ ↦ ?_, fun y₁ y₂ ↦ ?_⟩,
          fun x₁ x₂ x₃ ↦ ?_⟩
        · have heq : (fun y₁ ↦ hatΦ' (pack (y₁, y₂, y₃))) =
              fun y₁ ↦ hatΦ' (singleUpdate (pack (y₁₀, y₂, y₃)) 0 (b₀ y₁)) := by
            ext y₁
            congr 1
            ext i
            fin_cases i <;> simp [pack]
          rw [heq]
          exact (hhatΦ'_sc 0 (pack (y₁₀, y₂, y₃))).comp b₀.continuous
        · have heq : (fun y₂ ↦ hatΦ' (pack (y₁, y₂, y₃))) =
              fun y₂ ↦ hatΦ' (singleUpdate (pack (y₁, y₂₀, y₃)) 1 (b₁ y₂)) := by
            ext y₂
            congr 1
            ext i
            fin_cases i <;> simp [pack]
          rw [heq]
          exact (hhatΦ'_sc 1 (pack (y₁, y₂₀, y₃))).comp b₁.continuous
        · have heq : (fun y₃ ↦ hatΦ' (pack (y₁, y₂, y₃))) =
              fun y₃ ↦ hatΦ' (singleUpdate (pack (y₁, y₂, y₃₀)) 2 (b₂ y₃)) := by
            ext y₃
            congr 1
            ext i
            fin_cases i <;> simp [pack]
          rw [heq]
          exact (hhatΦ'_sc 2 (pack (y₁, y₂, y₃₀))).comp b₂.continuous
        · let yx : ∀ i : Fin 3, Y i := fun i ↦ match i with
            | ⟨0, _⟩ => ULift.up x₁
            | ⟨1, _⟩ => ULift.up x₂
            | ⟨2, _⟩ => ULift.up x₃
          have hpack : pack (stoneCechUnit x₁, stoneCechUnit x₂, stoneCechUnit x₃) =
              fun i ↦ stoneCechUnit (yx i) := by
            ext i
            fin_cases i <;> · simp [pack, b₀, b₁, b₂, yx]; rfl
          dsimp only
          rw [hpack, hhatΦ'_ext yx]
          rfl
      · have : IsEmpty X₃ := not_nonempty_iff.mp hne₃
        have : IsEmpty (StoneCech X₃) := isEmpty_stoneCech
        refine ⟨fun p ↦ isEmptyElim p.2.2,
          ⟨fun _ y₃ ↦ isEmptyElim y₃, fun _ y₃ ↦ isEmptyElim y₃, fun _ _ ↦ ?_⟩,
          fun _ _ x₃ ↦ isEmptyElim x₃⟩
        exact continuous_iff_continuousAt.mpr fun y₃ ↦ isEmptyElim y₃
    · have : IsEmpty X₂ := not_nonempty_iff.mp hne₂
      have : IsEmpty (StoneCech X₂) := isEmpty_stoneCech
      refine ⟨fun p ↦ isEmptyElim p.2.1,
        ⟨fun y₂ _ ↦ isEmptyElim y₂, fun _ _ ↦ ?_, fun _ y₂ ↦ isEmptyElim y₂⟩,
        fun _ x₂ _ ↦ isEmptyElim x₂⟩
      exact continuous_iff_continuousAt.mpr fun y₂ ↦ isEmptyElim y₂
  · have : IsEmpty X₁ := not_nonempty_iff.mp hne₁
    have : IsEmpty (StoneCech X₁) := isEmpty_stoneCech
    refine ⟨fun p ↦ isEmptyElim p.1,
      ⟨fun _ _ ↦ ?_, fun y₁ _ ↦ isEmptyElim y₁, fun y₁ _ ↦ isEmptyElim y₁⟩,
      fun x₁ _ _ ↦ isEmptyElim x₁⟩
    exact continuous_iff_continuousAt.mpr fun y₁ ↦ isEmptyElim y₁

/-- **Grothendieck's theorem (arbitrary finite index type)**: for any finite family of countably
compact spaces $X_i$ ($i \in \iota$), every separately continuous function
$\Phi : \prod_{i \in \iota} X_i \to \mathbb{R}$ extends to a separately continuous function on
$\prod_{i \in \iota} \beta X_i$. -/
theorem extendsSeparatelyContinuousPi_of_countablyCompact {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CountablyCompactSpace (X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : IsSeparatelyContinuousPi Φ) :
    ExtendsSeparatelyContinuousPi Φ := by
  by_cases hneι : Nonempty ι
  · let kₙ : ι := Classical.arbitrary ι
    have : TopologicalSpace.IsPseudocompact (X kₙ) := isPseudocompact_of_countablyCompactSpace'
    exact extendsSeparatelyContinuousPi_of_countablyCompact_except kₙ (fun _ _ ↦ inferInstance) hΦ
  · have : IsEmpty ι := not_nonempty_iff.mp hneι
    refine ⟨fun _ ↦ Φ isEmptyElim, fun i ↦ isEmptyElim i, fun x ↦ ?_⟩
    exact congrArg Φ (Subsingleton.elim _ _)

end UnlabelledPropAndCorollary1

end Papers.arxiv_2109_09716
