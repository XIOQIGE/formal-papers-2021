module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_12901.Rothberger

/-!
# Topological Hurewicz and Pawlikowski Theorems via Open-Set Lattices (`arXiv:2102.12901`)

Bridges selection principles and Player I winning strategies on `TopologicalSpace.Opens X` (with
respect to `Order.supCovers ⊤`) to unrestricted open covers
`Topology.unrestrictedCoversIn {U : Set X | IsOpen U}` and proper open covers
`Topology.properOpenCovers X`, deriving the classical topological Hurewicz and Pawlikowski
theorems together with unconditional non-degenerate witnesses on discrete `Bool`.

## Main declarations

- `hasFinSelection_supCovers_top_opens_iff`, `hasWinningFinStrategyOne_supCovers_top_opens_iff`,
  `hasFinSelection_unrestrictedOpenCovers_iff_not_hasWinningFinStrategyOne`,
  `hasFinSelection_properOpenCovers_iff_not_hasWinningFinStrategyOne`: open-set lattice bridges
  and topological Hurewicz theorems for $S_{\mathrm{fin}}$ and $\mathsf{G}_{\mathrm{fin}}$.
- `hasSingleSelection_supCovers_top_opens_iff`,
  `hasWinningSingleStrategyOne_supCovers_top_opens_iff`,
  `hasSingleSelection_unrestrictedOpenCovers_iff_not_hasWinningSingleStrategyOne`,
  `hasSingleSelection_properOpenCovers_iff_not_hasWinningSingleStrategyOne`:
  open-set lattice bridges and topological Pawlikowski theorems for $S_1$ and $\mathsf{G}_1$.
- `hasSingleSelection_properOpenCovers_bool`,
  `not_hasWinningFinStrategyOne_properOpenCovers_bool`,
  `not_hasWinningSingleStrategyOne_properOpenCovers_bool`: unconditional non-degenerate
  intended-domain witnesses on `Bool`.

## Source correspondence

- `lattices.tex`:
  - Introduction & Section 1 (``):
    `hasFinSelection_unrestrictedOpenCovers_iff_not_hasWinningFinStrategyOne`,
    `hasFinSelection_properOpenCovers_iff_not_hasWinningFinStrategyOne`.
  - Introduction & Section 2 (``):
    `hasSingleSelection_unrestrictedOpenCovers_iff_not_hasWinningSingleStrategyOne`,
    `hasSingleSelection_properOpenCovers_iff_not_hasWinningSingleStrategyOne`.
-/

public section

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

/-! ### Open-set lattice bridges -/

section OpenLatticeBridge

private noncomputable def toOpenFinset {X : Type*} [TopologicalSpace X]
    (F : Finset (Set X)) : Finset (TopologicalSpace.Opens X) := by
  classical
  exact (F.finite_toSet.preimage SetLike.coe_injective.injOn).toFinset

private lemma mem_toOpenFinset_iff {X : Type*} [TopologicalSpace X]
    {F : Finset (Set X)} {W : TopologicalSpace.Opens X} :
    W ∈ toOpenFinset F ↔ (W : Set X) ∈ F := by
  classical
  simp [toOpenFinset]

private noncomputable def toOpen {X : Type*} [TopologicalSpace X] (U : Set X) :
    TopologicalSpace.Opens X := by
  classical
  exact if h : IsOpen U then ⟨U, h⟩ else ⊥

private lemma toOpen_coe_of_isOpen {X : Type*} [TopologicalSpace X] {U : Set X} (h : IsOpen U) :
    ((toOpen U : TopologicalSpace.Opens X) : Set X) = U := by
  classical
  simp [toOpen, h]

private lemma image_coe_supCovers_top_iff {X : Type*} [TopologicalSpace X]
    {𝒰 : Set (TopologicalSpace.Opens X)} :
    (((↑) : TopologicalSpace.Opens X → Set X) '' 𝒰) ∈
        Topology.unrestrictedCoversIn {U : Set X | IsOpen U} ↔
      𝒰 ∈ supCovers (⊤ : TopologicalSpace.Opens X) := by
  rw [Topology.mem_unrestrictedCoversIn_iff, Topology.isUnrestrictedCover_iff,
    TopologicalSpace.Opens.mem_supCovers_top_iff]
  refine ⟨fun ⟨_, hcov⟩ ↦ ?_, fun hcov ↦ ⟨?_, ?_⟩⟩
  · simpa [Set.sUnion_image] using hcov
  · rintro _ ⟨W, _, rfl⟩
    exact W.isOpen
  · simpa [Set.sUnion_image] using hcov

private lemma preimage_coe_mem_supCovers_top {X : Type*} [TopologicalSpace X] {𝒱 : Set (Set X)}
    (h𝒱 : 𝒱 ∈ Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) :
    (((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' 𝒱) ∈
      supCovers (⊤ : TopologicalSpace.Opens X) := by
  have himg : ((↑) : TopologicalSpace.Opens X → Set X) ''
      (((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' 𝒱) = 𝒱 := by
    ext U
    refine ⟨fun ⟨_, hW, hWU⟩ ↦ hWU ▸ hW, fun hU ↦
      ⟨⟨U, (Topology.mem_unrestrictedCoversIn_iff.mp h𝒱).1 hU⟩, hU, rfl⟩⟩
  rw [← image_coe_supCovers_top_iff, himg]
  exact h𝒱

private lemma image_coe_range_eq {X : Type*} [TopologicalSpace X]
    {u' : ℕ → TopologicalSpace.Opens X} {u : ℕ → Set X} (h : ∀ n, (u' n : Set X) = u n) :
    ((↑) : TopologicalSpace.Opens X → Set X) '' Set.range u' = Set.range u := by
  ext V
  simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨n, hn⟩, hWV⟩ ↦ ⟨n, hWV ▸ hn ▸ (h n).symm⟩,
    fun ⟨n, hn⟩ ↦ ⟨u' n, ⟨n, rfl⟩, hn ▸ h n⟩⟩

private lemma image_coe_iUnion_toOpenFinset {X : Type*} [TopologicalSpace X]
    {F : ℕ → Finset (Set X)}
    (hopen : (⋃ n : ℕ, (F n : Set (Set X))) ⊆ {U : Set X | IsOpen U}) :
    ((↑) : TopologicalSpace.Opens X → Set X) '' (⋃ n : ℕ, (toOpenFinset (F n) : Set _)) =
      ⋃ n : ℕ, (F n : Set (Set X)) := by
  rw [Set.image_iUnion]
  refine Set.iUnion_congr fun n ↦ ?_
  ext U
  simp only [Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨W, hW, hWU⟩ ↦ hWU ▸ mem_toOpenFinset_iff.mp hW, fun hU ↦ ?_⟩
  exact ⟨⟨U, hopen (Set.mem_iUnion.mpr ⟨n, hU⟩)⟩, mem_toOpenFinset_iff.mpr hU, rfl⟩

private lemma iUnion_image_coe_eq {X : Type*} [TopologicalSpace X]
    (G : ℕ → Finset (TopologicalSpace.Opens X)) :
    (⋃ n : ℕ, ((G n).image ((↑) : TopologicalSpace.Opens X → Set X) : Set (Set X))) =
      ((↑) : TopologicalSpace.Opens X → Set X) '' (⋃ n : ℕ, (G n : Set _)) := by
  simp [Set.image_iUnion]

end OpenLatticeBridge

/-! ### Topological Hurewicz theorem -/

section TopologicalHurewicz

/-- Finite selection $S_{\mathrm{fin}}$ on `Order.supCovers (⊤ : TopologicalSpace.Opens X)` is
equivalent to finite selection on unrestricted open covers of `X`. -/
theorem hasFinSelection_supCovers_top_opens_iff {X : Type*} [TopologicalSpace X] :
    Topology.HasFinSelection (supCovers (⊤ : TopologicalSpace.Opens X))
      (supCovers (⊤ : TopologicalSpace.Opens X)) ↔
    Topology.HasFinSelection (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [Topology.hasFinSelection_iff, Topology.hasFinSelection_iff]
  constructor
  · intro h U hU
    obtain ⟨V', hV', hV'sup⟩ := h (fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' U n)
      fun n ↦ preimage_coe_mem_supCovers_top (hU n)
    refine ⟨fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) '' V' n,
      fun n ↦ ⟨fun _ ⟨_, hW, h⟩ ↦ h ▸ (hV' n).1 hW, (hV' n).2.image _⟩, ?_⟩
    rw [← Set.image_iUnion]
    exact image_coe_supCovers_top_iff.mpr hV'sup
  · intro h U' hU'
    obtain ⟨V, hV, hVcov⟩ := h (fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) '' U' n)
      fun n ↦ image_coe_supCovers_top_iff.mpr (hU' n)
    refine ⟨fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' V n, fun n ↦ ⟨fun W hW ↦ ?_,
      (hV n).2.preimage SetLike.coe_injective.injOn⟩, ?_⟩
    · obtain ⟨_, hW₀, hEq⟩ := (hV n).1 hW
      exact (SetLike.coe_injective hEq) ▸ hW₀
    · rw [← Set.preimage_iUnion]
      exact preimage_coe_mem_supCovers_top hVcov

/-- Existence of a winning Player I strategy in
$\mathsf{G}_{\mathrm{fin}}(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ on
`TopologicalSpace.Opens X` is equivalent to existence of a winning Player I strategy in
$\mathsf{G}_{\mathrm{fin}}$ on unrestricted open covers of `X`. -/
theorem hasWinningFinStrategyOne_supCovers_top_opens_iff {X : Type*} [TopologicalSpace X] :
    Topology.HasWinningFinStrategyOne (supCovers (⊤ : TopologicalSpace.Opens X))
      (supCovers (⊤ : TopologicalSpace.Opens X)) ↔
    Topology.HasWinningFinStrategyOne (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [Topology.hasWinningFinStrategyOne_iff, Topology.hasWinningFinStrategyOne_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [Topology.isWinningFinOne_iff] at hσ
    let τ : List (Finset (Set X)) → Set (Set X) := fun s ↦ (↑) '' σ (s.map toOpenFinset)
    refine ⟨τ, Topology.isWinningFinOne_iff.mpr ⟨Topology.isFinGameStrategy_iff.mpr fun s ↦ ?_,
      fun F hF hFcov ↦ ?_⟩⟩
    · exact image_coe_supCovers_top_iff.mpr (hσ.1.mem _)
    · let G := fun n ↦ toOpenFinset (F n)
      have hG_legal : Topology.IsLegalFinPlay σ G := by
        rw [Topology.isLegalFinPlay_iff]
        intro n W hW
        obtain ⟨W', hW', hEq⟩ := (Topology.isLegalFinPlay_iff.mp hF) n (mem_toOpenFinset_iff.mp hW)
        rw [List.map_ofFn] at hW'
        exact (SetLike.coe_injective hEq) ▸ hW'
      have himg := image_coe_iUnion_toOpenFinset (Topology.mem_unrestrictedCoversIn_iff.mp hFcov).1
      rw [← himg, image_coe_supCovers_top_iff] at hFcov
      exact hσ.2 G hG_legal hFcov
  · rintro ⟨τ, hτ⟩
    rw [Topology.isWinningFinOne_iff] at hτ
    let σ : List (Finset (TopologicalSpace.Opens X)) → Set (TopologicalSpace.Opens X) :=
      fun s ↦ ((↑) : TopologicalSpace.Opens X → Set X) ⁻¹'
        τ (s.map fun F ↦ F.image ((↑) : TopologicalSpace.Opens X → Set X))
    refine ⟨σ, Topology.isWinningFinOne_iff.mpr ⟨Topology.isFinGameStrategy_iff.mpr fun s ↦ ?_,
      fun G hG hGcov ↦ ?_⟩⟩
    · exact preimage_coe_mem_supCovers_top (hτ.1.mem _)
    · let F := fun n ↦ (G n).image ((↑) : TopologicalSpace.Opens X → Set X)
      have hF_legal : Topology.IsLegalFinPlay τ F := by
        rw [Topology.isLegalFinPlay_iff]
        intro n U hU
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
        have hWσ := (Topology.isLegalFinPlay_iff.mp hG) n hW
        dsimp only [σ] at hWσ
        rwa [List.map_ofFn] at hWσ
      rw [← image_coe_supCovers_top_iff, ← iUnion_image_coe_eq G] at hGcov
      exact hτ.2 F hF_legal hGcov

/-- Topological Hurewicz theorem for unrestricted open covers: a topological space `X` satisfies
$S_{\mathrm{fin}}$ on unrestricted open covers if and only if Player I has no winning strategy in
$\mathsf{G}_{\mathrm{fin}}$ on unrestricted open covers. -/
theorem hasFinSelection_unrestrictedOpenCovers_iff_not_hasWinningFinStrategyOne
    (X : Type*) [TopologicalSpace X] :
    Topology.HasFinSelection (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) ↔
      ¬ Topology.HasWinningFinStrategyOne
        (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
        (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [← hasFinSelection_supCovers_top_opens_iff,
    ← hasWinningFinStrategyOne_supCovers_top_opens_iff]
  exact hasFinSelection_supCovers_iff_not_hasWinningFinStrategyOne (⊤ : TopologicalSpace.Opens X)

/-- Classical topological Hurewicz theorem: a topological space `X` satisfies the Menger property
$S_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$ on proper open covers if and only if Player I
has no winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$. -/
theorem hasFinSelection_properOpenCovers_iff_not_hasWinningFinStrategyOne
    (X : Type*) [TopologicalSpace X] :
    Topology.HasFinSelection (Topology.properOpenCovers X) (Topology.properOpenCovers X) ↔
      ¬ Topology.HasWinningFinStrategyOne (Topology.properOpenCovers X)
        (Topology.properOpenCovers X) := by
  rw [Topology.hasFinSelection_properOpenCovers_iff_unrestricted,
    Topology.hasWinningFinStrategyOne_properOpenCovers_iff_unrestricted]
  exact hasFinSelection_unrestrictedOpenCovers_iff_not_hasWinningFinStrategyOne X

end TopologicalHurewicz

/-! ### Topological Pawlikowski theorem -/

section TopologicalPawlikowski

/-- Single selection $S_1$ on `Order.supCovers (⊤ : TopologicalSpace.Opens X)` is equivalent to
single selection on unrestricted open covers of `X`. -/
theorem hasSingleSelection_supCovers_top_opens_iff {X : Type*} [TopologicalSpace X] :
    Topology.HasSingleSelection (supCovers (⊤ : TopologicalSpace.Opens X))
      (supCovers (⊤ : TopologicalSpace.Opens X)) ↔
    Topology.HasSingleSelection (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [Topology.hasSingleSelection_iff, Topology.hasSingleSelection_iff]
  constructor
  · intro h U hU
    obtain ⟨u', hu', hu'sup⟩ := h (fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) ⁻¹' U n)
      fun n ↦ preimage_coe_mem_supCovers_top (hU n)
    refine ⟨fun n ↦ (u' n : Set X), fun n ↦ hu' n, ?_⟩
    rw [← image_coe_range_eq (fun _ ↦ rfl)]
    exact image_coe_supCovers_top_iff.mpr hu'sup
  · intro h U' hU'
    obtain ⟨u, hu, hucov⟩ := h (fun n ↦ ((↑) : TopologicalSpace.Opens X → Set X) '' U' n)
      fun n ↦ image_coe_supCovers_top_iff.mpr (hU' n)
    choose u' hu'_mem hu'_eq using hu
    refine ⟨u', hu'_mem, ?_⟩
    rw [← image_coe_supCovers_top_iff, image_coe_range_eq hu'_eq]
    exact hucov

/-- Existence of a winning Player I strategy in
$\mathsf{G}_1(\mathsf{V}_{\top}, \mathsf{V}_{\top})$ on `TopologicalSpace.Opens X` is equivalent
to existence of a winning Player I strategy in $\mathsf{G}_1$ on unrestricted open covers of
`X`. -/
theorem hasWinningSingleStrategyOne_supCovers_top_opens_iff {X : Type*} [TopologicalSpace X] :
    Topology.HasWinningSingleStrategyOne (supCovers (⊤ : TopologicalSpace.Opens X))
      (supCovers (⊤ : TopologicalSpace.Opens X)) ↔
    Topology.HasWinningSingleStrategyOne (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [Topology.hasWinningSingleStrategyOne_iff, Topology.hasWinningSingleStrategyOne_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [Topology.isWinningSingleOne_iff] at hσ
    let τ : List (Set X) → Set (Set X) := fun s ↦ (↑) '' σ (s.map toOpen)
    refine ⟨τ, Topology.isWinningSingleOne_iff.mpr
      ⟨Topology.isSingleGameStrategy_iff.mpr fun s ↦ ?_, fun u hu hucov ↦ ?_⟩⟩
    · exact image_coe_supCovers_top_iff.mpr (hσ.1.mem _)
    · let g := fun n ↦ toOpen (u n)
      have hg_coe : ∀ n, (g n : Set X) = u n := fun n ↦
        toOpen_coe_of_isOpen ((Topology.mem_unrestrictedCoversIn_iff.mp hucov).1 ⟨n, rfl⟩)
      have hg_legal : Topology.IsLegalSinglePlay σ g := by
        rw [Topology.isLegalSinglePlay_iff]
        intro n
        obtain ⟨W', hW', hEq⟩ := (Topology.isLegalSinglePlay_iff.mp hu) n
        rw [List.map_ofFn] at hW'
        exact (SetLike.coe_injective (hEq.trans (hg_coe n).symm)) ▸ hW'
      rw [← image_coe_range_eq hg_coe, image_coe_supCovers_top_iff] at hucov
      exact hσ.2 g hg_legal hucov
  · rintro ⟨τ, hτ⟩
    rw [Topology.isWinningSingleOne_iff] at hτ
    let σ : List (TopologicalSpace.Opens X) → Set (TopologicalSpace.Opens X) :=
      fun s ↦ ((↑) : TopologicalSpace.Opens X → Set X) ⁻¹'
        τ (s.map ((↑) : TopologicalSpace.Opens X → Set X))
    refine ⟨σ, Topology.isWinningSingleOne_iff.mpr
      ⟨Topology.isSingleGameStrategy_iff.mpr fun s ↦ ?_, fun g hg hgcov ↦ ?_⟩⟩
    · exact preimage_coe_mem_supCovers_top (hτ.1.mem _)
    · let u : ℕ → Set X := fun n ↦ (g n : Set X)
      have hu_legal : Topology.IsLegalSinglePlay τ u := by
        rw [Topology.isLegalSinglePlay_iff]
        intro n
        simpa [σ, List.map_ofFn, u, Function.comp_def] using
          (Topology.isLegalSinglePlay_iff.mp hg) n
      rw [← image_coe_supCovers_top_iff, image_coe_range_eq (fun _ ↦ rfl)] at hgcov
      exact hτ.2 u hu_legal hgcov

/-- Topological Pawlikowski theorem for unrestricted open covers: a topological space `X`
satisfies $S_1$ on unrestricted open covers if and only if Player I has no winning strategy in
$\mathsf{G}_1$ on unrestricted open covers. -/
theorem hasSingleSelection_unrestrictedOpenCovers_iff_not_hasWinningSingleStrategyOne
    (X : Type*) [TopologicalSpace X] :
    Topology.HasSingleSelection (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
      (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) ↔
      ¬ Topology.HasWinningSingleStrategyOne
        (Topology.unrestrictedCoversIn {U : Set X | IsOpen U})
        (Topology.unrestrictedCoversIn {U : Set X | IsOpen U}) := by
  rw [← hasSingleSelection_supCovers_top_opens_iff,
    ← hasWinningSingleStrategyOne_supCovers_top_opens_iff]
  exact hasSingleSelection_supCovers_top_iff_not_hasWinningSingleStrategyOne

/-- Classical topological Pawlikowski theorem: a topological space `X` satisfies the Rothberger
property $S_1(\mathcal{O}(X), \mathcal{O}(X))$ on proper open covers if and only if Player I
has no winning strategy in $\mathsf{G}_1(\mathcal{O}(X), \mathcal{O}(X))$. -/
theorem hasSingleSelection_properOpenCovers_iff_not_hasWinningSingleStrategyOne
    (X : Type*) [TopologicalSpace X] :
    Topology.HasSingleSelection (Topology.properOpenCovers X) (Topology.properOpenCovers X) ↔
      ¬ Topology.HasWinningSingleStrategyOne (Topology.properOpenCovers X)
        (Topology.properOpenCovers X) := by
  by_cases hne : Nonempty X
  · rw [Topology.hasSingleSelection_properOpenCovers_iff_unrestricted,
      Topology.hasWinningSingleStrategyOne_properOpenCovers_iff_unrestricted]
    exact hasSingleSelection_unrestrictedOpenCovers_iff_not_hasWinningSingleStrategyOne X
  · have hempty : IsEmpty X := not_nonempty_iff.mp hne
    have hemp_mem : (∅ : Set (Set X)) ∈ Topology.properOpenCovers X :=
      Topology.mem_properOpenCovers_iff.mpr
        ⟨fun _ h ↦ h.elim, Topology.isProperCover_iff.mpr
          ⟨Set.eq_univ_of_forall isEmptyElim, fun h ↦ h⟩⟩
    refine iff_of_false ?_ ?_
    · intro hsel
      obtain ⟨u, hu, _⟩ :=
        (Topology.hasSingleSelection_iff.mp hsel) (fun _ ↦ ∅) (fun _ ↦ hemp_mem)
      exact hu 0
    · intro hnot
      apply hnot
      rw [Topology.hasWinningSingleStrategyOne_iff]
      refine ⟨fun _ ↦ ∅, Topology.isWinningSingleOne_iff.mpr
        ⟨Topology.isSingleGameStrategy_iff.mpr fun _ ↦ hemp_mem, fun u hu _ ↦ ?_⟩⟩
      exact (Topology.isLegalSinglePlay_iff.mp hu) 0

end TopologicalPawlikowski

/-! ### Unconditional non-degenerate intended-domain witnesses on `Bool` -/

section TopologicalWitnesses

private lemma singleton_mem_of_mem_properOpenCovers_bool {𝒰 : Set (Set Bool)}
    (h𝒰 : 𝒰 ∈ Topology.properOpenCovers Bool) (b : Bool) : {b} ∈ 𝒰 := by
  rw [Topology.mem_properOpenCovers_iff, Topology.isProperCover_iff] at h𝒰
  obtain ⟨_, hcov, huniv⟩ := h𝒰
  obtain ⟨U, hU, hbU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ b)
  have hne : U ≠ Set.univ := fun h ↦ huniv (h ▸ hU)
  have hsub : U = {b} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hbU⟩
    by_contra hxb
    apply hne
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
    cases b <;> cases x <;> cases y <;> simp_all
  exact hsub ▸ hU

/-- Unconditional non-degenerate intended-domain witness on discrete `Bool`: `Bool` satisfies the
Rothberger single-selection property $S_1(\mathcal{O}(\mathrm{Bool}), \mathcal{O}(\mathrm{Bool}))$
on proper open covers. -/
theorem hasSingleSelection_properOpenCovers_bool :
    Topology.HasSingleSelection (Topology.properOpenCovers Bool) (Topology.properOpenCovers Bool) :=
  Topology.hasSingleSelection_iff.mpr fun 𝒰 h𝒰 ↦ by
    let u : ℕ → Set Bool := fun n ↦ if n = 0 then {false} else {true}
    refine ⟨u, fun n ↦ ?_, Topology.mem_properOpenCovers_iff.mpr
      ⟨fun _ _ ↦ isOpen_discrete _, Topology.isProperCover_iff.mpr
        ⟨Set.eq_univ_iff_forall.mpr fun b ↦ ?_, ?_⟩⟩⟩
    · rcases n with _ | k
      · exact singleton_mem_of_mem_properOpenCovers_bool (h𝒰 0) false
      · exact singleton_mem_of_mem_properOpenCovers_bool (h𝒰 (k + 1)) true
    · cases b with
      | false => exact Set.mem_sUnion.mpr ⟨u 0, ⟨0, rfl⟩, rfl⟩
      | true => exact Set.mem_sUnion.mpr ⟨u 1, ⟨1, rfl⟩, rfl⟩
    · rintro ⟨n, hn⟩
      rcases n with _ | k
      · have hmem : true ∈ u 0 := hn.symm ▸ Set.mem_univ true
        simp [u] at hmem
      · have hmem : false ∈ u (k + 1) := hn.symm ▸ Set.mem_univ false
        simp [u] at hmem

/-- Unconditional non-degenerate intended-domain witness on discrete `Bool`: Player I has no
winning strategy in $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(\mathrm{Bool}),
\mathcal{O}(\mathrm{Bool}))$. -/
theorem not_hasWinningFinStrategyOne_properOpenCovers_bool :
    ¬ Topology.HasWinningFinStrategyOne (Topology.properOpenCovers Bool)
      (Topology.properOpenCovers Bool) :=
  (hasFinSelection_properOpenCovers_iff_not_hasWinningFinStrategyOne Bool).mp
    hasSingleSelection_properOpenCovers_bool.hasFinSelection

/-- Unconditional non-degenerate intended-domain witness on discrete `Bool`: Player I has no
winning strategy in $\mathsf{G}_1(\mathcal{O}(\mathrm{Bool}), \mathcal{O}(\mathrm{Bool}))$. -/
theorem not_hasWinningSingleStrategyOne_properOpenCovers_bool :
    ¬ Topology.HasWinningSingleStrategyOne (Topology.properOpenCovers Bool)
      (Topology.properOpenCovers Bool) :=
  (hasSingleSelection_properOpenCovers_iff_not_hasWinningSingleStrategyOne Bool).mp
    hasSingleSelection_properOpenCovers_bool

end TopologicalWitnesses

end Papers.arxiv_2102_12901
