module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Primoz Skraba, Katharine Turner, "Notes on
   an Elementary Proof for the Stability of Persistence Diagrams", arXiv:2103.10723,
   https://arxiv.org/abs/2103.10723. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10723.AlgorithmicDiagram

/-!
# Bottleneck Stability of Persistence Diagrams (Lemmas 2.1–2.2 and Theorem 1.1)

This module formalizes the bottleneck distance between algorithmic persistence diagrams,
Exercise 1.2, Lemma 2.1 (`lem:finite`), Lemma 2.2 (`lem:easy`), Exercise 2.2, and the main
Bottleneck Stability Theorem (`thm:main`) from Skraba and Turner, *Notes on an Elementary Proof
for the Stability of Persistence Diagrams* (`arXiv:2103.10723`, `v1`).

## Main declarations

- `Papers.arxiv_2103_10723.orderedFiniteBottleneckDist`,
  `Papers.arxiv_2103_10723.orderedEssentialBottleneckDist`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist`,
  `Papers.arxiv_2103_10723.finiteBottleneckDist`,
  `Papers.arxiv_2103_10723.fullBottleneckDist`: bijection $L^\infty$ bottleneck distances
  between algorithmic persistence diagrams of a finite simplicial complex $K$ (Definition 1.2).
- `Papers.arxiv_2103_10723.orderedFiniteBottleneckDist_eq_zero_of_compatibleWith`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_eq_zero_of_compatibleWith`: bijection
  bottleneck invariance across arbitrary tie-breaking extensions of a partial order (Fact (3)).
- `Papers.arxiv_2103_10723.diagBottleneckDist_le_finiteBottleneckDist`: comparison between
  diagonal-padded and bijection bottleneck distances (Exercise 1.2).
- `Papers.arxiv_2103_10723.crossingSet`, `Papers.arxiv_2103_10723.finite_crossingSet`,
  `Papers.arxiv_2103_10723.ncard_crossingSet_le`: finiteness and $\binom{n}{2}$ upper bound on
  interpolation crossing times (Lemma 2.1).
- `Papers.arxiv_2103_10723.OrderConstantOn`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_lerp_le_of_hasUniqueValues`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_lerp_le_of_orderConstantOn`,
  `Papers.arxiv_2103_10723.orderedFiniteBottleneckDist_lerp_le_of_orderConstantOn`:
  constant-order interval stability across arbitrary compatible endpoint orderings both under
  uniqueness at an interior point (Lemma 2.2) and without uniqueness via midpoint tie-breaking
  (Exercise 2.2).
- `Papers.arxiv_2103_10723.fullBottleneckDist_stability_of_hasUniqueValues`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_stability`,
  `Papers.arxiv_2103_10723.fullBottleneckDist_stability`,
  `Papers.arxiv_2103_10723.finiteBottleneckDist_stability`,
  `Papers.arxiv_2103_10723.diagBottleneckDist_stability`: bottleneck stability
  $d_B(\mathrm{Dgm}(f_0), \mathrm{Dgm}(f_1)) \le \|f_0 - f_1\|_\infty$ under Assumption 2.1 via
  subdivision and telescoping, unconditionally for arbitrary face-monotone functions and
  compatible orderings via infinitesimal perturbation, and for the diagonal-padded bottleneck
  distance (Theorem 1.1).
- `Papers.arxiv_2103_10723.triangleComplex_stability_witness`,
  `Papers.arxiv_2103_10723.literalPrintedDef12_neg_on_singlePoint`,
  `Papers.arxiv_2103_10723.literalPrintedDef12_neg_on_edgeComplex`: concrete non-vacuity witness
  on the 7-simplex filled triangle with crossing filtrations, and counterexamples (both abstract and
  realized on the single-edge complex `{0, 1}`) to the literal printed Definition 1.2 formula.

## Source correspondence

- `notes.tex` Section 1 (Definition 1.2, Fact (3), & Exercise 1.2):
  `Papers.arxiv_2103_10723.finiteBottleneckDist`,
  `Papers.arxiv_2103_10723.fullBottleneckDist`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_eq_zero_of_compatibleWith`,
  `Papers.arxiv_2103_10723.diagBottleneckDist_le_finiteBottleneckDist`.
- `notes.tex` Section 2 Lemma 2.1 (``):
  `Papers.arxiv_2103_10723.crossingSet`,
  `Papers.arxiv_2103_10723.finite_crossingSet`,
  `Papers.arxiv_2103_10723.ncard_crossingSet_le`.
- `notes.tex` Section 2 Lemma 2.2 (``) &
  Exercise 2.2:
  `Papers.arxiv_2103_10723.OrderConstantOn`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_lerp_le_of_hasUniqueValues`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_lerp_le_of_orderConstantOn`,
  `Papers.arxiv_2103_10723.orderedFiniteBottleneckDist_lerp_le_of_orderConstantOn`.
- `notes.tex` Section 1 & 2 Theorem 1.1 (``):
  `Papers.arxiv_2103_10723.fullBottleneckDist_stability_of_hasUniqueValues`,
  `Papers.arxiv_2103_10723.orderedFullBottleneckDist_stability`,
  `Papers.arxiv_2103_10723.fullBottleneckDist_stability`,
  `Papers.arxiv_2103_10723.finiteBottleneckDist_stability`,
  `Papers.arxiv_2103_10723.diagBottleneckDist_stability`.

## Formalization Notes

- Definition 1.2 (`notes.tex:44`) prints
  $\max\{b(p) - d(\pi(p)), b(p) - d(\pi(p))\}$ without absolute values and repeating $b - d$
  instead of $\max\{|b(p) - b(\pi(p))|, |d(p) - d(\pi(p))|\}$ (which the authors write in
  Lemma 2.2, `notes.tex:139`). Formalized using the planar $L^\infty$ bijection distance
  `AlgebraicTopology.bijectionBottleneckDist dist`, with concrete counterexamples in
  `literalPrintedDef12_neg_on_singlePoint` and `literalPrintedDef12_neg_on_edgeComplex`.
-/

@[expose] public section

namespace Papers.arxiv_2103_10723

/-! ### Bottleneck distances between algorithmic persistence diagrams -/

section BottleneckDistances

variable {V : Type*}

/-- Canonical index equivalence
`Fin (Nat.card K.faces - 2 * boundaryRank K hK) ≃ EssentialPivot ord`. -/
noncomputable def essentialPivotIndexEquiv {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) :
    Fin (Nat.card K.faces - 2 * boundaryRank K hK) ≃ EssentialPivot ord := by
  classical
  exact (Fintype.equivFinOfCardEq (card_essentialPivot_eq ord)).symm

/-- Canonical finite persistence diagram `Fin (boundaryRank K hK) → ℝ × ℝ` associated to
`ord` and `f`. -/
noncomputable def orderedFiniteDiagram {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) (f : Finset V → ℝ) :
    Fin (boundaryRank K hK) → ℝ × ℝ :=
  finiteDiagram ord f ∘ finitePivotPairIndexEquiv ord

/-- Canonical essential birth diagram `Fin (Nat.card K.faces - 2 * boundaryRank K hK) → ℝ`
associated to `ord` and `f`. -/
noncomputable def orderedEssentialDiagram {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) (f : Finset V → ℝ) :
    Fin (Nat.card K.faces - 2 * boundaryRank K hK) → ℝ :=
  (fun j : EssentialPivot ord ↦ f (ord.toEquiv j.1).1) ∘ essentialPivotIndexEquiv ord

/-- Bijection $L^\infty$ bottleneck distance between finite persistence diagrams induced by
two orderings `ord₀, ord₁` and filtration functions `f₀, f₁`. -/
noncomputable def orderedFiniteBottleneckDist {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord₀ ord₁ : SimplexOrdering K hK) (f₀ f₁ : Finset V → ℝ) : ℝ :=
  AlgebraicTopology.bijectionBottleneckDist dist
    (orderedFiniteDiagram ord₀ f₀) (orderedFiniteDiagram ord₁ f₁)

/-- Bijection $L^\infty$ bottleneck distance between essential persistence birth times induced by
two orderings `ord₀, ord₁` and filtration functions `f₀, f₁`. -/
noncomputable def orderedEssentialBottleneckDist {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord₀ ord₁ : SimplexOrdering K hK) (f₀ f₁ : Finset V → ℝ) : ℝ :=
  AlgebraicTopology.bijectionBottleneckDist dist
    (orderedEssentialDiagram ord₀ f₀) (orderedEssentialDiagram ord₁ f₁)

/-- Full algorithmic bijection $L^\infty$ bottleneck distance combining finite pairs and essential
classes for orderings `ord₀, ord₁` and filtration functions `f₀, f₁`. -/
noncomputable def orderedFullBottleneckDist {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord₀ ord₁ : SimplexOrdering K hK) (f₀ f₁ : Finset V → ℝ) : ℝ :=
  max (orderedFiniteBottleneckDist ord₀ ord₁ f₀ f₁)
    (orderedEssentialBottleneckDist ord₀ ord₁ f₀ f₁)

/-- Finite persistence diagram of `(K, hK)` for a face-monotone function `f` using its canonical
tie-broken ordering. -/
noncomputable def canonicalFiniteDiagram {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f) :
    Fin (boundaryRank K hK) → ℝ × ℝ :=
  orderedFiniteDiagram (canonicalOrdering K hK f hf) f

/-- Finite-pair bijection $L^\infty$ bottleneck distance between `Dgm(f₀)` and `Dgm(f₁)`. -/
noncomputable def finiteBottleneckDist {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f₀ f₁ : Finset V → ℝ}
    (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁) : ℝ :=
  orderedFiniteBottleneckDist
    (canonicalOrdering K hK f₀ hf₀) (canonicalOrdering K hK f₁ hf₁) f₀ f₁

/-- Full algorithmic bijection $L^\infty$ bottleneck distance between `Dgm(f₀)` and `Dgm(f₁)`. -/
noncomputable def fullBottleneckDist {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f₀ f₁ : Finset V → ℝ}
    (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁) : ℝ :=
  orderedFullBottleneckDist
    (canonicalOrdering K hK f₀ hf₀) (canonicalOrdering K hK f₁ hf₁) f₀ f₁

/-- `orderedFullBottleneckDist` is invariant under changing the index enumeration of pivot pairs
and essential classes. -/
theorem orderedFullBottleneckDist_eq_of_equiv {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord₀ ord₁ : SimplexOrdering K hK) (f₀ f₁ : Finset V → ℝ)
    (eFin₀ : Fin (boundaryRank K hK) ≃ FinitePivotPair ord₀)
    (eFin₁ : Fin (boundaryRank K hK) ≃ FinitePivotPair ord₁)
    (eEss₀ : Fin (Nat.card K.faces - 2 * boundaryRank K hK) ≃ EssentialPivot ord₀)
    (eEss₁ : Fin (Nat.card K.faces - 2 * boundaryRank K hK) ≃ EssentialPivot ord₁) :
    orderedFullBottleneckDist ord₀ ord₁ f₀ f₁ =
      max (AlgebraicTopology.bijectionBottleneckDist dist
          (finiteDiagram ord₀ f₀ ∘ eFin₀) (finiteDiagram ord₁ f₁ ∘ eFin₁))
        (AlgebraicTopology.bijectionBottleneckDist dist
          ((fun j : EssentialPivot ord₀ ↦ f₀ (ord₀.toEquiv j.1).1) ∘ eEss₀)
          ((fun j : EssentialPivot ord₁ ↦ f₁ (ord₁.toEquiv j.1).1) ∘ eEss₁)) := by
  dsimp only [orderedFullBottleneckDist, orderedFiniteBottleneckDist,
    orderedEssentialBottleneckDist, orderedFiniteDiagram, orderedEssentialDiagram]
  congr 1
  · have h1 : finiteDiagram ord₀ f₀ ∘ finitePivotPairIndexEquiv ord₀ =
        (finiteDiagram ord₀ f₀ ∘ eFin₀) ∘
          ⇑((finitePivotPairIndexEquiv ord₀).trans eFin₀.symm) := by
      ext i : 1; simp
    have h2 : finiteDiagram ord₁ f₁ ∘ finitePivotPairIndexEquiv ord₁ =
        (finiteDiagram ord₁ f₁ ∘ eFin₁) ∘
          ⇑((finitePivotPairIndexEquiv ord₁).trans eFin₁.symm) := by
      ext i : 1; simp
    rw [h1, h2, AlgebraicTopology.bijectionBottleneckDist_comp_perm_left,
      AlgebraicTopology.bijectionBottleneckDist_comp_perm_right]
  · have h1 : (fun j : EssentialPivot ord₀ ↦ f₀ (ord₀.toEquiv j.1).1) ∘
          essentialPivotIndexEquiv ord₀ =
        ((fun j : EssentialPivot ord₀ ↦ f₀ (ord₀.toEquiv j.1).1) ∘ eEss₀) ∘
          ⇑((essentialPivotIndexEquiv ord₀).trans eEss₀.symm) := by
      ext i : 1; simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    have h2 : (fun j : EssentialPivot ord₁ ↦ f₁ (ord₁.toEquiv j.1).1) ∘
          essentialPivotIndexEquiv ord₁ =
        ((fun j : EssentialPivot ord₁ ↦ f₁ (ord₁.toEquiv j.1).1) ∘ eEss₁) ∘
          ⇑((essentialPivotIndexEquiv ord₁).trans eEss₁.symm) := by
      ext i : 1; simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [h1, h2, AlgebraicTopology.bijectionBottleneckDist_comp_perm_left,
      AlgebraicTopology.bijectionBottleneckDist_comp_perm_right]

/-- Triangle inequality for `orderedFullBottleneckDist`. -/
theorem orderedFullBottleneckDist_triangle {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord₀ ord₁ ord₂ : SimplexOrdering K hK) (f₀ f₁ f₂ : Finset V → ℝ) :
    orderedFullBottleneckDist ord₀ ord₂ f₀ f₂ ≤
      orderedFullBottleneckDist ord₀ ord₁ f₀ f₁ + orderedFullBottleneckDist ord₁ ord₂ f₁ f₂ := by
  dsimp only [orderedFullBottleneckDist, orderedFiniteBottleneckDist,
    orderedEssentialBottleneckDist]
  refine max_le ?_ ?_
  · exact (AlgebraicTopology.bijectionBottleneckDist_dist_triangle _ _ _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (AlgebraicTopology.bijectionBottleneckDist_dist_triangle _ _ _).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Triangle inequality for `fullBottleneckDist`. -/
theorem fullBottleneckDist_triangle {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f₀ f₁ f₂ : Finset V → ℝ}
    (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁) (hf₂ : K.IsFaceMonotone f₂) :
    fullBottleneckDist hK hf₀ hf₂ ≤
      fullBottleneckDist hK hf₀ hf₁ + fullBottleneckDist hK hf₁ hf₂ :=
  orderedFullBottleneckDist_triangle _ _ _ f₀ f₁ f₂

/-- Shared-ordering matching bound: when two functions `f₀, f₁` share the same compatible
`SimplexOrdering` `ord`, matching identical pivots gives
`orderedFullBottleneckDist ord ord f₀ f₁ ≤ supNormDiff K f₀ f₁`. -/
theorem orderedFullBottleneckDist_self_ordering_le {K : PreAbstractSimplicialComplex V}
    {hK : K.faces.Finite} (ord : SimplexOrdering K hK) (f₀ f₁ : Finset V → ℝ) :
    orderedFullBottleneckDist ord ord f₀ f₁ ≤ supNormDiff K f₀ f₁ := by
  dsimp only [orderedFullBottleneckDist, orderedFiniteBottleneckDist,
    orderedEssentialBottleneckDist]
  refine max_le ?_ ?_
  · refine (AlgebraicTopology.bijectionBottleneckDist_le_bijectionMatchingCost dist _ _
      (Equiv.refl _)).trans ?_
    refine AlgebraicTopology.bijectionMatchingCost_le (supNormDiff_nonneg hK f₀ f₁) fun i ↦ ?_
    simp only [orderedFiniteDiagram, Function.comp_apply, Equiv.refl_apply, finiteDiagram_apply]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le
      (abs_sub_le_supNormDiff hK f₀ f₁ (pivBirth (finitePivotPairIndexEquiv ord i)).2)
      (abs_sub_le_supNormDiff hK f₀ f₁ (pivDeath (finitePivotPairIndexEquiv ord i)).2)
  · refine (AlgebraicTopology.bijectionBottleneckDist_le_bijectionMatchingCost dist _ _
      (Equiv.refl _)).trans ?_
    refine AlgebraicTopology.bijectionMatchingCost_le (supNormDiff_nonneg hK f₀ f₁) fun i ↦ ?_
    dsimp only [orderedEssentialDiagram, Function.comp_apply, Equiv.refl_apply]
    rw [Real.dist_eq]
    exact abs_sub_le_supNormDiff hK f₀ f₁ (ord.toEquiv (essentialPivotIndexEquiv ord i).1).2

/-- Exercise 1.2: the diagonal-padded $L^\infty$ bottleneck distance is bounded above by the
fixed-index bijection $L^\infty$ bottleneck distance. -/
theorem diagBottleneckDist_le_finiteBottleneckDist {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f₀ f₁ : Finset V → ℝ}
    (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁) :
    AlgebraicTopology.diagBottleneckDist
        (canonicalFiniteDiagram hK f₀ hf₀) (canonicalFiniteDiagram hK f₁ hf₁) ≤
      finiteBottleneckDist hK hf₀ hf₁ :=
  AlgebraicTopology.diagBottleneckDist_le_bijectionBottleneckDist _ _

/-- Fact (3) (finite-diagram bijection invariance): any two filtration-compatible total orderings
`ord₁, ord₂` extending `f` have `orderedFiniteBottleneckDist ord₁ ord₂ f f = 0`. -/
theorem orderedFiniteBottleneckDist_eq_zero_of_compatibleWith
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) :
    orderedFiniteBottleneckDist ord₁ ord₂ f f = 0 := by
  obtain ⟨eFin, heFin⟩ := exists_finiteDiagram_equiv hc₁ hc₂
  let π : Fin (boundaryRank K hK) ≃ Fin (boundaryRank K hK) :=
    (finitePivotPairIndexEquiv ord₁).trans (eFin.trans (finitePivotPairIndexEquiv ord₂).symm)
  apply le_antisymm _ (AlgebraicTopology.bijectionBottleneckDist_nonneg fun _ _ ↦ dist_nonneg)
  refine (AlgebraicTopology.bijectionBottleneckDist_le_bijectionMatchingCost dist _ _ π).trans ?_
  refine AlgebraicTopology.bijectionMatchingCost_le le_rfl fun i ↦ ?_
  have hpt : orderedFiniteDiagram ord₂ f (π i) = orderedFiniteDiagram ord₁ f i := by
    simp only [orderedFiniteDiagram, Function.comp_apply, π, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    exact heFin _
  rw [hpt, dist_self]

/-- Fact (3) (essential-diagram bijection invariance): any two filtration-compatible total
orderings `ord₁, ord₂` extending `f` have `orderedEssentialBottleneckDist ord₁ ord₂ f f = 0`. -/
theorem orderedEssentialBottleneckDist_eq_zero_of_compatibleWith
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) :
    orderedEssentialBottleneckDist ord₁ ord₂ f f = 0 := by
  obtain ⟨eEss, heEss⟩ := exists_essentialDiagram_equiv hc₁ hc₂
  let π :
      Fin (Nat.card K.faces - 2 * boundaryRank K hK) ≃
        Fin (Nat.card K.faces - 2 * boundaryRank K hK) :=
    (essentialPivotIndexEquiv ord₁).trans (eEss.trans (essentialPivotIndexEquiv ord₂).symm)
  apply le_antisymm _ (AlgebraicTopology.bijectionBottleneckDist_nonneg fun _ _ ↦ dist_nonneg)
  refine (AlgebraicTopology.bijectionBottleneckDist_le_bijectionMatchingCost dist _ _ π).trans ?_
  refine AlgebraicTopology.bijectionMatchingCost_le le_rfl fun i ↦ ?_
  have hpt : orderedEssentialDiagram ord₂ f (π i) = orderedEssentialDiagram ord₁ f i := by
    simp only [orderedEssentialDiagram, Function.comp_apply, π, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    exact heEss _
  rw [hpt, dist_self]

/-- Fact (3) (full bijection invariance): any two filtration-compatible total orderings
`ord₁, ord₂` extending `f` have `orderedFullBottleneckDist ord₁ ord₂ f f = 0`. -/
theorem orderedFullBottleneckDist_eq_zero_of_compatibleWith
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord₁ ord₂ : SimplexOrdering K hK} {f : Finset V → ℝ}
    (hc₁ : ord₁.CompatibleWith f) (hc₂ : ord₂.CompatibleWith f) :
    orderedFullBottleneckDist ord₁ ord₂ f f = 0 := by
  dsimp only [orderedFullBottleneckDist]
  rw [orderedFiniteBottleneckDist_eq_zero_of_compatibleWith hc₁ hc₂,
    orderedEssentialBottleneckDist_eq_zero_of_compatibleWith hc₁ hc₂]
  simp

end BottleneckDistances

/-! ### Lemma 2.1: finiteness of linear-interpolation crossing times -/

section CrossingTimes

variable {V : Type*}

/-- Set of interpolation parameters `t ∈ [0, 1]` where two distinct simplices of `K` attain the
same interpolated value `lerp f₀ f₁ t σ = lerp f₀ f₁ t τ`. -/
def crossingSet (K : PreAbstractSimplicialComplex V) (f₀ f₁ : Finset V → ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) 1 |
    ∃ σ ∈ K, ∃ τ ∈ K, σ ≠ τ ∧ lerp f₀ f₁ t σ = lerp f₀ f₁ t τ}

/-- Under `HasUniqueValues K f₀`, `0 ∉ crossingSet K f₀ f₁`. -/
lemma zero_notMem_crossingSet {K : PreAbstractSimplicialComplex V} {f₀ f₁ : Finset V → ℝ}
    (hu₀ : HasUniqueValues K f₀) : (0 : ℝ) ∉ crossingSet K f₀ f₁ := by
  rintro ⟨_, σ, hσ, τ, hτ, hne, heq⟩
  simp only [lerp_zero] at heq
  exact hne (hu₀ hσ hτ heq)

/-- Under `HasUniqueValues K f₁`, `1 ∉ crossingSet K f₀ f₁`. -/
lemma one_notMem_crossingSet {K : PreAbstractSimplicialComplex V} {f₀ f₁ : Finset V → ℝ}
    (hu₁ : HasUniqueValues K f₁) : (1 : ℝ) ∉ crossingSet K f₀ f₁ := by
  rintro ⟨_, σ, hσ, τ, hτ, hne, heq⟩
  simp only [lerp_one] at heq
  exact hne (hu₁ hσ hτ heq)

/-- For distinct simplices `σ ≠ τ` with `f₀ σ ≠ f₀ τ`, there is at most one `t : ℝ` where
`lerp f₀ f₁ t σ = lerp f₀ f₁ t τ`. -/
lemma subsingleton_crossing_pair {f₀ f₁ : Finset V → ℝ} {σ τ : Finset V}
    (hf₀ : f₀ σ ≠ f₀ τ) :
    {t : ℝ | lerp f₀ f₁ t σ = lerp f₀ f₁ t τ}.Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  change (1 - t₁) * f₀ σ + t₁ * f₁ σ = (1 - t₁) * f₀ τ + t₁ * f₁ τ at ht₁
  change (1 - t₂) * f₀ σ + t₂ * f₁ σ = (1 - t₂) * f₀ τ + t₂ * f₁ τ at ht₂
  have h1 : (f₀ σ - f₀ τ) + t₁ * ((f₁ σ - f₀ σ) - (f₁ τ - f₀ τ)) = 0 := by linarith
  have h2 : (f₀ σ - f₀ τ) + t₂ * ((f₁ σ - f₀ σ) - (f₁ τ - f₀ τ)) = 0 := by linarith
  have hdiff : (t₁ - t₂) * ((f₁ σ - f₀ σ) - (f₁ τ - f₀ τ)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hteq | hslope
  · exact sub_eq_zero.mp hteq
  · rw [hslope, mul_zero, add_zero] at h1
    exact False.elim (hf₀ (sub_eq_zero.mp h1))

/-- Lemma 2.1 (`lem:finite`): under Assumption 2.1 (`HasUniqueValues K f₀` and
`HasUniqueValues K f₁`), there are only finitely many `t ∈ [0, 1]` where two distinct simplices
of `K` share the same interpolated value. -/
theorem finite_crossingSet {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hu₀ : HasUniqueValues K f₀) :
    (crossingSet K f₀ f₁).Finite := by
  have hsub :
      crossingSet K f₀ f₁ ⊆
        ⋃ p ∈ {p : Finset V × Finset V | p ∈ K.faces ×ˢ K.faces ∧ p.1 ≠ p.2},
          {t : ℝ | lerp f₀ f₁ t p.1 = lerp f₀ f₁ t p.2} := by
    rintro t ⟨_, σ, hσ, τ, hτ, hne, heq⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Prod.exists]
    exact ⟨σ, τ, ⟨⟨hσ, hτ⟩, hne⟩, heq⟩
  refine Set.Finite.subset ?_ hsub
  refine ((hK.prod hK).subset fun _ hp ↦ (Set.mem_ofPred_eq.mp hp).1).biUnion fun p hp ↦ ?_
  have hp' := Set.mem_ofPred_eq.mp hp
  exact (subsingleton_crossing_pair fun heq ↦ hp'.2 (hu₀ hp'.1.1 hp'.1.2 heq)).finite

/-- Lemma 2.1 cardinality bound (`notes.tex:119`): if `K` has `n = Nat.card K.faces` simplices,
then there are at most `n * (n - 1) / 2` crossing times in `[0, 1]`. -/
theorem ncard_crossingSet_le {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hu₀ : HasUniqueValues K f₀) :
    (crossingSet K f₀ f₁).ncard ≤ Nat.card K.faces * (Nat.card K.faces - 1) / 2 := by
  classical
  let _ : Fintype K.faces := hK.fintype
  let e : Fin (Fintype.card K.faces) ≃ K.faces := (Fintype.equivFin K.faces).symm
  let pairs :=
    (Finset.univ : Finset (Fin (Fintype.card K.faces) × Fin (Fintype.card K.faces))).filter
      fun p ↦ p.1 < p.2
  have hsub :
      crossingSet K f₀ f₁ ⊆
        ⋃ p ∈ pairs, {t : ℝ | lerp f₀ f₁ t (e p.1).1 = lerp f₀ f₁ t (e p.2).1} := by
    rintro t ⟨_, σ, hσ, τ, hτ, hne, heq⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, pairs, Finset.mem_filter, Finset.mem_univ,
      true_and]
    let a : Fin (Fintype.card K.faces) := e.symm ⟨σ, hσ⟩
    let b : Fin (Fintype.card K.faces) := e.symm ⟨τ, hτ⟩
    have hab : a ≠ b := fun h ↦
      hne (congrArg Subtype.val (e.symm.injective h))
    have ha_val : (e a).1 = σ := congrArg Subtype.val (e.apply_symm_apply ⟨σ, hσ⟩)
    have hb_val : (e b).1 = τ := congrArg Subtype.val (e.apply_symm_apply ⟨τ, hτ⟩)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨(a, b), hlt, ?_⟩
      rwa [ha_val, hb_val]
    · refine ⟨(b, a), hgt, ?_⟩
      rw [ha_val, hb_val]
      exact heq.symm
  have hfin_each :
      ∀ p ∈ pairs, ({t : ℝ | lerp f₀ f₁ t (e p.1).1 = lerp f₀ f₁ t (e p.2).1}).Finite :=
    fun p hp ↦ (subsingleton_crossing_pair fun heq ↦
      ne_of_lt (Finset.mem_filter.mp hp).2
        (e.injective (Subtype.ext (hu₀ (e p.1).2 (e p.2).2 heq)))).finite
  have hle_biUnion :
      (crossingSet K f₀ f₁).ncard ≤
        (⋃ p ∈ pairs, {t : ℝ | lerp f₀ f₁ t (e p.1).1 = lerp f₀ f₁ t (e p.2).1}).ncard :=
    Set.ncard_le_ncard hsub (pairs.finite_toSet.biUnion hfin_each)
  have hbound_pairs :
      (⋃ p ∈ pairs, {t : ℝ | lerp f₀ f₁ t (e p.1).1 = lerp f₀ f₁ t (e p.2).1}).ncard ≤
        pairs.card := by
    have hcard_each :
        ∀ p ∈ pairs, ({t : ℝ | lerp f₀ f₁ t (e p.1).1 = lerp f₀ f₁ t (e p.2).1}).ncard ≤ 1 := by
      intro p hp
      have hsub_p := subsingleton_crossing_pair (f₁ := f₁) fun heq ↦
        ne_of_lt (Finset.mem_filter.mp hp).2
          (e.injective (Subtype.ext (hu₀ (e p.1).2 (e p.2).2 heq)))
      rcases hsub_p.eq_empty_or_singleton with h0 | ⟨t₀, ht₀⟩
      · rw [h0, Set.ncard_empty]
        norm_num
      · rw [ht₀, Set.ncard_singleton]
    clear hsub hle_biUnion hfin_each
    revert hcard_each
    induction pairs using Finset.induction_on with
    | empty =>
        intro _
        simp
    | @insert p s hp_not ih =>
        intro hcard
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hp_not]
        have hp1 := hcard p (Finset.mem_insert_self p s)
        have ih' := ih fun q hq ↦ hcard q (Finset.mem_insert_of_mem hq)
        exact (Set.ncard_union_le _ _).trans (by omega)
  have hpairs_card : pairs.card = Nat.card K.faces * (Nat.card K.faces - 1) / 2 := by
    have h2 : 2 * pairs.card = Fintype.card K.faces * (Fintype.card K.faces - 1) := by
      let gtPairs :=
        (Finset.univ : Finset (Fin (Fintype.card K.faces) × Fin (Fintype.card K.faces))).filter
          fun p ↦ p.2 < p.1
      let nePairs :=
        (Finset.univ : Finset (Fin (Fintype.card K.faces) × Fin (Fintype.card K.faces))).filter
          fun p ↦ p.1 ≠ p.2
      have hgt_eq : gtPairs.card = pairs.card :=
        Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun q hq ↦ ⟨(q.2, q.1),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      have hunion : pairs ∪ gtPairs = nePairs := by
        ext p
        simp only [pairs, gtPairs, nePairs, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
      have hdisj : Disjoint pairs gtPairs := by
        rw [Finset.disjoint_filter]
        intro p _ h1 h2
        exact lt_asymm h1 h2
      have hne_card : nePairs.card + Fintype.card K.faces =
          Fintype.card K.faces * Fintype.card K.faces := by
        let diag :=
          (Finset.univ : Finset (Fin (Fintype.card K.faces) × Fin (Fintype.card K.faces))).filter
            fun p ↦ p.1 = p.2
        have hu2 : nePairs ∪ diag = Finset.univ := by
          ext p
          simp only [nePairs, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, ne_eq]
          tauto
        have hd2 : Disjoint nePairs diag := by
          rw [Finset.disjoint_filter]
          intro p _ h1 h2
          exact h1 h2
        have hdiag_card :
            diag.card = (Finset.univ : Finset (Fin (Fintype.card K.faces))).card :=
          Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
              ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
            (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        rw [Finset.card_univ, Fintype.card_fin] at hdiag_card
        have htot := Finset.card_union_of_disjoint hd2
        rw [hu2, hdiag_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
        omega
      have htot2 := Finset.card_union_of_disjoint hdisj
      rw [hunion, hgt_eq] at htot2
      have hmul_sub :
          Fintype.card K.faces * (Fintype.card K.faces - 1) + Fintype.card K.faces =
            Fintype.card K.faces * Fintype.card K.faces := by
        cases h : Fintype.card K.faces with
        | zero => simp
        | succ m =>
            simp only [Nat.add_sub_cancel]
            ring
      omega
    rw [Nat.card_eq_fintype_card]
    omega
  exact (hle_biUnion.trans hbound_pairs).trans_eq hpairs_card

end CrossingTimes

/-! ### Lemma 2.2 and Exercise 2.2: stability on constant-order intervals -/

section ConstantOrderIntervals

variable {V : Type*}

/-- Predicate asserting that the relative ordering of all pairs of simplices of `K` under
`lerp f₀ f₁ t` does not change for `t ∈ [α, β]` (`notes.tex:85-94`). -/
def OrderConstantOn (K : PreAbstractSimplicialComplex V)
    (f₀ f₁ : Finset V → ℝ) (α β : ℝ) : Prop :=
  ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ ∈ K →
    (∀ t ∈ Set.Icc α β, lerp f₀ f₁ t σ ≤ lerp f₀ f₁ t τ) ∨
      (∀ t ∈ Set.Icc α β, lerp f₀ f₁ t τ ≤ lerp f₀ f₁ t σ)

/-- Lemma 2.2 (step 1): if `OrderConstantOn K f₀ f₁ α β` holds and `s ∈ [α, β]` satisfies
`HasUniqueValues K (lerp f₀ f₁ s)`, then the unique ordering compatible with `lerp f₀ f₁ s` is
compatible with `lerp f₀ f₁ t` for every `t ∈ [α, β]`. -/
lemma compatibleWith_of_orderConstantOn_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {f₀ f₁ : Finset V → ℝ} {α β s : ℝ}
    (hconst : OrderConstantOn K f₀ f₁ α β) (hs : s ∈ Set.Icc α β)
    (hus : HasUniqueValues K (lerp f₀ f₁ s))
    {ord : SimplexOrdering K hK} (hcomp_s : ord.CompatibleWith (lerp f₀ f₁ s))
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ord.CompatibleWith (lerp f₀ f₁ t) := by
  intro i j hlt_t
  rcases hconst (ord.toEquiv i).2 (ord.toEquiv j).2 with hle_all | hge_all
  · have hle_s := hle_all s hs
    have hne_s : lerp f₀ f₁ s (ord.toEquiv i).1 ≠ lerp f₀ f₁ s (ord.toEquiv j).1 := by
      intro heq
      have hij_eq : i = j :=
        ord.toEquiv.injective (Subtype.ext (hus (ord.toEquiv i).2 (ord.toEquiv j).2 heq))
      subst hij_eq
      exact lt_irrefl _ hlt_t
    exact hcomp_s (lt_of_le_of_ne hle_s hne_s)
  · exact False.elim (not_lt_of_ge (hge_all t ht) hlt_t)

/-- Lemma 2.2 (`lem:easy`) for the full bijection $L^\infty$ bottleneck distance (Definition 1.2)
across any compatible orderings `ord_α, ord_β` at the interval endpoints (without needing
uniqueness at `α` or `β`, using Fact (3) at the endpoints and the unique ordering `ord_s` at
`s ∈ [α, β]`). -/
theorem orderedFullBottleneckDist_lerp_le_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {α β s : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hconst : OrderConstantOn K f₀ f₁ α β) (hs : s ∈ Set.Icc α β)
    (hus : HasUniqueValues K (lerp f₀ f₁ s))
    {ord_α ord_β : SimplexOrdering K hK}
    (hc_α : ord_α.CompatibleWith (lerp f₀ f₁ α))
    (hc_β : ord_β.CompatibleWith (lerp f₀ f₁ β)) :
    orderedFullBottleneckDist ord_α ord_β (lerp f₀ f₁ α) (lerp f₀ f₁ β) ≤
      supNormDiff K (lerp f₀ f₁ α) (lerp f₀ f₁ β) := by
  have hs0 : 0 ≤ s := hα0.trans hs.1
  have hs1 : s ≤ 1 := hs.2.trans hβ1
  obtain ⟨ord_s, hcomp_s⟩ :
      ∃ ord_s : SimplexOrdering K hK, ord_s.CompatibleWith (lerp f₀ f₁ s) :=
    ⟨canonicalOrdering K hK (lerp f₀ f₁ s) (isFaceMonotone_lerp hf₀ hf₁ hs0 hs1),
      fun {_ _} h ↦ canonicalOrdering_compatibleWith K hK (lerp f₀ f₁ s) _ h⟩
  have hcomp_α : ord_s.CompatibleWith (lerp f₀ f₁ α) :=
    compatibleWith_of_orderConstantOn_of_hasUniqueValues
      hconst hs hus hcomp_s ⟨le_rfl, hαβ⟩
  have hcomp_β : ord_s.CompatibleWith (lerp f₀ f₁ β) :=
    compatibleWith_of_orderConstantOn_of_hasUniqueValues
      hconst hs hus hcomp_s ⟨hαβ, le_rfl⟩
  have h0_α : orderedFullBottleneckDist ord_α ord_s (lerp f₀ f₁ α) (lerp f₀ f₁ α) = 0 :=
    orderedFullBottleneckDist_eq_zero_of_compatibleWith hc_α hcomp_α
  have h0_β : orderedFullBottleneckDist ord_s ord_β (lerp f₀ f₁ β) (lerp f₀ f₁ β) = 0 :=
    orderedFullBottleneckDist_eq_zero_of_compatibleWith hcomp_β hc_β
  have hmid := orderedFullBottleneckDist_self_ordering_le ord_s (lerp f₀ f₁ α) (lerp f₀ f₁ β)
  have htri1 := orderedFullBottleneckDist_triangle ord_α ord_s ord_β
    (lerp f₀ f₁ α) (lerp f₀ f₁ α) (lerp f₀ f₁ β)
  have htri2 := orderedFullBottleneckDist_triangle ord_s ord_s ord_β
    (lerp f₀ f₁ α) (lerp f₀ f₁ β) (lerp f₀ f₁ β)
  linarith

/-- Lemma 2.2 (`lem:easy`) for the finite-diagram bijection $L^\infty$ bottleneck distance. -/
theorem orderedFiniteBottleneckDist_lerp_le_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {α β s : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hconst : OrderConstantOn K f₀ f₁ α β) (hs : s ∈ Set.Icc α β)
    (hus : HasUniqueValues K (lerp f₀ f₁ s))
    {ord_α ord_β : SimplexOrdering K hK}
    (hc_α : ord_α.CompatibleWith (lerp f₀ f₁ α))
    (hc_β : ord_β.CompatibleWith (lerp f₀ f₁ β)) :
    orderedFiniteBottleneckDist ord_α ord_β (lerp f₀ f₁ α) (lerp f₀ f₁ β) ≤
      supNormDiff K (lerp f₀ f₁ α) (lerp f₀ f₁ β) :=
  (le_max_left _ _).trans
    (orderedFullBottleneckDist_lerp_le_of_hasUniqueValues hK hf₀ hf₁ hα0 hαβ hβ1
      hconst hs hus hc_α hc_β)

/-- Exercise 2.2 (compatibility without uniqueness): when `OrderConstantOn K f₀ f₁ α β` holds,
the canonical tie-broken ordering at the midpoint `s = (α + β) / 2` is compatible with
`lerp f₀ f₁ t` for every `t ∈ [α, β]`. -/
lemma compatibleWith_midpoint_of_orderConstantOn
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hconst : OrderConstantOn K f₀ f₁ α β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    (canonicalOrdering K hK (lerp f₀ f₁ ((α + β) / 2))
      (isFaceMonotone_lerp hf₀ hf₁ (by linarith) (by linarith))).CompatibleWith
      (lerp f₀ f₁ t) := by
  have hm0 : 0 ≤ (α + β) / 2 := by linarith
  have hm1 : (α + β) / 2 ≤ 1 := by linarith
  let hfm := isFaceMonotone_lerp hf₀ hf₁ hm0 hm1
  let ord_m := canonicalOrdering K hK (lerp f₀ f₁ ((α + β) / 2)) hfm
  have hcomp_m : ord_m.CompatibleWith (lerp f₀ f₁ ((α + β) / 2)) :=
    fun {_ _} h ↦ canonicalOrdering_compatibleWith K hK (lerp f₀ f₁ ((α + β) / 2)) hfm h
  intro i j hlt_t
  rcases hconst (ord_m.toEquiv i).2 (ord_m.toEquiv j).2 with hle_all | hge_all
  · have hα_le := hle_all α ⟨le_rfl, hαβ⟩
    have hβ_le := hle_all β ⟨hαβ, le_rfl⟩
    have hm_le :
        lerp f₀ f₁ ((α + β) / 2) (ord_m.toEquiv i).1 ≤
          lerp f₀ f₁ ((α + β) / 2) (ord_m.toEquiv j).1 := by
      simp only [lerp_def] at hα_le hβ_le ⊢
      linarith
    have hm_ne :
        lerp f₀ f₁ ((α + β) / 2) (ord_m.toEquiv i).1 ≠
          lerp f₀ f₁ ((α + β) / 2) (ord_m.toEquiv j).1 := by
      intro heq
      simp only [lerp_def] at hα_le hβ_le heq
      have hα_eq : lerp f₀ f₁ α (ord_m.toEquiv i).1 = lerp f₀ f₁ α (ord_m.toEquiv j).1 := by
        simp only [lerp_def]; linarith
      have hβ_eq : lerp f₀ f₁ β (ord_m.toEquiv i).1 = lerp f₀ f₁ β (ord_m.toEquiv j).1 := by
        simp only [lerp_def]; linarith
      have ht_eq : lerp f₀ f₁ t (ord_m.toEquiv i).1 = lerp f₀ f₁ t (ord_m.toEquiv j).1 := by
        rcases eq_or_lt_of_le hαβ with rfl | hlt_αβ
        · have htα : t = α := le_antisymm ht.2 ht.1
          subst htα
          exact hα_eq
        · have hne_βα : β - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt_αβ)
          have hf_diff :
              f₀ (ord_m.toEquiv i).1 - f₀ (ord_m.toEquiv j).1 =
                f₁ (ord_m.toEquiv i).1 - f₁ (ord_m.toEquiv j).1 := by
            have hsub : (β - α) *
                ((f₀ (ord_m.toEquiv i).1 - f₀ (ord_m.toEquiv j).1) -
                 (f₁ (ord_m.toEquiv i).1 - f₁ (ord_m.toEquiv j).1)) = 0 := by
              calc (β - α) *
                    ((f₀ (ord_m.toEquiv i).1 - f₀ (ord_m.toEquiv j).1) -
                     (f₁ (ord_m.toEquiv i).1 - f₁ (ord_m.toEquiv j).1))
                  = (lerp f₀ f₁ α (ord_m.toEquiv i).1 - lerp f₀ f₁ α (ord_m.toEquiv j).1) -
                    (lerp f₀ f₁ β (ord_m.toEquiv i).1 - lerp f₀ f₁ β (ord_m.toEquiv j).1) := by
                      simp only [lerp_def]
                      ring
                _ = 0 := by rw [hα_eq, hβ_eq]; ring
            exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne_βα)
          have hf_diff' :
              f₁ (ord_m.toEquiv i).1 - f₀ (ord_m.toEquiv i).1 =
                f₁ (ord_m.toEquiv j).1 - f₀ (ord_m.toEquiv j).1 := by linarith
          calc lerp f₀ f₁ t (ord_m.toEquiv i).1
              = lerp f₀ f₁ α (ord_m.toEquiv i).1 +
                  (t - α) * (f₁ (ord_m.toEquiv i).1 - f₀ (ord_m.toEquiv i).1) := by
                  simp only [lerp_def]; ring
            _ = lerp f₀ f₁ α (ord_m.toEquiv j).1 +
                  (t - α) * (f₁ (ord_m.toEquiv j).1 - f₀ (ord_m.toEquiv j).1) := by
                  rw [hα_eq, hf_diff']
            _ = lerp f₀ f₁ t (ord_m.toEquiv j).1 := by
                  simp only [lerp_def]; ring
      exact ne_of_lt hlt_t ht_eq
    exact hcomp_m (lt_of_le_of_ne hm_le hm_ne)
  · exact False.elim (not_lt_of_ge (hge_all t ht) hlt_t)

/-- Exercise 2.2: Lemma 2.2 holds across ANY compatible endpoint orderings `ord_α, ord_β`
without the uniqueness assumption (`HasUniqueValues`), by passing through the midpoint
tie-broken ordering `ord_mid` compatible with both `f_α` and `f_β` (`notes.tex:150-152`). -/
theorem orderedFullBottleneckDist_lerp_le_of_orderConstantOn
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hconst : OrderConstantOn K f₀ f₁ α β)
    {ord_α ord_β : SimplexOrdering K hK}
    (hc_α : ord_α.CompatibleWith (lerp f₀ f₁ α))
    (hc_β : ord_β.CompatibleWith (lerp f₀ f₁ β)) :
    orderedFullBottleneckDist ord_α ord_β (lerp f₀ f₁ α) (lerp f₀ f₁ β) ≤
      supNormDiff K (lerp f₀ f₁ α) (lerp f₀ f₁ β) := by
  let ord_mid := canonicalOrdering K hK (lerp f₀ f₁ ((α + β) / 2))
    (isFaceMonotone_lerp hf₀ hf₁ (by linarith) (by linarith))
  have hcomp_α : ord_mid.CompatibleWith (lerp f₀ f₁ α) :=
    compatibleWith_midpoint_of_orderConstantOn hK hf₀ hf₁ hα0 hαβ hβ1 hconst ⟨le_rfl, hαβ⟩
  have hcomp_β : ord_mid.CompatibleWith (lerp f₀ f₁ β) :=
    compatibleWith_midpoint_of_orderConstantOn hK hf₀ hf₁ hα0 hαβ hβ1 hconst ⟨hαβ, le_rfl⟩
  have h0_α : orderedFullBottleneckDist ord_α ord_mid (lerp f₀ f₁ α) (lerp f₀ f₁ α) = 0 :=
    orderedFullBottleneckDist_eq_zero_of_compatibleWith hc_α hcomp_α
  have h0_β : orderedFullBottleneckDist ord_mid ord_β (lerp f₀ f₁ β) (lerp f₀ f₁ β) = 0 :=
    orderedFullBottleneckDist_eq_zero_of_compatibleWith hcomp_β hc_β
  have hmid := orderedFullBottleneckDist_self_ordering_le ord_mid (lerp f₀ f₁ α) (lerp f₀ f₁ β)
  have htri1 := orderedFullBottleneckDist_triangle ord_α ord_mid ord_β
    (lerp f₀ f₁ α) (lerp f₀ f₁ α) (lerp f₀ f₁ β)
  have htri2 := orderedFullBottleneckDist_triangle ord_mid ord_mid ord_β
    (lerp f₀ f₁ α) (lerp f₀ f₁ β) (lerp f₀ f₁ β)
  linarith

/-- Exercise 2.2 for the finite-diagram bijection $L^\infty$ bottleneck distance. -/
theorem orderedFiniteBottleneckDist_lerp_le_of_orderConstantOn
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hconst : OrderConstantOn K f₀ f₁ α β)
    {ord_α ord_β : SimplexOrdering K hK}
    (hc_α : ord_α.CompatibleWith (lerp f₀ f₁ α))
    (hc_β : ord_β.CompatibleWith (lerp f₀ f₁ β)) :
    orderedFiniteBottleneckDist ord_α ord_β (lerp f₀ f₁ α) (lerp f₀ f₁ β) ≤
      supNormDiff K (lerp f₀ f₁ α) (lerp f₀ f₁ β) :=
  (le_max_left _ _).trans
    (orderedFullBottleneckDist_lerp_le_of_orderConstantOn hK hf₀ hf₁ hα0 hαβ hβ1
      hconst hc_α hc_β)

end ConstantOrderIntervals

/-! ### Theorem 1.1: Bottleneck stability of persistence diagrams -/

section MainTheorem

variable {V : Type*}

private lemma orderConstantOn_of_disjoint_crossingSet
    {K : PreAbstractSimplicialComplex V} {f₀ f₁ : Finset V → ℝ}
    {α β : ℝ} (hα0 : 0 ≤ α) (_hαβ : α ≤ β) (hβ1 : β ≤ 1)
    (hdisj : Disjoint (Set.Ioo α β) (crossingSet K f₀ f₁)) :
    OrderConstantOn K f₀ f₁ α β := by
  intro σ τ hσ hτ
  by_cases hστ : σ = τ
  · subst hστ
    exact Or.inl fun _ _ ↦ le_rfl
  · by_contra hnot
    push Not at hnot
    obtain ⟨⟨t₁, ht₁, hgt₁⟩, ⟨t₂, ht₂, hgt₂⟩⟩ := hnot
    set a : ℝ := f₀ σ - f₀ τ
    set b : ℝ := (f₁ σ - f₁ τ) - (f₀ σ - f₀ τ)
    have hg : ∀ t : ℝ, lerp f₀ f₁ t σ - lerp f₀ f₁ t τ = a + b * t := fun t ↦ by
      simp only [lerp_def, a, b]
      ring
    set d₁ : ℝ := a + b * t₁
    set d₂ : ℝ := -(a + b * t₂)
    have hd₁ : 0 < d₁ := by
      have : 0 < lerp f₀ f₁ t₁ σ - lerp f₀ f₁ t₁ τ := sub_pos.mpr hgt₁
      rwa [hg] at this
    have hd₂ : 0 < d₂ := by
      have : 0 < lerp f₀ f₁ t₂ τ - lerp f₀ f₁ t₂ σ := sub_pos.mpr hgt₂
      have hrew : lerp f₀ f₁ t₂ τ - lerp f₀ f₁ t₂ σ = -(a + b * t₂) := by
        linarith [hg t₂]
      rwa [hrew] at this
    have hdenom : 0 < d₁ + d₂ := add_pos hd₁ hd₂
    set tstar : ℝ := (d₂ * t₁ + d₁ * t₂) / (d₁ + d₂)
    have ht12_ne : t₁ ≠ t₂ := by
      rintro rfl
      linarith
    have htstar_Ioo : tstar ∈ Set.Ioo α β := by
      rcases lt_or_gt_of_ne ht12_ne with h12 | h21
      · constructor
        · refine lt_of_le_of_lt ht₁.1 ?_
          rw [lt_div_iff₀ hdenom]
          nlinarith
        · refine lt_of_lt_of_le ?_ ht₂.2
          rw [div_lt_iff₀ hdenom]
          nlinarith
      · constructor
        · refine lt_of_le_of_lt ht₂.1 ?_
          rw [lt_div_iff₀ hdenom]
          nlinarith
        · refine lt_of_lt_of_le ?_ ht₁.2
          rw [div_lt_iff₀ hdenom]
          nlinarith
    have hcross : lerp f₀ f₁ tstar σ = lerp f₀ f₁ tstar τ := by
      have hlin : (d₁ + d₂) * (a + b * tstar) = 0 := by
        have htstar_mul : (d₁ + d₂) * tstar = d₂ * t₁ + d₁ * t₂ :=
          mul_div_cancel₀ _ (ne_of_gt hdenom)
        have hd1_eq : a + b * t₁ = d₁ := rfl
        have hd2_eq : a + b * t₂ = -d₂ := by dsimp only [d₂]; ring
        calc (d₁ + d₂) * (a + b * tstar)
            = (d₁ + d₂) * a + b * ((d₁ + d₂) * tstar) := by ring
          _ = (d₁ + d₂) * a + b * (d₂ * t₁ + d₁ * t₂) := by rw [htstar_mul]
          _ = d₂ * (a + b * t₁) + d₁ * (a + b * t₂) := by ring
          _ = d₂ * d₁ + d₁ * (-d₂) := by rw [hd1_eq, hd2_eq]
          _ = 0 := by ring
      have hg0 : a + b * tstar = 0 :=
        (mul_eq_zero.mp hlin).resolve_left (ne_of_gt hdenom)
      exact sub_eq_zero.mp ((hg tstar).trans hg0)
    have hmem : tstar ∈ crossingSet K f₀ f₁ :=
      ⟨⟨hα0.trans (le_of_lt htstar_Ioo.1), (le_of_lt htstar_Ioo.2).trans hβ1⟩,
        σ, hσ, τ, hτ, hστ, hcross⟩
    exact Set.disjoint_left.mp hdisj htstar_Ioo hmem

private lemma exists_crossing_partition
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hu₀ : HasUniqueValues K f₀) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ),
      t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
      ∀ i : Fin (k + 1), Disjoint (Set.Ioo (t i.castSucc) (t i.succ)) (crossingSet K f₀ f₁) := by
  classical
  let S : Finset ℝ := insert 0 (insert 1 (finite_crossingSet (f₁ := f₁) hK hu₀).toFinset)
  have hS_card : 2 ≤ S.card := by
    have h01 : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
    have hcard01 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    exact hcard01 ▸ Finset.card_le_card h01
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hS_card
  have hk2 : S.card = k + 2 := by omega
  let iso : Fin (k + 2) ≃o S := S.orderIsoOfFin hk2
  have hS_sub : ∀ x ∈ S, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Set.Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hx.1
  have ht0 : (iso 0).1 = 0 := by
    apply le_antisymm
    · have h0mem : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
      have hle : (0 : Fin (k + 2)) ≤ iso.symm ⟨0, h0mem⟩ := Fin.zero_le _
      simpa using Subtype.coe_le_coe.mpr (iso.le_iff_le.mpr hle)
    · exact (hS_sub (iso 0).1 (iso 0).2).1
  have htlast : (iso (Fin.last (k + 1))).1 = 1 := by
    apply le_antisymm
    · exact (hS_sub (iso (Fin.last (k + 1))).1 (iso (Fin.last (k + 1))).2).2
    · have h1mem : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
      have hle : iso.symm ⟨1, h1mem⟩ ≤ Fin.last (k + 1) := Fin.le_last _
      simpa using Subtype.coe_le_coe.mpr (iso.le_iff_le.mpr hle)
  refine ⟨k, fun i ↦ (iso i).1, ht0, htlast, fun i j hij ↦ iso.lt_iff_lt.mpr hij, fun i ↦ ?_⟩
  rw [Set.disjoint_left]
  intro x hx hcross
  have hxS : x ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    ((finite_crossingSet (f₁ := f₁) hK hu₀).mem_toFinset.mpr hcross))
  let idx : Fin (k + 2) := iso.symm ⟨x, hxS⟩
  have hlt1 : i.castSucc < idx := by
    rw [← iso.lt_iff_lt]
    exact Subtype.coe_lt_coe.mp (by simpa [idx] using hx.1)
  have hlt2 : idx < i.succ := by
    rw [← iso.lt_iff_lt]
    exact Subtype.coe_lt_coe.mp (by simpa [idx] using hx.2)
  have hval1 : i.1 < idx.1 := hlt1
  have hval2 : idx.1 < i.1 + 1 := hlt2
  omega

/-- Theorem 1.1 (`thm:main`) under Assumption 2.1 (`HasUniqueValues K f₀`) for the full bijection
$L^\infty$ bottleneck distance (`fullBottleneckDist`, Definition 1.2): subdividing `[0, 1]` at the
finitely many crossing times `0 = t(0) < t(1) < ... < t(k+1) = 1`, applying Lemma 2.2 on each
subinterval `[t(i), t(i+1)]`, gluing across crossing points via Fact (3) (Remark 1), and
telescoping via the triangle inequality yields
`fullBottleneckDist hK hf₀ hf₁ ≤ supNormDiff K f₀ f₁`. -/
theorem fullBottleneckDist_stability_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    (hu₀ : HasUniqueValues K f₀) :
    fullBottleneckDist hK hf₀ hf₁ ≤ supNormDiff K f₀ f₁ := by
  obtain ⟨k, t, ht0, htlast, htmono, hdisj⟩ := exists_crossing_partition hK hu₀
  have ht_bounds : ∀ i : Fin (k + 2), 0 ≤ t i ∧ t i ≤ 1 := fun i ↦
    ⟨ht0 ▸ htmono.monotone (Fin.zero_le i), htlast ▸ htmono.monotone (Fin.le_last i)⟩
  have hstep : ∀ (m : ℕ) (hm : m < k + 2),
      fullBottleneckDist hK hf₀
          (isFaceMonotone_lerp hf₀ hf₁ (ht_bounds ⟨m, hm⟩).1 (ht_bounds ⟨m, hm⟩).2) ≤
        (t ⟨m, hm⟩ - t 0) * supNormDiff K f₀ f₁ := by
    intro m
    induction m with
    | zero =>
        intro hm
        have h0eq : (⟨0, hm⟩ : Fin (k + 2)) = 0 := rfl
        have hlerp0 : lerp f₀ f₁ (t ⟨0, hm⟩) = f₀ := by rw [h0eq, ht0, lerp_zero]
        have hdist0 :
            ∀ (g : Finset V → ℝ) (hg : K.IsFaceMonotone g),
              g = f₀ → fullBottleneckDist hK hf₀ hg = 0 := by
          rintro g hg rfl
          exact orderedFullBottleneckDist_eq_zero_of_compatibleWith
            (canonicalOrdering_compatibleWith K hK g hf₀)
            (canonicalOrdering_compatibleWith K hK g hg)
        rw [hdist0 _ _ hlerp0, h0eq, ht0, sub_self, zero_mul]
    | succ m ih =>
        intro hm
        have hm' : m < k + 2 := Nat.lt_of_succ_lt hm
        let idx : Fin (k + 1) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        have hcast : idx.castSucc = ⟨m, hm'⟩ := rfl
        have hsucc : idx.succ = ⟨m + 1, hm⟩ := rfl
        have hab : t idx.castSucc ≤ t idx.succ := le_of_lt (htmono Fin.castSucc_lt_succ)
        have hconst : OrderConstantOn K f₀ f₁ (t idx.castSucc) (t idx.succ) :=
          orderConstantOn_of_disjoint_crossingSet
            (ht_bounds idx.castSucc).1 hab (ht_bounds idx.succ).2 (hdisj idx)
        have hmid_not_cross : (t idx.castSucc + t idx.succ) / 2 ∉ crossingSet K f₀ f₁ := by
          refine Set.disjoint_left.mp (hdisj idx) ?_
          have hlt : t idx.castSucc < t idx.succ := htmono Fin.castSucc_lt_succ
          exact ⟨by linarith, by linarith⟩
        have hu_mid : HasUniqueValues K (lerp f₀ f₁ ((t idx.castSucc + t idx.succ) / 2)) := by
          intro σ hσ τ hτ heq
          by_contra hne
          have hlt : t idx.castSucc < t idx.succ := htmono Fin.castSucc_lt_succ
          exact hmid_not_cross
            ⟨⟨by linarith [(ht_bounds idx.castSucc).1], by linarith [(ht_bounds idx.succ).2]⟩,
              σ, hσ, τ, hτ, hne, heq⟩
        have hstep_le :
            fullBottleneckDist hK
                (isFaceMonotone_lerp hf₀ hf₁ (ht_bounds idx.castSucc).1
                  (hab.trans (ht_bounds idx.succ).2))
                (isFaceMonotone_lerp hf₀ hf₁
                  ((ht_bounds idx.castSucc).1.trans hab) (ht_bounds idx.succ).2) ≤
              (t idx.succ - t idx.castSucc) * supNormDiff K f₀ f₁ :=
          (orderedFullBottleneckDist_lerp_le_of_hasUniqueValues hK hf₀ hf₁
            (ht_bounds idx.castSucc).1 hab (ht_bounds idx.succ).2 hconst
            ⟨by linarith [hab], by linarith [hab]⟩ hu_mid
            (canonicalOrdering_compatibleWith K hK _ _)
            (canonicalOrdering_compatibleWith K hK _ _)).trans_eq
            (supNormDiff_lerp_of_le hK f₀ f₁ hab)
        have htri := fullBottleneckDist_triangle hK hf₀
          (isFaceMonotone_lerp hf₀ hf₁ (ht_bounds ⟨m, hm'⟩).1 (ht_bounds ⟨m, hm'⟩).2)
          (isFaceMonotone_lerp hf₀ hf₁ (ht_bounds ⟨m + 1, hm⟩).1 (ht_bounds ⟨m + 1, hm⟩).2)
        have hih := ih hm'
        have hlin :
            (t ⟨m, hm'⟩ - t 0) * supNormDiff K f₀ f₁ +
              (t idx.succ - t idx.castSucc) * supNormDiff K f₀ f₁ =
            (t ⟨m + 1, hm⟩ - t 0) * supNormDiff K f₀ f₁ := by
          rw [hcast, hsucc]
          ring
        linarith
  have hfinal := hstep (k + 1) (Nat.lt_succ_self _)
  have hlast_eq : (⟨k + 1, Nat.lt_succ_self _⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  have hlerp1 : lerp f₀ f₁ (t (Fin.last (k + 1))) = f₁ := by rw [htlast, lerp_one]
  have hdist1 :
      ∀ (g : Finset V → ℝ) (hg : K.IsFaceMonotone g),
        g = f₁ → fullBottleneckDist hK hf₀ hg = fullBottleneckDist hK hf₀ hf₁ := by
    rintro g hg rfl
    rfl
  rw [hlast_eq] at hfinal
  rw [hdist1 _ _ hlerp1, htlast, ht0, sub_zero, one_mul] at hfinal
  exact hfinal

/-- Theorem 1.1 (`thm:main`) under Assumption 2.1 (`HasUniqueValues K f₀`) for the finite-diagram
bijection $L^\infty$ bottleneck distance. -/
theorem finiteBottleneckDist_stability_of_hasUniqueValues
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    (hu₀ : HasUniqueValues K f₀) :
    finiteBottleneckDist hK hf₀ hf₁ ≤ supNormDiff K f₀ f₁ :=
  (le_max_left _ _).trans (fullBottleneckDist_stability_of_hasUniqueValues hK hf₀ hf₁ hu₀)

private lemma compatibleWith_le_of_le {K : PreAbstractSimplicialComplex V} {hK : K.faces.Finite}
    {ord : SimplexOrdering K hK} {f : Finset V → ℝ} (hc : ord.CompatibleWith f)
    {i j : Fin (Nat.card K.faces)} (hij : i ≤ j) :
    f (ord.toEquiv i).1 ≤ f (ord.toEquiv j).1 :=
  le_of_not_gt fun hgt ↦ not_lt_of_ge hij (hc hgt)

/-- Infinitesimal tie-breaking perturbation `f^(δ)(σ) = f(σ) + δ * rank(σ)` along the canonical
ordering of `(f, hf)`, turning any face-monotone function into an injective face-monotone
function with the exact same canonical ordering. -/
private noncomputable def tieBreakPerturb {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f) (δ : ℝ)
    (σ : Finset V) : ℝ := by
  classical
  exact if hσ : σ ∈ K then
    f σ + δ * ((canonicalOrdering K hK f hf).toEquiv.symm ⟨σ, hσ⟩).1
  else f σ

private lemma isFaceMonotone_tieBreakPerturb {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f)
    {δ : ℝ} (hδ : 0 < δ) :
    K.IsFaceMonotone (tieBreakPerturb hK f hf δ) := by
  intro σ τ hσ hτ hτσ
  have hτK : τ ∈ K := (K.isRelLowerSet_faces hσ).2 hτσ hτ
  dsimp only [tieBreakPerturb]
  split_ifs
  have hf_le : f τ ≤ f σ := hf hσ hτ hτσ
  rcases eq_or_ne τ σ with rfl | hne
  · exact le_rfl
  · have hlt :
        ((canonicalOrdering K hK f hf).toEquiv.symm ⟨τ, hτK⟩) <
          ((canonicalOrdering K hK f hf).toEquiv.symm ⟨σ, hσ⟩) := by
      have hsub : (⟨τ, hτK⟩ : K.faces).1 ⊂ (⟨σ, hσ⟩ : K.faces).1 :=
        ssubset_iff_subset_ne.mpr ⟨hτσ, hne⟩
      refine (canonicalOrdering K hK f hf).face_lt
        (i := (canonicalOrdering K hK f hf).toEquiv.symm ⟨τ, hτK⟩)
        (j := (canonicalOrdering K hK f hf).toEquiv.symm ⟨σ, hσ⟩) ?_
      simp only [Equiv.apply_symm_apply]
      exact hsub
    have hnat_le :
        (((canonicalOrdering K hK f hf).toEquiv.symm ⟨τ, hτK⟩).1 : ℝ) ≤
          (((canonicalOrdering K hK f hf).toEquiv.symm ⟨σ, hσ⟩).1 : ℝ) :=
      Nat.cast_le.mpr (le_of_lt hlt)
    nlinarith

private lemma hasUniqueValues_tieBreakPerturb {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f)
    {δ : ℝ} (hδ : 0 < δ) :
    HasUniqueValues K (tieBreakPerturb hK f hf δ) := by
  intro σ hσ τ hτ heq
  have hσK : σ ∈ K := hσ
  have hτK : τ ∈ K := hτ
  dsimp only [tieBreakPerturb] at heq
  split_ifs at heq
  by_contra hne
  let i := (canonicalOrdering K hK f hf).toEquiv.symm ⟨σ, hσK⟩
  let j := (canonicalOrdering K hK f hf).toEquiv.symm ⟨τ, hτK⟩
  have hij : i ≠ j := fun h ↦
    hne (congrArg Subtype.val ((canonicalOrdering K hK f hf).toEquiv.symm.injective h))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hf_le : f σ ≤ f τ := by
      have := compatibleWith_le_of_le (canonicalOrdering_compatibleWith K hK f hf) (le_of_lt hlt)
      simp only [i, j, Equiv.apply_symm_apply] at this
      exact this
    have hcast : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hlt
    change f σ + δ * i.1 = f τ + δ * j.1 at heq
    nlinarith
  · have hf_le : f τ ≤ f σ := by
      have := compatibleWith_le_of_le (canonicalOrdering_compatibleWith K hK f hf) (le_of_lt hgt)
      simp only [i, j, Equiv.apply_symm_apply] at this
      exact this
    have hcast : (j.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hgt
    change f σ + δ * i.1 = f τ + δ * j.1 at heq
    nlinarith

private lemma canonicalOrdering_tieBreakPerturb_eq {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f)
    {δ : ℝ} (hδ : 0 < δ) :
    canonicalOrdering K hK (tieBreakPerturb hK f hf δ)
      (isFaceMonotone_tieBreakPerturb hK f hf hδ) =
    canonicalOrdering K hK f hf := by
  refine eq_of_compatibleWith_of_hasUniqueValues
    (canonicalOrdering_compatibleWith K hK _ _) ?_
    (hasUniqueValues_tieBreakPerturb hK f hf hδ)
  intro i j hlt
  by_contra hji
  have hij : j ≤ i := le_of_not_gt hji
  have hf_le : f ((canonicalOrdering K hK f hf).toEquiv j).1 ≤
      f ((canonicalOrdering K hK f hf).toEquiv i).1 :=
    compatibleWith_le_of_le (canonicalOrdering_compatibleWith K hK f hf) hij
  have hiK : ((canonicalOrdering K hK f hf).toEquiv i).1 ∈ K :=
    ((canonicalOrdering K hK f hf).toEquiv i).2
  have hjK : ((canonicalOrdering K hK f hf).toEquiv j).1 ∈ K :=
    ((canonicalOrdering K hK f hf).toEquiv j).2
  dsimp only [tieBreakPerturb] at hlt
  split_ifs at hlt
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply] at hlt
  have hcast : (j.1 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma supNormDiff_tieBreakPerturb_le {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (f : Finset V → ℝ) (hf : K.IsFaceMonotone f)
    {δ : ℝ} (hδ : 0 < δ) :
    supNormDiff K (tieBreakPerturb hK f hf δ) f ≤ δ * Nat.card K.faces := by
  rw [supNormDiff_le_iff hK]
  refine ⟨mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg _), fun σ hσ ↦ ?_⟩
  dsimp only [tieBreakPerturb]
  split_ifs
  simp only [add_sub_cancel_left, abs_mul, abs_of_pos hδ, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ)
  exact Nat.cast_le.mpr (le_of_lt ((canonicalOrdering K hK f hf).toEquiv.symm ⟨σ, hσ⟩).isLt)

/-- Theorem 1.1 (`thm:main`) for the full bijection $L^\infty$ bottleneck distance (Definition 1.2)
across ANY face-monotone filtration functions `f₀, f₁` and ANY filtration-compatible simplex
orderings `ord₀, ord₁`:
`orderedFullBottleneckDist ord₀ ord₁ f₀ f₁ ≤ supNormDiff K f₀ f₁`. -/
theorem orderedFullBottleneckDist_stability
    {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {ord₀ ord₁ : SimplexOrdering K hK}
    (hc₀ : ord₀.CompatibleWith f₀) (hc₁ : ord₁.CompatibleWith f₁) :
    orderedFullBottleneckDist ord₀ ord₁ f₀ f₁ ≤ supNormDiff K f₀ f₁ := by
  have hcan : fullBottleneckDist hK hf₀ hf₁ ≤ supNormDiff K f₀ f₁ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set N : ℕ := Nat.card K.faces
    set δ : ℝ := ε / (4 * (N + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    let f₀' := tieBreakPerturb hK f₀ hf₀ δ
    let f₁' := tieBreakPerturb hK f₁ hf₁ δ
    let hf₀' := isFaceMonotone_tieBreakPerturb hK f₀ hf₀ hδ
    let hf₁' := isFaceMonotone_tieBreakPerturb hK f₁ hf₁ hδ
    have hu₀' := hasUniqueValues_tieBreakPerturb hK f₀ hf₀ hδ
    have hord₀ : canonicalOrdering K hK f₀' hf₀' = canonicalOrdering K hK f₀ hf₀ :=
      canonicalOrdering_tieBreakPerturb_eq hK f₀ hf₀ hδ
    have hord₁ : canonicalOrdering K hK f₁' hf₁' = canonicalOrdering K hK f₁ hf₁ :=
      canonicalOrdering_tieBreakPerturb_eq hK f₁ hf₁ hδ
    have hstep₀ : fullBottleneckDist hK hf₀ hf₀' ≤ δ * N := by
      dsimp only [fullBottleneckDist]
      rw [hord₀]
      exact (orderedFullBottleneckDist_self_ordering_le _ f₀ f₀').trans
        (by rw [supNormDiff_comm]; exact supNormDiff_tieBreakPerturb_le hK f₀ hf₀ hδ)
    have hstep₁ : fullBottleneckDist hK hf₁' hf₁ ≤ δ * N := by
      dsimp only [fullBottleneckDist]
      rw [hord₁]
      exact (orderedFullBottleneckDist_self_ordering_le _ f₁' f₁).trans
        (supNormDiff_tieBreakPerturb_le hK f₁ hf₁ hδ)
    have hmid := fullBottleneckDist_stability_of_hasUniqueValues hK hf₀' hf₁' hu₀'
    have hsup1 : supNormDiff K f₁ f₁' ≤ δ * N := by
      rw [supNormDiff_comm]
      exact supNormDiff_tieBreakPerturb_le hK f₁ hf₁ hδ
    have hsup : supNormDiff K f₀' f₁' ≤ supNormDiff K f₀ f₁ + 2 * (δ * N) := by
      calc supNormDiff K f₀' f₁'
          ≤ supNormDiff K f₀' f₀ + supNormDiff K f₀ f₁' := supNormDiff_triangle hK f₀' f₀ f₁'
        _ ≤ supNormDiff K f₀' f₀ + (supNormDiff K f₀ f₁ + supNormDiff K f₁ f₁') :=
            add_le_add le_rfl (supNormDiff_triangle hK f₀ f₁ f₁')
        _ ≤ δ * N + (supNormDiff K f₀ f₁ + δ * N) :=
            add_le_add (supNormDiff_tieBreakPerturb_le hK f₀ hf₀ hδ) (add_le_add le_rfl hsup1)
        _ = supNormDiff K f₀ f₁ + 2 * (δ * N) := by ring
    have h4δN : 4 * (δ * N) ≤ ε := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < 4 * ((N : ℝ) + 1) := by positivity
      calc 4 * (ε / (4 * ((N : ℝ) + 1)) * (N : ℝ))
          = (4 * ε * (N : ℝ)) / (4 * ((N : ℝ) + 1)) := by ring
        _ ≤ ε := by
            rw [div_le_iff₀ hpos]
            have hN : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
            nlinarith
    have htri1 := fullBottleneckDist_triangle hK hf₀ hf₀' hf₁
    have htri2 := fullBottleneckDist_triangle hK hf₀' hf₁' hf₁
    linarith
  have h0 :
      orderedFullBottleneckDist ord₀ (canonicalOrdering K hK f₀ hf₀) f₀ f₀ = 0 :=
    orderedFullBottleneckDist_eq_zero_of_compatibleWith
      hc₀ (canonicalOrdering_compatibleWith K hK f₀ hf₀)
  have h1 :
      orderedFullBottleneckDist (canonicalOrdering K hK f₁ hf₁) ord₁ f₁ f₁ = 0 :=
    orderedFullBottleneckDist_eq_zero_of_compatibleWith
      (canonicalOrdering_compatibleWith K hK f₁ hf₁) hc₁
  have htri1 := orderedFullBottleneckDist_triangle
    ord₀ (canonicalOrdering K hK f₀ hf₀) ord₁ f₀ f₀ f₁
  have htri2 := orderedFullBottleneckDist_triangle
    (canonicalOrdering K hK f₀ hf₀) (canonicalOrdering K hK f₁ hf₁) ord₁ f₀ f₁ f₁
  dsimp only [fullBottleneckDist] at hcan
  linarith

/-- Theorem 1.1 (`thm:main`) for `fullBottleneckDist hK hf₀ hf₁` (Definition 1.2). -/
theorem fullBottleneckDist_stability {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁) :
    fullBottleneckDist hK hf₀ hf₁ ≤ supNormDiff K f₀ f₁ :=
  orderedFullBottleneckDist_stability hK hf₀ hf₁
    (canonicalOrdering_compatibleWith K hK f₀ hf₀)
    (canonicalOrdering_compatibleWith K hK f₁ hf₁)

/-- Theorem 1.1 (`thm:main`) for `finiteBottleneckDist hK hf₀ hf₁` (Definition 1.2). -/
theorem finiteBottleneckDist_stability {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁) :
    finiteBottleneckDist hK hf₀ hf₁ ≤ supNormDiff K f₀ f₁ :=
  (le_max_left _ _).trans (fullBottleneckDist_stability hK hf₀ hf₁)

/-- Theorem 1.1 (`thm:main`) corollary for the diagonal-padded $L^\infty$ bottleneck distance across
ANY filtration-compatible simplex orderings `ord₀, ord₁`. -/
theorem diagBottleneckDist_stability {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    {f₀ f₁ : Finset V → ℝ} (hf₀ : K.IsFaceMonotone f₀) (hf₁ : K.IsFaceMonotone f₁)
    {ord₀ ord₁ : SimplexOrdering K hK}
    (hc₀ : ord₀.CompatibleWith f₀) (hc₁ : ord₁.CompatibleWith f₁) :
    AlgebraicTopology.diagBottleneckDist (finiteDiagram ord₀ f₀) (finiteDiagram ord₁ f₁) ≤
      supNormDiff K f₀ f₁ := by
  have hrew :
      AlgebraicTopology.diagBottleneckDist (finiteDiagram ord₀ f₀) (finiteDiagram ord₁ f₁) =
        AlgebraicTopology.diagBottleneckDist
          (orderedFiniteDiagram ord₀ f₀) (orderedFiniteDiagram ord₁ f₁) := by
    dsimp only [orderedFiniteDiagram]
    rw [AlgebraicTopology.diagBottleneckDist_comp_equiv_left,
      AlgebraicTopology.diagBottleneckDist_comp_equiv_right]
  rw [hrew]
  exact (AlgebraicTopology.diagBottleneckDist_le_bijectionBottleneckDist _ _).trans
    ((le_max_left _ _).trans (orderedFullBottleneckDist_stability hK hf₀ hf₁ hc₀ hc₁))

end MainTheorem

/-! ### Intended-domain non-vacuity witness and Definition 1.2 discrepancy check -/

section NonVacuityWitness

/-- Concrete filled triangle complex `⊤ : PreAbstractSimplicialComplex (Fin 3)` (3 vertices,
3 edges, 1 triangle). -/
abbrev triangleComplex : PreAbstractSimplicialComplex (Fin 3) := ⊤

/-- First concrete filtration on `triangleComplex`: `f₀(σ) = 10 * σ.card + ∑ v ∈ σ, (v.1 + 1)`. -/
def triangleFiltration₀ (σ : Finset (Fin 3)) : ℝ :=
  10 * (σ.card : ℝ) + ∑ v ∈ σ, ((v.1 + 1 : ℕ) : ℝ)

/-- Second concrete filtration on `triangleComplex`: `f₁(σ) = 10 * σ.card + ∑ v ∈ σ, (4 - v.1)`. -/
def triangleFiltration₁ (σ : Finset (Fin 3)) : ℝ :=
  10 * (σ.card : ℝ) + ∑ v ∈ σ, ((4 - v.1 : ℕ) : ℝ)

/-- `triangleFiltration₀` is face-monotone on `triangleComplex`. -/
theorem isFaceMonotone_triangleFiltration₀ :
    triangleComplex.IsFaceMonotone triangleFiltration₀ := by
  intro σ τ _ _ hτσ
  dsimp only [triangleFiltration₀]
  have hcard : (τ.card : ℝ) ≤ (σ.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hτσ)
  have hsum : ∑ v ∈ τ, ((v.1 + 1 : ℕ) : ℝ) ≤ ∑ v ∈ σ, ((v.1 + 1 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hτσ fun _ _ _ ↦ Nat.cast_nonneg _
  linarith

/-- `triangleFiltration₁` is face-monotone on `triangleComplex`. -/
theorem isFaceMonotone_triangleFiltration₁ :
    triangleComplex.IsFaceMonotone triangleFiltration₁ := by
  intro σ τ _ _ hτσ
  dsimp only [triangleFiltration₁]
  have hcard : (τ.card : ℝ) ≤ (σ.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hτσ)
  have hsum : ∑ v ∈ τ, ((4 - v.1 : ℕ) : ℝ) ≤ ∑ v ∈ σ, ((4 - v.1 : ℕ) : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hτσ fun _ _ _ ↦ Nat.cast_nonneg _
  linarith

/-- Joint non-vacuity sanity check: `triangleComplex` is finite with positive boundary rank, both
`triangleFiltration₀` and `triangleFiltration₁` satisfy `IsFaceMonotone` and `HasUniqueValues`
with positive sup-norm distance, the crossing set on `(0, 1)` is nonempty (`t = 1/2` swaps vertices
`{0}` and `{2}`), and Theorem 1.1 holds for both the diagonal-padded and full bijection bottleneck
distances. -/
theorem triangleComplex_stability_witness :
    ∃ (hK : triangleComplex.faces.Finite),
      HasUniqueValues triangleComplex triangleFiltration₀ ∧
      HasUniqueValues triangleComplex triangleFiltration₁ ∧
      (crossingSet triangleComplex triangleFiltration₀ triangleFiltration₁).Nonempty ∧
      AlgebraicTopology.diagBottleneckDist
        (finiteDiagram
          (canonicalOrdering triangleComplex hK triangleFiltration₀
            isFaceMonotone_triangleFiltration₀) triangleFiltration₀)
        (finiteDiagram
          (canonicalOrdering triangleComplex hK triangleFiltration₁
            isFaceMonotone_triangleFiltration₁) triangleFiltration₁) ≤
        supNormDiff triangleComplex triangleFiltration₀ triangleFiltration₁ ∧
      0 < boundaryRank triangleComplex hK ∧
      0 < supNormDiff triangleComplex triangleFiltration₀ triangleFiltration₁ ∧
      fullBottleneckDist hK isFaceMonotone_triangleFiltration₀
          isFaceMonotone_triangleFiltration₁ ≤
        supNormDiff triangleComplex triangleFiltration₀ triangleFiltration₁ := by
  refine ⟨Set.toFinite _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ _ τ _ heq
    have hf : ∀ s : Finset (Fin 3),
        triangleFiltration₀ s = ((10 * s.card + ∑ v ∈ s, (v.1 + 1) : ℕ) : ℝ) := fun s ↦ by
      simp [triangleFiltration₀]
    rw [hf, hf, Nat.cast_inj] at heq
    exact (by decide : ∀ A B : Finset (Fin 3),
      10 * A.card + ∑ v ∈ A, (v.1 + 1) = 10 * B.card + ∑ v ∈ B, (v.1 + 1) → A = B) σ τ heq
  · intro σ _ τ _ heq
    have hf : ∀ s : Finset (Fin 3),
        triangleFiltration₁ s = ((10 * s.card + ∑ v ∈ s, (4 - v.1) : ℕ) : ℝ) := fun s ↦ by
      simp [triangleFiltration₁]
    rw [hf, hf, Nat.cast_inj] at heq
    exact (by decide : ∀ A B : Finset (Fin 3),
      10 * A.card + ∑ v ∈ A, (4 - v.1) = 10 * B.card + ∑ v ∈ B, (4 - v.1) → A = B) σ τ heq
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, {0}, Finset.singleton_nonempty 0,
      {2}, Finset.singleton_nonempty 2, by decide, ?_⟩
    simp only [lerp_def, triangleFiltration₀, triangleFiltration₁, Finset.card_singleton,
      Finset.sum_singleton]
    norm_num
  · exact diagBottleneckDist_stability _ isFaceMonotone_triangleFiltration₀
      isFaceMonotone_triangleFiltration₁
      (canonicalOrdering_compatibleWith _ _ _ _)
      (canonicalOrdering_compatibleWith _ _ _ _)
  · let ord := canonicalOrdering triangleComplex (Set.toFinite _) (fun _ ↦ 0)
      (triangleComplex.isFaceMonotone_const 0)
    let M := orderedBoundaryMatrix ord
    let i := ord.toEquiv.symm ⟨{0}, Finset.singleton_nonempty 0⟩
    let j := ord.toEquiv.symm ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩
    have hi : (ord.toEquiv i).1 = {0} := congrArg Subtype.val (ord.toEquiv.apply_symm_apply _)
    have hj : (ord.toEquiv j).1 = {0, 1} := congrArg Subtype.val (ord.toEquiv.apply_symm_apply _)
    have hc : (ord.toEquiv j).1.card = (ord.toEquiv i).1.card + 1 := by rw [hi, hj]; decide
    have hMij : M i j = 1 :=
      (dite_eq_left hc : orderedBoundaryMatrix ord i j = _).trans
        (triangleComplex.zmodTwoBoundaryCell_apply_of_subset (by dsimp only; rw [hi, hj]; decide))
    have hcol : M.col j ≠ 0 := fun h0 ↦
      one_ne_zero (by simpa only [Matrix.col_apply, Pi.zero_apply, hMij] using congrFun h0 i)
    rw [show boundaryRank triangleComplex (Set.toFinite _) = M.rank from rfl,
      Matrix.rank_eq_finrank_span_cols, Module.finrank_pos_iff]
    exact ⟨⟨⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩, 0, fun h ↦ hcol (congrArg Subtype.val h)⟩⟩
  · have hmem : ({0} : Finset (Fin 3)) ∈ triangleComplex := Finset.singleton_nonempty 0
    have hle := abs_sub_le_supNormDiff (Set.toFinite _) triangleFiltration₀ triangleFiltration₁ hmem
    simp only [triangleFiltration₀, triangleFiltration₁, Finset.card_singleton,
      Finset.sum_singleton] at hle
    norm_num at hle; linarith
  · exact fullBottleneckDist_stability _ isFaceMonotone_triangleFiltration₀
      isFaceMonotone_triangleFiltration₁

/-- Counterexample to the literal printed formula in Definition 1.2 (`notes.tex:44`),
$\inf_{\pi} \max_p \max\{b(p) - d(\pi(p)), b(p) - d(\pi(p))\}$: on a single-point diagram
$D = ![(1, 2)]$ arising from a single edge $\{0, 1\}$ with vertex births $0, 1$ and edge death $2$
under $f_0 = f_1$, the literal printed formula evaluates to $1 - 2 = -1 < 0$, whereas the
planar $L^\infty$ bijection distance `AlgebraicTopology.bijectionBottleneckDist dist D D` equals
`0 = supNormDiff`. -/
theorem literalPrintedDef12_neg_on_singlePoint :
    let D : Fin 1 → ℝ × ℝ := ![(1, 2)]
    AlgebraicTopology.bijectionMatchingCost
        (fun p q : ℝ × ℝ ↦ max (p.1 - q.2) (p.1 - q.2)) D D (Equiv.refl (Fin 1)) = -1 ∧
      AlgebraicTopology.bijectionBottleneckDist dist D D = 0 := by
  dsimp only
  refine ⟨?_, AlgebraicTopology.bijectionBottleneckDist_dist_self _⟩
  rw [AlgebraicTopology.bijectionMatchingCost_of_nonempty]
  simp [Finset.univ_unique]; norm_num

/-- Concrete single-edge complex `⊤ : PreAbstractSimplicialComplex (Fin 2)` (vertices `{0}`, `{1}`
and edge `{0, 1}`). -/
abbrev edgeComplex : PreAbstractSimplicialComplex (Fin 2) := ⊤

/-- Concrete filtration on `edgeComplex` assigning `0` to `{0}`, `1` to `{1}`, and `2` to
`{0, 1}`. -/
def edgeFiltration (σ : Finset (Fin 2)) : ℝ :=
  if σ = {0} then 0 else if σ = {1} then 1 else 2

private lemma edgeFiltration_vals :
    edgeFiltration ({0} : Finset (Fin 2)) = 0 ∧
    edgeFiltration ({1} : Finset (Fin 2)) = 1 ∧
    edgeFiltration ({0, 1} : Finset (Fin 2)) = 2 := by
  have h : ({1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
      ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  simp [edgeFiltration, h.1, h.2.1, h.2.2]

/-- `edgeFiltration` is face-monotone on `edgeComplex`. -/
theorem isFaceMonotone_edgeFiltration : edgeComplex.IsFaceMonotone edgeFiltration := by
  intro σ τ hσ hτ hτσ
  have ⟨hf0, hf1, hf2⟩ := edgeFiltration_vals
  have hmem : ∀ s : Finset (Fin 2), s.Nonempty → s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
  rcases hmem σ hσ with rfl | rfl | rfl <;> rcases hmem τ hτ with rfl | rfl | rfl <;>
    simp only [hf0, hf1, hf2]
  all_goals first | (norm_num; done) | exact absurd hτσ (by decide)

/-- `edgeFiltration` assigns pairwise distinct values to the three simplices of `edgeComplex`. -/
theorem hasUniqueValues_edgeFiltration : HasUniqueValues edgeComplex edgeFiltration := by
  intro σ hσ τ hτ heq
  have ⟨hf0, hf1, hf2⟩ := edgeFiltration_vals
  have hmem : ∀ s : Finset (Fin 2), s.Nonempty → s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
  rcases hmem σ hσ with rfl | rfl | rfl <;> rcases hmem τ hτ with rfl | rfl | rfl <;>
    simp only [hf0, hf1, hf2] at heq
  all_goals first | rfl | norm_num at heq

private lemma reduceMatrix_eq_self_of_col_eq_zero_of_lt {N : ℕ} {K : Type*} [Field K]
    (D : Matrix (Fin N) (Fin N) K) (hD : ∀ k j : Fin N, k < j → D.col k = 0) :
    AlgebraicTopology.reduceMatrix D = D := by
  have hstep : ∀ j : Fin N, AlgebraicTopology.reduceStep D j = D := fun j ↦ by
    have hfuel : ∀ fuel, AlgebraicTopology.reduceColFuel D j (D.col j) fuel = D.col j := by
      rintro (_ | fuel); · rfl
      rw [AlgebraicTopology.reduceColFuel_succ]
      cases AlgebraicTopology.lowPivot? (D.col j) with
      | none => rfl
      | some _ =>
        dsimp only; rw [dite_eq_right]
        rintro ⟨k, hkj, hkp⟩; rw [hD k j hkj, AlgebraicTopology.lowPivot?_zero] at hkp; cases hkp
    ext i k; simp only [AlgebraicTopology.reduceStep_apply]
    split_ifs with hkj <;> [exact hkj ▸ congrFun (hfuel N) i; rfl]
  suffices ∀ q : ℕ, AlgebraicTopology.reducePrefix D q = D from this N
  intro q; induction q with | zero => rfl | succ q ih =>
    by_cases hq : q < N
    · rw [AlgebraicTopology.reducePrefix_succ_of_lt D hq, ih, hstep]
    · rw [AlgebraicTopology.reducePrefix_succ_of_le D (not_lt.mp hq), ih]

/-- Simplicial-complex counterexample to the literal printed Definition 1.2 formula: on the
single-edge complex `edgeComplex` with filtration `edgeFiltration` (`{0} ↦ 0`, `{1} ↦ 1`,
`{0, 1} ↦ 2`), the boundary rank is `1`, the canonical finite persistence diagram is constantly
`(1, 2)`, the literal printed Definition 1.2 formula evaluates to `-1 < 0`, while both
`finiteBottleneckDist` and `supNormDiff` equal `0`. -/
theorem literalPrintedDef12_neg_on_edgeComplex :
    ∃ (hK : edgeComplex.faces.Finite),
      boundaryRank edgeComplex hK = 1 ∧
      (∀ i, canonicalFiniteDiagram hK edgeFiltration isFaceMonotone_edgeFiltration i =
        (1, 2)) ∧
      AlgebraicTopology.bijectionBottleneckDist
          (fun p q : ℝ × ℝ ↦ max (p.1 - q.2) (p.1 - q.2))
          (canonicalFiniteDiagram hK edgeFiltration isFaceMonotone_edgeFiltration)
          (canonicalFiniteDiagram hK edgeFiltration isFaceMonotone_edgeFiltration) = -1 ∧
      finiteBottleneckDist hK isFaceMonotone_edgeFiltration
          isFaceMonotone_edgeFiltration = 0 ∧
      supNormDiff edgeComplex edgeFiltration edgeFiltration = 0 := by
  let hK : edgeComplex.faces.Finite := Set.toFinite _
  let f : Fin 3 → edgeComplex.faces
    | 0 => ⟨{0}, Finset.singleton_nonempty 0⟩
    | 1 => ⟨{1}, Finset.singleton_nonempty 1⟩
    | 2 => ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩
  have ⟨hf0, hf1, hf2⟩ := edgeFiltration_vals
  have ⟨h10, h20, h21⟩ : ({1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {0} ∧
      ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have hmem : ∀ s : Finset (Fin 2), s.Nonempty → s = {0} ∨ s = {1} ∨ s = {0, 1} := by decide
  let e3 : Fin 3 ≃ edgeComplex.faces :=
    { toFun := f
      invFun := fun s ↦ if s.1 = {0} then 0 else if s.1 = {1} then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [f, h10, h20, h21]
      right_inv := fun s ↦ by
        rcases hmem s.1 s.2 with h | h | h <;> apply Subtype.ext <;> simp [f, h, h10, h20, h21] }
  have hN : Nat.card edgeComplex.faces = 3 := by rw [← Nat.card_congr e3, Nat.card_fin]
  let edgeOrd : SimplexOrdering edgeComplex hK :=
    { toEquiv := (finCongr hN).trans e3
      face_lt := fun {i j} hij ↦ by
        dsimp only [Equiv.trans_apply] at hij; change finCongr hN i < finCongr hN j
        generalize finCongr hN i = a at hij ⊢; generalize finCongr hN j = b at hij ⊢
        fin_cases a <;> fin_cases b <;> dsimp [e3, f] at hij ⊢
        all_goals first | decide | exact absurd hij (by decide) }
  have hcomp : edgeOrd.CompatibleWith edgeFiltration := fun {i j} hij ↦ by
    dsimp only [edgeOrd, Equiv.trans_apply] at hij; change finCongr hN i < finCongr hN j
    generalize finCongr hN i = a at hij ⊢; generalize finCongr hN j = b at hij ⊢
    fin_cases a <;> fin_cases b <;> dsimp only [e3, Equiv.coe_fn_mk, f] at hij <;>
      simp only [hf0, hf1, hf2] at hij
    all_goals first | decide | linarith
  have hord : canonicalOrdering edgeComplex hK edgeFiltration isFaceMonotone_edgeFiltration =
      edgeOrd := eq_of_compatibleWith_of_hasUniqueValues (canonicalOrdering_compatibleWith _ _ _ _)
        hcomp hasUniqueValues_edgeFiltration
  let i0 : Fin (Nat.card edgeComplex.faces) := ⟨0, by omega⟩
  let i1 : Fin (Nat.card edgeComplex.faces) := ⟨1, by omega⟩
  let i2 : Fin (Nat.card edgeComplex.faces) := ⟨2, by omega⟩
  have he0 : (edgeOrd.toEquiv i0).1 = {0} := rfl
  have he1 : (edgeOrd.toEquiv i1).1 = {1} := rfl
  have he2 : (edgeOrd.toEquiv i2).1 = {0, 1} := rfl
  have hfin : ∀ k : Fin (Nat.card edgeComplex.faces), k = i0 ∨ k = i1 ∨ k = i2 := fun k ↦ by
    have := k.2; rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hcol_zero : ∀ k : Fin (Nat.card edgeComplex.faces), k ≠ i2 →
      (orderedBoundaryMatrix edgeOrd).col k = 0 := fun k hk ↦ by
    ext r; rcases hfin k with rfl | rfl | rfl
    · rcases hfin r with rfl | rfl | rfl <;> rfl
    · rcases hfin r with rfl | rfl | rfl <;> rfl
    · exact absurd rfl hk
  have hred : reducedBoundaryMatrix edgeOrd = orderedBoundaryMatrix edgeOrd :=
    reduceMatrix_eq_self_of_col_eq_zero_of_lt _ fun k j hkj ↦ hcol_zero k fun hki2 ↦ by
      subst hki2; have hj := j.2; exact absurd hkj (by change ¬ 2 < j.1; omega)
  have hD12 : orderedBoundaryMatrix edgeOrd i1 i2 = 1 := by
    have hc : (edgeOrd.toEquiv i2).1.card = (edgeOrd.toEquiv i1).1.card + 1 := by
      rw [he1, he2]; decide
    refine (dite_eq_left hc : (if _ : _ then _ else 0) = _).trans
      (edgeComplex.zmodTwoBoundaryCell_apply_of_subset
        (σ := ⟨(edgeOrd.toEquiv i2).1, (edgeOrd.toEquiv i2).2, by rw [he1, he2]; decide⟩)
        (τ := ⟨(edgeOrd.toEquiv i1).1, (edgeOrd.toEquiv i1).2,
          (Nat.sub_add_cancel (Finset.card_pos.mpr (edgeOrd.toEquiv i1).2)).symm⟩)
        (by dsimp only; rw [he1, he2]; decide))
  have hlow2 : AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix edgeOrd).col i2) = some i1 := by
    rw [hred, AlgebraicTopology.lowPivot?_eq_some_iff]
    refine ⟨by rw [Matrix.col_apply, hD12]; exact one_ne_zero, fun r hr ↦ ?_⟩
    rcases hfin r with rfl | rfl | rfl
    · exact absurd hr (by change ¬ 1 < 0; omega)
    · exact absurd hr (lt_irrefl _)
    · rfl
  have hpiv_eq : ∀ p : FinitePivotPair edgeOrd, p.1 = (i1, i2) := fun p ↦ by
    have hp : AlgebraicTopology.lowPivot? ((reducedBoundaryMatrix edgeOrd).col p.1.2) =
        some p.1.1 := p.2
    have h2 : p.1.2 = i2 := by
      by_contra hne
      rw [congrArg (fun M ↦ M.col p.1.2) hred, hcol_zero p.1.2 hne,
        AlgebraicTopology.lowPivot?_zero] at hp; cases hp
    rw [h2, hlow2] at hp; exact Prod.ext (Option.some.inj hp).symm h2
  have hrank : boundaryRank edgeComplex hK = 1 := by
    rw [← card_finitePivotPair_eq_boundaryRank edgeOrd, Fintype.card_eq_one_iff]
    exact ⟨⟨(i1, i2), hlow2⟩, fun p ↦ Subtype.ext (hpiv_eq p)⟩
  set D := canonicalFiniteDiagram hK edgeFiltration isFaceMonotone_edgeFiltration
  have hdiag : ∀ i, D i = (1, 2) := (fun (ord : SimplexOrdering edgeComplex hK) (h : ord = edgeOrd)
      i ↦ (by
    subst h; have hp := hpiv_eq (finitePivotPairIndexEquiv edgeOrd i)
    have hb : (pivBirth (finitePivotPairIndexEquiv edgeOrd i)).1 = {1} :=
      (congrArg (fun x ↦ (edgeOrd.toEquiv x.1).1) hp).trans he1
    have hd : (pivDeath (finitePivotPairIndexEquiv edgeOrd i)).1 = {0, 1} :=
      (congrArg (fun x ↦ (edgeOrd.toEquiv x.2).1) hp).trans he2
    rw [orderedFiniteDiagram, Function.comp_apply, finiteDiagram_apply, hb, hd, hf1, hf2] :
      orderedFiniteDiagram ord edgeFiltration i = (1, 2))) _ hord
  refine ⟨hK, hrank, hdiag, ?_, AlgebraicTopology.bijectionBottleneckDist_dist_self _,
    supNormDiff_self _ _⟩
  have hne : Nonempty (Fin (boundaryRank edgeComplex hK)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨σ, hσ⟩ := AlgebraicTopology.exists_perm_bijectionMatchingCost_eq
    (fun p q : ℝ × ℝ ↦ max (p.1 - q.2) (p.1 - q.2)) D D
  exact (hσ.symm.trans (AlgebraicTopology.bijectionMatchingCost_of_nonempty _ _ _ _)).trans
    ((congrArg (Finset.univ.sup' Finset.univ_nonempty)
      (funext fun i ↦ by rw [hdiag i, hdiag (σ i)]; norm_num)).trans (Finset.sup'_const _ _))

end NonVacuityWitness

end Papers.arxiv_2103_10723

end
