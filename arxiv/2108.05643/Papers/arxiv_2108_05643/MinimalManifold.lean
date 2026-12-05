module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05643.AffineManifold
public import Papers.arxiv_2108_05643.MinimalRepCaseThree
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Separation.SeparatedNhds
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Manifold Structure of Minimal Shallow ReLU Representations

Formalizes Section 3 Remark 3.5 (lines 705–720) of Dereich and Kassing (`arXiv:2108.05643v1`)
under standard Lean axioms: the smooth embedded-submanifold and connected-component structure of
the set `realizationSet d₁ f = {W : ParamSpace d₀ d₁ | response W = f}` of minimal-width
realizations of a non-affine representable function `f` across Cases (i), (ii), (iii-a), and
(iii-b).

## Main declarations

- `Papers.arxiv_2108_05643.realizationSet`,
  `Papers.arxiv_2108_05643.disjoint_effectiveFiber`,
  `Papers.arxiv_2108_05643.isConnected_effectiveFiber`,
  `Papers.arxiv_2108_05643.realizationSet_eq_iUnion_effectiveTuple`: minimal-width realization
  locus as a pairwise disjoint union of closed connected `d₁`-dimensional `effectiveFiber`s.
- `Papers.arxiv_2108_05643.orientationVecEquivFunBool`,
  `Papers.arxiv_2108_05643.finite_orientationVec`,
  `Papers.arxiv_2108_05643.natCard_orientationVec`: finiteness and cardinality `2^n` of
  `\{\pm 1\}^n`.
- `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_minimalRealizations_case_one`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_minimalRealizations_case_one`: Remark
  3.5(i) (`n`-dimensional `C^\infty` submanifold with `n! * |J|` connected components).
- `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_minimalRealizations_case_two`,
  `Papers.arxiv_2108_05643.natCard_caseTwoIndexSet_eq_sum`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_minimalRealizations_case_two`: Remark
  3.5(ii) (`(n + 1)`-dimensional `C^\infty` submanifold with `(n + 1)! * ∑ |...|` connected
  components).
- `Papers.arxiv_2108_05643.caseThreeFirstAffineFiber`,
  `Papers.arxiv_2108_05643.caseThreeFirstManifold`,
  `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_minimalRealizations_case_three_pure`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_minimalRealizations_case_three_pure`:
  Remark 3.5(iii), pure case (`(n + 3)`-dimensional `C^\infty` submanifold with `(n + 2)! * 2^n`
  connected components).
- `Papers.arxiv_2108_05643.caseThreeSecondManifold`,
  `Papers.arxiv_2108_05643.minimalRealizations_case_three_mixed_decomp`,
  `Papers.arxiv_2108_05643.disjoint_caseThreeFirstManifold_caseThreeSecondManifold`,
  `Papers.arxiv_2108_05643.separatedNhds_caseThreeFirstManifold_caseThreeSecondManifold`,
  `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_caseThreeFirstManifold`,
  `Papers.arxiv_2108_05643.isEmbeddedSubmanifold_caseThreeSecondManifold`,
  `Papers.arxiv_2108_05643.natCard_caseThreeSecondIndexSet_eq_sum`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_caseThreeFirstManifold`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_caseThreeSecondManifold`,
  `Papers.arxiv_2108_05643.natCard_connectedComponents_minimalRealizations_case_three_mixed`:
  Remark 3.5(iii), mixed case (`M₁ ∪ M₂` disjoint union of an `(n + 3)`-dimensional `C^\infty`
  submanifold with `(n + 2)! * 2^n` components and an `(n + 2)`-dimensional `C^\infty`
  submanifold with `(n + 2)! * ∑ |...|` components, separated by disjoint open neighborhoods and
  clopen in `M₁ ∪ M₂`).

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 3, Remark 3.5 (lines 705–720):
  - Case (i) (line 707): `isEmbeddedSubmanifold_minimalRealizations_case_one`,
    `natCard_connectedComponents_minimalRealizations_case_one`.
  - Case (ii) (lines 708–711): `isEmbeddedSubmanifold_minimalRealizations_case_two`,
    `natCard_caseTwoIndexSet_eq_sum`,
    `natCard_connectedComponents_minimalRealizations_case_two`.
  - Case (iii), pure subcase (lines 712–713):
    `isEmbeddedSubmanifold_minimalRealizations_case_three_pure`,
    `natCard_connectedComponents_minimalRealizations_case_three_pure`.
  - Case (iii), mixed subcase (lines 714–719): `caseThreeFirstManifold`,
    `caseThreeSecondManifold`, `minimalRealizations_case_three_mixed_decomp`,
    `disjoint_caseThreeFirstManifold_caseThreeSecondManifold`,
    `separatedNhds_caseThreeFirstManifold_caseThreeSecondManifold`,
    `isEmbeddedSubmanifold_caseThreeFirstManifold`,
    `isEmbeddedSubmanifold_caseThreeSecondManifold`,
    `natCard_caseThreeSecondIndexSet_eq_sum`,
    `natCard_connectedComponents_caseThreeFirstManifold`,
    `natCard_connectedComponents_caseThreeSecondManifold`,
    `natCard_connectedComponents_minimalRealizations_case_three_mixed`.

## Formalization Notes

None.
-/

public section

open Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2108_05643

/-! ### Minimal-width realization locus, fiber disjointness, and finiteness -/

/-- Set `\{\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1} : \mathfrak{N}^{\mathbb{W}} = f\}` of all
shallow ReLU networks of width `d₁` with realization function `f`. -/
def realizationSet {d₀ : ℕ} (d₁ : ℕ) (f : InputSpace d₀ → ℝ) : Set (ParamSpace d₀ d₁) :=
  {W | response W = f}

@[simp]
theorem mem_realizationSet_iff {d₀ d₁ : ℕ} {f : InputSpace d₀ → ℝ}
    {W : ParamSpace d₀ d₁} :
    W ∈ realizationSet d₁ f ↔ response W = f :=
  by rfl

/-- Distinct effective tuples have disjoint network fibers in `\mathcal{W}^{d_0, d_1, 1}`. -/
theorem disjoint_effectiveFiber {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {E₁ E₂ : EffectiveTuple O d₁} (h : E₁ ≠ E₂) :
    Disjoint (effectiveFiber E₁) (effectiveFiber E₂) := by
  rw [Set.disjoint_left]
  intro W hW₁ hW₂
  obtain ⟨hnd₁, rfl⟩ := mem_effectiveFiber_iff.mp hW₁
  obtain ⟨hnd₂, hEq⟩ := mem_effectiveFiber_iff.mp hW₂
  exact h hEq

/-- Every `effectiveFiber E` is connected (`EffectiveManifold.psiHomeomorph`). -/
theorem isConnected_effectiveFiber {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) : IsConnected (effectiveFiber E) := by
  rw [← image_psiMap_eq_effectiveFiber E]
  exact (isConnected_posOrthant d₁).image (psiMap E) (contDiffOn_psiMap E).continuousOn

/-- At minimal width `d₁`, `realizationSet d₁ f` is the union of `effectiveFiber E` over all
realizing effective tuples `E : {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f}`. -/
theorem realizationSet_eq_iUnion_effectiveTuple {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    {f : InputSpace d₀ → ℝ} (hMin : IsMinimalWidth d₁ f) :
    realizationSet d₁ f =
      ⋃ E : {E : EffectiveTuple O d₁ // effectiveTupleResponse E = f}, effectiveFiber E.1 := by
  ext W
  rw [mem_realizationSet_iff, mem_iUnion]
  constructor
  · intro hW
    have hnd : IsNonDegenerate W := isNonDegenerate_of_isMinimalWidth hMin hW
    have hE : effectiveTupleResponse (effectiveTupleOf O W hnd) = f := by
      ext x
      rw [← response_eq_effectiveTupleResponse O W hnd x, hW]
    exact ⟨⟨effectiveTupleOf O W hnd, hE⟩, mem_effectiveFiber_iff.mpr ⟨hnd, rfl⟩⟩
  · rintro ⟨⟨E, hE⟩, hW⟩
    obtain ⟨hnd, hEq⟩ := mem_effectiveFiber_iff.mp hW
    ext x
    rw [response_eq_effectiveTupleResponse O W hnd x, hEq, hE]

/-- Explicit bijection between `\{ \sigma : \mathrm{Fin}\, n \to \mathbb{R} \mid
\mathrm{IsOrientationVec}\,\sigma \}` and `\mathrm{Fin}\, n \to \mathrm{Bool}`. -/
noncomputable def orientationVecEquivFunBool (n : ℕ) :
    {σ : Fin n → ℝ // IsOrientationVec σ} ≃ (Fin n → Bool) where
  toFun σ j := by
    classical
    exact decide (σ.1 j = 1)
  invFun b :=
    ⟨fun j ↦ if b j then 1 else -1, isOrientationVec_iff.mpr fun j ↦ by cases b j <;> simp⟩
  left_inv σ := Subtype.ext <| funext fun j ↦ by
    classical
    rcases (isOrientationVec_iff.mp σ.2) j with h | h
    · simp [h]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [h, hne]
  right_inv b := funext fun j ↦ by
    classical
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    cases h : b j <;> simp [h, hne]

/-- The set of orientation vectors `\{\pm 1\}^n` is finite. -/
theorem finite_orientationVec (n : ℕ) : Finite {σ : Fin n → ℝ // IsOrientationVec σ} :=
  Finite.of_equiv (Fin n → Bool) (orientationVecEquivFunBool n).symm

/-- The cardinality of `\{\pm 1\}^n` equals `2^n`. -/
theorem natCard_orientationVec (n : ℕ) :
    Nat.card {σ : Fin n → ℝ // IsOrientationVec σ} = 2 ^ n := by
  rw [Nat.card_congr (orientationVecEquivFunBool n), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]

/-- Finiteness of `zeroSlopeOrientations nVec Δ a`. -/
theorem finite_zeroSlopeOrientations {d₀ n : ℕ} (nVec : Fin n → InputSpace d₀)
    (Δ : Fin n → ℝ) (a : InputSpace d₀) :
    Finite (zeroSlopeOrientations nVec Δ a) := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  refine Finite.of_injective
    (fun σ : zeroSlopeOrientations nVec Δ a ↦
      (⟨σ.1, (mem_zeroSlopeOrientations_iff.mp σ.2).1⟩ :
        {σ : Fin n → ℝ // IsOrientationVec σ})) ?_
  rintro ⟨σ₁, _⟩ ⟨σ₂, _⟩ hEq
  simp only [Subtype.mk.injEq] at hEq
  exact Subtype.ext hEq

/-- Finiteness of `caseTwoIndexSet S Δ a`. -/
theorem finite_caseTwoIndexSet {d₀ n : ℕ} (S : Fin n → Breakline d₀)
    (Δ : Fin n → ℝ) (a : InputSpace d₀) :
    Finite (caseTwoIndexSet S Δ a) := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  refine Finite.of_injective
    (fun p : caseTwoIndexSet S Δ a ↦
      ((⟨p.1.1, (mem_singleNormalOrientations_iff.mp
        (mem_caseTwoIndexSet_iff.mp p.2).1).1⟩ :
        {σ : Fin n → ℝ // IsOrientationVec σ}), p.1.2)) ?_
  rintro ⟨p₁, _⟩ ⟨p₂, _⟩ hEq
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hEq
  exact Subtype.ext (Prod.ext hEq.1 hEq.2)

/-- Finiteness of `caseThreeSecondIndexSet S Δ a ltN`. -/
theorem finite_caseThreeSecondIndexSet {d₀ n : ℕ} (S : Fin n → Breakline d₀)
    (Δ : Fin n → ℝ) (a : InputSpace d₀)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop) :
    Finite (caseThreeSecondIndexSet S Δ a ltN) := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  refine Finite.of_injective
    (fun p : caseThreeSecondIndexSet S Δ a ltN ↦
      ((⟨p.1.1, (mem_pairNormalOrientations_iff.mp
        (mem_caseThreeSecondIndexSet_iff.mp p.2).2.1).1⟩ :
        {σ : Fin n → ℝ // IsOrientationVec σ}), p.1.2)) ?_
  rintro ⟨p₁, _⟩ ⟨p₂, _⟩ hEq
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hEq
  exact Subtype.ext (Prod.ext hEq.1 hEq.2)

private lemma natCard_perm_prod (d₁ : ℕ) (α : Type*) :
    Nat.card (Equiv.Perm (Fin d₁) × α) = Nat.factorial d₁ * Nat.card α := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-! ### Remark 3.5(i): Minimal width `n`, `n`-dimensional manifold with `n! * |J|` components -/

section CaseOne

variable {d₀ n : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
  {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}

private lemma caseOne_perm_injective (hStd : IsStdRep O f S Δ a b) :
    Function.Injective (fun p : Equiv.Perm (Fin n) ×
        zeroSlopeOrientations (fun j ↦ (S j).1) Δ a ↦
      (caseOneTuple hStd p.2).perm p.1) := by
  rintro ⟨π₁, σ₁⟩ ⟨π₂, σ₂⟩ hEq
  dsimp only at hEq
  have hπ : caseOneTuple hStd σ₂ = (caseOneTuple hStd σ₁).perm (π₁ * π₂.symm) := by
    rw [← EffectiveTuple.perm_perm, hEq, EffectiveTuple.perm_symm]
  have hperm1 : π₁ * π₂.symm = 1 := Equiv.ext fun j ↦ by
    have hB := congrArg (fun E ↦ E.breakline j) hπ
    rw [EffectiveTuple.perm_breakline, caseOneTuple_breakline, caseOneTuple_breakline] at hB
    exact (hStd.injective_breaklines hB).symm
  have hperm1_inv : π₁ * π₂⁻¹ = 1 := by
    rw [← Equiv.Perm.inv_def] at hperm1
    exact hperm1
  have hπ_eq : π₁ = π₂ := mul_inv_eq_one.mp hperm1_inv
  rw [hperm1, EffectiveTuple.perm_one] at hπ
  have hσ_eq : σ₁ = σ₂ := Subtype.ext <| funext fun j ↦ by
    have ho := congrArg (fun E ↦ E.orientations j) hπ
    simp only [caseOneTuple_orientations] at ho
    exact ho.symm
  exact Prod.ext hπ_eq hσ_eq

/-- Decomposition of `realizationSet n f` in Case (i) (`J ≠ \emptyset`) into pairwise disjoint
`effectiveFiber`s indexed by `\Sigma_n \times J`. -/
theorem realizationSet_case_one_eq_iUnion (hStd : IsStdRep O f S Δ a b)
    (hJ : (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty) :
    realizationSet n f =
      ⋃ p : Equiv.Perm (Fin n) × zeroSlopeOrientations (fun j ↦ (S j).1) Δ a,
        effectiveFiber ((caseOneTuple hStd p.2).perm p.1) := by
  have hMin := (minimalRep_case_one hStd hJ).1
  rw [realizationSet_eq_iUnion_effectiveTuple O hMin]
  ext W
  simp only [mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨E, hE, hW⟩
    obtain ⟨σ, π, rfl⟩ := caseOne_exists_perm hStd E hE
    exact ⟨(π, σ), hW⟩
  · rintro ⟨⟨π, σ⟩, hW⟩
    exact ⟨(caseOneTuple hStd σ).perm π,
      by rw [effectiveTupleResponse_perm, effectiveTupleResponse_caseOneTuple], hW⟩

/-- Remark 3.5(i) (line 707): if `J \neq \emptyset`, the set of networks
`\mathbb{W} \in \mathcal{W}^{d_0, n, 1}` realizing `f` forms an `n`-dimensional `C^\infty`
embedded submanifold of `\mathcal{W}^{d_0, n, 1}`. -/
theorem isEmbeddedSubmanifold_minimalRealizations_case_one (hStd : IsStdRep O f S Δ a b)
    (hJ : (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ n) ∞ n (realizationSet n f) := by
  let _ : Finite (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) :=
    finite_zeroSlopeOrientations _ _ _
  rw [realizationSet_case_one_eq_iUnion hStd hJ]
  refine isEmbeddedSubmanifold_iUnion_of_isClosed_pairwiseDisjoint
    (by rw [finrank_paramSpace]; omega)
    (fun p ↦ isClosed_effectiveFiber _)
    (fun p₁ p₂ hne ↦ disjoint_effectiveFiber (fun hEq ↦ hne (caseOne_perm_injective hStd hEq)))
    (fun p ↦ isEmbeddedSubmanifold_effectiveFiber _)

/-- Remark 3.5(i) (line 707): if `J \neq \emptyset`, the set of networks
`\mathbb{W} \in \mathcal{W}^{d_0, n, 1}` realizing `f` has `n! \cdot |J|` connected components.
-/
theorem natCard_connectedComponents_minimalRealizations_case_one
    (hStd : IsStdRep O f S Δ a b)
    (hJ : (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty) :
    Nat.card (ConnectedComponents ↥(realizationSet n f)) =
      Nat.factorial n * Nat.card (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) := by
  let _ : Finite (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a) :=
    finite_zeroSlopeOrientations _ _ _
  rw [realizationSet_case_one_eq_iUnion hStd hJ,
    natCard_connectedComponents_iUnion_of_isClosed_pairwiseDisjoint
      (fun p ↦ isClosed_effectiveFiber _)
      (fun p₁ p₂ hne ↦ disjoint_effectiveFiber (fun hEq ↦ hne (caseOne_perm_injective hStd hEq)))
      (fun p ↦ isConnected_effectiveFiber _),
    natCard_perm_prod]

end CaseOne

/-! ### Remark 3.5(ii): Minimal width `n + 1`, `(n + 1)`-dimensional manifold -/

section CaseTwo

variable {d₀ n : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
  {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}

private lemma caseTwo_perm_injective (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hMin : IsMinimalWidth (n + 1) f) :
    Function.Injective (fun p : Equiv.Perm (Fin (n + 1)) × caseTwoIndexSet S Δ a ↦
      (caseTwoTuple hStd hJ p.2).perm p.1) := by
  rintro ⟨π₁, p₁⟩ ⟨π₂, p₂⟩ hEq
  dsimp only at hEq
  let π := π₁ * π₂.symm
  have hπ : caseTwoTuple hStd hJ p₂ = (caseTwoTuple hStd hJ p₁).perm π := by
    dsimp only [π]; rw [← EffectiveTuple.perm_perm, hEq, EffectiveTuple.perm_symm]
  have hj_eq : p₁.1.2 = p₂.1.2 := by
    have hmult := breaklineMult_caseTwoTuple hStd hJ p₂ p₁.1.2
    rw [hπ, breaklineMult_perm, breaklineMult_caseTwoTuple hStd hJ p₁ p₁.1.2] at hmult
    simp only [↓reduceIte] at hmult
    by_contra hne
    simp only [hne, ↓reduceIte] at hmult
    omega
  have hσ_eq : p₁.1.1 = p₂.1.1 := funext fun i ↦ by
    by_cases hij : i = p₁.1.2
    · rw [hij, (mem_caseTwoIndexSet_iff.mp p₁.2).2, hj_eq,
        (mem_caseTwoIndexSet_iff.mp p₂.2).2]
    · have hB := congrArg (fun E ↦ E.breakline (Fin.castSucc i)) hπ
      rw [EffectiveTuple.perm_breakline, caseTwoTuple_breakline_castSucc] at hB
      have hπi : π (Fin.castSucc i) = Fin.castSucc i :=
        Fin.lastCases (motive := fun k ↦
            (caseTwoTuple hStd hJ p₁).breakline k = S i → k = Fin.castSucc i)
          (fun hlast ↦ by
            rw [caseTwoTuple_breakline_last] at hlast
            exact False.elim (hij (hStd.injective_breaklines hlast).symm))
          (fun r hr ↦ by
            rw [caseTwoTuple_breakline_castSucc] at hr
            exact congrArg Fin.castSucc (hStd.injective_breaklines hr))
          (π (Fin.castSucc i)) hB.symm
      have ho := congrArg (fun E ↦ E.orientations (Fin.castSucc i)) hπ
      rw [EffectiveTuple.perm_orientations, hπi, caseTwoTuple_orientations_castSucc,
        caseTwoTuple_orientations_castSucc] at ho
      exact ho.symm
  have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hσ_eq hj_eq)
  subst hp_eq
  exact Prod.ext (perm_injective_of_isMinimalWidth hMin (caseTwoTuple hStd hJ p₁)
    (effectiveTupleResponse_caseTwoTuple hStd hJ p₁) hEq) rfl

/-- Decomposition of `realizationSet (n + 1) f` in Case (ii) into pairwise disjoint
`effectiveFiber`s indexed by `\Sigma_{n + 1} \times \mathrm{caseTwoIndexSet}`. -/
theorem realizationSet_case_two_eq_iUnion (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hJm : ∃ m ∈ breaklineNormalSet S,
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty) :
    realizationSet (n + 1) f =
      ⋃ p : Equiv.Perm (Fin (n + 1)) × caseTwoIndexSet S Δ a,
        effectiveFiber ((caseTwoTuple hStd hJ p.2).perm p.1) := by
  have hMin := (minimalRep_case_two hStd hJ hJm).1
  rw [realizationSet_eq_iUnion_effectiveTuple O hMin]
  ext W
  simp only [mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨E, hE, hW⟩
    obtain ⟨p, π, rfl⟩ := caseTwo_exists_perm hStd hJ hMin E hE
    exact ⟨(π, p), hW⟩
  · rintro ⟨⟨π, p⟩, hW⟩
    exact ⟨(caseTwoTuple hStd hJ p).perm π,
      by rw [effectiveTupleResponse_perm, effectiveTupleResponse_caseTwoTuple], hW⟩

/-- Remark 3.5(ii) (line 708): if `J = \emptyset` and some `\mathfrak{m} \in \mathcal{N}` has
`J(\mathfrak{m}) \neq \emptyset`, then the set of networks `\mathbb{W} \in
\mathcal{W}^{d_0, n + 1, 1}` realizing `f` forms an `(n + 1)`-dimensional `C^\infty` embedded
submanifold of `\mathcal{W}^{d_0, n + 1, 1}`. -/
theorem isEmbeddedSubmanifold_minimalRealizations_case_two (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hJm : ∃ m ∈ breaklineNormalSet S,
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ (n + 1)) ∞ (n + 1)
      (realizationSet (n + 1) f) := by
  let _ : Finite (caseTwoIndexSet S Δ a) := finite_caseTwoIndexSet S Δ a
  have hMin := (minimalRep_case_two hStd hJ hJm).1
  rw [realizationSet_case_two_eq_iUnion hStd hJ hJm]
  refine isEmbeddedSubmanifold_iUnion_of_isClosed_pairwiseDisjoint
    (by rw [finrank_paramSpace]; omega)
    (fun p ↦ isClosed_effectiveFiber _)
    (fun p₁ p₂ hne ↦ disjoint_effectiveFiber
      (fun hEq ↦ hne (caseTwo_perm_injective hStd hJ hMin hEq)))
    (fun p ↦ isEmbeddedSubmanifold_effectiveFiber _)

/-- Cardinality of `caseTwoIndexSet S Δ a` as the finite sum
`\sum_{\mathfrak{m} \in \mathcal{N} : J(\mathfrak{m}) \neq \emptyset}
|\{(\sigma, j) \in J(\mathfrak{m}) \times \mathbb{I}(\mathfrak{m}) : \sigma_j = 1\}|`
(line 709). -/
theorem natCard_caseTwoIndexSet_eq_sum (S : Fin n → Breakline d₀)
    (Δ : Fin n → ℝ) (a : InputSpace d₀) :
    Nat.card (caseTwoIndexSet S Δ a) =
      ∑ᶠ m ∈ {m ∈ breaklineNormalSet S |
          (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty},
        Nat.card {p : (Fin n → ℝ) × Fin n |
          p.1 ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a m ∧
          p.2 ∈ normalIndices (fun j ↦ (S j).1) m ∧
          p.1 p.2 = 1} := by
  classical
  let M : Set (InputSpace d₀) :=
    {m ∈ breaklineNormalSet S | (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty}
  let fiber : InputSpace d₀ → Set ((Fin n → ℝ) × Fin n) := fun m ↦
    {p : (Fin n → ℝ) × Fin n |
      p.1 ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a m ∧
      p.2 ∈ normalIndices (fun j ↦ (S j).1) m ∧
      p.1 p.2 = 1}
  have hN_fin : (breaklineNormalSet S).Finite := by
    rw [show breaklineNormalSet S = Set.range (fun j : Fin n ↦ (S j).1) from by
      ext m; simp [mem_breaklineNormalSet_iff]]
    exact Set.finite_range _
  have hM_fin : M.Finite := hN_fin.subset fun _ hm ↦ hm.1
  let _ : Fintype M := hM_fin.fintype
  have hsub : ∀ m : M, fiber m.1 ⊆ caseTwoIndexSet S Δ a := fun m p hp ↦
    mem_caseTwoIndexSet_iff.mpr <|
      ⟨by have h1 := hp.1; rw [← mem_normalIndices_iff.mp hp.2.1] at h1; exact h1, hp.2.2⟩
  let _ : Finite (caseTwoIndexSet S Δ a) := finite_caseTwoIndexSet S Δ a
  let _ : ∀ m : M, Finite ↥(fiber m.1) := fun m ↦
    Finite.of_injective (fun p : ↥(fiber m.1) ↦ (⟨p.1, hsub m p.2⟩ : caseTwoIndexSet S Δ a))
      fun ⟨p₁, _⟩ ⟨p₂, _⟩ hEq ↦ by
        simp only [Subtype.mk.injEq] at hEq
        exact Subtype.ext hEq
  let e : caseTwoIndexSet S Δ a ≃ Σ m : M, ↥(fiber m.1) :=
    { toFun p :=
        ⟨⟨(S p.1.2).1, ⟨mem_breaklineNormalSet_iff.mpr ⟨p.1.2, rfl⟩,
          ⟨p.1.1, (mem_caseTwoIndexSet_iff.mp p.2).1⟩⟩⟩,
         ⟨p.1, (mem_caseTwoIndexSet_iff.mp p.2).1, mem_normalIndices_iff.mpr rfl,
           (mem_caseTwoIndexSet_iff.mp p.2).2⟩⟩
      invFun q := ⟨q.2.1, mem_caseTwoIndexSet_iff.mpr
        ⟨by rw [mem_normalIndices_iff.mp q.2.2.2.1]; exact q.2.2.1, q.2.2.2.2⟩⟩
      left_inv p := by ext <;> rfl
      right_inv q := by
        rcases q with ⟨⟨m, hm⟩, ⟨p, hp1, hm_eq, hp2⟩⟩
        have hm_val : (S p.2).1 = m := mem_normalIndices_iff.mp hm_eq
        subst hm_val
        rfl }
  have hsum_M : (∑ m : M, Nat.card ↥(fiber m.1)) =
      ∑ m ∈ hM_fin.toFinset, Nat.card ↥(fiber m) := by
    rw [← Finset.sum_coe_sort hM_fin.toFinset (fun m ↦ Nat.card ↥(fiber m))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset hM_fin).symm)
      _ _ fun _ ↦ rfl
  rw [Nat.card_congr e, Nat.card_sigma, finsum_mem_eq_finite_toFinset_sum _ hM_fin, hsum_M]

/-- Remark 3.5(ii) (lines 708–711): connected-component count of `realizationSet (n + 1) f`
in terms of `caseTwoIndexSet`. -/
theorem natCard_connectedComponents_minimalRealizations_case_two
    (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hJm : ∃ m ∈ breaklineNormalSet S,
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty) :
    Nat.card (ConnectedComponents ↥(realizationSet (n + 1) f)) =
      Nat.factorial (n + 1) * Nat.card (caseTwoIndexSet S Δ a) := by
  let _ : Finite (caseTwoIndexSet S Δ a) := finite_caseTwoIndexSet S Δ a
  have hMin := (minimalRep_case_two hStd hJ hJm).1
  rw [realizationSet_case_two_eq_iUnion hStd hJ hJm,
    natCard_connectedComponents_iUnion_of_isClosed_pairwiseDisjoint
      (fun p ↦ isClosed_effectiveFiber _)
      (fun p₁ p₂ hne ↦ disjoint_effectiveFiber
        (fun hEq ↦ hne (caseTwo_perm_injective hStd hJ hMin hEq)))
      (fun p ↦ isConnected_effectiveFiber _),
    natCard_perm_prod]

/-- Remark 3.5(ii) (lines 708–711): connected-component count expanded as the sum over
`\mathfrak{m} \in \mathcal{N}` with `J(\mathfrak{m}) \neq \emptyset`. -/
theorem natCard_connectedComponents_minimalRealizations_case_two_eq_sum
    (hStd : IsStdRep O f S Δ a b)
    (hJ : zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅)
    (hJm : ∃ m ∈ breaklineNormalSet S,
      (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty) :
    Nat.card (ConnectedComponents ↥(realizationSet (n + 1) f)) =
      Nat.factorial (n + 1) *
        ∑ᶠ m ∈ {m ∈ breaklineNormalSet S |
            (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty},
          Nat.card {p : (Fin n → ℝ) × Fin n |
            p.1 ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a m ∧
            p.2 ∈ normalIndices (fun j ↦ (S j).1) m ∧
            p.1 p.2 = 1} := by
  rw [natCard_connectedComponents_minimalRealizations_case_two hStd hJ hJm,
    natCard_caseTwoIndexSet_eq_sum]

end CaseTwo

/-! ### Remark 3.5(iii): Case `∀ m ∈ \mathcal{N}, J(m) = \emptyset` (pure and mixed regimes) -/

section CaseThree

variable {d₀ n : ℕ} {O : OrientationCone d₀} {f : InputSpace d₀ → ℝ}
  {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀} {b : ℝ}

/-- If `J(\mathfrak{m}, \mathfrak{m}') = \emptyset` for all `\mathfrak{m}, \mathfrak{m}' \in
\mathcal{N}`, then `J(\mathfrak{m}) = \emptyset` for every `\mathfrak{m} \in \mathcal{N}`. -/
theorem singleNormalOrientations_empty_of_pairNormalOrientations_empty
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    (hJmm' : ∀ m ∈ breaklineNormalSet S, ∀ m' ∈ breaklineNormalSet S,
      pairNormalOrientations (fun j ↦ (S j).1) Δ a m m' = ∅) :
    ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅ := by
  intro m hm
  ext σ
  simp only [mem_singleNormalOrientations_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hσ hspan
  have hsub : ({m} : Set (InputSpace d₀)) ⊆ {m, m} := by simp
  have hmem : σ ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a m m :=
    mem_pairNormalOrientations_iff.mpr ⟨hσ, Submodule.span_mono hsub hspan⟩
  rw [hJmm' m hm m hm] at hmem
  exact hmem

/-- When `J(\mathfrak{m}, \mathfrak{m}') = \emptyset` for all `\mathfrak{m}, \mathfrak{m}' \in
\mathcal{N}`, `caseThreeSecondIndexSet` is empty. -/
theorem caseThreeSecondIndexSet_eq_empty_of_pairNormalOrientations_empty
    {S : Fin n → Breakline d₀} {Δ : Fin n → ℝ} {a : InputSpace d₀}
    (hJmm' : ∀ m ∈ breaklineNormalSet S, ∀ m' ∈ breaklineNormalSet S,
      pairNormalOrientations (fun j ↦ (S j).1) Δ a m m' = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop) :
    caseThreeSecondIndexSet S Δ a ltN = ∅ := by
  ext p
  simp only [mem_caseThreeSecondIndexSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hp, _⟩
  rw [hJmm' (S p.2.1).1 (mem_breaklineNormalSet_iff.mpr ⟨p.2.1, rfl⟩)
    (S p.2.2).1 (mem_breaklineNormalSet_iff.mpr ⟨p.2.2, rfl⟩)] at hp
  exact Set.notMem_empty _ hp

/-- Connected `(n + 3)`-dimensional `r`-fiber
`\bigcup_{r \in \mathbb{R}} \mathrm{effectiveFiber}(\pi \cdot \mathrm{caseThreeFirstTuple}(\sigma,
r))` associated with `(π, σ) ∈ \Sigma_{n + 2} × {\pm 1}^n`. -/
noncomputable def caseThreeFirstAffineFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}) :
    Set (ParamSpace d₀ (n + 2)) :=
  ⋃ r : ℝ, effectiveFiber ((caseThreeFirstTuple hStd hJm (p.2, r)).perm p.1)

@[simp]
theorem mem_caseThreeFirstAffineFiber_iff (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    {p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}}
    {W : ParamSpace d₀ (n + 2)} :
    W ∈ caseThreeFirstAffineFiber hStd hJm p ↔
      ∃ r : ℝ, W ∈ effectiveFiber ((caseThreeFirstTuple hStd hJm (p.2, r)).perm p.1) :=
  mem_iUnion

private lemma caseThreeFirstAffineFiber_eq_affinePairFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}) :
    let aσ := flippedSlope (fun j ↦ (S j).1) Δ a p.2.1
    let haσ := flippedSlope_ne_zero_of_singleNormalOrientations_empty hStd hJm p.2.2
    let dσ := O.orient aσ * ‖aσ‖
    have hdσ : dσ ≠ 0 := mul_ne_zero
      (by rcases O.orient_eq_one_or_neg_one haσ with h | h <;> [rw [h]; rw [h]] <;> norm_num)
      (norm_ne_zero_iff.mpr haσ)
    caseThreeFirstAffineFiber hStd hJm p =
      affinePairFiber (fun i ↦ (S i).1) hStd.normals_mem (fun i ↦ (S i).2) Δ p.2.1
        hStd.kinks_ne_zero (isOrientationVec_iff.mp p.2.2)
        (O.posNormal aσ) (O.posNormal_mem_unitSphere haσ) dσ hdσ
        (flippedBias (fun j ↦ (S j).2) Δ b p.2.1) p.1 := by
  intro aσ haσ dσ hdσ
  have hTuple : ∀ r : ℝ,
      (caseThreeFirstTuple hStd hJm (p.2, r)).perm p.1 =
        affinePairEffectiveTuple (fun i ↦ (S i).1) hStd.normals_mem (fun i ↦ (S i).2) Δ p.2.1
          hStd.kinks_ne_zero (isOrientationVec_iff.mp p.2.2)
          (O.posNormal aσ) (O.posNormal_mem_unitSphere haσ) dσ hdσ
          (flippedBias (fun j ↦ (S j).2) Δ b p.2.1) p.1 r := fun r ↦ by
    refine EffectiveTuple.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      (funext fun j ↦ ?_) (funext fun j ↦ ?_) ?_
    · rw [EffectiveTuple.perm_normals, affinePairEffectiveTuple_normals]
      refine Fin.addCases (m := n) (n := 2) (motive := fun k ↦
        (caseThreeFirstTuple hStd hJm (p.2, r)).normals k =
          Fin.addCases (fun i ↦ (S i).1) (fun _ ↦ O.posNormal aσ) k)
        (fun i ↦ by rw [caseThreeFirstTuple_normals_castAdd, Fin.addCases_left])
        (fun l ↦ by rw [caseThreeFirstTuple_normals_natAdd, Fin.addCases_right]) (p.1 j)
    · rw [EffectiveTuple.perm_offsets, affinePairEffectiveTuple_offsets]
      refine Fin.addCases (m := n) (n := 2) (motive := fun k ↦
        (caseThreeFirstTuple hStd hJm (p.2, r)).offsets k =
          Fin.addCases (fun i ↦ (S i).2) (fun _ ↦ r) k)
        (fun i ↦ by rw [caseThreeFirstTuple_offsets_castAdd, Fin.addCases_left])
        (fun l ↦ by rw [caseThreeFirstTuple_offsets_natAdd, Fin.addCases_right]) (p.1 j)
    · rw [EffectiveTuple.perm_kinks, affinePairEffectiveTuple_kinks]
      refine Fin.addCases (m := n) (n := 2) (motive := fun k ↦
        (caseThreeFirstTuple hStd hJm (p.2, r)).kinks k =
          Fin.addCases Δ ![dσ, -dσ] k)
        (fun i ↦ by rw [caseThreeFirstTuple_kinks_castAdd, Fin.addCases_left])
        (fun l ↦ by
          by_cases hl : l = 0
          · subst hl; rw [caseThreeFirstTuple_kinks_natAdd_zero, Fin.addCases_right]; rfl
          · have hl1 : l = 1 := Fin.eq_one_of_ne_zero l hl
            subst hl1; rw [caseThreeFirstTuple_kinks_natAdd_one, Fin.addCases_right]; rfl)
        (p.1 j)
    · rw [EffectiveTuple.perm_orientations, affinePairEffectiveTuple_orientations]
      refine Fin.addCases (m := n) (n := 2) (motive := fun k ↦
        (caseThreeFirstTuple hStd hJm (p.2, r)).orientations k =
          Fin.addCases p.2.1 ![1, -1] k)
        (fun i ↦ by rw [caseThreeFirstTuple_orientations_castAdd, Fin.addCases_left])
        (fun l ↦ by
          by_cases hl : l = 0
          · subst hl; rw [caseThreeFirstTuple_orientations_natAdd_zero, Fin.addCases_right]; rfl
          · have hl1 : l = 1 := Fin.eq_one_of_ne_zero l hl
            subst hl1; rw [caseThreeFirstTuple_orientations_natAdd_one, Fin.addCases_right]; rfl)
        (p.1 j)
    · rw [EffectiveTuple.perm_outBias, caseThreeFirstTuple_outBias,
        affinePairEffectiveTuple_outBias]
      exact add_comm _ _
  ext W
  simp only [mem_caseThreeFirstAffineFiber_iff, mem_affinePairFiber_iff, hTuple]

/-- Each fiber `caseThreeFirstAffineFiber hStd hJm p` is an `(n + 3)`-dimensional `C^\infty`
embedded submanifold of `\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem isEmbeddedSubmanifold_caseThreeFirstAffineFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ (n + 2)) ∞ (n + 3)
      (caseThreeFirstAffineFiber hStd hJm p) := by
  rw [caseThreeFirstAffineFiber_eq_affinePairFiber]
  exact isEmbeddedSubmanifold_affinePairFiber

/-- Each fiber `caseThreeFirstAffineFiber hStd hJm p` is closed in `\mathcal{W}^{d_0, n + 2, 1}`.
-/
theorem isClosed_caseThreeFirstAffineFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}) :
    IsClosed (caseThreeFirstAffineFiber hStd hJm p) := by
  rw [caseThreeFirstAffineFiber_eq_affinePairFiber]
  exact isClosed_affinePairFiber

/-- Each fiber `caseThreeFirstAffineFiber hStd hJm p` is connected. -/
theorem isConnected_caseThreeFirstAffineFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}) :
    IsConnected (caseThreeFirstAffineFiber hStd hJm p) := by
  rw [caseThreeFirstAffineFiber_eq_affinePairFiber]
  exact isConnected_affinePairFiber

/-- Distinct `(π, σ)` pairs produce disjoint `caseThreeFirstAffineFiber`s. -/
theorem pairwise_disjoint_caseThreeFirstAffineFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    Pairwise (Disjoint on caseThreeFirstAffineFiber hStd hJm) := by
  have hMin := isMinimalWidth_succ_succ_of_singleNormalOrientations_empty hStd hJm
  intro p₁ p₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro W hW₁ hW₂
  obtain ⟨r₁, hr₁⟩ := (mem_caseThreeFirstAffineFiber_iff hStd hJm).mp hW₁
  obtain ⟨r₂, hr₂⟩ := (mem_caseThreeFirstAffineFiber_iff hStd hJm).mp hW₂
  have hEq : (caseThreeFirstTuple hStd hJm (p₁.2, r₁)).perm p₁.1 =
      (caseThreeFirstTuple hStd hJm (p₂.2, r₂)).perm p₂.1 := by
    by_contra hTupleNe
    exact (disjoint_effectiveFiber hTupleNe).notMem_of_mem_left hr₁ hr₂
  have hπ : caseThreeFirstTuple hStd hJm (p₂.2, r₂) =
      (caseThreeFirstTuple hStd hJm (p₁.2, r₁)).perm (p₁.1 * p₂.1.symm) := by
    rw [← EffectiveTuple.perm_perm, hEq, EffectiveTuple.perm_symm]
  have hsr := caseThreeFirstTuple_perm_inj hStd hJm hπ
  have hσ_eq : p₁.2 = p₂.2 := congrArg Prod.fst hsr
  have hr_eq : r₁ = r₂ := congrArg Prod.snd hsr
  have hπ_eq : p₁.1 = p₂.1 := by
    have hEq' : (caseThreeFirstTuple hStd hJm (p₁.2, r₁)).perm p₁.1 =
        (caseThreeFirstTuple hStd hJm (p₁.2, r₁)).perm p₂.1 := by
      rw [← hσ_eq, ← hr_eq] at hEq
      exact hEq
    exact perm_injective_of_isMinimalWidth hMin (caseThreeFirstTuple hStd hJm (p₁.2, r₁))
      (effectiveTupleResponse_caseThreeFirstTuple hStd hJm (p₁.2, r₁)) hEq'
  exact hne (Prod.ext hπ_eq hσ_eq)

/-- First `(n + 3)`-dimensional manifold component `M₁` in Case (iii) (lines 712–715):
`\bigcup_{(\pi, \sigma) \in \Sigma_{n + 2} \times \{\pm 1\}^n}
\mathrm{caseThreeFirstAffineFiber}(\pi, \sigma)`. -/
noncomputable def caseThreeFirstManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    Set (ParamSpace d₀ (n + 2)) :=
  ⋃ p : Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ},
    caseThreeFirstAffineFiber hStd hJm p

/-- Second `(n + 2)`-dimensional manifold component `M₂` in Case (iii) (lines 714–718):
`\bigcup_{(\pi, p) \in \Sigma_{n + 2} \times \mathrm{caseThreeSecondIndexSet}}
\mathrm{effectiveFiber}(\pi \cdot \mathrm{caseThreeSecondTuple}(p))`. -/
noncomputable def caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop) :
    Set (ParamSpace d₀ (n + 2)) :=
  ⋃ p : Equiv.Perm (Fin (n + 2)) × caseThreeSecondIndexSet S Δ a ltN,
    effectiveFiber ((caseThreeSecondTuple hStd hJm ltN p.2).perm p.1)

private lemma caseThreeSecond_perm_injective (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Function.Injective (fun p : Equiv.Perm (Fin (n + 2)) × caseThreeSecondIndexSet S Δ a ltN ↦
      (caseThreeSecondTuple hStd hJm ltN p.2).perm p.1) := by
  rintro ⟨π₁, p₁⟩ ⟨π₂, p₂⟩ hEq
  dsimp only at hEq
  have hMin := isMinimalWidth_succ_succ_of_singleNormalOrientations_empty hStd hJm
  have hπ : caseThreeSecondTuple hStd hJm ltN p₂ =
      (caseThreeSecondTuple hStd hJm ltN p₁).perm (π₁ * π₂.symm) := by
    rw [← EffectiveTuple.perm_perm, hEq, EffectiveTuple.perm_symm]
  have hp_eq := caseThreeSecondTuple_perm_inj hStd hJm ltN hπ
  subst hp_eq
  exact Prod.ext (perm_injective_of_isMinimalWidth hMin (caseThreeSecondTuple hStd hJm ltN p₁)
    (effectiveTupleResponse_caseThreeSecondTuple hStd hJm ltN p₁) hEq) rfl

private lemma pairwise_disjoint_caseThreeSecondFiber (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Pairwise (Disjoint on fun p : Equiv.Perm (Fin (n + 2)) × caseThreeSecondIndexSet S Δ a ltN ↦
      effectiveFiber ((caseThreeSecondTuple hStd hJm ltN p.2).perm p.1)) :=
  fun _ _ hne ↦ disjoint_effectiveFiber
    (fun hEq ↦ hne (caseThreeSecond_perm_injective hStd hJm ltN hEq))

/-- When `J(\mathfrak{m}) = \emptyset` for all `\mathfrak{m} \in \mathcal{N}`,
`realizationSet (n + 2) f` splits as `caseThreeFirstManifold ∪ caseThreeSecondManifold`. -/
theorem minimalRealizations_case_three_mixed_decomp (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    realizationSet (n + 2) f =
      caseThreeFirstManifold hStd hJm ∪ caseThreeSecondManifold hStd hJm ltN := by
  have hMin := isMinimalWidth_succ_succ_of_singleNormalOrientations_empty hStd hJm
  rw [realizationSet_eq_iUnion_effectiveTuple O hMin]
  ext W
  simp only [mem_union, caseThreeFirstManifold, caseThreeSecondManifold, mem_iUnion,
    mem_caseThreeFirstAffineFiber_iff, Subtype.exists]
  constructor
  · rintro ⟨E, hE, hW⟩
    rcases caseThree_exists_perm hStd hJm ltN hMin E hE with ⟨⟨σ, r⟩, π, rfl⟩ | ⟨p, π, rfl⟩
    · exact Or.inl ⟨(π, σ), r, hW⟩
    · exact Or.inr ⟨(π, p), hW⟩
  · rintro (⟨⟨π, σ⟩, r, hW⟩ | ⟨⟨π, p⟩, hW⟩)
    · exact ⟨(caseThreeFirstTuple hStd hJm (σ, r)).perm π,
        by rw [effectiveTupleResponse_perm, effectiveTupleResponse_caseThreeFirstTuple], hW⟩
    · exact ⟨(caseThreeSecondTuple hStd hJm ltN p).perm π,
        by rw [effectiveTupleResponse_perm, effectiveTupleResponse_caseThreeSecondTuple], hW⟩

/-- In the pure Case (iii) regime (`∀ m m' ∈ \mathcal{N}, J(m, m') = \emptyset`),
`realizationSet (n + 2) f` equals `caseThreeFirstManifold`. -/
theorem realizationSet_case_three_pure_eq (hStd : IsStdRep O f S Δ a b)
    (hJmm' : ∀ m ∈ breaklineNormalSet S, ∀ m' ∈ breaklineNormalSet S,
      pairNormalOrientations (fun j ↦ (S j).1) Δ a m m' = ∅) :
    realizationSet (n + 2) f =
      caseThreeFirstManifold hStd
        (singleNormalOrientations_empty_of_pairNormalOrientations_empty hJmm') := by
  obtain ⟨ltN, hltN⟩ := exists_strictTotalOrder_breaklineNormalSet S
  have hJm := singleNormalOrientations_empty_of_pairNormalOrientations_empty hJmm'
  rw [minimalRealizations_case_three_mixed_decomp hStd hJm ltN]
  have hEmpty : caseThreeSecondManifold hStd hJm ltN = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro W hW
    simp only [caseThreeSecondManifold, mem_iUnion] at hW
    obtain ⟨⟨_, p⟩, _⟩ := hW
    exact Set.eq_empty_iff_forall_notMem.mp
      (caseThreeSecondIndexSet_eq_empty_of_pairNormalOrientations_empty hJmm' ltN) _ p.2
  rw [hEmpty, union_empty]

/-- The `(n + 3)`-dimensional manifold `caseThreeFirstManifold` is closed in
`\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem isClosed_caseThreeFirstManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    IsClosed (caseThreeFirstManifold hStd hJm) := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  rw [show caseThreeFirstManifold hStd hJm =
      ⋃ p ∈ (Set.univ : Set (Equiv.Perm (Fin (n + 2)) ×
          {σ : Fin n → ℝ // IsOrientationVec σ})),
        caseThreeFirstAffineFiber hStd hJm p from by simp [caseThreeFirstManifold]]
  exact (Set.finite_univ :
      (Set.univ : Set (Equiv.Perm (Fin (n + 2)) ×
        {σ : Fin n → ℝ // IsOrientationVec σ})).Finite).isClosed_biUnion
    fun p _ ↦ isClosed_caseThreeFirstAffineFiber hStd hJm p

/-- The `(n + 2)`-dimensional manifold `caseThreeSecondManifold` is closed in
`\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem isClosed_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop) :
    IsClosed (caseThreeSecondManifold hStd hJm ltN) := by
  let _ : Finite (caseThreeSecondIndexSet S Δ a ltN) := finite_caseThreeSecondIndexSet S Δ a ltN
  rw [show caseThreeSecondManifold hStd hJm ltN =
      ⋃ p ∈ (Set.univ : Set (Equiv.Perm (Fin (n + 2)) × caseThreeSecondIndexSet S Δ a ltN)),
        effectiveFiber ((caseThreeSecondTuple hStd hJm ltN p.2).perm p.1) from by
    simp [caseThreeSecondManifold]]
  exact (Set.finite_univ :
      (Set.univ : Set (Equiv.Perm (Fin (n + 2)) ×
        caseThreeSecondIndexSet S Δ a ltN)).Finite).isClosed_biUnion
    fun _ _ ↦ isClosed_effectiveFiber _

/-- The two manifold components `caseThreeFirstManifold` and `caseThreeSecondManifold` in
Remark 3.5(iii) are disjoint. -/
theorem disjoint_caseThreeFirstManifold_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Disjoint (caseThreeFirstManifold hStd hJm) (caseThreeSecondManifold hStd hJm ltN) := by
  rw [Set.disjoint_left]
  intro W hW₁ hW₂
  simp only [caseThreeFirstManifold, mem_iUnion, mem_caseThreeFirstAffineFiber_iff] at hW₁
  simp only [caseThreeSecondManifold, mem_iUnion] at hW₂
  obtain ⟨⟨π₁, σ⟩, r, hr⟩ := hW₁
  obtain ⟨⟨π₂, p⟩, hp⟩ := hW₂
  have hne := caseThreeFirstTuple_perm_ne_caseThreeSecondTuple_perm hStd hJm ltN (σ, r) p π₁ π₂
  exact (disjoint_effectiveFiber hne).notMem_of_mem_left hr hp

/-- The two closed disjoint manifold components `caseThreeFirstManifold` and
`caseThreeSecondManifold` are separated by disjoint open neighborhoods in
`\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem separatedNhds_caseThreeFirstManifold_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    SeparatedNhds (caseThreeFirstManifold hStd hJm)
      (caseThreeSecondManifold hStd hJm ltN) :=
  normal_separation (isClosed_caseThreeFirstManifold hStd hJm)
    (isClosed_caseThreeSecondManifold hStd hJm ltN)
    (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN)

/-- `caseThreeFirstManifold` is clopen inside the subspace `realizationSet (n + 2) f`. -/
theorem isClopen_preimage_caseThreeFirstManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    IsClopen ((Subtype.val : ↥(realizationSet (n + 2) f) → ParamSpace d₀ (n + 2)) ⁻¹'
      caseThreeFirstManifold hStd hJm) := by
  let U : Bool → Set ↥(realizationSet (n + 2) f) := fun b ↦
    Subtype.val ⁻¹' (if b then caseThreeFirstManifold hStd hJm
      else caseThreeSecondManifold hStd hJm ltN)
  refine TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover (U := U) ?_ ?_ ?_ true
  · intro b; cases b
    · exact (isClosed_caseThreeSecondManifold hStd hJm ltN).preimage continuous_subtype_val
    · exact (isClosed_caseThreeFirstManifold hStd hJm).preimage continuous_subtype_val
  · intro b₁ b₂ hne
    rw [Function.onFun]
    cases b₁ <;> cases b₂
    · exact False.elim (hne rfl)
    · exact (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN).symm.preimage _
    · exact (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN).preimage _
    · exact False.elim (hne rfl)
  · ext ⟨W, hW⟩
    rw [minimalRealizations_case_three_mixed_decomp hStd hJm ltN] at hW
    simp only [U, mem_iUnion, mem_preimage, mem_univ, iff_true]
    rcases hW with h₁ | h₂
    · exact ⟨true, h₁⟩
    · exact ⟨false, h₂⟩

/-- `caseThreeSecondManifold` is clopen inside the subspace `realizationSet (n + 2) f`. -/
theorem isClopen_preimage_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    IsClopen ((Subtype.val : ↥(realizationSet (n + 2) f) → ParamSpace d₀ (n + 2)) ⁻¹'
      caseThreeSecondManifold hStd hJm ltN) := by
  let U : Bool → Set ↥(realizationSet (n + 2) f) := fun b ↦
    Subtype.val ⁻¹' (if b then caseThreeFirstManifold hStd hJm
      else caseThreeSecondManifold hStd hJm ltN)
  refine TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover (U := U) ?_ ?_ ?_ false
  · intro b; cases b
    · exact (isClosed_caseThreeSecondManifold hStd hJm ltN).preimage continuous_subtype_val
    · exact (isClosed_caseThreeFirstManifold hStd hJm).preimage continuous_subtype_val
  · intro b₁ b₂ hne
    rw [Function.onFun]
    cases b₁ <;> cases b₂
    · exact False.elim (hne rfl)
    · exact (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN).symm.preimage _
    · exact (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN).preimage _
    · exact False.elim (hne rfl)
  · ext ⟨W, hW⟩
    rw [minimalRealizations_case_three_mixed_decomp hStd hJm ltN] at hW
    simp only [U, mem_iUnion, mem_preimage, mem_univ, iff_true]
    rcases hW with h₁ | h₂
    · exact ⟨true, h₁⟩
    · exact ⟨false, h₂⟩

/-- Remark 3.5(iii) (lines 714–715): the first manifold component `caseThreeFirstManifold` is an
`(n + 3)`-dimensional `C^\infty` embedded submanifold of `\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem isEmbeddedSubmanifold_caseThreeFirstManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ (n + 2)) ∞ (n + 3)
      (caseThreeFirstManifold hStd hJm) := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  refine isEmbeddedSubmanifold_iUnion_of_isClosed_pairwiseDisjoint
    (by rw [finrank_paramSpace]; omega)
    (isClosed_caseThreeFirstAffineFiber hStd hJm)
    (pairwise_disjoint_caseThreeFirstAffineFiber hStd hJm)
    (isEmbeddedSubmanifold_caseThreeFirstAffineFiber hStd hJm)

/-- Remark 3.5(iii) (lines 714–715): the second manifold component `caseThreeSecondManifold` is an
`(n + 2)`-dimensional `C^\infty` embedded submanifold of `\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem isEmbeddedSubmanifold_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ (n + 2)) ∞ (n + 2)
      (caseThreeSecondManifold hStd hJm ltN) := by
  let _ : Finite (caseThreeSecondIndexSet S Δ a ltN) := finite_caseThreeSecondIndexSet S Δ a ltN
  refine isEmbeddedSubmanifold_iUnion_of_isClosed_pairwiseDisjoint
    (by rw [finrank_paramSpace]; omega)
    (fun p ↦ isClosed_effectiveFiber _)
    (pairwise_disjoint_caseThreeSecondFiber hStd hJm ltN)
    (fun p ↦ isEmbeddedSubmanifold_effectiveFiber _)

/-- Remark 3.5(iii), pure case (lines 712–713): if `J(\mathfrak{m}, \mathfrak{m}') = \emptyset`
for every `\mathfrak{m}, \mathfrak{m}' \in \mathcal{N}`, then the set of networks
`\mathbb{W} \in \mathcal{W}^{d_0, n + 2, 1}` realizing `f` forms an `(n + 3)`-dimensional
`C^\infty` embedded submanifold of `\mathcal{W}^{d_0, n + 2, 1}`. -/
theorem isEmbeddedSubmanifold_minimalRealizations_case_three_pure (hStd : IsStdRep O f S Δ a b)
    (hJmm' : ∀ m ∈ breaklineNormalSet S, ∀ m' ∈ breaklineNormalSet S,
      pairNormalOrientations (fun j ↦ (S j).1) Δ a m m' = ∅) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ParamSpace d₀ (n + 2)) ∞ (n + 3)
      (realizationSet (n + 2) f) := by
  rw [realizationSet_case_three_pure_eq hStd hJmm']
  exact isEmbeddedSubmanifold_caseThreeFirstManifold hStd
    (singleNormalOrientations_empty_of_pairNormalOrientations_empty hJmm')

/-- Connected-component count of `caseThreeFirstManifold`: `(n + 2)! \cdot 2^n` (lines 712–715).
-/
theorem natCard_connectedComponents_caseThreeFirstManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    Nat.card (ConnectedComponents ↥(caseThreeFirstManifold hStd hJm)) =
      Nat.factorial (n + 2) * 2 ^ n := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  rw [caseThreeFirstManifold,
    natCard_connectedComponents_iUnion_of_isClosed_pairwiseDisjoint
      (isClosed_caseThreeFirstAffineFiber hStd hJm)
      (pairwise_disjoint_caseThreeFirstAffineFiber hStd hJm)
      (isConnected_caseThreeFirstAffineFiber hStd hJm),
    natCard_perm_prod, natCard_orientationVec]

/-- Remark 3.5(iii), pure case (lines 712–713): if `J(\mathfrak{m}, \mathfrak{m}') = \emptyset`
for every `\mathfrak{m}, \mathfrak{m}' \in \mathcal{N}`, then `realizationSet (n + 2) f` has
`(n + 2)! \cdot 2^n` connected components. -/
theorem natCard_connectedComponents_minimalRealizations_case_three_pure
    (hStd : IsStdRep O f S Δ a b)
    (hJmm' : ∀ m ∈ breaklineNormalSet S, ∀ m' ∈ breaklineNormalSet S,
      pairNormalOrientations (fun j ↦ (S j).1) Δ a m m' = ∅) :
    Nat.card (ConnectedComponents ↥(realizationSet (n + 2) f)) =
      Nat.factorial (n + 2) * 2 ^ n := by
  rw [realizationSet_case_three_pure_eq hStd hJmm']
  exact natCard_connectedComponents_caseThreeFirstManifold hStd
    (singleNormalOrientations_empty_of_pairNormalOrientations_empty hJmm')

/-- Connected-component count of `caseThreeSecondManifold` in terms of `caseThreeSecondIndexSet`.
-/
theorem natCard_connectedComponents_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Nat.card (ConnectedComponents ↥(caseThreeSecondManifold hStd hJm ltN)) =
      Nat.factorial (n + 2) * Nat.card (caseThreeSecondIndexSet S Δ a ltN) := by
  let _ : Finite (caseThreeSecondIndexSet S Δ a ltN) := finite_caseThreeSecondIndexSet S Δ a ltN
  rw [caseThreeSecondManifold,
    natCard_connectedComponents_iUnion_of_isClosed_pairwiseDisjoint
      (fun p ↦ isClosed_effectiveFiber _)
      (pairwise_disjoint_caseThreeSecondFiber hStd hJm ltN)
      (fun p ↦ isConnected_effectiveFiber _),
    natCard_perm_prod]

/-- Cardinality of `caseThreeSecondIndexSet S Δ a ltN` as the double sum
`\sum_{\mathfrak{m}, \mathfrak{m}' \in \mathcal{N} : J(\mathfrak{m}, \mathfrak{m}') \neq
\emptyset, \mathfrak{m} < \mathfrak{m}'} |\{(\sigma, j_1, j_2) \in J(\mathfrak{m},
\mathfrak{m}') \times \mathbb{I}(\mathfrak{m}) \times \mathbb{I}(\mathfrak{m}') :
\sigma_{j_1} = \sigma_{j_2} = 1\}|` (line 716). -/
theorem natCard_caseThreeSecondIndexSet_eq_sum (S : Fin n → Breakline d₀)
    (Δ : Fin n → ℝ) (a : InputSpace d₀)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop) :
    Nat.card (caseThreeSecondIndexSet S Δ a ltN) =
      ∑ᶠ (m : breaklineNormalSet S) (m' : breaklineNormalSet S)
        (_ : (pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1).Nonempty)
        (_ : ltN m m'),
        Nat.card {p : (Fin n → ℝ) × Fin n × Fin n |
          p.1 ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1 ∧
          p.2.1 ∈ normalIndices (fun j ↦ (S j).1) m.1 ∧
          p.2.2 ∈ normalIndices (fun j ↦ (S j).1) m'.1 ∧
          p.1 p.2.1 = 1 ∧ p.1 p.2.2 = 1} := by
  classical
  have hN_set_fin : (breaklineNormalSet S).Finite := by
    rw [show breaklineNormalSet S = Set.range (fun j : Fin n ↦ (S j).1) from by
      ext m; simp [mem_breaklineNormalSet_iff]]
    exact Set.finite_range _
  let _ : Finite (breaklineNormalSet S) := hN_set_fin
  let _ : Fintype (breaklineNormalSet S) := Fintype.ofFinite (breaklineNormalSet S)
  let fiber : breaklineNormalSet S × breaklineNormalSet S →
      Set ((Fin n → ℝ) × Fin n × Fin n) := fun mm' ↦
    {p : (Fin n → ℝ) × Fin n × Fin n |
      p.1 ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a mm'.1.1 mm'.2.1 ∧
      p.2.1 ∈ normalIndices (fun j ↦ (S j).1) mm'.1.1 ∧
      p.2.2 ∈ normalIndices (fun j ↦ (S j).1) mm'.2.1 ∧
      p.1 p.2.1 = 1 ∧ p.1 p.2.2 = 1}
  let J : Set (breaklineNormalSet S × breaklineNormalSet S) :=
    {mm' | (pairNormalOrientations (fun j ↦ (S j).1) Δ a mm'.1.1 mm'.2.1).Nonempty ∧
      ltN mm'.1 mm'.2}
  let _ : Finite J := Subtype.finite
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Finite (caseThreeSecondIndexSet S Δ a ltN) := finite_caseThreeSecondIndexSet S Δ a ltN
  have hsub : ∀ mm' : J, fiber mm'.1 ⊆ caseThreeSecondIndexSet S Δ a ltN := fun mm' p hp ↦
    mem_caseThreeSecondIndexSet_iff.mpr
      ⟨by rw [show (⟨(S p.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.1, rfl⟩⟩ :
              breaklineNormalSet S) = mm'.1.1 from Subtype.ext (mem_normalIndices_iff.mp hp.2.1),
            show (⟨(S p.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.2, rfl⟩⟩ :
              breaklineNormalSet S) = mm'.1.2 from Subtype.ext (mem_normalIndices_iff.mp hp.2.2.1)];
          exact mm'.2.2,
       by rw [mem_normalIndices_iff.mp hp.2.1, mem_normalIndices_iff.mp hp.2.2.1]; exact hp.1,
       hp.2.2.2.1, hp.2.2.2.2⟩
  let _ : ∀ mm' : J, Finite ↥(fiber mm'.1) := fun mm' ↦
    Finite.of_injective
      (fun p : ↥(fiber mm'.1) ↦ (⟨p.1, hsub mm' p.2⟩ : caseThreeSecondIndexSet S Δ a ltN))
      fun ⟨p₁, _⟩ ⟨p₂, _⟩ hEq ↦ by
        simp only [Subtype.mk.injEq] at hEq
        exact Subtype.ext hEq
  let e : caseThreeSecondIndexSet S Δ a ltN ≃ Σ mm' : J, ↥(fiber mm'.1) :=
    { toFun p :=
        let m : breaklineNormalSet S :=
          ⟨(S p.1.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.1.2.1, rfl⟩⟩
        let m' : breaklineNormalSet S :=
          ⟨(S p.1.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.1.2.2, rfl⟩⟩
        let hp := mem_caseThreeSecondIndexSet_iff.mp p.2
        ⟨⟨(m, m'), ⟨p.1.1, hp.2.1⟩, hp.1⟩,
          ⟨p.1, hp.2.1, mem_normalIndices_iff.mpr rfl, mem_normalIndices_iff.mpr rfl,
            hp.2.2.1, hp.2.2.2⟩⟩
      invFun q := ⟨q.2.1, hsub q.1 q.2.2⟩
      left_inv p := by ext <;> rfl
      right_inv q := by
        rcases q with ⟨⟨⟨m, m'⟩, hne, hlt⟩, ⟨p, hp1, hm_eq, hm'_eq, hp2, hp3⟩⟩
        have hm_val : (⟨(S p.2.1).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.1, rfl⟩⟩ :
            breaklineNormalSet S) = m := Subtype.ext (mem_normalIndices_iff.mp hm_eq)
        have hm'_val : (⟨(S p.2.2).1, mem_breaklineNormalSet_iff.mpr ⟨p.2.2, rfl⟩⟩ :
            breaklineNormalSet S) = m' := Subtype.ext (mem_normalIndices_iff.mp hm'_eq)
        subst hm_val; subst hm'_val
        rfl }
  have hJ_fin : J.Finite := Set.toFinite J
  have hsum_J : (∑ mm' : J, Nat.card ↥(fiber mm'.1)) =
      ∑ᶠ (mm' : breaklineNormalSet S × breaklineNormalSet S) (_ : mm' ∈ J),
        Nat.card ↥(fiber mm') := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hJ_fin,
      ← Finset.sum_coe_sort hJ_fin.toFinset (fun mm' ↦ Nat.card ↥(fiber mm'))]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset hJ_fin).symm)
      _ _ fun _ ↦ rfl
  rw [Nat.card_congr e, Nat.card_sigma, hsum_J]
  have hrhs :
      (∑ᶠ (m : breaklineNormalSet S) (m' : breaklineNormalSet S)
        (_ : (pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1).Nonempty)
        (_ : ltN m m'), Nat.card ↥(fiber (m, m'))) =
      ∑ᶠ (mm' : breaklineNormalSet S × breaklineNormalSet S) (_ : mm' ∈ J),
        Nat.card ↥(fiber mm') := by
    have hprod :
        (∑ᶠ (mm' : breaklineNormalSet S × breaklineNormalSet S) (_ : mm' ∈ J),
          Nat.card ↥(fiber mm')) =
        ∑ᶠ (m : breaklineNormalSet S) (m' : breaklineNormalSet S),
          if (pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1).Nonempty ∧ ltN m m'
          then Nat.card ↥(fiber (m, m')) else 0 := by
      rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      exact finsum_eq_if
    rw [hprod]
    refine finsum_congr fun m ↦ finsum_congr fun m' ↦ ?_
    by_cases h1 : (pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1).Nonempty <;>
      by_cases h2 : ltN m m'
    · simp [h1, h2, finsum_eq_dif]
    · simp [h1, h2, finsum_eq_dif]
    · simp [h1, h2, finsum_eq_dif]
    · simp [h1, h2, finsum_eq_dif]
  exact hrhs.symm

/-- Connected-component count of `caseThreeSecondManifold` expanded as the double sum in
line 716. -/
theorem natCard_connectedComponents_caseThreeSecondManifold_eq_sum
    (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Nat.card (ConnectedComponents ↥(caseThreeSecondManifold hStd hJm ltN)) =
      Nat.factorial (n + 2) *
        ∑ᶠ (m : breaklineNormalSet S) (m' : breaklineNormalSet S)
          (_ : (pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1).Nonempty)
          (_ : ltN m m'),
          Nat.card {p : (Fin n → ℝ) × Fin n × Fin n |
            p.1 ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a m.1 m'.1 ∧
            p.2.1 ∈ normalIndices (fun j ↦ (S j).1) m.1 ∧
            p.2.2 ∈ normalIndices (fun j ↦ (S j).1) m'.1 ∧
            p.1 p.2.1 = 1 ∧ p.1 p.2.2 = 1} := by
  rw [natCard_connectedComponents_caseThreeSecondManifold hStd hJm ltN,
    natCard_caseThreeSecondIndexSet_eq_sum]

/-- Total connected-component count of `realizationSet (n + 2) f` in Case (iii)
(lines 714–719). -/
theorem natCard_connectedComponents_minimalRealizations_case_three_mixed
    (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN] :
    Nat.card (ConnectedComponents ↥(realizationSet (n + 2) f)) =
      Nat.factorial (n + 2) * 2 ^ n +
        Nat.factorial (n + 2) * Nat.card (caseThreeSecondIndexSet S Δ a ltN) := by
  let _ : Finite {σ : Fin n → ℝ // IsOrientationVec σ} := finite_orientationVec n
  let _ : Finite (caseThreeSecondIndexSet S Δ a ltN) := finite_caseThreeSecondIndexSet S Δ a ltN
  let ι := (Equiv.Perm (Fin (n + 2)) × {σ : Fin n → ℝ // IsOrientationVec σ}) ⊕
    (Equiv.Perm (Fin (n + 2)) × caseThreeSecondIndexSet S Δ a ltN)
  let C : ι → Set (ParamSpace d₀ (n + 2)) := Sum.elim
    (caseThreeFirstAffineFiber hStd hJm)
    (fun p ↦ effectiveFiber ((caseThreeSecondTuple hStd hJm ltN p.2).perm p.1))
  have hUnion : realizationSet (n + 2) f = ⋃ i : ι, C i := by
    rw [minimalRealizations_case_three_mixed_decomp hStd hJm ltN]
    ext W
    simp only [mem_union, caseThreeFirstManifold, caseThreeSecondManifold, mem_iUnion]
    constructor
    · rintro (⟨p, hW⟩ | ⟨p, hW⟩)
      · exact ⟨Sum.inl p, hW⟩
      · exact ⟨Sum.inr p, hW⟩
    · rintro ⟨p | p, hW⟩
      · exact Or.inl ⟨p, hW⟩
      · exact Or.inr ⟨p, hW⟩
  have hclosed : ∀ i : ι, IsClosed (C i) := Sum.rec
    (isClosed_caseThreeFirstAffineFiber hStd hJm) (fun _ ↦ isClosed_effectiveFiber _)
  have hconn : ∀ i : ι, IsConnected (C i) := Sum.rec
    (isConnected_caseThreeFirstAffineFiber hStd hJm) (fun _ ↦ isConnected_effectiveFiber _)
  have hdisj : Pairwise (Disjoint on C) := by
    rintro (p₁ | p₁) (p₂ | p₂) hne
    · exact pairwise_disjoint_caseThreeFirstAffineFiber hStd hJm (fun h ↦ hne (congrArg Sum.inl h))
    · refine Set.disjoint_of_subset
        (fun W hW ↦ mem_iUnion.mpr ⟨p₁, hW⟩)
        (fun W hW ↦ mem_iUnion.mpr ⟨p₂, hW⟩)
        (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN)
    · refine Set.disjoint_of_subset
        (fun W hW ↦ mem_iUnion.mpr ⟨p₁, hW⟩)
        (fun W hW ↦ mem_iUnion.mpr ⟨p₂, hW⟩)
        (disjoint_caseThreeFirstManifold_caseThreeSecondManifold hStd hJm ltN).symm
    · exact pairwise_disjoint_caseThreeSecondFiber hStd hJm ltN (fun h ↦ hne (congrArg Sum.inr h))
  rw [hUnion, natCard_connectedComponents_iUnion_of_isClosed_pairwiseDisjoint hclosed hdisj hconn,
    Nat.card_sum, natCard_perm_prod, natCard_orientationVec, natCard_perm_prod]

/-- Nonemptiness of the `(n + 3)`-dimensional manifold component `caseThreeFirstManifold`. -/
theorem nonempty_caseThreeFirstManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅) :
    (caseThreeFirstManifold hStd hJm).Nonempty := by
  let σ₀ : {σ : Fin n → ℝ // IsOrientationVec σ} :=
    ⟨fun _ ↦ 1, isOrientationVec_iff.mpr fun _ ↦ Or.inl rfl⟩
  obtain ⟨W, hW⟩ := (isConnected_effectiveFiber (caseThreeFirstTuple hStd hJm (σ₀, 0))).nonempty
  exact ⟨W, mem_iUnion.mpr ⟨(1, σ₀), (mem_caseThreeFirstAffineFiber_iff hStd hJm).mpr
    ⟨0, by simpa [EffectiveTuple.perm_one] using hW⟩⟩⟩

private lemma flipSignAt_apply_eq_neg {n : ℕ} {τ : Fin n → ℝ}
    (hτ : IsOrientationVec τ) (j : Fin n) (hj : τ j = -1) :
    flipSignAt τ j j = 1 := by
  classical
  let d₀ := 1
  let v : InputSpace d₀ := WithLp.toLp 2 (fun _ ↦ 1)
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : InputSpace d₀ ↦ u 0) h0
    norm_num [v] at h1
  have hv0 : (if flipSignAt τ j j = -1 then v else 0) = 0 := by
    let nVec : Fin n → InputSpace d₀ := fun _ ↦ v
    let Δ' : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
    have hfl := flippedSlope_flipSignAt nVec Δ' 0 hτ j
    rw [flippedSlope_def, flippedSlope_def, zero_add, zero_add] at hfl
    have hsum1 : (∑ k : Fin n, if flipSignAt τ j k = -1 then Δ' k • nVec k else 0) =
        if flipSignAt τ j j = -1 then v else 0 := by
      rw [Finset.sum_eq_single j]
      · simp [Δ', nVec]
      · intro k _ hk; simp [Δ', hk]
      · intro hk; exact False.elim (hk (Finset.mem_univ j))
    have hsum2 : (∑ k : Fin n, if τ k = -1 then Δ' k • nVec k else 0) =
        if τ j = -1 then v else 0 := by
      rw [Finset.sum_eq_single j]
      · simp [Δ', nVec]
      · intro k _ hk; simp [Δ', hk]
      · intro hk; exact False.elim (hk (Finset.mem_univ j))
    rw [hsum1, hsum2] at hfl
    simpa [hj, Δ', nVec] using hfl
  rcases (isOrientationVec_iff.mp (isOrientationVec_flipSignAt hτ j)) j with h1 | hm1
  · exact h1
  · exfalso
    rw [(Ne.ite_eq_left_iff hv).mpr hm1] at hv0
    exact hv hv0

private lemma flipSignAt_apply_ne {n : ℕ} {τ : Fin n → ℝ}
    (hτ : IsOrientationVec τ) {j k : Fin n} (hne : k ≠ j) :
    flipSignAt τ j k = τ k := by
  classical
  let d₀ := 1
  let v : InputSpace d₀ := WithLp.toLp 2 (fun _ ↦ 1)
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : InputSpace d₀ ↦ u 0) h0
    norm_num [v] at h1
  let nVec : Fin n → InputSpace d₀ := fun _ ↦ v
  let Δ' : Fin n → ℝ := fun i ↦ if i = k then 1 else 0
  have hfl := flippedSlope_flipSignAt nVec Δ' 0 hτ j
  rw [flippedSlope_def, flippedSlope_def, zero_add, zero_add] at hfl
  have hsum1 : (∑ i : Fin n, if flipSignAt τ j i = -1 then Δ' i • nVec i else 0) =
      if flipSignAt τ j k = -1 then v else 0 := by
    rw [Finset.sum_eq_single k]
    · simp [Δ', nVec]
    · intro i _ hi; simp [Δ', hi]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hsum2 : (∑ i : Fin n, if τ i = -1 then Δ' i • nVec i else 0) =
      if τ k = -1 then v else 0 := by
    rw [Finset.sum_eq_single k]
    · simp [Δ', nVec]
    · intro i _ hi; simp [Δ', hi]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hsum1, hsum2] at hfl
  have hfl' : (if flipSignAt τ j k = -1 then v else 0) = if τ k = -1 then v else 0 := by
    simpa [Δ', nVec, hne.symm] using hfl
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  rcases (isOrientationVec_iff.mp hτ) k with hk1 | hkm1 <;>
    rcases (isOrientationVec_iff.mp (isOrientationVec_flipSignAt hτ j)) k with h1 | hm1
  · rw [hk1, h1]
  · rw [(Ne.ite_eq_left_iff hv).mpr hm1,
      (Ne.ite_eq_right_iff hv).mpr fun h ↦ h1ne (hk1.symm.trans h)] at hfl'
    exact False.elim (hv hfl')
  · rw [(Ne.ite_eq_right_iff hv).mpr fun h ↦ h1ne (h1.symm.trans h),
      (Ne.ite_eq_left_iff hv).mpr hkm1] at hfl'
    exact False.elim (hv hfl'.symm)
  · rw [hkm1, hm1]

/-- Nonemptiness of the `(n + 2)`-dimensional manifold component `caseThreeSecondManifold` in the
mixed Case (iii) regime (`\exists \mathfrak{m}, \mathfrak{m}' \in \mathcal{N},
J(\mathfrak{m}, \mathfrak{m}') \neq \emptyset`). -/
theorem nonempty_caseThreeSecondManifold (hStd : IsStdRep O f S Δ a b)
    (hJm : ∀ m ∈ breaklineNormalSet S, singleNormalOrientations (fun j ↦ (S j).1) Δ a m = ∅)
    (ltN : breaklineNormalSet S → breaklineNormalSet S → Prop)
    [IsStrictTotalOrder (breaklineNormalSet S) ltN]
    (hJmm'_ne : ∃ m ∈ breaklineNormalSet S, ∃ m' ∈ breaklineNormalSet S,
      (pairNormalOrientations (fun j ↦ (S j).1) Δ a m m').Nonempty) :
    (caseThreeSecondManifold hStd hJm ltN).Nonempty := by
  obtain ⟨m, hm, m', hm', σ, hσ⟩ := hJmm'_ne
  have hm_ne : m ≠ m' := fun hEq ↦ by
    subst hEq
    have hσ' := mem_pairNormalOrientations_iff.mp hσ
    have hsub : ({m, m} : Set (InputSpace d₀)) ⊆ {m} := by simp
    have h1 : σ ∈ singleNormalOrientations (fun j ↦ (S j).1) Δ a m :=
      mem_singleNormalOrientations_iff.mpr ⟨hσ'.1, Submodule.span_mono hsub hσ'.2⟩
    rw [hJm m hm] at h1
    exact Set.notMem_empty _ h1
  have build_of_lt : ∀ (u v : breaklineNormalSet S), ltN u v →
      (pairNormalOrientations (fun j ↦ (S j).1) Δ a u.1 v.1).Nonempty →
      (caseThreeSecondIndexSet S Δ a ltN).Nonempty := fun u v huv ⟨τ, hτ⟩ ↦ by
    obtain ⟨j₁, hj₁⟩ := mem_breaklineNormalSet_iff.mp u.2
    obtain ⟨j₂, hj₂⟩ := mem_breaklineNormalSet_iff.mp v.2
    have hne_j : j₁ ≠ j₂ := fun hEq ↦ by
      have hSub : u = v := Subtype.ext (hj₁.symm.trans (by rw [hEq]; exact hj₂))
      rw [hSub] at huv
      exact irrefl_of ltN v huv
    have hτ_vec := (mem_pairNormalOrientations_iff.mp hτ).1
    let τ₁ := if τ j₁ = 1 then τ else flipSignAt τ j₁
    have hτ₁_mem : τ₁ ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a u.1 v.1 := by
      dsimp only [τ₁]; split_ifs
      · exact hτ
      · exact flipSignAt_mem_pairNormalOrientations_left hτ (mem_normalIndices_iff.mpr hj₁)
    have hτ₁_vec := (mem_pairNormalOrientations_iff.mp hτ₁_mem).1
    have hτ₁_j1 : τ₁ j₁ = 1 := by
      dsimp only [τ₁]; split_ifs with h1
      · exact h1
      · have hm1 : τ j₁ = -1 := ((isOrientationVec_iff.mp hτ_vec) j₁).resolve_left h1
        exact flipSignAt_apply_eq_neg hτ_vec j₁ hm1
    let τ₂ := if τ₁ j₂ = 1 then τ₁ else flipSignAt τ₁ j₂
    have hτ₂_mem : τ₂ ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a u.1 v.1 := by
      dsimp only [τ₂]; split_ifs
      · exact hτ₁_mem
      · exact flipSignAt_mem_pairNormalOrientations_right hτ₁_mem (mem_normalIndices_iff.mpr hj₂)
    have hτ₂_j1 : τ₂ j₁ = 1 := by
      dsimp only [τ₂]; split_ifs
      · exact hτ₁_j1
      · rw [flipSignAt_apply_ne hτ₁_vec hne_j, hτ₁_j1]
    have hτ₂_j2 : τ₂ j₂ = 1 := by
      dsimp only [τ₂]; split_ifs with h2
      · exact h2
      · have hm1 : τ₁ j₂ = -1 := ((isOrientationVec_iff.mp hτ₁_vec) j₂).resolve_left h2
        exact flipSignAt_apply_eq_neg hτ₁_vec j₂ hm1
    refine ⟨(τ₂, j₁, j₂), mem_caseThreeSecondIndexSet_iff.mpr ?_⟩
    have hu_eq : (⟨(S j₁).1, mem_breaklineNormalSet_iff.mpr ⟨j₁, rfl⟩⟩ :
        breaklineNormalSet S) = u := Subtype.ext hj₁
    have hv_eq : (⟨(S j₂).1, mem_breaklineNormalSet_iff.mpr ⟨j₂, rfl⟩⟩ :
        breaklineNormalSet S) = v := Subtype.ext hj₂
    rw [hu_eq, hv_eq, hj₁, hj₂]
    exact ⟨huv, hτ₂_mem, hτ₂_j1, hτ₂_j2⟩
  have hne_idx : (caseThreeSecondIndexSet S Δ a ltN).Nonempty := by
    let u : breaklineNormalSet S := ⟨m, hm⟩
    let v : breaklineNormalSet S := ⟨m', hm'⟩
    rcases trichotomous_of ltN u v with hlt | heq | hgt
    · exact build_of_lt u v hlt ⟨σ, hσ⟩
    · exact False.elim (hm_ne (congrArg Subtype.val heq))
    · have hσ' : σ ∈ pairNormalOrientations (fun j ↦ (S j).1) Δ a v.1 u.1 := by
        rw [mem_pairNormalOrientations_iff, Set.pair_comm]
        exact mem_pairNormalOrientations_iff.mp hσ
      exact build_of_lt v u hgt ⟨σ, hσ'⟩
  obtain ⟨p, hp⟩ := hne_idx
  obtain ⟨W, hW⟩ :=
    (isConnected_effectiveFiber (caseThreeSecondTuple hStd hJm ltN ⟨p, hp⟩)).nonempty
  exact ⟨W, mem_iUnion.mpr ⟨(1, ⟨p, hp⟩), by simpa [EffectiveTuple.perm_one] using hW⟩⟩

end CaseThree

end Papers.arxiv_2108_05643
