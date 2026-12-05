/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mattioli, Adam Sawicki, "On the
   universality and membership problems for quantum gates", arXiv:2110.04210,
   https://arxiv.org/abs/2110.04210, DOI: https://doi.org/10.1063/5.0106615. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Compact
public import PaperLib.Analysis.Matrix.FrobeniusCommutator
public import PaperLib.Geometry.Lie.CompactLieAlgebra

import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Lie Algebra Generation, Centralizers, and Commutator Prerequisites (`arXiv:2110.04210`)

Formalization of Section 2 (``, L88–143) and Appendices 5.1–5.2 of *On the
universality and membership problems for quantum gates* by Lorenzo Mattioli and Adam Sawicki
(`Paper.tex`). The centralizer projector `P_X`, algebraic
universality and membership criteria (``–``), and
`u(Fin 2)` sharpness witnesses live in `Papers.arxiv_2110_04210.LieAlgebraProjector`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2110_04210`:

- `genSubspace_recurrence`, `generatedSubalgebra_characterizations`,
  `exists_genSubspace_eq_lieSpan`, `map_lieSpan`, `centralizer_eq_setOf`, `mem_centralizer_iff`,
  `centralizer_lieSpan`, `adCommutant_lieSpan`.
- `center_le_killingCompl_and_le_radical`, `hasCentralRadical_iff`, `reductive_decomposition`,
  `bilinForm_assoc_bracket_iff_lieInvariant`,
  `isCompact_iff_hasCentralRadical_and_killingForm_nonpos`,
  `isCompact_iff_exists_compact_lieGroup`, `isCompact_iff_exists_definite_symm_assoc_bilinForm`,
  `compact_algebra_equiv`, `compact_algebra_three_way_equiv`, `isCompact_subalgebra`,
  `subalgebra_reductive_decomposition`, `compact_group_lieAlgebra_iff`,
  `orthogonal_inf_orthogonal_of_isCompl`, `isCompl_orthogonal_iff_inf_orthogonal_top_eq_bot`,
  `orthogonal_derivedSeries_inf_orthogonal_centralizer`, `compact_centralizer_decomposition`.
- `clm_commute_iff_forall_exp`, `clm_bracket_eq_zero_iff_forall_exp`,
  `end_commute_iff_forall_endExp`, `end_bracket_eq_zero_iff_forall_endExp`,
  `adCommutant_eq_endCentralizer_exp`, `unitary_frobenius_commutator_le`,
  `unitary_commutator_eq_one_of_commutator_commutator_eq_one`,
  `subgroup_frobenius_commutator_le_sInf`, `subgroup_exists_min_center_dist_and_commutator_le`,
  `subgroup_commutator_eq_one_of_commutator_commutator_eq_one_of_mem_centerBall`,
  `u_fin_two_structure_witness`.

## Source correspondence

- ``, `` (L92–122):
  `genSubspace_recurrence`, `generatedSubalgebra_characterizations`,
  `exists_genSubspace_eq_lieSpan`, `map_lieSpan`.
- ``, `` (L124–143):
  `centralizer_eq_setOf`, `mem_centralizer_iff`, `centralizer_lieSpan`, `adCommutant_lieSpan`.
- ``, ``, `` (L1168–1207):
  `center_le_killingCompl_and_le_radical`, `hasCentralRadical_iff`, `reductive_decomposition`.
- `` (1) ↔ (2) ↔ (3), ``,
  ``, `` (L1211–1258):
  `bilinForm_assoc_bracket_iff_lieInvariant`,
  `isCompact_iff_hasCentralRadical_and_killingForm_nonpos`,
  `isCompact_iff_exists_compact_lieGroup`,
  `isCompact_iff_exists_definite_symm_assoc_bilinForm`, `compact_algebra_equiv`,
  `compact_algebra_three_way_equiv`, `isCompact_subalgebra`, `subalgebra_reductive_decomposition`,
  `compact_group_lieAlgebra_iff`.
- ``, ``, ``,
  `` (L1263–1367): `orthogonal_inf_orthogonal_of_isCompl`,
  `isCompl_orthogonal_iff_inf_orthogonal_top_eq_bot`,
  `orthogonal_derivedSeries_inf_orthogonal_centralizer`, `compact_centralizer_decomposition`.
- ``, `` (L1375–1432): `clm_commute_iff_forall_exp`,
  `clm_bracket_eq_zero_iff_forall_exp`, `end_commute_iff_forall_endExp`,
  `end_bracket_eq_zero_iff_forall_endExp`, `adCommutant_eq_endCentralizer_exp`.
- ``, `` (L1438–1565): `unitary_frobenius_commutator_le`,
  `unitary_commutator_eq_one_of_commutator_commutator_eq_one`,
  `subgroup_frobenius_commutator_le_sInf`, `subgroup_exists_min_center_dist_and_commutator_le`,
  `subgroup_commutator_eq_one_of_commutator_commutator_eq_one_of_mem_centerBall`.

## Formalization Notes

- ``, `` (L1263–1289): restore `[FiniteDimensional ℝ V]`.
- ``, ``, ``,
  ``, ``, ``: explicit
  finite-dim / char-zero.
- `` bullet 3 and `` (L1219, L1253): allow positive- or
  negative-definite forms.
- `` (L1468–1565): general `sInf` bound; minimum attainment under `[Finite]`.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2110_04210

/-! ### Section 2: Lie Algebra Generation and Centralizers -/

section GenerationAndCentralizers

variable (R k : Type*) [CommRing R] [LieRing k] [LieAlgebra R k] (X : Set k)

/-- `W_0 = \mathrm{Span}_R(X)` and `W_{i+1} = W_i + [W_i, W_i]`. -/
theorem genSubspace_recurrence :
    LieSubalgebra.genSubspace R k X 0 = Submodule.span R X ∧
      ∀ i : ℕ, LieSubalgebra.genSubspace R k X (i + 1) =
        LieSubalgebra.genSubspace R k X i ⊔ Submodule.span R
          {⁅x, y⁆ | (x ∈ LieSubalgebra.genSubspace R k X i)
            (y ∈ LieSubalgebra.genSubspace R k X i)} :=
  ⟨LieSubalgebra.genSubspace_zero R k X, LieSubalgebra.genSubspace_succ R k X⟩

/-- Equivalence of the minimal-subalgebra and iterative-supremum characterizations of
`\langle X \rangle`. -/
theorem generatedSubalgebra_characterizations :
    (∀ g : LieSubalgebra R k, X ⊆ g ↔ LieSubalgebra.lieSpan R k X ≤ g) ∧
      ⨆ i : ℕ, LieSubalgebra.genSubspace R k X i = (LieSubalgebra.lieSpan R k X).toSubmodule :=
  ⟨fun _ ↦ LieSubalgebra.lieSpan_le.symm, LieSubalgebra.iSup_genSubspace_eq_lieSpan⟩

/-- Finite stabilization of `genSubspace R k X` when `k` is Noetherian over `R`. -/
theorem exists_genSubspace_eq_lieSpan [IsNoetherian R k] :
    ∃ n : ℕ, ∀ i ≥ n,
      LieSubalgebra.genSubspace R k X i = (LieSubalgebra.lieSpan R k X).toSubmodule :=
  LieSubalgebra.exists_genSubspace_eq_lieSpan

variable {R k X}

/-- Lie algebra homomorphisms satisfy `f(\langle X \rangle) = \langle f(X) \rangle`. -/
theorem map_lieSpan {k' : Type*} [LieRing k'] [LieAlgebra R k'] (f : k →ₗ⁅R⁆ k') (X : Set k) :
    (LieSubalgebra.lieSpan R k X).map f = LieSubalgebra.lieSpan R k' (f '' X) :=
  LieSubalgebra.map_lieSpan f

/-- Carrier characterization of the centralizer `C_g(X)` of `X` in `g`. -/
theorem centralizer_eq_setOf (g : LieSubalgebra R k) (X : Set k) :
    (LieAlgebra.centralizer g X : Set k) = {x : k | x ∈ g ∧ ∀ y ∈ X, ⁅x, y⁆ = 0} :=
  LieAlgebra.centralizer_def g X

/-- Membership characterization of the centralizer `C_g(X)`. -/
theorem mem_centralizer_iff (g : LieSubalgebra R k) (X : Set k) {x : k} :
    x ∈ LieAlgebra.centralizer g X ↔ x ∈ g ∧ ∀ y ∈ X, ⁅x, y⁆ = 0 :=
  LieAlgebra.mem_centralizer_iff g X

/-- The centralizer in `g` of `\langle X \rangle` equals `C_g(X)`. -/
theorem centralizer_lieSpan (g : LieSubalgebra R k) (X : Set k) :
    LieAlgebra.centralizer g (LieSubalgebra.lieSpan R k X : Set k) = LieAlgebra.centralizer g X :=
  LieAlgebra.centralizer_lieSpan g X

/-- The adjoint commutant of `\mathrm{ad}_{\langle X \rangle}` equals
`C_{\mathrm{gl}(k)}(\mathrm{ad}_X)`. -/
theorem adCommutant_lieSpan (X : Set k) :
    LieAlgebra.adCommutant R k (LieSubalgebra.lieSpan R k X : Set k) =
      LieAlgebra.adCommutant R k X := LieAlgebra.adCommutant_lieSpan X

end GenerationAndCentralizers

/-! ### Appendix 5.1: Prerequisites for Lie Algebras -/

section AppendixLieAlgebras

/-- For finite-free `g` over a char-zero integral domain,
`C_g(g) \le g^{\perp_\kappa} \le \mathrm{Rad}(g)`. -/
theorem center_le_killingCompl_and_le_radical {K g : Type*} [CommRing K] [CharZero K]
    [IsDomain K] [LieRing g] [LieAlgebra K g] [IsNoetherian K g] [Module.Free K g] :
    LieAlgebra.center K g ≤ LieIdeal.killingCompl K g ⊤ ∧
      LieIdeal.killingCompl K g ⊤ ≤ LieAlgebra.radical K g :=
  ⟨LieIdeal.center_le_killingCompl_top K g, LieIdeal.killingCompl_top_le_radical K g⟩

/-- `g` is reductive (`LieAlgebra.HasCentralRadical R g`) iff `Rad(g) = C_g(g)`. -/
theorem hasCentralRadical_iff (R g : Type*) [CommRing R] [LieRing g] [LieAlgebra R g] :
    LieAlgebra.HasCentralRadical R g ↔ LieAlgebra.radical R g = LieAlgebra.center R g :=
  LieAlgebra.hasCentralRadical_iff R g

/-- Every finite-dim reductive Lie algebra over a char-zero field splits as `C_g(g) \oplus g'`
with `g'` semisimple. -/
theorem reductive_decomposition {K g : Type*} [Field K] [CharZero K] [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] [LieAlgebra.HasCentralRadical K g] :
    IsCompl (LieAlgebra.center K g) (LieAlgebra.derivedSeries K g 1) ∧
      LieAlgebra.IsSemisimple K (LieAlgebra.derivedSeries K g 1) :=
  ⟨TauCeti.isCompl_center_derivedSeries K g, inferInstance⟩

/-- `B([x, y], z) = B(x, [y, z])` for all `x, y, z` iff `B` is `ad`-invariant. -/
theorem bilinForm_assoc_bracket_iff_lieInvariant {R g : Type*} [CommRing R] [LieRing g]
    [LieAlgebra R g] (B : LinearMap.BilinForm R g) :
    (∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) ↔ B.lieInvariant g :=
  ⟨fun h x y z ↦ by rw [← lie_skew x y, map_neg, LinearMap.neg_apply, h y x z],
    fun h x y z ↦ by rw [← lie_skew x y, map_neg, LinearMap.neg_apply, h y x z, neg_neg]⟩

/-- Finite-dim `g` is compact iff it is reductive and its Killing form is negative semidefinite. -/
theorem isCompact_iff_hasCentralRadical_and_killingForm_nonpos {g : Type*} [LieRing g]
    [LieAlgebra ℝ g] [FiniteDimensional ℝ g] :
    LieAlgebra.IsCompact g ↔
      LieAlgebra.HasCentralRadical ℝ g ∧ ∀ x : g, killingForm ℝ g x x ≤ 0 :=
  LieAlgebra.isCompact_iff_hasCentralRadical_and_killingForm_nonpos

/-- Finite-dim `g` is compact iff it admits a definite symmetric `ad`-invariant bilinear form. -/
theorem isCompact_iff_exists_definite_symm_assoc_bilinForm {g : Type*} [LieRing g]
    [LieAlgebra ℝ g] [FiniteDimensional ℝ g] :
    LieAlgebra.IsCompact g ↔
      ∃ B : LinearMap.BilinForm ℝ g,
        B.IsSymm ∧ (B.toQuadraticMap.PosDef ∨ (-B).toQuadraticMap.PosDef) ∧
          ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨B, hs, hp, hi⟩ := hc.exists_posDef_lieInvariant
    exact ⟨B, hs, Or.inl hp, (bilinForm_assoc_bracket_iff_lieInvariant B).mpr hi⟩
  · rintro ⟨B, hs, hp | hn, ha⟩
    · exact ⟨inferInstance, B, hs, hp, (bilinForm_assoc_bracket_iff_lieInvariant B).mp ha⟩
    · refine ⟨inferInstance, -B, hs.neg, hn, fun x y z ↦ ?_⟩
      have hi := (bilinForm_assoc_bracket_iff_lieInvariant B).mp ha x y z
      change -B ⁅x, y⁆ z = -(-B y ⁅x, z⁆); rw [hi, neg_neg]

/-- `` bullet 2: a real Lie algebra `g` is compact iff there exists a compact
finite-dimensional smooth real Lie group whose Lie algebra is isomorphic to `g`. -/
theorem isCompact_iff_exists_compact_lieGroup {g : Type*} [LieRing g] [LieAlgebra ℝ g] :
    LieAlgebra.IsCompact g ↔
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
        (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace H G) (_ : Group G)
        (_ : LieGroup I ∞ G) (_ : CompactSpace G),
        Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ g) :=
  LieGroup.isCompact_iff_exists_compact_lieGroup

/-- Equivalence between reductivity with negative semidefinite Killing form and existence of a
definite symmetric `ad`-invariant bilinear form on finite-dimensional real `g`. -/
theorem compact_algebra_equiv {g : Type*} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] :
    (LieAlgebra.HasCentralRadical ℝ g ∧ ∀ x : g, killingForm ℝ g x x ≤ 0) ↔
      ∃ B : LinearMap.BilinForm ℝ g,
        B.IsSymm ∧ (B.toQuadraticMap.PosDef ∨ (-B).toQuadraticMap.PosDef) ∧
          (∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧ B.lieInvariant g := by
  rw [← isCompact_iff_hasCentralRadical_and_killingForm_nonpos,
    isCompact_iff_exists_definite_symm_assoc_bilinForm]
  exact ⟨fun ⟨B, hs, hd, ha⟩ ↦ ⟨B, hs, hd, ha, (bilinForm_assoc_bracket_iff_lieInvariant B).mp ha⟩,
    fun ⟨B, hs, hd, ha, _⟩ ↦ ⟨B, hs, hd, ha⟩⟩

/-- Full three-way equivalence (`(1) ↔ (2) ↔ (3)`) of `` on a
finite-dimensional real Lie algebra `g`: (1) reductivity with negative semidefinite Killing form,
(2) realization as the Lie algebra of a compact smooth real Lie group, and (3) existence of a
definite symmetric associative (`ad`-invariant) bilinear form. -/
theorem compact_algebra_three_way_equiv {g : Type*} [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] :
    let cond1 : Prop := LieAlgebra.HasCentralRadical ℝ g ∧ ∀ x : g, killingForm ℝ g x x ≤ 0
    let cond2 : Prop :=
      ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
        (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
        (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace H G) (_ : Group G)
        (_ : LieGroup I ∞ G) (_ : CompactSpace G),
        Nonempty (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ g)
    let cond3 : Prop :=
      ∃ B : LinearMap.BilinForm ℝ g,
        B.IsSymm ∧ (B.toQuadraticMap.PosDef ∨ (-B).toQuadraticMap.PosDef) ∧
          ∀ x y z : g, B ⁅x, y⁆ z = B x ⁅y, z⁆
    (LieAlgebra.IsCompact g ↔ cond1) ∧
      (LieAlgebra.IsCompact g ↔ cond2) ∧
      (LieAlgebra.IsCompact g ↔ cond3) ∧
      (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧ (cond1 ↔ cond3) := by
  intro cond1 cond2 cond3
  have h1 : LieAlgebra.IsCompact g ↔ cond1 :=
    isCompact_iff_hasCentralRadical_and_killingForm_nonpos
  have h2 : LieAlgebra.IsCompact g ↔ cond2 := isCompact_iff_exists_compact_lieGroup
  have h3 : LieAlgebra.IsCompact g ↔ cond3 := isCompact_iff_exists_definite_symm_assoc_bilinForm
  exact ⟨h1, h2, h3, h1.symm.trans h2, h2.symm.trans h3, h1.symm.trans h3⟩

/-- Every Lie subalgebra `g` of a compact real Lie algebra `k` is compact. -/
theorem isCompact_subalgebra {k : Type*} [LieRing k] [LieAlgebra ℝ k] [LieAlgebra.IsCompact k]
    (g : LieSubalgebra ℝ k) : LieAlgebra.IsCompact g := inferInstance

/-- Every subalgebra `g` of compact `k` splits as `C_g(g) \oplus g'` with `g'` semisimple. -/
theorem subalgebra_reductive_decomposition {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [LieAlgebra.IsCompact k] (g : LieSubalgebra ℝ k) :
    IsCompl (LieAlgebra.center ℝ g) (LieAlgebra.derivedSeries ℝ g 1) ∧
      LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ g 1) := reductive_decomposition

/-- ``: for a finite-dimensional smooth real Lie group `G` whose group of
connected components is finite (`[Finite (ConnectedComponents G)]`), its Lie algebra
`LeftInvariantDerivation I G` is compact iff it admits a definite symmetric `Ad`-invariant bilinear
form. -/
theorem compact_group_lieAlgebra_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [Finite (ConnectedComponents G)] :
    LieAlgebra.IsCompact (LeftInvariantDerivation I G) ↔
      ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G),
        B.IsSymm ∧
        ((∀ x, x ≠ 0 → 0 < B x x) ∨ (∀ x, x ≠ 0 → B x x < 0)) ∧
        ∀ (g : G) (x y : LeftInvariantDerivation I G),
          B (TauCeti.Lie.Ad (I := I) g x) (TauCeti.Lie.Ad (I := I) g y) = B x y :=
  LieGroup.isCompact_lieAlgebra_iff_exists_definite_symm_Ad_invariant

/-- For symmetric `B` on finite-dim `V` with `V = V^\perp \oplus \bar{V}`,
`(\bar{V} \cap W^\perp)^\perp = V^\perp + W`. -/
theorem orthogonal_inf_orthogonal_of_isCompl {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    {Vbar : Subspace ℝ V} (hV : IsCompl (B.orthogonal ⊤) Vbar) (W : Subspace ℝ V) :
    B.orthogonal (Vbar ⊓ B.orthogonal W) = B.orthogonal ⊤ ⊔ W :=
  LinearMap.BilinForm.orthogonal_inf_orthogonal_of_isCompl hB hV W

/-- For semidefinite symmetric `B` on finite-dim `V`, `V = W \oplus W^\perp` iff
`V^\perp \cap W = 0`. -/
theorem isCompl_orthogonal_iff_inf_orthogonal_top_eq_bot {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hsemi : (∀ x : V, 0 ≤ B x x) ∨ (∀ x : V, B x x ≤ 0)) (W : Subspace ℝ V) :
    IsCompl W (B.orthogonal W) ↔ B.orthogonal ⊤ ⊓ W = ⊥ := by
  rw [← disjoint_iff]
  exact LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint_orthogonal_top hB hsemi W

/-- In finite-dim reductive `k` over char zero,
`(k' \cap C_k(X)^{\perp_\kappa})^{\perp_\kappa} = C_k(X)`. -/
theorem orthogonal_derivedSeries_inf_orthogonal_centralizer {K k : Type*} [Field K] [CharZero K]
    [LieRing k] [LieAlgebra K k] [FiniteDimensional K k] [LieAlgebra.HasCentralRadical K k]
    (X : Set k) :
    (killingForm K k).orthogonal ((LieAlgebra.derivedSeries K k 1).toSubmodule ⊓
        (killingForm K k).orthogonal
          (LieAlgebra.centralizer (⊤ : LieSubalgebra K k) X).toSubmodule) =
      (LieAlgebra.centralizer (⊤ : LieSubalgebra K k) X).toSubmodule :=
  LieAlgebra.orthogonal_derivedSeries_inf_orthogonal_centralizer X

/-- For compact `k` and `X \subseteq k`, `k = C_k(X) \oplus (k' \cap C_k(X)^{\perp_\kappa})`. -/
theorem compact_centralizer_decomposition {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [LieAlgebra.IsCompact k] (X : Set k) :
    IsCompl (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule
      ((LieAlgebra.derivedSeries ℝ k 1).toSubmodule ⊓ (killingForm ℝ k).orthogonal
        (LieAlgebra.centralizer (⊤ : LieSubalgebra ℝ k) X).toSubmodule) :=
  LieAlgebra.isCompl_centralizer_inf_orthogonal_derivedSeries k X

end AppendixLieAlgebras

/-! ### Appendix 5.2: Prerequisites for Lie Groups (Exponential and Unitary Commutators) -/

section AppendixLieGroups

/-- Bounded operators `A, B` on a real Banach space commute iff `A` commutes with `\exp(t B)`
for all `t`. -/
theorem clm_commute_iff_forall_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A B : V →L[ℝ] V) :
    Commute A B ↔ ∀ t : ℝ, Commute A (NormedSpace.exp (t • B)) :=
  ContinuousLinearMap.commute_iff_forall_commute_exp A B

section BracketForm

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Lie-bracket form of one-parameter exponential commutation on a real Banach space. -/
theorem clm_bracket_eq_zero_iff_forall_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A B : V →L[ℝ] V) :
    ⁅A, B⁆ = 0 ↔ ∀ t : ℝ, ⁅A, NormedSpace.exp (t • B)⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, sub_eq_zero]; exact clm_commute_iff_forall_exp A B

/-- Endomorphisms `A, B` of finite-dim `E` commute iff `A` commutes with `\exp(t B)` for all
`t`. -/
theorem end_commute_iff_forall_endExp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A B : Module.End ℝ E) :
    Commute A B ↔ ∀ t : ℝ, Commute A (LieAlgebra.endExp (t • B)) :=
  LieAlgebra.commute_iff_forall_commute_endExp A B

/-- Lie-bracket form of one-parameter exponential commutation on finite-dim `E`. -/
theorem end_bracket_eq_zero_iff_forall_endExp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (A B : Module.End ℝ E) :
    ⁅A, B⁆ = 0 ↔ ∀ t : ℝ, ⁅A, LieAlgebra.endExp (t • B)⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, sub_eq_zero]
  exact end_commute_iff_forall_endExp A B

end BracketForm

/-- `C_{\mathrm{gl}(k)}(\mathrm{ad}_W) = C_{\mathrm{gl}(k)}(e^{\mathrm{ad}_W})` on finite-dim
`k`. -/
theorem adCommutant_eq_endCentralizer_exp {k : Type*} [LieRing k] [LieAlgebra ℝ k]
    [FiniteDimensional ℝ k] (W : Submodule ℝ k) :
    LieAlgebra.adCommutant ℝ k (W : Set k) = LieAlgebra.endCentralizer ℝ k
      ((fun x : k ↦ LieAlgebra.endExp (LieAlgebra.ad ℝ k x)) '' (W : Set k)) :=
  LieAlgebra.adCommutant_eq_endCentralizer_exp W

section FrobeniusCommutators

open scoped Matrix.Norms.Frobenius

/-- Curtis–Reiner Frobenius commutator inequality `\|[A, B]_\bullet - 1\| \le \sqrt{2} \|A - 1\|
\|B - 1\|`. -/
theorem unitary_frobenius_commutator_le {N : Type*} [Fintype N] [DecidableEq N]
    (A B : Matrix.unitaryGroup N ℂ) :
    ‖((A * B * A⁻¹ * B⁻¹ : Matrix.unitaryGroup N ℂ) : Matrix N N ℂ) - 1‖ ≤
      Real.sqrt 2 * ‖(A : Matrix N N ℂ) - 1‖ * ‖(B : Matrix N N ℂ) - 1‖ :=
  Matrix.UnitaryGroup.frobenius_norm_commutator_sub_one_le A B

/-- Curtis–Reiner rigidity: `[A, [A, B]_\bullet]_\bullet = 1` and `\|B - 1\| < 2` force
`[A, B]_\bullet = 1`. -/
theorem unitary_commutator_eq_one_of_commutator_commutator_eq_one {N : Type*} [Fintype N]
    [DecidableEq N] {A B : Matrix.unitaryGroup N ℂ}
    (hcomm : A * (A * B * A⁻¹ * B⁻¹) * A⁻¹ * (A * B * A⁻¹ * B⁻¹)⁻¹ = 1)
    (hB : ‖(B : Matrix N N ℂ) - 1‖ < 2) : A * B * A⁻¹ * B⁻¹ = 1 :=
  Matrix.UnitaryGroup.commutator_eq_one_of_commutator_commutator_eq_one hcomm hB

/-- Central-distance Frobenius commutator bound for `K \le U(N)` via `sInf` distance to
`C_K(K)`. -/
theorem subgroup_frobenius_commutator_le_sInf {N : Type*} [Fintype N] [DecidableEq N]
    (K : Subgroup (Matrix.unitaryGroup N ℂ)) (g h : K) :
    ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ ≤ Real.sqrt 2 *
      sInf ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center K : Set K)) *
      sInf ((fun c : K ↦ ‖(h : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center K : Set K)) :=
  Matrix.UnitaryGroup.frobenius_norm_commutator_sub_one_le_sInf g h

private lemma exists_min_center_dist {N : Type*} [Fintype N] [DecidableEq N]
    (K : Subgroup (Matrix.unitaryGroup N ℂ)) [Finite (Subgroup.center K)] (g : K) :
    ∃ c₁ ∈ Subgroup.center K,
      (∀ c ∈ Subgroup.center K, ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ ≤
        ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ∧
      sInf ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center K : Set K)) = ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ := by
  classical
  let fs := (Set.toFinite (Subgroup.center K : Set K)).toFinset
  obtain ⟨c₁, hc₁m, hmin⟩ := fs.exists_min_image
    (fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ⟨1, by simp [fs]⟩
  have hc₁ : c₁ ∈ Subgroup.center K := by simpa [fs] using hc₁m
  have hle : ∀ c ∈ Subgroup.center K,
      ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ ≤ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖ :=
    fun c hc ↦ hmin c (by simpa [fs] using hc)
  exact ⟨c₁, hc₁, hle, le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _⟩ ⟨c₁, hc₁, rfl⟩)
    (le_csInf ⟨_, 1, Subgroup.one_mem _, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact hle c hc))⟩

/-- Minimum-attainment form of the central-shift commutator inequality when `C_K(K)` is finite. -/
theorem subgroup_exists_min_center_dist_and_commutator_le {N : Type*} [Fintype N] [DecidableEq N]
    (K : Subgroup (Matrix.unitaryGroup N ℂ)) [Finite (Subgroup.center K)] (g h : K) :
    ∃ c₁ ∈ Subgroup.center K, ∃ c₂ ∈ Subgroup.center K,
      (∀ c ∈ Subgroup.center K, ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ ≤
        ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ∧
      (∀ c ∈ Subgroup.center K, ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ ≤
        ‖(h : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ∧
      sInf ((fun c : K ↦ ‖(g : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center K : Set K)) = ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ ∧
      sInf ((fun c : K ↦ ‖(h : Matrix N N ℂ) - (c : Matrix N N ℂ)‖) ''
        (Subgroup.center K : Set K)) = ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ ∧
      ‖((g * h * g⁻¹ * h⁻¹ : K) : Matrix N N ℂ) - 1‖ ≤
        Real.sqrt 2 * ‖(g : Matrix N N ℂ) - (c₁ : Matrix N N ℂ)‖ *
          ‖(h : Matrix N N ℂ) - (c₂ : Matrix N N ℂ)‖ := by
  obtain ⟨c₁, hc₁, hmin₁, hs₁⟩ := exists_min_center_dist K g
  obtain ⟨c₂, hc₂, hmin₂, hs₂⟩ := exists_min_center_dist K h
  exact ⟨c₁, hc₁, c₂, hc₂, hmin₁, hmin₂, hs₁, hs₂,
    Matrix.UnitaryGroup.frobenius_norm_commutator_sub_one_le_of_mem_center g h hc₁ hc₂⟩

/-- Center-ball Curtis–Reiner rigidity: if `[h, [h, g]_\bullet]_\bullet = 1` and
`g \in \mathcal{B}_K`, then `[h, g]_\bullet = 1`. -/
theorem subgroup_commutator_eq_one_of_commutator_commutator_eq_one_of_mem_centerBall
    {N : Type*} [Fintype N] [DecidableEq N] {K : Subgroup (Matrix.unitaryGroup N ℂ)} {g h : K}
    (hcomm : h * (h * g * h⁻¹ * g⁻¹) * h⁻¹ * (h * g * h⁻¹ * g⁻¹)⁻¹ = 1)
    (hg : g ∈ Matrix.UnitaryGroup.centerBall K) : h * g * h⁻¹ * g⁻¹ = 1 := by
  have hcomm' : Commute h (h * g * h⁻¹ * g⁻¹) := by
    rw [Commute, SemiconjBy]
    calc h * (h * g * h⁻¹ * g⁻¹)
        = (h * (h * g * h⁻¹ * g⁻¹) * h⁻¹ * (h * g * h⁻¹ * g⁻¹)⁻¹) *
            ((h * g * h⁻¹ * g⁻¹) * h) := by group
      _ = (h * g * h⁻¹ * g⁻¹) * h := by rw [hcomm, one_mul]
  rw [(Matrix.UnitaryGroup.commute_of_commute_commutator_of_mem_centerBall hcomm' hg).eq]; group

end FrobeniusCommutators

end AppendixLieGroups

/-! ### Domain-Authentic Non-Vacuity Witness on `u (Fin 2)` -/

section NonVacuityWitness

open LieAlgebra.Unitary

/-- Witness for `u (Fin 2)`: compact, non-abelian, 1D center, nontrivial semisimple `[u, u]`. -/
theorem u_fin_two_structure_witness :
    LieAlgebra.IsCompact (u (Fin 2)) ∧ ¬IsLieAbelian (u (Fin 2)) ∧
      Module.finrank ℝ (LieAlgebra.center ℝ (u (Fin 2))) = 1 ∧
      Nontrivial (LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1) ∧
      LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ (u (Fin 2)) 1) :=
  ⟨inferInstance, not_isLieAbelian_u_fin_two, finrank_center_u_fin_two, inferInstance,
    reductive_decomposition.2⟩

end NonVacuityWitness

end Papers.arxiv_2110_04210
