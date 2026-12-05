module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer

import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Derived-Ideal Adjoint Restrictions and Coadjoint Orbit Dimensions

This module formalizes the coadjoint-orbit preliminaries of Hieu Ha Van, Vu Le Anh, and
Hoa Duong Quang, *Classification of a Class of Solvable Real Lie Algebras by using Techniques in
Matrix Theory* (`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), under standard Lean
axioms:

1. **Derived-ideal adjoint and dual restrictions**: `adDerivedOne`, `adDerivedTwo`, and
   `restrictDerivedOne` together with their evaluation, linearity, and vanishing APIs.
2. **Algebraic coadjoint orbit dimension and Kirillov matrix rank**: `coadjointOrbitDim` as
   $\dim_K (L / L_F)$, its identification with $\dim_K \mathrm{Im}(B_F)$ and the matrix rank
   of $(F([b_i, b_j]))$, parity, positivity, product additivity, and isomorphism invariance.
3. **Geometric Lie-group coadjoint orbit bridge**: `coadjointOrbit` and `coadjointOrbitGroupDim`
   on finite-dimensional smooth Hausdorff real Lie groups, together with the identity
   `coadjointOrbitGroupDim I G F = coadjointOrbitDim F`.

## Main declarations

- `Papers.arxiv_2108_08159.adDerivedOne`, `Papers.arxiv_2108_08159.adDerivedOne_def`,
  `Papers.arxiv_2108_08159.adDerivedOne_apply`,
  `Papers.arxiv_2108_08159.coe_adDerivedOne_apply`,
  `Papers.arxiv_2108_08159.adDerivedTwo`, `Papers.arxiv_2108_08159.adDerivedTwo_def`,
  `Papers.arxiv_2108_08159.adDerivedTwo_apply`,
  `Papers.arxiv_2108_08159.coe_adDerivedTwo_apply`.
- `Papers.arxiv_2108_08159.restrictDerivedOne`,
  `Papers.arxiv_2108_08159.restrictDerivedOne_def`,
  `Papers.arxiv_2108_08159.restrictDerivedOne_apply`,
  `Papers.arxiv_2108_08159.restrictDerivedOne_eq_zero_iff`,
  `Papers.arxiv_2108_08159.restrictDerivedOne_eq_zero_iff_lieAnnihilator_eq_top`.
- `Papers.arxiv_2108_08159.coadjointOrbitDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_def`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_finrank_range_kirillovForm`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_rank_toMatrix_kirillovForm`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_le_finrank`,
  `Papers.arxiv_2108_08159.even_coadjointOrbitDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_zero_iff`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_pos_iff`,
  `Papers.arxiv_2108_08159.forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_of_surjective_comp`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_comp_lieEquiv`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_coprod`.
- `Papers.arxiv_2108_08159.coadjointOrbit`, `Papers.arxiv_2108_08159.coadjointOrbit_def`,
  `Papers.arxiv_2108_08159.mem_coadjointOrbit_iff`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim_def`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim_eq_coadjointOrbitDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim_eq_rank_toMatrix_kirillovForm`.

## Source correspondence

In `HieuVuHoa_Ver10.tex` (`arXiv:2108.08159`):
- Section 2 notations (lines 157–160): `Papers.arxiv_2108_08159.adDerivedOne`,
  `Papers.arxiv_2108_08159.adDerivedTwo`, `Papers.arxiv_2108_08159.restrictDerivedOne`.
- Definition 2.1 (lines 164–183): `TauCeti.Lie.coadjointRepresentation`,
  `Papers.arxiv_2108_08159.coadjointOrbit`.
- Definition 2.2 (`\label{bf}`, lines 186–190): `Module.Dual.kirillovForm`.
- Proposition 2.3 (`\label{rankbf}`, lines 195–199) and consequences (line 201):
  `Papers.arxiv_2108_08159.coadjointOrbitDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_finrank_range_kirillovForm`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_rank_toMatrix_kirillovForm`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim_eq_coadjointOrbitDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitGroupDim_eq_rank_toMatrix_kirillovForm`,
  `Papers.arxiv_2108_08159.even_coadjointOrbitDim`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_pos_iff`,
  `Papers.arxiv_2108_08159.coadjointOrbitDim_eq_zero_iff`,
  `Papers.arxiv_2108_08159.forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open scoped Manifold ContDiff Matrix
open LieAlgebra Module.Dual TauCeti TauCeti.Lie

/-! ### 1. Adjoint Restrictions to Derived Ideals and Dual Restriction -/

section DerivedRestrictions
variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The adjoint action $\mathrm{ad}^1_x$ of $x \in L$ restricted to `derivedSeries R L 1`. -/
def adDerivedOne (x : L) : Module.End R (derivedSeries R L 1) :=
  LieModule.toEnd R L (derivedSeries R L 1) x

theorem adDerivedOne_def (x : L) :
    adDerivedOne R L x = LieModule.toEnd R L (derivedSeries R L 1) x := rfl

@[simp, grind =] theorem adDerivedOne_apply (x : L) (y : derivedSeries R L 1) :
    adDerivedOne R L x y = ⁅x, y⁆ := rfl

/-- Coercion of `adDerivedOne R L x y` into the ambient Lie algebra `L`. -/
theorem coe_adDerivedOne_apply (x : L) (y : derivedSeries R L 1) :
    (adDerivedOne R L x y : L) = ⁅x, (y : L)⁆ := rfl

@[simp, grind =] theorem adDerivedOne_zero : adDerivedOne R L 0 = 0 :=
  map_zero (LieModule.toEnd R L (derivedSeries R L 1))

@[simp, grind =] theorem adDerivedOne_add (x y : L) :
    adDerivedOne R L (x + y) = adDerivedOne R L x + adDerivedOne R L y :=
  map_add (LieModule.toEnd R L (derivedSeries R L 1)) x y

@[simp, grind =] theorem adDerivedOne_smul (c : R) (x : L) :
    adDerivedOne R L (c • x) = c • adDerivedOne R L x :=
  map_smul (LieModule.toEnd R L (derivedSeries R L 1)) c x

/-- The adjoint action $\mathrm{ad}^2_x$ of $x \in L$ restricted to `derivedSeries R L 2`. -/
def adDerivedTwo (x : L) : Module.End R (derivedSeries R L 2) :=
  LieModule.toEnd R L (derivedSeries R L 2) x

theorem adDerivedTwo_def (x : L) :
    adDerivedTwo R L x = LieModule.toEnd R L (derivedSeries R L 2) x := rfl

@[simp, grind =] theorem adDerivedTwo_apply (x : L) (y : derivedSeries R L 2) :
    adDerivedTwo R L x y = ⁅x, y⁆ := rfl

/-- Coercion of `adDerivedTwo R L x y` into the ambient Lie algebra `L`. -/
theorem coe_adDerivedTwo_apply (x : L) (y : derivedSeries R L 2) :
    (adDerivedTwo R L x y : L) = ⁅x, (y : L)⁆ := rfl

@[simp, grind =] theorem adDerivedTwo_zero : adDerivedTwo R L 0 = 0 :=
  map_zero (LieModule.toEnd R L (derivedSeries R L 2))

@[simp, grind =] theorem adDerivedTwo_add (x y : L) :
    adDerivedTwo R L (x + y) = adDerivedTwo R L x + adDerivedTwo R L y :=
  map_add (LieModule.toEnd R L (derivedSeries R L 2)) x y

@[simp, grind =] theorem adDerivedTwo_smul (c : R) (x : L) :
    adDerivedTwo R L (c • x) = c • adDerivedTwo R L x :=
  map_smul (LieModule.toEnd R L (derivedSeries R L 2)) c x

end DerivedRestrictions

section RestrictDerivedOne
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The restriction $F^1 = F|_{L^1}$ of $F \in L^*$ to `LieAlgebra.derivedSeries R L 1`. -/
def restrictDerivedOne (F : Module.Dual R L) :
    Module.Dual R (derivedSeries R L 1) :=
  F.comp (derivedSeries R L 1).toSubmodule.subtype

theorem restrictDerivedOne_def (F : Module.Dual R L) :
    restrictDerivedOne F = F.comp (derivedSeries R L 1).toSubmodule.subtype := rfl

@[simp, grind =] theorem restrictDerivedOne_apply (F : Module.Dual R L)
    (y : derivedSeries R L 1) : restrictDerivedOne F y = F y := rfl

@[simp, grind =] theorem restrictDerivedOne_zero :
    restrictDerivedOne (0 : Module.Dual R L) = 0 := rfl

@[simp, grind =] theorem restrictDerivedOne_add (F₁ F₂ : Module.Dual R L) :
    restrictDerivedOne (F₁ + F₂) = restrictDerivedOne F₁ + restrictDerivedOne F₂ := rfl

@[simp, grind =] theorem restrictDerivedOne_smul (c : R) (F : Module.Dual R L) :
    restrictDerivedOne (c • F) = c • restrictDerivedOne F := rfl

/-- The restriction $F|_{L^1}$ vanishes if and only if $F$ vanishes on all brackets in $L$. -/
theorem restrictDerivedOne_eq_zero_iff (F : Module.Dual R L) :
    restrictDerivedOne F = 0 ↔ ∀ x y : L, F ⁅x, y⁆ = 0 := by
  constructor
  · intro h x y
    have hxy : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    simpa using LinearMap.congr_fun h ⟨⁅x, y⁆, hxy⟩
  · intro h
    have hle : (derivedSeries R L 1).toSubmodule ≤ LinearMap.ker F := by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro z ⟨x, -, y, -, rfl⟩
      exact h x y
    ext ⟨z, hz⟩
    exact hle hz

/-- The restriction $F|_{L^1}$ vanishes if and only if the coadjoint stabilizer of $F$ is $L$. -/
theorem restrictDerivedOne_eq_zero_iff_lieAnnihilator_eq_top (F : Module.Dual R L) :
    restrictDerivedOne F = 0 ↔ lieAnnihilator R L F = ⊤ := by
  rw [restrictDerivedOne_eq_zero_iff, lieAnnihilator_eq_top_iff]
  simp only [LinearMap.ext_iff, Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero]

end RestrictDerivedOne

/-! ### 2. Algebraic Coadjoint Orbit Dimension and Rank of the Kirillov Matrix -/

section CoadjointOrbitDim
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The algebraic dimension $\dim_K(L / L_F)$ of the coadjoint orbit through $F \in L^*$. -/
noncomputable def coadjointOrbitDim (F : Module.Dual K L) : ℕ :=
  Module.finrank K (L ⧸ (lieAnnihilator K L F).toSubmodule)

theorem coadjointOrbitDim_def (F : Module.Dual K L) :
    coadjointOrbitDim F = Module.finrank K (L ⧸ (lieAnnihilator K L F).toSubmodule) := rfl

/-- The coadjoint orbit dimension of $F$ equals $\dim_K \mathrm{Im}(B_F)$. -/
theorem coadjointOrbitDim_eq_finrank_range_kirillovForm (F : Module.Dual K L) :
    coadjointOrbitDim F = Module.finrank K (LinearMap.range F.kirillovForm) := by
  rw [coadjointOrbitDim_def, ← F.ker_kirillovForm]
  exact F.kirillovForm.quotKerEquivRange.finrank_eq

/-- In any finite $K$-basis $b$ of $L$, `coadjointOrbitDim F` equals the matrix rank of
$(F([b_i, b_j]))$. -/
theorem coadjointOrbitDim_eq_rank_toMatrix_kirillovForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K L) (F : Module.Dual K L) :
    coadjointOrbitDim F = (LinearMap.BilinForm.toMatrix b F.kirillovForm).rank := by
  rw [coadjointOrbitDim_eq_finrank_range_kirillovForm, ← Matrix.rank_transpose]
  have hmat : (LinearMap.BilinForm.toMatrix b F.kirillovForm)ᵀ =
      LinearMap.toMatrix b b.dualBasis F.kirillovForm := by
    ext i j
    simp [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rw [hmat, Matrix.rank_eq_finrank_range_toLin _ b.dualBasis b, Matrix.toLin_toMatrix]

/-- On a finite-dimensional Lie algebra, every coadjoint orbit has dimension at most $\dim_K L$. -/
theorem coadjointOrbitDim_le_finrank [FiniteDimensional K L] (F : Module.Dual K L) :
    coadjointOrbitDim F ≤ Module.finrank K L :=
  Submodule.finrank_quotient_le (lieAnnihilator K L F).toSubmodule

/-- On a finite-dimensional Lie algebra over a field, every coadjoint orbit has even dimension. -/
theorem even_coadjointOrbitDim [FiniteDimensional K L] (F : Module.Dual K L) :
    Even (coadjointOrbitDim F) :=
  LinearMap.BilinForm.IsAlt.even_finrank F.isAlt_kksForm F.kksForm_nondegenerate

/-- On a finite-dimensional Lie algebra, `coadjointOrbitDim F = 0` iff
`restrictDerivedOne F = 0`. -/
theorem coadjointOrbitDim_eq_zero_iff [FiniteDimensional K L] (F : Module.Dual K L) :
    coadjointOrbitDim F = 0 ↔ restrictDerivedOne F = 0 := by
  rw [coadjointOrbitDim_def, Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff,
    LieSubalgebra.toSubmodule_eq_top, restrictDerivedOne_eq_zero_iff_lieAnnihilator_eq_top]

/-- On a finite-dimensional Lie algebra, `0 < coadjointOrbitDim F` iff
`restrictDerivedOne F ≠ 0`. -/
theorem coadjointOrbitDim_pos_iff [FiniteDimensional K L] (F : Module.Dual K L) :
    0 < coadjointOrbitDim F ↔ restrictDerivedOne F ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, coadjointOrbitDim_eq_zero_iff]

/-- On a finite-dimensional Lie algebra, all coadjoint orbits have dimension $0$ iff $L$ is
abelian. -/
theorem forall_coadjointOrbitDim_eq_zero_iff_isLieAbelian [FiniteDimensional K L] :
    (∀ F : Module.Dual K L, coadjointOrbitDim F = 0) ↔ IsLieAbelian L := by
  simp only [coadjointOrbitDim_eq_zero_iff, restrictDerivedOne_eq_zero_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ (Module.forall_dual_apply_eq_zero_iff K ⁅x, y⁆).mp fun F ↦ h F x y⟩,
    fun h F x y ↦ by rw [trivial_lie_zero, map_zero]⟩

/-- Along a surjective Lie homomorphism $f : L \to L'$ with $F = F' \circ f$, coadjoint orbit
dimensions agree. -/
theorem coadjointOrbitDim_eq_of_surjective_comp {L' : Type*} [LieRing L'] [LieAlgebra K L']
    {F : Module.Dual K L} (F' : Module.Dual K L') {f : L →ₗ⁅K⁆ L'}
    (hf : Function.Surjective f) (hF : F'.comp (f : L →ₗ[K] L') = F) :
    coadjointOrbitDim F = coadjointOrbitDim F' :=
  (quotientLieAnnihilatorEquiv F' hf hF).finrank_eq

/-- Pulling back along a Lie algebra isomorphism preserves `coadjointOrbitDim`. -/
@[simp, grind =] theorem coadjointOrbitDim_comp_lieEquiv {L' : Type*} [LieRing L']
    [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') (F' : Module.Dual K L') :
    coadjointOrbitDim (F'.comp (e : L →ₗ[K] L')) = coadjointOrbitDim F' :=
  coadjointOrbitDim_eq_of_surjective_comp F' e.surjective rfl

/-- Coadjoint orbit dimensions add across finite-dimensional direct products. -/
@[simp, grind =] theorem coadjointOrbitDim_coprod {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra K L₁]
    [LieRing L₂] [LieAlgebra K L₂] [FiniteDimensional K L₁] [FiniteDimensional K L₂]
    (F₁ : Module.Dual K L₁) (F₂ : Module.Dual K L₂) :
    coadjointOrbitDim (F₁.coprod F₂) = coadjointOrbitDim F₁ + coadjointOrbitDim F₂ :=
  finrank_quotient_lieAnnihilator_coprod F₁ F₂

end CoadjointOrbitDim

/-! ### 3. Geometric Lie-Group Coadjoint Orbits and Dimension Bridge -/

section CoadjointOrbitSet
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The coadjoint orbit ($K$-orbit) $\Omega_F = \{K_g(F) : g \in G\} \subseteq \mathfrak{g}^*$ of
$G$ through $F \in \mathfrak{g}^*$. -/
noncomputable def coadjointOrbit (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    Set (Module.Dual ℝ (GroupLieAlgebra I G)) :=
  Set.range fun g : G ↦ coadjointRepresentation ℝ I G g F

theorem coadjointOrbit_def (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbit I G F = Set.range fun g : G ↦ coadjointRepresentation ℝ I G g F := rfl

@[simp, grind =] theorem mem_coadjointOrbit_iff {F F' : Module.Dual ℝ (GroupLieAlgebra I G)} :
    F' ∈ coadjointOrbit I G F ↔ ∃ g : G, coadjointRepresentation ℝ I G g F = F' := Iff.rfl

end CoadjointOrbitSet

section CoadjointOrbitBridge
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

variable (I G) in
/-- Homogeneous-space dimension $\dim G - \dim G_F$ of the coadjoint orbit through
$F \in \mathfrak{g}^*$. -/
noncomputable def coadjointOrbitGroupDim (F : Module.Dual ℝ (GroupLieAlgebra I G)) : ℕ :=
  Module.finrank ℝ (GroupLieAlgebra I G) -
    Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := I) ((coadjointRepresentation ℝ I G).stabilizer F))

theorem coadjointOrbitGroupDim_def (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitGroupDim I G F =
      Module.finrank ℝ (GroupLieAlgebra I G) -
        Module.finrank ℝ
          (lieSubalgebraOfSubgroup (I := I) ((coadjointRepresentation ℝ I G).stabilizer F)) := rfl

/-- For a smooth finite-dimensional Hausdorff real Lie group $G$, the Lie-group coadjoint orbit
dimension $\dim G - \dim G_F$ equals the algebraic dimension $\dim_{\mathbb{R}}(\mathfrak{g} /
\mathfrak{g}_F)$. -/
theorem coadjointOrbitGroupDim_eq_coadjointOrbitDim
    (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitGroupDim I G F = coadjointOrbitDim F := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  let S := (coadjointRepresentation ℝ I G).stabilizer F
  have hstab : (lieSubalgebraOfSubgroup (I := I) S).toSubmodule =
      (lieAnnihilator ℝ (GroupLieAlgebra I G) F).toSubmodule.map
        e.symm.toLinearEquiv.toLinearMap := by
    rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
      BoundarylessManifold.isInteriorPoint]
    ext X
    simp only [LieSubalgebra.mem_toSubmodule, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
      Submodule.mem_map, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv]
    exact ⟨fun hX ↦ ⟨e X, hX, e.symm_apply_apply X⟩,
      by rintro ⟨Y, hY, rfl⟩; rwa [e.apply_symm_apply]⟩
  have hfin : Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) S) =
      Module.finrank ℝ (lieAnnihilator ℝ (GroupLieAlgebra I G) F).toSubmodule := by
    change Module.finrank ℝ (lieSubalgebraOfSubgroup (I := I) S).toSubmodule = _
    rw [hstab, LinearEquiv.finrank_map_eq]
  have hsum := Submodule.finrank_quotient_add_finrank
    (lieAnnihilator ℝ (GroupLieAlgebra I G) F).toSubmodule
  rw [coadjointOrbitGroupDim_def, hfin, coadjointOrbitDim_def]
  omega

/-- For a smooth finite-dimensional Hausdorff real Lie group $G$ and basis $b$ of $\mathfrak{g}$,
the coadjoint orbit dimension equals the rank of the Kirillov matrix $(F([b_i, b_j]))$. -/
theorem coadjointOrbitGroupDim_eq_rank_toMatrix_kirillovForm
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (F : Module.Dual ℝ (GroupLieAlgebra I G)) :
    coadjointOrbitGroupDim I G F = (LinearMap.BilinForm.toMatrix b F.kirillovForm).rank := by
  rw [coadjointOrbitGroupDim_eq_coadjointOrbitDim,
    coadjointOrbitDim_eq_rank_toMatrix_kirillovForm b]

end CoadjointOrbitBridge

end Papers.arxiv_2108_08159
