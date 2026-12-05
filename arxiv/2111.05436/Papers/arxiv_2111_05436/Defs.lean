module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.GeometryOfNumbers.HermiteMinkowski
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering

import PaperLib.NumberTheory.GeometryOfNumbers.BanaszczykTransference
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integer Sublattices, Completion, Small Lattices, and the Hidden Lattice Problem

This module formalizes the foundational integer-lattice structures and problem specifications for
the Hidden Lattice Problem (HLP) on canonical Euclidean sublattices
`Submodule ℤ (EuclideanSpace ℝ (Fin m))` inside the standard integer lattice
`ZLattice.stdEuclideanLattice m`:

* **Standard integer lattice bridge and automatic discreteness**: coordinate embedding
  `Papers.arxiv_2111_05436.intToEuclid`, linear isomorphism
  `Papers.arxiv_2111_05436.intToEuclidLinearEquiv`, `Papers.arxiv_2111_05436.IsIntSublattice`,
  standard-lattice helpers `mem_stdEuclideanLattice_iff`, `dual_stdEuclideanLattice`,
  `sublatticeVolume_stdEuclideanLattice`, `neg_intCast_smul_stdEuclideanLattice`,
  and automatic `DiscreteTopology`, `Module.Finite ℤ`, `Module.Free ℤ`, rank upper bound `≤ m`,
  unit lower bounds on successive minima and determinant volume, and Euclidean Minkowski–Hermite
  bounds on arbitrary integer sublattices `Λ ≤ ZLattice.stdEuclideanLattice m`.
* **Small lattices**: root-mean-square basis size `Papers.arxiv_2111_05436.basisSize` (`σ(B)`),
  `Papers.arxiv_2111_05436.basisSizeOfBasis`, and `μ`-small integer sublattices
  `Papers.arxiv_2111_05436.IsMuSmall`.
* **Completion and congruence modulo `N`**: saturation/completion
  `Papers.arxiv_2111_05436.completion` (`\overline{Λ} = Λ_ℝ ∩ ℤ^m = Λ_ℚ ∩ ℤ^m`), completeness
  `Papers.arxiv_2111_05436.IsCompleteIntLattice`, and modular inclusion predicates
  `Papers.arxiv_2111_05436.MemModN` and `Papers.arxiv_2111_05436.SublatticeModN`.
* **Hidden Lattice Problem specification**: valid HLP instances
  `Papers.arxiv_2111_05436.IsHLPInstance`, candidates
  `Papers.arxiv_2111_05436.IsHLPCandidate`, and basis solutions
  `Papers.arxiv_2111_05436.IsHLPSolution`.

## Main declarations

* `Papers.arxiv_2111_05436.intToEuclid`, `Papers.arxiv_2111_05436.intToEuclidLinearEquiv`,
  `Papers.arxiv_2111_05436.IsIntSublattice`,
  `Papers.arxiv_2111_05436.discreteTopology_of_le_stdEuclideanLattice`,
  `Papers.arxiv_2111_05436.module_free_of_le_stdEuclideanLattice`,
  `Papers.arxiv_2111_05436.module_finite_of_le_stdEuclideanLattice`,
  `Papers.arxiv_2111_05436.finrank_le_of_le_stdEuclideanLattice`.
* `Papers.arxiv_2111_05436.basisSize`, `Papers.arxiv_2111_05436.basisSizeOfBasis`,
  `Papers.arxiv_2111_05436.IsMuSmall`, `Papers.arxiv_2111_05436.isMuSmall_iff_of_finrank_eq`.
* `Papers.arxiv_2111_05436.completion`, `Papers.arxiv_2111_05436.mem_completion_iff_ratSpan`,
  `Papers.arxiv_2111_05436.mem_completion_iff_exists_zsmul`,
  `Papers.arxiv_2111_05436.IsCompleteIntLattice`, `Papers.arxiv_2111_05436.MemModN`,
  `Papers.arxiv_2111_05436.SublatticeModN`.
* `Papers.arxiv_2111_05436.IsHLPInstance`, `Papers.arxiv_2111_05436.IsHLPCandidate`,
  `Papers.arxiv_2111_05436.IsHLPSolution`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):

* Section 1, Definition 1: `Papers.arxiv_2111_05436.basisSize`,
  `Papers.arxiv_2111_05436.basisSizeOfBasis`, `Papers.arxiv_2111_05436.IsMuSmall`,
  `Papers.arxiv_2111_05436.isMuSmall_iff_of_finrank_eq`.
* Section 1, Definition 2: `Papers.arxiv_2111_05436.completion`,
  `Papers.arxiv_2111_05436.mem_completion_iff_ratSpan`,
  `Papers.arxiv_2111_05436.mem_completion_iff_exists_zsmul`,
  `Papers.arxiv_2111_05436.IsCompleteIntLattice`, `Papers.arxiv_2111_05436.MemModN`,
  `Papers.arxiv_2111_05436.SublatticeModN`, `Papers.arxiv_2111_05436.IsHLPInstance`,
  `Papers.arxiv_2111_05436.IsHLPCandidate`, `Papers.arxiv_2111_05436.IsHLPSolution`.
* Section 2, Eq. (1):
  `Papers.arxiv_2111_05436.one_le_sublatticeSuccessiveMin`,
  `Papers.arxiv_2111_05436.one_le_sublatticeVolume`,
  `Papers.arxiv_2111_05436.prod_prefix_sublatticeSuccessiveMin_le_sqrt_hermiteConstant`,
  `Papers.arxiv_2111_05436.sublatticeSuccessiveMin_le_two_thirds_rpow_mul_volume`.

## Formalization notes

None.
-/

public section

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2111_05436

/-! ### Coordinate embedding into Euclidean space and integer sublattices -/

/-- Embeds an integer tuple `z : Fin m → ℤ` into `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def intToEuclid {m : ℕ} (z : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

lemma intToEuclid_def {m : ℕ} (z : Fin m → ℤ) :
    intToEuclid z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by rfl

@[simp, grind =]
lemma intToEuclid_apply {m : ℕ} (z : Fin m → ℤ) (i : Fin m) :
    intToEuclid z i = (z i : ℝ) := by rfl

@[simp]
lemma intToEuclid_zero {m : ℕ} : intToEuclid (0 : Fin m → ℤ) = 0 := by
  ext i; simp

@[simp]
lemma intToEuclid_add {m : ℕ} (x y : Fin m → ℤ) :
    intToEuclid (x + y) = intToEuclid x + intToEuclid y := by
  ext i; simp

@[simp]
lemma intToEuclid_neg {m : ℕ} (x : Fin m → ℤ) :
    intToEuclid (-x) = -intToEuclid x := by
  ext i; simp

@[simp]
lemma intToEuclid_sub {m : ℕ} (x y : Fin m → ℤ) :
    intToEuclid (x - y) = intToEuclid x - intToEuclid y := by
  ext i; simp

lemma intToEuclid_zsmul {m : ℕ} (k : ℤ) (x : Fin m → ℤ) :
    intToEuclid (k • x) = k • intToEuclid x := by
  ext i; simp

lemma intToEuclid_smul_real {m : ℕ} (k : ℤ) (x : Fin m → ℤ) :
    (k : ℝ) • intToEuclid x = intToEuclid (k • x) := by
  rw [intToEuclid_zsmul, Int.cast_smul_eq_zsmul]

lemma intToEuclid_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin m → ℤ) :
    intToEuclid (∑ j ∈ s, f j) = ∑ j ∈ s, intToEuclid (f j) := by
  ext i; simp

/-- Coordinate embedding `intToEuclid` is injective. -/
lemma intToEuclid_injective {m : ℕ} : Function.Injective (intToEuclid (m := m)) := by
  intro x y h
  ext i
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h

@[simp]
lemma intToEuclid_inj {m : ℕ} {x y : Fin m → ℤ} :
    intToEuclid x = intToEuclid y ↔ x = y :=
  intToEuclid_injective.eq_iff

@[simp]
lemma intToEuclid_eq_zero {m : ℕ} {x : Fin m → ℤ} :
    intToEuclid x = 0 ↔ x = 0 := by
  rw [← intToEuclid_zero, intToEuclid_inj]

lemma intToEuclid_mem_stdEuclideanLattice {m : ℕ} (z : Fin m → ℤ) :
    intToEuclid z ∈ ZLattice.stdEuclideanLattice m :=
  ZLattice.mem_stdEuclideanLattice_iff.mpr fun i ↦ ⟨z i, rfl⟩

/-- Coordinate characterization of membership in `ZLattice.stdEuclideanLattice m`. -/
private lemma mem_stdEuclideanLattice_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ZLattice.stdEuclideanLattice m ↔ ∀ i : Fin m, ∃ z : ℤ, x i = z :=
  ZLattice.mem_stdEuclideanLattice_iff

/-- Membership in `ZLattice.stdEuclideanLattice m` as the image of `intToEuclid`. -/
lemma mem_stdEuclideanLattice_iff_exists_intToEuclid {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ ZLattice.stdEuclideanLattice m ↔ ∃ z : Fin m → ℤ, intToEuclid z = x := by
  rw [ZLattice.mem_stdEuclideanLattice_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ ⌊x i⌋, ?_⟩
    ext i
    obtain ⟨z, hz⟩ := hx i
    simp [hz]
  · rintro ⟨z, rfl⟩ i
    exact ⟨z i, rfl⟩

/-- Euclidean inner product of two integer vectors equals their cast integer dot product. -/
lemma inner_intToEuclid {m : ℕ} (x y : Fin m → ℤ) :
    ⟪intToEuclid x, intToEuclid y⟫ = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, dotProduct, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Squared Euclidean norm of `intToEuclid x` equals the sum of squared coordinates. -/
lemma norm_sq_intToEuclid {m : ℕ} (x : Fin m → ℤ) :
    ‖intToEuclid x‖ ^ 2 = ∑ i : Fin m, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Any two vectors in `ZLattice.stdEuclideanLattice m` have integer Euclidean inner product. -/
lemma exists_int_inner_of_mem_stdEuclideanLattice {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ ZLattice.stdEuclideanLattice m) (hy : y ∈ ZLattice.stdEuclideanLattice m) :
    ∃ k : ℤ, ⟪x, y⟫ = (k : ℝ) := by
  obtain ⟨zx, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp hx
  obtain ⟨zy, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp hy
  exact ⟨zx ⬝ᵥ zy, inner_intToEuclid zx zy⟩

/-- Canonical `ℤ`-linear isomorphism `(Fin m → ℤ) ≃ₗ[ℤ] ZLattice.stdEuclideanLattice m`. -/
noncomputable def intToEuclidLinearEquiv (m : ℕ) :
    (Fin m → ℤ) ≃ₗ[ℤ] ZLattice.stdEuclideanLattice m where
  toFun z := ⟨intToEuclid z, intToEuclid_mem_stdEuclideanLattice z⟩
  map_add' x y := Subtype.ext (intToEuclid_add x y)
  map_smul' k x := Subtype.ext (intToEuclid_zsmul k x)
  invFun v i := ⌊(v : EuclideanSpace ℝ (Fin m)) i⌋
  left_inv z := by ext i; simp
  right_inv v := by
    ext i
    obtain ⟨z, hz⟩ := ZLattice.mem_stdEuclideanLattice_iff.mp v.2 i
    simp [hz]

lemma intToEuclidLinearEquiv_def (m : ℕ) :
    (intToEuclidLinearEquiv m : (Fin m → ℤ) → ZLattice.stdEuclideanLattice m) =
      fun z ↦ ⟨intToEuclid z, intToEuclid_mem_stdEuclideanLattice z⟩ := by rfl

@[simp]
lemma coe_intToEuclidLinearEquiv_apply {m : ℕ} (z : Fin m → ℤ) :
    ((intToEuclidLinearEquiv m z : ZLattice.stdEuclideanLattice m) :
      EuclideanSpace ℝ (Fin m)) = intToEuclid z := by
  rw [show (intToEuclidLinearEquiv m z : ZLattice.stdEuclideanLattice m) =
    (intToEuclidLinearEquiv m : (Fin m → ℤ) → ZLattice.stdEuclideanLattice m) z from rfl,
    intToEuclidLinearEquiv_def]

@[simp]
lemma intToEuclidLinearEquiv_symm_intToEuclid {m : ℕ} (z : Fin m → ℤ) :
    (intToEuclidLinearEquiv m).symm ⟨intToEuclid z, intToEuclid_mem_stdEuclideanLattice z⟩ = z := by
  have h : (⟨intToEuclid z, intToEuclid_mem_stdEuclideanLattice z⟩ :
      ZLattice.stdEuclideanLattice m) = intToEuclidLinearEquiv m z := by
    apply Subtype.ext
    rw [coe_intToEuclidLinearEquiv_apply]
  rw [h, LinearEquiv.symm_apply_apply]

@[simp]
lemma intToEuclid_intToEuclidLinearEquiv_symm {m : ℕ} (v : ZLattice.stdEuclideanLattice m) :
    intToEuclid ((intToEuclidLinearEquiv m).symm v) = (v : EuclideanSpace ℝ (Fin m)) := by
  rw [← coe_intToEuclidLinearEquiv_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma intToEuclidLinearEquiv_symm_apply {m : ℕ} (v : ZLattice.stdEuclideanLattice m)
    (i : Fin m) :
    (intToEuclidLinearEquiv m).symm v i = ⌊(v : EuclideanSpace ℝ (Fin m)) i⌋ := by
  have h := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ ⌊w i⌋)
    (intToEuclid_intToEuclidLinearEquiv_symm v)
  dsimp only at h
  rwa [intToEuclid_apply, Int.floor_intCast] at h

/-- Self-duality of the standard integer lattice `ℤ^m`: `(ℤ^m)^∨ = ℤ^m`. -/
private lemma dual_stdEuclideanLattice (m : ℕ) :
    ZLattice.dual (ZLattice.stdEuclideanLattice m) = ZLattice.stdEuclideanLattice m := by
  rw [ZLattice.stdEuclideanLattice_def, ZLattice.dual_span_orthonormalBasis]

/-- The standard integer lattice `ℤ^m` has unit ambient covolume. -/
theorem covolume_stdEuclideanLattice (m : ℕ) :
    ZLattice.covolume (ZLattice.stdEuclideanLattice m) volume = 1 := by
  let o := EuclideanSpace.basisFun (Fin m) ℝ
  let b : Module.Basis (Fin m) ℤ (ZLattice.stdEuclideanLattice m) :=
    (ZLattice.basisSpanOrthonormalBasis o).map
      (LinearEquiv.ofEq _ _ (ZLattice.stdEuclideanLattice_def m).symm)
  have hb (i : Fin m) : (b i : EuclideanSpace ℝ (Fin m)) = o i := by
    simp [b]
  have hgram : Matrix.gram ℝ (fun i : Fin m ↦ (b i : EuclideanSpace ℝ (Fin m))) = 1 := by
    ext i j
    rw [Matrix.gram_apply, hb, hb, o.inner_eq_ite, Matrix.one_apply]
  have hsq := ZLattice.covolume_sq_eq_det_gram (ZLattice.stdEuclideanLattice m) b
  rw [hgram, Matrix.det_one] at hsq
  have hpos := ZLattice.covolume_pos (ZLattice.stdEuclideanLattice m) volume
  nlinarith

/-- The standard integer lattice `ℤ^m` has unit sublattice volume. -/
private lemma sublatticeVolume_stdEuclideanLattice (m : ℕ) :
    ZLattice.sublatticeCovolume (ZLattice.stdEuclideanLattice m) = 1 := by
  rw [ZLattice.sublatticeCovolume_eq_covolume, covolume_stdEuclideanLattice]

/-- The `ℤ`-rank of `ZLattice.stdEuclideanLattice m` is `m`. -/
theorem finrank_stdEuclideanLattice (m : ℕ) :
    Module.finrank ℤ (ZLattice.stdEuclideanLattice m) = m := by
  rw [← (intToEuclidLinearEquiv m).finrank_eq, Module.finrank_fin_fun]

/-- Predicate asserting that `Λ` is an integer sublattice `Λ ⊆ ℤ^m` in `ℝ^m`. -/
def IsIntSublattice {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  Λ ≤ ZLattice.stdEuclideanLattice m

lemma isIntSublattice_def {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsIntSublattice Λ = (Λ ≤ ZLattice.stdEuclideanLattice m) := by rfl

@[simp, grind =]
lemma isIntSublattice_iff {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsIntSublattice Λ ↔ Λ ≤ ZLattice.stdEuclideanLattice m := by rfl

/-- Every `ℤ`-submodule `Λ ≤ ZLattice.stdEuclideanLattice m` inherits the discrete topology. -/
theorem discreteTopology_of_le_stdEuclideanLattice {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    DiscreteTopology Λ := by
  let f : Λ → ZLattice.stdEuclideanLattice m := fun x ↦ ⟨x.1, hΛ x.2⟩
  have hf_cont : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (congrArg (Subtype.val : ↥(ZLattice.stdEuclideanLattice m) → _) h)
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  have hs : s = f ⁻¹' (f '' s) := (Set.preimage_image_eq s hf_inj).symm
  rw [hs]
  exact isOpen_discrete (f '' s) |>.preimage hf_cont

private noncomputable def submoduleOfStdEquiv {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Λ ≃ₗ[ℤ] (Λ.submoduleOf (ZLattice.stdEuclideanLattice m)).map
      (intToEuclidLinearEquiv m).symm.toLinearMap :=
  (Submodule.submoduleOfEquivOfLe hΛ).symm.trans
    (Submodule.equivMapOfInjective (intToEuclidLinearEquiv m).symm.toLinearMap
      (intToEuclidLinearEquiv m).symm.injective (Λ.submoduleOf (ZLattice.stdEuclideanLattice m)))

/-- Every integer sublattice `Λ ≤ ZLattice.stdEuclideanLattice m` is finitely generated over `ℤ`. -/
theorem module_finite_of_le_stdEuclideanLattice {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Module.Finite ℤ Λ :=
  Module.Finite.equiv (submoduleOfStdEquiv hΛ).symm

/-- Every integer sublattice `Λ ≤ ZLattice.stdEuclideanLattice m` is a free `ℤ`-module. -/
theorem module_free_of_le_stdEuclideanLattice {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Module.Free ℤ Λ :=
  Module.Free.of_equiv (submoduleOfStdEquiv hΛ).symm

/-- Every integer sublattice `Λ ≤ ZLattice.stdEuclideanLattice m` has `ℤ`-rank at most `m`. -/
theorem finrank_le_of_le_stdEuclideanLattice {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Module.finrank ℤ Λ ≤ m := by
  rw [(submoduleOfStdEquiv hΛ).finrank_eq]
  exact (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])

/-- For any discrete `ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin m)`, the real dimension of its
`ℝ`-span coincides with `Module.finrank ℤ L`. -/
theorem finrank_realSpan_eq_finrank {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] :
    Module.finrank ℝ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))) =
      Module.finrank ℤ L := by
  set F := Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))
  let M : Submodule ℤ F := ZLattice.comap ℝ L F.subtype
  have : DiscreteTopology M :=
    ZLattice.comap_discreteTopology ℝ L continuous_subtype_val F.injective_subtype
  have : IsZLattice ℝ M :=
    { span_top := Submodule.span_span_coe_preimage }
  let e : L ≃ₗ[ℤ] M :=
    { toFun := fun x ↦ ⟨⟨x.1, Submodule.subset_span x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← ZLattice.rank ℝ M]
  exact e.symm.finrank_eq

/-- Any `ℤ`-basis of a discrete `ℤ`-submodule `L` of `EuclideanSpace ℝ (Fin m)` is `ℝ`-linearly
independent in the ambient space. -/
theorem linearIndependent_real_of_basis {m : ℕ} {ι : Type*}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) :
    LinearIndependent ℝ (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m))) := by
  set F := Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))
  let M : Submodule ℤ F := ZLattice.comap ℝ L F.subtype
  have : DiscreteTopology M :=
    ZLattice.comap_discreteTopology ℝ L continuous_subtype_val F.injective_subtype
  have : IsZLattice ℝ M :=
    { span_top := Submodule.span_span_coe_preimage }
  let e : L ≃ₗ[ℤ] M :=
    { toFun := fun x ↦ ⟨⟨x.1, Submodule.subset_span x.2⟩, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let bM : Module.Basis ι ℤ M := b.map e
  have hli : LinearIndependent ℝ (bM.ofZLatticeBasis ℝ M) :=
    (bM.ofZLatticeBasis ℝ M).linearIndependent
  have hmap := hli.map' F.subtype F.ker_subtype
  have heq : (F.subtype ∘ ⇑(bM.ofZLatticeBasis ℝ M)) =
      fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m)) := by
    ext i k
    change (F.subtype ((bM.ofZLatticeBasis ℝ M) i)) k = (b i : EuclideanSpace ℝ (Fin m)) k
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  rwa [heq] at hmap

/-- Every nonzero vector in `ZLattice.stdEuclideanLattice m` has Euclidean norm at least `1`. -/
theorem one_le_norm_of_mem_stdEuclideanLattice {m : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ ZLattice.stdEuclideanLattice m) (hx0 : x ≠ 0) : (1 : ℝ) ≤ ‖x‖ := by
  obtain ⟨z, rfl⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp hx
  have hz0 : z ≠ 0 := fun h ↦ hx0 (by simp [h])
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, z i ≠ 0 := by
    by_contra! hall
    exact hz0 (funext hall)
  have h1 : (1 : ℝ) ≤ (z i₀ : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [Int.one_le_abs hi₀, sq_abs (z i₀)] : (1 : ℤ) ≤ z i₀ ^ 2)
  have hsq : (1 : ℝ) ≤ ‖intToEuclid z‖ ^ 2 := by
    rw [norm_sq_intToEuclid]
    exact h1.trans (Finset.single_le_sum (f := fun i : Fin m ↦ (z i : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  nlinarith [norm_nonneg (intToEuclid z)]

/-- Every Euclidean successive minimum of an integer sublattice `Λ ≤ ℤ^m` is at least `1`. -/
theorem one_le_sublatticeSuccessiveMin {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (i : Fin (Module.finrank ℤ Λ)) :
    1 ≤ ZLattice.sublatticeSuccessiveMin Λ i := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  obtain ⟨a, ha_li, ha⟩ := ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin Λ
  rw [← (ha i).2]
  exact one_le_norm_of_mem_stdEuclideanLattice (hΛ (ha i).1) (ha_li.ne_zero i)

/-- Every integer sublattice `Λ ≤ ℤ^m` has determinant volume `sublatticeVolume Λ ≥ 1`. -/
theorem one_le_sublatticeVolume {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    1 ≤ ZLattice.sublatticeCovolume Λ := by
  classical
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have := module_free_of_le_stdEuclideanLattice hΛ
  have := module_finite_of_le_stdEuclideanLattice hΛ
  let b := Module.Free.chooseBasis ℤ Λ
  let ι := Module.Free.ChooseBasisIndex ℤ Λ
  let z : ι → Fin m → ℤ := fun i ↦ (intToEuclidLinearEquiv m).symm ⟨b i, hΛ (b i).2⟩
  have hb_eq (i : ι) : (b i : EuclideanSpace ℝ (Fin m)) = intToEuclid (z i) :=
    (intToEuclid_intToEuclidLinearEquiv_symm ⟨b i, hΛ (b i).2⟩).symm
  let GZ : Matrix ι ι ℤ := Matrix.of fun i j ↦ z i ⬝ᵥ z j
  have hgram : Matrix.gram ℝ (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m))) =
      GZ.map (Int.castRingHom ℝ) := by
    ext i j
    simp [Matrix.gram_apply, hb_eq, inner_intToEuclid, GZ]
  have hv := ZLattice.sublatticeCovolume_eq_sqrt_det_gram Λ b
  have hdet_pos : 0 < (Matrix.gram ℝ (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m)))).det := by
    by_contra! hle
    have h0 := Real.sqrt_eq_zero_of_nonpos hle
    rw [← hv] at h0
    exact (ZLattice.sublatticeCovolume_pos Λ).ne' h0
  have hsq : ZLattice.sublatticeCovolume Λ ^ 2 = (GZ.det : ℝ) := by
    rw [hv, Real.sq_sqrt hdet_pos.le, hgram]
    simpa using (RingHom.map_det (Int.castRingHom ℝ) GZ).symm
  have hpos : 0 < (GZ.det : ℝ) := by
    rw [← hsq]
    exact pow_pos (ZLattice.sublatticeCovolume_pos Λ) 2
  have hdet1 : (1 : ℤ) ≤ GZ.det := by
    have : (0 : ℤ) < GZ.det := by exact_mod_cast hpos
    omega
  have hsq1 : (1 : ℝ) ≤ ZLattice.sublatticeCovolume Λ ^ 2 := by
    rw [hsq]; exact_mod_cast hdet1
  nlinarith [ZLattice.sublatticeCovolume_pos Λ]

/-- Minkowski's second theorem specialized to integer sublattices `Λ ≤ ℤ^m`: for `1 ≤ r ≤ n`
where `n = finrank ℤ Λ`, `(∏_{i < r} λ_i(Λ))^{1/r} ≤ √γ_n · Vol(Λ)^{1/n}`. -/
theorem prod_prefix_sublatticeSuccessiveMin_le_sqrt_hermiteConstant {m r : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (hr1 : 1 ≤ r) (hrn : r ≤ Module.finrank ℤ Λ) :
    (∏ i : Fin r, ZLattice.sublatticeSuccessiveMin Λ (Fin.castLE hrn i)) ^ ((1 : ℝ) / r) ≤
      Real.sqrt (ZLattice.hermiteConstant (Module.finrank ℤ Λ)) *
        (ZLattice.sublatticeCovolume Λ) ^ ((1 : ℝ) / Module.finrank ℤ Λ) := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  exact ZLattice.prod_prefix_sublatticeSuccessiveMin_le_hermiteConstant Λ hr1 hrn

/-- Combined Minkowski–Hermite upper bound for integer sublattices `Λ ≤ ℤ^m` of rank `k ≥ 2`:
every successive minimum satisfies `λ_i(Λ) ≤ ((2/3) * k)^{k/2} * Vol(Λ)`. -/
theorem sublatticeSuccessiveMin_le_two_thirds_rpow_mul_volume {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (hk : 2 ≤ Module.finrank ℤ Λ) (i : Fin (Module.finrank ℤ Λ)) :
    ZLattice.sublatticeSuccessiveMin Λ i ≤
      ((2 / 3 : ℝ) * Module.finrank ℤ Λ) ^ ((Module.finrank ℤ Λ : ℝ) / 2) *
        ZLattice.sublatticeCovolume Λ := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have hprod_ge : ZLattice.sublatticeSuccessiveMin Λ i ≤
      ∏ j : Fin (Module.finrank ℤ Λ), ZLattice.sublatticeSuccessiveMin Λ j := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_right (ZLattice.sublatticeSuccessiveMin_pos Λ i).le
      (Finset.prod_induction _ (1 ≤ ·)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        (fun j _ ↦ one_le_sublatticeSuccessiveMin hΛ j))
  have hmink := ZLattice.prod_sublatticeSuccessiveMin_le_hermiteConstant Λ
  have hherm := ZLattice.hermiteConstant_le_two_thirds_mul hk
  have hrpow := Real.rpow_le_rpow (ZLattice.hermiteConstant_nonneg _) hherm
    (by positivity : (0 : ℝ) ≤ (Module.finrank ℤ Λ : ℝ) / 2)
  exact hprod_ge.trans (hmink.trans
    (mul_le_mul_of_nonneg_right hrpow (ZLattice.sublatticeCovolume_pos Λ).le))

/-! ### Basis size and `μ`-small integer sublattices -/

/-- Root-mean-square Euclidean basis size `σ(v) = √((1 / n) * ∑ i, ‖v i‖ ^ 2)` of an `n`-tuple of
vectors in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def basisSize {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2)

lemma basisSize_def {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    basisSize v = Real.sqrt ((1 / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2) := by rfl

lemma basisSize_nonneg {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) :
    0 ≤ basisSize v := by
  rw [basisSize_def]
  exact Real.sqrt_nonneg _

lemma basisSize_sq {m n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin m)} (hn : 0 < n) :
    basisSize v ^ 2 = (1 / (n : ℝ)) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [basisSize_def, Real.sq_sqrt]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma mul_basisSize_sq {m n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin m)} (hn : 0 < n) :
    (n : ℝ) * basisSize v ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [basisSize_sq hn, ← mul_assoc, mul_one_div_cancel hnR, one_mul]

lemma sqrt_mul_basisSize {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) (hn : 0 < n) :
    Real.sqrt n * basisSize v = Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [basisSize_def, ← Real.sqrt_mul (Nat.cast_nonneg n), ← mul_assoc,
    mul_one_div_cancel hnR, one_mul]

lemma norm_le_sqrt_mul_basisSize {m n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    ‖v i‖ ≤ Real.sqrt n * basisSize v := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ i)
  rw [sqrt_mul_basisSize v hn]
  exact (Real.sqrt_sq (norm_nonneg (v i))).symm.trans_le
    (Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin n ↦ ‖v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))

lemma basisSize_comp_equiv {m n₁ n₂ : ℕ} (v : Fin n₂ → EuclideanSpace ℝ (Fin m))
    (e : Fin n₁ ≃ Fin n₂) :
    basisSize (v ∘ e) = basisSize v := by
  have hcard : n₁ = n₂ := by simpa using Fintype.card_congr e
  subst hcard
  rw [basisSize_def, basisSize_def]
  congr 2
  exact Equiv.sum_comp e fun i ↦ ‖v i‖ ^ 2

/-- Root-mean-square size `σ(B)` of a bundled `ℤ`-basis `B : Module.Basis (Fin n) ℤ Λ`. -/
noncomputable def basisSizeOfBasis {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (B : Module.Basis (Fin n) ℤ Λ) : ℝ :=
  basisSize (fun i ↦ (B i : EuclideanSpace ℝ (Fin m)))

lemma basisSizeOfBasis_def {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (B : Module.Basis (Fin n) ℤ Λ) :
    basisSizeOfBasis B = basisSize (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))) := by rfl

lemma basisSizeOfBasis_nonneg {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (B : Module.Basis (Fin n) ℤ Λ) : 0 ≤ basisSizeOfBasis B := by
  rw [basisSizeOfBasis_def]
  exact basisSize_nonneg _

/-- Every `ℤ`-basis of a positive-rank integer sublattice `Λ ≤ ℤ^m` has size `σ(B) ≥ 1`. -/
theorem one_le_basisSizeOfBasis {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (B : Module.Basis (Fin n) ℤ Λ) (hn : 0 < n) :
    1 ≤ basisSizeOfBasis B := by
  have hsq : (1 : ℝ) ≤ basisSizeOfBasis B ^ 2 := by
    rw [basisSizeOfBasis_def, basisSize_sq hn]
    have hsum : (n : ℝ) ≤ ∑ i : Fin n, ‖(B i : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
      calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin n, ‖(B i : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hne : (B i : EuclideanSpace ℝ (Fin m)) ≠ 0 :=
            fun h ↦ B.ne_zero i (Subtype.ext h)
          have h1 := one_le_norm_of_mem_stdEuclideanLattice (hΛ (B i).2) hne
          nlinarith
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [one_div, le_inv_mul_iff₀ hnR, mul_one]
    exact hsum
  nlinarith [basisSizeOfBasis_nonneg B]

/-- A sublattice `Λ ⊆ ℤ^m` is `μ`-small (`μ ≥ 1`) if `Λ` has positive rank and possesses a
`ℤ`-basis `B` of root-mean-square size `σ(B) ≤ μ`. -/
def IsMuSmall {m : ℕ} (μ : ℝ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  1 ≤ μ ∧ Λ ≤ ZLattice.stdEuclideanLattice m ∧
    ∃ (n : ℕ) (B : Module.Basis (Fin n) ℤ Λ),
      0 < n ∧ basisSize (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))) ≤ μ

lemma isMuSmall_def {m : ℕ} (μ : ℝ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsMuSmall μ Λ = (1 ≤ μ ∧ Λ ≤ ZLattice.stdEuclideanLattice m ∧
      ∃ (n : ℕ) (B : Module.Basis (Fin n) ℤ Λ),
        0 < n ∧ basisSize (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))) ≤ μ) := by rfl

@[simp, grind =]
lemma isMuSmall_iff {m : ℕ} {μ : ℝ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsMuSmall μ Λ ↔ 1 ≤ μ ∧ Λ ≤ ZLattice.stdEuclideanLattice m ∧
      ∃ (n : ℕ) (B : Module.Basis (Fin n) ℤ Λ),
        0 < n ∧ basisSize (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))) ≤ μ := by rfl

lemma IsMuSmall.one_le {m : ℕ} {μ : ℝ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h : IsMuSmall μ Λ) : 1 ≤ μ := (isMuSmall_iff.mp h).1

lemma IsMuSmall.le_stdEuclideanLattice {m : ℕ} {μ : ℝ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : IsMuSmall μ Λ) :
    Λ ≤ ZLattice.stdEuclideanLattice m := (isMuSmall_iff.mp h).2.1

lemma IsMuSmall.finrank_pos {m : ℕ} {μ : ℝ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h : IsMuSmall μ Λ) : 0 < Module.finrank ℤ Λ := by
  obtain ⟨_, _, n, B, hn, -⟩ := isMuSmall_iff.mp h
  rwa [Module.finrank_eq_card_basis B, Fintype.card_fin]

lemma IsMuSmall.mono {m : ℕ} {μ₁ μ₂ : ℝ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h : IsMuSmall μ₁ Λ) (hμ : μ₁ ≤ μ₂) : IsMuSmall μ₂ Λ := by
  obtain ⟨h1, hΛ, n, B, hn, hB⟩ := isMuSmall_iff.mp h
  exact isMuSmall_iff.mpr ⟨h1.trans hμ, hΛ, n, B, hn, hB.trans hμ⟩

/-- Fixed-rank characterization of `IsMuSmall` when `Module.finrank ℤ Λ = n`. -/
theorem isMuSmall_iff_of_finrank_eq {m n : ℕ} {μ : ℝ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hrank : Module.finrank ℤ Λ = n) :
    IsMuSmall μ Λ ↔ 1 ≤ μ ∧ Λ ≤ ZLattice.stdEuclideanLattice m ∧ 0 < n ∧
      ∃ B : Module.Basis (Fin n) ℤ Λ,
        basisSize (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))) ≤ μ := by
  rw [isMuSmall_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨n', B', hn', hB'⟩
    have hnn : n' = n := by
      have := Module.finrank_eq_card_basis B'
      rw [hrank, Fintype.card_fin] at this
      exact this.symm
    subst hnn
    exact ⟨hn', B', hB'⟩
  · rintro ⟨hn, B, hB⟩
    exact ⟨n, B, hn, hB⟩

/-- In positive ambient dimension `0 < m`, `ℤ^m` is `1`-small. -/
theorem isMuSmall_one_stdEuclideanLattice {m : ℕ} (hm : 0 < m) :
    IsMuSmall 1 (ZLattice.stdEuclideanLattice m) := by
  let o := EuclideanSpace.basisFun (Fin m) ℝ
  let B : Module.Basis (Fin m) ℤ (ZLattice.stdEuclideanLattice m) :=
    (ZLattice.basisSpanOrthonormalBasis o).map
      (LinearEquiv.ofEq _ _ (ZLattice.stdEuclideanLattice_def m).symm)
  refine isMuSmall_iff.mpr ⟨le_rfl, le_rfl, m, B, hm, ?_⟩
  have hB (i : Fin m) : ‖(B i : EuclideanSpace ℝ (Fin m))‖ = 1 := by
    have : (B i : EuclideanSpace ℝ (Fin m)) = o i := by simp [B]
    rw [this, o.norm_eq_one]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [basisSize_def]
  simp [hB, hmR]

/-! ### Lattice completion (saturation) and congruence modulo `N` -/

/-- The completion (saturation) `\overline{Λ} = \mathrm{span}_ℝ(Λ) ∩ ℤ^m` of `Λ` inside `ℤ^m`. -/
noncomputable def completion {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m)))).restrictScalars ℤ ⊓
    ZLattice.stdEuclideanLattice m

lemma completion_def {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    completion Λ =
      (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m)))).restrictScalars ℤ ⊓
        ZLattice.stdEuclideanLattice m := by rfl

@[simp, grind =]
lemma mem_completion_iff {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ completion Λ ↔
      x ∈ Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))) ∧
        x ∈ ZLattice.stdEuclideanLattice m := by
  rw [completion_def]
  exact Submodule.mem_inf

lemma completion_le_stdEuclideanLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    completion Λ ≤ ZLattice.stdEuclideanLattice m := by
  rw [completion_def]
  exact inf_le_right

/-- `completion Λ` always carries the discrete topology. -/
instance instDiscreteTopologyCompletion {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    DiscreteTopology (completion Λ) :=
  discreteTopology_of_le_stdEuclideanLattice (completion_le_stdEuclideanLattice Λ)

/-- `completion Λ` is finitely generated over `ℤ`. -/
instance instModuleFiniteCompletion {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Finite ℤ (completion Λ) :=
  module_finite_of_le_stdEuclideanLattice (completion_le_stdEuclideanLattice Λ)

/-- `completion Λ` is a free `ℤ`-module. -/
instance instModuleFreeCompletion {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Free ℤ (completion Λ) :=
  module_free_of_le_stdEuclideanLattice (completion_le_stdEuclideanLattice Λ)

lemma le_completion {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Λ ≤ completion Λ :=
  fun _ hx ↦ mem_completion_iff.mpr ⟨Submodule.subset_span hx, hΛ hx⟩

lemma completion_mono {m : ℕ} {Λ₁ Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h : Λ₁ ≤ Λ₂) : completion Λ₁ ≤ completion Λ₂ :=
  fun _ hx ↦ mem_completion_iff.mpr
    ⟨Submodule.span_mono h (mem_completion_iff.mp hx).1, (mem_completion_iff.mp hx).2⟩

@[simp]
lemma completion_idem {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    completion (completion Λ) = completion Λ := by
  refine le_antisymm ?_ (le_completion (completion_le_stdEuclideanLattice Λ))
  intro x hx
  obtain ⟨hx_span, hxZ⟩ := mem_completion_iff.mp hx
  refine mem_completion_iff.mpr ⟨?_, hxZ⟩
  exact Submodule.span_le.mpr (fun y hy ↦ (mem_completion_iff.mp hy).1) hx_span

/-- For `Λ ≤ ZLattice.stdEuclideanLattice m`, `completion Λ` has the same `ℝ`-span as `Λ`. -/
@[simp]
theorem span_real_completion {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Submodule.span ℝ (completion Λ : Set (EuclideanSpace ℝ (Fin m))) =
      Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))) :=
  le_antisymm (Submodule.span_le.mpr fun _ hx ↦ (mem_completion_iff.mp hx).1)
    (Submodule.span_mono (le_completion hΛ))

/-- For `Λ ≤ ZLattice.stdEuclideanLattice m`, `completion Λ` has the same `ℤ`-rank as `Λ`. -/
@[simp]
theorem finrank_completion {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Module.finrank ℤ (completion Λ) = Module.finrank ℤ Λ := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  rw [← finrank_realSpan_eq_finrank (completion Λ), ← finrank_realSpan_eq_finrank Λ,
    span_real_completion hΛ]

/-- **Integer-multiple characterization of completion**: for `Λ ≤ ZLattice.stdEuclideanLattice m`,
`x ∈ completion Λ` if and only if `x ∈ ℤ^m` and `d • x ∈ Λ` for some nonzero integer `d ≠ 0`. -/
theorem mem_completion_iff_exists_zsmul {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ completion Λ ↔ x ∈ ZLattice.stdEuclideanLattice m ∧ ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ Λ := by
  constructor
  · intro hx
    have := discreteTopology_of_le_stdEuclideanLattice hΛ
    have heq := ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank
      (le_completion hΛ) (finrank_completion hΛ).symm
    set Q := completion Λ ⧸ Λ.submoduleOf (completion Λ)
    have hcard_ne : Nat.card Q ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at heq
      exact (ZLattice.sublatticeCovolume_pos Λ).ne' heq
    let d : ℕ := Nat.card Q
    have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_ne
    let q : Q := Submodule.Quotient.mk ⟨x, hx⟩
    have hq0 : d • q = 0 := card_nsmul_eq_zero'
    have hmem : d • (⟨x, hx⟩ : completion Λ) ∈ Λ.submoduleOf (completion Λ) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact hq0
    refine ⟨(mem_completion_iff.mp hx).2, (d : ℤ), hd_ne, ?_⟩
    rw [natCast_zsmul]
    exact hmem
  · rintro ⟨hxZ, d, hd, hdx⟩
    refine mem_completion_iff.mpr ⟨?_, hxZ⟩
    have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hdx_span : (d : ℝ) • x ∈ Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.subset_span hdx
    simpa [inv_smul_smul₀ hdR] using
      (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m)))).smul_mem (d : ℝ)⁻¹ hdx_span

/-- **Rational-span characterization of completion**: for `Λ ≤ ZLattice.stdEuclideanLattice m`,
`completion Λ = \mathrm{span}_ℚ(Λ) ∩ ℤ^m`. -/
theorem mem_completion_iff_ratSpan {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ completion Λ ↔
      x ∈ Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m))) ∧
        x ∈ ZLattice.stdEuclideanLattice m := by
  constructor
  · intro hx
    obtain ⟨hxZ, d, hd, hdx⟩ := (mem_completion_iff_exists_zsmul hΛ).mp hx
    refine ⟨?_, hxZ⟩
    have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hdxQ : (d : ℚ) • x ∈ Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m))) := by
      rw [Int.cast_smul_eq_zsmul]
      exact Submodule.subset_span hdx
    simpa [inv_smul_smul₀ hdQ] using
      (Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m)))).smul_mem (d : ℚ)⁻¹ hdxQ
  · rintro ⟨hxQ, hxZ⟩
    refine mem_completion_iff.mpr ⟨?_, hxZ⟩
    have hle : Submodule.span ℚ (Λ : Set (EuclideanSpace ℝ (Fin m))) ≤
        (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m)))).restrictScalars ℚ :=
      Submodule.span_le.mpr Submodule.subset_span
    exact hle hxQ

/-- If `Λ' ≤ completion Λ` (`Λ ≤ ℤ^m`) has the same `ℤ`-rank as `Λ`, then
`completion Λ' = completion Λ`. -/
theorem completion_eq_of_le_completion_of_finrank_eq {m : ℕ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (hle : Λ' ≤ completion Λ)
    (hrank : Module.finrank ℤ Λ' = Module.finrank ℤ Λ) :
    completion Λ' = completion Λ := by
  have hΛ' : Λ' ≤ ZLattice.stdEuclideanLattice m := hle.trans (completion_le_stdEuclideanLattice Λ)
  have := discreteTopology_of_le_stdEuclideanLattice hΛ'
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have hspan_le : Submodule.span ℝ (Λ' : Set (EuclideanSpace ℝ (Fin m))) ≤
      Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))) :=
    (Submodule.span_mono hle).trans_eq (span_real_completion hΛ)
  have hspan_eq : Submodule.span ℝ (Λ' : Set (EuclideanSpace ℝ (Fin m))) =
      Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le <| by
      rw [finrank_realSpan_eq_finrank Λ', finrank_realSpan_eq_finrank Λ, hrank]
  rw [completion_def, completion_def, hspan_eq]

/-- An integer lattice `Λ` is complete (saturated in `ℤ^m`) if `completion Λ = Λ`. -/
def IsCompleteIntLattice {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  completion Λ = Λ

lemma isCompleteIntLattice_def {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsCompleteIntLattice Λ = (completion Λ = Λ) := by rfl

@[simp, grind =]
lemma isCompleteIntLattice_iff {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsCompleteIntLattice Λ ↔ completion Λ = Λ := by rfl

lemma IsCompleteIntLattice.le_stdEuclideanLattice {m : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : IsCompleteIntLattice Λ) :
    Λ ≤ ZLattice.stdEuclideanLattice m :=
  isCompleteIntLattice_iff.mp h ▸ completion_le_stdEuclideanLattice Λ

lemma isCompleteIntLattice_completion {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsCompleteIntLattice (completion Λ) :=
  isCompleteIntLattice_iff.mpr (completion_idem Λ)

/-- Coordinate characterization of `(N : ℝ) • ZLattice.stdEuclideanLattice m = (N ℤ)^m` for all
`N : ℤ` (including `N = 0` and `N < 0`). -/
theorem mem_intCast_smul_stdEuclideanLattice_iff {m : ℕ} {N : ℤ}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m ↔
      ∀ i : Fin m, ∃ k : ℤ, x i = ((N * k : ℤ) : ℝ) := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    obtain ⟨k, hk⟩ := ZLattice.mem_stdEuclideanLattice_iff.mp hz i
    exact ⟨k, by simp [hk]⟩
  · intro hx
    choose k hk using hx
    refine ⟨intToEuclid k, intToEuclid_mem_stdEuclideanLattice k, ?_⟩
    ext i
    simpa using (hk i).symm

lemma intCast_smul_stdEuclideanLattice_le (m : ℕ) (N : ℤ) :
    (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ ZLattice.stdEuclideanLattice m :=
  fun _ hx ↦ ZLattice.mem_stdEuclideanLattice_iff.mpr fun i ↦
    let ⟨k, hk⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp hx i
    ⟨N * k, hk⟩

lemma neg_smul_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ) (L : Submodule ℤ E) : (-s) • L = s • L := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨-y, L.neg_mem hy, by simpa [smul_neg, neg_smul] using h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨-y, L.neg_mem hy, by simpa [smul_neg, neg_smul] using h⟩⟩

private lemma neg_intCast_smul_stdEuclideanLattice (m : ℕ) (N : ℤ) :
    ((-N : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m =
      (N : ℝ) • ZLattice.stdEuclideanLattice m := by
  rw [Int.cast_neg, neg_smul_submodule]

/-- For a complete integer sublattice `L` (`\overline{L} = L`), `N • L = L ∩ N ℤ^m` for every
`N : ℤ`. -/
theorem smul_eq_inf_smul_stdEuclideanLattice_of_isCompleteIntLattice {m : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : IsCompleteIntLattice L) (N : ℤ) :
    (N : ℝ) • L = L ⊓ (N : ℝ) • ZLattice.stdEuclideanLattice m := by
  refine le_antisymm ?_ ?_
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (N : ℝ) L).mp hx
    refine ⟨?_, Submodule.smul_mem_pointwise_smul y (N : ℝ)
      (ZLattice.stdEuclideanLattice m) (hL.le_stdEuclideanLattice hy)⟩
    rw [Int.cast_smul_eq_zsmul]
    exact L.smul_mem N hy
  · rintro x ⟨hxL, hxNZ⟩
    obtain ⟨z, hz, hNz⟩ := (Submodule.mem_smul_pointwise_iff_exists x (N : ℝ)
      (ZLattice.stdEuclideanLattice m)).mp hxNZ
    rcases eq_or_ne N 0 with rfl | hN
    · simp only [Int.cast_zero, zero_smul] at hNz
      subst hNz
      exact Submodule.zero_mem _
    · have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
      have hz_eq : z = (N : ℝ)⁻¹ • x := by rw [← hNz, inv_smul_smul₀ hNR]
      have hz_span : z ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))) := by
        rw [hz_eq]
        exact (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m)))).smul_mem (N : ℝ)⁻¹
          (Submodule.subset_span hxL)
      have hzL : z ∈ L := by
        rw [← isCompleteIntLattice_iff.mp hL, mem_completion_iff]
        exact ⟨hz_span, hz⟩
      exact hNz ▸ Submodule.smul_mem_pointwise_smul z (N : ℝ) L hzL

/-- Modular lattice membership `v ∈ Λ (mod N)`: there exists `w ∈ Λ` with `v - w ∈ (N ℤ)^m`. -/
def MemModN {m : ℕ} (N : ℤ) (v : EuclideanSpace ℝ (Fin m))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ w ∈ Λ, v - w ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m

lemma memModN_def {m : ℕ} (N : ℤ) (v : EuclideanSpace ℝ (Fin m))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    MemModN N v Λ = (∃ w ∈ Λ, v - w ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m) := by rfl

@[simp, grind =]
lemma memModN_iff {m : ℕ} {N : ℤ} {v : EuclideanSpace ℝ (Fin m)}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    MemModN N v Λ ↔ ∃ w ∈ Λ, v - w ∈ (N : ℝ) • ZLattice.stdEuclideanLattice m := by rfl

lemma MemModN.of_mem {m : ℕ} {N : ℤ} {v : EuclideanSpace ℝ (Fin m)}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hv : v ∈ Λ) : MemModN N v Λ :=
  memModN_iff.mpr ⟨v, hv, by simp⟩

lemma memModN_zero_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    MemModN 0 v Λ ↔ v ∈ Λ := by
  rw [memModN_iff]
  constructor
  · rintro ⟨w, hw, hvw⟩
    have h0 : v - w = 0 := by
      ext i
      obtain ⟨k, hk⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp hvw i
      simpa using hk
    rwa [sub_eq_zero.mp h0]
  · exact MemModN.of_mem

lemma memModN_neg {m : ℕ} (N : ℤ) (v : EuclideanSpace ℝ (Fin m))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    MemModN (-N) v Λ ↔ MemModN N v Λ := by
  rw [memModN_iff, memModN_iff, neg_intCast_smul_stdEuclideanLattice]

lemma MemModN.mono {m : ℕ} {N : ℤ} {v : EuclideanSpace ℝ (Fin m)}
    {Λ₁ Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : Λ₁ ≤ Λ₂) (hv : MemModN N v Λ₁) :
    MemModN N v Λ₂ := by
  obtain ⟨w, hw, hvw⟩ := memModN_iff.mp hv
  exact memModN_iff.mpr ⟨w, h hw, hvw⟩

/-- Modular sublattice inclusion `Λ' ⊆ Λ (mod N)`: every `v ∈ Λ'` satisfies `MemModN N v Λ`. -/
def SublatticeModN {m : ℕ} (N : ℤ)
    (Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ v ∈ Λ', MemModN N v Λ

lemma sublatticeModN_def {m : ℕ} (N : ℤ)
    (Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    SublatticeModN N Λ' Λ = (∀ v ∈ Λ', MemModN N v Λ) := by rfl

@[simp, grind =]
lemma sublatticeModN_iff {m : ℕ} {N : ℤ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    SublatticeModN N Λ' Λ ↔ ∀ v ∈ Λ', MemModN N v Λ := by rfl

lemma sublatticeModN_refl {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : SublatticeModN N Λ Λ :=
  sublatticeModN_iff.mpr fun _ hv ↦ MemModN.of_mem hv

lemma sublatticeModN_of_le {m : ℕ} (N : ℤ)
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : Λ' ≤ Λ) :
    SublatticeModN N Λ' Λ :=
  sublatticeModN_iff.mpr fun _ hv ↦ MemModN.of_mem (h hv)

lemma SublatticeModN.trans {m : ℕ} {N : ℤ}
    {Λ₁ Λ₂ Λ₃ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h₁₂ : SublatticeModN N Λ₁ Λ₂) (h₂₃ : SublatticeModN N Λ₂ Λ₃) :
    SublatticeModN N Λ₁ Λ₃ := by
  rw [sublatticeModN_iff] at h₁₂ h₂₃ ⊢
  intro v hv
  obtain ⟨w, hw, hvw⟩ := memModN_iff.mp (h₁₂ v hv)
  obtain ⟨u, hu, hwu⟩ := memModN_iff.mp (h₂₃ w hw)
  exact memModN_iff.mpr ⟨u, hu, by simpa [sub_add_sub_cancel] using Submodule.add_mem _ hvw hwu⟩

lemma sublatticeModN_zero_iff {m : ℕ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    SublatticeModN 0 Λ' Λ ↔ Λ' ≤ Λ := by
  simp only [sublatticeModN_iff, memModN_zero_iff]
  rfl

lemma sublatticeModN_neg {m : ℕ} (N : ℤ)
    (Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    SublatticeModN (-N) Λ' Λ ↔ SublatticeModN N Λ' Λ := by
  simp only [sublatticeModN_iff, memModN_neg]

/-- Divisibility monotonicity of `SublatticeModN`: if `d ∣ N` and `Λ' ⊆ Λ (mod N)`, then
`Λ' ⊆ Λ (mod d)`. -/
theorem SublatticeModN.of_dvd {m : ℕ} {d N : ℤ} (hdN : d ∣ N)
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : SublatticeModN N Λ' Λ) :
    SublatticeModN d Λ' Λ := by
  obtain ⟨q, rfl⟩ := hdN
  rw [sublatticeModN_iff] at h ⊢
  intro v hv
  obtain ⟨w, hw, hvw⟩ := memModN_iff.mp (h v hv)
  refine memModN_iff.mpr ⟨w, hw, mem_intCast_smul_stdEuclideanLattice_iff.mpr fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp hvw i
  exact ⟨q * k, by rw [hk, mul_assoc]⟩

/-! ### The Hidden Lattice Problem (HLP) -/

/-- Valid Hidden Lattice Problem (HLP) instance parameters and lattices `(μ, r, n, m, N, L, M)`:
`1 ≤ μ`, `1 ≤ r ≤ n ≤ m`, `L ⊆ ℤ^m` is a `μ`-small lattice of rank `n`, and `M ⊆ ℤ^m` is a
lattice of rank `r` satisfying `M ⊆ L (mod N)`. -/
def IsHLPInstance {m : ℕ} (μ : ℝ) (r n : ℕ) (N : ℤ)
    (L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  1 ≤ μ ∧ 1 ≤ r ∧ r ≤ n ∧ n ≤ m ∧
    IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧
    M ≤ ZLattice.stdEuclideanLattice m ∧ Module.finrank ℤ M = r ∧
    SublatticeModN N M L

lemma isHLPInstance_def {m : ℕ} (μ : ℝ) (r n : ℕ) (N : ℤ)
    (L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsHLPInstance μ r n N L M =
      (1 ≤ μ ∧ 1 ≤ r ∧ r ≤ n ∧ n ≤ m ∧
        IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧
        M ≤ ZLattice.stdEuclideanLattice m ∧ Module.finrank ℤ M = r ∧
        SublatticeModN N M L) := by rfl

@[simp, grind =]
lemma isHLPInstance_iff {m : ℕ} {μ : ℝ} {r n : ℕ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsHLPInstance μ r n N L M ↔
      1 ≤ μ ∧ 1 ≤ r ∧ r ≤ n ∧ n ≤ m ∧
        IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧
        M ≤ ZLattice.stdEuclideanLattice m ∧ Module.finrank ℤ M = r ∧
        SublatticeModN N M L := by rfl

/-- Candidate hidden lattice `Λ` for HLP parameters `(μ, n, N, M)`: a `μ`-small sublattice
`Λ ⊆ ℤ^m` of rank `n` satisfying `M ⊆ Λ (mod N)`. -/
def IsHLPCandidate {m : ℕ} (μ : ℝ) (n : ℕ) (N : ℤ)
    (M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsMuSmall μ Λ ∧ Module.finrank ℤ Λ = n ∧ SublatticeModN N M Λ

lemma isHLPCandidate_def {m : ℕ} (μ : ℝ) (n : ℕ) (N : ℤ)
    (M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsHLPCandidate μ n N M Λ =
      (IsMuSmall μ Λ ∧ Module.finrank ℤ Λ = n ∧ SublatticeModN N M Λ) := by rfl

@[simp, grind =]
lemma isHLPCandidate_iff {m : ℕ} {μ : ℝ} {n : ℕ} {N : ℤ}
    {M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsHLPCandidate μ n N M Λ ↔
      IsMuSmall μ Λ ∧ Module.finrank ℤ Λ = n ∧ SublatticeModN N M Λ := by rfl

/-- An `n`-tuple `b : Fin n → EuclideanSpace ℝ (Fin m)` solves the HLP with witness `Λ` for
`(μ, N, M)` if `Λ` is a `μ`-small rank-`n` integer sublattice with `M ⊆ Λ (mod N)` and `b` is a
`ℤ`-basis of the completion `\overline{Λ}`. -/
def IsHLPSolution {m n : ℕ} (μ : ℝ) (N : ℤ)
    (M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (b : Fin n → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsHLPCandidate μ n N M Λ ∧ LinearIndependent ℤ b ∧
    Submodule.span ℤ (Set.range b) = completion Λ

lemma isHLPSolution_def {m n : ℕ} (μ : ℝ) (N : ℤ)
    (M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    IsHLPSolution μ N M Λ b =
      (IsHLPCandidate μ n N M Λ ∧ LinearIndependent ℤ b ∧
        Submodule.span ℤ (Set.range b) = completion Λ) := by rfl

@[simp, grind =]
lemma isHLPSolution_iff {m n : ℕ} {μ : ℝ} {N : ℤ}
    {M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {b : Fin n → EuclideanSpace ℝ (Fin m)} :
    IsHLPSolution μ N M Λ b ↔
      IsHLPCandidate μ n N M Λ ∧ LinearIndependent ℤ b ∧
        Submodule.span ℤ (Set.range b) = completion Λ := by rfl

/-- Any bundled `ℤ`-basis `B : Module.Basis (Fin n) ℤ (completion Λ)` of a valid HLP candidate `Λ`
yields an `IsHLPSolution`. -/
theorem IsHLPCandidate.isHLPSolution_of_basis {m n : ℕ} {μ : ℝ} {N : ℤ}
    {M Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hcand : IsHLPCandidate μ n N M Λ)
    (B : Module.Basis (Fin n) ℤ (completion Λ)) :
    IsHLPSolution μ N M Λ (fun i ↦ (B i : EuclideanSpace ℝ (Fin m))) := by
  refine isHLPSolution_iff.mpr
    ⟨hcand, B.linearIndependent.map' (completion Λ).subtype (completion Λ).ker_subtype, ?_⟩
  rw [show Set.range (fun i : Fin n ↦ (B i : EuclideanSpace ℝ (Fin m))) =
      (completion Λ).subtype '' Set.range B by ext x; simp,
    ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Every valid HLP instance `IsHLPInstance μ r n N L M` admits a solution `(L, b)`. -/
theorem IsHLPInstance.exists_hlpSolution {m : ℕ} {μ : ℝ} {r n : ℕ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hI : IsHLPInstance μ r n N L M) :
    ∃ b : Fin n → EuclideanSpace ℝ (Fin m), IsHLPSolution μ N M L b := by
  obtain ⟨-, -, -, -, hsmall, hrankL, -, -, hsub⟩ := isHLPInstance_iff.mp hI
  have hcand : IsHLPCandidate μ n N M L := isHLPCandidate_iff.mpr ⟨hsmall, hrankL, hsub⟩
  have hrank_comp : Module.finrank ℤ (completion L) = n := by
    rw [finrank_completion hsmall.le_stdEuclideanLattice, hrankL]
  let B : Module.Basis (Fin n) ℤ (completion L) :=
    (Module.Free.chooseBasis ℤ (completion L)).reindex
      (Fintype.equivOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, hrank_comp, Fintype.card_fin]))
  exact ⟨fun i ↦ (B i : EuclideanSpace ℝ (Fin m)), hcand.isHLPSolution_of_basis B⟩

end Papers.arxiv_2111_05436
