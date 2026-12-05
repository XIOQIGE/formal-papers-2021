module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.GeometryOfNumbers.BanaszczykTransference
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2111_05436.Defs

import Mathlib.GroupTheory.Coset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Congruence Lattices, Modular Orthogonality, Scaled Duality, and Volume Formulas

This module formalizes the `N`-congruence lattice `Λ_N`, the `N`-orthogonal lattice `Λ^{⊥_N}`, the
integer orthogonal lattice `Λ^⊥`, modular subgroup bridges over `(ℤ/kℤ)^m`, scaled Euclidean
lattice duality, and determinant-volume divisibility and exact Gram-invertibility formulas:

* **Congruence and orthogonal lattices**: `Papers.arxiv_2111_05436.congruenceLattice` (`Λ_N`),
  `Papers.arxiv_2111_05436.orthoLatticeModN` (`Λ^{⊥_N}`), and
  `Papers.arxiv_2111_05436.orthoLattice` (`Λ^⊥`), together with idempotence `(Λ_N)_N = Λ_N`,
  modular invariance `(Λ_N)^{⊥_N} = Λ^{⊥_N}`, specialization `Λ_0 = Λ` and `Λ^{⊥_0} = Λ^⊥`, and
  full-rank `IsZLattice ℝ` instances for `N ≠ 0`.
* **Modular subgroup bridges**: `Papers.arxiv_2111_05436.intPiMod`,
  `Papers.arxiv_2111_05436.piMod`, `Papers.arxiv_2111_05436.modSubgroupCongruenceLattice`, and
  `Papers.arxiv_2111_05436.modSubgroupOrthoLattice` connecting subgroups of `(ℤ/kℤ)^m` with
  lattices in `ℤ^m`.
* **Scaled duality and volume divisibility**: `Λ^{⊥_N} = N (Λ_N)^∨`, `Λ_N = N (Λ^{⊥_N})^∨`,
  `vol(Λ^{⊥_N}) * vol(Λ_N) = |N|^m`, divisibility `vol(Λ^{⊥_N}) ∣ |N|^n` and
  `|N|^{m-n} ∣ vol(Λ_N)`, and exact covolumes `|N|^n` and `|N|^{m-n}` when `(Aᵀ A) mod |N|` is a
  unit over `ZMod |N|`.

## Main declarations

* `Papers.arxiv_2111_05436.congruenceLattice`, `Papers.arxiv_2111_05436.orthoLatticeModN`,
  `Papers.arxiv_2111_05436.orthoLattice`.
* `Papers.arxiv_2111_05436.intPiMod`, `Papers.arxiv_2111_05436.piMod`,
  `Papers.arxiv_2111_05436.modSubgroupCongruenceLattice`,
  `Papers.arxiv_2111_05436.modSubgroupOrthoLattice`.
* `Papers.arxiv_2111_05436.orthoLatticeModN_eq_smul_dual`,
  `Papers.arxiv_2111_05436.congruenceLattice_eq_smul_dual`,
  `Papers.arxiv_2111_05436.covolume_orthoLatticeModN_mul_congruenceLattice`,
  `Papers.arxiv_2111_05436.exists_dvd_covolume_orthoLatticeModN`,
  `Papers.arxiv_2111_05436.exists_dvd_covolume_congruenceLattice`,
  `Papers.arxiv_2111_05436.covolume_orthoLatticeModN_of_isUnit_gram`,
  `Papers.arxiv_2111_05436.covolume_congruenceLattice_of_isUnit_gram`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):

* Section 2, Definition 3:
  `Papers.arxiv_2111_05436.congruenceLattice`, `Papers.arxiv_2111_05436.orthoLatticeModN`,
  `Papers.arxiv_2111_05436.orthoLattice`, `Papers.arxiv_2111_05436.piMod`,
  `Papers.arxiv_2111_05436.modSubgroupCongruenceLattice`,
  `Papers.arxiv_2111_05436.modSubgroupOrthoLattice`,
  `Papers.arxiv_2111_05436.orthoLatticeModN_eq_smul_dual`,
  `Papers.arxiv_2111_05436.congruenceLattice_eq_smul_dual`,
  `Papers.arxiv_2111_05436.covolume_orthoLatticeModN_mul_congruenceLattice`,
  `Papers.arxiv_2111_05436.exists_dvd_covolume_orthoLatticeModN`,
  `Papers.arxiv_2111_05436.exists_dvd_covolume_congruenceLattice`,
  `Papers.arxiv_2111_05436.covolume_orthoLatticeModN_of_isUnit_gram`,
  `Papers.arxiv_2111_05436.covolume_congruenceLattice_of_isUnit_gram`.

## Formalization notes

None.
-/

public section

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2111_05436

/-! ### Congruence lattices, `N`-orthogonal lattices, and orthogonal lattices -/

/-- The `N`-congruence lattice `Λ_N = {v ∈ ℤ^m | v ∈ Λ (mod N)}` of `Λ`. -/
noncomputable def congruenceLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) where
  carrier := {v | v ∈ ZLattice.stdEuclideanLattice m ∧ MemModN N v Λ}
  zero_mem' := ⟨Submodule.zero_mem _, MemModN.of_mem (Submodule.zero_mem _)⟩
  add_mem' := by
    rintro u v ⟨huZ, hu⟩ ⟨hvZ, hv⟩
    obtain ⟨w₁, hw₁, huw⟩ := memModN_iff.mp hu
    obtain ⟨w₂, hw₂, hvw⟩ := memModN_iff.mp hv
    refine ⟨Submodule.add_mem _ huZ hvZ, memModN_iff.mpr ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, ?_⟩⟩
    have hsub : u + v - (w₁ + w₂) = (u - w₁) + (v - w₂) := by abel
    rw [hsub]
    exact Submodule.add_mem _ huw hvw
  smul_mem' := by
    rintro c v ⟨hvZ, hv⟩
    obtain ⟨w, hw, hvw⟩ := memModN_iff.mp hv
    refine ⟨Submodule.smul_mem _ c hvZ, memModN_iff.mpr ⟨c • w, Submodule.smul_mem _ c hw, ?_⟩⟩
    rw [← smul_sub]
    exact Submodule.smul_mem _ c hvw

lemma congruenceLattice_def {m : ℕ} (N : ℤ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    (congruenceLattice N Λ : Set (EuclideanSpace ℝ (Fin m))) =
      {v | v ∈ ZLattice.stdEuclideanLattice m ∧ MemModN N v Λ} := by rfl

@[simp, grind =]
lemma mem_congruenceLattice_iff {m : ℕ} {N : ℤ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ congruenceLattice N Λ ↔ v ∈ ZLattice.stdEuclideanLattice m ∧ MemModN N v Λ := by
  rw [← SetLike.mem_coe, congruenceLattice_def]
  rfl

lemma congruenceLattice_le_stdEuclideanLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    congruenceLattice N Λ ≤ ZLattice.stdEuclideanLattice m :=
  fun _ hv ↦ (mem_congruenceLattice_iff.mp hv).1

/-- `congruenceLattice N Λ` always carries the discrete topology. -/
instance instDiscreteTopologyCongruenceLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    DiscreteTopology (congruenceLattice N Λ) :=
  discreteTopology_of_le_stdEuclideanLattice (congruenceLattice_le_stdEuclideanLattice N Λ)

/-- `congruenceLattice N Λ` is finitely generated over `ℤ`. -/
instance instModuleFiniteCongruenceLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Finite ℤ (congruenceLattice N Λ) :=
  module_finite_of_le_stdEuclideanLattice (congruenceLattice_le_stdEuclideanLattice N Λ)

/-- `congruenceLattice N Λ` is a free `ℤ`-module. -/
instance instModuleFreeCongruenceLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Free ℤ (congruenceLattice N Λ) :=
  module_free_of_le_stdEuclideanLattice (congruenceLattice_le_stdEuclideanLattice N Λ)

lemma smul_stdEuclideanLattice_le_congruenceLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ congruenceLattice N Λ := by
  intro v hv
  exact mem_congruenceLattice_iff.mpr ⟨intCast_smul_stdEuclideanLattice_le m N hv,
    memModN_iff.mpr ⟨0, Submodule.zero_mem _, by simpa⟩⟩

lemma le_congruenceLattice {m : ℕ} (N : ℤ) {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    Λ ≤ congruenceLattice N Λ :=
  fun _ hv ↦ mem_congruenceLattice_iff.mpr ⟨hΛ hv, MemModN.of_mem hv⟩

/-- For an integer sublattice `Λ ≤ ℤ^m`, `Λ_N = Λ + N ℤ^m`. -/
theorem congruenceLattice_eq_sup {m : ℕ} (N : ℤ) {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    congruenceLattice N Λ = Λ ⊔ (N : ℝ) • ZLattice.stdEuclideanLattice m := by
  refine le_antisymm ?_
    (sup_le (le_congruenceLattice N hΛ) (smul_stdEuclideanLattice_le_congruenceLattice N Λ))
  intro v hv
  obtain ⟨-, hmod⟩ := mem_congruenceLattice_iff.mp hv
  obtain ⟨w, hw, hvw⟩ := memModN_iff.mp hmod
  have hEq : v = w + (v - w) := (add_sub_cancel w v).symm
  rw [hEq]
  exact Submodule.add_mem_sup hw hvw

lemma congruenceLattice_zero {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    congruenceLattice 0 Λ = Λ := by
  ext v
  simp only [mem_congruenceLattice_iff, memModN_zero_iff]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hΛ hv, hv⟩⟩

@[simp]
lemma congruenceLattice_idem {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    congruenceLattice N (congruenceLattice N Λ) = congruenceLattice N Λ := by
  refine le_antisymm ?_ (le_congruenceLattice N (congruenceLattice_le_stdEuclideanLattice N Λ))
  intro v hv
  obtain ⟨hvZ, hv_mod⟩ := mem_congruenceLattice_iff.mp hv
  obtain ⟨u, hu, hvu⟩ := memModN_iff.mp hv_mod
  obtain ⟨-, hu_mod⟩ := mem_congruenceLattice_iff.mp hu
  obtain ⟨w, hw, huw⟩ := memModN_iff.mp hu_mod
  refine mem_congruenceLattice_iff.mpr ⟨hvZ, memModN_iff.mpr ⟨w, hw, ?_⟩⟩
  simpa [sub_add_sub_cancel] using Submodule.add_mem _ hvu huw

@[simp]
lemma congruenceLattice_neg {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    congruenceLattice (-N) Λ = congruenceLattice N Λ := by
  ext v
  simp only [mem_congruenceLattice_iff, memModN_neg]

lemma congruenceLattice_mono {m : ℕ} (N : ℤ)
    {Λ₁ Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (h : Λ₁ ≤ Λ₂) :
    congruenceLattice N Λ₁ ≤ congruenceLattice N Λ₂ :=
  fun _ hv ↦ mem_congruenceLattice_iff.mpr
    ⟨(mem_congruenceLattice_iff.mp hv).1, (mem_congruenceLattice_iff.mp hv).2.mono h⟩

/-- For `Λ' ≤ ℤ^m`, `Λ' ⊆ Λ (mod N)` holds if and only if `Λ' ≤ Λ_N`. -/
theorem sublatticeModN_iff_le_congruenceLattice {m : ℕ} {N : ℤ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ' : Λ' ≤ ZLattice.stdEuclideanLattice m) :
    SublatticeModN N Λ' Λ ↔ Λ' ≤ congruenceLattice N Λ := by
  rw [sublatticeModN_iff]
  exact ⟨fun h v hv ↦ mem_congruenceLattice_iff.mpr ⟨hΛ' hv, h v hv⟩,
    fun h _ hv ↦ (mem_congruenceLattice_iff.mp (h hv)).2⟩

theorem congruenceLattice_le_congruenceLattice_of_sublatticeModN {m : ℕ} {N : ℤ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ' : Λ' ≤ ZLattice.stdEuclideanLattice m) (h : SublatticeModN N Λ' Λ) :
    congruenceLattice N Λ' ≤ congruenceLattice N Λ := by
  rw [← congruenceLattice_idem N Λ]
  exact congruenceLattice_mono N ((sublatticeModN_iff_le_congruenceLattice hΛ').mp h)

/-- For nonzero `N ≠ 0`, `congruenceLattice N Λ` is a full-rank `ℤ`-lattice in `ℝ^m`. -/
theorem isZLattice_congruenceLattice {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsZLattice ℝ (congruenceLattice N Λ) := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have := ZLattice.discreteTopology_pointwise_smul (ZLattice.stdEuclideanLattice m) hNR
  have hfull := ZLattice.isZLattice_pointwise_smul (ZLattice.stdEuclideanLattice m) hNR
  refine ⟨eq_top_iff.mpr ?_⟩
  rw [← hfull.span_top]
  exact Submodule.span_mono (smul_stdEuclideanLattice_le_congruenceLattice N Λ)

/-- For nonzero `N ≠ 0`, `congruenceLattice N Λ` has `ℤ`-rank `m`. -/
theorem finrank_congruenceLattice {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.finrank ℤ (congruenceLattice N Λ) = m := by
  have := isZLattice_congruenceLattice hN Λ
  rw [ZLattice.rank ℝ (congruenceLattice N Λ), finrank_euclideanSpace_fin]

/-- The `N`-orthogonal lattice `Λ^{⊥_N} = {v ∈ ℤ^m | ∀ w ∈ Λ_N, ⟪v, w⟫ ∈ N ℤ}`. -/
noncomputable def orthoLatticeModN {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) where
  carrier := {v | v ∈ ZLattice.stdEuclideanLattice m ∧
    ∀ w ∈ congruenceLattice N Λ, ∃ k : ℤ, ⟪v, w⟫ = ((N * k : ℤ) : ℝ)}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' := by
    rintro u v ⟨huZ, hu⟩ ⟨hvZ, hv⟩
    refine ⟨Submodule.add_mem _ huZ hvZ, fun w hw ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := hu w hw
    obtain ⟨k₂, hk₂⟩ := hv w hw
    exact ⟨k₁ + k₂, by rw [inner_add_left, hk₁, hk₂]; push_cast; ring⟩
  smul_mem' := by
    rintro c v ⟨hvZ, hv⟩
    refine ⟨Submodule.smul_mem _ c hvZ, fun w hw ↦ ?_⟩
    obtain ⟨k, hk⟩ := hv w hw
    refine ⟨c * k, ?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ c v, real_inner_smul_left, hk]
    push_cast; ring

lemma orthoLatticeModN_def {m : ℕ} (N : ℤ) (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    (orthoLatticeModN N Λ : Set (EuclideanSpace ℝ (Fin m))) =
      {v | v ∈ ZLattice.stdEuclideanLattice m ∧
        ∀ w ∈ congruenceLattice N Λ, ∃ k : ℤ, ⟪v, w⟫ = ((N * k : ℤ) : ℝ)} := by rfl

@[simp, grind =]
lemma mem_orthoLatticeModN_iff {m : ℕ} {N : ℤ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ orthoLatticeModN N Λ ↔
      v ∈ ZLattice.stdEuclideanLattice m ∧
        ∀ w ∈ congruenceLattice N Λ, ∃ k : ℤ, ⟪v, w⟫ = ((N * k : ℤ) : ℝ) := by
  rw [← SetLike.mem_coe, orthoLatticeModN_def]
  rfl

lemma orthoLatticeModN_le_stdEuclideanLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLatticeModN N Λ ≤ ZLattice.stdEuclideanLattice m :=
  fun _ hv ↦ (mem_orthoLatticeModN_iff.mp hv).1

/-- `orthoLatticeModN N Λ` always carries the discrete topology. -/
instance instDiscreteTopologyOrthoLatticeModN {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    DiscreteTopology (orthoLatticeModN N Λ) :=
  discreteTopology_of_le_stdEuclideanLattice (orthoLatticeModN_le_stdEuclideanLattice N Λ)

/-- `orthoLatticeModN N Λ` is finitely generated over `ℤ`. -/
instance instModuleFiniteOrthoLatticeModN {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Finite ℤ (orthoLatticeModN N Λ) :=
  module_finite_of_le_stdEuclideanLattice (orthoLatticeModN_le_stdEuclideanLattice N Λ)

/-- `orthoLatticeModN N Λ` is a free `ℤ`-module. -/
instance instModuleFreeOrthoLatticeModN {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Free ℤ (orthoLatticeModN N Λ) :=
  module_free_of_le_stdEuclideanLattice (orthoLatticeModN_le_stdEuclideanLattice N Λ)

/-- For an integer sublattice `Λ ≤ ℤ^m`, membership in `Λ^{⊥_N}` is equivalent to `v ∈ ℤ^m`
and `⟪v, w⟫ ∈ N ℤ` for all `w ∈ Λ`. -/
theorem mem_orthoLatticeModN_iff_forall_mem {m : ℕ} {N : ℤ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ orthoLatticeModN N Λ ↔
      v ∈ ZLattice.stdEuclideanLattice m ∧
        ∀ w ∈ Λ, ∃ k : ℤ, ⟪v, w⟫ = ((N * k : ℤ) : ℝ) := by
  rw [mem_orthoLatticeModN_iff]
  refine and_congr_right fun hvZ ↦ ⟨fun h w hw ↦ h w (le_congruenceLattice N hΛ hw), ?_⟩
  intro h w hw
  obtain ⟨-, hw_mod⟩ := mem_congruenceLattice_iff.mp hw
  obtain ⟨u, hu, hwu⟩ := memModN_iff.mp hw_mod
  obtain ⟨z, hz, hNz⟩ := (Submodule.mem_smul_pointwise_iff_exists (w - u) (N : ℝ)
    (ZLattice.stdEuclideanLattice m)).mp hwu
  obtain ⟨k₁, hk₁⟩ := h u hu
  obtain ⟨k₂, hk₂⟩ := exists_int_inner_of_mem_stdEuclideanLattice hvZ hz
  have hw_eq : w = u + (N : ℝ) • z := by rw [hNz]; abel
  refine ⟨k₁ + k₂, ?_⟩
  rw [hw_eq, inner_add_right, real_inner_smul_right, hk₁, hk₂]
  push_cast; ring

@[simp]
lemma orthoLatticeModN_congruenceLattice {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLatticeModN N (congruenceLattice N Λ) = orthoLatticeModN N Λ := by
  ext v
  simp only [mem_orthoLatticeModN_iff, congruenceLattice_idem]

@[simp]
lemma orthoLatticeModN_neg {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLatticeModN (-N) Λ = orthoLatticeModN N Λ := by
  ext v
  simp only [mem_orthoLatticeModN_iff, congruenceLattice_neg]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩

lemma smul_stdEuclideanLattice_le_orthoLatticeModN {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    (N : ℝ) • ZLattice.stdEuclideanLattice m ≤ orthoLatticeModN N Λ := by
  intro v hv
  refine mem_orthoLatticeModN_iff.mpr ⟨intCast_smul_stdEuclideanLattice_le m N hv, fun w hw ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists v (N : ℝ)
    (ZLattice.stdEuclideanLattice m)).mp hv
  obtain ⟨k, hk⟩ := exists_int_inner_of_mem_stdEuclideanLattice hz
    (mem_congruenceLattice_iff.mp hw).1
  exact ⟨k, by rw [real_inner_smul_left, hk]; push_cast; ring⟩

/-- For nonzero `N ≠ 0`, `orthoLatticeModN N Λ` is a full-rank `ℤ`-lattice in `ℝ^m`. -/
theorem isZLattice_orthoLatticeModN {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsZLattice ℝ (orthoLatticeModN N Λ) := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have := ZLattice.discreteTopology_pointwise_smul (ZLattice.stdEuclideanLattice m) hNR
  have hfull := ZLattice.isZLattice_pointwise_smul (ZLattice.stdEuclideanLattice m) hNR
  refine ⟨eq_top_iff.mpr ?_⟩
  rw [← hfull.span_top]
  exact Submodule.span_mono (smul_stdEuclideanLattice_le_orthoLatticeModN N Λ)

/-- For nonzero `N ≠ 0`, `orthoLatticeModN N Λ` has `ℤ`-rank `m`. -/
theorem finrank_orthoLatticeModN {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.finrank ℤ (orthoLatticeModN N Λ) = m := by
  have := isZLattice_orthoLatticeModN hN Λ
  rw [ZLattice.rank ℝ (orthoLatticeModN N Λ), finrank_euclideanSpace_fin]

lemma orthoLatticeModN_anti_of_sublatticeModN {m : ℕ} {N : ℤ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ' : Λ' ≤ ZLattice.stdEuclideanLattice m) (h : SublatticeModN N Λ' Λ) :
    orthoLatticeModN N Λ ≤ orthoLatticeModN N Λ' := by
  intro v hv
  obtain ⟨hvZ, hv_orth⟩ := mem_orthoLatticeModN_iff.mp hv
  exact mem_orthoLatticeModN_iff.mpr
    ⟨hvZ, fun w hw ↦ hv_orth w (congruenceLattice_le_congruenceLattice_of_sublatticeModN hΛ' h hw)⟩

/-- The integer orthogonal lattice `Λ^⊥ = (span_ℝ Λ)^⊥ ∩ ℤ^m`. -/
noncomputable def orthoLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))))ᗮ.restrictScalars ℤ ⊓
    ZLattice.stdEuclideanLattice m

lemma orthoLattice_def {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLattice Λ =
      (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))))ᗮ.restrictScalars ℤ ⊓
        ZLattice.stdEuclideanLattice m := by rfl

@[simp, grind =]
lemma mem_orthoLattice_iff {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ orthoLattice Λ ↔
      v ∈ (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))))ᗮ ∧
        v ∈ ZLattice.stdEuclideanLattice m := by
  rw [orthoLattice_def]
  exact Submodule.mem_inf

/-- Orthogonality characterization of `orthoLattice Λ`: `v ∈ Λ^⊥` iff `v ∈ ℤ^m` and `⟪v, w⟫ = 0`
for all `w ∈ Λ`. -/
theorem mem_orthoLattice_iff_inner_eq_zero {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ orthoLattice Λ ↔ v ∈ ZLattice.stdEuclideanLattice m ∧ ∀ w ∈ Λ, ⟪v, w⟫ = 0 := by
  rw [mem_orthoLattice_iff, and_comm]
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h w hw
    rw [real_inner_comm]
    exact h w (Submodule.subset_span hw)
  · intro h u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, v⟫ = 0)
      (fun w hw ↦ by rw [real_inner_comm]; exact h w hw)
      (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu

lemma orthoLattice_le_stdEuclideanLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLattice Λ ≤ ZLattice.stdEuclideanLattice m := by
  rw [orthoLattice_def]
  exact inf_le_right

/-- `orthoLattice Λ` always carries the discrete topology. -/
instance instDiscreteTopologyOrthoLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    DiscreteTopology (orthoLattice Λ) :=
  discreteTopology_of_le_stdEuclideanLattice (orthoLattice_le_stdEuclideanLattice Λ)

/-- `orthoLattice Λ` is finitely generated over `ℤ`. -/
instance instModuleFiniteOrthoLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Finite ℤ (orthoLattice Λ) :=
  module_finite_of_le_stdEuclideanLattice (orthoLattice_le_stdEuclideanLattice Λ)

/-- `orthoLattice Λ` is a free `ℤ`-module. -/
instance instModuleFreeOrthoLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Module.Free ℤ (orthoLattice Λ) :=
  module_free_of_le_stdEuclideanLattice (orthoLattice_le_stdEuclideanLattice Λ)

lemma orthoLattice_anti {m : ℕ} {Λ₁ Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (h : Λ₁ ≤ Λ₂) : orthoLattice Λ₂ ≤ orthoLattice Λ₁ :=
  fun _ hv ↦ mem_orthoLattice_iff_inner_eq_zero.mpr
    ⟨(mem_orthoLattice_iff_inner_eq_zero.mp hv).1,
      fun w hw ↦ (mem_orthoLattice_iff_inner_eq_zero.mp hv).2 w (h hw)⟩

/-- Every orthogonal lattice `Λ^⊥` is complete in `ℤ^m`. -/
theorem isCompleteIntLattice_orthoLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsCompleteIntLattice (orthoLattice Λ) := by
  rw [isCompleteIntLattice_iff]
  refine le_antisymm ?_ (le_completion (orthoLattice_le_stdEuclideanLattice Λ))
  intro x hx
  obtain ⟨hx_span, hxZ⟩ := mem_completion_iff.mp hx
  have hle : Submodule.span ℝ (orthoLattice Λ : Set (EuclideanSpace ℝ (Fin m))) ≤
      (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin m))))ᗮ :=
    Submodule.span_le.mpr fun y hy ↦ (mem_orthoLattice_iff.mp hy).1
  exact mem_orthoLattice_iff.mpr ⟨hle hx_span, hxZ⟩

/-- Orthogonal lattices are invariant under completion: `\overline{Λ^⊥} = Λ^⊥`. -/
@[simp]
theorem completion_orthoLattice {m : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    completion (orthoLattice Λ) = orthoLattice Λ :=
  isCompleteIntLattice_iff.mp (isCompleteIntLattice_orthoLattice Λ)

/-- Completion does not change the orthogonal lattice: `(\overline{Λ})^⊥ = Λ^⊥`. -/
@[simp]
theorem orthoLattice_completion {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    orthoLattice (completion Λ) = orthoLattice Λ := by
  rw [orthoLattice_def, orthoLattice_def, span_real_completion hΛ]

/-- For `Λ ≤ ℤ^m`, `Λ^{⊥_0} = Λ^⊥`. -/
theorem orthoLatticeModN_zero {m : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    orthoLatticeModN 0 Λ = orthoLattice Λ := by
  ext v
  rw [mem_orthoLatticeModN_iff_forall_mem hΛ, mem_orthoLattice_iff_inner_eq_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  simp

/-- The orthogonal lattice `Λ^⊥` is contained in `Λ^{⊥_N}` for every `N : ℤ`. -/
theorem orthoLattice_le_orthoLatticeModN {m : ℕ} (N : ℤ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLattice Λ ≤ orthoLatticeModN N Λ := by
  intro v hv
  obtain ⟨hvZ, hv_orth⟩ := mem_orthoLattice_iff_inner_eq_zero.mp hv
  refine mem_orthoLatticeModN_iff.mpr ⟨hvZ, fun w hw ↦ ?_⟩
  obtain ⟨-, hw_mod⟩ := mem_congruenceLattice_iff.mp hw
  obtain ⟨u, hu, hwu⟩ := memModN_iff.mp hw_mod
  obtain ⟨z, hz, hNz⟩ := (Submodule.mem_smul_pointwise_iff_exists (w - u) (N : ℝ)
    (ZLattice.stdEuclideanLattice m)).mp hwu
  obtain ⟨k, hk⟩ := exists_int_inner_of_mem_stdEuclideanLattice hvZ hz
  have hw_eq : w = u + (N : ℝ) • z := by rw [hNz]; abel
  refine ⟨k, ?_⟩
  rw [hw_eq, inner_add_right, hv_orth u hu, zero_add, real_inner_smul_right, hk]
  push_cast; ring

/-- If `Λ' ⊆ Λ (mod N)` with `Λ' ≤ ℤ^m`, then `Λ^⊥ ≤ (Λ')^{⊥_N}`. -/
theorem orthoLattice_le_orthoLatticeModN_of_sublatticeModN {m : ℕ} {N : ℤ}
    {Λ' Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ' : Λ' ≤ ZLattice.stdEuclideanLattice m) (h : SublatticeModN N Λ' Λ) :
    orthoLattice Λ ≤ orthoLatticeModN N Λ' :=
  (orthoLattice_le_orthoLatticeModN N Λ).trans (orthoLatticeModN_anti_of_sublatticeModN hΛ' h)

/-! ### Modular reduction `π_N : ℤ^m → (ℤ/kℤ)^m` and modular subgroups -/

/-- Natural projection `π_k : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ZMod k)` reducing coordinates
modulo `k`. -/
def intPiMod (k m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ZMod k) where
  toFun z i := (z i : ZMod k)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

lemma intPiMod_def (k m : ℕ) :
    (intPiMod k m : (Fin m → ℤ) → Fin m → ZMod k) = fun z i ↦ (z i : ZMod k) := by rfl

@[simp, grind =]
lemma intPiMod_apply (k m : ℕ) (z : Fin m → ℤ) (i : Fin m) :
    intPiMod k m z i = (z i : ZMod k) := by rfl

lemma intPiMod_surjective (k m : ℕ) : Function.Surjective (intPiMod k m) := by
  intro y
  choose z hz using fun i : Fin m ↦ ZMod.intCast_surjective (n := k) (y i)
  exact ⟨z, funext hz⟩

/-- Natural modular projection `π_k : ZLattice.stdEuclideanLattice m →ₗ[ℤ] (Fin m → ZMod k)`. -/
noncomputable def piMod (k m : ℕ) :
    ZLattice.stdEuclideanLattice m →ₗ[ℤ] (Fin m → ZMod k) :=
  (intPiMod k m).comp (intToEuclidLinearEquiv m).symm.toLinearMap

lemma piMod_def (k m : ℕ) :
    piMod k m = (intPiMod k m).comp (intToEuclidLinearEquiv m).symm.toLinearMap := by rfl

@[simp, grind =]
lemma piMod_apply (k m : ℕ) (v : ZLattice.stdEuclideanLattice m) (i : Fin m) :
    piMod k m v i = ((intToEuclidLinearEquiv m).symm v i : ZMod k) := by
  rw [piMod_def]
  rfl

@[simp]
lemma piMod_intToEuclid (k m : ℕ) (z : Fin m → ℤ) :
    piMod k m ⟨intToEuclid z, intToEuclid_mem_stdEuclideanLattice z⟩ = intPiMod k m z := by
  ext i
  simp [piMod_apply]

lemma piMod_surjective (k m : ℕ) : Function.Surjective (piMod k m) := by
  rw [piMod_def]
  exact (intPiMod_surjective k m).comp (intToEuclidLinearEquiv m).symm.surjective

lemma mem_ker_piMod_iff {k m : ℕ} {v : ZLattice.stdEuclideanLattice m} :
    v ∈ LinearMap.ker (piMod k m) ↔
      (v : EuclideanSpace ℝ (Fin m)) ∈ ((k : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m := by
  rw [LinearMap.mem_ker, mem_intCast_smul_stdEuclideanLattice_iff]
  constructor
  · intro hv i
    have hi : ((intToEuclidLinearEquiv m).symm v i : ZMod k) = 0 := by
      simpa [piMod_apply] using congrFun hv i
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hi
    refine ⟨q, ?_⟩
    have hv_i := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i)
      (intToEuclid_intToEuclidLinearEquiv_symm v)
    simp only [intToEuclid_apply] at hv_i
    rw [← hv_i, hq]
  · intro hv
    ext i
    obtain ⟨q, hq⟩ := hv i
    have hv_i := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i)
      (intToEuclid_intToEuclidLinearEquiv_symm v)
    simp only [intToEuclid_apply] at hv_i
    have hEq : (intToEuclidLinearEquiv m).symm v i = (k : ℤ) * q :=
      Int.cast_injective (α := ℝ) (by rw [hv_i, hq])
    rw [piMod_apply, hEq]
    simp

/-- Congruence lattice `S_k = π_k⁻¹(S) ⊆ ℤ^m` associated to a subgroup `S ≤ (ℤ/kℤ)^m`. -/
noncomputable def modSubgroupCongruenceLattice {m : ℕ} (k : ℕ)
    (S : Submodule ℤ (Fin m → ZMod k)) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (S.comap (piMod k m)).map (ZLattice.stdEuclideanLattice m).subtype

lemma modSubgroupCongruenceLattice_def {m : ℕ} (k : ℕ)
    (S : Submodule ℤ (Fin m → ZMod k)) :
    modSubgroupCongruenceLattice k S =
      (S.comap (piMod k m)).map (ZLattice.stdEuclideanLattice m).subtype := by rfl

@[simp, grind =]
lemma mem_modSubgroupCongruenceLattice_iff {m : ℕ} {k : ℕ}
    {S : Submodule ℤ (Fin m → ZMod k)} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ modSubgroupCongruenceLattice k S ↔
      ∃ hx : x ∈ ZLattice.stdEuclideanLattice m, piMod k m ⟨x, hx⟩ ∈ S := by
  rw [modSubgroupCongruenceLattice_def, Submodule.mem_map]
  constructor
  · rintro ⟨⟨y, hyZ⟩, hyS, rfl⟩
    exact ⟨hyZ, hyS⟩
  · rintro ⟨hxZ, hxS⟩
    exact ⟨⟨x, hxZ⟩, hxS, rfl⟩

lemma modSubgroupCongruenceLattice_le_stdEuclideanLattice {m : ℕ} (k : ℕ)
    (S : Submodule ℤ (Fin m → ZMod k)) :
    modSubgroupCongruenceLattice k S ≤ ZLattice.stdEuclideanLattice m :=
  fun _ hx ↦ (mem_modSubgroupCongruenceLattice_iff.mp hx).1

@[simp]
theorem congruenceLattice_modSubgroupCongruenceLattice {m : ℕ} (k : ℕ)
    (S : Submodule ℤ (Fin m → ZMod k)) :
    congruenceLattice (k : ℤ) (modSubgroupCongruenceLattice k S) =
      modSubgroupCongruenceLattice k S := by
  refine le_antisymm ?_
    (le_congruenceLattice (k : ℤ) (modSubgroupCongruenceLattice_le_stdEuclideanLattice k S))
  intro v hv
  obtain ⟨hvZ, hv_mod⟩ := mem_congruenceLattice_iff.mp hv
  obtain ⟨w, hw, hvw⟩ := memModN_iff.mp hv_mod
  obtain ⟨hwZ, hwS⟩ := mem_modSubgroupCongruenceLattice_iff.mp hw
  refine mem_modSubgroupCongruenceLattice_iff.mpr ⟨hvZ, ?_⟩
  have hker : (⟨v, hvZ⟩ : ZLattice.stdEuclideanLattice m) - ⟨w, hwZ⟩ ∈ LinearMap.ker (piMod k m) :=
    mem_ker_piMod_iff.mpr hvw
  have hpi : piMod k m ⟨v, hvZ⟩ = piMod k m ⟨w, hwZ⟩ := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    exact hker
  rwa [hpi]

/-- `k`-orthogonal lattice `S^{⊥_k} = (π_k⁻¹(S))^{⊥_k} ⊆ ℤ^m` associated to `S ≤ (ℤ/kℤ)^m`. -/
noncomputable def modSubgroupOrthoLattice {m : ℕ} (k : ℕ)
    (S : Submodule ℤ (Fin m → ZMod k)) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  orthoLatticeModN (k : ℤ) (modSubgroupCongruenceLattice k S)

lemma modSubgroupOrthoLattice_def {m : ℕ} (k : ℕ)
    (S : Submodule ℤ (Fin m → ZMod k)) :
    modSubgroupOrthoLattice k S =
      orthoLatticeModN (k : ℤ) (modSubgroupCongruenceLattice k S) := by rfl

/-- Direct modular dot-product characterization of `S^{⊥_k}`: `v ∈ S^{⊥_k}` iff `v ∈ ℤ^m` and
`π_k(v) ⬝ᵥ u = 0` in `ZMod k` for every `u ∈ S`. -/
theorem mem_modSubgroupOrthoLattice_iff {m : ℕ} {k : ℕ}
    {S : Submodule ℤ (Fin m → ZMod k)} {v : EuclideanSpace ℝ (Fin m)} :
    v ∈ modSubgroupOrthoLattice k S ↔
      ∃ hv : v ∈ ZLattice.stdEuclideanLattice m,
        ∀ u ∈ S, piMod k m ⟨v, hv⟩ ⬝ᵥ u = 0 := by
  rw [modSubgroupOrthoLattice_def, mem_orthoLatticeModN_iff,
    congruenceLattice_modSubgroupCongruenceLattice]
  constructor
  · rintro ⟨hvZ, hv⟩
    refine ⟨hvZ, fun u hu ↦ ?_⟩
    obtain ⟨w, rfl⟩ := piMod_surjective k m u
    obtain ⟨q, hq⟩ := hv w (mem_modSubgroupCongruenceLattice_iff.mpr ⟨w.2, hu⟩)
    set zv := (intToEuclidLinearEquiv m).symm ⟨v, hvZ⟩
    set zw := (intToEuclidLinearEquiv m).symm w
    have hinner : ((zv ⬝ᵥ zw : ℤ) : ℝ) = (((k : ℤ) * q : ℤ) : ℝ) := by
      rw [← inner_intToEuclid zv zw, intToEuclid_intToEuclidLinearEquiv_symm ⟨v, hvZ⟩,
        intToEuclid_intToEuclidLinearEquiv_symm w]
      exact hq
    have hdvd : (k : ℤ) ∣ zv ⬝ᵥ zw := ⟨q, Int.cast_injective hinner⟩
    have hdot : piMod k m ⟨v, hvZ⟩ ⬝ᵥ piMod k m w = ((zv ⬝ᵥ zw : ℤ) : ZMod k) := by
      simp [dotProduct, piMod_apply, zv, zw]
    rw [hdot]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mpr hdvd
  · rintro ⟨hvZ, hv⟩
    refine ⟨hvZ, fun w hw ↦ ?_⟩
    obtain ⟨hwZ, hwS⟩ := mem_modSubgroupCongruenceLattice_iff.mp hw
    have h0 := hv (piMod k m ⟨w, hwZ⟩) hwS
    set zv := (intToEuclidLinearEquiv m).symm ⟨v, hvZ⟩
    set zw := (intToEuclidLinearEquiv m).symm ⟨w, hwZ⟩
    have hdot : piMod k m ⟨v, hvZ⟩ ⬝ᵥ piMod k m ⟨w, hwZ⟩ = ((zv ⬝ᵥ zw : ℤ) : ZMod k) := by
      simp [dotProduct, piMod_apply, zv, zw]
    rw [hdot] at h0
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp h0
    refine ⟨q, ?_⟩
    have hinner : ⟪v, w⟫ = ((zv ⬝ᵥ zw : ℤ) : ℝ) := by
      rw [← inner_intToEuclid zv zw, intToEuclid_intToEuclidLinearEquiv_symm ⟨v, hvZ⟩,
        intToEuclid_intToEuclidLinearEquiv_symm ⟨w, hwZ⟩]
    rw [hinner, hq]

/-- Agreement between `congruenceLattice N Λ` and `modSubgroupCongruenceLattice` applied to the
modular image of `Λ` under `π_{|N|}`. -/
theorem modSubgroupCongruenceLattice_image_eq {m : ℕ} (N : ℤ)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) :
    modSubgroupCongruenceLattice N.natAbs
      ((Λ.submoduleOf (ZLattice.stdEuclideanLattice m)).map (piMod N.natAbs m)) =
      congruenceLattice N Λ := by
  have hsmul : ((N.natAbs : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m =
      (N : ℝ) • ZLattice.stdEuclideanLattice m := by
    rcases Int.natAbs_eq N with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      rw [Int.cast_neg, neg_smul_submodule]
  ext x
  rw [mem_modSubgroupCongruenceLattice_iff, mem_congruenceLattice_iff]
  constructor
  · rintro ⟨hxZ, hxmap⟩
    obtain ⟨w, hwΛ, hpi⟩ := Submodule.mem_map.mp hxmap
    refine ⟨hxZ, memModN_iff.mpr ⟨w.1, hwΛ, ?_⟩⟩
    have hker : (⟨x, hxZ⟩ : ZLattice.stdEuclideanLattice m) - w ∈
        LinearMap.ker (piMod N.natAbs m) := by
      rw [LinearMap.mem_ker, map_sub, hpi, sub_self]
    rw [← hsmul]
    exact mem_ker_piMod_iff.mp hker
  · rintro ⟨hxZ, hx_mod⟩
    obtain ⟨w, hwΛ, hxw⟩ := memModN_iff.mp hx_mod
    refine ⟨hxZ, Submodule.mem_map.mpr ⟨⟨w, hΛ hwΛ⟩, hwΛ, ?_⟩⟩
    have hker : (⟨x, hxZ⟩ : ZLattice.stdEuclideanLattice m) - ⟨w, hΛ hwΛ⟩ ∈
        LinearMap.ker (piMod N.natAbs m) :=
      mem_ker_piMod_iff.mpr (hsmul.symm ▸ hxw)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
    exact hker.symm

/-! ### Scaled duality and volume identities for `Λ_N` and `Λ^{⊥_N}` -/

/-- Scaling a full discrete lattice `L` in `EuclideanSpace ℝ (Fin m)` by a nonzero scalar `s`
multiplies its covolume by `|s|^m`. -/
theorem covolume_pointwise_smul {m : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : s ≠ 0) :
    let _ : DiscreteTopology (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :=
      ZLattice.discreteTopology_pointwise_smul L hs
    ZLattice.covolume (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) volume =
      |s| ^ m * ZLattice.covolume L volume := by
  classical
  have : DiscreteTopology (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :=
    ZLattice.discreteTopology_pointwise_smul L hs
  have : IsZLattice ℝ (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :=
    ZLattice.isZLattice_pointwise_smul L hs
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  have hcard : Fintype.card ι = m := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, finrank_euclideanSpace_fin]
  let e : L ≃ₗ[ℤ] (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :=
    { toFun := fun x ↦ ⟨s • (x : EuclideanSpace ℝ (Fin m)),
        Submodule.smul_mem_pointwise_smul x.1 s L x.2⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add s x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (by
        change s • (c • x.1) = c • (s • x.1)
        rw [smul_comm])
      invFun := fun y ↦ ⟨s⁻¹ • (y : EuclideanSpace ℝ (Fin m)), by
        obtain ⟨x, hx, hxy⟩ := (Submodule.mem_smul_pointwise_iff_exists y.1 s L).mp y.2
        rwa [← hxy, inv_smul_smul₀ hs]⟩
      left_inv := fun x ↦ Subtype.ext (inv_smul_smul₀ hs x.1)
      right_inv := fun y ↦ Subtype.ext (smul_inv_smul₀ hs y.1) }
  let bs : Module.Basis ι ℤ (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) := b.map e
  have hgram : Matrix.gram ℝ (fun i : ι ↦ (bs i : EuclideanSpace ℝ (Fin m))) =
      (s ^ 2) • Matrix.gram ℝ (fun i : ι ↦ (b i : EuclideanSpace ℝ (Fin m))) := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul, bs, Basis.map_apply]
    change ⟪s • (b i : EuclideanSpace ℝ (Fin m)), s • (b j : EuclideanSpace ℝ (Fin m))⟫ = _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hpow : (s ^ 2) ^ m = (|s| ^ m) ^ 2 := by
    rw [← sq_abs s, ← pow_mul, mul_comm 2 m, pow_mul]
  have hsq : ZLattice.covolume (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) volume ^ 2 =
      (|s| ^ m * ZLattice.covolume L volume) ^ 2 := by
    rw [ZLattice.covolume_sq_eq_det_gram _ bs, hgram, Matrix.det_smul, hcard,
      ← ZLattice.covolume_sq_eq_det_gram L b, hpow, mul_pow]
  have hpos1 : 0 ≤ ZLattice.covolume (s • L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) volume :=
    (ZLattice.covolume_pos _ volume).le
  have hpos2 : 0 ≤ |s| ^ m * ZLattice.covolume L volume :=
    mul_nonneg (pow_nonneg (abs_nonneg s) m) (ZLattice.covolume_pos L volume).le
  exact (pow_left_inj₀ hpos1 hpos2 two_ne_zero).mp hsq

/-- **Scaled duality of `Λ^{⊥_N}` and `Λ_N`**: for any nonzero `N : ℤ`,
`Λ^{⊥_N} = N • (Λ_N)^∨`. -/
theorem orthoLatticeModN_eq_smul_dual {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    orthoLatticeModN N Λ = (N : ℝ) • ZLattice.dual (congruenceLattice N Λ) := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  ext x
  rw [mem_orthoLatticeModN_iff, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨-, hx⟩
    refine ⟨(N : ℝ)⁻¹ • x, ZLattice.mem_dual.mpr fun w hw ↦ ?_, smul_inv_smul₀ hNR x⟩
    obtain ⟨k, hk⟩ := hx w hw
    exact ⟨k, by rw [real_inner_smul_left, hk, Int.cast_mul, inv_mul_cancel_left₀ hNR]⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨ZLattice.mem_stdEuclideanLattice_iff.mpr fun i ↦ ?_, fun w hw ↦ ?_⟩
    · let ei : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
      have hei : ei ∈ ZLattice.stdEuclideanLattice m :=
        ZLattice.mem_stdEuclideanLattice_iff.mpr fun j ↦ by
          by_cases hji : j = i <;> [exact ⟨1, by simp [ei, hji]⟩; exact ⟨0, by simp [ei, hji]⟩]
      have hNei : (N : ℝ) • ei ∈ congruenceLattice N Λ :=
        smul_stdEuclideanLattice_le_congruenceLattice N Λ
          (Submodule.smul_mem_pointwise_smul ei (N : ℝ) _ hei)
      obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp hy ((N : ℝ) • ei) hNei
      refine ⟨k, ?_⟩
      have hinner : ⟪y, (N : ℝ) • ei⟫ = ((N : ℝ) • y) i := by
        rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
        simp
      exact hinner ▸ hk
    · obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp hy w hw
      exact ⟨k, by rw [real_inner_smul_left, hk]; push_cast; ring⟩

/-- **Inverse scaled duality**: for any nonzero `N : ℤ`, `Λ_N = N • (Λ^{⊥_N})^∨`. -/
theorem congruenceLattice_eq_smul_dual {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    congruenceLattice N Λ = (N : ℝ) • ZLattice.dual (orthoLatticeModN N Λ) := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have := isZLattice_congruenceLattice hN Λ
  rw [orthoLatticeModN_eq_smul_dual hN Λ, ZLattice.dual_smul _ hNR,
    ZLattice.dual_dual (congruenceLattice N Λ), smul_smul, mul_inv_cancel₀ hNR, one_smul]

/-- **Duality volume product**: for any nonzero `N : ℤ`,
`covolume(Λ^{⊥_N}) * covolume(Λ_N) = |N|^m`. -/
theorem covolume_orthoLatticeModN_mul_congruenceLattice {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    ZLattice.covolume (orthoLatticeModN N Λ) volume *
      ZLattice.covolume (congruenceLattice N Λ) volume = |(N : ℝ)| ^ m := by
  have hNR : (N : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have := isZLattice_congruenceLattice hN Λ
  have hcov : ZLattice.covolume (orthoLatticeModN N Λ) volume =
      |(N : ℝ)| ^ m * (ZLattice.covolume (congruenceLattice N Λ) volume)⁻¹ := by
    rw [orthoLatticeModN_eq_smul_dual hN Λ,
      covolume_pointwise_smul (ZLattice.dual (congruenceLattice N Λ)) hNR,
      ZLattice.covolume_dual (congruenceLattice N Λ)]
  rw [hcov, mul_assoc,
    inv_mul_cancel₀ (ZLattice.covolume_pos (congruenceLattice N Λ) volume).ne', mul_one]

/-- **Sublattice-volume duality product**: for any nonzero `N : ℤ`,
`sublatticeVolume(Λ^{⊥_N}) * sublatticeVolume(Λ_N) = |N|^m`. -/
theorem sublatticeVolume_orthoLatticeModN_mul_congruenceLattice {m : ℕ} {N : ℤ} (hN : N ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    ZLattice.sublatticeCovolume (orthoLatticeModN N Λ) *
      ZLattice.sublatticeCovolume (congruenceLattice N Λ) = |(N : ℝ)| ^ m := by
  have := isZLattice_orthoLatticeModN hN Λ
  have := isZLattice_congruenceLattice hN Λ
  rw [ZLattice.sublatticeCovolume_eq_covolume, ZLattice.sublatticeCovolume_eq_covolume]
  exact covolume_orthoLatticeModN_mul_congruenceLattice hN Λ

/-- Integer column matrix `A ∈ ℤ^{m × n}` associated to a `ℤ`-basis `B : Basis (Fin n) ℤ Λ`
of an integer sublattice `Λ ≤ ℤ^m`. -/
noncomputable def basisIntMatrix {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (B : Module.Basis (Fin n) ℤ Λ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (intToEuclidLinearEquiv m).symm ⟨B j, hΛ (B j).2⟩ i

lemma basisIntMatrix_def {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (B : Module.Basis (Fin n) ℤ Λ) :
    basisIntMatrix hΛ B =
      Matrix.of fun i j ↦ (intToEuclidLinearEquiv m).symm ⟨B j, hΛ (B j).2⟩ i := by rfl

@[simp]
lemma intToEuclid_col_basisIntMatrix {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (B : Module.Basis (Fin n) ℤ Λ) (j : Fin n) :
    intToEuclid (fun i ↦ basisIntMatrix hΛ B i j) = (B j : EuclideanSpace ℝ (Fin m)) := by
  rw [basisIntMatrix_def]
  exact intToEuclid_intToEuclidLinearEquiv_symm ⟨B j, hΛ (B j).2⟩

private noncomputable def transposeMulModMap {m n : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) :
    ZLattice.stdEuclideanLattice m →ₗ[ℤ] (Fin n → ZMod k) where
  toFun v j := ((((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j : ℤ) : ZMod k)
  map_add' x y := by
    ext j
    simp [map_add, add_dotProduct]
  map_smul' c x := by
    ext j
    rw [map_smul, smul_dotProduct]
    simp [zsmul_eq_mul]

private lemma ker_transposeMulModMap {m n : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (B : Module.Basis (Fin n) ℤ Λ)
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ j : Fin n, intToEuclid (fun i ↦ A i j) = (B j : EuclideanSpace ℝ (Fin m)))
    (N : ℤ) :
    LinearMap.ker (transposeMulModMap N.natAbs A) =
      (orthoLatticeModN N Λ).submoduleOf (ZLattice.stdEuclideanLattice m) := by
  ext v
  rw [LinearMap.mem_ker]
  change transposeMulModMap N.natAbs A v = 0 ↔
    (v : EuclideanSpace ℝ (Fin m)) ∈ orthoLatticeModN N Λ
  rw [mem_orthoLatticeModN_iff_forall_mem hΛ]
  refine ⟨fun hv ↦ ⟨v.2, fun w hw ↦ ?_⟩, fun ⟨_, hv⟩ ↦ ?_⟩
  · let c := B.repr ⟨w, hw⟩
    have hw_sum : w = ∑ j : Fin n, (c j : ℝ) • (B j : EuclideanSpace ℝ (Fin m)) := by
      have hrepr := B.sum_repr ⟨w, hw⟩
      have hval := congrArg Subtype.val hrepr
      simpa only [Submodule.coe_sum, SetLike.val_smul, Int.cast_smul_eq_zsmul] using hval.symm
    have hbasis : ∀ j : Fin n, ∃ q : ℤ,
        ⟪(v : EuclideanSpace ℝ (Fin m)), (B j : EuclideanSpace ℝ (Fin m))⟫ =
          ((N * q : ℤ) : ℝ) := fun j ↦ by
      have hj : ((((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j : ℤ) : ZMod N.natAbs) =
          0 := congrFun hv j
      obtain ⟨q₀, hq₀⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mp hj
      have hdvd : N ∣ ((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j :=
        Int.natAbs_dvd.mp ⟨q₀, hq₀⟩
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨q, ?_⟩
      have hinner : ⟪(v : EuclideanSpace ℝ (Fin m)), (B j : EuclideanSpace ℝ (Fin m))⟫ =
          ((((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j : ℤ) : ℝ) := by
        rw [← inner_intToEuclid, intToEuclid_intToEuclidLinearEquiv_symm v, hA j]
      rw [hinner, hq]
    choose q hq using hbasis
    refine ⟨∑ j : Fin n, c j * q j, ?_⟩
    rw [hw_sum, inner_sum]
    simp only [real_inner_smul_right, hq, Int.cast_mul, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · ext j
    obtain ⟨q, hq⟩ := hv (B j : EuclideanSpace ℝ (Fin m)) (B j).2
    have hinner : ⟪(v : EuclideanSpace ℝ (Fin m)), (B j : EuclideanSpace ℝ (Fin m))⟫ =
        ((((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j : ℤ) : ℝ) := by
      rw [← inner_intToEuclid, intToEuclid_intToEuclidLinearEquiv_symm v, hA j]
    have hEq : ((intToEuclidLinearEquiv m).symm v) ⬝ᵥ (fun i ↦ A i j) = N * q :=
      Int.cast_injective (α := ℝ) (by simpa [hinner] using hq)
    have hdvd : (N.natAbs : ℤ) ∣ ((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j :=
      Int.natAbs_dvd.mpr ⟨q, hEq⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N.natAbs).mpr hdvd

/-- **Volume divisibility for `Λ^{⊥_N}`**: for any integer sublattice `Λ ≤ ℤ^m` of rank `n`
(`B : Basis (Fin n) ℤ Λ`) and nonzero `N : ℤ`, `covolume(Λ^{⊥_N})` is a natural number dividing
`|N|^n`. -/
theorem exists_dvd_covolume_orthoLatticeModN {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (B : Module.Basis (Fin n) ℤ Λ) {N : ℤ} (hN : N ≠ 0) :
    ∃ d : ℕ, d ∣ N.natAbs ^ n ∧ ZLattice.covolume (orthoLatticeModN N Λ) volume = d := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have := isZLattice_orthoLatticeModN hN Λ
  let A := basisIntMatrix hΛ B
  let φ := transposeMulModMap N.natAbs A
  have hker : LinearMap.ker φ =
      (orthoLatticeModN N Λ).submoduleOf (ZLattice.stdEuclideanLattice m) :=
    ker_transposeMulModMap hΛ B (intToEuclid_col_basisIntMatrix hΛ B) N
  have hvol : ZLattice.covolume (orthoLatticeModN N Λ) volume =
      (Nat.card (LinearMap.range φ) : ℝ) := by
    rw [← ZLattice.sublatticeCovolume_eq_covolume,
      ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank
        (orthoLatticeModN_le_stdEuclideanLattice N Λ)
        (by rw [finrank_orthoLatticeModN hN Λ, finrank_stdEuclideanLattice]),
      ZLattice.sublatticeCovolume_eq_covolume, covolume_stdEuclideanLattice, mul_one]
    congr 1
    let e := (Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℤ _)
      (by simpa using hker.symm)).trans φ.quotKerEquivRange
    exact Nat.card_congr e.toEquiv
  refine ⟨Nat.card (LinearMap.range φ), ?_, hvol⟩
  let H : Subgroup (Multiplicative (Fin n → ZMod N.natAbs)) :=
    AddSubgroup.toSubgroup (LinearMap.range φ).toAddSubgroup
  have hdvd : Nat.card H ∣ Nat.card (Multiplicative (Fin n → ZMod N.natAbs)) :=
    Subgroup.card_subgroup_dvd_card H
  have hcardH : Nat.card H = Nat.card (LinearMap.range φ) := rfl
  have hcardG : Nat.card (Multiplicative (Fin n → ZMod N.natAbs)) = N.natAbs ^ n := by
    change Nat.card (Fin n → ZMod N.natAbs) = N.natAbs ^ n
    simp [Nat.card_eq_fintype_card, ZMod.card]
  rwa [hcardH, hcardG] at hdvd

/-- **Volume divisibility for `Λ_N`**: for any integer sublattice `Λ ≤ ℤ^m` of rank `n`
(`B : Basis (Fin n) ℤ Λ`) and nonzero `N : ℤ`, `covolume(Λ_N)` is a natural number divisible by
`|N|^{m - n}`. -/
theorem exists_dvd_covolume_congruenceLattice {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (B : Module.Basis (Fin n) ℤ Λ) {N : ℤ} (hN : N ≠ 0) :
    ∃ c : ℕ, N.natAbs ^ (m - n) ∣ c ∧ ZLattice.covolume (congruenceLattice N Λ) volume = c := by
  have := isZLattice_congruenceLattice hN Λ
  have := isZLattice_orthoLatticeModN hN Λ
  obtain ⟨d, hd_dvd, hd_vol⟩ := exists_dvd_covolume_orthoLatticeModN hΛ B hN
  let c : ℕ := Nat.card (ZLattice.stdEuclideanLattice m ⧸
    (congruenceLattice N Λ).submoduleOf (ZLattice.stdEuclideanLattice m))
  have hc_vol : ZLattice.covolume (congruenceLattice N Λ) volume = c := by
    rw [← ZLattice.sublatticeCovolume_eq_covolume,
      ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank
        (congruenceLattice_le_stdEuclideanLattice N Λ)
        (by rw [finrank_congruenceLattice hN Λ, finrank_stdEuclideanLattice]),
      ZLattice.sublatticeCovolume_eq_covolume, covolume_stdEuclideanLattice, mul_one]
  have hprod := covolume_orthoLatticeModN_mul_congruenceLattice hN Λ
  rw [hd_vol, hc_vol, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hprod
  have hprodN : d * c = N.natAbs ^ m := by exact_mod_cast hprod
  have hnm : n ≤ m := by
    have := finrank_le_of_le_stdEuclideanLattice hΛ
    rwa [Module.finrank_eq_card_basis B, Fintype.card_fin] at this
  obtain ⟨q, hq⟩ := hd_dvd
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < d := hd_vol ▸ ZLattice.covolume_pos (orthoLatticeModN N Λ) volume
    exact_mod_cast this
  have hmul : d * c = d * (q * N.natAbs ^ (m - n)) := by
    calc d * c = N.natAbs ^ m := hprodN
      _ = N.natAbs ^ (n + (m - n)) := by rw [Nat.add_sub_of_le hnm]
      _ = N.natAbs ^ n * N.natAbs ^ (m - n) := pow_add _ _ _
      _ = d * (q * N.natAbs ^ (m - n)) := by rw [hq, mul_assoc]
  exact ⟨c, ⟨q, by rw [mul_comm]; exact Nat.eq_of_mul_eq_mul_left hd_pos hmul⟩, hc_vol⟩

/-- **Exact volume of `Λ^{⊥_N}` under invertible Gram matrix modulo `|N|`**: if `A ∈ ℤ^{m × n}`
is a basis matrix of `Λ ≤ ℤ^m` and `(Aᵀ * A) mod |N|` is invertible over `ZMod N.natAbs`, then
`covolume(Λ^{⊥_N}) = |N|^n`. -/
theorem covolume_orthoLatticeModN_of_isUnit_gram {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (B : Module.Basis (Fin n) ℤ Λ) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ j : Fin n, intToEuclid (fun i ↦ A i j) = (B j : EuclideanSpace ℝ (Fin m)))
    {N : ℤ} (hN : N ≠ 0)
    (hgram : IsUnit ((Aᵀ * A).map (Int.cast : ℤ → ZMod N.natAbs))) :
    ZLattice.covolume (orthoLatticeModN N Λ) volume = |(N : ℝ)| ^ n := by
  have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN⟩
  have := isZLattice_orthoLatticeModN hN Λ
  let φ := transposeMulModMap N.natAbs A
  have hker : LinearMap.ker φ =
      (orthoLatticeModN N Λ).submoduleOf (ZLattice.stdEuclideanLattice m) :=
    ker_transposeMulModMap hΛ B hA N
  obtain ⟨u, hu⟩ := hgram
  have hsurj : Function.Surjective φ := by
    intro y
    let wMod : Fin n → ZMod N.natAbs := u.inv.mulVec y
    choose z₀ hz₀ using fun j : Fin n ↦ ZMod.intCast_surjective (n := N.natAbs) (wMod j)
    let v : ZLattice.stdEuclideanLattice m :=
      ⟨intToEuclid (A.mulVec z₀), intToEuclid_mem_stdEuclideanLattice (A.mulVec z₀)⟩
    refine ⟨v, ?_⟩
    ext j
    have hφv : φ v j = (((A.mulVec z₀) ⬝ᵥ fun i ↦ A i j : ℤ) : ZMod N.natAbs) := by
      change ((((intToEuclidLinearEquiv m).symm v) ⬝ᵥ fun i ↦ A i j : ℤ) : ZMod N.natAbs) = _
      rw [show (intToEuclidLinearEquiv m).symm v = A.mulVec z₀ from
        intToEuclidLinearEquiv_symm_intToEuclid (A.mulVec z₀)]
    rw [hφv]
    have hdot : (A.mulVec z₀) ⬝ᵥ (fun i ↦ A i j) = ((Aᵀ * A).mulVec z₀) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot]
    have hcast : (((Aᵀ * A).mulVec z₀ j : ℤ) : ZMod N.natAbs) =
        (((Aᵀ * A).map (Int.cast : ℤ → ZMod N.natAbs)).mulVec wMod) j := by
      simp [Matrix.mulVec, dotProduct, hz₀]
    rw [hcast, ← hu, Matrix.mulVec_mulVec]
    have hmul : u.val * u.inv = 1 := u.val_inv
    rw [hmul, Matrix.one_mulVec]
  have hvol : ZLattice.covolume (orthoLatticeModN N Λ) volume =
      (Nat.card (Fin n → ZMod N.natAbs) : ℝ) := by
    rw [← ZLattice.sublatticeCovolume_eq_covolume,
      ZLattice.sublatticeCovolume_eq_mul_of_le_same_rank
        (orthoLatticeModN_le_stdEuclideanLattice N Λ)
        (by rw [finrank_orthoLatticeModN hN Λ, finrank_stdEuclideanLattice]),
      ZLattice.sublatticeCovolume_eq_covolume, covolume_stdEuclideanLattice, mul_one]
    congr 1
    let e := (Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℤ _)
      (by simpa using hker.symm)).trans
      (φ.quotKerEquivOfSurjective hsurj)
    exact Nat.card_congr e.toEquiv
  rw [hvol, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

/-- **Exact volume of `Λ_N` under invertible Gram matrix modulo `|N|`**: if `A ∈ ℤ^{m × n}` is a
basis matrix of `Λ ≤ ℤ^m` and `(Aᵀ * A) mod |N|` is invertible over `ZMod N.natAbs`, then
`covolume(Λ_N) = |N|^{m - n}`. -/
theorem covolume_congruenceLattice_of_isUnit_gram {m n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m)
    (B : Module.Basis (Fin n) ℤ Λ) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : ∀ j : Fin n, intToEuclid (fun i ↦ A i j) = (B j : EuclideanSpace ℝ (Fin m)))
    {N : ℤ} (hN : N ≠ 0)
    (hgram : IsUnit ((Aᵀ * A).map (Int.cast : ℤ → ZMod N.natAbs))) :
    ZLattice.covolume (congruenceLattice N Λ) volume = |(N : ℝ)| ^ (m - n) := by
  have hprod := covolume_orthoLatticeModN_mul_congruenceLattice hN Λ
  rw [covolume_orthoLatticeModN_of_isUnit_gram hΛ B hA hN hgram] at hprod
  have hnm : n ≤ m := by
    have := finrank_le_of_le_stdEuclideanLattice hΛ
    rwa [Module.finrank_eq_card_basis B, Fintype.card_fin] at this
  have hpos : (0 : ℝ) < |(N : ℝ)| ^ n := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hN)) n
  have hpow : |(N : ℝ)| ^ n * |(N : ℝ)| ^ (m - n) = |(N : ℝ)| ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hnm]
  exact mul_left_cancel₀ hpos.ne' (hprod.trans hpow.symm)

end Papers.arxiv_2111_05436
