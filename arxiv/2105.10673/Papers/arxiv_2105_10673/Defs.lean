module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Analysis.Sobolev.Duality.Divergence
public import PaperLib.Analysis.Sobolev.HDiv
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.SaddlePoint.Malkus

/-!
# Shared Definitions for `arXiv:2105.10673v1`: Continuous and Discrete Inf–Sup Stability

Core types, bilinear forms, norms, orthogonal complements, and normalized Boffi–Brezzi–Fortin
operators for V. Jain and M. Gerritsma, *"Estimation and numerical validation of inf-sup constant
for bilinear form `(p, div u)`"*, `arXiv:2105.10673v1`, built on `SobolevDiv.HDiv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Filter MeasureTheory Metric Module Set SobolevDiv TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-- Canonical Hilbert space `H(div; Ω)` recalled 1-to-1 from `SobolevDiv.HDiv`. -/
abbrev HDiv := @SobolevDiv.HDiv

section ContinuousDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

variable (mu Ω) in
/-- Continuous divergence bilinear form `b(p, u) = ⟪p, div u⟫_{L^2(Ω)}`. -/
@[expose] def divBilinForm :
    Lp ℝ 2 (mu.restrict (Ω : Set E)) →L[ℝ] SobolevDiv.HDiv mu Ω →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (SobolevDiv.HDiv mu Ω)
      (Lp ℝ 2 (mu.restrict (Ω : Set E))) ℝ).flip
    (SobolevDiv.HDiv.divL (mu := mu) (Ω := Ω))).comp
      (innerSL ℝ :
        Lp ℝ 2 (mu.restrict (Ω : Set E)) →L[ℝ] Lp ℝ 2 (mu.restrict (Ω : Set E)) →L[ℝ] ℝ)

@[simp, grind =]
theorem divBilinForm_apply (p : Lp ℝ 2 (mu.restrict (Ω : Set E))) (u : SobolevDiv.HDiv mu Ω) :
    divBilinForm mu Ω p u = ⟪p, SobolevDiv.HDiv.div u⟫_ℝ := rfl

@[simp, grind =]
theorem divBilinForm_flip_apply (u : SobolevDiv.HDiv mu Ω)
    (p : Lp ℝ 2 (mu.restrict (Ω : Set E))) :
    (divBilinForm mu Ω).flip u p = ⟪p, SobolevDiv.HDiv.div u⟫_ℝ := rfl

variable (mu Ω) in
/-- Divergence-free submodule `K = ker(div) ≤ H(div; Ω)`. -/
@[expose] def hDivKer : Submodule ℝ (SobolevDiv.HDiv mu Ω) :=
  LinearMap.ker (SobolevDiv.HDiv.divL (mu := mu) (Ω := Ω)).toLinearMap

@[simp, grind =]
theorem mem_hDivKer_iff {u : SobolevDiv.HDiv mu Ω} :
    u ∈ hDivKer mu Ω ↔ SobolevDiv.HDiv.div u = 0 := Iff.rfl

/-- Reduced divergence seminorm `‖u‖_{K^⊥} = ‖div u‖_{L^2(Ω)}` on `H(div; Ω)`. -/
@[expose] def hDivReducedNorm (u : SobolevDiv.HDiv mu Ω) : ℝ := ‖SobolevDiv.HDiv.div u‖

theorem hDivReducedNorm_def (u : SobolevDiv.HDiv mu Ω) :
    hDivReducedNorm u = ‖SobolevDiv.HDiv.div u‖ := rfl

@[simp, grind =]
theorem hDivReducedNorm_zero : hDivReducedNorm (0 : SobolevDiv.HDiv mu Ω) = 0 := by
  simp [hDivReducedNorm_def]

@[simp, grind =]
theorem hDivReducedNorm_neg (u : SobolevDiv.HDiv mu Ω) :
    hDivReducedNorm (-u) = hDivReducedNorm u := by
  simp [hDivReducedNorm_def]

@[simp, grind =]
theorem hDivReducedNorm_smul (c : ℝ) (u : SobolevDiv.HDiv mu Ω) :
    hDivReducedNorm (c • u) = |c| * hDivReducedNorm u := by
  simp [hDivReducedNorm_def, norm_smul, Real.norm_eq_abs]

variable (mu Ω) in
/-- Orthogonal complement `(ker div)ᗮ` in `H(div; Ω)` equipped with the reduced Hilbert norm
`‖u‖_{K^⊥} = ‖div u‖_{L^2(Ω)}`. -/
@[ext]
structure HDivKerOrthReduced where
  /-- Underlying element of `(hDivKer mu Ω)ᗮ`. -/
  toKerOrth : (hDivKer mu Ω)ᗮ

instance : Zero (HDivKerOrthReduced mu Ω) := ⟨⟨0⟩⟩
instance : Add (HDivKerOrthReduced mu Ω) := ⟨fun u v ↦ ⟨u.1 + v.1⟩⟩
instance : Neg (HDivKerOrthReduced mu Ω) := ⟨fun u ↦ ⟨-u.1⟩⟩
instance : Sub (HDivKerOrthReduced mu Ω) := ⟨fun u v ↦ ⟨u.1 - v.1⟩⟩
instance : SMul ℕ (HDivKerOrthReduced mu Ω) := ⟨fun n u ↦ ⟨n • u.1⟩⟩
instance : SMul ℤ (HDivKerOrthReduced mu Ω) := ⟨fun n u ↦ ⟨n • u.1⟩⟩
instance : SMul ℝ (HDivKerOrthReduced mu Ω) := ⟨fun c u ↦ ⟨c • u.1⟩⟩

@[simp, grind =] theorem HDivKerOrthReduced.toKerOrth_zero :
    (0 : HDivKerOrthReduced mu Ω).toKerOrth = 0 := rfl
@[simp, grind =] theorem HDivKerOrthReduced.toKerOrth_add (u v : HDivKerOrthReduced mu Ω) :
    (u + v).toKerOrth = u.toKerOrth + v.toKerOrth := rfl
@[simp, grind =] theorem HDivKerOrthReduced.toKerOrth_neg (u : HDivKerOrthReduced mu Ω) :
    (-u).toKerOrth = -u.toKerOrth := rfl
@[simp, grind =] theorem HDivKerOrthReduced.toKerOrth_sub (u v : HDivKerOrthReduced mu Ω) :
    (u - v).toKerOrth = u.toKerOrth - v.toKerOrth := rfl
@[simp, grind =] theorem HDivKerOrthReduced.toKerOrth_smul (c : ℝ) (u : HDivKerOrthReduced mu Ω) :
    (c • u).toKerOrth = c • u.toKerOrth := rfl

instance : AddCommGroup (HDivKerOrthReduced mu Ω) :=
  Function.Injective.addCommGroup HDivKerOrthReduced.toKerOrth
    (fun _ _ h ↦ HDivKerOrthReduced.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (HDivKerOrthReduced mu Ω) :=
  Function.Injective.module ℝ ⟨⟨HDivKerOrthReduced.toKerOrth, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ HDivKerOrthReduced.ext h) fun _ _ ↦ rfl

/-- Linear weak-divergence map `HDivKerOrthReduced mu Ω →ₗ[ℝ] L^2(Ω)`. -/
@[expose] def HDivKerOrthReduced.divₗ :
    HDivKerOrthReduced mu Ω →ₗ[ℝ] Lp ℝ 2 (mu.restrict (Ω : Set E)) where
  toFun u := SobolevDiv.HDiv.div u.toKerOrth.1
  map_add' u v := map_add (SobolevDiv.HDiv.divL (mu := mu) (Ω := Ω)) u.toKerOrth.1 v.toKerOrth.1
  map_smul' c u := map_smul (SobolevDiv.HDiv.divL (mu := mu) (Ω := Ω)) c u.toKerOrth.1

@[simp, grind =]
theorem HDivKerOrthReduced.divₗ_apply (u : HDivKerOrthReduced mu Ω) :
    HDivKerOrthReduced.divₗ u = SobolevDiv.HDiv.div u.toKerOrth.1 := rfl

theorem HDivKerOrthReduced.divₗ_injective :
    Function.Injective (HDivKerOrthReduced.divₗ (mu := mu) (Ω := Ω)) := by
  intro u v huv
  have h0 : SobolevDiv.HDiv.divL (u.toKerOrth.1 - v.toKerOrth.1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact huv
  exact sub_eq_zero.mp (HDivKerOrthReduced.ext
    (Subtype.ext (inner_self_eq_zero.mp ((u - v).toKerOrth.2 _ h0))))

instance : NormedAddCommGroup (HDivKerOrthReduced mu Ω) :=
  NormedAddCommGroup.induced (HDivKerOrthReduced mu Ω) (Lp ℝ 2 (mu.restrict (Ω : Set E)))
    (HDivKerOrthReduced.divₗ (mu := mu) (Ω := Ω)) HDivKerOrthReduced.divₗ_injective

instance : NormedSpace ℝ (HDivKerOrthReduced mu Ω) :=
  NormedSpace.induced ℝ (HDivKerOrthReduced mu Ω) (Lp ℝ 2 (mu.restrict (Ω : Set E)))
    (HDivKerOrthReduced.divₗ (mu := mu) (Ω := Ω))

instance : InnerProductSpace ℝ (HDivKerOrthReduced mu Ω) :=
  InnerProductSpace.induced (HDivKerOrthReduced.divₗ (mu := mu) (Ω := Ω))

theorem HDivKerOrthReduced.norm_def (u : HDivKerOrthReduced mu Ω) :
    ‖u‖ = hDivReducedNorm u.toKerOrth.1 := rfl

/-- Repaired `` quadratic identity: `‖u‖_{K^⊥}^2 = ‖div u‖_{L^2(Ω)}^2`. -/
theorem HDivKerOrthReduced.norm_sq_eq (u : HDivKerOrthReduced mu Ω) :
    ‖u‖ ^ 2 = ‖SobolevDiv.HDiv.div u.toKerOrth.1‖ ^ 2 := rfl

@[simp, grind =]
theorem HDivKerOrthReduced.inner_apply (u v : HDivKerOrthReduced mu Ω) :
    ⟪u, v⟫_ℝ = ⟪SobolevDiv.HDiv.div u.toKerOrth.1, SobolevDiv.HDiv.div v.toKerOrth.1⟫_ℝ := rfl

/-- Canonical linear isometry `div : (K^⊥, ‖·‖_{K^⊥}) →ₗᵢ[ℝ] L^2(Ω)`. -/
@[expose] def HDivKerOrthReduced.divₗᵢ :
    HDivKerOrthReduced mu Ω →ₗᵢ[ℝ] Lp ℝ 2 (mu.restrict (Ω : Set E)) :=
  { HDivKerOrthReduced.divₗ (mu := mu) (Ω := Ω) with norm_map' := fun _ ↦ rfl }

@[simp, grind =]
theorem HDivKerOrthReduced.divₗᵢ_apply (u : HDivKerOrthReduced mu Ω) :
    HDivKerOrthReduced.divₗᵢ u = SobolevDiv.HDiv.div u.toKerOrth.1 := rfl

variable (mu Ω) in
/-- Divergence bilinear form restricted to `(ker div)ᗮ` with reduced norm `‖u‖_{K^⊥}`. -/
@[expose] def divReducedBilinForm :
    Lp ℝ 2 (mu.restrict (Ω : Set E)) →L[ℝ] HDivKerOrthReduced mu Ω →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (HDivKerOrthReduced mu Ω)
      (Lp ℝ 2 (mu.restrict (Ω : Set E))) ℝ).flip
    (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω)).toContinuousLinearMap).comp
      (innerSL ℝ :
        Lp ℝ 2 (mu.restrict (Ω : Set E)) →L[ℝ] Lp ℝ 2 (mu.restrict (Ω : Set E)) →L[ℝ] ℝ)

@[simp, grind =]
theorem divReducedBilinForm_apply (p : Lp ℝ 2 (mu.restrict (Ω : Set E)))
    (u : HDivKerOrthReduced mu Ω) :
    divReducedBilinForm mu Ω p u = divBilinForm mu Ω p u.toKerOrth.1 := rfl

end ContinuousDefs

/-- Open planar square `(0, L)^2 ⊂ ℝ^2` (interiors of benchmark domains `[0,1]^2`, `[0,2]^2`). -/
@[expose] def squareDomain (L : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < L}
  is_open' := by
    have hEq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < L} =
        ⋂ i : Fin 2, (EuclideanSpace.proj i) ⁻¹' Ioo (0 : ℝ) L := by
      ext x; simp [mem_Ioo]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

@[simp, grind =]
theorem mem_squareDomain_iff {L : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareDomain L ↔ ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < L := Iff.rfl

section DiscreteDefs

open Matrix
open scoped MatrixOrder

/-- Discrete velocity divergence Gram matrix `E21ᵀ * M2 * E21`. -/
@[expose] def divGramMatrix {m : Type*} [Fintype m] {n : Type*} (E21 : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) : Matrix n n ℝ := E21ᵀ * M2 * E21

/-- Reduced discrete velocity seminorm `‖u‖_{K^⊥} = √(uᵀ E21ᵀ M2 E21 u)` (``). -/
@[expose] def reducedVelNorm {m n : Type*} [Fintype m] [Fintype n] (E21 : Matrix m n ℝ)
    (M2 : Matrix m m ℝ) (u : n → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ (divGramMatrix E21 M2 *ᵥ u))

/-- Full discrete `H(div)` velocity norm `√(uᵀ (M1 + E21ᵀ M2 E21) u)` (Section 2, line 250). -/
@[expose] def fullHDivVelNorm {m n : Type*} [Fintype m] [Fintype n] (M1 : Matrix n n ℝ)
    (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (u : n → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ ((M1 + divGramMatrix E21 M2) *ᵥ u))

/-- Dual discrete pressure norm `‖p‖_{L²} = √(pᵀ M2⁻¹ p)` (``). -/
@[expose] def dualPresNorm {m : Type*} [Fintype m] [DecidableEq m] (M2 : Matrix m m ℝ)
    (p : m → ℝ) : ℝ :=
  Real.sqrt (p ⬝ᵥ (M2⁻¹ *ᵥ p))

/-- Discrete reduced-norm inf–sup Rayleigh quotient (``). -/
@[expose] def reducedInfSupQuot {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (p : m → ℝ) (u : n → ℝ) : ℝ :=
  (u ⬝ᵥ (E21ᵀ *ᵥ p)) / (reducedVelNorm E21 M2 u * dualPresNorm M2 p)

/-- Discrete reduced-norm inf–sup constant `β` (``). -/
@[expose] def reducedInfSupConst {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (W : Matrix n n ℝ) : ℝ :=
  sInf (Set.range fun p : {p : m → ℝ // p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ p ≠ 0} ↦
    sSup (Set.range fun u : {u : n → ℝ // u ∈ weightedOrthKer E21 W ∧ u ≠ 0} ↦
      reducedInfSupQuot E21 M2 p.1 u.1))

/-- Un-repaired full `H(div)` discrete inf–sup Rayleigh quotient. -/
@[expose] def fullHDivInfSupQuot {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M1 : Matrix n n ℝ) (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) (p : m → ℝ) (u : n → ℝ) : ℝ :=
  (u ⬝ᵥ (E21ᵀ *ᵥ p)) / (fullHDivVelNorm M1 E21 M2 u * dualPresNorm M2 p)

/-- Discrete inf–sup constant with respect to the full `H(div)` velocity norm. -/
@[expose] def fullHDivInfSupConst {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M1 : Matrix n n ℝ) (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) : ℝ :=
  algInfSup E21 (M1 + divGramMatrix E21 M2) M2⁻¹

/-- Conforming finite-dimensional mixed subspaces `D(Ω) ≤ H(div; Ω)` and `S̃(Ω) ≤ L^2(Ω)` with
degree-of-freedom maps `N^1` and `Ñ^0` and mass/incidence matrices `(M1, M2, E21)` (Section 2,
lines 237–260). -/
structure ConformingMixedDofSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (mu : Measure E)
    [mu.IsAddHaarMeasure] (Ω : Opens E) (m n : Type*) [Fintype m] [DecidableEq m]
    [Fintype n] where
  /-- Conforming velocity subspace `D(Ω) ≤ H(div; Ω)`. -/
  velSpace : Submodule ℝ (SobolevDiv.HDiv mu Ω)
  /-- Conforming dual pressure subspace `S̃(Ω) ≤ L^2(Ω)`. -/
  presSpace : Submodule ℝ (Lp ℝ 2 (mu.restrict (Ω : Set E)))
  /-- Degree-of-freedom coordinate isomorphism `N^1 : D(Ω) ≃ₗ[ℝ] (n → ℝ)`. -/
  dofVel : velSpace ≃ₗ[ℝ] (n → ℝ)
  /-- Degree-of-freedom coordinate isomorphism `Ñ^0 : S̃(Ω) ≃ₗ[ℝ] (m → ℝ)`. -/
  dofPres : presSpace ≃ₗ[ℝ] (m → ℝ)
  /-- Primal 1-form velocity mass matrix `M^{(1)}`. -/
  M1 : Matrix n n ℝ
  /-- Primal 2-form mass matrix `M^{(2)}`. -/
  M2 : Matrix m m ℝ
  /-- Discrete incidence divergence matrix `E^{2,1}`. -/
  E21 : Matrix m n ℝ
  /-- Exact pairing representation `(p, div u)_{L^2} = Ñ^0(p)^⊤ E^{2,1} N^1(u)`. -/
  pairing_eq : ∀ (p : presSpace) (u : velSpace),
    divBilinForm mu Ω p.1 u.1 = (dofPres p) ⬝ᵥ (E21 *ᵥ (dofVel u))
  /-- Exact pressure norm representation `‖p‖_{L^2} = dualPresNorm M2 (Ñ^0(p))`. -/
  presNorm_eq : ∀ p : presSpace, ‖p.1‖ = dualPresNorm M2 (dofPres p)
  /-- Exact reduced divergence norm `‖div u‖_{L^2} = reducedVelNorm E21 M2 (N^1(u))`. -/
  reducedNorm_eq : ∀ u : velSpace, hDivReducedNorm u.1 = reducedVelNorm E21 M2 (dofVel u)
  /-- Exact full `H(div)` norm `‖u‖_{H(div)} = fullHDivVelNorm M1 E21 M2 (N^1(u))`. -/
  fullNorm_eq : ∀ u : velSpace, ‖u.1‖ = fullHDivVelNorm M1 E21 M2 (dofVel u)

/-- Symmetric positive-semidefinite square root `S_x = (E21ᵀ * M2 * E21)^{1/2}` (Eq. (9)). -/
@[expose] def matrixSx {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) : Matrix n n ℝ :=
  CFC.sqrt (divGramMatrix E21 M2)

theorem matrixSx_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (E21 : Matrix m n ℝ) (M2 : Matrix m m ℝ) :
    matrixSx E21 M2 = CFC.sqrt (divGramMatrix E21 M2) := rfl

/-- Symmetric positive-definite inverse square root `S_y = M2^{-1/2}` (Eq. (10)). -/
@[expose] def matrixSy {m : Type*} [Fintype m] [DecidableEq m] {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) : Matrix m m ℝ := hM2.invSqrt

theorem matrixSy_def {m : Type*} [Fintype m] [DecidableEq m] {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) : matrixSy hM2 = hM2.invSqrt := rfl

/-- Moore–Penrose normalized Boffi matrix `M = S_y⁻¹ * E21 * S_x⁺` (``). -/
@[expose] def boffiMatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) : Matrix m n ℝ :=
  (matrixSy hM2)⁻¹ * E21 * (matrixSx E21 M2).hermitianPseudoInverse

theorem boffiMatrix_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    boffiMatrix E21 hM2 =
      (matrixSy hM2)⁻¹ * E21 * (matrixSx E21 M2).hermitianPseudoInverse := rfl

/-- Numeric inf–sup constant `β_h` (``). -/
@[expose] def numericInfSupConst {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) : ℝ :=
  (boffiMatrix E21 hM2).toEuclideanLin.toContinuousLinearMap.smallestNonzeroSingularValue

theorem numericInfSupConst_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ} (hM2 : M2.PosDef) :
    numericInfSupConst E21 hM2 =
      (boffiMatrix E21 hM2).toEuclideanLin.toContinuousLinearMap.smallestNonzeroSingularValue :=
  rfl

/-- Euclidean kernel-orthogonal inf–sup constant of `A : Matrix m n ℝ`
(``). -/
@[expose] def euclideanInfSupConst {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  sInf (Set.range fun y : {y : EuclideanSpace ℝ m //
      y ∈ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ ∧ y ≠ 0} ↦
    sSup (Set.range fun x : {x : EuclideanSpace ℝ n //
        x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ x ≠ 0} ↦
      ⟪y.1, A.toEuclideanLin x.1⟫_ℝ / (‖x.1‖ * ‖y.1‖)))

theorem euclideanInfSupConst_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    euclideanInfSupConst A =
      sInf (Set.range fun y : {y : EuclideanSpace ℝ m //
          y ∈ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ ∧ y ≠ 0} ↦
        sSup (Set.range fun x : {x : EuclideanSpace ℝ n //
            x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ x ≠ 0} ↦
          ⟪y.1, A.toEuclideanLin x.1⟫_ℝ / (‖x.1‖ * ‖y.1‖))) := rfl

end DiscreteDefs

end Papers.arxiv_2105_10673
