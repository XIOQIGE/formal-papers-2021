module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Core Definitions for First-Order Symmetric Hyperbolic Systems on Cylinders

Defines the space-time cylinder `Q = Ω × (0, T)`, coordinate directional derivatives `∂₀ = ∂_t`
and `∂_k = ∂_{x_k}`, regularity predicates `C¹(closure Q)` and `L^∞(Q)`, the vector Sobolev space
`H¹(Q; ℝ^N)`, the first-order symmetric hyperbolic operator `L`, the characteristic boundary sets
`∂Ω_+(t)` and `∂Ω_-(t)`, and the Carleman/observability coercivity hypotheses from §1 of
Floridia–Takase–Yamamoto (`arXiv:2110.12465`).

Note on `(1.2)`: the source defines `∂Ω_+(t)` with `for all v ∈ ℝ^N`, omitting `v ≠ 0`; we
formalize the intended positive-definiteness condition `v ≠ 0` (logged in
`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix

section SpaceTimeCylinder

/-- Space-time ambient Hilbert space `ℝ^d × ℝ` equipped with the `ℓ²` product norm so `(x, t)`
coordinates carry `MeasureSpace`, `IsAddHaarMeasure volume`, and `InnerProductSpace ℝ`. -/
abbrev SpaceTime (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Construct a space-time point `(x, t)` in `SpaceTime d`. -/
def mkST {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : SpaceTime d :=
  WithLp.toLp 2 (x, t)

theorem mkST_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mkST x t = WithLp.toLp 2 (x, t) := by rw [mkST]

@[simp]
theorem mkST_fst {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (mkST x t).fst = x := by rw [mkST_def]; rfl

@[simp]
theorem mkST_snd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (mkST x t).snd = t := by rw [mkST_def]; rfl

@[simp]
theorem mkST_fst_snd {d : ℕ} (z : SpaceTime d) :
    mkST z.fst z.snd = z := by
  rw [mkST_def]
  exact WithLp.ofLp_injective 2 rfl

@[simp]
theorem mkST_add {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    mkST (x₁ + x₂) (t₁ + t₂) = mkST x₁ t₁ + mkST x₂ t₂ := by
  simp only [mkST_def]; rfl

@[simp]
theorem mkST_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    mkST (c • x) (c * t) = c • mkST x t := by
  simp only [mkST_def]; rfl

@[simp]
theorem mkST_zero {d : ℕ} :
    mkST (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  simp only [mkST_def]; rfl

theorem inner_mkST {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (t₁ t₂ : ℝ) :
    ⟪mkST x₁ t₁, mkST x₂ t₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + t₁ * t₂ := by
  simp only [mkST_def, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Underlying set `Ω × (0, T)` inside `SpaceTime d`. -/
def cylOpenSet {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) : Set (SpaceTime d) :=
  WithLp.ofLp ⁻¹' (Ω ×ˢ Ioo 0 T)

theorem cylOpenSet_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    cylOpenSet Ω T = WithLp.ofLp ⁻¹' (Ω ×ˢ Ioo 0 T) := by rw [cylOpenSet]

@[simp]
theorem mem_cylOpenSet_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {z : SpaceTime d} :
    z ∈ cylOpenSet Ω T ↔ z.fst ∈ Ω ∧ 0 < z.snd ∧ z.snd < T := by
  rw [cylOpenSet_def]
  simp [mem_preimage, mem_prod, mem_Ioo]

theorem mkST_mem_cylOpenSet_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    mkST x t ∈ cylOpenSet Ω T ↔ x ∈ Ω ∧ 0 < t ∧ t < T := by
  simp

theorem isOpen_cylOpenSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (T : ℝ) : IsOpen (cylOpenSet Ω T) := by
  rw [cylOpenSet_def]
  exact (hΩ.prod isOpen_Ioo).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).continuous

/-- The open space-time cylinder `Q = Ω × (0, T) : Opens (SpaceTime d)`. -/
def cylOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ) :
    Opens (SpaceTime d) :=
  ⟨cylOpenSet Ω T, isOpen_cylOpenSet hΩ T⟩

theorem cylOpen_def {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ) :
    cylOpen hΩ T = ⟨cylOpenSet Ω T, isOpen_cylOpenSet hΩ T⟩ := by rw [cylOpen]

@[simp]
theorem coe_cylOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ) :
    (cylOpen hΩ T : Set (SpaceTime d)) = cylOpenSet Ω T := by rw [cylOpen_def]; rfl

/-- Standard coordinate directions in `SpaceTime d`: `k = 0` is the time direction `(0, 1)`
corresponding to `∂₀ = ∂_t`, and `k = j.succ` (`j : Fin d`) is the spatial coordinate direction
`(e_j, 0)` corresponding to `∂_{j+1} = ∂_{x_{j+1}}`. -/
def stDir {d : ℕ} (k : Fin (d + 1)) : SpaceTime d :=
  Fin.cases (mkST 0 1) (fun j => mkST (EuclideanSpace.single j 1) 0) k

theorem stDir_def {d : ℕ} (k : Fin (d + 1)) :
    stDir k = Fin.cases (mkST 0 1) (fun j => mkST (EuclideanSpace.single j 1) 0) k := by
  rw [stDir]

@[simp]
theorem stDir_zero {d : ℕ} :
    (stDir 0 : SpaceTime d) = mkST 0 1 := by rw [stDir_def]; rfl

@[simp]
theorem stDir_succ {d : ℕ} (j : Fin d) :
    stDir j.succ = mkST (EuclideanSpace.single j 1) 0 := by rw [stDir_def]; rfl

@[simp]
theorem norm_stDir {d : ℕ} (k : Fin (d + 1)) :
    ‖stDir k‖ = 1 := by
  induction k using Fin.cases with
  | zero =>
    have hsq : ‖(stDir 0 : SpaceTime d)‖ ^ 2 = 1 := by
      rw [stDir_zero, mkST_def, WithLp.prod_norm_sq_eq_of_L2]
      simp
    exact sq_eq_one_iff.mp hsq |>.resolve_right (by linarith [norm_nonneg (stDir 0 : SpaceTime d)])
  | succ j =>
    have hsq : ‖stDir j.succ‖ ^ 2 = 1 := by
      rw [stDir_succ, mkST_def, WithLp.prod_norm_sq_eq_of_L2]
      simp
    exact sq_eq_one_iff.mp hsq |>.resolve_right (by linarith [norm_nonneg (stDir j.succ)])

theorem inner_stDir_eq {d : ℕ} (z : SpaceTime d) :
    ⟪z, stDir 0⟫_ℝ = z.snd ∧ ∀ j : Fin d, ⟪z, stDir j.succ⟫_ℝ = z.fst j := by
  refine ⟨?_, fun j => ?_⟩
  · conv_lhs => rw [← mkST_fst_snd z, stDir_zero, inner_mkST]
    simp
  · conv_lhs => rw [← mkST_fst_snd z, stDir_succ, inner_mkST]
    simp [EuclideanSpace.inner_single_right]

theorem inner_stDir_zero {d : ℕ} (z : SpaceTime d) :
    ⟪z, stDir 0⟫_ℝ = z.snd :=
  (inner_stDir_eq z).1

theorem inner_stDir_succ {d : ℕ} (z : SpaceTime d) (j : Fin d) :
    ⟪z, stDir j.succ⟫_ℝ = z.fst j :=
  (inner_stDir_eq z).2 j

theorem inner_stDir_self {d : ℕ} (k₁ k₂ : Fin (d + 1)) :
    ⟪(stDir k₁ : SpaceTime d), stDir k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
  induction k₁ using Fin.cases <;> induction k₂ using Fin.cases
  · rw [stDir_zero, inner_mkST]
    simp
  · rw [stDir_zero, stDir_succ, inner_mkST]
    simp [(Fin.succ_ne_zero _).symm]
  · rw [stDir_succ, stDir_zero, inner_mkST]
    simp [Fin.succ_ne_zero]
  · rename_i i j
    rw [inner_stDir_succ, stDir_succ, mkST_fst, PiLp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]

theorem norm_sq_eq_sum_inner_stDir {d : ℕ} (z : SpaceTime d) :
    ‖z‖ ^ 2 = ∑ k : Fin (d + 1), ⟪z, stDir k⟫_ℝ ^ 2 := by
  rw [Fin.sum_univ_succ]
  conv_lhs => rw [← mkST_fst_snd z, mkST_def, WithLp.prod_norm_sq_eq_of_L2]
  simp only [inner_stDir_zero, inner_stDir_succ, Real.norm_eq_abs, sq_abs]
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs, add_comm]

theorem inner_eq_sum_stDir {d : ℕ} (v w : SpaceTime d) :
    ⟪v, w⟫_ℝ = ∑ k : Fin (d + 1), ⟪v, stDir k⟫_ℝ * ⟪w, stDir k⟫_ℝ := by
  rw [Fin.sum_univ_succ]
  conv_lhs => rw [← mkST_fst_snd v, ← mkST_fst_snd w, inner_mkST]
  simp only [inner_stDir_zero, inner_stDir_succ, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end SpaceTimeCylinder

section RegularityAndOperators

/-- A function belongs to `C¹(closure S)` when it is `C¹` on an open neighborhood of
`closure S`. -/
def IsC1OnClosure {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) : Prop :=
  ∃ W : Set E, IsOpen W ∧ closure S ⊆ W ∧ ContDiffOn ℝ 1 f W

theorem isC1OnClosure_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) :
    IsC1OnClosure S f = ∃ W : Set E, IsOpen W ∧ closure S ⊆ W ∧ ContDiffOn ℝ 1 f W := by
  rw [IsC1OnClosure]

theorem isC1OnClosure_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (f : E → F) :
    IsC1OnClosure S f ↔ ∃ W : Set E, IsOpen W ∧ closure S ⊆ W ∧ ContDiffOn ℝ 1 f W := by
  rw [isC1OnClosure_def]

/-- An `N × N` matrix-valued function has entries in `C¹(closure S)`. -/
def IsC1MatrixOnClosure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (S : Set E) (M : E → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, IsC1OnClosure S (fun z => M z i j)

theorem isC1MatrixOnClosure_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (S : Set E) (M : E → Matrix (Fin N) (Fin N) ℝ) :
    IsC1MatrixOnClosure S M = ∀ i j : Fin N, IsC1OnClosure S (fun z => M z i j) := by
  rw [IsC1MatrixOnClosure]

/-- An `N × N` matrix-valued function has entries in `L^∞(S)`. -/
def IsLInfMatrixOn {E : Type*} [MeasureSpace E]
    {N : ℕ} (S : Set E) (M : E → Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j : Fin N, MemLp (fun z => M z i j) ∞ (volume.restrict S)

theorem isLInfMatrixOn_def {E : Type*} [MeasureSpace E]
    {N : ℕ} (S : Set E) (M : E → Matrix (Fin N) (Fin N) ℝ) :
    IsLInfMatrixOn S M = ∀ i j : Fin N, MemLp (fun z => M z i j) ∞ (volume.restrict S) := by
  rw [IsLInfMatrixOn]

/-- Coordinate partial derivative `∂_k` (`k = 0` for `∂_t`, `k = 1..d` for `∂_{x_k}`) of a
function on `SpaceTime d`. -/
def stDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin (d + 1)) (f : SpaceTime d → F) (z : SpaceTime d) : F :=
  fderiv ℝ f z (stDir k)

theorem stDeriv_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin (d + 1)) (f : SpaceTime d → F) (z : SpaceTime d) :
    stDeriv k f z = fderiv ℝ f z (stDir k) := by rw [stDeriv]

/-- Entrywise coordinate partial derivative `∂_k M` of a matrix-valued function on `SpaceTime d`.
-/
def stMatrixDeriv {d N : ℕ} (k : Fin (d + 1)) (M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (z : SpaceTime d) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => stDeriv k (fun w => M w i j) z

theorem stMatrixDeriv_def {d N : ℕ} (k : Fin (d + 1))
    (M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (z : SpaceTime d) :
    stMatrixDeriv k M z = Matrix.of fun i j => stDeriv k (fun w => M w i j) z := by
  rw [stMatrixDeriv]

@[simp]
theorem stMatrixDeriv_apply {d N : ℕ} (k : Fin (d + 1))
    (M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (z : SpaceTime d) (i j : Fin N) :
    stMatrixDeriv k M z i j = stDeriv k (fun w => M w i j) z := by
  rw [stMatrixDeriv_def]; rfl

/-- Canonical vector-valued Sobolev space `H¹(Q; ℝ^N) = (W^{1,2}(Q))^N` with `ℓ²` product norm.
-/
abbrev H1Cyl {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ) (N : ℕ) :
    Type :=
  PiLp 2 (fun _ : Fin N => TauCeti.W1p volume (cylOpen hΩ T) 2)

/-- Pointwise `ℝ^N`-valued representative of `u ∈ H¹(Q; ℝ^N)` inside `EuclideanSpace ℝ (Fin N)`.
-/
def h1ValVec {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (u : H1Cyl hΩ T N) (z : SpaceTime d) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => TauCeti.W1p.value (u i) z

theorem h1ValVec_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (u : H1Cyl hΩ T N) (z : SpaceTime d) :
    h1ValVec u z = WithLp.toLp 2 fun i => TauCeti.W1p.value (u i) z := by rw [h1ValVec]

@[simp]
theorem h1ValVec_apply {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (u : H1Cyl hΩ T N) (z : SpaceTime d) (i : Fin N) :
    h1ValVec u z i = TauCeti.W1p.value (u i) z := by rw [h1ValVec_def]

/-- Weak coordinate partial derivative `∂_k u` (`k = 0` for `∂_t u`, `k = 1..d` for `∂_{x_k} u`)
as an `ℝ^N`-valued function on `SpaceTime d`. -/
def h1PartialVec {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (u : H1Cyl hΩ T N) (k : Fin (d + 1)) (z : SpaceTime d) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => ⟪TauCeti.W1p.gradient (u i) z, stDir k⟫_ℝ

theorem h1PartialVec_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (u : H1Cyl hΩ T N) (k : Fin (d + 1)) (z : SpaceTime d) :
    h1PartialVec u k z =
      WithLp.toLp 2 fun i => ⟪TauCeti.W1p.gradient (u i) z, stDir k⟫_ℝ := by
  rw [h1PartialVec]

@[simp]
theorem h1PartialVec_apply {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω}
    {T : ℝ} (u : H1Cyl hΩ T N) (k : Fin (d + 1)) (z : SpaceTime d) (i : Fin N) :
    h1PartialVec u k z i = ⟪TauCeti.W1p.gradient (u i) z, stDir k⟫_ℝ := by
  rw [h1PartialVec_def]

/-- First-order hyperbolic system operator `(1.1)`:
`Lu(x, t) = H^0(x, t) ∂_t u + ∑_{k=1}^d H^k(x, t) ∂_k u + P(x, t) u`. -/
def hyperbolicOp {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (u : H1Cyl hΩ T N) (z : SpaceTime d) : EuclideanSpace ℝ (Fin N) :=
  (∑ k : Fin (d + 1), (H k z).toEuclideanLin (h1PartialVec u k z)) +
    (P z).toEuclideanLin (h1ValVec u z)

theorem hyperbolicOp_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (u : H1Cyl hΩ T N) (z : SpaceTime d) :
    hyperbolicOp H P u z =
      (∑ k : Fin (d + 1), (H k z).toEuclideanLin (h1PartialVec u k z)) +
        (P z).toEuclideanLin (h1ValVec u z) := by rw [hyperbolicOp]

/-- Weak equality `Lu = F` almost everywhere on `Q = Ω × (0, T)`. -/
def SatisfiesSystem {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (F : SpaceTime d → EuclideanSpace ℝ (Fin N)) (u : H1Cyl hΩ T N) : Prop :=
  hyperbolicOp H P u =ᵐ[volume.restrict (cylOpenSet Ω T)] F

theorem satisfiesSystem_def {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (T : ℝ) (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (F : SpaceTime d → EuclideanSpace ℝ (Fin N)) (u : H1Cyl hΩ T N) :
    SatisfiesSystem hΩ T H P F u =
      (hyperbolicOp H P u =ᵐ[volume.restrict (cylOpenSet Ω T)] F) := by
  rw [SatisfiesSystem]

@[simp]
theorem satisfiesSystem_iff {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (T : ℝ) (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (F : SpaceTime d → EuclideanSpace ℝ (Fin N)) (u : H1Cyl hΩ T N) :
    SatisfiesSystem hΩ T H P F u ↔
      hyperbolicOp H P u =ᵐ[volume.restrict (cylOpenSet Ω T)] F := by
  rw [satisfiesSystem_def]

end RegularityAndOperators

section BoundaryAndHypotheses

/-- The lateral boundary flux matrix `∑_{k=1}^d H^k(x, t) ν_k(x)` along the canonical outward
unit normal `ν = TauCeti.PDE.boundaryOutwardUnitNormal Ω x`. -/
def bdryMatrix {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ k : Fin d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x k • H k.succ (mkST x t)

theorem bdryMatrix_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    bdryMatrix Ω H x t =
      ∑ k : Fin d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x k • H k.succ (mkST x t) := by
  rw [bdryMatrix]

theorem bdryMatrix_isSymm {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hSymm : ∀ k z, (H k z).IsSymm) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (bdryMatrix Ω H x t).IsSymm := by
  classical
  rw [bdryMatrix_def, Matrix.IsSymm]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.IsSymm.eq (hSymm k.succ (mkST x t))]

/-- Positive-flux lateral boundary slice `∂Ω_+(t)` from `(1.2)` (with the intended nonzero vector
quantifier `v ≠ 0`). -/
def posBoundary {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier Ω |
    ∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 →
      0 < ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ}

theorem posBoundary_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    posBoundary Ω H t =
      {x ∈ frontier Ω |
        ∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 →
          0 < ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ} := by
  rw [posBoundary]

@[simp]
theorem mem_posBoundary_iff {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ posBoundary Ω H t ↔
      x ∈ frontier Ω ∧ ∀ v : EuclideanSpace ℝ (Fin N), v ≠ 0 →
        0 < ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ := by
  rw [posBoundary_def]; rfl

/-- Nonpositive-flux lateral boundary slice `∂Ω_-(t)` from `(1.3)`. -/
def nonposBoundary {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ frontier Ω |
    ∀ v : EuclideanSpace ℝ (Fin N),
      ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ ≤ 0}

theorem nonposBoundary_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    nonposBoundary Ω H t =
      {x ∈ frontier Ω |
        ∀ v : EuclideanSpace ℝ (Fin N),
          ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ ≤ 0} := by
  rw [nonposBoundary]

@[simp]
theorem mem_nonposBoundary_iff {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonposBoundary Ω H t ↔
      x ∈ frontier Ω ∧ ∀ v : EuclideanSpace ℝ (Fin N),
        ⟪(bdryMatrix Ω H x t).toEuclideanLin v, v⟫_ℝ ≤ 0 := by
  rw [nonposBoundary_def]; rfl

theorem posBoundary_subset_frontier {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    posBoundary Ω H t ⊆ frontier Ω := fun _ hx => (mem_posBoundary_iff.mp hx).1

theorem nonposBoundary_subset_frontier {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    nonposBoundary Ω H t ⊆ frontier Ω := fun _ hx => (mem_nonposBoundary_iff.mp hx).1

theorem posBoundary_disjoint_nonposBoundary {d N : ℕ} (hN : 0 < N)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    Disjoint (posBoundary Ω H t) (nonposBoundary Ω H t) := by
  rw [Set.disjoint_left]
  intro x hxP hxM
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  have he₀ : e₀ ≠ 0 := by simp [e₀]
  have h1 := (mem_posBoundary_iff.mp hxP).2 e₀ he₀
  have h2 := (mem_nonposBoundary_iff.mp hxM).2 e₀
  linarith

/-- Symmetric Carleman matrix `A(x, t) = ∑_{k=0}^d (∂_k φ)(x, t) H^k(x, t)`. -/
def carlemanMatrix {d N : ℕ}
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (φ : SpaceTime d → ℝ) (z : SpaceTime d) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ k : Fin (d + 1), stDeriv k φ z • H k z

theorem carlemanMatrix_def {d N : ℕ}
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (φ : SpaceTime d → ℝ) (z : SpaceTime d) :
    carlemanMatrix H φ z = ∑ k : Fin (d + 1), stDeriv k φ z • H k z := by
  rw [carlemanMatrix]

theorem carlemanMatrix_isSymm {d N : ℕ}
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hSymm : ∀ k z, (H k z).IsSymm) (φ : SpaceTime d → ℝ) (z : SpaceTime d) :
    (carlemanMatrix H φ z).IsSymm := by
  classical
  rw [carlemanMatrix_def, Matrix.IsSymm]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.IsSymm.eq (hSymm k z)]

/-- Carleman weight positivity condition `(1.4)`:
`((∑_{k=0}^d (∂_k φ) H^k(x, t)) v · v) ≥ δ |v|²` on `Q`. -/
def CarlemanWeightCond {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (φ : SpaceTime d → ℝ) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ z ∈ cylOpenSet Ω T, ∀ v : EuclideanSpace ℝ (Fin N),
    δ * ‖v‖ ^ 2 ≤ ⟪(carlemanMatrix H φ z).toEuclideanLin v, v⟫_ℝ

theorem carlemanWeightCond_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (φ : SpaceTime d → ℝ) (δ : ℝ) :
    CarlemanWeightCond Ω T H φ δ =
      (0 < δ ∧ ∀ z ∈ cylOpenSet Ω T, ∀ v : EuclideanSpace ℝ (Fin N),
        δ * ‖v‖ ^ 2 ≤ ⟪(carlemanMatrix H φ z).toEuclideanLin v, v⟫_ℝ) := by
  rw [CarlemanWeightCond]

/-- Spatial coercivity condition `(1.6)` for the observability weight `η`:
`(∑_{k=1}^d (∂_k η)(x) H^k(x, t) v · v) ≥ δ₀ |v|²` on `Q`. -/
def ObservabilityEtaCond {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧ ∀ z ∈ cylOpenSet Ω T, ∀ v : EuclideanSpace ℝ (Fin N),
    δ₀ * ‖v‖ ^ 2 ≤
      ⟪(∑ k : Fin d, fderiv ℝ η z.fst (EuclideanSpace.single k 1) • H k.succ z).toEuclideanLin v,
        v⟫_ℝ

theorem observabilityEtaCond_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ₀ : ℝ) :
    ObservabilityEtaCond Ω T H η δ₀ =
      (0 < δ₀ ∧ ∀ z ∈ cylOpenSet Ω T, ∀ v : EuclideanSpace ℝ (Fin N),
        δ₀ * ‖v‖ ^ 2 ≤
          ⟪(∑ k : Fin d,
              fderiv ℝ η z.fst (EuclideanSpace.single k 1) • H k.succ z).toEuclideanLin v,
            v⟫_ℝ) := by
  rw [ObservabilityEtaCond]

/-- Uniform ellipticity bounds `(1.7)` for `H^0`:
`δ₁ |v|² ≤ (H^0(x, t) v · v) ≤ M |v|²` on `Q`. -/
def H0CoerciveCond {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (δ₁ M : ℝ) : Prop :=
  0 < δ₁ ∧ 0 < M ∧ ∀ z ∈ cylOpenSet Ω T, ∀ v : EuclideanSpace ℝ (Fin N),
    δ₁ * ‖v‖ ^ 2 ≤ ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ ∧
      ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ ≤ M * ‖v‖ ^ 2

theorem h0CoerciveCond_def {d N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ) (δ₁ M : ℝ) :
    H0CoerciveCond Ω T H δ₁ M =
      (0 < δ₁ ∧ 0 < M ∧ ∀ z ∈ cylOpenSet Ω T, ∀ v : EuclideanSpace ℝ (Fin N),
        δ₁ * ‖v‖ ^ 2 ≤ ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ ∧
          ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ ≤ M * ‖v‖ ^ 2) := by
  rw [H0CoerciveCond]

/-- Observability time condition `(1.8)`:
`T > (M / δ₀) * (max_{x ∈ closure Ω} η(x) - min_{x ∈ closure Ω} η(x))`. -/
def ObservabilityTimeCond {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ₀ M T : ℝ) : Prop :=
  (M / δ₀) * (sSup (η '' closure Ω) - sInf (η '' closure Ω)) < T

theorem observabilityTimeCond_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (δ₀ M T : ℝ) :
    ObservabilityTimeCond Ω η δ₀ M T =
      ((M / δ₀) * (sSup (η '' closure Ω) - sInf (η '' closure Ω)) < T) := by
  rw [ObservabilityTimeCond]

/-- Lateral surface measure `dt ⊗ dS` on `(0, T) × ℝ^d` supported on `(0, T) × ∂Ω`. -/
def latMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Ioo 0 T)).prod (TauCeti.PDE.surfaceMeasure Ω)

theorem latMeasure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    latMeasure Ω T =
      (volume.restrict (Ioo 0 T)).prod (TauCeti.PDE.surfaceMeasure Ω) := by
  rw [latMeasure]

end BoundaryAndHypotheses

end Papers.arxiv_2110_12465
