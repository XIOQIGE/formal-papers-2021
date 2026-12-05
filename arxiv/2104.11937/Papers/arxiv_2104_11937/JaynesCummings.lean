module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. G. Amosov, A. S. Mokeev, A. N. Pechen,
   "Non-commutative graphs based on finite-infinite system couplings: quantum error correction
   for a qubit coupled to a coherent field", arXiv:2104.11937 (v1),
   https://arxiv.org/abs/2104.11937, DOI: https://doi.org/10.1103/PhysRevA.103.042407. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Operator
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Jaynes-Cummings Model and Spectral Decomposition

Formalization of Section 3 of Amosov, Mokeev, and Pechen, "Non-commutative graphs based on
finite-infinite system couplings: quantum error correction for a qubit coupled to a coherent
field" (`arXiv:2104.11937v1`, L147-211) under standard Lean axioms: `QubitHilbert`/`FieldHilbert`
bridges, `JCHilbert` and `jcHamiltonian` on `jcCore`, exact eigenenergies and repaired
`jcDressedBasis` (plus statement errata), `jcUnitary` (Schrödinger equation), monotonicity of
`jcSeqJ`/`jcSeqS` above `jcMinThreshold`, and `ℋ = ℋ₁ ⊕ ℋ₂ ⊕ ℋ₃`.
-/

public section

namespace Papers.arxiv_2104_11937

open Complex MeasureTheory Submodule
open scoped InnerProduct ComplexConjugate ENNReal lp SchwartzMap

/-! ### Qubit Hilbert space and Pauli operators -/

/-- Two-level qubit Hilbert space `ℂ²`. -/
abbrev QubitHilbert : Type := EuclideanSpace ℂ (Fin 2)
/-- Excited qubit state `|e⟩`. -/
noncomputable def ketE : QubitHilbert := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
/-- Ground qubit state `|g⟩`. -/
noncomputable def ketG : QubitHilbert := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
theorem ketE_def : ketE = EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by rfl
theorem ketG_def : ketG = EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by rfl
@[simp] theorem ketE_apply (i : Fin 2) : ketE i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [ketE_def]
@[simp] theorem ketG_apply (i : Fin 2) : ketG i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [ketG_def]
theorem inner_ketE_ketE : inner ℂ ketE ketE = 1 := by simp [ketE_def]
theorem inner_ketG_ketG : inner ℂ ketG ketG = 1 := by simp [ketG_def]
@[simp] theorem inner_ketE_ketG : inner ℂ ketE ketG = 0 := by
  rw [ketE_def, ketG_def, PiLp.inner_apply, Fin.sum_univ_two]; simp
@[simp] theorem inner_ketG_ketE : inner ℂ ketG ketE = 0 := by
  rw [ketE_def, ketG_def, PiLp.inner_apply, Fin.sum_univ_two]; simp
@[simp] theorem norm_ketE : ‖ketE‖ = 1 := by simp [ketE_def]
@[simp] theorem norm_ketG : ‖ketG‖ = 1 := by simp [ketG_def]
/-- Decomposition of any qubit vector in `{|e⟩, |g⟩}`. -/
theorem qubit_eq_coord_smul (q : QubitHilbert) : q = q 0 • ketE + q 1 • ketG := by
  ext i; fin_cases i <;> simp

/-- Pauli `σ_z` operator on `QubitHilbert`. -/
noncomputable def sigmaZ : QubitHilbert →L[ℂ] QubitHilbert := LinearMap.toContinuousLinearMap
  ⟨⟨fun v ↦ v 0 • ketE - v 1 • ketG, fun _ _ ↦ by simp only [PiLp.add_apply, add_smul]; abel⟩,
    fun _ _ ↦ by simp [smul_smul, smul_sub]⟩
/-- Qubit raising operator `σ⁺ = |e⟩⟨g|`. -/
noncomputable def sigmaPlus : QubitHilbert →L[ℂ] QubitHilbert := LinearMap.toContinuousLinearMap
  ⟨⟨fun v ↦ v 1 • ketE, fun _ _ ↦ by simp [add_smul]⟩, fun _ _ ↦ by simp [smul_smul]⟩
/-- Qubit lowering operator `σ⁻ = |g⟩⟨e|`. -/
noncomputable def sigmaMinus : QubitHilbert →L[ℂ] QubitHilbert := LinearMap.toContinuousLinearMap
  ⟨⟨fun v ↦ v 0 • ketG, fun _ _ ↦ by simp [add_smul]⟩, fun _ _ ↦ by simp [smul_smul]⟩
@[simp] theorem sigmaZ_apply (v : QubitHilbert) : sigmaZ v = v 0 • ketE - v 1 • ketG := by rfl
@[simp] theorem sigmaPlus_apply (v : QubitHilbert) : sigmaPlus v = v 1 • ketE := by rfl
@[simp] theorem sigmaMinus_apply (v : QubitHilbert) : sigmaMinus v = v 0 • ketG := by rfl
theorem sigmaZ_ketE : sigmaZ ketE = ketE := by simp
theorem sigmaZ_ketG : sigmaZ ketG = -ketG := by simp
theorem sigmaPlus_ketE : sigmaPlus ketE = 0 := by simp
theorem sigmaPlus_ketG : sigmaPlus ketG = ketE := by simp
theorem sigmaMinus_ketE : sigmaMinus ketE = ketG := by simp
theorem sigmaMinus_ketG : sigmaMinus ketG = 0 := by simp

/-- `sigmaZ` agrees with `TauCeti.pauli ![0, 0, 1]`. -/
theorem sigmaZ_eq_pauli : (sigmaZ : QubitHilbert →ₗ[ℂ] QubitHilbert) =
    Matrix.toEuclideanLin (TauCeti.pauli ![0, 0, 1]) := by
  ext v i; fin_cases i <;>
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]
/-- `sigmaPlus + sigmaMinus` agrees with `TauCeti.pauli ![1, 0, 0]` (`σ_x`). -/
theorem sigmaPlus_add_sigmaMinus_eq_pauli :
    ((sigmaPlus + sigmaMinus : QubitHilbert →L[ℂ] QubitHilbert) :
        QubitHilbert →ₗ[ℂ] QubitHilbert) = Matrix.toEuclideanLin (TauCeti.pauli ![1, 0, 0]) := by
  ext v i; fin_cases i <;>
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]
/-- `I • (sigmaMinus - sigmaPlus)` agrees with `TauCeti.pauli ![0, 1, 0]` (`σ_y`). -/
theorem smul_sigmaMinus_sub_sigmaPlus_eq_pauli :
    ((Complex.I • (sigmaMinus - sigmaPlus) : QubitHilbert →L[ℂ] QubitHilbert) :
        QubitHilbert →ₗ[ℂ] QubitHilbert) = Matrix.toEuclideanLin (TauCeti.pauli ![0, 1, 0]) := by
  ext v i; fin_cases i <;>
    simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]
@[simp] theorem sigmaZ_adjoint : sigmaZ.adjoint = sigmaZ := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [qubit_eq_coord_smul u, qubit_eq_coord_smul v]
  simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right]; ring
@[simp] theorem sigmaPlus_adjoint : sigmaPlus.adjoint = sigmaMinus := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  rw [qubit_eq_coord_smul u, qubit_eq_coord_smul v]
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
@[simp] theorem sigmaMinus_adjoint : sigmaMinus.adjoint = sigmaPlus := by
  rw [← sigmaPlus_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-! ### Bosonic field space, Fock states, and Schwartz ladder bridge -/

/-- Bosonic field Hilbert space `L²(ℝ; ℂ)`. -/
abbrev FieldHilbert : Type := Lp ℂ 2 (volume : Measure ℝ)
/-- Orthonormal Fock basis of `FieldHilbert` given by Hermite functions. -/
noncomputable def fockBasis : HilbertBasis ℕ ℂ FieldHilbert := TauCeti.hermiteHilbertBasis ℂ
/-- `k`-th Fock state `|k⟩` in `FieldHilbert`. -/
noncomputable def fockKet (k : ℕ) : FieldHilbert := fockBasis k
theorem fockBasis_def : fockBasis = TauCeti.hermiteHilbertBasis ℂ := by rfl
theorem fockKet_def (k : ℕ) : fockKet k = fockBasis k := by rfl
/-- `fockKet k` equals `TauCeti.hermiteFunctionLp ℂ k`. -/
theorem fockKet_eq_hermiteFunctionLp (k : ℕ) : fockKet k = TauCeti.hermiteFunctionLp ℂ k := by
  rw [fockKet_def, fockBasis_def]; exact congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) k
@[simp] theorem inner_fockKet (m n : ℕ) :
    inner ℂ (fockKet m) (fockKet n) = if m = n then (1 : ℂ) else 0 := by
  simp [fockKet_eq_hermiteFunctionLp, TauCeti.inner_hermiteFunctionLp]
@[simp] theorem norm_fockKet (k : ℕ) : ‖fockKet k‖ = 1 := by simp [fockKet_def, fockBasis_def]

private lemma postcomp_hermite_toLp_smul (c : ℝ) (n : ℕ) :
    (SchwartzMap.postcompCLM Complex.ofRealCLM (c • TauCeti.hermiteSchwartzMap n)).toLp 2 volume =
      (c : ℂ) • fockKet n := by
  refine Lp.ext ?_
  filter_upwards [(SchwartzMap.postcompCLM Complex.ofRealCLM
    (c • TauCeti.hermiteSchwartzMap n)).coeFn_toLp 2 volume, Lp.coeFn_smul (c : ℂ) (fockKet n),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx hsm hy
  rw [fockKet_eq_hermiteFunctionLp] at hsm ⊢
  rw [hsm, Pi.smul_apply, hx, hy, SchwartzMap.postcompCLM_apply]; simp

/-- Bridge from `TauCeti.hermiteAnnihilationCLM` on `TauCeti.hermiteSchwartzMap` to `fockKet`. -/
theorem hermiteAnnihilationCLM_toLp_fockKet (n : ℕ) :
    (SchwartzMap.postcompCLM Complex.ofRealCLM
      (TauCeti.hermiteAnnihilationCLM (TauCeti.hermiteSchwartzMap n))).toLp 2 volume =
      (Real.sqrt n : ℂ) • fockKet (n - 1) := by
  rw [TauCeti.hermiteAnnihilationCLM_apply_hermiteSchwartzMap, postcomp_hermite_toLp_smul]
/-- Bridge from `TauCeti.hermiteCreationCLM` on `TauCeti.hermiteSchwartzMap` to `fockKet`. -/
theorem hermiteCreationCLM_toLp_fockKet (n : ℕ) :
    (SchwartzMap.postcompCLM Complex.ofRealCLM
      (TauCeti.hermiteCreationCLM (TauCeti.hermiteSchwartzMap n))).toLp 2 volume =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • fockKet (n + 1) := by
  rw [TauCeti.hermiteCreationCLM_apply_hermiteSchwartzMap, postcomp_hermite_toLp_smul]
/-- Bridge from `TauCeti.hermiteNumberCLM` on `TauCeti.hermiteSchwartzMap` to `fockKet`. -/
theorem hermiteNumberCLM_toLp_fockKet (n : ℕ) :
    (SchwartzMap.postcompCLM Complex.ofRealCLM
      (TauCeti.hermiteNumberCLM (TauCeti.hermiteSchwartzMap n))).toLp 2 volume =
      (n : ℂ) • fockKet n := by
  rw [TauCeti.hermiteNumberCLM_apply_hermiteSchwartzMap, postcomp_hermite_toLp_smul]; simp

/-! ### Joint Jaynes-Cummings Hilbert space and bare basis -/

/-- Joint Jaynes-Cummings Hilbert space `ℋ = ℋ_s ⊗̂ ℋ_f`. -/
abbrev JCHilbert : Type := HilbertTensor ℂ QubitHilbert FieldHilbert
/-- Bare excited product vector `|n, e⟩ = |e⟩ ⊗ |n⟩`. -/
noncomputable def jcKetE (n : ℕ) : JCHilbert := HilbertTensor.tmul ℂ ketE (fockKet n)
/-- Bare ground product vector `|n, g⟩ = |g⟩ ⊗ |n⟩`. -/
noncomputable def jcKetG (n : ℕ) : JCHilbert := HilbertTensor.tmul ℂ ketG (fockKet n)
theorem jcKetE_def (n : ℕ) : jcKetE n = HilbertTensor.tmul ℂ ketE (fockKet n) := by rfl
theorem jcKetG_def (n : ℕ) : jcKetG n = HilbertTensor.tmul ℂ ketG (fockKet n) := by rfl

private noncomputable def jcBareVec (p : ℕ × Fin 2) : JCHilbert :=
  HilbertTensor.tmul ℂ (EuclideanSpace.single p.2 (1 : ℂ)) (fockKet p.1)

private theorem orthonormal_jcBareVec : Orthonormal ℂ jcBareVec := by
  rw [orthonormal_iff_ite]; rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩
  simp only [jcBareVec, HilbertTensor.inner_tmul, EuclideanSpace.inner_single_left,
    PiLp.single_apply, inner_fockKet, map_one, one_mul]
  by_cases hi : i₁ = i₂ <;> by_cases hn : n₁ = n₂ <;> simp [hi, hn]

private theorem dense_span_jcBareVec :
    ⊤ ≤ (Submodule.span ℂ (Set.range jcBareVec)).topologicalClosure := by
  let S := (Submodule.span ℂ (Set.range jcBareVec)).topologicalClosure
  rw [← HilbertTensor.topologicalClosure_span_tmul (𝕜 := ℂ) (E := QubitHilbert)]
  refine (Submodule.span ℂ _).topologicalClosure_minimal (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨x, y, rfl⟩
  have hs (i : Fin 2) : HilbertTensor.tmul ℂ (EuclideanSpace.single i (1 : ℂ)) y ∈ S := by
    let T := HilbertTensor.tmulRight (E := QubitHilbert) (F := FieldHilbert) ℂ
      (EuclideanSpace.single i (1 : ℂ))
    have hpre : (Submodule.span ℂ (Set.range fockBasis)).topologicalClosure ≤
        S.comap T.toLinearMap :=
      (Submodule.span ℂ _).topologicalClosure_minimal (Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ by
        rw [← hn]; change T (fockBasis n) ∈ S; rw [HilbertTensor.tmulRight_apply]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(n, i), rfl⟩))
        ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    rw [fockBasis_def, (TauCeti.hermiteHilbertBasis ℂ).dense_span] at hpre
    simpa [T] using hpre Submodule.mem_top
  rw [qubit_eq_coord_smul x, HilbertTensor.add_tmul, HilbertTensor.smul_tmul',
    HilbertTensor.smul_tmul']
  exact S.add_mem (S.smul_mem _ (hs 0)) (S.smul_mem _ (hs 1))

/-- Canonical orthonormal Hilbert basis of `JCHilbert` indexed by `ℕ × Fin 2`. -/
noncomputable def jcBareBasis : HilbertBasis (ℕ × Fin 2) ℂ JCHilbert :=
  HilbertBasis.mk orthonormal_jcBareVec dense_span_jcBareVec
@[simp] theorem jcBareBasis_apply_zero (n : ℕ) : jcBareBasis (n, 0) = jcKetE n := by
  simp [jcBareBasis, HilbertBasis.coe_mk, jcBareVec, jcKetE_def, ketE_def]
@[simp] theorem jcBareBasis_apply_one (n : ℕ) : jcBareBasis (n, 1) = jcKetG n := by
  simp [jcBareBasis, HilbertBasis.coe_mk, jcBareVec, jcKetG_def, ketG_def]
@[simp] theorem inner_jcKetE_jcKetE (m n : ℕ) :
    inner ℂ (jcKetE m) (jcKetE n) = if m = n then (1 : ℂ) else 0 := by simp [jcKetE_def]
@[simp] theorem inner_jcKetG_jcKetG (m n : ℕ) :
    inner ℂ (jcKetG m) (jcKetG n) = if m = n then (1 : ℂ) else 0 := by simp [jcKetG_def]
@[simp] theorem inner_jcKetE_jcKetG (m n : ℕ) :
    inner ℂ (jcKetE m) (jcKetG n) = 0 := by simp [jcKetE_def, jcKetG_def]
@[simp] theorem inner_jcKetG_jcKetE (m n : ℕ) :
    inner ℂ (jcKetG m) (jcKetE n) = 0 := by simp [jcKetE_def, jcKetG_def]

/-! ### Finite-Fock core and exact Jaynes-Cummings Hamiltonian -/

/-- Algebraic finite-Fock core spanned by `jcBareBasis`. -/
noncomputable def jcCore : Submodule ℂ JCHilbert :=
  Submodule.span ℂ (Set.range fun p : ℕ × Fin 2 ↦ jcBareBasis p)
theorem jcCore_def :
    jcCore = Submodule.span ℂ (Set.range fun p : ℕ × Fin 2 ↦ jcBareBasis p) := by rfl
/-- Algebraic Hamel basis of `jcCore` given by `jcBareBasis`. -/
noncomputable def jcCoreBasis : Module.Basis (ℕ × Fin 2) ℂ jcCore :=
  Module.Basis.span jcBareBasis.orthonormal.linearIndependent
@[simp] theorem coe_jcCoreBasis (p : ℕ × Fin 2) :
    ((jcCoreBasis p : jcCore) : JCHilbert) = jcBareBasis p := by
  change ((Module.Basis.span jcBareBasis.orthonormal.linearIndependent p :
    Submodule.span ℂ (Set.range fun p : ℕ × Fin 2 ↦ jcBareBasis p)) : JCHilbert) = jcBareBasis p
  exact congrArg Subtype.val
    (Module.Basis.span_apply jcBareBasis.orthonormal.linearIndependent p)

/-- Field creation operator `id ⊗ a⁺` on `jcCore`. -/
noncomputable def fieldCreateCore : jcCore →ₗ[ℂ] jcCore :=
  jcCoreBasis.constr ℂ fun p ↦ (Real.sqrt ((p.1 : ℝ) + 1) : ℂ) • jcCoreBasis (p.1 + 1, p.2)
/-- Field annihilation operator `id ⊗ a⁻` on `jcCore`. -/
noncomputable def fieldAnnihCore : jcCore →ₗ[ℂ] jcCore :=
  jcCoreBasis.constr ℂ fun p ↦ (Real.sqrt (p.1 : ℝ) : ℂ) • jcCoreBasis (p.1 - 1, p.2)
/-- Field number operator `N = a⁺ a⁻` on `jcCore`. -/
noncomputable def fieldNumberCore : jcCore →ₗ[ℂ] jcCore := fieldCreateCore ∘ₗ fieldAnnihCore
/-- Qubit `σ_z ⊗ id` operator on `jcCore`. -/
noncomputable def sigmaZCore : jcCore →ₗ[ℂ] jcCore :=
  jcCoreBasis.constr ℂ fun p ↦ if p.2 = 0 then jcCoreBasis (p.1, 0) else -jcCoreBasis (p.1, 1)
/-- Qubit raising operator `σ⁺ ⊗ id` on `jcCore`. -/
noncomputable def sigmaPlusCore : jcCore →ₗ[ℂ] jcCore :=
  jcCoreBasis.constr ℂ fun p ↦ if p.2 = 0 then 0 else jcCoreBasis (p.1, 0)
/-- Qubit lowering operator `σ⁻ ⊗ id` on `jcCore`. -/
noncomputable def sigmaMinusCore : jcCore →ₗ[ℂ] jcCore :=
  jcCoreBasis.constr ℂ fun p ↦ if p.2 = 0 then jcCoreBasis (p.1, 1) else 0
@[simp] theorem fieldCreateCore_basis (n : ℕ) (i : Fin 2) : fieldCreateCore (jcCoreBasis (n, i)) =
    (Real.sqrt ((n : ℝ) + 1) : ℂ) • jcCoreBasis (n + 1, i) := by simp [fieldCreateCore]
@[simp] theorem fieldAnnihCore_basis (n : ℕ) (i : Fin 2) : fieldAnnihCore (jcCoreBasis (n, i)) =
    (Real.sqrt (n : ℝ) : ℂ) • jcCoreBasis (n - 1, i) := by simp [fieldAnnihCore]
@[simp] theorem fieldNumberCore_basis (n : ℕ) (i : Fin 2) :
    fieldNumberCore (jcCoreBasis (n, i)) = (n : ℂ) • jcCoreBasis (n, i) := by
  rcases n with _ | m; · simp [fieldNumberCore]
  simp only [fieldNumberCore, LinearMap.comp_apply, fieldAnnihCore_basis, map_smul,
    Nat.add_sub_cancel, fieldCreateCore_basis, smul_smul]
  push_cast; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
@[simp] theorem sigmaZCore_basis (n : ℕ) (i : Fin 2) : sigmaZCore (jcCoreBasis (n, i)) =
    if i = 0 then jcCoreBasis (n, 0) else -jcCoreBasis (n, 1) := by simp [sigmaZCore]
@[simp] theorem sigmaPlusCore_basis (n : ℕ) (i : Fin 2) : sigmaPlusCore (jcCoreBasis (n, i)) =
    if i = 0 then 0 else jcCoreBasis (n, 0) := by simp [sigmaPlusCore]
@[simp] theorem sigmaMinusCore_basis (n : ℕ) (i : Fin 2) : sigmaMinusCore (jcCoreBasis (n, i)) =
    if i = 0 then jcCoreBasis (n, 1) else 0 := by simp [sigmaMinusCore]

/-- Exact Jaynes-Cummings Hamiltonian on `jcCore`. -/
noncomputable def jcHamiltonian (ωf ωs κ : ℝ) : jcCore →ₗ[ℂ] jcCore :=
  (ωf : ℂ) • fieldNumberCore + ((ωs / 2 : ℝ) : ℂ) • sigmaZCore +
    ((κ / 2 : ℝ) : ℂ) • (sigmaMinusCore ∘ₗ fieldCreateCore + sigmaPlusCore ∘ₗ fieldAnnihCore)
theorem jcHamiltonian_def (ωf ωs κ : ℝ) : jcHamiltonian ωf ωs κ =
    (ωf : ℂ) • fieldNumberCore + ((ωs / 2 : ℝ) : ℂ) • sigmaZCore + ((κ / 2 : ℝ) : ℂ) •
      (sigmaMinusCore ∘ₗ fieldCreateCore + sigmaPlusCore ∘ₗ fieldAnnihCore) := by rfl
/-- Action of `jcHamiltonian` on `|n, e⟩`. -/
theorem jcHamiltonian_basis_zero (ωf ωs κ : ℝ) (n : ℕ) :
    jcHamiltonian ωf ωs κ (jcCoreBasis (n, 0)) =
      ((ωf * n + ωs / 2 : ℝ) : ℂ) • jcCoreBasis (n, 0) +
        ((κ / 2 * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • jcCoreBasis (n + 1, 1) := by
  simp only [jcHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fieldNumberCore_basis, sigmaZCore_basis, ↓reduceIte, fieldCreateCore_basis, map_smul,
    sigmaMinusCore_basis, fieldAnnihCore_basis, sigmaPlusCore_basis, smul_zero, add_zero,
    smul_smul, ← Complex.ofReal_mul, ← add_smul]
  congr 2; push_cast; ring
/-- Action of `jcHamiltonian` on `|0, g⟩`. -/
theorem jcHamiltonian_basis_one_zero (ωf ωs κ : ℝ) :
    jcHamiltonian ωf ωs κ (jcCoreBasis (0, 1)) = ((-ωs / 2 : ℝ) : ℂ) • jcCoreBasis (0, 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [jcHamiltonian_def]; simp [h10, ← neg_smul]; congr 1; ring
/-- Action of `jcHamiltonian` on `|n + 1, g⟩`. -/
theorem jcHamiltonian_basis_one_succ (ωf ωs κ : ℝ) (n : ℕ) :
    jcHamiltonian ωf ωs κ (jcCoreBasis (n + 1, 1)) =
      ((κ / 2 * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • jcCoreBasis (n, 0) +
        ((ωf * (n + 1) - ωs / 2 : ℝ) : ℂ) • jcCoreBasis (n + 1, 1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [jcHamiltonian_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fieldNumberCore_basis, sigmaZCore_basis, h10, ↓reduceIte, fieldCreateCore_basis, map_smul,
    sigmaMinusCore_basis, smul_zero, fieldAnnihCore_basis, Nat.add_sub_cancel,
    sigmaPlusCore_basis, zero_add, smul_neg, smul_smul, ← Complex.ofReal_mul]
  rw [add_comm ((_ : ℂ) • jcCoreBasis (n + 1, 1) + _), ← neg_smul, ← add_smul]
  congr 2 <;> [push_cast; push_cast] <;> ring

/-! ### Exact eigenenergies, mixing angles, dressed eigenstates, and Hilbert basis -/

/-- Detuning parameter `Δ = ω_f - ω_s`. -/
noncomputable def jcDetuning (ωf ωs : ℝ) : ℝ := ωf - ωs
theorem jcDetuning_def (ωf ωs : ℝ) : jcDetuning ωf ωs = ωf - ωs := by rfl
/-- Ground-state eigenenergy `E_{0,g} = -ω_s / 2` (repairing `(ω_f + Δ) / 2`). -/
noncomputable def jcGroundEnergy (ωs : ℝ) : ℝ := -ωs / 2
theorem jcGroundEnergy_def (ωs : ℝ) : jcGroundEnergy ωs = -ωs / 2 := by rfl
/-- Equivalence `-ω_s / 2 = (Δ - ω_f) / 2`. -/
theorem jcGroundEnergy_eq_detuning (ωf ωs : ℝ) :
    jcGroundEnergy ωs = (jcDetuning ωf ωs - ωf) / 2 := by
  rw [jcGroundEnergy_def, jcDetuning_def]; ring
/-- Upper dressed-state eigenenergy `E_{n,+} = ω_f(n - 1/2) + (1/2)√(Δ² + κ² n)`. -/
noncomputable def jcEnergyPlus (ωf ωs κ : ℝ) (n : ℕ) : ℝ :=
  ωf * (n - 1 / 2) + (1 / 2) * Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n)
theorem jcEnergyPlus_def (ωf ωs κ : ℝ) (n : ℕ) : jcEnergyPlus ωf ωs κ n =
    ωf * (n - 1 / 2) + (1 / 2) * Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) := by rfl
/-- Lower dressed-state eigenenergy `E_{n,-} = ω_f(n - 1/2) - (1/2)√(Δ² + κ² n)`. -/
noncomputable def jcEnergyMinus (ωf ωs κ : ℝ) (n : ℕ) : ℝ :=
  ωf * (n - 1 / 2) - (1 / 2) * Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n)
theorem jcEnergyMinus_def (ωf ωs κ : ℝ) (n : ℕ) : jcEnergyMinus ωf ωs κ n =
    ωf * (n - 1 / 2) - (1 / 2) * Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) := by rfl
/-- Repaired mixing angle `θ_n ∈ [0, π]` (`π/2` when `Δ = 0 ∧ κ = 0`). -/
noncomputable def jcMixingAngle (ωf ωs κ : ℝ) (n : ℕ) : ℝ :=
  if jcDetuning ωf ωs = 0 ∧ κ = 0 then Real.pi / 2
  else Real.arccos (-jcDetuning ωf ωs / Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n))
theorem jcMixingAngle_def (ωf ωs κ : ℝ) (n : ℕ) : jcMixingAngle ωf ωs κ n =
    if jcDetuning ωf ωs = 0 ∧ κ = 0 then Real.pi / 2 else Real.arccos
      (-jcDetuning ωf ωs / Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n)) := by rfl

private lemma rabiRadicand_pos {Δ κ : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : ¬(Δ = 0 ∧ κ = 0)) :
    0 < Δ ^ 2 + κ ^ 2 * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hΔ : Δ = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_ne_zero fun h0 ↦ h ⟨hΔ, h0⟩) hn')
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hΔ) (mul_nonneg (sq_nonneg _) hn'.le)

/-- Cosine of `jcMixingAngle` for `1 ≤ n` when `¬(Δ = 0 ∧ κ = 0)`. -/
theorem cos_jcMixingAngle {ωf ωs κ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : ¬(jcDetuning ωf ωs = 0 ∧ κ = 0)) :
    Real.cos (jcMixingAngle ωf ωs κ n) =
      -jcDetuning ωf ωs / Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) := by
  rw [jcMixingAngle_def]; simp only [h, ↓reduceIte]
  have hp := rabiRadicand_pos hn h
  have hr : 0 < Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) := Real.sqrt_pos.mpr hp
  have hsq : jcDetuning ωf ωs ^ 2 ≤ (Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n)) ^ 2 := by
    rw [Real.sq_sqrt hp.le]; linarith [mul_nonneg (sq_nonneg κ) (Nat.cast_nonneg (α := ℝ) n)]
  have ha := abs_le_of_sq_le_sq' hsq hr.le
  exact Real.cos_arccos ((le_div_iff₀ hr).mpr (by linarith [ha.2]))
    ((div_le_one hr).mpr (by linarith [ha.1]))

/-- Sine of `jcMixingAngle` for `1 ≤ n`, `0 ≤ κ`, when `¬(Δ = 0 ∧ κ = 0)`. -/
theorem sin_jcMixingAngle {ωf ωs κ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hκ : 0 ≤ κ)
    (h : ¬(jcDetuning ωf ωs = 0 ∧ κ = 0)) :
    Real.sin (jcMixingAngle ωf ωs κ n) =
      κ * Real.sqrt n / Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) := by
  have hp := rabiRadicand_pos hn h
  have hnn : 0 ≤ Real.sin (jcMixingAngle ωf ωs κ n) := by
    rw [jcMixingAngle_def]; simp only [h, ↓reduceIte]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  refine (sq_eq_sq₀ hnn (by positivity)).mp ?_
  rw [Real.sin_sq, cos_jcMixingAngle hn h, div_pow, div_pow, mul_pow,
    Real.sq_sqrt hp.le, Real.sq_sqrt (Nat.cast_nonneg n), neg_sq]; field_simp [hp.ne']; ring

/-- Dressed eigenstate `|n, +⟩` inside `jcCore` (zero for `n = 0`). -/
noncomputable def jcDressedPlusCore (ωf ωs κ : ℝ) (n : ℕ) : jcCore := if n = 0 then 0 else
  (Real.cos (jcMixingAngle ωf ωs κ n / 2) : ℂ) • jcCoreBasis (n - 1, 0) +
    (Real.sin (jcMixingAngle ωf ωs κ n / 2) : ℂ) • jcCoreBasis (n, 1)
/-- Dressed eigenstate `|n, -⟩` inside `jcCore` (zero for `n = 0`). -/
noncomputable def jcDressedMinusCore (ωf ωs κ : ℝ) (n : ℕ) : jcCore := if n = 0 then 0 else
  (Real.sin (jcMixingAngle ωf ωs κ n / 2) : ℂ) • jcCoreBasis (n - 1, 0) -
    (Real.cos (jcMixingAngle ωf ωs κ n / 2) : ℂ) • jcCoreBasis (n, 1)
/-- Dressed eigenstate `|n, +⟩` in `JCHilbert`. -/
noncomputable def jcDressedPlus (ωf ωs κ : ℝ) (n : ℕ) : JCHilbert :=
  (jcDressedPlusCore ωf ωs κ n : JCHilbert)
/-- Dressed eigenstate `|n, -⟩` in `JCHilbert`. -/
noncomputable def jcDressedMinus (ωf ωs κ : ℝ) (n : ℕ) : JCHilbert :=
  (jcDressedMinusCore ωf ωs κ n : JCHilbert)
theorem jcDressedPlus_mem_jcCore (ωf ωs κ : ℝ) (n : ℕ) :
    jcDressedPlus ωf ωs κ n ∈ jcCore := (jcDressedPlusCore ωf ωs κ n).prop
theorem jcDressedMinus_mem_jcCore (ωf ωs κ : ℝ) (n : ℕ) :
    jcDressedMinus ωf ωs κ n ∈ jcCore := (jcDressedMinusCore ωf ωs κ n).prop
@[simp] theorem jcDressedPlus_succ (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedPlus ωf ωs κ (k + 1) =
      (Real.cos (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcKetE k +
        (Real.sin (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcKetG (k + 1) := by
  simp [jcDressedPlus, jcDressedPlusCore]
@[simp] theorem jcDressedMinus_succ (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedMinus ωf ωs κ (k + 1) =
      (Real.sin (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcKetE k -
        (Real.cos (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcKetG (k + 1) := by
  simp [jcDressedMinus, jcDressedMinusCore]

private lemma dressed_coupling_identities {ωf ωs κ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hκ : 0 ≤ κ) :
    -jcDetuning ωf ωs * Real.cos (jcMixingAngle ωf ωs κ n / 2) +
        κ * Real.sqrt n * Real.sin (jcMixingAngle ωf ωs κ n / 2) =
      Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) * Real.cos (jcMixingAngle ωf ωs κ n / 2) ∧
    κ * Real.sqrt n * Real.cos (jcMixingAngle ωf ωs κ n / 2) +
        jcDetuning ωf ωs * Real.sin (jcMixingAngle ωf ωs κ n / 2) =
      Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) *
        Real.sin (jcMixingAngle ωf ωs κ n / 2) := by
  by_cases h0 : jcDetuning ωf ωs = 0 ∧ κ = 0; · simp [h0.1, h0.2]
  have hr : 0 < Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) :=
    Real.sqrt_pos.mpr (rabiRadicand_pos hn h0)
  have hΔ : jcDetuning ωf ωs = -Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) *
      Real.cos (jcMixingAngle ωf ωs κ n) := by rw [cos_jcMixingAngle hn h0]; field_simp [hr.ne']
  have hκn : κ * Real.sqrt n = Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) *
      Real.sin (jcMixingAngle ωf ωs κ n) := by
    rw [sin_jcMixingAngle hn hκ h0]; field_simp [hr.ne']
  have hc := (Real.cos_sub (jcMixingAngle ωf ωs κ n) (jcMixingAngle ωf ωs κ n / 2)).symm
  have hs := (Real.sin_sub (jcMixingAngle ωf ωs κ n) (jcMixingAngle ωf ωs κ n / 2)).symm
  rw [show jcMixingAngle ωf ωs κ n - jcMixingAngle ωf ωs κ n / 2 =
    jcMixingAngle ωf ωs κ n / 2 by ring] at hc hs
  refine ⟨?_, ?_⟩ <;> conv_lhs => rw [hΔ, hκn]
  · linear_combination Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) * hc
  · linear_combination Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n) * hs

private lemma jcHamiltonian_pair (ωf ωs κ : ℝ) (k : ℕ) (x y : ℝ) :
    jcHamiltonian ωf ωs κ ((x : ℂ) • jcCoreBasis (k, 0) + (y : ℂ) • jcCoreBasis (k + 1, 1)) =
      ((x * (ωf * k + ωs / 2) + y * (κ / 2 * Real.sqrt ((k : ℝ) + 1)) : ℝ) : ℂ) •
        jcCoreBasis (k, 0) +
      ((x * (κ / 2 * Real.sqrt ((k : ℝ) + 1)) + y * (ωf * (k + 1) - ωs / 2) : ℝ) : ℂ) •
        jcCoreBasis (k + 1, 1) := by
  simp only [map_add, map_smul, jcHamiltonian_basis_zero, jcHamiltonian_basis_one_succ,
    smul_add, smul_smul, ← Complex.ofReal_mul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]

/-- Ground-state eigenvector equation `H |0, g⟩ = E_{0,g} |0, g⟩`. -/
theorem jcHamiltonian_ground (ωf ωs κ : ℝ) : jcHamiltonian ωf ωs κ (jcCoreBasis (0, 1)) =
    (jcGroundEnergy ωs : ℂ) • jcCoreBasis (0, 1) := by
  rw [jcHamiltonian_basis_one_zero, jcGroundEnergy_def]

/-- Upper dressed-state eigenvector equation `H |n, +⟩ = E_{n,+} |n, +⟩` for `1 ≤ n`, `0 ≤ κ`. -/
theorem jcHamiltonian_dressedPlus (ωf ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    jcHamiltonian ωf ωs κ (jcDressedPlusCore ωf ωs κ n) =
      (jcEnergyPlus ωf ωs κ n : ℂ) • jcDressedPlusCore ωf ωs κ n := by
  rcases n with _ | k; · omega
  obtain ⟨h1, h2⟩ := dressed_coupling_identities (ωf := ωf) (ωs := ωs) (κ := κ) hn hκ
  rw [jcDetuning_def] at h1 h2
  simp only [jcDressedPlusCore, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [jcHamiltonian_pair, jcEnergyPlus_def, jcDetuning_def, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 3 <;> push_cast at h1 h2 ⊢
  · linear_combination (1 / 2 : ℝ) * h1
  · linear_combination (1 / 2 : ℝ) * h2

/-- Lower dressed-state eigenvector equation `H |n, -⟩ = E_{n,-} |n, -⟩` for `1 ≤ n`, `0 ≤ κ`. -/
theorem jcHamiltonian_dressedMinus (ωf ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 1 ≤ n) :
    jcHamiltonian ωf ωs κ (jcDressedMinusCore ωf ωs κ n) =
      (jcEnergyMinus ωf ωs κ n : ℂ) • jcDressedMinusCore ωf ωs κ n := by
  rcases n with _ | k; · omega
  obtain ⟨h1, h2⟩ := dressed_coupling_identities (ωf := ωf) (ωs := ωs) (κ := κ) hn hκ
  rw [jcDetuning_def] at h1 h2
  simp only [jcDressedMinusCore, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg, jcHamiltonian_pair, jcEnergyMinus_def,
    jcDetuning_def, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 3 <;> push_cast at h1 h2 ⊢
  · linear_combination (-1 / 2 : ℝ) * h2
  · linear_combination (1 / 2 : ℝ) * h1

/-- Statement erratum witness: `(ω_f + Δ) / 2` disagrees with `-ω_s / 2`. -/
theorem erratum_groundEnergy_discrepancy :
    ((1 : ℝ) + jcDetuning 1 1) / 2 ≠ jcGroundEnergy 1 := by
  norm_num [jcDetuning_def, jcGroundEnergy_def]

/-- Statement erratum witness: unnormalized `|0, e⟩ + |1, g⟩` does not have unit norm. -/
theorem erratum_resonant_unnormalized_norm_ne_one : ‖jcKetE 0 + jcKetG 1‖ ≠ 1 := by
  have hsq : ‖jcKetE 0 + jcKetG 1‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)] <;>
      simp [jcKetE_def, jcKetG_def]; norm_num
  intro h; rw [h] at hsq; norm_num at hsq

/-- Statement erratum witness: `θ = arctan(κ√1 / Δ)` fails to yield an eigenvector at
`(2, 1, 1)`. -/
theorem erratum_nonresonant_arctan_not_eigenvector :
    let θ := Real.arctan (1 / 1)
    let ψ : jcCore :=
      (Real.cos (θ / 2) : ℂ) • jcCoreBasis (0, 0) + (Real.sin (θ / 2) : ℂ) • jcCoreBasis (1, 1)
    ∀ E : ℝ, jcHamiltonian 2 1 1 ψ ≠ (E : ℂ) • ψ := by
  intro θ ψ E hEq
  have hH := jcHamiltonian_pair 2 1 1 0 (Real.cos (θ / 2)) (Real.sin (θ / 2))
  have hc := congrArg (fun v : jcCore ↦ Complex.re (jcCoreBasis.repr v (0, 0))) hEq
  have hs := congrArg (fun v : jcCore ↦ Complex.re (jcCoreBasis.repr v (1, 1))) hEq
  simp only [ψ, hH, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : ((1, 1) : ℕ × Fin 2) ≠ (0, 0)),
    Finsupp.single_eq_of_ne (by decide : ((0, 0) : ℕ × Fin 2) ≠ (1, 1)), smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, Nat.cast_zero, Real.sqrt_one] at hc hs
  have hθ : θ = Real.pi / 4 := by simp [θ]
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by rw [hθ]; positivity) (by rw [hθ]; linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by rw [hθ]; linarith [Real.pi_pos], by rw [hθ]; linarith [Real.pi_pos]⟩
  have hcosθ : 0 < Real.cos θ := by rw [hθ, Real.cos_pi_div_four]; positivity
  have hd : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    simpa [add_halves, sq] using (Real.cos_add (θ / 2) (θ / 2)).symm
  have hk : (1 / 2 : ℝ) * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) +
      Real.sin (θ / 2) * Real.cos (θ / 2) = 0 := by
    linear_combination Real.cos (θ / 2) * hs - Real.sin (θ / 2) * hc
  linarith [mul_pos hsin hcos]

private noncomputable def jcDressedVec (ωf ωs κ : ℝ) : Option (ℕ × Bool) → JCHilbert
  | none => jcKetG 0
  | some (k, true) => jcDressedPlus ωf ωs κ (k + 1)
  | some (k, false) => jcDressedMinus ωf ωs κ (k + 1)

private noncomputable def jcDressedCore (ωf ωs κ : ℝ) : Option (ℕ × Bool) → jcCore
  | none => jcCoreBasis (0, 1)
  | some (k, true) => jcDressedPlusCore ωf ωs κ (k + 1)
  | some (k, false) => jcDressedMinusCore ωf ωs κ (k + 1)

private lemma coe_jcDressedCore_vec (ωf ωs κ : ℝ) (p : Option (ℕ × Bool)) :
    (jcDressedCore ωf ωs κ p : JCHilbert) = jcDressedVec ωf ωs κ p := by
  rcases p with _ | ⟨k, _ | _⟩ <;> simp [jcDressedCore, jcDressedVec, jcDressedMinus, jcDressedPlus]

private lemma rot2d_inv {M : Type*} [AddCommGroup M] [Module ℂ M] (θ : ℝ) (e g : M) :
    e = (Real.cos θ : ℂ) • ((Real.cos θ : ℂ) • e + (Real.sin θ : ℂ) • g) +
          (Real.sin θ : ℂ) • ((Real.sin θ : ℂ) • e - (Real.cos θ : ℂ) • g) ∧
    g = (Real.sin θ : ℂ) • ((Real.cos θ : ℂ) • e + (Real.sin θ : ℂ) • g) -
          (Real.cos θ : ℂ) • ((Real.sin θ : ℂ) • e - (Real.cos θ : ℂ) • g) := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_⟩
  · calc e = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) • e := by rw [h, one_smul]
      _ = _ := by module
  · calc g = ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) • g := by rw [h, one_smul]
      _ = _ := by module

private lemma jcCore_mem_span_dressed (ωf ωs κ : ℝ) (z : jcCore) :
    z ∈ Submodule.span ℂ (Set.range (jcDressedCore ωf ωs κ)) := by
  let S := Submodule.span ℂ (Set.range (jcDressedCore ωf ωs κ))
  rw [← jcCoreBasis.linearCombination_repr z, Finsupp.linearCombination_apply]
  refine S.sum_mem fun ⟨n, i⟩ _ ↦ S.smul_mem _ ?_
  have hp (k : ℕ) : (Real.cos (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcCoreBasis (k, 0) +
      (Real.sin (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcCoreBasis (k + 1, 1) ∈ S :=
    Submodule.subset_span ⟨some (k, true), by simp [jcDressedCore, jcDressedPlusCore]⟩
  have hm (k : ℕ) : (Real.sin (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcCoreBasis (k, 0) -
      (Real.cos (jcMixingAngle ωf ωs κ (k + 1) / 2) : ℂ) • jcCoreBasis (k + 1, 1) ∈ S :=
    Submodule.subset_span ⟨some (k, false), by simp [jcDressedCore, jcDressedMinusCore]⟩
  fin_cases i
  · obtain ⟨h0, _⟩ := rot2d_inv (jcMixingAngle ωf ωs κ (n + 1) / 2)
      (jcCoreBasis (n, 0)) (jcCoreBasis (n + 1, 1))
    change jcCoreBasis (n, 0) ∈ S; rw [h0]
    exact S.add_mem (S.smul_mem _ (hp n)) (S.smul_mem _ (hm n))
  · rcases n with _ | k
    · exact Submodule.subset_span ⟨none, rfl⟩
    · obtain ⟨_, h1⟩ := rot2d_inv (jcMixingAngle ωf ωs κ (k + 1) / 2)
        (jcCoreBasis (k, 0)) (jcCoreBasis (k + 1, 1))
      change jcCoreBasis (k + 1, 1) ∈ S; rw [h1]
      exact S.sub_mem (S.smul_mem _ (hp k)) (S.smul_mem _ (hm k))

private lemma inner_dressed_pair {a₁ b₁ a₂ b₂ : ℝ} {k₁ k₂ : ℕ} :
    inner ℂ ((a₁ : ℂ) • jcKetE k₁ + (b₁ : ℂ) • jcKetG (k₁ + 1))
        ((a₂ : ℂ) • jcKetE k₂ + (b₂ : ℂ) • jcKetG (k₂ + 1)) =
      if k₁ = k₂ then ((a₁ * a₂ + b₁ * b₂ : ℝ) : ℂ) else 0 := by
  by_cases hk : k₁ = k₂
  · subst hk; simp only [↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, inner_jcKetE_jcKetE, inner_jcKetG_jcKetG,
      inner_jcKetE_jcKetG, inner_jcKetG_jcKetE, mul_one, mul_zero, add_zero, zero_add]
    push_cast; ring
  · have hk' : k₁ + 1 ≠ k₂ + 1 := by omega
    simp only [hk, hk', ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_jcKetE_jcKetE, inner_jcKetG_jcKetG, inner_jcKetE_jcKetG,
      inner_jcKetG_jcKetE, mul_zero, add_zero]

private theorem orthonormal_jcDressedVec (ωf ωs κ : ℝ) :
    Orthonormal ℂ (jcDressedVec ωf ωs κ) := by
  rw [orthonormal_iff_ite]; rintro (⟨⟩ | ⟨k₁, b₁⟩) (⟨⟩ | ⟨k₂, b₂⟩)
  · simp only [jcDressedVec, ↓reduceIte, inner_jcKetG_jcKetG]
  · cases b₂ <;> simp [jcDressedVec, inner_add_right, inner_sub_right, inner_smul_right]
  · cases b₁ <;> simp [jcDressedVec, inner_add_left, inner_sub_left, inner_smul_left]
  · cases b₁ <;> cases b₂ <;> simp only [jcDressedVec, jcDressedPlus_succ, jcDressedMinus_succ,
      sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg, inner_dressed_pair] <;>
      by_cases hk : k₁ = k₂ <;> simp [hk, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq,
        ← sq, mul_comm]

private theorem dense_span_jcDressedVec (ωf ωs κ : ℝ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (jcDressedVec ωf ωs κ))).topologicalClosure := by
  rw [← jcBareBasis.dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨p, rfl⟩; rw [← coe_jcCoreBasis]
  have hmap := Submodule.mem_map_of_mem (f := jcCore.subtype)
    (jcCore_mem_span_dressed ωf ωs κ (jcCoreBasis p))
  rw [Submodule.map_span, ← Set.range_comp, show (jcCore.subtype : jcCore → JCHilbert) ∘
    jcDressedCore ωf ωs κ = jcDressedVec ωf ωs κ from
      funext (coe_jcDressedCore_vec ωf ωs κ)] at hmap
  exact hmap

/-- Complete orthonormal Hilbert basis of dressed eigenstates for `JCHilbert`. -/
noncomputable def jcDressedBasis (ωf ωs κ : ℝ) : HilbertBasis (Option (ℕ × Bool)) ℂ JCHilbert :=
  HilbertBasis.mk (orthonormal_jcDressedVec ωf ωs κ) (dense_span_jcDressedVec ωf ωs κ)
@[simp] theorem jcDressedBasis_none (ωf ωs κ : ℝ) : jcDressedBasis ωf ωs κ none = jcKetG 0 := by
  simp [jcDressedBasis, HilbertBasis.coe_mk, jcDressedVec]
@[simp] theorem jcDressedBasis_some_true (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedBasis ωf ωs κ (some (k, true)) = jcDressedPlus ωf ωs κ (k + 1) := by
  simp [jcDressedBasis, HilbertBasis.coe_mk, jcDressedVec]
@[simp] theorem jcDressedBasis_some_false (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedBasis ωf ωs κ (some (k, false)) = jcDressedMinus ωf ωs κ (k + 1) := by
  simp [jcDressedBasis, HilbertBasis.coe_mk, jcDressedVec]

/-- Eigenenergy associated with each index of `jcDressedBasis`. -/
noncomputable def jcDressedEnergy (ωf ωs κ : ℝ) : Option (ℕ × Bool) → ℝ
  | none => jcGroundEnergy ωs
  | some (k, true) => jcEnergyPlus ωf ωs κ (k + 1)
  | some (k, false) => jcEnergyMinus ωf ωs κ (k + 1)
@[simp] theorem jcDressedEnergy_none (ωf ωs κ : ℝ) :
    jcDressedEnergy ωf ωs κ none = jcGroundEnergy ωs := by rfl
@[simp] theorem jcDressedEnergy_some_true (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedEnergy ωf ωs κ (some (k, true)) = jcEnergyPlus ωf ωs κ (k + 1) := by rfl
@[simp] theorem jcDressedEnergy_some_false (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedEnergy ωf ωs κ (some (k, false)) = jcEnergyMinus ωf ωs κ (k + 1) := by rfl

private lemma coe_jcDressedCore (ωf ωs κ : ℝ) (p : Option (ℕ × Bool)) :
    (jcDressedCore ωf ωs κ p : JCHilbert) = jcDressedBasis ωf ωs κ p := by
  rw [coe_jcDressedCore_vec]; rcases p with _ | ⟨k, _ | _⟩ <;> simp [jcDressedVec]

private lemma jcHamiltonian_dressedCore (ωf ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (p : Option (ℕ × Bool)) : jcHamiltonian ωf ωs κ (jcDressedCore ωf ωs κ p) =
      (jcDressedEnergy ωf ωs κ p : ℂ) • jcDressedCore ωf ωs κ p := by
  rcases p with _ | ⟨k, _ | _⟩
  · exact jcHamiltonian_ground ωf ωs κ
  · exact jcHamiltonian_dressedMinus ωf ωs hκ (Nat.succ_pos k)
  · exact jcHamiltonian_dressedPlus ωf ωs hκ (Nat.succ_pos k)

/-- `jcHamiltonian ωf ωs κ` is symmetric on `jcCore` for all `0 ≤ κ`. -/
theorem jcHamiltonian_isSymmetric (ωf ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    (jcHamiltonian ωf ωs κ).IsSymmetric := by
  intro x y
  induction jcCore_mem_span_dressed ωf ωs κ x using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h1 h2 => simp only [map_add, inner_add_left, h1, h2]
  | smul _ _ _ hu => rw [map_smul, inner_smul_left, inner_smul_left, hu]
  | mem _ hu =>
    rcases hu with ⟨p, rfl⟩
    induction jcCore_mem_span_dressed ωf ωs κ y using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [map_add, inner_add_right, h1, h2]
    | smul _ _ _ hv => rw [map_smul, inner_smul_right, inner_smul_right, hv]
    | mem _ hv =>
      rcases hv with ⟨q, rfl⟩
      rw [jcHamiltonian_dressedCore ωf ωs hκ p, jcHamiltonian_dressedCore ωf ωs hκ q,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      change (jcDressedEnergy ωf ωs κ p : ℂ) * inner ℂ (jcDressedCore ωf ωs κ p : JCHilbert)
          (jcDressedCore ωf ωs κ q : JCHilbert) = (jcDressedEnergy ωf ωs κ q : ℂ) *
          inner ℂ (jcDressedCore ωf ωs κ p : JCHilbert) (jcDressedCore ωf ωs κ q : JCHilbert)
      rw [coe_jcDressedCore, coe_jcDressedCore]
      by_cases hpq : p = q; · subst hpq; rfl
      · simp [(jcDressedBasis ωf ωs κ).orthonormal.2 hpq]

/-! ### Unitary time-evolution group and Schrödinger derivative -/

private lemma memℓp_jcPhaseSeq (ωf ωs κ t : ℝ) :
    Memℓp (fun p ↦ Complex.exp (-Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ) * (t : ℂ))) ∞ :=
  memℓp_infty ⟨1, by rintro _ ⟨p, rfl⟩; dsimp only; rw [show -Complex.I *
    (jcDressedEnergy ωf ωs κ p : ℂ) * (t : ℂ) = ((-(jcDressedEnergy ωf ωs κ p * t) : ℝ) : ℂ) *
      Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]⟩

/-- Unitary evolution operator `U_t = exp(-i H t)` acting diagonally in `jcDressedBasis`. -/
noncomputable def jcUnitary (ωf ωs κ t : ℝ) : JCHilbert →L[ℂ] JCHilbert :=
  let b := jcDressedBasis ωf ωs κ
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L lp.diagonalCLM (p := 2)
    ⟨fun p ↦ Complex.exp (-Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ) * (t : ℂ)),
      memℓp_jcPhaseSeq ωf ωs κ t⟩ ∘L b.repr.toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem jcUnitary_repr (ωf ωs κ t : ℝ) (x : JCHilbert) (p : Option (ℕ × Bool)) :
    (jcDressedBasis ωf ωs κ).repr (jcUnitary ωf ωs κ t x) p =
      Complex.exp (-Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ) * (t : ℂ)) *
        (jcDressedBasis ωf ωs κ).repr x p := by
  simp [jcUnitary, LinearIsometryEquiv.coe_toContinuousLinearEquiv]

private lemma clm_eq_of_hilbertBasis {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : HilbertBasis ι ℂ E)
    {A B : E →L[ℂ] E} (h : ∀ i, A (b i) = B (b i)) : A = B := by
  ext x; rw [← ((b.hasSum_repr x).mapL A).tsum_eq, ← ((b.hasSum_repr x).mapL B).tsum_eq]
  exact tsum_congr fun i ↦ by simp_rw [map_smul, h i]

@[simp] theorem jcUnitary_apply_basis (ωf ωs κ t : ℝ) (p : Option (ℕ × Bool)) :
    jcUnitary ωf ωs κ t (jcDressedBasis ωf ωs κ p) =
      Complex.exp (-Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ) * (t : ℂ)) •
        jcDressedBasis ωf ωs κ p := by
  apply (jcDressedBasis ωf ωs κ).repr.injective; ext q
  simp only [jcUnitary_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases hqp : q = p <;> simp [hqp]
theorem jcUnitary_apply_ground (ωf ωs κ t : ℝ) : jcUnitary ωf ωs κ t (jcKetG 0) =
    Complex.exp (-Complex.I * (jcGroundEnergy ωs : ℂ) * (t : ℂ)) • jcKetG 0 := by
  simpa using jcUnitary_apply_basis ωf ωs κ t none
theorem jcUnitary_apply_dressedPlus (ωf ωs κ t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    jcUnitary ωf ωs κ t (jcDressedPlus ωf ωs κ n) =
      Complex.exp (-Complex.I * (jcEnergyPlus ωf ωs κ n : ℂ) * (t : ℂ)) •
        jcDressedPlus ωf ωs κ n := by
  rcases n with _ | k; · omega
  simpa using jcUnitary_apply_basis ωf ωs κ t (some (k, true))
theorem jcUnitary_apply_dressedMinus (ωf ωs κ t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    jcUnitary ωf ωs κ t (jcDressedMinus ωf ωs κ n) =
      Complex.exp (-Complex.I * (jcEnergyMinus ωf ωs κ n : ℂ) * (t : ℂ)) •
        jcDressedMinus ωf ωs κ n := by
  rcases n with _ | k; · omega
  simpa using jcUnitary_apply_basis ωf ωs κ t (some (k, false))
@[simp] theorem jcUnitary_zero (ωf ωs κ : ℝ) :
    jcUnitary ωf ωs κ 0 = ContinuousLinearMap.id ℂ JCHilbert :=
  clm_eq_of_hilbertBasis (jcDressedBasis ωf ωs κ) fun p ↦ by simp
/-- Group composition law `U_{s+t} = U_s ∘ U_t`. -/
theorem jcUnitary_add (ωf ωs κ s t : ℝ) :
    jcUnitary ωf ωs κ (s + t) = jcUnitary ωf ωs κ s ∘L jcUnitary ωf ωs κ t := by
  refine clm_eq_of_hilbertBasis (jcDressedBasis ωf ωs κ) fun p ↦ ?_
  simp only [jcUnitary_apply_basis, ContinuousLinearMap.comp_apply, map_smul, smul_smul,
    ← Complex.exp_add]; congr 2; push_cast; ring
@[simp] theorem jcUnitary_adjoint (ωf ωs κ t : ℝ) :
    (jcUnitary ωf ωs κ t).adjoint = jcUnitary ωf ωs κ (-t) := by
  ext x; apply (jcDressedBasis ωf ωs κ).repr.injective; ext p
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, jcUnitary_apply_basis,
    inner_smul_left, ← Complex.exp_conj, jcUnitary_repr, ← HilbertBasis.repr_apply_apply]
  simp [Complex.conj_ofReal]
theorem jcUnitary_comp_adjoint (ωf ωs κ t : ℝ) : jcUnitary ωf ωs κ t ∘L
    (jcUnitary ωf ωs κ t).adjoint = ContinuousLinearMap.id ℂ JCHilbert := by
  rw [jcUnitary_adjoint, ← jcUnitary_add, add_neg_cancel, jcUnitary_zero]
theorem jcUnitary_adjoint_comp (ωf ωs κ t : ℝ) : (jcUnitary ωf ωs κ t).adjoint ∘L
    jcUnitary ωf ωs κ t = ContinuousLinearMap.id ℂ JCHilbert := by
  rw [jcUnitary_adjoint, ← jcUnitary_add, neg_add_cancel, jcUnitary_zero]
/-- `jcUnitary ωf ωs κ t` belongs to the unitary group. -/
theorem jcUnitary_mem_unitary (ωf ωs κ t : ℝ) :
    jcUnitary ωf ωs κ t ∈ unitary (JCHilbert →L[ℂ] JCHilbert) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, jcUnitary_adjoint_comp, jcUnitary_comp_adjoint,
    ContinuousLinearMap.one_def]; exact ⟨rfl, rfl⟩
@[simp] theorem inner_jcUnitary (ωf ωs κ t : ℝ) (x y : JCHilbert) :
    inner ℂ (jcUnitary ωf ωs κ t x) (jcUnitary ωf ωs κ t y) = inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  simpa using congrArg (inner ℂ x) (DFunLike.congr_fun (jcUnitary_adjoint_comp ωf ωs κ t) y)
@[simp] theorem norm_jcUnitary_apply (ωf ωs κ t : ℝ) (x : JCHilbert) :
    ‖jcUnitary ωf ωs κ t x‖ = ‖x‖ := by
  have h : ‖jcUnitary ωf ωs κ t x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq (𝕜 := ℂ), ← Complex.ofReal_pow] using
      congrArg Complex.re (inner_jcUnitary ωf ωs κ t x x)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Strong continuity of `t ↦ jcUnitary ωf ωs κ t x`. -/
theorem continuous_jcUnitary_apply (ωf ωs κ : ℝ) (x : JCHilbert) :
    Continuous (fun t : ℝ ↦ jcUnitary ωf ωs κ t x) := by
  rw [Metric.continuous_iff]; intro t₀ ε hε
  have hspan (y : JCHilbert) (hy : y ∈ Submodule.span ℂ (Set.range (jcDressedBasis ωf ωs κ))) :
      Continuous (fun t : ℝ ↦ jcUnitary ωf ωs κ t y) := by
    induction hy using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨p, rfl⟩; simp_rw [jcUnitary_apply_basis]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const
    | zero => simpa using continuous_const
    | add _ _ _ _ hu hv => simp_rw [map_add]; exact hu.add hv
    | smul c _ _ hu => simp_rw [map_smul]; exact hu.const_smul c
  have hd : x ∈ (Submodule.span ℂ (Set.range (jcDressedBasis ωf ωs κ))).topologicalClosure :=
    (jcDressedBasis ωf ωs κ).dense_span ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hd
  obtain ⟨y, hy_span, hy_dist⟩ := hd (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuous_iff.mp (hspan y hy_span) t₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩; rw [dist_eq_norm] at hy_dist ⊢
  have hlt := hδ_bound t ht; rw [dist_eq_norm] at hlt
  calc ‖jcUnitary ωf ωs κ t x - jcUnitary ωf ωs κ t₀ x‖
      = ‖jcUnitary ωf ωs κ t (x - y) + (jcUnitary ωf ωs κ t y - jcUnitary ωf ωs κ t₀ y) +
          jcUnitary ωf ωs κ t₀ (y - x)‖ := by simp only [map_sub]; abel_nf
    _ ≤ ‖jcUnitary ωf ωs κ t (x - y)‖ + ‖jcUnitary ωf ωs κ t y - jcUnitary ωf ωs κ t₀ y‖ +
          ‖jcUnitary ωf ωs κ t₀ (y - x)‖ := by grw [norm_add_le, norm_add_le]
    _ < ε := by rw [norm_jcUnitary_apply, norm_jcUnitary_apply, norm_sub_rev y x]; linarith

/-- Exact Schrödinger equation `(d/dt)(U_t ψ) = -i U_t (H ψ)` on `jcCore`. -/
theorem hasDerivAt_jcUnitary_apply_core (ωf ωs : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (ψ : jcCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ jcUnitary ωf ωs κ s (ψ : JCHilbert))
      (-Complex.I • jcUnitary ωf ωs κ t ((jcHamiltonian ωf ωs κ ψ : jcCore) : JCHilbert)) t := by
  induction jcCore_mem_span_dressed ωf ωs κ ψ using Submodule.span_induction with
  | zero => simpa using hasDerivAt_const t (0 : JCHilbert)
  | add _ _ _ _ hx hy =>
    convert hx.fun_add hy using 1; · ext s; simp
    · rw [map_add, Submodule.coe_add, map_add, smul_add]
  | smul c _ _ hx =>
    convert hx.fun_const_smul c using 1; · ext s; simp
    · rw [map_smul, Submodule.coe_smul, map_smul, smul_comm (-Complex.I) c]
  | mem _ h =>
    rcases h with ⟨p, rfl⟩; simp_rw [coe_jcDressedCore, jcUnitary_apply_basis]
    have hE : HasDerivAt (fun s : ℝ ↦ -Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ) * (s : ℂ))
        (-Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ)) t := by
      simpa [mul_assoc, neg_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
          (-Complex.I * (jcDressedEnergy ωf ωs κ p : ℂ))
    convert hE.cexp.smul_const (jcDressedBasis ωf ωs κ p) using 1
    rw [jcHamiltonian_dressedCore ωf ωs hκ p, Submodule.coe_smul, coe_jcDressedCore, map_smul,
      jcUnitary_apply_basis, smul_smul, smul_smul]; congr 1; ring

/-! ### Monotonicity of eigenenergy sequences and minimal threshold `M₀` -/

/-- Upper dressed eigenenergy sequence `J_k = E_{k+1,+}` for `k : ℕ`. -/
noncomputable def jcSeqJ (ωf ωs κ : ℝ) (k : ℕ) : ℝ := jcEnergyPlus ωf ωs κ (k + 1)
/-- Lower dressed eigenenergy sequence `S_0 = E_{0,g}`, `S_k = E_{k,-}` for `k ≥ 1`. -/
noncomputable def jcSeqS (ωf ωs κ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then jcGroundEnergy ωs else jcEnergyMinus ωf ωs κ k
theorem jcSeqJ_def (ωf ωs κ : ℝ) (k : ℕ) :
    jcSeqJ ωf ωs κ k = jcEnergyPlus ωf ωs κ (k + 1) := by rfl
@[simp] theorem jcSeqS_zero (ωf ωs κ : ℝ) : jcSeqS ωf ωs κ 0 = jcGroundEnergy ωs := by simp [jcSeqS]
@[simp] theorem jcSeqS_of_pos (ωf ωs κ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    jcSeqS ωf ωs κ k = jcEnergyMinus ωf ωs κ k := by simp [jcSeqS, Nat.ne_of_gt hk]

/-- Strict monotonicity of `J_k = E_{k+1,+}` for all `0 < ω_f`. -/
theorem strictMono_jcSeqJ {ωf : ℝ} (hωf : 0 < ωf) (ωs κ : ℝ) : StrictMono (jcSeqJ ωf ωs κ) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  simp only [jcSeqJ, jcEnergyPlus, Nat.cast_add, Nat.cast_one]
  have := Real.sqrt_le_sqrt (show jcDetuning ωf ωs ^ 2 + κ ^ 2 * (k + 1) ≤
    jcDetuning ωf ωs ^ 2 + κ ^ 2 * (k + 1 + 1) by gcongr; linarith)
  linarith

private lemma exists_jcMinThreshold {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ) (ωs : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ (κ = 0 ∨
      (Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1)) +
        Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * m))⁻¹ < 2 * ωf / κ ^ 2) := by
  by_cases hκ0 : κ = 0; · exact ⟨1, le_rfl, Or.inl hκ0⟩
  have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
  let m : ℕ := Nat.floor ((κ / (2 * ωf)) ^ 2) + 1
  refine ⟨m, Nat.le_add_left 1 _, Or.inr ?_⟩
  have hsqrt : κ / (2 * ωf) < Real.sqrt m := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ κ / (2 * ωf))]
    exact Real.sqrt_lt_sqrt (by positivity) (by simpa [m] using Nat.lt_floor_add_one _)
  have h1 : κ ^ 2 / (2 * ωf) < κ * Real.sqrt m := by
    calc κ ^ 2 / (2 * ωf) = κ * (κ / (2 * ωf)) := by ring
      _ < κ * Real.sqrt m := mul_lt_mul_of_pos_left hsqrt hκpos
  have h2 : κ * Real.sqrt m = Real.sqrt (κ ^ 2 * m) := by
    rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
  have hsum : κ ^ 2 / (2 * ωf) < Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1)) +
      Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * m) := by
    have hsq := Real.sqrt_le_sqrt (show κ ^ 2 * m ≤ jcDetuning ωf ωs ^ 2 + κ ^ 2 * m by
      linarith [sq_nonneg (jcDetuning ωf ωs)])
    linarith [Real.sqrt_nonneg (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1))]
  simpa [inv_div] using inv_strictAnti₀ (by positivity : 0 < κ ^ 2 / (2 * ωf)) hsum

/-- Minimal threshold `M₀ ≥ 1` above which `jcSeqS` is strictly increasing. -/
noncomputable def jcMinThreshold (ωf ωs κ : ℝ) : ℕ :=
  if h : 0 < ωf ∧ 0 ≤ κ then Nat.find (exists_jcMinThreshold h.1 h.2 ωs) else 1
theorem one_le_jcMinThreshold (ωf ωs κ : ℝ) : 1 ≤ jcMinThreshold ωf ωs κ := by
  dsimp only [jcMinThreshold]; split_ifs with h
  · exact (Nat.find_spec (exists_jcMinThreshold h.1 h.2 ωs)).1
  · exact le_rfl
/-- When `κ = 0` and `ω_f > 0`, the minimal threshold is `M₀ = 1`. -/
theorem jcMinThreshold_eq_one_of_kappa_eq_zero {ωf : ℝ} (hωf : 0 < ωf) (ωs : ℝ) :
    jcMinThreshold ωf ωs 0 = 1 := by
  dsimp only [jcMinThreshold]; split_ifs with h
  · exact le_antisymm (Nat.find_min' _ ⟨le_rfl, Or.inl rfl⟩)
      (Nat.find_spec (exists_jcMinThreshold h.1 h.2 ωs)).1
  · exact absurd ⟨hωf, le_rfl⟩ h
/-- When `κ > 0` and `ω_f > 0`, `M₀ = jcMinThreshold ωf ωs κ` satisfies eq. (194). -/
theorem jcMinThreshold_spec_of_pos {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 < κ) (ωs : ℝ) :
    (Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (jcMinThreshold ωf ωs κ + 1)) +
      Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * jcMinThreshold ωf ωs κ))⁻¹ < 2 * ωf / κ ^ 2 := by
  dsimp only [jcMinThreshold]; split_ifs with h
  · exact (Nat.find_spec (exists_jcMinThreshold h.1 h.2 ωs)).2.resolve_left hκ.ne'
  · exact absurd ⟨hωf, hκ.le⟩ h
/-- Characterization of eq. (194) for `m ≥ 1` when `κ > 0` and `ω_f > 0`. -/
theorem jcMinThreshold_le_iff_of_pos {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 < κ) (ωs : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    jcMinThreshold ωf ωs κ ≤ m ↔
      (Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1)) +
        Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * m))⁻¹ < 2 * ωf / κ ^ 2 := by
  refine ⟨fun hle ↦ ?_, fun hineq ↦ ?_⟩
  · have hm' : (jcMinThreshold ωf ωs κ : ℝ) ≤ m := by exact_mod_cast hle
    have hM0 : (0 : ℝ) < jcMinThreshold ωf ωs κ := by
      exact_mod_cast one_le_jcMinThreshold ωf ωs κ
    have hmono : Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (jcMinThreshold ωf ωs κ + 1)) +
        Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * jcMinThreshold ωf ωs κ) ≤
        Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1)) +
          Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * m) := by gcongr
    exact (inv_anti₀ (by positivity) hmono).trans_lt (jcMinThreshold_spec_of_pos hωf hκ ωs)
  · dsimp only [jcMinThreshold]; split_ifs with h
    · exact Nat.find_min' _ ⟨hm, Or.inr hineq⟩
    · exact absurd ⟨hωf, hκ.le⟩ h
/-- Minimality of `jcMinThreshold ωf ωs κ` among integers `m ≥ 1`. -/
theorem jcMinThreshold_minimal {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 < κ) (ωs : ℝ)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < jcMinThreshold ωf ωs κ) :
    2 * ωf / κ ^ 2 ≤
      (Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (m + 1)) +
        Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * m))⁻¹ := by
  by_contra! hlt; exact absurd ((jcMinThreshold_le_iff_of_pos hωf hκ ωs hm1).mpr hlt) (by omega)

/-- Strict monotonicity of the tail of `jcSeqS` on `{k | jcMinThreshold ωf ωs κ ≤ k}`. -/
theorem strictMonoOn_jcSeqS {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ) (ωs : ℝ) :
    StrictMonoOn (jcSeqS ωf ωs κ) {k : ℕ | jcMinThreshold ωf ωs κ ≤ k} := by
  have hstep (n : ℕ) (hn : jcMinThreshold ωf ωs κ ≤ n) :
      jcSeqS ωf ωs κ n < jcSeqS ωf ωs κ (n + 1) := by
    have hn1 : 1 ≤ n := (one_le_jcMinThreshold ωf ωs κ).trans hn
    rw [jcSeqS_of_pos _ _ _ hn1, jcSeqS_of_pos _ _ _ (by omega), ← sub_pos]
    simp only [jcEnergyMinus, Nat.cast_add, Nat.cast_one]
    by_cases hκ0 : κ = 0; · simp [hκ0]; linarith
    have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hκ0)
    have hineq := (jcMinThreshold_le_iff_of_pos hωf hκpos ωs hn1).mp hn
    set A := Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * (n + 1))
    set B := Real.sqrt (jcDetuning ωf ωs ^ 2 + κ ^ 2 * n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsum_pos : 0 < A + B := by positivity
    have hmul : (A - B) * (A + B) = κ ^ 2 := by
      rw [mul_comm, ← sq_sub_sq A B, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hlt := mul_lt_mul_of_pos_left hineq (sq_pos_of_pos hκpos)
    rw [show κ ^ 2 * (2 * ωf / κ ^ 2) = 2 * ωf by field_simp [hκpos.ne'],
      show κ ^ 2 * (A + B)⁻¹ = A - B by rw [← hmul]; field_simp [hsum_pos.ne']] at hlt
    linarith
  intro a ha b _ hab; change jcMinThreshold ωf ωs κ ≤ a at ha
  have hind (d : ℕ) : jcSeqS ωf ωs κ a < jcSeqS ωf ωs κ (a + d + 1) := by
    induction d with | zero => exact hstep a ha | succ d ih => exact ih.trans (hstep _ (by omega))
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d + 1 := ⟨b - a - 1, by omega⟩; exact hind d

/-- For any `K₀ ≥ M₀`, the shifted tail `k ↦ S_{k + K₀}` is strictly increasing. -/
theorem jcSeqS_strictMono_ge {ωf κ : ℝ} (hωf : 0 < ωf) (hκ : 0 ≤ κ) (ωs : ℝ)
    {K₀ : ℕ} (hK₀ : jcMinThreshold ωf ωs κ ≤ K₀) :
    StrictMono (fun k : ℕ ↦ jcSeqS ωf ωs κ (k + K₀)) :=
  fun a b hk ↦ strictMonoOn_jcSeqS hωf hκ ωs
    (hK₀.trans (Nat.le_add_left K₀ a)) (hK₀.trans (Nat.le_add_left K₀ b)) (by omega)

/-! ### Orthogonal direct-sum decomposition `ℋ = ℋ₁ ⊕ ℋ₂ ⊕ ℋ₃` -/

/-- Upper dressed subspace `ℋ₁ = closure(span{|n, +⟩ : n ≥ 1})`. -/
noncomputable def jcSubspace1 (ωf ωs κ : ℝ) : Submodule ℂ JCHilbert :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ jcDressedPlus ωf ωs κ (k + 1))).topologicalClosure
/-- Shifted lower dressed subspace `ℋ₂(K₀) = closure(span{|n, -⟩ : n ≥ K₀})`. -/
noncomputable def jcSubspace2 (ωf ωs κ : ℝ) (K₀ : ℕ) : Submodule ℂ JCHilbert :=
  (Submodule.span ℂ (Set.range fun k : ℕ ↦ jcDressedMinus ωf ωs κ (k + K₀))).topologicalClosure
/-- Finite-dimensional subspace `ℋ₃(K₀) = span({|0, g⟩} ∪ {|n, -⟩ : 1 ≤ n < K₀})`. -/
noncomputable def jcSubspace3 (ωf ωs κ : ℝ) (K₀ : ℕ) : Submodule ℂ JCHilbert := Submodule.span ℂ
  ({jcKetG 0} ∪ {v | ∃ n : ℕ, 1 ≤ n ∧ n < K₀ ∧ v = jcDressedMinus ωf ωs κ n})
theorem jcSubspace1_def (ωf ωs κ : ℝ) : jcSubspace1 ωf ωs κ = (Submodule.span ℂ
    (Set.range fun k : ℕ ↦ jcDressedPlus ωf ωs κ (k + 1))).topologicalClosure := by rfl
theorem jcSubspace2_def (ωf ωs κ : ℝ) (K₀ : ℕ) : jcSubspace2 ωf ωs κ K₀ = (Submodule.span ℂ
    (Set.range fun k : ℕ ↦ jcDressedMinus ωf ωs κ (k + K₀))).topologicalClosure := by rfl
theorem jcSubspace3_def (ωf ωs κ : ℝ) (K₀ : ℕ) : jcSubspace3 ωf ωs κ K₀ = Submodule.span ℂ
    ({jcKetG 0} ∪ {v | ∃ n : ℕ, 1 ≤ n ∧ n < K₀ ∧ v = jcDressedMinus ωf ωs κ n}) := by rfl
theorem isClosed_jcSubspace1 (ωf ωs κ : ℝ) : IsClosed (jcSubspace1 ωf ωs κ : Set JCHilbert) :=
  jcSubspace1_def ωf ωs κ ▸ Submodule.isClosed_topologicalClosure _
theorem isClosed_jcSubspace2 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    IsClosed (jcSubspace2 ωf ωs κ K₀ : Set JCHilbert) :=
  jcSubspace2_def ωf ωs κ K₀ ▸ Submodule.isClosed_topologicalClosure _
instance instFiniteDimensionalJcSubspace3 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    FiniteDimensional ℂ (jcSubspace3 ωf ωs κ K₀) :=
  jcSubspace3_def ωf ωs κ K₀ ▸ FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton _).union
    (((Set.finite_Iio K₀).image _).subset fun _ ⟨n, _, hn, hv⟩ ↦ ⟨n, hn, hv.symm⟩))
instance instCompleteSpaceJcSubspace1 (ωf ωs κ : ℝ) : CompleteSpace (jcSubspace1 ωf ωs κ) :=
  (isClosed_jcSubspace1 ωf ωs κ).completeSpace_coe
instance instCompleteSpaceJcSubspace2 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    CompleteSpace (jcSubspace2 ωf ωs κ K₀) := (isClosed_jcSubspace2 ωf ωs κ K₀).completeSpace_coe
instance instCompleteSpaceJcSubspace3 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    CompleteSpace (jcSubspace3 ωf ωs κ K₀) := FiniteDimensional.completeSpace ℂ _
instance instHasOrthogonalProjectionJcSubspace1 (ωf ωs κ : ℝ) :
    (jcSubspace1 ωf ωs κ).HasOrthogonalProjection := .ofCompleteSpace _
instance instHasOrthogonalProjectionJcSubspace2 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    (jcSubspace2 ωf ωs κ K₀).HasOrthogonalProjection := .ofCompleteSpace _
instance instHasOrthogonalProjectionJcSubspace3 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    (jcSubspace3 ωf ωs κ K₀).HasOrthogonalProjection := .ofCompleteSpace _
theorem jcDressedPlus_mem_jcSubspace1 (ωf ωs κ : ℝ) (k : ℕ) :
    jcDressedPlus ωf ωs κ (k + 1) ∈ jcSubspace1 ωf ωs κ :=
  jcSubspace1_def ωf ωs κ ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
theorem jcDressedMinus_mem_jcSubspace2 (ωf ωs κ : ℝ) (K₀ k : ℕ) :
    jcDressedMinus ωf ωs κ (k + K₀) ∈ jcSubspace2 ωf ωs κ K₀ :=
  jcSubspace2_def ωf ωs κ K₀ ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
theorem jcKetG_zero_mem_jcSubspace3 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    jcKetG 0 ∈ jcSubspace3 ωf ωs κ K₀ :=
  jcSubspace3_def ωf ωs κ K₀ ▸ Submodule.subset_span (Set.mem_union_left _ rfl)
theorem jcDressedMinus_mem_jcSubspace3 (ωf ωs κ : ℝ) {K₀ n : ℕ} (hn1 : 1 ≤ n) (hn2 : n < K₀) :
    jcDressedMinus ωf ωs κ n ∈ jcSubspace3 ωf ωs κ K₀ :=
  jcSubspace3_def ωf ωs κ K₀ ▸ Submodule.subset_span (Set.mem_union_right _ ⟨n, hn1, hn2, rfl⟩)

private lemma orthogonal_of_topologicalClosure_span {S₁ S₂ : Set JCHilbert}
    (h : ∀ u ∈ S₁, ∀ v ∈ S₂, inner ℂ u v = 0) :
    (Submodule.span ℂ S₁).topologicalClosure ⟂ (Submodule.span ℂ S₂).topologicalClosure := by
  intro x hx y hy
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp <|
    ((Submodule.span ℂ S₁).topologicalClosure_minimal (Submodule.span_le.mpr fun u hu ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <| inner_eq_zero_symm.mp <|
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp <|
          ((Submodule.span ℂ S₂).topologicalClosure_minimal (Submodule.span_le.mpr fun v hv ↦
            Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h u hu v hv))
            (Submodule.isClosed_orthogonal _) hy)) (Submodule.isClosed_orthogonal _) hx)

/-- `jcSubspace1` and `jcSubspace2 K₀` are orthogonal for `1 ≤ K₀`. -/
theorem jcSubspace1_orthogonal_jcSubspace2 (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    jcSubspace1 ωf ωs κ ⟂ jcSubspace2 ωf ωs κ K₀ := by
  refine orthogonal_of_topologicalClosure_span ?_
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, k₂ + K₀ = m + 1 := ⟨k₂ + K₀ - 1, by omega⟩
  dsimp only; rw [hm, ← jcDressedBasis_some_true ωf ωs κ k₁, ← jcDressedBasis_some_false ωf ωs κ m]
  exact (jcDressedBasis ωf ωs κ).orthonormal.2 (by simp)
/-- `jcSubspace1` and `jcSubspace3 K₀` are orthogonal. -/
theorem jcSubspace1_orthogonal_jcSubspace3 (ωf ωs κ : ℝ) (K₀ : ℕ) :
    jcSubspace1 ωf ωs κ ⟂ jcSubspace3 ωf ωs κ K₀ := by
  rw [jcSubspace1_def, ← (jcSubspace3 ωf ωs κ K₀).topologicalClosure_eq_self, jcSubspace3_def]
  refine orthogonal_of_topologicalClosure_span ?_
  rintro _ ⟨k, rfl⟩ v (rfl | ⟨n, hn1, _, rfl⟩)
  · dsimp only; rw [← jcDressedBasis_some_true ωf ωs κ k, ← jcDressedBasis_none ωf ωs κ]
    exact (jcDressedBasis ωf ωs κ).orthonormal.2 (by simp)
  · rcases n with _ | m; · omega
    dsimp only; rw [← jcDressedBasis_some_true ωf ωs κ k, ← jcDressedBasis_some_false ωf ωs κ m]
    exact (jcDressedBasis ωf ωs κ).orthonormal.2 (by simp)
/-- `jcSubspace2 K₀` and `jcSubspace3 K₀` are orthogonal for `1 ≤ K₀`. -/
theorem jcSubspace2_orthogonal_jcSubspace3 (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    jcSubspace2 ωf ωs κ K₀ ⟂ jcSubspace3 ωf ωs κ K₀ := by
  rw [jcSubspace2_def, ← (jcSubspace3 ωf ωs κ K₀).topologicalClosure_eq_self, jcSubspace3_def]
  refine orthogonal_of_topologicalClosure_span ?_
  rintro _ ⟨k, rfl⟩ v (rfl | ⟨n, hn1, _, rfl⟩) <;>
    obtain ⟨m₁, hm₁⟩ : ∃ m, k + K₀ = m + 1 := ⟨k + K₀ - 1, by omega⟩
  · dsimp only; rw [hm₁, ← jcDressedBasis_some_false ωf ωs κ m₁, ← jcDressedBasis_none ωf ωs κ]
    exact (jcDressedBasis ωf ωs κ).orthonormal.2 (by simp)
  · rcases n with _ | m₂; · omega
    dsimp only; rw [hm₁, ← jcDressedBasis_some_false ωf ωs κ m₁,
      ← jcDressedBasis_some_false ωf ωs κ m₂]
    exact (jcDressedBasis ωf ωs κ).orthonormal.2 (by simp [show m₁ ≠ m₂ by omega])

private lemma starProjection_eq_zero_of_ortho {U V : Submodule ℂ JCHilbert}
    [U.HasOrthogonalProjection] (h : U ⟂ V) {x : JCHilbert} (hx : x ∈ V) :
    U.starProjection x = 0 := by
  rw [Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h.symm hx), Submodule.coe_zero]

/-- Resolution of the identity `P₁ + P₂ + P₃ = id` for `1 ≤ K₀`. -/
theorem jcStarProjection_sum_eq_id (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    (jcSubspace1 ωf ωs κ).starProjection + (jcSubspace2 ωf ωs κ K₀).starProjection +
      (jcSubspace3 ωf ωs κ K₀).starProjection = ContinuousLinearMap.id ℂ JCHilbert := by
  refine clm_eq_of_hilbertBasis (jcDressedBasis ωf ωs κ) fun p ↦ ?_
  have h12 := jcSubspace1_orthogonal_jcSubspace2 ωf ωs κ hK₀
  have h13 := jcSubspace1_orthogonal_jcSubspace3 ωf ωs κ K₀
  have h23 := jcSubspace2_orthogonal_jcSubspace3 ωf ωs κ hK₀
  simp only [add_apply, ContinuousLinearMap.id_apply]
  rcases p with _ | ⟨k, _ | _⟩
  · have hm : jcDressedBasis ωf ωs κ none ∈ jcSubspace3 ωf ωs κ K₀ := by
      simpa using jcKetG_zero_mem_jcSubspace3 ωf ωs κ K₀
    rw [starProjection_eq_zero_of_ortho h13 hm, starProjection_eq_zero_of_ortho h23 hm,
      Submodule.starProjection_eq_self_iff.mpr hm, zero_add, zero_add]
  · by_cases hk : k + 1 < K₀
    · have hm : jcDressedBasis ωf ωs κ (some (k, false)) ∈ jcSubspace3 ωf ωs κ K₀ := by
        simpa using jcDressedMinus_mem_jcSubspace3 ωf ωs κ (Nat.succ_pos k) hk
      rw [starProjection_eq_zero_of_ortho h13 hm, starProjection_eq_zero_of_ortho h23 hm,
        Submodule.starProjection_eq_self_iff.mpr hm, zero_add, zero_add]
    · have hm : jcDressedBasis ωf ωs κ (some (k, false)) ∈ jcSubspace2 ωf ωs κ K₀ := by
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hk)] using
          jcDressedMinus_mem_jcSubspace2 ωf ωs κ K₀ (k + 1 - K₀)
      rw [starProjection_eq_zero_of_ortho h12 hm, Submodule.starProjection_eq_self_iff.mpr hm,
        starProjection_eq_zero_of_ortho h23.symm hm, zero_add, add_zero]
  · have hm : jcDressedBasis ωf ωs κ (some (k, true)) ∈ jcSubspace1 ωf ωs κ := by
      simpa using jcDressedPlus_mem_jcSubspace1 ωf ωs κ k
    rw [Submodule.starProjection_eq_self_iff.mpr hm, starProjection_eq_zero_of_ortho h12.symm hm,
      starProjection_eq_zero_of_ortho h13.symm hm, add_zero, add_zero]

/-- Direct-sum spanning property `ℋ₁ ⊔ ℋ₂ ⊔ ℋ₃ = ⊤` for `1 ≤ K₀`. -/
theorem jcSubspace1_sup_jcSubspace2_sup_jcSubspace3 (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    jcSubspace1 ωf ωs κ ⊔ jcSubspace2 ωf ωs κ K₀ ⊔ jcSubspace3 ωf ωs κ K₀ = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hsum := DFunLike.congr_fun (jcStarProjection_sum_eq_id ωf ωs κ hK₀) x
  simp only [add_apply, ContinuousLinearMap.id_apply] at hsum; rw [← hsum]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.starProjection_apply_mem _ _)))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ _))))
    (Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ _))

private lemma jcUnitary_mem_closure_span {ι : Type*} (U : Submodule ℂ JCHilbert)
    (u : ι → JCHilbert) (hU : U = (Submodule.span ℂ (Set.range u)).topologicalClosure)
    (hclosed : IsClosed (U : Set JCHilbert)) (t : ℝ) {ωf ωs κ : ℝ}
    (hgen : ∀ i, jcUnitary ωf ωs κ t (u i) ∈ U) {x : JCHilbert} (hx : x ∈ U) :
    jcUnitary ωf ωs κ t x ∈ U :=
  ((Submodule.span ℂ (Set.range u)).topologicalClosure_minimal
    (t := U.comap (jcUnitary ωf ωs κ t).toLinearMap) (Submodule.span_le.mpr <|
      Set.range_subset_iff.mpr hgen) (hclosed.preimage (jcUnitary ωf ωs κ t).continuous))
    (hU ▸ hx)

/-- `jcSubspace1` is invariant under `jcUnitary`. -/
theorem jcUnitary_mem_jcSubspace1 (ωf ωs κ t : ℝ) {x : JCHilbert}
    (hx : x ∈ jcSubspace1 ωf ωs κ) : jcUnitary ωf ωs κ t x ∈ jcSubspace1 ωf ωs κ :=
  jcUnitary_mem_closure_span _ _ (jcSubspace1_def ωf ωs κ) (isClosed_jcSubspace1 ωf ωs κ) t
    (fun k ↦ by rw [jcUnitary_apply_dressedPlus ωf ωs κ t (Nat.succ_pos k)]; exact
      (jcSubspace1 ωf ωs κ).smul_mem _ (jcDressedPlus_mem_jcSubspace1 ωf ωs κ k)) hx
/-- `jcSubspace2 K₀` is invariant under `jcUnitary` for `1 ≤ K₀`. -/
theorem jcUnitary_mem_jcSubspace2 (ωf ωs κ t : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) {x : JCHilbert}
    (hx : x ∈ jcSubspace2 ωf ωs κ K₀) : jcUnitary ωf ωs κ t x ∈ jcSubspace2 ωf ωs κ K₀ :=
  jcUnitary_mem_closure_span _ _ (jcSubspace2_def ωf ωs κ K₀) (isClosed_jcSubspace2 ωf ωs κ K₀) t
    (fun k ↦ by rw [jcUnitary_apply_dressedMinus ωf ωs κ t (by omega)]; exact
      (jcSubspace2 ωf ωs κ K₀).smul_mem _ (jcDressedMinus_mem_jcSubspace2 ωf ωs κ K₀ k)) hx
/-- `jcSubspace3 K₀` is invariant under `jcUnitary`. -/
theorem jcUnitary_mem_jcSubspace3 (ωf ωs κ t : ℝ) (K₀ : ℕ) {x : JCHilbert}
    (hx : x ∈ jcSubspace3 ωf ωs κ K₀) : jcUnitary ωf ωs κ t x ∈ jcSubspace3 ωf ωs κ K₀ := by
  refine (Submodule.span_le.mpr ?_ : jcSubspace3 ωf ωs κ K₀ ≤
    (jcSubspace3 ωf ωs κ K₀).comap (jcUnitary ωf ωs κ t).toLinearMap) hx
  rintro _ (rfl | ⟨n, hn1, hn2, rfl⟩)
  · rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, jcUnitary_apply_ground]
    exact (jcSubspace3 ωf ωs κ K₀).smul_mem _ (jcKetG_zero_mem_jcSubspace3 ωf ωs κ K₀)
  · rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      jcUnitary_apply_dressedMinus _ _ _ _ hn1]
    exact (jcSubspace3 ωf ωs κ K₀).smul_mem _ (jcDressedMinus_mem_jcSubspace3 ωf ωs κ hn1 hn2)

private lemma unitary_conj_starProjection_eq (ωf ωs κ t : ℝ) (P : Submodule ℂ JCHilbert)
    [P.HasOrthogonalProjection] (hinv : ∀ s x, x ∈ P → jcUnitary ωf ωs κ s x ∈ P) :
    jcUnitary ωf ωs κ t ∘L P.starProjection ∘L (jcUnitary ωf ωs κ t).adjoint =
      P.starProjection := by
  ext x; set U := jcUnitary ωf ωs κ t
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (hinv t _ (Submodule.starProjection_apply_mem P _)) fun w hw ↦ ?_).symm
  have hUx : U (U.adjoint x) = x := DFunLike.congr_fun (jcUnitary_comp_adjoint ωf ωs κ t) x
  have hi := (Submodule.mem_orthogonal _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := P) (U.adjoint x)) (U.adjoint w)
    (by simpa [U] using hinv (-t) w hw)
  rwa [inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, hUx, ← inner_sub_right] at hi

/-- Conjugation invariance `U_t P₁ U_t^* = P₁`. -/
theorem jcUnitary_comp_starProjection_jcSubspace1 (ωf ωs κ t : ℝ) :
    jcUnitary ωf ωs κ t ∘L (jcSubspace1 ωf ωs κ).starProjection ∘L (jcUnitary ωf ωs κ t).adjoint =
      (jcSubspace1 ωf ωs κ).starProjection :=
  unitary_conj_starProjection_eq ωf ωs κ t _ fun s _ hx ↦ jcUnitary_mem_jcSubspace1 ωf ωs κ s hx
/-- Conjugation invariance `U_t P₂ U_t^* = P₂` for `1 ≤ K₀`. -/
theorem jcUnitary_comp_starProjection_jcSubspace2 (ωf ωs κ t : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    jcUnitary ωf ωs κ t ∘L (jcSubspace2 ωf ωs κ K₀).starProjection ∘L
        (jcUnitary ωf ωs κ t).adjoint = (jcSubspace2 ωf ωs κ K₀).starProjection :=
  unitary_conj_starProjection_eq ωf ωs κ t _
    fun s _ hx ↦ jcUnitary_mem_jcSubspace2 ωf ωs κ s hK₀ hx
/-- Conjugation invariance `U_t P₃ U_t^* = P₃`. -/
theorem jcUnitary_comp_starProjection_jcSubspace3 (ωf ωs κ t : ℝ) (K₀ : ℕ) :
    jcUnitary ωf ωs κ t ∘L (jcSubspace3 ωf ωs κ K₀).starProjection ∘L
        (jcUnitary ωf ωs κ t).adjoint = (jcSubspace3 ωf ωs κ K₀).starProjection :=
  unitary_conj_starProjection_eq ωf ωs κ t _
    fun s _ hx ↦ jcUnitary_mem_jcSubspace3 ωf ωs κ s K₀ hx

private noncomputable def mkSubmoduleHilbertBasis {ι : Type*} (U : Submodule ℂ JCHilbert)
    [CompleteSpace U] (u : ι → JCHilbert)
    (hU : U = (Submodule.span ℂ (Set.range u)).topologicalClosure) (hu : ∀ i, u i ∈ U)
    (horth : Orthonormal ℂ u) : HilbertBasis ι ℂ U :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ ⟨u i, hu i⟩)
    (by constructor
        · intro i; simpa using horth.1 i
        · intro i j h; simpa using horth.2 h)
    (by
      rw [Submodule.eq_bot_iff]; intro y hy
      have hle : (Submodule.span ℂ (Set.range u)).topologicalClosure ≤
          (Submodule.span ℂ {(y : JCHilbert)})ᗮ :=
        (Submodule.span ℂ (Set.range u)).topologicalClosure_minimal (Submodule.span_le.mpr
          fun _ ⟨i, hi⟩ ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.mpr <|
            inner_eq_zero_symm.mp <| hi ▸ (Submodule.mem_orthogonal _ _).mp hy ⟨u i, hu i⟩
              (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.isClosed_orthogonal _)
      exact Subtype.ext <| inner_self_eq_zero.mp <|
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle (hU ▸ y.prop)))

private lemma mkSubmoduleHilbertBasis_apply {ι : Type*} (U : Submodule ℂ JCHilbert)
    [CompleteSpace U] (u : ι → JCHilbert)
    (hU : U = (Submodule.span ℂ (Set.range u)).topologicalClosure) (hu : ∀ i, u i ∈ U)
    (horth : Orthonormal ℂ u) (k : ι) :
    (mkSubmoduleHilbertBasis U u hU hu horth k : JCHilbert) = u k := by
  dsimp only [mkSubmoduleHilbertBasis]
  exact congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k)

/-- Orthonormal Hilbert basis `{|k + 1, +⟩ : k ∈ ℕ}` of `jcSubspace1`. -/
noncomputable def jcSubspace1Basis (ωf ωs κ : ℝ) : HilbertBasis ℕ ℂ (jcSubspace1 ωf ωs κ) :=
  mkSubmoduleHilbertBasis _ _ (jcSubspace1_def ωf ωs κ) (jcDressedPlus_mem_jcSubspace1 ωf ωs κ)
    (by constructor
        · intro k; simpa using (jcDressedBasis ωf ωs κ).orthonormal.1 (some (k, true))
        · intro i j h; simpa using (jcDressedBasis ωf ωs κ).orthonormal.2
            (show some (i, true) ≠ some (j, true) by simpa using h))
@[simp] theorem jcSubspace1Basis_apply (ωf ωs κ : ℝ) (k : ℕ) :
    (jcSubspace1Basis ωf ωs κ k : JCHilbert) = jcDressedPlus ωf ωs κ (k + 1) :=
  mkSubmoduleHilbertBasis_apply _ _ _ _ _ k

/-- Orthonormal Hilbert basis `{|k + K₀, -⟩ : k ∈ ℕ}` of `jcSubspace2 K₀` for `1 ≤ K₀`. -/
noncomputable def jcSubspace2Basis (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    HilbertBasis ℕ ℂ (jcSubspace2 ωf ωs κ K₀) :=
  mkSubmoduleHilbertBasis _ _ (jcSubspace2_def ωf ωs κ K₀)
    (jcDressedMinus_mem_jcSubspace2 ωf ωs κ K₀)
    (by constructor
        · intro k; obtain ⟨m, hm⟩ : ∃ m, k + K₀ = m + 1 := ⟨k + K₀ - 1, by omega⟩
          simpa [hm] using (jcDressedBasis ωf ωs κ).orthonormal.1 (some (m, false))
        · intro i j h
          obtain ⟨m₁, hm₁⟩ : ∃ m, i + K₀ = m + 1 := ⟨i + K₀ - 1, by omega⟩
          obtain ⟨m₂, hm₂⟩ : ∃ m, j + K₀ = m + 1 := ⟨j + K₀ - 1, by omega⟩
          simpa [hm₁, hm₂] using (jcDressedBasis ωf ωs κ).orthonormal.2
            (show some (m₁, false) ≠ some (m₂, false) by simp; omega))
@[simp] theorem jcSubspace2Basis_apply (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (k : ℕ) :
    (jcSubspace2Basis ωf ωs κ K₀ hK₀ k : JCHilbert) = jcDressedMinus ωf ωs κ (k + K₀) :=
  mkSubmoduleHilbertBasis_apply _ _ _ _ _ k

/-- Orthonormal basis of `jcSubspace3 K₀` indexed by `Fin K₀` for `1 ≤ K₀`. -/
noncomputable def jcSubspace3Basis (ωf ωs κ : ℝ) (K₀ : ℕ) (hK₀ : 1 ≤ K₀) :
    OrthonormalBasis (Fin K₀) ℂ (jcSubspace3 ωf ωs κ K₀) := by
  let raw (i : Fin K₀) : JCHilbert := if i.1 = 0 then jcKetG 0 else jcDressedMinus ωf ωs κ i.1
  let v : Fin K₀ → jcSubspace3 ωf ωs κ K₀ := fun i ↦ ⟨raw i, by
    by_cases hi : i.1 = 0
    · simpa [raw, hi] using jcKetG_zero_mem_jcSubspace3 ωf ωs κ K₀
    · simpa [raw, hi] using
        jcDressedMinus_mem_jcSubspace3 ωf ωs κ (Nat.pos_of_ne_zero hi) i.isLt⟩
  have hraw (i : Fin K₀) : raw i =
      jcDressedBasis ωf ωs κ (if i.1 = 0 then none else some (i.1 - 1, false)) := by
    by_cases hi : i.1 = 0; · simp [raw, hi]
    · obtain ⟨m, hm⟩ : ∃ m, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩; simp [raw, hm]
  refine OrthonormalBasis.mk (v := v) ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩ ?_
  · change ‖raw i‖ = 1; rw [hraw]; exact (jcDressedBasis ωf ωs κ).orthonormal.1 _
  · change inner ℂ (raw i) (raw j) = 0
    rw [hraw, hraw]; refine (jcDressedBasis ωf ωs κ).orthonormal.2 fun h' ↦ hij (Fin.ext ?_)
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp [hi, hj] at h' ⊢; omega
  · intro y _
    have hy : (y : JCHilbert) ∈ Submodule.span ℂ (Set.range raw) := by
      refine Submodule.span_mono ?_ (by simpa only [jcSubspace3_def] using y.prop)
      rintro w (rfl | ⟨n, hn1, hn2, rfl⟩)
      · exact ⟨⟨0, hK₀⟩, by simp [raw]⟩
      · exact ⟨⟨n, hn2⟩, by simp [raw, Nat.ne_of_gt hn1]⟩
    have hmap : (Submodule.span ℂ (Set.range v)).map (jcSubspace3 ωf ωs κ K₀).subtype =
        Submodule.span ℂ (Set.range raw) := by rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap, Submodule.mem_map] at hy; obtain ⟨z, _, hzy⟩ := hy; rwa [← Subtype.ext hzy]

/-- Exact dimension `dim(ℋ₃(K₀)) = K₀` for every `1 ≤ K₀`. -/
theorem finrank_jcSubspace3 (ωf ωs κ : ℝ) {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    Module.finrank ℂ (jcSubspace3 ωf ωs κ K₀) = K₀ := by
  rw [Module.finrank_eq_card_basis (jcSubspace3Basis ωf ωs κ K₀ hK₀).toBasis, Fintype.card_fin]

end Papers.arxiv_2104_11937
