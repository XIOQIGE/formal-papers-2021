module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.SemiCausal
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Properties and Positivity Criteria for Quantum Conditional Entropy

Lemma 4, single-system entropy properties (`entropy_maxMixedState`), Lemma 5, and the entangled
positive-conditional-entropy witness (`antisymWerner3`,
`exists_entangled_nonneg_conditionalEntropy`) of Section III
(`main2.tex` lines 344–374 and 455–502) of Sarah Brandsen, Isabelle
J. Geng, Mark M. Wilde, and Gilad Gour, *"Quantum conditional entropy from information-theoretic
principles"*, `arXiv:2110.15330v1`, formalized under standard Lean axioms. -/

public section
noncomputable section
open scoped ComplexOrder Kronecker Matrix MatrixOrder
universe u

namespace Papers.arxiv_2110_15330
local notation "Mat " A:max B:max => Matrix A B ℂ
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

/-! ### Convex Combinations and Measure-and-Prepare CUSC Channels -/

private lemma nonempty_of_isDensityMatrix {S : Type*} [Fintype S] {ρ : EndMat S}
    (hρ : ρ.IsDensityMatrix) : Nonempty S := by
  by_contra hS; rw [not_nonempty_iff] at hS
  exact zero_ne_one ((by simp [Matrix.trace] : ρ.trace = 0).symm.trans hρ.trace)

private lemma isDensityMatrix_one_punit : (1 : EndMat PUnit.{u + 1}).IsDensityMatrix :=
  (show (1 : EndMat PUnit.{u + 1}) = maxMixedState PUnit.{u + 1} by
    ext ⟨⟩ ⟨⟩; simp [maxMixedState_apply]) ▸ isDensityMatrix_maxMixedState PUnit.{u + 1}

private lemma partialTraceLeft_sub_eq {A B : Type*} [Fintype A] (X Y : EndMat (A × B)) :
    (X - Y).partialTraceLeft = X.partialTraceLeft - Y.partialTraceLeft := by
  simpa using map_sub (partialTraceLeftMap A B) X Y

private lemma trace_mul_single {S : Type*} [Fintype S] [DecidableEq S] (P : EndMat S) (i j : S) :
    (P * Matrix.single i j (1 : ℂ)).trace = P j i := by
  rw [Matrix.trace, Finset.sum_eq_single j (fun b _ hb ↦ by
    simp [Matrix.diag_apply, Matrix.mul_apply, hb.symm]) (by simp),
    Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i (fun a _ ha ↦ by
      simp [ha.symm]) (by simp)]
  simp

private lemma posSemidef_of_hermitian_idem {S : Type*} [Fintype S] {P : EndMat S}
    (hH : Pᴴ = P) (hI : P * P = P) : P.PosSemidef :=
  (show P = Pᴴ * P by rw [hH, hI]) ▸ Matrix.posSemidef_conjTranspose_mul_self P

private lemma exists_conjTranspose_mul_self_of_posSemidef {S : Type*} [Fintype S] {P : EndMat S}
    (hP : P.PosSemidef) : ∃ R : EndMat S, Rᴴ * R = P := by
  classical
  let hH := hP.isHermitian; let U : EndMat S := (hH.eigenvectorUnitary : EndMat S)
  refine ⟨Matrix.of fun i j ↦ (Real.sqrt (hH.eigenvalues i) : ℂ) * star (U j i), ?_⟩
  ext i j; rw [hH.apply_eq_sum_eigenvalues i j, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : ((Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ)) =
      (hH.eigenvalues k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hP.eigenvalues_nonneg k)]
  rw [Matrix.conjTranspose_apply]
  simp only [Matrix.of_apply, star_mul', star_star]
  simp only [Complex.star_def, Complex.conj_ofReal]
  calc (Real.sqrt (hH.eigenvalues k) : ℂ) * U i k *
        ((Real.sqrt (hH.eigenvalues k) : ℂ) * (starRingEnd ℂ) (U j k))
      = ((Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ)) *
          U i k * (starRingEnd ℂ) (U j k) := by ring
    _ = (hH.eigenvalues k : ℂ) * U i k * (starRingEnd ℂ) (U j k) := by rw [hsq]

private lemma isDensityMatrix_convex_sum {ι S : Type*} [Fintype ι] [Fintype S] {p : ι → ℝ}
    {σ : ι → EndMat S} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hσ : ∀ i, (σ i).IsDensityMatrix) : (∑ i, (p i : ℂ) • σ i).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_sum _ fun i _ ↦
    (hσ i).posSemidef.smul (by simpa using hp i), ?_⟩
  simp only [Matrix.trace_sum, Matrix.trace_smul, fun i ↦ (hσ i).trace, smul_eq_mul, mul_one,
    ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

section CUSCConvex
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype A']
/-- Semi-causality is preserved under linear combinations. -/
theorem IsSemiCausal.convex_sum [DecidableEq B] {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {𝒩 : ι → (A × B) ⟶ₘ (A' × B')} (hsc : ∀ i, IsSemiCausal (𝒩 i)) :
    IsSemiCausal (∑ i, (p i : ℂ) • 𝒩 i) := isSemiCausal_iff.mpr fun ℳ hℳ X ↦ by
  have hpt (f : ι → EndMat (A' × B')) :
      (∑ i, (p i : ℂ) • f i).partialTraceLeft = ∑ i, (p i : ℂ) • (f i).partialTraceLeft := by
    ext; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
      Finset.smul_sum]; exact Finset.sum_comm
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hpt,
    fun i ↦ isSemiCausal_iff.mp (hsc i) ℳ hℳ X]

/-- Conditional unitality is preserved under convex combinations. -/
theorem IsConditionallyUnital.convex_sum [DecidableEq A'] [Fintype B'] {ι : Type*} [Fintype ι]
    {p : ι → ℝ} {𝒩 : ι → (A × B) ⟶ₘ (A' × B')} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hcu : ∀ i, IsConditionallyUnital (𝒩 i)) :
    IsConditionallyUnital (∑ i, (p i : ℂ) • 𝒩 i) := isConditionallyUnital_iff.mpr fun ρ hρ ↦ by
  choose σ hσ hEq using fun i ↦ isConditionallyUnital_iff.mp (hcu i) ρ hρ
  refine ⟨∑ i, (p i : ℂ) • σ i, isDensityMatrix_convex_sum hp hp_sum hσ, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩
  simp [LinearMap.sum_apply, hEq, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]

/-- Convex combinations of CUSC channels are CUSC channels. -/
theorem IsCUSC.convex_sum [DecidableEq B] [DecidableEq A'] [Fintype B'] {ι : Type*} [Fintype ι]
    {p : ι → ℝ} {𝒩 : ι → (A × B) ⟶ₘ (A' × B')} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (h𝒩 : ∀ i, IsCUSC (𝒩 i)) : IsCUSC (∑ i, (p i : ℂ) • 𝒩 i) :=
  isCUSC_iff.mpr ⟨IsQuantumChannel.convex_sum hp hp_sum fun i ↦ (h𝒩 i).isQuantumChannel,
    IsSemiCausal.convex_sum p fun i ↦ (h𝒩 i).isSemiCausal,
    IsConditionallyUnital.convex_sum hp hp_sum fun i ↦ (h𝒩 i).isConditionallyUnital⟩
end CUSCConvex

/-- Rank-one measure-and-prepare linear map $X \mapsto \mathrm{Tr}(P X)\, Q$. -/
def traceMulSmulMap {S T : Type*} [Fintype S] (P : EndMat S) (Q : EndMat T) : S ⟶ₘ T :=
  { toFun X := (P * X).trace • Q
    map_add' _ _ := by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
    map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.trace_smul, mul_smul] }

theorem traceMulSmulMap_def {S T : Type*} [Fintype S] (P : EndMat S) (Q : EndMat T) (X : EndMat S) :
    traceMulSmulMap P Q X = (P * X).trace • Q := by rfl

@[simp, grind =] theorem traceMulSmulMap_apply {S T : Type*} [Fintype S] (P : EndMat S)
    (Q : EndMat T) (X : EndMat S) : traceMulSmulMap P Q X = (P * X).trace • Q := by rfl

/-- `traceMulSmulMap P Q` is completely positive whenever `P` and `Q` are positive semidefinite. -/
theorem isCPMap_traceMulSmulMap {S T : Type*} [Fintype S] [DecidableEq S] [Finite T]
    {P : EndMat S} {Q : EndMat T} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    IsCPMap (traceMulSmulMap P Q) := by
  obtain ⟨R, rfl⟩ := exists_conjTranspose_mul_self_of_posSemidef hP
  have htr : (Rᴴ * R)ᵀ = (R.map star)ᴴ * R.map star := by
    ext; simp [Matrix.mul_apply, mul_comm]
  have hchoi : choiMatrix (traceMulSmulMap (Rᴴ * R) Q) = (Rᴴ * R)ᵀ ⊗ₖ Q := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp only [choiMatrix_apply, traceMulSmulMap_apply, trace_mul_single, Matrix.smul_apply,
      smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [isCPMap_iff, hchoi, htr]
  exact (Matrix.posSemidef_conjTranspose_mul_self (R.map star)).kronecker hQ

/-- A POVM-indexed measure-and-prepare channel $\sum_i \mathrm{Tr}(P_i \cdot)\, Q_i$ with uniform
$B'$-marginal $\sigma_{B'}$ and conditionally unital action on $\mathbf{u}_A \otimes 	au_B$ is
CUSC. -/
theorem isCUSC_sum_traceMulSmulMap {ι A B A' B' : Type*} [Fintype ι] [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B']
    {P : ι → EndMat (A × B)} {Q : ι → EndMat (A' × B')} {σ_B : EndMat B'}
    (hP_psd : ∀ i, (P i).PosSemidef) (hP_sum : ∑ i, P i = 1)
    (hQ_psd : ∀ i, (Q i).PosSemidef) (hσ_B : σ_B.IsDensityMatrix)
    (hQ_pt : ∀ i, (Q i).partialTraceLeft = σ_B)
    (hCU : ∀ τ : EndMat B, τ.IsDensityMatrix →
      ∑ i, (P i * (maxMixedState A ⊗ₖ τ)).trace • Q i = maxMixedState A' ⊗ₖ σ_B) :
    IsCUSC (∑ i : ι, traceMulSmulMap (P i) (Q i)) := by
  let Φ := ∑ i : ι, traceMulSmulMap (P i) (Q i)
  have hCP : IsCPMap Φ := by
    simpa [Φ, one_smul] using IsCPMap.convex_sum (p := fun _ : ι ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) fun i ↦ isCPMap_traceMulSmulMap (hP_psd i) (hQ_psd i)
  have hpt (X : EndMat (A × B)) : (Φ X).partialTraceLeft = X.trace • σ_B := by
    have hs : (Φ X).partialTraceLeft = ∑ i, (P i * X).trace • (Q i).partialTraceLeft := by
      ext; simp only [Φ, LinearMap.sum_apply, traceMulSmulMap_apply,
        Matrix.partialTraceLeft_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
      exact Finset.sum_comm
    rw [hs]; simp_rw [hQ_pt, ← Finset.sum_smul, ← Matrix.trace_sum, ← Matrix.sum_mul, hP_sum,
      Matrix.one_mul]
  have hTP : IsTracePreserving Φ := isTracePreserving_iff.mpr fun X ↦ by
    rw [← Matrix.trace_partialTraceLeft, hpt X, Matrix.trace_smul, hσ_B.trace, smul_eq_mul, mul_one]
  have hSC : IsSemiCausal Φ := isSemiCausal_iff.mpr fun ℳ hℳ X ↦ by
    have htr :=
      isTracePreserving_iff.mp (hℳ.isTracePreserving.tensorChannel IsTracePreserving.id) X
    rw [hpt, hpt, htr]
  refine isCUSC_iff.mpr ⟨isQuantumChannel_iff.mpr ⟨hCP, hTP⟩, hSC,
    isConditionallyUnital_iff.mpr fun τ hτ ↦ ⟨σ_B, hσ_B, ?_⟩⟩
  simp only [LinearMap.sum_apply, traceMulSmulMap_apply]; exact hCU τ hτ

private def permMat {S T : Type*} [DecidableEq T] (e : S ≃ T) : Mat T S :=
  Matrix.of fun t s ↦ if e s = t then 1 else 0

private lemma permMat_conj_mul {S T : Type*} [DecidableEq S] [Fintype T] [DecidableEq T]
    (e : S ≃ T) : (permMat e)ᴴ * permMat e = 1 := by
  ext s₁ s₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e s₁)
    (fun _ _ ht ↦ by simp [permMat, ht.symm]) (by simp)]
  by_cases h : s₁ = s₂ <;> simp [permMat, h, eq_comm]

private lemma exists_col_isometry_of_isPureState {S : Type u} [Fintype S] {ψ : EndMat S}
    (hψ : IsPureState ψ) :
    ∃ V : Mat S PUnit.{u + 1}, Vᴴ * V = 1 ∧ ψ = isometricChannel V (1 : EndMat PUnit.{u + 1}) := by
  rcases isPureState_iff.mp hψ with ⟨v, hv, rfl⟩
  let V : Mat S PUnit.{u + 1} := Matrix.of fun s _ ↦ v s
  refine ⟨V, ?_, by ext; simp [isometricChannel_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, V]⟩
  ext ⟨⟩ ⟨⟩
  have h1 (s : S) : star (v s) * v s = ((‖v s‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte, V,
    Matrix.of_apply, h1, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

/-! ### Reduction to Single-System Entropy on Product States -/

namespace QuantumConditionalEntropy

/-- On any bipartite product state $\omega_A \otimes \tau_B$, conditional entropy coincides with
its value when the conditioning state is replaced by $\mathbf{u}_B$. -/
theorem val_kronecker_eq_val_kronecker_maxMixedState (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ω : EndMat A} {τ : EndMat B} (hω : ω.IsDensityMatrix) (hτ : τ.IsDensityMatrix) :
    H.val (ω ⊗ₖ τ) = H.val (ω ⊗ₖ maxMixedState B) := by
  have _ : Nonempty B := nonempty_of_isDensityMatrix hτ
  have hd₁ := isDensityMatrix_kronecker hω hτ
  have hd₂ := isDensityMatrix_kronecker hω (isDensityMatrix_maxMixedState B)
  have hC₁ : IsCUSC (tensorChannel (LinearMap.id : A ⟶ₘ A) (randomizingChannel B B)) :=
    isCUSC_id_tensorChannel (isQuantumChannel_randomizingChannel B B)
  have hC₂ : IsCUSC (tensorChannel (LinearMap.id : A ⟶ₘ A) (replacementChannel B τ)) :=
    isCUSC_id_tensorChannel (isQuantumChannel_replacementChannel hτ)
  have hEq₁ : tensorChannel LinearMap.id (randomizingChannel B B) (ω ⊗ₖ τ) =
      ω ⊗ₖ maxMixedState B := by simp [tensorChannel_kronecker, hτ.trace]
  have hEq₂ : tensorChannel LinearMap.id (replacementChannel B τ) (ω ⊗ₖ maxMixedState B) =
      ω ⊗ₖ τ := by simp [tensorChannel_kronecker, trace_maxMixedState]
  exact le_antisymm
    (H.mono hd₁ hd₂ (hEq₁ ▸ ConditionallyMajorizedBy.of_isCUSC hC₁ _))
    (H.mono hd₂ hd₁ (hEq₂ ▸ ConditionallyMajorizedBy.of_isCUSC hC₂ _))

/-- Conditional entropy reduces to single-system entropy on uncorrelated product states:
$\mathbf{H}(A|B)_{\omega_A \otimes \tau_B} = \mathbf{H}(A)_\omega$. -/
theorem val_kronecker_eq_entropy (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ω : EndMat A} {τ : EndMat B} (hω : ω.IsDensityMatrix) (hτ : τ.IsDensityMatrix) :
    H.val (ω ⊗ₖ τ) = H.entropy ω := by
  have _ : Nonempty B := nonempty_of_isDensityMatrix hτ
  rw [H.val_kronecker_eq_val_kronecker_maxMixedState hω hτ, entropy_def]
  have hd₁ := isDensityMatrix_kronecker hω (isDensityMatrix_maxMixedState B)
  have hd₂ := isDensityMatrix_kronecker hω isDensityMatrix_one_punit
  have hC₁ : IsCUSC (tensorChannel (LinearMap.id : A ⟶ₘ A)
      (replacementChannel B (1 : EndMat PUnit.{u + 1}))) :=
    isCUSC_id_tensorChannel (isQuantumChannel_replacementChannel isDensityMatrix_one_punit)
  have hC₂ : IsCUSC (tensorChannel (LinearMap.id : A ⟶ₘ A)
      (replacementChannel PUnit.{u + 1} (maxMixedState B))) :=
    isCUSC_id_tensorChannel (isQuantumChannel_replacementChannel (isDensityMatrix_maxMixedState B))
  have hEq₁ : tensorChannel LinearMap.id (replacementChannel B (1 : EndMat PUnit.{u + 1}))
      (ω ⊗ₖ maxMixedState B) = ω ⊗ₖ 1 := by simp [tensorChannel_kronecker, trace_maxMixedState]
  have hEq₂ : tensorChannel LinearMap.id (replacementChannel PUnit.{u + 1} (maxMixedState B))
      (ω ⊗ₖ (1 : EndMat PUnit.{u + 1})) = ω ⊗ₖ maxMixedState B := by
    simp [tensorChannel_kronecker, isDensityMatrix_one_punit.trace]
  exact le_antisymm
    (H.mono hd₁ hd₂ (hEq₁ ▸ ConditionallyMajorizedBy.of_isCUSC hC₁ _))
    (H.mono hd₂ hd₁ (hEq₂ ▸ ConditionallyMajorizedBy.of_isCUSC hC₂ _))

/-- Single-system entropy is invariant under isometric channels. -/
theorem entropy_isometricChannel (H : QuantumConditionalEntropy.{u}) {A A' : Type u}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] {𝒱 : A ⟶ₘ A'}
    (h𝒱 : IsIsometricChannel 𝒱) {ω : EndMat A} (hω : ω.IsDensityMatrix) :
    H.entropy (𝒱 ω) = H.entropy ω := by
  simpa [entropy_def, tensorChannel_kronecker] using
    H.map_tensorChannel_isometric_id h𝒱 (isDensityMatrix_kronecker hω isDensityMatrix_one_punit)

/-- Single-system entropy is invariant under relabeling of basis indices. -/
theorem entropy_submatrix_equiv (H : QuantumConditionalEntropy.{u}) {A A' : Type u}
    [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] (e : A ≃ A') {ω : EndMat A}
    (hω : ω.IsDensityMatrix) : H.entropy (ω.submatrix e.symm e.symm) = H.entropy ω := by
  have hd := isDensityMatrix_kronecker hω isDensityMatrix_one_punit
  have hsub : (ω ⊗ₖ (1 : EndMat PUnit.{u + 1})).submatrix
      (e.prodCongr (Equiv.refl PUnit.{u + 1})).symm
      (e.prodCongr (Equiv.refl PUnit.{u + 1})).symm =
        ω.submatrix e.symm e.symm ⊗ₖ (1 : EndMat PUnit.{u + 1}) := by
    ext ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; rfl
  rw [entropy_def, ← hsub, H.map_submatrix_prodCongr e (Equiv.refl _) hd, ← entropy_def]

/-- Single-system entropy is additive on Kronecker products of density matrices. -/
theorem entropy_add_kronecker (H : QuantumConditionalEntropy.{u}) {A₁ A₂ : Type u}
    [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] {ω₁ : EndMat A₁} {ω₂ : EndMat A₂}
    (hω₁ : ω₁.IsDensityMatrix) (hω₂ : ω₂.IsDensityMatrix) :
    H.entropy (ω₁ ⊗ₖ ω₂) = H.entropy ω₁ + H.entropy ω₂ := by
  have hu := isDensityMatrix_kronecker isDensityMatrix_one_punit isDensityMatrix_one_punit
  have hadd := H.add_tensor (isDensityMatrix_kronecker hω₁ isDensityMatrix_one_punit)
    (isDensityMatrix_kronecker hω₂ isDensityMatrix_one_punit)
  rwa [bipartiteTensor_kronecker,
    H.val_kronecker_eq_entropy (isDensityMatrix_kronecker hω₁ hω₂) hu, ← entropy_def,
    ← entropy_def] at hadd

/-- Single-system entropy vanishes on every pure quantum state. -/
theorem entropy_of_isPureState (H : QuantumConditionalEntropy.{u}) {A : Type u}
    [Fintype A] [DecidableEq A] {ψ : EndMat A} (hψ : IsPureState ψ) : H.entropy ψ = 0 := by
  have hzero : H.entropy (1 : EndMat PUnit.{u + 1}) = 0 := by
    let u₁ : EndMat PUnit.{u + 1} := 1
    have hadd := H.entropy_add_kronecker isDensityMatrix_one_punit isDensityMatrix_one_punit
    let e : PUnit.{u + 1} × PUnit.{u + 1} ≃ PUnit.{u + 1} :=
      { toFun _ := PUnit.unit, invFun _ := (PUnit.unit, PUnit.unit)
        left_inv := fun ⟨⟨⟩, ⟨⟩⟩ ↦ rfl, right_inv := fun ⟨⟩ ↦ rfl }
    have hsub : (u₁ ⊗ₖ u₁).submatrix e.symm e.symm = u₁ := by ext ⟨⟩ ⟨⟩; simp [u₁, e]
    have heq := H.entropy_submatrix_equiv e
      (isDensityMatrix_kronecker isDensityMatrix_one_punit isDensityMatrix_one_punit)
    rw [hsub] at heq; linarith
  obtain ⟨V, hV, rfl⟩ := exists_col_isometry_of_isPureState hψ
  rw [H.entropy_isometricChannel (isIsometricChannel_iff.mpr ⟨V, hV, rfl⟩)
    isDensityMatrix_one_punit, hzero]

/-- Conditional entropy vanishes on every product of pure states. -/
theorem val_kronecker_of_isPureState (H : QuantumConditionalEntropy.{u}) {A B : Type u}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {ω : EndMat A} {τ : EndMat B}
    (hω : IsPureState ω) (hτ : IsPureState τ) : H.val (ω ⊗ₖ τ) = 0 := by
  rw [H.val_kronecker_eq_entropy (isDensityMatrix_of_isPureState hω)
    (isDensityMatrix_of_isPureState hτ), H.entropy_of_isPureState hω]

/-- Single-system entropy is Schur-concave (order-reversing under eigenvalue majorization). -/
theorem entropy_mono_majorizedBy (H : QuantumConditionalEntropy.{u}) {A : Type u}
    [Fintype A] [DecidableEq A] {ω σ : EndMat A} (hω : ω.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hmaj : TauCeti.MajorizedBy hσ.isHermitian.eigenvalues₀ hω.isHermitian.eigenvalues₀) :
    H.entropy ω ≤ H.entropy σ := by
  let n := Fintype.card A
  let a := hσ.isHermitian.eigenvalues₀; let b := hω.isHermitian.eigenvalues₀
  obtain ⟨ι, hFι, p, z, hp, hp_sum, hz, hz_eq⟩ :=
    mem_convexHull_iff_exists_fintype.mp (TauCeti.majorizedBy_iff_mem_convexHull_perm.mp hmaj)
  let _ : Fintype ι := hFι; choose π hπ using fun i ↦ Set.mem_range.mp (hz i)
  let e₀ : Fin n ≃ A := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))
  let V_ω : Mat A (Fin n) :=
    Matrix.of fun x k ↦ (hω.isHermitian.eigenvectorUnitary : EndMat A) x (e₀ k)
  let V_σ : Mat A (Fin n) :=
    Matrix.of fun x k ↦ (hσ.isHermitian.eigenvectorUnitary : EndMat A) x (e₀ k)
  have hV_unit {U : Matrix.unitaryGroup A ℂ} :
      let V : Mat A (Fin n) := Matrix.of fun x k ↦ (U : EndMat A) x (e₀ k)
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 := by
    intro V; exact
      ⟨by ext x y; rw [Matrix.mul_apply, ← Equiv.sum_comp e₀.symm fun j ↦ V x j * Vᴴ j y]
          simpa [V, Matrix.mul_apply] using
            congrArg (fun M ↦ M x y) (Matrix.mem_unitaryGroup_iff.mp U.property),
       by ext k l; simpa [V, Matrix.mul_apply, Matrix.one_apply] using
            congrArg (fun M ↦ M (e₀ k) (e₀ l)) (Matrix.mem_unitaryGroup_iff'.mp U.property)⟩
  obtain ⟨_, hVω_l⟩ := hV_unit (U := hω.isHermitian.eigenvectorUnitary)
  obtain ⟨hVσ_r, _⟩ := hV_unit (U := hσ.isHermitian.eigenvectorUnitary)
  have hdiag_spec {M : EndMat A} (hM : M.IsHermitian) :
      let V : Mat A (Fin n) := Matrix.of fun x k ↦ (hM.eigenvectorUnitary : EndMat A) x (e₀ k)
      M = V * Matrix.diagonal (fun k ↦ (hM.eigenvalues₀ k : ℂ)) * Vᴴ := by
    intro V; ext x y; rw [hM.apply_eq_sum_eigenvalues x y, ← Equiv.sum_comp e₀, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hev : hM.eigenvalues (e₀ k) = hM.eigenvalues₀ k := by
      dsimp only [Matrix.IsHermitian.eigenvalues]; rw [Equiv.symm_apply_apply]
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, V, hev]
    exact congrArg (· * _) (mul_comm _ _)
  have hω_diag : V_ωᴴ * ω * V_ω = Matrix.diagonal (fun k ↦ (b k : ℂ)) := by
    have h := hdiag_spec hω.isHermitian
    calc V_ωᴴ * ω * V_ω
        = V_ωᴴ * (V_ω * Matrix.diagonal (fun k ↦ (b k : ℂ)) * V_ωᴴ) * V_ω := by rw [← h]
      _ = (V_ωᴴ * V_ω) * Matrix.diagonal (fun k ↦ (b k : ℂ)) * (V_ωᴴ * V_ω) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k ↦ (b k : ℂ)) := by rw [hVω_l, Matrix.one_mul, Matrix.mul_one]
  let W : ι → EndMat A := fun i ↦ V_σ * permMat (π i).symm * V_ωᴴ
  have hP_r (τ : Equiv.Perm (Fin n)) : permMat τ.symm * (permMat τ.symm)ᴴ = 1 := by
    have hs : (permMat τ.symm)ᴴ = permMat τ := by
      ext; simp [permMat, Equiv.eq_symm_apply, eq_comm]
    have h := permMat_conj_mul τ; rwa [← hs, Matrix.conjTranspose_conjTranspose] at h
  have hW_unit (i : ι) : W i ∈ Matrix.unitaryGroup A ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    calc W i * (W i)ᴴ
        = V_σ * (permMat (π i).symm * (V_ωᴴ * V_ω) * (permMat (π i).symm)ᴴ) * V_σᴴ := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = 1 := by rw [hVω_l, Matrix.mul_one, hP_r (π i), Matrix.mul_one, hVσ_r]
  have hW_ω (i : ι) :
      isometricChannel (W i) ω = V_σ * Matrix.diagonal (fun k ↦ (b (π i k) : ℂ)) * V_σᴴ := by
    have hP_diag : permMat (π i).symm * Matrix.diagonal (fun l ↦ (b l : ℂ)) *
        (permMat (π i).symm)ᴴ = Matrix.diagonal (fun k ↦ (b (π i k) : ℂ)) := by
      ext k₁ k₂; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      rw [Finset.sum_eq_single (π i k₁) (fun l _ hl ↦ by
        simp [permMat, Equiv.symm_apply_eq, hl]) (by simp)]
      by_cases hk : k₁ = k₂ <;> simp [permMat, hk, eq_comm]
    rw [isometricChannel_apply]
    calc W i * ω * (W i)ᴴ
        = V_σ * (permMat (π i).symm * (V_ωᴴ * ω * V_ω) * (permMat (π i).symm)ᴴ) * V_σᴴ := by
          simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = V_σ * Matrix.diagonal (fun k ↦ (b (π i k) : ℂ)) * V_σᴴ := by rw [hω_diag, hP_diag]
  let 𝒩 : (A × PUnit.{u + 1}) ⟶ₘ (A × PUnit.{u + 1}) :=
    ∑ i : ι, (p i : ℂ) • tensorChannel (isometricChannel (W i)) LinearMap.id
  have hCUSC : IsCUSC 𝒩 := IsCUSC.convex_sum hp hp_sum fun i ↦
    isCUSC_unitary_tensorChannel (isUnitaryChannel_iff.mpr ⟨W i, hW_unit i, rfl⟩)
      IsQuantumChannel.id
  have hsum_ω : ∑ i : ι, (p i : ℂ) • isometricChannel (W i) ω = σ := by
    have hdiag_sum : ∑ i : ι, (p i : ℂ) • Matrix.diagonal (fun k ↦ (b (π i k) : ℂ)) =
        Matrix.diagonal (fun k ↦ (a k : ℂ)) := by
      ext k₁ k₂; by_cases hk : k₁ = k₂
      · subst hk; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          ↓reduceIte, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        congr 1; simpa [Finset.sum_apply, ← hπ] using congrArg (fun f ↦ f k₁) hz_eq
      · simp [Matrix.sum_apply, hk]
    rw [hdiag_spec hσ.isHermitian, ← hdiag_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hW_ω i, Matrix.mul_smul, Matrix.smul_mul]
  have hmap : 𝒩 (ω ⊗ₖ (1 : EndMat PUnit.{u + 1})) = σ ⊗ₖ (1 : EndMat PUnit.{u + 1}) := by
    ext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    simpa [𝒩, LinearMap.sum_apply, tensorChannel_kronecker, Matrix.sum_apply] using
      congrArg (fun M ↦ M x y) hsum_ω
  rw [entropy_def, entropy_def]
  exact H.mono (isDensityMatrix_kronecker hω isDensityMatrix_one_punit)
    (isDensityMatrix_kronecker hσ isDensityMatrix_one_punit)
    (hmap ▸ ConditionallyMajorizedBy.of_isCUSC hCUSC _)

private lemma maxMixedState_submatrix_equiv {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] (e : S ≃ T) :
    (maxMixedState S).submatrix e.symm e.symm = maxMixedState T := by
  ext; simp [maxMixedState_apply, Fintype.card_congr e]

private lemma entropy_maxMixedState_ulift_mono (H : QuantumConditionalEntropy.{u})
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    H.entropy (maxMixedState (ULift.{u} (Fin d₁))) ≤
      H.entropy (maxMixedState (ULift.{u} (Fin d₂))) := by
  let D₁ := ULift.{u} (Fin d₁); let D₂ := ULift.{u} (Fin d₂)
  have _ : Nonempty D₁ := ⟨ULift.up ⟨0, by omega⟩⟩
  have _ : Nonempty D₂ := ⟨ULift.up ⟨0, by omega⟩⟩
  let V : Mat D₂ D₁ := Matrix.of fun j i ↦ if Fin.castLE hle i.down = j.down then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext ⟨i₁⟩ ⟨i₂⟩; rw [Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single (ULift.up (Fin.castLE hle i₁)) (fun ⟨j⟩ _ hj ↦ by
        have hj' : Fin.castLE hle i₁ ≠ j := fun h ↦ hj (congrArg ULift.up h.symm)
        simp [V, hj']) (by simp)]
    by_cases h : i₁ = i₂
    · subst h; simp [V]
    · have hne : Fin.castLE hle i₂ ≠ Fin.castLE hle i₁ := fun hc ↦
        h (Fin.ext (by simpa using congrArg Fin.val hc.symm))
      simp [V, hne, show (ULift.up i₁ : D₁) ≠ ULift.up i₂ from fun hc ↦ h (congrArg ULift.down hc)]
  let σ : EndMat D₂ := isometricChannel V (maxMixedState D₁)
  have hσ : σ.IsDensityMatrix :=
    (isQuantumChannel_isometricChannel hV).isDensityMatrix (isDensityMatrix_maxMixedState D₁)
  change H.entropy (maxMixedState D₁) ≤ H.entropy (maxMixedState D₂)
  rw [← H.entropy_isometricChannel (isIsometricChannel_iff.mpr ⟨V, hV, rfl⟩)
    (isDensityMatrix_maxMixedState D₁), entropy_def, entropy_def]
  have hCUSC : IsCUSC (tensorChannel (randomizingChannel D₂ D₂)
      (LinearMap.id : PUnit.{u + 1} ⟶ₘ PUnit.{u + 1})) :=
    isCUSC_tensorChannel_of_map_maxMixedState
      (isQuantumChannel_randomizingChannel D₂ D₂) IsQuantumChannel.id (by simp)
  have hmap : tensorChannel (randomizingChannel D₂ D₂) LinearMap.id
      (σ ⊗ₖ (1 : EndMat PUnit.{u + 1})) = maxMixedState D₂ ⊗ₖ 1 := by
    simp [tensorChannel_kronecker, hσ.trace]
  exact H.mono (isDensityMatrix_kronecker hσ isDensityMatrix_one_punit)
    (isDensityMatrix_kronecker (isDensityMatrix_maxMixedState D₂) isDensityMatrix_one_punit)
    (hmap ▸ ConditionallyMajorizedBy.of_isCUSC hCUSC _)

private lemma entropy_maxMixedState_ulift_pow (H : QuantumConditionalEntropy.{u})
    {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    H.entropy (maxMixedState (ULift.{u} (Fin (d ^ k)))) =
      (k : ℝ) * H.entropy (maxMixedState (ULift.{u} (Fin d))) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    have heq : maxMixedState (ULift.{u} (Fin 1)) = basisState (ULift.up 0) := by
      ext ⟨i⟩ ⟨j⟩; fin_cases i; fin_cases j; simp [maxMixedState_apply, basisState_apply]
    exact H.entropy_of_isPureState (heq ▸ isPureState_basisState (ULift.up 0))
  | succ k ih =>
    have _ : Nonempty (ULift.{u} (Fin (d ^ k))) := ⟨ULift.up ⟨0, Nat.one_le_pow k d hd⟩⟩
    have _ : Nonempty (ULift.{u} (Fin d)) := ⟨ULift.up ⟨0, by omega⟩⟩
    let e : ULift.{u} (Fin (d ^ k)) × ULift.{u} (Fin d) ≃ ULift.{u} (Fin (d ^ (k + 1))) :=
      Fintype.equivOfCardEq (by simp [pow_succ])
    have hadd := H.entropy_add_kronecker
      (isDensityMatrix_maxMixedState (ULift.{u} (Fin (d ^ k))))
      (isDensityMatrix_maxMixedState (ULift.{u} (Fin d)))
    rw [← maxMixedState_prod, ← H.entropy_submatrix_equiv e (isDensityMatrix_maxMixedState _),
      maxMixedState_submatrix_equiv e] at hadd
    rw [hadd, ih, Nat.cast_succ, add_mul, one_mul]

/-- Any normalized conditional entropy evaluates on $\mathbf{u}_A$ to $\log_2 |A|$
unconditionally (without assuming continuity). -/
theorem entropy_maxMixedState (H : QuantumConditionalEntropy.{u}) (hH : H.IsNormalized)
    (A : Type u) [Fintype A] [DecidableEq A] [Nonempty A] :
    H.entropy (maxMixedState A) = Real.logb 2 (Fintype.card A) := by
  let d := Fintype.card A; have hd : 1 ≤ d := Fintype.card_pos
  have _ : Nonempty (ULift.{u} (Fin d)) := ⟨ULift.up ⟨0, hd⟩⟩
  let eA : ULift.{u} (Fin d) ≃ A := Fintype.equivOfCardEq (by simp [d])
  rw [← maxMixedState_submatrix_equiv eA,
    H.entropy_submatrix_equiv eA (isDensityMatrix_maxMixedState _)]
  by_cases hd1 : d = 1
  · change H.entropy (maxMixedState (ULift.{u} (Fin d))) = Real.logb 2 (d : ℝ)
    rw [hd1]; simpa [Real.logb_one] using H.entropy_maxMixedState_ulift_pow le_rfl 0
  have hpow2 (m : ℕ) : H.entropy (maxMixedState (ULift.{u} (Fin (2 ^ m)))) = (m : ℝ) := by
    rw [H.entropy_maxMixedState_ulift_pow (by omega) m, H.isNormalized_iff_entropy.mp hH, mul_one]
  by_contra hne
  let diff : ℝ := H.entropy (maxMixedState (ULift.{u} (Fin d))) - Real.logb 2 (d : ℝ)
  have hδ_pos : 0 < |diff| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / |diff|)
  have hk_pos : 1 ≤ k := by
    by_contra hk0; replace hk0 : k = 0 := by omega
    subst hk0; simp only [Nat.cast_zero] at hk_gt; linarith [div_pos zero_lt_one hδ_pos]
  let m := Nat.log 2 (d ^ k); have hdk_pos : 0 < d ^ k := Nat.pow_pos (by omega)
  have h_low_nat : 2 ^ m ≤ d ^ k := Nat.pow_log_le_self 2 hdk_pos.ne'
  have h_high_nat : d ^ k ≤ 2 ^ (m + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d ^ k)).le
  have hg_low : (m : ℝ) ≤ (k : ℝ) * H.entropy (maxMixedState (ULift.{u} (Fin d))) := by
    rw [← hpow2 m, ← H.entropy_maxMixedState_ulift_pow hd k]
    exact H.entropy_maxMixedState_ulift_mono (Nat.one_le_pow m 2 (by omega)) h_low_nat
  have hg_high : (k : ℝ) * H.entropy (maxMixedState (ULift.{u} (Fin d))) ≤ (m : ℝ) + 1 := by
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ← hpow2 (m + 1),
      ← H.entropy_maxMixedState_ulift_pow hd k]
    exact H.entropy_maxMixedState_ulift_mono hdk_pos h_high_nat
  have hlog2_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hlog_low : (m : ℝ) ≤ (k : ℝ) * Real.logb 2 (d : ℝ) := by
    rw [← hlog2_pow m, ← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h_low_nat)
  have hlog_high : (k : ℝ) * Real.logb 2 (d : ℝ) ≤ (m : ℝ) + 1 := by
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ← hlog2_pow (m + 1),
      ← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h_high_nat)
  have hmul_le : (k : ℝ) * |diff| ≤ 1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul, abs_le]
    dsimp only [diff]; constructor <;> linarith
  linarith [(div_lt_iff₀ hδ_pos).mp hk_gt]

/-! ### Sufficient Eigenvalue-Marginal Criterion for Nonnegative Conditional Entropy -/

/-- If $|A| = |B| = d$, $\frac{1}{d} I_{AB} - \rho \ge 0$, and $\rho_B = \mathbf{u}_B$, then
$\mathbf{H}(A|B)_\rho \ge 0$ for every quantum conditional entropy $\mathbf{H}$. -/
theorem val_nonneg_of_le_inv_card_and_marginal_maxMixed (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (hcard : Fintype.card A = Fintype.card B) {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix)
    (heig : ((Fintype.card A : ℝ)⁻¹ • (1 : EndMat (A × B)) - ρ).PosSemidef)
    (hB : ρ.partialTraceLeft = maxMixedState B) : 0 ≤ H.val ρ := by
  obtain ⟨⟨a₀, _⟩⟩ : Nonempty (A × B) := nonempty_of_isDensityMatrix hρ
  have _ : Nonempty A := ⟨a₀⟩
  have _ : Nonempty B := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  let d := Fintype.card A
  by_cases hd1 : d = 1
  · rw [H.val_eq_entropy_partialTraceRight_of_card_eq_one (hcard.symm.trans hd1) hρ]
    have _ : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hd1.le
    let _ : Unique A := ⟨⟨a₀⟩, fun a ↦ Subsingleton.elim a a₀⟩
    have hω : ρ.partialTraceRight = basisState a₀ := by
      have htr : ρ.partialTraceRight.trace = 1 := by rw [Matrix.trace_partialTraceRight, hρ.trace]
      rw [Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
        Subsingleton.elim (default : A) a₀] at htr
      ext a₁ a₂; rw [Subsingleton.elim a₁ a₀, Subsingleton.elim a₂ a₀]
      simpa [basisState_apply] using htr
    rw [hω, H.entropy_of_isPureState (isPureState_basisState a₀)]
  have hd2 : 2 ≤ d := by have := Fintype.card_pos (α := A); omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hd1_ne : (d : ℂ) - 1 ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr hd1_pos.ne' : (((d : ℝ) - 1 : ℝ) : ℂ) ≠ 0)
  let τ : EndMat (A × B) := ((d : ℝ) - 1)⁻¹ • ((d : ℝ)⁻¹ • (1 : EndMat (A × B)) - ρ)
  have hτ_psd : τ.PosSemidef := heig.smul (inv_nonneg.mpr hd1_pos.le)
  have hτ_c : τ = ((d : ℂ) - 1)⁻¹ • ((d : ℂ)⁻¹ • (1 : EndMat (A × B)) - ρ) := by
    ext; simp [τ, Complex.real_smul]
  have hτ_pt : τ.partialTraceLeft = maxMixedState B := by
    have h1_pt : (1 : EndMat (A × B)).partialTraceLeft = (d : ℂ) • (1 : EndMat B) := by
      ext b₁ b₂; by_cases hb : b₁ = b₂ <;> simp [Matrix.partialTraceLeft_apply, hb, d]
    rw [hτ_c, Matrix.partialTraceLeft_smul, partialTraceLeft_sub_eq,
      Matrix.partialTraceLeft_smul, h1_pt, hB, maxMixedState_def, ← hcard, smul_smul,
      inv_mul_cancel₀ hd_ne, one_smul]
    ext b₁ b₂; by_cases hb : b₁ = b₂
    · subst hb; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one]
      change ((d : ℂ) - 1)⁻¹ * (1 - (d : ℂ)⁻¹) = (d : ℂ)⁻¹
      calc ((d : ℂ) - 1)⁻¹ * (1 - (d : ℂ)⁻¹)
          = ((d : ℂ) - 1)⁻¹ * (((d : ℂ) - 1) * (d : ℂ)⁻¹) := by
            congr 1; rw [sub_mul, one_mul, mul_inv_cancel₀ hd_ne]
        _ = (d : ℂ)⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hd1_ne, one_mul]
    · simp [hb]
  let P : A → EndMat (A × PUnit.{u + 1}) := fun x ↦ basisState (x, PUnit.unit)
  let Q : A → EndMat (A × B) := fun x ↦ if x = a₀ then ρ else τ
  have hP_sum : ∑ x : A, P x = 1 := by
    ext ⟨x₁, ⟨⟩⟩ ⟨x₂, ⟨⟩⟩; by_cases hx : x₁ = x₂
    · subst hx; rw [Matrix.sum_apply, Finset.sum_eq_single x₁
        (fun x _ hne ↦ by simp [P, basisState_apply, hne]) (by simp)]; simp [P, basisState_apply]
    · simp [P, Matrix.sum_apply, basisState_apply, hx]
  let ℳ : (A × PUnit.{u + 1}) ⟶ₘ (A × B) := ∑ x : A, traceMulSmulMap (P x) (Q x)
  have hCUSC : IsCUSC ℳ := isCUSC_sum_traceMulSmulMap
    (fun x ↦ (isDensityMatrix_basisState (x, PUnit.unit)).posSemidef) hP_sum
    (fun x ↦ by dsimp only [Q]; split_ifs; exacts [hρ.posSemidef, hτ_psd])
    (isDensityMatrix_maxMixedState B)
    (fun x ↦ by dsimp only [Q]; split_ifs; exacts [hB, hτ_pt])
    (fun σ hσ ↦ by
      have hσ1 : σ = 1 := by ext ⟨⟩ ⟨⟩; simpa [Matrix.trace] using hσ.trace
      rw [hσ1]
      have htr_x (x : A) :
          (P x * (maxMixedState A ⊗ₖ (1 : EndMat PUnit.{u + 1}))).trace = (d : ℂ)⁻¹ := by
        dsimp only [P]; rw [basisState_def, Matrix.trace_mul_comm, trace_mul_single]
        simp [maxMixedState_apply, d]
      simp_rw [htr_x, ← Finset.smul_sum]
      have hsum_Q : ∑ x : A, Q x = (d : ℂ)⁻¹ • (1 : EndMat (A × B)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
        have herase : ∑ x ∈ Finset.univ.erase a₀, Q x = ((d : ℂ) - 1) • τ := by
          have hcongr : ∑ x ∈ Finset.univ.erase a₀, Q x = ∑ _ ∈ Finset.univ.erase a₀, τ :=
            Finset.sum_congr rfl fun x hx ↦
              ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hx h).elim
          have hc_eq : (((Finset.univ.erase a₀ : Finset A).card : ℕ) : ℂ) = (d : ℂ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ,
              Nat.cast_sub Fintype.card_pos]; simp [d]
          rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, hc_eq]
        rw [show Q a₀ = ρ by simp [Q], herase, hτ_c, smul_smul, mul_inv_cancel₀ hd1_ne, one_smul,
          add_sub_cancel]
      rw [hsum_Q, smul_smul]; ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;>
        simp [maxMixedState_apply, Prod.ext_iff, hx, hy, ← hcard, d])
  have hmap : ℳ (basisState a₀ ⊗ₖ (1 : EndMat PUnit.{u + 1})) = ρ := by
    simp only [ℳ, LinearMap.sum_apply, traceMulSmulMap_apply]
    rw [Finset.sum_eq_single a₀ (fun x _ hx ↦ by
      dsimp only [P]; rw [basisState_def, Matrix.trace_mul_comm, trace_mul_single]
      simp [basisState_apply, hx.symm]) (by simp)]
    dsimp only [P, Q]; rw [basisState_def, Matrix.trace_mul_comm, trace_mul_single]
    simp [basisState_apply]
  have hval₀ : H.val (basisState a₀ ⊗ₖ (1 : EndMat PUnit.{u + 1})) = 0 := by
    rw [← entropy_def, H.entropy_of_isPureState (isPureState_basisState a₀)]
  rw [← hval₀]
  exact H.mono (isDensityMatrix_kronecker (isDensityMatrix_basisState a₀) isDensityMatrix_one_punit)
    hρ (hmap ▸ ConditionallyMajorizedBy.of_isCUSC hCUSC _)

/-- Eigenvalue-bound formulation: if $|A| = |B| = d$, all eigenvalues of $\rho_{AB}$ are at most
$1/d$, and $\rho_B = \mathbf{u}_B$, then $\mathbf{H}(A|B)_\rho \ge 0$. -/
theorem val_nonneg_of_eigenvalues_le_inv_card_and_marginal_maxMixed
    (H : QuantumConditionalEntropy.{u}) {A B : Type u} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (hcard : Fintype.card A = Fintype.card B)
    {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix)
    (heig : ∀ p : A × B, hρ.isHermitian.eigenvalues p ≤ (Fintype.card A : ℝ)⁻¹)
    (hB : ρ.partialTraceLeft = maxMixedState B) : 0 ≤ H.val ρ := by
  refine H.val_nonneg_of_le_inv_card_and_marginal_maxMixed hcard hρ ?_ hB
  let hH := hρ.isHermitian; let U : EndMat (A × B) := (hH.eigenvectorUnitary : EndMat (A × B))
  let D_diff : EndMat (A × B) :=
    Matrix.diagonal fun k ↦ (((Fintype.card A : ℝ)⁻¹ - hH.eigenvalues k : ℝ) : ℂ)
  have hD_psd : D_diff.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun k ↦
    Complex.zero_le_real.mpr (sub_nonneg.mpr (heig k))
  have hspec : (Fintype.card A : ℝ)⁻¹ • (1 : EndMat (A × B)) - ρ = U * D_diff * Uᴴ := by
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    have hρ_eq : ρ = U * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * Uᴴ := by
      ext p q; rw [hH.apply_eq_sum_eigenvalues p q, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, U]; exact congrArg (· * _) (mul_comm _ _)
    have h1_eq : (Fintype.card A : ℝ)⁻¹ • (1 : EndMat (A × B)) =
        U * Matrix.diagonal (fun _ ↦ ((Fintype.card A : ℝ)⁻¹ : ℂ)) * Uᴴ := by
      have hd1 : Matrix.diagonal (fun _ : A × B ↦ ((Fintype.card A : ℝ)⁻¹ : ℂ)) =
          ((Fintype.card A : ℝ)⁻¹ : ℂ) • 1 := by ext p q; by_cases h : p = q <;> simp [h]
      rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]; ext; simp [Complex.real_smul]
    rw [h1_eq, hρ_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext p q; by_cases h : p = q <;> simp [D_diff, h]
  exact hspec ▸ hD_psd.mul_mul_conjTranspose_same U

end QuantumConditionalEntropy

/-! ### Non-Vacuous Entangled Witness with Nonnegative Conditional Entropy -/

/-- Bipartite swap operator $F \ket{a, b} = \ket{b, a}$ on `A × A`. -/
def swapMatrix (A : Type*) [DecidableEq A] : EndMat (A × A) :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem swapMatrix_def (A : Type*) [DecidableEq A] :
    swapMatrix A = Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

@[simp, grind =] theorem swapMatrix_apply {A : Type*} [DecidableEq A] (p q : A × A) :
    swapMatrix A p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

private lemma swapMatrix_conjTranspose (A : Type*) [DecidableEq A] :
    (swapMatrix A)ᴴ = swapMatrix A := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  by_cases h1 : a₂ = b₁ <;> by_cases h2 : b₂ = a₁ <;> simp [swapMatrix_apply, h1, h2] <;> tauto

private lemma swapMatrix_mul_self (A : Type*) [Fintype A] [DecidableEq A] :
    swapMatrix A * swapMatrix A = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rw [Matrix.mul_apply, Finset.sum_eq_single (b₁, a₁)
    (fun ⟨x, y⟩ _ hxy ↦ by
      have hne : ¬(a₁ = y ∧ b₁ = x) := fun ⟨h1, h2⟩ ↦ hxy (Prod.ext h2.symm h1.symm)
      simp [swapMatrix_apply, hne]) (by simp)]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
    simp [swapMatrix_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]

private lemma trace_swapMatrix (A : Type*) [Fintype A] [DecidableEq A] :
    (swapMatrix A).trace = Fintype.card A := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hrow (a : A) : ∑ b : A, swapMatrix A (a, b) (a, b) = 1 := by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [swapMatrix_apply, hb]) (by simp)]
    simp [swapMatrix_apply]
  simp_rw [Matrix.diag_apply, hrow]; simp

/-- Normalized $3 \times 3$ antisymmetric Werner state $\frac{1}{6}(I - F)$ on
`ULift (Fin 3) × ULift (Fin 3)`. -/
def antisymWerner3 : EndMat (ULift.{u} (Fin 3) × ULift.{u} (Fin 3)) :=
  (6⁻¹ : ℂ) • (1 - swapMatrix (ULift.{u} (Fin 3)))

theorem antisymWerner3_def :
    antisymWerner3.{u} = (6⁻¹ : ℂ) • (1 - swapMatrix (ULift.{u} (Fin 3))) := by rfl

@[simp, grind =] theorem antisymWerner3_apply
    (p q : ULift.{u} (Fin 3) × ULift.{u} (Fin 3)) :
    antisymWerner3 p q =
      (6⁻¹ : ℂ) * ((if p = q then 1 else 0) - if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0) := by
  simp [antisymWerner3_def, Matrix.one_apply]

/-- The $3 \times 3$ antisymmetric Werner state is a valid density matrix. -/
theorem isDensityMatrix_antisymWerner3 : antisymWerner3.{u}.IsDensityMatrix := by
  let T := ULift.{u} (Fin 3)
  let P : EndMat (T × T) := (2⁻¹ : ℂ) • (1 - swapMatrix T)
  have hP_psd : P.PosSemidef := posSemidef_of_hermitian_idem
    (by dsimp only [P]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, swapMatrix_conjTranspose]; norm_num)
    (by dsimp only [P]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swapMatrix_mul_self]
        ext; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring)
  have heq : antisymWerner3.{u} = (3⁻¹ : ℝ) • P := by
    ext; simp only [antisymWerner3_def, P, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  refine Matrix.isDensityMatrix_iff.mpr ⟨heq ▸ hP_psd.smul (by positivity), ?_⟩
  rw [antisymWerner3_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, trace_swapMatrix]
  simp; norm_num

/-- The $3 \times 3$ antisymmetric Werner state is entangled (non-separable). -/
theorem not_isSeparableState_antisymWerner3 : ¬IsSeparableState antisymWerner3.{u} := by
  let T := ULift.{u} (Fin 3)
  intro hsep
  obtain ⟨n, p, ω, τ, hp, _, hω, hτ, hEq⟩ := isSeparableState_iff_exists_pure.mp hsep
  have hterm_nn (k : Fin n) : 0 ≤ ((swapMatrix T * (ω k ⊗ₖ τ k)).trace).re := by
    rcases isPureState_iff.mp (hω k) with ⟨α, _, hωk⟩
    rcases isPureState_iff.mp (hτ k) with ⟨β, _, hτk⟩
    rw [hωk, hτk]
    have htr : (swapMatrix T * (Matrix.vecMulVec α (star α) ⊗ₖ
        Matrix.vecMulVec β (star β))).trace =
          (∑ a : T, α a * star (β a)) * star (∑ a : T, α a * star (β a)) := by
      rw [mul_comm (∑ a : T, α a * star (β a)), Matrix.trace, Fintype.sum_prod_type, star_sum,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single b (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp only [swapMatrix_apply, ite_mul, zero_mul]
          exact ite_eq_right_iff.mpr fun ⟨_, hbx⟩ ↦ (hx hbx.symm).elim) (by simp),
        Finset.sum_eq_single a (fun y _ hy ↦ by
          simp only [swapMatrix_apply, ite_mul, zero_mul]
          exact ite_eq_right_iff.mpr fun ⟨hay, _⟩ ↦ (hy hay.symm).elim) (by simp)]
      simp only [swapMatrix_apply, and_self, ↓reduceIte, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, one_mul]; ring
    rw [htr, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hsum_nn : 0 ≤ ((swapMatrix T * antisymWerner3.{u}).trace).re := by
    rw [hEq, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hp k) (hterm_nn k)
  have hneg : ((swapMatrix T * antisymWerner3.{u}).trace).re = -1 := by
    rw [antisymWerner3_def, Matrix.mul_smul, mul_sub, Matrix.mul_one, swapMatrix_mul_self,
      Matrix.trace_smul, Matrix.trace_sub, trace_swapMatrix, Matrix.trace_one]
    simp [T]; norm_num
  linarith

/-- Every quantum conditional entropy is nonnegative on the $3 \times 3$ antisymmetric Werner
state. -/
theorem QuantumConditionalEntropy.val_antisymWerner3_nonneg (H : QuantumConditionalEntropy.{u}) :
    0 ≤ H.val antisymWerner3.{u} := by
  let T := ULift.{u} (Fin 3)
  refine H.val_nonneg_of_le_inv_card_and_marginal_maxMixed rfl isDensityMatrix_antisymWerner3
    ?_ ?_
  · let Q : EndMat (T × T) := (2⁻¹ : ℂ) • (1 + swapMatrix T)
    have hQ_psd : Q.PosSemidef := posSemidef_of_hermitian_idem
      (by dsimp only [Q]; rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_one, swapMatrix_conjTranspose]; norm_num)
      (by dsimp only [Q]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
            mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, swapMatrix_mul_self]
          ext; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring)
    have hdiff : (Fintype.card T : ℝ)⁻¹ • (1 : EndMat (T × T)) - antisymWerner3.{u} =
        (3⁻¹ : ℝ) • Q := by
      rw [show (Fintype.card T : ℝ) = 3 by simp [T]]
      ext; simp only [antisymWerner3_def, Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        Complex.real_smul, smul_eq_mul]; push_cast; ring
    exact hdiff ▸ hQ_psd.smul (by positivity)
  · ext b₁ b₂
    have hF_pt : (swapMatrix T).partialTraceLeft b₁ b₂ = if b₁ = b₂ then 1 else 0 := by
      rw [Matrix.partialTraceLeft_apply]
      by_cases hb : b₁ = b₂
      · subst hb; rw [Finset.sum_eq_single b₁ (fun a _ ha ↦ by simp [swapMatrix_apply, ha])
          (by simp)]; simp [swapMatrix_apply]
      · simp only [hb, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ ↦ by
          by_cases ha : a = b₂ <;> simp [swapMatrix_apply, ha, hb]
    have h1_pt : (1 : EndMat (T × T)).partialTraceLeft b₁ b₂ = if b₁ = b₂ then 3 else 0 := by
      by_cases hb : b₁ = b₂ <;> simp [Matrix.partialTraceLeft_apply, hb, T]
    rw [antisymWerner3_def, Matrix.partialTraceLeft_smul, partialTraceLeft_sub_eq,
      Matrix.smul_apply, Matrix.sub_apply, h1_pt, hF_pt, maxMixedState_apply]
    by_cases hb : b₁ = b₂ <;> simp [hb]; norm_num

/-- There exist entangled bipartite density matrices whose conditional entropy is nonnegative
for every choice of axiomatic quantum conditional entropy. -/
theorem exists_entangled_nonneg_conditionalEntropy :
    ∃ (A B : Type u) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype B)
      (_ : DecidableEq B) (ρ : EndMat (A × B)),
      ρ.IsDensityMatrix ∧ ¬IsSeparableState ρ ∧
        ∀ H : QuantumConditionalEntropy.{u}, 0 ≤ H.val ρ :=
  ⟨ULift.{u} (Fin 3), ULift.{u} (Fin 3), inferInstance, inferInstance, inferInstance,
    inferInstance, antisymWerner3.{u}, isDensityMatrix_antisymWerner3,
    not_isSeparableState_antisymWerner3, QuantumConditionalEntropy.val_antisymWerner3_nonneg⟩


end Papers.arxiv_2110_15330
