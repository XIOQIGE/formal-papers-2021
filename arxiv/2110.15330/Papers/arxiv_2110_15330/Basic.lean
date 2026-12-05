module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum States, Channels, Choi Isomorphism, and Ky Fan Norms

Section II (Notation) of Sarah Brandsen, Isabelle J. Geng, Mark M. Wilde, and Gilad Gour,
*"Quantum conditional entropy from information-theoretic principles"*, `arXiv:2110.15330v1`,
formalized under standard Lean axioms (`main2.tex` lines 154–175).

- States: `maxMixedState`, `unnormMaxEntangled`, `maxEntangledState`, `IsPureState`,
  `IsDensityMatrix.exists_convex_pureStates`, `basisState`, `IsSeparableState`,
  `isSeparableState_iff_exists_pure`, `classicalBipartiteState`.
- Channels & Choi bridge: `choiMatrix`, `toCStarLinearMap`, `IsCPMap`, `IsTracePreserving`,
  `IsQuantumChannel`, `isCPMap_iff_choiMatrix_cstar_nonneg`,
  `isCPMap_iff_exists_completelyPositiveMap`, `isCPMap_iff_exists_kraus`, `tensorChannel`,
  `replacementChannel`, `randomizingChannel`, `isometricChannel`, `IsIsometricChannel`,
  `IsUnitaryChannel`.
- Ky Fan norms & PVMs: `kyFanNorm`, `IsProjectiveMeasurement`, `IsRankOnePVM`,
  `PosSemidef.sum_re_trace_mul_le_kyFanNorm`,
  `PosSemidef.exists_isRankOnePVM_sum_re_trace_mul_eq_kyFanNorm`. -/

public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2110_15330
local notation "Mat " A:max B:max => Matrix A B ℂ
local notation "EndMat " A:max => Matrix A A ℂ
local notation "HomMat " A:max B:max => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "topFin " A:max w:max =>
  Finset.univ.filter fun k : Fin (Fintype.card A) ↦ (k : ℕ) < w
/-! ### Maximally Mixed, Pure, Separable, and Classical States -/
section MaxStatesDefs
variable (A : Type*) [DecidableEq A]
/-- The maximally mixed state $\mathbf{u}_A = \frac{1}{|A|} I_A$ on a finite system `A`. -/
def maxMixedState [Fintype A] : EndMat A := (Fintype.card A : ℂ)⁻¹ • 1
/-- The unnormalized maximally entangled operator $\sum_{i,j} \ket{ii}\!\bra{jj}$ on `A × A`. -/
def unnormMaxEntangled : EndMat (A × A) :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0
/-- The normalized maximally entangled Bell state $\phi^+_{AA}$ on `A × A`. -/
def maxEntangledState [Fintype A] : EndMat (A × A) :=
  (Fintype.card A : ℂ)⁻¹ • unnormMaxEntangled A
end MaxStatesDefs
section MaxStatesApply
variable {A : Type*} [DecidableEq A]
@[simp, grind =] theorem maxMixedState_apply [Fintype A] (i j : A) :
    maxMixedState A i j = if i = j then (Fintype.card A : ℂ)⁻¹ else 0 := by
  simp [maxMixedState, Matrix.one_apply]
@[simp, grind =] theorem unnormMaxEntangled_apply (p q : A × A) :
    unnormMaxEntangled A p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by rfl
@[simp, grind =] theorem maxEntangledState_apply [Fintype A] (p q : A × A) :
    maxEntangledState A p q = if p.1 = p.2 ∧ q.1 = q.2 then (Fintype.card A : ℂ)⁻¹ else 0 := by
  simp [maxEntangledState, unnormMaxEntangled_apply]
end MaxStatesApply
section PureStates
variable {A : Type*} [Fintype A] {ρ : EndMat A}
/-- A matrix $\rho$ on `A` is pure if $\rho = \ket{\psi}\!\bra{\psi}$ with $\|\psi\| = 1$. -/
def IsPureState (ρ : EndMat A) : Prop :=
  ∃ ψ : A → ℂ, (∑ i, ‖ψ i‖ ^ 2 = 1) ∧ ρ = Matrix.vecMulVec ψ (star ψ)
theorem isPureState_iff :
    IsPureState ρ ↔ ∃ ψ : A → ℂ, (∑ i, ‖ψ i‖ ^ 2 = 1) ∧ ρ = Matrix.vecMulVec ψ (star ψ) := by rfl
theorem trace_vecMulVec_star (ψ : A → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace = (∑ i, ‖ψ i‖ ^ 2 : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
    Complex.ofReal_pow]
theorem isDensityMatrix_of_isPureState (hρ : IsPureState ρ) : ρ.IsDensityMatrix := by
  rcases hρ with ⟨ψ, hψ, rfl⟩; refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  rw [trace_vecMulVec_star, hψ, Complex.ofReal_one]
theorem IsPureState.isHermitian (hρ : IsPureState ρ) : ρ.IsHermitian :=
  (isDensityMatrix_of_isPureState hρ).isHermitian
theorem IsPureState.mul_self (hρ : IsPureState ρ) : ρ * ρ = ρ := by
  rcases hρ with ⟨ψ, hψ, rfl⟩; have h1 (k : A) : star (ψ k) * ψ k = ((‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hsum : (∑ k : A, star (ψ k) * ψ k) = 1 := by
    simp_rw [h1, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hmul (k : A) : ψ i * star (ψ k) * (ψ k * star (ψ j)) =
      ψ i * (star (ψ k) * ψ k) * star (ψ j) := by ring
  simp_rw [hmul, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
theorem IsDensityMatrix.exists_convex_pureStates (hρ : ρ.IsDensityMatrix) :
    ∃ (p : A → ℝ) (ψ : A → EndMat A),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, IsPureState (ψ k)) ∧ ρ = ∑ k, (p k : ℂ) • ψ k := by
  classical
  let hH := hρ.isHermitian; let v : A → A → ℂ := fun k i ↦ ⇑(hH.eigenvectorBasis k) i
  refine ⟨hH.eigenvalues, fun k ↦ Matrix.vecMulVec (v k) (star (v k)),
    fun k ↦ hρ.posSemidef.eigenvalues_nonneg k,
    by simpa [hρ.trace] using congrArg RCLike.re hH.trace_eq_sum_eigenvalues.symm,
    fun k ↦ ⟨v k, ?_, rfl⟩, ?_⟩
  · have hsq := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis k)
    rwa [hH.eigenvectorBasis.orthonormal.1 k, one_pow, eq_comm] at hsq
  · ext i j; rw [hH.apply_eq_sum_eigenvalues i j, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.vecMulVec_apply, v, mul_assoc]
end PureStates
section MaxStates
variable (A : Type*) [DecidableEq A]
theorem unnormMaxEntangled_def :
    unnormMaxEntangled A = Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by rfl
theorem posSemidef_unnormMaxEntangled [Finite A] : (unnormMaxEntangled A).PosSemidef := by
  let v : A × A → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  refine (show unnormMaxEntangled A = Matrix.vecMulVec v (star v) from ?_) ▸
    Matrix.posSemidef_vecMulVec_self_star v
  ext ⟨i, i'⟩ ⟨j, j'⟩; by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.vecMulVec_apply, v, hi, hj]
variable [Fintype A]
theorem maxMixedState_def : maxMixedState A = (Fintype.card A : ℂ)⁻¹ • 1 := by rfl
theorem maxMixedState_eq_real_smul : maxMixedState A = (Fintype.card A : ℝ)⁻¹ • 1 := by
  ext; simp [maxMixedState_apply, Matrix.one_apply, Complex.real_smul]
theorem posSemidef_maxMixedState : (maxMixedState A).PosSemidef :=
  maxMixedState_eq_real_smul A ▸ Matrix.PosSemidef.one.smul (by positivity)
@[simp] theorem isHermitian_maxMixedState : (maxMixedState A).IsHermitian :=
  (posSemidef_maxMixedState A).isHermitian
theorem isDensityMatrix_maxMixedState [Nonempty A] : (maxMixedState A).IsDensityMatrix :=
  maxMixedState_eq_real_smul A ▸ Matrix.isDensityMatrix_inv_card_smul_one
@[simp] theorem trace_maxMixedState [Nonempty A] : (maxMixedState A).trace = 1 :=
  (isDensityMatrix_maxMixedState A).trace
theorem maxEntangledState_def :
    maxEntangledState A = (Fintype.card A : ℂ)⁻¹ • unnormMaxEntangled A := by rfl
@[simp] theorem partialTraceRight_unnormMaxEntangled :
    (unnormMaxEntangled A).partialTraceRight = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, ite_and, eq_comm]
@[simp] theorem partialTraceLeft_unnormMaxEntangled :
    (unnormMaxEntangled A).partialTraceLeft = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply, ite_and, eq_comm]
@[simp] theorem partialTraceRight_maxEntangledState :
    (maxEntangledState A).partialTraceRight = maxMixedState A := by
  simp [maxEntangledState_def, maxMixedState_def, Matrix.partialTraceRight_smul]
@[simp] theorem partialTraceLeft_maxEntangledState :
    (maxEntangledState A).partialTraceLeft = maxMixedState A := by
  simp [maxEntangledState_def, maxMixedState_def, Matrix.partialTraceLeft_smul]
theorem posSemidef_maxEntangledState : (maxEntangledState A).PosSemidef :=
  (show maxEntangledState A = (Fintype.card A : ℝ)⁻¹ • unnormMaxEntangled A by
    ext; simp [Complex.real_smul]) ▸ (posSemidef_unnormMaxEntangled A).smul (by positivity)
theorem isPureState_maxEntangledState [Nonempty A] : IsPureState (maxEntangledState A) := by
  refine ⟨fun p ↦ if p.1 = p.2 then ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)⁻¹ else 0, ?_, ?_⟩
  · have hpos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hterm (p : A × A) :
        ‖(if p.1 = p.2 then ((Real.sqrt (Fintype.card A) : ℝ) : ℂ)⁻¹ else 0)‖ ^ 2 =
          if p.1 = p.2 then (Fintype.card A : ℝ)⁻¹ else 0 := by
      split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hpos.le]
      · simp
    simp [hterm, Fintype.sum_prod_type]
  · ext ⟨i, i'⟩ ⟨j, j'⟩; by_cases hi : i = i' <;> by_cases hj : j = j' <;>
      simp [maxEntangledState_apply, Matrix.vecMulVec_apply, hi, hj, RCLike.star_def, ← mul_inv,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
theorem isDensityMatrix_maxEntangledState [Nonempty A] : (maxEntangledState A).IsDensityMatrix :=
  isDensityMatrix_of_isPureState (isPureState_maxEntangledState A)
@[simp] theorem trace_maxEntangledState [Nonempty A] : (maxEntangledState A).trace = 1 :=
  (isDensityMatrix_maxEntangledState A).trace
@[simp] theorem maxEntangledState_mul_self [Nonempty A] :
    maxEntangledState A * maxEntangledState A = maxEntangledState A :=
  (isPureState_maxEntangledState A).mul_self
end MaxStates
section BasisAndClassical
variable {A B : Type*} [DecidableEq A]
/-- The computational basis pure state $\ket{i}\!\bra{i} = E_{ii}$ on `A`. -/
def basisState (i : A) : EndMat A := Matrix.single i i 1
theorem basisState_def (i : A) : basisState i = Matrix.single i i (1 : ℂ) := by rfl
@[simp, grind =] theorem basisState_apply (i j k : A) :
    basisState i j k = if i = j ∧ i = k then 1 else 0 := by
  simp [basisState_def, Matrix.single_apply]
theorem isPureState_basisState [Fintype A] (i : A) : IsPureState (basisState i) :=
  ⟨fun j ↦ if i = j then 1 else 0,
   by rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp,
   by ext j k; by_cases hj : i = j <;> by_cases hk : i = k <;>
        simp [basisState_apply, Matrix.vecMulVec_apply, hj, hk]⟩
theorem isDensityMatrix_basisState [Fintype A] (i : A) : (basisState i).IsDensityMatrix :=
  isDensityMatrix_of_isPureState (isPureState_basisState i)
/-- A classical bipartite state $\rho_{AB} = \sum_{x,y} p(x,y) \ket{xy}\!\bra{xy}$. -/
def classicalBipartiteState [DecidableEq B] (p : A × B → ℝ) : EndMat (A × B) :=
  Matrix.diagonal fun ab ↦ (p ab : ℂ)
theorem classicalBipartiteState_def [DecidableEq B] (p : A × B → ℝ) :
    classicalBipartiteState p = Matrix.diagonal fun ab ↦ (p ab : ℂ) := by rfl
@[simp, grind =] theorem classicalBipartiteState_apply [DecidableEq B] (p : A × B → ℝ)
    (ab cd : A × B) : classicalBipartiteState p ab cd = if ab = cd then (p ab : ℂ) else 0 := by
  simp [classicalBipartiteState_def, Matrix.diagonal_apply]
theorem isDensityMatrix_classicalBipartiteState [Fintype A] [Fintype B] [DecidableEq B]
    {p : A × B → ℝ} (hp_nonneg : ∀ ab, 0 ≤ p ab) (hp_sum : ∑ ab, p ab = 1) :
    (classicalBipartiteState p).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [classicalBipartiteState_def, Matrix.posSemidef_diagonal_iff]
    exact fun ab ↦ by simpa using hp_nonneg ab
  · simp [classicalBipartiteState_def, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp_sum]
end BasisAndClassical
section Separable
variable {A B : Type*} [Fintype A] [Fintype B] {ρ : EndMat (A × B)}
/-- A bipartite matrix $\rho_{AB}$ is separable if it is a convex sum of product states. -/
def IsSeparableState (ρ : EndMat (A × B)) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ω : Fin n → EndMat A) (τ : Fin n → EndMat B),
    (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, (ω k).IsDensityMatrix) ∧
      (∀ k, (τ k).IsDensityMatrix) ∧ ρ = ∑ k, (p k : ℂ) • (ω k ⊗ₖ τ k)
theorem isDensityMatrix_kronecker {ω : EndMat A} {τ : EndMat B}
    (hω : ω.IsDensityMatrix) (hτ : τ.IsDensityMatrix) : (ω ⊗ₖ τ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hω.posSemidef.kronecker hτ.posSemidef, by
    rw [← Matrix.trace_partialTraceRight, Matrix.partialTraceRight_kronecker, hτ.trace, one_smul,
      hω.trace]⟩
theorem isSeparableState_iff : IsSeparableState ρ ↔
    ∃ (n : ℕ) (p : Fin n → ℝ) (ω : Fin n → EndMat A) (τ : Fin n → EndMat B),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, (ω k).IsDensityMatrix) ∧
        (∀ k, (τ k).IsDensityMatrix) ∧ ρ = ∑ k, (p k : ℂ) • (ω k ⊗ₖ τ k) := by rfl
theorem isSeparableState_iff_exists_pure : IsSeparableState ρ ↔
    ∃ (n : ℕ) (p : Fin n → ℝ) (ω : Fin n → EndMat A) (τ : Fin n → EndMat B),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ (∀ k, IsPureState (ω k)) ∧ (∀ k, IsPureState (τ k)) ∧
        ρ = ∑ k, (p k : ℂ) • (ω k ⊗ₖ τ k) := by
  refine ⟨fun ⟨n, p, ω, τ, hp, hsum, hω, hτ, hEq⟩ ↦ ?_, fun ⟨n, p, ω, τ, hp, hsum, hω, hτ, hEq⟩ ↦
    ⟨n, p, ω, τ, hp, hsum, fun k ↦ isDensityMatrix_of_isPureState (hω k),
      fun k ↦ isDensityMatrix_of_isPureState (hτ k), hEq⟩⟩
  subst hEq; choose q α hq_nn hq_s hα hω_eq using fun k ↦
    IsDensityMatrix.exists_convex_pureStates (hω k)
  choose r β hr_nn hr_s hβ hτ_eq using fun k ↦ IsDensityMatrix.exists_convex_pureStates (hτ k)
  let e := (Fintype.equivFin (Fin n × A × B)).symm
  refine ⟨_, fun j ↦ p (e j).1 * q (e j).1 (e j).2.1 * r (e j).1 (e j).2.2,
    fun j ↦ α (e j).1 (e j).2.1, fun j ↦ β (e j).1 (e j).2.2,
    fun _ ↦ mul_nonneg (mul_nonneg (hp _) (hq_nn _ _)) (hr_nn _ _),
    (Equiv.sum_comp e fun x : Fin n × A × B ↦ p x.1 * q x.1 x.2.1 * r x.1 x.2.2).trans ?_,
    fun _ ↦ hα _ _, fun _ ↦ hβ _ _, ?_⟩
  · simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, hr_s, mul_one, ← Finset.mul_sum, hq_s,
      mul_one, hsum]
  · symm; refine (Equiv.sum_comp e fun x : Fin n × A × B ↦
      ((p x.1 * q x.1 x.2.1 * r x.1 x.2.2 : ℝ) : ℂ) • (α x.1 x.2.1 ⊗ₖ β x.1 x.2.2)).trans ?_
    simp_rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [hω_eq k, hτ_eq k]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, smul_eq_mul,
      Complex.ofReal_mul]
    symm; rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
end Separable
/-! ### Choi Matrices, `CStarMatrix` Bridge, Kraus Theorem, and Quantum Channels -/
private lemma trace_single {A : Type*} [Fintype A] [DecidableEq A] (i j : A) :
    (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  by_cases hij : i = j <;> simp [hij, Matrix.trace]
private lemma partialTraceLeft_sum {ι A B : Type*} [Fintype A] (s : Finset ι)
    (F : ι → EndMat (A × B)) :
    (∑ r ∈ s, F r).partialTraceLeft = ∑ r ∈ s, (F r).partialTraceLeft := by
  ext; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply]; exact Finset.sum_comm
private lemma partialTraceRight_sum {ι A B : Type*} [Fintype B] (s : Finset ι)
    (F : ι → EndMat (A × B)) :
    (∑ r ∈ s, F r).partialTraceRight = ∑ r ∈ s, (F r).partialTraceRight := by
  ext; simp only [Matrix.partialTraceRight_apply, Matrix.sum_apply]; exact Finset.sum_comm
theorem matrix_eq_sum_single {A : Type*} [Fintype A] [DecidableEq A] (X : EndMat A) :
    X = ∑ i : A, ∑ j : A, X i j • Matrix.single i j (1 : ℂ) := by
  ext; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
section ChoiDefs
variable {A B : Type*}
/-- The Choi matrix $J^\Phi_{AB} = \sum_{i,j} \ket{i}\!\bra{j} \otimes \Phi(\ket{i}\!\bra{j})$. -/
def choiMatrix [DecidableEq A] (Φ : HomMat A B) : EndMat (A × B) :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2
theorem choiMatrix_def [DecidableEq A] (Φ : HomMat A B) :
    choiMatrix Φ = Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl
@[simp, grind =] theorem choiMatrix_apply [DecidableEq A] (Φ : HomMat A B) (p q : A × B) :
    choiMatrix Φ p q = Φ (Matrix.single p.1 q.1 1) p.2 q.2 := by rfl
/-- Transports $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ to `CStarMatrix` operator algebras. -/
def toCStarLinearMap (Φ : HomMat A B) : CStarMatrix A A ℂ →ₗ[ℂ] CStarMatrix B B ℂ :=
  { toFun X := CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X))
    map_add' _ _ := by ext i j; exact congrArg (fun M ↦ M i j) (Φ.map_add _ _)
    map_smul' c _ := by ext i j; exact congrArg (fun M ↦ M i j) (Φ.map_smul c _) }
@[simp, grind =] theorem toCStarLinearMap_apply (Φ : HomMat A B) (X : CStarMatrix A A ℂ) :
    toCStarLinearMap Φ X = CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X)) := by rfl
end ChoiDefs
section ChoiBasic
variable {A B : Type*} [Fintype A] [DecidableEq A] (Φ : HomMat A B)
theorem choiMatrix_eq_sum_single_kronecker :
    choiMatrix Φ = ∑ i : A, ∑ j : A, Matrix.single i j (1 : ℂ) ⊗ₖ Φ (Matrix.single i j 1) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.sum_apply, Matrix.single_apply, ite_and, ite_mul]
theorem apply_eq_sum_choiMatrix (X : EndMat A) (k l : B) :
    Φ X k l = ∑ i : A, ∑ j : A, X i j * choiMatrix Φ (i, k) (j, l) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    choiMatrix_apply]
end ChoiBasic
theorem choiMatrix_injective {A B : Type*} [Finite A] [DecidableEq A] :
    Function.Injective (choiMatrix (A := A) (B := B)) := fun Φ₁ Φ₂ h ↦ by
  have := Fintype.ofFinite A; ext X k l
  rw [apply_eq_sum_choiMatrix Φ₁, apply_eq_sum_choiMatrix Φ₂, h]
theorem partialTraceRight_choiMatrix_apply {A B : Type*} [DecidableEq A] [Fintype B]
    (Φ : HomMat A B) (i j : A) :
    (choiMatrix Φ).partialTraceRight i j = (Φ (Matrix.single i j 1)).trace := by simp; rfl
section CPTPDefs
variable {A B : Type*}
/-- A linear map $\Phi$ is completely positive (`IsCPMap`) if its Choi matrix is PSD. -/
def IsCPMap [DecidableEq A] (Φ : HomMat A B) : Prop := (choiMatrix Φ).PosSemidef
/-- A linear map $\Phi$ is trace-preserving if $\mathrm{Tr}(\Phi(X)) = \mathrm{Tr}(X)$. -/
def IsTracePreserving [Fintype A] [Fintype B] (Φ : HomMat A B) : Prop :=
  ∀ X : EndMat A, (Φ X).trace = X.trace
/-- A linear map $\Phi$ is a quantum channel if it is completely positive and trace-preserving. -/
def IsQuantumChannel [Fintype A] [DecidableEq A] [Fintype B] (Φ : HomMat A B) : Prop :=
  IsCPMap Φ ∧ IsTracePreserving Φ
end CPTPDefs
section CPTPImplicit
variable {A B : Type*} [DecidableEq A] {Φ : HomMat A B}
theorem isCPMap_iff : IsCPMap Φ ↔ (choiMatrix Φ).PosSemidef := by rfl
variable [Fintype A] [Fintype B]
theorem isQuantumChannel_iff : IsQuantumChannel Φ ↔ IsCPMap Φ ∧ IsTracePreserving Φ := by rfl
theorem IsQuantumChannel.isCPMap (hΦ : IsQuantumChannel Φ) : IsCPMap Φ := hΦ.1
theorem IsQuantumChannel.isTracePreserving (hΦ : IsQuantumChannel Φ) : IsTracePreserving Φ := hΦ.2
end CPTPImplicit
section CPTPExplicit
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] (Φ : HomMat A B)
theorem isCPMap_iff_choiMatrix_cstar_nonneg :
    IsCPMap Φ ↔ 0 ≤ CStarMatrix.choiMatrix (toCStarLinearMap Φ) := by
  have hblock : CStarMatrix.ofMatrix.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix (toCStarLinearMap Φ))) =
        choiMatrix Φ := by ext ⟨i, k⟩ ⟨j, l⟩; simp [CStarMatrix.stdBasis_def]
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef,
    hblock, isCPMap_iff]
theorem isCPMap_iff_exists_completelyPositiveMap : IsCPMap Φ ↔
    ∃ φ : CStarMatrix A A ℂ →CP CStarMatrix B B ℂ, φ.toLinearMap = toCStarLinearMap Φ := by
  rw [isCPMap_iff_choiMatrix_cstar_nonneg,
    CompletelyPositiveMap.exists_completelyPositiveMap_iff_choiMatrix_nonneg]
theorem isTracePreserving_iff_partialTraceRight_choiMatrix :
    IsTracePreserving Φ ↔ (choiMatrix Φ).partialTraceRight = 1 := by
  refine ⟨fun h ↦ by ext i j; rw [partialTraceRight_choiMatrix_apply, h (Matrix.single i j 1),
      trace_single, Matrix.one_apply], fun h X ↦ ?_⟩
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, LinearMap.map_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ← partialTraceRight_choiMatrix_apply, h, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
theorem isCPMap_iff_exists_kraus :
    IsCPMap Φ ↔ ∃ K : (A × B) → Mat B A, ∀ X, Φ X = ∑ s : A × B, K s * X * (K s)ᴴ := by
  rw [isCPMap_iff_choiMatrix_cstar_nonneg, CStarMatrix.choiMatrix_nonneg_iff_exists_kraus]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨fun s ↦ (CStarMatrix.ofMatrix.symm (K s))ᴴ, fun X ↦ ?_⟩,
    fun ⟨K, hK⟩ ↦ ⟨fun s ↦ CStarMatrix.ofMatrix (K s)ᴴ, fun X ↦ ?_⟩⟩
  · ext k l; simpa [Matrix.sum_apply, CStarMatrix.sum_apply, Matrix.mul_apply,
      CStarMatrix.mul_apply] using congrArg (fun M ↦ M k l)
        (congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix X)))
  · ext k l; simpa [Matrix.sum_apply, CStarMatrix.sum_apply, Matrix.mul_apply,
      CStarMatrix.mul_apply] using congrArg (fun M ↦ M k l) (hK (CStarMatrix.ofMatrix.symm X))
end CPTPExplicit
section CPTPKrausAndConvex
variable {A B : Type*} [DecidableEq A] {Φ : HomMat A B}
theorem isCPMap_of_kraus {ι : Type*} [Fintype A] [Finite B] [Fintype ι] (K : ι → Mat B A)
    {Φ : HomMat A B} (hΦ : ∀ X, Φ X = ∑ s : ι, K s * X * (K s)ᴴ) : IsCPMap Φ := by
  let R : Mat ι (A × B) := Matrix.of fun s p ↦ star (K s p.2 p.1)
  refine isCPMap_iff.mpr ((show choiMatrix Φ = Rᴴ * R from ?_) ▸
    Matrix.posSemidef_conjTranspose_mul_self R)
  ext ⟨i, k⟩ ⟨j, l⟩; rw [choiMatrix_apply, hΦ (Matrix.single i j 1), Matrix.sum_apply,
    Matrix.mul_apply]; exact Finset.sum_congr rfl fun s _ ↦ by
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul, R]
theorem IsCPMap.posSemidef [Finite A] [Finite B] (hΦ : IsCPMap Φ) {X : EndMat A}
    (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B
  obtain ⟨K, hK⟩ := (isCPMap_iff_exists_kraus Φ).mp hΦ
  exact hK X ▸ Matrix.posSemidef_sum _ fun s _ ↦ hX.mul_mul_conjTranspose_same (K s)
theorem IsQuantumChannel.posSemidef [Fintype A] [Fintype B] (hΦ : IsQuantumChannel Φ)
    {X : EndMat A} (hX : X.PosSemidef) : (Φ X).PosSemidef := hΦ.1.posSemidef hX
theorem IsQuantumChannel.isDensityMatrix [Fintype A] [Fintype B] (hΦ : IsQuantumChannel Φ)
    {ρ : EndMat A} (hρ : ρ.IsDensityMatrix) : (Φ ρ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hΦ.posSemidef hρ.posSemidef, (hΦ.2 ρ).trans hρ.trace⟩
private lemma isCPMap_real_smul {c : ℝ} (hc : 0 ≤ c) (hΦ : IsCPMap Φ) : IsCPMap ((c : ℂ) • Φ) :=
  isCPMap_iff.mpr ((show choiMatrix ((c : ℂ) • Φ) = c • choiMatrix Φ by
    ext; simp [Complex.real_smul]) ▸ hΦ.smul hc)
theorem IsCPMap.convex_sum {ι : Type*} [Fintype ι] {p : ι → ℝ} {Φ : ι → HomMat A B}
    (hp : ∀ i, 0 ≤ p i) (hΦ : ∀ i, IsCPMap (Φ i)) : IsCPMap (∑ i, (p i : ℂ) • Φ i) :=
  isCPMap_iff.mpr ((show choiMatrix (∑ i, (p i : ℂ) • Φ i) = ∑ i, choiMatrix ((p i : ℂ) • Φ i) by
    ext; simp [LinearMap.sum_apply, Matrix.sum_apply]) ▸
      Matrix.posSemidef_sum _ fun i _ ↦ isCPMap_real_smul (hp i) (hΦ i))
end CPTPKrausAndConvex
section TracePreservingOps
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
theorem isTracePreserving_iff {Φ : HomMat A B} :
    IsTracePreserving Φ ↔ ∀ X : EndMat A, (Φ X).trace = X.trace := by rfl
theorem IsTracePreserving.id : IsTracePreserving (LinearMap.id : HomMat A A) := fun _ ↦ rfl
theorem IsTracePreserving.comp {Φ : HomMat B C} {Ψ : HomMat A B}
    (hΦ : IsTracePreserving Φ) (hΨ : IsTracePreserving Ψ) : IsTracePreserving (Φ.comp Ψ) :=
  fun X ↦ (hΦ (Ψ X)).trans (hΨ X)
theorem IsTracePreserving.convex_sum {ι : Type*} [Fintype ι] {p : ι → ℝ} {Φ : ι → HomMat A B}
    (hp_sum : ∑ i, p i = 1) (hΦ : ∀ i, IsTracePreserving (Φ i)) :
    IsTracePreserving (∑ i, (p i : ℂ) • Φ i) := fun X ↦ by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul, fun i ↦ hΦ i X, ← Finset.sum_mul, ← Complex.ofReal_sum, hp_sum,
    Complex.ofReal_one, one_mul]
end TracePreservingOps
section ChannelOps
variable {A B C : Type*} [DecidableEq A]
theorem IsCPMap.id [Finite A] : IsCPMap (LinearMap.id : HomMat A A) := by
  have := Fintype.ofFinite A
  exact isCPMap_of_kraus (fun _ : Unit ↦ (1 : EndMat A)) fun _ ↦ by simp
theorem IsQuantumChannel.id [Fintype A] : IsQuantumChannel (LinearMap.id : HomMat A A) :=
  ⟨IsCPMap.id, IsTracePreserving.id⟩
theorem IsCPMap.comp [Finite A] [Finite B] [DecidableEq B] [Finite C]
    {Φ : HomMat B C} {Ψ : HomMat A B} (hΦ : IsCPMap Φ) (hΨ : IsCPMap Ψ) : IsCPMap (Φ.comp Ψ) := by
  have := Fintype.ofFinite A; have := Fintype.ofFinite B; have := Fintype.ofFinite C
  obtain ⟨K, hK⟩ := (isCPMap_iff_exists_kraus Φ).mp hΦ
  obtain ⟨L, hL⟩ := (isCPMap_iff_exists_kraus Ψ).mp hΨ
  refine isCPMap_of_kraus (fun st : (B × C) × (A × B) ↦ K st.1 * L st.2) fun X ↦ ?_
  rw [LinearMap.comp_apply, hK (Ψ X), hL X]; simp only [Matrix.mul_sum, Matrix.sum_mul,
    Fintype.sum_prod_type, Matrix.conjTranspose_mul, Matrix.mul_assoc]
theorem IsQuantumChannel.comp [Fintype A] [Fintype B] [DecidableEq B] [Fintype C]
    {Φ : HomMat B C} {Ψ : HomMat A B} (hΦ : IsQuantumChannel Φ) (hΨ : IsQuantumChannel Ψ) :
    IsQuantumChannel (Φ.comp Ψ) := ⟨hΦ.1.comp hΨ.1, hΦ.2.comp hΨ.2⟩
theorem IsQuantumChannel.convex_sum [Fintype A] [Fintype B] {ι : Type*} [Fintype ι] {p : ι → ℝ}
    {Φ : ι → HomMat A B} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hΦ : ∀ i, IsQuantumChannel (Φ i)) : IsQuantumChannel (∑ i, (p i : ℂ) • Φ i) :=
  ⟨IsCPMap.convex_sum hp fun i ↦ (hΦ i).1, IsTracePreserving.convex_sum hp_sum fun i ↦ (hΦ i).2⟩
end ChannelOps
/-! ### Channel Constructions: Tensor, Replacement, Randomizing, Isometric, and Unitary -/
section TensorExplicit
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (Φ : HomMat A A') (Ψ : HomMat B B')
/-- The tensor product $\Phi \otimes \Psi$ of two linear maps on matrix algebras. -/
def tensorChannel : HomMat (A × B) (A' × B') where
  toFun X := ∑ i : A, ∑ j : A, ∑ k : B, ∑ l : B,
    X (i, k) (j, l) • (Φ (Matrix.single i j 1) ⊗ₖ Ψ (Matrix.single k l 1))
  map_add' _ _ := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]
theorem tensorChannel_def (X : EndMat (A × B)) : tensorChannel Φ Ψ X =
    ∑ i : A, ∑ j : A, ∑ k : B, ∑ l : B,
      X (i, k) (j, l) • (Φ (Matrix.single i j 1) ⊗ₖ Ψ (Matrix.single k l 1)) := by rfl
@[simp] theorem tensorChannel_kronecker (Y : EndMat A) (Z : EndMat B) :
    tensorChannel Φ Ψ (Y ⊗ₖ Z) = Φ Y ⊗ₖ Ψ Z := by
  ext ⟨i', k'⟩ ⟨j', l'⟩; rw [tensorChannel_def, Matrix.kroneckerMap_apply,
    apply_eq_sum_choiMatrix Φ Y, apply_eq_sum_choiMatrix Ψ Z]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
    choiMatrix_apply]; symm; simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem tensorChannel_single (p q : A × B) : tensorChannel Φ Ψ (Matrix.single p q 1) =
    Φ (Matrix.single p.1 q.1 1) ⊗ₖ Ψ (Matrix.single p.2 q.2 1) := by
  have hsingle : Matrix.single p q (1 : ℂ) =
      Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ) := by
    ext ⟨i, k⟩ ⟨j, l⟩; simp only [Matrix.single_apply, Matrix.kroneckerMap_apply, Prod.ext_iff]
    by_cases h1 : p.1 = i <;> by_cases h2 : p.2 = k <;>
      by_cases h3 : q.1 = j <;> by_cases h4 : q.2 = l <;> simp [h1, h2, h3, h4]
  rw [hsingle, tensorChannel_kronecker]
theorem tensorChannel_comp {A'' B'' : Type*} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] (Φ₂ : HomMat A' A'') (Ψ₂ : HomMat B' B'') (Φ₁ : HomMat A A')
    (Ψ₁ : HomMat B B') (X : EndMat (A × B)) :
    tensorChannel Φ₂ Ψ₂ (tensorChannel Φ₁ Ψ₁ X) = tensorChannel (Φ₂.comp Φ₁) (Ψ₂.comp Ψ₁) X := by
  conv_lhs => rw [tensorChannel_def Φ₁ Ψ₁ X]
  simp only [map_sum, LinearMap.map_smul, tensorChannel_kronecker]; rfl
theorem partialTraceRight_tensorChannel_of_isTracePreserving [Fintype B']
    {Ψ : HomMat B B'} (hΨ : IsTracePreserving Ψ) (X : EndMat (A × B)) :
    (tensorChannel Φ Ψ X).partialTraceRight = Φ X.partialTraceRight := by
  rw [tensorChannel_def]
  conv_rhs => rw [matrix_eq_sum_single X.partialTraceRight, map_sum]; simp only [map_sum,
    LinearMap.map_smul, Matrix.partialTraceRight_apply, Finset.sum_smul]
  simp only [partialTraceRight_sum, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_kronecker, fun k l ↦ hΨ (Matrix.single k l 1), trace_single,
    ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
end TensorExplicit
section TensorImplicit
variable {A B A' B' : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {Φ : HomMat A A'} {Ψ : HomMat B B'}
local notation "tChan" => Papers.arxiv_2110_15330.tensorChannel
theorem partialTraceLeft_tensorChannel_of_isTracePreserving [Fintype A']
    (hΦ : IsTracePreserving Φ) (Ψ : HomMat B B') (X : EndMat (A × B)) :
    (tChan Φ Ψ X).partialTraceLeft = Ψ X.partialTraceLeft := by
  rw [tensorChannel_def]
  conv_rhs => rw [matrix_eq_sum_single X.partialTraceLeft, map_sum]; simp only [map_sum,
    LinearMap.map_smul, Matrix.partialTraceLeft_apply, Finset.sum_smul]
  simp only [partialTraceLeft_sum, Matrix.partialTraceLeft_smul,
    Matrix.partialTraceLeft_kronecker, fun i j ↦ hΦ (Matrix.single i j 1), trace_single,
    ite_smul, one_smul, zero_smul, smul_ite, smul_zero]
  have hsum (i : A) : ∑ j : A, ∑ k : B, ∑ l : B,
        (if i = j then X (i, k) (j, l) • Ψ (Matrix.single k l 1) else 0) =
      ∑ k : B, ∑ l : B, X (i, k) (i, l) • Ψ (Matrix.single k l 1) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  simp_rw [hsum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
theorem IsCPMap.tensorChannel [Finite A'] [Finite B'] (hΦ : IsCPMap Φ) (hΨ : IsCPMap Ψ) :
    IsCPMap (tChan Φ Ψ) := by
  let f : (A × B) × (A' × B') → (A × A') × (B × B') := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have h : choiMatrix (tChan Φ Ψ) = (choiMatrix Φ ⊗ₖ choiMatrix Ψ).submatrix f f := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [choiMatrix_apply, tensorChannel_single, f]
  exact isCPMap_iff.mpr (h ▸ (hΦ.kronecker hΨ).submatrix f)
theorem IsTracePreserving.tensorChannel [Fintype A'] [Fintype B'] (hΦ : IsTracePreserving Φ)
    (hΨ : IsTracePreserving Ψ) : IsTracePreserving (tChan Φ Ψ) := fun X ↦ by
  rw [← Matrix.trace_partialTraceLeft, partialTraceLeft_tensorChannel_of_isTracePreserving hΦ Ψ X,
    hΨ X.partialTraceLeft, Matrix.trace_partialTraceLeft]
theorem IsQuantumChannel.tensorChannel [Fintype A'] [Fintype B'] (hΦ : IsQuantumChannel Φ)
    (hΨ : IsQuantumChannel Ψ) : IsQuantumChannel (tChan Φ Ψ) :=
  ⟨hΦ.1.tensorChannel hΨ.1, hΦ.2.tensorChannel hΨ.2⟩
end TensorImplicit
/-- The state-preparation (replacement) channel $X \mapsto \mathrm{Tr}(X) \sigma$. -/
def replacementChannel (A : Type*) {B : Type*} [Fintype A] (σ : EndMat B) : HomMat A B :=
  { toFun X := X.trace • σ, map_add' _ _ := by simp [add_smul],
    map_smul' _ _ := by simp [mul_smul] }
/-- The completely randomizing channel $\mathcal{R}_{A \to B}(X) = \mathrm{Tr}(X)\mathbf{u}_B$. -/
def randomizingChannel (A B : Type*) [Fintype A] [Fintype B] [DecidableEq B] : HomMat A B :=
  replacementChannel A (maxMixedState B)
theorem randomizingChannel_def (A B : Type*) [Fintype A] [Fintype B] [DecidableEq B] :
    randomizingChannel A B = replacementChannel A (maxMixedState B) := by rfl
section ReplacementAndIso
variable {A B : Type*} [Fintype A]
@[simp, grind =] theorem replacementChannel_apply (σ : EndMat B) (X : EndMat A) :
    replacementChannel A σ X = X.trace • σ := by rfl
@[simp] theorem choiMatrix_replacementChannel [DecidableEq A] (σ : EndMat B) :
    choiMatrix (replacementChannel A σ) = (1 : EndMat A) ⊗ₖ σ := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [choiMatrix_apply, trace_single, Matrix.one_apply]
theorem isQuantumChannel_replacementChannel [DecidableEq A] [Fintype B] {σ : EndMat B}
    (hσ : σ.IsDensityMatrix) : IsQuantumChannel (replacementChannel A σ) :=
  ⟨isCPMap_iff.mpr (choiMatrix_replacementChannel (A := A) σ ▸
      Matrix.PosSemidef.one.kronecker hσ.posSemidef),
   fun X ↦ by rw [replacementChannel_apply, Matrix.trace_smul, hσ.trace, smul_eq_mul, mul_one]⟩
@[simp, grind =] theorem randomizingChannel_apply [Fintype B] [DecidableEq B] (X : EndMat A) :
    randomizingChannel A B X = X.trace • maxMixedState B := by rfl
@[simp] theorem tensorChannel_randomizingChannel_id [DecidableEq A] [Fintype B] [DecidableEq B]
    (X : EndMat (A × B)) : tensorChannel (randomizingChannel A A) LinearMap.id X =
      maxMixedState A ⊗ₖ X.partialTraceLeft := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp only [tensorChannel_def, randomizingChannel_apply, LinearMap.id_coe,
    id_eq, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, trace_single,
    Matrix.single_apply, maxMixedState_apply, Matrix.partialTraceLeft_apply, smul_eq_mul, ite_and,
    ite_mul, mul_ite, mul_one, mul_zero, zero_mul]
  by_cases ha : a₁ = a₂ <;> simp [ha, Finset.mul_sum, mul_comm]
/-- The conjugation map $X \mapsto V X V^{\mathsf{H}}$ for $V \in M_{B \times A}(\mathbb{C})$. -/
def isometricChannel (V : Mat B A) : HomMat A B :=
  { toFun X := V * X * Vᴴ, map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul],
    map_smul' _ _ := by simp [Matrix.mul_smul, Matrix.smul_mul] }
@[simp, grind =] theorem isometricChannel_apply (V : Mat B A) (X : EndMat A) :
    isometricChannel V X = V * X * Vᴴ := by rfl
end ReplacementAndIso
theorem isQuantumChannel_randomizingChannel (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty B] : IsQuantumChannel (randomizingChannel A B) :=
  isQuantumChannel_replacementChannel (isDensityMatrix_maxMixedState B)
section Isometric
variable {A B : Type*} [Fintype A] [DecidableEq A] {Φ : HomMat A B}
theorem isCPMap_isometricChannel [Finite B] (V : Mat B A) : IsCPMap (isometricChannel V) :=
  isCPMap_of_kraus (fun _ : Unit ↦ V) fun _ ↦ by simp
variable [Fintype B]
/-- Isometric channel predicate $\Phi(X) = V X V^{\mathsf{H}}$ with $V^{\mathsf{H}} V = I_A$. -/
def IsIsometricChannel (Φ : HomMat A B) : Prop :=
  ∃ V : Mat B A, Vᴴ * V = 1 ∧ Φ = isometricChannel V
theorem isQuantumChannel_isometricChannel {V : Mat B A} (hV : Vᴴ * V = 1) :
    IsQuantumChannel (isometricChannel V) :=
  ⟨isCPMap_isometricChannel V, fun X ↦ Matrix.trace_conj_of_conjTranspose_mul_self hV X⟩
theorem isIsometricChannel_iff :
    IsIsometricChannel Φ ↔ ∃ V : Mat B A, Vᴴ * V = 1 ∧ Φ = isometricChannel V := by rfl
theorem IsIsometricChannel.isQuantumChannel (hΦ : IsIsometricChannel Φ) : IsQuantumChannel Φ := by
  rcases hΦ with ⟨V, hV, rfl⟩; exact isQuantumChannel_isometricChannel hV
end Isometric
section UnitaryChannel
variable {A : Type*} [Fintype A] [DecidableEq A] {Φ : HomMat A A}
/-- Unitary channel predicate $\Phi(X) = U X U^{\mathsf{H}}$ for $U \in \mathrm{U}(A)$. -/
def IsUnitaryChannel (Φ : HomMat A A) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup A ℂ, Φ = isometricChannel U
theorem IsIsometricChannel.id : IsIsometricChannel (LinearMap.id : HomMat A A) :=
  ⟨1, by simp, by ext; simp⟩
theorem isUnitaryChannel_def (Φ : HomMat A A) :
    IsUnitaryChannel Φ = (∃ U ∈ Matrix.unitaryGroup A ℂ, Φ = isometricChannel U) := by rfl
theorem isUnitaryChannel_iff :
    IsUnitaryChannel Φ ↔ ∃ U ∈ Matrix.unitaryGroup A ℂ, Φ = isometricChannel U := by rfl
theorem IsUnitaryChannel.isIsometricChannel (hΦ : IsUnitaryChannel Φ) : IsIsometricChannel Φ := by
  rcases hΦ with ⟨U, hU, rfl⟩; exact ⟨U, Matrix.mem_unitaryGroup_iff'.mp hU, rfl⟩
theorem IsUnitaryChannel.isQuantumChannel (hΦ : IsUnitaryChannel Φ) : IsQuantumChannel Φ :=
  hΦ.isIsometricChannel.isQuantumChannel
theorem IsUnitaryChannel.id : IsUnitaryChannel (LinearMap.id : HomMat A A) :=
  ⟨1, Submonoid.one_mem _, by ext; simp⟩
end UnitaryChannel
/-! ### Ky Fan $w$-Norm and Rank-One Projective Measurements -/
section KyFanBasic
variable {A B C : Type*} [Fintype A] [Fintype B]
/-- The Ky Fan $w$-norm $\|M\|_{(w)}$ of $M \in M_{A \times B}(\mathbb{C})$. -/
def kyFanNorm (w : ℕ) (M : Mat A B) : ℝ := by classical exact (Matrix.toEuclideanLin M).kyFanSum w
theorem kyFanNorm_def [DecidableEq B] (w : ℕ) (M : Mat A B) :
    kyFanNorm w M = (Matrix.toEuclideanLin M).kyFanSum w := by rw [kyFanNorm]; congr 1
theorem kyFanNorm_nonneg (w : ℕ) (M : Mat A B) : 0 ≤ kyFanNorm w M := by
  classical exact kyFanNorm_def w M ▸ LinearMap.kyFanSum_nonneg _ w
@[simp] theorem kyFanNorm_zero_left (M : Mat A B) : kyFanNorm 0 M = 0 := by
  classical rw [kyFanNorm_def, LinearMap.kyFanSum_zero_right]
@[simp] theorem kyFanNorm_zero_right (w : ℕ) : kyFanNorm w (0 : Mat A B) = 0 := by
  classical rw [kyFanNorm_def, map_zero, LinearMap.kyFanSum_zero_left]
theorem kyFanNorm_mono (M : Mat A B) : Monotone fun w ↦ kyFanNorm w M := by
  classical simpa [kyFanNorm_def] using (Matrix.toEuclideanLin M).kyFanSum_mono
theorem kyFanNorm_add_le (w : ℕ) (M N : Mat A B) :
    kyFanNorm w (M + N) ≤ kyFanNorm w M + kyFanNorm w N := by
  classical simpa [kyFanNorm_def, map_add] using
    LinearMap.kyFanSum_add_le (Matrix.toEuclideanLin M) (Matrix.toEuclideanLin N) w
@[simp] theorem kyFanNorm_smul (w : ℕ) (c : ℂ) (M : Mat A B) :
    kyFanNorm w (c • M) = ‖c‖ * kyFanNorm w M := by
  classical rw [kyFanNorm_def, map_smul, LinearMap.kyFanSum_smul, ← kyFanNorm_def]
theorem kyFanNorm_smul_of_nonneg (w : ℕ) {c : ℝ} (hc : 0 ≤ c) (M : Mat A B) :
    kyFanNorm w (c • M) = c * kyFanNorm w M := by
  rw [show c • M = (c : ℂ) • M by ext; simp [Complex.real_smul], kyFanNorm_smul,
    Complex.norm_of_nonneg hc]
private def toEuclideanLinearIsometry [DecidableEq A] [Fintype C] {V : Mat C A}
    (hV : Vᴴ * V = 1) : EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ C where
  toLinearMap := Matrix.toEuclideanLin V
  norm_map' x := by
    classical
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      (by simpa [hV] using congrArg (fun f ↦ f x) (Matrix.toLpLin_mul 2 2 2 Vᴴ V).symm :
        Matrix.toEuclideanLin Vᴴ (Matrix.toEuclideanLin V x) = x)]
theorem kyFanNorm_isometric_left [DecidableEq A] [Fintype C] {V : Mat C A} (hV : Vᴴ * V = 1)
    (w : ℕ) (M : Mat A B) : kyFanNorm w (V * M) = kyFanNorm w M := by
  classical
  have hmul : Matrix.toEuclideanLin (V * M) =
      (toEuclideanLinearIsometry hV).toLinearMap ∘ₗ Matrix.toEuclideanLin M :=
    Matrix.toLpLin_mul 2 2 2 V M
  rw [kyFanNorm_def, kyFanNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, hmul,
    LinearMap.singularValues_linearIsometry_comp]
theorem kyFanNorm_isometric_right [DecidableEq B] [Fintype C] {W : Mat C B} (hW : Wᴴ * W = 1)
    (w : ℕ) (M : Mat A B) : kyFanNorm w (M * Wᴴ) = kyFanNorm w M := by
  classical
  have hmul : Matrix.toEuclideanLin (M * Wᴴ) = Matrix.toEuclideanLin M ∘ₗ
      LinearMap.adjoint (toEuclideanLinearIsometry hW).toLinearMap := by
    rw [Matrix.toLpLin_mul 2 2 2 M Wᴴ, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  rw [kyFanNorm_def, kyFanNorm_def, LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, hmul,
    LinearMap.singularValues_comp_adjoint_linearIsometry]
theorem kyFanNorm_isometricChannel [DecidableEq A] {V : Mat B A} (hV : Vᴴ * V = 1) (w : ℕ)
    (X : EndMat A) : kyFanNorm w (isometricChannel V X) = kyFanNorm w X := by
  rw [isometricChannel_apply, kyFanNorm_isometric_right hV, kyFanNorm_isometric_left hV]
end KyFanBasic
private lemma sum_filter_fin_lt {M : Type*} [AddCommMonoid M] {n w : ℕ} (f : ℕ → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < w), f k =
      ∑ i ∈ Finset.range (min w n), f i := Finset.sum_bij (fun (k : Fin n) _ ↦ (k : ℕ))
  (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩))
  (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, (Nat.lt_min.mp (Finset.mem_range.mp hi)).2⟩,
    by simp [(Nat.lt_min.mp (Finset.mem_range.mp hi)).1], rfl⟩) fun _ _ ↦ rfl
section KyFanPSDAndPVM
variable {A : Type*} [Fintype A] [DecidableEq A] {M : EndMat A}
/-- Projective measurement predicate: orthogonal projections summing to $I_A$. -/
def IsProjectiveMeasurement {ι : Type*} [Fintype ι] (P : ι → EndMat A) : Prop :=
  (∀ j, (P j).IsHermitian ∧ P j * P j = P j) ∧ ∑ j, P j = 1
theorem isProjectiveMeasurement_iff {ι : Type*} [Fintype ι] {P : ι → EndMat A} :
    IsProjectiveMeasurement P ↔
      (∀ j, (P j).IsHermitian ∧ P j * P j = P j) ∧ ∑ j, P j = 1 := by rfl
/-- Rank-one projective measurement predicate indexed by `Fin (Fintype.card A)`. -/
def IsRankOnePVM (P : Fin (Fintype.card A) → EndMat A) : Prop :=
  IsProjectiveMeasurement P ∧ ∀ j, IsPureState (P j)
theorem isRankOnePVM_iff {P : Fin (Fintype.card A) → EndMat A} :
    IsRankOnePVM P ↔ IsProjectiveMeasurement P ∧ ∀ j, IsPureState (P j) := by rfl
theorem PosSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ (hM : M.PosSemidef)
    (k : Fin (Fintype.card A)) :
    (Matrix.toEuclideanLin M).singularValues k = hM.isHermitian.eigenvalues₀ k := by
  let T := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hn : Module.finrank ℂ (EuclideanSpace ℂ A) = Fintype.card A := finrank_euclideanSpace
  let e := hT.eigenvectorBasis hn
  have heig_nonneg (i : Fin (Fintype.card A)) : 0 ≤ hM.isHermitian.eigenvalues₀ i := by
    have h := hM.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A)) i)
    dsimp only [Matrix.IsHermitian.eigenvalues] at h; rwa [Equiv.symm_apply_apply] at h
  have hμ_anti : Antitone (fun i : Fin (Fintype.card A) ↦ hM.isHermitian.eigenvalues₀ i ^ 2) :=
    fun _ _ hij ↦ pow_le_pow_left₀ (heig_nonneg _) (hM.isHermitian.eigenvalues₀_antitone hij) 2
  have hadj : LinearMap.adjoint T = T := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.isHermitian.eq]
  have he (i : Fin (Fintype.card A)) :
      (LinearMap.adjoint T ∘ₗ T) (e i) = ((hM.isHermitian.eigenvalues₀ i ^ 2 : ℝ) : ℂ) • e i := by
    have happly := hT.apply_eigenvectorBasis hn i
    rw [LinearMap.comp_apply, hadj, happly, map_smul, happly, smul_smul, ← RCLike.ofReal_mul, sq]
    rfl
  exact (sq_eq_sq₀ (T.singularValues_nonneg k) (heig_nonneg k)).mp
    (LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis T e hμ_anti he k)
theorem PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ (hM : M.PosSemidef) (w : ℕ) :
    kyFanNorm w M = ∑ k ∈ topFin A w, hM.isHermitian.eigenvalues₀ k := by
  rw [kyFanNorm_def, LinearMap.kyFanSum_def]
  have hsub : ∑ i ∈ Finset.range (min w (Fintype.card A)),
        (Matrix.toEuclideanLin M).singularValues i =
      ∑ i ∈ Finset.range w, (Matrix.toEuclideanLin M).singularValues i := by
    refine Finset.sum_subset (Finset.range_mono (Nat.min_le_left w _)) fun i hi hni ↦ ?_
    simp only [Finset.mem_range, Nat.lt_min, not_and] at hi hni
    exact (Matrix.toEuclideanLin M).singularValues_of_finrank_le
      (finrank_euclideanSpace.trans_le (Nat.not_lt.mp (hni hi)))
  rw [← hsub, ← sum_filter_fin_lt (Matrix.toEuclideanLin M).singularValues]
  exact Finset.sum_congr rfl fun k _ ↦
    PosSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ hM k
private lemma trace_vecMulVec_mul_eq_inner (ψ : A → ℂ) (M : EndMat A) :
    (Matrix.vecMulVec ψ (star ψ) * M).trace =
      ⟪WithLp.toLp 2 ψ, Matrix.toEuclideanLin M (WithLp.toLp 2 ψ)⟫_ℂ := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
theorem PosSemidef.sum_re_trace_mul_le_kyFanNorm (hM : M.PosSemidef)
    {P : Fin (Fintype.card A) → EndMat A} (hP : IsRankOnePVM P) (w : ℕ) :
    ∑ j ∈ topFin A w, RCLike.re (P j * M).trace ≤ kyFanNorm w M := by
  choose ψ hψ_norm hP_eq using hP.2
  let u : Fin (Fintype.card A) → EuclideanSpace ℂ A := fun j ↦ WithLp.toLp 2 (ψ j)
  have hu_norm (j) : ‖u j‖ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq (u j); rw [hψ_norm j] at hsq
    nlinarith [norm_nonneg (u j)]
  have hu_ortho : Orthonormal ℂ u := ⟨hu_norm, fun {k j} hkj ↦ by
    have htr_prod (m : Fin (Fintype.card A)) :
        (P k * P m).trace = ((‖⟪u m, u k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hP_eq k, hP_eq m, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum, u]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by ring
    have hsum1 : ∑ m : Fin (Fintype.card A), ‖⟪u m, u k⟫_ℂ‖ ^ 2 = 1 :=
      Complex.ofReal_injective <| by
        rw [Complex.ofReal_sum, Complex.ofReal_one]; simp_rw [← htr_prod, ← Matrix.trace_sum,
          ← Matrix.mul_sum, hP.1.2, Matrix.mul_one, hP_eq k, trace_vecMulVec_star, hψ_norm k,
          Complex.ofReal_one]
    have hself : ‖⟪u k, u k⟫_ℂ‖ ^ 2 = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm k]; simp
    have hsp := Finset.add_sum_erase Finset.univ (fun m ↦ ‖⟪u m, u k⟫_ℂ‖ ^ 2) (Finset.mem_univ k)
    have hrest : ∑ m ∈ Finset.univ.erase k, ‖⟪u m, u k⟫_ℂ‖ ^ 2 = 0 := by linarith
    exact inner_eq_zero_symm.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrest j
        (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩))))⟩
  let S := topFin A w
  have hT : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hcard : Fintype.card S ≤ w := by
    rw [Fintype.card_coe, ← Finset.card_range w]; exact Finset.card_le_card_of_injOn Fin.val
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) fun _ _ _ _ h ↦ Fin.ext h
  rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hM w, ← Finset.sum_coe_sort S]
  refine (Finset.sum_congr rfl fun j : S ↦ fun _ ↦ ?_).trans_le
    ((hT.sum_re_inner_apply_self_le_sum_eigenvalues finrank_euclideanSpace
      (hu_ortho.comp (fun j : S ↦ j.1) Subtype.val_injective)).trans ?_)
  · rw [hP_eq j.1, trace_vecMulVec_mul_eq_inner, inner_re_symm]; rfl
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans_le hcard⟩) fun k _ _ ↦ ?_
    change 0 ≤ hM.isHermitian.eigenvalues₀ k
    exact (PosSemidef.singularValues_toEuclideanLin_eq_eigenvalues₀ hM k) ▸
      (Matrix.toEuclideanLin M).singularValues_nonneg k
theorem PosSemidef.exists_isRankOnePVM_sum_re_trace_mul_eq_kyFanNorm (hM : M.PosSemidef) :
    ∃ P : Fin (Fintype.card A) → EndMat A, IsRankOnePVM P ∧
      ∀ w : ℕ, ∑ j ∈ topFin A w, RCLike.re (P j * M).trace = kyFanNorm w M := by
  let T := Matrix.toEuclideanLin M
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hn : Module.finrank ℂ (EuclideanSpace ℂ A) = Fintype.card A := finrank_euclideanSpace
  let e := hT.eigenvectorBasis hn
  let P : Fin (Fintype.card A) → EndMat A := fun j ↦ Matrix.vecMulVec (e j).ofLp (star (e j).ofLp)
  have hP_pure (j) : IsPureState (P j) := ⟨(e j).ofLp, by
    have hsq := EuclideanSpace.norm_sq_eq (e j); rwa [e.orthonormal.1 j, one_pow, eq_comm] at hsq,
    rfl⟩
  have hP_sum : ∑ j, P j = 1 := by
    ext a b; simpa [P, Matrix.sum_apply, Matrix.vecMulVec_apply,
      EuclideanSpace.inner_single_right, Matrix.one_apply, mul_comm, eq_comm] using
        congrArg (fun v : EuclideanSpace ℂ A ↦ v.ofLp a) (e.sum_repr' (EuclideanSpace.single b 1))
  refine ⟨P, ⟨⟨fun j ↦ ⟨(hP_pure j).isHermitian, (hP_pure j).mul_self⟩, hP_sum⟩, hP_pure⟩,
    fun w ↦ ?_⟩
  rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hM w]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have happly := hT.apply_eigenvectorBasis hn j
  rw [show P j = Matrix.vecMulVec (e j).ofLp (star (e j).ofLp) from rfl,
    trace_vecMulVec_mul_eq_inner]
  change RCLike.re ⟪e j, T (e j)⟫_ℂ = hM.isHermitian.eigenvalues₀ j
  rw [happly, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]; simp; rfl
end KyFanPSDAndPVM
theorem kyFanNorm_maxMixedState (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (w : ℕ) :
    kyFanNorm w (maxMixedState A) = (min w (Fintype.card A) : ℝ) / (Fintype.card A : ℝ) := by
  let h1 : (1 : EndMat A).IsHermitian := Matrix.isHermitian_one
  have heig (k : Fin (Fintype.card A)) : h1.eigenvalues₀ k = 1 := by
    have h := h1.eigenvalues_eq (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A)) k)
    dsimp only [Matrix.IsHermitian.eigenvalues] at h; rw [Equiv.symm_apply_apply,
      Matrix.one_mulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, h1.eigenvectorBasis.orthonormal.1] at h; simpa using h
  have hone : kyFanNorm w (1 : EndMat A) = ((min w (Fintype.card A) : ℕ) : ℝ) := by
    rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ Matrix.PosSemidef.one]; simp_rw [heig]
    simpa using sum_filter_fin_lt (n := Fintype.card A) (w := w) fun _ ↦ (1 : ℝ)
  rw [maxMixedState_eq_real_smul, kyFanNorm_smul_of_nonneg w (by positivity), hone, Nat.cast_min,
    div_eq_inv_mul]
section KyFanSpecial
variable {A : Type*} [Fintype A] {ρ : EndMat A}
theorem PosSemidef.kyFanNorm_of_card_le (hM : ρ.PosSemidef) {w : ℕ} (hw : Fintype.card A ≤ w) :
    kyFanNorm w ρ = RCLike.re ρ.trace := by
  classical
  rw [PosSemidef.kyFanNorm_eq_sum_eigenvalues₀ hM, Finset.filter_true_of_mem fun k _ ↦
    k.isLt.trans_le hw, hM.isHermitian.trace_eq_sum_eigenvalues]
  have hsum : ∑ i : A, hM.isHermitian.eigenvalues i =
      ∑ k : Fin (Fintype.card A), hM.isHermitian.eigenvalues₀ k :=
    Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card A))).symm
      hM.isHermitian.eigenvalues₀
  simp [← hsum]
theorem IsDensityMatrix.kyFanNorm_of_card_le (hρ : ρ.IsDensityMatrix) {w : ℕ}
    (hw : Fintype.card A ≤ w) : kyFanNorm w ρ = 1 :=
  (PosSemidef.kyFanNorm_of_card_le hρ.posSemidef hw).trans hρ.re_trace
theorem kyFanNorm_of_isPureState (hρ : IsPureState ρ) {w : ℕ} (hw : 1 ≤ w) :
    kyFanNorm w ρ = 1 := by
  rcases hρ with ⟨ψ, hψ, rfl⟩; let V : Mat A Unit := Matrix.of fun i _ ↦ ψ i
  have hV : Vᴴ * V = 1 := by
    ext ⟨⟩ ⟨⟩; have h1 (i : A) : star (ψ i) * ψ i = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte, V,
      Matrix.of_apply, h1, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have hiso : Matrix.vecMulVec ψ (star ψ) = isometricChannel V (1 : EndMat Unit) := by
    ext i j; simp [isometricChannel_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, V]
  rw [hiso, kyFanNorm_isometricChannel hV,
    PosSemidef.kyFanNorm_of_card_le Matrix.PosSemidef.one (by simpa using hw)]; simp
end KyFanSpecial
end Papers.arxiv_2110_15330
