module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Brandsen, Isabelle J. Geng, Mark M.
   Wilde, Gilad Gour, "Quantum conditional entropy from information-theoretic principles",
   arXiv:2110.15330 (v1), https://arxiv.org/abs/2110.15330. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_15330.ConditionalEntropyBounds
public import Papers.arxiv_2110_15330.RelativeEntropyDuality
public import TauCeti.Analysis.Matrix.Entropy
import PaperLib.Analysis.Matrix.LiebConcavity
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Umegaki Relative Entropy DPI, Purifications, and Self-Duality of von Neumann Conditional Entropy

Second part of Section IV (`main2.tex` lines 561–585) of Brandsen,
Geng, Wilde, and Gour (`arXiv:2110.15330v1`), formalized under standard Lean axioms: full CPTP
Lindblad–Uhlmann DPI, `umegakiRelativeEntropy`, `vonNeumannConditionalEntropy`, purifications,
`QuantumConditionalEntropy.dualVal`, and self-duality (`vonNeumannConditionalEntropy_dualVal_eq`).
-/

public section
noncomputable section
open scoped ComplexOrder Filter Kronecker Matrix MatrixOrder Topology
universe u

namespace Papers.arxiv_2110_15330
local notation "EndMat " A:max => Matrix A A ℂ
local infixr:26 " ⟶ₘ " => fun A B => Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ
local notation "Mat " A:max B:max => Matrix A B ℂ

/-! ### Diagonal Functional Calculus and Spectral Helpers -/
private lemma cfc_diagonal_ofReal {S : Type*} [Fintype S] [DecidableEq S] (f : ℝ → ℝ) (d : S → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : ℂ)) = Matrix.diagonal fun i ↦ (f (d i) : ℂ) := by
  let D : EndMat S := Matrix.diagonal fun i ↦ (d i : ℂ)
  have hD : D.IsHermitian := by ext i j; by_cases h : i = j <;> simp [D, h, eq_comm]
  ext r i; let E : Mat S Unit := Matrix.of fun s _ ↦ if s = i then 1 else 0
  let B : EndMat Unit := algebraMap ℝ (EndMat Unit) (d i)
  have hB : B.IsHermitian := by
    ext ⟨⟩ ⟨⟩; simp [B, Algebra.algebraMap_eq_smul_one, Complex.real_smul]
  have hinter : D * E = E * B := by
    ext s ⟨⟩; simp only [D, E, B, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, Complex.real_smul, mul_one]
    rw [Finset.sum_eq_single s (fun k _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases hs : s = i <;> simp [hs]
  have hcfc := congrArg (fun M ↦ M r ()) (hD.cfc_mul_eq_mul_cfc hB hinter f)
  rw [cfc_algebraMap] at hcfc; simp only [E, Matrix.mul_apply, Matrix.of_apply, Fintype.univ_punit,
    Finset.sum_singleton, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Complex.real_smul, mul_one] at hcfc
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)] at hcfc
  by_cases hri : r = i <;> simpa [D, hri] using hcfc
private lemma eigUnitary_conj_mul {S : Type*} [Fintype S] [DecidableEq S] {A : EndMat S}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : EndMat S)ᴴ * (hA.eigenvectorUnitary : EndMat S) = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
private lemma eigUnitary_mul_conj {S : Type*} [Fintype S] [DecidableEq S] {A : EndMat S}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : EndMat S) * (hA.eigenvectorUnitary : EndMat S)ᴴ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
private lemma conj_eigUnitary_eq_diagonal {S : Type*} [Fintype S] [DecidableEq S] {A : EndMat S}
    (hA : A.IsHermitian) : (hA.eigenvectorUnitary : EndMat S)ᴴ * A *
      (hA.eigenvectorUnitary : EndMat S) = Matrix.diagonal fun j ↦ (hA.eigenvalues j : ℂ) := by
  ext i j; simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_apply] using congrArg (fun M ↦ M i j) hA.conjStarAlgAut_star_eigenvectorUnitary
private lemma dominatesSupport_conj_iff {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]
    {W : Mat T S} (hW : Wᴴ * W = 1) {σ ρ : EndMat S} :
    DominatesSupport (W * σ * Wᴴ) (W * ρ * Wᴴ) ↔ DominatesSupport σ ρ := by
  simp only [dominatesSupport_iff]
  have hzero (M : EndMat S) (v : T → ℂ) :
      (W * M * Wᴴ).mulVec v = 0 ↔ M.mulVec (Wᴴ.mulVec v) = 0 :=
    ⟨fun hv ↦ by
      calc M.mulVec (Wᴴ.mulVec v)
          = ((Wᴴ * W) * M).mulVec (Wᴴ.mulVec v) := by rw [hW, Matrix.one_mul]
        _ = Wᴴ.mulVec ((W * M * Wᴴ).mulVec v) := by simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero],
     fun hv ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
  refine ⟨fun h u hu ↦ ?_, fun h v hv ↦ (hzero ρ v).mpr (h _ ((hzero σ v).mp hv))⟩
  have hWu : Wᴴ.mulVec (W.mulVec u) = u := by rw [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have h2 := (hzero ρ (W.mulVec u)).mp (h _ ((hzero σ (W.mulVec u)).mpr (by rw [hWu, hu])))
  rwa [hWu] at h2
private lemma dominatesSupport_diagonal_eigUnitary {S : Type*} [Fintype S] [DecidableEq S]
    {σ ρ : EndMat S} (hσ : σ.IsHermitian) (hdom : DominatesSupport σ ρ) :
    DominatesSupport (Matrix.diagonal fun j ↦ (hσ.eigenvalues j : ℂ))
      ((hσ.eigenvectorUnitary : EndMat S)ᴴ * ρ * (hσ.eigenvectorUnitary : EndMat S)) := by
  have hW : ((hσ.eigenvectorUnitary : EndMat S)ᴴ)ᴴ * (hσ.eigenvectorUnitary : EndMat S)ᴴ = 1 := by
    simpa using eigUnitary_mul_conj hσ
  have h := (dominatesSupport_conj_iff hW).mpr hdom
  rwa [Matrix.conjTranspose_conjTranspose, conj_eigUnitary_eq_diagonal hσ] at h
private lemma sum_diag_conj_eigUnitary {S : Type*} [Fintype S] [DecidableEq S]
    {σ ρ : EndMat S} (hσ : σ.IsHermitian) (hρ : ρ.IsDensityMatrix) : ∑ j : S,
      ((hσ.eigenvectorUnitary : EndMat S)ᴴ * ρ * (hσ.eigenvectorUnitary : EndMat S)) j j = 1 := by
  have hW : ((hσ.eigenvectorUnitary : EndMat S)ᴴ)ᴴ * (hσ.eigenvectorUnitary : EndMat S)ᴴ = 1 := by
    simpa using eigUnitary_mul_conj hσ
  have h := Matrix.trace_conj_of_conjTranspose_mul_self hW ρ
  rwa [Matrix.conjTranspose_conjTranspose, hρ.trace] at h
private lemma diag_eq_zero_of_dominatesSupport_diagonal {S : Type*} [Fintype S] [DecidableEq S]
    {d : S → ℝ} {R : EndMat S} (hdom : DominatesSupport (Matrix.diagonal fun j ↦ (d j : ℂ)) R)
    {j : S} (hj : d j = 0) : R j j = 0 := by
  have hmul : (Matrix.diagonal fun k ↦ (d k : ℂ)).mulVec (Pi.single j 1) = 0 := by
    ext k; by_cases hk : k = j <;> simp [Matrix.mulVec_diagonal, hk, hj]
  simpa [Matrix.mulVec_single_one] using congrFun (dominatesSupport_iff.mp hdom _ hmul) j
private lemma trace_mul_cfc_of_conj_eq_diagonal {S : Type*} [Fintype S] [DecidableEq S]
    {U Y : EndMat S} (hU_r : U * Uᴴ = 1) {d : S → ℝ}
    (hY : Uᴴ * Y * U = Matrix.diagonal fun j ↦ (d j : ℂ)) (X : EndMat S)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    (X * cfc f Y).trace = ∑ j : S, (Uᴴ * X * U) j j * (f (d j) : ℂ) := by
  have hW : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU_r
  have htr := Matrix.trace_conj_of_conjTranspose_mul_self hW (X * cfc f Y)
  have hcfc := Matrix.cfc_conj_of_conjTranspose_mul_self hW hf0 Y
  simp only [Matrix.conjTranspose_conjTranspose] at htr hcfc; rw [hY, cfc_diagonal_ofReal] at hcfc
  have hmul : Uᴴ * (X * cfc f Y) * U = (Uᴴ * X * U) * (Uᴴ * cfc f Y * U) := by
    calc Uᴴ * (X * cfc f Y) * U = Uᴴ * X * (U * Uᴴ) * cfc f Y * U := by
          rw [hU_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * X * U) * (Uᴴ * cfc f Y * U) := by simp only [Matrix.mul_assoc]
  rw [← htr, hmul, ← hcfc, Matrix.trace]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply, Matrix.mul_diagonal]

/-! ### Base-2 Umegaki Relative Entropy, Isometric Invariance, and Kronecker Additivity -/
/-- Base-`2` Umegaki relative entropy $D(\rho \| \sigma) = (\ln 2)^{-1} \mathrm{Tr}[\rho(\ln \rho
- \ln \sigma)]$. -/
def umegakiRelativeEntropyVal {S : Type*} [Fintype S] [DecidableEq S] (ρ σ : EndMat S) : ℝ :=
  (Real.log 2)⁻¹ * (Matrix.relativeEntropy ρ σ).toReal
theorem umegakiRelativeEntropyVal_def {S : Type*} [Fintype S] [DecidableEq S] (ρ σ : EndMat S) :
    umegakiRelativeEntropyVal ρ σ = (Real.log 2)⁻¹ * (Matrix.relativeEntropy ρ σ).toReal := by rfl
@[simp, grind =] theorem umegakiRelativeEntropyVal_apply {S : Type*} [Fintype S] [DecidableEq S]
    (ρ σ : EndMat S) :
    umegakiRelativeEntropyVal ρ σ = (Real.log 2)⁻¹ * (Matrix.relativeEntropy ρ σ).toReal := by rfl
/-- Isometric invariance of `Matrix.relativeEntropy` when $W^{\mathsf{H}} W = I$. -/
theorem relativeEntropy_conj_of_conjTranspose_mul_self {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {W : Mat T S} (hW : Wᴴ * W = 1) (ρ σ : EndMat S) :
    Matrix.relativeEntropy (W * ρ * Wᴴ) (W * σ * Wᴴ) = Matrix.relativeEntropy ρ σ := by
  have hker_iff : (LinearMap.ker (W * σ * Wᴴ).mulVecLin ≤ LinearMap.ker (W * ρ * Wᴴ).mulVecLin) ↔
      (LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) := by
    rw [← dominatesSupport_iff_ker_mulVecLin_le, ← dominatesSupport_iff_ker_mulVecLin_le]
    exact dominatesSupport_conj_iff hW
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [Matrix.relativeEntropy_of_ker_le (hker_iff.mpr hker), Matrix.relativeEntropy_of_ker_le hker,
      Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero,
      Matrix.cfc_conj_of_conjTranspose_mul_self hW Real.log_zero,
      show W * cfc Real.log ρ * Wᴴ - W * cfc Real.log σ * Wᴴ =
        W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ by rw [Matrix.mul_sub, Matrix.sub_mul],
      show W * ρ * Wᴴ * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ) =
        W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ by
        calc W * ρ * Wᴴ * (W * (cfc Real.log ρ - cfc Real.log σ) * Wᴴ)
            = W * (ρ * (Wᴴ * W) * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by
                simp only [Matrix.mul_assoc]
          _ = W * (ρ * (cfc Real.log ρ - cfc Real.log σ)) * Wᴴ := by rw [hW, Matrix.mul_one],
      Matrix.trace_conj_of_conjTranspose_mul_self hW]
  · rw [Matrix.relativeEntropy_of_not_ker_le (mt hker_iff.mp hker),
      Matrix.relativeEntropy_of_not_ker_le hker]
/-- Kronecker tensor additivity of von Neumann entropy on density matrices. -/
theorem vonNeumannEntropy_kronecker_of_isDensityMatrix {S₁ S₂ : Type*} [Fintype S₁]
    [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] {ρ₁ : EndMat S₁} {ρ₂ : EndMat S₂}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix) :
    (ρ₁ ⊗ₖ ρ₂).vonNeumannEntropy = ρ₁.vonNeumannEntropy + ρ₂.vonNeumannEntropy := by
  let U₁ : EndMat S₁ := (hρ₁.isHermitian.eigenvectorUnitary : EndMat S₁)
  let U₂ : EndMat S₂ := (hρ₂.isHermitian.eigenvectorUnitary : EndMat S₂)
  let ev₁ := hρ₁.isHermitian.eigenvalues; let ev₂ := hρ₂.isHermitian.eigenvalues
  have hW : ((U₁ᴴ ⊗ₖ U₂ᴴ) : EndMat (S₁ × S₂))ᴴ * (U₁ᴴ ⊗ₖ U₂ᴴ) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul,
      eigUnitary_mul_conj hρ₁.isHermitian, eigUnitary_mul_conj hρ₂.isHermitian,
      Matrix.one_kronecker_one]
  have hdiag : (U₁ᴴ ⊗ₖ U₂ᴴ) * (ρ₁ ⊗ₖ ρ₂) * (U₁ᴴ ⊗ₖ U₂ᴴ)ᴴ =
      Matrix.diagonal fun p : S₁ × S₂ ↦ ((ev₁ p.1 * ev₂ p.2 : ℝ) : ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      conj_eigUnitary_eq_diagonal hρ₁.isHermitian, conj_eigUnitary_eq_diagonal hρ₂.isHermitian]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [ev₁, ev₂, Prod.ext_iff, ha, hb]
  have hsum₁ : ∑ a : S₁, ev₁ a = 1 := by
    simpa [ev₁, hρ₁.trace] using congrArg RCLike.re hρ₁.isHermitian.trace_eq_sum_eigenvalues.symm
  have hsum₂ : ∑ b : S₂, ev₂ b = 1 := by
    simpa [ev₂, hρ₂.trace] using congrArg RCLike.re hρ₂.isHermitian.trace_eq_sum_eigenvalues.symm
  rw [← Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW (ρ₁ ⊗ₖ ρ₂), hdiag,
    Matrix.vonNeumannEntropy_def, cfc_diagonal_ofReal, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp only [map_sum, RCLike.re_to_complex, Complex.ofReal_re, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum₁, hsum₂, hρ₁.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    hρ₂.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]; dsimp only [ev₁, ev₂]; ring
/-- Kronecker tensor additivity of `umegakiRelativeEntropyVal` under support dominance. -/
theorem umegakiRelativeEntropyVal_add_kronecker {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂] {ρ₁ σ₁ : EndMat S₁} {ρ₂ σ₂ : EndMat S₂}
    (hρ₁ : ρ₁.IsDensityMatrix) (hρ₂ : ρ₂.IsDensityMatrix) (hσ₁ : σ₁.PosSemidef)
    (hσ₂ : σ₂.PosSemidef) (hdom₁ : DominatesSupport σ₁ ρ₁) (hdom₂ : DominatesSupport σ₂ ρ₂) :
    umegakiRelativeEntropyVal (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) =
      umegakiRelativeEntropyVal ρ₁ σ₁ + umegakiRelativeEntropyVal ρ₂ σ₂ := by
  let U₁ : EndMat S₁ := (hσ₁.isHermitian.eigenvectorUnitary : EndMat S₁)
  let U₂ : EndMat S₂ := (hσ₂.isHermitian.eigenvectorUnitary : EndMat S₂)
  let μ₁ := hσ₁.isHermitian.eigenvalues; let μ₂ := hσ₂.isHermitian.eigenvalues
  let R₁ : EndMat S₁ := U₁ᴴ * ρ₁ * U₁; let R₂ : EndMat S₂ := U₂ᴴ * ρ₂ * U₂
  have hU₁_r : U₁ * U₁ᴴ = 1 := eigUnitary_mul_conj hσ₁.isHermitian
  have hU₂_r : U₂ * U₂ᴴ = 1 := eigUnitary_mul_conj hσ₂.isHermitian
  have hU₁₂_r : (U₁ ⊗ₖ U₂) * (U₁ ⊗ₖ U₂)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU₁_r, hU₂_r,
      Matrix.one_kronecker_one]
  have hdomR₁ : DominatesSupport (Matrix.diagonal fun a ↦ (μ₁ a : ℂ)) R₁ :=
    dominatesSupport_diagonal_eigUnitary hσ₁.isHermitian hdom₁
  have hdomR₂ : DominatesSupport (Matrix.diagonal fun b ↦ (μ₂ b : ℂ)) R₂ :=
    dominatesSupport_diagonal_eigUnitary hσ₂.isHermitian hdom₂
  have htrR₁ : ∑ a : S₁, R₁ a a = 1 := sum_diag_conj_eigUnitary hσ₁.isHermitian hρ₁
  have htrR₂ : ∑ b : S₂, R₂ b b = 1 := sum_diag_conj_eigUnitary hσ₂.isHermitian hρ₂
  have hdiagσ : (U₁ ⊗ₖ U₂)ᴴ * (σ₁ ⊗ₖ σ₂) * (U₁ ⊗ₖ U₂) =
      Matrix.diagonal fun p : S₁ × S₂ ↦ ((μ₁ p.1 * μ₂ p.2 : ℝ) : ℂ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      conj_eigUnitary_eq_diagonal hσ₁.isHermitian, conj_eigUnitary_eq_diagonal hσ₂.isHermitian]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [μ₁, μ₂, Prod.ext_iff, ha, hb]
  have hlog₁₂ : ((ρ₁ ⊗ₖ ρ₂) * cfc Real.log (σ₁ ⊗ₖ σ₂)).trace =
      (ρ₁ * cfc Real.log σ₁).trace + (ρ₂ * cfc Real.log σ₂).trace := by
    rw [trace_mul_cfc_of_conj_eq_diagonal hU₁₂_r hdiagσ (ρ₁ ⊗ₖ ρ₂) Real.log_zero,
      trace_mul_cfc_of_conj_eq_diagonal hU₁_r (conj_eigUnitary_eq_diagonal hσ₁.isHermitian)
        ρ₁ Real.log_zero, trace_mul_cfc_of_conj_eq_diagonal hU₂_r
        (conj_eigUnitary_eq_diagonal hσ₂.isHermitian) ρ₂ Real.log_zero, Fintype.sum_prod_type]
    have hR₁₂ (a : S₁) (b : S₂) :
        ((U₁ ⊗ₖ U₂)ᴴ * (ρ₁ ⊗ₖ ρ₂) * (U₁ ⊗ₖ U₂)) (a, b) (a, b) * (Real.log (μ₁ a * μ₂ b) : ℂ) =
          R₁ a a * (Real.log (μ₁ a) : ℂ) * R₂ b b + R₁ a a * (R₂ b b * (Real.log (μ₂ b) : ℂ)) := by
      rw [show ((U₁ ⊗ₖ U₂)ᴴ * (ρ₁ ⊗ₖ ρ₂) * (U₁ ⊗ₖ U₂)) (a, b) (a, b) = R₁ a a * R₂ b b by
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        rfl]
      by_cases ha : μ₁ a = 0
      · rw [diag_eq_zero_of_dominatesSupport_diagonal hdomR₁ ha]; simp
      · by_cases hb : μ₂ b = 0
        · rw [diag_eq_zero_of_dominatesSupport_diagonal hdomR₂ hb]; simp
        · rw [Real.log_mul ha hb, Complex.ofReal_add]; ring
    simp only [hR₁₂, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, htrR₁, htrR₂,
      mul_one, one_mul]; rfl
  simp only [umegakiRelativeEntropyVal_apply]
  rw [(isDensityMatrix_kronecker hρ₁ hρ₂).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp (hdom₁.kronecker hdom₂)),
    hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp hdom₁),
    hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp hdom₂),
    EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe,
    vonNeumannEntropy_kronecker_of_isDensityMatrix hρ₁ hρ₂, hlog₁₂, map_add]; ring
/-! ### Weyl Twirling and Full CPTP Lindblad–Uhlmann Data Processing Inequality -/
private lemma posDef_partialTraceLeft {E S' : Type*} [Fintype E] [Nonempty E] [Finite S']
    {X : EndMat (E × S')} (hX : X.PosDef) : X.partialTraceLeft.PosDef := by
  classical
  have _ := Fintype.ofFinite S'; have hX_dot := (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    simpa [Matrix.IsHermitian, Matrix.partialTraceLeft_conjTranspose] using
      congrArg Matrix.partialTraceLeft hX.isHermitian.eq, fun v hv ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hv
  let w : E → (E × S') → ℂ := fun e p ↦ if p.1 = e then v p.2 else 0
  have hw_ne (e : E) : w e ≠ 0 := fun hc ↦ hs₀ (by simpa [w] using congrFun hc (e, s₀))
  have hexpand : star v ⬝ᵥ (X.partialTraceLeft.mulVec v) =
      ∑ e : E, star (w e) ⬝ᵥ (X.mulVec (w e)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.partialTraceLeft_apply, Fintype.sum_prod_type,
      w, Pi.star_apply]
    have hterm (e : E) : ∑ e₁ : E, ∑ s₁ : S', (star (if e₁ = e then v s₁ else 0)) *
          ∑ e₂ : E, ∑ s₂ : S', X (e₁, s₁) (e₂, s₂) * (if e₂ = e then v s₂ else 0) =
        ∑ s₁ : S', star (v s₁) * ∑ s₂ : S', X (e, s₁) (e, s₂) * v s₂ := by
      rw [Finset.sum_eq_single e (fun e₁ _ he₁ ↦ by simp [he₁]) (by simp)]; simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun s₁ _ ↦ congrArg (star (v s₁) * ·) ?_
      rw [Finset.sum_eq_single e (fun e₂ _ he₂ ↦ by simp [he₂]) (by simp)]; simp
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  rw [hexpand]; exact Finset.sum_pos (fun e _ ↦ hX_dot (hw_ne e)) Finset.univ_nonempty
private lemma re_relEnt_maxMixedState_kronecker_posDef {E S' : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] [Fintype S'] [DecidableEq S'] {A B : EndMat S'} (hA : A.PosDef) (hB : B.PosDef) :
    RCLike.re ((maxMixedState E ⊗ₖ A) *
      (cfc Real.log (maxMixedState E ⊗ₖ A) - cfc Real.log (maxMixedState E ⊗ₖ B))).trace =
      RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace := by
  have hu : (maxMixedState E).PosDef :=
    maxMixedState_eq_real_smul E ▸ Matrix.posDef_inv_card_smul_one
  rw [hu.cfc_log_kronecker hA, hu.cfc_log_kronecker hB, add_sub_add_left_eq_sub,
    show (1 : EndMat E) ⊗ₖ cfc Real.log A - (1 : EndMat E) ⊗ₖ cfc Real.log B =
      (1 : EndMat E) ⊗ₖ (cfc Real.log A - cfc Real.log B) by ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub],
    ← Matrix.mul_kronecker_mul, Matrix.mul_one (maxMixedState E),
    Matrix.trace_kronecker (maxMixedState E), trace_maxMixedState, one_mul]
private lemma finset_posDef_and_re_relEnt_sum_le {ι M : Type*} [Fintype M] [DecidableEq M]
    {s : Finset ι} (hs : s.Nonempty) {A B : ι → EndMat M} (hA : ∀ i ∈ s, (A i).PosDef)
    (hB : ∀ i ∈ s, (B i).PosDef) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) (hw1 : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i • A i).PosDef ∧ (∑ i ∈ s, w i • B i).PosDef ∧
      RCLike.re ((∑ i ∈ s, w i • A i) *
        (cfc Real.log (∑ i ∈ s, w i • A i) - cfc Real.log (∑ i ∈ s, w i • B i))).trace ≤
        ∑ i ∈ s, w i * RCLike.re (A i * (cfc Real.log (A i) - cfc Real.log (B i))).trace := by
  induction hs using Finset.Nonempty.cons_induction generalizing w with
  | singleton a =>
    rw [Finset.sum_singleton] at hw1 ⊢; simp [hw1, hA a (by simp), hB a (by simp)]
  | cons a t hat ht ih =>
    have hwa : 0 < w a := hw a (Finset.mem_cons_self a t)
    have hwt : 0 < ∑ i ∈ t, w i := Finset.sum_pos (fun i hi ↦ hw i (Finset.mem_cons_of_mem hi)) ht
    let w' : ι → ℝ := fun i ↦ w i / ∑ j ∈ t, w j
    have hw' (i : ι) (hi : i ∈ t) : 0 < w' i := div_pos (hw i (Finset.mem_cons_of_mem hi)) hwt
    have hw'1 : ∑ i ∈ t, w' i = 1 := by simp only [w', ← Finset.sum_div, div_self hwt.ne']
    obtain ⟨hAt, hBt, hle⟩ := ih (fun i hi ↦ hA i (Finset.mem_cons_of_mem hi))
      (fun i hi ↦ hB i (Finset.mem_cons_of_mem hi)) hw' hw'1
    have hsumM (X : ι → EndMat M) : ∑ i ∈ Finset.cons a t hat, w i • X i =
        w a • X a + (∑ j ∈ t, w j) • ∑ i ∈ t, w' i • X i := by
      rw [Finset.sum_cons, Finset.smul_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hwt.ne']
    rw [Finset.sum_cons] at hw1
    have hjc := Matrix.jointConvex_re_relativeEntropy_posDef (hA a (Finset.mem_cons_self a t)) hAt
      (hB a (Finset.mem_cons_self a t)) hBt hwa.le hwt.le hw1
    rw [hsumM A, hsumM B, Finset.sum_cons]
    refine ⟨((hA a (Finset.mem_cons_self a t)).smul hwa).add (hAt.smul hwt),
      ((hB a (Finset.mem_cons_self a t)).smul hwa).add (hBt.smul hwt), hjc.trans ?_⟩
    have hsumR : (∑ j ∈ t, w j) * ∑ i ∈ t,
          w' i * RCLike.re (A i * (cfc Real.log (A i) - cfc Real.log (B i))).trace =
        ∑ i ∈ t, w i * RCLike.re (A i * (cfc Real.log (A i) - cfc Real.log (B i))).trace := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [w']; rw [← mul_assoc, mul_div_cancel₀ _ hwt.ne']
    linarith [mul_le_mul_of_nonneg_left hle hwt.le]
/-- Partial-trace monotonicity of `Matrix.relativeEntropy` on positive definite matrices. -/
theorem relativeEntropy_partialTraceLeft_le_of_posDef {E S' : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] [Fintype S'] [DecidableEq S'] {ρ σ : EndMat (E × S')}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    Matrix.relativeEntropy ρ.partialTraceLeft σ.partialTraceLeft ≤ Matrix.relativeEntropy ρ σ := by
  let d := Fintype.card E; have _ : NeZero d := ⟨Fintype.card_ne_zero⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  let e : E ≃ Fin d := Fintype.equivFin E
  let W : Fin d × Fin d → EndMat (E × S') :=
    fun p ↦ (weylUnitary p.1 p.2).submatrix e e ⊗ₖ (1 : EndMat S')
  have hW_iso (p : Fin d × Fin d) : (W p)ᴴ * W p = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, weylUnitary_conjTranspose_mul_self, Matrix.submatrix_one_equiv,
      Matrix.one_kronecker_one]
  have hW_unit (p : Fin d × Fin d) : W p * (W p)ᴴ = 1 := by
    dsimp only [W]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, weylUnitary_mul_conjTranspose_self, Matrix.submatrix_one_equiv,
      Matrix.one_kronecker_one]
  have hW_posDef {X : EndMat (E × S')} (hX : X.PosDef) (p : Fin d × Fin d) :
      (W p * X * (W p)ᴴ).PosDef := by
    refine Matrix.posDef_iff_posSemidef_and_mulVec_injective.mpr
      ⟨hX.posSemidef.mul_mul_conjTranspose_same (W p), fun u v huv ↦ ?_⟩
    have hact (z : E × S' → ℂ) :
        (W p)ᴴ.mulVec ((W p * X * (W p)ᴴ).mulVec z) = X.mulVec ((W p)ᴴ.mulVec z) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc (W p)ᴴ (W p * X),
        ← Matrix.mul_assoc (W p)ᴴ (W p) X, hW_iso p, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    have hWu := hX.mulVec_injective ((hact u).symm.trans ((congrArg _ huv).trans (hact v)))
    calc u = (W p * (W p)ᴴ).mulVec u := by rw [hW_unit p, Matrix.one_mulVec]
      _ = v := by rw [← Matrix.mulVec_mulVec, hWu, Matrix.mulVec_mulVec, hW_unit p,
                    Matrix.one_mulVec]
  have htwirl (X : EndMat (E × S')) :
      ∑ p : Fin d × Fin d, ((d : ℝ)⁻¹ ^ 2) • (W p * X * (W p)ᴴ) =
        maxMixedState E ⊗ₖ X.partialTraceLeft := by
    ext ⟨i₁, s₁⟩ ⟨i₂, s₂⟩
    let M : EndMat (Fin d) := Matrix.of fun a₁ a₂ ↦ X (e.symm a₁, s₁) (e.symm a₂, s₂)
    have hMtr : M.trace = X.partialTraceLeft s₁ s₂ := by
      simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Matrix.partialTraceLeft_apply]
      exact Equiv.sum_comp e.symm fun a ↦ X (a, s₁) (a, s₂)
    have hentry (p : Fin d × Fin d) : (W p * X * (W p)ᴴ) (i₁, s₁) (i₂, s₂) =
        (weylUnitary p.1 p.2 * M * (weylUnitary p.1 p.2)ᴴ) (e i₁) (e i₂) := by
      simp only [W, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_submatrix, Matrix.kroneckerMap_apply,
        Matrix.submatrix_apply, Matrix.one_apply, ite_mul, mul_ite, mul_one, zero_mul,
        mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Equiv.sum_comp e.symm (fun a₂ : E ↦
        (∑ a₁ : E, weylUnitary p.1 p.2 (e i₁) (e a₁) * X (a₁, s₁) (a₂, s₂)) *
          (weylUnitary p.1 p.2)ᴴ (e a₂) (e i₂))]
      simp only [Equiv.apply_symm_apply]; refine Finset.sum_congr rfl fun b₂ _ ↦ congrArg (· * _) ?_
      rw [← Equiv.sum_comp e.symm (fun a₁ : E ↦
        weylUnitary p.1 p.2 (e i₁) (e a₁) * X (a₁, s₁) (e.symm b₂, s₂))]; simp [M]
    have hsum_weyl := congrArg (fun N ↦ N (e i₁) (e i₂)) (sum_weylUnitary_conj M)
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hMtr]
      at hsum_weyl
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, hentry, ← Finset.mul_sum,
      Fintype.sum_prod_type, hsum_weyl, maxMixedState_apply, Matrix.kroneckerMap_apply]
    have hd_c : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    by_cases hi : i₁ = i₂
    · subst hi; simp only [↓reduceIte, mul_one, d]; push_cast; field_simp [hd_c]
    · simp [hi, e.injective.ne hi]
  have hw_pos : 0 < (d : ℝ)⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hd_pos)
  have hw_sum : ∑ _p : Fin d × Fin d, (d : ℝ)⁻¹ ^ 2 = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]; field_simp [hd_pos.ne']
  have hjensen := (finset_posDef_and_re_relEnt_sum_le Finset.univ_nonempty
    (fun p _ ↦ hW_posDef hρ p) (fun p _ ↦ hW_posDef hσ p) (fun _ _ ↦ hw_pos) hw_sum).2.2
  rw [htwirl ρ, htwirl σ, re_relEnt_maxMixedState_kronecker_posDef (posDef_partialTraceLeft hρ)
    (posDef_partialTraceLeft hσ)] at hjensen
  have hrhs_term (p : Fin d × Fin d) : RCLike.re ((W p * ρ * (W p)ᴴ) *
      (cfc Real.log (W p * ρ * (W p)ᴴ) - cfc Real.log (W p * σ * (W p)ᴴ))).trace =
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    have heq := relativeEntropy_conj_of_conjTranspose_mul_self (hW_iso p) ρ σ
    rw [Matrix.relativeEntropy_of_posDef (hW_posDef hσ p), Matrix.relativeEntropy_of_posDef hσ]
      at heq; exact EReal.coe_eq_coe_iff.mp heq
  simp only [hrhs_term, ← Finset.sum_mul, hw_sum, one_mul] at hjensen
  rw [Matrix.relativeEntropy_of_posDef (posDef_partialTraceLeft hσ),
    Matrix.relativeEntropy_of_posDef hσ]; exact EReal.coe_le_coe_iff.mpr hjensen
private lemma posDef_add_smul_one {S : Type*} [Finite S] [DecidableEq S] {X : EndMat S}
    (hX : X.PosSemidef) {a : ℝ} (ha : 0 < a) : (X + a • (1 : EndMat S)).PosDef := by
  have _ := Fintype.ofFinite S; have h1 : (a • (1 : EndMat S)).PosDef := Matrix.PosDef.one.smul ha
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hX.isHermitian.add h1.isHermitian, fun v hv ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hX.dotProduct_mulVec_nonneg v)
    ((Matrix.posDef_iff_dotProduct_mulVec.mp h1).2 hv)
private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} {f : ι → α → ℝ} {g : ι → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
private lemma tendsto_re_relEnt_add_smul_one {S : Type*} [Fintype S] [DecidableEq S]
    {ρ σ : EndMat S} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hdom : DominatesSupport σ ρ) :
    Filter.Tendsto (fun a : ℝ ↦ RCLike.re ((ρ + a • (1 : EndMat S)) *
      (cfc Real.log (ρ + a • (1 : EndMat S)) - cfc Real.log (σ + a • (1 : EndMat S)))).trace)
      (𝓝 (0 : ℝ)) (𝓝 (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace)) := by
  let Uρ : EndMat S := (hρ.isHermitian.eigenvectorUnitary : EndMat S)
  let Uσ : EndMat S := (hσ.isHermitian.eigenvectorUnitary : EndMat S)
  let ev := hρ.isHermitian.eigenvalues; let μ := hσ.isHermitian.eigenvalues
  let M : EndMat S := Uσᴴ * ρ * Uσ
  have hUρ_r : Uρ * Uρᴴ = 1 := eigUnitary_mul_conj hρ.isHermitian
  have hUσ_r : Uσ * Uσᴴ = 1 := eigUnitary_mul_conj hσ.isHermitian
  have hdomM : DominatesSupport (Matrix.diagonal fun j ↦ (μ j : ℂ)) M :=
    dominatesSupport_diagonal_eigUnitary hσ.isHermitian hdom
  have hconj_shift {X : EndMat S} (hX : X.IsHermitian) (a : ℝ) :
      (hX.eigenvectorUnitary : EndMat S)ᴴ * (X + a • (1 : EndMat S)) *
        (hX.eigenvectorUnitary : EndMat S) =
        Matrix.diagonal fun j ↦ ((hX.eigenvalues j + a : ℝ) : ℂ) := by
    rw [Matrix.mul_add, Matrix.add_mul, conj_eigUnitary_eq_diagonal hX, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, eigUnitary_conj_mul hX]
    ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul]
  have heq (a : ℝ) : RCLike.re ((ρ + a • (1 : EndMat S)) *
      (cfc Real.log (ρ + a • (1 : EndMat S)) - cfc Real.log (σ + a • (1 : EndMat S)))).trace =
      (∑ i : S, -Real.negMulLog (ev i + a)) -
        (∑ j : S, (RCLike.re (M j j) + a) * Real.log (μ j + a)) := by
    rw [mul_sub, Matrix.trace_sub, map_sub,
      trace_mul_cfc_of_conj_eq_diagonal hUρ_r (hconj_shift hρ.isHermitian a)
        (ρ + a • (1 : EndMat S)) Real.log_zero,
      trace_mul_cfc_of_conj_eq_diagonal hUσ_r (hconj_shift hσ.isHermitian a)
        (ρ + a • (1 : EndMat S)) Real.log_zero, hconj_shift hρ.isHermitian a, map_sum, map_sum]
    refine congrArg₂ Sub.sub (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp only [Matrix.diagonal_apply, ↓reduceIte, ← Complex.ofReal_mul, RCLike.re_to_complex,
        Complex.ofReal_re, ev, Real.negMulLog]; ring
    · rw [show (Uσᴴ * (ρ + a • (1 : EndMat S)) * Uσ) j j = M j j + (a : ℂ) by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          eigUnitary_conj_mul hσ.isHermitian]; simp [M, Complex.real_smul]]
      simp [μ, RCLike.re_to_complex]
  have h1 : Filter.Tendsto (fun a : ℝ ↦ ∑ i : S, -Real.negMulLog (ev i + a)) (𝓝 0)
      (𝓝 (∑ i : S, -Real.negMulLog (ev i))) :=
    tendsto_sum_finset _ fun i _ ↦ by
      have hc : Continuous fun a : ℝ ↦ -Real.negMulLog (ev i + a) :=
        (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg
      simpa only [add_zero] using hc.tendsto 0
  have h2 : Filter.Tendsto
      (fun a : ℝ ↦ ∑ j : S, (RCLike.re (M j j) + a) * Real.log (μ j + a)) (𝓝 0)
      (𝓝 (∑ j : S, RCLike.re (M j j) * Real.log (μ j))) := by
    refine tendsto_sum_finset _ fun j _ ↦ ?_
    by_cases hj : μ j = 0
    · rw [diag_eq_zero_of_dominatesSupport_diagonal hdomM hj]; simp only [hj, RCLike.zero_re,
        zero_add, zero_mul]
      have hc : Continuous fun a : ℝ ↦ a * Real.log a := by
        convert Real.continuous_negMulLog.neg using 1; ext a; simp [Real.negMulLog]
      simpa using hc.tendsto 0
    · have hcont : ContinuousAt (fun a : ℝ ↦ (RCLike.re (M j j) + a) * Real.log (μ j + a)) 0 :=
        (continuousAt_const.add continuousAt_id).mul
          ((continuousAt_const.add continuousAt_id).log (by simpa using hj))
      simpa only [add_zero] using hcont.tendsto
  have h0 := heq 0; simp only [zero_smul, add_zero] at h0; rw [funext heq, h0]; exact h1.sub h2

/-- Full CPTP Lindblad–Uhlmann data processing inequality for `Matrix.relativeEntropy`. -/
theorem relativeEntropy_map_le_of_isQuantumChannel {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] {𝒩 : S ⟶ₘ S'} (h𝒩 : IsQuantumChannel 𝒩)
    {ρ σ : EndMat S} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (𝒩 ρ) (𝒩 σ) ≤ Matrix.relativeEntropy ρ σ := by
  rcases isEmpty_or_nonempty S with hS_empty | ⟨⟨s₀⟩⟩
  · simp [Subsingleton.elim ρ 0, Subsingleton.elim σ 0]
  have hS'_ne : Nonempty S' := by
    by_contra hS'_empty; rw [not_nonempty_iff] at hS'_empty
    have htr := isTracePreserving_iff.mp h𝒩.isTracePreserving (basisState s₀)
    rw [(isDensityMatrix_basisState s₀).trace] at htr; simp [Matrix.trace] at htr
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin; swap
  · rw [Matrix.relativeEntropy_of_not_ker_le hker]; exact le_top
  have hdom : DominatesSupport σ ρ := dominatesSupport_iff_ker_mulVecLin_le.mpr hker
  have hdom_map : DominatesSupport (𝒩 σ) (𝒩 ρ) := hdom.map_cpMap h𝒩.isCPMap hσ
  obtain ⟨K, hK⟩ := (isCPMap_iff_exists_kraus 𝒩).mp h𝒩.isCPMap
  let E := S × S'; let V : Mat (E × S') S := Matrix.of fun p i ↦ K p.1 p.2 i
  have hV_iso : Vᴴ * V = 1 := by
    ext i₁ i₂; have htp := isTracePreserving_iff.mp h𝒩.isTracePreserving (Matrix.single i₂ i₁ 1)
    have hs_tr : (Matrix.single i₂ i₁ (1 : ℂ)).trace = if i₁ = i₂ then 1 else 0 := by
      by_cases hi : i₁ = i₂ <;> simp [hi, eq_comm, Matrix.trace]
    rw [hK, hs_tr] at htp; rw [Matrix.mul_apply, Matrix.one_apply, ← htp, Matrix.trace,
      Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.sum_apply, V, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁
      (fun a _ ha ↦ by simp [Matrix.mul_apply, ha.symm]) (by simp), Matrix.mul_apply,
      Finset.sum_eq_single i₂ (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp [mul_comm]
  have hV_pt (X : EndMat S) : (V * X * Vᴴ).partialTraceLeft = 𝒩 X := by
    rw [hK X]; ext j₁ j₂; simp only [Matrix.partialTraceLeft_apply, Matrix.sum_apply,
      Matrix.mul_apply, V, E, Matrix.conjTranspose_apply, Matrix.of_apply]
  obtain ⟨s'₀⟩ := hS'_ne; have _ : Nonempty E := ⟨(s₀, s'₀)⟩; let c : ℝ := Fintype.card E
  let R₀ : EndMat (E × S') := V * ρ * Vᴴ; let T₀ : EndMat (E × S') := V * σ * Vᴴ
  have hR₀_psd : R₀.PosSemidef := hρ.mul_mul_conjTranspose_same V
  have hT₀_psd : T₀.PosSemidef := hσ.mul_mul_conjTranspose_same V
  have hdom₀ : DominatesSupport T₀ R₀ := (dominatesSupport_conj_iff hV_iso).mpr hdom
  have hstep {ε : ℝ} (hε : 0 < ε) :
      RCLike.re (((𝒩 ρ) + (ε * c) • (1 : EndMat S')) *
        (cfc Real.log ((𝒩 ρ) + (ε * c) • (1 : EndMat S')) -
          cfc Real.log ((𝒩 σ) + (ε * c) • (1 : EndMat S')))).trace ≤
      RCLike.re ((R₀ + ε • (1 : EndMat (E × S'))) *
        (cfc Real.log (R₀ + ε • (1 : EndMat (E × S'))) -
          cfc Real.log (T₀ + ε • (1 : EndMat (E × S'))))).trace := by
    have hRε := posDef_add_smul_one hR₀_psd hε; have hTε := posDef_add_smul_one hT₀_psd hε
    have hpt (X : EndMat S) : (V * X * Vᴴ + ε • (1 : EndMat (E × S'))).partialTraceLeft =
        𝒩 X + (ε * c) • (1 : EndMat S') := by
      rw [Matrix.partialTraceLeft_add, hV_pt X, Matrix.partialTraceLeft_smul,
        Matrix.partialTraceLeft_one]; ext j₁ j₂; simp [c, E, Complex.real_smul, mul_assoc]
    have hmono := relativeEntropy_partialTraceLeft_le_of_posDef hRε hTε
    rw [Matrix.relativeEntropy_of_posDef (posDef_partialTraceLeft hTε),
      Matrix.relativeEntropy_of_posDef hTε, hpt ρ, hpt σ] at hmono
    exact EReal.coe_le_coe_iff.mp hmono
  have hc_mul : Continuous fun ε : ℝ ↦ ε * c := continuous_id.mul continuous_const
  have hmul0 : Filter.Tendsto (fun ε : ℝ ↦ ε * c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using (hc_mul.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlhs_tendsto :=
    (tendsto_re_relEnt_add_smul_one (h𝒩.posSemidef hρ) (h𝒩.posSemidef hσ) hdom_map).comp hmul0
  have hlim := le_of_tendsto_of_tendsto hlhs_tendsto
    ((tendsto_re_relEnt_add_smul_one hR₀_psd hT₀_psd hdom₀).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hε ↦ hstep hε)
  have hiso := relativeEntropy_conj_of_conjTranspose_mul_self hV_iso ρ σ
  rw [Matrix.relativeEntropy_of_ker_le (dominatesSupport_iff_ker_mulVecLin_le.mp hdom₀),
    Matrix.relativeEntropy_of_ker_le hker] at hiso; rw [EReal.coe_eq_coe_iff.mp hiso] at hlim
  rw [Matrix.relativeEntropy_of_ker_le (dominatesSupport_iff_ker_mulVecLin_le.mp hdom_map),
    Matrix.relativeEntropy_of_ker_le hker]; exact EReal.coe_le_coe_iff.mpr hlim

/-- Data processing inequality for `umegakiRelativeEntropyVal` under quantum channels. -/
theorem umegakiRelativeEntropyVal_dpi {S S' : Type*} [Fintype S] [DecidableEq S]
    [Fintype S'] [DecidableEq S'] {𝒩 : S ⟶ₘ S'} (h𝒩 : IsQuantumChannel 𝒩)
    {ρ σ : EndMat S} (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef) (hdom : DominatesSupport σ ρ) :
    umegakiRelativeEntropyVal (𝒩 ρ) (𝒩 σ) ≤ umegakiRelativeEntropyVal ρ σ := by
  have hdom' := hdom.map_cpMap h𝒩.isCPMap hσ
  have hmono := relativeEntropy_map_le_of_isQuantumChannel h𝒩 hρ.posSemidef hσ
  rw [Matrix.relativeEntropy_of_ker_le (dominatesSupport_iff_ker_mulVecLin_le.mp hdom'),
    Matrix.relativeEntropy_of_ker_le (dominatesSupport_iff_ker_mulVecLin_le.mp hdom)] at hmono
  rw [umegakiRelativeEntropyVal_apply, umegakiRelativeEntropyVal_apply,
    Matrix.relativeEntropy_of_ker_le (dominatesSupport_iff_ker_mulVecLin_le.mp hdom'),
    Matrix.relativeEntropy_of_ker_le (dominatesSupport_iff_ker_mulVecLin_le.mp hdom),
    EReal.toReal_coe, EReal.toReal_coe]
  exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hmono)
    (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

/-- Positive scalar scaling in the second argument of `umegakiRelativeEntropyVal`. -/
theorem umegakiRelativeEntropyVal_smul_right {S : Type*} [Fintype S] [DecidableEq S]
    {ρ σ : EndMat S} {t : ℝ} (ht : 0 < t) (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef)
    (hdom : DominatesSupport σ ρ) :
    umegakiRelativeEntropyVal ρ ((t : ℂ) • σ) = umegakiRelativeEntropyVal ρ σ - Real.logb 2 t := by
  let U : EndMat S := (hσ.isHermitian.eigenvectorUnitary : EndMat S)
  let μ := hσ.isHermitian.eigenvalues; let R : EndMat S := Uᴴ * ρ * U
  have hU_r : U * Uᴴ = 1 := eigUnitary_mul_conj hσ.isHermitian
  have hdomR : DominatesSupport (Matrix.diagonal fun j ↦ (μ j : ℂ)) R :=
    dominatesSupport_diagonal_eigUnitary hσ.isHermitian hdom
  have htrR : ∑ j : S, R j j = 1 := sum_diag_conj_eigUnitary hσ.isHermitian hρ
  have hconj_t : Uᴴ * ((t : ℂ) • σ) * U = Matrix.diagonal fun j ↦ ((t * μ j : ℝ) : ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, conj_eigUnitary_eq_diagonal hσ.isHermitian]
    ext i j; by_cases h : i = j <;> simp [μ, h]
  have hlog_t : (ρ * cfc Real.log ((t : ℂ) • σ)).trace =
      (Real.log t : ℂ) + (ρ * cfc Real.log σ).trace := by
    rw [trace_mul_cfc_of_conj_eq_diagonal hU_r hconj_t ρ Real.log_zero,
      trace_mul_cfc_of_conj_eq_diagonal hU_r (conj_eigUnitary_eq_diagonal hσ.isHermitian)
        ρ Real.log_zero]
    have hterm (j : S) : R j j * (Real.log (t * μ j) : ℂ) =
        R j j * (Real.log t : ℂ) + R j j * (Real.log (μ j) : ℂ) := by
      by_cases hj : μ j = 0
      · rw [diag_eq_zero_of_dominatesSupport_diagonal hdomR hj]; simp
      · rw [Real.log_mul ht.ne' hj, Complex.ofReal_add, mul_add]
    change ∑ j : S, R j j * (Real.log (t * μ j) : ℂ) =
      (Real.log t : ℂ) + ∑ j : S, R j j * (Real.log (μ j) : ℂ)
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, htrR, one_mul]
  simp only [umegakiRelativeEntropyVal_apply]
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp
        (hdom.smul_left (Complex.ofReal_ne_zero.mpr ht.ne'))),
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp hdom),
    EReal.toReal_coe, EReal.toReal_coe, hlog_t, map_add, RCLike.re_to_complex,
    Complex.ofReal_re, Real.logb]; ring
/-- Orthogonal support-projection invariance of `umegakiRelativeEntropyVal` when $P\rho P = \rho$
and $P\sigma = \sigma P$. -/
theorem umegakiRelativeEntropyVal_block_orthog {S : Type*} [Fintype S] [DecidableEq S]
    {ρ σ P : EndMat S} (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef) (hdom : DominatesSupport σ ρ)
    (hP_herm : P.IsHermitian) (hP_idem : P * P = P) (hPρP : P * ρ * P = ρ) (hPσ : P * σ = σ * P) :
    umegakiRelativeEntropyVal ρ σ = umegakiRelativeEntropyVal ρ (P * σ * P) := by
  have hPρ : P * ρ = ρ := by
    calc P * ρ = (P * P) * ρ * P := by (conv_lhs => rw [← hPρP]); simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hP_idem, hPρP]
  have hρP : ρ * P = ρ := by
    calc ρ * P = P * ρ * (P * P) := by (conv_lhs => rw [← hPρP]); simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hP_idem, hPρP]
  have hPσP_eq : P * σ * P = σ * P := by rw [hPσ, Matrix.mul_assoc, hP_idem]
  have hdom_P : DominatesSupport (P * σ * P) ρ := by
    rw [dominatesSupport_iff]; intro v hv; rw [hPσP_eq, ← Matrix.mulVec_mulVec] at hv
    have hρPv := dominatesSupport_iff.mp hdom _ hv; rwa [Matrix.mulVec_mulVec, hρP] at hρPv
  have hPσP_herm : (P * σ * P).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hP_herm.eq, hσ.isHermitian.eq,
      Matrix.mul_assoc]
  have hinter : (P * σ * P) * P = P * σ := by rw [Matrix.mul_assoc, hP_idem, hPσP_eq, ← hPσ]
  have hcfc := hPσP_herm.cfc_mul_eq_mul_cfc hσ.isHermitian hinter Real.log
  have htr : (ρ * cfc Real.log (P * σ * P)).trace = (ρ * cfc Real.log σ).trace := by
    calc (ρ * cfc Real.log (P * σ * P)).trace
        = (P * (ρ * cfc Real.log (P * σ * P))).trace := by rw [← Matrix.mul_assoc, hPρ]
      _ = (ρ * (cfc Real.log (P * σ * P) * P)).trace := by
            rw [Matrix.trace_mul_comm P, Matrix.mul_assoc]
      _ = (ρ * cfc Real.log σ).trace := by rw [hcfc, ← Matrix.mul_assoc, hρP]
  rw [umegakiRelativeEntropyVal_apply, umegakiRelativeEntropyVal_apply,
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp hdom),
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp hdom_P), htr]
/-- Base-`2` Umegaki quantum relative entropy packaged as an axiomatic `QuantumRelativeEntropy`. -/
def umegakiRelativeEntropy : QuantumRelativeEntropy.{u} where
  val ρ σ := umegakiRelativeEntropyVal ρ σ
  dpi h𝒩 hρ hσ hdom := umegakiRelativeEntropyVal_dpi h𝒩 hρ hσ hdom
  add_kronecker hρ₁ hρ₂ hσ₁ hσ₂ hdom₁ hdom₂ :=
    umegakiRelativeEntropyVal_add_kronecker hρ₁ hρ₂ hσ₁ hσ₂ hdom₁ hdom₂
  smul_right ht hρ hσ hdom := umegakiRelativeEntropyVal_smul_right ht hρ hσ hdom
  block_orthog hρ hσ hdom hPh hPi hPρP hPσ :=
    umegakiRelativeEntropyVal_block_orthog hρ hσ hdom hPh hPi hPρP hPσ
@[simp, grind =] theorem umegakiRelativeEntropy_val {S : Type u} [Fintype S] [DecidableEq S]
    (ρ σ : EndMat S) : umegakiRelativeEntropy.val ρ σ = umegakiRelativeEntropyVal ρ σ := by
  rw [umegakiRelativeEntropy]
/-- The von Neumann conditional entropy $H(A|B)_\rho = \log_2 |A| - D(\rho_{AB} \| \mathbf{u}_A
\otimes \rho_B)$ as an axiomatic `QuantumConditionalEntropy`. -/
def vonNeumannConditionalEntropy : QuantumConditionalEntropy.{u} :=
  umegakiRelativeEntropy.toConditionalEntropy
theorem vonNeumannConditionalEntropy_def :
    vonNeumannConditionalEntropy.{u} = umegakiRelativeEntropy.toConditionalEntropy := by rfl
@[simp, grind =] theorem vonNeumannConditionalEntropy_val {A B : Type u} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] (ρ : EndMat (A × B)) :
    vonNeumannConditionalEntropy.val ρ = Real.logb 2 (Fintype.card A) -
      umegakiRelativeEntropyVal ρ (maxMixedState A ⊗ₖ ρ.partialTraceLeft) := by
  simp [vonNeumannConditionalEntropy]
/-- The von Neumann conditional entropy is normalized ($H(A|B)_{\mathbf{u}_2} = 1$). -/
theorem vonNeumannConditionalEntropy_isNormalized : vonNeumannConditionalEntropy.{u}.IsNormalized :=
  umegakiRelativeEntropy.toConditionalEntropy_isNormalized
/-- Entropy-difference identity $H(A|B)_\rho = (S(\rho_{AB}) - S(\rho_B)) / \ln 2$ for states. -/
theorem vonNeumannConditionalEntropy_val_eq {A B : Type u} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    vonNeumannConditionalEntropy.val ρ =
      (ρ.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy) / Real.log 2 := by
  obtain ⟨⟨a₀, _⟩⟩ := hρ.nonempty; have _ : Nonempty A := ⟨a₀⟩
  let σ₁ : EndMat (A × B) := (1 : EndMat A) ⊗ₖ ρ.partialTraceLeft
  have hσ₁_psd : σ₁.PosSemidef := Matrix.PosSemidef.one.kronecker hρ.posSemidef.partialTraceLeft
  have hdom₁ := dominatesSupport_one_kronecker_partialTraceLeft hρ.posSemidef
  have hsmul : maxMixedState A ⊗ₖ ρ.partialTraceLeft = (((Fintype.card A : ℝ)⁻¹ : ℝ) : ℂ) • σ₁ := by
    rw [maxMixedState_def, Matrix.smul_kronecker, Complex.ofReal_inv, Complex.ofReal_natCast]
  have htr : RCLike.re (ρ * cfc Real.log σ₁).trace = -ρ.partialTraceLeft.vonNeumannEntropy := by
    dsimp only [σ₁]; rw [Matrix.cfc_one_kronecker, ← Matrix.trace_partialTraceLeft,
      Matrix.partialTraceLeft_mul_one_kronecker,
      hρ.posSemidef.partialTraceLeft.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      neg_neg]
  rw [vonNeumannConditionalEntropy_val, hsmul,
    umegakiRelativeEntropyVal_smul_right (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      hρ hσ₁_psd hdom₁, Real.logb_inv, umegakiRelativeEntropyVal_apply,
    hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      (dominatesSupport_iff_ker_mulVecLin_le.mp hdom₁), EReal.toReal_coe, htr]; ring
/-! ### Purifications, Uhlmann Equivalence, Dual Conditional Entropy, and Self-Duality -/
/-- Bipartite $\varphi_{SC}$ purifies $\rho_S$ if $\varphi$ is pure and $\mathrm{Tr}_C\varphi =
\rho_S$. -/
def IsPurification {S C : Type*} [Fintype S] [Fintype C] (φ : EndMat (S × C)) (ρ : EndMat S) :
    Prop := IsPureState φ ∧ φ.partialTraceRight = ρ
theorem isPurification_def {S C : Type*} [Fintype S] [Fintype C] (φ : EndMat (S × C))
    (ρ : EndMat S) : IsPurification φ ρ = (IsPureState φ ∧ φ.partialTraceRight = ρ) := by rfl
@[simp, grind =] theorem isPurification_iff {S C : Type*} [Fintype S] [Fintype C]
    {φ : EndMat (S × C)} {ρ : EndMat S} :
    IsPurification φ ρ ↔ IsPureState φ ∧ φ.partialTraceRight = ρ := by rfl
theorem IsPurification.isPureState {S C : Type*} [Fintype S] [Fintype C] {φ : EndMat (S × C)}
    {ρ : EndMat S} (h : IsPurification φ ρ) : IsPureState φ := h.1
theorem IsPurification.partialTraceRight_eq {S C : Type*} [Fintype S] [Fintype C]
    {φ : EndMat (S × C)} {ρ : EndMat S} (h : IsPurification φ ρ) : φ.partialTraceRight = ρ := h.2
theorem IsPurification.isDensityMatrix {S C : Type*} [Fintype S] [Fintype C] {φ : EndMat (S × C)}
    {ρ : EndMat S} (h : IsPurification φ ρ) : ρ.IsDensityMatrix := by
  have hφ := isDensityMatrix_of_isPureState h.1
  exact h.2 ▸ Matrix.isDensityMatrix_iff.mpr ⟨hφ.posSemidef.partialTraceRight,
    (Matrix.trace_partialTraceRight φ).trans hφ.trace⟩
/-- Every density matrix $\rho \in \mathfrak{D}(S)$ admits a canonical purification on $S \times
S$. -/
theorem IsDensityMatrix.exists_isPurification {S : Type*} [Fintype S] {ρ : EndMat S}
    (hρ : ρ.IsDensityMatrix) : ∃ φ : EndMat (S × S), IsPurification φ ρ := by
  classical
  let hH := hρ.isHermitian; let U : EndMat S := (hH.eigenvectorUnitary : EndMat S)
  let ψ : S × S → ℂ := fun p ↦ (Real.sqrt (hH.eigenvalues p.2) : ℂ) * U p.1 p.2
  refine ⟨Matrix.vecMulVec ψ (star ψ), isPureState_iff.mpr ⟨ψ, ?_, rfl⟩, ?_⟩
  · have hcol (k : S) : ∑ s : S, ‖U s k‖ ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis k)
      rw [hH.eigenvectorBasis.orthonormal.1 k, one_pow] at hsq
      simpa [U, Matrix.IsHermitian.eigenvectorUnitary_apply] using hsq.symm
    have hterm (s k : S) : ‖ψ (s, k)‖ ^ 2 = hH.eigenvalues k * ‖U s k‖ ^ 2 := by
      simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg k)]
    rw [Fintype.sum_prod_type]; simp_rw [hterm]; rw [Finset.sum_comm,
      show (∑ x : S, ∑ y : S, hH.eigenvalues x * ‖U y x‖ ^ 2) = ∑ x : S, hH.eigenvalues x by
        simp_rw [← Finset.mul_sum, hcol, mul_one]]
    simpa [hρ.trace] using congrArg RCLike.re hH.trace_eq_sum_eigenvalues.symm
  · ext s₁ s₂; rw [hH.apply_eq_sum_eigenvalues s₁ s₂, Matrix.partialTraceRight_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : ((Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ)) =
        (hH.eigenvalues k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.posSemidef.eigenvalues_nonneg k)]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, ψ, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    calc (Real.sqrt (hH.eigenvalues k) : ℂ) * U s₁ k *
          ((Real.sqrt (hH.eigenvalues k) : ℂ) * (starRingEnd ℂ) (U s₂ k))
        = ((Real.sqrt (hH.eigenvalues k) : ℂ) * (Real.sqrt (hH.eigenvalues k) : ℂ)) *
            U s₁ k * (starRingEnd ℂ) (U s₂ k) := by ring
      _ = (hH.eigenvalues k : ℂ) * U s₁ k * (starRingEnd ℂ) (U s₂ k) := by rw [hsq]
/-- Marginal $\varphi_{AC} = \mathrm{Tr}_B(\varphi_{ABC})$ of a tripartite state. -/
def purificationMarginalAC {A B C : Type*} [Fintype B] (φ : EndMat ((A × B) × C)) :
    EndMat (A × C) := Matrix.of fun p q ↦ ∑ b : B, φ ((p.1, b), p.2) ((q.1, b), q.2)
theorem purificationMarginalAC_def {A B C : Type*} [Fintype B] (φ : EndMat ((A × B) × C)) :
    purificationMarginalAC φ =
      Matrix.of fun p q ↦ ∑ b : B, φ ((p.1, b), p.2) ((q.1, b), q.2) := by rfl
@[simp, grind =] theorem purificationMarginalAC_apply {A B C : Type*} [Fintype B]
    (φ : EndMat ((A × B) × C)) (p q : A × C) :
    purificationMarginalAC φ p q = ∑ b : B, φ ((p.1, b), p.2) ((q.1, b), q.2) := by rfl
private def permBAC (A B C : Type*) : B × (A × C) ≃ (A × B) × C :=
  ⟨fun x ↦ ((x.2.1, x.1), x.2.2), fun y ↦ (y.1.2, (y.1.1, y.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma purificationMarginalAC_eq_partialTraceLeft {A B C : Type*} [Fintype B]
    (φ : EndMat ((A × B) × C)) :
    purificationMarginalAC φ = (φ.submatrix (permBAC A B C) (permBAC A B C)).partialTraceLeft := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩; simp [permBAC]
theorem isDensityMatrix_purificationMarginalAC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {φ : EndMat ((A × B) × C)} (hφ : φ.IsDensityMatrix) :
    (purificationMarginalAC φ).IsDensityMatrix := by
  rw [purificationMarginalAC_eq_partialTraceLeft]
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨(hφ.posSemidef.submatrix (permBAC A B C)).partialTraceLeft, ?_⟩
  rw [Matrix.trace_partialTraceLeft, ← hφ.trace, Matrix.trace, Matrix.trace]
  exact Equiv.sum_comp (permBAC A B C) fun x ↦ φ x x
private lemma tensorChannel_id_left_apply {S C₁ C₂ : Type*} [Fintype S] [DecidableEq S]
    [Fintype C₁] [DecidableEq C₁] (Φ : C₁ ⟶ₘ C₂) (X : EndMat (S × C₁)) (p q : S × C₂) :
    tensorChannel (LinearMap.id : S ⟶ₘ S) Φ X p q =
      ∑ c₁ : C₁, ∑ c₂ : C₁, X (p.1, c₁) (q.1, c₂) * Φ (Matrix.single c₁ c₂ 1) p.2 q.2 := by
  rcases p with ⟨s₁, c₂⟩; rcases q with ⟨s₂, c₂'⟩
  simp only [tensorChannel_def, LinearMap.id_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s₁ (fun a₁ _ ha₁ ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha₁]) (by simp),
    Finset.sum_eq_single s₂ (fun a₂ _ ha₂ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [ha₂]) (by simp)]; simp
private lemma purificationMarginalAC_tensorChannel_id {A B C₁ C₂ : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C₁] [DecidableEq C₁]
    (Φ : C₁ ⟶ₘ C₂) (φ : EndMat ((A × B) × C₁)) :
    purificationMarginalAC (tensorChannel (LinearMap.id : (A × B) ⟶ₘ (A × B)) Φ φ) =
      tensorChannel (LinearMap.id : A ⟶ₘ A) Φ (purificationMarginalAC φ) := by
  ext ⟨a', c'⟩ ⟨a'', c''⟩
  simp only [purificationMarginalAC_apply, tensorChannel_id_left_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma exists_isometry_of_isPurification {S C₁ C₂ : Type*} [Fintype S] [DecidableEq S]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] {ρ : EndMat S}
    {φ₁ : EndMat (S × C₁)} {φ₂ : EndMat (S × C₂)} (hφ₁ : IsPurification φ₁ ρ)
    (hφ₂ : IsPurification φ₂ ρ) (hcard : Fintype.card C₁ ≤ Fintype.card C₂) :
    ∃ W : Mat C₂ C₁, Wᴴ * W = 1 ∧
      tensorChannel (LinearMap.id : S ⟶ₘ S) (isometricChannel W) φ₁ = φ₂ := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let J : Mat C₂ C₁ := Matrix.of fun c₂ c₁ ↦ if f c₁ = c₂ then 1 else 0
  have hJ : Jᴴ * J = 1 := by
    ext c₁ c₁'; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (f c₁)
      (fun c₂ _ hc₂ ↦ by simp [J, hc₂.symm]) (by simp)]
    by_cases hc : c₁ = c₁' <;> simp [J, hc, eq_comm]
  obtain ⟨ψ₁, _, hψ₁⟩ := isPureState_iff.mp hφ₁.isPureState
  obtain ⟨ψ₂, _, hψ₂⟩ := isPureState_iff.mp hφ₂.isPureState
  let M₁ : Mat C₁ S := Matrix.of fun c₁ s ↦ star (ψ₁ (s, c₁))
  let M₂ : Mat C₂ S := Matrix.of fun c₂ s ↦ star (ψ₂ (s, c₂))
  have hM₁ : M₁ᴴ * M₁ = ρ := by
    rw [← hφ₁.partialTraceRight_eq, hψ₁]; ext s₁ s₂
    simp [M₁, Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply]
  have hM₂ : M₂ᴴ * M₂ = ρ := by
    rw [← hφ₂.partialTraceRight_eq, hψ₂]; ext s₁ s₂
    simp [M₂, Matrix.mul_apply, Matrix.partialTraceRight_apply, Matrix.vecMulVec_apply]
  have hgram : (J * M₁)ᴴ * (J * M₁) = M₂ᴴ * M₂ := by
    calc (J * M₁)ᴴ * (J * M₁) = M₁ᴴ * (Jᴴ * J) * M₁ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = M₂ᴴ * M₂ := by rw [hJ, Matrix.mul_one, hM₁, hM₂]
  obtain ⟨U, hU⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp hgram
  let A : Mat C₂ C₁ := (U : EndMat C₂) * J
  have hA : Aᴴ * A = 1 := by
    have hUU : (U : EndMat C₂)ᴴ * (U : EndMat C₂) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    calc Aᴴ * A = Jᴴ * ((U : EndMat C₂)ᴴ * (U : EndMat C₂)) * J := by
          simp [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hJ]
  let W : Mat C₂ C₁ := Matrix.of fun c₂ c₁ ↦ star (A c₂ c₁)
  have hW : Wᴴ * W = 1 := by
    ext c₁ c₁'; simpa [W, Matrix.mul_apply, Matrix.one_apply, star_sum, mul_comm] using
      congrArg star (congrArg (fun N ↦ N c₁ c₁') hA)
  have hψ₂_eq (s : S) (c₂ : C₂) : ψ₂ (s, c₂) = ∑ c₁ : C₁, W c₂ c₁ * ψ₁ (s, c₁) := by
    have hent := congrArg star (congrArg (fun N ↦ N c₂ s) hU)
    rw [show ((U : EndMat C₂) * (J * M₁)) c₂ s = (A * M₁) c₂ s by
      dsimp [A]; rw [Matrix.mul_assoc]] at hent
    simpa [M₂, M₁, W, Matrix.mul_apply, star_sum] using hent
  refine ⟨W, hW, ?_⟩; rw [hψ₁, hψ₂]; ext ⟨s₁, c₂⟩ ⟨s₂, c₂'⟩
  simp only [tensorChannel_id_left_apply, isometricChannel_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, hψ₂_eq s₁ c₂, hψ₂_eq s₂ c₂', star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have hsingleW : (W * Matrix.single k₁ k₂ (1 : ℂ) * Wᴴ) c₂ c₂' = W c₂ k₁ * star (W c₂' k₂) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k₂
      (fun b _ hb ↦ by simp [Matrix.mul_apply, hb.symm]) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single k₁ (fun a _ ha ↦ by simp [ha.symm]) (by simp)]; simp
  rw [hsingleW, star_mul']; ring
private def leftInvChannel {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (V : Mat T S) (s₀ : S) : T ⟶ₘ S :=
  isometricChannel Vᴴ + traceMulSmulMap (1 - V * Vᴴ) (basisState s₀)
private lemma isQuantumChannel_leftInvChannel {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {V : Mat T S} (hV : Vᴴ * V = 1) (s₀ : S) :
    IsQuantumChannel (leftInvChannel V s₀) := by
  let Q : EndMat T := 1 - V * Vᴴ
  have hQ_psd : Q.PosSemidef := by
    have hH : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_mul]
    have hPP : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
      rw [Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ V Vᴴ, hV, Matrix.one_mul]
    have hI : Q * Q = Q := by
      simp only [Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hPP, sub_self, sub_zero]
    exact (show Q = Qᴴ * Q by rw [hH, hI]) ▸ Matrix.posSemidef_conjTranspose_mul_self Q
  have hcp₁ := isCPMap_isometricChannel Vᴴ
  have hcp₂ := isCPMap_traceMulSmulMap hQ_psd (isDensityMatrix_basisState s₀).posSemidef
  have hchoi : choiMatrix (leftInvChannel V s₀) =
      choiMatrix (isometricChannel Vᴴ) + choiMatrix (traceMulSmulMap Q (basisState s₀)) := by
    ext; simp [leftInvChannel, Q]
  refine isQuantumChannel_iff.mpr ⟨isCPMap_iff.mpr (hchoi ▸ (isCPMap_iff.mp hcp₁).add
    (isCPMap_iff.mp hcp₂)), isTracePreserving_iff.mpr fun Y ↦ ?_⟩
  simp only [leftInvChannel, LinearMap.add_apply, isometricChannel_apply,
    Matrix.conjTranspose_conjTranspose, traceMulSmulMap_apply, Matrix.trace_add,
    Matrix.trace_smul, (isDensityMatrix_basisState s₀).trace, smul_eq_mul, mul_one]
  rw [Matrix.trace_mul_comm (Vᴴ * Y) V, ← Matrix.mul_assoc, sub_mul, Matrix.one_mul,
    Matrix.trace_sub, add_sub_cancel]
private lemma leftInvChannel_comp_isometricChannel {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] {V : Mat T S} (hV : Vᴴ * V = 1) (s₀ : S) :
    (leftInvChannel V s₀).comp (isometricChannel V) = LinearMap.id := by
  ext X s₁ s₂
  have h1 : Vᴴ * (V * X * Vᴴ) * V = X := by
    calc Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  have h2 : (1 - V * Vᴴ) * (V * X * Vᴴ) = 0 := by
    rw [sub_mul, Matrix.one_mul, show V * Vᴴ * (V * X * Vᴴ) = V * (Vᴴ * V) * X * Vᴴ by
      simp only [Matrix.mul_assoc], hV, Matrix.mul_one, sub_self]
  simp [leftInvChannel, isometricChannel_apply, traceMulSmulMap_apply, h1, h2]
/-- Purification independence: $\mathbf{H}(A|C_1)_{\varphi_1} = \mathbf{H}(A|C_2)_{\varphi_2}$ for
any two purifications $\varphi_1, \varphi_2$ of $\rho_{AB}$. -/
theorem QuantumConditionalEntropy.val_purificationMarginalAC_eq (H : QuantumConditionalEntropy.{u})
    {A B C₁ C₂ : Type u} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    {ρ : EndMat (A × B)} {φ₁ : EndMat ((A × B) × C₁)} {φ₂ : EndMat ((A × B) × C₂)}
    (hφ₁ : IsPurification φ₁ ρ) (hφ₂ : IsPurification φ₂ ρ) :
    H.val (purificationMarginalAC φ₁) = H.val (purificationMarginalAC φ₂) := by
  wlog hcard : Fintype.card C₁ ≤ Fintype.card C₂ generalizing C₁ C₂ φ₁ φ₂
  · exact (this hφ₂ hφ₁ (le_of_not_ge hcard)).symm
  let _ : DecidableEq B := Classical.decEq B
  obtain ⟨⟨_, c₁₀⟩⟩ := (isDensityMatrix_of_isPureState hφ₁.isPureState).nonempty
  obtain ⟨W, hW, hmap⟩ := exists_isometry_of_isPurification hφ₁ hφ₂ hcard
  let ω₁ := purificationMarginalAC φ₁; let ω₂ := purificationMarginalAC φ₂
  have hω₁ : ω₁.IsDensityMatrix :=
    isDensityMatrix_purificationMarginalAC (isDensityMatrix_of_isPureState hφ₁.1)
  have hω₂ : ω₂.IsDensityMatrix :=
    isDensityMatrix_purificationMarginalAC (isDensityMatrix_of_isPureState hφ₂.1)
  have hmap_ac : tensorChannel (LinearMap.id : A ⟶ₘ A) (isometricChannel W) ω₁ = ω₂ := by
    dsimp only [ω₁, ω₂]; rw [← purificationMarginalAC_tensorChannel_id, hmap]
  have hmap_inv : tensorChannel (LinearMap.id : A ⟶ₘ A) (leftInvChannel W c₁₀) ω₂ = ω₁ := by
    rw [← hmap_ac, tensorChannel_comp, LinearMap.comp_id,
      leftInvChannel_comp_isometricChannel hW c₁₀, tensorChannel_id_id]
  have hle₁ : H.val ω₁ ≤ H.val ω₂ := H.mono hω₁ hω₂ (hmap_ac ▸ ConditionallyMajorizedBy.of_isCUSC
    (isCUSC_id_tensorChannel (isQuantumChannel_isometricChannel hW)) ω₁)
  have hle₂ : H.val ω₂ ≤ H.val ω₁ := H.mono hω₂ hω₁ (hmap_inv ▸ ConditionallyMajorizedBy.of_isCUSC
    (isCUSC_id_tensorChannel (isQuantumChannel_leftInvChannel hW c₁₀)) ω₂)
  exact le_antisymm hle₁ hle₂
/-- Dual conditional entropy $\mathbf{H}^{\mathrm{dual}}(A|B)_\rho = -\mathbf{H}(A|C)_\varphi$ on a
purification $\varphi_{ABC}$ of $\rho_{AB}$ (`0` outside density matrices). -/
def QuantumConditionalEntropy.dualVal (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : EndMat (A × B)) : ℝ :=
  @dite _ ρ.IsDensityMatrix (Classical.propDecidable _)
    (fun hρ ↦ -H.val (purificationMarginalAC (IsDensityMatrix.exists_isPurification hρ).choose))
    (fun _ ↦ 0)
theorem QuantumConditionalEntropy.dualVal_def (H : QuantumConditionalEntropy.{u})
    {A B : Type u} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : EndMat (A × B)) [Decidable ρ.IsDensityMatrix] :
    H.dualVal ρ = if hρ : ρ.IsDensityMatrix then
      -H.val (purificationMarginalAC (IsDensityMatrix.exists_isPurification hρ).choose)
    else 0 := by rw [QuantumConditionalEntropy.dualVal]; congr
/-- On any purification $\varphi_{ABC}$ of $\rho_{AB}$, $\mathbf{H}^{\mathrm{dual}}(A|B)_\rho =
-\mathbf{H}(A|C)_\varphi$. -/
theorem QuantumConditionalEntropy.dualVal_eq_neg_val_of_isPurification
    (H : QuantumConditionalEntropy.{u}) {A B C : Type u} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {φ : EndMat ((A × B) × C)} {ρ : EndMat (A × B)} (hφ : IsPurification φ ρ) :
    H.dualVal ρ = -H.val (purificationMarginalAC φ) := by
  classical
  rw [QuantumConditionalEntropy.dualVal_def]; split_ifs with hρ
  · rw [H.val_purificationMarginalAC_eq (IsDensityMatrix.exists_isPurification hρ).choose_spec hφ]
  · exact absurd hφ.isDensityMatrix hρ
private lemma vonNeumannEntropy_transpose_of_isHermitian {S : Type*} [Fintype S] [DecidableEq S]
    {X : EndMat S} (hX : X.IsHermitian) : Xᵀ.vonNeumannEntropy = X.vonNeumannEntropy := by
  let U : EndMat S := (hX.eigenvectorUnitary : EndMat S)
  let D : EndMat S := Matrix.diagonal fun i ↦ (hX.eigenvalues i : ℂ)
  have hU_r : U * Uᴴ = 1 := eigUnitary_mul_conj hX; have hW₁ : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa using hU_r
  have hX_eq : Uᴴ * X * U = D := conj_eigUnitary_eq_diagonal hX
  have hW₂ : (Uᴴ)ᵀᴴ * (Uᴴ)ᵀ = 1 := by
    rw [show (Uᴴ)ᵀᴴ = Uᵀ by ext; simp, ← Matrix.transpose_mul, eigUnitary_conj_mul hX,
      Matrix.transpose_one]
  have hXT : Xᵀ = (Uᴴ)ᵀ * D * (Uᴴ)ᵀᴴ := by
    have hspec : X = U * D * Uᴴ := by
      calc X = (U * Uᴴ) * X * (U * Uᴴ) := by rw [hU_r, Matrix.one_mul, Matrix.mul_one]
        _ = U * D * Uᴴ := by rw [← hX_eq]; simp only [Matrix.mul_assoc]
    (conv_lhs => rw [hspec]); rw [Matrix.transpose_mul, Matrix.transpose_mul,
      show (Uᴴ)ᵀᴴ = Uᵀ by ext; simp, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h1 := Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW₁ X
  simp only [Matrix.conjTranspose_conjTranspose, hX_eq] at h1
  rw [hXT, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW₂, h1]
private lemma multiset_sum_map_negMulLog_filter_ne_zero [DecidablePred fun x : ℝ ↦ x ≠ 0]
    (ms : Multiset ℝ) :
    ((ms.filter (fun x ↦ x ≠ 0)).map Real.negMulLog).sum = (ms.map Real.negMulLog).sum := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.sum_cons,
        Multiset.map_cons, Multiset.sum_cons, ih]
/-- For any pure bipartite state $\varphi_{SC}$, $S(\varphi_S) = S(\varphi_C)$. -/
theorem vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_isPureState
    {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    {φ : EndMat (S × C)} (hφ : IsPureState φ) :
    φ.partialTraceRight.vonNeumannEntropy = φ.partialTraceLeft.vonNeumannEntropy := by
  obtain ⟨ψ, _, rfl⟩ := isPureState_iff.mp hφ
  let M : Mat C S := Matrix.of fun c s ↦ star (ψ (s, c))
  have hR : (Matrix.vecMulVec ψ (star ψ)).partialTraceRight = Mᴴ * M := by
    ext s₁ s₂; simp [M, Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hL : ((Matrix.vecMulVec ψ (star ψ)).partialTraceLeft)ᵀ = M * Mᴴ := by
    ext c₁ c₂
    simp [M, Matrix.partialTraceLeft_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_comm]
  rw [← vonNeumannEntropy_transpose_of_isHermitian
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian, hR, hL,
    (Matrix.isHermitian_conjTranspose_mul_self M).vonNeumannEntropy_eq_sum_negMulLog,
    (Matrix.isHermitian_mul_conjTranspose_self M).vonNeumannEntropy_eq_sum_negMulLog,
    Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum,
    ← Function.comp_def Real.negMulLog, ← Multiset.map_map, ← Function.comp_def Real.negMulLog,
    ← Multiset.map_map, ← multiset_sum_map_negMulLog_filter_ne_zero
      (Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues),
    ← multiset_sum_map_negMulLog_filter_ne_zero
      (Finset.univ.val.map (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues),
    Matrix.filter_map_eigenvalues_conjTranspose_mul_self M]
/-- Pure tripartite complementarity: $H(A|B)_\varphi + H(A|C)_\varphi = 0$ for pure $\varphi$. -/
theorem vonNeumannConditionalEntropy_add_ac_of_isPureState {A B C : Type u} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {φ : EndMat ((A × B) × C)} (hφ : IsPureState φ) :
    vonNeumannConditionalEntropy.val φ.partialTraceRight +
      vonNeumannConditionalEntropy.val (purificationMarginalAC φ) = 0 := by
  have hφ_dens : φ.IsDensityMatrix := isDensityMatrix_of_isPureState hφ
  have hAB_dens : φ.partialTraceRight.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hφ_dens.posSemidef.partialTraceRight,
      (Matrix.trace_partialTraceRight φ).trans hφ_dens.trace⟩
  have hC_eq : (purificationMarginalAC φ).partialTraceLeft = φ.partialTraceLeft := by
    ext c₁ c₂; simp [Matrix.partialTraceLeft_apply, purificationMarginalAC_apply,
      Fintype.sum_prod_type]
  have hφ_perm_pure : IsPureState (φ.submatrix (permBAC A B C) (permBAC A B C)) := by
    obtain ⟨ψ, hψ_norm, rfl⟩ := isPureState_iff.mp hφ
    refine isPureState_iff.mpr ⟨ψ ∘ permBAC A B C,
      (Equiv.sum_comp (permBAC A B C) fun x ↦ ‖ψ x‖ ^ 2).trans hψ_norm, ?_⟩
    ext p q; simp [Matrix.vecMulVec_apply]
  have hB_eq : (φ.submatrix (permBAC A B C) (permBAC A B C)).partialTraceRight =
      φ.partialTraceRight.partialTraceLeft := by
    ext b₁ b₂; simp only [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.submatrix_apply, permBAC, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  have hS_AB := vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_isPureState hφ
  have hS_AC := vonNeumannEntropy_partialTraceRight_eq_partialTraceLeft_of_isPureState hφ_perm_pure
  rw [hB_eq, ← purificationMarginalAC_eq_partialTraceLeft] at hS_AC
  rw [vonNeumannConditionalEntropy_val_eq hAB_dens,
    vonNeumannConditionalEntropy_val_eq (isDensityMatrix_purificationMarginalAC hφ_dens),
    hS_AB, ← hS_AC, hC_eq]; ring
/-- Self-duality of von Neumann conditional entropy: $H^{\mathrm{dual}}(A|B)_\rho = H(A|B)_\rho$. -/
theorem vonNeumannConditionalEntropy_dualVal_eq {A B : Type u} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {ρ : EndMat (A × B)} (hρ : ρ.IsDensityMatrix) :
    vonNeumannConditionalEntropy.dualVal ρ = vonNeumannConditionalEntropy.val ρ := by
  have hφ : IsPurification (IsDensityMatrix.exists_isPurification hρ).choose ρ :=
    (IsDensityMatrix.exists_isPurification hρ).choose_spec
  rw [vonNeumannConditionalEntropy.dualVal_eq_neg_val_of_isPurification hφ]
  have hsum := vonNeumannConditionalEntropy_add_ac_of_isPureState hφ.isPureState
  rw [hφ.partialTraceRight_eq] at hsum; linarith

end Papers.arxiv_2110_15330
