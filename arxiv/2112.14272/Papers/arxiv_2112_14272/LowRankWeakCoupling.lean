module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.MultipleTensor
public import Papers.arxiv_2112_14272.LowRankReductions
public import Papers.arxiv_2112_14272.DoubleSphere
public import Papers.arxiv_2112_14272.DoubleMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Low-Rank Weak Couplings of Lohe Tensor Models (Section 5.3)

This module formalizes Section 5.3 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`):

- **Section 5.3.1 — Weak coupling of same-rank models** (`main.tex` lines 1403–1455):
  - Kuramoto fusion `kuramotoCharSymbol_mul`, sum-phase system `IsWeaklyCoupledKuramotoSol`
    (`\eqref{E-14}`–`\eqref{E-15}`), and LT lift `weaklyCoupledKuramoto_to_loheTensorSol`.
  - Swarm-sphere fusion `swarmSphereCharSymbol_mul_eq_genLoheMatrixCharSymbol` (`\eqref{E-16-1}`),
    equivalence with `IsGenLoheMatrixSol` (`swarmSphere_mul_isGenLoheMatrixSol_iff`), and bridges
    to `IsDoubleSphereSol` (`doubleSphere_to_swarmSphere_mul_loheTensorSol`,
    `swarmSphere_mul_loheTensorSol_to_doubleSphere`) via Proposition 2.2.
- **Section 5.3.2 — Weak coupling of different-rank models** (`main.tex` lines 1457–1502):
  - General `(κ₁, κ₂)` dimension-`d` quantum Lohe model `IsGenQuantumLoheSol` (`\eqref{E-17}`),
    its `d = 4` Pauli specialization `isGenQuantumLoheSol_omega4_iff` (`\eqref{D-2}`), and sphere
    norm conservation `IsGenQuantumLoheSol.norm_eq_one`.
  - Symplectic generator `stdSymplectic2`, `𝕊¹` phase lift `phaseToCircle`, asymmetric double-sphere
    model `IsAsymDoubleSphereSol` (`\eqref{E-18}`), and reduction
    `genQuantumLohe_to_swarmSphere_mul_loheTensorSol` (`main.tex` lines 1491–1499).

## Source notes

- Section 5.3.1, Eq. `\eqref{E-16-1}` (`main.tex:1448–1451`) writes the off-diagonal coupling matrix
  as `[[0, κ₂], [κ₁, 0]]`, whereas Definition 4.1 (`fuseCoupling`, `\eqref{D-4}`) and Section 5.3.2
  (`main.tex:1495–1498`) yield `[[0, κ₁], [κ₂, 0]]` (`rankTwoCoupling 0 κ₁ κ₂ 0`).
-/

public section

open Filter Metric Set Topology
open Complex (I)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Same-Rank Low-Rank Weak Couplings (Section 5.3.1) -/

section SameRankWeakCoupling

private lemma isLoheTensorSol_iff_of_eq {N : ℕ} {P Q : CharSymbol N} (h : P = Q)
    (hs : P.size = Q.size) {U : ℝ → Fin N → TensorSpace Q.size}
    {U' : ℝ → Fin N → TensorSpace P.size}
    (hU : ∀ t j, U' t j = TensorSpace.cast hs.symm (U t j)) :
    IsLoheTensorSol P U' ↔ IsLoheTensorSol Q U := by
  subst h; obtain rfl : hs = rfl := Subsingleton.elim _ _
  have heq : U' = U := funext fun t ↦ funext fun j ↦ by
    rw [hU t j]; ext α; rw [TensorSpace.cast_apply]; rfl
  rw [heq]

private lemma coupling_cast_eq_of_heq {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₃) (h₂ : m₂ = m₃)
    (K₁ : CouplingTensor m₁) (K₂ : CouplingTensor m₂) (hK : K₁ ≍ K₂) :
    CouplingTensor.cast h₁ K₁ = CouplingTensor.cast h₂ K₂ := by
  subst h₁; subst h₂; rw [eq_of_heq hK]

private lemma natFreq_cast_eq_of_heq {s₁ s₂ s₃ : List ℕ} (h₁ : s₁ = s₃) (h₂ : s₂ = s₃)
    (A₁ : NatFreqTensor s₁) (A₂ : NatFreqTensor s₂) (hA : A₁ ≍ A₂) :
    NatFreqTensor.cast h₁ A₁ = NatFreqTensor.cast h₂ A₂ := by
  subst h₁; subst h₂; rw [eq_of_heq hA]

private lemma tensorSpace_cast_eq_of_heq {s₁ s₂ s₃ : List ℕ} (h₁ : s₁ = s₃) (h₂ : s₂ = s₃)
    (T₁ : TensorSpace s₁) (T₂ : TensorSpace s₂) (hT : T₁ ≍ T₂) :
    TensorSpace.cast h₁ T₁ = TensorSpace.cast h₂ T₂ := by
  subst h₁; subst h₂; rw [eq_of_heq hT]

private lemma charSymbol_mul_eq {N : ℕ} {C₁ C₂ C₃ : CharSymbol N}
    (hs : C₁.size ++ C₂.size = C₃.size)
    (hl : C₁.size.length + C₂.size.length = C₃.size.length)
    (hc : CouplingTensor.cast hl (fuseCoupling C₁.coupling C₂.coupling) = C₃.coupling)
    (hf : ∀ j, NatFreqTensor.cast hs (NatFreqTensor.fuseFreq (C₁.freq j) (C₂.freq j)) =
      C₃.freq j)
    (hi : ∀ j, TensorSpace.cast hs (TensorSpace.tensorProd (C₁.init j) (C₂.init j)) =
      C₃.init j) :
    C₁ * C₂ = C₃ := by
  have hs' : (C₁ * C₂).size = C₃.size := (CharSymbol.size_mul C₁ C₂).trans hs
  have hcast_heq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (K : CouplingTensor m₁),
      CouplingTensor.cast h K ≍ K := fun h K ↦ by subst h; rfl
  refine CharSymbol.ext hs' ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · exact (coupling_cast_eq_of_heq (congrArg List.length hs') hl (C₁ * C₂).coupling
      (fuseCoupling C₁.coupling C₂.coupling)
      ((heq_of_eq (CharSymbol.coupling_mul C₁ C₂)).trans (hcast_heq _ _))).trans hc
  · exact (natFreq_cast_eq_of_heq hs' hs ((C₁ * C₂).freq j)
      (NatFreqTensor.fuseFreq (C₁.freq j) (C₂.freq j))
      (heq_of_eq (CharSymbol.freq_mul C₁ C₂ j))).trans (hf j)
  · exact (tensorSpace_cast_eq_of_heq hs' hs ((C₁ * C₂).init j)
      (TensorSpace.tensorProd (C₁.init j) (C₂.init j))
      (heq_of_eq (CharSymbol.init_mul C₁ C₂ j))).trans (hi j)

/-- Fusion of two rank-0 Kuramoto characteristic symbols adds coupling strengths, natural
frequencies, and initial phases (`main.tex:1423`). -/
theorem kuramotoCharSymbol_mul {N : ℕ} (κ₁ κ₂ : ℝ) (ν₁ ν₂ θ₁₀ θ₂₀ : Fin N → ℝ) :
    kuramotoCharSymbol κ₁ ν₁ θ₁₀ * kuramotoCharSymbol κ₂ ν₂ θ₂₀ =
      kuramotoCharSymbol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀) := by
  have hs : (kuramotoCharSymbol κ₁ ν₁ θ₁₀).size ++ (kuramotoCharSymbol κ₂ ν₂ θ₂₀).size =
      (kuramotoCharSymbol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀)).size := by simp
  have hl : (kuramotoCharSymbol κ₁ ν₁ θ₁₀).size.length +
      (kuramotoCharSymbol κ₂ ν₂ θ₂₀).size.length =
      (kuramotoCharSymbol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀)).size.length := by simp
  refine charSymbol_mul_eq hs hl ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · ext i
    rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker, kuramotoCharSymbol_coupling,
      kuramotoCharSymbol_coupling, kuramotoCharSymbol_coupling]
    have hsub1 : Subsingleton (Fin (kuramotoCharSymbol κ₁ ν₁ θ₁₀).size.length → Bool) := by
      rw [kuramotoCharSymbol_size]; exact ⟨fun f g ↦ funext fun x ↦ Fin.elim0 x⟩
    have hsub2 : Subsingleton (Fin (kuramotoCharSymbol κ₂ ν₂ θ₂₀).size.length → Bool) := by
      rw [kuramotoCharSymbol_size]; exact ⟨fun f g ↦ funext fun x ↦ Fin.elim0 x⟩
    split_ifs with h1 h2
    · ring
    · exact False.elim (h2 (Subsingleton.elim _ _))
    · exact False.elim (h1 (Subsingleton.elim _ _))
    · exact False.elim (h1 (Subsingleton.elim _ _))
  · ext α β
    rw [NatFreqTensor.cast_toMatrix]
    obtain ⟨⟨α₁, α₂⟩, hα⟩ := (TensorIdx.appendEquiv _ _).surjective (TensorIdx.cast hs.symm α)
    obtain ⟨⟨β₁, β₂⟩, hβ⟩ := (TensorIdx.appendEquiv _ _).surjective (TensorIdx.cast hs.symm β)
    have hsub1 : Subsingleton (TensorIdx (kuramotoCharSymbol κ₁ ν₁ θ₁₀).size) := by
      rw [kuramotoCharSymbol_size]; infer_instance
    have hsub2 : Subsingleton (TensorIdx (kuramotoCharSymbol κ₂ ν₂ θ₂₀).size) := by
      rw [kuramotoCharSymbol_size]; infer_instance
    rw [← hα, ← hβ, NatFreqTensor.fuseFreq_toMatrix_appendEquiv,
      kuramotoCharSymbol_freq_toMatrix, kuramotoCharSymbol_freq_toMatrix,
      kuramotoCharSymbol_freq_toMatrix]
    simp only [Subsingleton.elim α₁ β₁, Subsingleton.elim α₂ β₂, ↓reduceIte, Matrix.of_apply,
      Pi.add_apply, Complex.ofReal_add]; ring
  · ext α
    rw [TensorSpace.cast_apply, TensorSpace.tensorProd_apply]
    change Complex.exp (I * (θ₁₀ j : ℂ)) * Complex.exp (I * (θ₂₀ j : ℂ)) =
      Complex.exp (I * ((θ₁₀ + θ₂₀) j : ℂ))
    rw [← Complex.exp_add, Pi.add_apply, Complex.ofReal_add, mul_add]

/-- Weakly coupled two-phase Kuramoto Cauchy problem `\eqref{E-14}` (`main.tex:1426–1431`). -/
def IsWeaklyCoupledKuramotoSol {N : ℕ} (κ₁ κ₂ : ℝ) (ν₁ ν₂ θ₁₀ θ₂₀ : Fin N → ℝ)
    (θ₁ θ₂ : ℝ → Fin N → ℝ) : Prop :=
  (∀ j, θ₁ 0 j + θ₂ 0 j = θ₁₀ j + θ₂₀ j) ∧
    ∀ t j, HasDerivAt (fun s ↦ θ₁ s j + θ₂ s j)
      (kuramotoRHS (κ₁ + κ₂) (ν₁ + ν₂) (fun k ↦ θ₁ t k + θ₂ t k) j) t

@[simp, grind =]
theorem isWeaklyCoupledKuramotoSol_iff {N : ℕ} (κ₁ κ₂ : ℝ) (ν₁ ν₂ θ₁₀ θ₂₀ : Fin N → ℝ)
    (θ₁ θ₂ : ℝ → Fin N → ℝ) :
    IsWeaklyCoupledKuramotoSol κ₁ κ₂ ν₁ ν₂ θ₁₀ θ₂₀ θ₁ θ₂ ↔
      (∀ j, θ₁ 0 j + θ₂ 0 j = θ₁₀ j + θ₂₀ j) ∧
        ∀ t j, HasDerivAt (fun s ↦ θ₁ s j + θ₂ s j)
          (kuramotoRHS (κ₁ + κ₂) (ν₁ + ν₂) (fun k ↦ θ₁ t k + θ₂ t k) j) t := Iff.rfl

/-- Sum-phase variable change `\eqref{E-15}` (`φ_j = θ_j^1 + θ_j^2`): `\eqref{E-14}` is equivalent
to `IsKuramotoSol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀) (θ₁ + θ₂)`. -/
theorem weaklyCoupledKuramoto_iff_sum_isKuramotoSol {N : ℕ} (κ₁ κ₂ : ℝ)
    (ν₁ ν₂ θ₁₀ θ₂₀ : Fin N → ℝ) (θ₁ θ₂ : ℝ → Fin N → ℝ) :
    IsWeaklyCoupledKuramotoSol κ₁ κ₂ ν₁ ν₂ θ₁₀ θ₂₀ θ₁ θ₂ ↔
      IsKuramotoSol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀) (fun t j ↦ θ₁ t j + θ₂ t j) := Iff.rfl

/-- Exponential lift of the sum phase `φ = θ₁ + θ₂` of `\eqref{E-14}`–`\eqref{E-15}` solves the
fused rank-0 LT Cauchy problem `C₁ * C₂` (`main.tex:1421–1440`). -/
theorem weaklyCoupledKuramoto_to_loheTensorSol {N : ℕ} {κ₁ κ₂ : ℝ}
    {ν₁ ν₂ θ₁₀ θ₂₀ : Fin N → ℝ} {θ₁ θ₂ : ℝ → Fin N → ℝ}
    (hsol : IsWeaklyCoupledKuramotoSol κ₁ κ₂ ν₁ ν₂ θ₁₀ θ₂₀ θ₁ θ₂) :
    let φ : ℝ → Fin N → ℝ := fun t j ↦ θ₁ t j + θ₂ t j
    IsKuramotoSol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀) φ ∧
      IsLoheTensorSol (kuramotoCharSymbol κ₁ ν₁ θ₁₀ * kuramotoCharSymbol κ₂ ν₂ θ₂₀)
        (fun t j ↦ TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (φ t j : ℂ)))) := by
  intro φ
  have hkur : IsKuramotoSol (κ₁ + κ₂) (ν₁ + ν₂) (θ₁₀ + θ₂₀) φ := hsol
  refine ⟨hkur, (isLoheTensorSol_iff_of_eq (kuramotoCharSymbol_mul κ₁ κ₂ ν₁ ν₂ θ₁₀ θ₂₀) rfl
    fun _ _ ↦ by ext α; rfl).2 hkur.to_isLoheTensorSol⟩

/-- `TensorSpace.rankTwoEquiv` identifies `vecTensorMatrix u v` with the tensor product of
`realVecToTensor` embeddings. -/
theorem rankTwoEquiv_symm_vecTensorMatrix {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix u v) =
      TensorSpace.tensorProd (realVecToTensor d₁ u) (realVecToTensor d₂ v) := by
  ext α
  obtain ⟨⟨a, b⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α
  have h1 : (TensorIdx.appendEquiv [d₁] [d₂]).symm ((TensorIdx.prodFinEquiv d₁ d₂).symm (a, b)) =
      ((TensorIdx.finEquiv d₁).symm a, (TensorIdx.finEquiv d₂).symm b) := by
    apply Prod.ext <;> ext1 <;> rfl
  have hr : ∀ {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (c : Fin d),
      realVecToTensor d w ((TensorIdx.finEquiv d).symm c) = (w c : ℂ) := fun w c ↦ by
    change (TensorSpace.rankOneEquiv _).symm (realVecToComplex _ w) _ = _
    rw [TensorSpace.rankOneEquiv_symm_apply, Equiv.apply_symm_apply]; rfl
  rw [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, vecTensorMatrix_apply,
    TensorSpace.tensorProd_apply, h1, hr u a, hr v b]

/-- Frobenius norm of the outer product `vecTensorMatrix u v` of two unit vectors equals `1`. -/
theorem vecTensorMatrix_norm_eq_one {d₁ d₂ : ℕ} {u : EuclideanSpace ℝ (Fin d₁)}
    {v : EuclideanSpace ℝ (Fin d₂)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖vecTensorMatrix u v‖ = 1 := by
  rw [← LinearIsometryEquiv.norm_map (TensorSpace.rankTwoEquiv d₁ d₂).symm,
    rankTwoEquiv_symm_vecTensorMatrix, TensorSpace.norm_tensorProd, LinearIsometry.norm_map,
    LinearIsometry.norm_map, hu, hv, mul_one]

/-- Fusion of two rank-1 swarm sphere characteristic symbols with zero secondary couplings yields
the rank-2 generalized Lohe matrix characteristic symbol (`\eqref{E-16-1}`, `main.tex:1447–1454`),
with coupling matrix `rankTwoCoupling 0 κ₁ κ₂ 0` (`![false, true] ↦ κ₁`, `![true, false] ↦ κ₂`). -/
theorem swarmSphereCharSymbol_mul_eq_genLoheMatrixCharSymbol {N d₁ d₂ : ℕ} (κ₁ κ₂ : ℝ)
    (Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (hΩ₁ : ∀ j, (Ω₁ j)ᵀ = -Ω₁ j)
    (x₁₀ : Fin N → EuclideanSpace ℝ (Fin d₁)) (hx₁₀ : ∀ j, ‖x₁₀ j‖ = 1)
    (Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) (hΩ₂ : ∀ j, (Ω₂ j)ᵀ = -Ω₂ j)
    (x₂₀ : Fin N → EuclideanSpace ℝ (Fin d₂)) (hx₂₀ : ∀ j, ‖x₂₀ j‖ = 1) :
    swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀ *
        swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀ =
      genLoheMatrixCharSymbol κ₁ κ₂
        (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j))
        (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j)) := by
  have hsz₁ : (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).size = [d₁] := rfl
  have hsz₂ : (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).size = [d₂] := rfl
  have hsz₃ : (genLoheMatrixCharSymbol κ₁ κ₂
      (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
      (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j))
      (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j))).size = [d₁, d₂] := rfl
  have hs : (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).size ++
      (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).size =
      (genLoheMatrixCharSymbol κ₁ κ₂
        (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j))
        (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j))).size := by
    rw [hsz₁, hsz₂, hsz₃]; rfl
  have hl : (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).size.length +
      (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).size.length =
      (genLoheMatrixCharSymbol κ₁ κ₂
        (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j))
        (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j))).size.length := by
    rw [hsz₁, hsz₂, hsz₃]; rfl
  have hfreq₁ : ∀ j, (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).freq j =
      realSkewNatFreq (Ω₁ j) (hΩ₁ j) := fun _ ↦ by ext α β; rfl
  have hfreq₂ : ∀ j, (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).freq j =
      realSkewNatFreq (Ω₂ j) (hΩ₂ j) := fun _ ↦ by ext α β; rfl
  refine charSymbol_mul_eq hs hl ?_ (fun j ↦ ?_) (fun j ↦ ?_)
  · ext i
    rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
    let i2 : Fin 2 → Bool := fun r ↦ i (Fin.cast (congrArg List.length hsz₃).symm r)
    have heq1 : (fun a : Fin (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).size.length ↦
        i (Fin.cast hl (Fin.castAdd _ a))) = fun _ ↦ i2 0 := by
      ext a
      have ha :
          (Fin.castAdd (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).size.length a).1 = 0 :=
        Nat.lt_one_iff.1 a.2
      exact congrArg i (Fin.ext ha)
    have heq2 : (fun b : Fin (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).size.length ↦
        i (Fin.cast hl (Fin.natAdd _ b))) = fun _ ↦ i2 1 := by
      ext b
      have hb : b.1 = 0 := Nat.lt_one_iff.1 b.2
      have hb1 :
          (Fin.natAdd (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).size.length b).1 = 1 := by
        simp [Fin.natAdd, hsz₁, hb]
      exact congrArg i (Fin.ext hb1)
    have h1 : ((fun _ : Fin (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).size.length ↦ i2 0) =
        onesVec _) ↔ i2 0 = true :=
      ⟨fun h ↦ congrFun h ⟨0, by rw [hsz₁]; exact Nat.zero_lt_one⟩, fun h ↦ funext fun _ ↦ h⟩
    have h2 : ((fun _ : Fin (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).size.length ↦ i2 1) =
        onesVec _) ↔ i2 1 = true :=
      ⟨fun h ↦ congrFun h ⟨0, by rw [hsz₂]; exact Nat.zero_lt_one⟩, fun h ↦ funext fun _ ↦ h⟩
    have hc1 : ∀ b : Bool,
        (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).coupling (fun _ ↦ b) =
          if b then 0 else κ₁ := fun _ ↦ rfl
    have hc2 : ∀ b : Bool,
        (swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).coupling (fun _ ↦ b) =
          if b then 0 else κ₂ := fun _ ↦ rfl
    have hrhs : (genLoheMatrixCharSymbol κ₁ κ₂
        (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j))
        (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j))).coupling i =
        match i2 0, i2 1 with
        | false, false => 0 | false, true => κ₁ | true, false => κ₂ | true, true => 0 := rfl
    simp only [heq1, heq2, h1, h2, hc1, hc2, hrhs]
    cases i2 0 <;> cases i2 1 <;> simp
  · ext α β
    rw [NatFreqTensor.cast_toMatrix, hfreq₁ j, hfreq₂ j]; rfl
  · ext α
    rw [TensorSpace.cast_apply]
    have hlhs : TensorSpace.tensorProd ((swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀).init j)
        ((swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀).init j) (TensorIdx.cast hs.symm α) =
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (x₁₀ j) (x₂₀ j)))
          (TensorIdx.cast hsz₃ α) := by
      have hcast := rankTwoEquiv_symm_vecTensorMatrix (x₁₀ j) (x₂₀ j)
      exact congrArg (· (TensorIdx.cast hsz₃ α)) hcast.symm
    exact hlhs

/-- Exact equivalence between the generalized Lohe matrix Cauchy problem for fused swarm-sphere
data and the Lohe tensor Cauchy problem for `C₁ * C₂` (`main.tex:1453–1454`). -/
theorem swarmSphere_mul_isGenLoheMatrixSol_iff {N d₁ d₂ : ℕ} (κ₁ κ₂ : ℝ)
    (Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (hΩ₁ : ∀ j, (Ω₁ j)ᵀ = -Ω₁ j)
    (x₁₀ : Fin N → EuclideanSpace ℝ (Fin d₁)) (hx₁₀ : ∀ j, ‖x₁₀ j‖ = 1)
    (Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) (hΩ₂ : ∀ j, (Ω₂ j)ᵀ = -Ω₂ j)
    (x₂₀ : Fin N → EuclideanSpace ℝ (Fin d₂)) (hx₂₀ : ∀ j, ‖x₂₀ j‖ = 1)
    (T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) :
    IsGenLoheMatrixSol κ₁ κ₂ (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j)) T ↔
      IsLoheTensorSol
        (swarmSphereCharSymbol κ₁ 0 Ω₁ hΩ₁ x₁₀ hx₁₀ *
          swarmSphereCharSymbol κ₂ 0 Ω₂ hΩ₂ x₂₀ hx₂₀)
        (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) :=
  (isGenLoheMatrixSol_iff_isLoheTensorSol
    (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j))).trans
    (isLoheTensorSol_iff_of_eq
      (swarmSphereCharSymbol_mul_eq_genLoheMatrixCharSymbol κ₁ κ₂ Ω₁ hΩ₁ x₁₀ hx₁₀ Ω₂ hΩ₂ x₂₀ hx₂₀)
      rfl fun _ _ ↦ by ext α; rfl).symm

/-- Forward Proposition 2.2 bridge for Section 5.3.1 (`main.tex:1454–1455`): every double-sphere
solution `(x₁, x₂)` of `IsDoubleSphereSol κ` yields a solution of both `IsGenLoheMatrixSol κ κ` and
the fused swarm-sphere LT model `C₁ * C₂`. -/
theorem doubleSphere_to_swarmSphere_mul_loheTensorSol {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hΩ₁ : ∀ j, (Ω₁ j)ᵀ = -Ω₁ j) (hΩ₂ : ∀ j, (Ω₂ j)ᵀ = -Ω₂ j)
    {x₁₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₂₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {x₁ : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {x₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsDoubleSphereSol κ Ω₁ Ω₂ x₁₀ x₂₀ x₁ x₂) :
    let T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ := fun t j ↦ vecTensorMatrix (x₁ t j) (x₂ t j)
    IsGenLoheMatrixSol κ κ (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j)) T ∧
      IsLoheTensorSol
        (swarmSphereCharSymbol κ 0 Ω₁ hΩ₁ x₁₀ hsol.2.2.1 *
          swarmSphereCharSymbol κ 0 Ω₂ hΩ₂ x₂₀ hsol.2.2.2.1)
        (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) := by
  intro T
  have hds := (doubleSphere_to_genLohe hΩ₁ hΩ₂ hsol).1
  have hode := (isDoubleSphereGenLoheSol_iff_isLoheTensorODE κ Ω₁ Ω₂ hΩ₁ hΩ₂ _ T).1 hds
  have hK : doubleSphereCoupling κ = rankTwoCoupling 0 κ κ 0 := by
    ext i
    change (if i 0 = i 1 then 0 else κ) =
      match i 0, i 1 with
      | false, false => 0 | false, true => κ | true, false => κ | true, true => 0
    cases i 0 <;> cases i 1 <;> rfl
  have hlt : IsLoheTensorSol
      (genLoheMatrixCharSymbol κ κ (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
        (fun j ↦ vecTensorMatrix (x₁₀ j) (x₂₀ j))
        (fun j ↦ vecTensorMatrix_norm_eq_one (hsol.2.2.1 j) (hsol.2.2.2.1 j)))
      (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) := by
    change IsLoheTensorODE (d := [d₁, d₂]) (rankTwoCoupling 0 κ κ 0) _ _ _
    rwa [← hK]
  have hgen := (isGenLoheMatrixSol_iff_isLoheTensorSol
    (fun j ↦ vecTensorMatrix_norm_eq_one (hsol.2.2.1 j) (hsol.2.2.2.1 j))).2 hlt
  exact ⟨hgen, (swarmSphere_mul_isGenLoheMatrixSol_iff κ κ Ω₁ hΩ₁ x₁₀ hsol.2.2.1 Ω₂ hΩ₂ x₂₀
    hsol.2.2.2.1 T).1 hgen⟩

/-- Converse Proposition 2.2 bridge for Section 5.3.1 (`main.tex:1454–1455`): every solution `U` of
the fused swarm-sphere LT Cauchy problem `C₁ * C₂` with `κ₁ = κ₂ = κ` factors along all `t : ℝ` as
`vecTensorMatrix (x₁ t j) (x₂ t j)` for a solution `(x₁, x₂)` of `IsDoubleSphereSol κ`. -/
theorem swarmSphere_mul_loheTensorSol_to_doubleSphere {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hΩ₁ : ∀ j, (Ω₁ j)ᵀ = -Ω₁ j) (hΩ₂ : ∀ j, (Ω₂ j)ᵀ = -Ω₂ j)
    {x₁₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₂₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hx₁₀ : ∀ j, ‖x₁₀ j‖ = 1) (hx₂₀ : ∀ j, ‖x₂₀ j‖ = 1)
    {U : ℝ → Fin N → TensorSpace [d₁, d₂]}
    (hU : IsLoheTensorSol
      (swarmSphereCharSymbol κ 0 Ω₁ hΩ₁ x₁₀ hx₁₀ *
        swarmSphereCharSymbol κ 0 Ω₂ hΩ₂ x₂₀ hx₂₀) U) :
    ∃ (x₁ : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)) (x₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)),
      IsDoubleSphereSol κ Ω₁ Ω₂ x₁₀ x₂₀ x₁ x₂ ∧
        ∀ t j, U t j =
          (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (x₁ t j) (x₂ t j)) := by
  let T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ := fun t j ↦ TensorSpace.rankTwoEquiv d₁ d₂ (U t j)
  have hU_eq : (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) = U :=
    funext fun t ↦ funext fun j ↦ LinearIsometryEquiv.symm_apply_apply _ _
  rw [← hU_eq] at hU
  have hgen := (swarmSphere_mul_isGenLoheMatrixSol_iff κ κ Ω₁ hΩ₁ x₁₀ hx₁₀ Ω₂ hΩ₂ x₂₀ hx₂₀ T).2 hU
  have hlt := (isGenLoheMatrixSol_iff_isLoheTensorSol
    (fun j ↦ vecTensorMatrix_norm_eq_one (hx₁₀ j) (hx₂₀ j))).1 hgen
  have hK : rankTwoCoupling 0 κ κ 0 = doubleSphereCoupling κ := by
    ext i
    change (match i 0, i 1 with
      | false, false => 0 | false, true => κ | true, false => κ | true, true => 0) =
      if i 0 = i 1 then 0 else κ
    cases i 0 <;> cases i 1 <;> rfl
  have hode : IsLoheTensorODE (doubleSphereCoupling κ)
      (fun j ↦ doubleSphereNatFreq (Ω₁ j) (Ω₂ j) (hΩ₁ j) (hΩ₂ j))
      (fun j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (x₁₀ j) (x₂₀ j)))
      (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) := by
    rw [← hK]; exact hlt
  have hds := (isDoubleSphereGenLoheSol_iff_isLoheTensorODE κ Ω₁ Ω₂ hΩ₁ hΩ₂ _ T).2 hode
  obtain ⟨x₁, x₂, hsol, hT_eq⟩ := genLohe_to_doubleSphere hΩ₁ hΩ₂ hx₁₀ hx₂₀ hds
  refine ⟨x₁, x₂, hsol, fun t j ↦ ?_⟩
  rw [← hT_eq t j]; exact (LinearIsometryEquiv.symm_apply_apply _ (U t j)).symm

end SameRankWeakCoupling

/-! ### 2. Different-Rank Weak Couplings: Quantum Lohe and `𝕊¹ × 𝕊^{d-1}` (Section 5.3.2) -/

section DifferentRankWeakCoupling

/-- Phase equation right-hand side of the general `(κ₁, κ₂)` dimension-`d` quantum Lohe model
`\eqref{E-17}` (`main.tex:1460`). -/
def genQuantumLohePhaseRHS {N d : ℕ} (κ₁ : ℝ) (ν : Fin N → ℝ)
    (θ : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) : ℝ :=
  ν j + (κ₁ / (N : ℝ)) * ∑ k : Fin N, ⟪x j, x k⟫_ℝ * Real.sin (θ k - θ j)

/-- Explicit formula defining `genQuantumLohePhaseRHS`. -/
theorem genQuantumLohePhaseRHS_def {N d : ℕ} (κ₁ : ℝ) (ν : Fin N → ℝ)
    (θ : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    genQuantumLohePhaseRHS κ₁ ν θ x j =
      ν j + (κ₁ / (N : ℝ)) * ∑ k : Fin N, ⟪x j, x k⟫_ℝ * Real.sin (θ k - θ j) := by rfl

/-- Sphere equation right-hand side of the general `(κ₁, κ₂)` dimension-`d` quantum Lohe model
`\eqref{E-17}` (`main.tex:1461`). -/
def genQuantumLoheSphereRHS {N d : ℕ} (κ₂ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (θ : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Ω j *ᵥ (x j).ofLp) +
    ((κ₂ / (N : ℝ) : ℝ)) • ∑ k : Fin N, Real.cos (θ k - θ j) • (x k - ⟪x j, x k⟫_ℝ • x j)

/-- Explicit formula defining `genQuantumLoheSphereRHS`. -/
theorem genQuantumLoheSphereRHS_def {N d : ℕ} (κ₂ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (θ : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    genQuantumLoheSphereRHS κ₂ Ω θ x j =
      WithLp.toLp 2 (Ω j *ᵥ (x j).ofLp) +
        ((κ₂ / (N : ℝ) : ℝ)) • ∑ k : Fin N, Real.cos (θ k - θ j) • (x k - ⟪x j, x k⟫_ℝ • x j) := by
  rfl

/-- Global Cauchy-problem solution predicate for the general `(κ₁, κ₂)` dimension-`d` quantum Lohe
system `\eqref{E-17}` on `ℝ × 𝕊^{d-1}` (`main.tex:1458–1464`). -/
def IsGenQuantumLoheSol {N d : ℕ} (κ₁ κ₂ : ℝ) (ν : Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (θ₀ : Fin N → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (θ : ℝ → Fin N → ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, θ 0 j = θ₀ j) ∧ (∀ j, x 0 j = x₀ j) ∧
    (∀ t j, HasDerivAt (fun s ↦ θ s j) (genQuantumLohePhaseRHS κ₁ ν (θ t) (x t) j) t) ∧
    (∀ t j, HasDerivAt (fun s ↦ x s j) (genQuantumLoheSphereRHS κ₂ Ω (θ t) (x t) j) t)

@[simp, grind =]
theorem isGenQuantumLoheSol_iff {N d : ℕ} (κ₁ κ₂ : ℝ) (ν : Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (θ₀ : Fin N → ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (θ : ℝ → Fin N → ℝ)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsGenQuantumLoheSol κ₁ κ₂ ν Ω θ₀ x₀ θ x ↔
      (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, θ 0 j = θ₀ j) ∧ (∀ j, x 0 j = x₀ j) ∧
        (∀ t j, HasDerivAt (fun s ↦ θ s j) (genQuantumLohePhaseRHS κ₁ ν (θ t) (x t) j) t) ∧
        (∀ t j, HasDerivAt (fun s ↦ x s j) (genQuantumLoheSphereRHS κ₂ Ω (θ t) (x t) j) t) :=
  Iff.rfl

/-- Skew-symmetry of the free-flow matrices in `IsGenQuantumLoheSol`. -/
theorem IsGenQuantumLoheSol.skew {N d : ℕ} {κ₁ κ₂ : ℝ} {ν : Fin N → ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {θ₀ : Fin N → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {θ : ℝ → Fin N → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsGenQuantumLoheSol κ₁ κ₂ ν Ω θ₀ x₀ θ x) : ∀ j, (Ω j)ᵀ = -Ω j := hsol.1

/-- Unit-norm condition on initial vectors in `IsGenQuantumLoheSol`. -/
theorem IsGenQuantumLoheSol.norm_x₀ {N d : ℕ} {κ₁ κ₂ : ℝ} {ν : Fin N → ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {θ₀ : Fin N → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {θ : ℝ → Fin N → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsGenQuantumLoheSol κ₁ κ₂ ν Ω θ₀ x₀ θ x) : ∀ j, ‖x₀ j‖ = 1 := hsol.2.1

/-- Specialization of `IsGenQuantumLoheSol` at `d = 4`, `κ₁ = κ₂ = κ`, and `Ω j = omega4 (ω j)`
recovers `IsQuantumLoheSol` (`\eqref{D-2}`). -/
theorem isGenQuantumLoheSol_omega4_iff {N : ℕ} (κ : ℝ) (ν : Fin N → ℝ) (ω : Fin N → Fin 3 → ℝ)
    (θ₀ : Fin N → ℝ) {x₀ : Fin N → EuclideanSpace ℝ (Fin 4)} (hx₀ : ∀ j, ‖x₀ j‖ = 1)
    (θ : ℝ → Fin N → ℝ) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin 4)) :
    IsGenQuantumLoheSol κ κ ν (fun j ↦ omega4 (ω j)) θ₀ x₀ θ x ↔
      IsQuantumLoheSol κ ν ω θ₀ x₀ θ x :=
  ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   fun h ↦ ⟨fun j ↦ omega4_transpose (ω j), hx₀, h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Unit-sphere conservation `‖x t j‖ = 1` along any solution of `\eqref{E-17}`. -/
theorem IsGenQuantumLoheSol.norm_eq_one {N d : ℕ} {κ₁ κ₂ : ℝ} {ν : Fin N → ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {θ₀ : Fin N → ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {θ : ℝ → Fin N → ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsGenQuantumLoheSol κ₁ κ₂ ν Ω θ₀ x₀ θ x) (t : ℝ) (j : Fin N) : ‖x t j‖ = 1 := by
  have hcont_θ : ∀ k, Continuous (fun s ↦ θ s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.2.2.2.2.1 s k).continuousAt
  have hcont_x : ∀ k, Continuous (fun s ↦ x s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.2.2.2.2.2 s k).continuousAt
  let r : ℝ → ℝ := fun s ↦
    (κ₂ / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ s k - θ s j) * ⟪x s j, x s k⟫_ℝ
  have hr_cont : Continuous r := continuous_const.mul <| by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact ((Real.continuous_cos.comp ((hcont_θ k).sub (hcont_θ j))).mul
        ((hcont_x j).inner (hcont_x k))).add ih
  let f : ℝ → ℝ := fun τ ↦ (‖x τ j‖ ^ 2 - 1) ^ 2
  have hd : ∀ s, HasDerivAt f ((-4 * r s) * f s) s := fun s ↦ by
    have hskew : ⟪x s j, WithLp.toLp 2 (Ω j *ᵥ (x s j).ofLp)⟫_ℝ = 0 :=
      inner_toEuclideanLin_skew_self (hsol.1 j) (x s j)
    have hinner : ⟪x s j, genQuantumLoheSphereRHS κ₂ Ω (θ s) (x s) j⟫_ℝ =
        r s * (1 - ‖x s j‖ ^ 2) := by
      rw [genQuantumLoheSphereRHS, inner_add_right, hskew, zero_add, inner_smul_right, inner_sum,
        mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    exact (((hsol.2.2.2.2.2 s j).norm_sq.sub_const 1).pow 2).congr_deriv
      (by dsimp [f]; rw [hinner]; ring)
  have hf0 : f 0 = 0 := by simp [f, hsol.2.2.2.1 j, hsol.2.1 j]
  have hpos : ∀ (g g' D : ℝ → ℝ), (∀ s, HasDerivAt g (g' s) s) → g 0 = 0 →
      (∀ s, 0 ≤ g s) → Continuous D → (∀ s, |g' s| ≤ D s * g s) →
      ∀ τ ≥ 0, g τ = 0 := fun g g' D hg hg0 hgn hDc hgle τ hτ ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hDc.continuousOn (s := Icc 0 τ))
    exact TauCeti.eq_zero_on_interval_of_deriv_le_mul
      (continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt).continuousOn
      (fun s _ ↦ (hg s).differentiableAt) hg0 (fun s _ ↦ hgn s)
      (fun s hs ↦ by
        rw [(hg s).deriv]
        exact (le_abs_self _).trans ((hgle s).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hM s (Ioo_subset_Icc_self hs))) (hgn s)))) ⟨hτ, le_rfl⟩
  have hle : ∀ s, |(-4 * r s) * f s| ≤ |4 * r s| * f s := fun s ↦ by
    have hf_nn : 0 ≤ f s := sq_nonneg _
    rw [abs_mul, abs_of_nonneg hf_nn]
    have h4 : |-4 * r s| = |4 * r s| := by rw [← abs_neg]; ring_nf
    rw [h4]
  have hDC : Continuous (fun s ↦ |4 * r s|) := (continuous_const.mul hr_cont).abs
  have hft : f t = 0 := by
    rcases le_total 0 t with ht | ht
    · exact hpos f _ _ hd hf0 (fun _ ↦ sq_nonneg _) hDC hle t ht
    · simpa [neg_neg] using hpos (fun s ↦ f (-s)) (fun s ↦ -((-4 * r (-s)) * f (-s)))
        (fun s ↦ |4 * r (-s)|)
        (fun s ↦ ((hd (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
        (by simpa using hf0) (fun _ ↦ sq_nonneg _) (hDC.comp continuous_neg)
        (fun s ↦ by simpa [abs_neg] using hle (-s)) (-t) (neg_nonneg.2 ht)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by linarith [sq_eq_zero_iff.1 hft])

/-- Standard `2 × 2` skew-symmetric rotation matrix `J = !![0, -1; 1, 0]` (`\eqref{E-18}`). -/
def stdSymplectic2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Explicit matrix defining `stdSymplectic2`. -/
theorem stdSymplectic2_def : stdSymplectic2 = !![0, -1; 1, 0] := by rfl

/-- Skew-symmetry `stdSymplectic2ᵀ = -stdSymplectic2`. -/
theorem stdSymplectic2_transpose : stdSymplectic2ᵀ = -stdSymplectic2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [stdSymplectic2]

/-- Scalar multiple of `stdSymplectic2` is skew-symmetric. -/
theorem smul_stdSymplectic2_transpose (c : ℝ) : (c • stdSymplectic2)ᵀ = -(c • stdSymplectic2) := by
  rw [Matrix.transpose_smul, stdSymplectic2_transpose, smul_neg]

/-- Unit-circle embedding `θ ↦ (cos θ, sin θ)ᵀ ∈ 𝕊¹` (`main.tex:1467`). -/
def phaseToCircle (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Explicit vector defining `phaseToCircle`. -/
theorem phaseToCircle_def (θ : ℝ) :
    phaseToCircle θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl

/-- Coordinate application formula for `phaseToCircle`. -/
theorem phaseToCircle_apply (θ : ℝ) (a : Fin 2) :
    phaseToCircle θ a = ![Real.cos θ, Real.sin θ] a := by rfl

@[simp] theorem phaseToCircle_zero (θ : ℝ) : phaseToCircle θ 0 = Real.cos θ := by rfl
@[simp] theorem phaseToCircle_one (θ : ℝ) : phaseToCircle θ 1 = Real.sin θ := by rfl

/-- `phaseToCircle θ` has unit Euclidean norm. -/
@[simp] theorem norm_phaseToCircle (θ : ℝ) : ‖phaseToCircle θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

/-- Inner product of two `phaseToCircle` vectors equals `cos(θ₂ - θ₁)`. -/
theorem inner_phaseToCircle (θ₁ θ₂ : ℝ) :
    ⟪phaseToCircle θ₁, phaseToCircle θ₂⟫_ℝ = Real.cos (θ₂ - θ₁) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [phaseToCircle_zero, phaseToCircle_one, RCLike.inner_apply, conj_trivial]

/-- Generalized `(κ₁, κ₂)` double-sphere vector field `\eqref{E-18}` (`main.tex:1471–1477`). -/
def asymDoubleSphereField {N d₁ d₂ : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (x : Fin N → EuclideanSpace ℝ (Fin d₂))
    (j : Fin N) : EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 (Ω j *ᵥ (y j).ofLp) + ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
    (⟪x j, x k⟫_ℝ • (⟪y j, y j⟫_ℝ • y k) - ⟪x k, x j⟫_ℝ • (⟪y k, y j⟫_ℝ • y j))

/-- Explicit formula defining `asymDoubleSphereField`. -/
theorem asymDoubleSphereField_def {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (x : Fin N → EuclideanSpace ℝ (Fin d₂)) (j : Fin N) :
    asymDoubleSphereField κ Ω y x j =
      WithLp.toLp 2 (Ω j *ᵥ (y j).ofLp) + ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (⟪x j, x k⟫_ℝ • (⟪y j, y j⟫_ℝ • y k) - ⟪x k, x j⟫_ℝ • (⟪y k, y j⟫_ℝ • y j)) := by rfl

/-- Generalized `(κ₁, κ₂)` double-sphere Cauchy-problem solution predicate `\eqref{E-18}`
(`main.tex:1470–1480`). -/
def IsAsymDoubleSphereSol {N d₁ d₂ : ℕ} (κ₁ κ₂ : ℝ)
    (Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)) (x₀ : Fin N → EuclideanSpace ℝ (Fin d₂))
    (y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)) :
    Prop :=
  (∀ j, (Ω₁ j)ᵀ = -Ω₁ j) ∧ (∀ j, (Ω₂ j)ᵀ = -Ω₂ j) ∧
    (∀ j, ‖y₀ j‖ = 1) ∧ (∀ j, ‖x₀ j‖ = 1) ∧
    (∀ j, y 0 j = y₀ j) ∧ (∀ j, x 0 j = x₀ j) ∧
    (∀ t j, HasDerivAt (fun s ↦ y s j) (asymDoubleSphereField κ₁ Ω₁ (y t) (x t) j) t) ∧
    (∀ t j, HasDerivAt (fun s ↦ x s j) (asymDoubleSphereField κ₂ Ω₂ (x t) (y t) j) t)

@[simp, grind =]
theorem isAsymDoubleSphereSol_iff {N d₁ d₂ : ℕ} (κ₁ κ₂ : ℝ)
    (Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)) (x₀ : Fin N → EuclideanSpace ℝ (Fin d₂))
    (y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)) :
    IsAsymDoubleSphereSol κ₁ κ₂ Ω₁ Ω₂ y₀ x₀ y x ↔
      (∀ j, (Ω₁ j)ᵀ = -Ω₁ j) ∧ (∀ j, (Ω₂ j)ᵀ = -Ω₂ j) ∧
        (∀ j, ‖y₀ j‖ = 1) ∧ (∀ j, ‖x₀ j‖ = 1) ∧
        (∀ j, y 0 j = y₀ j) ∧ (∀ j, x 0 j = x₀ j) ∧
        (∀ t j, HasDerivAt (fun s ↦ y s j) (asymDoubleSphereField κ₁ Ω₁ (y t) (x t) j) t) ∧
        (∀ t j, HasDerivAt (fun s ↦ x s j) (asymDoubleSphereField κ₂ Ω₂ (x t) (y t) j) t) :=
  Iff.rfl

/-- Skew-symmetry of the first free-flow matrices in `IsAsymDoubleSphereSol`. -/
theorem IsAsymDoubleSphereSol.skew₁ {N d₁ d₂ : ℕ} {κ₁ κ₂ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsAsymDoubleSphereSol κ₁ κ₂ Ω₁ Ω₂ y₀ x₀ y x) : ∀ j, (Ω₁ j)ᵀ = -Ω₁ j := hsol.1

/-- Skew-symmetry of the second free-flow matrices in `IsAsymDoubleSphereSol`. -/
theorem IsAsymDoubleSphereSol.skew₂ {N d₁ d₂ : ℕ} {κ₁ κ₂ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsAsymDoubleSphereSol κ₁ κ₂ Ω₁ Ω₂ y₀ x₀ y x) : ∀ j, (Ω₂ j)ᵀ = -Ω₂ j := hsol.2.1

/-- Unit-norm condition on first initial vectors in `IsAsymDoubleSphereSol`. -/
theorem IsAsymDoubleSphereSol.norm_y₀ {N d₁ d₂ : ℕ} {κ₁ κ₂ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsAsymDoubleSphereSol κ₁ κ₂ Ω₁ Ω₂ y₀ x₀ y x) : ∀ j, ‖y₀ j‖ = 1 := hsol.2.2.1

/-- Unit-norm condition on second initial vectors in `IsAsymDoubleSphereSol`. -/
theorem IsAsymDoubleSphereSol.norm_x₀ {N d₁ d₂ : ℕ} {κ₁ κ₂ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsAsymDoubleSphereSol κ₁ κ₂ Ω₁ Ω₂ y₀ x₀ y x) : ∀ j, ‖x₀ j‖ = 1 := hsol.2.2.2.1

private lemma realVecToTensor_asymDoubleSphereField {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (x : Fin N → EuclideanSpace ℝ (Fin d₂)) (j : Fin N) :
    realVecToTensor d₁ (asymDoubleSphereField κ Ω y x j) =
      doubleTensorField₁ (loheHermitianSphereCoupling κ 0)
        (fun k ↦ natFreqTensorOfSkewHermitian ((Ω k).map ((↑) : ℝ → ℂ))
          ((complex_ofReal_skewSymm_iff (Ω k)).2 (hΩ k)))
        (fun k ↦ realVecToTensor d₁ (y k)) (fun k ↦ realVecToTensor d₂ (x k)) j := by
  have hr_apply : ∀ {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (α : TensorIdx [d]),
      realVecToTensor d w α = (w (TensorIdx.finEquiv d α) : ℂ) := fun {d} w α ↦ by
    change (TensorSpace.rankOneEquiv d).symm (realVecToComplex d w) α = _
    rw [TensorSpace.rankOneEquiv_symm_apply]; rfl
  have hin : ∀ {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)),
      ⟪realVecToTensor d u, realVecToTensor d v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := fun {d} u v ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine (Fintype.sum_equiv (TensorIdx.finEquiv d) _
      (fun a : Fin d ↦ (u a : ℂ) * (v a : ℂ)) fun α ↦ ?_).trans ?_
    · rw [RCLike.inner_apply', hr_apply u α, hr_apply v α, Complex.conj_ofReal, mul_comm]
    · simp [RCLike.inner_apply, Complex.ofReal_sum, mul_comm]
  have hfreq : realVecToTensor d₁ (WithLp.toLp 2 (Ω j *ᵥ (y j).ofLp)) =
      (natFreqTensorOfSkewHermitian ((Ω j).map ((↑) : ℝ → ℂ))
        ((complex_ofReal_skewSymm_iff (Ω j)).2 (hΩ j))).apply (realVecToTensor d₁ (y j)) := by
    ext α; rw [NatFreqTensor.apply_apply, hr_apply]
    have hlhs : (WithLp.toLp 2 (Ω j *ᵥ (y j).ofLp) (TensorIdx.finEquiv d₁ α) : ℂ) =
        ∑ b : Fin d₁, (Ω j (TensorIdx.finEquiv d₁ α) b : ℂ) * (y j b : ℂ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hlhs]
    exact (Fintype.sum_equiv (TensorIdx.finEquiv d₁) _
      (fun b : Fin d₁ ↦ (Ω j (TensorIdx.finEquiv d₁ α) b : ℂ) * (y j b : ℂ)) fun β ↦ by
        rw [hr_apply]; rfl).symm
  let e : (Fin ([d₁] : List ℕ).length → Bool) ≃ Bool :=
    ⟨fun i ↦ i 0, fun b _ ↦ b, fun i ↦ funext fun r ↦ by fin_cases r; rfl, fun _ ↦ rfl⟩
  rw [asymDoubleSphereField, map_add, hfreq, doubleTensorField₁_def]
  have hsum_e :
      (∑ i : Fin ([d₁] : List ℕ).length → Bool,
        ((loheHermitianSphereCoupling κ 0 i / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (⟪realVecToTensor d₂ (x j), realVecToTensor d₂ (x k)⟫_ℂ •
              tensorGain i (realVecToTensor d₁ (y j)) (realVecToTensor d₁ (y k)) -
            ⟪realVecToTensor d₂ (x k), realVecToTensor d₂ (x j)⟫_ℂ •
              tensorLoss i (realVecToTensor d₁ (y j)) (realVecToTensor d₁ (y k)))) =
      ∑ b : Bool,
        ((loheHermitianSphereCoupling κ 0 (fun _ ↦ b) / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (⟪realVecToTensor d₂ (x j), realVecToTensor d₂ (x k)⟫_ℂ •
              tensorGain (fun _ ↦ b) (realVecToTensor d₁ (y j)) (realVecToTensor d₁ (y k)) -
            ⟪realVecToTensor d₂ (x k), realVecToTensor d₂ (x j)⟫_ℂ •
              tensorLoss (fun _ ↦ b) (realVecToTensor d₁ (y j)) (realVecToTensor d₁ (y k))) :=
    Fintype.sum_equiv e _ _ (fun i ↦ by
      have hi1 : (fun _ : Fin 1 ↦ e i) = i := funext fun r ↦ by fin_cases r; rfl
      have hi2 : (fun _ : Fin ([d₁] : List ℕ).length ↦ e i) = i :=
        funext fun r ↦ by fin_cases r; rfl
      rw [hi1, hi2])
  rw [hsum_e, Fintype.sum_bool]
  have hc_true : loheHermitianSphereCoupling κ 0 (fun _ ↦ true) = 0 := rfl
  have hc_false : loheHermitianSphereCoupling κ 0 (fun _ ↦ false) = κ := rfl
  rw [hc_true, hc_false, zero_div, zero_smul, zero_add, map_smul, map_sum]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hin, hin, map_sub, map_smul, map_smul, map_smul, map_smul]
  ext α
  simp only [PiLp.sub_apply, PiLp.smul_apply, tensorGain_apply, tensorLoss_apply,
    Complex.real_smul, smul_eq_mul]
  have ht : (fun _ : Fin ([d₁] : List ℕ).length ↦ !false) = fun _ ↦ true := rfl
  have hgain : (∑ α₁ : TensorIdx [d₁],
      realVecToTensor d₁ (y k) (TensorIdx.mix (fun _ ↦ false) α α₁) *
        star (realVecToTensor d₁ (y j) α₁) *
        realVecToTensor d₁ (y j) (TensorIdx.mix (fun _ ↦ !false) α α₁)) =
      (⟪y j, y j⟫_ℝ : ℂ) * realVecToTensor d₁ (y k) α := by
    simp only [ht, TensorIdx.mix_false, TensorIdx.mix_true, mul_assoc, ← Finset.mul_sum]
    have hs : (∑ α₁ : TensorIdx [d₁],
        star (realVecToTensor d₁ (y j) α₁) * realVecToTensor d₁ (y j) α₁) =
        ⟪realVecToTensor d₁ (y j), realVecToTensor d₁ (y j)⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [RCLike.inner_apply', Complex.star_def, mul_comm]
    rw [hs, hin, mul_comm]
  have hloss : (∑ α₁ : TensorIdx [d₁],
      realVecToTensor d₁ (y j) (TensorIdx.mix (fun _ ↦ false) α α₁) *
        star (realVecToTensor d₁ (y k) α₁) *
        realVecToTensor d₁ (y j) (TensorIdx.mix (fun _ ↦ !false) α α₁)) =
      (⟪y k, y j⟫_ℝ : ℂ) * realVecToTensor d₁ (y j) α := by
    simp only [ht, TensorIdx.mix_false, TensorIdx.mix_true, mul_assoc, ← Finset.mul_sum]
    have hs : (∑ α₁ : TensorIdx [d₁],
        star (realVecToTensor d₁ (y k) α₁) * realVecToTensor d₁ (y j) α₁) =
        ⟪realVecToTensor d₁ (y k), realVecToTensor d₁ (y j)⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [RCLike.inner_apply', Complex.star_def, mul_comm]
    rw [hs, hin, mul_comm]
  rw [hgain, hloss]

/-- Every solution `(y, x)` of `\eqref{E-18}` lifts via `realVecToTensor` to `IsDoubleTensorSol`
and via `vecTensorMatrix` to `IsLoheTensorSol` for `C₁ * C₂` (`main.tex:1490–1499`). -/
theorem asymDoubleSphere_to_swarmSphere_mul_loheTensorSol {N d₁ d₂ : ℕ} {κ₁ κ₂ : ℝ}
    {Ω₁ : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Ω₂ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {y₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {x₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {y : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsAsymDoubleSphereSol κ₁ κ₂ Ω₁ Ω₂ y₀ x₀ y x) :
    let C₁ := swarmSphereCharSymbol κ₁ 0 Ω₁ hsol.skew₁ y₀ hsol.norm_y₀
    let C₂ := swarmSphereCharSymbol κ₂ 0 Ω₂ hsol.skew₂ x₀ hsol.norm_x₀
    IsDoubleTensorSol C₁ C₂
        (fun t j ↦ realVecToTensor d₁ (y t j)) (fun t j ↦ realVecToTensor d₂ (x t j)) ∧
      IsLoheTensorSol (C₁ * C₂)
        (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (y t j) (x t j))) := by
  intro C₁ C₂
  have hdt : IsDoubleTensorSol C₁ C₂
      (fun t j ↦ realVecToTensor d₁ (y t j)) (fun t j ↦ realVecToTensor d₂ (x t j)) := by
    refine ⟨fun j ↦ congrArg (realVecToTensor d₁) (hsol.2.2.2.2.1 j),
      fun j ↦ congrArg (realVecToTensor d₂) (hsol.2.2.2.2.2.1 j), fun t j ↦ ?_, fun t j ↦ ?_⟩
    · have hc := (realVecToTensor d₁).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hsol.2.2.2.2.2.2.1 t j)
      exact hc.congr_deriv (realVecToTensor_asymDoubleSphereField κ₁ Ω₁ hsol.1 (y t) (x t) j)
    · have hc := (realVecToTensor d₂).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hsol.2.2.2.2.2.2.2 t j)
      exact hc.congr_deriv (realVecToTensor_asymDoubleSphereField κ₂ Ω₂ hsol.2.1 (x t) (y t) j)
  refine ⟨hdt, ?_⟩
  have hlt : IsLoheTensorSol (C₁ * C₂)
      (fun t j ↦ TensorSpace.tensorProd (realVecToTensor d₁ (y t j))
        (realVecToTensor d₂ (x t j))) := doubleTensor_to_loheTensor hdt
  have heq : (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (y t j) (x t j))) =
      fun t j ↦ TensorSpace.tensorProd (realVecToTensor d₁ (y t j))
        (realVecToTensor d₂ (x t j)) :=
    funext fun t ↦ funext fun j ↦ rankTwoEquiv_symm_vecTensorMatrix (y t j) (x t j)
  rwa [heq]

/-- **Section 5.3.2 main reduction (`\eqref{E-17}` → `\eqref{E-18}` → `\eqref{E-19}`,
`main.tex:1466–1501`)**: if `(θ, x)` solves `IsGenQuantumLoheSol κ₁ κ₂ ν Ω θ₀ x₀ θ x`, then
`y t j := phaseToCircle (θ t j)` and `x` solve `IsAsymDoubleSphereSol κ₁ κ₂`, and `y_j(t) ⊗ x_j(t)`
solves `IsLoheTensorSol (C₁ * C₂)`. -/
theorem genQuantumLohe_to_swarmSphere_mul_loheTensorSol {N d : ℕ} {κ₁ κ₂ : ℝ}
    {ν : Fin N → ℝ} {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ}
    {θ₀ : Fin N → ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {θ : ℝ → Fin N → ℝ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hsol : IsGenQuantumLoheSol κ₁ κ₂ ν Ω θ₀ x₀ θ x) :
    let y₀ : Fin N → EuclideanSpace ℝ (Fin 2) := fun j ↦ phaseToCircle (θ₀ j)
    let y : ℝ → Fin N → EuclideanSpace ℝ (Fin 2) := fun t j ↦ phaseToCircle (θ t j)
    let C₁ := swarmSphereCharSymbol κ₁ 0 (fun j ↦ ν j • stdSymplectic2)
      (fun j ↦ smul_stdSymplectic2_transpose (ν j)) y₀ (fun j ↦ norm_phaseToCircle (θ₀ j))
    let C₂ := swarmSphereCharSymbol κ₂ 0 Ω hsol.skew x₀ hsol.norm_x₀
    IsAsymDoubleSphereSol κ₁ κ₂ (fun j ↦ ν j • stdSymplectic2) Ω y₀ x₀ y x ∧
      IsLoheTensorSol (C₁ * C₂)
        (fun t j ↦ (TensorSpace.rankTwoEquiv 2 d).symm (vecTensorMatrix (y t j) (x t j))) := by
  intro y₀ y C₁ C₂
  have hasym : IsAsymDoubleSphereSol κ₁ κ₂ (fun j ↦ ν j • stdSymplectic2) Ω y₀ x₀ y x := by
    refine ⟨fun j ↦ smul_stdSymplectic2_transpose (ν j), hsol.1,
      fun j ↦ norm_phaseToCircle (θ₀ j), hsol.2.1,
      fun j ↦ congrArg phaseToCircle (hsol.2.2.1 j), hsol.2.2.2.1,
      fun t j ↦ ?_, fun t j ↦ ?_⟩
    · let hpi2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        ({ toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
          (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap
      have hpi2_apply : ∀ (v : Fin 2 → ℝ) (a : Fin 2), hpi2 v a = v a := fun _ _ ↦ rfl
      have h0 := (hsol.2.2.2.2.1 t j).cos
      have h1 := (hsol.2.2.2.2.1 t j).sin
      have hvec : HasDerivAt (fun s ↦ (![Real.cos (θ s j), Real.sin (θ s j)] : Fin 2 → ℝ))
          (![-Real.sin (θ t j) * genQuantumLohePhaseRHS κ₁ ν (θ t) (x t) j,
             Real.cos (θ t j) * genQuantumLohePhaseRHS κ₁ ν (θ t) (x t) j]) t := by
        refine hasDerivAt_pi.2 fun a ↦ ?_
        fin_cases a
        · simpa using h0
        · simpa using h1
      have hy_d := hpi2.hasFDerivAt.comp_hasDerivAt t hvec
      refine (hy_d.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      have hsum_apply : ∀ (f : Fin N → EuclideanSpace ℝ (Fin 2)) (a : Fin 2),
          (∑ k : Fin N, f k) a = ∑ k : Fin N, f k a := fun f a ↦ by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => rfl
        | insert k s hk ih => simp only [Finset.sum_insert hk, PiLp.add_apply, ih]
      ext a
      have hyj : ⟪y t j, y t j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_phaseToCircle, one_pow]
      have hykj : ∀ k, ⟪y t k, y t j⟫_ℝ = Real.cos (θ t j - θ t k) :=
        fun k ↦ inner_phaseToCircle (θ t k) (θ t j)
      have hxkj : ∀ k, ⟪x t k, x t j⟫_ℝ = ⟪x t j, x t k⟫_ℝ := fun k ↦ real_inner_comm _ _
      fin_cases a
      · change (hpi2 _) 0 = asymDoubleSphereField κ₁ (fun j ↦ ν j • stdSymplectic2) (y t) (x t) j 0
        simp only [hpi2_apply, Matrix.cons_val_zero, asymDoubleSphereField, PiLp.add_apply,
          PiLp.smul_apply, hsum_apply, PiLp.sub_apply, hyj, hykj, hxkj, smul_eq_mul,
          genQuantumLohePhaseRHS, stdSymplectic2, Matrix.smul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, y,
          phaseToCircle_zero, phaseToCircle_one, Real.sin_sub, Real.cos_sub]
        rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Real.cos_sq_add_sin_sq (θ t j)]; ring
      · change (hpi2 _) 1 = asymDoubleSphereField κ₁ (fun j ↦ ν j • stdSymplectic2) (y t) (x t) j 1
        simp only [hpi2_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          asymDoubleSphereField, PiLp.add_apply, PiLp.smul_apply, hsum_apply, PiLp.sub_apply, hyj,
          hykj, hxkj, smul_eq_mul, genQuantumLohePhaseRHS, stdSymplectic2, Matrix.smul_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, y,
          phaseToCircle_zero, phaseToCircle_one, Real.sin_sub, Real.cos_sub]
        rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Real.cos_sq_add_sin_sq (θ t j)]; ring
    · refine (hsol.2.2.2.2.2 t j).congr_deriv ?_
      rw [genQuantumLoheSphereRHS, asymDoubleSphereField]
      congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hxj : ⟪x t j, x t j⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hsol.norm_eq_one t j, one_pow]
      have hyjk : ⟪y t j, y t k⟫_ℝ = Real.cos (θ t k - θ t j) := inner_phaseToCircle _ _
      have hykj : ⟪y t k, y t j⟫_ℝ = Real.cos (θ t k - θ t j) := by rw [real_inner_comm, hyjk]
      rw [hxj, hyjk, hykj, real_inner_comm (x t k) (x t j), one_smul, smul_sub]
  exact ⟨hasym, (asymDoubleSphere_to_swarmSphere_mul_loheTensorSol hasym).2⟩

end DifferentRankWeakCoupling

end Papers.arxiv_2112_14272
