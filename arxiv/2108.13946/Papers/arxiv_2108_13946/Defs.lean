module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ved Prakash Gupta, Lav Kumar Singh, "On
   strong Arens irregularity of projective tensor product of Hilbert-Schmidt space",
   arXiv:2108.13946, https://arxiv.org/abs/2108.13946. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Ved Prakash Gupta, Lav Kumar Singh
  Title: On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space
  Source: arXiv:2108.13946 (https://arxiv.org/abs/2108.13946);
    Houston J. Mathematics 48 (2) (2022), 337-351
  Copyright: Copyright (c) 2021-2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0)
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
    (provided without warranties per Section 5, Disclaimer of Warranties)
  Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source.
  Non-endorsement: No endorsement by the original authors or publisher is implied.
-/

public import PaperLib.Analysis.BanachAlgebra.ArensRegularity
public import PaperLib.Analysis.BanachAlgebra.ProjectiveTensorAlgebra
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtAlgebra

import TauCeti.Analysis.Normed.Module.TensorProduct.Series

/-!
# Core Definitions, Matrix Units, and Natural Identifications

This module establishes the core objects and Section 3.1 identifications of Ved Prakash Gupta and
Lav Kumar Singh, *"On strong Arens irregularity of projective tensor product of Hilbert-Schmidt
space"* (`arXiv:2108.13946`, Houston J. Mathematics 48 (2) (2022), 337–351):

- For any separable infinite-dimensional complex Hilbert space `H` equipped with an orthonormal
  basis `e : HilbertBasis ℕ ℂ H`, the Hilbert–Schmidt Banach $*$-algebra
  `HSAlgebra H = OperatorIdeal.HilbertSchmidtOp ℂ H H` ($\mathcal{K} = S_2(\mathcal{H})$),
- The matrix-unit orthonormal basis `matrixUnit e i j` ($e_{ij} = |e_i\rangle\langle e_j|$) and
  their multiplication relations `matrixUnit_mul` (Eq. (3.1)),
- The projective tensor square Banach algebra
  `ProjectiveHSSquare H = TauCeti.CompletedProjectiveTensor ℂ (HSAlgebra H) (HSAlgebra H)`
  ($A = \mathcal{K} \otimes^\gamma \mathcal{K}$),
- The surjective conjugate-linear isometry
  `theta H : ProjectiveHSSquare H ≃ₗᵢ⋆[ℂ] TraceClassOp ℂ (HSAlgebra H) (HilbertDual _)`
  (Lemma 3.1),
- The infinite matrix entries `matrixEntry e u i j k l` ($u_{ij,kl} = \theta(u)(e_{kl})(e_{ij})$,
  Remark 3.2(1)),
- The canonical linear isometry
  `vartheta H : (HSAlgebra H →L[ℂ] StrongDual ℂ (HSAlgebra H)) ≃ₗᵢ[ℂ] StrongDual ℂ _`
  (Remark 3.2(2)),
- Lemma 3.3: exact matrix formula for left multiplication
  $(e_{mn} \otimes e_{mn}) \cdot u$, together with its symmetric right-multiplication counterpart
  $u \cdot (e_{mn} \otimes e_{mn})$ needed for Remark 3.10.

Note on inner-product convention: Mathlib's complex inner product `⟪x, y⟫_ℂ` is conjugate-linear
in the first argument and linear in the second, opposite to the paper's physics/operator-algebra
convention (`⟨z, x⟩` linear in `z`, conjugate-linear in `x`). Accordingly, our `theta` satisfies
`(theta H (x ⊗ₜ y) z).toStrongDual w = ⟪x, z⟫_ℂ * ⟪y, w⟫_ℂ` (linear in `z, w`, conjugate-linear
in `x, y`), which is identical to the paper's `⟨z, x⟩ ⟨w, y⟩` under the convention flip; the
matrix-unit relations `e_{ij} e_{kl} = δ_{j,k} e_{il}` and Lemma 3.3 matrix entry formulas hold
identically without conjugation.
-/

@[expose] public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace PaperLib
  PaperLib.OperatorIdeal
open scoped ENNReal NNReal InnerProductSpace TensorProduct ComplexConjugate

namespace Papers.arxiv_2108_13946

/-! ### Core Banach Algebras $\mathcal{K} = S_2(\mathcal{H})$ and $A$ -/

section CoreAlgebras

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Banach $*$-algebra $\mathcal{K} = S_2(\mathcal{H})$ of Hilbert–Schmidt operators on `H`. -/
abbrev HSAlgebra := OperatorIdeal.HilbertSchmidtOp ℂ H H

/-- The Banach algebra $A = \mathcal{K} \otimes^\gamma \mathcal{K}$ (completed projective tensor
square of `HSAlgebra H`). -/
abbrev ProjectiveHSSquare :=
  TauCeti.CompletedProjectiveTensor ℂ (HSAlgebra H) (HSAlgebra H)

end CoreAlgebras

section PureTensorAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical elementary tensor $X \otimes Y \in \mathcal{K} \otimes^\gamma \mathcal{K}$. -/
abbrev pureTensor (X Y : HSAlgebra H) : ProjectiveHSSquare H :=
  ((⟨X ⊗ₜ Y⟩ : TauCeti.ProjectiveTensor ℂ (HSAlgebra H) (HSAlgebra H)) : ProjectiveHSSquare H)

@[grind =]
theorem norm_pureTensor (X Y : HSAlgebra H) :
    ‖pureTensor X Y‖ = ‖X‖ * ‖Y‖ :=
  TauCeti.CompletedProjectiveTensor.norm_coe_tmul X Y

theorem pureTensor_mul_pureTensor (X₁ Y₁ X₂ Y₂ : HSAlgebra H) :
    pureTensor X₁ Y₁ * pureTensor X₂ Y₂ = pureTensor (X₁ * X₂) (Y₁ * Y₂) :=
  TauCeti.CompletedProjectiveTensor.coe_tmul_mul_coe_tmul X₁ X₂ Y₁ Y₂

end PureTensorAPI

/-! ### Matrix Units $e_{ij}$ (Equation 3.1) -/

section MatrixUnits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Matrix unit $e_{ij} = |e_i\rangle\langle e_j| \in \mathcal{K} = S_2(\mathcal{H})$ associated to
an orthonormal basis `e : HilbertBasis ℕ ℂ H`. -/
abbrev matrixUnit (e : HilbertBasis ℕ ℂ H) (i j : ℕ) : HSAlgebra H :=
  HilbertSchmidtOp.matrixUnit e e i j

/-- Orthonormal basis `{e_{ij} : i, j ∈ ℕ}` of `HSAlgebra H`. -/
abbrev matrixUnitBasis (e : HilbertBasis ℕ ℂ H) : HilbertBasis (ℕ × ℕ) ℂ (HSAlgebra H) :=
  HilbertSchmidtOp.matrixUnitHilbertBasis e e

/-- Equation (3.1): $e_{ij} e_{kl} = \delta_{j,k} e_{il}$. -/
theorem matrixUnit_mul (e : HilbertBasis ℕ ℂ H) (i j k l : ℕ) :
    matrixUnit e i j * matrixUnit e k l = if j = k then matrixUnit e i l else 0 :=
  HilbertSchmidtOp.matrixUnit_mul e i j k l

/-- Adjoint relation $e_{ij}^* = e_{ji}$. -/
theorem matrixUnit_star (e : HilbertBasis ℕ ℂ H) (i j : ℕ) :
    star (matrixUnit e i j) = matrixUnit e j i :=
  HilbertSchmidtOp.matrixUnit_star e i j

/-- Each matrix unit $e_{ij}$ has Hilbert–Schmidt norm $1$. -/
theorem norm_matrixUnit (e : HilbertBasis ℕ ℂ H) (i j : ℕ) :
    ‖matrixUnit e i j‖ = 1 := by
  have h := HilbertSchmidtOp.norm_rankOne (𝕜 := ℂ) (e i) (e j)
  rw [e.orthonormal.1 i, e.orthonormal.1 j, mul_one] at h
  exact h

/-- Diagonal elementary tensor $d_n := e_{nn} \otimes e_{nn} \in A$. -/
abbrev diagTensor (e : HilbertBasis ℕ ℂ H) (n : ℕ) : ProjectiveHSSquare H :=
  pureTensor (matrixUnit e n n) (matrixUnit e n n)

/-- Each elementary tensor $e_{ij} \otimes e_{kl}$ has projective norm $1$. -/
theorem norm_pureTensor_matrixUnit (e : HilbertBasis ℕ ℂ H) (i j k l : ℕ) :
    ‖pureTensor (matrixUnit e i j) (matrixUnit e k l)‖ = 1 := by
  rw [norm_pureTensor, norm_matrixUnit, norm_matrixUnit, mul_one]

/-- Each diagonal tensor $e_{nn} \otimes e_{nn}$ has projective norm $1$. -/
theorem norm_diagTensor (e : HilbertBasis ℕ ℂ H) (n : ℕ) :
    ‖diagTensor e n‖ = 1 :=
  norm_pureTensor_matrixUnit e n n n n

end MatrixUnits

/-! ### Natural Identifications: Lemma 3.1, Remark 3.2, and Lemma 3.3 -/

section Identifications

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma 3.1**: Canonical surjective conjugate-linear isometry
$\theta \colon \mathcal{K} \otimes^\gamma \mathcal{K} \to S_1(\mathcal{K}, \mathcal{K}^*)$
satisfying $\theta(x \otimes y)(z)(w) = \langle x, z\rangle \langle y, w\rangle$ (linear in
$z, w$ and conjugate-linear in $x, y$). -/
def theta :
    ProjectiveHSSquare H ≃ₗᵢ⋆[ℂ]
      TraceClassOp ℂ (HSAlgebra H) (ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H)) :=
  OperatorIdeal.projectiveTensorConjEquivTraceClassDual ℂ (HSAlgebra H) (HSAlgebra H)

/-- **Remark 3.2(2)**: Canonical surjective linear isometry
$\vartheta \colon B(\mathcal{K}, \mathcal{K}^*) \to (\mathcal{K} \otimes^\gamma \mathcal{K})^*$
satisfying $\vartheta(f)(x \otimes y) = f(x)(y)$. -/
def vartheta :
    (HSAlgebra H →L[ℂ] StrongDual ℂ (HSAlgebra H)) ≃ₗᵢ[ℂ] StrongDual ℂ (ProjectiveHSSquare H) :=
  TauCeti.CompletedProjectiveTensor.dualEquiv ℂ (HSAlgebra H) (HSAlgebra H)

variable {H}

/-- Evaluation formula for Lemma 3.1 on elementary tensors. -/
@[simp, grind =]
theorem theta_pureTensor_apply (x y z w : HSAlgebra H) :
    ((theta H (pureTensor x y)).toContinuousLinearMap z).toStrongDual w =
      ⟪x, z⟫_ℂ * ⟪y, w⟫_ℂ :=
  OperatorIdeal.projectiveTensorConjEquivTraceClassDual_coe_tmul_apply x z y w

/-- Evaluation formula for Remark 3.2(2) on elementary tensors.
-/
@[simp, grind =]
theorem vartheta_apply_pureTensor (f : HSAlgebra H →L[ℂ] StrongDual ℂ (HSAlgebra H))
    (x y : HSAlgebra H) :
    vartheta H f (pureTensor x y) = f x y :=
  TauCeti.CompletedProjectiveTensor.dualEquiv_apply_coe_tmul f x y

/-- **Remark 3.2(1)**: Matrix entries
$u_{ij,kl} := \theta(u)(e_{kl})(e_{ij})$ associated to $u \in \mathcal{K} \otimes^\gamma
\mathcal{K}$. -/
def matrixEntry (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H) (i j k l : ℕ) : ℂ :=
  ((theta H u).toContinuousLinearMap (matrixUnit e k l)).toStrongDual (matrixUnit e i j)

theorem matrixEntry_def (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H) (i j k l : ℕ) :
    matrixEntry e u i j k l =
      ((theta H u).toContinuousLinearMap (matrixUnit e k l)).toStrongDual (matrixUnit e i j) :=
  rfl

@[simp, grind =]
theorem matrixEntry_zero (e : HilbertBasis ℕ ℂ H) (i j k l : ℕ) :
    matrixEntry e 0 i j k l = 0 := by
  simp [matrixEntry]

@[simp, grind =]
theorem matrixEntry_pureTensor (e : HilbertBasis ℕ ℂ H) (x y : HSAlgebra H) (i j k l : ℕ) :
    matrixEntry e (pureTensor x y) i j k l =
      ⟪x, matrixUnit e k l⟫_ℂ * ⟪y, matrixUnit e i j⟫_ℂ :=
  theta_pureTensor_apply x y (matrixUnit e k l) (matrixUnit e i j)

theorem matrixEntry_add (e : HilbertBasis ℕ ℂ H) (u v : ProjectiveHSSquare H) (i j k l : ℕ) :
    matrixEntry e (u + v) i j k l = matrixEntry e u i j k l + matrixEntry e v i j k l := by
  simp [matrixEntry, map_add]

theorem matrixEntry_smul (e : HilbertBasis ℕ ℂ H) (c : ℂ) (u : ProjectiveHSSquare H)
    (i j k l : ℕ) :
    matrixEntry e (c • u) i j k l = starRingEnd ℂ c * matrixEntry e u i j k l := by
  simp [matrixEntry, map_smulₛₗ]

/-- The matrix entry map `u ↦ u_{ij,kl}` is continuous on `ProjectiveHSSquare H`. -/
theorem continuous_matrixEntry (e : HilbertBasis ℕ ℂ H) (i j k l : ℕ) :
    Continuous (fun u : ProjectiveHSSquare H ↦ matrixEntry e u i j k l) := by
  have h1 : Continuous (fun u : ProjectiveHSSquare H ↦ theta H u) :=
    (theta H).continuous
  have h2 : Continuous (fun T : TraceClassOp ℂ (HSAlgebra H)
      (ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H)) ↦ T.toContinuousLinearMap) := by
    have hL := (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge (HSAlgebra H)
        (ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H)))).continuous
    refine hL.congr fun T ↦ ?_
    exact TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply T
  have h3 : Continuous (fun T : HSAlgebra H →L[ℂ]
      ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H) ↦ T (matrixUnit e k l)) :=
    (ContinuousLinearMap.apply ℂ _ (matrixUnit e k l)).continuous
  have h4 : Continuous (fun f : ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H) ↦
      f.toStrongDual (matrixUnit e i j)) := by
    have hD : Continuous (fun f : ContinuousLinearMap.HilbertDual ℂ (HSAlgebra H) ↦
        f.toStrongDual) :=
      ContinuousLinearMap.HilbertDual.toStrongDualEquiv.continuous.congr fun f ↦
        ContinuousLinearMap.HilbertDual.toStrongDualEquiv_apply f
    exact (ContinuousLinearMap.apply ℂ ℂ (matrixUnit e i j)).continuous.comp hD
  exact h4.comp (h3.comp (h2.comp h1))

/-- **Lemma 3.3**: For every $u \in \mathcal{K} \otimes^\gamma
\mathcal{K}$ and $m, n \in \mathbb{N}$, the matrix of $v = (e_{mn} \otimes e_{mn}) \cdot u$
satisfies:
- $v_{ij,kl} = 0$ whenever $i \ne m$ or $k \ne m$, and
- $v_{mj,ml} = u_{nj,nl}$ for all $j, l \in \mathbb{N}$. -/
theorem matrixEntry_left_mul_matrixUnit (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H)
    (m n i j k l : ℕ) :
    matrixEntry e (pureTensor (matrixUnit e m n) (matrixUnit e m n) * u) i j k l =
      if i = m ∧ k = m then matrixEntry e u n j n l else 0 := by
  obtain ⟨x, y, hu, -, -⟩ := TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt
    u (lt_add_one ‖u‖)
  have hmul : HasSum
      (fun r ↦ pureTensor (matrixUnit e m n * x r) (matrixUnit e m n * y r))
      (pureTensor (matrixUnit e m n) (matrixUnit e m n) * u) := by
    have hL := hu.map (ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H)
      (pureTensor (matrixUnit e m n) (matrixUnit e m n)))
      (ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H)
        (pureTensor (matrixUnit e m n) (matrixUnit e m n))).continuous
    simpa only [Function.comp_def, ContinuousLinearMap.mul_apply',
      pureTensor_mul_pureTensor] using hL
  have hterm (r : ℕ) :
      matrixEntry e (pureTensor (matrixUnit e m n * x r) (matrixUnit e m n * y r)) i j k l =
        if i = m ∧ k = m then matrixEntry e (pureTensor (x r) (y r)) n j n l else 0 := by
    rw [matrixEntry_pureTensor, matrixEntry_pureTensor]
    have hx : ⟪matrixUnit e m n * x r, matrixUnit e k l⟫_ℂ =
        if k = m then ⟪x r, matrixUnit e n l⟫_ℂ else 0 := by
      have h1 : ⟪matrixUnit e m n * x r, matrixUnit e k l⟫_ℂ =
          ⟪x r, star (matrixUnit e m n) * matrixUnit e k l⟫_ℂ := by
        rw [← inner_conj_symm, HilbertSchmidtOp.inner_mul_right, inner_conj_symm]
      rw [h1, matrixUnit_star, matrixUnit_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hmk : m ≠ k := Ne.symm hkm
        simp [hkm, hmk]
    have hy : ⟪matrixUnit e m n * y r, matrixUnit e i j⟫_ℂ =
        if i = m then ⟪y r, matrixUnit e n j⟫_ℂ else 0 := by
      have h1 : ⟪matrixUnit e m n * y r, matrixUnit e i j⟫_ℂ =
          ⟪y r, star (matrixUnit e m n) * matrixUnit e i j⟫_ℂ := by
        rw [← inner_conj_symm, HilbertSchmidtOp.inner_mul_right, inner_conj_symm]
      rw [h1, matrixUnit_star, matrixUnit_mul]
      by_cases him : i = m
      · subst him; simp
      · have hmi : m ≠ i := Ne.symm him
        simp [him, hmi]
    rw [hx, hy]
    by_cases him : i = m <;> by_cases hkm : k = m <;> simp [him, hkm]
  have hsumL : HasSum (fun r ↦ matrixEntry e (pureTensor (matrixUnit e m n * x r)
      (matrixUnit e m n * y r)) i j k l)
      (matrixEntry e (pureTensor (matrixUnit e m n) (matrixUnit e m n) * u) i j k l) := by
    let f : ProjectiveHSSquare H →+ ℂ :=
      { toFun := fun v ↦ matrixEntry e v i j k l
        map_zero' := by simp [matrixEntry]
        map_add' := fun v₁ v₂ ↦ matrixEntry_add e v₁ v₂ i j k l }
    exact hmul.map f (continuous_matrixEntry e i j k l)
  have hsumR : HasSum (fun r ↦ if i = m ∧ k = m then
        matrixEntry e (pureTensor (x r) (y r)) n j n l else 0)
      (if i = m ∧ k = m then matrixEntry e u n j n l else 0) := by
    split_ifs with h
    · let f : ProjectiveHSSquare H →+ ℂ :=
        { toFun := fun v ↦ matrixEntry e v n j n l
          map_zero' := by simp [matrixEntry]
          map_add' := fun v₁ v₂ ↦ matrixEntry_add e v₁ v₂ n j n l }
      exact hu.map f (continuous_matrixEntry e n j n l)
    · exact hasSum_zero
  simp_rw [hterm] at hsumL
  exact hsumL.unique hsumR

/-- Corollary of Lemma 3.3: zero off-block entries. -/
theorem matrixEntry_left_mul_matrixUnit_eq_zero (e : HilbertBasis ℕ ℂ H)
    (u : ProjectiveHSSquare H) (m n i j k l : ℕ) (h : i ≠ m ∨ k ≠ m) :
    matrixEntry e (pureTensor (matrixUnit e m n) (matrixUnit e m n) * u) i j k l = 0 := by
  rw [matrixEntry_left_mul_matrixUnit]
  have hnot : ¬ (i = m ∧ k = m) := fun ⟨hi, hk⟩ ↦ h.elim (fun h1 ↦ h1 hi) (fun h2 ↦ h2 hk)
  simp [hnot]

/-- Corollary of Lemma 3.3: on-block shifted entries. -/
theorem matrixEntry_left_mul_matrixUnit_diag (e : HilbertBasis ℕ ℂ H)
    (u : ProjectiveHSSquare H) (m n j l : ℕ) :
    matrixEntry e (pureTensor (matrixUnit e m n) (matrixUnit e m n) * u) m j m l =
      matrixEntry e u n j n l := by
  simp [matrixEntry_left_mul_matrixUnit]

/-- Right-multiplication counterpart of Lemma 3.3 (used in Remark 3.10):
for $v = u \cdot (e_{mn} \otimes e_{mn})$, $v_{ij,kl} = 0$ if $j \ne n$ or $l \ne n$, and
$v_{in,kn} = u_{im,km}$. -/
theorem matrixEntry_right_mul_matrixUnit (e : HilbertBasis ℕ ℂ H) (u : ProjectiveHSSquare H)
    (m n i j k l : ℕ) :
    matrixEntry e (u * pureTensor (matrixUnit e m n) (matrixUnit e m n)) i j k l =
      if j = n ∧ l = n then matrixEntry e u i m k m else 0 := by
  obtain ⟨x, y, hu, -, -⟩ := TauCeti.CompletedProjectiveTensor.exists_hasSum_tmul_of_norm_lt
    u (lt_add_one ‖u‖)
  have hmul : HasSum
      (fun r ↦ pureTensor (x r * matrixUnit e m n) (y r * matrixUnit e m n))
      (u * pureTensor (matrixUnit e m n) (matrixUnit e m n)) := by
    have hR := hu.map ((ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H)).flip
      (pureTensor (matrixUnit e m n) (matrixUnit e m n)))
      ((ContinuousLinearMap.mul ℂ (ProjectiveHSSquare H)).flip
        (pureTensor (matrixUnit e m n) (matrixUnit e m n))).continuous
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', pureTensor_mul_pureTensor] using hR
  have hterm (r : ℕ) :
      matrixEntry e (pureTensor (x r * matrixUnit e m n) (y r * matrixUnit e m n)) i j k l =
        if j = n ∧ l = n then matrixEntry e (pureTensor (x r) (y r)) i m k m else 0 := by
    rw [matrixEntry_pureTensor, matrixEntry_pureTensor]
    have hx : ⟪x r * matrixUnit e m n, matrixUnit e k l⟫_ℂ =
        if l = n then ⟪x r, matrixUnit e k m⟫_ℂ else 0 := by
      have h1 : ⟪x r * matrixUnit e m n, matrixUnit e k l⟫_ℂ =
          ⟪x r, matrixUnit e k l * star (matrixUnit e m n)⟫_ℂ := by
        rw [← inner_conj_symm, HilbertSchmidtOp.inner_mul_left, inner_conj_symm]
      rw [h1, matrixUnit_star, matrixUnit_mul]
      split_ifs with hln
      · rfl
      · rw [inner_zero_right]
    have hy : ⟪y r * matrixUnit e m n, matrixUnit e i j⟫_ℂ =
        if j = n then ⟪y r, matrixUnit e i m⟫_ℂ else 0 := by
      have h1 : ⟪y r * matrixUnit e m n, matrixUnit e i j⟫_ℂ =
          ⟪y r, matrixUnit e i j * star (matrixUnit e m n)⟫_ℂ := by
        rw [← inner_conj_symm, HilbertSchmidtOp.inner_mul_left, inner_conj_symm]
      rw [h1, matrixUnit_star, matrixUnit_mul]
      split_ifs with hjn
      · rfl
      · rw [inner_zero_right]
    rw [hx, hy]
    by_cases hjn : j = n <;> by_cases hln : l = n <;> simp [hjn, hln]
  have hsumL : HasSum (fun r ↦ matrixEntry e (pureTensor (x r * matrixUnit e m n)
      (y r * matrixUnit e m n)) i j k l)
      (matrixEntry e (u * pureTensor (matrixUnit e m n) (matrixUnit e m n)) i j k l) := by
    let f : ProjectiveHSSquare H →+ ℂ :=
      { toFun := fun v ↦ matrixEntry e v i j k l
        map_zero' := by simp [matrixEntry]
        map_add' := fun v₁ v₂ ↦ matrixEntry_add e v₁ v₂ i j k l }
    exact hmul.map f (continuous_matrixEntry e i j k l)
  have hsumR : HasSum (fun r ↦ if j = n ∧ l = n then
        matrixEntry e (pureTensor (x r) (y r)) i m k m else 0)
      (if j = n ∧ l = n then matrixEntry e u i m k m else 0) := by
    split_ifs with h
    · let f : ProjectiveHSSquare H →+ ℂ :=
        { toFun := fun v ↦ matrixEntry e v i m k m
          map_zero' := by simp [matrixEntry]
          map_add' := fun v₁ v₂ ↦ matrixEntry_add e v₁ v₂ i m k m }
      exact hu.map f (continuous_matrixEntry e i m k m)
    · exact hasSum_zero
  simp_rw [hterm] at hsumL
  exact hsumL.unique hsumR

end Identifications

end Papers.arxiv_2108_13946
