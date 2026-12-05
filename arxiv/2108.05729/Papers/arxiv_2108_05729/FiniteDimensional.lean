/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Muthukumar, Jaydeb Sarkar, "Model spaces
   invariant under composition operators", arXiv:2108.05729, https://arxiv.org/abs/2108.05729,
   DOI: https://doi.org/10.4153/s0008439522000236. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import Papers.arxiv_2108_05729.BeurlingInvariant

/-!
# Finite-Dimensional Model Spaces Invariant Under Composition Operators

Structure and composition-operator invariance of finite-dimensional model spaces
$\mathcal{Q}_\theta = H^2(\mathbb{D}) \ominus \theta H^2(\mathbb{D})$ on the Hardy space,
formalizing Section 3 and the affine/Möbius examples from Section 1 of P. Muthukumar and
Jaydeb Sarkar, *Model spaces invariant under composition operators* (`arXiv:2108.05729v1`).

## Main declarations

- `Papers.arxiv_2108_05729.singlePoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.isInnerMultiplier_singlePoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.isBlaschkeMultiplier_singlePoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.innerDiskFunction_singlePoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.finrank_innerModelSpace_singlePoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.mem_innerModelSpace_singlePoleBlaschkeMultiplier_iff`.
- `Papers.arxiv_2108_05729.multiPoleBlaschkeTuple`,
  `Papers.arxiv_2108_05729.multiPoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.innerDiskFunction_multiPoleBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.multiPoleModelSpaceBasis`,
  `Papers.arxiv_2108_05729.coe_multiPoleModelSpaceBasis`,
  `Papers.arxiv_2108_05729.finrank_innerModelSpace_multiPoleBlaschkeMultiplier`.
- `Papers.arxiv_2108_05729.norm_add_norm_le_one_of_affine_mapsTo_ball`.
- `Papers.arxiv_2108_05729.innerModelSpace_singlePole_zero_mem_operatorLat_iff`,
  `Papers.arxiv_2108_05729.innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff`,
  `Papers.arxiv_2108_05729.innerModelSpace_singlePoleBlaschkeMultiplier_mem_operatorLat_iff`.
- `Papers.arxiv_2108_05729.innerModelSpace_singlePole_zero_one_eq_span`,
  `Papers.arxiv_2108_05729.innerModelSpace_singlePole_zero_one_mem_operatorLat`.
- `Papers.arxiv_2108_05729.originAndPointBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.innerDiskFunction_originAndPointBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.innerModelSpace_originAndPointBlaschkeMultiplier_eq_span`,
  `Papers.arxiv_2108_05729.finrank_innerModelSpace_originAndPointBlaschkeMultiplier`,
  `Papers.arxiv_2108_05729.denom_ne_zero_of_mobius_originAndPoint_mapsTo_ball`,
  `Papers.arxiv_2108_05729.innerModelSpace_originAndPointBlaschkeMultiplier_mem_operatorLat_iff`.

## Source correspondence

- `main.tex` (`arXiv:2108.05729v1`):
  - Section 1 (`\label{eqn: sect 1}`, lines 180–190): `norm_add_norm_le_one_of_affine_mapsTo_ball`.
  - Section 3 (`\label{Mjay2-sec4}`, lines 303–312): `multiPoleBlaschkeTuple`,
    `multiPoleBlaschkeMultiplier`, `innerDiskFunction_multiPoleBlaschkeMultiplier`,
    `multiPoleModelSpaceBasis`, `coe_multiPoleModelSpaceBasis`,
    `finrank_innerModelSpace_multiPoleBlaschkeMultiplier`.
  - Theorem 3.1 (`\label{affine}`, lines 315–379): `singlePoleBlaschkeMultiplier`,
    `mem_innerModelSpace_singlePoleBlaschkeMultiplier_iff`,
    `innerModelSpace_singlePole_zero_mem_operatorLat_iff`,
    `innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff`,
    `innerModelSpace_singlePoleBlaschkeMultiplier_mem_operatorLat_iff`.
  - Remark 3.2 (`\label{constant}`, lines 383–385): `innerModelSpace_singlePole_zero_one_eq_span`,
    `innerModelSpace_singlePole_zero_one_mem_operatorLat`.
  - Example 3.4 (`\label{example:1}`, lines 403–417):
    `originAndPointBlaschkeMultiplier`, `innerModelSpace_originAndPointBlaschkeMultiplier_eq_span`,
    `finrank_innerModelSpace_originAndPointBlaschkeMultiplier`,
    `denom_ne_zero_of_mobius_originAndPoint_mapsTo_ball`,
    `innerModelSpace_originAndPointBlaschkeMultiplier_mem_operatorLat_iff`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Real Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial

namespace Papers.arxiv_2108_05729

/-! ### Private Helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev LinfT := Lp ℂ ∞ μT

private lemma ext_diskFunction {x y : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ y,
    TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz,
    sub_self]

private lemma toeplitz_mul_of_mem {a b : LinfT}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (hb : b ∈ TauCeti.hardyMultiplierAlgebra) :
    TauCeti.toeplitz (a * b) = (TauCeti.toeplitz a).comp (TauCeti.toeplitz b) := by
  have hab : a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : TauCeti.hardyMultiplierAlgebra) : LinfT) := rfl
  rw [hab, ← TauCeti.hardyMultiplierHom_apply, map_mul, ContinuousLinearMap.mul_def,
    TauCeti.hardyMultiplierHom_apply, TauCeti.hardyMultiplierHom_apply]

private def blaschkeFactorPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg a),
      div_self (norm_pos_iff.mpr ha0).ne']⟩

private lemma normalizedBlaschkeFactor_eq_phase_mul (a w : ℂ) :
    Complex.normalizedBlaschkeFactor a w =
      (blaschkeFactorPhase a : ℂ) * Complex.blaschkeFactor a w := by
  by_cases ha0 : a = 0
  · simp [Complex.normalizedBlaschkeFactor_def, blaschkeFactorPhase, ha0,
      Complex.blaschkeFactor_def]
  · simp only [Complex.normalizedBlaschkeFactor_def, blaschkeFactorPhase, ha0, ↓reduceIte,
      ↓reduceDIte, Complex.blaschkeFactor_def]; ring

private lemma isBlaschkeMultiplier_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.IsBlaschkeMultiplier (TauCeti.blaschkeBoundaryMultiplier σ hσ) := by
  rw [TauCeti.isBlaschkeMultiplier_iff]
  let P : Circle := ∏ i : Fin q, blaschkeFactorPhase (σ i)
  refine ⟨TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier σ hσ,
    Fin q, inferInstance, P⁻¹, σ, Complex.isBlaschkeSeq_of_finite hσ, fun w hw ↦ ?_⟩
  rw [← innerDiskFunction_def, innerDiskFunction_blaschkeBoundaryMultiplier σ hσ hw,
    Complex.finiteBlaschkeProd_apply, Complex.blaschkeSeqMap_def, tprod_fintype]
  have hprod : ∏ i : Fin q, Complex.normalizedBlaschkeFactor (σ i) w =
      (P : ℂ) * ∏ i : Fin q, Complex.blaschkeFactor (σ i) w := by
    rw [show (P : ℂ) = ∏ i : Fin q, (blaschkeFactorPhase (σ i) : ℂ) from
        map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ normalizedBlaschkeFactor_eq_phase_mul (σ i) w
  rw [hprod, Circle.coe_inv, ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero P), one_mul]

private lemma inner_toeplitz_of_isInnerMultiplier {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ)
    (x y : TauCeti.HardySpace) :
    ⟪TauCeti.toeplitz θ x, TauCeti.toeplitz θ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  ({ toLinearMap := (TauCeti.toeplitz θ).toLinearMap
     norm_map' := TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ } :
      TauCeti.HardySpace →ₗᵢ[ℂ] TauCeti.HardySpace).inner_map_map x y

private lemma innerModelSpace_le_mul_right {θ₁ θ₂ : LinfT}
    (h₁ : θ₁ ∈ TauCeti.hardyMultiplierAlgebra) (h₂ : θ₂ ∈ TauCeti.hardyMultiplierAlgebra) :
    innerModelSpace θ₁ ≤ innerModelSpace (θ₁ * θ₂) := fun _ hf ↦
  mem_innerModelSpace_iff.mpr fun g ↦ by
    rw [toeplitz_mul_of_mem h₁ h₂, ContinuousLinearMap.comp_apply]
    exact mem_innerModelSpace_iff.mp hf (TauCeti.toeplitz θ₂ g)

private def innerModelSpaceMulEquiv {θ₁ θ₂ : LinfT}
    (h₁ : TauCeti.IsInnerMultiplier θ₁) (h₂ : TauCeti.IsInnerMultiplier θ₂) :
    (innerModelSpace θ₁ × innerModelSpace θ₂) ≃ₗ[ℂ] innerModelSpace (θ₁ * θ₂) := by
  have hmem₂ (v : innerModelSpace θ₂) :
      TauCeti.toeplitz θ₁ v.1 ∈ innerModelSpace (θ₁ * θ₂) :=
    mem_innerModelSpace_iff.mpr fun g ↦ by
      rw [toeplitz_mul_of_mem h₁.mem_hardyMultiplierAlgebra h₂.mem_hardyMultiplierAlgebra,
        ContinuousLinearMap.comp_apply, inner_toeplitz_of_isInnerMultiplier h₁]
      exact mem_innerModelSpace_iff.mp v.2 g
  let Φ : (innerModelSpace θ₁ × innerModelSpace θ₂) →ₗ[ℂ] innerModelSpace (θ₁ * θ₂) :=
    { toFun := fun p ↦ ⟨p.1.1 + TauCeti.toeplitz θ₁ p.2.1,
        Submodule.add_mem _ (innerModelSpace_le_mul_right h₁.mem_hardyMultiplierAlgebra
          h₂.mem_hardyMultiplierAlgebra p.1.2) (hmem₂ p.2)⟩
      map_add' := fun p q ↦ Subtype.ext <| by
        change (p.1.1 + q.1.1) + TauCeti.toeplitz θ₁ (p.2.1 + q.2.1) =
          (p.1.1 + TauCeti.toeplitz θ₁ p.2.1) + (q.1.1 + TauCeti.toeplitz θ₁ q.2.1)
        rw [map_add]; abel
      map_smul' := fun c p ↦ Subtype.ext <| by
        change c • p.1.1 + TauCeti.toeplitz θ₁ (c • p.2.1) =
          c • (p.1.1 + TauCeti.toeplitz θ₁ p.2.1)
        rw [map_smul, smul_add] }
  refine LinearEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    have hsum : u.1 + TauCeti.toeplitz θ₁ v.1 = 0 := congrArg Subtype.val huv
    have hv0 : v.1 = 0 := by
      have h0 : ⟪TauCeti.toeplitz θ₁ v.1, u.1 + TauCeti.toeplitz θ₁ v.1⟫_ℂ = 0 := by
        rw [hsum, inner_zero_right]
      rwa [inner_add_right, mem_innerModelSpace_iff.mp u.2 v.1, zero_add,
        inner_toeplitz_of_isInnerMultiplier h₁, inner_self_eq_zero] at h0
    exact Prod.ext (Subtype.ext (by simpa [hv0] using hsum)) (Subtype.ext hv0)
  · rintro ⟨f, hf⟩
    have : CompleteSpace (beurlingSubspace θ₁) := (isClosed_beurlingSubspace h₁).completeSpace_coe
    obtain ⟨w, hw, u, hu_orth, rfl⟩ := (beurlingSubspace θ₁).exists_add_mem_mem_orthogonal f
    have hu : u ∈ innerModelSpace θ₁ := by rwa [innerModelSpace_def]
    obtain ⟨v, rfl⟩ := mem_beurlingSubspace_iff.mp hw
    have hv_mem : TauCeti.toeplitz θ₁ v ∈ innerModelSpace (θ₁ * θ₂) := by
      simpa [add_sub_cancel_right] using Submodule.sub_mem (innerModelSpace (θ₁ * θ₂)) hf
        (innerModelSpace_le_mul_right h₁.mem_hardyMultiplierAlgebra
          h₂.mem_hardyMultiplierAlgebra hu)
    have hv : v ∈ innerModelSpace θ₂ := mem_innerModelSpace_iff.mpr fun g ↦ by
      rw [← inner_toeplitz_of_isInnerMultiplier h₁, ← ContinuousLinearMap.comp_apply,
        ← toeplitz_mul_of_mem h₁.mem_hardyMultiplierAlgebra h₂.mem_hardyMultiplierAlgebra]
      exact mem_innerModelSpace_iff.mp hv_mem g
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext (add_comm u _)⟩

/-! ### Single-Pole Repeated Blaschke Multipliers -/

section SinglePole

/-- The boundary $L^\infty(\mathbb{T})$ inner multiplier associated to the $n$-fold single-pole
Blaschke product $\theta_{\alpha, n}(z) = ((z - \alpha) / (1 - \overline{\alpha} z))^n$ for
$\alpha \in B(0, 1)$ and $n \in \mathbb{N}$. -/
def singlePoleBlaschkeMultiplier (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  TauCeti.blaschkeBoundaryMultiplier (TauCeti.repeatTuple (fun _ : Fin 1 ↦ α) n)
    (TauCeti.repeatTuple_mem_ball (fun _ ↦ hα) n)

/-- Explicit formula for `Papers.arxiv_2108_05729.singlePoleBlaschkeMultiplier`. -/
theorem singlePoleBlaschkeMultiplier_def (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    singlePoleBlaschkeMultiplier α hα n =
      TauCeti.blaschkeBoundaryMultiplier (TauCeti.repeatTuple (fun _ : Fin 1 ↦ α) n)
        (TauCeti.repeatTuple_mem_ball (fun _ ↦ hα) n) := (rfl)

/-- `singlePoleBlaschkeMultiplier α hα n` is an inner multiplier on `UnitAddCircle`. -/
theorem isInnerMultiplier_singlePoleBlaschkeMultiplier {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) : TauCeti.IsInnerMultiplier (singlePoleBlaschkeMultiplier α hα n) := by
  rw [singlePoleBlaschkeMultiplier_def]
  exact TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _

/-- `singlePoleBlaschkeMultiplier α hα n` is a Blaschke multiplier on `UnitAddCircle`. -/
theorem isBlaschkeMultiplier_singlePoleBlaschkeMultiplier {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) : TauCeti.IsBlaschkeMultiplier (singlePoleBlaschkeMultiplier α hα n) := by
  rw [singlePoleBlaschkeMultiplier_def]; exact isBlaschkeMultiplier_blaschkeBoundaryMultiplier _ _

/-- Closed-form disk function of `singlePoleBlaschkeMultiplier α hα n` on $B(0, 1)$:
$z \mapsto ((z - \alpha) / (1 - \overline{\alpha} z))^n$. -/
theorem innerDiskFunction_singlePoleBlaschkeMultiplier {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (singlePoleBlaschkeMultiplier α hα n) z =
      ((z - α) / (1 - starRingEnd ℂ α * z)) ^ n := by
  rw [singlePoleBlaschkeMultiplier_def, innerDiskFunction_blaschkeBoundaryMultiplier _ _ hz,
    TauCeti.finiteBlaschkeProd_repeatTuple, Complex.finiteBlaschkeProd_apply, Fin.prod_univ_one,
    Complex.blaschkeFactor_def]

private lemma moduleFinite_innerModelSpace_singlePole {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    Module.Finite ℂ (innerModelSpace (singlePoleBlaschkeMultiplier α hα n)) := by
  rw [singlePoleBlaschkeMultiplier_def, innerModelSpace_blaschkeBoundaryMultiplier]
  exact Module.Finite.of_basis (TauCeti.modelSpaceRepeatTupleBasis (fun _ : Fin 1 ↦ hα)
    (fun i j _ ↦ Subsingleton.elim i j) n)

private lemma moduleFree_innerModelSpace_singlePole {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    Module.Free ℂ (innerModelSpace (singlePoleBlaschkeMultiplier α hα n)) := by
  rw [singlePoleBlaschkeMultiplier_def, innerModelSpace_blaschkeBoundaryMultiplier]
  exact Module.Free.of_basis (TauCeti.modelSpaceRepeatTupleBasis (fun _ : Fin 1 ↦ hα)
    (fun i j _ ↦ Subsingleton.elim i j) n)

/-- The complex dimension of the model space $\mathcal{Q}_{\theta_{\alpha, n}}$ is $n$. -/
theorem finrank_innerModelSpace_singlePoleBlaschkeMultiplier {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    Module.finrank ℂ (innerModelSpace (singlePoleBlaschkeMultiplier α hα n)) = n := by
  rw [singlePoleBlaschkeMultiplier_def, innerModelSpace_blaschkeBoundaryMultiplier,
    TauCeti.finrank_modelSpace_repeatTuple (fun _ : Fin 1 ↦ hα)
      (fun i j _ ↦ Subsingleton.elim i j), one_mul]

/-- Rational characterization of the single-pole model space $\mathcal{Q}_{\theta_{\alpha, n}}$:
$f \in \mathcal{Q}_{\theta_{\alpha, n}}$ if and only if its disk function on $B(0, 1)$ equals
$P(z) / (1 - \overline{\alpha} z)^n$ for some polynomial $P \in \mathbb{C}[X]$ of degree strictly
less than $n$. -/
theorem mem_innerModelSpace_singlePoleBlaschkeMultiplier_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} {f : TauCeti.HardySpace} :
    f ∈ innerModelSpace (singlePoleBlaschkeMultiplier α hα n) ↔
      ∃ P : ℂ[X], P.degree < (n : WithBot ℕ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f.diskFunction z = P.eval z / (1 - starRingEnd ℂ α * z) ^ n := by
  rw [singlePoleBlaschkeMultiplier_def, innerModelSpace_blaschkeBoundaryMultiplier,
    TauCeti.mem_modelSpace_repeatTuple_iff_exists_poly (fun _ : Fin 1 ↦ hα)
      (fun i j _ ↦ Subsingleton.elim i j) f]; simp

end SinglePole

/-! ### General Finite-Blaschke Model Space Basis and Dimension -/

section MultiPole

/-- Flatten poles `α : Fin m → ℂ` with multiplicities `mult : Fin m → ℕ` into a finite tuple of
length `∑ i, mult i` via `finSigmaFinEquiv`. -/
def multiPoleBlaschkeTuple {m : ℕ} (α : Fin m → ℂ) (mult : Fin m → ℕ) :
    Fin (∑ i, mult i) → ℂ := fun idx ↦ α (finSigmaFinEquiv.symm idx).1

/-- Explicit formula for `Papers.arxiv_2108_05729.multiPoleBlaschkeTuple`. -/
theorem multiPoleBlaschkeTuple_def {m : ℕ} (α : Fin m → ℂ) (mult : Fin m → ℕ) :
    multiPoleBlaschkeTuple α mult = fun idx ↦ α (finSigmaFinEquiv.symm idx).1 := (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2108_05729.multiPoleBlaschkeTuple`. -/
@[simp, grind =]
theorem multiPoleBlaschkeTuple_apply {m : ℕ} (α : Fin m → ℂ) (mult : Fin m → ℕ)
    (idx : Fin (∑ i, mult i)) :
    multiPoleBlaschkeTuple α mult idx = α (finSigmaFinEquiv.symm idx).1 := (rfl)

/-- Every entry of `multiPoleBlaschkeTuple α mult` lies in $B(0, 1)$ when every `α i` does. -/
theorem multiPoleBlaschkeTuple_mem_ball {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    ∀ idx : Fin (∑ i, mult i), multiPoleBlaschkeTuple α mult idx ∈ Metric.ball (0 : ℂ) 1 :=
  fun idx ↦ hα (finSigmaFinEquiv.symm idx).1

/-- The boundary $L^\infty(\mathbb{T})$ inner multiplier associated to the finite Blaschke product
$\prod_{i=1}^m ((z - \alpha_i) / (1 - \overline{\alpha_i} z))^{\mathrm{mult}_i}$. -/
def multiPoleBlaschkeMultiplier {m : ℕ} (α : Fin m → ℂ) (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1)
    (mult : Fin m → ℕ) : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  TauCeti.blaschkeBoundaryMultiplier (multiPoleBlaschkeTuple α mult)
    (multiPoleBlaschkeTuple_mem_ball hα mult)

/-- Explicit formula for `Papers.arxiv_2108_05729.multiPoleBlaschkeMultiplier`. -/
theorem multiPoleBlaschkeMultiplier_def {m : ℕ} (α : Fin m → ℂ)
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    multiPoleBlaschkeMultiplier α hα mult =
      TauCeti.blaschkeBoundaryMultiplier (multiPoleBlaschkeTuple α mult)
        (multiPoleBlaschkeTuple_mem_ball hα mult) := (rfl)

/-- `multiPoleBlaschkeMultiplier α hα mult` is an inner multiplier on `UnitAddCircle`. -/
theorem isInnerMultiplier_multiPoleBlaschkeMultiplier {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    TauCeti.IsInnerMultiplier (multiPoleBlaschkeMultiplier α hα mult) := by
  rw [multiPoleBlaschkeMultiplier_def]
  exact TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _

/-- `multiPoleBlaschkeMultiplier α hα mult` is a Blaschke multiplier on `UnitAddCircle`. -/
theorem isBlaschkeMultiplier_multiPoleBlaschkeMultiplier {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    TauCeti.IsBlaschkeMultiplier (multiPoleBlaschkeMultiplier α hα mult) := by
  rw [multiPoleBlaschkeMultiplier_def]; exact isBlaschkeMultiplier_blaschkeBoundaryMultiplier _ _

/-- Closed-form disk function of `multiPoleBlaschkeMultiplier α hα mult` on $B(0, 1)$:
$z \mapsto \prod_{i=1}^m ((z - \alpha_i) / (1 - \overline{\alpha_i} z))^{\mathrm{mult}_i}$. -/
theorem innerDiskFunction_multiPoleBlaschkeMultiplier {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (multiPoleBlaschkeMultiplier α hα mult) z =
      ∏ i : Fin m, ((z - α i) / (1 - starRingEnd ℂ (α i) * z)) ^ mult i := by
  rw [multiPoleBlaschkeMultiplier_def, innerDiskFunction_blaschkeBoundaryMultiplier _ _ hz,
    Complex.finiteBlaschkeProd_apply]
  calc ∏ idx : Fin (∑ i, mult i), Complex.blaschkeFactor (multiPoleBlaschkeTuple α mult idx) z
      = ∏ p : Σ i : Fin m, Fin (mult i), Complex.blaschkeFactor (α p.1) z :=
        Fintype.prod_equiv finSigmaFinEquiv.symm _ _ fun _ ↦ rfl
    _ = ∏ i : Fin m, ∏ _ : Fin (mult i), Complex.blaschkeFactor (α i) z := Fintype.prod_sigma _
    _ = ∏ i : Fin m, ((z - α i) / (1 - starRingEnd ℂ (α i) * z)) ^ mult i :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.blaschkeFactor_def]

private lemma isInnerMultiplier_finset_prod {ι : Type*} (s : Finset ι) (θ : ι → LinfT)
    (hθ : ∀ i ∈ s, TauCeti.IsInnerMultiplier (θ i)) :
    TauCeti.IsInnerMultiplier (∏ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TauCeti.isInnerMultiplier_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hθ a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hθ i (Finset.mem_insert_of_mem hi))

private lemma innerDiskFunction_finset_prod {ι : Type*} (s : Finset ι) (θ : ι → LinfT)
    (hθ : ∀ i ∈ s, θ i ∈ TauCeti.hardyMultiplierAlgebra)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (∏ i ∈ s, θ i) w = ∏ i ∈ s, innerDiskFunction (θ i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, innerDiskFunction_mul (hθ a (Finset.mem_insert_self a s))
      (prod_mem fun i hi ↦ hθ i (Finset.mem_insert_of_mem hi)) hw,
      ih (fun i hi ↦ hθ i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

private lemma multiPoleBlaschkeMultiplier_eq_prod {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    multiPoleBlaschkeMultiplier α hα mult =
      ∏ i : Fin m, singlePoleBlaschkeMultiplier (α i) (hα i) (mult i) := by
  refine eq_of_eqOn_innerDiskFunction
    (isInnerMultiplier_multiPoleBlaschkeMultiplier hα mult).mem_hardyMultiplierAlgebra
    (prod_mem fun i _ ↦
      (isInnerMultiplier_singlePoleBlaschkeMultiplier (hα i) (mult i)).mem_hardyMultiplierAlgebra)
    fun z hz ↦ ?_
  rw [innerDiskFunction_multiPoleBlaschkeMultiplier hα mult hz,
    innerDiskFunction_finset_prod Finset.univ _ (fun i _ ↦
      (isInnerMultiplier_singlePoleBlaschkeMultiplier (hα i) (mult i)).mem_hardyMultiplierAlgebra)
      hz]
  exact Finset.prod_congr rfl fun i _ ↦
    (innerDiskFunction_singlePoleBlaschkeMultiplier (hα i) (mult i) hz).symm

private lemma moduleFinite_and_finrank_finset_prod {ι : Type*} (s : Finset ι) (θ : ι → LinfT)
    (hθ : ∀ i ∈ s, TauCeti.IsInnerMultiplier (θ i))
    (hfin : ∀ i ∈ s, Module.Finite ℂ (innerModelSpace (θ i)))
    (hfree : ∀ i ∈ s, Module.Free ℂ (innerModelSpace (θ i))) :
    Module.Finite ℂ (innerModelSpace (∏ i ∈ s, θ i)) ∧
      Module.Free ℂ (innerModelSpace (∏ i ∈ s, θ i)) ∧
      Module.finrank ℂ (innerModelSpace (∏ i ∈ s, θ i)) =
        ∑ i ∈ s, Module.finrank ℂ (innerModelSpace (θ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty,
      (innerModelSpace_eq_bot_iff TauCeti.isInnerMultiplier_one).mpr ⟨1, by simp⟩]
    exact ⟨inferInstance, inferInstance, finrank_bot ℂ TauCeti.HardySpace⟩
  | insert a s ha ih =>
    obtain ⟨hfins, hfrees, hranks⟩ := ih (fun i hi ↦ hθ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfree i (Finset.mem_insert_of_mem hi))
    have : Module.Finite ℂ (innerModelSpace (θ a)) := hfin a (Finset.mem_insert_self a s)
    have : Module.Free ℂ (innerModelSpace (θ a)) := hfree a (Finset.mem_insert_self a s)
    have : Module.Finite ℂ (innerModelSpace (∏ i ∈ s, θ i)) := hfins
    have : Module.Free ℂ (innerModelSpace (∏ i ∈ s, θ i)) := hfrees
    let e := innerModelSpaceMulEquiv (hθ a (Finset.mem_insert_self a s))
      (isInnerMultiplier_finset_prod s θ fun i hi ↦ hθ i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e,
      by rw [← e.finrank_eq, Module.finrank_prod, hranks]⟩

private lemma moduleFinite_innerModelSpace_multiPole {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    Module.Finite ℂ (innerModelSpace (multiPoleBlaschkeMultiplier α hα mult)) := by
  rw [multiPoleBlaschkeMultiplier_eq_prod hα mult]
  exact (moduleFinite_and_finrank_finset_prod Finset.univ _
    (fun i _ ↦ isInnerMultiplier_singlePoleBlaschkeMultiplier (hα i) (mult i))
    (fun i _ ↦ moduleFinite_innerModelSpace_singlePole (hα i) (mult i))
    (fun i _ ↦ moduleFree_innerModelSpace_singlePole (hα i) (mult i))).1

/-- The complex dimension of the finite-Blaschke model space
$\mathcal{Q}_{\prod_{i=1}^m b_{\alpha_i}^{\mathrm{mult}_i}}$ is $\sum_{i=1}^m \mathrm{mult}_i$. -/
theorem finrank_innerModelSpace_multiPoleBlaschkeMultiplier {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ) :
    Module.finrank ℂ (innerModelSpace (multiPoleBlaschkeMultiplier α hα mult)) = ∑ i, mult i := by
  rw [multiPoleBlaschkeMultiplier_eq_prod hα mult,
    (moduleFinite_and_finrank_finset_prod Finset.univ _
      (fun i _ ↦ isInnerMultiplier_singlePoleBlaschkeMultiplier (hα i) (mult i))
      (fun i _ ↦ moduleFinite_innerModelSpace_singlePole (hα i) (mult i))
      (fun i _ ↦ moduleFree_innerModelSpace_singlePole (hα i) (mult i))).2.2]
  exact Finset.sum_congr rfl fun i _ ↦
    finrank_innerModelSpace_singlePoleBlaschkeMultiplier (hα i) (mult i)

private lemma genSzegoKernel_mem_innerModelSpace_multiPole {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (mult : Fin m → ℕ)
    (p : Σ i : Fin m, Fin (mult i)) :
    TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2 ∈
      innerModelSpace (multiPoleBlaschkeMultiplier α hα mult) := by
  classical
  have hsingle : TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2 ∈
      innerModelSpace (singlePoleBlaschkeMultiplier (α p.1) (hα p.1) (mult p.1)) := by
    rw [singlePoleBlaschkeMultiplier_def, innerModelSpace_blaschkeBoundaryMultiplier]
    have hb := (TauCeti.modelSpaceRepeatTupleBasis (fun _ : Fin 1 ↦ hα p.1)
      (fun i j _ ↦ Subsingleton.elim i j) (mult p.1) (0, p.2)).2
    rwa [← TauCeti.coe_modelSpaceRepeatTupleBasis (fun _ : Fin 1 ↦ hα p.1)
      (fun i j _ ↦ Subsingleton.elim i j) (0, p.2)]
  rw [multiPoleBlaschkeMultiplier_eq_prod hα mult,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)]
  exact innerModelSpace_le_mul_right
    (isInnerMultiplier_singlePoleBlaschkeMultiplier (hα p.1) (mult p.1)).mem_hardyMultiplierAlgebra
    (prod_mem fun j _ ↦
      (isInnerMultiplier_singlePoleBlaschkeMultiplier (hα j) (mult j)).mem_hardyMultiplierAlgebra)
    hsingle

private lemma linearIndependent_genSzegoKernel_multiPole {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α) (mult : Fin m → ℕ) :
    LinearIndependent ℂ (fun p : Σ i : Fin m, Fin (mult i) ↦
      TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc p₀
  let M : ℕ := ∑ i : Fin m, mult i
  let b := TauCeti.modelSpaceRepeatTupleBasis hα hα_inj M
  let c' : Fin m × Fin M → ℂ := fun q ↦
    if h : q.2.1 < mult q.1 then c ⟨q.1, ⟨q.2.1, h⟩⟩ else 0
  have hsum_M : ∑ q : Fin m × Fin M, c' q • b q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero, Fintype.sum_prod_type]
    have hrow (i : Fin m) :
        ∑ r : Fin M, ((c' (i, r) • b (i, r) : _) : TauCeti.HardySpace) =
          ∑ s : Fin (mult i), c ⟨i, s⟩ • TauCeti.HardySpace.genSzegoKernel ⟨α i, hα i⟩ s.1 := by
      let f : ℕ → TauCeti.HardySpace := fun k ↦
        if h : k < mult i then c ⟨i, ⟨k, h⟩⟩ • TauCeti.HardySpace.genSzegoKernel ⟨α i, hα i⟩ k
        else 0
      have hle : mult i ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hL : ∑ r : Fin M, ((c' (i, r) • b (i, r) : _) : TauCeti.HardySpace) =
          ∑ k ∈ Finset.range M, f k := by
        rw [← Fin.sum_univ_eq_sum_range f M]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [SetLike.val_smul, TauCeti.coe_modelSpaceRepeatTupleBasis]
        dsimp only [c', f]; split_ifs <;> simp
      have hR : ∑ s : Fin (mult i), c ⟨i, s⟩ • TauCeti.HardySpace.genSzegoKernel ⟨α i, hα i⟩ s.1 =
          ∑ k ∈ Finset.range (mult i), f k := by
        rw [← Fin.sum_univ_eq_sum_range f (mult i)]
        exact Finset.sum_congr rfl fun s _ ↦ by dsimp only [f]; rw [dite_eq_left s.2]
      rw [hL, hR]
      exact (Finset.sum_subset (Finset.range_mono hle) fun k _ hk ↦ by
        dsimp only [f]; rw [dite_eq_right (by simpa using hk)]).symm
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i,
      ← Fintype.sum_sigma (f := fun p : Σ i : Fin m, Fin (mult i) ↦
        c p • TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2)]
    exact hc
  have hle0 : mult p₀.1 ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀.1)
  have hfun : c' = 0 := by
    rw [← b.equivFun.apply_symm_apply c', Module.Basis.equivFun_symm_apply, hsum_M, map_zero]
  simpa [c', p₀.2.2] using congrFun hfun (p₀.1, Fin.castLE hle0 p₀.2)

private lemma innerModelSpace_multiPole_eq_span {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α) (mult : Fin m → ℕ) :
    innerModelSpace (multiPoleBlaschkeMultiplier α hα mult) =
      Submodule.span ℂ (Set.range fun p : Σ i : Fin m, Fin (mult i) ↦
        TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2) := by
  have hle : Submodule.span ℂ (Set.range fun p : Σ i : Fin m, Fin (mult i) ↦
      TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2) ≤
      innerModelSpace (multiPoleBlaschkeMultiplier α hα mult) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr
      (genSzegoKernel_mem_innerModelSpace_multiPole hα mult))
  have : FiniteDimensional ℂ (innerModelSpace (multiPoleBlaschkeMultiplier α hα mult)) :=
    moduleFinite_innerModelSpace_multiPole hα mult
  have hrank : Module.finrank ℂ (Submodule.span ℂ (Set.range fun p : Σ i : Fin m, Fin (mult i) ↦
      TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2)) = ∑ i, mult i := by
    rw [finrank_span_eq_card (linearIndependent_genSzegoKernel_multiPole hα hα_inj mult),
      Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.card_fin (mult i)
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (hrank.trans (finrank_innerModelSpace_multiPoleBlaschkeMultiplier hα mult).symm)).symm

/-- The generalized Szegő kernel basis $\{c_{\alpha_i}^{(l_i)} : 0 \le l_i < \mathrm{mult}_i,\,
1 \le i \le m\}$ of the general finite-Blaschke model space
`innerModelSpace (multiPoleBlaschkeMultiplier α hα mult)` for distinct poles `α`. -/
def multiPoleModelSpaceBasis {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α) (mult : Fin m → ℕ) :
    Module.Basis (Σ i : Fin m, Fin (mult i)) ℂ
      (innerModelSpace (multiPoleBlaschkeMultiplier α hα mult)) :=
  Module.Basis.mk
    (v := fun p : Σ i : Fin m, Fin (mult i) ↦
      ⟨TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2,
        genSzegoKernel_mem_innerModelSpace_multiPole hα mult p⟩)
    ((linearIndependent_genSzegoKernel_multiPole hα hα_inj mult).of_comp
      (innerModelSpace (multiPoleBlaschkeMultiplier α hα mult)).subtype)
    (by
      intro ⟨f, hf⟩ _
      have hf_span : f ∈ Submodule.span ℂ (Set.range fun p : Σ i : Fin m, Fin (mult i) ↦
          TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2) := by
        rwa [← innerModelSpace_multiPole_eq_span hα hα_inj mult]
      have hsub : ∀ g (hg : g ∈ Submodule.span ℂ (Set.range fun p : Σ i : Fin m, Fin (mult i) ↦
          TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2)),
          ⟨g, (innerModelSpace_multiPole_eq_span hα hα_inj mult).symm ▸ hg⟩ ∈
            Submodule.span ℂ (Set.range fun p : Σ i : Fin m, Fin (mult i) ↦
              (⟨TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2,
                genSzegoKernel_mem_innerModelSpace_multiPole hα mult p⟩ :
                innerModelSpace (multiPoleBlaschkeMultiplier α hα mult))) := fun g hg ↦ by
        induction hg using Submodule.span_induction with
        | mem _ hx => obtain ⟨p, rfl⟩ := hx; exact Submodule.subset_span ⟨p, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
        | smul c _ _ ihx => exact Submodule.smul_mem _ c ihx
      exact hsub f hf_span)

/-- Coercing a basis vector of `multiPoleModelSpaceBasis` to `TauCeti.HardySpace` recovers the
corresponding generalized Szegő kernel $c_{\alpha_i}^{(l_i)}$. -/
@[simp]
theorem coe_multiPoleModelSpaceBasis {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ i, α i ∈ Metric.ball (0 : ℂ) 1) (hα_inj : Function.Injective α) (mult : Fin m → ℕ)
    (p : Σ i : Fin m, Fin (mult i)) :
    (multiPoleModelSpaceBasis hα hα_inj mult p : TauCeti.HardySpace) =
      TauCeti.HardySpace.genSzegoKernel ⟨α p.1, hα p.1⟩ p.2 := by
  simp [multiPoleModelSpaceBasis]

end MultiPole

/-! ### Affine Self-Map Coefficient Bound -/

section AffineBound

/-- Every affine self-map $\varphi(z) = a + b z$ of the open unit disk $B(0, 1)$ satisfies
$\|a\| + \|b\| \le 1$. -/
theorem norm_add_norm_le_one_of_affine_mapsTo_ball {φ : ℂ → ℂ} {a b : ℂ}
    (hmaps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hφ : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = a + b * z) :
    ‖a‖ + ‖b‖ ≤ 1 := by
  by_cases hb : b = 0
  · subst hb
    have h0 : φ 0 ∈ Metric.ball (0 : ℂ) 1 := hmaps (mem_ball_self zero_lt_one)
    rw [hφ 0 (mem_ball_self zero_lt_one), zero_mul, add_zero, mem_ball_zero_iff] at h0
    simpa using h0.le
  · have hdet : b * 1 - a * 0 ≠ 0 := by simpa using hb
    have hlft : Set.MapsTo (linearFractionalMap b a 0 1) (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [show linearFractionalMap b a 0 1 z = φ z by rw [linearFractionalMap_apply, hφ z hz]; ring]
      exact hmaps hz
    simpa using (mapsTo_linearFractionalMap_ball_iff hdet).mp hlft

end AffineBound

/-! ### Single-Pole Model Spaces Invariant Under Composition Operators -/

section SinglePoleInvariance

private lemma ball_zero_one_infinite : (Metric.ball (0 : ℂ) 1).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ))
    (fun a b hab ↦ by
      have hre := congrArg Complex.re hab
      simp only [Complex.ofReal_re, one_div, inv_inj] at hre
      exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ)))
    fun k ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ) ≤ (k : ℝ) + 2)]

private lemma poly_eq_of_eval_eqOn_infinite {S : Set ℂ} (hS : S.Infinite) {P₁ P₂ : ℂ[X]}
    (heq : ∀ w ∈ S, P₁.eval w = P₂.eval w) : P₁ = P₂ := by
  classical
  apply sub_eq_zero.mp
  by_contra hne
  refine hS ((Finset.finite_toSet ((P₁ - P₂).roots.toFinset)).subset fun w hw ↦ ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
    Polynomial.eval_sub, sub_eq_zero]
  exact heq w hw

private lemma natDegree_lt_of_degree_lt {P : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hdeg : P.degree < (n : WithBot ℕ)) : P.natDegree < n := by
  by_cases hP : P = 0
  · subst hP; simpa using hn
  · exact (Polynomial.natDegree_lt_iff_degree_lt hP).mpr hdeg

private lemma eval_of_natDegree_le_one {P : ℂ[X]} (hP : P.natDegree ≤ 1) (z : ℂ) :
    P.eval z = P.coeff 0 + P.coeff 1 * z := by
  rw [P.eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]; ring

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma mem_innerModelSpace_singlePole_zero_iff {n : ℕ} {f : TauCeti.HardySpace} :
    f ∈ innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) n) ↔
      ∃ P : ℂ[X], P.degree < (n : WithBot ℕ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, f.diskFunction z = P.eval z := by
  rw [mem_innerModelSpace_singlePoleBlaschkeMultiplier_iff]; simp

/-- For $1 < n$ and a holomorphic self-map $\varphi$ of $B(0, 1)$, the polynomial model space
$\mathcal{Q}_{z^n}$ belongs to $\mathrm{Lat}\, C_\varphi$ if and only if $\varphi$ is an affine
map $z \mapsto a + b z$ on $B(0, 1)$. -/
theorem innerModelSpace_singlePole_zero_mem_operatorLat_iff {n : ℕ} (hn : 1 < n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) n) ∈
        operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∃ a b : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = a + b * z := by
  have hn0 : 0 < n := by omega
  rw [mem_operatorLat_iff]
  constructor
  · rintro ⟨_, hinv⟩
    have hmem_basis (k : ℕ) (hk : k < n) :
        TauCeti.hardyBasis k ∈
          innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) n) :=
      mem_innerModelSpace_singlePole_zero_iff.mpr ⟨Polynomial.X ^ k, by
        rw [Polynomial.degree_X_pow]; exact WithBot.coe_lt_coe.mpr hk, fun z _ ↦ by
        rw [TauCeti.HardySpace.diskFunction_hardyBasis, Polynomial.eval_pow, Polynomial.eval_X]⟩
    obtain ⟨P, _, hP_eq⟩ := mem_innerModelSpace_singlePole_zero_iff.mp (hinv _ (hmem_basis 1 hn))
    obtain ⟨Q, hQ_deg, hQ_eq⟩ :=
      mem_innerModelSpace_singlePole_zero_iff.mp (hinv _ (hmem_basis (n - 1) (by omega)))
    have hPQ : P ^ (n - 1) = Q :=
      poly_eq_of_eval_eqOn_infinite ball_zero_one_infinite fun z hz ↦ by
        have h1 := hP_eq z hz
        rw [TauCeti.HardySpace.diskFunction_compositionOp_hardyBasis hφdiff hφmaps 1 hz,
          pow_one] at h1
        have h2 := hQ_eq z hz
        rw [TauCeti.HardySpace.diskFunction_compositionOp_hardyBasis hφdiff hφmaps (n - 1) hz,
          h1] at h2
        rw [Polynomial.eval_pow, h2]
    have hpow_deg : (n - 1) * P.natDegree < n := by
      rw [← Polynomial.natDegree_pow, hPQ]; exact natDegree_lt_of_degree_lt hn0 hQ_deg
    have hP_le1 : P.natDegree ≤ 1 := by
      by_contra! hgt
      have := Nat.mul_le_mul_left (n - 1) hgt; omega
    refine ⟨P.coeff 0, P.coeff 1, fun z hz ↦ ?_⟩
    have h1 := hP_eq z hz
    rwa [TauCeti.HardySpace.diskFunction_compositionOp_hardyBasis hφdiff hφmaps 1 hz, pow_one,
      eval_of_natDegree_le_one hP_le1 z] at h1
  · rintro ⟨a, b, hφ_eq⟩
    refine ⟨isClosed_innerModelSpace _, fun f hf ↦ ?_⟩
    obtain ⟨P, hP_deg, hP_eq⟩ := mem_innerModelSpace_singlePole_zero_iff.mp hf
    let R : ℂ[X] := Polynomial.C a + Polynomial.C b * Polynomial.X
    have hR_deg : R.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hcomp_nat : (P.comp R).natDegree < n := by
      calc (P.comp R).natDegree
          ≤ P.natDegree * R.natDegree := Polynomial.natDegree_comp_le
        _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hR_deg
        _ < n := by simpa using natDegree_lt_of_degree_lt hn0 hP_deg
    refine mem_innerModelSpace_singlePole_zero_iff.mpr
      ⟨P.comp R, Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hcomp_nat),
        fun z hz ↦ ?_⟩
    rw [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps f hz, hP_eq (φ z) (hφmaps hz),
      hφ_eq z hz, Polynomial.eval_comp]; simp [R]

private lemma mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {f : TauCeti.HardySpace} :
    f ∈ innerModelSpace (singlePoleBlaschkeMultiplier α hα n) ↔
      ∃ R : ℂ[X], R.coeff 0 = 0 ∧ R.natDegree ≤ n ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f.diskFunction z = R.eval ((1 - starRingEnd ℂ α * z)⁻¹) := by
  let β : ℂ := starRingEnd ℂ α
  have hβ0 : β ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα0
  have hn0 : 0 < n := by omega
  rw [mem_innerModelSpace_singlePoleBlaschkeMultiplier_iff hα]
  constructor
  · rintro ⟨P, hP_deg, hP_eq⟩
    let L : ℂ[X] := (1 - Polynomial.X) * Polynomial.C β⁻¹
    have hL_deg : L.natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      simpa using h1
    let S : ℂ[X] := P.comp L
    have hS_deg : S.natDegree < n := by
      calc S.natDegree
          ≤ P.natDegree * L.natDegree := Polynomial.natDegree_comp_le
        _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ hL_deg
        _ < n := by simpa using natDegree_lt_of_degree_lt hn0 hP_deg
    let R : ℂ[X] := ∑ k ∈ Finset.range n, Polynomial.C (S.coeff k) * Polynomial.X ^ (n - k)
    have hR0 : R.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; dsimp only [R]; rw [poly_eval_finset_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [zero_pow (show n - k ≠ 0 by have := Finset.mem_range.mp hk; omega)]
    have hR_deg : R.natDegree ≤ n :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le (S.coeff k) (n - k)).trans (Nat.sub_le n k)
    refine ⟨R, hR0, hR_deg, fun z hz ↦ ?_⟩
    have hd_ne : 1 - β * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα
    have hS_eval : S.eval (1 - β * z) = P.eval z := by
      rw [Polynomial.eval_comp]; congr 1
      simp only [L, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [show 1 - (1 - β * z) = z * β by ring, mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
    rw [hP_eq z hz, show (1 - starRingEnd ℂ α * z) = 1 - β * z from rfl, ← hS_eval,
      div_eq_iff (pow_ne_zero n hd_ne), S.eval_eq_sum_range' hS_deg]
    dsimp only [R]; rw [poly_eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
    congr 1
    rw [show (1 - β * z) ^ n = (1 - β * z) ^ (n - k) * (1 - β * z) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hk_lt.le],
      ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (n - k) hd_ne), one_mul]
  · rintro ⟨R, hR0, hR_deg, hR_eq⟩
    let B : ℂ[X] := 1 - Polynomial.C β * Polynomial.X
    have hB_deg : B.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    let P : ℂ[X] := ∑ k ∈ Finset.range n, Polynomial.C (R.coeff (k + 1)) * B ^ (n - 1 - k)
    have hP_nat : P.natDegree < n := by
      have hle : P.natDegree ≤ n - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans <|
            Polynomial.natDegree_pow_le.trans <| (Nat.mul_le_mul_left _ hB_deg).trans (by omega)
      omega
    refine ⟨P, Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hP_nat),
      fun z hz ↦ ?_⟩
    have hd_ne : 1 - β * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα
    rw [hR_eq z hz, show (1 - starRingEnd ℂ α * z) = 1 - β * z from rfl,
      eq_div_iff (pow_ne_zero n hd_ne),
      R.eval_eq_sum_range' (Nat.lt_succ_of_le hR_deg), Finset.sum_range_succ', hR0, zero_mul,
      add_zero, Finset.sum_mul]
    dsimp only [P]; rw [poly_eval_finset_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      show B.eval z = 1 - β * z by simp [B], mul_assoc]
    congr 1
    rw [show (1 - β * z) ^ n = (1 - β * z) ^ (k + 1) * (1 - β * z) ^ (n - 1 - k) by
        rw [← pow_add]; congr 1; omega,
      ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (k + 1) hd_ne), one_mul]

private lemma exists_hardySpace_diskFunction_inv_pow {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ∃ g : TauCeti.HardySpace,
      ∀ z ∈ Metric.ball (0 : ℂ) 1, g.diskFunction z = ((1 - starRingEnd ℂ α * z)⁻¹) ^ n := by
  let ψ : ℂ → ℂ := fun z ↦ ((1 - starRingEnd ℂ α * z)⁻¹) ^ n
  have hα1 : 0 < 1 - ‖α‖ := sub_pos.mpr (mem_ball_zero_iff.mp hα)
  have hbdd : Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) ψ := by
    rw [Complex.isBoundedHolomorphicOn_iff]
    refine ⟨(((differentiableOn_const 1).sub
        ((differentiableOn_const _).mul differentiableOn_id)).inv
        fun z hz ↦ TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα).pow n,
      ((1 - ‖α‖)⁻¹) ^ n, by positivity, fun z hz ↦ ?_⟩
    dsimp only [ψ]; rw [norm_pow, norm_inv]
    refine pow_le_pow_left₀ (by positivity) (inv_anti₀ hα1 ?_) n
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ α * z)
    rw [norm_one, norm_mul, Complex.norm_conj] at htri
    nlinarith [norm_nonneg α, norm_nonneg z, (mem_ball_zero_iff.mp hz).le]
  obtain ⟨g, hg⟩ := isHardyTwoOnDisk_iff_exists_hardySpace.mp
    (isHardyTwoOnDisk_of_isBoundedHolomorphicOn hbdd)
  exact ⟨g, fun z hz ↦ hg hz⟩

/-- For $\alpha \in B(0, 1)$ with $\alpha \ne 0$, $1 \le n$, and a holomorphic self-map $\varphi$
of $B(0, 1)$, $\mathcal{Q}_{\theta_{\alpha, n}} \in \mathrm{Lat}\, C_\varphi$ if and only if there
exists $c \ne 0$ such that $\varphi(z) = (1 - c) / \overline{\alpha} + c z$ on $B(0, 1)$. -/
theorem innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace (singlePoleBlaschkeMultiplier α hα n) ∈
        operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∃ c : ℂ, c ≠ 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = (1 - c) / starRingEnd ℂ α + c * z := by
  let β : ℂ := starRingEnd ℂ α
  have hβ0 : β ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα0
  let u : ℂ → ℂ := fun z ↦ (1 - β * z)⁻¹
  rw [mem_operatorLat_iff]
  constructor
  · rintro ⟨_, hinv⟩
    have hk_mem : TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩ ∈
        innerModelSpace (singlePoleBlaschkeMultiplier α hα n) :=
      (mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv hα hα0 hn).mpr
        ⟨Polynomial.X, Polynomial.coeff_X_zero, by simpa using hn, fun z hz ↦ by
          rw [TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩ (mem_ball_zero_iff.mp hz),
            Polynomial.eval_X]⟩
    obtain ⟨P, hP0, _, hP_eq⟩ :=
      (mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv hα hα0 hn).mp (hinv _ hk_mem)
    have hP_eval (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : (1 - β * φ z)⁻¹ = P.eval (u z) := by
      have h1 := hP_eq z hz
      rwa [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps _ hz,
        TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩
          (mem_ball_zero_iff.mp (hφmaps hz))] at h1
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have hv0 := hP_eval 0 (mem_ball_self zero_lt_one)
      rw [h0, Polynomial.eval_zero] at hv0
      exact inv_ne_zero
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hφmaps (mem_ball_self zero_lt_one)) hα) hv0
    obtain ⟨g, hg_eq⟩ := exists_hardySpace_diskFunction_inv_pow hα n
    have hg_mem : g ∈ innerModelSpace (singlePoleBlaschkeMultiplier α hα n) :=
      (mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv hα hα0 hn).mpr
        ⟨Polynomial.X ^ n, by rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)], by simp,
          fun z hz ↦ by rw [hg_eq z hz, Polynomial.eval_pow, Polynomial.eval_X]⟩
    obtain ⟨Q, _, hQ_deg, hQ_eq⟩ :=
      (mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv hα hα0 hn).mp (hinv _ hg_mem)
    have hu_inj : Set.InjOn u (Metric.ball (0 : ℂ) 1) := fun z₁ _ z₂ _ hu12 ↦
      mul_left_cancel₀ hβ0 (by linear_combination -(inv_inj.mp hu12))
    have hPQ : P ^ n = Q :=
      poly_eq_of_eval_eqOn_infinite (ball_zero_one_infinite.image hu_inj) <| by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := hQ_eq z hz
        rw [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps g hz,
          hg_eq (φ z) (hφmaps hz), show (1 - starRingEnd ℂ α * φ z) = 1 - β * φ z from rfl,
          hP_eval z hz] at h1
        rw [Polynomial.eval_pow, h1]
    have hP_le1 : P.natDegree ≤ 1 := by
      have hpow : n * P.natDegree ≤ n := by rw [← Polynomial.natDegree_pow, hPQ]; exact hQ_deg
      by_contra! hgt; have := Nat.mul_le_mul_left n hgt; omega
    let d : ℂ := P.coeff 1
    have hd_eval (w : ℂ) : P.eval w = d * w := by
      rw [eval_of_natDegree_le_one hP_le1 w, hP0, zero_add]
    have hd_ne : d ≠ 0 := fun hd0 ↦ hP_ne <|
      poly_eq_of_eval_eqOn_infinite ball_zero_one_infinite fun w _ ↦ by
        rw [hd_eval w, hd0, zero_mul, Polynomial.eval_zero]
    refine ⟨d⁻¹, inv_ne_zero hd_ne, fun z hz ↦ ?_⟩
    have hinv_eq : (1 - β * φ z)⁻¹ = (d⁻¹ * (1 - β * z))⁻¹ := by
      rw [hP_eval z hz, hd_eval (u z)]
      change d * (1 - β * z)⁻¹ = (d⁻¹ * (1 - β * z))⁻¹
      rw [mul_inv_rev, inv_inv, mul_comm]
    have hmul : φ z * β = (1 - d⁻¹) + d⁻¹ * z * β := by linear_combination -(inv_inj.mp hinv_eq)
    calc φ z = (φ z * β) / β := (mul_div_cancel_right₀ (φ z) hβ0).symm
      _ = (1 - d⁻¹) / β + d⁻¹ * z := by rw [hmul, add_div, mul_div_cancel_right₀ (d⁻¹ * z) hβ0]
  · rintro ⟨c, _, hφ_eq⟩
    refine ⟨isClosed_innerModelSpace _, fun f hf ↦ ?_⟩
    obtain ⟨R, hR0, hR_deg, hR_eq⟩ :=
      (mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv hα hα0 hn).mp hf
    let L : ℂ[X] := Polynomial.C c⁻¹ * Polynomial.X
    let R' : ℂ[X] := R.comp L
    have hL_deg : L.natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    have hR'0 : R'.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; dsimp only [R', L]; rw [Polynomial.eval_comp]
      simp [← Polynomial.coeff_zero_eq_eval_zero, hR0]
    have hR'_deg : R'.natDegree ≤ n := by
      calc R'.natDegree
          ≤ R.natDegree * L.natDegree := Polynomial.natDegree_comp_le
        _ ≤ n * 1 := Nat.mul_le_mul hR_deg hL_deg
        _ = n := mul_one n
    refine (mem_innerModelSpace_singlePole_ne_zero_iff_eval_inv hα hα0 hn).mpr
      ⟨R', hR'0, hR'_deg, fun z hz ↦ ?_⟩
    have hden_φ : 1 - β * φ z = c * (1 - β * z) := by
      rw [hφ_eq z hz, show starRingEnd ℂ α = β from rfl]; field_simp [hβ0]; ring
    rw [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps f hz,
      hR_eq (φ z) (hφmaps hz), show (1 - starRingEnd ℂ α * φ z) = 1 - β * φ z from rfl,
      hden_φ, mul_inv_rev, mul_comm _ c⁻¹]
    dsimp only [R', L, β]; rw [Polynomial.eval_comp]; simp

/-- Classification of single-pole model spaces invariant under composition operators: for
$\alpha \in B(0, 1)$ and $1 \le n$ (with $1 < n$ when $\alpha = 0$),
$\mathcal{Q}_{\theta_{\alpha, n}} \in \mathrm{Lat}\, C_\varphi$ if and only if
$\varphi(z) = a + b z$ when $\alpha = 0$, and $\varphi(z) = (1 - c) / \overline{\alpha} + c z$ for
some $c \ne 0$ when $\alpha \ne 0$. -/
theorem innerModelSpace_singlePoleBlaschkeMultiplier_mem_operatorLat_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) {n : ℕ} (hn : 1 ≤ n) (hcase : α = 0 → 1 < n)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace (singlePoleBlaschkeMultiplier α hα n) ∈
        operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      if α = 0 then ∃ a b : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = a + b * z
      else ∃ c : ℂ, c ≠ 0 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = (1 - c) / starRingEnd ℂ α + c * z := by
  by_cases hα0 : α = 0
  · subst hα0; simp only [↓reduceIte]
    exact innerModelSpace_singlePole_zero_mem_operatorLat_iff (hcase rfl) hφdiff hφmaps
  · simp only [hα0, ↓reduceIte]
    exact innerModelSpace_singlePole_ne_zero_mem_operatorLat_iff hα hα0 hn hφdiff hφmaps

end SinglePoleInvariance

/-! ### Constant-Function Model Space $\mathcal{Q}_z$ -/

section ConstantModelSpace

private lemma compositionOp_hardyBasis_zero
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    TauCeti.HardySpace.compositionOp φ hφdiff hφmaps (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 0 :=
  ext_diskFunction fun z hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_compositionOp_hardyBasis hφdiff hφmaps 0 hz, pow_zero,
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]

/-- For $\alpha = 0$ and $n = 1$, the model space $\mathcal{Q}_z = (z H^2(\mathbb{D}))^\perp$ is
the one-dimensional subspace spanned by the constant Hardy function `TauCeti.hardyBasis 0`. -/
theorem innerModelSpace_singlePole_zero_one_eq_span :
    innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 1) =
      Submodule.span ℂ {TauCeti.hardyBasis 0} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨P, hP_deg, hP_eq⟩ := mem_innerModelSpace_singlePole_zero_iff.mp hf
    have hP_nat : P.natDegree = 0 := by
      have := natDegree_lt_of_degree_lt zero_lt_one hP_deg; omega
    rw [Submodule.mem_span_singleton]
    refine ⟨P.coeff 0, ext_diskFunction fun z hz ↦ ?_⟩
    rw [TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      pow_zero, mul_one, hP_eq z hz]
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hP_nat, Polynomial.eval_C]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine (hardyBasis_zero_mem_innerModelSpace_iff
      (isInnerMultiplier_singlePoleBlaschkeMultiplier _ 1)).mpr ?_
    rw [innerDiskFunction_singlePoleBlaschkeMultiplier _ 1 (mem_ball_self zero_lt_one)]; simp

/-- The one-dimensional constant-function model space $\mathcal{Q}_z$ belongs to
$\mathrm{Lat}\, C_\varphi$ for every holomorphic self-map $\varphi$ of $B(0, 1)$. -/
theorem innerModelSpace_singlePole_zero_one_mem_operatorLat
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace (singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 1) ∈
      operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) := by
  rw [mem_operatorLat_iff]
  refine ⟨isClosed_innerModelSpace _, fun f hf ↦ ?_⟩
  rw [innerModelSpace_singlePole_zero_one_eq_span, Submodule.mem_span_singleton] at hf ⊢
  obtain ⟨c, rfl⟩ := hf; exact ⟨c, by rw [map_smul, compositionOp_hardyBasis_zero]⟩

end ConstantModelSpace

/-! ### Two-Factor Origin-and-Point Model Space $\mathcal{Q}_{z b_\alpha}$ and Möbius Invariance -/

section OriginAndPoint

/-- The boundary $L^\infty(\mathbb{T})$ inner multiplier associated to the two-factor Blaschke
product $\theta(z) = z \frac{z - \alpha}{1 - \overline{\alpha} z}$ for $\alpha \in B(0, 1)$. -/
def originAndPointBlaschkeMultiplier (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  TauCeti.blaschkeBoundaryMultiplier ![0, α]
    (fun i ↦ Fin.cases (Metric.mem_ball_self zero_lt_one)
      (fun j ↦ Fin.cases hα (fun k ↦ Fin.elim0 k) j) i)

/-- Explicit formula for `Papers.arxiv_2108_05729.originAndPointBlaschkeMultiplier`. -/
theorem originAndPointBlaschkeMultiplier_def (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    originAndPointBlaschkeMultiplier α hα =
      TauCeti.blaschkeBoundaryMultiplier ![0, α]
        (fun i ↦ Fin.cases (Metric.mem_ball_self zero_lt_one)
          (fun j ↦ Fin.cases hα (fun k ↦ Fin.elim0 k) j) i) := (rfl)

/-- `originAndPointBlaschkeMultiplier α hα` is an inner multiplier on `UnitAddCircle`. -/
theorem isInnerMultiplier_originAndPointBlaschkeMultiplier {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.IsInnerMultiplier (originAndPointBlaschkeMultiplier α hα) := by
  rw [originAndPointBlaschkeMultiplier_def]
  exact TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _

/-- `originAndPointBlaschkeMultiplier α hα` is a Blaschke multiplier on `UnitAddCircle`. -/
theorem isBlaschkeMultiplier_originAndPointBlaschkeMultiplier {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.IsBlaschkeMultiplier (originAndPointBlaschkeMultiplier α hα) := by
  rw [originAndPointBlaschkeMultiplier_def]
  exact isBlaschkeMultiplier_blaschkeBoundaryMultiplier _ _

/-- Closed-form disk function of `originAndPointBlaschkeMultiplier α hα` on $B(0, 1)$:
$z \mapsto z \frac{z - \alpha}{1 - \overline{\alpha} z}$. -/
theorem innerDiskFunction_originAndPointBlaschkeMultiplier {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    innerDiskFunction (originAndPointBlaschkeMultiplier α hα) z =
      z * ((z - α) / (1 - starRingEnd ℂ α * z)) := by
  rw [originAndPointBlaschkeMultiplier_def, innerDiskFunction_blaschkeBoundaryMultiplier _ _ hz,
    Complex.finiteBlaschkeProd_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.blaschkeFactor_def,
    Complex.blaschkeFactor_def]; simp

private lemma originAndPointBlaschkeMultiplier_eq_mul {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    originAndPointBlaschkeMultiplier α hα =
      singlePoleBlaschkeMultiplier 0 (Metric.mem_ball_self zero_lt_one) 1 *
        singlePoleBlaschkeMultiplier α hα 1 := by
  have h1 := isInnerMultiplier_singlePoleBlaschkeMultiplier (Metric.mem_ball_self zero_lt_one) 1
  have h2 := isInnerMultiplier_singlePoleBlaschkeMultiplier hα 1
  refine eq_of_eqOn_innerDiskFunction
    (isInnerMultiplier_originAndPointBlaschkeMultiplier hα).mem_hardyMultiplierAlgebra
    (mul_mem h1.mem_hardyMultiplierAlgebra h2.mem_hardyMultiplierAlgebra) fun z hz ↦ ?_
  rw [innerDiskFunction_originAndPointBlaschkeMultiplier hα hz,
    innerDiskFunction_mul h1.mem_hardyMultiplierAlgebra h2.mem_hardyMultiplierAlgebra hz,
    innerDiskFunction_singlePoleBlaschkeMultiplier _ 1 hz,
    innerDiskFunction_singlePoleBlaschkeMultiplier hα 1 hz]; simp

private lemma moduleFinite_innerModelSpace_originAndPoint {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Module.Finite ℂ (innerModelSpace (originAndPointBlaschkeMultiplier α hα)) := by
  rw [originAndPointBlaschkeMultiplier_eq_mul hα]
  have := moduleFinite_innerModelSpace_singlePole (Metric.mem_ball_self zero_lt_one) 1
  have := moduleFinite_innerModelSpace_singlePole hα 1
  exact Module.Finite.equiv (innerModelSpaceMulEquiv
    (isInnerMultiplier_singlePoleBlaschkeMultiplier (Metric.mem_ball_self zero_lt_one) 1)
    (isInnerMultiplier_singlePoleBlaschkeMultiplier hα 1))

/-- The complex dimension of $\mathcal{Q}_{z b_\alpha}$ is $2$. -/
theorem finrank_innerModelSpace_originAndPointBlaschkeMultiplier {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    Module.finrank ℂ (innerModelSpace (originAndPointBlaschkeMultiplier α hα)) = 2 := by
  have := moduleFinite_innerModelSpace_singlePole (Metric.mem_ball_self zero_lt_one) 1
  have := moduleFree_innerModelSpace_singlePole (Metric.mem_ball_self zero_lt_one) 1
  have := moduleFinite_innerModelSpace_singlePole hα 1
  have := moduleFree_innerModelSpace_singlePole hα 1
  let e := innerModelSpaceMulEquiv
    (isInnerMultiplier_singlePoleBlaschkeMultiplier (Metric.mem_ball_self zero_lt_one) 1)
    (isInnerMultiplier_singlePoleBlaschkeMultiplier hα 1)
  rw [originAndPointBlaschkeMultiplier_eq_mul hα, ← e.finrank_eq, Module.finrank_prod,
    finrank_innerModelSpace_singlePoleBlaschkeMultiplier _ 1,
    finrank_innerModelSpace_singlePoleBlaschkeMultiplier hα 1]

/-- For $\alpha \in B(0, 1)$ with $\alpha \ne 0$, the model space $\mathcal{Q}_{z b_\alpha}$ is
spanned by the constant function `TauCeti.hardyBasis 0` and the Szegő reproducing kernel
`TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩`. -/
theorem innerModelSpace_originAndPointBlaschkeMultiplier_eq_span
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0) :
    innerModelSpace (originAndPointBlaschkeMultiplier α hα) =
      Submodule.span ℂ
        {TauCeti.hardyBasis 0, TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩} := by
  let e₀ := TauCeti.hardyBasis 0
  let kα := TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩
  have hle : Submodule.span ℂ {e₀, kα} ≤
      innerModelSpace (originAndPointBlaschkeMultiplier α hα) := by
    rw [Submodule.span_le, Set.pair_subset_iff]
    refine ⟨(hardyBasis_zero_mem_innerModelSpace_iff
        (isInnerMultiplier_originAndPointBlaschkeMultiplier hα)).mpr ?_,
      reproducingKernel_mem_innerModelSpace_of_innerDiskFunction_eq_zero
        (isInnerMultiplier_originAndPointBlaschkeMultiplier hα) ⟨α, hα⟩ ?_⟩
    · rw [innerDiskFunction_originAndPointBlaschkeMultiplier hα (mem_ball_self zero_lt_one),
        zero_mul]
    · rw [innerDiskFunction_originAndPointBlaschkeMultiplier hα hα, sub_self, zero_div, mul_zero]
  have h0_disk (z : ℂ) : (0 : TauCeti.HardySpace).diskFunction z = 0 := by
    rw [show (0 : TauCeti.HardySpace) = (0 : ℂ) • e₀ by simp,
      TauCeti.HardySpace.diskFunction_smul, zero_mul]
  have hli : LinearIndependent ℂ ![e₀, kα] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hd0 : (c 0 • e₀ + c 1 • kα).diskFunction 0 = 0 := by rw [hc, h0_disk]
    have hdα : (c 0 • e₀ + c 1 • kα).diskFunction α = 0 := by rw [hc, h0_disk]
    rw [TauCeti.HardySpace.diskFunction_add _ _ (by simp), TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩ (by simp),
      pow_zero, mul_one, mul_zero, sub_zero, inv_one, mul_one] at hd0
    rw [TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hα),
      TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_smul,
      TauCeti.HardySpace.diskFunction_hardyBasis,
      TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩ (mem_ball_zero_iff.mp hα),
      pow_zero, mul_one] at hdα
    have hden : 1 - starRingEnd ℂ α * α ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hα hα
    have hdiff_ne : (1 - starRingEnd ℂ α * α)⁻¹ - 1 ≠ 0 := by
      rw [inv_eq_one_div, div_sub_one hden, div_ne_zero_iff]
      refine ⟨?_, hden⟩
      rw [show (1 : ℂ) - (1 - starRingEnd ℂ α * α) = starRingEnd ℂ α * α by ring]
      exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hα0) hα0
    have hc1 : c 1 = 0 := (mul_eq_zero.mp
      (show c 1 * ((1 - starRingEnd ℂ α * α)⁻¹ - 1) = 0 by linear_combination hdα - hd0)
      ).resolve_right hdiff_ne
    have hc0 : c 0 = 0 := by linear_combination hd0 - hc1
    intro i; fin_cases i <;> assumption
  have : FiniteDimensional ℂ (innerModelSpace (originAndPointBlaschkeMultiplier α hα)) :=
    moduleFinite_innerModelSpace_originAndPoint hα
  have hrange : Set.range ![e₀, kα] = {e₀, kα} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hrank_span : Module.finrank ℂ (Submodule.span ℂ {e₀, kα}) = 2 := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (hrank_span.trans (finrank_innerModelSpace_originAndPointBlaschkeMultiplier hα).symm)).symm

/-- For $\alpha \in B(0, 1)$ with $\alpha \ne 0$ and $(c_1, c_2) \ne (0, 0)$, if
$\varphi(z) = ((c_1 - 1) + (\overline{\alpha} + c_2) z) / (\overline{\alpha} (c_1 + c_2 z))$ maps
$B(0, 1)$ into $B(0, 1)$, then the denominator factor $c_1 + c_2 z$ vanishes nowhere on
$B(0, 1)$. -/
theorem denom_ne_zero_of_mobius_originAndPoint_mapsTo_ball
    {α c₁ c₂ : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0) (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {φ : ℂ → ℂ} (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1))
    (hφ : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      φ z = ((c₁ - 1) + (starRingEnd ℂ α + c₂) * z) / (starRingEnd ℂ α * (c₁ + c₂ * z))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, c₁ + c₂ * z ≠ 0 := by
  let β : ℂ := starRingEnd ℂ α
  have hβ0 : β ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα0
  by_cases hcol : β * c₁ + c₂ = 0
  · have hc2 : c₂ = -(β * c₁) := eq_neg_of_add_eq_zero_right hcol
    have hc1 : c₁ ≠ 0 := hc.elim id fun h2 h1 ↦ h2 (by simp [hc2, h1])
    intro z hz
    rw [hc2, show c₁ + -(β * c₁) * z = c₁ * (1 - β * z) by ring]
    exact mul_ne_zero hc1 (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα)
  · have hdet : (β + c₂) * (β * c₁) - (c₁ - 1) * (β * c₂) ≠ 0 := by
      rw [show (β + c₂) * (β * c₁) - (c₁ - 1) * (β * c₂) = β * (β * c₁ + c₂) by ring]
      exact mul_ne_zero hβ0 hcol
    have hlft : Set.MapsTo (linearFractionalMap (β + c₂) (c₁ - 1) (β * c₂) (β * c₁))
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [show linearFractionalMap (β + c₂) (c₁ - 1) (β * c₂) (β * c₁) z = φ z by
        rw [linearFractionalMap_apply, hφ z hz, show starRingEnd ℂ α = β from rfl]; ring]
      exact hφmaps hz
    intro z hz hcz0
    exact denom_ne_zero_of_mapsTo_linearFractionalMap_ball hdet hlft z (ball_subset_closedBall hz)
      (by rw [show β * c₂ * z + β * c₁ = β * (c₁ + c₂ * z) by ring, hcz0, mul_zero])

/-- For $\alpha \in B(0, 1)$ with $\alpha \ne 0$ and a holomorphic self-map $\varphi$ of $B(0, 1)$,
the two-dimensional model space $\mathcal{Q}_{z b_\alpha}$ belongs to $\mathrm{Lat}\, C_\varphi$
if and only if there exist scalars $c_1, c_2 \in \mathbb{C}$, not both zero, such that
$\varphi(z) = ((c_1 - 1) + (\overline{\alpha} + c_2) z) / (\overline{\alpha} (c_1 + c_2 z))$ for
all $z \in B(0, 1)$. -/
theorem innerModelSpace_originAndPointBlaschkeMultiplier_mem_operatorLat_iff
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) (hα0 : α ≠ 0)
    {φ : ℂ → ℂ} (hφdiff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφmaps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) :
    innerModelSpace (originAndPointBlaschkeMultiplier α hα) ∈
        operatorLat (TauCeti.HardySpace.compositionOp φ hφdiff hφmaps) ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          φ z = ((c₁ - 1) + (starRingEnd ℂ α + c₂) * z) / (starRingEnd ℂ α * (c₁ + c₂ * z)) := by
  let β : ℂ := starRingEnd ℂ α
  have hβ0 : β ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα0
  let e₀ := TauCeti.hardyBasis 0
  let kα := TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩
  rw [mem_operatorLat_iff]
  constructor
  · rintro ⟨_, hinv⟩
    have hk_mem : kα ∈ innerModelSpace (originAndPointBlaschkeMultiplier α hα) := by
      rw [innerModelSpace_originAndPointBlaschkeMultiplier_eq_span hα hα0]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hck_mem := hinv kα hk_mem
    rw [innerModelSpace_originAndPointBlaschkeMultiplier_eq_span hα hα0,
      Submodule.mem_span_pair] at hck_mem
    obtain ⟨a₁, a₂, hlin⟩ := hck_mem
    let c₁ : ℂ := a₁ + a₂
    let c₂ : ℂ := -a₁ * β
    have hrat (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
        (1 - β * φ z)⁻¹ = (c₁ + c₂ * z) / (1 - β * z) := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hden : 1 - β * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα
      have hz_eq := congrArg (fun f : TauCeti.HardySpace ↦ f.diskFunction z) hlin.symm
      rw [TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps kα hz,
        TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩
          (mem_ball_zero_iff.mp (hφmaps hz)),
        TauCeti.HardySpace.diskFunction_add _ _ hz1, TauCeti.HardySpace.diskFunction_smul,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
        TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩ hz1, pow_zero, mul_one] at hz_eq
      rw [show (1 - starRingEnd ℂ α * φ z) = 1 - β * φ z from rfl] at hz_eq
      rw [hz_eq, show (1 - starRingEnd ℂ α * z) = 1 - β * z from rfl]
      dsimp only [c₁, c₂]; field_simp [hden]; ring
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra! h0
      have hr0 := hrat 0 (mem_ball_self zero_lt_one)
      rw [h0.1, h0.2, zero_mul, add_zero, zero_div] at hr0
      exact inv_ne_zero
        (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hφmaps (mem_ball_self zero_lt_one)) hα) hr0
    refine ⟨c₁, c₂, hc_ne, fun z hz ↦ ?_⟩
    have hz_den : 1 - β * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα
    have hφz_den : 1 - β * φ z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hφmaps hz) hα
    have hr := hrat z hz
    have hcz_ne : c₁ + c₂ * z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hr; exact inv_ne_zero hφz_den hr
    have hcross : 1 - β * z = (1 - β * φ z) * (c₁ + c₂ * z) := by
      have h1 := (div_eq_div_iff hφz_den hz_den).mp (by simpa only [inv_eq_one_div] using hr)
      linear_combination h1
    rw [show starRingEnd ℂ α = β from rfl, eq_div_iff (mul_ne_zero hβ0 hcz_ne)]
    linear_combination hcross
  · rintro ⟨c₁, c₂, hc_ne, hφ_eq⟩
    have hcz_ne := denom_ne_zero_of_mobius_originAndPoint_mapsTo_ball hα hα0 hc_ne hφmaps hφ_eq
    refine ⟨isClosed_innerModelSpace _, fun f hf ↦ ?_⟩
    rw [innerModelSpace_originAndPointBlaschkeMultiplier_eq_span hα hα0] at hf ⊢
    rw [Submodule.mem_span_pair] at hf
    obtain ⟨b₁, b₂, rfl⟩ := hf
    rw [map_add, map_smul, map_smul, compositionOp_hardyBasis_zero]
    refine Submodule.add_mem _ (Submodule.smul_mem _ b₁
        (Submodule.subset_span (Set.mem_insert _ _))) (Submodule.smul_mem _ b₂ ?_)
    rw [Submodule.mem_span_pair]
    refine ⟨-c₂ / β, c₁ + c₂ / β, ext_diskFunction fun z hz ↦ ?_⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz_den : 1 - β * z ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hα
    have hcz : c₁ + c₂ * z ≠ 0 := hcz_ne z hz
    have hLHS : ((-c₂ / β) • e₀ + (c₁ + c₂ / β) • kα).diskFunction z =
        (c₁ + c₂ * z) / (1 - β * z) := by
      rw [TauCeti.HardySpace.diskFunction_add _ _ hz1, TauCeti.HardySpace.diskFunction_smul,
        TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis,
        TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩ hz1, pow_zero, mul_one,
        show (1 - starRingEnd ℂ α * z) = 1 - β * z from rfl, inv_eq_one_div]
      field_simp [hβ0, hz_den]; ring
    have h1φ : 1 - β * φ z = (1 - β * z) / (c₁ + c₂ * z) := by
      rw [hφ_eq z hz, show starRingEnd ℂ α = β from rfl]; field_simp [hβ0, hcz]; ring
    rw [hLHS, TauCeti.HardySpace.diskFunction_compositionOp hφdiff hφmaps kα hz,
      TauCeti.HardySpace.diskFunction_reproducingKernel ⟨α, hα⟩ (mem_ball_zero_iff.mp (hφmaps hz)),
      show (1 - starRingEnd ℂ α * φ z) = 1 - β * φ z from rfl, h1φ, inv_div]

end OriginAndPoint

end Papers.arxiv_2108_05729
