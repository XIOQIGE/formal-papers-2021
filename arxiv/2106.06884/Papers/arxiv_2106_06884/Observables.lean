module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusef Maleki, "Stereographic Geometry of
   Coherence and Which-path Information", arXiv:2106.06884 (v1),
   https://arxiv.org/abs/2106.06884, DOI: https://doi.org/10.1364/OL.44.005513. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.Concurrence
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.Analysis.InnerProductSpace.TensorCompletion
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Two-Qubit Subspace Reduction, Pauli Observables, and Complementarity Measures

Formalizes the 2D Hilbert-space reduction to $\mathbb{C}^2 \otimes \mathbb{C}^2$ for any complex
inner product space of rank at least $2$, bridges to `QuantumInformation` and `TauCeti.pauli`,
reduced density matrices `rhoPhoton` and `rhoEnv`, phase-shift interferometry, and $V^2 + D^2 + C^2
= 1$ under standard Lean axioms. Main declarations: `exists_orthonormal_pair_span`,
`exists_orthonormal_pair_of_two_le_rank`, `exists_orthonormal_pair_of_two_le_finrank`,
`exists_reduced_twoQubit_of_orthonormal_pair`, `exists_reduced_twoQubit_of_smul`,
`twoQubit{Index,Space}Equiv`, `pauli{X,Y,Z}Matrix`, `pi1`, `pi2`, `q1NormSq`, `q2NormSq`,
`rhoPhoton`, `envCoherence`, `rhoEnv`, `phasePauliX`, `phaseShiftSingle`, `interferenceProb*`,
`visibility*`, `predictability*`, `spinFlipAmplitude*`, `concurrence*`, `envVisibility*`,
`envPredictability*`, `duality_entanglement_identity_of_norm`,
`env_duality_entanglement_identity_of_norm`.
-/

public section

namespace Papers.arxiv_2106_06884

open QuantumInformation hiding twoQubitSpaceEquiv twoQubitSpaceEquiv_def
  twoQubitSpaceEquiv_apply twoQubitSpaceEquiv_symm_apply
open scoped InnerProductSpace Kronecker Matrix TensorProduct

/-! ### Section 1: Two-Dimensional Subspace Reduction -/

section SubspaceReduction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma inner_self_eq_one {e : H} (he : ‖e‖ = 1) : ⟪e, e⟫_ℂ = 1 := by simp [he]
private lemma norm_inv_norm_smul {v : H} (hv : v ≠ 0) : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
private lemma smul_inv_norm_smul {v : H} (hv : v ≠ 0) : (‖v‖ : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v) =
    v := by
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),
    Complex.ofReal_one, one_smul]
private lemma exists_orth_unit_of_unit {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hef₀ : ⟪e₀, f₀⟫_ℂ = 0) {e : H} (he : ‖e‖ = 1) : ∃ f : H, ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 := by
  classical
  by_cases h0 : e₀ - ⟪e, e₀⟫_ℂ • e = 0
  · have h1 : f₀ - ⟪e, f₀⟫_ℂ • e ≠ 0 := by
      intro h1
      have he0 : e₀ = ⟪e, e₀⟫_ℂ • e := sub_eq_zero.mp h0
      have hf0 : f₀ = ⟪e, f₀⟫_ℂ • e := sub_eq_zero.mp h1
      have hm : starRingEnd ℂ ⟪e, e₀⟫_ℂ * ⟪e, f₀⟫_ℂ = 0 := by
        have h := hef₀
        rwa [he0, hf0, inner_smul_left, inner_smul_right, inner_self_eq_one he, mul_one] at h
      rcases mul_eq_zero.mp hm with ha | hb
      · have hc : ⟪e, e₀⟫_ℂ = 0 := by simpa using congrArg (starRingEnd ℂ) ha
        rw [hc, zero_smul] at he0; rw [he0, norm_zero] at he₀; norm_num at he₀
      · rw [hb, zero_smul] at hf0; rw [hf0, norm_zero] at hf₀; norm_num at hf₀
    exact ⟨_, norm_inv_norm_smul h1, by simp [inner_smul_right, inner_sub_right, he]⟩
  · exact ⟨_, norm_inv_norm_smul h0, by simp [inner_smul_right, inner_sub_right, he]⟩
private lemma norm_sq_smul_add_smul {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℂ = 0)
    (α β : ℂ) : ‖α • e + β • f‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  have horth : ⟪α • e, β • f⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, hef]; simp
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
    ← sq, ← sq, norm_smul, norm_smul, he, hf, mul_one, mul_one]
private noncomputable def twoQubitFromEntries (α₀ α₁ α₂ α₃ : ℂ) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦ ![![α₀, α₁], ![α₂, α₃]] p.1 p.2
private lemma norm_sq_twoQubitFromEntries (α₀ α₁ α₂ α₃ : ℂ) :
    ‖twoQubitFromEntries α₀ α₁ α₂ α₃‖ ^ 2 = (‖α₀‖ ^ 2 + ‖α₁‖ ^ 2) + (‖α₂‖ ^ 2 + ‖α₃‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [twoQubitFromEntries, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Given an orthonormal pair `{e₀, f₀}` in a complex inner product space `H`, any vectors
`χ₁, χ₂ : H` admit an orthonormal frame `{e, f}` and `ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)`
expanding `χ₁, χ₂` in `{e, f}` with `‖ψ‖ ^ 2 = ‖χ₁‖ ^ 2 + ‖χ₂‖ ^ 2`. -/
theorem exists_orthonormal_pair_span {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hef₀ : ⟪e₀, f₀⟫_ℂ = 0) (χ₁ χ₂ : H) :
    ∃ (e f : H) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 ∧ χ₁ = ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f ∧
      χ₂ = ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f ∧ ‖ψ‖ ^ 2 = ‖χ₁‖ ^ 2 + ‖χ₂‖ ^ 2 := by
  classical
  by_cases h₁ : χ₁ = 0
  · by_cases h₂ : χ₂ = 0
    · refine ⟨e₀, f₀, 0, he₀, hf₀, hef₀, ?_, ?_, ?_⟩ <;> simp [h₁, h₂]
    · let e : H := ((‖χ₂‖⁻¹ : ℝ) : ℂ) • χ₂
      have he : ‖e‖ = 1 := norm_inv_norm_smul h₂
      obtain ⟨f, hf, hef⟩ := exists_orth_unit_of_unit he₀ hf₀ hef₀ he
      refine ⟨e, f, twoQubitFromEntries 0 0 (‖χ₂‖ : ℂ) 0, he, hf, hef,
        by simp [twoQubitFromEntries, h₁], ?_,
        by rw [norm_sq_twoQubitFromEntries, norm_zero, h₁, norm_zero]; simp⟩
      simp only [twoQubitFromEntries, WithLp.ofLp_toLp, Matrix.cons_val_one,
        Matrix.cons_val_zero, zero_smul, add_zero]; exact (smul_inv_norm_smul h₂).symm
  · let e : H := ((‖χ₁‖⁻¹ : ℝ) : ℂ) • χ₁
    have he : ‖e‖ = 1 := norm_inv_norm_smul h₁
    have hχ₁_eq : χ₁ = (‖χ₁‖ : ℂ) • e := (smul_inv_norm_smul h₁).symm
    let w : H := χ₂ - ⟪e, χ₂⟫_ℂ • e
    have hew : ⟪e, w⟫_ℂ = 0 := by simp [w, inner_sub_right, inner_smul_right, he]
    by_cases hw : w = 0
    · obtain ⟨f, hf, hef⟩ := exists_orth_unit_of_unit he₀ hf₀ hef₀ he
      have hχ₂_eq : χ₂ = ⟪e, χ₂⟫_ℂ • e := sub_eq_zero.mp hw
      refine ⟨e, f, twoQubitFromEntries (‖χ₁‖ : ℂ) 0 ⟪e, χ₂⟫_ℂ 0, he, hf, hef,
        by simp [twoQubitFromEntries, ← hχ₁_eq], by simp [twoQubitFromEntries, ← hχ₂_eq], ?_⟩
      rw [norm_sq_twoQubitFromEntries, norm_zero, zero_pow two_ne_zero, add_zero, add_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      conv_rhs => rw [hχ₂_eq, norm_smul, he, mul_one]
    · let f : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hf : ‖f‖ = 1 := norm_inv_norm_smul hw
      have hef : ⟪e, f⟫_ℂ = 0 := by rw [inner_smul_right, hew, mul_zero]
      have hχ₂_eq : χ₂ = ⟪e, χ₂⟫_ℂ • e + (‖w‖ : ℂ) • f := by
        rw [smul_inv_norm_smul hw, add_sub_cancel]
      refine ⟨e, f, twoQubitFromEntries (‖χ₁‖ : ℂ) 0 ⟪e, χ₂⟫_ℂ (‖w‖ : ℂ), he, hf, hef,
        by simp [twoQubitFromEntries, ← hχ₁_eq],
        by simpa [twoQubitFromEntries, Complex.coe_smul] using hχ₂_eq, ?_⟩
      rw [norm_sq_twoQubitFromEntries]; conv_rhs => rw [hχ₂_eq, norm_sq_smul_add_smul he hf hef]
      simp

/-- Every complex inner product space `H` with `2 ≤ Module.rank ℂ H` (whether finite- or
infinite-dimensional) contains an orthonormal pair `{e₀, f₀}`. -/
theorem exists_orthonormal_pair_of_two_le_rank (hdim : 2 ≤ Module.rank ℂ H) :
    ∃ e₀ f₀ : H, ‖e₀‖ = 1 ∧ ‖f₀‖ = 1 ∧ ⟪e₀, f₀⟫_ℂ = 0 := by
  have hspan (s : Set H) (hs : ∀ x : H, x ∈ Submodule.span ℂ s) : 2 ≤ Cardinal.mk s := by
    have htop : (⊤ : Submodule ℂ H) = Submodule.span ℂ s := by ext x; simp [hs x]
    exact hdim.trans (by rw [← rank_top ℂ H, htop]; exact rank_span_le s)
  obtain ⟨u, hu⟩ : ∃ u : H, u ≠ 0 := by
    by_contra h; push Not at h; exact absurd (hspan ∅ (fun x ↦ by simp [h x])) (by simp)
  obtain ⟨v, hv⟩ : ∃ v : H, v ∉ Submodule.span ℂ ({u} : Set H) := by
    by_contra h; push Not at h; exact absurd (hspan {u} h) (by simp)
  let e₀ : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have he₀ : ‖e₀‖ = 1 := norm_inv_norm_smul hu
  let w : H := v - ⟪e₀, v⟫_ℂ • e₀
  have hw : w ≠ 0 := by
    intro hw0
    have hv_eq : v = (⟪e₀, v⟫_ℂ * ((‖u‖⁻¹ : ℝ) : ℂ)) • u := by
      have := sub_eq_zero.mp hw0; rwa [smul_smul] at this
    exact hv (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  exact ⟨e₀, ((‖w‖⁻¹ : ℝ) : ℂ) • w, he₀, norm_inv_norm_smul hw, by
    simp [w, inner_smul_right, inner_sub_right, he₀]⟩

/-- Every complex inner product space `H` with `2 ≤ Module.finrank ℂ H` contains an orthonormal
pair `{e₀, f₀}`. -/
theorem exists_orthonormal_pair_of_two_le_finrank (hdim : 2 ≤ Module.finrank ℂ H) :
    ∃ e₀ f₀ : H, ‖e₀‖ = 1 ∧ ‖f₀‖ = 1 ∧ ⟪e₀, f₀⟫_ℂ = 0 := by
  have : FiniteDimensional ℂ H := FiniteDimensional.of_finrank_pos (by omega)
  exact exists_orthonormal_pair_of_two_le_rank
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast hdim)

/-- Tensor-product reduction (`main.tex:174-182`, Eq. (1)–(2)) on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H`
via `TensorProduct.piLpTensorEquiv`: any bipartite state `μ |0⟩ ⊗ χ₁ + ν |1⟩ ⊗ χ₂` with `χ₁, χ₂`
spanning inside an orthonormal pair `{e₀, f₀}` is isometric to a two-qubit state `ψ` in
orthonormal basis vectors `{e, f}`. -/
theorem exists_reduced_twoQubit_tensorProduct {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hef₀ : ⟪e₀, f₀⟫_ℂ = 0) (μ ν : ℂ) (χ₁ χ₂ : H) :
    ∃ (e f : H) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 ∧
      TensorProduct.piLpTensorEquiv ℂ (Fin 2) H
        ((!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] (μ • χ₁) +
          (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] (ν • χ₂)) =
        !₂[ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f,
          ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f] ∧
      ‖ψ‖ ^ 2 =
        ‖(!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] (μ • χ₁) +
          (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] (ν • χ₂)‖ ^ 2 := by
  obtain ⟨e, f, ψ, he, hf, hef, h1, h2, hnorm⟩ :=
    exists_orthonormal_pair_span he₀ hf₀ hef₀ (μ • χ₁) (ν • χ₂)
  let Φ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H :=
    (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] (μ • χ₁) +
      (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] (ν • χ₂)
  have hmap : TensorProduct.piLpTensorEquiv ℂ (Fin 2) H Φ =
      !₂[ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f,
        ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f] := by
    simp only [Φ, map_add, TensorProduct.piLpTensorEquiv_tmul]
    ext i
    fin_cases i
    · simp [h1]
    · simp [h2]
  have hΦnorm : ‖Φ‖ ^ 2 = ‖μ • χ₁‖ ^ 2 + ‖ν • χ₂‖ ^ 2 := by
    have hpi : ‖TensorProduct.piLpTensorEquiv ℂ (Fin 2) H Φ‖ = ‖Φ‖ :=
      (TensorProduct.piLpTensorEquiv ℂ (Fin 2) H).norm_map Φ
    rw [← hpi, hmap, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [← h1, ← h2]
  exact ⟨e, f, ψ, he, hf, hef, hmap, hnorm.trans hΦnorm.symm⟩

/-- Direct tensor-product reduction on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H` from
`2 ≤ Module.rank ℂ H` without a preselected orthonormal pair. -/
theorem exists_reduced_twoQubit_tensorProduct_of_two_le_rank
    (hdim : 2 ≤ Module.rank ℂ H) (μ ν : ℂ) (χ₁ χ₂ : H) :
    ∃ (e f : H) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 ∧
      TensorProduct.piLpTensorEquiv ℂ (Fin 2) H
        (μ • ((!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] χ₁) +
          ν • ((!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] χ₂)) =
        !₂[ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f,
          ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f] ∧
      ‖ψ‖ ^ 2 =
        ‖μ • ((!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] χ₁) +
          ν • ((!₂[0, 1] : EuclideanSpace ℂ (Fin 2)) ⊗ₜ[ℂ] χ₂)‖ ^ 2 := by
  obtain ⟨e₀, f₀, he₀, hf₀, hef₀⟩ := exists_orthonormal_pair_of_two_le_rank hdim
  simpa only [TensorProduct.smul_tmul', TensorProduct.smul_tmul] using
    exists_reduced_twoQubit_tensorProduct he₀ hf₀ hef₀ μ ν χ₁ χ₂

private noncomputable def subspacePiLpLin (e f : H) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ] PiLp 2 (fun _ : Fin 2 ↦ H) where
  toFun ψ := !₂[ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f,
    ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f]
  map_add' ψ φ := PiLp.ext fun i ↦ by
    fin_cases i <;> simp [add_smul] <;> abel
  map_smul' c ψ := PiLp.ext fun i ↦ by
    fin_cases i <;> simp [smul_add, smul_smul]

/-- Canonical `ℂ`-linear isometric embedding of `EuclideanSpace ℂ (Fin 2 × Fin 2)` into
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H` induced by an orthonormal pair `{e, f}` in `H`. -/
noncomputable def subspaceTensorIsometry {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0) :
    EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) ⊗[ℂ] H :=
  (TensorProduct.piLpTensorEquiv ℂ (Fin 2) H).symm.toLinearIsometry.comp
    ⟨subspacePiLpLin e f, fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
      rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [subspacePiLpLin, norm_sq_smul_add_smul he hf hef, add_assoc]⟩

/-- Coordinate expansion of `subspaceTensorIsometry`. -/
@[simp] theorem subspaceTensorIsometry_apply {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    subspaceTensorIsometry he hf hef ψ =
      (TensorProduct.piLpTensorEquiv ℂ (Fin 2) H).symm
        !₂[ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f,
          ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f] := by
  simp [subspaceTensorIsometry, subspacePiLpLin]

private lemma rTensor_subspaceTensorIsometry {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ((A.toEuclideanLin.toContinuousLinearMap).rTensor H) (subspaceTensorIsometry he hf hef ψ) =
      subspaceTensorIsometry he hf hef
        ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ) := by
  apply (TensorProduct.piLpTensorEquiv ℂ (Fin 2) H).injective
  let g : PiLp 2 (fun _ : Fin 2 ↦ H) := !₂[ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f,
    ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f]
  have hsub : subspaceTensorIsometry he hf hef ψ =
      ∑ j : Fin 2, EuclideanSpace.single j (1 : ℂ) ⊗ₜ[ℂ] g.ofLp j := by
    rw [subspaceTensorIsometry_apply, TensorProduct.piLpTensorEquiv_symm_apply]
  rw [hsub, map_sum]
  simp only [ContinuousLinearMap.rTensor_tmul, LinearMap.coe_toContinuousLinearMap',
    map_sum, TensorProduct.piLpTensorEquiv_tmul, subspaceTensorIsometry_apply,
    LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext; intro i
  fin_cases i <;>
    simp [g, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fintype.sum_prod_type, Matrix.one_apply, add_smul, smul_add, smul_smul] <;> abel

/-- Matrix elements of `A ⊗ I_H` in the embedded two-qubit subspace match `A ⊗ₖ 1` on
`EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
theorem inner_subspaceTensorIsometry_rTensor {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫_ℂ = 0) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    ⟪subspaceTensorIsometry he hf hef ψ,
      ((A.toEuclideanLin.toContinuousLinearMap).rTensor H)
        (subspaceTensorIsometry he hf hef ψ)⟫_ℂ =
      ⟪ψ, (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ := by
  rw [rTensor_subspaceTensorIsometry, (subspaceTensorIsometry he hf hef).inner_map_map]

end SubspaceReduction

/-! ### Section 2: Two-Qubit Space Bridge and Pauli Matrices -/

/-- Canonical index bijection `(Fin 2 × Fin 2) ≃ (Fin 2 → Bool)` compatible with `finTwoEquiv`. -/
abbrev twoQubitIndexEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Bool) := twoQubitProdEquiv
/-- Definitional expansion of `twoQubitIndexEquiv`. -/
theorem twoQubitIndexEquiv_def : twoQubitIndexEquiv = twoQubitProdEquiv := rfl
/-- Evaluation of `twoQubitIndexEquiv` on a pair `p : Fin 2 × Fin 2`. -/
theorem twoQubitIndexEquiv_apply (p : Fin 2 × Fin 2) :
    twoQubitIndexEquiv p = ![finTwoEquiv p.1, finTwoEquiv p.2] := twoQubitProdEquiv_apply p
/-- Evaluation of `twoQubitIndexEquiv.symm` on a two-bit string `x`. -/
theorem twoQubitIndexEquiv_symm_apply (x : Fin 2 → Bool) :
    twoQubitIndexEquiv.symm x = (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1)) :=
  twoQubitProdEquiv_symm_apply x
/-- Canonical `ℂ`-linear isometric equivalence between `EuclideanSpace ℂ (Fin 2 × Fin 2)` and
`QubitSpace 2`. -/
noncomputable abbrev twoQubitSpaceEquiv :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℂ] QubitSpace 2 := QuantumInformation.twoQubitSpaceEquiv
/-- Definitional expansion of `twoQubitSpaceEquiv`. -/
theorem twoQubitSpaceEquiv_def : twoQubitSpaceEquiv = QuantumInformation.twoQubitSpaceEquiv := rfl
/-- Coordinate evaluation of `twoQubitSpaceEquiv`. -/
theorem twoQubitSpaceEquiv_apply (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (x : Fin 2 → Bool) :
    (twoQubitSpaceEquiv ψ).ofLp x = ψ.ofLp (finTwoEquiv.symm (x 0), finTwoEquiv.symm (x 1)) :=
  QuantumInformation.twoQubitSpaceEquiv_apply ψ x
/-- Coordinate evaluation of `twoQubitSpaceEquiv.symm`. -/
theorem twoQubitSpaceEquiv_symm_apply (ψ : QubitSpace 2) (p : Fin 2 × Fin 2) :
    (twoQubitSpaceEquiv.symm ψ).ofLp p = ψ.ofLp ![finTwoEquiv p.1, finTwoEquiv p.2] :=
  QuantumInformation.twoQubitSpaceEquiv_symm_apply ψ p

/-- Complexified single-qubit Pauli-$X$ matrix `![![0, 1], ![1, 0]]`. -/
abbrev pauliXMatrix : Matrix (Fin 2) (Fin 2) ℂ := pauliXMatC
/-- Definitional expansion of `pauliXMatrix`. -/
theorem pauliXMatrix_def : pauliXMatrix = pauliXMatC := rfl
/-- Entrywise evaluation of `pauliXMatrix`. -/
theorem pauliXMatrix_apply (i j : Fin 2) : pauliXMatrix i j = (pauliXMat i j : ℂ) :=
    pauliXMatC_apply i j
/-- Single-qubit Pauli-$Y$ matrix `![![0, -i], ![i, 0]]`. -/
noncomputable abbrev pauliYMatrix : Matrix (Fin 2) (Fin 2) ℂ := pauliYMat
/-- Definitional expansion of `pauliYMatrix`. -/
theorem pauliYMatrix_def : pauliYMatrix = pauliYMat := rfl
/-- Entrywise evaluation of `pauliYMatrix`. -/
theorem pauliYMatrix_apply (i j : Fin 2) : pauliYMatrix i j = pauliYMat i j := rfl
/-- Complexified single-qubit Pauli-$Z$ matrix `![![1, 0], ![0, -1]]`. -/
abbrev pauliZMatrix : Matrix (Fin 2) (Fin 2) ℂ := pauliZMatC
/-- Definitional expansion of `pauliZMatrix`. -/
theorem pauliZMatrix_def : pauliZMatrix = pauliZMatC := rfl
/-- Entrywise evaluation of `pauliZMatrix`. -/
theorem pauliZMatrix_apply (i j : Fin 2) : pauliZMatrix i j = (pauliZMat i j : ℂ) :=
    pauliZMatC_apply i j

/-- Expansion of `TauCeti.pauli x` in the complex Pauli matrix basis `{σ_x, σ_y, σ_z}`. -/
theorem pauli_eq_sum_pauliMatrix (x : Fin 3 → ℝ) : TauCeti.pauli x =
    (x 0 : ℂ) • pauliXMatrix + (x 1 : ℂ) • pauliYMatrix + (x 2 : ℂ) • pauliZMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]; ring
/-- Action of `pauliXMatrix` matches `pauliXOp 0` via `singleQubitSpaceEquiv`. -/
theorem pauliX_toEuclideanLin_eq : Matrix.toEuclideanLin pauliXMatrix =
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliXOp 0 ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap :=
  singleQubitSpaceEquiv_pauliXOp.symm
/-- Action of `pauliYMatrix` matches `pauliYOp 0` via `singleQubitSpaceEquiv`. -/
theorem pauliY_toEuclideanLin_eq : Matrix.toEuclideanLin pauliYMatrix =
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliYOp 0 ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap :=
  singleQubitSpaceEquiv_pauliYOp.symm
/-- Action of `pauliZMatrix` matches `pauliZOp 0` via `singleQubitSpaceEquiv`. -/
theorem pauliZ_toEuclideanLin_eq : Matrix.toEuclideanLin pauliZMatrix =
    singleQubitSpaceEquiv.toLinearMap ∘ₗ pauliZOp 0 ∘ₗ singleQubitSpaceEquiv.symm.toLinearMap :=
  singleQubitSpaceEquiv_pauliZOp.symm

/-! ### Section 3: Core Algebraic Invariants -/

section TwoQubitStates
variable (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2))

/-- Coherence invariant `π₁(ψ) = conj (ψ (1, 0)) * ψ (0, 0) + conj (ψ (1, 1)) * ψ (0, 1)`. -/
def pi1 : ℂ := star (ψ.ofLp (1, 0)) * ψ.ofLp (0, 0) + star (ψ.ofLp (1, 1)) * ψ.ofLp (0, 1)
/-- Definitional expansion of `pi1`. -/
theorem pi1_def : pi1 = fun ψ ↦
    star (ψ.ofLp (1, 0)) * ψ.ofLp (0, 0) + star (ψ.ofLp (1, 1)) * ψ.ofLp (0, 1) := by rfl
/-- Evaluation of `pi1` on a two-qubit vector `ψ`. -/
@[simp] theorem pi1_apply : pi1 ψ =
    star (ψ.ofLp (1, 0)) * ψ.ofLp (0, 0) + star (ψ.ofLp (1, 1)) * ψ.ofLp (0, 1) := by rfl
/-- Entanglement invariant `π₂(ψ) = ψ (0, 1) * ψ (1, 0) - ψ (0, 0) * ψ (1, 1)`. -/
def pi2 : ℂ := ψ.ofLp (0, 1) * ψ.ofLp (1, 0) - ψ.ofLp (0, 0) * ψ.ofLp (1, 1)
/-- Definitional expansion of `pi2`. -/
theorem pi2_def :
    pi2 = fun ψ ↦ ψ.ofLp (0, 1) * ψ.ofLp (1, 0) - ψ.ofLp (0, 0) * ψ.ofLp (1, 1) := by rfl
/-- Evaluation of `pi2` on a two-qubit vector `ψ`. -/
@[simp] theorem pi2_apply :
    pi2 ψ = ψ.ofLp (0, 1) * ψ.ofLp (1, 0) - ψ.ofLp (0, 0) * ψ.ofLp (1, 1) := by rfl
/-- Probability weight of photon basis state `|0⟩`: `‖ψ (0, 0)‖ ^ 2 + ‖ψ (0, 1)‖ ^ 2`. -/
noncomputable def q1NormSq : ℝ := ‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (0, 1)‖ ^ 2
/-- Definitional expansion of `q1NormSq`. -/
theorem q1NormSq_def : q1NormSq = fun ψ ↦ ‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (0, 1)‖ ^ 2 := by rfl
/-- Evaluation of `q1NormSq` on a two-qubit vector `ψ`. -/
@[simp] theorem q1NormSq_apply : q1NormSq ψ = ‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (0, 1)‖ ^ 2 := by rfl
/-- Probability weight of photon basis state `|1⟩`: `‖ψ (1, 0)‖ ^ 2 + ‖ψ (1, 1)‖ ^ 2`. -/
noncomputable def q2NormSq : ℝ := ‖ψ.ofLp (1, 0)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2
/-- Definitional expansion of `q2NormSq`. -/
theorem q2NormSq_def : q2NormSq = fun ψ ↦ ‖ψ.ofLp (1, 0)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2 := by rfl
/-- Evaluation of `q2NormSq` on a two-qubit vector `ψ`. -/
@[simp] theorem q2NormSq_apply : q2NormSq ψ = ‖ψ.ofLp (1, 0)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2 := by rfl
/-- Total probability decomposition: `q1NormSq ψ + q2NormSq ψ = ‖ψ‖ ^ 2`. -/
theorem q1NormSq_add_q2NormSq : q1NormSq ψ + q2NormSq ψ = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp [add_assoc]
/-- Lagrange identity `‖pi1 ψ‖ ^ 2 + ‖pi2 ψ‖ ^ 2 = q1NormSq ψ * q2NormSq ψ`. -/
theorem norm_sq_pi1_add_norm_sq_pi2 : ‖pi1 ψ‖ ^ 2 + ‖pi2 ψ‖ ^ 2 = q1NormSq ψ * q2NormSq ψ := by
  simp only [Complex.sq_norm, Complex.normSq_apply, pi1_apply, pi2_apply, q1NormSq_apply,
    q2NormSq_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im]; ring

/-! ### Section 4: Reduced Density Matrices -/

/-- Reduced density matrix of the first (photon) qubit: `Tr_2 |ψ⟩⟨ψ|`. -/
noncomputable def rhoPhoton : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.pureStateDensity ψ).partialTraceRight
/-- Definitional expansion of `rhoPhoton`. -/
theorem rhoPhoton_def : rhoPhoton = fun ψ ↦ (Matrix.pureStateDensity ψ).partialTraceRight := by rfl
/-- Entrywise matrix form of `rhoPhoton`. -/
@[simp] theorem rhoPhoton_apply (i j : Fin 2) : rhoPhoton ψ i j =
    ![![((q1NormSq ψ : ℝ) : ℂ), pi1 ψ], ![star (pi1 ψ), ((q2NormSq ψ : ℝ) : ℂ)]] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoPhoton_def, Matrix.partialTraceRight_apply, Matrix.pureStateDensity_apply,
      Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add,
      star_add, star_mul] <;> ring
/-- The `(0, 0)` entry of `rhoPhoton ψ` equals `(q1NormSq ψ : ℂ)`. -/
theorem rhoPhoton_apply_00 : rhoPhoton ψ 0 0 = ((q1NormSq ψ : ℝ) : ℂ) := by simp
/-- The `(0, 1)` entry of `rhoPhoton ψ` equals `pi1 ψ`. -/
theorem rhoPhoton_apply_01 : rhoPhoton ψ 0 1 = pi1 ψ := by simp
/-- The `(1, 0)` entry of `rhoPhoton ψ` equals `star (pi1 ψ)`. -/
theorem rhoPhoton_apply_10 : rhoPhoton ψ 1 0 = star (pi1 ψ) := by simp
/-- The `(1, 1)` entry of `rhoPhoton ψ` equals `(q2NormSq ψ : ℂ)`. -/
theorem rhoPhoton_apply_11 : rhoPhoton ψ 1 1 = ((q2NormSq ψ : ℝ) : ℂ) := by simp
/-- Coherence invariant of the second (environment) qubit. -/
def envCoherence : ℂ :=
  star (ψ.ofLp (0, 1)) * ψ.ofLp (0, 0) + star (ψ.ofLp (1, 1)) * ψ.ofLp (1, 0)
/-- Definitional expansion of `envCoherence`. -/
theorem envCoherence_def : envCoherence = fun ψ ↦
    star (ψ.ofLp (0, 1)) * ψ.ofLp (0, 0) + star (ψ.ofLp (1, 1)) * ψ.ofLp (1, 0) := by rfl
/-- Evaluation of `envCoherence` on a two-qubit vector `ψ`. -/
@[simp] theorem envCoherence_apply : envCoherence ψ =
    star (ψ.ofLp (0, 1)) * ψ.ofLp (0, 0) + star (ψ.ofLp (1, 1)) * ψ.ofLp (1, 0) := by rfl
/-- Reduced density matrix of the second (environment) qubit: `Tr_1 |ψ⟩⟨ψ|`. -/
noncomputable def rhoEnv : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.pureStateDensity ψ).partialTraceLeft
/-- Definitional expansion of `rhoEnv`. -/
theorem rhoEnv_def : rhoEnv = fun ψ ↦ (Matrix.pureStateDensity ψ).partialTraceLeft := by rfl
/-- Entrywise matrix form of `rhoEnv`. -/
@[simp] theorem rhoEnv_apply (i j : Fin 2) : rhoEnv ψ i j =
    ![![((‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (1, 0)‖ ^ 2 : ℝ) : ℂ), envCoherence ψ],
      ![star (envCoherence ψ),
        ((‖ψ.ofLp (0, 1)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2 : ℝ) : ℂ)]] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [rhoEnv_def, Matrix.partialTraceLeft_apply, Matrix.pureStateDensity_apply,
      Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add,
      star_add, star_mul] <;> ring
end TwoQubitStates

/-- For a unit two-qubit vector `ψ`, `rhoPhoton ψ` is a density matrix. -/
theorem isDensityMatrix_rhoPhoton {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (rhoPhoton ψ).IsDensityMatrix :=
  rhoPhoton_def ▸ (Matrix.isDensityMatrix_pureStateDensity
    (mem_sphere_zero_iff_norm.mp hψ)).partialTraceRight
/-- For a unit two-qubit vector `ψ`, `rhoEnv ψ` is a density matrix. -/
theorem isDensityMatrix_rhoEnv {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (rhoEnv ψ).IsDensityMatrix :=
  rhoEnv_def ▸ (Matrix.isDensityMatrix_pureStateDensity
    (mem_sphere_zero_iff_norm.mp hψ)).partialTraceLeft
/-- Given an orthonormal pair `{e₀, f₀}` and states `χ₁, χ₂ : H` with `‖χ₁‖ ^ 2 + ‖χ₂‖ ^ 2 = 1`,
produces an orthonormal frame `{e, f}` and `ψ ∈ Metric.sphere 0 1` realizing `rhoPhoton ψ`. -/
theorem exists_reduced_twoQubit_of_orthonormal_pair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hef₀ : ⟪e₀, f₀⟫_ℂ = 0) {χ₁ χ₂ : H} (hnorm : ‖χ₁‖ ^ 2 + ‖χ₂‖ ^ 2 = 1) :
    ∃ (e f : H) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 ∧ χ₁ = ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f ∧
      χ₂ = ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f ∧
      ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 ∧
      rhoPhoton ψ = !![((‖χ₁‖ ^ 2 : ℝ) : ℂ), ⟪χ₂, χ₁⟫_ℂ; ⟪χ₁, χ₂⟫_ℂ, ((‖χ₂‖ ^ 2 : ℝ) : ℂ)] := by
  obtain ⟨e, f, ψ, he, hf, hef, hχ₁, hχ₂, hψn⟩ := exists_orthonormal_pair_span he₀ hf₀ hef₀ χ₁ χ₂
  have hψ1 : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg ψ, hψn, hnorm]
  have hfe : ⟪f, e⟫_ℂ = 0 := by rw [← inner_conj_symm, hef, map_zero]
  have hq1 : q1NormSq ψ = ‖χ₁‖ ^ 2 := by rw [hχ₁, norm_sq_smul_add_smul he hf hef, q1NormSq_apply]
  have hq2 : q2NormSq ψ = ‖χ₂‖ ^ 2 := by rw [hχ₂, norm_sq_smul_add_smul he hf hef, q2NormSq_apply]
  have h21 : ⟪χ₂, χ₁⟫_ℂ = pi1 ψ := by
    rw [hχ₁, hχ₂]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_eq_one he, inner_self_eq_one hf, hef, hfe, mul_one, mul_zero, add_zero, zero_add,
      pi1_apply, Complex.star_def]; ring
  have h12 : ⟪χ₁, χ₂⟫_ℂ = star (pi1 ψ) := by rw [← h21, ← inner_conj_symm, Complex.star_def]
  refine ⟨e, f, ψ, he, hf, hef, hχ₁, hχ₂, hψ1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-q1NormSq_apply, -q2NormSq_apply, hq1, hq2, h21, h12]
/-- Direct reduction of `μ |0⟩ |χ₁⟩ + ν |1⟩ |χ₂⟩` in any `H` with `2 ≤ Module.rank ℂ H`. -/
theorem exists_reduced_twoQubit_of_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hdim : 2 ≤ Module.rank ℂ H) {μ ν : ℂ} {χ₁ χ₂ : H}
    (hnorm : ‖μ‖ ^ 2 * ‖χ₁‖ ^ 2 + ‖ν‖ ^ 2 * ‖χ₂‖ ^ 2 = 1) :
    ∃ (e f : H) (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)),
      ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫_ℂ = 0 ∧ μ • χ₁ = ψ.ofLp (0, 0) • e + ψ.ofLp (0, 1) • f ∧
      ν • χ₂ = ψ.ofLp (1, 0) • e + ψ.ofLp (1, 1) • f ∧
      ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 ∧
      rhoPhoton ψ = !![((‖μ • χ₁‖ ^ 2 : ℝ) : ℂ), ⟪ν • χ₂, μ • χ₁⟫_ℂ;
        ⟪μ • χ₁, ν • χ₂⟫_ℂ, ((‖ν • χ₂‖ ^ 2 : ℝ) : ℂ)] := by
  obtain ⟨e₀, f₀, he₀, hf₀, hef₀⟩ := exists_orthonormal_pair_of_two_le_rank hdim
  exact exists_reduced_twoQubit_of_orthonormal_pair he₀ hf₀ hef₀
    (by simpa only [norm_smul, mul_pow] using hnorm)

/-! ### Section 5: Duality and Entanglement Observables -/

/-- Phase-shifted Pauli-$X$ observable `|0⟩⟨1| e^{iφ} + |1⟩⟨0| e^{-iφ}`. -/
noncomputable def phasePauliX (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 1 => Complex.exp (Complex.I * φ)
    | 1, 0 => Complex.exp (-Complex.I * φ)
    | _, _ => 0
/-- Definitional expansion of `phasePauliX`. -/
theorem phasePauliX_def : phasePauliX = fun φ ↦ Matrix.of fun
    | 0, 1 => Complex.exp (Complex.I * φ)
    | 1, 0 => Complex.exp (-Complex.I * φ)
    | _, _ => 0 := by rfl
/-- Entrywise evaluation of `phasePauliX`. -/
@[simp] theorem phasePauliX_apply (φ : ℝ) (i j : Fin 2) : phasePauliX φ i j =
    ![![0, Complex.exp (Complex.I * φ)], ![Complex.exp (-(Complex.I * φ)), 0]] i j := by
  fin_cases i <;> fin_cases j <;> simp [phasePauliX_def, neg_mul]
/-- At `φ = 0`, `phasePauliX 0` equals `pauliXMatrix`. -/
@[simp] theorem phasePauliX_zero : phasePauliX 0 = pauliXMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Single-qubit relative phase-shift gate `diag(1, e^{iφ})`. -/
noncomputable def phaseShiftSingle (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 1, 1 => Complex.exp (Complex.I * φ) | _, _ => 0
/-- Definitional expansion of `phaseShiftSingle`. -/
theorem phaseShiftSingle_def : phaseShiftSingle = fun φ ↦
    Matrix.of fun | 0, 0 => 1 | 1, 1 => Complex.exp (Complex.I * φ) | _, _ => 0 := by rfl
/-- Entrywise evaluation of `phaseShiftSingle`. -/
@[simp] theorem phaseShiftSingle_apply (φ : ℝ) (i j : Fin 2) : phaseShiftSingle φ i j =
    ![![1, 0], ![0, Complex.exp (Complex.I * φ)]] i j := by
  fin_cases i <;> fin_cases j <;> simp [phaseShiftSingle_def]

section DualityObservables
variable (ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)) (ρ : Matrix (Fin 2) (Fin 2) ℂ)

/-- Interferometric detection probability `⟨ψ | (1/2)(1 + phasePauliX φ) ⊗ I | ψ⟩`. -/
noncomputable def interferenceProb (φ : ℝ) : ℝ :=
  (⟪ψ, (((1 / 2 : ℂ) • (1 + phasePauliX φ)) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re
/-- Definitional expansion of `interferenceProb`. -/
theorem interferenceProb_def : interferenceProb = fun ψ φ ↦
    (⟪ψ, (((1 / 2 : ℂ) • (1 + phasePauliX φ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re := by rfl
/-- Evaluation of `interferenceProb` on `ψ` and `φ`. -/
@[simp] theorem interferenceProb_apply (φ : ℝ) : interferenceProb ψ φ =
    (⟪ψ, (((1 / 2 : ℂ) • (1 + phasePauliX φ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re := by rfl
/-- At `φ = 0`, `interferenceProb ψ 0` uses `(1 / 2)(1 + σ_x) ⊗ I`. -/
theorem interferenceProb_zero : interferenceProb ψ 0 =
    (⟪ψ, (((1 / 2 : ℂ) • (1 + pauliXMatrix)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re := by
  rw [interferenceProb_apply, phasePauliX_zero]
/-- Fringe-modulation formula:
`interferenceProb ψ φ = (1 / 2) * (‖ψ‖ ^ 2 + 2 * ‖pi1 ψ‖ * Real.cos (Complex.arg (pi1 ψ) - φ))`. -/
theorem interferenceProb_eq (φ : ℝ) : interferenceProb ψ φ =
    (1 / 2 : ℝ) * (‖ψ‖ ^ 2 + 2 * ‖pi1 ψ‖ * Real.cos (Complex.arg (pi1 ψ) - φ)) := by
  have hexp : star (Complex.exp (-(Complex.I * (φ : ℂ)))) = Complex.exp (Complex.I * φ) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) =
      ψ.ofLp (0, 0) * star (ψ.ofLp (0, 0)) + ψ.ofLp (0, 1) * star (ψ.ofLp (0, 1)) +
      ψ.ofLp (1, 0) * star (ψ.ofLp (1, 0)) + ψ.ofLp (1, 1) * star (ψ.ofLp (1, 1)) := by
    rw [← q1NormSq_add_q2NormSq ψ]; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
  have hinner : ⟪ψ, (((1 / 2 : ℂ) • (1 + phasePauliX φ)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ =
        ((1 / 2 : ℝ) : ℂ) * (((‖ψ‖ ^ 2 : ℝ) : ℂ) + (pi1 ψ * Complex.exp (-Complex.I * φ) +
          star (pi1 ψ * Complex.exp (-Complex.I * φ)))) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, phasePauliX_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul, Fin.reduceEq,
      ↓reduceIte, add_zero, zero_add, mul_one, mul_zero, ← Complex.star_def, neg_mul]
    rw [hnorm, pi1_apply, star_mul, hexp, star_add, star_mul, star_mul, star_star, star_star]
    push_cast; ring
  have hre : (pi1 ψ * Complex.exp (-Complex.I * φ) +
      star (pi1 ψ * Complex.exp (-Complex.I * φ))).re =
      2 * (‖pi1 ψ‖ * Real.cos (Complex.arg (pi1 ψ) - φ)) := by
    rw [Complex.add_re, Complex.star_def, Complex.conj_re, ← two_mul]
    have hmul : pi1 ψ * Complex.exp (-Complex.I * φ) =
        (‖pi1 ψ‖ : ℂ) * Complex.exp (((Complex.arg (pi1 ψ) - φ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (pi1 ψ)]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [interferenceProb_apply, hinner]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, hre]; ring
/-- Zero-phase detection formula `p_D = (1 / 2) (‖ψ‖ ^ 2 + 2 ‖π₁(ψ)‖ cos(arg π₁(ψ)))`. -/
theorem interferenceProb_zero_eq_arg : interferenceProb ψ 0 =
    (1 / 2 : ℝ) * (‖ψ‖ ^ 2 + 2 * ‖pi1 ψ‖ * Real.cos (Complex.arg (pi1 ψ))) := by
  rw [interferenceProb_eq, sub_zero]
/-- Equivalence between `interferenceProb ψ φ` and applying `phaseShiftSingle φ ⊗ I` before
measuring `(1 / 2)(1 + σ_x) ⊗ I`. -/
theorem interferenceProb_eq_phaseShift (φ : ℝ) : interferenceProb ψ φ =
    (⟪(phaseShiftSingle φ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ,
      (((1 / 2 : ℂ) • (1 + pauliXMatrix)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin
        ((phaseShiftSingle φ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ)⟫_ℂ).re := by
  have hconj : (phaseShiftSingle φ)ᴴ * ((1 / 2 : ℂ) • (1 + pauliXMatrix)) * phaseShiftSingle φ =
      (1 / 2 : ℂ) • (1 + phasePauliX φ) := by
    have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.exp (-(Complex.I * (φ : ℂ))) := by rw [← Complex.exp_conj]; simp
    ext i j; fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hexp, mul_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hexp, mul_right_comm, ← Complex.exp_add]
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
    one_mul, hconj, interferenceProb_apply]

/-- Interference visibility `V = 2 * ‖π₁(ψ)‖` of the first qubit. -/
noncomputable def visibility : ℝ := 2 * ‖pi1 ψ‖
/-- Definitional expansion of `visibility`. -/
theorem visibility_def : visibility = fun ψ ↦ 2 * ‖pi1 ψ‖ := by rfl
/-- Evaluation of `visibility`. -/
@[simp] theorem visibility_apply : visibility ψ = 2 * ‖pi1 ψ‖ := by rfl
/-- Interference visibility `2 * ‖ρ 0 1‖` of a `2 × 2` density matrix `ρ`. -/
noncomputable def matrixVisibility : ℝ := 2 * ‖ρ 0 1‖
/-- Definitional expansion of `matrixVisibility`. -/
theorem matrixVisibility_def : matrixVisibility = fun ρ ↦ 2 * ‖ρ 0 1‖ := by rfl
/-- Evaluation of `matrixVisibility`. -/
@[simp] theorem matrixVisibility_apply : matrixVisibility ρ = 2 * ‖ρ 0 1‖ := by rfl
/-- `visibility ψ` equals `matrixVisibility (rhoPhoton ψ)`. -/
theorem visibility_eq_matrixVisibility_rhoPhoton : visibility ψ = matrixVisibility (rhoPhoton ψ) :=
  by simp
/-- Which-path predictability `D = |q1NormSq ψ - q2NormSq ψ|` of the first qubit. -/
noncomputable def predictability : ℝ := |q1NormSq ψ - q2NormSq ψ|
/-- Definitional expansion of `predictability`. -/
theorem predictability_def : predictability = fun ψ ↦ |q1NormSq ψ - q2NormSq ψ| := by rfl
/-- Evaluation of `predictability`. -/
@[simp] theorem predictability_apply : predictability ψ = |q1NormSq ψ - q2NormSq ψ| := by rfl
/-- Normalized which-path predictability ratio `|p₀ - p₁| / (p₀ + p₁)` of the first qubit. -/
noncomputable def predictabilityRatio : ℝ := |q1NormSq ψ - q2NormSq ψ| / (q1NormSq ψ + q2NormSq ψ)
/-- Definitional expansion of `predictabilityRatio`. -/
theorem predictabilityRatio_def :
    predictabilityRatio = fun ψ ↦ |q1NormSq ψ - q2NormSq ψ| / (q1NormSq ψ + q2NormSq ψ) := by rfl
/-- Evaluation of `predictabilityRatio`. -/
@[simp] theorem predictabilityRatio_apply :
    predictabilityRatio ψ = |q1NormSq ψ - q2NormSq ψ| / (q1NormSq ψ + q2NormSq ψ) := by rfl
/-- Which-path predictability `|(ρ 0 0).re - (ρ 1 1).re|` of a `2 × 2` density matrix `ρ`. -/
def matrixPredictability : ℝ := |(ρ 0 0).re - (ρ 1 1).re|
/-- Definitional expansion of `matrixPredictability`. -/
theorem matrixPredictability_def :
    matrixPredictability = fun ρ ↦ |(ρ 0 0).re - (ρ 1 1).re| := by rfl
/-- Evaluation of `matrixPredictability`. -/
@[simp] theorem matrixPredictability_apply :
    matrixPredictability ρ = |(ρ 0 0).re - (ρ 1 1).re| := by rfl
/-- `predictability ψ` equals `matrixPredictability (rhoPhoton ψ)`. -/
theorem predictability_eq_matrixPredictability_rhoPhoton :
    predictability ψ = matrixPredictability (rhoPhoton ψ) := by
  simp only [predictability_apply, matrixPredictability_apply, rhoPhoton_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]
/-- Spin-flip amplitude `⟨ψ* | σ_y ⊗ σ_y | ψ⟩` of a two-qubit state `ψ`. -/
noncomputable abbrev spinFlipAmplitude : EuclideanSpace ℂ (Fin 2 × Fin 2) → ℂ :=
  twoQubitSpinFlipAmplitude
/-- Definitional expansion of `spinFlipAmplitude`. -/
theorem spinFlipAmplitude_def : spinFlipAmplitude = twoQubitSpinFlipAmplitude := rfl
/-- Evaluation of `spinFlipAmplitude`. -/
theorem spinFlipAmplitude_apply : spinFlipAmplitude ψ =
    ⟪twoQubitConj ψ, (pauliYMatrix ⊗ₖ pauliYMatrix).toEuclideanLin ψ⟫_ℂ :=
  twoQubitSpinFlipAmplitude_apply ψ
/-- Explicit algebraic formula: `spinFlipAmplitude ψ = 2 * pi2 ψ`. -/
theorem spinFlipAmplitude_eq : spinFlipAmplitude ψ = 2 * pi2 ψ := twoQubitSpinFlipAmplitude_eq ψ
/-- Wootters concurrence `C = ‖⟨ψ* | σ_y ⊗ σ_y | ψ⟩‖` of a two-qubit pure state `ψ`. -/
noncomputable abbrev concurrence : EuclideanSpace ℂ (Fin 2 × Fin 2) → ℝ := twoQubitConcurrence
/-- Definitional expansion of `concurrence`. -/
theorem concurrence_def : concurrence = twoQubitConcurrence := rfl
/-- Evaluation of `concurrence`. -/
theorem concurrence_apply : concurrence ψ = ‖spinFlipAmplitude ψ‖ := twoQubitConcurrence_apply ψ
/-- Explicit algebraic formula: `concurrence ψ = 2 * ‖pi2 ψ‖`. -/
theorem concurrence_eq : concurrence ψ = 2 * ‖pi2 ψ‖ := twoQubitConcurrence_eq ψ
/-- Interference visibility `V_env = 2 * ‖envCoherence ψ‖` of the second subsystem. -/
noncomputable def envVisibility : ℝ := 2 * ‖envCoherence ψ‖
/-- Definitional expansion of `envVisibility`. -/
theorem envVisibility_def : envVisibility = fun ψ ↦ 2 * ‖envCoherence ψ‖ := by rfl
/-- Evaluation of `envVisibility`. -/
@[simp] theorem envVisibility_apply : envVisibility ψ = 2 * ‖envCoherence ψ‖ := by rfl
/-- Which-path predictability `D_env` of the second subsystem. -/
noncomputable def envPredictability : ℝ :=
  |(‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (1, 0)‖ ^ 2) - (‖ψ.ofLp (0, 1)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2)|
/-- Definitional expansion of `envPredictability`. -/
theorem envPredictability_def : envPredictability = fun ψ ↦ |(‖ψ.ofLp (0, 0)‖ ^ 2 +
    ‖ψ.ofLp (1, 0)‖ ^ 2) - (‖ψ.ofLp (0, 1)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2)| := by rfl
/-- Evaluation of `envPredictability`. -/
@[simp] theorem envPredictability_apply :
    envPredictability ψ = |(‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (1, 0)‖ ^ 2) -
      (‖ψ.ofLp (0, 1)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2)| := by rfl
/-- `envVisibility ψ` equals `matrixVisibility (rhoEnv ψ)`. -/
theorem envVisibility_eq_matrixVisibility_rhoEnv : envVisibility ψ = matrixVisibility (rhoEnv ψ) :=
  by simp
/-- `envPredictability ψ` equals `matrixPredictability (rhoEnv ψ)`. -/
theorem envPredictability_eq_matrixPredictability_rhoEnv :
    envPredictability ψ = matrixPredictability (rhoEnv ψ) := by
  simp only [envPredictability_apply, matrixPredictability_apply, rhoEnv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re]

/-- **Duality-entanglement identity**: `V² + D² + C² = ‖ψ‖⁴`. -/
theorem duality_entanglement_identity_of_norm :
    visibility ψ ^ 2 + predictability ψ ^ 2 + concurrence ψ ^ 2 = ‖ψ‖ ^ 4 := by
  rw [visibility_apply, predictability_apply, concurrence_eq, sq_abs]
  linear_combination 4 * norm_sq_pi1_add_norm_sq_pi2 ψ +
    (q1NormSq ψ + q2NormSq ψ + ‖ψ‖ ^ 2) * q1NormSq_add_q2NormSq ψ

/-- **Second-subsystem duality-entanglement identity**: `V_env² + D_env² + C² = ‖ψ‖⁴`. -/
theorem env_duality_entanglement_identity_of_norm :
    envVisibility ψ ^ 2 + envPredictability ψ ^ 2 + concurrence ψ ^ 2 = ‖ψ‖ ^ 4 := by
  rw [envVisibility_apply, envPredictability_apply, concurrence_eq, sq_abs, mul_pow, mul_pow]
  have hnorm : (‖ψ.ofLp (0, 0)‖ ^ 2 + ‖ψ.ofLp (1, 0)‖ ^ 2) +
      (‖ψ.ofLp (0, 1)‖ ^ 2 + ‖ψ.ofLp (1, 1)‖ ^ 2) = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]; ring
  rw [show ‖ψ‖ ^ 4 = (‖ψ‖ ^ 2) ^ 2 by ring, ← hnorm]
  simp only [Complex.sq_norm, Complex.normSq_apply, envCoherence_apply, pi2_apply,
    Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.add_im, Complex.mul_im, Complex.sub_im]; ring
/-- Photon basis-state `|0⟩` probability `⟨ψ | (|0⟩⟨0| ⊗ I) | ψ⟩` equals `q1NormSq ψ`. -/
theorem probZero_eq_q1NormSq : (⟪ψ, (Matrix.single 0 0 (1 : ℂ) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re = q1NormSq ψ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.single_apply,
    Matrix.one_apply, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte, mul_one,
    one_mul, mul_zero, zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, q1NormSq_apply, Complex.sq_norm, Complex.normSq_apply]
  ring
/-- Photon basis-state `|1⟩` probability `⟨ψ | (|1⟩⟨1| ⊗ I) | ψ⟩` equals `q2NormSq ψ`. -/
theorem probOne_eq_q2NormSq : (⟪ψ, (Matrix.single 1 1 (1 : ℂ) ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin ψ⟫_ℂ).re = q2NormSq ψ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.single_apply,
    Matrix.one_apply, Fin.isValue, Fin.reduceEq, and_true, and_false, ↓reduceIte, mul_one,
    one_mul, mul_zero, zero_mul, add_zero, zero_add, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, q2NormSq_apply, Complex.sq_norm, Complex.normSq_apply]
  ring
/-- On `Metric.sphere 0 1`, `interferenceProb ψ 0 = (1/2) * (1 + 2 * ‖pi1 ψ‖ * cos(arg(pi1 ψ)))`. -/
theorem interferenceProb_zero_of_mem_sphere {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) : interferenceProb ψ 0 =
      (1 / 2 : ℝ) * (1 + 2 * ‖pi1 ψ‖ * Real.cos (Complex.arg (pi1 ψ))) := by
  rw [interferenceProb_zero_eq_arg, mem_sphere_zero_iff_norm.mp hψ, one_pow]
/-- Linear isometric equivalence swapping the two qubit subsystems `(i, j) ↦ (j, i)`. -/
noncomputable def swapSubsystems :
    EuclideanSpace ℂ (Fin 2 × Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm (Fin 2) (Fin 2))
/-- Coordinate evaluation of `swapSubsystems`. -/
@[simp] theorem swapSubsystems_apply (p : Fin 2 × Fin 2) :
    (swapSubsystems ψ).ofLp p = ψ.ofLp (p.2, p.1) := by
  rw [swapSubsystems, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
/-- Swapping the two subsystems identifies `rhoPhoton (swapSubsystems ψ)` with `rhoEnv ψ`. -/
theorem rhoPhoton_swapSubsystems : rhoPhoton (swapSubsystems ψ) = rhoEnv ψ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pi1_apply, q1NormSq_apply, q2NormSq_apply]
/-- Swapping subsystems turns `visibility` into `envVisibility`. -/
theorem visibility_swapSubsystems : visibility (swapSubsystems ψ) = envVisibility ψ := by
  rw [visibility_eq_matrixVisibility_rhoPhoton, rhoPhoton_swapSubsystems,
    envVisibility_eq_matrixVisibility_rhoEnv]
/-- Swapping subsystems turns `predictability` into `envPredictability`. -/
theorem predictability_swapSubsystems : predictability (swapSubsystems ψ) =
    envPredictability ψ := by
  rw [predictability_eq_matrixPredictability_rhoPhoton, rhoPhoton_swapSubsystems,
    envPredictability_eq_matrixPredictability_rhoEnv]
/-- Wootters concurrence is invariant under `swapSubsystems`. -/
theorem concurrence_swapSubsystems : concurrence (swapSubsystems ψ) = concurrence ψ := by
  rw [concurrence_eq, concurrence_eq, pi2_apply, pi2_apply]; simp [mul_comm]
/-- On `Metric.sphere 0 1`, `envVisibility ψ ^ 2 + envPredictability ψ ^ 2 + concurrence ψ ^ 2`
equals `1`. -/
theorem env_duality_sum_eq_one {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    envVisibility ψ ^ 2 + envPredictability ψ ^ 2 + concurrence ψ ^ 2 = 1 := by
  rw [env_duality_entanglement_identity_of_norm, mem_sphere_zero_iff_norm.mp hψ, one_pow]
/-- Duality-entanglement identity directly on normalized states in `QubitSpace 2`. -/
theorem qubitSpace_duality_entanglement_identity {ψ : QubitSpace 2} (hψ : ‖ψ‖ = 1) :
    visibility (twoQubitSpaceEquiv.symm ψ) ^ 2 + predictability (twoQubitSpaceEquiv.symm ψ) ^ 2 +
      qubitSpaceConcurrence ψ ^ 2 = 1 := by
  rw [qubitSpaceConcurrence_apply, ← concurrence_def, duality_entanglement_identity_of_norm,
    twoQubitSpaceEquiv.symm.norm_map, hψ, one_pow]
end DualityObservables

/-- Operational fringe-contrast formula for `‖ψ‖ = 1`:
`visibility ψ = (p_max - p_min) / (p_max + p_min)` over `φ : ℝ`. -/
theorem visibility_eq_fringe_contrast {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ‖ψ‖ = 1) :
    visibility ψ =
      (sSup (Set.range (interferenceProb ψ)) - sInf (Set.range (interferenceProb ψ))) /
        (sSup (Set.range (interferenceProb ψ)) + sInf (Set.range (interferenceProb ψ))) := by
  have hmax : IsGreatest (Set.range (interferenceProb ψ)) ((1 / 2 : ℝ) * (1 + 2 * ‖pi1 ψ‖)) := by
    refine ⟨⟨Complex.arg (pi1 ψ), ?_⟩, ?_⟩
    · rw [interferenceProb_eq, hψ, one_pow, sub_self, Real.cos_zero, mul_one]
    · rintro _ ⟨φ, rfl⟩; rw [interferenceProb_eq, hψ, one_pow]
      nlinarith [Real.cos_le_one (Complex.arg (pi1 ψ) - φ), norm_nonneg (pi1 ψ)]
  have hmin : IsLeast (Set.range (interferenceProb ψ)) ((1 / 2 : ℝ) * (1 - 2 * ‖pi1 ψ‖)) := by
    refine ⟨⟨Complex.arg (pi1 ψ) - Real.pi, ?_⟩, ?_⟩
    · rw [interferenceProb_eq, hψ, one_pow, sub_sub_cancel, Real.cos_pi]; ring
    · rintro _ ⟨φ, rfl⟩; rw [interferenceProb_eq, hψ, one_pow]
      nlinarith [Real.neg_one_le_cos (Complex.arg (pi1 ψ) - φ), norm_nonneg (pi1 ψ)]
  rw [hmax.csSup_eq, hmin.csInf_eq, visibility_apply]; ring

/-- On the unit sphere `Metric.sphere 0 1`, `predictabilityRatio ψ = predictability ψ`. -/
theorem predictabilityRatio_eq_of_mem_sphere {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    predictabilityRatio ψ = predictability ψ := by
  rw [predictabilityRatio_apply, q1NormSq_add_q2NormSq, mem_sphere_zero_iff_norm.mp hψ, one_pow,
    div_one, predictability_apply]

/-- For any nonzero state `ψ ≠ 0`, `predictabilityRatio ψ = predictability ψ / ‖ψ‖ ^ 2` with
strictly positive denominator `0 < ‖ψ‖ ^ 2`. -/
theorem predictabilityRatio_eq_of_ne_zero {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)} (hψ : ψ ≠ 0) :
    predictabilityRatio ψ = predictability ψ / ‖ψ‖ ^ 2 ∧ 0 < ‖ψ‖ ^ 2 :=
  ⟨by rw [predictabilityRatio_apply, q1NormSq_add_q2NormSq, predictability_apply],
    sq_pos_of_pos (norm_pos_iff.mpr hψ)⟩

end Papers.arxiv_2106_06884
