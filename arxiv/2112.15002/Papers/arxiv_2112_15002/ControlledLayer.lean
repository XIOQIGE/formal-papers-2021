module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaining Zhang, Min-Hsiu Hsieh, Liu Liu,
   Dacheng Tao, "Toward Trainability of Deep Quantum Neural Networks", arXiv:2112.15002,
   https://arxiv.org/abs/2112.15002. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15002.TechnicalLemmas
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Controlled-Layer Quantum Neural Networks and Theorem 1 (`arXiv:2112.15002`)

Formalization of the Controlled-Layer Quantum Neural Network (CL-QNN) architecture
(`Section 3.1`, `Figure 1`, `Figure 9`), the independent uniform product measure on parameter
space, the inductive layer-peeling machinery, **Theorem 1** (`tqnn_appendix_lemma_cost`,
`main.tex:210-217`, proved in Appendix B `main.tex:581-672`), and the zero-state trace remark
(`main.tex:227`) of `arXiv:2112.15002`.

## Main definitions

* `Papers.arxiv_2112_15002.uniformAnglePi`: independent uniform distribution on `[0, 2π]`
  across any finite parameter index type.
* `Papers.arxiv_2112_15002.ParamIdx`: parameter index type for an `L`-block, `S`-local CL-QNN
  with `extraDim ℓ` parameters in the arbitrary tail unitary `W'_ℓ`.
* `Papers.arxiv_2112_15002.ControlledLayerCircuit`: architecture of an `N`-qubit, `L`-block
  CL-QNN (`czPairs` and `tailUnitary`).
* `Papers.arxiv_2112_15002.subLayerRot`, `layerRot`, `layerX`, `layerY`: five-layer
  decomposition (`main.tex`, Eqs. `tqnn_appendix_lemma_cost_1_1`–`gate_v`).
* `Papers.arxiv_2112_15002.blockUnitary`, `prefixUnitary`, `circuitUnitary`, `cost`: block
  unitaries, `k`-block prefix unitary, full circuit `V(θ)`, and loss `f(θ)`.
* `Papers.arxiv_2112_15002.zeroState`: the `N`-qubit computational-basis input state
  `(|0⟩⟨0|)^{⊗ N}`.

## Main results

* `Papers.arxiv_2112_15002.integral_uniformAnglePi_ge_of_coord_integral_ge`: coordinate-peeling
  monotonicity on product uniform measures.
* `Papers.arxiv_2112_15002.expectation_subLayerRot_sq_ge`: general layer-peeling bound for
  single-qubit rotation layers acting on arbitrary measurable bounded Hermitian matrix families.
* `Papers.arxiv_2112_15002.expectation_block_sq_ge`: single CL-block lower bound (`8^{-S}`).
* `Papers.arxiv_2112_15002.theorem_cost_sq_lower_bound` (and `_of_isHermitian`): **Theorem 1**
  (`tqnn_appendix_lemma_cost`, `main.tex:210-217`).
* `Papers.arxiv_2112_15002.trace_zLocalPauli_zeroState_eq_one`: remark (`main.tex:227`) that
  `Tr[σ_{3|i} (|0⟩⟨0|)^{⊗ N}] = 1`.
-/

public section

namespace Papers.arxiv_2112_15002

open Matrix Finset MeasureTheory ProbabilityTheory Cslib.Quantum
open scoped ComplexOrder

/-! ### Independent uniform product measure on parameter spaces -/

/-- The independent uniform probability measure on `[0, 2π]^ι` for a finite index type `ι`. -/
noncomputable def uniformAnglePi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ uniformAngleMeasure)

/-- `uniformAnglePi ι` is a probability measure. -/
instance instIsProbabilityMeasureUniformAnglePi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformAnglePi ι) := by
  unfold uniformAnglePi
  infer_instance

/-- Every measurable uniformly bounded function on `ι → ℝ` is integrable against
`uniformAnglePi ι`. -/
theorem integrable_uniformAnglePi_of_bounded {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ θ, ‖f θ‖ ≤ C) :
    Integrable f (uniformAnglePi ι) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Every continuous function on `ι → ℝ` is integrable against `uniformAnglePi ι`, since the
measure is supported on the compact cube `[0, 2π]^ι`. -/
theorem integrable_uniformAnglePi_of_continuous {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f (uniformAnglePi ι) := by
  let K : Set (ι → ℝ) := Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hf.continuousOn
  have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hK_one : uniformAnglePi ι K = 1 := by
    rw [uniformAnglePi, Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ uniformAngleMeasure_Icc
  have hcompl : uniformAnglePi ι Kᶜ = 0 := by
    rw [measure_compl hK_meas (measure_ne_top _ _), measure_univ, hK_one, tsub_self]
  have hae : ∀ᵐ θ ∂uniformAnglePi ι, ‖f θ‖ ≤ C := by
    filter_upwards [ae_iff.mpr hcompl] with θ hθ
    exact hC θ hθ
  exact Integrable.of_bound hf.aestronglyMeasurable C hae

/-- Coordinate-peeling monotonicity on `uniformAnglePi ι`: if `h` is independent of coordinate `q`
and `h ϕ ≤ ∫ t, g (update ϕ q t) ∂uniformAngleMeasure` for all `ϕ`, then
`∫ ϕ, h ϕ ∂uniformAnglePi ι ≤ ∫ ϕ, g ϕ ∂uniformAnglePi ι`. -/
theorem integral_uniformAnglePi_ge_of_coord_integral_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) {g h : (ι → ℝ) → ℝ}
    (hg : Integrable g (uniformAnglePi ι)) (hh : Integrable h (uniformAnglePi ι))
    (h_indep : ∀ ϕ t, h (Function.update ϕ q t) = h ϕ)
    (hstep : ∀ ϕ, h ϕ ≤ ∫ t, g (Function.update ϕ q t) ∂uniformAngleMeasure) :
    ∫ ϕ, h ϕ ∂uniformAnglePi ι ≤ ∫ ϕ, g ϕ ∂uniformAnglePi ι := by
  let e : (ι → ℝ) ≃ᵐ ℝ × ({i : ι // i ≠ q} → ℝ) :=
    { toEquiv := Equiv.piSplitAt q (fun _ : ι ↦ ℝ)
      measurable_toFun :=
        (measurable_pi_apply q).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
      measurable_invFun := by
        refine measurable_pi_iff.mpr fun i ↦ ?_
        by_cases hi : i = q
        · have heq : (fun p : ℝ × ({i : ι // i ≠ q} → ℝ) ↦
              (Equiv.piSplitAt q (fun _ : ι ↦ ℝ)).symm p i) = Prod.fst := by
            ext p
            rw [hi, Equiv.piSplitAt_symm_apply]
            simp
          rw [heq]
          exact measurable_fst
        · have heq : (fun p : ℝ × ({i : ι // i ≠ q} → ℝ) ↦
              (Equiv.piSplitAt q (fun _ : ι ↦ ℝ)).symm p i) =
              fun p ↦ p.2 ⟨i, hi⟩ := by
            ext p
            rw [Equiv.piSplitAt_symm_apply]
            simp [hi]
          rw [heq]
          exact (measurable_pi_apply (⟨i, hi⟩ : {i : ι // i ≠ q})).comp measurable_snd }
  have hp : MeasurePreserving e (uniformAnglePi ι)
      (uniformAngleMeasure.prod (uniformAnglePi {i : ι // i ≠ q})) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ uniformAngleMeasure) q
  have hps : MeasurePreserving e.symm
      (uniformAngleMeasure.prod (uniformAnglePi {i : ι // i ≠ q})) (uniformAnglePi ι) :=
    hp.symm e
  have hg_prod : Integrable (fun p ↦ g (e.symm p))
      (uniformAngleMeasure.prod (uniformAnglePi {i : ι // i ≠ q})) :=
    (hps.integrable_comp_emb e.symm.measurableEmbedding).mpr hg
  have hh_prod : Integrable (fun p ↦ h (e.symm p))
      (uniformAngleMeasure.prod (uniformAnglePi {i : ι // i ≠ q})) :=
    (hps.integrable_comp_emb e.symm.measurableEmbedding).mpr hh
  have hsymm_eval : ∀ (t : ℝ) (r : {i : ι // i ≠ q} → ℝ) (i : ι),
      e.symm (t, r) i = (Equiv.piSplitAt q (fun _ : ι ↦ ℝ)).symm (t, r) i :=
    fun _ _ _ ↦ rfl
  have hsymm_upd : ∀ (t : ℝ) (r : {i : ι // i ≠ q} → ℝ),
      e.symm (t, r) = Function.update (e.symm (0, r)) q t := by
    intro t r
    ext i
    rw [hsymm_eval]
    by_cases hi : i = q
    · rw [hi, Function.update_self, Equiv.piSplitAt_symm_apply]
      simp
    · rw [Function.update_of_ne hi, hsymm_eval, Equiv.piSplitAt_symm_apply,
        Equiv.piSplitAt_symm_apply]
      simp [hi]
  rw [← hps.integral_comp' (g := h), ← hps.integral_comp' (g := g),
      MeasureTheory.integral_prod_symm _ hh_prod,
      MeasureTheory.integral_prod_symm _ hg_prod]
  refine MeasureTheory.integral_mono hh_prod.integral_prod_right hg_prod.integral_prod_right
    fun r ↦ ?_
  have hh_const : ∫ t, h (e.symm (t, r)) ∂uniformAngleMeasure = h (e.symm (0, r)) := by
    have hfun : (fun t : ℝ ↦ h (e.symm (t, r))) = fun _ ↦ h (e.symm (0, r)) := by
      ext t; rw [hsymm_upd t r, h_indep]
    rw [hfun, integral_const, probReal_univ, one_smul]
  rw [hh_const]
  have hstep_r := hstep (e.symm (0, r))
  have hfun_g : (fun t : ℝ ↦ g (Function.update (e.symm (0, r)) q t)) =
      fun t ↦ g (e.symm (t, r)) := by
    ext t; rw [hsymm_upd t r]
  rwa [hfun_g] at hstep_r

/-! ### Uniform boundedness and measurability of matrix traces -/

/-- Every entry of a unitary matrix has norm at most `1`. -/
theorem norm_unitary_entry_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (y x : ι) : ‖U y x‖ ≤ 1 := by
  have hunit : (Uᴴ * U) x x = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.star_eq_conjTranspose] at h
    simpa using congrFun (congrFun h x) x
  have hsum : ∑ z : ι, ‖U z x‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hunit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at hre
    have hterm : ∀ z : ι, (star (U z x) * U z x).re = ‖U z x‖ ^ 2 := by
      intro z
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      exact (Complex.ofReal_re _).trans (Complex.normSq_eq_norm_sq (U z x))
    rw [Finset.sum_congr rfl fun z _ ↦ hterm z] at hre
    exact hre
  have hsq : ‖U y x‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun z _ ↦ sq_nonneg ‖U z x‖) (Finset.mem_univ y)
  nlinarith [norm_nonneg (U y x)]

/-- Entrywise norm bound for a product of two uniformly entry-bounded matrices. -/
theorem norm_mul_entry_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} {CA CB : ℝ}
    (hCA : 0 ≤ CA) (hA : ∀ y x, ‖A y x‖ ≤ CA) (hB : ∀ y x, ‖B y x‖ ≤ CB) (y x : ι) :
    ‖(A * B) y x‖ ≤ (Fintype.card ι : ℝ) * CA * CB := by
  rw [Matrix.mul_apply]
  calc
    ‖∑ z : ι, A y z * B z x‖ ≤ ∑ z : ι, ‖A y z * B z x‖ := norm_sum_le _ _
    _ ≤ ∑ _z : ι, CA * CB := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (hA y z) (hB z x) (norm_nonneg _) hCA
    _ = (Fintype.card ι : ℝ) * CA * CB := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Entrywise norm bound for `U * Δ * Uᴴ` when `U` is unitary and `Δ` has entry bound `C`. -/
theorem norm_conj_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U Δ : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hΔ : ∀ y x, ‖Δ y x‖ ≤ C) (y x : ι) :
    ‖(U * Δ * Uᴴ) y x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * C := by
  have hU_bd : ∀ a b, ‖U a b‖ ≤ 1 := norm_unitary_entry_le_one hU
  have hUh_bd : ∀ a b, ‖Uᴴ a b‖ ≤ 1 := fun a b ↦ by
    simpa [Matrix.conjTranspose_apply] using hU_bd b a
  have h1 : ∀ a b, ‖(U * Δ) a b‖ ≤ (Fintype.card ι : ℝ) * C := fun a b ↦ by
    simpa using norm_mul_entry_le zero_le_one hU_bd hΔ a b
  have h2 := norm_mul_entry_le (by positivity) h1 hUh_bd y x
  linarith [h2]

/-- Entrywise measurability of matrix products. -/
theorem measurable_matrix_mul_entry {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {A B : α → Matrix ι ι ℂ}
    (hA : ∀ y x, Measurable (fun θ ↦ A θ y x))
    (hB : ∀ y x, Measurable (fun θ ↦ B θ y x)) (y x : ι) :
    Measurable (fun θ ↦ (A θ * B θ) y x) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun z _ ↦ (hA y z).mul (hB z x)

/-- Entrywise measurability of conjugate transpose. -/
theorem measurable_matrix_conjTranspose_entry {α ι : Type*} [MeasurableSpace α]
    {A : α → Matrix ι ι ℂ} (hA : ∀ y x, Measurable (fun θ ↦ A θ y x)) (y x : ι) :
    Measurable (fun θ ↦ (A θ)ᴴ y x) := by
  simp only [Matrix.conjTranspose_apply]
  exact Complex.continuous_conj.measurable.comp (hA x y)

/-- Entrywise measurability of conjugation `θ ↦ U θ * Δ θ * (U θ)ᴴ`. -/
theorem measurable_matrix_conj_entry {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {U Δ : α → Matrix ι ι ℂ}
    (hU : ∀ y x, Measurable (fun θ ↦ U θ y x))
    (hΔ : ∀ y x, Measurable (fun θ ↦ Δ θ y x)) (y x : ι) :
    Measurable (fun θ ↦ (U θ * Δ θ * (U θ)ᴴ) y x) :=
  measurable_matrix_mul_entry (A := fun θ ↦ U θ * Δ θ) (B := fun θ ↦ (U θ)ᴴ)
    (measurable_matrix_mul_entry (A := U) (B := Δ) hU hΔ)
    (measurable_matrix_conjTranspose_entry (A := U) hU) y x

/-- Integrability of `θ ↦ (Re Tr[O * Δ θ])²` when `Δ` is entrywise measurable and uniformly
entry-bounded. -/
theorem integrable_trace_sq_of_bounded {P ι : Type*} [Fintype P] [Fintype ι]
    (O : Matrix ι ι ℂ) {Δ : (P → ℝ) → Matrix ι ι ℂ}
    (hmeas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {C : ℝ} (hbd : ∀ θ y x, ‖Δ θ y x‖ ≤ C) :
    Integrable (fun θ ↦ (Matrix.trace (O * Δ θ)).re ^ 2) (uniformAnglePi P) := by
  have hm_tr : Measurable (fun θ ↦ (Matrix.trace (O * Δ θ)).re) := by
    have h1 : (fun θ ↦ (Matrix.trace (O * Δ θ)).re) =
        fun θ ↦ (∑ i : ι, ∑ j : ι, O i j * Δ θ j i).re := by
      ext θ; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [h1]
    exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (hmeas j i))
  let CO : ℝ := ∑ i : ι, ∑ j : ι, ‖O i j‖
  refine integrable_uniformAnglePi_of_bounded (hm_tr.pow_const 2) ((CO * C) ^ 2) fun θ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |(Matrix.trace (O * Δ θ)).re| ≤ CO * C := by
    calc
      |(Matrix.trace (O * Δ θ)).re| ≤ ‖Matrix.trace (O * Δ θ)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : ι, ∑ j : ι, O i j * Δ θ j i‖ := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ ≤ ∑ i : ι, ∑ j : ι, ‖O i j * Δ θ j i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ i : ι, ∑ j : ι, ‖O i j‖ * C := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hbd θ j i) (norm_nonneg _)
      _ = CO * C := by
            simp only [CO, Finset.sum_mul]
  have hsq : (Matrix.trace (O * Δ θ)).re ^ 2 = |(Matrix.trace (O * Δ θ)).re| ^ 2 :=
    (sq_abs _).symm
  rw [hsq]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-! ### Controlled-Layer QNN architecture (`Section 3.1`, `Figure 1`, `Figure 9`) -/

/-- Parameter index type for an `L`-block, `S`-local CL-QNN with `extraDim ℓ` parameters in the
arbitrary tail unitary `W'_ℓ` on the remaining `N - S` qubits:
- `Sum.inl (ℓ, n, 0)` indexes `θ_{ℓ, n}^{(1)}` (first `R_X` layer),
- `Sum.inl (ℓ, n, 1)` indexes `θ_{ℓ, n}^{(2)}` (`R_Y` layer),
- `Sum.inl (ℓ, n, 2)` indexes `θ_{ℓ, n}^{(3)}` (second `R_X` layer),
- `Sum.inr ⟨ℓ, r⟩` indexes the `r`-th parameter of `θ'_ℓ` in `W'_ℓ(θ'_ℓ)`. -/
abbrev ParamIdx (L S : ℕ) (extraDim : Fin L → ℕ) :=
  (Fin L × Fin S × Fin 3) ⊕ (Σ ℓ : Fin L, Fin (extraDim ℓ))

/-- Architecture of an `N`-qubit, `L`-block Controlled-Layer Quantum Neural Network (CL-QNN)
(`main.tex`, Section 3.1 and Figure 1): each block `ℓ` specifies an arbitrary CZ layer `CZ_ℓ`
on distinct qubit pairs and an arbitrary parameterized unitary `W'_ℓ(θ'_ℓ) ∈ U(2^{N - S})` on
the remaining `N - S` qubits. -/
@[ext]
structure ControlledLayerCircuit (N S L : ℕ) (extraDim : Fin L → ℕ) where
  /-- Distinct qubit pairs acted on by CZ gates in block `ℓ`. -/
  czPairs : Fin L → List (Fin 2 ↪ Fin N)
  /-- Parameterized unitary `W'_ℓ(θ'_ℓ) ∈ U(2^{N - S})` on the remaining `N - S` qubits. -/
  tailUnitary : (ℓ : Fin L) → (Fin (extraDim ℓ) → ℝ) → Cslib.Quantum.Gate (N - S)

/-- Sub-layer single-qubit rotation operator applying `exp(-i ϕ_n A)` on qubits `n ∈ s`
(within the first `S` qubits) and identity elsewhere. -/
noncomputable def subLayerRot {N S : ℕ} (A : Matrix Bool Bool ℂ)
    (s : Finset (Fin S)) (ϕ : Fin S → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  tensorProd fun q : Fin N ↦
    if hq : q.1 < S then
      if ⟨q.1, hq⟩ ∈ s then rotGate A (ϕ ⟨q.1, hq⟩) else 1
    else 1

/-- Full single-qubit rotation layer `R_A(ϕ_1) ⊗ ⋯ ⊗ R_A(ϕ_S) ⊗ I^{⊗ (N - S)}`
(`main.tex`, Eqs. `tqnn_appendix_lemma_cost_1_1`–`1_3`). -/
noncomputable def layerRot {N S : ℕ} (A : Matrix Bool Bool ℂ)
    (ϕ : Fin S → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  subLayerRot A Finset.univ ϕ

/-- The `R_X` layer `V_X(ϕ) = R_X(ϕ_1) ⊗ ⋯ ⊗ R_X(ϕ_S) ⊗ I^{⊗ (N - S)}`. -/
noncomputable def layerX {N S : ℕ} (ϕ : Fin S → ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  layerRot Cslib.Quantum.pauliX ϕ

/-- The `R_Y` layer `V_Y(ϕ) = R_Y(ϕ_1) ⊗ ⋯ ⊗ R_Y(ϕ_S) ⊗ I^{⊗ (N - S)}`. -/
noncomputable def layerY {N S : ℕ} (ϕ : Fin S → ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  layerRot Cslib.Quantum.pauliY ϕ

/-- `subLayerRot` on the empty set is the identity matrix. -/
@[simp] theorem subLayerRot_empty {N S : ℕ} (A : Matrix Bool Bool ℂ) (ϕ : Fin S → ℝ) :
    subLayerRot (N := N) A (∅ : Finset (Fin S)) ϕ = 1 := by
  unfold subLayerRot
  have h : (fun q : Fin N ↦
      if hq : q.1 < S then
        if ⟨q.1, hq⟩ ∈ (∅ : Finset (Fin S)) then rotGate A (ϕ ⟨q.1, hq⟩) else 1
      else 1) = fun _ ↦ 1 := by
    funext q
    by_cases hq : q.1 < S
    · simp [hq]
    · simp [hq]
  rw [h, tensorProd_one]

/-- Inserting a qubit `n₀ ∉ s` factors out `rotGate (singleQubitOp q₀ A) (ϕ n₀)` on the left. -/
theorem subLayerRot_insert_left {N S : ℕ} (hSN : S ≤ N) {A : Matrix Bool Bool ℂ}
    (hA : A * A = 1) {s : Finset (Fin S)} {n₀ : Fin S} (hn₀ : n₀ ∉ s) (ϕ : Fin S → ℝ) :
    subLayerRot (N := N) A (insert n₀ s) ϕ =
      rotGate (singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) A) (ϕ n₀) *
        subLayerRot (N := N) A s ϕ := by
  rw [rotGate_singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) hA (ϕ n₀)]
  unfold subLayerRot
  rw [singleQubitOp_mul_tensorProd]
  congr 1
  funext q
  by_cases hq_eq : q = (⟨n₀.1, by omega⟩ : Fin N)
  · subst hq_eq
    have hlt : n₀.1 < S := n₀.2
    simp [hlt, hn₀]
  · simp only [Function.update_of_ne hq_eq]
    split_ifs with hlt h1 h2 h2
    · rfl
    · exfalso
      rcases Finset.mem_insert.mp h1 with heq | hmem
      · exact hq_eq (Fin.ext (by simpa using congrArg Fin.val heq))
      · exact h2 hmem
    · exfalso; exact h1 (Finset.mem_insert_of_mem h2)
    · rfl
    · rfl

/-- Inserting a qubit `n₀ ∉ s` also factors out `rotGate (singleQubitOp q₀ A) (ϕ n₀)` on the
right (since distinct single-qubit gates commute). -/
theorem subLayerRot_insert_right {N S : ℕ} (hSN : S ≤ N) {A : Matrix Bool Bool ℂ}
    (hA : A * A = 1) {s : Finset (Fin S)} {n₀ : Fin S} (hn₀ : n₀ ∉ s) (ϕ : Fin S → ℝ) :
    subLayerRot (N := N) A (insert n₀ s) ϕ =
      subLayerRot (N := N) A s ϕ *
        rotGate (singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) A) (ϕ n₀) := by
  rw [rotGate_singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) hA (ϕ n₀)]
  unfold subLayerRot
  rw [tensorProd_mul_singleQubitOp]
  congr 1
  funext q
  by_cases hq_eq : q = (⟨n₀.1, by omega⟩ : Fin N)
  · subst hq_eq
    have hlt : n₀.1 < S := n₀.2
    simp [hlt, hn₀]
  · simp only [Function.update_of_ne hq_eq]
    split_ifs with hlt h1 h2 h2
    · rfl
    · exfalso
      rcases Finset.mem_insert.mp h1 with heq | hmem
      · exact hq_eq (Fin.ext (by simpa using congrArg Fin.val heq))
      · exact h2 hmem
    · exfalso; exact h1 (Finset.mem_insert_of_mem h2)
    · rfl
    · rfl

/-- `subLayerRot` is unitary whenever `A` is Hermitian unitary. -/
theorem subLayerRot_mem_unitaryGroup {N S : ℕ} {A : Matrix Bool Bool ℂ}
    (hA_herm : A.IsHermitian) (hA_sq : A * A = 1) (s : Finset (Fin S)) (ϕ : Fin S → ℝ) :
    subLayerRot (N := N) A s ϕ ∈ unitaryGroup (Fin N → Bool) ℂ := by
  unfold subLayerRot
  refine tensorProd_mem_unitaryGroup fun q ↦ ?_
  split_ifs
  · exact rotGate_mem_unitaryGroup hA_herm hA_sq _
  · exact one_mem _
  · exact one_mem _

/-- `subLayerRot A s ϕ` depends only on coordinates `n ∈ s`. -/
theorem subLayerRot_congr {N S : ℕ} (A : Matrix Bool Bool ℂ)
    (s : Finset (Fin S)) {ϕ₁ ϕ₂ : Fin S → ℝ} (h : ∀ n ∈ s, ϕ₁ n = ϕ₂ n) :
    subLayerRot (N := N) A s ϕ₁ = subLayerRot A s ϕ₂ := by
  unfold subLayerRot
  congr 1
  funext q
  split_ifs with hq hmem
  · rw [h ⟨q.1, hq⟩ hmem]
  · rfl
  · rfl

private theorem contDiff_finset_prod {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} (t : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ t, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every entry of `subLayerRot A s` is smooth (`C^∞`) in `ϕ`. -/
theorem contDiff_subLayerRot_entry {N S : ℕ} {A : Matrix Bool Bool ℂ}
    (hA_sq : A * A = 1) (s : Finset (Fin S)) (y x : Fin N → Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ϕ : Fin S → ℝ ↦ subLayerRot (N := N) A s ϕ y x) := by
  unfold subLayerRot
  simp only [tensorProd_apply]
  refine contDiff_finset_prod Finset.univ _ fun q _ ↦ ?_
  split_ifs with hq hmem
  · exact (contDiff_rotGate_entry hA_sq (y q) (x q)).comp
      (contDiff_apply ℝ (fun _ : Fin S ↦ ℝ) (⟨q.1, hq⟩ : Fin S))
  · exact contDiff_const
  · exact contDiff_const

/-- Factoring out the `n₀`-th single-qubit rotation from `layerRot` on the left. -/
theorem layerRot_factor_left {N S : ℕ} (hSN : S ≤ N) {A : Matrix Bool Bool ℂ} (hA : A * A = 1)
    (n₀ : Fin S) (ϕ : Fin S → ℝ) :
    layerRot (N := N) A ϕ =
      rotGate (singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) A) (ϕ n₀) *
        subLayerRot (N := N) A (Finset.univ.erase n₀) ϕ := by
  unfold layerRot
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ n₀)]
  exact subLayerRot_insert_left hSN hA (Finset.notMem_erase n₀ Finset.univ) ϕ

/-- Factoring out the `n₀`-th single-qubit rotation from `layerRot` on the right. -/
theorem layerRot_factor_right {N S : ℕ} (hSN : S ≤ N) {A : Matrix Bool Bool ℂ} (hA : A * A = 1)
    (n₀ : Fin S) (ϕ : Fin S → ℝ) :
    layerRot (N := N) A ϕ =
      subLayerRot (N := N) A (Finset.univ.erase n₀) ϕ *
        rotGate (singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) A) (ϕ n₀) := by
  unfold layerRot
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ n₀)]
  exact subLayerRot_insert_right hSN hA (Finset.notMem_erase n₀ Finset.univ) ϕ

/-- `layerX` is `layerRot` with generator `pauliX`. -/
theorem layerX_eq_layerRot {N S : ℕ} (ϕ : Fin S → ℝ) :
    layerX (N := N) ϕ = layerRot (N := N) Cslib.Quantum.pauliX ϕ := by rfl

/-- `layerY` is `layerRot` with generator `pauliY`. -/
theorem layerY_eq_layerRot {N S : ℕ} (ϕ : Fin S → ℝ) :
    layerY (N := N) ϕ = layerRot (N := N) Cslib.Quantum.pauliY ϕ := by rfl

/-- Factoring out the `n₀`-th rotation from `layerX` on the right. -/
theorem layerX_factor_right {N S : ℕ} (hSN : S ≤ N) (n₀ : Fin S) (ϕ : Fin S → ℝ) :
    layerX (N := N) ϕ =
      subLayerRot (N := N) Cslib.Quantum.pauliX (Finset.univ.erase n₀) ϕ *
        rotGate (singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) Cslib.Quantum.pauliX) (ϕ n₀) :=
  layerRot_factor_right hSN pauliX_mul_self n₀ ϕ

/-- Factoring out the `n₀`-th rotation from `layerY` on the right. -/
theorem layerY_factor_right {N S : ℕ} (hSN : S ≤ N) (n₀ : Fin S) (ϕ : Fin S → ℝ) :
    layerY (N := N) ϕ =
      subLayerRot (N := N) Cslib.Quantum.pauliY (Finset.univ.erase n₀) ϕ *
        rotGate (singleQubitOp (⟨n₀.1, by omega⟩ : Fin N) Cslib.Quantum.pauliY) (ϕ n₀) :=
  layerRot_factor_right hSN pauliY_mul_self n₀ ϕ

/-- `layerX` is unitary. -/
theorem layerX_mem_unitaryGroup {N S : ℕ} (ϕ : Fin S → ℝ) :
    layerX (N := N) ϕ ∈ unitaryGroup (Fin N → Bool) ℂ :=
  subLayerRot_mem_unitaryGroup pauliX_isHermitian pauliX_mul_self Finset.univ ϕ

/-- `layerY` is unitary. -/
theorem layerY_mem_unitaryGroup {N S : ℕ} (ϕ : Fin S → ℝ) :
    layerY (N := N) ϕ ∈ unitaryGroup (Fin N → Bool) ℂ :=
  subLayerRot_mem_unitaryGroup pauliY_isHermitian pauliY_mul_self Finset.univ ϕ

/-- Every entry of `layerX` is smooth (`C^∞`). -/
theorem contDiff_layerX_entry {N S : ℕ} (y x : Fin N → Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ϕ : Fin S → ℝ ↦ layerX (N := N) ϕ y x) :=
  contDiff_subLayerRot_entry pauliX_mul_self Finset.univ y x

/-- Every entry of `layerY` is smooth (`C^∞`). -/
theorem contDiff_layerY_entry {N S : ℕ} (y x : Fin N → Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ϕ : Fin S → ℝ ↦ layerY (N := N) ϕ y x) :=
  contDiff_subLayerRot_entry pauliY_mul_self Finset.univ y x

/-- Extract the single-qubit rotation angles `θ_ℓ^{(j)} : Fin S → ℝ` for block `ℓ` and sublayer
`j ∈ {0, 1, 2}` (`j = 0`: first `R_X`, `j = 1`: `R_Y`, `j = 2`: second `R_X`). -/
def rotAngles {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ : Fin L) (j : Fin 3) : Fin S → ℝ :=
  fun n ↦ θ (Sum.inl (ℓ, n, j))

/-- Coordinate projection of `rotAngles`. -/
theorem rotAngles_apply {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ : Fin L) (j : Fin 3) (n : Fin S) :
    rotAngles θ ℓ j n = θ (Sum.inl (ℓ, n, j)) := by rfl

/-- Updating a single-qubit angle updates `rotAngles` at the matching `(ℓ, j)`. -/
theorem rotAngles_update_inl_same {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ : Fin L) (n : Fin S) (j : Fin 3) (t : ℝ) :
    rotAngles (Function.update θ (Sum.inl (ℓ, n, j)) t) ℓ j =
      Function.update (rotAngles θ ℓ j) n t := by
  ext m
  by_cases hm : m = n
  · subst hm; simp [rotAngles]
  · simp [rotAngles, hm]

/-- Updating a single-qubit angle leaves `rotAngles` unchanged at any other sublayer `j' ≠ j`. -/
theorem rotAngles_update_inl_ne_sublayer {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ : Fin L) (n : Fin S) {j j' : Fin 3} (hj : j' ≠ j) (t : ℝ) :
    rotAngles (Function.update θ (Sum.inl (ℓ, n, j)) t) ℓ j' = rotAngles θ ℓ j' := by
  ext m; simp [rotAngles, hj]

/-- Updating a single-qubit angle leaves `rotAngles` unchanged at any other block `ℓ' ≠ ℓ`. -/
theorem rotAngles_update_inl_ne_block {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) {ℓ ℓ' : Fin L} (hℓ : ℓ' ≠ ℓ) (n : Fin S)
    (j j' : Fin 3) (t : ℝ) :
    rotAngles (Function.update θ (Sum.inl (ℓ, n, j)) t) ℓ' j' = rotAngles θ ℓ' j' := by
  ext m; simp [rotAngles, hℓ]

/-- Extract the tail-unitary parameters `θ'_ℓ : Fin (extraDim ℓ) → ℝ` for block `ℓ`. -/
def tailAngles {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ : Fin L) : Fin (extraDim ℓ) → ℝ :=
  fun r ↦ θ (Sum.inr ⟨ℓ, r⟩)

/-- Coordinate projection of `tailAngles`. -/
theorem tailAngles_apply {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ : Fin L) (r : Fin (extraDim ℓ)) :
    tailAngles θ ℓ r = θ (Sum.inr ⟨ℓ, r⟩) := by rfl

/-- Updating any single-qubit rotation angle leaves `tailAngles` unchanged. -/
theorem tailAngles_update_inl {L S : ℕ} {extraDim : Fin L → ℕ}
    (θ : ParamIdx L S extraDim → ℝ) (ℓ ℓ' : Fin L) (n : Fin S) (j : Fin 3) (t : ℝ) :
    tailAngles (Function.update θ (Sum.inl (ℓ, n, j)) t) ℓ' = tailAngles θ ℓ' := by
  ext r; simp [tailAngles]

/-- The `ℓ`-th Controlled-Layer block unitary
`V_ℓ(θ_ℓ) = (I^{⊗ S} ⊗ W'_ℓ(θ'_ℓ)) V_X(θ_ℓ^{(3)}) V_Y(θ_ℓ^{(2)}) V_X(θ_ℓ^{(1)}) CZ_ℓ`
(`main.tex`, Eq. `tqnn_appendix_lemma_cost_gate_v`). -/
noncomputable def blockUnitary {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (ℓ : Fin L)
    (θ : ParamIdx L S extraDim → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
    layerX (N := N) (rotAngles θ ℓ 2) *
    layerY (N := N) (rotAngles θ ℓ 1) *
    layerX (N := N) (rotAngles θ ℓ 0) *
    (czLayer (C.czPairs ℓ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)

/-- Five-layer decomposition of `blockUnitary` (`main.tex`,
Eq. `tqnn_appendix_lemma_cost_gate_v`). -/
theorem blockUnitary_eq_five_layers {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (ℓ : Fin L)
    (θ : ParamIdx L S extraDim → ℝ) :
    blockUnitary C hSN ℓ θ =
      (tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        layerX (N := N) (rotAngles θ ℓ 2) *
        layerY (N := N) (rotAngles θ ℓ 1) *
        layerX (N := N) (rotAngles θ ℓ 0) *
        (czLayer (C.czPairs ℓ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by rfl

/-- Updating a single-qubit angle in block `ℓ` leaves `blockUnitary` unchanged in any other
block `ℓ' ≠ ℓ`. -/
theorem blockUnitary_update_inl_ne {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) {ℓ ℓ' : Fin L} (hℓ : ℓ' ≠ ℓ)
    (n : Fin S) (j : Fin 3) (θ : ParamIdx L S extraDim → ℝ) (t : ℝ) :
    blockUnitary C hSN ℓ' (Function.update θ (Sum.inl (ℓ, n, j)) t) =
      blockUnitary C hSN ℓ' θ := by
  simp only [blockUnitary, tailAngles_update_inl, rotAngles_update_inl_ne_block _ hℓ]

/-- Every CL block unitary `V_ℓ(θ_ℓ)` is unitary. -/
theorem blockUnitary_mem_unitaryGroup {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (ℓ : Fin L)
    (θ : ParamIdx L S extraDim → ℝ) :
    blockUnitary C hSN ℓ θ ∈ unitaryGroup (Fin N → Bool) ℂ := by
  unfold blockUnitary layerX layerY layerRot
  refine mul_mem (mul_mem (mul_mem (mul_mem (tailBlock hSN _).2 ?_) ?_) ?_) (czLayer _).2
  · exact subLayerRot_mem_unitaryGroup pauliX_isHermitian pauliX_mul_self _ _
  · exact subLayerRot_mem_unitaryGroup pauliY_isHermitian pauliY_mul_self _ _
  · exact subLayerRot_mem_unitaryGroup pauliX_isHermitian pauliX_mul_self _ _

/-- The `k`-block prefix unitary `V_k(θ_k) ⋯ V_1(θ_1)` (`main.tex`,
Eq. `tqnn_appendix_lemma_cost_rho_k`). -/
noncomputable def prefixUnitary {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) :
    ℕ → (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | 0, _ => 1
  | k + 1, θ =>
      if hk : k < L then blockUnitary C hSN ⟨k, hk⟩ θ * prefixUnitary C hSN k θ
      else prefixUnitary C hSN k θ

@[simp] theorem prefixUnitary_zero {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (θ : ParamIdx L S extraDim → ℝ) :
    prefixUnitary C hSN 0 θ = 1 := by rfl

theorem prefixUnitary_succ_of_lt {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) {k : ℕ} (hk : k < L)
    (θ : ParamIdx L S extraDim → ℝ) :
    prefixUnitary C hSN (k + 1) θ =
      blockUnitary C hSN ⟨k, hk⟩ θ * prefixUnitary C hSN k θ := by
  simp [prefixUnitary, hk]

/-- Every prefix unitary is unitary. -/
theorem prefixUnitary_mem_unitaryGroup {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (k : ℕ)
    (θ : ParamIdx L S extraDim → ℝ) :
    prefixUnitary C hSN k θ ∈ unitaryGroup (Fin N → Bool) ℂ := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    unfold prefixUnitary
    split_ifs with hk
    · exact mul_mem (blockUnitary_mem_unitaryGroup C hSN ⟨k, hk⟩ θ) ih
    · exact ih

/-- The full `L`-block CL-QNN unitary `V(θ) = V_L(θ_L) ⋯ V_1(θ_1)`. -/
noncomputable def circuitUnitary {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (θ : ParamIdx L S extraDim → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  prefixUnitary C hSN L θ

/-- The full CL-QNN unitary `V(θ)` equals the `L`-block prefix unitary. -/
theorem circuitUnitary_eq_prefixUnitary {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (θ : ParamIdx L S extraDim → ℝ) :
    circuitUnitary C hSN θ = prefixUnitary C hSN L θ := by rfl

/-- The full CL-QNN unitary `V(θ)` is unitary. -/
theorem circuitUnitary_mem_unitaryGroup {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (θ : ParamIdx L S extraDim → ℝ) :
    circuitUnitary C hSN θ ∈ unitaryGroup (Fin N → Bool) ℂ :=
  prefixUnitary_mem_unitaryGroup C hSN L θ

/-- The CL-QNN cost function `f(θ) = Tr[σ_i V(θ) ρ_in V(θ)ᴴ]` (real part, which equals the
full complex trace for Hermitian `ρ_in`). -/
noncomputable def cost {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (idx : Fin N → Fin 4) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (θ : ParamIdx L S extraDim → ℝ) : ℝ :=
  (Matrix.trace (pauliTensor idx * circuitUnitary C hSN θ * ρ *
    (circuitUnitary C hSN θ)ᴴ)).re

/-- Trace representation of `cost`. -/
theorem cost_eq_trace {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (idx : Fin N → Fin 4) (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (θ : ParamIdx L S extraDim → ℝ) :
    cost C hSN idx ρ θ =
      (Matrix.trace (pauliTensor idx * circuitUnitary C hSN θ * ρ *
        (circuitUnitary C hSN θ)ᴴ)).re := by rfl

/-- `prefixUnitary C hSN k` does not depend on any single-qubit rotation angle in block `ℓ ≥ k`. -/
theorem prefixUnitary_update_of_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) {k : ℕ} {ℓ : Fin L}
    (hkℓ : k ≤ ℓ.1) (n : Fin S) (j : Fin 3) (θ : ParamIdx L S extraDim → ℝ) (t : ℝ) :
    prefixUnitary C hSN k (Function.update θ (Sum.inl (ℓ, n, j)) t) =
      prefixUnitary C hSN k θ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold prefixUnitary
    split_ifs with hm
    · have hne : (⟨m, hm⟩ : Fin L) ≠ ℓ := fun h ↦ by
        have hval : m = ℓ.1 := congrArg Fin.val h
        omega
      have hblk : blockUnitary C hSN ⟨m, hm⟩ (Function.update θ (Sum.inl (ℓ, n, j)) t) =
          blockUnitary C hSN ⟨m, hm⟩ θ := by
        unfold blockUnitary
        have htail : tailAngles (Function.update θ (Sum.inl (ℓ, n, j)) t) ⟨m, hm⟩ =
            tailAngles θ ⟨m, hm⟩ := by
          ext r; simp [tailAngles]
        have hrot : ∀ j' : Fin 3,
            rotAngles (Function.update θ (Sum.inl (ℓ, n, j)) t) ⟨m, hm⟩ j' =
              rotAngles θ ⟨m, hm⟩ j' := by
          intro j'; ext q
          simp [rotAngles, hne]
        rw [htail, hrot 0, hrot 1, hrot 2]
      rw [hblk, ih (by omega)]
    · exact ih (by omega)

/-- Entrywise measurability of `blockUnitary` when `C.tailUnitary ℓ` is entrywise measurable. -/
theorem measurable_blockUnitary_entry {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (ℓ : Fin L)
    (hW : ∀ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (y x : Fin N → Bool) :
    Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦ blockUnitary C hSN ℓ θ y x) := by
  unfold blockUnitary layerX layerY layerRot
  have htail_m : ∀ a b, Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
      (tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) a b) := fun a b ↦ by
    have hproj : Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦ tailAngles θ ℓ) :=
      measurable_pi_iff.mpr fun r ↦
        measurable_pi_apply (Sum.inr (⟨ℓ, r⟩ : Σ ℓ' : Fin L, Fin (extraDim ℓ')))
    exact (measurable_tailBlock_entry hSN (C.tailUnitary ℓ) hW a b).comp hproj
  have hrot_m : ∀ (A : Matrix Bool Bool ℂ), A * A = 1 → ∀ (j : Fin 3) a b,
      Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
        subLayerRot (N := N) A Finset.univ (rotAngles θ ℓ j) a b) := fun A hA j a b ↦ by
    have hproj : Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦ rotAngles θ ℓ j) :=
      measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (Sum.inl (ℓ, n, j))
    exact (contDiff_subLayerRot_entry hA Finset.univ a b).continuous.measurable.comp hproj
  have hcz_m : ∀ a b, Measurable (fun _ : ParamIdx L S extraDim → ℝ ↦
      (czLayer (C.czPairs ℓ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) a b) :=
    fun _ _ ↦ measurable_const
  exact measurable_matrix_mul_entry
    (measurable_matrix_mul_entry
      (measurable_matrix_mul_entry
        (measurable_matrix_mul_entry htail_m (hrot_m pauliX pauliX_mul_self 2))
        (hrot_m pauliY pauliY_mul_self 1))
      (hrot_m pauliX pauliX_mul_self 0))
    hcz_m y x

/-- Entrywise measurability of `prefixUnitary C hSN k` when each `C.tailUnitary ℓ` is entrywise
measurable. -/
theorem measurable_prefixUnitary_entry {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    (k : ℕ) (y x : Fin N → Bool) :
    Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦ prefixUnitary C hSN k θ y x) := by
  induction k generalizing y x with
  | zero => exact measurable_const
  | succ m ih =>
    unfold prefixUnitary
    split_ifs with hm
    · exact measurable_matrix_mul_entry
        (measurable_blockUnitary_entry C hSN (⟨m, hm⟩ : Fin L) (hW (⟨m, hm⟩ : Fin L))) ih y x
    · exact ih y x

/-! ### Universal layer-peeling bound -/

/-- Pauli update step predicate for a single-qubit Hermitian unitary `A` and index map `step`. -/
def ValidPauliStep (A : Matrix Bool Bool ℂ) (step : Fin 4 → Fin 4) (a : Fin 4) : Prop :=
  (pauliMatrix a * A = A * pauliMatrix a ∧ step a = a) ∨
  (pauliMatrix a * A = -(A * pauliMatrix a) ∧
    (step a = a ∨
     Complex.I • (pauliMatrix a * A) = pauliMatrix (step a) ∨
     Complex.I • (pauliMatrix a * A) = -pauliMatrix (step a)))

/-- Anticommuting single-qubit generator `A` admits the identity Pauli step `id`. -/
theorem validPauliStep_id_of_anticomm {A : Matrix Bool Bool ℂ} {a : Fin 4}
    (h : pauliMatrix a * A = -(A * pauliMatrix a)) : ValidPauliStep A id a :=
  Or.inr ⟨h, Or.inl rfl⟩

/-- Updating Pauli indices on a subset `s : Finset (Fin S)` of the first `S` qubits via `step`. -/
def updatePauliIdx {N S : ℕ} (step : Fin 4 → Fin 4) (s : Finset (Fin S))
    (idx : Fin N → Fin 4) : Fin N → Fin 4 :=
  fun q ↦ if hq : q.1 < S then if ⟨q.1, hq⟩ ∈ s then step (idx q) else idx q else idx q

/-- Updating Pauli indices via the identity map leaves `idx` unchanged. -/
theorem updatePauliIdx_id {N S : ℕ} (s : Finset (Fin S)) (idx : Fin N → Fin 4) :
    updatePauliIdx id s idx = idx := by
  funext q
  unfold updatePauliIdx
  split_ifs <;> rfl

/-- **Universal unshifted layer-peeling bound**: integrating a single-qubit rotation layer on
`s : Finset (Fin S)` over `uniformAnglePi P` against any measurable, uniformly bounded,
Hermitian matrix family `Δ` independent of `{coord n | n ∈ s}` yields a factor `(1/2)^(#s)`
while updating the Pauli observable via `step`. -/
theorem expectation_subLayerRot_sq_ge {N S : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (hSN : S ≤ N) {A : Matrix Bool Bool ℂ} (hA_herm : A.IsHermitian) (hA_sq : A * A = 1)
    (step : Fin 4 → Fin 4) (coord : Fin S ↪ P)
    (s : Finset (Fin S)) (idx : Fin N → Fin 4)
    (hvalid : ∀ n ∈ s, ValidPauliStep A step (idx ⟨n.1, by omega⟩))
    {Δ : (P → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hΔ_herm : ∀ θ, (Δ θ).IsHermitian)
    (hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {C : ℝ} (hC : 0 ≤ C) (hΔ_bd : ∀ θ y x, ‖Δ θ y x‖ ≤ C)
    (hΔ_indep : ∀ n ∈ s, ∀ θ t, Δ (Function.update θ (coord n) t) = Δ θ) :
    (1 / 2 : ℝ) ^ s.card *
      ∫ θ, (Matrix.trace (pauliTensor (updatePauliIdx step s idx) * Δ θ)).re ^ 2
        ∂uniformAnglePi P ≤
      ∫ θ, (Matrix.trace (pauliTensor idx *
        subLayerRot A s (fun n ↦ θ (coord n)) * Δ θ *
        (subLayerRot A s (fun n ↦ θ (coord n)))ᴴ)).re ^ 2
        ∂uniformAnglePi P := by
  induction s using Finset.induction_on generalizing idx with
  | empty =>
    have hupd : updatePauliIdx step (∅ : Finset (Fin S)) idx = idx := by
      funext q
      unfold updatePauliIdx
      by_cases hq : q.1 < S
      · simp [hq]
      · simp [hq]
    simp [hupd]
  | @insert n₀ s hn₀ ih =>
    let q₀ : Fin N := ⟨n₀.1, by omega⟩
    let G : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := singleQubitOp q₀ A
    have hG_herm : G.IsHermitian := isHermitian_singleQubitOp q₀ hA_herm
    have hG_sq : G * G = 1 := by
      simp [G, singleQubitOp_mul_same, hA_sq]
    let idx₁ : Fin N → Fin 4 := Function.update idx q₀ (step (idx q₀))
    let Δ₁ : (P → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ := fun θ ↦
      subLayerRot A s (fun n ↦ θ (coord n)) * Δ θ *
        (subLayerRot A s (fun n ↦ θ (coord n)))ᴴ
    have hΔ₁_herm : ∀ θ, (Δ₁ θ).IsHermitian := fun θ ↦
      isHermitian_mul_mul_conjTranspose (hΔ_herm θ) _
    have hsub_meas : ∀ y x, Measurable (fun θ : P → ℝ ↦
        subLayerRot (N := N) A s (fun n ↦ θ (coord n)) y x) := fun y x ↦ by
      have hproj : Measurable (fun θ : P → ℝ ↦ fun n : Fin S ↦ θ (coord n)) :=
        measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (coord n)
      exact (contDiff_subLayerRot_entry hA_sq s y x).continuous.measurable.comp hproj
    have hΔ₁_meas : ∀ y x, Measurable (fun θ ↦ Δ₁ θ y x) := fun y x ↦
      measurable_matrix_mul_entry
        (measurable_matrix_mul_entry hsub_meas hΔ_meas)
        (measurable_matrix_conjTranspose_entry hsub_meas) y x
    have hΔ₁_bd : ∀ θ y x, ‖Δ₁ θ y x‖ ≤ (Fintype.card (Fin N → Bool) : ℝ) ^ 2 * C :=
      fun θ y x ↦ norm_conj_entry_le
        (subLayerRot_mem_unitaryGroup hA_herm hA_sq s _) hC (hΔ_bd θ) y x
    have hΔ₁_indep : ∀ θ t, Δ₁ (Function.update θ (coord n₀) t) = Δ₁ θ := by
      intro θ t
      dsimp only [Δ₁]
      rw [hΔ_indep n₀ (Finset.mem_insert_self n₀ s) θ t]
      have hsub_eq : subLayerRot (N := N) A s (fun n ↦ Function.update θ (coord n₀) t (coord n)) =
          subLayerRot A s (fun n ↦ θ (coord n)) := by
        refine subLayerRot_congr A s fun n hn ↦ ?_
        have hne : coord n ≠ coord n₀ := fun h ↦ hn₀ (coord.injective h ▸ hn)
        exact Function.update_of_ne hne t θ
      rw [hsub_eq]
    have hpeel :
        (1 / 2 : ℝ) *
          ∫ θ, (Matrix.trace (pauliTensor idx₁ * Δ₁ θ)).re ^ 2 ∂uniformAnglePi P ≤
        ∫ θ, (Matrix.trace (pauliTensor idx *
          subLayerRot A (insert n₀ s) (fun n ↦ θ (coord n)) * Δ θ *
          (subLayerRot A (insert n₀ s) (fun n ↦ θ (coord n)))ᴴ)).re ^ 2
          ∂uniformAnglePi P := by
      have hrew_g : ∀ θ,
          Matrix.trace (pauliTensor idx *
            subLayerRot A (insert n₀ s) (fun n ↦ θ (coord n)) * Δ θ *
            (subLayerRot A (insert n₀ s) (fun n ↦ θ (coord n)))ᴴ) =
          Matrix.trace (pauliTensor idx * rotGate G (θ (coord n₀)) * Δ₁ θ *
            (rotGate G (θ (coord n₀)))ᴴ) := by
        intro θ
        rw [subLayerRot_insert_left hSN hA_sq hn₀ (fun n ↦ θ (coord n)),
            Matrix.conjTranspose_mul]
        simp only [G, q₀, Δ₁, Matrix.mul_assoc]
      simp_rw [hrew_g]
      rw [← integral_const_mul]
      have hrot_meas : ∀ y x, Measurable (fun θ : P → ℝ ↦ rotGate G (θ (coord n₀)) y x) :=
        fun y x ↦ (contDiff_rotGate_entry hG_sq y x).continuous.measurable.comp
          (measurable_pi_apply (coord n₀))
      have hg_int : Integrable (fun θ ↦
          (Matrix.trace (pauliTensor idx * rotGate G (θ (coord n₀)) * Δ₁ θ *
            (rotGate G (θ (coord n₀)))ᴴ)).re ^ 2) (uniformAnglePi P) := by
        have heq : (fun θ ↦
            (Matrix.trace (pauliTensor idx * rotGate G (θ (coord n₀)) * Δ₁ θ *
              (rotGate G (θ (coord n₀)))ᴴ)).re ^ 2) =
            fun θ ↦ (Matrix.trace (pauliTensor idx *
              (rotGate G (θ (coord n₀)) * Δ₁ θ * (rotGate G (θ (coord n₀)))ᴴ))).re ^ 2 := by
          ext θ; simp [Matrix.mul_assoc]
        rw [heq]
        refine integrable_trace_sq_of_bounded (pauliTensor idx)
          (fun y x ↦ measurable_matrix_mul_entry
            (measurable_matrix_mul_entry hrot_meas hΔ₁_meas)
            (measurable_matrix_conjTranspose_entry hrot_meas) y x)
          (fun θ y x ↦ norm_conj_entry_le
            (rotGate_mem_unitaryGroup hG_herm hG_sq _) (by positivity) (hΔ₁_bd θ) y x)
      have hh_int : Integrable (fun θ ↦
          (1 / 2 : ℝ) * (Matrix.trace (pauliTensor idx₁ * Δ₁ θ)).re ^ 2) (uniformAnglePi P) :=
        (integrable_trace_sq_of_bounded (pauliTensor idx₁) hΔ₁_meas hΔ₁_bd).const_mul _
      refine integral_uniformAnglePi_ge_of_coord_integral_ge (coord n₀) hg_int hh_int
        (fun θ t ↦ by rw [hΔ₁_indep θ t]) (fun θ ↦ ?_)
      have hupd_g : (fun t : ℝ ↦
          (Matrix.trace (pauliTensor idx * rotGate G (Function.update θ (coord n₀) t (coord n₀)) *
            Δ₁ (Function.update θ (coord n₀) t) *
            (rotGate G (Function.update θ (coord n₀) t (coord n₀)))ᴴ)).re ^ 2) =
          fun t : ℝ ↦
            (Matrix.trace (pauliTensor idx * rotGate G t * Δ₁ θ * (rotGate G t)ᴴ)).re ^ 2 := by
        ext t
        rw [Function.update_self, hΔ₁_indep θ t]
      rw [hupd_g]
      have hstep_n₀ := hvalid n₀ (Finset.mem_insert_self n₀ s)
      rcases hstep_n₀ with ⟨hcomm, hst⟩ | ⟨hanti, hst⟩
      · have hPcomm : pauliTensor idx * G = G * pauliTensor idx :=
          pauliTensor_mul_singleQubitOp_of_comm idx q₀ hcomm
        rw [expectation_trace_sq_of_commute hG_herm hG_sq (pauliTensor_isHermitian idx)
          (hΔ₁_herm θ) hPcomm]
        have hidx₁_eq : idx₁ = idx := by
          funext q; by_cases hq : q = q₀
          · subst hq; simp only [idx₁, Function.update_self]; exact hst
          · simp [idx₁, Function.update_of_ne hq]
        rw [hidx₁_eq]
        nlinarith [sq_nonneg (Matrix.trace (pauliTensor idx * Δ₁ θ)).re]
      · have hPanti : pauliTensor idx * G = -(G * pauliTensor idx) :=
          pauliTensor_mul_singleQubitOp_of_anticomm idx q₀ hanti
        rw [expectation_trace_sq_of_anticommute hG_herm hG_sq (pauliTensor_isHermitian idx)
          (hΔ₁_herm θ) hPanti]
        rcases hst with hsame | hpos | hneg
        · have hidx₁_eq : idx₁ = idx := by
            funext q; by_cases hq : q = q₀
            · subst hq; simp only [idx₁, Function.update_self]; exact hsame
            · simp [idx₁, Function.update_of_ne hq]
          rw [hidx₁_eq]
          have hnn : 0 ≤ (1 / 2 : ℝ) *
              (Matrix.trace ((Complex.I • (pauliTensor idx * G)) * Δ₁ θ)).re ^ 2 := by positivity
          linarith
        · have hPeq : Complex.I • (pauliTensor idx * G) = pauliTensor idx₁ :=
            I_smul_pauliTensor_mul_singleQubitOp_eq idx q₀ hpos
          rw [hPeq]
          have hnn : 0 ≤ (1 / 2 : ℝ) * (Matrix.trace (pauliTensor idx * Δ₁ θ)).re ^ 2 := by
            positivity
          linarith
        · have hPeq : Complex.I • (pauliTensor idx * G) = -pauliTensor idx₁ :=
            I_smul_pauliTensor_mul_singleQubitOp_neg idx q₀ hneg
          rw [hPeq, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_sq]
          have hnn : 0 ≤ (1 / 2 : ℝ) * (Matrix.trace (pauliTensor idx * Δ₁ θ)).re ^ 2 := by
            positivity
          linarith
    have hvalid_s : ∀ n ∈ s, ValidPauliStep A step (idx₁ ⟨n.1, by omega⟩) := by
      intro n hn
      have hne : (⟨n.1, by omega⟩ : Fin N) ≠ q₀ := fun h ↦ by
        apply hn₀
        have : n = n₀ := Fin.ext (by simpa [q₀] using congrArg Fin.val h)
        rwa [← this]
      simpa [idx₁, Function.update_of_ne hne] using hvalid n (Finset.mem_insert_of_mem hn)
    have hih := ih idx₁ hvalid_s (fun n hn ↦ hΔ_indep n (Finset.mem_insert_of_mem hn))
    have hupd_eq : updatePauliIdx step s idx₁ = updatePauliIdx step (insert n₀ s) idx := by
      funext q
      unfold updatePauliIdx
      by_cases hq_lt : q.1 < S
      · by_cases hq_eq : (⟨q.1, hq_lt⟩ : Fin S) = n₀
        · have hq0 : q = q₀ := Fin.ext (by simpa [q₀] using congrArg Fin.val hq_eq)
          simp only [hq_lt, dite_true, hq_eq, Finset.mem_insert_self, ite_true, hn₀, ite_false]
          simp [hq0, idx₁]
        · have hq0 : q ≠ q₀ := fun h ↦ hq_eq (Fin.ext (by simpa [q₀] using congrArg Fin.val h))
          simp only [hq_lt, dite_true, Finset.mem_insert, hq_eq, false_or]
          simp [idx₁, Function.update_of_ne hq0]
      · have hq0 : q ≠ q₀ := fun h ↦ hq_lt (h ▸ n₀.2)
        simp [hq_lt, idx₁, Function.update_of_ne hq0]
    rw [hupd_eq] at hih
    have hrew_lhs :
        (fun θ ↦ (Matrix.trace (pauliTensor idx₁ * Δ₁ θ)).re ^ 2) =
        fun θ ↦ (Matrix.trace (pauliTensor idx₁ *
          subLayerRot A s (fun n ↦ θ (coord n)) * Δ θ *
          (subLayerRot A s (fun n ↦ θ (coord n)))ᴴ)).re ^ 2 := by
      ext θ; simp [Δ₁, Matrix.mul_assoc]
    rw [hrew_lhs] at hpeel
    rw [Finset.card_insert_of_notMem hn₀, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hih (by norm_num)).trans hpeel

/-! ### Concrete Pauli step rules for `V_X` and `V_Y` and modular block peeling -/

/-- Step rule for `R_X` layer: maps `2 ↦ 3` (`Y ↦ Z`) and fixes `0, 1, 3`. -/
def stepX (a : Fin 4) : Fin 4 := if a = 2 then 3 else a

/-- Step rule for `R_Y` layer: maps `1 ↦ 3` (`X ↦ Z`) and fixes `0, 2, 3`. -/
def stepY (a : Fin 4) : Fin 4 := if a = 1 then 3 else a

/-- `stepX` is a valid Pauli step for `pauliX` on every non-identity Pauli index `a ≠ 0`. -/
theorem validPauliStep_stepX {a : Fin 4} (ha : a ≠ 0) : ValidPauliStep pauliX stepX a := by
  fin_cases a
  · exact absurd rfl ha
  · left
    exact ⟨by simp [pauliMatrix_one], by simp [stepX]⟩
  · right
    refine ⟨?_, Or.inr (Or.inl ?_)⟩
    · change pauliMatrix 2 * pauliX = -(pauliX * pauliMatrix 2)
      rw [pauliMatrix_two, Cslib.Quantum.pauliX_mul_pauliY, neg_neg]
    · change Complex.I • (pauliMatrix 2 * pauliX) = pauliMatrix (stepX 2)
      rw [pauliMatrix_two]
      have hst : stepX 2 = 3 := by simp [stepX]
      rw [hst, pauliMatrix_three]
      exact I_smul_pauliY_mul_pauliX
  · right
    refine ⟨?_, Or.inl (by simp [stepX])⟩
    change pauliMatrix 3 * pauliX = -(pauliX * pauliMatrix 3)
    rw [pauliMatrix_three]
    exact Cslib.Quantum.pauliZ_mul_pauliX

/-- `stepY` is a valid Pauli step for `pauliY` on every index `a ∈ {1, 3}`. -/
theorem validPauliStep_stepY {a : Fin 4} (ha : a = 1 ∨ a = 3) : ValidPauliStep pauliY stepY a := by
  rcases ha with rfl | rfl
  · right
    refine ⟨?_, Or.inr (Or.inr ?_)⟩
    · rw [pauliMatrix_one]
      exact Cslib.Quantum.pauliX_mul_pauliY
    · rw [pauliMatrix_one]
      have hst : stepY 1 = 3 := by simp [stepY]
      rw [hst, pauliMatrix_three]
      exact I_smul_pauliX_mul_pauliY
  · right
    refine ⟨?_, Or.inl (by simp [stepY])⟩
    rw [pauliMatrix_three]
    exact Cslib.Quantum.pauliZ_mul_pauliY

/-- Coordinate embedding for single-qubit layer `(ℓ, j)` in `ParamIdx L S extraDim`. -/
def layerCoord {L S : ℕ} {extraDim : Fin L → ℕ} (ℓ : Fin L) (j : Fin 3) :
    Fin S ↪ ParamIdx L S extraDim where
  toFun n := Sum.inl (ℓ, n, j)
  inj' _ _ h := by
    injection h with h1
    injection h1 with _ h2
    exact (Prod.mk.inj h2).1

private theorem trace_tailBlock_cancel {N S : ℕ} (hSN : S ≤ N) {idx : Fin N → Fin 4}
    (hidx : IsSLocalPauliIdx S idx) (U : Cslib.Quantum.Gate (N - S))
    (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix.trace (pauliTensor idx *
      ((tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * X *
        (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ)) =
      Matrix.trace (pauliTensor idx * X) := by
  let W := (tailBlock hSN U : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  calc
    Matrix.trace (pauliTensor idx * (W * X * Wᴴ))
        = Matrix.trace ((pauliTensor idx * (W * X)) * Wᴴ) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (Wᴴ * (pauliTensor idx * (W * X))) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((Wᴴ * pauliTensor idx * W) * X) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (pauliTensor idx * X) := by rw [tailBlock_conj_pauliTensor hSN hidx]

private theorem trace_czLayer_cancel {N S : ℕ} (pairs : List (Fin 2 ↪ Fin N))
    (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    Matrix.trace (pauliTensor (zLocalIdx N S) *
      ((czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * X *
        (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ)) =
      Matrix.trace (pauliTensor (zLocalIdx N S) * X) := by
  let CZ := (czLayer pairs : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
  calc
    Matrix.trace (pauliTensor (zLocalIdx N S) * (CZ * X * CZᴴ))
        = Matrix.trace ((pauliTensor (zLocalIdx N S) * (CZ * X)) * CZᴴ) := by
          simp [Matrix.mul_assoc]
    _ = Matrix.trace (CZᴴ * (pauliTensor (zLocalIdx N S) * (CZ * X))) := by
          rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((CZᴴ * pauliTensor (zLocalIdx N S) * CZ) * X) := by
          simp [Matrix.mul_assoc]
    _ = Matrix.trace (pauliTensor (zLocalIdx N S) * X) := by rw [czLayer_conj_zLocal]

/-- Peeling an unshifted `V_X` layer on an arbitrary `S`-local Pauli observable `σ_i`. -/
theorem expectation_layerX_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (hSN : S ≤ N) (ℓ : Fin L) (j : Fin 3)
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {Δ : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hΔ_herm : ∀ θ, (Δ θ).IsHermitian)
    (hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {M : ℝ} (hM : 0 ≤ M) (hΔ_bd : ∀ θ y x, ‖Δ θ y x‖ ≤ M)
    (hΔ_indep : ∀ n : Fin S, ∀ θ t, Δ (Function.update θ (Sum.inl (ℓ, n, j)) t) = Δ θ) :
    (1 / 2 : ℝ) ^ S *
      ∫ θ, (Matrix.trace (pauliTensor (updatePauliIdx stepX (Finset.univ : Finset (Fin S)) idx) *
        Δ θ)).re ^ 2 ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor idx *
        (layerX (N := N) (rotAngles θ ℓ j) * Δ θ * (layerX (N := N) (rotAngles θ ℓ j))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  have h := expectation_subLayerRot_sq_ge hSN pauliX_isHermitian pauliX_mul_self
    stepX (layerCoord (extraDim := extraDim) ℓ j) (Finset.univ : Finset (Fin S)) idx
    (fun n _ ↦ validPauliStep_stepX (hidx.ne_zero_of_lt ⟨n.1, by omega⟩ n.2))
    hΔ_herm hΔ_meas hM hΔ_bd (fun n _ θ t ↦ hΔ_indep n θ t)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hr : ∀ θ,
      Matrix.trace (pauliTensor idx *
        subLayerRot pauliX Finset.univ (fun n ↦ θ (layerCoord ℓ j n)) * Δ θ *
        (subLayerRot pauliX Finset.univ (fun n ↦ θ (layerCoord ℓ j n)))ᴴ) =
      Matrix.trace (pauliTensor idx *
        (layerX (N := N) (rotAngles θ ℓ j) * Δ θ * (layerX (N := N) (rotAngles θ ℓ j))ᴴ)) := by
    intro θ
    have hfun : (fun n ↦ θ (layerCoord ℓ j n)) = rotAngles θ ℓ j := rfl
    rw [hfun]
    simp only [layerX, layerRot, Matrix.mul_assoc]
  simp_rw [hr] at h
  exact h

/-- Peeling an unshifted `V_Y` layer on `σ_{3|i;2}` yields `σ_{3|i}`. -/
theorem expectation_layerY_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (hSN : S ≤ N) (ℓ : Fin L) (j : Fin 3)
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {Δ : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hΔ_herm : ∀ θ, (Δ θ).IsHermitian)
    (hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {M : ℝ} (hM : 0 ≤ M) (hΔ_bd : ∀ θ y x, ‖Δ θ y x‖ ≤ M)
    (hΔ_indep : ∀ n : Fin S, ∀ θ t, Δ (Function.update θ (Sum.inl (ℓ, n, j)) t) = Δ θ) :
    (1 / 2 : ℝ) ^ S *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * Δ θ)).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor (updatePauliIdx stepX (Finset.univ : Finset (Fin S)) idx) *
        (layerY (N := N) (rotAngles θ ℓ j) * Δ θ * (layerY (N := N) (rotAngles θ ℓ j))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  let idx32 : Fin N → Fin 4 := updatePauliIdx stepX (Finset.univ : Finset (Fin S)) idx
  have hidx32_13 : ∀ n : Fin S, idx32 ⟨n.1, by omega⟩ = 1 ∨ idx32 ⟨n.1, by omega⟩ = 3 := by
    intro n
    have hne0 : idx ⟨n.1, by omega⟩ ≠ 0 := hidx.ne_zero_of_lt ⟨n.1, by omega⟩ n.2
    simp only [idx32, updatePauliIdx, n.2, dite_true, Finset.mem_univ, ite_true]
    generalize idx ⟨n.1, by omega⟩ = a at hne0 ⊢
    fin_cases a
    · exact absurd rfl hne0
    · left; simp [stepX]
    · right; simp [stepX]
    · right; simp [stepX]
  have hupd_y : updatePauliIdx stepY (Finset.univ : Finset (Fin S)) idx32 = zLocalIdx N S := by
    funext q
    unfold updatePauliIdx
    rw [zLocalIdx_apply]
    by_cases hq : q.1 < S
    · simp only [hq, dite_true, Finset.mem_univ, ite_true]
      rcases hidx32_13 ⟨q.1, hq⟩ with h1 | h3
      · rw [h1]; simp [stepY]
      · rw [h3]; simp [stepY]
    · simp only [hq, dite_false, ite_false]
      simp only [idx32, updatePauliIdx, hq, dite_false]
      exact hidx.eq_zero_of_ge q (Nat.le_of_not_lt hq)
  have h := expectation_subLayerRot_sq_ge hSN pauliY_isHermitian pauliY_mul_self
    stepY (layerCoord (extraDim := extraDim) ℓ j) (Finset.univ : Finset (Fin S)) idx32
    (fun n _ ↦ validPauliStep_stepY (hidx32_13 n))
    hΔ_herm hΔ_meas hM hΔ_bd (fun n _ θ t ↦ hΔ_indep n θ t)
  rw [Finset.card_univ, Fintype.card_fin, hupd_y] at h
  have hr : ∀ θ,
      Matrix.trace (pauliTensor idx32 *
        subLayerRot pauliY Finset.univ (fun n ↦ θ (layerCoord ℓ j n)) * Δ θ *
        (subLayerRot pauliY Finset.univ (fun n ↦ θ (layerCoord ℓ j n)))ᴴ) =
      Matrix.trace (pauliTensor idx32 *
        (layerY (N := N) (rotAngles θ ℓ j) * Δ θ * (layerY (N := N) (rotAngles θ ℓ j))ᴴ)) := by
    intro θ
    have hfun : (fun n ↦ θ (layerCoord ℓ j n)) = rotAngles θ ℓ j := rfl
    rw [hfun]
    simp only [layerY, layerRot, Matrix.mul_assoc]
  simp_rw [hr] at h
  exact h

/-- `stepX` fixes `zLocalIdx N S`. -/
theorem updatePauliIdx_stepX_zLocal (N S : ℕ) :
    updatePauliIdx stepX (Finset.univ : Finset (Fin S)) (zLocalIdx N S) = zLocalIdx N S := by
  funext q
  unfold updatePauliIdx
  rw [zLocalIdx_apply]
  by_cases hq : q.1 < S
  · simp [hq, stepX]
  · simp [hq]

/-- Peeling an unshifted `V_X` layer on `σ_{3|i}` preserves `σ_{3|i}`. -/
theorem expectation_layerX_zLocal_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (hSN : S ≤ N) (ℓ : Fin L) (j : Fin 3)
    {Δ : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hΔ_herm : ∀ θ, (Δ θ).IsHermitian)
    (hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {M : ℝ} (hM : 0 ≤ M) (hΔ_bd : ∀ θ y x, ‖Δ θ y x‖ ≤ M)
    (hΔ_indep : ∀ n : Fin S, ∀ θ t, Δ (Function.update θ (Sum.inl (ℓ, n, j)) t) = Δ θ) :
    (1 / 2 : ℝ) ^ S *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * Δ θ)).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (layerX (N := N) (rotAngles θ ℓ j) * Δ θ * (layerX (N := N) (rotAngles θ ℓ j))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  have h := expectation_layerX_sq_ge hSN ℓ j (isSLocalPauliIdx_zLocalIdx N S)
    hΔ_herm hΔ_meas hM hΔ_bd hΔ_indep
  rwa [updatePauliIdx_stepX_zLocal] at h

/-- Peeling an unshifted `V_Y` layer on `σ_{3|i}` preserves `σ_{3|i}`. -/
theorem expectation_layerY_zLocal_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (hSN : S ≤ N) (ℓ : Fin L) (j : Fin 3)
    {Δ : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hΔ_herm : ∀ θ, (Δ θ).IsHermitian)
    (hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {M : ℝ} (hM : 0 ≤ M) (hΔ_bd : ∀ θ y x, ‖Δ θ y x‖ ≤ M)
    (hΔ_indep : ∀ n : Fin S, ∀ θ t, Δ (Function.update θ (Sum.inl (ℓ, n, j)) t) = Δ θ) :
    (1 / 2 : ℝ) ^ S *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * Δ θ)).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (layerY (N := N) (rotAngles θ ℓ j) * Δ θ * (layerY (N := N) (rotAngles θ ℓ j))ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  have h := expectation_layerY_sq_ge hSN ℓ j (isSLocalPauliIdx_zLocalIdx N S)
    hΔ_herm hΔ_meas hM hΔ_bd hΔ_indep
  rwa [updatePauliIdx_stepX_zLocal] at h

/-- **Single CL-block lower bound**: integrating block `ℓ` over `uniformAnglePi` against any
measurable, uniformly bounded, Hermitian matrix family `Δ` independent of block `ℓ`'s
single-qubit angles reduces any `S`-local Pauli `σ_i` to `σ_{3|i}` with factor `8^{-S}`. -/
theorem expectation_block_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx) (ℓ : Fin L)
    {Δ : (ParamIdx L S extraDim → ℝ) → Matrix (Fin N → Bool) (Fin N → Bool) ℂ}
    (hΔ_herm : ∀ θ, (Δ θ).IsHermitian)
    (hΔ_meas : ∀ y x, Measurable (fun θ ↦ Δ θ y x))
    {M : ℝ} (hM : 0 ≤ M) (hΔ_bd : ∀ θ y x, ‖Δ θ y x‖ ≤ M)
    (hΔ_indep : ∀ (n : Fin S) (j : Fin 3) θ t,
      Δ (Function.update θ (Sum.inl (ℓ, n, j)) t) = Δ θ) :
    (1 / (8 : ℝ) ^ S) *
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) * Δ θ)).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) ≤
      ∫ θ, (Matrix.trace (pauliTensor idx *
        (blockUnitary C hSN ℓ θ * Δ θ * (blockUnitary C hSN ℓ θ)ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  let K : ℝ := (Fintype.card (Fin N → Bool) : ℝ) ^ 2
  have hK : 0 ≤ K := by positivity
  let CZ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := czLayer (C.czPairs ℓ)
  have hΔcz_meas : ∀ y x, Measurable (fun θ ↦ (CZ * Δ θ * CZᴴ) y x) :=
    measurable_matrix_conj_entry (U := fun _ ↦ CZ) (Δ := Δ) (fun _ _ ↦ measurable_const) hΔ_meas
  have hΔcz_bd : ∀ θ y x, ‖(CZ * Δ θ * CZᴴ) y x‖ ≤ K * M := fun θ y x ↦
    norm_conj_entry_le (czLayer (C.czPairs ℓ)).2 hM (hΔ_bd θ) y x
  have hx1_meas : ∀ y x, Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
      layerX (N := N) (rotAngles θ ℓ 0) y x) := fun y x ↦
    (contDiff_subLayerRot_entry pauliX_mul_self Finset.univ y x).continuous.measurable.comp
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (Sum.inl (ℓ, n, 0)))
  have hy2_meas : ∀ y x, Measurable (fun θ : ParamIdx L S extraDim → ℝ ↦
      layerY (N := N) (rotAngles θ ℓ 1) y x) := fun y x ↦
    (contDiff_subLayerRot_entry pauliY_mul_self Finset.univ y x).continuous.measurable.comp
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (Sum.inl (ℓ, n, 1)))
  have hΔx1_meas : ∀ y x, Measurable (fun θ ↦
      (layerX (N := N) (rotAngles θ ℓ 0) * (CZ * Δ θ * CZᴴ) *
        (layerX (N := N) (rotAngles θ ℓ 0))ᴴ) y x) :=
    measurable_matrix_conj_entry hx1_meas hΔcz_meas
  have hΔx1_bd : ∀ θ y x,
      ‖(layerX (N := N) (rotAngles θ ℓ 0) * (CZ * Δ θ * CZᴴ) *
        (layerX (N := N) (rotAngles θ ℓ 0))ᴴ) y x‖ ≤ K * (K * M) := fun θ y x ↦
    norm_conj_entry_le
      (subLayerRot_mem_unitaryGroup pauliX_isHermitian pauliX_mul_self _ _)
      (mul_nonneg hK hM) (hΔcz_bd θ) y x
  have hΔy2_meas : ∀ y x, Measurable (fun θ ↦
      (layerY (N := N) (rotAngles θ ℓ 1) *
        (layerX (N := N) (rotAngles θ ℓ 0) * (CZ * Δ θ * CZᴴ) *
          (layerX (N := N) (rotAngles θ ℓ 0))ᴴ) *
        (layerY (N := N) (rotAngles θ ℓ 1))ᴴ) y x) :=
    measurable_matrix_conj_entry hy2_meas hΔx1_meas
  have hΔy2_bd : ∀ θ y x,
      ‖(layerY (N := N) (rotAngles θ ℓ 1) *
        (layerX (N := N) (rotAngles θ ℓ 0) * (CZ * Δ θ * CZᴴ) *
          (layerX (N := N) (rotAngles θ ℓ 0))ᴴ) *
        (layerY (N := N) (rotAngles θ ℓ 1))ᴴ) y x‖ ≤ K * (K * (K * M)) := fun θ y x ↦
    norm_conj_entry_le
      (subLayerRot_mem_unitaryGroup pauliY_isHermitian pauliY_mul_self _ _)
      (mul_nonneg hK (mul_nonneg hK hM)) (hΔx1_bd θ) y x
  have htail : ∀ θ,
      Matrix.trace (pauliTensor idx * (blockUnitary C hSN ℓ θ * Δ θ * (blockUnitary C hSN ℓ θ)ᴴ)) =
      Matrix.trace (pauliTensor idx *
        (layerX (N := N) (rotAngles θ ℓ 2) *
          (layerY (N := N) (rotAngles θ ℓ 1) *
            (layerX (N := N) (rotAngles θ ℓ 0) * (CZ * Δ θ * CZᴴ) *
              (layerX (N := N) (rotAngles θ ℓ 0))ᴴ) *
            (layerY (N := N) (rotAngles θ ℓ 1))ᴴ) *
          (layerX (N := N) (rotAngles θ ℓ 2))ᴴ)) := by
    intro θ
    have hconj : blockUnitary C hSN ℓ θ * Δ θ * (blockUnitary C hSN ℓ θ)ᴴ =
        (tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) : Matrix _ _ ℂ) *
        (layerX (N := N) (rotAngles θ ℓ 2) *
          (layerY (N := N) (rotAngles θ ℓ 1) *
            (layerX (N := N) (rotAngles θ ℓ 0) * (CZ * Δ θ * CZᴴ) *
              (layerX (N := N) (rotAngles θ ℓ 0))ᴴ) *
            (layerY (N := N) (rotAngles θ ℓ 1))ᴴ) *
          (layerX (N := N) (rotAngles θ ℓ 2))ᴴ) *
        (tailBlock hSN (C.tailUnitary ℓ (tailAngles θ ℓ)) : Matrix _ _ ℂ)ᴴ := by
      simp only [blockUnitary, CZ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hconj, trace_tailBlock_cancel hSN hidx]
  simp_rw [htail]
  have h3 := expectation_layerX_sq_ge hSN ℓ 2 hidx
    (fun θ ↦ isHermitian_mul_mul_conjTranspose
      (isHermitian_mul_mul_conjTranspose
        (isHermitian_mul_mul_conjTranspose (hΔ_herm θ) _) _) _)
    hΔy2_meas (by positivity) hΔy2_bd fun n θ t ↦ by
      have h0 : rotAngles (Function.update θ (Sum.inl (ℓ, n, 2)) t) ℓ 0 = rotAngles θ ℓ 0 := by
        ext m; simp [rotAngles]
      have h1 : rotAngles (Function.update θ (Sum.inl (ℓ, n, 2)) t) ℓ 1 = rotAngles θ ℓ 1 := by
        ext m; simp [rotAngles]
      rw [h0, h1, hΔ_indep n 2 θ t]
  have h2 := expectation_layerY_sq_ge hSN ℓ 1 hidx
    (fun θ ↦ isHermitian_mul_mul_conjTranspose
      (isHermitian_mul_mul_conjTranspose (hΔ_herm θ) _) _)
    hΔx1_meas (by positivity) hΔx1_bd fun n θ t ↦ by
      have h0 : rotAngles (Function.update θ (Sum.inl (ℓ, n, 1)) t) ℓ 0 = rotAngles θ ℓ 0 := by
        ext m; simp [rotAngles]
      rw [h0, hΔ_indep n 1 θ t]
  have h1 := expectation_layerX_zLocal_sq_ge hSN ℓ 0
    (fun θ ↦ isHermitian_mul_mul_conjTranspose (hΔ_herm θ) _)
    hΔcz_meas (by positivity) hΔcz_bd fun n θ t ↦ by
      rw [hΔ_indep n 0 θ t]
  have hcz : ∀ θ,
      Matrix.trace (pauliTensor (zLocalIdx N S) * (CZ * Δ θ * CZᴴ)) =
      Matrix.trace (pauliTensor (zLocalIdx N S) * Δ θ) :=
    fun θ ↦ trace_czLayer_cancel (C.czPairs ℓ) (Δ θ)
  simp_rw [hcz] at h1
  have hcomb : (1 / (8 : ℝ) ^ S) = (1 / 2 : ℝ) ^ S * ((1 / 2 : ℝ) ^ S * (1 / 2 : ℝ) ^ S) := by
    rw [← mul_pow, ← mul_pow, ← _root_.one_div_pow]
    norm_num
  rw [hcomb, mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
    (by positivity)).trans h3

/-! ### Prefix induction and Theorem 1 (`tqnn_appendix_lemma_cost`) -/

/-- Inductive prefix bound for `σ_{3|i}`: for all `k ≤ L`,
`(Re Tr[σ_{3|i} ρ])² / 8^{k S} ≤ 𝔼_θ [(Re Tr[σ_{3|i} V_{≤k}(θ) ρ V_{≤k}(θ)ᴴ])²]`. -/
theorem expectation_prefix_zLocal_sq_ge {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian)
    {k : ℕ} (hk : k ≤ L) :
    (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (k * S) ≤
      ∫ θ, (Matrix.trace (pauliTensor (zLocalIdx N S) *
        (prefixUnitary C hSN k θ * ρ * (prefixUnitary C hSN k θ)ᴴ))).re ^ 2
        ∂uniformAnglePi (ParamIdx L S extraDim) := by
  induction k with
  | zero =>
    simp [integral_const]
  | succ m ih =>
    have hm : m < L := Nat.lt_of_succ_le hk
    have hp_meas := measurable_prefixUnitary_entry C hSN hW m
    have hΔ_meas : ∀ y x, Measurable (fun θ ↦
        (prefixUnitary C hSN m θ * ρ * (prefixUnitary C hSN m θ)ᴴ) y x) :=
      measurable_matrix_conj_entry (U := prefixUnitary C hSN m) (Δ := fun _ ↦ ρ)
        hp_meas (fun _ _ ↦ measurable_const)
    let Cρ : ℝ := ∑ a : Fin N → Bool, ∑ b : Fin N → Bool, ‖ρ a b‖
    have hCρ : 0 ≤ Cρ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hρ_bd : ∀ a b, ‖ρ a b‖ ≤ Cρ := fun a b ↦
      (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ a))
    have hΔ_bd : ∀ θ y x,
        ‖(prefixUnitary C hSN m θ * ρ * (prefixUnitary C hSN m θ)ᴴ) y x‖ ≤
          (Fintype.card (Fin N → Bool) : ℝ) ^ 2 * Cρ :=
      fun θ y x ↦ norm_conj_entry_le (prefixUnitary_mem_unitaryGroup C hSN m θ) hCρ hρ_bd y x
    have hblk := expectation_block_sq_ge C hSN (isSLocalPauliIdx_zLocalIdx N S) (⟨m, hm⟩ : Fin L)
      (fun θ ↦ isHermitian_mul_mul_conjTranspose hρ _) hΔ_meas (by positivity) hΔ_bd
      (fun n j θ t ↦ by rw [prefixUnitary_update_of_ge C hSN (le_refl m) n j θ t])
    have hrew : ∀ θ,
        prefixUnitary C hSN (m + 1) θ * ρ * (prefixUnitary C hSN (m + 1) θ)ᴴ =
        blockUnitary C hSN ⟨m, hm⟩ θ *
          (prefixUnitary C hSN m θ * ρ * (prefixUnitary C hSN m θ)ᴴ) *
          (blockUnitary C hSN ⟨m, hm⟩ θ)ᴴ := by
      intro θ
      rw [prefixUnitary_succ_of_lt C hSN hm, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hrew]
    have hpow : (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 /
        (8 : ℝ) ^ ((m + 1) * S) =
        (1 / (8 : ℝ) ^ S) *
          ((Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (m * S)) := by
      rw [add_mul, one_mul, pow_add]
      ring
    rw [hpow]
    exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) (by positivity)).trans hblk

/-- **Theorem 1 (general Hermitian form)** (`tqnn_appendix_lemma_cost`, `main.tex:210-217`):
for `L ≥ 1`, `S ≤ N`, an `S`-local Pauli observable `σ_i`, measurable parameterized tail
unitaries `W'_ℓ`, and any Hermitian input `ρ`,
`𝔼_θ [f(θ)²] ≥ (Re Tr[σ_{3|i} ρ])² / 8^{L S}`. -/
theorem theorem_cost_sq_lower_bound_of_isHermitian {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (hL : 1 ≤ L)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : ρ.IsHermitian) :
    (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S) ≤
      ∫ θ, (cost C hSN idx ρ θ) ^ 2 ∂uniformAnglePi (ParamIdx L S extraDim) := by
  have hm : L - 1 < L := by omega
  have hL_eq : L = (L - 1) + 1 := by omega
  have hp_meas := measurable_prefixUnitary_entry C hSN hW (L - 1)
  have hΔ_meas : ∀ y x, Measurable (fun θ ↦
      (prefixUnitary C hSN (L - 1) θ * ρ * (prefixUnitary C hSN (L - 1) θ)ᴴ) y x) :=
    measurable_matrix_conj_entry (U := prefixUnitary C hSN (L - 1)) (Δ := fun _ ↦ ρ)
      hp_meas (fun _ _ ↦ measurable_const)
  let Cρ : ℝ := ∑ a : Fin N → Bool, ∑ b : Fin N → Bool, ‖ρ a b‖
  have hCρ : 0 ≤ Cρ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hρ_bd : ∀ a b, ‖ρ a b‖ ≤ Cρ := fun a b ↦
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ a))
  have hΔ_bd : ∀ θ y x,
      ‖(prefixUnitary C hSN (L - 1) θ * ρ * (prefixUnitary C hSN (L - 1) θ)ᴴ) y x‖ ≤
        (Fintype.card (Fin N → Bool) : ℝ) ^ 2 * Cρ :=
    fun θ y x ↦ norm_conj_entry_le (prefixUnitary_mem_unitaryGroup C hSN (L - 1) θ) hCρ hρ_bd y x
  have hblk := expectation_block_sq_ge C hSN hidx (⟨L - 1, hm⟩ : Fin L)
    (fun θ ↦ isHermitian_mul_mul_conjTranspose hρ _) hΔ_meas (by positivity) hΔ_bd
    (fun n j θ t ↦ by rw [prefixUnitary_update_of_ge C hSN (le_refl (L - 1)) n j θ t])
  have hrew : ∀ θ,
      cost C hSN idx ρ θ =
        (Matrix.trace (pauliTensor idx *
          (blockUnitary C hSN ⟨L - 1, hm⟩ θ *
            (prefixUnitary C hSN (L - 1) θ * ρ * (prefixUnitary C hSN (L - 1) θ)ᴴ) *
            (blockUnitary C hSN ⟨L - 1, hm⟩ θ)ᴴ))).re := by
    intro θ
    unfold cost circuitUnitary
    have hsplit : prefixUnitary C hSN L θ =
        blockUnitary C hSN ⟨L - 1, hm⟩ θ * prefixUnitary C hSN (L - 1) θ :=
      (congrArg (fun k ↦ prefixUnitary C hSN k θ) hL_eq).trans
        (prefixUnitary_succ_of_lt C hSN hm θ)
    rw [hsplit, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hrew]
  have hpref := expectation_prefix_zLocal_sq_ge C hSN hW hρ (k := L - 1) (by omega)
  have hpow : (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S) =
      (1 / (8 : ℝ) ^ S) *
        ((Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ ((L - 1) * S)) := by
    conv_lhs => rw [hL_eq, add_mul, one_mul, pow_add]
    ring
  rw [hpow]
  exact (mul_le_mul_of_nonneg_left hpref (by positivity)).trans hblk

/-- **Theorem 1** (`tqnn_appendix_lemma_cost`, `main.tex:210-217`, Eq.
`tqnn_appendix_lemma_cost_equation`): for an `N`-qubit `L`-block (`L ≥ 1`) CL-QNN `V(θ)`, an
`S`-local Pauli observable `σ_i` (`S ≤ N`), measurable parameterized tail unitaries `W'_ℓ`,
and an input density matrix `ρ_in`,
`𝔼_θ [f(θ)²] ≥ (Tr[σ_{3|i} ρ_in])² / 8^{L S}`. -/
theorem theorem_cost_sq_lower_bound {N S L : ℕ} {extraDim : Fin L → ℕ}
    (C : ControlledLayerCircuit N S L extraDim) (hSN : S ≤ N) (hL : 1 ≤ L)
    (hW : ∀ ℓ y x, Measurable (fun t : Fin (extraDim ℓ) → ℝ ↦
      (C.tailUnitary ℓ t : Matrix (Fin (N - S) → Bool) (Fin (N - S) → Bool) ℂ) y x))
    {idx : Fin N → Fin 4} (hidx : IsSLocalPauliIdx S idx)
    {ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    (Matrix.trace (pauliTensor (zLocalIdx N S) * ρ)).re ^ 2 / (8 : ℝ) ^ (L * S) ≤
      ∫ θ, (cost C hSN idx ρ θ) ^ 2 ∂uniformAnglePi (ParamIdx L S extraDim) :=
  theorem_cost_sq_lower_bound_of_isHermitian C hSN hL hW hidx hρ.posSemidef.isHermitian

/-! ### Computational-basis input state `(|0⟩⟨0|)^{⊗ N}` (`main.tex:227`) -/

/-- The `N`-qubit computational-basis zero state `(|0⟩⟨0|)^{⊗ N}`. -/
noncomputable def zeroState (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ : Fin N ↦ false))

/-- `(|0⟩⟨0|)^{⊗ N}` is a valid density matrix. -/
theorem isDensityMatrix_zeroState (N : ℕ) : IsDensityMatrix (zeroState N) :=
  Cslib.Quantum.isDensityMatrix_pureState (Cslib.Quantum.norm_ket _)

/-- Remark (`main.tex:227`): `Tr[σ_{3|i} (|0⟩⟨0|)^{⊗ N}] = 1`, independently of `N` and `S`. -/
theorem trace_zLocalPauli_zeroState_eq_one (N S : ℕ) :
    (Matrix.trace (pauliTensor (zLocalIdx N S) * zeroState N)).re = 1 := by
  rw [pauliTensor_zLocalIdx_eq_diagonal]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, zeroState,
    Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply]
  have hsum : (∑ i : Fin N → Bool, ∑ j : Fin N → Bool,
      (if i = j then ∏ q : Fin N, if q.1 < S ∧ i q = true then (-1 : ℂ) else 1 else 0) *
      ((if j = fun _ ↦ false then (1 : ℂ) else 0) *
        star (if i = fun _ ↦ false then (1 : ℂ) else 0))) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin N ↦ false)]
    · rw [Finset.sum_eq_single (fun _ : Fin N ↦ false)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp

end Papers.arxiv_2112_15002
