module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05024.Embeddings
public import Papers.arxiv_2108_05024.ErrataCounterexample
public import Papers.arxiv_2108_05024.ImmersiveGS
public import Papers.arxiv_2108_05024.RandomMatrices

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Linear Reservoir Embeddings (Theorems 4.1 and 4.3) and Non-Vacuity

This module completes the main results of Section 4 of Grigoryeva–Hart–Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`):

* **Theorem 4.1** (`the immersions are embeddings`, `RC21.tex:582-585`):
  `theorem_immersions_are_embeddings` and `theorem_immersions_are_embeddings_of_lamMax_nMin`
  combine Theorem 3.1 (`ImmersiveGS.isOpen_and_dense_setOf_isImmersion_linearGS`) with
  `Embeddings.isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion` to show that under
  the hypotheses of Theorem 3.1 together with `N > \max(2q, \ell)`, the set of observations
  `\omega \in C^2(M, \mathbb{R})` yielding a smooth-embedding generalized synchronization is open
  and dense in `C^2(M, \mathbb{R})`.
* **Theorem 4.3** (`Linear reservoir embeddings`, `RC21.tex:848-853`):
  `theorem_linear_reservoir_embeddings` combines Proposition 4.2 (`RandomMatrices`), repaired
  Proposition 2.3(ii)–(iii) (`HigherOrderGS`), and Theorem 4.1 to prove that for independent
  regular real random `(A_bar, C_bar)` with `N > \max(2q, \ell)`, almost surely there exists a
  positive rescaling `A = \alpha A_bar`, `C = C_bar` whose linear generalized synchronization
  operator `\Theta_{(\phi, F)} : C^2(M, \mathbb{R}) \to C^2(M, \mathbb{R}^N)` is continuous and
  produces a `C^2` smooth embedding for an open dense set of scalar observations `\omega`, together
  with continuous readout learnability (`theorem_linear_reservoir_embeddings_readout`).
* **Joint Non-Vacuity Witness**: `exists_joint_nonvacuity_witness_linear_reservoir_embeddings`
  constructs a nonlinear North–South `C^2` diffeomorphism on the compact 1-manifold
  `AddCircle (1 : \mathbb{R})` with flat Riemannian metric, exactly two hyperbolic fixed points,
  and an independent atomless random `(3 \times 3)` reservoir system, jointly inhabiting every
  hypothesis of Theorems 3.1, 4.1, and 4.3.

## Main declarations

* `theorem_immersions_are_embeddings`
* `theorem_immersions_are_embeddings_of_lamMax_nMin`
* `theorem_linear_reservoir_embeddings`
* `theorem_linear_reservoir_embeddings_readout`
* `exists_joint_nonvacuity_witness_linear_reservoir_embeddings`

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 4.1 (`RC21.tex:582-585`, Theorem 4.1 `the immersions are embeddings`):
    `theorem_immersions_are_embeddings`, `theorem_immersions_are_embeddings_of_lamMax_nMin`.
  - Section 4.2 (`RC21.tex:848-853`, Theorem 4.3 `Linear reservoir embeddings`):
    `theorem_linear_reservoir_embeddings`, `theorem_linear_reservoir_embeddings_readout`.
-/

namespace Papers.arxiv_2108_05024

public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle Manifold TauCeti.ManifoldWeakWhitney

/-! ### 1. Theorem 4.1 (`the immersions are embeddings`, `RC21.tex:582-585`) -/

section Theorem41Assembly

/-- **Theorem 4.1 (`the immersions are embeddings`, `RC21.tex:582-585`).**
Under the full hypotheses of Theorem 3.1 together with `N > \max(2q, \ell)`, where `\ell > 0`
is a common period of the finitely many periodic points of `\phi`, the set of observations
`\omega \in C^2(M, \mathbb{R})` for which `\Theta \omega` is a `C^2` smooth embedding is open
and dense in `C^2(M, \mathbb{R})`. -/
theorem theorem_immersions_are_embeddings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_per : ∀ m ∈ periodicPoints φ, (φ.symm^[ℓ]) m = m)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E < N) (hℓN : ℓ < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (hper_cond : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        (∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j) ∧
        (∀ j, spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
            ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
              ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ)))))) :
    IsOpen {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} ∧
      Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} := by
  have himm_dense := (isOpen_and_dense_setOf_isImmersion_linearGS φ hper_fin h2qN.le A C hρ
    hreach Θ hΘ_apply hΘ_cont hper_cond).2
  exact isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion φ
    (periodicPoints_eq_periodicPts φ ▸ hper_fin) hℓ_pos
    (periodicPoints_eq_periodicPts φ ▸ hℓ_per) h2qN hℓN A C hρ hreach Θ hΘ_apply hΘ_cont
    himm_dense

/-- **Theorem 4.1 (`RC21.tex:582-585`, `\lambda_{\max}` / `n_{\min}` formulation).**
Accepts the literal maximal eigenvalue `\lambda_{\max}` and minimal period `n_{\min}` hypothesis
`\rho(\lambda_{\max} A^{n_{\min}}) < 1` from `RC21.tex:310`. -/
theorem theorem_immersions_are_embeddings_of_lamMax_nMin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_per : ∀ m ∈ periodicPoints φ, (φ.symm^[ℓ]) m = m)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E < N) (hℓN : ℓ < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (lam_max : ℂ) (n_min : ℕ)
    (hρ_max : spectralRadius ℂ (lam_max • (A.map Complex.ofRealHom) ^ n_min) < 1)
    (hn_min : ∀ m ∈ periodicPoints φ, ∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n_min ≤ n')
    (hper_cond : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        (∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j) ∧
        (∀ j, ‖lam j‖ ≤ ‖lam_max‖) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
            ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
              ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ)))))) :
    IsOpen {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} ∧
      Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} := by
  have himm_dense := (isOpen_and_dense_setOf_isImmersion_of_lamMax_nMin φ hper_fin h2qN.le A C hρ
    hreach Θ hΘ_apply hΘ_cont lam_max n_min hρ_max hn_min hper_cond).2
  exact isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion φ
    (periodicPoints_eq_periodicPts φ ▸ hper_fin) hℓ_pos
    (periodicPoints_eq_periodicPts φ ▸ hℓ_per) h2qN hℓN A C hρ hreach Θ hΘ_apply hΘ_cont
    himm_dense

end Theorem41Assembly

/-! ### 2. Theorem 4.3 (`Linear reservoir embeddings`, `RC21.tex:848-853`) -/

section Theorem43Main

/-- **Theorem 4.3 (`Linear reservoir embeddings`, `RC21.tex:848-853`).**
Let `\phi \in \mathrm{Diff}^2(M)` on a compact boundaryless Hausdorff `q`-dimensional manifold `M`
endowed with a Riemannian metric `g`, having finitely many periodic points with common period
`\ell > 0` such that at each periodic point `m` of minimal period `n`, `T_m \phi^{-n}` has `q`
distinct eigenvalues with a basis of complexified eigenvectors. Let `N > \max(2q, \ell)` and
suppose `(A_bar, C_bar)` has independent regular (atomless) real-valued entries. Then almost
surely there exists a positive rescaling `\alpha > 0` such that for `A = \alpha A_bar` and
`C = C_bar`:
1. `\rho(A) < 1` and `\|A\| \|T\phi^{-1}\|_\infty^2 < 1` (so the linear GS operator
   `\Theta_{(\phi, F)} : C^2(M, \mathbb{R}) \to C^2(M, \mathbb{R}^N)` is well-defined and
   continuous);
2. the set of scalar observations `\omega \in C^2(M, \mathbb{R})` for which the generalized
   synchronization `linearGS A C \phi \omega` is a `C^2` smooth embedding is open and dense in
   `C^2(M, \mathbb{R})`. -/
theorem theorem_linear_reservoir_embeddings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M] {r_g : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    (hper_eig : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        ∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_per : ∀ m ∈ periodicPoints φ, (φ.symm^[ℓ]) m = m)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E < N) (hℓN : ℓ < N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A_bar : Ω → Matrix (Fin N) (Fin N) ℝ} {C_bar : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A_bar C_bar) :
    ∀ᵐ ω_rand ∂μ, ∃ α : ℝ, 0 < α ∧
      let A := α • A_bar ω_rand
      let C := C_bar ω_rand
      spectralRadius ℂ (A.map Complex.ofRealHom) < 1 ∧
        ‖matrixCLM A‖ * (supTangentMapNorm g φ.symm) ^ 2 < 1 ∧
        IsOpen {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
          Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞)
            (linearGS A C φ ω)} ∧
        Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
          Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞)
            (linearGS A C φ ω)} := by
  classical
  have _ : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  let F_P : Finset M := hper_fin.toFinset
  have hchoice : ∀ s : F_P,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) s.1 = s.1)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I s.1)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) s.1 = s.1 → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        ∀ j, complexifyLinearMap (returnMFDeriv φ n s.1).toLinearMap (v j) = lam j • v j :=
    fun s ↦ hper_eig s.1 (hper_fin.mem_toFinset.mp s.2)
  choose n_s hn_s hper_s lam_s v_s hmin_s hlam_inj_s hv_li_s hv_eig_s using hchoice
  have hm_le : Module.finrank ℝ E ≤ N := by omega
  let L : ℝ := (supTangentMapNorm g φ.symm) ^ 2
  have hL_nonneg : 0 ≤ L := sq_nonneg _
  have hae := ae_exists_pos_rescaling_krylov_and_periodic_resolvent (ι := F_P)
    hm_le hL_nonneg hn_s hlam_inj_s hAC
  filter_upwards [hae] with ω_rand ⟨α, hα_pos, hρ, hL_bd, hreach, hs_cond⟩
  let A : Matrix (Fin N) (Fin N) ℝ := α • A_bar ω_rand
  let C : EuclideanSpace ℝ (Fin N) := C_bar ω_rand
  have hcontract : ‖matrixCLM A ^ 1‖ * (supTangentMapNorm g (φ.symm^[1])) ^ 2 < 1 := by
    simpa only [pow_one, Function.iterate_one, L] using hL_bd
  let Θ := linearGSOperator (r := 2) (by norm_num) g φ A C hρ 1 Nat.one_pos hcontract
  have hΘ_cont : Continuous Θ :=
    continuous_linearGSOperator (r := 2) (by norm_num) g φ A C hρ 1 Nat.one_pos hcontract
  have hper_full : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        (∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j) ∧
        (∀ j, spectralRadius ℂ (lam j • (A.map Complex.ofRealHom) ^ n) < 1) ∧
        LinearIndependent ℂ (fun j : Fin (Module.finrank ℝ E) ↦
          (1 - lam j • (A.map Complex.ofRealHom) ^ n)⁻¹.mulVec
            ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
              ((1 - (A.map Complex.ofRealHom) ^ n).mulVec (fun i ↦ (C i : ℂ))))) := by
    intro m hm
    let s : F_P := ⟨m, hper_fin.mem_toFinset.mpr hm⟩
    exact ⟨n_s s, hn_s s, hper_s s, lam_s s, v_s s, hmin_s s, hlam_inj_s s, hv_li_s s,
      hv_eig_s s, (hs_cond s).1, (hs_cond s).2⟩
  obtain ⟨hopen, hdense⟩ := theorem_immersions_are_embeddings φ hper_fin hℓ_pos hℓ_per h2qN hℓN
    A C hρ hreach Θ (linearGSOperator_apply _ g φ A C hρ 1 Nat.one_pos hcontract) hΘ_cont
    hper_full
  have hset_eq : {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} =
      {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞)
          (linearGS A C φ ω)} := by
    ext ω
    rfl
  rw [hset_eq] at hopen hdense
  exact ⟨α, hα_pos, hρ, hL_bd, hopen, hdense⟩

/-- **Readout learnability corollary of Theorem 4.3 (`RC21.tex:149, 848-853`).**
Almost surely there exist a positive rescaling `\alpha > 0` and an open dense set `U_{\mathrm{emb}}`
of `C^2` scalar observations `\omega` such that for every `\omega \in U_{\mathrm{emb}}`,
`linearGS A C \phi \omega` is a `C^2` smooth embedding and there exists a continuous readout
`h : Set.range (linearGS A C \phi \omega) \to \mathbb{R}` recovering `\omega(\phi^{t+1}(m))` along
every orbit, and moreover every bounded drive-response solution `x` starting at `m` satisfies
`x t ∈ Set.range (linearGS A C φ ω)` and `h ⟨x t, hx⟩ = ω ((φ.toEquiv ^ (t + 1)) m)`. -/
theorem theorem_linear_reservoir_embeddings_readout
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M] {r_g : WithTop ℕ∞}
    (g : Bundle.ContMDiffRiemannianMetric I r_g E (fun x : M ↦ TangentSpace I x))
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (periodicPoints φ).Finite)
    (hper_eig : ∀ m ∈ periodicPoints φ,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (φ.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ E) → ℂ)
        (v : Fin (Module.finrank ℝ E) → TauCeti.Complexification (TangentSpace I m)),
        (∀ n' : ℕ, 0 < n' → (φ.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        ∀ j, complexifyLinearMap (returnMFDeriv φ n m).toLinearMap (v j) = lam j • v j)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_per : ∀ m ∈ periodicPoints φ, (φ.symm^[ℓ]) m = m)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E < N) (hℓN : ℓ < N)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A_bar : Ω → Matrix (Fin N) (Fin N) ℝ} {C_bar : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A_bar C_bar) :
    ∀ᵐ ω_rand ∂μ, ∃ (α : ℝ) (U_emb : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯),
      0 < α ∧ IsOpen U_emb ∧ Dense U_emb ∧
      let A := α • A_bar ω_rand
      let C := C_bar ω_rand
      ∀ ω ∈ U_emb,
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞)
          (linearGS A C φ ω) ∧
        ∃ h : Set.range (linearGS A C φ ω) → ℝ, Continuous h ∧
          (∀ m : M, IsDriveResponseSol (linearStateMap A C) φ ω m
            (fun t : ℤ ↦ linearGS A C φ ω ((φ.toEquiv ^ t) m))) ∧
          (∀ (m : M) (t : ℤ),
            h ⟨linearGS A C φ ω ((φ.toEquiv ^ t) m), ⟨(φ.toEquiv ^ t) m, rfl⟩⟩ =
              ω ((φ.toEquiv ^ (t + 1)) m)) ∧
          (∀ (m : M) (x : ℤ → EuclideanSpace ℝ (Fin N)),
            BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) →
            IsDriveResponseSol (linearStateMap A C) φ ω m x →
            ∀ t : ℤ, ∃ hx : x t ∈ Set.range (linearGS A C φ ω),
              h ⟨x t, hx⟩ = ω ((φ.toEquiv ^ (t + 1)) m)) := by
  have hae := theorem_linear_reservoir_embeddings g φ hper_fin hper_eig hℓ_pos hℓ_per h2qN hℓN hAC
  filter_upwards [hae] with ω_rand ⟨α, hα_pos, hρ, _, hopen, hdense⟩
  let A := α • A_bar ω_rand
  let C := C_bar ω_rand
  refine ⟨α, {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞)
      (linearGS A C φ ω)}, hα_pos, hopen, hdense, fun ω hω_emb ↦ ⟨hω_emb, ?_⟩⟩
  have hω_bdd : BddAbove (Set.range fun y : M ↦ ‖ω y‖) :=
    (isCompact_range ω.contMDiff.continuous.norm).bddAbove
  have hf_gs : IsGeneralizedSynchronization (linearStateMap A C) φ ω (linearGS A C φ ω) :=
    (linearGS_continuous_of_spectralRadius_lt_one φ A C ω ω.contMDiff.continuous hω_bdd hρ).2.2.1
  exact exists_readout_conjugacy_of_isSmoothEmbedding ω.contMDiff.continuous hf_gs hω_emb

end Theorem43Main

/-! ### 3. Joint Non-Vacuity Witness on `AddCircle (1 : \mathbb{R})` -/

section NonVacuityWitness

local instance instFactPosOneWitness : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private noncomputable def nsLift (t : ℝ) : ℝ :=
  t + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * t)

private theorem hasDerivAt_nsLift (t : ℝ) :
    HasDerivAt nsLift (1 + (1 / 2) * Real.cos (2 * Real.pi * t)) t := by
  refine ((hasDerivAt_id' t).add
    ((((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin).const_mul (1 / (4 * Real.pi)))).congr_deriv
    ?_
  have hpi := Real.pi_ne_zero
  field_simp
  ring

private theorem nsLift_deriv_ge_half (t : ℝ) :
    (1 / 2 : ℝ) ≤ 1 + (1 / 2) * Real.cos (2 * Real.pi * t) := by
  linarith [Real.neg_one_le_cos (2 * Real.pi * t)]

private theorem nsLift_add_one (t : ℝ) : nsLift (t + 1) = nsLift t + 1 := by
  dsimp only [nsLift]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.sin_add_two_pi]
  ring

private theorem nsLift_strictMono : StrictMono nsLift :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_nsLift t).deriv]
    linarith [nsLift_deriv_ge_half t]

private theorem nsLift_surjective : Function.Surjective nsLift := fun y ↦ by
  have hcont : Continuous nsLift :=
    continuous_id.add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  set c : ℝ := 1 / (4 * Real.pi)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hbd : ∀ t : ℝ, |nsLift t - t| ≤ c := fun t ↦ by
    have h1 : |c * Real.sin (2 * Real.pi * t)| ≤ c := by
      rw [abs_mul, abs_of_pos hc_pos]
      exact mul_le_of_le_one_right hc_pos.le (Real.abs_sin_le_one _)
    simpa only [nsLift, c, add_sub_cancel_left] using h1
  have hle : nsLift (y - c) ≤ y := by
    have := (abs_le.mp (hbd (y - c))).2
    linarith
  have hge : y ≤ nsLift (y + c) := by
    have := (abs_le.mp (hbd (y + c))).1
    linarith
  obtain ⟨x, _, hx⟩ :=
    intermediate_value_Icc (by linarith : y - c ≤ y + c) hcont.continuousOn ⟨hle, hge⟩
  exact ⟨x, hx⟩

private noncomputable def nsLiftEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective nsLift ⟨nsLift_strictMono.injective, nsLift_surjective⟩

private theorem contDiff_nsLift : ContDiff ℝ (2 : WithTop ℕ∞) nsLift :=
  contDiff_id.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private theorem contDiff_nsLiftInv : ContDiff ℝ (2 : WithTop ℕ∞) nsLiftEquiv.symm := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  set x := nsLiftEquiv.symm y
  set d : ℝ := 1 + (1 / 2) * Real.cos (2 * Real.pi * x)
  have hne : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (nsLift_deriv_ge_half x))
  have hf' : HasFDerivAt nsLift (d • ContinuousLinearMap.id ℝ ℝ) x := by
    have h1 := (hasDerivAt_nsLift x).hasFDerivAt
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ d =
        d • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [mul_comm]
    rwa [hclm] at h1
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
    (d • ContinuousLinearMap.id ℝ ℝ)
    (d⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ hne])
    (fun z ↦ by simp [← mul_assoc, mul_inv_cancel₀ hne])
  have hf'_coe : HasFDerivAt nsLift (f' : ℝ →L[ℝ] ℝ) x := hf'
  have hcd : ContDiffAt ℝ (2 : WithTop ℕ∞) nsLift x := contDiff_nsLift.contDiffAt
  have h2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hfx : nsLift x = y := nsLiftEquiv.apply_symm_apply y
  have hloc : ContDiffAt ℝ (2 : WithTop ℕ∞) (hcd.localInverse hf'_coe h2) y := by
    rw [← hfx]
    exact hcd.to_localInverse hf'_coe h2
  have hfg : nsLiftEquiv.symm =ᶠ[𝓝 y] (hcd.localInverse hf'_coe h2) := by
    have hstrict := hcd.hasStrictFDerivAt hf'_coe h2
    have hright : ∀ᶠ z in 𝓝 y, nsLift (hcd.localInverse hf'_coe h2 z) = z := by
      rw [← hfx]
      exact hstrict.eventually_right_inverse
    filter_upwards [hright] with z hz
    exact nsLift_strictMono.injective ((nsLiftEquiv.apply_symm_apply z).trans hz.symm)
  exact hloc.congr_of_eventuallyEq hfg

private theorem nsLift_add_int (t : ℝ) (k : ℤ) : nsLift (t + k) = nsLift t + k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, nsLift_add_one, ih, add_assoc]
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := nsLift_add_one (t - (n : ℝ) - 1)
    have h2 : t - (n : ℝ) - 1 + 1 = t - (n : ℝ) := by ring
    rw [h2] at h1
    have harg : t + (-(n : ℝ) - 1) = t - (n : ℝ) - 1 := by ring
    have ih' : nsLift (t - (n : ℝ)) = nsLift t - (n : ℝ) := by
      simpa [sub_eq_add_neg] using ih
    rw [harg]
    linarith

private theorem nsLiftInv_add_int (t : ℝ) (k : ℤ) :
    nsLiftEquiv.symm (t + k) = nsLiftEquiv.symm t + k := by
  apply nsLift_strictMono.injective
  rw [nsLift_add_int]
  change nsLiftEquiv (nsLiftEquiv.symm (t + k)) = nsLiftEquiv (nsLiftEquiv.symm t) + k
  rw [nsLiftEquiv.apply_symm_apply, nsLiftEquiv.apply_symm_apply]

private theorem nsLift_iterate_mem_Ioo_zero_half {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ∀ n : ℕ, 0 < n → t < (nsLift^[n]) t ∧ (nsLift^[n]) t < 1 / 2 := by
  have hstep : ∀ u : ℝ, 0 < u → u < 1 / 2 → u < nsLift u ∧ nsLift u < 1 / 2 := by
    intro u hu0 hu1
    have hsin : 0 < Real.sin (2 * Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    refine ⟨?_, ?_⟩
    · dsimp only [nsLift]
      have : 0 < (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * u) := by positivity
      linarith
    · have hhalf : nsLift (1 / 2) = 1 / 2 := by
        dsimp only [nsLift]
        have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [this, Real.sin_pi, mul_zero, add_zero]
      rw [← hhalf]
      exact nsLift_strictMono hu1
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hstep t ht0 ht1
    · obtain ⟨h1, h2⟩ := ih hm
      obtain ⟨h3, h4⟩ := hstep ((nsLift^[m]) t) (ht0.trans h1) h2
      rw [Function.iterate_succ_apply']
      exact ⟨h1.trans h3, h4⟩

private theorem nsLift_iterate_mem_Ioo_half_one {t : ℝ} (ht0 : 1 / 2 < t) (ht1 : t < 1) :
    ∀ n : ℕ, 0 < n → 1 / 2 < (nsLift^[n]) t ∧ (nsLift^[n]) t < t := by
  have hstep : ∀ u : ℝ, 1 / 2 < u → u < 1 → 1 / 2 < nsLift u ∧ nsLift u < u := by
    intro u hu0 hu1
    have hsin : Real.sin (2 * Real.pi * u) < 0 := by
      have harg : 2 * Real.pi * u = (2 * Real.pi * u - Real.pi) + Real.pi := by ring
      rw [harg, Real.sin_add_pi]
      have hpos : 0 < Real.sin (2 * Real.pi * u - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
    refine ⟨?_, ?_⟩
    · have hhalf : nsLift (1 / 2) = 1 / 2 := by
        dsimp only [nsLift]
        have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [this, Real.sin_pi, mul_zero, add_zero]
      rw [← hhalf]
      exact nsLift_strictMono hu0
    · dsimp only [nsLift]
      have hpi : 0 < 1 / (4 * Real.pi) := by positivity
      nlinarith
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hstep t ht0 ht1
    · obtain ⟨h1, h2⟩ := ih hm
      obtain ⟨h3, h4⟩ := hstep ((nsLift^[m]) t) h1 (h2.trans ht1)
      rw [Function.iterate_succ_apply']
      exact ⟨h3, h4.trans h2⟩

private noncomputable def nsDiffeo :
    AddCircle (1 : ℝ) ≃ₘ^(2 : WithTop ℕ∞)⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (1 : ℝ) :=
  let fwd : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    Quotient.lift (fun t : ℝ ↦ (nsLiftEquiv.symm t : AddCircle (1 : ℝ))) fun a b hab ↦ by
      have hab' : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := Quotient.sound hab
      rw [QuotientAddGroup.eq] at hab'
      obtain ⟨k, hk⟩ := hab'
      have hba : b = a + (k : ℤ) := by
        have hk' : (-a) + b = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
        linarith
      rw [hba, nsLiftInv_add_int]
      exact QuotientAddGroup.eq.mpr ⟨k, by simp [zsmul_eq_mul]⟩
  let bwd : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    Quotient.lift (fun t : ℝ ↦ (nsLift t : AddCircle (1 : ℝ))) fun a b hab ↦ by
      have hab' : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := Quotient.sound hab
      rw [QuotientAddGroup.eq] at hab'
      obtain ⟨k, hk⟩ := hab'
      have hba : b = a + (k : ℤ) := by
        have hk' : (-a) + b = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
        linarith
      rw [hba, nsLift_add_int]
      exact QuotientAddGroup.eq.mpr ⟨k, by simp [zsmul_eq_mul]⟩
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) (nsLiftEquiv.apply_symm_apply t)
    right_inv := fun x ↦ by
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) (nsLiftEquiv.symm_apply_apply t)
    contMDiff_toFun := by
      have hloc := AddCircle.isLocalDiffeomorph_coe (1 : ℝ) (2 : WithTop ℕ∞)
      refine (hloc.contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl).mp ?_
      change ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (((↑) : ℝ → AddCircle (1 : ℝ)) ∘ nsLiftEquiv.symm)
      exact hloc.contMDiff.comp contDiff_nsLiftInv.contMDiff
    contMDiff_invFun := by
      have hloc := AddCircle.isLocalDiffeomorph_coe (1 : ℝ) (2 : WithTop ℕ∞)
      refine (hloc.contMDiff_comp_iff QuotientAddGroup.mk_surjective le_rfl).mp ?_
      change ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (((↑) : ℝ → AddCircle (1 : ℝ)) ∘ nsLift)
      exact hloc.contMDiff.comp contDiff_nsLift.contMDiff }

private theorem nsDiffeo_symm_coe (t : ℝ) :
    nsDiffeo.symm (t : AddCircle (1 : ℝ)) = (nsLift t : AddCircle (1 : ℝ)) := rfl

private theorem nsDiffeo_symm_iterate_coe (n : ℕ) (t : ℝ) :
    (nsDiffeo.symm^[n]) (t : AddCircle (1 : ℝ)) = ((nsLift^[n]) t : AddCircle (1 : ℝ)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nsDiffeo_symm_coe]

private theorem periodicPoints_nsDiffeo_eq :
    periodicPoints nsDiffeo = {(0 : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} := by
  ext x
  simp only [mem_periodicPoints_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, hper⟩
    obtain ⟨t, ht0, ht1, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (t : AddCircle (1 : ℝ)) = x := by
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      refine ⟨Int.fract s, Int.fract_nonneg s, Int.fract_lt_one s, ?_⟩
      exact QuotientAddGroup.eq.mpr ⟨⌊s⌋, by dsimp only; rw [Int.fract, zsmul_eq_mul]; ring⟩
    rw [nsDiffeo_symm_iterate_coe] at hper
    by_cases h0 : t = 0
    · left; rw [h0]; rfl
    · by_cases hhalf : t = 1 / 2
      · right; rw [hhalf]
      · exfalso
        rcases lt_or_gt_of_ne hhalf with hlt | hgt
        · obtain ⟨h1, h2⟩ := nsLift_iterate_mem_Ioo_zero_half (lt_of_le_of_ne ht0 (Ne.symm h0))
            hlt n hn
          rw [QuotientAddGroup.eq] at hper
          obtain ⟨k, hk⟩ := hper
          have hk' : -(nsLift^[n]) t + t = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
          have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
          have hk_lt : (k : ℝ) < 0 := by linarith
          have hk_int1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
          have hk_int2 : k < (0 : ℤ) := by exact_mod_cast hk_lt
          omega
        · obtain ⟨h1, h2⟩ := nsLift_iterate_mem_Ioo_half_one hgt ht1 n hn
          rw [QuotientAddGroup.eq] at hper
          obtain ⟨k, hk⟩ := hper
          have hk' : -(nsLift^[n]) t + t = (k : ℝ) := by simpa [zsmul_eq_mul] using hk.symm
          have hk_gt : (0 : ℝ) < (k : ℝ) := by linarith
          have hk_lt : (k : ℝ) < 1 := by linarith
          have hk_int1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
          have hk_int2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
          omega
  · rintro (rfl | rfl)
    · refine ⟨1, Nat.one_pos, ?_⟩
      change nsDiffeo.symm ((0 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
      rw [nsDiffeo_symm_coe]
      simp [nsLift]
    · refine ⟨1, Nat.one_pos, ?_⟩
      rw [Function.iterate_one, nsDiffeo_symm_coe]
      have : nsLift (1 / 2) = 1 / 2 := by
        dsimp only [nsLift]
        have h2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [h2, Real.sin_pi, mul_zero, add_zero]
      rw [this]

/-- **Joint Non-Vacuity Witness for Theorems 3.1, 4.1, and 4.3.**
On the compact boundaryless 1-manifold `AddCircle (1 : \mathbb{R})` with flat Riemannian metric,
there exists a nonlinear North–South `C^2` diffeomorphism `\phi` having exactly two fixed points
(`0` and `1/2`, so common period `\ell = 1`), dimension `q = 1`, reservoir dimension
`N = 3 > \max(2q, \ell)`, and an independent atomless random reservoir `(A_bar, C_bar)`, jointly
satisfying all hypotheses of `theorem_linear_reservoir_embeddings` (and hence yielding an
almost-sure positive rescaling with an open dense set of `C^2` embedding observations). -/
theorem exists_joint_nonvacuity_witness_linear_reservoir_embeddings :
    ∃ (φ : AddCircle (1 : ℝ) ≃ₘ^(2 : WithTop ℕ∞)⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (1 : ℝ))
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A_bar : Ω → Matrix (Fin 3) (Fin 3) ℝ) (C_bar : Ω → EuclideanSpace ℝ (Fin 3)),
      IndependentAtomlessMatrixAndMask μ A_bar C_bar ∧
      (periodicPoints φ).Finite ∧
      (periodicPoints φ).Nonempty ∧
      ∀ᵐ ω_rand ∂μ, ∃ α : ℝ, 0 < α ∧
        let A := α • A_bar ω_rand
        let C := C_bar ω_rand
        spectralRadius ℂ (A.map Complex.ofRealHom) < 1 ∧
          ‖matrixCLM A‖ * (supTangentMapNorm (flatAddCircleMetric 1) φ.symm) ^ 2 < 1 ∧
          IsOpen {ω : C^(2 : WithTop ℕ∞)⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ), ℝ⟯ |
            Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (2 : WithTop ℕ∞)
              (linearGS A C φ ω)} ∧
          Dense {ω : C^(2 : WithTop ℕ∞)⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ), ℝ⟯ |
            Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (2 : WithTop ℕ∞)
              (linearGS A C φ ω)} := by
  obtain ⟨μ, A_bar, C_bar, hprob, hAC⟩ := exists_independentAtomlessMatrixAndMask 3
  have hper_fin : (periodicPoints nsDiffeo).Finite := by
    rw [periodicPoints_nsDiffeo_eq]
    exact (Set.finite_singleton _).insert _
  have hper_ne : (periodicPoints nsDiffeo).Nonempty := by
    rw [periodicPoints_nsDiffeo_eq]
    exact ⟨0, Set.mem_insert _ _⟩
  have hℓ_per : ∀ m ∈ periodicPoints nsDiffeo, (nsDiffeo.symm^[1]) m = m := by
    intro m hm
    rw [periodicPoints_nsDiffeo_eq] at hm
    rcases hm with rfl | rfl
    · change nsDiffeo.symm ((0 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
      rw [nsDiffeo_symm_coe]
      simp [nsLift]
    · rw [Function.iterate_one, nsDiffeo_symm_coe]
      have : nsLift (1 / 2) = 1 / 2 := by
        dsimp only [nsLift]
        have h2 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
        rw [h2, Real.sin_pi, mul_zero, add_zero]
      rw [this]
  have hsub : ∀ i j : Fin (Module.finrank ℝ ℝ), i = j := fun i j ↦
    Fin.ext (by have := Module.finrank_self ℝ; omega)
  have hper_eig : ∀ m ∈ periodicPoints nsDiffeo,
      ∃ (n : ℕ) (_ : 0 < n) (_ : (nsDiffeo.symm^[n]) m = m)
        (lam : Fin (Module.finrank ℝ ℝ) → ℂ)
        (v : Fin (Module.finrank ℝ ℝ) → TauCeti.Complexification (TangentSpace 𝓘(ℝ) m)),
        (∀ n' : ℕ, 0 < n' → (nsDiffeo.symm^[n']) m = m → n ≤ n') ∧
        Function.Injective lam ∧
        LinearIndependent ℂ v ∧
        ∀ j, complexifyLinearMap (returnMFDeriv nsDiffeo n m).toLinearMap (v j) = lam j • v j := by
    intro m hm
    let e_m : TangentSpace 𝓘(ℝ) m := (tangentSpaceCastModel 𝓘(ℝ) m).symm (1 : ℝ)
    let c_m : ℝ := tangentSpaceCastModel 𝓘(ℝ) m (returnMFDeriv nsDiffeo 1 m e_m)
    let v₀ : TauCeti.Complexification (TangentSpace 𝓘(ℝ) m) :=
      TauCeti.Complexification.ofReal e_m
    have he_ne : e_m ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = 0 := by
        have := congrArg (tangentSpaceCastModel 𝓘(ℝ) m) h0
        simp [e_m] at this
      exact one_ne_zero h1
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have hre : e_m = 0 := by simpa [v₀] using congrArg TauCeti.Complexification.re h0
      exact he_ne hre
    refine ⟨1, Nat.one_pos, hℓ_per m hm, fun _ ↦ (c_m : ℂ), fun _ ↦ v₀,
      fun _ hn' _ ↦ hn', fun i j _ ↦ hsub i j, ?_, fun j ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg j
      rw [Finset.sum_eq_single j (fun i _ hij ↦ absurd (hsub i j) hij)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv₀_ne
    · have hret_e : returnMFDeriv nsDiffeo 1 m e_m = c_m • e_m := by
        apply (tangentSpaceCastModel 𝓘(ℝ) m).injective
        simp [e_m, c_m]
      rw [complexifyLinearMap_ofReal]
      change TauCeti.Complexification.ofReal (returnMFDeriv nsDiffeo 1 m e_m) = _
      rw [hret_e]
      apply TauCeti.Complexification.ext
      · simp [v₀]
      · simp [v₀]
  have h2qN : 2 * Module.finrank ℝ ℝ < 3 := by simp
  have hae := theorem_linear_reservoir_embeddings (flatAddCircleMetric 1) nsDiffeo hper_fin
    hper_eig Nat.one_pos hℓ_per h2qN (by norm_num : 1 < 3) hAC
  exact ⟨nsDiffeo, (((Fin 3 × Fin 3) ⊕ Fin 3) → ℝ), inferInstance, μ, hprob, A_bar, C_bar, hAC,
    hper_fin, hper_ne, hae⟩

end NonVacuityWitness

end

end Papers.arxiv_2108_05024
