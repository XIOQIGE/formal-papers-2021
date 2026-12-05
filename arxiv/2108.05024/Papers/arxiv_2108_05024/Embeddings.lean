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

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2108_05024.HigherOrderGS

import PaperLib.Geometry.Manifold.ImmersionOpenness
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.Uniformity
import Papers.arxiv_2108_05024.EmbeddingsSubmersion
import Papers.arxiv_2108_05024.SpectralRadius
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Linear Reservoir Embeddings (Section 4.1)

This file formalizes Section 4.1 (`RC21.tex:582-781`) of Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`):

1. **Truncated Periodic Synchronization and Lemma 4.1 (`RC21.tex:593-600`, `injectivity_lemma`)**:
   - `truncatedLinearGS`: the finite sum
     `g_{(\phi, \omega, F)}(m) = \sum_{k=0}^{\ell-1} \omega(\phi^{-k}(m)) A^k C`.
   - `injOn_linearGS_periodicPoints_iff`: on any `\phi^{-\ell}`-fixed subset `S` (`0 < \ell`),
     `linearGS A C \phi \omega` is injective on `S` if and only if
     `truncatedLinearGS A C \phi \omega \ell` is injective on `S`.
2. **Uniform Ball Injectivity of Immersions, Lemma 4.2 (`RC21.tex:685-688`, `lemma1 with r`)**:
   - `exists_ball_injOn_of_isImmersion`: every `C^n` immersion (`1 \le n`) on a compact metric
     manifold admits a uniform radius `r > 0` such that `f` is injective on every `Metric.ball m r`.
3. **Genericity of Linear Reservoir Embeddings, Theorem 4.1
   (`RC21.tex:582-585`, `the immersions are embeddings`)**:
   - `isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion`: when `N > \max(2q, \ell)`,
     `\rho(A) < 1`, `(A, C)` is reachable, and immersive observations are dense in
     `C^2(M, \mathbb{R})`, the set of observations `\omega \in C^2(M, \mathbb{R})` whose
     generalized synchronization `\Theta \omega` is a `C^2` smooth embedding is open and dense in
     the weak Whitney topology.

## Main declarations

* `truncatedLinearGS`, `truncatedLinearGS_def`, `truncatedLinearGS_apply`,
  `linearGS_eq_inverse_truncatedLinearGS_of_periodic`, `injOn_linearGS_periodicPoints_iff`.
* `exists_ball_injOn_of_isImmersion`.
* `isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Lemma 4.1 (`RC21.tex:593-614`, `injectivity_lemma`): `truncatedLinearGS`,
    `injOn_linearGS_periodicPoints_iff`.
  - Lemma 4.2 (`RC21.tex:685-691`, `lemma1 with r`): `exists_ball_injOn_of_isImmersion`.
  - Theorem 4.1 (`RC21.tex:582-585, 617-781`, `the immersions are embeddings`):
    `isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion`.
-/

public section

namespace Papers.arxiv_2108_05024

open Bundle Filter Function Manifold Metric Set Topology
open scoped Bundle Manifold NNReal TauCeti.ManifoldWeakWhitney

/-! ### 1. Truncated Synchronization on Periodic Sets and Lemma 4.1 -/

section Lemma41

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}

/-- Truncated linear generalized synchronization
`g_{(\phi, \omega, F)}(m) = \sum_{k=0}^{\ell-1} \omega(\phi^{-k}(m)) A^k C` (`RC21.tex:597`). -/
noncomputable def truncatedLinearGS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) (ℓ : ℕ) (m : M) :
    EuclideanSpace ℝ (Fin N) :=
  ∑ k ∈ Finset.range ℓ, ω ((φ.symm^[k]) m) • (matrixCLM A ^ k) C

/-- Definitional equality for `truncatedLinearGS`. -/
theorem truncatedLinearGS_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) (ℓ : ℕ) :
    truncatedLinearGS A C φ ω ℓ =
      fun m ↦ ∑ k ∈ Finset.range ℓ, ω ((φ.symm^[k]) m) • (matrixCLM A ^ k) C := by rfl

/-- Evaluation formula for `truncatedLinearGS`. -/
@[simp]
theorem truncatedLinearGS_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) (ℓ : ℕ) (m : M) :
    truncatedLinearGS A C φ ω ℓ m =
      ∑ k ∈ Finset.range ℓ, ω ((φ.symm^[k]) m) • (matrixCLM A ^ k) C := by rfl

/-- Additivity of `truncatedLinearGS` in `\omega`. -/
theorem truncatedLinearGS_add {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω₁ ω₂ : M → ℝ) (ℓ : ℕ) (m : M) :
    truncatedLinearGS A C φ (ω₁ + ω₂) ℓ m =
      truncatedLinearGS A C φ ω₁ ℓ m + truncatedLinearGS A C φ ω₂ ℓ m := by
  simp only [truncatedLinearGS_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `truncatedLinearGS` in `\omega`. -/
theorem truncatedLinearGS_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (c : ℝ) (ω : M → ℝ) (ℓ : ℕ) (m : M) :
    truncatedLinearGS A C φ (c • ω) ℓ m = c • truncatedLinearGS A C φ ω ℓ m := by
  simp only [truncatedLinearGS_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Closed-form Neumann representation `(I - A^\ell)^{-1} g_{(\phi, \omega, F)}(m)` of
`linearGS A C \phi \omega m` at any `\phi^{-\ell}`-fixed point `m` (`RC21.tex:604-610`). -/
theorem linearGS_eq_inverse_truncatedLinearGS_of_periodic {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) {m : M}
    (hm : (φ.symm^[ℓ]) m = m)
    (hbdd : BddAbove (Set.range fun y : M ↦ ‖ω y‖))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    linearGS A C φ ω m =
      (Ring.inverse (1 - matrixCLM A ^ ℓ)) (truncatedLinearGS A C φ ω ℓ m) := by
  let u : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ ω ((φ.symm^[j]) m) • (matrixCLM A ^ j) C
  have hu_eq : ∀ j : ℕ,
      ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C = u j := fun j ↦ by
    dsimp only [u]
    rw [congrFun (coe_diffeomorph_zpow_neg_eq_iterate_symm φ j) m]
  have hsum_norm : Summable (fun j : ℕ ↦ ‖u j‖) := by
    obtain ⟨Kω, hKω⟩ := hbdd
    have hA_sum := (summable_norm_matrixCLM_pow A hρ).mul_left (Kω * ‖C‖)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hA_sum
    dsimp only [u]
    rw [norm_smul]
    have h1 : ‖ω ((φ.symm^[j]) m)‖ ≤ Kω := hKω ⟨_, rfl⟩
    have h2 : ‖(matrixCLM A ^ j) C‖ ≤ ‖matrixCLM A ^ j‖ * ‖C‖ := (matrixCLM A ^ j).le_opNorm C
    calc ‖ω ((φ.symm^[j]) m)‖ * ‖(matrixCLM A ^ j) C‖
        ≤ Kω * (‖matrixCLM A ^ j‖ * ‖C‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = Kω * ‖C‖ * ‖matrixCLM A ^ j‖ := by ring
  let divModEquiv : ℕ × Fin ℓ ≃ ℕ :=
    { toFun := fun p ↦ p.1 * ℓ + p.2.1
      invFun := fun j ↦ (j / ℓ, ⟨j % ℓ, Nat.mod_lt j hℓ⟩)
      left_inv := fun ⟨t, k⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.mul_comm t ℓ, Nat.add_comm (ℓ * t) k.1, Nat.add_mul_div_left _ _ hℓ,
            Nat.div_eq_of_lt k.2, zero_add]
        · dsimp only
          rw [Nat.mul_comm t ℓ, Nat.add_comm (ℓ * t) k.1, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt k.2]
      right_inv := fun j ↦ by
        dsimp only
        rw [Nat.mul_comm (j / ℓ) ℓ]
        exact Nat.div_add_mod j ℓ }
  have hprod_norm : Summable (fun p : ℕ × Fin ℓ ↦ ‖u (divModEquiv p)‖) :=
    divModEquiv.summable_iff.mpr hsum_norm
  have hprod_sum : Summable (fun p : ℕ × Fin ℓ ↦ u (divModEquiv p)) :=
    .of_norm hprod_norm
  have htsum_split : (∑' j : ℕ, u j) = ∑' t : ℕ, ∑ k : Fin ℓ, u (t * ℓ + k.1) := by
    rw [← divModEquiv.tsum_eq u,
      hprod_sum.tsum_prod' fun t ↦ (hasSum_fintype _).summable]
    refine tsum_congr fun t ↦ ?_
    exact tsum_fintype _
  have hiter_mul : ∀ t : ℕ, (φ.symm^[t * ℓ]) m = m := fun t ↦ by
    rw [Nat.mul_comm t ℓ, Function.iterate_mul]
    exact Function.IsFixedPt.iterate hm t
  have hblock : ∀ t : ℕ,
      (∑ k : Fin ℓ, u (t * ℓ + k.1)) =
        ((matrixCLM A ^ ℓ) ^ t) (truncatedLinearGS A C φ ω ℓ m) := fun t ↦ by
    rw [truncatedLinearGS_apply, ← Fin.sum_univ_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u]
    have hφk : (φ.symm^[t * ℓ + k.1]) m = (φ.symm^[k.1]) m := by
      rw [Nat.add_comm, Function.iterate_add_apply, hiter_mul t]
    have hAk : (matrixCLM A ^ (t * ℓ + k.1)) C =
        ((matrixCLM A ^ ℓ) ^ t) ((matrixCLM A ^ k.1) C) := by
      rw [pow_add, Nat.mul_comm t ℓ, pow_mul]
      rfl
    rw [hφk, hAk, map_smul]
  obtain ⟨_, hhas⟩ := isUnit_one_sub_matrixCLM_pow A hρ hℓ
  let ev : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (truncatedLinearGS A C φ ω ℓ m)
  have hhas_ev : HasSum (fun t : ℕ ↦ ((matrixCLM A ^ ℓ) ^ t) (truncatedLinearGS A C φ ω ℓ m))
      ((Ring.inverse (1 - matrixCLM A ^ ℓ)) (truncatedLinearGS A C φ ω ℓ m)) :=
    hhas.map ev.toLinearMap ev.continuous
  rw [linearGS_apply]
  simp_rw [hu_eq]
  rw [htsum_split]
  simp_rw [hblock]
  exact hhas_ev.tsum_eq

/-- **Lemma 4.1 (`RC21.tex:593-600`, `injectivity_lemma`).**
For any `0 < \ell`, any `\phi^{-\ell}`-fixed subset `S \subseteq M` (in particular
`Function.periodicPts \phi` when `\ell` is a common multiple of all periods), bounded `\omega`,
and `\rho(A) < 1`, `linearGS A C \phi \omega` is injective on `S` if and only if the truncated map
`truncatedLinearGS A C \phi \omega \ell` is injective on `S`. -/
theorem injOn_linearGS_periodicPoints_iff {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) {ℓ : ℕ} (hℓ : 0 < ℓ) {S : Set M}
    (hS : ∀ m ∈ S, (φ.symm^[ℓ]) m = m)
    (hbdd : BddAbove (Set.range fun y : M ↦ ‖ω y‖))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1) :
    Set.InjOn (linearGS A C φ ω) S ↔ Set.InjOn (truncatedLinearGS A C φ ω ℓ) S := by
  obtain ⟨hu, _⟩ := isUnit_one_sub_matrixCLM_pow A hρ hℓ
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := 1 - matrixCLM A ^ ℓ
  have hinv_inj : Function.Injective (⇑(Ring.inverse L)) := by
    intro x y hxy
    have hmul : L * Ring.inverse L = 1 := Ring.mul_inverse_cancel L hu
    have h1 := congrArg (fun v ↦ L v) hxy
    change (L * Ring.inverse L) x = (L * Ring.inverse L) y at h1
    rwa [hmul, one_apply_eq_self, one_apply_eq_self] at h1
  refine ⟨fun hinj x hx y hy htrunc ↦ hinj hx hy ?_, fun hinj x hx y hy hlin ↦ hinj hx hy ?_⟩
  · rw [linearGS_eq_inverse_truncatedLinearGS_of_periodic A C φ ω hℓ (hS x hx) hbdd hρ,
      linearGS_eq_inverse_truncatedLinearGS_of_periodic A C φ ω hℓ (hS y hy) hbdd hρ, htrunc]
  · rw [linearGS_eq_inverse_truncatedLinearGS_of_periodic A C φ ω hℓ (hS x hx) hbdd hρ,
      linearGS_eq_inverse_truncatedLinearGS_of_periodic A C φ ω hℓ (hS y hy) hbdd hρ] at hlin
    exact hinv_inj hlin

end Lemma41

/-! ### 2. Uniform Local Ball Injectivity of Immersions (Lemma 4.2) -/

section Lemma42

/-- **Lemma 4.2 (`RC21.tex:685-688`, `lemma1 with r`).**
If `M` is a compact boundaryless manifold endowed with a pseudometric (or metric) and
`f : C^n⟮I, M; J, N⟯` (`1 \le n`) is an immersion into a finite-dimensional manifold `N`, then
there exists `r > 0` such that `f` is injective on every open ball `Metric.ball m r`. -/
theorem exists_ball_injOn_of_isImmersion
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [CompactSpace M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N]
    (f : C^n⟮I, M; J, N⟯) (hf : Manifold.IsImmersion I J n f) (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ ∀ m : M, Set.InjOn f (Metric.ball m r) := by
  obtain ⟨r, hr, U, hU, hinj⟩ :=
    ContMDiffMap.exists_mem_nhds_uniform_injOn_of_isImmersion f hf hn
  exact ⟨r, hr, hinj f (mem_of_mem_nhds hU)⟩

end Lemma42

/-! ### 3. Step 1 of Theorem 4.1: Periodic-Point Separation and Open Neighborhood `V_P` -/

section Step1Helpers

private theorem exists_pos_lt_forall {α : Type*} [Finite α] {b₀ : ℝ} (hb₀ : 0 < b₀)
    {f : α → ℝ} (hf : ∀ a, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b₀ ∧ ∀ a : α, δ < f a := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let S : Finset ℝ := insert b₀ (Finset.univ.image f)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  have hSpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hb₀
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hf a
  let m : ℝ := S.inf' hSne id
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hSne).mpr hSpos
  refine ⟨m / 2, half_pos hm_pos, ?_, fun a ↦ ?_⟩
  · exact (half_lt_self hm_pos).trans_le (Finset.inf'_le id (Finset.mem_insert_self _ _))
  · exact (half_lt_self hm_pos).trans_le
      (Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))))

private theorem exists_periodic_perturbation_and_nbhd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M' : Type*} [MetricSpace M'] [ChartedSpace H M'] [CompactSpace M']
    [IsManifold I (2 : WithTop ℕ∞) M']
    (φ : M' ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M')
    (hper_fin : (Function.periodicPts φ.symm).Finite)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_per : ∀ m ∈ Function.periodicPts φ.symm, (φ.symm^[ℓ]) m = m)
    {N : ℕ} (hℓN : ℓ < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯) (m : M'),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    {U_imm : Set C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯} (hU_imm_open : IsOpen U_imm)
    {ω_imm : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯} (hω_imm : ω_imm ∈ U_imm)
    (h_imm_iff : ∀ ω ∈ U_imm,
      Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)) :
    ∃ (ω₁ : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯) (V_P : Set M') (r : ℝ)
      (U_offW : Set C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯),
      0 < r ∧ IsOpen V_P ∧ Function.periodicPts φ.symm ⊆ V_P ∧
      IsOpen U_offW ∧ ω₁ ∈ U_offW ∧ U_offW ⊆ U_imm ∧
      ∀ ω ∈ U_offW, Set.InjOn (Θ ω) V_P ∧ ∀ x : M', Set.InjOn (Θ ω) (Metric.ball x r) := by
  classical
  let F_P : Finset M' := hper_fin.toFinset
  let P_tot : ℕ := F_P.card
  let e : Fin P_tot ≃ F_P := F_P.equivFin.symm
  have he_mem : ∀ p : Fin P_tot, (e p).1 ∈ Function.periodicPts φ.symm :=
    fun p ↦ hper_fin.mem_toFinset.mp (e p).2
  have hΨ_ex : ∀ p : Fin P_tot, ∃ Ψ : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯,
      Ψ (e p).1 = 1 / ((p.1 : ℝ) + 1) ∧ ∀ q : Fin P_tot, q ≠ p → Ψ (e q).1 = 0 := by
    intro p
    let O_p : Set M' := ((F_P.erase (e p).1 : Finset M') : Set M')ᶜ
    have hOp_open : IsOpen O_p := (F_P.erase (e p).1).finite_toSet.isClosed.isOpen_compl
    have hp_mem : (e p).1 ∈ O_p := by simp [O_p]
    obtain ⟨u_p, _, _, _, _, hut, _, hu_val_V⟩ :=
      exists_chart_bump_inside_open (I := I) (e p).1 hOp_open hp_mem
    have hu_at : u_p (e p).1 = 1 := hu_val_V (e p).1 ‹_›
    refine ⟨((1 / ((p.1 : ℝ) + 1)) : ℝ) • u_p, ?_, fun q hqp ↦ ?_⟩
    · simp [hu_at]
    · have hneq : (e q).1 ≠ (e p).1 := fun hval ↦ hqp (e.injective (Subtype.ext hval))
      have hq_not_O : (e q).1 ∉ O_p := by simp [O_p, hneq]
      have hq0 : u_p (e q).1 = 0 :=
        notMem_support.mp fun hsupp ↦ hq_not_O (hut (subset_tsupport _ hsupp))
      simp [hq0]
  choose Ψ hΨ_diag hΨ_off using hΨ_ex
  let Ψ_sum : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯ := ∑ q : Fin P_tot, Ψ q
  have hcoe_sum : ∀ (s : Finset (Fin P_tot)) (x : M'),
      (∑ q ∈ s, Ψ q) x = ∑ q ∈ s, Ψ q x :=
    fun s x ↦ Finset.induction_on s rfl fun a s ha ih ↦ by simp [Finset.sum_insert ha, ih]
  have hΨ_sum_at : ∀ p : Fin P_tot, Ψ_sum (e p).1 = 1 / ((p.1 : ℝ) + 1) := fun p ↦ by
    dsimp only [Ψ_sum]
    rw [hcoe_sum, Finset.sum_eq_single p]
    · exact hΨ_diag p
    · intro q _ hqp
      exact hΨ_off q p hqp.symm
    · intro hp_abs
      exact absurd (Finset.mem_univ p) hp_abs
  let g₀ : Fin P_tot → EuclideanSpace ℝ (Fin N) :=
    fun p ↦ truncatedLinearGS A C φ ω_imm ℓ (e p).1
  let d : Fin P_tot → EuclideanSpace ℝ (Fin N) :=
    fun p ↦ truncatedLinearGS A C φ Ψ_sum ℓ (e p).1
  have hd_inj : Function.Injective d := by
    intro p₁ p₂ hdp
    have hsub : ∑ k : Fin ℓ,
        (Ψ_sum ((φ.symm^[k.1]) (e p₁).1) - Ψ_sum ((φ.symm^[k.1]) (e p₂).1)) •
          (matrixCLM A ^ (Fin.castLT k (k.2.trans hℓN) : ℕ)) C = 0 := by
      have h1 : d p₁ - d p₂ = 0 := sub_eq_zero.mpr hdp
      dsimp only [d] at h1
      rw [truncatedLinearGS_apply, truncatedLinearGS_apply, ← Fin.sum_univ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range, ← Finset.sum_sub_distrib] at h1
      simpa only [sub_smul, Fin.val_castLT] using h1
    have hli_ℓ : LinearIndependent ℝ
        (fun k : Fin ℓ ↦ (matrixCLM A ^ (Fin.castLT k (k.2.trans hℓN) : ℕ)) C) :=
      hreach.comp (fun k : Fin ℓ ↦ Fin.castLT k (k.2.trans hℓN)) fun a b hab ↦ by
        dsimp only at hab
        ext
        exact congrArg (Fin.val : Fin N → ℕ) hab
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli_ℓ _ hsub ⟨0, hℓ_pos⟩
    dsimp only [Function.iterate_zero_apply] at hcoeff0
    rw [hΨ_sum_at p₁, hΨ_sum_at p₂, sub_eq_zero] at hcoeff0
    have hp1_pos : (0 : ℝ) < (p₁.1 : ℝ) + 1 := by positivity
    have hp2_pos : (0 : ℝ) < (p₂.1 : ℝ) + 1 := by positivity
    have heq_real : (p₁.1 : ℝ) + 1 = (p₂.1 : ℝ) + 1 := by
      field_simp [hp1_pos.ne', hp2_pos.ne'] at hcoeff0
      linarith
    ext
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have hray_open : IsOpen ((fun t : ℝ ↦ ω_imm + t • Ψ_sum) ⁻¹' U_imm) :=
    hU_imm_open.preimage (continuous_ray_weakWhitney ω_imm Ψ_sum)
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ ω_imm + t • Ψ_sum) ⁻¹' U_imm := by
    simpa using hω_imm
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hray_open 0 h0_mem
  let boundPair : Fin P_tot × Fin P_tot → ℝ := fun q ↦
    if g₀ q.1 = g₀ q.2 then 1 else ‖g₀ q.1 - g₀ q.2‖ / (‖d q.1 - d q.2‖ + 1)
  have hbound_pos : ∀ q : Fin P_tot × Fin P_tot, 0 < boundPair q := fun q ↦ by
    dsimp only [boundPair]
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by positivity)
  obtain ⟨ε, hε_pos, hε_lt_δ₁, hε_lt_pair⟩ := exists_pos_lt_forall hδ₁_pos hbound_pos
  let ω₁ : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯ := ω_imm + ε • Ψ_sum
  have hω₁_mem : ω₁ ∈ U_imm := by
    apply hδ₁_ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt_δ₁
  have htrunc_inj : Set.InjOn (truncatedLinearGS A C φ ω₁ ℓ) (Function.periodicPts φ.symm) := by
    intro x hx y hy hxy
    let p₁ : Fin P_tot := e.symm ⟨x, hper_fin.mem_toFinset.mpr hx⟩
    let p₂ : Fin P_tot := e.symm ⟨y, hper_fin.mem_toFinset.mpr hy⟩
    have hx_eq : (e p₁).1 = x := by simp [p₁]
    have hy_eq : (e p₂).1 = y := by simp [p₂]
    rw [← hx_eq, ← hy_eq] at hxy ⊢
    suffices hp : p₁ = p₂ by rw [hp]
    by_contra hp_ne
    have hcoe_ω₁ : (ω₁ : M' → ℝ) = (ω_imm : M' → ℝ) + ε • (Ψ_sum : M' → ℝ) := rfl
    have hg₁ : truncatedLinearGS A C φ ω₁ ℓ (e p₁).1 = g₀ p₁ + ε • d p₁ := by
      rw [hcoe_ω₁, truncatedLinearGS_add, truncatedLinearGS_smul]
    have hg₂ : truncatedLinearGS A C φ ω₁ ℓ (e p₂).1 = g₀ p₂ + ε • d p₂ := by
      rw [hcoe_ω₁, truncatedLinearGS_add, truncatedLinearGS_smul]
    rw [hg₁, hg₂] at hxy
    by_cases hg_eq : g₀ p₁ = g₀ p₂
    · rw [hg_eq] at hxy
      exact hp_ne (hd_inj ((smul_right_inj hε_pos.ne').mp (add_left_cancel hxy)))
    · have hε_lt : ε < boundPair (p₁, p₂) := hε_lt_pair (p₁, p₂)
      simp only [boundPair, hg_eq, ↓reduceIte] at hε_lt
      have hmul_lt : ε * (‖d p₁ - d p₂‖ + 1) < ‖g₀ p₁ - g₀ p₂‖ :=
        (lt_div_iff₀ (by positivity)).mp hε_lt
      have hnorm_eq : ‖g₀ p₁ - g₀ p₂‖ = ε * ‖d p₂ - d p₁‖ := by
        have hsub : g₀ p₁ - g₀ p₂ = ε • (d p₂ - d p₁) := by
          calc g₀ p₁ - g₀ p₂ = (g₀ p₁ + ε • d p₁) - (g₀ p₂ + ε • d p₁) := by abel
            _ = (g₀ p₂ + ε • d p₂) - (g₀ p₂ + ε • d p₁) := by rw [hxy]
            _ = ε • (d p₂ - d p₁) := by rw [smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      rw [norm_sub_rev (d p₂) (d p₁)] at hnorm_eq
      linarith [norm_nonneg (d p₁ - d p₂)]
  have hω₁_bdd : BddAbove (Set.range fun y : M' ↦ ‖ω₁ y‖) :=
    (isCompact_range ω₁.contMDiff.continuous.norm).bddAbove
  have hΘω₁_inj_per : Set.InjOn (Θ ω₁) (Function.periodicPts φ.symm) := by
    have hlin_inj := (injOn_linearGS_periodicPoints_iff A C φ ω₁ hℓ_pos hℓ_per hω₁_bdd hρ).mpr
      htrunc_inj
    intro x hx y hy hxy
    rw [hΘ_apply, hΘ_apply] at hxy
    exact hlin_inj hx hy hxy
  obtain ⟨r, hr_pos, U_f1, hUf1_nhds, hUf1_inj⟩ :=
    ContMDiffMap.exists_mem_nhds_uniform_injOn_of_isImmersion (Θ ω₁)
      (h_imm_iff ω₁ hω₁_mem) (by norm_num)
  obtain ⟨O_f1, hOf1_sub, hOf1_open, hΘω₁_Of1⟩ := _root_.mem_nhds_iff.mp hUf1_nhds
  let offPairs : Finset (Fin P_tot × Fin P_tot) := Finset.univ.filter fun q ↦ q.1 ≠ q.2
  have hδ_pair_ex : ∀ q ∈ offPairs, ∃ δ_q > 0,
      ∀ x ∈ Metric.closedBall (e q.1).1 δ_q, ∀ y ∈ Metric.closedBall (e q.2).1 δ_q,
        Θ ω₁ x ≠ Θ ω₁ y := by
    intro q hq
    have hne_idx : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    have hne_pt : (e q.1).1 ≠ (e q.2).1 := fun hval ↦ hne_idx (e.injective (Subtype.ext hval))
    have hne_val : Θ ω₁ (e q.1).1 ≠ Θ ω₁ (e q.2).1 :=
      fun heq ↦ hne_pt (hΘω₁_inj_per (he_mem q.1) (he_mem q.2) heq)
    have hopen_ne : IsOpen {z : M' × M' | Θ ω₁ z.1 ≠ Θ ω₁ z.2} :=
      isClosed_diagonal.isOpen_compl.preimage
        (((Θ ω₁).contMDiff.continuous.comp continuous_fst).prodMk
          ((Θ ω₁).contMDiff.continuous.comp continuous_snd))
    have hmem_ne : ((e q.1).1, (e q.2).1) ∈ {z : M' × M' | Θ ω₁ z.1 ≠ Θ ω₁ z.2} := hne_val
    obtain ⟨δ_q, hδq_pos, hδq_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (hopen_ne.mem_nhds hmem_ne)
    refine ⟨δ_q, hδq_pos, fun x hx y hy ↦ ?_⟩
    have hxy_mem : (x, y) ∈ Metric.closedBall ((e q.1).1, (e q.2).1) δ_q := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le hx hy
    exact hδq_sub hxy_mem
  let δ_fun : Fin P_tot × Fin P_tot → ℝ := fun q ↦
    if hq : q ∈ offPairs then (hδ_pair_ex q hq).choose else 1
  have hδ_fun_pos : ∀ q : Fin P_tot × Fin P_tot, 0 < δ_fun q := fun q ↦ by
    dsimp only [δ_fun]
    split_ifs with hq
    · exact (hδ_pair_ex q hq).choose_spec.1
    · exact zero_lt_one
  obtain ⟨δ_P, hδP_pos, hδP_lt_r2, hδP_lt_fun⟩ :=
    exists_pos_lt_forall (half_pos hr_pos) hδ_fun_pos
  let V_P : Set M' := ⋃ p : Fin P_tot, Metric.ball (e p).1 δ_P
  have hVP_open : IsOpen V_P := isOpen_iUnion fun _ ↦ isOpen_ball
  have hMP_sub_VP : Function.periodicPts φ.symm ⊆ V_P := fun x hx ↦ by
    let p : Fin P_tot := e.symm ⟨x, hper_fin.mem_toFinset.mpr hx⟩
    have hx_eq : (e p).1 = x := by simp [p]
    exact mem_iUnion.mpr ⟨p, hx_eq ▸ mem_ball_self hδP_pos⟩
  let K_P : Set (M' × M') := ⋃ q ∈ offPairs,
    Metric.closedBall (e q.1).1 δ_P ×ˢ Metric.closedBall (e q.2).1 δ_P
  have hKP_compact : IsCompact K_P :=
    offPairs.finite_toSet.isCompact_biUnion fun q _ ↦
      (isClosed_closedBall.prod isClosed_closedBall).isCompact
  let evalPair : C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)),
      EuclideanSpace ℝ (Fin N)⟯ × (M' × M') →
      EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
    fun p ↦ (p.1 p.2.1, p.1 p.2.2)
  have heval_cont : Continuous evalPair :=
    (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hD_open : IsOpen (evalPair ⁻¹' (Set.diagonal (EuclideanSpace ℝ (Fin N)))ᶜ) :=
    isClosed_diagonal.isOpen_compl.preimage heval_cont
  have hsub_KP : ({Θ ω₁} : Set _) ×ˢ K_P ⊆
      evalPair ⁻¹' (Set.diagonal (EuclideanSpace ℝ (Fin N)))ᶜ := by
    rintro ⟨f, x, y⟩ ⟨rfl, hxy⟩
    obtain ⟨q, hq, hxq, hyq⟩ := mem_iUnion₂.mp hxy
    have hle' : δ_P ≤ (hδ_pair_ex q hq).choose := by
      simpa only [δ_fun, hq, ↓reduceDIte] using (hδP_lt_fun q).le
    exact (hδ_pair_ex q hq).choose_spec.2 x (closedBall_subset_closedBall hle' hxq)
      y (closedBall_subset_closedBall hle' hyq)
  obtain ⟨O_f2, _, hOf2_open, _, hΘω₁_Of2, hKP_sub, hOf2_sep⟩ :=
    generalized_tube_lemma isCompact_singleton hKP_compact hD_open hsub_KP
  let U_offW : Set C^(2 : WithTop ℕ∞)⟮I, M'; 𝓘(ℝ), ℝ⟯ :=
    U_imm ∩ (Θ ⁻¹' O_f1 ∩ Θ ⁻¹' O_f2)
  have hU_offW_open : IsOpen U_offW :=
    hU_imm_open.inter ((hOf1_open.preimage hΘ_cont).inter (hOf2_open.preimage hΘ_cont))
  have hω₁_offW : ω₁ ∈ U_offW := ⟨hω₁_mem, hΘω₁_Of1, hΘω₁_Of2 (mem_singleton _)⟩
  refine ⟨ω₁, V_P, r, U_offW, hr_pos, hVP_open, hMP_sub_VP, hU_offW_open, hω₁_offW,
    inter_subset_left, fun ω hω ↦ ⟨?_, fun x ↦ hUf1_inj (Θ ω) (hOf1_sub hω.2.1) x⟩⟩
  intro x hx y hy hxy
  obtain ⟨p₁, hp₁⟩ := mem_iUnion.mp hx
  obtain ⟨p₂, hp₂⟩ := mem_iUnion.mp hy
  by_cases hp : p₁ = p₂
  · subst hp
    have hx_r : x ∈ Metric.ball (e p₁).1 r :=
      Metric.ball_subset_ball (hδP_lt_r2.le.trans (half_le_self hr_pos.le)) hp₁
    have hy_r : y ∈ Metric.ball (e p₁).1 r :=
      Metric.ball_subset_ball (hδP_lt_r2.le.trans (half_le_self hr_pos.le)) hp₂
    exact hUf1_inj (Θ ω) (hOf1_sub hω.2.1) (e p₁).1 hx_r hy_r hxy
  · have hq_mem : (p₁, p₂) ∈ offPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hxy_KP : (x, y) ∈ K_P := mem_iUnion₂.mpr ⟨(p₁, p₂), hq_mem,
      ball_subset_closedBall hp₁, ball_subset_closedBall hp₂⟩
    exact False.elim (hOf2_sep (mk_mem_prod hω.2.2 (hKP_sub hxy_KP)) hxy)

end Step1Helpers

/-! ### 4. Theorem 4.1: Openness and Density of Smooth Embeddings -/

section Theorem41

/-- **Theorem 4.1 (`the immersions are embeddings`, `RC21.tex:582-585`).**
On a compact boundaryless Hausdorff `C^2` manifold `M` of dimension `q`, given `\phi \in Diff^2(M)`
with finitely many periodic points having common period `\ell > 0`, `N > \max(2q, \ell)`,
`\rho(A) < 1`, Krylov reachability, and a continuous linear generalized synchronization operator
`\Theta : C^2(M, \mathbb{R}) \to C^2(M, \mathbb{R}^N)` whose immersive observations are dense in
`C^2(M, \mathbb{R})`, the set of observations `\omega \in C^2(M, \mathbb{R})` for which
`\Theta \omega` is a smooth embedding is open and dense in `C^2(M, \mathbb{R})`. -/
theorem isOpen_and_dense_setOf_isSmoothEmbedding_of_dense_isImmersion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
    [IsManifold I (2 : WithTop ℕ∞) M]
    (φ : M ≃ₘ^(2 : WithTop ℕ∞)⟮I, I⟯ M)
    (hper_fin : (Function.periodicPts φ.symm).Finite)
    {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hℓ_per : ∀ m ∈ Function.periodicPts φ.symm, (φ.symm^[ℓ]) m = m)
    {N : ℕ} (h2qN : 2 * Module.finrank ℝ E < N) (hℓN : ℓ < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (C : EuclideanSpace ℝ (Fin N))
    (hρ : spectralRadius ℂ (A.map Complex.ofRealHom) < 1)
    (hreach : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    (Θ : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ]
      C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin N)), EuclideanSpace ℝ (Fin N)⟯)
    (hΘ_apply : ∀ (ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯) (m : M),
      Θ ω m = linearGS A C φ ω m)
    (hΘ_cont : Continuous Θ)
    (himm_dense : Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
      Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)}) :
    IsOpen {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} ∧
      Dense {ω : C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ |
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)} := by
  have _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  refine ⟨?_, ?_⟩
  · exact (ContMDiffMap.isOpen_setOf_isSmoothEmbedding (I := I)
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (M := M) (N := EuclideanSpace ℝ (Fin N))
      (n := (2 : WithTop ℕ∞)) (by norm_num)).preimage hΘ_cont
  · refine dense_iff_inter_open.mpr fun U hU_open hU_ne ↦ ?_
    let Ω_i : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := {ω |
      Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (2 : WithTop ℕ∞) (Θ ω)}
    have hΩi_open : IsOpen Ω_i :=
      (ContMDiffMap.isOpen_setOf_isImmersion (I := I) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
        (M := M) (N := EuclideanSpace ℝ (Fin N)) (n := (2 : WithTop ℕ∞))
        (by norm_num)).preimage hΘ_cont
    obtain ⟨ω_imm, hω_imm_U, hω_imm_Ωi⟩ := himm_dense.inter_open_nonempty U hU_open hU_ne
    let U_imm : Set C^(2 : WithTop ℕ∞)⟮I, M; 𝓘(ℝ), ℝ⟯ := U ∩ Ω_i
    have hU_imm_open : IsOpen U_imm := hU_open.inter hΩi_open
    have hω_imm_mem : ω_imm ∈ U_imm := ⟨hω_imm_U, hω_imm_Ωi⟩
    obtain ⟨ω₁, V_P, r, U_offW, hr_pos, hVP_open, hMP_sub_VP, hU_offW_open, hω₁_mem,
      hU_offW_sub, hU_offW_inj⟩ :=
      exists_periodic_perturbation_and_nbhd φ hper_fin hℓ_pos hℓ_per hℓN A C hρ hreach Θ
        hΘ_apply hΘ_cont hU_imm_open hω_imm_mem fun _ hω ↦ hω.2
    let W : Set (M × M) := {p : M × M | p ∉ V_P ×ˢ V_P ∧ r ≤ dist p.1 p.2}
    have hW_closed : IsClosed W :=
      (hVP_open.prod hVP_open).isClosed_compl.inter
        (isClosed_le continuous_const continuous_dist)
    have hW_compact : IsCompact W := hW_closed.isCompact
    have hW_prop : ∀ p ∈ W, p.1 ≠ p.2 ∧
        (p.1 ∉ Function.periodicPts φ.symm ∨ p.2 ∉ Function.periodicPts φ.symm) := by
      intro p hp
      refine ⟨fun heq ↦ ?_, ?_⟩
      · have hle : r ≤ 0 := by simpa [heq] using hp.2
        linarith
      · by_contra hboth
        push Not at hboth
        exact hp.1 ⟨hMP_sub_VP hboth.1, hMP_sub_VP hboth.2⟩
    obtain ⟨ω_emb, hω_emb_mem, hω_emb_sep⟩ :=
      exists_perturbation_separating_compact_offDiag φ h2qN A C hρ hreach Θ hΘ_apply
        hU_offW_open hω₁_mem hW_compact hW_prop
    obtain ⟨hVP_inj, hball_inj⟩ := hU_offW_inj ω_emb hω_emb_mem
    have hinj : Function.Injective (Θ ω_emb) := by
      intro x y hxy
      by_cases hdist : dist x y < r
      · have hx_ball : x ∈ Metric.ball x r := mem_ball_self hr_pos
        have hy_ball : y ∈ Metric.ball x r := by rwa [Metric.mem_ball, dist_comm]
        exact hball_inj x hx_ball hy_ball hxy
      · by_cases hxy_VP : (x, y) ∈ V_P ×ˢ V_P
        · exact hVP_inj hxy_VP.1 hxy_VP.2 hxy
        · exact False.elim (hω_emb_sep (x, y) ⟨hxy_VP, not_lt.mp hdist⟩ hxy)
    have himm : Manifold.IsImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
        (2 : WithTop ℕ∞) (Θ ω_emb) := (hU_offW_sub hω_emb_mem).2
    have hproper : IsProperMap (Θ ω_emb) := (Θ ω_emb).contMDiff.continuous.isProperMap
    exact ⟨ω_emb, (hU_offW_sub hω_emb_mem).1, himm.isSmoothEmbedding_of_isProperMap hinj hproper⟩

end Theorem41

end Papers.arxiv_2108_05024
