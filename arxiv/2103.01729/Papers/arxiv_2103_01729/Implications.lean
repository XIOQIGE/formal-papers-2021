module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Mančinska, Jitendra Prakash,
   Christopher Schafhauser, "Constant-sized robust self-tests for states and measurements of
   unbounded dimension", arXiv:2103.01729 (v1), https://arxiv.org/abs/2103.01729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01729.RobustSelfTesting
public import Papers.arxiv_2103_01729.FourProjectionsRecipe

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Implications: Corollaries for Four Projections and Odd Maximally Entangled States (`§7`)

Formalizes Corollaries 7.1–7.3 and the Introduction corollaries (L82–92, L854–875) of Laura
Mančinska, Jitendra Prakash, and Christopher Schafhauser, *"Constant-sized robust self-tests for
states and measurements of unbounded dimension"* (`arXiv:2103.01729v1`), together with the unitary
equivalence connecting Appendix B's recursive four-projection construction to the canonical KRS
strategy (`n = 4`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.01729».four_over_sub_mem_krsSpectrumSet`,
  `Papers.«arxiv-2103.01729».krsIndex_four`, `Papers.«arxiv-2103.01729».krsDen_krsIndex_four`,
  `Papers.«arxiv-2103.01729».rank_of_isStarProjection_trace_nat`,
  `Papers.«arxiv-2103.01729».robustlySelfTests_four_projections`: rank-`k` `n = 4` projections
  (`cor:n=4`).
- `Papers.«arxiv-2103.01729».isProjectionSumFamily_of_four_projections`,
  `Papers.«arxiv-2103.01729».unitary_intertwiner_four_projections_canonical`,
  `Papers.«arxiv-2103.01729».exists_four_projections_recipe_canonical_equiv`: Appendix B vs.
  canonical KRS (`n = 4`).
- `Papers.«arxiv-2103.01729».isoStrategy`, `Papers.«arxiv-2103.01729».transportStrategy`,
  `Papers.«arxiv-2103.01729».oddMaxEntangledStrategy`,
  `Papers.«arxiv-2103.01729».robustlySelfTests_maxEntangled_odd`: self-test of `φ_d` for odd
  `d ≥ 3` (`cor:robust-self-test-max-ent`, Intro L82–84).
- `Papers.«arxiv-2103.01729».robustlySelfTests_four_projections_rank_k`: rank-`k` self-test
  (L873–875, Intro L90–92).

## Source correspondence & errata

`Self-testing_v17_arxiv_v1.tex` (`arXiv:2103.01729v1`),
Introduction (L82–92) and Section 7 (`\label{sec:implications}`, L854–875). Errata: None.
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped TensorProduct

namespace Papers.arxiv_2103_01729

open InnerProductSpace CStarAlgebra

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "Mat[" d₁ ", " d₂ "]" => Matrix (Fin d₁) (Fin d₂) ℂ
local notation "Corr[" nA ", " nB ", " kA ", " kB "]" =>
  CStarAlgebra.BipartiteCorrelation (Fin nA) (Fin nB) (Fin kA) (Fin kB)
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "swapMid[" dA ", " kA ", " dB ", " kB "]" =>
  tensorSwapMid ℂ^[dA] ℂ^[kA] ℂ^[dB] ℂ^[kB]
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section PrivateHelpers

private lemma isStarProjection_matrixToCLM_iff {d : ℕ} {M : Mat[d, d]} :
    IsStarProjection (matrixToCLM M) ↔ IsStarProjection M := by
  rw [isStarProjection_iff', isStarProjection_iff']
  refine ⟨fun ⟨hm, hs⟩ ↦ ⟨?_, ?_⟩, fun ⟨hm, hs⟩ ↦ ⟨?_, ?_⟩⟩
  · have h := congrArg clmToMatrix hm
    rwa [ContinuousLinearMap.mul_def, clmToMatrix_comp, clmToMatrix_matrixToCLM] at h
  · have h := congrArg clmToMatrix hs
    rwa [ContinuousLinearMap.star_eq_adjoint, clmToMatrix_adjoint, clmToMatrix_matrixToCLM,
      ← Matrix.star_eq_conjTranspose] at h
  · rw [ContinuousLinearMap.mul_def, ← matrixToCLM_mul, hm]
  · change (matrixToCLM M).adjoint = matrixToCLM M
    rw [← matrixToCLM_conjTranspose, ← Matrix.star_eq_conjTranspose, hs]

private lemma matrixToCLM_smul {d₁ d₂ : ℕ} (c : ℂ) (A : Mat[d₁, d₂]) :
    matrixToCLM (c • A) = c • matrixToCLM A := by ext x i; simp [matrixToCLM_def]

private lemma matrixToCLM_sum {ι : Type*} {d₁ d₂ : ℕ} (s : Finset ι) (f : ι → Mat[d₁, d₂]) :
    matrixToCLM (∑ i ∈ s, f i) = ∑ i ∈ s, matrixToCLM (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; ext x j; simp [matrixToCLM_def]

private lemma matrix_trace_eq_linearMap_trace {d : ℕ} (M : Mat[d, d]) :
    M.trace = LinearMap.trace ℂ ℂ^[d] (matrixToCLM M).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ eFun[d]]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_inner]
  simp [matrixToCLM_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]

private lemma linearIsometryEquiv_adjoint_eq_symm {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (e : H₁ ≃ₗᵢ[ℂ] H₂) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]; change ⟪e x, y⟫_ℂ = ⟪x, e.symm y⟫_ℂ
  rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]

private lemma isIrreducible_lift_of_eq_scalar {n l : ℕ} {x : ℝ}
    (hvalid : (n = 3 ∧ l ≤ 1) ∨ 4 ≤ n) (hx_eq : x = krsScalar n l)
    {P : Fin n → ℂ^[krsDen n l] →L[ℂ] ℂ^[krsDen n l]}
    (h1 : ∀ v, IsStarProjection (P v)) (h2 : ∑ v, P v = (x : ℂ) • 1) :
    (ProjectionSumAlgebra.lift P h1 h2).IsIrreducible := by
  subst hx_eq; exact isIrreducible_of_isProjectionSumFamily_canonical hvalid ⟨h1, h2⟩

private lemma isPositive_conj_iso {d d' : ℕ} (e : ℂ^[d] ≃ₗᵢ[ℂ] ℂ^[d']) {T : ℂ^[d] →L[ℂ] ℂ^[d]}
    (hT : T.IsPositive) :
    (e.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e.symm.toLinearIsometry.toContinuousLinearMap).IsPositive := by
  rw [← linearIsometryEquiv_adjoint_eq_symm e]
  exact hT.conj_adjoint e.toLinearIsometry.toContinuousLinearMap

private lemma sum_conj_iso_eq_one {ι : Type*} [Fintype ι] {d d' : ℕ} (e : ℂ^[d] ≃ₗᵢ[ℂ] ℂ^[d'])
    {f : ι → ℂ^[d] →L[ℂ] ℂ^[d]} (hf : ∑ i, f i = 1) :
    ∑ i, e.toLinearIsometry.toContinuousLinearMap ∘L f i ∘L
      e.symm.toLinearIsometry.toContinuousLinearMap = 1 :=
  ContinuousLinearMap.ext fun x ↦ by
    have h := congrArg (fun T : ℂ^[d] →L[ℂ] ℂ^[d] ↦ e (T (e.symm x))) hf
    rw [one_apply_eq_self, e.apply_symm_apply, sum_apply, map_sum] at h
    simpa [sum_apply, ContinuousLinearMap.comp_apply] using h

private lemma isLocalDilation_isoStrategy_core {nA nB kA kB : ℕ}
    (S₁ S₂ : QuantumStrategy nA nB kA kB)
    (eA : ℂ^[S₁.dimA] ≃ₗᵢ[ℂ] ℂ^[S₂.dimA]) (eB : ℂ^[S₁.dimB] ≃ₗᵢ[ℂ] ℂ^[S₂.dimB])
    (hst : tpIso eA.toLinearIsometry eB.toLinearIsometry S₁.state = S₂.state)
    (hA : ∀ v i, S₂.measA v i = eA.toLinearIsometry.toContinuousLinearMap ∘L S₁.measA v i ∘L
      eA.symm.toLinearIsometry.toContinuousLinearMap)
    (hB : ∀ w j, S₂.measB w j = eB.toLinearIsometry.toContinuousLinearMap ∘L S₁.measB w j ∘L
      eB.symm.toLinearIsometry.toContinuousLinearMap) :
    IsLocalDilation S₂ S₁ := by
  let e : ℂ^[1] := eFun[1] 0; have he : ‖e‖ = 1 := (eFun[1]).orthonormal.1 0
  let VA : ℂ^[S₁.dimA] →ₗᵢ[ℂ] ℂ^[S₂.dimA] ⊗[ℂ] ℂ^[1] :=
    { toFun := fun x ↦ eA x ⊗ₜ[ℂ] e, map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul']; rfl
      norm_map' := fun x ↦ by
        change ‖eA x ⊗ₜ[ℂ] e‖ = ‖x‖; rw [TensorProduct.norm_tmul, eA.norm_map, he, mul_one] }
  let VB : ℂ^[S₁.dimB] →ₗᵢ[ℂ] ℂ^[S₂.dimB] ⊗[ℂ] ℂ^[1] :=
    { toFun := fun y ↦ eB y ⊗ₜ[ℂ] e, map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul']; rfl
      norm_map' := fun y ↦ by
        change ‖eB y ⊗ₜ[ℂ] e‖ = ‖y‖; rw [TensorProduct.norm_tmul, eB.norm_map, he, mul_one] }
  have hswap : ∀ z : ℂ^[S₁.dimA] ⊗[ℂ] ℂ^[S₁.dimB],
      swapMid[S₂.dimA, 1, S₂.dimB, 1] (tpIso VA VB z) =
        (tpIso eA.toLinearIsometry eB.toLinearIsometry z) ⊗ₜ[ℂ] (e ⊗ₜ[ℂ] e) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
      exact tensorSwapMid_tmul ℂ^[S₂.dimA] ℂ^[1] ℂ^[S₂.dimB] ℂ^[1] (eA x) e (eB y) e
    | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, TensorProduct.add_tmul]
  have hmeas_eq : ∀ v w i j,
      tpIso eA.toLinearIsometry eB.toLinearIsometry (tpL (S₁.measA v i) (S₁.measB w j) S₁.state) =
        tpL (S₂.measA v i) (S₂.measB w j) S₂.state := fun v w i j ↦ by
    rw [← hst]; induction S₁.state using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      simp only [TensorProduct.mapL_tmul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
        LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, hA v i, hB w j,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        eA.symm_apply_apply, eB.symm_apply_apply]
  rw [isLocalDilation_iff]
  refine ⟨1, 1, VA, VB, e ⊗ₜ[ℂ] e, by rw [TensorProduct.norm_tmul, he, mul_one],
    by rw [hswap S₁.state, hst], fun v w i j ↦ by rw [hswap _, hmeas_eq v w i j]⟩

private lemma robustlySelfTests_of_isLocalDilation {nA nB kA kB : ℕ}
    {p_tilde : Corr[nA, nB, kA, kB]} {S₁ S₂ : QuantumStrategy nA nB kA kB}
    (hdil : IsLocalDilation S₂ S₁) (hcorr : S₂.correlation = S₁.correlation)
    (h : RobustlySelfTests p_tilde S₁) : RobustlySelfTests p_tilde S₂ := by
  rw [robustlySelfTests_iff, selfTests_iff] at h ⊢; obtain ⟨⟨hc, hself⟩, hrob⟩ := h
  refine ⟨⟨hcorr.trans hc, fun T hT ↦ isLocalDilation_trans hdil (hself T hT)⟩, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hS⟩ := hrob ε hε; rw [isLocalDilation_def] at hdil
  exact ⟨δ, hδ, fun T hdist ↦ by simpa using isLocalEpsDilation_trans hdil (hS T hdist)⟩

private lemma tpIso_finCongr_maxEntangledState {d d' : ℕ} (h : d = d') :
    let e := (eFun[d]).equiv (eFun[d']) (finCongr h)
    tpIso e.toLinearIsometry e.toLinearIsometry (maxEntangledState d) = maxEntangledState d' := by
  subst h; intro e
  have he : e = LinearIsometryEquiv.refl ℂ ℂ^[d] :=
    LinearIsometryEquiv.ext fun x ↦ by ext i; simp [e]
  rw [he]; induction (maxEntangledState d) using TensorProduct.inductionOn with
  | tmul _ _ => rfl | add _ _ hx hy => simp only [map_add, hx, hy]

end PrivateHelpers

section FourProjectionsCorollaries

/-- For every `k : ℕ`, `4k / (2k + 1)` belongs to the `n = 4` KRS spectrum `Λ_4`. -/
theorem four_over_sub_mem_krsSpectrumSet (k : ℕ) :
    (4 * k : ℝ) / (2 * k + 1 : ℝ) ∈ krsSpectrumSet 4 := by
  rw [krsSpectrumSet_four]; exact ⟨k, by push_cast; rfl⟩

/-- The canonical KRS index of `4k / (2k + 1)` in `Λ_4` is `k`. -/
theorem krsIndex_four (k : ℕ) :
    krsIndex (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k) = k := by
  apply (strictMono_krsScalar_of_four_le (le_rfl : 4 ≤ 4)).injective
  rw [← (krsIndex_spec (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k)).2.1,
    krsScalar_four]

/-- The canonical KRS dimension of `4k / (2k + 1)` in `Λ_4` is `2k + 1`. -/
theorem krsDen_krsIndex_four (k : ℕ) :
    krsDen 4 (krsIndex (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k)) =
      2 * k + 1 := by
  rw [krsIndex_four k, krsDen_four]

/-- An orthogonal projection `P : Mat[d, d]` whose complex trace equals the natural number `k`
has operator rank `k` and range `finrank` `k`. -/
theorem rank_of_isStarProjection_trace_nat {d : ℕ} {P : Mat[d, d]} (hP : IsStarProjection P)
    {k : ℕ} (htr : P.trace = k) :
    LinearMap.rank (matrixToCLM P).toLinearMap = k ∧
      Module.finrank ℂ (LinearMap.range (matrixToCLM P).toLinearMap) = k := by
  let T : ℂ^[d] →L[ℂ] ℂ^[d] := matrixToCLM P
  have hT_proj : IsStarProjection T := isStarProjection_matrixToCLM_iff.mpr hP
  have hT_symm : T.IsSymmetric := (isStarProjection_clm_iff.mp hT_proj).1
  let b := hT_symm.eigenvectorBasis (finrank_euclideanSpace_fin (n := d))
  let μ := hT_symm.eigenvalues (finrank_euclideanSpace_fin (n := d))
  have hTb : ∀ i, T (b i) = (μ i : ℂ) • b i := hT_symm.apply_eigenvectorBasis _
  have hμ_bool : ∀ i, μ i = 0 ∨ μ i = 1 := fun i ↦ by
    have h2 : T (T (b i)) = T (b i) := (isStarProjection_clm_iff.mp hT_proj).2 (b i)
    rw [hTb i, map_smul, hTb i, smul_smul] at h2
    have hne : b i ≠ 0 := fun hz ↦ by
      have h1 := b.orthonormal.1 i; rw [hz, norm_zero] at h1; exact zero_ne_one h1
    have hsq : μ i * μ i = μ i :=
      Complex.ofReal_injective (by simpa using smul_left_injective ℂ hne h2)
    exact (mul_eq_zero.mp (by linear_combination hsq : μ i * (μ i - 1) = 0)).imp id sub_eq_zero.mp
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ μ i = 1
  have hS_card : S.card = k := Nat.cast_injective <| by
    have htr_sum : P.trace = (S.card : ℂ) := by
      rw [matrix_trace_eq_linearMap_trace, LinearMap.trace_eq_sum_inner _ b]
      have hterm : ∀ i : Fin d, ⟪b i, T.toLinearMap (b i)⟫_ℂ = if i ∈ S then (1 : ℂ) else 0 :=
        fun i ↦ by
          change ⟪b i, T (b i)⟫_ℂ = _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hTb i, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i i,
            ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
          rcases hμ_bool i with h | h <;> simp [h]
      rw [show (∑ i : Fin d, ⟪b i, T.toLinearMap (b i)⟫_ℂ) =
          ∑ i : Fin d, if i ∈ S then (1 : ℂ) else 0 from Finset.sum_congr rfl fun i _ ↦ hterm i,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact htr_sum.symm.trans htr
  have hrange : LinearMap.range T.toLinearMap =
      Submodule.span ℂ (Set.range fun i : S ↦ b i.1) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; change T x ∈ _
      rw [← b.sum_repr x, map_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ μ i = 1)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬μ i = 1),
          T (b.repr x i • b i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [map_smul, hTb i, (hμ_bool i).resolve_right (Finset.mem_filter.mp hi).2,
          Complex.ofReal_zero, zero_smul, smul_zero]
      rw [h0, add_zero]; refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [map_smul, hTb i, (Finset.mem_filter.mp hi).2, Complex.ofReal_one, one_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; refine ⟨b i.1, ?_⟩
      change T (b i.1) = b i.1
      rw [hTb i.1, (Finset.mem_filter.mp i.2).2, Complex.ofReal_one, one_smul]
  have hfin : Module.finrank ℂ (LinearMap.range T.toLinearMap) = k := by
    have hortho : Orthonormal ℂ (fun i : S ↦ b i.1) := b.orthonormal.comp _ Subtype.coe_injective
    rw [hrange, finrank_span_eq_card hortho.linearIndependent, Fintype.card_coe, hS_card]
  exact ⟨(Module.finrank_eq_rank ℂ (LinearMap.range T.toLinearMap)).symm.trans (by rw [hfin]), hfin⟩

/-- **Corollary 7.1 (`\label{cor:n=4}`, L857–865)**: for every `k : ℕ`, the canonical `n = 4`
projections at `x = 4k / (2k + 1)` lie in `M_{2k + 1}(ℂ)`, each have trace `k` and rank `k`, sum
to `(4k / (2k + 1)) I_{2k + 1}`, induce a synchronous correlation in `C_q^s(4, 2)`, and are
robustly self-tested. -/
theorem robustlySelfTests_four_projections (k : ℕ) :
    let hx := four_over_sub_mem_krsSpectrumSet k
    let S_tilde := canonicalProjSumStrategy (show 3 ≤ 4 by omega) hx
    let p_tilde := canonicalProjSumCorrelation (show 3 ≤ 4 by omega) hx
    S_tilde.dimA = 2 * k + 1 ∧ S_tilde.dimB = 2 * k + 1 ∧
      (∀ v : Fin 4, IsStarProjection (clmToMatrix (S_tilde.measA v 0)) ∧
        (clmToMatrix (S_tilde.measA v 0)).trace = k ∧
        LinearMap.rank (S_tilde.measA v 0).toLinearMap = k) ∧
      (∑ v : Fin 4, clmToMatrix (S_tilde.measA v 0)) =
        ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1 ∧
      p_tilde ∈ SynchronousQuantumCorrelations 4 2 ∧
      RobustlySelfTests p_tilde S_tilde := by
  intro hx S_tilde p_tilde; have h34 : 3 ≤ 4 := by omega
  have hP_mat : ∀ v : Fin 4,
      clmToMatrix (S_tilde.measA v 0) = canonicalProjSumMatrices h34 hx v := fun v ↦ by
    erw [canonicalProjSumStrategy_measA_zero, ← matrixToCLM_canonicalProjSumMatrices,
      clmToMatrix_matrixToCLM]
  have hP_proj : ∀ v : Fin 4, IsStarProjection (clmToMatrix (S_tilde.measA v 0)) := fun v ↦ by
    erw [hP_mat v]; exact canonicalProjSumMatrices_isStarProjection h34 hx v
  have hP_sum : ∑ v : Fin 4, clmToMatrix (S_tilde.measA v 0) =
      ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1 := by
    erw [Finset.sum_congr rfl fun v _ ↦ hP_mat v, canonicalProjSumMatrices_sum h34 hx]
    push_cast; rfl
  have hct := (const_trace_projSum h34 hx (canonicalProjSumMatrices_isStarProjection h34 hx)
    (canonicalProjSumMatrices_sum h34 hx)).2.2
  have htr : ∀ v : Fin 4, (clmToMatrix (S_tilde.measA v 0)).trace = k := fun v ↦ by
    have hvv := hct v v
    rw [(canonicalProjSumMatrices_isStarProjection h34 hx v).isIdempotentElem.eq,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hvv
    have hcast : (krsDen 4 (krsIndex h34 hx) : ℂ) = (2 * k + 1 : ℂ) := by
      exact_mod_cast krsDen_krsIndex_four k
    erw [hP_mat v, hvv, hcast]
    have hne : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * k))
    push_cast; field_simp [hne]
  exact ⟨by rw [canonicalProjSumStrategy_dimA, krsDen_krsIndex_four],
    by rw [canonicalProjSumStrategy_dimB, krsDen_krsIndex_four],
    fun v ↦ ⟨hP_proj v, htr v, by
      have hr := (rank_of_isStarProjection_trace_nat (hP_proj v) (htr v)).1
      rwa [matrixToCLM_clmToMatrix] at hr⟩,
    hP_sum, mem_synchronousQuantumCorrelations_canonicalProjSumCorrelation _ hx,
    robustlySelfTests_canonicalProjSum _ hx⟩

/-- Any four orthogonal projections in `M_{2k+1}(ℂ)` summing to `(4k / (2k + 1)) I_{2k+1}` form
an `IsProjectionSumFamily` on `ℂ^{2k+1}`. -/
theorem isProjectionSumFamily_of_four_projections {k : ℕ}
    {P : Fin 4 → Mat[2 * k + 1, 2 * k + 1]} (hP_proj : ∀ v : Fin 4, IsStarProjection (P v))
    (hP_sum : ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1) :
    IsProjectionSumFamily ℂ^[2 * k + 1] 4 ((4 * k : ℝ) / (2 * k + 1 : ℝ))
      (fun v ↦ matrixToCLM (P v)) := by
  refine ⟨fun v ↦ isStarProjection_matrixToCLM_iff.mpr (hP_proj v), ?_⟩
  rw [← matrixToCLM_sum, hP_sum, matrixToCLM_smul, matrixToCLM_one]; push_cast; rfl

/-- Any four orthogonal projections in `M_{2k+1}(ℂ)` summing to `(4k / (2k + 1)) I_{2k+1}` are
unitarily equivalent to the canonical `n = 4` KRS matrices `canonicalProjSumMatrices`. -/
theorem unitary_intertwiner_four_projections_canonical {k : ℕ}
    {P : Fin 4 → Mat[2 * k + 1, 2 * k + 1]} (hP_proj : ∀ v : Fin 4, IsStarProjection (P v))
    (hP_sum : ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1) :
    ∃ U : ℂ^[2 * k + 1] ≃ₗᵢ[ℂ]
      ℂ^[krsDen 4 (krsIndex (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k))],
      ∀ (v : Fin 4) (ξ : ℂ^[2 * k + 1]),
        U (matrixToCLM (P v) ξ) =
          matrixToCLM (canonicalProjSumMatrices (show 3 ≤ 4 by omega)
            (four_over_sub_mem_krsSpectrumSet k) v) (U ξ) := by
  let hx := four_over_sub_mem_krsSpectrumSet k; let l := krsIndex (show 3 ≤ 4 by omega) hx
  let e : ℂ^[2 * k + 1] ≃ₗᵢ[ℂ] ℂ^[krsDen 4 l] :=
    (eFun[2 * k + 1]).equiv (eFun[krsDen 4 l]) (finCongr (krsDen_krsIndex_four k).symm)
  have hR := isProjectionSumFamily_conjProjFamily e
    (isProjectionSumFamily_of_four_projections hP_proj hP_sum)
  let π := ProjectionSumAlgebra.lift _ hR.1 hR.2
  have hirr : π.IsIrreducible := isIrreducible_lift_of_eq_scalar (Or.inr le_rfl)
    (krsIndex_spec (show 3 ≤ 4 by omega) hx).2.1 hR.1 hR.2
  obtain ⟨V, hV⟩ :=
    exists_unitary_intertwiner_of_isIrreducible_projectionSum (show 3 ≤ 4 by omega) hx π hirr
  refine ⟨e.trans V, fun v ξ ↦ ?_⟩
  have hgen := hV (ProjectionSumAlgebra.gen 4 ((4 * k : ℝ) / (2 * k + 1 : ℝ)) v) (e ξ)
  rw [ProjectionSumAlgebra.lift_gen, krsCanonicalRep_gen] at hgen
  simpa [conjProjFamily_apply, matrixToCLM_canonicalProjSumMatrices] using hgen

/-- Direct link connecting Appendix B (`exists_four_projections_by_recipe`) to the canonical
`n = 4` KRS model and robust self-testing (`\label{cor:n=4}`). -/
theorem exists_four_projections_recipe_canonical_equiv (k : ℕ) (hk : 1 ≤ k) :
    ∃ (P : Fin 4 → Mat[2 * k + 1, 2 * k + 1])
      (U : ℂ^[2 * k + 1] ≃ₗᵢ[ℂ]
        ℂ^[krsDen 4 (krsIndex (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k))]),
      (∀ v : Fin 4, IsStarProjection (P v)) ∧ (∀ v : Fin 4, (P v).trace = k) ∧
      ∑ v : Fin 4, P v = ((4 * k : ℂ) / (2 * k + 1 : ℂ)) • 1 ∧
      IsProjectionSumFamily ℂ^[2 * k + 1] 4 ((4 * k : ℝ) / (2 * k + 1 : ℝ))
        (fun v ↦ matrixToCLM (P v)) ∧
      (∀ (v : Fin 4) (ξ : ℂ^[2 * k + 1]),
        U (matrixToCLM (P v) ξ) =
          matrixToCLM (canonicalProjSumMatrices (show 3 ≤ 4 by omega)
            (four_over_sub_mem_krsSpectrumSet k) v) (U ξ)) ∧
      RobustlySelfTests
        (canonicalProjSumCorrelation (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k))
        (canonicalProjSumStrategy (show 3 ≤ 4 by omega) (four_over_sub_mem_krsSpectrumSet k)) := by
  obtain ⟨P, hP_proj, hP_tr, hP_sum⟩ := exists_four_projections_by_recipe k hk
  obtain ⟨U, hU⟩ := unitary_intertwiner_four_projections_canonical hP_proj hP_sum
  exact ⟨P, U, hP_proj, hP_tr, hP_sum, isProjectionSumFamily_of_four_projections hP_proj hP_sum,
    hU, robustlySelfTests_canonicalProjSum _ (four_over_sub_mem_krsSpectrumSet k)⟩

/-- Conjugate a `QuantumStrategy` along local unitary equivalences `eA`, `eB`. -/
def isoStrategy {nA nB kA kB dA' dB' : ℕ} (S : QuantumStrategy nA nB kA kB)
    (eA : ℂ^[S.dimA] ≃ₗᵢ[ℂ] ℂ^[dA']) (eB : ℂ^[S.dimB] ≃ₗᵢ[ℂ] ℂ^[dB']) :
    QuantumStrategy nA nB kA kB where
  dimA := dA'; dimB := dB'; state := tpIso eA.toLinearIsometry eB.toLinearIsometry S.state
  norm_state := by rw [LinearIsometry.norm_map, S.norm_state]
  measA v i := eA.toLinearIsometry.toContinuousLinearMap ∘L S.measA v i ∘L
    eA.symm.toLinearIsometry.toContinuousLinearMap
  measB w j := eB.toLinearIsometry.toContinuousLinearMap ∘L S.measB w j ∘L
    eB.symm.toLinearIsometry.toContinuousLinearMap
  isPositive_measA v i := isPositive_conj_iso eA (S.isPositive_measA v i)
  isPositive_measB w j := isPositive_conj_iso eB (S.isPositive_measB w j)
  sum_measA v := sum_conj_iso_eq_one eA (S.sum_measA v)
  sum_measB w := sum_conj_iso_eq_one eB (S.sum_measB w)

/-- Conjugating a strategy by local unitary equivalences yields a mutual exact local dilation
(`isoStrategy` on the left). -/
theorem isoStrategy_isLocalDilation_left {nA nB kA kB dA' dB' : ℕ}
    (S : QuantumStrategy nA nB kA kB) (eA : ℂ^[S.dimA] ≃ₗᵢ[ℂ] ℂ^[dA'])
    (eB : ℂ^[S.dimB] ≃ₗᵢ[ℂ] ℂ^[dB']) : IsLocalDilation (isoStrategy S eA eB) S :=
  isLocalDilation_isoStrategy_core S (isoStrategy S eA eB) eA eB rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Conjugating a strategy by local unitary equivalences yields a mutual exact local dilation
(`isoStrategy` on the right). -/
theorem isoStrategy_isLocalDilation_right {nA nB kA kB dA' dB' : ℕ}
    (S : QuantumStrategy nA nB kA kB) (eA : ℂ^[S.dimA] ≃ₗᵢ[ℂ] ℂ^[dA'])
    (eB : ℂ^[S.dimB] ≃ₗᵢ[ℂ] ℂ^[dB']) : IsLocalDilation S (isoStrategy S eA eB) := by
  refine isLocalDilation_isoStrategy_core (isoStrategy S eA eB) S eA.symm eB.symm ?_
    (fun v i ↦ ContinuousLinearMap.ext fun x ↦ by
      change S.measA v i x = eA.symm (eA (S.measA v i (eA.symm (eA.symm.symm x))))
      rw [eA.symm.apply_symm_apply, eA.symm_apply_apply])
    (fun w j ↦ ContinuousLinearMap.ext fun y ↦ by
      change S.measB w j y = eB.symm (eB (S.measB w j (eB.symm (eB.symm.symm y))))
      rw [eB.symm.apply_symm_apply, eB.symm_apply_apply])
  change tpIso eA.symm.toLinearIsometry eB.symm.toLinearIsometry
    (tpIso eA.toLinearIsometry eB.toLinearIsometry S.state) = S.state
  induction S.state using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul a b =>
    simp only [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
      LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      eA.symm_apply_apply, eB.symm_apply_apply]

/-- Local unitary conjugation preserves the induced quantum correlation. -/
theorem isoStrategy_correlation {nA nB kA kB dA' dB' : ℕ} (S : QuantumStrategy nA nB kA kB)
    (eA : ℂ^[S.dimA] ≃ₗᵢ[ℂ] ℂ^[dA']) (eB : ℂ^[S.dimB] ≃ₗᵢ[ℂ] ℂ^[dB']) :
    (isoStrategy S eA eB).correlation = S.correlation :=
  (correlation_eq_of_isLocalDilation (isoStrategy_isLocalDilation_left S eA eB)).symm

/-- Local unitary conjugation preserves robust self-testing. -/
theorem robustlySelfTests_isoStrategy {nA nB kA kB dA' dB' : ℕ} {p_tilde : Corr[nA, nB, kA, kB]}
    {S : QuantumStrategy nA nB kA kB} (h : RobustlySelfTests p_tilde S)
    (eA : ℂ^[S.dimA] ≃ₗᵢ[ℂ] ℂ^[dA']) (eB : ℂ^[S.dimB] ≃ₗᵢ[ℂ] ℂ^[dB']) :
    RobustlySelfTests p_tilde (isoStrategy S eA eB) :=
  robustlySelfTests_of_isLocalDilation (isoStrategy_isLocalDilation_left S eA eB)
    (isoStrategy_correlation S eA eB) h

/-- Transport a `QuantumStrategy` along dimension equalities `S.dimA = dA'` and `S.dimB = dB'`. -/
def transportStrategy {nA nB kA kB dA' dB' : ℕ} (S : QuantumStrategy nA nB kA kB)
    (hA : S.dimA = dA') (hB : S.dimB = dB') : QuantumStrategy nA nB kA kB :=
  isoStrategy S ((eFun[S.dimA]).equiv (eFun[dA']) (finCongr hA))
    ((eFun[S.dimB]).equiv (eFun[dB']) (finCongr hB))

/-- Dimension transport preserves the induced quantum correlation. -/
theorem transportStrategy_correlation {nA nB kA kB dA' dB' : ℕ}
    (S : QuantumStrategy nA nB kA kB) (hA : S.dimA = dA') (hB : S.dimB = dB') :
    (transportStrategy S hA hB).correlation = S.correlation := isoStrategy_correlation S _ _

/-- Dimension transport preserves robust self-testing. -/
theorem robustlySelfTests_transportStrategy {nA nB kA kB dA' dB' : ℕ}
    {p_tilde : Corr[nA, nB, kA, kB]} {S : QuantumStrategy nA nB kA kB}
    (h : RobustlySelfTests p_tilde S) (hA : S.dimA = dA') (hB : S.dimB = dB') :
    RobustlySelfTests p_tilde (transportStrategy S hA hB) := robustlySelfTests_isoStrategy h _ _

/-- Canonical 4-input 2-output quantum strategy with `dimA = dimB = d` and
`state = maxEntangledState d` for any odd `d ≥ 3`. -/
@[expose] def oddMaxEntangledStrategy (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    QuantumStrategy 4 4 2 2 :=
  let hx := four_over_sub_mem_krsSpectrumSet (d / 2)
  let S_tilde := canonicalProjSumStrategy (show 3 ≤ 4 by omega) hx
  have hdimA : S_tilde.dimA = d := by
    rw [canonicalProjSumStrategy_dimA, krsDen_krsIndex_four]; rcases hodd with ⟨m, rfl⟩; omega
  have hdimB : S_tilde.dimB = d := by
    rw [canonicalProjSumStrategy_dimB, krsDen_krsIndex_four]; rcases hodd with ⟨m, rfl⟩; omega
  let eA := (eFun[S_tilde.dimA]).equiv (eFun[d]) (finCongr hdimA)
  let eB := (eFun[S_tilde.dimB]).equiv (eFun[d]) (finCongr hdimB)
  have hadj : ∀ {d₁ d₂ : ℕ} (e : ℂ^[d₁] ≃ₗᵢ[ℂ] ℂ^[d₂]),
      e.symm.toLinearIsometry.toContinuousLinearMap =
        e.toLinearIsometry.toContinuousLinearMap.adjoint := fun {d₁ d₂} e ↦ by
    apply ContinuousLinearMap.ext; intro y; apply ext_inner_left ℂ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right]; change ⟪x, e.symm y⟫_ℂ = ⟪e x, y⟫_ℂ
    rw [← e.inner_map_map x (e.symm y), e.apply_symm_apply]
  have hsum : ∀ {d₁ d₂ : ℕ} (e : ℂ^[d₁] ≃ₗᵢ[ℂ] ℂ^[d₂]) (f : Fin 2 → ℂ^[d₁] →L[ℂ] ℂ^[d₁]),
      ∑ i, f i = 1 → ∑ i, e.toLinearIsometry.toContinuousLinearMap ∘L f i ∘L
        e.symm.toLinearIsometry.toContinuousLinearMap = 1 := fun {d₁ d₂} e f hf ↦
    ContinuousLinearMap.ext fun x ↦ by
      have h := congrArg (fun T : ℂ^[d₁] →L[ℂ] ℂ^[d₁] ↦ e (T (e.symm x))) hf
      rw [one_apply_eq_self, e.apply_symm_apply, sum_apply, map_sum] at h
      simpa [sum_apply, ContinuousLinearMap.comp_apply] using h
  { dimA := d, dimB := d, state := maxEntangledState d
    norm_state := norm_maxEntangledState (by omega)
    measA := fun v i ↦ eA.toLinearIsometry.toContinuousLinearMap ∘L S_tilde.measA v i ∘L
      eA.symm.toLinearIsometry.toContinuousLinearMap
    measB := fun w j ↦ eB.toLinearIsometry.toContinuousLinearMap ∘L S_tilde.measB w j ∘L
      eB.symm.toLinearIsometry.toContinuousLinearMap
    isPositive_measA := fun v i ↦ (hadj eA).symm ▸ (S_tilde.isPositive_measA v i).conj_adjoint _
    isPositive_measB := fun w j ↦ (hadj eB).symm ▸ (S_tilde.isPositive_measB w j).conj_adjoint _
    sum_measA := fun v ↦ hsum eA _ (S_tilde.sum_measA v)
    sum_measB := fun w ↦ hsum eB _ (S_tilde.sum_measB w) }

/-- Alice's local dimension of `oddMaxEntangledStrategy d hd hodd` is `d`. -/
theorem oddMaxEntangledStrategy_dimA (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (oddMaxEntangledStrategy d hd hodd).dimA = d := rfl

/-- Bob's local dimension of `oddMaxEntangledStrategy d hd hodd` is `d`. -/
theorem oddMaxEntangledStrategy_dimB (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (oddMaxEntangledStrategy d hd hodd).dimB = d := rfl

/-- The shared state of `oddMaxEntangledStrategy d hd hodd` is `maxEntangledState d`. -/
theorem oddMaxEntangledStrategy_state (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    (oddMaxEntangledStrategy d hd hodd).state = maxEntangledState d := rfl

/-- **Corollary 7.2 (`\label{cor:robust-self-test-max-ent}`, L869–871 & Intro L82–84)**: for
every odd dimension `d ≥ 3`, the maximally entangled state `φ_d` is robustly self-tested by a
synchronous quantum correlation with 4 inputs and 2 outputs. -/
theorem robustlySelfTests_maxEntangled_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    (oddMaxEntangledStrategy d hd hodd).correlation ∈ SynchronousQuantumCorrelations 4 2 ∧
      RobustlySelfTests (oddMaxEntangledStrategy d hd hodd).correlation
        (oddMaxEntangledStrategy d hd hodd) := by
  let hx := four_over_sub_mem_krsSpectrumSet (d / 2)
  let S_tilde := canonicalProjSumStrategy (show 3 ≤ 4 by omega) hx
  have hdimA : S_tilde.dimA = d := by
    rw [canonicalProjSumStrategy_dimA, krsDen_krsIndex_four]; rcases hodd with ⟨m, rfl⟩; omega
  have hdimB : S_tilde.dimB = d := by
    rw [canonicalProjSumStrategy_dimB, krsDen_krsIndex_four]; rcases hodd with ⟨m, rfl⟩; omega
  let eA := (eFun[S_tilde.dimA]).equiv (eFun[d]) (finCongr hdimA)
  let eB := (eFun[S_tilde.dimB]).equiv (eFun[d]) (finCongr hdimB)
  have hst : tpIso eA.toLinearIsometry eB.toLinearIsometry S_tilde.state =
      (oddMaxEntangledStrategy d hd hodd).state := by
    change tpIso eA.toLinearIsometry eB.toLinearIsometry
      (maxEntangledState (krsDen 4 (krsIndex (show 3 ≤ 4 by omega) hx))) = maxEntangledState d
    exact tpIso_finCongr_maxEntangledState hdimA
  have hdil : IsLocalDilation (oddMaxEntangledStrategy d hd hodd) S_tilde :=
    isLocalDilation_isoStrategy_core S_tilde (oddMaxEntangledStrategy d hd hodd) eA eB hst
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hcorr : (oddMaxEntangledStrategy d hd hodd).correlation =
      canonicalProjSumCorrelation (show 3 ≤ 4 by omega) hx :=
    (correlation_eq_of_isLocalDilation hdil).symm.trans (canonicalProjSumStrategy_correlation _ hx)
  have hrob := robustlySelfTests_of_isLocalDilation hdil
    (hcorr.trans (canonicalProjSumStrategy_correlation _ hx).symm)
    (robustlySelfTests_canonicalProjSum _ hx)
  rw [hcorr]; exact ⟨mem_synchronousQuantumCorrelations_canonicalProjSumCorrelation _ hx, hrob⟩

/-- **Corollary 7.3 (L873–875 & Intro L90–92)**: for any `k : ℕ`, there exist four projections of
rank `k` which can be robustly self-tested by quantum correlations with 4 inputs and 2 outputs. -/
theorem robustlySelfTests_four_projections_rank_k (k : ℕ) :
    ∃ (d : ℕ) (_ : 0 < d) (p_tilde : Corr[4, 4, 2, 2]) (S_tilde : QuantumStrategy 4 4 2 2),
      p_tilde ∈ SynchronousQuantumCorrelations 4 2 ∧
      S_tilde.dimA = d ∧ S_tilde.dimB = d ∧
      (∀ v : Fin 4, IsStarProjection (clmToMatrix (S_tilde.measA v 0)) ∧
        (clmToMatrix (S_tilde.measA v 0)).trace = k ∧
        LinearMap.rank (S_tilde.measA v 0).toLinearMap = k) ∧
      RobustlySelfTests p_tilde S_tilde := by
  obtain ⟨hdimA, hdimB, hrk, _, hsync, hrob⟩ := robustlySelfTests_four_projections k
  exact ⟨2 * k + 1, by omega, _, _, hsync, hdimA, hdimB, hrk, hrob⟩

end FourProjectionsCorollaries

end Papers.arxiv_2103_01729
