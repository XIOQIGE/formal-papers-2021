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

public import Papers.arxiv_2103_01729.DensityStrategies
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Extremality of Canonical Projection-Sum Correlations (`§7`)

Formalizes the extremality theorem in Section 7 (`\label{sec:implications}`, L886) of Laura
Mančinska, Jitendra Prakash, and Christopher Schafhauser, *"Constant-sized robust self-tests for
states and measurements of unbounded dimension"* (`arXiv:2103.01729v1`), proving that
`p̃_{n, x}` is an extreme point of `QuantumCorrelations n n 2 2` for all `n ≥ 3` and `x ∈ Λ_n`
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.01729».canonicalProjSumCorrelation_mem_extremePoints`: extremality of
  `p̃_{n, x}` in `QuantumCorrelations n n 2 2` (`§7`, L886).

## Source correspondence & errata

`Self-testing_v17_arxiv_v1.tex` (`arXiv:2103.01729v1`),
Section 7 (`\label{sec:implications}`, L886). Errata: None.
-/

public noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix TensorProduct

namespace Papers.arxiv_2103_01729

open InnerProductSpace CStarAlgebra

local notation "ℂ^[" d "]" => EuclideanSpace ℂ (Fin d)
local notation "idCLM[" d "]" => (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
local notation "tpL" => TensorProduct.mapL
local notation "tpIso" => TensorProduct.mapIsometry
local notation "eFun[" d "]" => EuclideanSpace.basisFun (Fin d) ℂ

section PrivateHelpers

private lemma tpL_sub_left {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A₁ A₂ : HA →L[ℂ] HA) (B : HB →L[ℂ] HB) :
    tpL (A₁ - A₂) B = tpL A₁ B - tpL A₂ B := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.sub_tmul]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sub_right {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (A : HA →L[ℂ] HA) (B₁ B₂ : HB →L[ℂ] HB) :
    tpL A (B₁ - B₂) = tpL A B₁ - tpL A B₂ := ContinuousLinearMap.ext fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp [TensorProduct.tmul_sub]
  | add _ _ h₁ h₂ => simp only [map_add, sub_apply, h₁, h₂]

private lemma tpL_sum_left {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : ι → HA →L[ℂ] HA)
    (B : HB →L[ℂ] HB) : tpL (∑ i ∈ s, A i) B = ∑ i ∈ s, tpL (A i) B := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, TensorProduct.mapL_add_left, ih]

private lemma tpL_sum_right {ι HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] (s : Finset ι) (A : HA →L[ℂ] HA)
    (B : ι → HB →L[ℂ] HB) : tpL A (∑ j ∈ s, B j) = ∑ j ∈ s, tpL A (B j) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, TensorProduct.mapL_add_right, ih]

private lemma tpL_one_one {HA HB : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] :
    tpL (1 : HA →L[ℂ] HA) (1 : HB →L[ℂ] HB) = 1 := TensorProduct.mapL_id_id

private lemma tp_inner_sum {ι H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (s : Finset ι) (x : H₁ ⊗[ℂ] H₂)
    (f : ι → H₁ ⊗[ℂ] H₂) : ⟪x, ∑ i ∈ s, f i⟫_ℂ = ∑ i ∈ s, ⟪x, f i⟫_ℂ := inner_sum s f x

private lemma finiteDimensional_of_tensorProduct_left {d : ℕ} (hd : 0 < d) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (U : H ≃ₗᵢ[ℂ] ℂ^[d] ⊗[ℂ] K) :
    FiniteDimensional ℂ K := by
  let e₀ : ℂ^[d] := eFun[d] ⟨0, hd⟩
  have he₀ : ‖e₀‖ ≠ 0 := by rw [(eFun[d]).orthonormal.1 ⟨0, hd⟩]; exact one_ne_zero
  have _ : FiniteDimensional ℂ (ℂ^[d] ⊗[ℂ] K) := U.toLinearEquiv.finiteDimensional
  let emb : K →ₗ[ℂ] ℂ^[d] ⊗[ℂ] K :=
    ⟨⟨fun k ↦ e₀ ⊗ₜ[ℂ] k, TensorProduct.tmul_add e₀⟩, fun c k ↦ TensorProduct.tmul_smul c e₀ k⟩
  exact FiniteDimensional.of_injective emb ((injective_iff_map_eq_zero emb).2 fun k hk ↦ by
    have hn0 : ‖e₀ ⊗ₜ[ℂ] k‖ = 0 := by rw [show e₀ ⊗ₜ[ℂ] k = 0 from hk, norm_zero]
    rwa [TensorProduct.norm_tmul, mul_eq_zero, or_iff_right he₀, norm_eq_zero] at hn0)

private lemma swapMid_tpIso_tmul {HA₁ HA₂ HB₁ HB₂ KA KB : Type*}
    [NormedAddCommGroup HA₁] [InnerProductSpace ℂ HA₁] [NormedAddCommGroup HA₂]
    [InnerProductSpace ℂ HA₂] [NormedAddCommGroup HB₁] [InnerProductSpace ℂ HB₁]
    [NormedAddCommGroup HB₂] [InnerProductSpace ℂ HB₂] [NormedAddCommGroup KA]
    [InnerProductSpace ℂ KA] [NormedAddCommGroup KB] [InnerProductSpace ℂ KB]
    (UA : HA₁ →ₗᵢ[ℂ] HA₂ ⊗[ℂ] KA) (UB : HB₁ →ₗᵢ[ℂ] HB₂ ⊗[ℂ] KB)
    {A₁ : HA₁ →L[ℂ] HA₁} {A₂ : HA₂ →L[ℂ] HA₂} {B₁ : HB₁ →L[ℂ] HB₁} {B₂ : HB₂ →L[ℂ] HB₂}
    {a : HA₁} {b : HB₁} (hA : UA (A₁ a) = tpL A₂ (1 : KA →L[ℂ] KA) (UA a))
    (hB : UB (B₁ b) = tpL B₂ (1 : KB →L[ℂ] KB) (UB b)) :
    tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB (tpL A₁ B₁ (a ⊗ₜ[ℂ] b))) = tpL (tpL A₂ B₂)
      (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB))
      (tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB (a ⊗ₜ[ℂ] b))) := by
  rw [TensorProduct.mapL_tmul, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul,
    LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap, hA, hB]
  change tensorSwapMid HA₂ KA HB₂ KB
      ((tpL A₂ (1 : KA →L[ℂ] KA) (UA a)) ⊗ₜ[ℂ] (tpL B₂ (1 : KB →L[ℂ] KB) (UB b))) =
    tpL (tpL A₂ B₂) (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB))
      (tensorSwapMid HA₂ KA HB₂ KB ((UA a) ⊗ₜ[ℂ] (UB b)))
  induction UA a using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul _ _ => induction UB b using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul _ _ => simp only [TensorProduct.mapL_tmul, one_apply_eq_self, tensorSwapMid_tmul]

private lemma swapMid_tpIso_tensorL {HA₁ HA₂ HB₁ HB₂ KA KB : Type*}
    [NormedAddCommGroup HA₁] [InnerProductSpace ℂ HA₁] [NormedAddCommGroup HA₂]
    [InnerProductSpace ℂ HA₂] [NormedAddCommGroup HB₁] [InnerProductSpace ℂ HB₁]
    [NormedAddCommGroup HB₂] [InnerProductSpace ℂ HB₂] [NormedAddCommGroup KA]
    [InnerProductSpace ℂ KA] [NormedAddCommGroup KB] [InnerProductSpace ℂ KB]
    (UA : HA₁ →ₗᵢ[ℂ] HA₂ ⊗[ℂ] KA) (UB : HB₁ →ₗᵢ[ℂ] HB₂ ⊗[ℂ] KB)
    {A₁ : HA₁ →L[ℂ] HA₁} {A₂ : HA₂ →L[ℂ] HA₂} {B₁ : HB₁ →L[ℂ] HB₁} {B₂ : HB₂ →L[ℂ] HB₂}
    (hA : ∀ x : HA₁, UA (A₁ x) = tpL A₂ (1 : KA →L[ℂ] KA) (UA x))
    (hB : ∀ y : HB₁, UB (B₁ y) = tpL B₂ (1 : KB →L[ℂ] KB) (UB y)) (ψ : HA₁ ⊗[ℂ] HB₁) :
    tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB (tpL A₁ B₁ ψ)) = tpL (tpL A₂ B₂)
      (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) (tensorSwapMid HA₂ KA HB₂ KB (tpIso UA UB ψ)) := by
  induction ψ using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul a b => exact swapMid_tpIso_tmul UA UB (hA a) (hB b)

private lemma inner_map_re_of_norm_sub {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (f : E → E') (hsub : ∀ a b, f (a - b) = f a - f b) (hnorm : ∀ a, ‖f a‖ = ‖a‖)
    (x y : E) : (⟪f x, f y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have h1 := norm_sub_sq (𝕜 := ℂ) x y; have h2 := norm_sub_sq (𝕜 := ℂ) (f x) (f y)
  rw [← hsub, hnorm, hnorm, hnorm, RCLike.re_to_complex] at h2
  rw [RCLike.re_to_complex] at h1; linarith

private lemma inner_map_of_sub_smul_norm {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (f : E → E') (hsub : ∀ a b, f (a - b) = f a - f b)
    (hsmul : ∀ (c : ℂ) a, f (c • a) = c • f a) (hnorm : ∀ a, ‖f a‖ = ‖a‖) (x y : E) :
    ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
  refine Complex.ext (inner_map_re_of_norm_sub f hsub hnorm x y) ?_
  have him := inner_map_re_of_norm_sub f hsub hnorm (Complex.I • x) y
  rw [hsmul, inner_smul_left, inner_smul_left] at him
  simpa [Complex.conj_I, Complex.mul_re] using him

private lemma tensorSwapMid_inner_map {H₁ K₁ H₂ K₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] (x y : (H₁ ⊗[ℂ] K₁) ⊗[ℂ] (H₂ ⊗[ℂ] K₂)) :
    ⟪tensorSwapMid H₁ K₁ H₂ K₂ x, tensorSwapMid H₁ K₁ H₂ K₂ y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_map_of_sub_smul_norm _ (fun _ _ ↦ (tensorSwapMid H₁ K₁ H₂ K₂).map_sub _ _)
    (fun _ _ ↦ (tensorSwapMid H₁ K₁ H₂ K₂).map_smul _ _) (tensorSwapMid H₁ K₁ H₂ K₂).norm_map x y

private lemma tpIso_inner_map {H₁ H₂ H₁' H₂' : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [NormedAddCommGroup H₂']
    [InnerProductSpace ℂ H₂'] (f : H₁ →ₗᵢ[ℂ] H₁') (g : H₂ →ₗᵢ[ℂ] H₂') (x y : H₁ ⊗[ℂ] H₂) :
    ⟪tpIso f g x, tpIso f g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_map_of_sub_smul_norm _ (fun _ _ ↦ (tpIso f g).map_sub _ _)
    (fun _ _ ↦ (tpIso f g).map_smul _ _) (tpIso f g).norm_map x y

private lemma sync_sumB_eq_of_sumA_eq {n dA dB : ℕ} {x : ℝ} {ψ : ℂ^[dA] ⊗[ℂ] ℂ^[dB]}
    {E : Fin n → ℂ^[dA] →L[ℂ] ℂ^[dA]} {F : Fin n → ℂ^[dB] →L[ℂ] ℂ^[dB]}
    (hsync : ∀ v : Fin n, tpL (E v) idCLM[dB] ψ = tpL idCLM[dA] (F v) ψ)
    (hA : tpL ((∑ v : Fin n, E v) - (x : ℂ) • idCLM[dA]) idCLM[dB] ψ = 0) :
    tpL idCLM[dA] ((∑ w : Fin n, F w) - (x : ℂ) • idCLM[dB]) ψ = 0 := by
  rw [tpL_sub_right, sub_apply, tpL_sum_right, sum_apply,
    show (∑ w : Fin n, tpL idCLM[dA] (F w) ψ) = tpL (∑ v : Fin n, E v) idCLM[dB] ψ from by
      rw [tpL_sum_left, sum_apply]; exact Finset.sum_congr rfl fun w _ ↦ (hsync w).symm,
    TensorProduct.mapL_smul_right, smul_apply, tpL_one_one, one_apply_eq_self]
  rwa [tpL_sub_left, sub_apply, TensorProduct.mapL_smul_left, smul_apply,
    tpL_one_one, one_apply_eq_self] at hA

private lemma corr_eq_of_zero_zero_of_sync {n : ℕ} (S₁ S₂ : QuantumStrategy n n 2 2)
    (hsyn₁ : IsSynchronousCorrelation S₁.correlation)
    (hsyn₂ : IsSynchronousCorrelation S₂.correlation)
    (h00 : ∀ v w : Fin n, S₁.correlation v w 0 0 = S₂.correlation v w 0 0) :
    S₁.correlation = S₂.correlation := by
  ext v w i j
  have hmA₁ : S₁.marginalA v 0 = S₁.correlation v v 0 0 := by
    rw [S₁.marginalA_eq_sum v v 0, Fin.sum_univ_two,
      isSynchronousCorrelation_iff.mp hsyn₁ v 0 1 (by decide), add_zero]
  have hmB₁ : S₁.marginalB w 0 = S₁.correlation w w 0 0 := by
    rw [S₁.marginalB_eq_sum w w 0, Fin.sum_univ_two,
      isSynchronousCorrelation_iff.mp hsyn₁ w 1 0 (by decide), add_zero]
  have hmA₂ : S₂.marginalA v 0 = S₂.correlation v v 0 0 := by
    rw [S₂.marginalA_eq_sum v v 0, Fin.sum_univ_two,
      isSynchronousCorrelation_iff.mp hsyn₂ v 0 1 (by decide), add_zero]
  have hmB₂ : S₂.marginalB w 0 = S₂.correlation w w 0 0 := by
    rw [S₂.marginalB_eq_sum w w 0, Fin.sum_univ_two,
      isSynchronousCorrelation_iff.mp hsyn₂ w 1 0 (by decide), add_zero]
  have hsA₁ := S₁.marginalA_eq_sum v w 0; rw [Fin.sum_univ_two] at hsA₁
  have hsB₁ := S₁.marginalB_eq_sum v w 0; rw [Fin.sum_univ_two] at hsB₁
  have htot₁ := S₁.sum_correlation_eq_one v w; simp only [Fin.sum_univ_two] at htot₁
  have hsA₂ := S₂.marginalA_eq_sum v w 0; rw [Fin.sum_univ_two] at hsA₂
  have hsB₂ := S₂.marginalB_eq_sum v w 0; rw [Fin.sum_univ_two] at hsB₂
  have htot₂ := S₂.sum_correlation_eq_one v w; simp only [Fin.sum_univ_two] at htot₂
  have hvw := h00 v w; have hvv := h00 v v; have hww := h00 w w
  fin_cases i <;> fin_cases j <;> dsimp <;> linarith

private lemma fullSchmidt_diag_le_and_eq {n : ℕ} {x : ℝ} (hn : 3 ≤ n) (hx : x ∈ krsSpectrumSet n)
    (T : QuantumStrategy n n 2 2) (hdim : T.dimA = T.dimB) (hfull : IsFullSchmidtRank T.state)
    (hsyn : IsSynchronousCorrelation T.correlation)
    (hA0 : tpL ((∑ v : Fin n, T.measA v 0) - (x : ℂ) • idCLM[T.dimA]) idCLM[T.dimB] T.state = 0) :
    (∑ v : Fin n, T.correlation v v 0 0 ≤ x) ∧
      (∑ v : Fin n, T.correlation v v 0 0 = x →
        T.correlation = canonicalProjSumCorrelation hn hx) := by
  rcases T with ⟨r, dB, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩
  dsimp only at hdim hfull hsyn hA0; subst hdim
  let T₀ : QuantumStrategy n n 2 2 := ⟨r, r, ψ, hψ_norm, measA, measB, hmA, hmB, hsA, hsB⟩
  have hA_sum : ∑ v : Fin n, measA v 0 = (x : ℂ) • idCLM[r] :=
    sub_eq_zero.mp ((isFullSchmidtRank_iff_tensorLeft_eq_zero_iff ψ).mp hfull _ hA0)
  have hB_sum : ∑ w : Fin n, measB w 0 = (x : ℂ) • idCLM[r] := by
    have hB0 := sync_sumB_eq_of_sumA_eq (fun w ↦ (synchronous_proj_strat hsyn).1 w 0) hA0
    have hdefB := ((stateSeminorm_reducedDensity_definiteness_iff_isFullSchmidtRank ψ).mpr hfull).2
    have hmat0 := hdefB (clmToMatrix ((∑ w : Fin n, measB w 0) - (x : ℂ) • idCLM[r]))
      (by rw [stateSeminorm_reducedDensityRight_clm, hB0, norm_zero])
    exact sub_eq_zero.mp (by rw [← matrixToCLM_clmToMatrix (_ - _), hmat0, matrixToCLM_zero])
  obtain ⟨_, hPA, hPB, _⟩ := (synchronous_proj_strat hsyn).2.2.2 hfull
  let d := krsDen n (krsIndex hn hx); have hd : 0 < d := (krsIndex_spec hn hx).2.2.1
  let P0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun v ↦ matrixToCLM (canonicalProjSumMatrices hn hx v)
  let Q0 : Fin n → ℂ^[d] →L[ℂ] ℂ^[d] := fun w ↦ matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ
  obtain ⟨KA, _, _, _, UA, hUA⟩ := krs_decomp_arbitrary_canonical hn hx
    (canonicalProjSumMatrices hn hx) (canonicalProjSumMatrices_isStarProjection hn hx)
    (canonicalProjSumMatrices_sum hn hx) (fun v ↦ measA v 0) ⟨fun v ↦ hPA v 0, hA_sum⟩
  obtain ⟨KB, _, _, _, UB, hUB⟩ := krs_decomp_arbitrary_canonical hn hx
    (fun w ↦ (canonicalProjSumMatrices hn hx w)ᵀ)
    (canonicalProjSumMatrices_transpose_isStarProjection hn hx)
    (canonicalProjSumMatrices_transpose_sum hn hx) (fun w ↦ measB w 0) ⟨fun w ↦ hPB w 0, hB_sum⟩
  have _ : FiniteDimensional ℂ KA := finiteDimensional_of_tensorProduct_left hd UA
  have _ : FiniteDimensional ℂ KB := finiteDimensional_of_tensorProduct_left hd UB
  let swap := tensorSwapMid ℂ^[d] KA ℂ^[d] KB
  let z := swap (tpIso UA.toLinearIsometry UB.toLinearIsometry ψ)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z, swap]; rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map, hψ_norm]
  let N_tilde := canonicalTensorOp (canonicalProjSumMatrices hn hx)
  have hW_inner : ∀ u₁ u₂ : ℂ^[r] ⊗[ℂ] ℂ^[r],
      ⟪swap (tpIso UA.toLinearIsometry UB.toLinearIsometry u₁),
        swap (tpIso UA.toLinearIsometry UB.toLinearIsometry u₂)⟫_ℂ = ⟪u₁, u₂⟫_ℂ := fun u₁ u₂ ↦
    (tensorSwapMid_inner_map _ _).trans
      (tpIso_inner_map UA.toLinearIsometry UB.toLinearIsometry u₁ u₂)
  have hN_exp : (⟪z, tpL N_tilde (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z⟫_ℂ).re =
      ∑ v : Fin n, T₀.correlation v v 0 0 := by
    have hact : tpL N_tilde (1 : (KA ⊗[ℂ] KB) →L[ℂ] (KA ⊗[ℂ] KB)) z =
        swap (tpIso UA.toLinearIsometry UB.toLinearIsometry
          (∑ v : Fin n, tpL (measA v 0) (measB v 0) ψ)) := by
      dsimp only [N_tilde]; rw [canonicalTensorOp_def, tpL_sum_left, sum_apply]
      change _ = swap.toLinearEquiv
        ((tpIso UA.toLinearIsometry UB.toLinearIsometry).toLinearMap
          (∑ v : Fin n, tpL (measA v 0) (measB v 0) ψ))
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun v _ ↦
        (swapMid_tpIso_tensorL UA.toLinearIsometry UB.toLinearIsometry (hUA v) (hUB v) ψ).symm
    rw [hact]; dsimp only [z]; rw [hW_inner, tp_inner_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun v _ ↦ (T₀.correlation_apply v v 0 0).symm
  obtain ⟨_, hN_pos, hN_le, _, hN_eig⟩ := max_eigenvalue_projSum_tensor hn hx
    (canonicalProjSumMatrices_isStarProjection hn hx) (canonicalProjSumMatrices_sum hn hx)
  have hfac := tensor_canonicalOp_exp_le_and_factor N_tilde hN_pos hN_le hN_eig z hz_norm hd
  refine ⟨hN_exp ▸ hfac.1, fun heq ↦ ?_⟩
  obtain ⟨ψ_junk, hjunk_norm, hz_eq⟩ := hfac.2 (hN_exp.trans heq)
  rw [← canonicalProjSumStrategy_correlation hn hx]
  refine corr_eq_of_zero_zero_of_sync T₀ (canonicalProjSumStrategy hn hx) hsyn
    (canonicalProjSumStrategy_correlation hn hx ▸
      isSynchronousCorrelation_canonicalProjSumCorrelation hn hx) fun v w ↦ ?_
  rw [T₀.correlation_apply, QuantumStrategy.correlation_apply, canonicalProjSumStrategy_state,
    canonicalProjSumStrategy_measA_zero, canonicalProjSumStrategy_measB_zero]
  have hW_00 := swapMid_tpIso_tensorL UA.toLinearIsometry UB.toLinearIsometry (hUA v) (hUB w) ψ
  have h1 : ⟪ψ, tpL (measA v 0) (measB w 0) ψ⟫_ℂ = ⟪z, tpL (tpL (P0 v) (Q0 w)) 1 z⟫_ℂ := by
    dsimp only [z, d] at hW_00 ⊢; rw [← hW_00, hW_inner]
  change (⟪ψ, tpL (measA v 0) (measB w 0) ψ⟫_ℂ).re =
    (⟪maxEntangledState d, tpL (krsCanonicalProjections n (krsIndex hn hx) v)
      (matrixToCLM (canonicalProjSumMatrices hn hx w)ᵀ) (maxEntangledState d)⟫_ℂ).re
  rw [h1, hz_eq, TensorProduct.mapL_tmul, one_apply_eq_self, TensorProduct.inner_tmul,
    show ⟪ψ_junk, ψ_junk⟫_ℂ = (‖ψ_junk‖ ^ 2 : ℂ) from by convert inner_self_eq_norm_sq_to_K ψ_junk,
    hjunk_norm]
  simp [P0, Q0, d, matrixToCLM_canonicalProjSumMatrices]

end PrivateHelpers

section Extremality

/-- **Extremality in `C_q(n, 2)` (`§7`, L886)**: for all `n ≥ 3` and `x ∈ Λ_n`, the canonical
projection-sum correlation `p̃_{n, x}` is an extreme point of `QuantumCorrelations n n 2 2`. -/
theorem canonicalProjSumCorrelation_mem_extremePoints {n : ℕ} {x : ℝ} (hn : 3 ≤ n)
    (hx : x ∈ krsSpectrumSet n) :
    canonicalProjSumCorrelation hn hx ∈ (QuantumCorrelations n n 2 2).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨mem_quantumCorrelations_iff.mpr
    ⟨canonicalProjSumStrategy hn hx, canonicalProjSumStrategy_correlation hn hx⟩, ?_⟩
  rintro p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hcomb⟩
  obtain ⟨S₁, rfl⟩ := mem_quantumCorrelations_iff.mp hp₁
  obtain ⟨S₂, rfl⟩ := mem_quantumCorrelations_iff.mp hp₂
  have hp_eq : ∀ v w i j, a * S₁.correlation v w i j + b * S₂.correlation v w i j =
      canonicalProjSumCorrelation hn hx v w i j := fun v w i j ↦
    congrFun (congrFun (congrFun (congrFun hcomb v) w) i) j
  have hsyn_of : ∀ {c : ℝ} {S : QuantumStrategy n n 2 2}, 0 < c →
      (∀ v i j, i ≠ j → c * S.correlation v v i j ≤ a * S₁.correlation v v i j +
        b * S₂.correlation v v i j) → IsSynchronousCorrelation S.correlation := by
    intro c S hc hle; rw [isSynchronousCorrelation_iff]; intro v i j hij
    have h0 := hle v i j hij
    rw [hp_eq, isSynchronousCorrelation_iff.mp
      (isSynchronousCorrelation_canonicalProjSumCorrelation hn hx) v i j hij] at h0
    exact (mul_eq_zero.mp (le_antisymm h0 (mul_nonneg hc.le (S.correlation_nonneg _ _ _ _)))
      ).resolve_left hc.ne'
  have hsyn1 : IsSynchronousCorrelation S₁.correlation := hsyn_of ha fun v i j _ ↦
    le_add_of_nonneg_right (mul_nonneg hb.le (S₂.correlation_nonneg _ _ _ _))
  have hsyn2 : IsSynchronousCorrelation S₂.correlation := hsyn_of hb fun v i j _ ↦
    le_add_of_nonneg_left (mul_nonneg ha.le (S₁.correlation_nonneg _ _ _ _))
  obtain ⟨S₁', hdim1', hfull1', _, hcorr1'⟩ := exists_fullSchmidtRank_localDilation hsyn1
  obtain ⟨S₂', hdim2', hfull2', _, hcorr2'⟩ := exists_fullSchmidtRank_localDilation hsyn2
  have hsyn1' : IsSynchronousCorrelation S₁'.correlation := hcorr1' ▸ hsyn1
  have hsyn2' : IsSynchronousCorrelation S₂'.correlation := hcorr2' ▸ hsyn2
  have hnorm_sum_0 :
      a * ‖tpL ((∑ v : Fin n, S₁'.measA v 0) - (x : ℂ) • idCLM[S₁'.dimA])
          idCLM[S₁'.dimB] S₁'.state‖ ^ 2 +
        b * ‖tpL ((∑ v : Fin n, S₂'.measA v 0) - (x : ℂ) • idCLM[S₂'.dimA])
          idCLM[S₂'.dimB] S₂'.state‖ ^ 2 = 0 := by
    rw [norm_sq_sum_measA_sub_smul_one_of_sync S₁' hsyn1' x,
      norm_sq_sum_measA_sub_smul_one_of_sync S₂' hsyn2' x, hcorr1', hcorr2']
    have h1 : a * (∑ v : Fin n, ∑ w : Fin n, S₁.correlation v w 0 0) +
        b * (∑ v : Fin n, ∑ w : Fin n, S₂.correlation v w 0 0) = x ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, hp_eq]
      exact sum_canonicalProjSumCorrelation_all hn hx
    have h2 : a * (∑ v : Fin n, S₁.correlation v v 0 0) +
        b * (∑ v : Fin n, S₂.correlation v v 0 0) = x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [hp_eq]; exact sum_canonicalProjSumCorrelation_diag hn hx
    linear_combination h1 - 2 * x * h2 + x ^ 2 * hab
  have hnn1 : 0 ≤ a * ‖tpL ((∑ v : Fin n, S₁'.measA v 0) - (x : ℂ) • idCLM[S₁'.dimA])
      idCLM[S₁'.dimB] S₁'.state‖ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hnn2 : 0 ≤ b * ‖tpL ((∑ v : Fin n, S₂'.measA v 0) - (x : ℂ) • idCLM[S₂'.dimA])
      idCLM[S₂'.dimB] S₂'.state‖ ^ 2 := mul_nonneg hb.le (sq_nonneg _)
  have hnorm1_0 : tpL ((∑ v : Fin n, S₁'.measA v 0) - (x : ℂ) • idCLM[S₁'.dimA])
      idCLM[S₁'.dimB] S₁'.state = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne'))
  have hnorm2_0 : tpL ((∑ v : Fin n, S₂'.measA v 0) - (x : ℂ) • idCLM[S₂'.dimA])
      idCLM[S₂'.dimB] S₂'.state = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne'))
  obtain ⟨hle1, heq1⟩ := fullSchmidt_diag_le_and_eq hn hx S₁' hdim1' hfull1' hsyn1' hnorm1_0
  obtain ⟨hle2, _⟩ := fullSchmidt_diag_le_and_eq hn hx S₂' hdim2' hfull2' hsyn2' hnorm2_0
  have hsum_eq : a * (∑ v : Fin n, S₁'.correlation v v 0 0) +
      b * (∑ v : Fin n, S₂'.correlation v v 0 0) = x := by
    rw [hcorr1', hcorr2', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hp_eq]; exact sum_canonicalProjSumCorrelation_diag hn hx
  have hs1_eq : ∑ v : Fin n, S₁'.correlation v v 0 0 = x := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle1 hne) ha
    have hle := mul_le_mul_of_nonneg_left hle2 hb.le
    linarith [show a * x + b * x = x by linear_combination x * hab]
  exact hcorr1'.symm.trans (heq1 hs1_eq)

end Extremality

end Papers.arxiv_2103_01729
