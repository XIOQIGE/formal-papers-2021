module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Y. Aravkin, Robert Baraldi,
   Dominique Orban, "A Proximal Quasi-Newton Trust-Region Method for Nonsmooth Regularized
   Optimization", arXiv:2103.15993, https://arxiv.org/abs/2103.15993, DOI:
   https://doi.org/10.1137/21m1409536. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15993.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Proximal Quasi-Newton Subproblem Solver and Complexity Bounds

Formalization of Section 4 (`prox-qn.tex`) of Aravkin, Baraldi, and Orban, *A Proximal
Quasi-Newton Trust-Region Method for Nonsmooth Regularized Optimization* (`arXiv:2103.15993`):

- `quadModel`, `hasFDerivAt_quadModel`, `gradient_quadModel`, `quadModel_taylor`: exact calculus
  for symmetric quadratic models $\varphi(s) = f_0 + \langle g_0, s \rangle + \frac{1}{2}
  \langle s, B s \rangle$;
- `lambdaMin` and spectral bounds for symmetric operators on finite-dimensional inner product
  spaces;
- `lem_subdiffs` (Lemma 4.1), `lem_step_bound` (Lemma 4.2), `cor_step_bound` (Corollary 4.3),
  `cor_step_bound_G` (Corollary 4.4);
- `prox_grad_fixed_point_stationary`, `model_decrease_pg`;
- `thm_prox_grad_unconstrained` (Theorem 4.5) and `thm_prox_grad_unconstrained_G` (Theorem 4.6).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2103_15993

open Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

private lemma orthonormal_inner_sum_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (c d : ι → ℝ) :
    ⟪∑ i, c i • b i, ∑ j, d j • b j⟫ = ∑ i, c i * d i := by
  classical
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
  · intro j _ hji
    rw [b.orthonormal.2 hji]
    ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_le_sqrt_avg {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℝ}
    (ha_nonneg : ∀ j < N, 0 ≤ a j) {B : ℝ}
    (hsum : ∑ j ∈ Finset.range N, (a j) ^ 2 ≤ B) :
    ∃ j < N, a j ≤ Real.sqrt (B / N) := by
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image (Finset.range N) a hne
  have hj₀_lt : j₀ < N := Finset.mem_range.mp hj₀_mem
  have hsq_min : ∀ j ∈ Finset.range N, (a j₀) ^ 2 ≤ (a j) ^ 2 := fun j hj ↦ by
    have h1 : 0 ≤ a j₀ := ha_nonneg j₀ hj₀_lt
    have h2 : a j₀ ≤ a j := hj₀_min j hj
    nlinarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hbound : (N : ℝ) * (a j₀) ^ 2 ≤ B := by
    calc (N : ℝ) * (a j₀) ^ 2
        = ∑ _j ∈ Finset.range N, (a j₀) ^ 2 := by simp
      _ ≤ ∑ j ∈ Finset.range N, (a j) ^ 2 := Finset.sum_le_sum hsq_min
      _ ≤ B := hsum
  have hdiv : (a j₀) ^ 2 ≤ B / N := (le_div_iff₀' hN_pos).mpr hbound
  refine ⟨j₀, hj₀_lt, ?_⟩
  rw [← Real.sqrt_sq (ha_nonneg j₀ hj₀_lt)]
  exact Real.sqrt_le_sqrt hdiv

private lemma inf'_le_of_exists_lt {N : ℕ} (hN : 1 ≤ N) {a : ℕ → ℝ} {c : ℝ}
    (hex : ∃ j < N, a j ≤ c) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega)) a ≤ c := by
  obtain ⟨j, hj, hle⟩ := hex
  exact (Finset.inf'_le a (Finset.mem_range.mpr hj)).trans hle

private lemma proxGradSeq_low_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {ψ : E → EReal}
    {ν φψ_low : ℝ} {s : ℕ → E}
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq φ ψ ν s)
    (hlow : ∀ u : E, (φψ_low : EReal) ≤ (φ u : EReal) + ψ u) (j : ℕ) :
    φψ_low ≤ φ (s j) + (ψ (s j)).toReal := by
  have hj_top : ψ (s j) ≠ ⊤ := proxGradSeq_psi_ne_top hψ0 hs j
  have hj_bot : ψ (s j) ≠ ⊥ := by
    have hmem := isProxGradSeq_apply hs j
    have hbot : moreauEnv ψ ν (s j - ν • gradient φ (s j)) ≠ ⊥ := (mem_proxMap_iff.mp hmem).1
    intro hb
    have hle : moreauEnv ψ ν (s j - ν • gradient φ (s j)) ≤
        VariationalAnalysis.highOrderProxObj ψ 2 ν (s j - ν • gradient φ (s j)) (s j) := by
      rw [moreauEnv_def]
      exact VariationalAnalysis.highOrderMoreauEnv_le ψ 2 ν _ _
    rw [VariationalAnalysis.highOrderProxObj_apply, hb, EReal.bot_add] at hle
    exact hbot (le_antisymm hle bot_le)
  have hl := hlow (s j)
  rw [← EReal.coe_toReal hj_top hj_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hl
  exact hl

public section

/-! ### Quadratic model calculus and spectral bounds -/

section QuadModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Symmetric quadratic model (`eq:varphi-qn`):
$\varphi(s) = f_0 + \langle g_0, s \rangle + \frac{1}{2} \langle s, B s \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def quadModel (f₀ : ℝ) (g₀ : E) (B : E →L[ℝ] E) (s : E) : ℝ :=
  f₀ + ⟪g₀, s⟫ + (1 / 2) * ⟪s, B s⟫

theorem quadModel_def (f₀ : ℝ) (g₀ : E) (B : E →L[ℝ] E) (s : E) :
    quadModel f₀ g₀ B s = f₀ + ⟪g₀, s⟫ + (1 / 2) * ⟪s, B s⟫ := by rfl

@[simp]
theorem quadModel_zero (f₀ : ℝ) (g₀ : E) (B : E →L[ℝ] E) :
    quadModel f₀ g₀ B 0 = f₀ := by
  simp [quadModel_def]

theorem contDiff_quadModel (f₀ : ℝ) (g₀ : E) (B : E →L[ℝ] E) :
    ContDiff ℝ 1 (quadModel f₀ g₀ B) := by
  have h1 : ContDiff ℝ 1 (fun _ : E ↦ f₀) := contDiff_const
  have h2 : ContDiff ℝ 1 (fun s : E ↦ ⟪g₀, s⟫) := (innerSL ℝ g₀).contDiff
  have h3 : ContDiff ℝ 1 (fun s : E ↦ (1 / 2 : ℝ) * ⟪s, B s⟫) :=
    contDiff_const.mul (contDiff_id.inner ℝ B.contDiff)
  change ContDiff ℝ 1 (fun s ↦ f₀ + ⟪g₀, s⟫ + (1 / 2 : ℝ) * ⟪s, B s⟫)
  exact (h1.add h2).add h3

/-- Fréchet derivative of a symmetric quadratic model:
$D\varphi(s) = \langle g_0 + B s, \cdot \rangle$. -/
theorem hasFDerivAt_quadModel (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) (s : E) :
    HasFDerivAt (quadModel f₀ g₀ B) (innerSL ℝ (g₀ + B s)) s := by
  have h1 : HasFDerivAt (fun _ : E ↦ f₀) (0 : E →L[ℝ] ℝ) s := hasFDerivAt_const f₀ s
  have h2 : HasFDerivAt (fun u : E ↦ ⟪g₀, u⟫) (innerSL ℝ g₀) s := (innerSL ℝ g₀).hasFDerivAt
  have hquad : HasFDerivAt (fun u : E ↦ ⟪u, B u⟫) ((2 : ℝ) • innerSL ℝ (B s)) s := by
    have hraw := (hasFDerivAt_id s).inner ℝ B.hasFDerivAt
    have hderiv_eq : ((2 : ℝ) • innerSL ℝ (B s)) =
        (fderivInnerCLM ℝ (s, B s)).comp ((ContinuousLinearMap.id ℝ E).prod B) := by
      ext h
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
      rw [← hB_symm s h, real_inner_comm h (B s)]
      ring
    rw [hderiv_eq]
    exact hraw
  have h3 : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ⟪u, B u⟫) (innerSL ℝ (B s)) s := by
    have hmul := hquad.const_mul (1 / 2 : ℝ)
    have hderiv_eq : innerSL ℝ (B s) = (1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (B s)) := by
      ext h
      simp
    rwa [hderiv_eq]
  have htot := (h1.add h2).add h3
  have hderiv_tot : innerSL ℝ (g₀ + B s) = (0 : E →L[ℝ] ℝ) + innerSL ℝ g₀ + innerSL ℝ (B s) := by
    ext h
    simp
  rw [hderiv_tot]
  exact htot

/-- Exact gradient of a symmetric quadratic model: $\nabla \varphi(s) = g_0 + B s$. -/
theorem gradient_quadModel [CompleteSpace E] (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) (s : E) :
    gradient (quadModel f₀ g₀ B) s = g₀ + B s := by
  have hg : HasGradientAt (quadModel f₀ g₀ B) (g₀ + B s) s :=
    (hasGradientAt_iff_hasFDerivAt).mpr (hasFDerivAt_quadModel f₀ g₀ hB_symm s)
  exact hg.gradient

/-- Exact second-order Taylor identity for a symmetric quadratic model:
$\varphi(y) = \varphi(x) + \langle \nabla \varphi(x), y - x \rangle +
\frac{1}{2}\langle y - x, B(y - x) \rangle$. -/
theorem quadModel_taylor [CompleteSpace E] (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) (x y : E) :
    quadModel f₀ g₀ B y =
      quadModel f₀ g₀ B x + ⟪gradient (quadModel f₀ g₀ B) x, y - x⟫ +
        (1 / 2) * ⟪y - x, B (y - x)⟫ := by
  rw [quadModel_def, quadModel_def, gradient_quadModel f₀ g₀ hB_symm]
  have hinner_g : ⟪g₀, y - x⟫ = ⟪g₀, y⟫ - ⟪g₀, x⟫ := inner_sub_right _ _ _
  have hsym : ⟪y, B x⟫ = ⟪x, B y⟫ := by rw [real_inner_comm, hB_symm x y]
  have hinner_B : ⟪y - x, B (y - x)⟫ = ⟪y, B y⟫ - 2 * ⟪B x, y⟫ + ⟪x, B x⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hB_symm x y]
    ring
  rw [inner_add_left, hinner_g, inner_sub_right, hinner_B, hB_symm x x]
  ring

/-- Smallest Rayleigh quotient $\lambda_{\min}(B) = \inf_{\|u\| = 1} \langle u, B u \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaMin (B : E →L[ℝ] E) : ℝ :=
  sInf {r : ℝ | ∃ u : E, ‖u‖ = 1 ∧ ⟪u, B u⟫ = r}

theorem lambdaMin_def (B : E →L[ℝ] E) :
    lambdaMin B = sInf {r : ℝ | ∃ u : E, ‖u‖ = 1 ∧ ⟪u, B u⟫ = r} := by rfl

end QuadModel

section SpectralBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rayleigh quotient lower bound: $\lambda_{\min}(B) \|u\|^2 \le \langle u, B u \rangle$ for all
$u \in E$. -/
theorem lambdaMin_mul_norm_sq_le (B : E →L[ℝ] E) (u : E) :
    lambdaMin B * ‖u‖ ^ 2 ≤ ⟪u, B u⟫ := by
  have hS_bdd : BddBelow {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ ⟪v, B v⟫ = r} := by
    refine ⟨-‖B‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 : |⟪v, B v⟫| ≤ ‖B‖ := by
      calc |⟪v, B v⟫| ≤ ‖v‖ * ‖B v‖ := abs_real_inner_le_norm v (B v)
        _ ≤ ‖v‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg v)
        _ = ‖B‖ := by rw [hv]; ring
    exact neg_le_of_abs_le h1
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let v : E := ‖u‖⁻¹ • u
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hmem : ⟪v, B v⟫ ∈ {r : ℝ | ∃ w : E, ‖w‖ = 1 ∧ ⟪w, B w⟫ = r} := ⟨v, hv_norm, rfl⟩
    have hle : lambdaMin B ≤ ⟪v, B v⟫ := csInf_le hS_bdd hmem
    have hv_ray : ⟪v, B v⟫ = ‖u‖⁻¹ ^ 2 * ⟪u, B u⟫ := by
      simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hv_ray] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u‖)
    have hcancel : ‖u‖⁻¹ ^ 2 * ⟪u, B u⟫ * ‖u‖ ^ 2 = ⟪u, B u⟫ := by
      field_simp [hpos.ne']
    linarith

/-- $\lambda_{\min}(B) \le \|B\|$. -/
theorem lambdaMin_le_opNorm [Nontrivial E] (B : E →L[ℝ] E) : lambdaMin B ≤ ‖B‖ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hpos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u : E := ‖v₀‖⁻¹ • v₀
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  have hS_bdd : BddBelow {r : ℝ | ∃ v : E, ‖v‖ = 1 ∧ ⟪v, B v⟫ = r} := by
    refine ⟨-‖B‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 : |⟪v, B v⟫| ≤ ‖B‖ := by
      calc |⟪v, B v⟫| ≤ ‖v‖ * ‖B v‖ := abs_real_inner_le_norm v (B v)
        _ ≤ ‖v‖ * (‖B‖ * ‖v‖) := mul_le_mul_of_nonneg_left (B.le_opNorm v) (norm_nonneg v)
        _ = ‖B‖ := by rw [hv]; ring
    exact neg_le_of_abs_le h1
  have h1 : lambdaMin B ≤ ⟪u, B u⟫ := csInf_le hS_bdd ⟨u, hu, rfl⟩
  have h2 : ⟪u, B u⟫ ≤ ‖B‖ := by
    calc ⟪u, B u⟫ ≤ ‖u‖ * ‖B u‖ := real_inner_le_norm u (B u)
      _ ≤ ‖u‖ * (‖B‖ * ‖u‖) := mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg u)
      _ = ‖B‖ := by rw [hu]; ring
  exact h1.trans h2

/-- Spectral operator-norm inequality for positive semidefinite $A = \nu^{-1} I - B$:
if $\langle u, B u \rangle \le \nu^{-1} \|u\|^2$ for all $u$ (in particular when
$\|B\| \le \nu^{-1}$), then
$\|(B - \nu^{-1} I) u\|^2 \le (\nu^{-1} - \lambda_{\min}(B)) \langle u, (\nu^{-1} I - B) u
\rangle$ for all $u \in E$. -/
theorem norm_sub_inv_smul_sq_le [FiniteDimensional ℝ E] {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ν : ℝ}
    (hB_le : ∀ u : E, ⟪u, B u⟫ ≤ ν⁻¹ * ‖u‖ ^ 2) (u : E) :
    ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) u‖ ^ 2 ≤
      (ν⁻¹ - lambdaMin B) * ⟪u, (ν⁻¹ • ContinuousLinearMap.id ℝ E - B) u⟫ := by
  let n : ℕ := Module.finrank ℝ E
  have hT : (B : E →ₗ[ℝ] E).IsSymmetric := fun x y ↦ hB_symm x y
  let b : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hT.eigenvalues rfl
  have hBeig : ∀ i : Fin n, B (b i) = μ i • b i := fun i ↦ hT.apply_eigenvectorBasis rfl i
  let c : Fin n → ℝ := fun i ↦ ⟪b i, u⟫
  have hu_eq : u = ∑ i : Fin n, c i • b i := (b.sum_repr' u).symm
  have hBu : B u = ∑ i : Fin n, (μ i * c i) • b i := by
    calc B u = B (∑ i, c i • b i) := by rw [← hu_eq]
      _ = ∑ i, c i • B (b i) := by simp [map_sum, map_smul]
      _ = ∑ i, (μ i * c i) • b i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hBeig i, smul_smul, mul_comm]
  have hAu : (ν⁻¹ • ContinuousLinearMap.id ℝ E - B) u =
      ∑ i : Fin n, ((ν⁻¹ - μ i) * c i) • b i := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [hBu]
    conv_lhs => arg 1; rw [hu_eq]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  have hnorm_eq : ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) u‖ ^ 2 =
      ∑ i : Fin n, (ν⁻¹ - μ i) ^ 2 * c i ^ 2 := by
    have hneg : (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) u =
        -((ν⁻¹ • ContinuousLinearMap.id ℝ E - B) u) := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
      abel
    rw [hneg, norm_neg, ← real_inner_self_eq_norm_sq, hAu, orthonormal_inner_sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hinner_eq : ⟪u, (ν⁻¹ • ContinuousLinearMap.id ℝ E - B) u⟫ =
      ∑ i : Fin n, (ν⁻¹ - μ i) * c i ^ 2 := by
    rw [hAu]
    conv_lhs => rw [hu_eq]
    rw [orthonormal_inner_sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hμ_ge : ∀ i : Fin n, lambdaMin B ≤ μ i := by
    intro i
    have h1 := lambdaMin_mul_norm_sq_le B (b i)
    rw [hBeig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    linarith
  have hμ_le : ∀ i : Fin n, μ i ≤ ν⁻¹ := by
    intro i
    have h1 := hB_le (b i)
    rw [hBeig i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    linarith
  rw [hnorm_eq, hinner_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ ν⁻¹ - μ i := sub_nonneg.mpr (hμ_le i)
  have hle : ν⁻¹ - μ i ≤ ν⁻¹ - lambdaMin B := sub_le_sub_left (hμ_ge i) _
  have hmul : (ν⁻¹ - μ i) ^ 2 ≤ (ν⁻¹ - lambdaMin B) * (ν⁻¹ - μ i) := by
    nlinarith
  nlinarith [sq_nonneg (c i)]

end SpectralBounds

/-! ### Lemmas 4.1–4.2 and Corollaries 4.3–4.4 -/

section ProxQNLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Part 1 of Lemma 4.1 (`lem:subdiffs`, `eq:Gsubgrad`): for any proximal-gradient iterate
$s_{j+1} \in \mathrm{prox}_{\nu \psi}(s_j - \nu \nabla \varphi(s_j))$,
$G_\nu(s_j) - \nabla \varphi(s_j) \in \partial \psi(s_{j+1})$. -/
theorem lem_subdiffs_Gsubgrad {φ : E → ℝ} {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hν : 0 < ν) (hs : IsProxGradSeq φ ψ ν s) (j : ℕ) :
    innerSL ℝ (genGradStep ν (s j) (s (j + 1)) - gradient φ (s j)) ∈
      VariationalAnalysis.limitingSubdiff ψ (s (j + 1)) := by
  have hmem : s (j + 1) ∈ VariationalAnalysis.highOrderProxOp ψ 2 ν
      (s j - ν • gradient φ (s j)) := by
    simpa [proxMap_def] using isProxGradSeq_apply hs j
  have hsub := VariationalAnalysis.mem_limitingSubdiff_of_mem_highOrderProxOp
    (by norm_num : (1 : ℝ) < 2) hν hmem
  convert hsub using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    genGradStep_def, sub_self, Real.rpow_zero, mul_one, one_div,
    inner_sub_left, inner_smul_left, conj_trivial]
  field_simp [hν.ne']
  ring

/-- Part 2 of Lemma 4.1 (`lem:subdiffs`, `eq:sudifferential_phi`): for a symmetric quadratic model
$\varphi(s) = f_0 + \langle g_0, s \rangle + \frac{1}{2} \langle s, B s \rangle$,
$(B - \nu^{-1} I)(s_{j+1} - s_j) \in \nabla \varphi(s_{j+1}) + \partial \psi(s_{j+1}) =
\partial (\varphi + \psi)(s_{j+1})$. -/
theorem lem_subdiffs_phi (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hν : 0 < ν) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s) (j : ℕ) :
    let φ := quadModel f₀ g₀ B
    innerSL ℝ ((B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)) ∈
      VariationalAnalysis.limitingSubdiff (fun u ↦ (φ u : EReal) + ψ u) (s (j + 1)) ∧
    ∃ ξ ∈ VariationalAnalysis.limitingSubdiff ψ (s (j + 1)),
      innerSL ℝ ((B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)) =
        innerSL ℝ (gradient φ (s (j + 1))) + ξ := by
  dsimp only
  set φ := quadModel f₀ g₀ B
  set ξ : E →L[ℝ] ℝ := innerSL ℝ (genGradStep ν (s j) (s (j + 1)) - gradient φ (s j))
  have hξ : ξ ∈ VariationalAnalysis.limitingSubdiff ψ (s (j + 1)) :=
    lem_subdiffs_Gsubgrad hν hs j
  have hvec : (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j) =
      gradient φ (s (j + 1)) + (genGradStep ν (s j) (s (j + 1)) - gradient φ (s j)) := by
    simp only [φ, gradient_quadModel f₀ g₀ hB_symm, genGradStep_def,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, smul_sub]
    abel
  have hsum_eq : innerSL ℝ ((B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)) =
      innerSL ℝ (gradient φ (s (j + 1))) + ξ := by
    rw [hvec, map_add]
  have hfderiv : fderiv ℝ φ (s (j + 1)) = innerSL ℝ (gradient φ (s (j + 1))) := by
    have hfd := hasFDerivAt_quadModel f₀ g₀ hB_symm (s (j + 1))
    rw [hfd.fderiv, gradient_quadModel f₀ g₀ hB_symm]
  have hmem : innerSL ℝ ((B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)) ∈
      VariationalAnalysis.limitingSubdiff (fun u ↦ (φ u : EReal) + ψ u) (s (j + 1)) := by
    rw [prop_rtrw_sum_rule (contDiff_quadModel f₀ g₀ B).contDiffAt]
    exact ⟨ξ, hξ, by rw [hfderiv, hsum_eq]⟩
  exact ⟨hmem, ξ, hξ, hsum_eq⟩

/-- Combined Lemma 4.1 (`lem:subdiffs`). -/
theorem lem_subdiffs (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hν : 0 < ν) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s) (j : ℕ) :
    let φ := quadModel f₀ g₀ B
    innerSL ℝ (genGradStep ν (s j) (s (j + 1)) - gradient φ (s j)) ∈
      VariationalAnalysis.limitingSubdiff ψ (s (j + 1)) ∧
    innerSL ℝ ((B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)) ∈
      VariationalAnalysis.limitingSubdiff (fun u ↦ (φ u : EReal) + ψ u) (s (j + 1)) :=
  ⟨lem_subdiffs_Gsubgrad hν hs j, (lem_subdiffs_phi f₀ g₀ hB_symm hν hs j).1⟩

/-- Part 1 of Lemma 4.2 (`lem:step_bound`, `eq:phi_step_update`):
$\psi(s_{j+1}) + \langle \nabla \varphi(s_j), s_{j+1} - s_j \rangle \le
\psi(s_j) - \frac{1}{2}\nu^{-1}\|s_{j+1} - s_j\|^2$. -/
theorem lem_step_bound_update {φ : E → ℝ} {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hν : 0 < ν) (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq φ ψ ν s) (j : ℕ) :
    (ψ (s (j + 1))).toReal + ⟪gradient φ (s j), s (j + 1) - s j⟫ ≤
      (ψ (s j)).toReal - (1 / 2) * ν⁻¹ * ‖s (j + 1) - s j‖ ^ 2 :=
  (proxMap_step_ineq hν (proxGradSeq_psi_ne_top hψ0 hs j) (isProxGradSeq_apply hs j)).2.2

/-- Part 2 of Lemma 4.2 (`lem:step_bound`, `eq:phi_descent_rel`):
$(\varphi + \psi)(s_{j+1}) \le (\varphi + \psi)(s_j) + \frac{1}{2}
\langle s_{j+1} - s_j, (B - \nu^{-1} I)(s_{j+1} - s_j) \rangle$. -/
theorem lem_step_bound_descent (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hν : 0 < ν) (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s) (j : ℕ) :
    let φ := quadModel f₀ g₀ B
    φ (s (j + 1)) + (ψ (s (j + 1))).toReal ≤
      φ (s j) + (ψ (s j)).toReal +
        (1 / 2) * ⟪s (j + 1) - s j,
          (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)⟫ := by
  dsimp only
  have hupd := lem_step_bound_update hν hψ0 hs j
  have htay := quadModel_taylor f₀ g₀ hB_symm (s j) (s (j + 1))
  set d : E := s (j + 1) - s j
  have hquad : ⟪d, (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d⟫ =
      ⟪d, B d⟫ - ν⁻¹ * ‖d‖ ^ 2 := by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- Combined Lemma 4.2 (`lem:step_bound`). -/
theorem lem_step_bound (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hν : 0 < ν) (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s) (j : ℕ) :
    let φ := quadModel f₀ g₀ B
    ((ψ (s (j + 1))).toReal + ⟪gradient φ (s j), s (j + 1) - s j⟫ ≤
        (ψ (s j)).toReal - (1 / 2) * ν⁻¹ * ‖s (j + 1) - s j‖ ^ 2) ∧
    (φ (s (j + 1)) + (ψ (s (j + 1))).toReal ≤
        φ (s j) + (ψ (s j)).toReal +
          (1 / 2) * ⟪s (j + 1) - s j,
            (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)⟫) :=
  ⟨lem_step_bound_update hν hψ0 hs j, lem_step_bound_descent f₀ g₀ hB_symm hν hψ0 hs j⟩

/-- Corollary 4.3 (`cor:step_bound`, `eq:phi_descent_step`): for $0 < \nu \le (1 - \theta)/\|B\|$
with $\theta \in (0, 1)$, or $B = 0$ with $\theta = 1$ and $\nu > 0$,
$(\varphi + \psi)(s_{j+1}) \le (\varphi + \psi)(s_j) - \frac{1}{2}\theta \nu^{-1}\|s_j -
s_{j+1}\|^2$. -/
theorem cor_step_bound (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ : ℝ} {s : ℕ → E}
    (hν : 0 < ν)
    (hstep_cond : (B ≠ 0 ∧ 0 < θ ∧ θ < 1 ∧ ν ≤ (1 - θ) / ‖B‖) ∨ (B = 0 ∧ θ = 1))
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s) (j : ℕ) :
    let φ := quadModel f₀ g₀ B
    φ (s (j + 1)) + (ψ (s (j + 1))).toReal ≤
      φ (s j) + (ψ (s j)).toReal - (1 / 2) * θ * ν⁻¹ * ‖s j - s (j + 1)‖ ^ 2 := by
  dsimp only
  have hdesc := lem_step_bound_descent f₀ g₀ hB_symm hν hψ0 hs j
  set d : E := s (j + 1) - s j
  have hnorm_sym : ‖d‖ = ‖s j - s (j + 1)‖ := norm_sub_rev _ _
  have hB_bound : ‖B‖ ≤ (1 - θ) * ν⁻¹ := by
    rcases hstep_cond with ⟨hB_ne, _, _, hν_le⟩ | ⟨rfl, rfl⟩
    · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
      have h1 : ν * ‖B‖ ≤ 1 - θ := (le_div_iff₀ hB_pos).mp hν_le
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hν.le)
      have hcancel : ν * ‖B‖ * ν⁻¹ = ‖B‖ := by field_simp [hν.ne']
      linarith
    · simp
  have hquad_le : ⟪d, (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d⟫ ≤ -(θ * ν⁻¹) * ‖d‖ ^ 2 := by
    have h1 : ⟪d, (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d⟫ = ⟪d, B d⟫ - ν⁻¹ * ‖d‖ ^ 2 := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪d, B d⟫ ≤ ‖B‖ * ‖d‖ ^ 2 := by
      calc ⟪d, B d⟫ ≤ ‖d‖ * ‖B d‖ := real_inner_le_norm d (B d)
        _ ≤ ‖d‖ * (‖B‖ * ‖d‖) := mul_le_mul_of_nonneg_left (B.le_opNorm d) (norm_nonneg d)
        _ = ‖B‖ * ‖d‖ ^ 2 := by ring
    have h3 : (‖B‖ - ν⁻¹) * ‖d‖ ^ 2 ≤ -(θ * ν⁻¹) * ‖d‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖d‖)
      linarith
    linarith
  rw [← hnorm_sym]
  linarith

omit [CompleteSpace E] in
/-- Lower step-size endpoint $\nu^{\min} = \frac{1 - \sqrt{1 - 4\theta\|B\|}}{2\|B\|}$
from Corollary 4.4 (`cor:step_bound_G`). -/
@[nolint defsWithUnderscore]
noncomputable def nuMin (B : E →L[ℝ] E) (θ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * θ * ‖B‖)) / (2 * ‖B‖)

omit [CompleteSpace E] in
theorem nuMin_def (B : E →L[ℝ] E) (θ : ℝ) :
    nuMin B θ = (1 - Real.sqrt (1 - 4 * θ * ‖B‖)) / (2 * ‖B‖) := by rfl

omit [CompleteSpace E] in
/-- Upper step-size endpoint $\nu^{\max} = \frac{1 + \sqrt{1 - 4\theta\|B\|}}{2\|B\|}$
from Corollary 4.4 (`cor:step_bound_G`). -/
@[nolint defsWithUnderscore]
noncomputable def nuMax (B : E →L[ℝ] E) (θ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * θ * ‖B‖)) / (2 * ‖B‖)

omit [CompleteSpace E] in
theorem nuMax_def (B : E →L[ℝ] E) (θ : ℝ) :
    nuMax B θ = (1 + Real.sqrt (1 - 4 * θ * ‖B‖)) / (2 * ‖B‖) := by rfl

omit [CompleteSpace E] in
theorem nuMin_pos {B : E →L[ℝ] E} {θ : ℝ} (hB_ne : B ≠ 0) (hθ_pos : 0 < θ)
    (hθ_lt : θ < 1 / (4 * ‖B‖)) : 0 < nuMin B θ := by
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  have h4θB_lt : 4 * θ * ‖B‖ < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ‖B‖)).mp hθ_lt
    linarith
  have hdisc_pos : 0 < 1 - 4 * θ * ‖B‖ := sub_pos.mpr h4θB_lt
  have hdisc_lt1 : 1 - 4 * θ * ‖B‖ < 1 := by nlinarith
  have hsqrt_lt1 : Real.sqrt (1 - 4 * θ * ‖B‖) < 1 :=
    calc Real.sqrt (1 - 4 * θ * ‖B‖)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt hdisc_pos.le hdisc_lt1
      _ = 1 := Real.sqrt_one
  rw [nuMin_def]
  exact div_pos (sub_pos.mpr hsqrt_lt1) (by positivity)

/-- Corollary 4.4 (`cor:step_bound_G`, `eq:phi_descent_G`): for $B \ne 0$,
$0 < \theta < 1/(4\|B\|)$, and $\nu \in [\nu^{\min}, \nu^{\max}]$,
$(\varphi + \psi)(s_{j+1}) \le (\varphi + \psi)(s_j) - \frac{1}{2}\theta \|G_\nu(s_j)\|^2$. -/
theorem cor_step_bound_G (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ : ℝ} {s : ℕ → E}
    (hB_ne : B ≠ 0) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / (4 * ‖B‖))
    (hν_lo : nuMin B θ ≤ ν) (hν_hi : ν ≤ nuMax B θ)
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s) (j : ℕ) :
    let φ := quadModel f₀ g₀ B
    φ (s (j + 1)) + (ψ (s (j + 1))).toReal ≤
      φ (s j) + (ψ (s j)).toReal - (1 / 2) * θ * ‖genGradStep ν (s j) (s (j + 1))‖ ^ 2 := by
  dsimp only
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
  have hν_pos : 0 < ν := lt_of_lt_of_le (nuMin_pos hB_ne hθ_pos hθ_lt) hν_lo
  have h4θB_lt : 4 * θ * ‖B‖ < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ‖B‖)).mp hθ_lt
    linarith
  have hdisc_nonneg : 0 ≤ 1 - 4 * θ * ‖B‖ := (sub_pos.mpr h4θB_lt).le
  have hpoly : ‖B‖ * ν ^ 2 - ν + θ ≤ 0 := by
    have h1 : 0 ≤ ν - nuMin B θ := sub_nonneg.mpr hν_lo
    have h2 : ν - nuMax B θ ≤ 0 := sub_nonpos.mpr hν_hi
    have hprod : ‖B‖ * ((ν - nuMin B θ) * (ν - nuMax B θ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hB_pos.le (mul_nonpos_of_nonneg_of_nonpos h1 h2)
    have hfac : ‖B‖ * ((ν - nuMin B θ) * (ν - nuMax B θ)) = ‖B‖ * ν ^ 2 - ν + θ := by
      rw [nuMin_def, nuMax_def]
      set r : ℝ := Real.sqrt (1 - 4 * θ * ‖B‖)
      have hsq : r ^ 2 = 1 - 4 * θ * ‖B‖ := Real.sq_sqrt hdisc_nonneg
      field_simp [hB_pos.ne']
      nlinarith [hsq]
    linarith
  have hrate : ‖B‖ - ν⁻¹ ≤ -(θ * (ν⁻¹) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hpoly (sq_nonneg ν⁻¹)
    have heq : (‖B‖ * ν ^ 2 - ν + θ) * (ν⁻¹) ^ 2 = ‖B‖ - ν⁻¹ + θ * (ν⁻¹) ^ 2 := by
      field_simp [hν_pos.ne']
    linarith
  have hdesc := lem_step_bound_descent f₀ g₀ hB_symm hν_pos hψ0 hs j
  set d : E := s (j + 1) - s j
  have hquad_le : ⟪d, (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d⟫ ≤
      -(θ * (ν⁻¹) ^ 2) * ‖d‖ ^ 2 := by
    have h1 : ⟪d, (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d⟫ = ⟪d, B d⟫ - ν⁻¹ * ‖d‖ ^ 2 := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪d, B d⟫ ≤ ‖B‖ * ‖d‖ ^ 2 := by
      calc ⟪d, B d⟫ ≤ ‖d‖ * ‖B d‖ := real_inner_le_norm d (B d)
        _ ≤ ‖d‖ * (‖B‖ * ‖d‖) := mul_le_mul_of_nonneg_left (B.le_opNorm d) (norm_nonneg d)
        _ = ‖B‖ * ‖d‖ ^ 2 := by ring
    have h3 : (‖B‖ - ν⁻¹) * ‖d‖ ^ 2 ≤ -(θ * (ν⁻¹) ^ 2) * ‖d‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hrate (sq_nonneg ‖d‖)
    linarith
  have hG_norm : ‖genGradStep ν (s j) (s (j + 1))‖ ^ 2 = (ν⁻¹) ^ 2 * ‖d‖ ^ 2 := by
    rw [genGradStep_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν_pos),
      mul_pow, norm_sub_rev]
  rw [hG_norm]
  linarith

/-- Stationarity on a fixed point (`prox-qn.tex:156-160`): if $s_{j_0 + 1} = s_{j_0}$ along a
proximal-gradient sequence with $\varphi \in C^1$, then $0 \in \partial (\varphi + \psi)(s_{j_0})$,
i.e., $s_{j_0}$ is first-order stationary. -/
theorem prox_grad_fixed_point_stationary {φ : E → ℝ} {ψ : E → EReal} {ν : ℝ} {s : ℕ → E}
    (hφ : ContDiff ℝ 1 φ) (hν : 0 < ν) (hs : IsProxGradSeq φ ψ ν s) {j₀ : ℕ}
    (hfix : s (j₀ + 1) = s j₀) :
    IsFirstOrderStationary φ ψ (s j₀) := by
  have hsub := lem_subdiffs_Gsubgrad hν hs j₀
  rw [hfix, genGradStep_def, sub_self, smul_zero, zero_sub, map_neg] at hsub
  have hgrad : innerSL ℝ (gradient φ (s j₀)) = fderiv ℝ φ (s j₀) := by
    have hd : DifferentiableAt ℝ φ (s j₀) := (hφ.differentiable one_ne_zero).differentiableAt
    exact ((hasGradientAt_iff_hasFDerivAt).mp hd.hasGradientAt).fderiv.symm
  rw [hgrad] at hsub
  exact (isFirstOrderStationary_iff_neg_fderiv_mem hφ.contDiffAt).mpr hsub

/-- Monotonic model decrease and trust-region feasibility along proximal-gradient iterates
(`eq:model_decrease`, `prox-qn.tex:146-153`): starting from $s_0 = 0$ with the trust-region
indicator bundled into $\tilde{\psi}(s) = \psi(s; x) + \chi(s; \Delta)$, every iterate lies
in the trust region, the objective decreases monotonically, and for all $j \ge 1$,
$m(s_{j+1}; x) \le m(s_j; x) \le m(s_1; x) \le p(\Delta; x, \nu)$. -/
theorem model_decrease_pg {nTR : Seminorm ℝ E} {f : E → ℝ} {h : E → EReal}
    {ψ : E → E → EReal} {B : E →L[ℝ] E} {Δ ν θ : ℝ} {x : E} {s : ℕ → E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫)
    (hΔ : 0 ≤ Δ) (hν : 0 < ν)
    (hstep_cond : (B ≠ 0 ∧ 0 < θ ∧ θ < 1 ∧ ν ≤ (1 - θ) / ‖B‖) ∨ (B = 0 ∧ θ = 1))
    (hψ_bot : ∀ u : E, ψ u x ≠ ⊥) (hψ0 : ψ 0 x = h x) (hh_top : h x ≠ ⊤)
    (hs0 : s 0 = 0)
    (hs : IsProxGradSeq (quadModel (f x) (gradient f x) B)
      (fun u ↦ ψ u x + trIndicator nTR Δ u) ν s) :
    let φ := quadModel (f x) (gradient f x) B
    (∀ j, nTR (s j) ≤ Δ ∧ ψ (s j) x ≠ ⊤) ∧
    (s 1 ∈ pgArgmin nTR f ψ Δ x ν) ∧
    (∀ j ≥ 1,
      φ (s (j + 1)) + (ψ (s (j + 1)) x).toReal ≤ φ (s j) + (ψ (s j) x).toReal ∧
      φ (s j) + (ψ (s j) x).toReal ≤ φ (s 1) + (ψ (s 1) x).toReal ∧
      φ (s 1) + (ψ (s 1) x).toReal ≤ (pgVal nTR f ψ Δ x ν).toReal) := by
  dsimp only
  set φ := quadModel (f x) (gradient f x) B
  set ψ_tr : E → EReal := fun u ↦ ψ u x + trIndicator nTR Δ u
  have h0_le : nTR 0 ≤ Δ := by simpa using hΔ
  have hψ_tr0 : ψ_tr (s 0) ≠ ⊤ := by
    rw [hs0]
    simp only [ψ_tr, hψ0, trIndicator_of_le h0_le, add_zero]
    exact hh_top
  have hfeas : ∀ j, nTR (s j) ≤ Δ ∧ ψ (s j) x ≠ ⊤ := by
    intro j
    have hfin : ψ_tr (s j) ≠ ⊤ := proxGradSeq_psi_ne_top hψ_tr0 hs j
    have htr : nTR (s j) ≤ Δ := by
      by_contra hlt
      push Not at hlt
      have : ψ_tr (s j) = ⊤ := by
        simp only [ψ_tr, trIndicator_of_lt hlt]
        exact EReal.add_top_of_ne_bot (hψ_bot (s j))
      exact hfin this
    have hψfin : ψ (s j) x ≠ ⊤ := by
      simpa only [ψ_tr, trIndicator_of_le htr, add_zero] using hfin
    exact ⟨htr, hψfin⟩
  have hψ_tr_toReal : ∀ j, (ψ_tr (s j)).toReal = (ψ (s j) x).toReal := fun j ↦ by
    simp only [ψ_tr, trIndicator_of_le (hfeas j).1, add_zero]
  have hs1_mem : s 1 ∈ pgArgmin nTR f ψ Δ x ν := by
    rw [pgArgmin_eq_proxMap nTR f ψ Δ x hν]
    have h0 := isProxGradSeq_apply hs 0
    have hgrad0 : gradient φ (s 0) = gradient f x := by
      rw [hs0, gradient_quadModel (f x) (gradient f x) hB_symm, map_zero, add_zero]
    rwa [hgrad0, hs0, zero_sub] at h0
  have hθ_nonneg : 0 ≤ θ := by
    rcases hstep_cond with ⟨_, hθp, _, _⟩ | ⟨_, rfl⟩
    · exact hθp.le
    · exact zero_le_one
  have hmono_step : ∀ j, φ (s (j + 1)) + (ψ (s (j + 1)) x).toReal ≤
      φ (s j) + (ψ (s j) x).toReal := by
    intro j
    have hcor := cor_step_bound (f x) (gradient f x) hB_symm hν hstep_cond hψ_tr0 hs j
    rw [hψ_tr_toReal (j + 1), hψ_tr_toReal j] at hcor
    have hpen : 0 ≤ (1 / 2) * θ * ν⁻¹ * ‖s j - s (j + 1)‖ ^ 2 := by positivity
    linarith
  have hmono_ge1 : ∀ j ≥ 1, φ (s j) + (ψ (s j) x).toReal ≤
      φ (s 1) + (ψ (s 1) x).toReal := by
    intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep := hmono_step (m + 1)
      have hprev := ih (by omega)
      linarith
  have hB_le_inv : ‖B‖ ≤ ν⁻¹ := by
    rcases hstep_cond with ⟨hB_ne, hθ_pos, _, hν_le⟩ | ⟨rfl, _⟩
    · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
      have h1 : ν * ‖B‖ ≤ 1 - θ := (le_div_iff₀ hB_pos).mp hν_le
      have h2 : ν * ‖B‖ ≤ 1 := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hν.le)
      have hcancel : ν * ‖B‖ * ν⁻¹ = ‖B‖ := by field_simp [hν.ne']
      linarith
    · simp [inv_nonneg.mpr hν.le]
  have hs1_le_val : φ (s 1) + (ψ (s 1) x).toReal ≤ (pgVal nTR f ψ Δ x ν).toReal := by
    have hs1' := hs1_mem
    rw [pgArgmin_def, mem_trArgmin_iff, ← pgVal_def] at hs1'
    have hval_eq : (pgVal nTR f ψ Δ x ν).toReal =
        pgQuadModel f ν (s 1) x + (ψ (s 1) x).toReal := by
      have heq := hs1'.2.2
      rw [trObj_def, trIndicator_of_le (hfeas 1).1, add_zero,
        ← EReal.coe_toReal (hfeas 1).2 (hψ_bot (s 1)), ← EReal.coe_add] at heq
      rw [← heq, EReal.toReal_coe]
    rw [hval_eq, pgQuadModel_def]
    simp only [φ, quadModel_def]
    have hquad : ⟪s 1, B (s 1)⟫ ≤ ν⁻¹ * ‖s 1‖ ^ 2 := by
      calc ⟪s 1, B (s 1)⟫ ≤ ‖s 1‖ * ‖B (s 1)‖ := real_inner_le_norm _ _
        _ ≤ ‖s 1‖ * (‖B‖ * ‖s 1‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
        _ = ‖B‖ * ‖s 1‖ ^ 2 := by ring
        _ ≤ ν⁻¹ * ‖s 1‖ ^ 2 := mul_le_mul_of_nonneg_right hB_le_inv (sq_nonneg _)
    have h2ν : (2 * ν)⁻¹ = (1 / 2) * ν⁻¹ := by field_simp [hν.ne']
    rw [h2ν]
    linarith
  exact ⟨hfeas, hs1_mem, fun j hj ↦ ⟨hmono_step j, hmono_ge1 j hj, hs1_le_val⟩⟩

end ProxQNLemmas

/-! ### Theorems 4.5 and 4.6: Sublinear convergence complexity bounds -/

section ComplexityTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Theorem 4.5 (`thm:prox_grad_unconstrained`): sublinear convergence of the proximal-gradient
subdifferential residual $v_{j+1} = (B - \nu^{-1} I)(s_{j+1} - s_j) \in \partial(\varphi+\psi)
(s_{j+1})$ under the step-size rule of Corollary 4.3. -/
theorem thm_prox_grad_unconstrained [FiniteDimensional ℝ E]
    (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ φψ_low : ℝ} {s : ℕ → E}
    (hν : 0 < ν)
    (hstep_cond : (B ≠ 0 ∧ 0 < θ ∧ θ < 1 ∧ ν ≤ (1 - θ) / ‖B‖) ∨ (B = 0 ∧ θ = 1))
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s)
    (hlow : ∀ u : E, (φψ_low : EReal) ≤ (quadModel f₀ g₀ B u : EReal) + ψ u)
    {N : ℕ} (hN : 1 ≤ N) :
    let φ := quadModel f₀ g₀ B
    ∃ j < N,
      ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)‖ ≤
        Real.sqrt (2 / ((N : ℝ) * θ) * (ν⁻¹ - lambdaMin B) *
          (φ (s 0) + (ψ (s 0)).toReal - φψ_low)) := by
  dsimp only
  by_cases hnt : Nontrivial E
  · set φ := quadModel f₀ g₀ B
    have hθ_pos : 0 < θ ∧ θ ≤ 1 := by
      rcases hstep_cond with ⟨_, hθp, hθlt, _⟩ | ⟨_, rfl⟩
      · exact ⟨hθp, hθlt.le⟩
      · exact ⟨zero_lt_one, le_rfl⟩
    have hB_le_inv : ‖B‖ ≤ ν⁻¹ := by
      rcases hstep_cond with ⟨hB_ne, hθp, _, hν_le⟩ | ⟨rfl, _⟩
      · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne
        have h1 : ν * ‖B‖ ≤ 1 - θ := (le_div_iff₀ hB_pos).mp hν_le
        have h2 : ν * ‖B‖ ≤ 1 := by linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hν.le)
        have hcancel : ν * ‖B‖ * ν⁻¹ = ‖B‖ := by field_simp [hν.ne']
        linarith
      · simp [inv_nonneg.mpr hν.le]
    have hB_quad_le : ∀ u : E, ⟪u, B u⟫ ≤ ν⁻¹ * ‖u‖ ^ 2 := fun u ↦
      calc ⟪u, B u⟫ ≤ ‖u‖ * ‖B u‖ := real_inner_le_norm u (B u)
        _ ≤ ‖u‖ * (‖B‖ * ‖u‖) := mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg u)
        _ = ‖B‖ * ‖u‖ ^ 2 := by ring
        _ ≤ ν⁻¹ * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hB_le_inv (sq_nonneg ‖u‖)
    have hgap_nonneg : 0 ≤ ν⁻¹ - lambdaMin B :=
      sub_nonneg.mpr ((lambdaMin_le_opNorm B).trans hB_le_inv)
    let F : ℕ → ℝ := fun j ↦ φ (s j) + (ψ (s j)).toReal
    have hF_low : ∀ j, φψ_low ≤ F j := proxGradSeq_low_bound hψ0 hs hlow
    have hstep_sq : ∀ j,
        ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)‖ ^ 2 ≤
          2 * (ν⁻¹ - lambdaMin B) * (F j - F (j + 1)) := by
      intro j
      have hdesc := lem_step_bound_descent f₀ g₀ hB_symm hν hψ0 hs j
      set d : E := s (j + 1) - s j
      have hneg_inner : ⟪d, (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d⟫ =
          -⟪d, (ν⁻¹ • ContinuousLinearMap.id ℝ E - B) d⟫ := by
        have h1 : (B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d =
            -((ν⁻¹ • ContinuousLinearMap.id ℝ E - B) d) := by
          simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
          abel
        rw [h1, inner_neg_right]
      have hquad_pos : ⟪d, (ν⁻¹ • ContinuousLinearMap.id ℝ E - B) d⟫ ≤ 2 * (F j - F (j + 1)) := by
        dsimp only [F]
        linarith
      have hspec := norm_sub_inv_smul_sq_le hB_symm hB_quad_le d
      calc ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) d‖ ^ 2
          ≤ (ν⁻¹ - lambdaMin B) * ⟪d, (ν⁻¹ • ContinuousLinearMap.id ℝ E - B) d⟫ := hspec
        _ ≤ (ν⁻¹ - lambdaMin B) * (2 * (F j - F (j + 1))) :=
            mul_le_mul_of_nonneg_left hquad_pos hgap_nonneg
        _ = 2 * (ν⁻¹ - lambdaMin B) * (F j - F (j + 1)) := by ring
    have hsum : ∑ j ∈ Finset.range N,
        ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)‖ ^ 2 ≤
          2 * (ν⁻¹ - lambdaMin B) * (F 0 - φψ_low) := by
      have htele : ∑ j ∈ Finset.range N, (F j - F (j + 1)) = F 0 - F N := by
        have h := Finset.sum_range_sub' F N
        linarith
      calc ∑ j ∈ Finset.range N,
            ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)‖ ^ 2
          ≤ ∑ j ∈ Finset.range N, (2 * (ν⁻¹ - lambdaMin B) * (F j - F (j + 1))) :=
            Finset.sum_le_sum fun j _ ↦ hstep_sq j
        _ = 2 * (ν⁻¹ - lambdaMin B) * ∑ j ∈ Finset.range N, (F j - F (j + 1)) := by
            rw [← Finset.mul_sum]
        _ = 2 * (ν⁻¹ - lambdaMin B) * (F 0 - F N) := by rw [htele]
        _ ≤ 2 * (ν⁻¹ - lambdaMin B) * (F 0 - φψ_low) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [hF_low N]
    obtain ⟨j, hj, hj_le⟩ := exists_le_sqrt_avg hN (fun _ _ ↦ norm_nonneg _) hsum
    refine ⟨j, hj, hj_le.trans (Real.sqrt_le_sqrt ?_)⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hF0_nonneg : 0 ≤ F 0 - φψ_low := sub_nonneg.mpr (hF_low 0)
    have hfrac : 2 / (N : ℝ) ≤ 2 / ((N : ℝ) * θ) := by
      have hle : (N : ℝ) * θ ≤ (N : ℝ) := by nlinarith [hθ_pos.2]
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hN_pos hθ_pos.1) hle
    have hrew : 2 * (ν⁻¹ - lambdaMin B) * (F 0 - φψ_low) / (N : ℝ) =
        (2 / (N : ℝ)) * (ν⁻¹ - lambdaMin B) * (F 0 - φψ_low) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ hF0_nonneg
    exact mul_le_mul_of_nonneg_right hfrac hgap_nonneg
  · refine ⟨0, hN, ?_⟩
    have hss : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim (s (0 + 1)) (s 0), sub_self, map_zero, norm_zero]
    exact Real.sqrt_nonneg _

/-- Minimum form of Theorem 4.5 (`thm:prox_grad_unconstrained`). -/
theorem thm_prox_grad_unconstrained_min [FiniteDimensional ℝ E]
    (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ φψ_low : ℝ} {s : ℕ → E}
    (hν : 0 < ν)
    (hstep_cond : (B ≠ 0 ∧ 0 < θ ∧ θ < 1 ∧ ν ≤ (1 - θ) / ‖B‖) ∨ (B = 0 ∧ θ = 1))
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s)
    (hlow : ∀ u : E, (φψ_low : EReal) ≤ (quadModel f₀ g₀ B u : EReal) + ψ u)
    {N : ℕ} (hN : 1 ≤ N) :
    let φ := quadModel f₀ g₀ B
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ ‖(B - ν⁻¹ • ContinuousLinearMap.id ℝ E) (s (j + 1) - s j)‖) ≤
        Real.sqrt (2 / ((N : ℝ) * θ) * (ν⁻¹ - lambdaMin B) *
          (φ (s 0) + (ψ (s 0)).toReal - φψ_low)) :=
  inf'_le_of_exists_lt hN
    (thm_prox_grad_unconstrained f₀ g₀ hB_symm hν hstep_cond hψ0 hs hlow hN)

/-- Theorem 4.6 (`thm:prox_grad_unconstrained_G`), shifted index $j = 0, \dots, N-1$ with
$G_\nu(s_{j+1})$ matching the paper's exact statement. -/
theorem thm_prox_grad_unconstrained_G [CompleteSpace E]
    (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ φψ_low : ℝ} {s : ℕ → E}
    (hB_ne : B ≠ 0) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / (4 * ‖B‖))
    (hν_lo : nuMin B θ ≤ ν) (hν_hi : ν ≤ nuMax B θ)
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s)
    (hlow : ∀ u : E, (φψ_low : EReal) ≤ (quadModel f₀ g₀ B u : EReal) + ψ u)
    {N : ℕ} (hN : 1 ≤ N) :
    let φ := quadModel f₀ g₀ B
    ∃ j < N,
      ‖genGradStep ν (s (j + 1)) (s (j + 2))‖ ≤
        Real.sqrt (2 / ((N : ℝ) * θ) * (φ (s 0) + (ψ (s 0)).toReal - φψ_low)) := by
  dsimp only
  set φ := quadModel f₀ g₀ B
  let F : ℕ → ℝ := fun j ↦ φ (s j) + (ψ (s j)).toReal
  have hF_low : ∀ j, φψ_low ≤ F j := proxGradSeq_low_bound hψ0 hs hlow
  have hstep : ∀ k, ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2 ≤ (2 / θ) * (F k - F (k + 1)) := by
    intro k
    have hcor := cor_step_bound_G f₀ g₀ hB_symm hB_ne hθ_pos hθ_lt hν_lo hν_hi hψ0 hs k
    have h1 : (1 / 2) * θ * ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2 ≤ F k - F (k + 1) := by
      dsimp only [F]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / θ)
    have hcancel : (2 / θ) * ((1 / 2) * θ * ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2) =
        ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2 := by
      field_simp [hθ_pos.ne']
    linarith
  have hF1_le_F0 : F 1 ≤ F 0 := by
    have h0 := hstep 0
    have hnn : 0 ≤ ‖genGradStep ν (s 0) (s 1)‖ ^ 2 := sq_nonneg _
    have hpos : 0 < 2 / θ := by positivity
    nlinarith
  have hsum : ∑ j ∈ Finset.range N, ‖genGradStep ν (s (j + 1)) (s (j + 2))‖ ^ 2 ≤
      (2 / θ) * (F 0 - φψ_low) := by
    have htele : ∑ j ∈ Finset.range N, (F (j + 1) - F (j + 2)) = F 1 - F (N + 1) := by
      have h := Finset.sum_range_sub' (fun j ↦ F (j + 1)) N
      linarith
    calc ∑ j ∈ Finset.range N, ‖genGradStep ν (s (j + 1)) (s (j + 2))‖ ^ 2
        ≤ ∑ j ∈ Finset.range N, ((2 / θ) * (F (j + 1) - F (j + 2))) :=
          Finset.sum_le_sum fun j _ ↦ hstep (j + 1)
      _ = (2 / θ) * ∑ j ∈ Finset.range N, (F (j + 1) - F (j + 2)) := by
          rw [← Finset.mul_sum]
      _ = (2 / θ) * (F 1 - F (N + 1)) := by rw [htele]
      _ ≤ (2 / θ) * (F 0 - φψ_low) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hF_low (N + 1)]
  obtain ⟨j, hj, hj_le⟩ := exists_le_sqrt_avg hN (fun _ _ ↦ norm_nonneg _) hsum
  refine ⟨j, hj, hj_le.trans (Real.sqrt_le_sqrt (le_of_eq ?_))⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  dsimp only [F]
  field_simp [hN_pos.ne', hθ_pos.ne']

/-- Minimum form of Theorem 4.6 (`thm:prox_grad_unconstrained_G`). -/
theorem thm_prox_grad_unconstrained_G_min [CompleteSpace E]
    (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ φψ_low : ℝ} {s : ℕ → E}
    (hB_ne : B ≠ 0) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / (4 * ‖B‖))
    (hν_lo : nuMin B θ ≤ ν) (hν_hi : ν ≤ nuMax B θ)
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s)
    (hlow : ∀ u : E, (φψ_low : EReal) ≤ (quadModel f₀ g₀ B u : EReal) + ψ u)
    {N : ℕ} (hN : 1 ≤ N) :
    let φ := quadModel f₀ g₀ B
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega))
      (fun j ↦ ‖genGradStep ν (s (j + 1)) (s (j + 2))‖) ≤
        Real.sqrt (2 / ((N : ℝ) * θ) * (φ (s 0) + (ψ (s 0)).toReal - φψ_low)) :=
  inf'_le_of_exists_lt hN
    (thm_prox_grad_unconstrained_G f₀ g₀ hB_symm hB_ne hθ_pos hθ_lt hν_lo hν_hi hψ0 hs hlow hN)

/-- Zero-indexed variant of Theorem 4.6 (`thm:prox_grad_unconstrained_G`):
$\min_{0 \le j < N} \|G_\nu(s_j)\| \le \sqrt{\frac{2}{N \theta}((\varphi + \psi)(s_0) -
(\varphi + \psi)_{\mathrm{low}})}$. -/
theorem thm_prox_grad_unconstrained_G_zero [CompleteSpace E]
    (f₀ : ℝ) (g₀ : E) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫ = ⟪u, B v⟫) {ψ : E → EReal} {ν θ φψ_low : ℝ} {s : ℕ → E}
    (hB_ne : B ≠ 0) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / (4 * ‖B‖))
    (hν_lo : nuMin B θ ≤ ν) (hν_hi : ν ≤ nuMax B θ)
    (hψ0 : ψ (s 0) ≠ ⊤) (hs : IsProxGradSeq (quadModel f₀ g₀ B) ψ ν s)
    (hlow : ∀ u : E, (φψ_low : EReal) ≤ (quadModel f₀ g₀ B u : EReal) + ψ u)
    {N : ℕ} (hN : 1 ≤ N) :
    let φ := quadModel f₀ g₀ B
    ∃ j < N,
      ‖genGradStep ν (s j) (s (j + 1))‖ ≤
        Real.sqrt (2 / ((N : ℝ) * θ) * (φ (s 0) + (ψ (s 0)).toReal - φψ_low)) := by
  dsimp only
  set φ := quadModel f₀ g₀ B
  let F : ℕ → ℝ := fun j ↦ φ (s j) + (ψ (s j)).toReal
  have hF_low : ∀ j, φψ_low ≤ F j := proxGradSeq_low_bound hψ0 hs hlow
  have hstep : ∀ k, ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2 ≤ (2 / θ) * (F k - F (k + 1)) := by
    intro k
    have hcor := cor_step_bound_G f₀ g₀ hB_symm hB_ne hθ_pos hθ_lt hν_lo hν_hi hψ0 hs k
    have h1 : (1 / 2) * θ * ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2 ≤ F k - F (k + 1) := by
      dsimp only [F]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / θ)
    have hcancel : (2 / θ) * ((1 / 2) * θ * ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2) =
        ‖genGradStep ν (s k) (s (k + 1))‖ ^ 2 := by
      field_simp [hθ_pos.ne']
    linarith
  have hsum : ∑ j ∈ Finset.range N, ‖genGradStep ν (s j) (s (j + 1))‖ ^ 2 ≤
      (2 / θ) * (F 0 - φψ_low) := by
    have htele : ∑ j ∈ Finset.range N, (F j - F (j + 1)) = F 0 - F N := by
      have h := Finset.sum_range_sub' F N
      linarith
    calc ∑ j ∈ Finset.range N, ‖genGradStep ν (s j) (s (j + 1))‖ ^ 2
        ≤ ∑ j ∈ Finset.range N, ((2 / θ) * (F j - F (j + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hstep j
      _ = (2 / θ) * ∑ j ∈ Finset.range N, (F j - F (j + 1)) := by
          rw [← Finset.mul_sum]
      _ = (2 / θ) * (F 0 - F N) := by rw [htele]
      _ ≤ (2 / θ) * (F 0 - φψ_low) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hF_low N]
  obtain ⟨j, hj, hj_le⟩ := exists_le_sqrt_avg hN (fun _ _ ↦ norm_nonneg _) hsum
  refine ⟨j, hj, hj_le.trans (Real.sqrt_le_sqrt (le_of_eq ?_))⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  dsimp only [F]
  field_simp [hN_pos.ne', hθ_pos.ne']

end ComplexityTheorems

end

end Papers.arxiv_2103_15993
