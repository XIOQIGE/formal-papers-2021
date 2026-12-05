module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Papers.arxiv_2111_15062.DepthStructure

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Evaluations and Low-Depth Structure of Continuous Multiple Zeta Values

Formalizes Lemma 3.3, Proposition `\label{algebra}` (3.4), and Remarks 3.5–3.7 in Section 3.2 of
`arXiv:2111.15062` (`main.tex`, v2 lines 144–157, 472–575): the
symmetric permutation partial-fraction identity (general field and positive real forms, plus the
literal nonzero-only counterexample), exact depth-2 shifted evaluations,
$\zeta^{\mathcal{C}}(1, 2) = \log 2$, depth-2 and depth-3 $\mathbb{Q}$-span membership, the
unit-cube integral representation of $\zeta^{\mathcal{C}}(1, \dots, 1, 2)$, exact dimensions for
$r = 1, 2$, strict inequality $\dim_{\mathbb{Q}} \mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} <
2^{r - 1}$ for $r \ge 4$, generator equality $\mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} =
\text{shiftedUnitTwoGenSpace } r$ for $r = 1, 2, 3$, and Yamamoto's alternating unit-cube
integrals for $\zeta^\star(2, \dots, 2)$ and $\zeta^\star(1, 2, \dots, 2)$ (Remark 3.7).

## Formalization Notes

- In Lemma 3.3 (`v2`, `lines 472–476`), the hypothesis $x_1, \dots, x_r \neq 0$ alone is
  insufficient: partial sums $x_{\sigma(1)} + \dots + x_{\sigma(j)}$ can vanish (witnessed by
  `inv_prod_literal_nonzero_counterexample` at `x = ![1, -1]`). The identity implicitly assumes
  nonvanishing prefix sums along every permutation (established in
  `inv_prod_eq_sum_perm_inv_prefix_prod_field`), or positivity $0 < x_i$ as used in its proof via
  $\int_1^\infty e^{-x_i t_i}\,dt_i$ and in Proposition `\label{algebra}` (iii)
  (`inv_prod_eq_sum_perm_inv_prefix_prod`).
- In Proposition `\label{algebra}` (i) (`v2`, `line 496`), $k_1, k_2 \ge 2$ omits $k_1 = 1$ used
  for $\zeta^{\mathcal{C}}(1, 2) = \log 2$; `contMZVReal_depth_two_mem_span` covers all $k_1 \ge 1,
  k_2 \ge 2$.
- In Remark 3.7 (`v2`, `lines 562–575`), the odd-dimensional integral $\int_{[0, 1]^{2k + 1}}
  (\mathrm{altUnitPoly}(2k + 1, x))^{-1}\,dx = \zeta^\star(1, 2, \dots, 2)$ requires $k \ge 1$
  (`integral_altUnitPoly_odd`): at $k = 0$, $\int_0^1 (1 - x_1)^{-1}\,dx_1 = +\infty$ and
  $\zeta^\star(1)$ diverges. Moreover, `main.tex` indexes $\zeta^\star(k_1, \dots, k_r)$ over
  $0 < n_1 \le \dots \le n_r$, whereas `MultipleZeta.multipleZetaStar` indexes over antitone
  tuples, so `main.tex`'s $\zeta^\star(1, 2, \dots, 2)$ equals
  `MultipleZeta.multipleZetaStar (List.replicate k 2 ++ [1])` (bridged explicitly in
  `multipleZetaStar_reverse_eq_tsum_monotone`).
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set Topology

/-! ### 1. Explicit Evaluations and Unit-Cube Integral (Proposition `\label{algebra}`) -/

section ExplicitEvaluations

/-- Exact depth-2 shifted evaluation (Proposition `\label{algebra}` (i)):
$\zeta^{\mathcal{C}}_{m_1, m_2}(1, 2) = \frac{\log(m_1 + m_2) - \log m_1}{m_2}$. -/
theorem shiftedUnitTwoMZV_depth_two {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    shiftedUnitTwoMZV ![m₁, m₂] = (Real.log (m₁ + m₂ : ℝ) - Real.log (m₁ : ℝ)) / (m₂ : ℝ) := by
  have hm : ∀ i : Fin 2, 1 ≤ (![m₁, m₂] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  obtain ⟨_, heval⟩ := partialSumDomain_peel_last ![m₁, m₂] (unitTwoIndex 2) hm
    (unitTwoIndex_admissible 2) (by simp)
  rw [shiftedUnitTwoMZV_def, heval]
  have h2_last : unitTwoIndex 2 (Fin.last 1) = 2 := by simp
  simp only [h2_last, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul]
  let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hpre : em.symm ⁻¹' partialSumDomain (fun i : Fin 1 ↦ ((![m₁, m₂] i.castSucc : ℕ) : ℝ)) =
      Set.Ici (m₁ : ℝ) := by
    ext u; simp [em, mem_partialSumDomain_iff, prevVal_def]
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm.setIntegral_preimage_emb
    em.symm.measurableEmbedding _ _, hpre, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hfun : (fun u : ℝ ↦ sepIntegrand (fun j : Fin 1 ↦ unitTwoIndex 2 j.castSucc) (em.symm u) *
      (em.symm u (Fin.last 0) + ((![m₁, m₂] (Fin.last 1) : ℕ) : ℝ))⁻¹) =
      fun u : ℝ ↦ (u * (u + (m₂ : ℝ)))⁻¹ := funext fun u ↦ by
    simp [em, sepIntegrand_def]; ring
  rw [hfun]
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (by omega : 0 < m₂)
  let F : ℝ → ℝ := fun u ↦ (m₂ : ℝ)⁻¹ * (Real.log u - Real.log (u + (m₂ : ℝ)))
  have hderiv : ∀ u ∈ Set.Ici (m₁ : ℝ), HasDerivAt F ((u * (u + (m₂ : ℝ)))⁻¹) u := fun u hu ↦ by
    have hu_pos : 0 < u := hm1_pos.trans_le (mem_Ici.mp hu)
    have huc_pos : 0 < u + (m₂ : ℝ) := by linarith
    have h1 : HasDerivAt (fun x ↦ Real.log x - Real.log (x + (m₂ : ℝ)))
        (u⁻¹ - 1 / (u + (m₂ : ℝ))) u :=
      (Real.hasDerivAt_log hu_pos.ne').sub
        (((hasDerivAt_id' u).add_const (m₂ : ℝ)).log huc_pos.ne')
    convert h1.const_mul (m₂ : ℝ)⁻¹ using 1
    field_simp [hm2_pos.ne', hu_pos.ne', huc_pos.ne']; ring
  have hnonneg : ∀ u ∈ Set.Ioi (m₁ : ℝ), 0 ≤ (u * (u + (m₂ : ℝ)))⁻¹ := fun u hu ↦ by
    have hu_pos : 0 < u := hm1_pos.trans (mem_Ioi.mp hu); positivity
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ -((m₂ : ℝ)⁻¹ * Real.log (1 + (m₂ : ℝ) / u))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun u : ℝ ↦ (1 : ℝ) + (m₂ : ℝ) / u) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at hdiv
      have hlog : Tendsto (fun u : ℝ ↦ Real.log (1 + (m₂ : ℝ) / u)) atTop (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      simpa using (hlog.const_mul (m₂ : ℝ)⁻¹).neg
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    have huc : 0 < u + (m₂ : ℝ) := by linarith
    have heq : 1 + (m₂ : ℝ) / u = (u + (m₂ : ℝ)) / u := by field_simp [hu.ne']
    dsimp only [F]; rw [heq, Real.log_div huc.ne' hu.ne']; ring
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]; dsimp [F]; ring

/-- $\zeta^{\mathcal{C}}(1, 2) = \log 2$ (Proposition `\label{algebra}` (i)). -/
theorem contMZVReal_one_two : contMZVReal ![1, 2] = Real.log 2 := by
  have h12 : (![1, 2] : Fin 2 → ℕ) = unitTwoIndex 2 := by ext i; fin_cases i <;> simp
  have h11 : (![1, 1] : Fin 2 → ℕ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  rw [h12, ← shiftedUnitTwoMZV_ones 2, ← h11, shiftedUnitTwoMZV_depth_two le_rfl le_rfl]; norm_num

private lemma shiftedUnitTwoGenSpace_two_eq :
    shiftedUnitTwoGenSpace 2 = Submodule.span ℚ ({Real.log 2, 1} : Set ℝ) := by
  apply le_antisymm
  · rw [shiftedUnitTwoGenSpace_def, Submodule.span_le]
    rintro v ⟨s, m, hs, hm, hsum, rfl⟩; rw [SetLike.mem_coe]
    match s with
    | 0 => omega
    | 1 =>
      have hm0 : m 0 = 2 := by simpa using hsum
      have hval : shiftedUnitTwoMZV m = ((1 / 2 : ℚ)) • (1 : ℝ) := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_def, shiftedContMZVReal_singleton (hm 0) (by simp)]
        simp [hm0]; norm_num
      rw [hval]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | 2 =>
      have h01 : m 0 + m 1 = 2 := by simpa [Fin.sum_univ_two] using hsum
      have hm_eq : m = ![1, 1] := by
        ext i; have := hm 0; have := hm 1; fin_cases i <;> simp <;> omega
      rw [hm_eq, shiftedUnitTwoMZV_depth_two le_rfl le_rfl]
      norm_num; exact Submodule.subset_span (by simp)
    | s' + 3 =>
      have hge : s' + 3 ≤ ∑ i : Fin (s' + 3), m i := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hm i
      omega
  · rw [Submodule.span_le]; intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
    rw [SetLike.mem_coe]; rcases hv with rfl | rfl
    · have : Real.log 2 = shiftedUnitTwoMZV ![1, 1] := by
        rw [shiftedUnitTwoMZV_depth_two le_rfl le_rfl]; norm_num
      rw [this]
      exact shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace (by omega)
        (fun i ↦ by fin_cases i <;> decide) (by simp)
    · have : (1 : ℝ) = (2 : ℚ) • shiftedUnitTwoMZV ![2] := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_def, shiftedContMZVReal_singleton (by decide) (by simp)]
        simp; norm_num
      rw [this]
      exact Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace le_rfl
        (fun i ↦ by fin_cases i; decide) (by simp))

/-- Depth-2 $\mathbb{Q}$-span membership (Proposition `\label{algebra}` (i)):
$\zeta^{\mathcal{C}}(k_1, k_2) \in \mathbb{Q} \log 2 + \mathbb{Q}$ for $k_1 \ge 1, k_2 \ge 2$. -/
theorem contMZVReal_depth_two_mem_span {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 2 ≤ k₂) :
    contMZVReal ![k₁, k₂] ∈ Submodule.span ℚ ({Real.log 2, 1} : Set ℝ) := by
  rw [← shiftedUnitTwoGenSpace_two_eq]
  exact depthSpace_le_shiftedUnitTwoGenSpace 2 (by omega) (contMZVReal_mem_depthSpace
    (fun i hi ↦ by fin_cases i <;> first | exact hk₁ | (simp at hi))
    (fun i hi ↦ by fin_cases i <;> first | exact hk₂ | (simp at hi)))

private lemma shiftedUnitTwoGenSpace_three_eq :
    shiftedUnitTwoGenSpace 3 =
      Submodule.span ℚ ({contMZVReal ![1, 1, 2], Real.log 3, Real.log 2, 1} : Set ℝ) := by
  have h112 : (![1, 1, 2] : Fin 3 → ℕ) = unitTwoIndex 3 := by ext i; fin_cases i <;> simp
  apply le_antisymm
  · rw [shiftedUnitTwoGenSpace_def, Submodule.span_le]
    rintro v ⟨s, m, hs, hm, hsum, rfl⟩; rw [SetLike.mem_coe]
    match s with
    | 0 => omega
    | 1 =>
      have hm0 : m 0 = 3 := by simpa using hsum
      have hval : shiftedUnitTwoMZV m = ((1 / 3 : ℚ)) • (1 : ℝ) := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_def, shiftedContMZVReal_singleton (hm 0) (by simp)]
        simp [hm0]; norm_num
      rw [hval]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    | 2 =>
      have h01 : m 0 + m 1 = 3 := by simpa [Fin.sum_univ_two] using hsum
      have h0 := hm 0; have h1 := hm 1
      have hcases : (m 0 = 1 ∧ m 1 = 2) ∨ (m 0 = 2 ∧ m 1 = 1) := by omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hm_eq : m = ![1, 2] := by ext i; fin_cases i <;> simp [ha, hb]
        rw [hm_eq, shiftedUnitTwoMZV_depth_two le_rfl (by omega)]
        have hval : (Real.log ((1 : ℕ) + (2 : ℕ) : ℝ) - Real.log ((1 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) =
            ((1 / 2 : ℚ)) • Real.log 3 := by rw [Rat.smul_def]; norm_num; ring
        rw [hval]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · have hm_eq : m = ![2, 1] := by ext i; fin_cases i <;> simp [ha, hb]
        rw [hm_eq, shiftedUnitTwoMZV_depth_two (by omega) le_rfl]
        have hval : (Real.log ((2 : ℕ) + (1 : ℕ) : ℝ) - Real.log ((2 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) =
            Real.log 3 - Real.log 2 := by norm_num
        rw [hval]
        exact sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    | 3 =>
      have h012 : m 0 + m 1 + m 2 = 3 := by simpa [Fin.sum_univ_three, add_assoc] using hsum
      have hm_eq : m = fun _ ↦ 1 := by
        ext i; have := hm 0; have := hm 1; have := hm 2; fin_cases i <;> dsimp <;> omega
      rw [hm_eq, shiftedUnitTwoMZV_ones 3, ← h112]; exact Submodule.subset_span (by simp)
    | s' + 4 =>
      have hge : s' + 4 ≤ ∑ i : Fin (s' + 4), m i := by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hm i
      omega
  · rw [Submodule.span_le]; intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv
    rw [SetLike.mem_coe]
    have hlog3 : Real.log 3 ∈ shiftedUnitTwoGenSpace 3 := by
      have : Real.log 3 = (2 : ℚ) • shiftedUnitTwoMZV ![1, 2] := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_depth_two le_rfl (by omega)]; norm_num; ring
      rw [this]
      exact Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace (by omega)
        (fun i ↦ by fin_cases i <;> decide) (by simp [Fin.sum_univ_two]))
    rcases hv with rfl | rfl | rfl | rfl
    · rw [h112, ← shiftedUnitTwoMZV_ones 3]
      exact shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace (by omega) (fun _ ↦ le_rfl) (by simp)
    · exact hlog3
    · have : Real.log 2 = Real.log 3 - shiftedUnitTwoMZV ![2, 1] := by
        rw [shiftedUnitTwoMZV_depth_two (by omega) le_rfl]; norm_num
      rw [this]
      exact sub_mem hlog3 (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace (by omega)
        (fun i ↦ by fin_cases i <;> decide) (by simp [Fin.sum_univ_two]))
    · have : (1 : ℝ) = (3 : ℚ) • shiftedUnitTwoMZV ![3] := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_def, shiftedContMZVReal_singleton (by decide) (by simp)]
        simp; norm_num
      rw [this]
      exact Submodule.smul_mem _ _ (shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace le_rfl
        (fun i ↦ by fin_cases i; decide) (by simp))

/-- Depth-3 $\mathbb{Q}$-span membership (Proposition `\label{algebra}` (ii)):
$\zeta^{\mathcal{C}}(k_1, k_2, k_3) \in \mathbb{Q} \zeta^{\mathcal{C}}(1, 1, 2) +
\mathbb{Q} \log 3 + \mathbb{Q} \log 2 + \mathbb{Q}$. -/
theorem contMZVReal_depth_three_mem_span {k₁ k₂ k₃ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 2 ≤ k₃) :
    contMZVReal ![k₁, k₂, k₃] ∈
      Submodule.span ℚ ({contMZVReal ![1, 1, 2], Real.log 3, Real.log 2, 1} : Set ℝ) := by
  rw [← shiftedUnitTwoGenSpace_three_eq]
  exact depthSpace_le_shiftedUnitTwoGenSpace 3 (by omega) (contMZVReal_mem_depthSpace
    (fun i hi ↦ by fin_cases i <;> first | exact hk₁ | exact hk₂ | (simp at hi))
    (fun i hi ↦ by fin_cases i <;> first | exact hk₃ | (simp at hi)))

/-- General field version of Lemma 3.3 (`main.tex`, v2 lines 472–476): if all entries and all
permutation prefix sums of $x : \mathrm{Fin}\,r \to \mathbb{k}$ are nonzero, then
$(\prod_i x_i)^{-1} = \sum_{\sigma \in S_r} (\prod_j \sum_{i \le j} x_{\sigma(i)})^{-1}$. -/
theorem inv_prod_eq_sum_perm_inv_prefix_prod_field {𝕜 : Type*} [Field 𝕜] (r : ℕ) (x : Fin r → 𝕜)
    (hx : ∀ i, x i ≠ 0)
    (hsum : ∀ (σ : Equiv.Perm (Fin r)) (j : Fin r), ∑ i ∈ Finset.Iic j, x (σ i) ≠ 0) :
    (∏ i : Fin r, x i)⁻¹ =
      ∑ σ : Equiv.Perm (Fin r), (∏ j : Fin r, ∑ i ∈ Finset.Iic j, x (σ i))⁻¹ := by
  revert x hx hsum
  induction r with
  | zero => intro x _ _; simp
  | succ r ih =>
    intro x hx hsum
    let e : Fin (r + 1) × Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin (r + 1)) :=
      Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (finRotate (r + 1)))
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsum_ne : ∑ i : Fin (r + 1), x i ≠ 0 := by
      simpa [show Finset.Iic (Fin.last r) = Finset.univ from by ext i; simp [Fin.le_last]]
        using hsum 1 (Fin.last r)
    have hprod_ne : ∏ i : Fin (r + 1), x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
    have hinner : ∀ a : Fin (r + 1),
        (∑ τ : Equiv.Perm (Fin r),
          (∏ j : Fin (r + 1), ∑ i ∈ Finset.Iic j, x (e (a, τ) i))⁻¹) =
        (∑ i : Fin (r + 1), x i)⁻¹ * (x a * (∏ i : Fin (r + 1), x i)⁻¹) := fun a ↦ by
      have hsub_sum_eq : ∀ (τ : Equiv.Perm (Fin r)) (j : Fin r),
          ∑ i ∈ Finset.Iic j.castSucc, x (e (a, τ) i) =
          ∑ k ∈ Finset.Iic j, x (Equiv.swap 0 a (τ k).succ) := fun τ j ↦ by
        have hIic : Finset.Iic j.castSucc = (Finset.Iic j).map Fin.castSuccEmb := by
          ext i; simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · intro hi
            have hlt : i.1 < r := by
              have := Fin.le_def.mp hi; simp only [Fin.val_castSucc] at this; omega
            exact ⟨⟨i.1, hlt⟩, Fin.le_def.mpr (by simpa [Fin.le_def] using hi), Fin.ext rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact Fin.castSucc_le_castSucc_iff.mpr hk
        rw [hIic, Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change x ((Equiv.Perm.decomposeFin.symm (a, τ)) (finRotate (r + 1) k.castSucc)) = _
        have hrot : finRotate (r + 1) k.castSucc = k.succ := finRotate_of_lt k.isLt
        rw [hrot, Equiv.Perm.decomposeFin_symm_apply_succ]
      have hterm : ∀ τ : Equiv.Perm (Fin r),
          (∏ j : Fin (r + 1), ∑ i ∈ Finset.Iic j, x (e (a, τ) i))⁻¹ =
          (∑ i : Fin (r + 1), x i)⁻¹ *
            (∏ j : Fin r, ∑ k ∈ Finset.Iic j, x (Equiv.swap 0 a (τ k).succ))⁻¹ := fun τ ↦ by
        rw [Fin.prod_univ_castSucc, mul_inv, mul_comm]
        congr 1
        · congr 1
          rw [show Finset.Iic (Fin.last r) = Finset.univ from by ext i; simp [Fin.le_last]]
          exact Equiv.sum_comp (e (a, τ)) x
        · congr 1; refine Finset.prod_congr rfl fun j _ ↦ hsub_sum_eq τ j
      simp_rw [hterm, ← Finset.mul_sum]
      have hsub_ne : ∀ (τ : Equiv.Perm (Fin r)) (j : Fin r),
          ∑ k ∈ Finset.Iic j, x (Equiv.swap 0 a (τ k).succ) ≠ 0 := fun τ j ↦ by
        rw [← hsub_sum_eq τ j]
        exact hsum (e (a, τ)) j.castSucc
      rw [← ih (fun k : Fin r ↦ x (Equiv.swap 0 a k.succ)) (fun k ↦ hx _) hsub_ne]
      congr 1
      have hp : ∏ i : Fin (r + 1), x i = x a * ∏ k : Fin r, x (Equiv.swap 0 a k.succ) := by
        rw [← Equiv.prod_comp (Equiv.swap 0 a) x, Fin.prod_univ_succ, Equiv.swap_apply_left]
      have hsub_prod_ne : ∏ k : Fin r, x (Equiv.swap 0 a k.succ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hx _
      rw [hp]; field_simp [hx a, hsub_prod_ne]
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp [hsum_ne, hprod_ne]

/-- Positive real version of Lemma 3.3 (`main.tex`, v2 lines 472–476). -/
theorem inv_prod_eq_sum_perm_inv_prefix_prod :
    ∀ (r : ℕ) (x : Fin r → ℝ), (∀ i, 0 < x i) →
      (∏ i : Fin r, x i)⁻¹ =
        ∑ σ : Equiv.Perm (Fin r), (∏ j : Fin r, ∑ i ∈ Finset.Iic j, x (σ i))⁻¹ :=
  fun r x hx ↦
    inv_prod_eq_sum_perm_inv_prefix_prod_field r x (fun i ↦ (hx i).ne') fun _ j ↦
      (Finset.sum_pos (fun _ _ ↦ hx _) ⟨j, Finset.mem_Iic.mpr le_rfl⟩).ne'

/-- Counterexample showing Lemma 3.3 (`main.tex`, v2 lines 472–476) fails under $x_i \neq 0$
alone without nonvanishing partial sums: at $x = (1, -1)$, $x_0 + x_1 = 0$. -/
theorem inv_prod_literal_nonzero_counterexample :
    ∃ x : Fin 2 → ℝ, (∀ i, x i ≠ 0) ∧
      (∏ i : Fin 2, x i)⁻¹ ≠
        ∑ σ : Equiv.Perm (Fin 2), (∏ j : Fin 2, ∑ i ∈ Finset.Iic j, x (σ i))⁻¹ := by
  refine ⟨![1, -1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have hprod : (∏ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i)⁻¹ = -1 := by
    rw [Fin.prod_univ_two]; norm_num
  have hsum_zero : ∀ σ : Equiv.Perm (Fin 2),
      (∏ j : Fin 2, ∑ i ∈ Finset.Iic j, (![1, -1] : Fin 2 → ℝ) (σ i))⁻¹ = 0 := fun σ ↦ by
    have hall : ∑ i ∈ Finset.Iic (Fin.last 1), (![1, -1] : Fin 2 → ℝ) (σ i) = 0 := by
      rw [show Finset.Iic (Fin.last 1) = Finset.univ from
          Finset.ext fun i ↦ iff_of_true (Finset.mem_Iic.mpr (Fin.le_last i)) (Finset.mem_univ i),
        Equiv.sum_comp σ, Fin.sum_univ_two]
      norm_num
    rw [Fin.prod_univ_castSucc, hall, mul_zero, inv_zero]
  rw [hprod, Finset.sum_congr rfl fun σ _ ↦ hsum_zero σ, Finset.sum_const_zero]
  norm_num

private lemma hasFDerivAt_finset_prod_proj {n : ℕ} (S : Finset (Fin n)) (y : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ ∏ j ∈ S, z j)
      (∑ j ∈ S, (∏ t ∈ S.erase j, y t) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) y := by
  induction S using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) y
  | @insert a s ha ih =>
    have hmul := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).hasFDerivAt
      (x := y) |>.mul ih
    convert hmul using 1
    · ext z; exact Finset.prod_insert ha
    · rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]), smul_smul]; rfl

/-- Unit-cube integral representation (Proposition `\label{algebra}` (iii)):
$\zeta^{\mathcal{C}}(1, \dots, 1, 2) = \int_{[0, 1]^{r - 1}}
\frac{dy_1 \cdots dy_{r - 1}}{1 + y_1 + \dots + y_1 \cdots y_{r - 1}}$ for $r \ge 2$. -/
theorem contMZVReal_ones_two_eq_cube_integral {r : ℕ} (hr : 2 ≤ r) :
    contMZVReal (unitTwoIndex r) =
      ∫ y in Set.univ.pi (fun _ : Fin (r - 1) ↦ Set.Icc (0 : ℝ) 1),
        (1 + ∑ j : Fin (r - 1), ∏ i ∈ Finset.Iic j, y i)⁻¹ := by
  cases r with
  | zero => omega
  | succ r' =>
    change contMZVReal (unitTwoIndex (r' + 1)) =
      ∫ y in Set.univ.pi (fun _ : Fin r' ↦ Set.Icc (0 : ℝ) 1),
        (1 + ∑ j : Fin r', ∏ i ∈ Finset.Iic j, y i)⁻¹
    let s : Fin (r' + 1) → ℂ := fun j ↦ (unitTwoIndex (r' + 1) j : ℂ)
    have hs : s ∈ cmzvConvRegion (r' + 1) := by
      have hadm := unitTwoIndex_admissible (r' + 1)
      rw [cmzvRealConvRegion_def] at hadm; rw [cmzvConvRegion_def]
      intro i; simpa only [s, Complex.natCast_re] using hadm i
    have hsimp : contMZVReal (unitTwoIndex (r' + 1)) =
        ∫ x in openSimplex (r' + 1),
          ((∏ l : Fin (r' + 1), x l) * ∑ l : Fin (r' + 1), (x l)⁻¹)⁻¹ := by
      apply Complex.ofReal_injective
      rw [ofReal_contMZVReal, contMZV_eq_sum_contMZVSimplexIntegral hs]
      simp_rw [contMZVSimplexIntegral_def]
      rw [← MeasureTheory.integral_finsetSum _ fun σ _ ↦ integrableOn_contMZVSimplexIntegrand σ hs,
        ← integral_complex_ofReal]
      refine setIntegral_congr_fun (measurableSet_openSimplex (r' + 1)) fun x hx ↦ ?_
      have hx_pos : ∀ l : Fin (r' + 1), 0 < x l := fun l ↦ (mem_openSimplex_iff.mp hx).1 l |>.1
      have hterm : ∀ σ : Equiv.Perm (Fin (r' + 1)), contMZVSimplexIntegrand σ s x =
          (((∏ j : Fin (r' + 1), ∑ i ∈ Finset.Iic j, (x (σ i))⁻¹)⁻¹ *
            ((∑ l : Fin (r' + 1), (x l)⁻¹)⁻¹ * ∏ l : Fin (r' + 1), ((x l) ^ 2)⁻¹) : ℝ) : ℂ) :=
        fun σ ↦ by
          rw [contMZVSimplexIntegrand_apply]
          have h1 : ∀ j : Fin (r' + 1),
              ((∑ i ∈ Finset.Iic j, (x (σ i))⁻¹ : ℝ) : ℂ) ^ (-s j) =
              ((((∑ i ∈ Finset.Iic j, (x (σ i))⁻¹) ^ (unitTwoIndex (r' + 1) j))⁻¹ : ℝ) : ℂ) := by
            intro j
            have hA : 0 < ∑ i ∈ Finset.Iic j, (x (σ i))⁻¹ :=
              Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hx_pos _)) ⟨j, Finset.mem_Iic.mpr le_rfl⟩
            rw [show -s j = ((-((unitTwoIndex (r' + 1) j : ℝ)) : ℝ) : ℂ) by
                  simp only [s, Complex.ofReal_neg, Complex.ofReal_natCast],
              ← Complex.ofReal_cpow hA.le, Real.rpow_neg hA.le, Real.rpow_natCast]
          simp_rw [h1, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_prod,
            ← Complex.ofReal_mul]
          congr 1; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hcast_eq : ∀ j : Fin r', unitTwoIndex (r' + 1) j.castSucc = 1 := fun j ↦ by
            simp [unitTwoIndex_apply]; omega
          have hlast_eq : unitTwoIndex (r' + 1) (Fin.last r') = 2 := by simp
          have hsum_last : ∑ i ∈ Finset.Iic (Fin.last r'), (x (σ i))⁻¹ =
              ∑ l : Fin (r' + 1), (x l)⁻¹ := by
            rw [show Finset.Iic (Fin.last r') = Finset.univ from by ext i; simp [Fin.le_last]]
            exact Equiv.sum_comp σ fun l ↦ (x l)⁻¹
          simp_rw [hcast_eq, pow_one, hlast_eq, hsum_last, sq, mul_inv]
          rw [Finset.prod_inv_distrib]
          conv_rhs => rw [Fin.prod_univ_castSucc, hsum_last, mul_inv]
          ring
      simp_rw [hterm, ← Complex.ofReal_sum]; congr 1
      rw [← Finset.sum_mul, ← inv_prod_eq_sum_perm_inv_prefix_prod (r' + 1)
        (fun l ↦ (x l)⁻¹) (fun l ↦ inv_pos.mpr (hx_pos l)), Finset.prod_inv_distrib, inv_inv]
      have hp_pos : 0 < ∏ l : Fin (r' + 1), x l := Finset.prod_pos fun l _ ↦ hx_pos l
      have hsq : ∏ l : Fin (r' + 1), ((x l) ^ 2)⁻¹ = ((∏ l : Fin (r' + 1), x l) ^ 2)⁻¹ := by
        rw [Finset.prod_inv_distrib, ← Finset.prod_pow]
      rw [hsq, mul_inv]; field_simp [hp_pos.ne']
    let U : Set (Fin (r' + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
    have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    let Φ : (Fin (r' + 1) → ℝ) → (Fin (r' + 1) → ℝ) := fun y i ↦ ∏ j ∈ Finset.Ici i, y j
    let df : (Fin (r' + 1) → ℝ) → (Fin (r' + 1) → ℝ) →L[ℝ] (Fin (r' + 1) → ℝ) := fun y ↦
      ContinuousLinearMap.pi fun i ↦ ∑ j ∈ Finset.Ici i,
        (∏ t ∈ (Finset.Ici i).erase j, y t) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r' + 1) ↦ ℝ) j
    have hfderiv : ∀ y ∈ U, HasFDerivWithinAt Φ (df y) U y := fun y _ ↦
      (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_finset_prod_proj (Finset.Ici i) y).hasFDerivWithinAt
    have hprod_lt : ∀ (y : Fin (r' + 1) → ℝ) (S : Finset (Fin (r' + 1))),
        (∀ j, 0 < y j ∧ y j < 1) → S.Nonempty → ∏ j ∈ S, y j < 1 := fun y S hy01 ⟨a, ha⟩ ↦ by
      rw [← Finset.mul_prod_erase _ _ ha]
      have hle : ∏ j ∈ S.erase a, y j ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ (hy01 j).1.le) (fun j _ ↦ (hy01 j).2.le)
      have hpos : 0 < ∏ j ∈ S.erase a, y j := Finset.prod_pos fun j _ ↦ (hy01 j).1
      nlinarith [(hy01 a).1, (hy01 a).2]
    have himg : Φ '' U = openSimplex (r' + 1) := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; rw [mem_openSimplex_iff]
        have hy01 : ∀ j, 0 < y j ∧ y j < 1 := fun j ↦ hy j trivial
        refine ⟨fun i ↦ ⟨Finset.prod_pos fun j _ ↦ (hy01 j).1,
          hprod_lt y (Finset.Ici i) hy01 ⟨i, Finset.mem_Ici.mpr le_rfl⟩⟩, fun i₁ i₂ hlt ↦ ?_⟩
        have hsp : Finset.Ici i₁ = Finset.Ico i₁ i₂ ∪ Finset.Ici i₂ := by
          ext j; simp only [Finset.mem_Ici, Finset.mem_union, Finset.mem_Ico]
          exact ⟨fun h ↦ (lt_or_ge j i₂).imp (fun hlt' ↦ ⟨h, hlt'⟩) id,
            fun h ↦ h.elim And.left hlt.le.trans⟩
        have hdisj : Disjoint (Finset.Ico i₁ i₂) (Finset.Ici i₂) :=
          Finset.disjoint_left.mpr fun j hj1 hj2 ↦
            not_le.mpr (Finset.mem_Ico.mp hj1).2 (Finset.mem_Ici.mp hj2)
        dsimp only [Φ]; rw [hsp, Finset.prod_union hdisj]
        have hlt1 : ∏ j ∈ Finset.Ico i₁ i₂, y j < 1 :=
          hprod_lt y (Finset.Ico i₁ i₂) hy01 ⟨i₁, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
        have hp2 : 0 < ∏ j ∈ Finset.Ici i₂, y j := Finset.prod_pos fun j _ ↦ (hy01 j).1
        nlinarith
      · intro hx; obtain ⟨hx01, hmono⟩ := mem_openSimplex_iff.mp hx
        let y : Fin (r' + 1) → ℝ := fun i ↦
          if h : i.1 + 1 < r' + 1 then x i / x ⟨i.1 + 1, h⟩ else x i
        refine ⟨y, fun i _ ↦ ?_, funext fun i ↦ ?_⟩
        · dsimp only [y]; split_ifs with h
          · exact ⟨div_pos (hx01 i).1 (hx01 _).1,
              (div_lt_one (hx01 _).1).mpr (hmono (Fin.lt_def.mpr (by dsimp; omega)))⟩
          · exact hx01 i
        · induction hd : r' - i.1 generalizing i with
          | zero =>
            have hi : i = Fin.last r' := Fin.ext (by simp; omega); subst hi
            have hI : Finset.Ici (Fin.last r') = {Fin.last r'} := by
              ext j; simp [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
            simp [Φ, hI, y]
          | succ d ih =>
            have hlt : i.1 + 1 < r' + 1 := by omega
            let i' : Fin (r' + 1) := ⟨i.1 + 1, hlt⟩
            have hI : Finset.Ici i = insert i (Finset.Ici i') := by
              ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val,
                Fin.ext_iff, i']; omega
            have hni : i ∉ Finset.Ici i' := by simp [Fin.le_iff_val_le_val, i']
            have hΦ : Φ y i = y i * Φ y i' := by
              dsimp only [Φ]; rw [hI, Finset.prod_insert hni]
            rw [hΦ, ih i' (by dsimp [i']; omega)]
            simp only [y, hlt, ↓reduceDIte]; exact div_mul_cancel₀ _ (hx01 i').1.ne'
    have hinj : Set.InjOn Φ U := fun y₁ hy₁ y₂ hy₂ heq ↦ funext fun i ↦ by
      by_cases hlt : i.1 + 1 < r' + 1
      · let i' : Fin (r' + 1) := ⟨i.1 + 1, hlt⟩
        have hsp : ∀ y : Fin (r' + 1) → ℝ, Φ y i = y i * Φ y i' := fun y ↦ by
          have hI : Finset.Ici i = insert i (Finset.Ici i') := by
            ext j; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
              i']; omega
          dsimp only [Φ]; rw [hI, Finset.prod_insert (by simp [Fin.le_iff_val_le_val, i'])]
        have hp_pos : 0 < Φ y₁ i' := Finset.prod_pos fun j _ ↦ (hy₁ j trivial).1
        have h1 := congrFun heq i; have h2 := congrFun heq i'
        rw [hsp y₁, hsp y₂, h2] at h1; exact mul_right_cancel₀ (h2 ▸ hp_pos.ne') h1
      · have hi : i = Fin.last r' := Fin.ext (by simp; omega); subst hi
        have hI : Finset.Ici (Fin.last r') = {Fin.last r'} := by
          ext j; simp [Fin.le_iff_val_le_val, Fin.ext_iff]; omega
        simpa [Φ, hI] using congrFun heq (Fin.last r')
    have hdet : ∀ y ∈ U, |(df y).det| = ∏ t : Fin (r' + 1), (y t) ^ t.1 := fun y hy ↦ by
      have hdet_eq : (df y).det = ∏ t : Fin (r' + 1), (y t) ^ t.1 := by
        rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (r' + 1)))]
        let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (r' + 1))) (Pi.basisFun ℝ (Fin (r' + 1)))
          (df y : (Fin (r' + 1) → ℝ) →ₗ[ℝ] (Fin (r' + 1) → ℝ))
        have hM : ∀ i k : Fin (r' + 1), M i k =
            if i ≤ k then ∏ t ∈ (Finset.Ici i).erase k, y t else 0 := fun i k ↦ by
          simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
            ContinuousLinearMap.coe_coe, df, ContinuousLinearMap.pi_apply,
            FunLike.coe_sum, Finset.sum_apply, smul_apply,
            ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_Ici]
        have htri : M.IsUpperTriangular := fun i k hik ↦ by
          have hnot : ¬i ≤ k := not_le.mpr hik
          rw [hM i k, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        rw [Matrix.det_of_isUpperTriangular htri]
        have hdiag : (∏ i : Fin (r' + 1), M i i) = ∏ i : Fin (r' + 1), ∏ t ∈ Finset.Ioi i, y t := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hM i i]; simp only [le_rfl, ↓reduceIte]
          exact Finset.prod_congr (by
            ext t; simp only [Finset.mem_erase, Finset.mem_Ici, Finset.mem_Ioi, ne_comm]
            rw [and_comm, ← lt_iff_le_and_ne]) fun _ _ ↦ rfl
        rw [hdiag, Finset.prod_comm' (s := (Finset.univ : Finset (Fin (r' + 1))))
          (t := fun i ↦ Finset.Ioi i) (t' := (Finset.univ : Finset (Fin (r' + 1))))
          (s' := fun t ↦ Finset.Iio t) (f := fun _ t ↦ y t) (fun _ _ ↦ by simp)]
        refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [Finset.prod_const, Fin.card_Iio]
      rw [hdet_eq, abs_of_pos (Finset.prod_pos fun t _ ↦ pow_pos (hy t trivial).1 _)]
    rw [hsimp, ← himg, integral_image_eq_integral_abs_det_fderiv_smul volume hU_meas hfderiv hinj]
    have hsimp_int : Set.EqOn
        (fun y ↦ |(df y).det| • ((∏ l : Fin (r' + 1), Φ y l) * ∑ l : Fin (r' + 1), (Φ y l)⁻¹)⁻¹)
        (fun y ↦ (1 + ∑ j : Fin r', ∏ i ∈ Finset.Iic j, y i.castSucc)⁻¹) U := fun y hy ↦ by
      have hy_pos : ∀ t, 0 < y t := fun t ↦ (hy t trivial).1
      have hprod_Φ : (∏ l : Fin (r' + 1), Φ y l) = ∏ t : Fin (r' + 1), (y t) ^ (t.1 + 1) := by
        have hswap := Finset.prod_comm' (s := (Finset.univ : Finset (Fin (r' + 1))))
          (t := fun l ↦ Finset.Ici l) (t' := (Finset.univ : Finset (Fin (r' + 1))))
          (s' := fun t ↦ Finset.Iic t) (f := fun _ t ↦ y t) (fun _ _ ↦ by simp)
        simpa only [Φ, Finset.prod_const, Fin.card_Iic] using hswap
      have hpow_split : (∏ t : Fin (r' + 1), (y t) ^ (t.1 + 1)) =
          (∏ t : Fin (r' + 1), (y t) ^ t.1) * ∏ t : Fin (r' + 1), y t := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun t _ ↦ pow_succ _ _
      have hsum_eq : (∏ t : Fin (r' + 1), y t) * (∑ l : Fin (r' + 1), (Φ y l)⁻¹) =
          1 + ∑ j : Fin r', ∏ i ∈ Finset.Iic j, y i.castSucc := by
        rw [Finset.mul_sum, Fin.sum_univ_succ]; congr 1
        · have h0 : Finset.Ici (0 : Fin (r' + 1)) = Finset.univ := by ext t; simp
          dsimp only [Φ]; rw [h0]; exact mul_inv_cancel₀ (Finset.prod_pos fun t _ ↦ hy_pos t).ne'
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsp : (Finset.univ : Finset (Fin (r' + 1))) =
            Finset.Iio j.succ ∪ Finset.Ici j.succ := by
            ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici,
              true_iff]; exact lt_or_ge t j.succ
          have hdisj : Disjoint (Finset.Iio j.succ) (Finset.Ici j.succ) :=
            Finset.disjoint_left.mpr fun t h1 h2 ↦
              not_le.mpr (Finset.mem_Iio.mp h1) (Finset.mem_Ici.mp h2)
          have hΦ_pos : 0 < Φ y j.succ := Finset.prod_pos fun t _ ↦ hy_pos t
          rw [hsp, Finset.prod_union hdisj, mul_assoc, mul_inv_cancel₀ hΦ_pos.ne', mul_one]
          have hIio : Finset.Iio j.succ = (Finset.Iic j).map Fin.castSuccEmb := by
            ext t; simp only [Finset.mem_Iio, Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_Iic]
            constructor
            · intro ht
              have hlt : t.1 < r' := by
                have := Fin.lt_def.mp ht; simp only [Fin.val_succ] at this; omega
              exact ⟨⟨t.1, hlt⟩, Fin.le_def.mpr (by
                have := Fin.lt_def.mp ht; simp only [Fin.val_succ] at this; dsimp; omega),
                Fin.ext rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact Fin.lt_def.mpr (by
                have := Fin.le_def.mp ha; simp only [Fin.val_castSucc, Fin.val_succ]; omega)
          rw [hIio, Finset.prod_map]; rfl
      dsimp only; rw [smul_eq_mul, hdet y hy, hprod_Φ, hpow_split, mul_assoc, hsum_eq, mul_inv]
      have hd_pos : 0 < ∏ t : Fin (r' + 1), (y t) ^ t.1 :=
        Finset.prod_pos fun t _ ↦ pow_pos (hy_pos t) _
      field_simp [hd_pos.ne']
    rw [setIntegral_congr_fun hU_meas hsimp_int]
    let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r' + 1) ↦ ℝ) (Fin.last r')
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (r' + 1) ↦ ℝ) (Fin.last r')).symm
    have hpre : em.symm ⁻¹' U =
        Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin r' ↦ Set.Ioo (0 : ℝ) 1) := by
      ext ⟨u, y'⟩; simp only [mem_preimage, U, mem_univ_pi, mem_prod, Fin.forall_fin_succ']
      constructor
      · intro h
        refine ⟨by simpa [em] using h.2, fun i ↦ ?_⟩
        simpa [em, Fin.succAbove_last] using h.1 i
      · rintro ⟨hu, hy'⟩
        refine ⟨fun i ↦ by simpa [em, Fin.succAbove_last] using hy' i, by simpa [em] using hu⟩
    rw [← hmp.setIntegral_preimage_emb em.symm.measurableEmbedding _ U, hpre]
    have hcomp : (fun q : ℝ × (Fin r' → ℝ) ↦
          (1 + ∑ j : Fin r', ∏ i ∈ Finset.Iic j, em.symm q i.castSucc)⁻¹) =
        fun q ↦ (1 : ℝ) * (1 + ∑ j : Fin r', ∏ i ∈ Finset.Iic j, q.2 i)⁻¹ := funext fun q ↦ by
      rw [one_mul]; congr 2
      refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_; simp [em]
    rw [hcomp, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun y : Fin r' → ℝ ↦ (1 + ∑ j : Fin r', ∏ i ∈ Finset.Iic j, y i)⁻¹),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
      one_mul]
    have hae : (Set.univ.pi fun _ : Fin r' ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
        Set.univ.pi fun _ : Fin r' ↦ Set.Icc (0 : ℝ) 1 := by
      rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin r' ↦ volume)
    rw [Measure.restrict_congr_set hae]

end ExplicitEvaluations

/-! ### 2. Low-Depth Dimensions and Generator Equalities (Remarks) -/

section Remarks

/-- Depth-1 equality $\mathfrak{D}_1 \mathcal{Z}^{\mathcal{C}} = \text{shiftedUnitTwoGenSpace } 1$
(`main.tex`, v2 lines 556–560). -/
theorem depthSpace_eq_shiftedUnitTwoGenSpace_one : depthSpace 1 = shiftedUnitTwoGenSpace 1 := by
  apply le_antisymm (depthSpace_le_shiftedUnitTwoGenSpace 1 le_rfl)
  rw [shiftedUnitTwoGenSpace_def, Submodule.span_le]
  rintro v ⟨s, m, hs, hm, hsum, rfl⟩; rw [SetLike.mem_coe]
  match s with
  | 0 => omega
  | 1 =>
    have hm_eq : m = fun _ ↦ 1 := by ext i; fin_cases i; simpa using hsum
    rw [hm_eq, shiftedUnitTwoMZV_ones 1]
    exact contMZVReal_mem_depthSpace (fun i hi ↦ by omega) (fun i _ ↦ by simp)
  | s' + 2 =>
    have hge : s' + 2 ≤ ∑ i : Fin (s' + 2), m i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hm i
    omega

/-- $\dim_{\mathbb{Q}} \mathfrak{D}_1 \mathcal{Z}^{\mathcal{C}} = 1$ (`main.tex`, v2 line 542). -/
theorem finrank_depthSpace_one : Module.finrank ℚ (depthSpace 1) = 1 := by
  have heq : depthSpace 1 = Submodule.span ℚ ({(1 : ℝ)} : Set ℝ) := by
    rw [depthSpace_eq_shiftedUnitTwoGenSpace_one]
    apply le_antisymm
    · rw [shiftedUnitTwoGenSpace_def, Submodule.span_le]
      rintro v ⟨s, m, hs, hm, hsum, rfl⟩; rw [SetLike.mem_coe]
      match s with
      | 0 => omega
      | 1 =>
        have hm0 : m 0 = 1 := by simpa using hsum
        rw [shiftedUnitTwoMZV_def, shiftedContMZVReal_singleton (hm 0) (by simp)]
        simp only [hm0, unitTwoIndex_apply, Fin.val_zero, zero_add, ite_true, Nat.cast_ofNat,
          Nat.reduceSub, pow_one, Nat.cast_one, inv_one, mul_one]
        rw [show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num]
        exact Submodule.subset_span (Set.mem_singleton _)
      | s' + 2 =>
        have hge : s' + 2 ≤ ∑ i : Fin (s' + 2), m i := by
          simpa using Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ hm i
        omega
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have h1 : (1 : ℝ) = shiftedUnitTwoMZV (fun _ : Fin 1 ↦ 1) := by
        rw [shiftedUnitTwoMZV_ones 1, show unitTwoIndex 1 = fun _ ↦ 2 by ext i; fin_cases i; simp,
          contMZVReal_singleton le_rfl]; norm_num
      rw [h1]; exact shiftedUnitTwoMZV_mem_shiftedUnitTwoGenSpace le_rfl (fun _ ↦ le_rfl) (by simp)
  rw [heq, finrank_span_singleton (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Depth-2 equality $\mathfrak{D}_2 \mathcal{Z}^{\mathcal{C}} = \text{shiftedUnitTwoGenSpace } 2$
(`main.tex`, v2 lines 556–560). -/
theorem depthSpace_eq_shiftedUnitTwoGenSpace_two : depthSpace 2 = shiftedUnitTwoGenSpace 2 := by
  apply le_antisymm (depthSpace_le_shiftedUnitTwoGenSpace 2 (by omega))
  rw [shiftedUnitTwoGenSpace_two_eq, Submodule.span_le]
  intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv; rw [SetLike.mem_coe]
  rcases hv with rfl | rfl
  · rw [← contMZVReal_one_two]
    exact contMZVReal_mem_depthSpace
      (fun i _ ↦ by fin_cases i <;> decide)
      (fun i hi ↦ by fin_cases i <;> first | decide | (simp at hi))
  · have h1 : (1 : ℝ) ∈ depthSpace 1 := by
      have : (1 : ℝ) = contMZVReal (fun _ : Fin 1 ↦ 2) := by
        rw [contMZVReal_singleton le_rfl]; norm_num
      rw [this]; exact contMZVReal_mem_depthSpace (fun i hi ↦ by omega) (fun _ _ ↦ le_rfl)
    exact depthSpace_le_succ le_rfl h1

/-- $\dim_{\mathbb{Q}} \mathfrak{D}_2 \mathcal{Z}^{\mathcal{C}} = 2$, via transcendence of
$\log 2$ (`main.tex`, v2 lines 542–544). -/
theorem finrank_depthSpace_two : Module.finrank ℚ (depthSpace 2) = 2 := by
  have heq : depthSpace 2 = Submodule.span ℚ (Set.range (![Real.log 2, (1 : ℝ)] : Fin 2 → ℝ)) := by
    rw [depthSpace_eq_shiftedUnitTwoGenSpace_two, shiftedUnitTwoGenSpace_two_eq]
    congr 1; ext x; simp [or_comm]
  have hli : LinearIndependent ℚ (![Real.log 2, (1 : ℝ)] : Fin 2 → ℝ) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def,
      mul_one] at hg
    have hg0 : g 0 = 0 := by
      by_contra hne
      have hrat : Real.log 2 = ((-g 1 / g 0 : ℚ) : ℝ) := by
        push_cast; field_simp [Rat.cast_ne_zero.mpr hne]; linarith
      exact Real.transcendental_rat_log_two.irrational.ne_rat (-g 1 / g 0) hrat
    have hg1 : g 1 = 0 := by
      rw [hg0, Rat.cast_zero, zero_mul, zero_add] at hg; exact_mod_cast hg
    fin_cases i <;> assumption
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exact span of depth-2 shifted generators (`main.tex`, v2 line 548):
$\langle \zeta^{\mathcal{C}}_{m_1, m_2}(1, 2) \mid m_1 + m_2 = r, m_1, m_2 \ge 1
\rangle_{\mathbb{Q}} = \langle \log 2, \dots, \log r \rangle_{\mathbb{Q}}$ for $r \ge 2$. -/
theorem shiftedDepthTwoGen_eq_logSpan {r : ℕ} (hr : 2 ≤ r) :
    Submodule.span ℚ
      {v : ℝ | ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ = r ∧ v = shiftedUnitTwoMZV ![m₁, m₂]} =
    Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' Set.Icc 2 r) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro v ⟨m₁, m₂, hm₁, hm₂, hsum, rfl⟩; rw [SetLike.mem_coe]
    rw [shiftedUnitTwoMZV_depth_two hm₁ hm₂,
      show (m₁ : ℝ) + (m₂ : ℝ) = (r : ℝ) by exact_mod_cast hsum,
      div_eq_inv_mul, show ((m₂ : ℝ))⁻¹ = (((m₂ : ℚ)⁻¹ : ℚ) : ℝ) by push_cast; rfl, ← Rat.smul_def]
    refine Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨r, ⟨hr, le_rfl⟩, rfl⟩) ?_)
    by_cases h1 : m₁ = 1
    · subst h1; simp
    · exact Submodule.subset_span ⟨m₁, ⟨by omega, by omega⟩, rfl⟩
  · rw [Submodule.span_le]; rintro _ ⟨k, ⟨hk2, hkr⟩, rfl⟩; rw [SetLike.mem_coe]; dsimp only
    have hlogr : Real.log (r : ℝ) ∈ Submodule.span ℚ
        {v : ℝ | ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ m₁ + m₂ = r ∧ v = shiftedUnitTwoMZV ![m₁, m₂]} := by
      have hrel : Real.log (r : ℝ) = ((r - 1 : ℕ) : ℚ) • shiftedUnitTwoMZV ![1, r - 1] := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_depth_two le_rfl (by omega)]
        have hsum : (1 : ℝ) + ((r - 1 : ℕ) : ℝ) = (r : ℝ) := by
          exact_mod_cast (by omega : 1 + (r - 1) = r)
        have hne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : r - 1 ≠ 0)
        simp only [Nat.cast_one, hsum, Real.log_one, sub_zero, Rat.cast_natCast]
        field_simp [hne]
      rw [hrel]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨1, r - 1, le_rfl, by omega, by omega, rfl⟩)
    by_cases hkeq : k = r
    · subst hkeq; exact hlogr
    · have hrel : Real.log (k : ℝ) =
          Real.log (r : ℝ) - ((r - k : ℕ) : ℚ) • shiftedUnitTwoMZV ![k, r - k] := by
        rw [Rat.smul_def, shiftedUnitTwoMZV_depth_two (by omega) (by omega)]
        have hsum : (k : ℝ) + ((r - k : ℕ) : ℝ) = (r : ℝ) := by
          exact_mod_cast (by omega : k + (r - k) = r)
        have hne : ((r - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : r - k ≠ 0)
        simp only [hsum, Rat.cast_natCast]; field_simp [hne]; ring
      rw [hrel]
      exact sub_mem hlogr (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, r - k, by omega, by omega, by omega, rfl⟩))

/-- Strict dimension drop of the logarithm span (`main.tex`, v2 line 552):
$\dim_{\mathbb{Q}} \langle \log 2, \dots, \log r \rangle_{\mathbb{Q}} < r - 1$ for $r \ge 4$. -/
theorem finrank_logSpan_lt {r : ℕ} (hr : 4 ≤ r) :
    Module.finrank ℚ
      (Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' Set.Icc 2 r)) < r - 1 := by
  let S : Finset ℕ := (Finset.Icc 2 r).erase 4
  have hle : Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' Set.Icc 2 r) ≤
      Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' (S : Set ℕ)) := by
    rw [Submodule.span_le]; rintro _ ⟨k, ⟨hk2, hkr⟩, rfl⟩; rw [SetLike.mem_coe]; dsimp only
    by_cases h4 : k = 4
    · subst h4
      have hlog4 : Real.log (4 : ℝ) = (2 : ℚ) • Real.log (2 : ℝ) := by
        rw [Rat.smul_def, show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
        norm_num; ring
      rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num, hlog4]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp [S]; omega, by norm_num⟩)
    · exact Submodule.subset_span ⟨k, by simp [S, h4, hk2, hkr], rfl⟩
  have : Module.Finite ℚ (Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' (S : Set ℕ))) :=
    Module.Finite.span_of_finite ℚ (S.finite_toSet.image _)
  have hfin : Module.finrank ℚ (Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' (S : Set ℕ))) ≤
      S.card := by
    have hnc : ((fun k : ℕ ↦ Real.log (k : ℝ)) '' (S : Set ℕ)).ncard ≤ S.card :=
      (Set.ncard_image_le S.finite_toSet).trans_eq (Set.ncard_coe_finset S)
    exact (finrank_span_le_ncard _ (S.finite_toSet.image _)).trans hnc
  have hcard : S.card < r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, hr⟩), Nat.card_Icc]; omega
  exact (Submodule.finrank_mono hle).trans_lt (hfin.trans_lt hcard)

/-- Strict exponential dimension bound (`main.tex`, v2 line 545):
$\dim_{\mathbb{Q}} \mathfrak{D}_r \mathcal{Z}^{\mathcal{C}} < 2^{r - 1}$ for every $r \ge 4$. -/
theorem finrank_depthSpace_lt_two_pow {r : ℕ} (hr : 4 ≤ r) :
    Module.finrank ℚ (depthSpace r) < 2 ^ (r - 1) := by
  let f : Composition r → ℝ := fun c ↦ shiftedUnitTwoMZV c.blocksFun
  let S₂ : Finset (Composition r) := Finset.univ.filter fun c ↦ c.length = 2
  let S_rest : Finset (Composition r) := Finset.univ.filter fun c ↦ c.length ≠ 2
  let M₂ : Submodule ℚ ℝ := Submodule.span ℚ (f '' (S₂ : Set (Composition r)))
  let M_rest : Submodule ℚ ℝ := Submodule.span ℚ (f '' (S_rest : Set (Composition r)))
  have hsup : shiftedUnitTwoGenSpace r = M₂ ⊔ M_rest := by
    rw [shiftedUnitTwoGenSpace_eq_span_composition (by omega), ← Submodule.span_union,
      ← Set.image_union, ← Finset.coe_union]
    have hunion : S₂ ∪ S_rest = Finset.univ := by
      ext c; simp only [S₂, S_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact em _
    rw [hunion, Finset.coe_univ, Set.image_univ]
  have hsum2 : ∀ (c : Composition r) (hl : c.length = 2),
      c.blocksFun (Fin.cast hl.symm 0) + c.blocksFun (Fin.cast hl.symm 1) = r := fun c hl ↦ by
    have h := c.sum_blocksFun
    rw [← Equiv.sum_comp (finCongr hl.symm), Fin.sum_univ_two] at h; exact h
  have hM₂_eq : M₂ = Submodule.span ℚ ((fun k : ℕ ↦ Real.log (k : ℝ)) '' Set.Icc 2 r) := by
    dsimp only [M₂]; rw [← shiftedDepthTwoGen_eq_logSpan (by omega)]; congr 1; ext v; constructor
    · rintro ⟨c, hc, rfl⟩
      have hlen : c.length = 2 := (Finset.mem_filter.mp hc).2
      let m₁ := c.blocksFun (Fin.cast hlen.symm 0); let m₂ := c.blocksFun (Fin.cast hlen.symm 1)
      refine ⟨m₁, m₂, c.one_le_blocksFun _, c.one_le_blocksFun _, hsum2 c hlen, ?_⟩
      exact shiftedUnitTwoMZV_congr_len hlen fun i ↦ by
        have hi : i.1 = 0 ∨ i.1 = 1 := by omega
        rcases hi with h0 | h1
        · have : i = Fin.cast hlen.symm 0 := Fin.ext h0; subst this; simp [m₁]
        · have : i = Fin.cast hlen.symm 1 := Fin.ext h1; subst this; simp [m₂]
    · rintro ⟨m₁, m₂, hm₁, hm₂, hsum, rfl⟩
      let c : Composition r :=
        { blocks := [m₁, m₂]
          blocks_pos := fun {a} ha ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          blocks_sum := by simpa using hsum }
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      exact shiftedUnitTwoMZV_congr_len rfl fun i ↦ by fin_cases i <;> rfl
  have hS₂_card : S₂.card = r - 1 := by
    rw [show r - 1 = (Finset.Icc 1 (r - 1)).card by rw [Nat.card_Icc]; omega]
    refine Finset.card_bij (fun c hc ↦ c.blocksFun (Fin.cast (Finset.mem_filter.mp hc).2.symm 0))
      (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) (fun k hk ↦ ?_)
    · have hlen := (Finset.mem_filter.mp hc).2
      have hsum := hsum2 c hlen
      have h0 := c.one_le_blocksFun (Fin.cast hlen.symm 0)
      have h1 := c.one_le_blocksFun (Fin.cast hlen.symm 1)
      exact Finset.mem_Icc.mpr ⟨h0, by omega⟩
    · have hl1 := (Finset.mem_filter.mp hc₁).2; have hl2 := (Finset.mem_filter.mp hc₂).2
      have hs1 := hsum2 c₁ hl1; have hs2 := hsum2 c₂ hl2
      have hbl1 : c₁.blocks.length = 2 := hl1
      ext : 1; refine List.ext_getElem (hl1.trans hl2.symm) fun n hn1 hn2 ↦ ?_
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · exact heq
      · change c₁.blocksFun (Fin.cast hl1.symm 1) = c₂.blocksFun (Fin.cast hl2.symm 1); omega
    · obtain ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
      let c : Composition r :=
        { blocks := [k, r - k]
          blocks_pos := fun {a} ha ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
          blocks_sum := by simp; omega }
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hcard_tot : S₂.card + S_rest.card = 2 ^ (r - 1) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      show S₂ ∪ S_rest = Finset.univ by
        ext c; simp only [S₂, S_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _, Finset.card_univ, composition_card r]
  have : Module.Finite ℚ M₂ := Module.Finite.span_of_finite ℚ (S₂.finite_toSet.image _)
  have : Module.Finite ℚ M_rest := Module.Finite.span_of_finite ℚ (S_rest.finite_toSet.image _)
  have : Module.Finite ℚ (shiftedUnitTwoGenSpace r) :=
    finiteDimensional_shiftedUnitTwoGenSpace r (by omega)
  have hM₂_lt : Module.finrank ℚ M₂ < r - 1 := hM₂_eq ▸ finrank_logSpan_lt hr
  have hM_rest_le : Module.finrank ℚ M_rest ≤ S_rest.card :=
    (finrank_span_le_ncard _ (S_rest.finite_toSet.image _)).trans
      ((Set.ncard_image_le S_rest.finite_toSet).trans_eq (Set.ncard_coe_finset S_rest))
  have hsup_le : Module.finrank ℚ (shiftedUnitTwoGenSpace r) ≤
      Module.finrank ℚ M₂ + Module.finrank ℚ M_rest := by
    rw [hsup]; linarith [Submodule.finrank_sup_add_finrank_inf_eq M₂ M_rest]
  exact (Submodule.finrank_mono (depthSpace_le_shiftedUnitTwoGenSpace r (by omega))).trans_lt
    (by omega)

/-- Explicit depth-3 continuous MZV identity (`main.tex`, v2 lines 556–560):
$\log 3 = 2 \zeta^{\mathcal{C}}(1, 1, 2) - 4 \zeta^{\mathcal{C}}(1, 1, 3)$. -/
theorem log_three_eq_contMZVReal :
    Real.log 3 = (2 : ℚ) • contMZVReal ![1, 1, 2] - (4 : ℚ) • contMZVReal ![1, 1, 3] := by
  have hm1 : ∀ i : Fin 3, 1 ≤ (fun _ : Fin 3 ↦ 1) i := fun _ ↦ le_rfl
  have hadm2 : (fun i : Fin 3 ↦ ((![1, 1, 2] : Fin 3 → ℕ) i : ℝ)) ∈ cmzvRealConvRegion 3 :=
    admissible_tail_two_mem_cmzvRealConvRegion (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  have hadm3 : (fun i : Fin 3 ↦ ((![1, 1, 3] : Fin 3 → ℕ) i : ℝ)) ∈ cmzvRealConvRegion 3 :=
    admissible_tail_two_mem_cmzvRealConvRegion (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  obtain ⟨h2_int, h2_eq⟩ := partialSumDomain_peel_last (fun _ ↦ 1) ![1, 1, 2] hm1 hadm2 (by decide)
  obtain ⟨_, h3_eq⟩ := partialSumDomain_peel_last (fun _ ↦ 1) ![1, 1, 3] hm1 hadm3 (by decide)
  obtain ⟨hs_int', hs_eq'⟩ := shiftedContMZVReal_eq_partialSumDomain ![1, 2] (unitTwoIndex 2)
    (fun i ↦ by fin_cases i <;> decide) (unitTwoIndex_admissible 2)
  have h2v : (![1, 1, 2] : Fin 3 → ℕ) (Fin.last 2) = 2 := rfl
  have h3v : (![1, 1, 3] : Fin 3 → ℕ) (Fin.last 2) = 3 := rfl
  simp only [shiftedContMZVReal_ones, h2v, h3v, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub,
    pow_one, show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul] at h2_int h2_eq h3_eq
  have hother : ∀ i : Fin 2, i ≠ Fin.last 1 → i.1 ≠ (Fin.last 1).1 + 1 →
      ((![1, 2] : Fin 2 → ℕ) i : ℝ) = (fun _ : Fin 2 ↦ (1 : ℝ)) i := fun i hi _ ↦ by
    fin_cases i <;> first | exact absurd (Fin.ext rfl) hi | simp
  have hs_int := integrableOn_partialSumDomain_add_single (fun _ : Fin 2 ↦ (1 : ℝ))
    (fun i : Fin 2 ↦ ((![1, 2] : Fin 2 → ℕ) i : ℝ)) (Fin.last 1) 1 (by norm_num)
    (fun i hi ↦ by simp at hi; omega) hother hs_int'
  have hs_eq : shiftedUnitTwoMZV ![1, 2] = ∫ y in partialSumDomain (fun _ : Fin 2 ↦ (1 : ℝ)),
      sepIntegrand (unitTwoIndex 2) (y + Pi.single (Fin.last 1) 1) := by
    rw [shiftedUnitTwoMZV_def, hs_eq', setIntegral_partialSumDomain_add_single
      (fun _ : Fin 2 ↦ (1 : ℝ)) (fun i : Fin 2 ↦ ((![1, 2] : Fin 2 → ℕ) i : ℝ)) (Fin.last 1) 1
      (by norm_num) (fun i hi ↦ by simp at hi; omega) hother]
  have hdiff : (2 : ℝ) * contMZVReal ![1, 1, 3] =
      contMZVReal ![1, 1, 2] - shiftedUnitTwoMZV ![1, 2] := by
    rw [h3_eq, ← mul_assoc, show (2 : ℝ) * ((3 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul, h2_eq,
      hs_eq, ← integral_sub h2_int hs_int]
    refine setIntegral_congr_fun (measurableSet_partialSumDomain _) fun y hy ↦ ?_
    have h1_pos : 0 < y 1 := partialSumDomain_pos (fun _ ↦ zero_lt_one) hy 1
    have hs2 : sepIntegrand (fun j : Fin 2 ↦ ![1, 1, 2] j.castSucc) y = (y 0)⁻¹ * (y 1)⁻¹ := by
      simp [sepIntegrand_def, Fin.prod_univ_two, mul_comm]
    have hs3 : sepIntegrand (fun j : Fin 2 ↦ ![1, 1, 3] j.castSucc) y = (y 0)⁻¹ * (y 1)⁻¹ := by
      simp [sepIntegrand_def, Fin.prod_univ_two, mul_comm]
    have hs_sh : sepIntegrand (unitTwoIndex 2) (y + Pi.single (Fin.last 1) 1) =
        (y 0)⁻¹ * ((y 1 + 1) ^ 2)⁻¹ := by
      simp only [sepIntegrand_def, Fin.prod_univ_two, unitTwoIndex_apply, Fin.val_zero,
        Fin.val_one, Nat.reduceAdd, OfNat.one_ne_ofNat, ↓reduceIte, Pi.add_apply, pow_one]
      simp
    change sepIntegrand (fun j : Fin 2 ↦ ![1, 1, 3] j.castSucc) y * ((y 1 + 1) ^ 2)⁻¹ =
      sepIntegrand (fun j : Fin 2 ↦ ![1, 1, 2] j.castSucc) y * (y 1 + 1)⁻¹ -
      sepIntegrand (unitTwoIndex 2) (y + Pi.single (Fin.last 1) 1)
    rw [hs2, hs3, hs_sh]; field_simp [h1_pos.ne', (by linarith : y 1 + 1 ≠ 0)]; ring
  have hlog : shiftedUnitTwoMZV ![1, 2] = Real.log 3 / 2 := by
    rw [shiftedUnitTwoMZV_depth_two le_rfl (by omega)]; norm_num
  rw [Rat.smul_def, Rat.smul_def]; push_cast; linarith

/-- Depth-3 equality $\mathfrak{D}_3 \mathcal{Z}^{\mathcal{C}} = \text{shiftedUnitTwoGenSpace } 3$
(`main.tex`, v2 lines 556–560), using $\log 3 = 2 \zeta^{\mathcal{C}}(1, 1, 2) -
4 \zeta^{\mathcal{C}}(1, 1, 3)$. -/
theorem depthSpace_eq_shiftedUnitTwoGenSpace_three : depthSpace 3 = shiftedUnitTwoGenSpace 3 := by
  apply le_antisymm (depthSpace_le_shiftedUnitTwoGenSpace 3 (by omega))
  rw [shiftedUnitTwoGenSpace_three_eq, Submodule.span_le]
  intro v hv; simp only [mem_insert_iff, mem_singleton_iff] at hv; rw [SetLike.mem_coe]
  have h112_mem : contMZVReal ![1, 1, 2] ∈ depthSpace 3 := contMZVReal_mem_depthSpace
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢) (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  have h113_mem : contMZVReal ![1, 1, 3] ∈ depthSpace 3 := contMZVReal_mem_depthSpace
    (fun i hi ↦ by fin_cases i <;> simp at hi ⊢) (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  rcases hv with rfl | rfl | rfl | rfl
  · exact h112_mem
  · rw [log_three_eq_contMZVReal]
    exact sub_mem (Submodule.smul_mem _ _ h112_mem) (Submodule.smul_mem _ _ h113_mem)
  · exact depthSpace_le_succ (by omega) (depthSpace_eq_shiftedUnitTwoGenSpace_two ▸
      shiftedUnitTwoGenSpace_two_eq ▸ Submodule.subset_span (by simp))
  · exact depthSpace_le_succ (by omega) (depthSpace_eq_shiftedUnitTwoGenSpace_two ▸
      shiftedUnitTwoGenSpace_two_eq ▸ Submodule.subset_span (by simp))

/-- $\log 3 \in \mathfrak{D}_3 \mathcal{Z}^{\mathcal{C}}$ (`main.tex`, v2 lines 556–560). -/
theorem log_three_mem_depthSpace_three : Real.log 3 ∈ depthSpace 3 := by
  rw [log_three_eq_contMZVReal]; refine sub_mem ?_ ?_ <;> refine Submodule.smul_mem _ _
    (contMZVReal_mem_depthSpace ?_ ?_) <;> (intro i hi; fin_cases i <;> simp at hi ⊢)

end Remarks

/-! ### 3. Yamamoto's Alternating Unit-Cube Integrals (Remark 3.7) -/

section YamamotoIntegrals

/-- Bridge between the `main.tex` convention $\zeta^\star(k_1, \dots, k_r) =
\sum_{0 < n_1 \le \dots \le n_r} \prod_{i=1}^r n_i^{-k_i}$ (`v2`, `line 572`) and
`MultipleZeta.multipleZetaStar s.reverse`, which sums over antitone tuples. -/
theorem multipleZetaStar_reverse_eq_tsum_monotone (s : List ℕ) :
    MultipleZeta.multipleZetaStar s.reverse =
      ∑' n : {n : Fin s.length → ℕ // Monotone n},
        ∏ i : Fin s.length, 1 / ((n.1 i + 1 : ℝ) ^ s[i]) := by
  rw [MultipleZeta.multipleZetaStar_def]
  let φ : Fin s.length ≃ Fin s.reverse.length :=
    { toFun := fun i ↦ ⟨s.length - 1 - i.1, by simp only [List.length_reverse]; omega⟩
      invFun := fun j ↦ ⟨s.length - 1 - j.1, by have := j.isLt; simp at this; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by have := j.isLt; simp at this; dsimp; omega) }
  let e : {m : Fin s.reverse.length → ℕ // Antitone m} ≃
      {n : Fin s.length → ℕ // Monotone n} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (φ i), fun i₁ i₂ hi ↦ by
        have hi' := Fin.le_def.mp hi
        exact m.2 (Fin.le_def.mpr (by dsimp [φ]; omega))⟩
      invFun := fun n ↦ ⟨fun j ↦ n.1 (φ.symm j), fun j₁ j₂ hj ↦ by
        have hj' := Fin.le_def.mp hj
        have h1 := j₁.isLt; have h2 := j₂.isLt; simp at h1 h2
        exact n.2 (Fin.le_def.mpr (by dsimp [φ]; omega))⟩
      left_inv := fun m ↦ Subtype.ext (funext fun j ↦ congrArg m.1 (φ.apply_symm_apply j))
      right_inv := fun n ↦ Subtype.ext (funext fun i ↦ congrArg n.1 (φ.symm_apply_apply i)) }
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [← Equiv.prod_comp φ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hget : s.reverse[(φ i).1] = s[i.1] := by
    rw [List.getElem_reverse]; congr 1; dsimp [φ]; omega
  simp only [e, Equiv.coe_fn_mk, Fin.getElem_fin, hget]

/-- Alternating unit-cube polynomial in Yamamoto's integral formulas (Remark 3.7,
`main.tex`, v2 lines 565–568):
$1 - x_1 + x_1 x_2 - \cdots + (-1)^m x_1 \cdots x_m$. -/
@[expose] noncomputable def altUnitPoly (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  1 + ∑ i : Fin m, (-1 : ℝ) ^ (i.1 + 1) * ∏ j ∈ Finset.Iic i, x j

/-- Definitional characterization of `altUnitPoly`. -/
lemma altUnitPoly_def (m : ℕ) (x : Fin m → ℝ) :
    altUnitPoly m x = 1 + ∑ i : Fin m, (-1 : ℝ) ^ (i.1 + 1) * ∏ j ∈ Finset.Iic i, x j :=
  rfl

private noncomputable def altUnitKernel (m : ℕ) (x : Fin m → ℝ) : ℝ := 1 - altUnitPoly m x

private noncomputable def unitCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1

private noncomputable def openCube (m : ℕ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1

private lemma unitCube_ae_eq_openCube (m : ℕ) : unitCube m =ᵐ[volume] openCube m := by
  rw [MeasureTheory.volume_pi]
  exact (Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin m ↦ volume)).symm

private lemma prod_Iic_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin n) :
    ∏ j ∈ Finset.Iic i.succ, f j = f 0 * ∏ k ∈ Finset.Iic i, f k.succ := by
  have hIic : Finset.Iic i.succ = insert 0 ((Finset.Iic i).map (Fin.succEmb n)) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb]
    refine Fin.cases (by simp) (fun k ↦ ?_) j
    exact ⟨fun hk ↦ Or.inr ⟨k, Fin.succ_le_succ_iff.mp hk, rfl⟩,
      fun h ↦ h.elim (fun h0 ↦ absurd h0 (Fin.succ_ne_zero k))
        fun ⟨k', hk', heq⟩ ↦ Fin.succ_le_succ_iff.mpr ((Fin.succ_inj.mp heq) ▸ hk')⟩
  have h0_not_mem : (0 : Fin (n + 1)) ∉ (Finset.Iic i).map (Fin.succEmb n) := by
    simp only [Finset.mem_map, Fin.coe_succEmb, not_exists, not_and]
    intro k _; exact Fin.succ_ne_zero k
  rw [hIic, Finset.prod_insert h0_not_mem, Finset.prod_map]; rfl

private lemma altUnitKernel_eq_sum (m : ℕ) (x : Fin m → ℝ) :
    altUnitKernel m x = ∑ i : Fin m, (-1 : ℝ) ^ i.1 * ∏ j ∈ Finset.Iic i, x j := by
  rw [altUnitKernel, altUnitPoly_def, sub_add_cancel_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ]; ring

private lemma altUnitKernel_add_two (m : ℕ) (x : Fin (m + 2) → ℝ) :
    altUnitKernel (m + 2) x =
      x 0 * (1 - x 1 + x 1 * altUnitKernel m (fun i ↦ x i.succ.succ)) := by
  rw [altUnitKernel_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : ∏ j ∈ Finset.Iic (0 : Fin (m + 2)), x j = x 0 := by
    rw [show Finset.Iic (0 : Fin (m + 2)) = {0} from by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff,
        Fin.val_zero]; omega]; simp
  have h1 : ∏ j ∈ Finset.Iic (0 : Fin (m + 1)).succ, x j = x 0 * x 1 := by
    rw [prod_Iic_succ, show Finset.Iic (0 : Fin (m + 1)) = {0} from by
      ext j; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff,
        Fin.val_zero]; omega, Finset.prod_singleton, Fin.succ_zero_eq_one]
  have htail : ∑ i : Fin m, (-1 : ℝ) ^ i.succ.succ.1 * ∏ j ∈ Finset.Iic i.succ.succ, x j =
      (x 0 * x 1) * altUnitKernel m (fun k ↦ x k.succ.succ) := by
    rw [altUnitKernel_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prod_Iic_succ, prod_Iic_succ, Fin.succ_zero_eq_one,
      show (-1 : ℝ) ^ i.succ.succ.1 = (-1 : ℝ) ^ i.1 from by
        rw [Fin.val_succ, Fin.val_succ, add_assoc, pow_add]; norm_num]; ring
  rw [h0, h1, htail]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
  ring

private lemma altUnitKernel_nonneg_and_lt_one (m : ℕ) {x : Fin m → ℝ} (hx : x ∈ openCube m) :
    0 ≤ altUnitKernel m x ∧ altUnitKernel m x < 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [altUnitKernel_eq_sum]
    | 1 =>
      have hIic : (Finset.Iic (0 : Fin 1)) = {0} := by ext j; fin_cases j; simp
      have hx0 : 0 < x 0 ∧ x 0 < 1 := hx 0 trivial
      simp only [altUnitKernel_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, hIic,
        Finset.prod_singleton]
      exact ⟨hx0.1.le, hx0.2⟩
    | m' + 2 =>
      rw [altUnitKernel_add_two]
      have hx0 : 0 < x 0 ∧ x 0 < 1 := hx 0 trivial
      have hx1 : 0 < x 1 ∧ x 1 < 1 := hx 1 trivial
      have hu := ih m' (by omega) (fun i _ ↦ hx i.succ.succ trivial)
      set u := altUnitKernel m' (fun i ↦ x i.succ.succ)
      have hmid_pos : 0 < 1 - x 1 + x 1 * u := by nlinarith [hx1.1, hx1.2, hu.1]
      have hmid_lt : 1 - x 1 + x 1 * u < 1 := by nlinarith [hx1.1, hx1.2, hu.2]
      exact ⟨by nlinarith [hx0.1, hmid_pos], by nlinarith [hx0.1, hx0.2, hmid_pos, hmid_lt]⟩

private lemma continuous_altUnitPoly (m : ℕ) : Continuous (altUnitPoly m) := by
  rw [show altUnitPoly m = fun x ↦ 1 + ∑ i : Fin m, (-1 : ℝ) ^ (i.1 + 1) * ∏ j ∈ Finset.Iic i, x j
    from funext (altUnitPoly_def m)]; fun_prop

private lemma integral_Icc_one_sub_add_mul_pow (n : ℕ) (u : ℝ) :
    ∫ b in Set.Icc (0 : ℝ) 1, (1 - b + b * u) ^ n =
      (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), u ^ j := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hu : u = 1
  · subst hu
    have hfun : (fun b : ℝ ↦ (1 - b + b * 1) ^ n) = fun _ ↦ (1 : ℝ) := by ext b; ring
    rw [hfun, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; exact (inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)).symm
  · let F : ℝ → ℝ := fun b ↦ ((n + 1 : ℝ) * (u - 1))⁻¹ * (1 - b + b * u) ^ (n + 1)
    have hne1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    have hne2 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hderiv : ∀ b ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - b + b * u) ^ n) b := fun b _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t + t * u) (u - 1) b := by
        convert ((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).add
          ((hasDerivAt_id b).mul_const u) using 1
        · ext t; simp
        · ring
      convert (hlin.pow (n + 1)).const_mul (((n + 1 : ℝ) * (u - 1))⁻¹) using 1
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hne1, hne2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hgeom : (∑ j ∈ Finset.range (n + 1), u ^ j) * (u - 1) = u ^ (n + 1) - 1 := by
      calc
        (∑ j ∈ Finset.range (n + 1), u ^ j) * (u - 1) =
            ∑ j ∈ Finset.range (n + 1), (u ^ (j + 1) - u ^ j) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        _ = u ^ (n + 1) - 1 := by simpa using Finset.sum_range_sub (fun j ↦ u ^ j) (n + 1)
    dsimp only [F]
    rw [show 1 - (1 : ℝ) + 1 * u = u by ring, show 1 - (0 : ℝ) + 0 * u = 1 by ring, one_pow,
      show ((n + 1 : ℝ) * (u - 1))⁻¹ * u ^ (n + 1) - ((n + 1 : ℝ) * (u - 1))⁻¹ * 1 =
        ((n + 1 : ℝ) * (u - 1))⁻¹ * (u ^ (n + 1) - 1) by ring, ← hgeom]
    field_simp [hne1, hne2]

private lemma setIntegral_unitCube_succ (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ) :
    ∫ x in unitCube (m + 1), f x =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ unitCube m, f (Fin.cons p.1 p.2) := by
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hpre : em.symm ⁻¹' unitCube (m + 1) = Set.Icc (0 : ℝ) 1 ×ˢ unitCube m := by
    ext ⟨a, y⟩; simp only [mem_preimage, unitCube, mem_univ_pi, mem_prod, Fin.forall_fin_succ]
    simp [em]
  rw [← hmp.setIntegral_preimage_emb em.symm.measurableEmbedding _ _, hpre]
  refine setIntegral_congr_fun
    (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)) fun p _ ↦ ?_
  change f (Fin.insertNth 0 p.1 p.2) = f (Fin.cons p.1 p.2); rw [Fin.insertNth_zero']

private noncomputable def altKernelMoment (m n : ℕ) : ℝ :=
    ∫ x in unitCube m, (altUnitKernel m x) ^ n

private lemma altKernelMoment_zero (n : ℕ) : altKernelMoment 0 n = if n = 0 then 1 else 0 := by
  have huniv : unitCube 0 = Set.univ := by ext x; simp [unitCube]
  have hfun : (fun x : Fin 0 → ℝ ↦ (altUnitKernel 0 x) ^ n) =
      fun _ ↦ if n = 0 then (1 : ℝ) else 0 := by
    ext x; rw [show altUnitKernel 0 x = 0 by simp [altUnitKernel_eq_sum]]
    split_ifs with h <;> simp [h]
  rw [altKernelMoment, huniv, hfun, setIntegral_univ, integral_const, smul_eq_mul,
    Measure.real_def, MeasureTheory.volume_pi, Measure.pi_univ, Fintype.prod_empty,
    ENNReal.toReal_one, one_mul]

private lemma altKernelMoment_one (n : ℕ) : altKernelMoment 1 n = (n + 1 : ℝ)⁻¹ := by
  rw [altKernelMoment, setIntegral_unitCube_succ 0]
  have h1 : ∀ p : ℝ × (Fin 0 → ℝ), altUnitKernel 1 (Fin.cons p.1 p.2) = p.1 := fun p ↦ by
    have hIic : (Finset.Iic (0 : Fin 1)) = {0} := by ext j; fin_cases j; simp
    simp [altUnitKernel_eq_sum, hIic]
  have hfun : (fun p : ℝ × (Fin 0 → ℝ) ↦ (altUnitKernel 1 (Fin.cons p.1 p.2)) ^ n) =
      fun p ↦ p.1 ^ n * (1 : ℝ) := funext fun p ↦ by rw [h1 p, mul_one]
  rw [hfun, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
    (f := fun a : ℝ ↦ a ^ n) (g := fun _ : Fin 0 → ℝ ↦ (1 : ℝ))]
  have h0 : ∫ _ : Fin 0 → ℝ in unitCube 0, (1 : ℝ) = 1 := by
    simpa [altKernelMoment, show ∀ x : Fin 0 → ℝ, altUnitKernel 0 x = 0 by
      simp [altUnitKernel_eq_sum]] using altKernelMoment_zero 0
  rw [h0, mul_one, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num [one_div]

private lemma altKernelMoment_add_two (m n : ℕ) :
    altKernelMoment (m + 2) n =
      (n + 1 : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (n + 1), altKernelMoment m j := by
  rw [altKernelMoment, setIntegral_unitCube_succ (m + 1)]
  have hfac : (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (altUnitKernel (m + 2) (Fin.cons p.1 p.2)) ^ n) =
      fun p ↦ p.1 ^ n * (1 - p.2 0 + p.2 0 * altUnitKernel m (fun i ↦ p.2 i.succ)) ^ n :=
    funext fun p ↦ by
      rw [altUnitKernel_add_two, Fin.cons_zero]
      simp only [← Fin.succ_zero_eq_one, Fin.cons_succ, mul_pow]
  rw [hfac, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul
    (f := fun a : ℝ ↦ a ^ n)
    (g := fun y : Fin (m + 1) → ℝ ↦ (1 - y 0 + y 0 * altUnitKernel m (fun i ↦ y i.succ)) ^ n)]
  have ha : ∫ a in Set.Icc (0 : ℝ) 1, a ^ n = (n + 1 : ℝ)⁻¹ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num [one_div]
  rw [ha, setIntegral_unitCube_succ m]
  have hswap : (∫ q in Set.Icc (0 : ℝ) 1 ×ˢ unitCube m,
        (1 - (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) 0 +
          (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) 0 *
            altUnitKernel m (fun i ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) i.succ)) ^ n) =
      ∫ q in Set.Icc (0 : ℝ) 1 ×ˢ unitCube m,
        (1 - q.swap.2 + q.swap.2 * altUnitKernel m q.swap.1) ^ n :=
    setIntegral_congr_fun
      (measurableSet_Icc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
      fun q _ ↦ by simp [Fin.cons_zero, Fin.cons_succ]
  have hcontK : Continuous (altUnitKernel m) := continuous_const.sub (continuous_altUnitPoly m)
  have hint_prod : IntegrableOn
      (fun q : (Fin m → ℝ) × ℝ ↦ (1 - q.2 + q.2 * altUnitKernel m q.1) ^ n)
      (unitCube m ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
    ContinuousOn.integrableOn_compact
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc)
      (((continuous_const.sub continuous_snd).add
        (continuous_snd.mul (hcontK.comp continuous_fst))).pow n).continuousOn
  rw [hswap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_swap (unitCube m)
    (Set.Icc (0 : ℝ) 1) (fun q : (Fin m → ℝ) × ℝ ↦ (1 - q.2 + q.2 * altUnitKernel m q.1) ^ n),
    MeasureTheory.setIntegral_prod _ hint_prod]
  have hinner : (fun y : Fin m → ℝ ↦
        ∫ b in Set.Icc (0 : ℝ) 1, (1 - b + b * altUnitKernel m y) ^ n) =
      fun y ↦ (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), (altUnitKernel m y) ^ j :=
    funext fun y ↦ integral_Icc_one_sub_add_mul_pow n (altUnitKernel m y)
  rw [hinner, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum (f := fun j x ↦ (altUnitKernel m x) ^ j) _ fun j _ ↦
      (ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        ((hcontK.pow j).continuousOn) : IntegrableOn _ (unitCube m) volume)]
  simp_rw [altKernelMoment]; ring

private lemma integral_inv_altUnitPoly_eq_tsum {m : ℕ} (_hm : 1 ≤ m)
    (hsum : Summable (altKernelMoment m)) :
    ∫ x in unitCube m, (altUnitPoly m x)⁻¹ = ∑' n : ℕ, altKernelMoment m n := by
  have hae := unitCube_ae_eq_openCube m
  have hm_open : MeasurableSet (openCube m) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hcontK : Continuous (altUnitKernel m) := continuous_const.sub (continuous_altUnitPoly m)
  rw [Measure.restrict_congr_set hae]
  have hnonneg_ae : (0 : (Fin m → ℝ) → ℝ) ≤ᵐ[volume.restrict (openCube m)]
      fun x ↦ (altUnitPoly m x)⁻¹ :=
    (ae_restrict_mem hm_open).mono fun x hx ↦ inv_nonneg.mpr (by
      have hlt := (altUnitKernel_nonneg_and_lt_one m hx).2
      have hpoly : altUnitPoly m x = 1 - altUnitKernel m x := by rw [altUnitKernel]; ring
      linarith)
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg_ae
    (((continuous_altUnitPoly m).measurable.inv).aestronglyMeasurable)]
  have hlin_eq : ∫⁻ x in openCube m, ENNReal.ofReal (altUnitPoly m x)⁻¹ =
      ∫⁻ x in openCube m, ∑' n : ℕ, ENNReal.ofReal ((altUnitKernel m x) ^ n) := by
    refine setLIntegral_congr_fun hm_open fun x hx ↦ ?_
    have hk := altUnitKernel_nonneg_and_lt_one m hx
    have hpoly : altUnitPoly m x = 1 - altUnitKernel m x := by rw [altUnitKernel]; ring
    rw [hpoly, ← tsum_geometric_of_lt_one hk.1 hk.2,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hk.1 n)
        (summable_geometric_of_lt_one hk.1 hk.2)]
  rw [hlin_eq, MeasureTheory.lintegral_tsum
    (f := fun n x ↦ ENNReal.ofReal ((altUnitKernel m x) ^ n))
    fun n ↦ (ENNReal.measurable_ofReal.comp ((hcontK.pow n).measurable)).aemeasurable]
  have hterm : ∀ n : ℕ, ∫⁻ x in openCube m, ENNReal.ofReal ((altUnitKernel m x) ^ n) =
      ENNReal.ofReal (altKernelMoment m n) := fun n ↦ by
    have hint_n : IntegrableOn (fun x ↦ (altUnitKernel m x) ^ n) (openCube m) volume := by
      rw [IntegrableOn, ← Measure.restrict_congr_set hae, ← IntegrableOn]
      exact ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        ((hcontK.pow n).continuousOn)
    have hnn_n : (0 : (Fin m → ℝ) → ℝ) ≤ᵐ[volume.restrict (openCube m)]
        fun x ↦ (altUnitKernel m x) ^ n :=
      (ae_restrict_mem hm_open).mono fun x hx ↦
        pow_nonneg (altUnitKernel_nonneg_and_lt_one m hx).1 n
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n, ← Measure.restrict_congr_set hae]; rfl
  simp_rw [hterm]
  have hmom_nn : ∀ n : ℕ, 0 ≤ altKernelMoment m n := fun n ↦ by
    rw [altKernelMoment, Measure.restrict_congr_set hae]
    exact setIntegral_nonneg hm_open fun x hx ↦
      pow_nonneg (altUnitKernel_nonneg_and_lt_one m hx).1 n
  rw [← ENNReal.ofReal_tsum_of_nonneg hmom_nn hsum, ENNReal.toReal_ofReal (tsum_nonneg hmom_nn)]

private noncomputable def iterHarmonicSq (f₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f₀ n
  | k + 1, n => (n + 1 : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (n + 1), iterHarmonicSq f₀ k j

private lemma iterHarmonicSq_zero (f₀ : ℕ → ℝ) (n : ℕ) : iterHarmonicSq f₀ 0 n = f₀ n := rfl

private lemma iterHarmonicSq_succ (f₀ : ℕ → ℝ) (k n : ℕ) :
    iterHarmonicSq f₀ (k + 1) n =
      (n + 1 : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (n + 1), iterHarmonicSq f₀ k j := rfl

private lemma altKernelMoment_even (k n : ℕ) :
    altKernelMoment (2 * k) n = iterHarmonicSq (fun j ↦ if j = 0 then 1 else 0) k n := by
  induction k generalizing n with
  | zero => simpa [iterHarmonicSq_zero] using altKernelMoment_zero n
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, altKernelMoment_add_two, iterHarmonicSq_succ]
    simp only [ih]

private lemma altKernelMoment_odd (k n : ℕ) :
    altKernelMoment (2 * k + 1) n = iterHarmonicSq (fun j ↦ (j + 1 : ℝ)⁻¹) k n := by
  induction k generalizing n with
  | zero => simpa [iterHarmonicSq_zero] using altKernelMoment_one n
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, altKernelMoment_add_two,
      iterHarmonicSq_succ]
    simp only [ih]

private lemma sum_one_div_sqrt_range_le (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), 1 / Real.sqrt (j + 1 : ℝ)) ≤ 2 * Real.sqrt (n + 1 : ℝ) := by
  have hstep : ∀ j : ℕ,
      1 / Real.sqrt (j + 1 : ℝ) ≤ 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 * Real.sqrt (j : ℝ) := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hj1 : (0 : ℝ) < j + 1 := by positivity
    have hsq_pos : 0 < Real.sqrt (j + 1 : ℝ) := Real.sqrt_pos.mpr hj1
    have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt (j + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hdiff : (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) *
        (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) = 1 := by
      rw [← sq_sub_sq, Real.sq_sqrt hj1.le, Real.sq_sqrt hj0, add_sub_cancel_left]
    rw [div_le_iff₀ hsq_pos]; push_cast; nlinarith
  calc (∑ j ∈ Finset.range (n + 1), 1 / Real.sqrt (j + 1 : ℝ)) ≤
        ∑ j ∈ Finset.range (n + 1), (2 * Real.sqrt ((j + 1 : ℕ) : ℝ) - 2 * Real.sqrt (j : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ hstep j
    _ = 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt ((0 : ℕ) : ℝ) :=
      Finset.sum_range_sub (fun j : ℕ ↦ 2 * Real.sqrt (j : ℝ)) (n + 1)
    _ = 2 * Real.sqrt (n + 1 : ℝ) := by simp

private lemma iterHarmonicSq_nonneg {f₀ : ℕ → ℝ} (hf₀ : ∀ n, 0 ≤ f₀ n) (k n : ℕ) :
    0 ≤ iterHarmonicSq f₀ k n := by
  induction k generalizing n with
  | zero => exact hf₀ n
  | succ k ih => exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ih j)

private lemma sum_iterHarmonicSq_le_sqrt {g : ℕ → ℝ} {k n : ℕ}
    (hg : ∀ j, g j ≤ (2 : ℝ) ^ k / Real.sqrt (j + 1 : ℝ)) :
    (∑ j ∈ Finset.range (n + 1), g j) ≤ (2 : ℝ) ^ (k + 1) * Real.sqrt (n + 1 : ℝ) := by
  calc ∑ j ∈ Finset.range (n + 1), g j ≤
        ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (1 / Real.sqrt (j + 1 : ℝ)) :=
      Finset.sum_le_sum fun j _ ↦ by rw [mul_one_div]; exact hg j
    _ = (2 : ℝ) ^ k * ∑ j ∈ Finset.range (n + 1), 1 / Real.sqrt (j + 1 : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ k * (2 * Real.sqrt (n + 1 : ℝ)) := by gcongr; exact sum_one_div_sqrt_range_le n
    _ = (2 : ℝ) ^ (k + 1) * Real.sqrt (n + 1 : ℝ) := by ring

private lemma iterHarmonicSq_le_sqrt {f₀ : ℕ → ℝ} (hf₀ : ∀ n, f₀ n ≤ 1 / Real.sqrt (n + 1 : ℝ))
    (k n : ℕ) : iterHarmonicSq f₀ k n ≤ (2 : ℝ) ^ k / Real.sqrt (n + 1 : ℝ) := by
  induction k generalizing n with
  | zero => rw [iterHarmonicSq_zero]; exact hf₀ n
  | succ k ih =>
    rw [iterHarmonicSq_succ]
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    have hsq_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hge1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      (n + 1 : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (n + 1), iterHarmonicSq f₀ k j ≤
          (n + 1 : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ (k + 1) * Real.sqrt (n + 1 : ℝ)) := by
        gcongr; exact sum_iterHarmonicSq_le_sqrt ih
      _ = (2 : ℝ) ^ (k + 1) / ((n + 1 : ℝ) * ((n + 1 : ℝ) / Real.sqrt (n + 1 : ℝ))) := by
        field_simp [hn_pos.ne', hsq_pos.ne']
      _ ≤ (2 : ℝ) ^ (k + 1) / (1 * Real.sqrt (n + 1 : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hmul : (n + 1 : ℝ) * ((n + 1 : ℝ) / Real.sqrt (n + 1 : ℝ)) =
            (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) := by
          congr 1; rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hn_pos.le]
        rw [hmul, one_mul]; exact le_mul_of_one_le_left hsq_pos.le hge1
      _ = (2 : ℝ) ^ (k + 1) / Real.sqrt (n + 1 : ℝ) := by rw [one_mul]

private lemma summable_iterHarmonicSq_succ {f₀ : ℕ → ℝ} (hnn : ∀ n, 0 ≤ f₀ n)
    (hle : ∀ n, f₀ n ≤ 1 / Real.sqrt (n + 1 : ℝ)) (k : ℕ) :
    Summable (iterHarmonicSq f₀ (k + 1)) := by
  have hp : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    refine Summable.mul_left _ ?_
    have h := ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
  refine Summable.of_nonneg_of_le (iterHarmonicSq_nonneg hnn (k + 1)) (fun n ↦ ?_) hp
  rw [iterHarmonicSq_succ]
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hrpow : (n + 1 : ℝ) ^ 2 / Real.sqrt (n + 1 : ℝ) = (n + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n + 1 : ℝ) 2, ← Real.rpow_sub hn_pos]; norm_num
  calc
    (n + 1 : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (n + 1), iterHarmonicSq f₀ k j ≤
        (n + 1 : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ (k + 1) * Real.sqrt (n + 1 : ℝ)) := by
      gcongr; exact sum_iterHarmonicSq_le_sqrt (iterHarmonicSq_le_sqrt hle k)
    _ = (2 : ℝ) ^ (k + 1) * ((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← hrpow]; field_simp [hn_pos.ne', hsq_pos.ne']

private noncomputable def boundedAntitoneSqSum (r n lastExp : ℕ) : ℝ :=
  (n + 1 : ℝ)⁻¹ ^ 2 * ∑ m : MultipleZeta.BoundedAntitone r n,
    ∏ i : Fin r, ((m.1 i : ℕ) + 1 : ℝ)⁻¹ ^ (if i.1 + 1 = r then lastExp else 2)

private lemma boundedAntitoneSqSum_zero (n lastExp : ℕ) :
    boundedAntitoneSqSum 0 n lastExp = (n + 1 : ℝ)⁻¹ ^ 2 := by
  rw [boundedAntitoneSqSum, ← (MultipleZeta.boundedAntitoneZeroEquiv n).symm.sum_comp]; simp

private lemma boundedAntitoneSqSum_succ {r lastExp : ℕ} (h : 1 ≤ r ∨ lastExp = 2) (n : ℕ) :
    boundedAntitoneSqSum (r + 1) n lastExp =
      (n + 1 : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range (n + 1), boundedAntitoneSqSum r j lastExp := by
  simp only [boundedAntitoneSqSum]
  rw [← (MultipleZeta.boundedAntitoneSuccEquiv r n).symm.sum_comp, Fintype.sum_sigma]
  congr 1; rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Fin.prod_univ_succ]
  have hhead : (if (0 : Fin (r + 1)).1 + 1 = r + 1 then lastExp else 2) = 2 := by
    rcases h with hr | rfl
    · simp only [Fin.val_zero, zero_add, ite_eq_right_iff]; intro h0; omega
    · simp
  simp only [MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_zero,
    MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_succ, hhead]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_succ, Nat.add_right_cancel_iff]

private lemma iterHarmonicSq_even_eq (k n : ℕ) :
    iterHarmonicSq (fun j ↦ if j = 0 then 1 else 0) (k + 1) n = boundedAntitoneSqSum k n 2 := by
  induction k generalizing n with
  | zero =>
    rw [boundedAntitoneSqSum_zero, iterHarmonicSq_succ]
    simp [iterHarmonicSq_zero, Finset.sum_ite_eq']
  | succ k ih =>
    rw [boundedAntitoneSqSum_succ (Or.inr rfl), iterHarmonicSq_succ]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ ih j

private lemma iterHarmonicSq_odd_eq (k n : ℕ) :
    iterHarmonicSq (fun j ↦ (j + 1 : ℝ)⁻¹) (k + 1) n = boundedAntitoneSqSum (k + 1) n 1 := by
  induction k generalizing n with
  | zero =>
    rw [boundedAntitoneSqSum, iterHarmonicSq_succ]; simp_rw [iterHarmonicSq_zero]
    rw [← (MultipleZeta.boundedAntitoneSuccEquiv 0 n).symm.sum_comp, Fintype.sum_sigma,
      ← Fin.sum_univ_eq_sum_range]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← (MultipleZeta.boundedAntitoneZeroEquiv j.val).symm.sum_comp]
    simp [MultipleZeta.boundedAntitoneSuccEquiv_symm_apply_zero]
  | succ k ih =>
    rw [boundedAntitoneSqSum_succ (Or.inl (by omega)), iterHarmonicSq_succ]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ ih j

private lemma tsum_sigma_nonneg {α : Type*} {β : α → Type*} {f : (Σ x, β x) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hβ : ∀ x, Summable (fun y ↦ f ⟨x, y⟩)) :
    (∑' z : Σ x, β x, f z) = ∑' x : α, ∑' y : β x, f ⟨x, y⟩ := by
  by_cases h : Summable f
  · exact h.tsum_sigma' hβ
  · have h' : ¬ Summable (fun x ↦ ∑' y, f ⟨x, y⟩) :=
      fun h₂ ↦ h ((summable_sigma_of_nonneg hf).mpr ⟨hβ, h₂⟩)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

private lemma multipleZetaStar_replicate_two_snoc (r lastExp : ℕ) :
    MultipleZeta.multipleZetaStar (List.replicate (r + 1) 2 ++ [lastExp]) =
      ∑' n : ℕ, boundedAntitoneSqSum (r + 1) n lastExp := by
  let s := List.replicate (r + 1) 2 ++ [lastExp]
  have hlen : s.length = r + 2 := by simp [s]
  have hs0 : s[0]'(by omega) = 2 := by simp [s]
  have hsi : ∀ i : Fin (r + 1),
      s[i.1 + 1]'(by omega) = if i.1 + 1 = r + 1 then lastExp else 2 := fun i ↦ by
    by_cases hi : i.1 + 1 = r + 1
    · simp [s, hi]
    · dsimp only [s]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        List.getElem_append_left (by simp; omega)]; simp
  let G : ℕ → ℝ := fun m ↦
    ∑' n : {n : Fin (m + 1) → ℕ // Antitone n},
      (n.1 0 + 1 : ℝ)⁻¹ ^ 2 *
        ∏ i : Fin m, (n.1 i.succ + 1 : ℝ)⁻¹ ^ (if i.1 + 1 = m then lastExp else 2)
  have h1 : MultipleZeta.multipleZetaStar s = G (r + 1) := by
    rw [MultipleZeta.multipleZetaStar_def]
    let e : {n : Fin s.length → ℕ // Antitone n} ≃ {n : Fin (r + 2) → ℕ // Antitone n} :=
      { toFun := fun n ↦ ⟨fun i ↦ n.1 ((finCongr hlen).symm i), fun _ _ hij ↦
          n.2 (Fin.le_def.mpr (Fin.le_def.mp hij))⟩
        invFun := fun n ↦ ⟨fun i ↦ n.1 (finCongr hlen i), fun _ _ hij ↦
          n.2 (Fin.le_def.mpr (Fin.le_def.mp hij))⟩
        left_inv := fun n ↦ Subtype.ext (funext fun i ↦
          congrArg n.1 ((finCongr hlen).symm_apply_apply i))
        right_inv := fun n ↦ Subtype.ext (funext fun i ↦
          congrArg n.1 ((finCongr hlen).apply_symm_apply i)) }
    rw [← e.symm.tsum_eq]; refine tsum_congr fun n ↦ ?_
    rw [← Equiv.prod_comp (finCongr hlen).symm, Fin.prod_univ_succ]; congr 1
    · have h0 : ((finCongr hlen).symm 0).1 = 0 := rfl
      simp only [e, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, Fin.getElem_fin, h0, hs0,
        one_div, inv_pow]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_idx : ((finCongr hlen).symm i.succ).1 = i.1 + 1 := rfl
      simp only [e, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply, Fin.getElem_fin, hi_idx, hsi i,
        one_div, inv_pow]
  rw [h1]; dsimp only [G]
  rw [← (MultipleZeta.antitoneSuccEquiv (r + 1)).symm.tsum_eq,
    tsum_sigma_nonneg (fun z ↦ by positivity) (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, boundedAntitoneSqSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [MultipleZeta.antitoneSuccEquiv_symm_apply_zero,
    MultipleZeta.antitoneSuccEquiv_symm_apply_succ]

/-- Even-dimensional Yamamoto unit-cube integral (Remark 3.7, `main.tex`, v2 lines 565–566):
$\int_{[0, 1]^{2k}} \frac{dx_1 \cdots dx_{2k}}{1 - x_1 + \cdots + x_1 \cdots x_{2k}} =
\zeta^\star(2, \dots, 2)$. -/
theorem integral_altUnitPoly_even (k : ℕ) :
    ∫ x in Set.univ.pi (fun _ : Fin (2 * k) ↦ Set.Icc (0 : ℝ) 1),
      (altUnitPoly (2 * k) x)⁻¹ = MultipleZeta.multipleZetaStar (List.replicate k 2) := by
  cases k with
  | zero =>
    have huniv : (Set.univ.pi (fun _ : Fin (2 * 0) ↦ Set.Icc (0 : ℝ) 1) :
        Set (Fin (2 * 0) → ℝ)) = Set.univ := by ext x; simp
    have hconst : (fun x : Fin (2 * 0) → ℝ ↦ (altUnitPoly (2 * 0) x)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [altUnitPoly]
    rw [huniv, hconst, setIntegral_univ, integral_const, smul_eq_mul, List.replicate_zero,
      MultipleZeta.multipleZetaStar_nil]
    simp [Measure.real_def, MeasureTheory.volume_pi]
  | succ k' =>
    have hle : ∀ n : ℕ, (if n = 0 then (1 : ℝ) else 0) ≤ 1 / Real.sqrt (n + 1 : ℝ) := fun n ↦ by
      split_ifs with h <;> [ (subst h; simp); positivity ]
    have hsum : Summable (altKernelMoment (2 * (k' + 1))) := by
      rw [show altKernelMoment (2 * (k' + 1)) =
          iterHarmonicSq (fun j ↦ if j = 0 then 1 else 0) (k' + 1) from
        funext (altKernelMoment_even (k' + 1))]
      exact summable_iterHarmonicSq_succ (fun n ↦ by split_ifs <;> norm_num) hle k'
    change ∫ x in unitCube (2 * (k' + 1)), (altUnitPoly (2 * (k' + 1)) x)⁻¹ =
      MultipleZeta.multipleZetaStar (List.replicate (k' + 1) 2)
    rw [integral_inv_altUnitPoly_eq_tsum (by omega) hsum]
    cases k' with
    | zero =>
      simp only [Nat.zero_add, mul_one, List.replicate_one, MultipleZeta.multipleZetaStar_singleton]
      refine tsum_congr fun n ↦ ?_
      rw [show (2 : ℕ) = 2 * 1 from rfl, altKernelMoment_even, iterHarmonicSq_even_eq,
        boundedAntitoneSqSum_zero, one_div, inv_pow]
    | succ k'' =>
      rw [show List.replicate (k'' + 2) 2 = List.replicate (k'' + 1) 2 ++ [2] from
          List.replicate_succ', multipleZetaStar_replicate_two_snoc]
      refine tsum_congr fun n ↦ ?_
      rw [altKernelMoment_even, iterHarmonicSq_even_eq]

/-- Odd-dimensional Yamamoto unit-cube integral (Remark 3.7, `main.tex`, v2 lines 568–569):
for $k \ge 1$,
$\int_{[0, 1]^{2k + 1}} \frac{dx_1 \cdots dx_{2k + 1}}{1 - x_1 + \cdots - x_1 \cdots x_{2k + 1}} =
\zeta^\star(1, 2, \dots, 2)$ (expressed as `multipleZetaStar (List.replicate k 2 ++ [1])` under
the antitone convention of `MultipleZeta.multipleZetaStar`). -/
theorem integral_altUnitPoly_odd {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in Set.univ.pi (fun _ : Fin (2 * k + 1) ↦ Set.Icc (0 : ℝ) 1),
      (altUnitPoly (2 * k + 1) x)⁻¹ =
      MultipleZeta.multipleZetaStar (List.replicate k 2 ++ [1]) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hle : ∀ n : ℕ, (n + 1 : ℝ)⁻¹ ≤ 1 / Real.sqrt (n + 1 : ℝ) := fun n ↦ by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [← one_div, one_div_le_one_div hn_pos (Real.sqrt_pos.mpr hn_pos), Real.sqrt_le_iff]
      exact ⟨hn_pos.le, by nlinarith⟩
    have hsum : Summable (altKernelMoment (2 * (k' + 1) + 1)) := by
      rw [show altKernelMoment (2 * (k' + 1) + 1) =
          iterHarmonicSq (fun j ↦ (j + 1 : ℝ)⁻¹) (k' + 1) from
        funext (altKernelMoment_odd (k' + 1))]
      exact summable_iterHarmonicSq_succ (fun n ↦ by positivity) hle k'
    change ∫ x in unitCube (2 * (k' + 1) + 1), (altUnitPoly (2 * (k' + 1) + 1) x)⁻¹ =
      MultipleZeta.multipleZetaStar (List.replicate (k' + 1) 2 ++ [1])
    rw [integral_inv_altUnitPoly_eq_tsum (by omega) hsum, multipleZetaStar_replicate_two_snoc]
    refine tsum_congr fun n ↦ ?_
    rw [altKernelMoment_odd, iterHarmonicSq_odd_eq]

end YamamotoIntegrals

end Papers.arxiv_2111_15062
