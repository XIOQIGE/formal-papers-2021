module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2108_06416.Defs
public import Papers.arxiv_2108_06416.NonuniformStability

import PaperLib.Analysis.ODE.Caratheodory

/-!
# Nonuniform Exponential Dichotomy Resolvent and Rank Sets (`arXiv:2108.06416v8` §2.3)

Formalization of the resolvent openness, monotonicity, two-step convexity, and rank-set partition
from Section 2.3 of `arXiv:2108.06416v8` (`main.tex:466–501`):

1. **Shift and ODE uniqueness tools**:
   `locallyIntegrableOn_sub_smul_id`, `linEvol_shift_param`, and `eq_linEvol_of_hasDerivAt`.
2. **Resolvent openness, stable-subspace monotonicity, and two-step convexity**:
   openness of `(nonuniformSpectrum A)ᶜ`, monotonicity `range (P₁ t₀) ≤ range (P₂ t₀)` for
   `lam₁ ≤ lam₂`, two-step gap-filling on `Ioo lam₁ lam₂` when initial stable subspaces agree,
   and partition of `(nonuniformSpectrum A)ᶜ` into open `OrdConnected` rank sets
   `dichotomyRankSet A k` (`k : Fin (n + 1)`).
3. **Boundary projector characterizations**:
   `eq_id_of_finrank_range_eq_dim`, `eq_zero_of_finrank_range_eq_zero`, and
   `lowerSet_dichotomyRankSet_zero`.

## Main declarations

* `Papers.arxiv_2108_06416.hasNUEDOnWith_sub_smul_id`,
  `Papers.arxiv_2108_06416.isOpen_compl_nonuniformSpectrum`,
  `Papers.arxiv_2108_06416.isClosed_nonuniformSpectrum`,
  `Papers.arxiv_2108_06416.stableRange_le_of_le_at`,
  `Papers.arxiv_2108_06416.stableRange_le_of_le`,
  `Papers.arxiv_2108_06416.finrank_range_eq_of_hasNUEDOn_same`,
  `Papers.arxiv_2108_06416.stableRange_eq_of_le_of_finrank_eq`,
  `Papers.arxiv_2108_06416.hasNUEDOnWith_of_mem_Ioo_of_range_eq`,
  `Papers.arxiv_2108_06416.dichotomyRankSet`,
  `Papers.arxiv_2108_06416.isOpen_dichotomyRankSet`,
  `Papers.arxiv_2108_06416.ordConnected_dichotomyRankSet`,
  `Papers.arxiv_2108_06416.lt_of_mem_dichotomyRankSet`,
  `Papers.arxiv_2108_06416.disjoint_dichotomyRankSet`,
  `Papers.arxiv_2108_06416.iUnion_dichotomyRankSet`,
  `Papers.arxiv_2108_06416.subset_dichotomyRankSet_of_isPreconnected`,
  `Papers.arxiv_2108_06416.finrank_range_eq_of_isPreconnected`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`, §2.2–§2.3,
  lines 347–369 and 466–501): Definition 2 (`\label{dichotomy}`, `\label{dicotomia}`,
  lines 347–360), Remark 2 (lines 362–369), Definition 4 (`\label{sistemaperturbado}`,
  lines 468–476), Remark 4 (lines 478–481), and Proposition 3 (`\label{espectro}`,
  lines 484–497).

## Formalization Notes

* All resolvent openness, stable-subspace monotonicity, two-step gap-filling, and rank-set
  partition theorems in this module hold unconditionally for any
  `LocallyIntegrableOn A (Ici 0) volume`, without bounded-growth hypotheses.
* See `Papers/arxiv_2108_06416/SpectralDecomposition.lean` and
  `Papers/arxiv_2108_06416/SpectralCharacterization.lean` for the spectral interval
  decomposition under half vs. two-sided nonuniform bounded growth (`\label{espectro}`,
  `0 < m ≤ n` vs. `m = 0`), the half nonuniform bounded growth hypothesis needed in
  Proposition 4 (`\label{SPEST}`), and the separating witnesses.
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Resolvent Openness, Stable-Subspace Monotonicity, and Convexity -/

section ResolventAndConvexity

/-- Shifting a locally integrable linear system `A` on `[0, +∞)` by `-lam • id` preserves local
integrability on `[0, +∞)`. -/
theorem locallyIntegrableOn_sub_smul_id {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (lam : ℝ) :
    LocallyIntegrableOn (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) volume :=
  hA.sub (locallyIntegrableOn_const _)

/-- Relation between the propagators of `A - lam₂ I` and `A - lam₁ I` on `[0, +∞)`. -/
theorem linEvol_shift_param {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (lam₁ lam₂ : ℝ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) t s =
      Real.exp (-(lam₂ - lam₁) * (t - s)) •
        linEvol (fun τ ↦ A τ - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) t s := by
  have h1 := locallyIntegrableOn_sub_smul_id hA lam₁
  have heq : (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) =
      (fun τ ↦ (A τ - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) -
        (lam₂ - lam₁) • ContinuousLinearMap.id ℝ (Euc n)) := by
    funext τ; ext1 v; simp only [sub_apply, smul_apply]; module
  rw [heq, linEvol_sub_smul_id h1 (lam₂ - lam₁) ht hs]

/-- Exponential decay `C * exp (-c * t) → 0` as `t → +∞` for `c > 0`. -/
theorem tendsto_const_mul_exp_neg_mul_atTop (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C

/-- If `‖v‖ ≤ C * exp (-c * t)` for all sufficiently large `t` with `c > 0`, then `v = 0`. -/
theorem eq_zero_of_norm_le_const_mul_exp {E : Type*} [NormedAddCommGroup E] (v : E)
    {C c t₀ : ℝ} (hc : 0 < c) (hbnd : ∀ t : ℝ, t₀ ≤ t → ‖v‖ ≤ C * Real.exp (-c * t)) :
    v = 0 := by
  have hle : ‖v‖ ≤ 0 :=
    ge_of_tendsto (tendsto_const_mul_exp_neg_mul_atTop C hc)
      (Filter.eventually_atTop.mpr ⟨t₀, hbnd⟩)
  exact norm_le_zero_iff.mp hle

/-- Every global differentiable solution of `x'(u) = A(u) x(u)` with `x(s) = v` (`s ≥ 0`)
agrees with `linEvol A t s v` for every `t ≥ 0`. -/
theorem eq_linEvol_of_hasDerivAt {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {s : ℝ} (hs : 0 ≤ s) {v : Euc n}
    {x : ℝ → Euc n} (hx0 : x s = v) (hderiv : ∀ u : ℝ, HasDerivAt x (A u (x u)) u)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = linEvol A t s v := by
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun u ↦ (hderiv u).continuousAt
  have hsol : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ u ∈ Icc a b,
      x u = v + ∫ τ in s..u, A τ (x τ) := fun a b ha hab u hu ↦ by
    have hInt := hA.integrableOn_compact_subset (t := Icc (min a s) (max b s))
      (fun _ hw ↦ (le_min ha hs).trans hw.1) isCompact_Icc
    have hint_on : IntegrableOn (fun τ ↦ A τ (x τ)) (Icc (min a s) (max b s)) volume := by
      have hlip := ODE.isCaratheodoryLipschitzOn_linear
        (((min_le_left a s).trans hab).trans (le_max_left b s))
        hInt.aestronglyMeasurable hInt.norm integrableOn_zero
      simpa only [add_zero] using hlip.integrableOn_comp hx_cont.continuousOn
    have hint : IntervalIntegrable (fun τ ↦ A τ (x τ)) volume s u :=
      (hint_on.mono_set (uIcc_subset_Icc ⟨min_le_right a s, le_max_right b s⟩
        ⟨(min_le_left a s).trans hu.1, hu.2.trans (le_max_left b s)⟩)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r) hint, hx0]; abel
  let y : ℝ → Euc n := fun r ↦ linEvol A r s v
  have hy0 : y s = v := by dsimp only [y]; rw [linEvol_self A hs, ContinuousLinearMap.id_apply]
  rcases le_total s t with hst | hts
  · have hy_cont : ContinuousOn y (Icc s t) :=
      (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
        ((continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr ↦ ⟨hs.trans hr.1, hs⟩)
    have hInt := hA.integrableOn_compact_subset (t := Icc s t)
      (fun _ hr ↦ hs.trans hr.1) isCompact_Icc
    have hlip : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc n) ↦ A τ w) s t
        (fun τ ↦ ‖A τ‖) := by
      simpa only [add_zero] using
        ODE.isCaratheodoryLipschitzOn_linear hst hInt.aestronglyMeasurable
          hInt.norm integrableOn_zero
    have hy_sol : ∀ r ∈ Icc s t, y r = y s + ∫ τ in s..r, A τ (y τ) := fun r hr ↦ by
      dsimp only [y]; rw [linEvol_self A hs, ContinuousLinearMap.id_apply]
      exact linEvol_eq_add_integral hA (hs.trans hr.1) hs v
    have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hlip hx_cont.continuousOn
      hy_cont (hlip.integrableOn_comp hy_cont)
      (fun r hr ↦ by rw [hx0]; exact hsol s t hs hst r hr) hy_sol t ⟨hst, le_rfl⟩
    simp only [hx0, hy0, sub_self, norm_zero, intervalIntegral.integral_zero,
      add_zero, zero_mul] at hbnd
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)
  · have hy_cont : ContinuousOn y (Icc t s) :=
      (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
        ((continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr ↦ ⟨ht.trans hr.1, hs⟩)
    have hInt := hA.integrableOn_compact_subset (t := Icc t s)
      (fun _ hr ↦ ht.trans hr.1) isCompact_Icc
    have hlip : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc n) ↦ A τ w) t s
        (fun τ ↦ ‖A τ‖) := by
      simpa only [add_zero] using
        ODE.isCaratheodoryLipschitzOn_linear hts hInt.aestronglyMeasurable
          hInt.norm integrableOn_zero
    have hy_sol : ∀ r ∈ Icc t s, y r = y s - ∫ τ in r..s, A τ (y τ) := fun r hr ↦ by
      dsimp only [y]; rw [linEvol_self A hs, ContinuousLinearMap.id_apply, sub_eq_add_neg,
        ← intervalIntegral.integral_symm]
      exact linEvol_eq_add_integral hA (ht.trans hr.1) hs v
    have hbnd := ODE.norm_sub_le_of_eq_sub_intervalIntegral hlip hx_cont.continuousOn
      hy_cont (hlip.integrableOn_comp hy_cont)
      (fun r hr ↦ by
        rw [hx0, sub_eq_add_neg, ← intervalIntegral.integral_symm]; exact hsol t s ht hts r hr)
      hy_sol t ⟨le_rfl, hts⟩
    simp only [hx0, hy0, sub_self, norm_zero, intervalIntegral.integral_zero,
      add_zero, zero_mul] at hbnd
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

/-- Perturbation of a nonuniform exponential dichotomy under a scalar shift `μ` within
`α - ε` of `lam`, preserving the invariant projector `P`. -/
theorem hasNUEDOnWith_sub_smul_id {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam μ : ℝ} {P : ℝ → Op n} {K α ε : ℝ}
    (hP : HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) P K α ε)
    (hdist : |μ - lam| < α - ε) :
    HasNUEDOnWith (fun t ↦ A t - μ • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) P K (α - |μ - lam|) ε := by
  obtain ⟨hJ, hidemp, hK, hα, hε0, hεα, hcomm, hfwd, hbwd⟩ := hasNUEDOnWith_iff.mp hP
  refine hasNUEDOnWith_iff.mpr ⟨hJ, hidemp, hK, by linarith, hε0, by linarith, ?_, ?_, ?_⟩
  · intro t ht s hs
    rw [linEvol_shift_param hA lam μ ht hs, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, hcomm t ht s hs]
  · intro t ht s hs hst
    rw [linEvol_shift_param hA lam μ ht hs, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-(μ - lam) * (t - s)) ≤ Real.exp (|μ - lam| * (t - s)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_abs (μ - lam))
        (sub_nonneg.mpr hst))
    calc Real.exp (-(μ - lam) * (t - s)) *
          ‖(linEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ (Euc n)) t s).comp (P s)‖
      _ ≤ Real.exp (|μ - lam| * (t - s)) * (K * Real.exp (-α * (t - s) + ε * s)) :=
          mul_le_mul hexp1 (hfwd t ht s hs hst) (norm_nonneg _) (Real.exp_nonneg _)
      _ = K * Real.exp (-(α - |μ - lam|) * (t - s) + ε * s) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  · intro t ht s hs hts
    rw [linEvol_shift_param hA lam μ ht hs, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-(μ - lam) * (t - s)) ≤ Real.exp (|μ - lam| * (s - t)) := by
      refine Real.exp_le_exp.mpr ?_
      have heq : -(μ - lam) * (t - s) = (μ - lam) * (s - t) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (le_abs_self (μ - lam)) (sub_nonneg.mpr hts)
    calc Real.exp (-(μ - lam) * (t - s)) *
          ‖(linEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ (Euc n)) t s).comp
            (ContinuousLinearMap.id ℝ (Euc n) - P s)‖
      _ ≤ Real.exp (|μ - lam| * (s - t)) * (K * Real.exp (-α * (s - t) + ε * s)) :=
          mul_le_mul hexp1 (hbwd t ht s hs hts) (norm_nonneg _) (Real.exp_nonneg _)
      _ = K * Real.exp (-(α - |μ - lam|) * (s - t) + ε * s) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- The resolvent set `(nonuniformSpectrum A)ᶜ` of a locally integrable linear system on
`[0, +∞)` is open in `ℝ`. -/
theorem isOpen_compl_nonuniformSpectrum {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) :
    IsOpen (nonuniformSpectrum A)ᶜ := by
  rw [Metric.isOpen_iff]
  intro lam hlam
  rw [mem_compl_iff, mem_nonuniformSpectrum_iff, not_not, admitsNUED_iff] at hlam
  obtain ⟨P, K, α, ε, hP⟩ := hlam
  obtain ⟨_, _, _, _, _, hεα, _, _, _⟩ := hasNUEDOnWith_iff.mp hP
  refine ⟨α - ε, sub_pos.mpr hεα, fun μ hμ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hμ
  rw [mem_compl_iff, mem_nonuniformSpectrum_iff, not_not, admitsNUED_iff]
  exact ⟨P, K, α - |μ - lam|, ε, hasNUEDOnWith_sub_smul_id hA hP hμ⟩

/-- The nonuniform exponential dichotomy spectrum `nonuniformSpectrum A` of a locally
integrable linear system on `[0, +∞)` is closed in `ℝ`. -/
theorem isClosed_nonuniformSpectrum {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) :
    IsClosed (nonuniformSpectrum A) :=
  isOpen_compl_iff.mp (isOpen_compl_nonuniformSpectrum hA)

/-- Intertwining identity for complementary projectors `(id - P)` and `(id - Q)`. -/
theorem comm_compl_proj {n : ℕ} {P Q Φ : Op n}
    (hcomm : P.comp Φ = Φ.comp Q) :
    (ContinuousLinearMap.id ℝ (Euc n) - P).comp Φ =
      Φ.comp (ContinuousLinearMap.id ℝ (Euc n) - Q) := by
  ext1 v
  have h1 := congrArg (fun L : Op n ↦ L v) hcomm
  simp only [ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub] at h1 ⊢
  rw [h1]

/-- Monotonicity of stable subspaces along `[0, +∞)`: if `lam₁ ≤ lam₂`, the stable subspace
at `t₀ ≥ 0` for `A - lam₁ I` is contained in that for `A - lam₂ I`. -/
theorem stableRange_le_of_le_at {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {P₁ P₂ : ℝ → Op n}
    (h₁ : HasNUEDOn (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₁)
    (h₂ : HasNUEDOn (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₂)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    LinearMap.range (P₁ t₀).toLinearMap ≤ LinearMap.range (P₂ t₀).toLinearMap := by
  obtain ⟨K₁, α₁, ε₁, h₁'⟩ := hasNUEDOn_iff.mp h₁
  obtain ⟨_, hidemp₁, hK₁, hα₁, _, _, _, hfwd₁, _⟩ := hasNUEDOnWith_iff.mp h₁'
  obtain ⟨K₂, α₂, ε₂, h₂'⟩ := hasNUEDOn_iff.mp h₂
  obtain ⟨_, hidemp₂, hK₂, _, _, hεα₂, hcomm₂, _, hbwd₂⟩ := hasNUEDOnWith_iff.mp h₂'
  let B₁ : ℝ → Op n := fun τ ↦ A τ - lam₁ • ContinuousLinearMap.id ℝ (Euc n)
  let B₂ : ℝ → Op n := fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)
  have hB₂ : LocallyIntegrableOn B₂ (Ici 0) volume := locallyIntegrableOn_sub_smul_id hA lam₂
  intro v hv
  obtain ⟨u, rfl⟩ := hv
  have hp₁ : P₁ t₀ (P₁ t₀ u) = P₁ t₀ u := by
    have := congrArg (fun L : Op n ↦ L u) (hidemp₁ t₀ ht₀)
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
  let w : Euc n := P₁ t₀ u
  have hdiff_zero : (ContinuousLinearMap.id ℝ (Euc n) - P₂ t₀) w = 0 := by
    let C : ℝ := K₂ * (K₁ * ‖w‖ * Real.exp ((α₁ + α₂ + (lam₂ - lam₁) + ε₁) * t₀))
    let c : ℝ := (α₂ - ε₂) + α₁ + (lam₂ - lam₁)
    have hc : 0 < c := by linarith
    refine eq_zero_of_norm_le_const_mul_exp _ (C := C) (t₀ := t₀) hc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht₀.trans ht
    have hinv : linEvol B₂ t₀ t (linEvol B₂ t t₀ w) = w := by
      have := congrArg (fun L : Op n ↦ L w) (linEvol_comp_self hB₂ ht₀ ht0)
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
    have hcomm_compl := comm_compl_proj (hcomm₂ t₀ ht₀ t ht0)
    have hrep : (ContinuousLinearMap.id ℝ (Euc n) - P₂ t₀) w =
        ((linEvol B₂ t₀ t).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ t))
          (linEvol B₂ t t₀ w) := by
      conv_lhs => rw [← hinv]
      exact congrArg (fun L : Op n ↦ L (linEvol B₂ t t₀ w)) hcomm_compl
    have hb2 := hbwd₂ t₀ ht₀ t ht0 ht
    have hshift : linEvol B₂ t t₀ w =
        Real.exp (-(lam₂ - lam₁) * (t - t₀)) • ((linEvol B₁ t t₀).comp (P₁ t₀)) w := by
      rw [linEvol_shift_param hA lam₁ lam₂ ht0 ht₀, ContinuousLinearMap.comp_apply,
        smul_apply, hp₁]
    have hb1 : ‖((linEvol B₁ t t₀).comp (P₁ t₀)) w‖ ≤
        K₁ * Real.exp (-α₁ * (t - t₀) + ε₁ * t₀) * ‖w‖ :=
      (((linEvol B₁ t t₀).comp (P₁ t₀)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hfwd₁ t ht0 t₀ ht₀ ht) (norm_nonneg w))
    have hnorm_b2 : ‖linEvol B₂ t t₀ w‖ ≤
        Real.exp (-(lam₂ - lam₁) * (t - t₀)) *
          (K₁ * Real.exp (-α₁ * (t - t₀) + ε₁ * t₀) * ‖w‖) := by
      rw [hshift, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left hb1 (Real.exp_nonneg _)
    rw [hrep]
    calc ‖((linEvol B₂ t₀ t).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ t))
            (linEvol B₂ t t₀ w)‖
      _ ≤ ‖(linEvol B₂ t₀ t).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ t)‖ *
            ‖linEvol B₂ t t₀ w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K₂ * Real.exp (-α₂ * (t - t₀) + ε₂ * t)) *
            (Real.exp (-(lam₂ - lam₁) * (t - t₀)) *
              (K₁ * Real.exp (-α₁ * (t - t₀) + ε₁ * t₀) * ‖w‖)) :=
          mul_le_mul hb2 hnorm_b2 (norm_nonneg _) (by positivity)
      _ = C * Real.exp (-c * t) := by
          dsimp only [C, c]
          have hexp : Real.exp (-α₂ * (t - t₀) + ε₂ * t) *
              (Real.exp (-(lam₂ - lam₁) * (t - t₀)) *
                Real.exp (-α₁ * (t - t₀) + ε₁ * t₀)) =
              Real.exp ((α₁ + α₂ + (lam₂ - lam₁) + ε₁) * t₀) *
                Real.exp (-((α₂ - ε₂) + α₁ + (lam₂ - lam₁)) * t) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc K₂ * Real.exp (-α₂ * (t - t₀) + ε₂ * t) *
                (Real.exp (-(lam₂ - lam₁) * (t - t₀)) *
                  (K₁ * Real.exp (-α₁ * (t - t₀) + ε₁ * t₀) * ‖w‖))
            _ = K₂ * K₁ * ‖w‖ * (Real.exp (-α₂ * (t - t₀) + ε₂ * t) *
                  (Real.exp (-(lam₂ - lam₁) * (t - t₀)) *
                    Real.exp (-α₁ * (t - t₀) + ε₁ * t₀))) := by ring
            _ = _ := by rw [hexp]; ring
  have hw_eq : P₂ t₀ w = w := by
    have hsub : w - P₂ t₀ w = 0 := hdiff_zero
    exact (sub_eq_zero.mp hsub).symm
  exact ⟨w, hw_eq⟩

/-- Monotonicity of initial stable subspaces: if `lam₁ ≤ lam₂`,
`range (P₁ 0) ≤ range (P₂ 0)`. -/
theorem stableRange_le_of_le {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {P₁ P₂ : ℝ → Op n}
    (h₁ : HasNUEDOn (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₁)
    (h₂ : HasNUEDOn (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₂) :
    LinearMap.range (P₁ 0).toLinearMap ≤ LinearMap.range (P₂ 0).toLinearMap :=
  stableRange_le_of_le_at hA hlam h₁ h₂ le_rfl

/-- Uniqueness of the stable subspace dimension at a fixed spectral parameter `lam`. -/
theorem finrank_range_eq_of_hasNUEDOn_same {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam : ℝ} {P₁ P₂ : ℝ → Op n}
    (h₁ : HasNUEDOn (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₁)
    (h₂ : HasNUEDOn (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₂) :
    Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap) := by
  have h12 := stableRange_le_of_le hA le_rfl h₁ h₂
  have h21 := stableRange_le_of_le hA le_rfl h₂ h₁
  rw [le_antisymm h12 h21]

/-- If `lam₁ ≤ lam₂` and the initial stable subspaces have equal dimension, then `P₁ t` and
`P₂ t` have identical ranges for every `t ≥ 0`. -/
theorem stableRange_eq_of_le_of_finrank_eq {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    {P₁ P₂ : ℝ → Op n}
    (h₁ : HasNUEDOn (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₁)
    (h₂ : HasNUEDOn (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₂)
    (hrk : Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap))
    {t : ℝ} (ht : 0 ≤ t) :
    LinearMap.range (P₁ t).toLinearMap = LinearMap.range (P₂ t).toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_eq (stableRange_le_of_le_at hA hlam h₁ h₂ ht) ?_
  rw [finrank_range_eq_of_hasNUEDOn (locallyIntegrableOn_sub_smul_id hA lam₁) h₁ ht le_rfl,
    finrank_range_eq_of_hasNUEDOn (locallyIntegrableOn_sub_smul_id hA lam₂) h₂ ht le_rfl, hrk]

private lemma comp_eq_right_of_range_eq {n : ℕ} {Q₁ Q₂ : Op n}
    (hQ₁ : IsIdempotentElem Q₁)
    (hrange : LinearMap.range Q₁.toLinearMap = LinearMap.range Q₂.toLinearMap) :
    Q₁.comp Q₂ = Q₂ := by
  ext1 v
  have hv : Q₂ v ∈ LinearMap.range Q₁.toLinearMap := hrange.symm ▸ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := hv
  change Q₁ (Q₂ v) = Q₂ v
  rw [← hw]
  have hid := congrArg (fun L : Op n ↦ L w) hQ₁
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe] using hid

private lemma le_convex_comb_of_le {θ E₁ E₂ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min E₁ E₂ ≤ (1 - θ) * E₁ + θ * E₂ := by
  rcases le_total E₁ E₂ with h | h
  · rw [min_eq_left h]
    have hmul : θ * E₁ ≤ θ * E₂ := mul_le_mul_of_nonneg_left h hθ0
    linarith
  · rw [min_eq_right h]
    have hmul : (1 - θ) * E₂ ≤ (1 - θ) * E₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hθ1)
    linarith

/-- Two-step gap-filling: if `lam₁ < lam₂` admit nonuniform exponential dichotomies whose
initial projectors have the same range, then every `lam ∈ Ioo lam₁ lam₂` admits a nonuniform
exponential dichotomy with projector `P₁` and interpolated exponents
`(1 - θ) * α₁ + θ * α₂ > (1 - θ) * ε₁ + θ * ε₂` for `θ = (lam - lam₁) / (lam₂ - lam₁)`. -/
theorem hasNUEDOnWith_of_mem_Ioo_of_range_eq {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam₁ lam₂ lam : ℝ}
    (hlam : lam ∈ Ioo lam₁ lam₂) {P₁ P₂ : ℝ → Op n} {K₁ α₁ ε₁ K₂ α₂ ε₂ : ℝ}
    (h₁ : HasNUEDOnWith (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) P₁ K₁ α₁ ε₁)
    (h₂ : HasNUEDOnWith (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) P₂ K₂ α₂ ε₂)
    (hrange : LinearMap.range (P₁ 0).toLinearMap = LinearMap.range (P₂ 0).toLinearMap) :
    ∃ K' : ℝ, HasNUEDOnWith (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) P₁ K'
      ((1 - (lam - lam₁) / (lam₂ - lam₁)) * α₁ + ((lam - lam₁) / (lam₂ - lam₁)) * α₂)
      ((1 - (lam - lam₁) / (lam₂ - lam₁)) * ε₁ + ((lam - lam₁) / (lam₂ - lam₁)) * ε₂) := by
  obtain ⟨hJ₁, hidemp₁, hK₁, hα₁, hε0₁, hεα₁, hcomm₁, hfwd₁, hbwd₁⟩ := hasNUEDOnWith_iff.mp h₁
  obtain ⟨_, hidemp₂, hK₂, hα₂, hε0₂, hεα₂, hcomm₂, hfwd₂, hbwd₂⟩ := hasNUEDOnWith_iff.mp h₂
  have h12 : lam₁ < lam₂ := hlam.1.trans hlam.2
  have hden : 0 < lam₂ - lam₁ := sub_pos.mpr h12
  let θ : ℝ := (lam - lam₁) / (lam₂ - lam₁)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr hlam.1) hden
  have hθ1 : θ < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hlam.2 lam₁)
  have h1θ0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hlam_l1 : lam - lam₁ = θ * (lam₂ - lam₁) := (div_mul_cancel₀ _ hden.ne').symm
  have hl2_lam : lam₂ - lam = (1 - θ) * (lam₂ - lam₁) := by
    have : (1 - θ) * (lam₂ - lam₁) = (lam₂ - lam₁) - θ * (lam₂ - lam₁) := by ring
    rw [this, ← hlam_l1]; ring
  let α' : ℝ := (1 - θ) * α₁ + θ * α₂
  let ε' : ℝ := (1 - θ) * ε₁ + θ * ε₂
  have hα' : 0 < α' := add_pos (mul_pos h1θ0 hα₁) (mul_pos hθ0 hα₂)
  have hε0' : 0 ≤ ε' := add_nonneg (mul_nonneg h1θ0.le hε0₁) (mul_nonneg hθ0.le hε0₂)
  have hεα' : ε' < α' := add_lt_add (mul_lt_mul_of_pos_left hεα₁ h1θ0)
    (mul_lt_mul_of_pos_left hεα₂ hθ0)
  have hrange_t : ∀ t : ℝ, 0 ≤ t →
      LinearMap.range (P₁ t).toLinearMap = LinearMap.range (P₂ t).toLinearMap := fun t ht ↦
    stableRange_eq_of_le_of_finrank_eq hA h12.le
      (hasNUEDOn_iff.mpr ⟨K₁, α₁, ε₁, h₁⟩) (hasNUEDOn_iff.mpr ⟨K₂, α₂, ε₂, h₂⟩)
      (by rw [hrange]) ht
  have hP12 : ∀ t : ℝ, 0 ≤ t → (P₁ t).comp (P₂ t) = P₂ t := fun t ht ↦
    comp_eq_right_of_range_eq (hidemp₁ t ht) (hrange_t t ht)
  have hP21 : ∀ t : ℝ, 0 ≤ t → (P₂ t).comp (P₁ t) = P₁ t := fun t ht ↦
    comp_eq_right_of_range_eq (hidemp₂ t ht) (hrange_t t ht).symm
  let B_lam : ℝ → Op n := fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ (Euc n)
  have hB_lam : LocallyIntegrableOn B_lam (Ici 0) volume := locallyIntegrableOn_sub_smul_id hA lam
  have hcomm_lam₁ : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      (P₁ t).comp (linEvol B_lam t s) = (linEvol B_lam t s).comp (P₁ s) := fun t ht s hs ↦ by
    dsimp only [B_lam]
    rw [linEvol_shift_param hA lam₁ lam ht hs, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, hcomm₁ t ht s hs]
  have hcomm_lam₂ : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      (P₂ t).comp (linEvol B_lam t s) = (linEvol B_lam t s).comp (P₂ s) := fun t ht s hs ↦ by
    dsimp only [B_lam]
    rw [linEvol_shift_param hA lam₂ lam ht hs, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, hcomm₂ t ht s hs]
  let C_fwd1 : ℝ := K₁
  let C_fwd2 : ℝ := K₂ + K₂ * ‖P₁ 0‖ * K₂
  let C_bwd1 : ℝ := K₁
  let C_bwd2 : ℝ := K₂ + K₁ * K₂
  let K' : ℝ := max (max C_fwd1 C_fwd2) (max C_bwd1 C_bwd2)
  have hK'1 : 1 ≤ K' := hK₁.trans ((le_max_left C_fwd1 C_fwd2).trans (le_max_left _ _))
  refine ⟨K', hasNUEDOnWith_iff.mpr ⟨hJ₁, hidemp₁, hK'1, hα', hε0', hεα', hcomm_lam₁, ?_, ?_⟩⟩
  · intro t ht s hs hst
    have hE1 : ‖(linEvol B_lam t s).comp (P₁ s)‖ ≤
        C_fwd1 * Real.exp (-(α₁ + (lam - lam₁)) * (t - s) + ε₁ * s) := by
      dsimp only [B_lam, C_fwd1]
      rw [linEvol_shift_param hA lam₁ lam ht hs, ContinuousLinearMap.smul_comp, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-(lam - lam₁) * (t - s)) *
            ‖(linEvol (fun τ ↦ A τ - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) t s).comp (P₁ s)‖
        _ ≤ Real.exp (-(lam - lam₁) * (t - s)) * (K₁ * Real.exp (-α₁ * (t - s) + ε₁ * s)) :=
            mul_le_mul_of_nonneg_left (hfwd₁ t ht s hs hst) (Real.exp_nonneg _)
        _ = K₁ * Real.exp (-(α₁ + (lam - lam₁)) * (t - s) + ε₁ * s) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hE2 : ‖(linEvol B_lam t s).comp (P₁ s)‖ ≤
        C_fwd2 * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) := by
      have hdecomp : (linEvol B_lam t s).comp (P₁ s) =
          (linEvol B_lam t s).comp (P₂ s) +
            ((linEvol B_lam t 0).comp (P₂ 0)).comp
              ((P₁ 0).comp ((linEvol B_lam 0 s).comp
                (ContinuousLinearMap.id ℝ (Euc n) - P₂ s))) := by
        have hcomp_id : ((linEvol B_lam t 0).comp (P₂ 0)).comp
            ((P₁ 0).comp ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s))) =
            (linEvol B_lam t s).comp (P₁ s - P₂ s) := by
          calc ((linEvol B_lam t 0).comp (P₂ 0)).comp
                ((P₁ 0).comp ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)))
            _ = (linEvol B_lam t 0).comp
                  (((P₂ 0).comp (P₁ 0)).comp
                    ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s))) := by
                simp only [ContinuousLinearMap.comp_assoc]
            _ = (linEvol B_lam t 0).comp
                  (((P₁ 0).comp (linEvol B_lam 0 s)).comp
                    (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)) := by
                rw [hP21 0 le_rfl]; simp only [ContinuousLinearMap.comp_assoc]
            _ = ((linEvol B_lam t 0).comp (linEvol B_lam 0 s)).comp
                  ((P₁ s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)) := by
                rw [hcomm_lam₁ 0 le_rfl s hs]; simp only [ContinuousLinearMap.comp_assoc]
            _ = (linEvol B_lam t s).comp (P₁ s - P₂ s) := by
                rw [linEvol_comp hB_lam ht le_rfl hs, ContinuousLinearMap.comp_sub,
                  ContinuousLinearMap.comp_id, hP12 s hs]
        rw [hcomp_id, ← ContinuousLinearMap.comp_add, add_sub_cancel]
      have hP2_ts : ‖(linEvol B_lam t s).comp (P₂ s)‖ ≤
          K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) := by
        dsimp only [B_lam]
        rw [linEvol_shift_param hA lam₂ lam ht hs, ContinuousLinearMap.smul_comp, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-(lam - lam₂) * (t - s)) *
              ‖(linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) t s).comp (P₂ s)‖
          _ ≤ Real.exp (-(lam - lam₂) * (t - s)) * (K₂ * Real.exp (-α₂ * (t - s) + ε₂ * s)) :=
              mul_le_mul_of_nonneg_left (hfwd₂ t ht s hs hst) (Real.exp_nonneg _)
          _ = K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hP2_t0 : ‖(linEvol B_lam t 0).comp (P₂ 0)‖ ≤
          K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * t) := by
        dsimp only [B_lam]
        rw [linEvol_shift_param hA lam₂ lam ht le_rfl, ContinuousLinearMap.smul_comp, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-(lam - lam₂) * (t - 0)) *
              ‖(linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) t 0).comp (P₂ 0)‖
          _ ≤ Real.exp (-(lam - lam₂) * (t - 0)) * (K₂ * Real.exp (-α₂ * (t - 0) + ε₂ * 0)) :=
              mul_le_mul_of_nonneg_left (hfwd₂ t ht 0 le_rfl ht) (Real.exp_nonneg _)
          _ = K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * t) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hP2_0s : ‖(linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖ ≤
          K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s) := by
        dsimp only [B_lam]
        rw [linEvol_shift_param hA lam₂ lam le_rfl hs, ContinuousLinearMap.smul_comp, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-(lam - lam₂) * (0 - s)) *
              ‖(linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) 0 s).comp
                (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖
          _ ≤ Real.exp (-(lam - lam₂) * (0 - s)) *
                (K₂ * Real.exp (-α₂ * (s - 0) + ε₂ * s)) :=
              mul_le_mul_of_nonneg_left (hbwd₂ 0 le_rfl s hs hs) (Real.exp_nonneg _)
          _ = K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hexp_le : Real.exp (-(α₂ - (lam₂ - lam)) * t) *
          Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s) ≤
          Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ 2 * α₂ * s := mul_nonneg (mul_nonneg zero_le_two hα₂.le) (mem_Ici.mp hs)
        linarith
      rw [hdecomp]
      calc ‖(linEvol B_lam t s).comp (P₂ s) +
              ((linEvol B_lam t 0).comp (P₂ 0)).comp
                ((P₁ 0).comp ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)))‖
        _ ≤ ‖(linEvol B_lam t s).comp (P₂ s)‖ +
              ‖((linEvol B_lam t 0).comp (P₂ 0)).comp
                ((P₁ 0).comp ((linEvol B_lam 0 s).comp
                  (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)))‖ := norm_add_le _ _
        _ ≤ K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) +
              ‖(linEvol B_lam t 0).comp (P₂ 0)‖ *
                (‖P₁ 0‖ * ‖(linEvol B_lam 0 s).comp
                  (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖) := by
            gcongr
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) +
              (K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * t)) *
                (‖P₁ 0‖ * (K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s))) := by
            gcongr
        _ ≤ K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) +
              (K₂ * ‖P₁ 0‖ * K₂) * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) := by
            have hrearr : (K₂ * Real.exp (-(α₂ - (lam₂ - lam)) * t)) *
                (‖P₁ 0‖ * (K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s))) =
                (K₂ * ‖P₁ 0‖ * K₂) * (Real.exp (-(α₂ - (lam₂ - lam)) * t) *
                  Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s)) := by ring
            rw [hrearr]; gcongr
        _ = C_fwd2 * Real.exp (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) := by
            dsimp only [C_fwd2]; ring
    have hcomb : (1 - θ) * (-(α₁ + (lam - lam₁)) * (t - s) + ε₁ * s) +
        θ * (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) = -α' * (t - s) + ε' * s := by
      dsimp only [α', ε']
      rw [hlam_l1, hl2_lam]; ring
    have hmin := le_convex_comb_of_le (θ := θ)
      (E₁ := -(α₁ + (lam - lam₁)) * (t - s) + ε₁ * s)
      (E₂ := -(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) hθ0.le hθ1.le
    rw [hcomb] at hmin
    have hC1 : C_fwd1 ≤ K' := (le_max_left C_fwd1 C_fwd2).trans (le_max_left _ _)
    have hC2 : C_fwd2 ≤ K' := (le_max_right C_fwd1 C_fwd2).trans (le_max_left _ _)
    rcases le_total (-(α₁ + (lam - lam₁)) * (t - s) + ε₁ * s)
        (-(α₂ - (lam₂ - lam)) * (t - s) + ε₂ * s) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact hE1.trans (mul_le_mul hC1 (Real.exp_le_exp.mpr hmin) (Real.exp_nonneg _)
        (zero_le_one.trans hK'1))
    · rw [min_eq_right hle] at hmin
      exact hE2.trans (mul_le_mul hC2 (Real.exp_le_exp.mpr hmin) (Real.exp_nonneg _)
        (zero_le_one.trans hK'1))
  · intro t ht s hs hts
    have hF1 : ‖(linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₁ s)‖ ≤
        C_bwd1 * Real.exp (-(α₁ - (lam - lam₁)) * (s - t) + ε₁ * s) := by
      dsimp only [B_lam, C_bwd1]
      rw [linEvol_shift_param hA lam₁ lam ht hs, ContinuousLinearMap.smul_comp, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-(lam - lam₁) * (t - s)) *
            ‖(linEvol (fun τ ↦ A τ - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) t s).comp
              (ContinuousLinearMap.id ℝ (Euc n) - P₁ s)‖
        _ ≤ Real.exp (-(lam - lam₁) * (t - s)) * (K₁ * Real.exp (-α₁ * (s - t) + ε₁ * s)) :=
            mul_le_mul_of_nonneg_left (hbwd₁ t ht s hs hts) (Real.exp_nonneg _)
        _ = K₁ * Real.exp (-(α₁ - (lam - lam₁)) * (s - t) + ε₁ * s) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hF2 : ‖(linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₁ s)‖ ≤
        C_bwd2 * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) := by
      have hdecomp : (linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₁ s) =
          (linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s) -
            ((linEvol B_lam t 0).comp (P₁ 0)).comp
              ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)) := by
        have hcomp_id : ((linEvol B_lam t 0).comp (P₁ 0)).comp
            ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)) =
            (linEvol B_lam t s).comp (P₁ s - P₂ s) := by
          calc ((linEvol B_lam t 0).comp (P₁ 0)).comp
                ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s))
            _ = (linEvol B_lam t 0).comp
                  (((P₁ 0).comp (linEvol B_lam 0 s)).comp
                    (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)) := by
                simp only [ContinuousLinearMap.comp_assoc]
            _ = ((linEvol B_lam t 0).comp (linEvol B_lam 0 s)).comp
                  ((P₁ s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)) := by
                rw [hcomm_lam₁ 0 le_rfl s hs]; simp only [ContinuousLinearMap.comp_assoc]
            _ = (linEvol B_lam t s).comp (P₁ s - P₂ s) := by
                rw [linEvol_comp hB_lam ht le_rfl hs, ContinuousLinearMap.comp_sub,
                  ContinuousLinearMap.comp_id, hP12 s hs]
        rw [hcomp_id, ← ContinuousLinearMap.comp_sub]
        congr 1; abel
      have hP2_ts : ‖(linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖ ≤
          K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) := by
        dsimp only [B_lam]
        rw [linEvol_shift_param hA lam₂ lam ht hs, ContinuousLinearMap.smul_comp, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-(lam - lam₂) * (t - s)) *
              ‖(linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) t s).comp
                (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖
          _ ≤ Real.exp (-(lam - lam₂) * (t - s)) *
                (K₂ * Real.exp (-α₂ * (s - t) + ε₂ * s)) :=
              mul_le_mul_of_nonneg_left (hbwd₂ t ht s hs hts) (Real.exp_nonneg _)
          _ = K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hP1_t0 : ‖(linEvol B_lam t 0).comp (P₁ 0)‖ ≤
          K₁ * Real.exp (-(α₁ + (lam - lam₁)) * t) := by
        dsimp only [B_lam]
        rw [linEvol_shift_param hA lam₁ lam ht le_rfl, ContinuousLinearMap.smul_comp, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-(lam - lam₁) * (t - 0)) *
              ‖(linEvol (fun τ ↦ A τ - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) t 0).comp (P₁ 0)‖
          _ ≤ Real.exp (-(lam - lam₁) * (t - 0)) * (K₁ * Real.exp (-α₁ * (t - 0) + ε₁ * 0)) :=
              mul_le_mul_of_nonneg_left (hfwd₁ t ht 0 le_rfl ht) (Real.exp_nonneg _)
          _ = K₁ * Real.exp (-(α₁ + (lam - lam₁)) * t) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hP2_0s : ‖(linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖ ≤
          K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s) := by
        dsimp only [B_lam]
        rw [linEvol_shift_param hA lam₂ lam le_rfl hs, ContinuousLinearMap.smul_comp, norm_smul,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc Real.exp (-(lam - lam₂) * (0 - s)) *
              ‖(linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) 0 s).comp
                (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖
          _ ≤ Real.exp (-(lam - lam₂) * (0 - s)) *
                (K₂ * Real.exp (-α₂ * (s - 0) + ε₂ * s)) :=
              mul_le_mul_of_nonneg_left (hbwd₂ 0 le_rfl s hs hs) (Real.exp_nonneg _)
          _ = K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have hexp_le : Real.exp (-(α₁ + (lam - lam₁)) * t) *
          Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s) ≤
          Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : 0 ≤ (α₁ + α₂ + (lam₂ - lam₁)) * t :=
          mul_nonneg (by linarith) (mem_Ici.mp ht)
        linarith
      rw [hdecomp]
      calc ‖(linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s) -
              ((linEvol B_lam t 0).comp (P₁ 0)).comp
                ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s))‖
        _ ≤ ‖(linEvol B_lam t s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖ +
              ‖((linEvol B_lam t 0).comp (P₁ 0)).comp
                ((linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s))‖ :=
            norm_sub_le _ _
        _ ≤ K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) +
              ‖(linEvol B_lam t 0).comp (P₁ 0)‖ *
                ‖(linEvol B_lam 0 s).comp (ContinuousLinearMap.id ℝ (Euc n) - P₂ s)‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) +
              (K₁ * Real.exp (-(α₁ + (lam - lam₁)) * t)) *
                (K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s)) := by
            gcongr
        _ ≤ K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) +
              (K₁ * K₂) * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) := by
            have hrearr : (K₁ * Real.exp (-(α₁ + (lam - lam₁)) * t)) *
                (K₂ * Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s)) =
                (K₁ * K₂) * (Real.exp (-(α₁ + (lam - lam₁)) * t) *
                  Real.exp (-(α₂ + (lam₂ - lam)) * s + ε₂ * s)) := by ring
            rw [hrearr]; gcongr
        _ = C_bwd2 * Real.exp (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) := by
            dsimp only [C_bwd2]; ring
    have hcomb : (1 - θ) * (-(α₁ - (lam - lam₁)) * (s - t) + ε₁ * s) +
        θ * (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) = -α' * (s - t) + ε' * s := by
      dsimp only [α', ε']
      rw [hlam_l1, hl2_lam]; ring
    have hmin := le_convex_comb_of_le (θ := θ)
      (E₁ := -(α₁ - (lam - lam₁)) * (s - t) + ε₁ * s)
      (E₂ := -(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) hθ0.le hθ1.le
    rw [hcomb] at hmin
    have hC1 : C_bwd1 ≤ K' := (le_max_left C_bwd1 C_bwd2).trans (le_max_right _ _)
    have hC2 : C_bwd2 ≤ K' := (le_max_right C_bwd1 C_bwd2).trans (le_max_right _ _)
    rcases le_total (-(α₁ - (lam - lam₁)) * (s - t) + ε₁ * s)
        (-(α₂ + (lam₂ - lam)) * (s - t) + ε₂ * s) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact hF1.trans (mul_le_mul hC1 (Real.exp_le_exp.mpr hmin) (Real.exp_nonneg _)
        (zero_le_one.trans hK'1))
    · rw [min_eq_right hle] at hmin
      exact hF2.trans (mul_le_mul hC2 (Real.exp_le_exp.mpr hmin) (Real.exp_nonneg _)
        (zero_le_one.trans hK'1))

/-- Set of resolvent parameters `lam : ℝ` where `x' = (A(t) - lam I) x` admits a nonuniform
exponential dichotomy on `[0, +∞)` whose initial projector has rank `k.1`. -/
def dichotomyRankSet {n : ℕ} (A : ℝ → Op n) (k : Fin (n + 1)) : Set ℝ :=
  {lam : ℝ | ∃ P : ℝ → Op n,
    HasNUEDOn (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P ∧
      Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = k.1}

theorem dichotomyRankSet_def {n : ℕ} (A : ℝ → Op n) (k : Fin (n + 1)) :
    dichotomyRankSet A k = {lam : ℝ | ∃ P : ℝ → Op n,
      HasNUEDOn (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P ∧
        Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = k.1} := by rfl

@[simp, grind =] theorem mem_dichotomyRankSet_iff {n : ℕ} {A : ℝ → Op n} {k : Fin (n + 1)}
    {lam : ℝ} :
    lam ∈ dichotomyRankSet A k ↔ ∃ P : ℝ → Op n,
      HasNUEDOn (fun t ↦ A t - lam • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P ∧
        Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = k.1 := by exact Iff.rfl

theorem isOpen_dichotomyRankSet {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (k : Fin (n + 1)) :
    IsOpen (dichotomyRankSet A k) := by
  rw [Metric.isOpen_iff]
  intro lam ⟨P, hP, hrk⟩
  obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨_, _, _, _, _, hεα, _, _, _⟩ := hasNUEDOnWith_iff.mp hP'
  refine ⟨α - ε, sub_pos.mpr hεα, fun μ hμ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hμ
  exact ⟨P, hasNUEDOn_iff.mpr ⟨K, α - |μ - lam|, ε, hasNUEDOnWith_sub_smul_id hA hP' hμ⟩, hrk⟩

theorem ordConnected_dichotomyRankSet {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (k : Fin (n + 1)) :
    (dichotomyRankSet A k).OrdConnected := by
  refine ⟨fun lam₁ h₁ lam₂ h₂ lam hlam ↦ ?_⟩
  rcases eq_or_lt_of_le hlam.1 with rfl | hlt1
  · exact h₁
  rcases eq_or_lt_of_le hlam.2 with rfl | hlt2
  · exact h₂
  obtain ⟨P₁, hP₁, hrk₁⟩ := h₁
  obtain ⟨P₂, hP₂, hrk₂⟩ := h₂
  have hrange : LinearMap.range (P₁ 0).toLinearMap = LinearMap.range (P₂ 0).toLinearMap :=
    stableRange_eq_of_le_of_finrank_eq hA (hlt1.trans hlt2).le hP₁ hP₂ (hrk₁.trans hrk₂.symm)
      le_rfl
  obtain ⟨K₁, α₁, ε₁, hP₁'⟩ := hasNUEDOn_iff.mp hP₁
  obtain ⟨K₂, α₂, ε₂, hP₂'⟩ := hasNUEDOn_iff.mp hP₂
  obtain ⟨K', hP'⟩ := hasNUEDOnWith_of_mem_Ioo_of_range_eq hA ⟨hlt1, hlt2⟩ hP₁' hP₂' hrange
  exact ⟨P₁, hasNUEDOn_iff.mpr ⟨K', _, _, hP'⟩, hrk₁⟩

theorem lt_of_mem_dichotomyRankSet {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {j k : Fin (n + 1)} (hjk : j < k)
    {x y : ℝ} (hx : x ∈ dichotomyRankSet A j) (hy : y ∈ dichotomyRankSet A k) :
    x < y := by
  obtain ⟨Px, hPx, hrkx⟩ := hx
  obtain ⟨Py, hPy, hrky⟩ := hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · have := finrank_range_eq_of_hasNUEDOn_same hA hPx hPy
    exact absurd (Fin.ext (hrkx.symm.trans (this.trans hrky))) hjk.ne
  · have hle := stableRange_le_of_le hA hyx.le hPy hPx
    have hfin := Submodule.finrank_mono hle
    omega

theorem disjoint_dichotomyRankSet {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {j k : Fin (n + 1)} (hjk : j ≠ k) :
    Disjoint (dichotomyRankSet A j) (dichotomyRankSet A k) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (lt_of_mem_dichotomyRankSet hA hlt hxj hxk).false
  · exact (lt_of_mem_dichotomyRankSet hA hgt hxk hxj).false

theorem iUnion_dichotomyRankSet {n : ℕ} (A : ℝ → Op n) :
    (⋃ k : Fin (n + 1), dichotomyRankSet A k) = (nonuniformSpectrum A)ᶜ := by
  ext lam
  simp only [mem_iUnion, mem_dichotomyRankSet_iff, mem_compl_iff, mem_nonuniformSpectrum_iff,
    not_not, admitsNUED_iff, hasNUEDOn_iff]
  constructor
  · rintro ⟨_, P, ⟨K, α, ε, hP⟩, _⟩
    exact ⟨P, K, α, ε, hP⟩
  · rintro ⟨P, K, α, ε, hP⟩
    have hle : Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) ≤ n := by
      simpa only [finrank_euclideanSpace_fin] using
        Submodule.finrank_le (LinearMap.range (P 0).toLinearMap)
    exact ⟨⟨Module.finrank ℝ (LinearMap.range (P 0).toLinearMap), Nat.lt_succ_of_le hle⟩,
      P, ⟨K, α, ε, hP⟩, rfl⟩

/-- Any preconnected subset of the resolvent set `(nonuniformSpectrum A)ᶜ` meeting
`dichotomyRankSet A k` is entirely contained in `dichotomyRankSet A k`. -/
theorem subset_dichotomyRankSet_of_isPreconnected {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {S : Set ℝ}
    (hS : IsPreconnected S) (hsub : S ⊆ (nonuniformSpectrum A)ᶜ)
    {k : Fin (n + 1)} {lam₀ : ℝ} (hlam₀ : lam₀ ∈ S) (hk₀ : lam₀ ∈ dichotomyRankSet A k) :
    S ⊆ dichotomyRankSet A k := by
  let V : Set ℝ := ⋃ (j : Fin (n + 1)) (_ : j ≠ k), dichotomyRankSet A j
  have hV_open : IsOpen V :=
    isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_dichotomyRankSet hA j
  have hdisj : Disjoint (dichotomyRankSet A k) V := by
    rw [disjoint_iUnion_right]
    intro j
    rw [disjoint_iUnion_right]
    intro hjk
    exact disjoint_dichotomyRankSet hA hjk.symm
  have hunion : S ⊆ dichotomyRankSet A k ∪ V := by
    intro x hx
    have hx' : x ∈ ⋃ j : Fin (n + 1), dichotomyRankSet A j := by
      rw [iUnion_dichotomyRankSet]; exact hsub hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
    by_cases hjk : j = k
    · exact Or.inl (hjk ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjk, hj⟩⟩)
  exact hS.subset_left_of_subset_union (isOpen_dichotomyRankSet hA k) hV_open hdisj hunion
    ⟨lam₀, hlam₀, hk₀⟩

/-- Constancy of the stable subspace dimension along any preconnected subset of
`(nonuniformSpectrum A)ᶜ` (such as a connected component). -/
theorem finrank_range_eq_of_isPreconnected {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {S : Set ℝ}
    (hS : IsPreconnected S) (hsub : S ⊆ (nonuniformSpectrum A)ᶜ)
    {lam₁ lam₂ : ℝ} (h₁ : lam₁ ∈ S) (h₂ : lam₂ ∈ S) {P₁ P₂ : ℝ → Op n}
    (hP₁ : HasNUEDOn (fun t ↦ A t - lam₁ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₁)
    (hP₂ : HasNUEDOn (fun t ↦ A t - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) (Ici 0) P₂) :
    Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P₂ 0).toLinearMap) := by
  have hle : Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap) ≤ n := by
    simpa only [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (LinearMap.range (P₁ 0).toLinearMap)
  let k : Fin (n + 1) := ⟨Module.finrank ℝ (LinearMap.range (P₁ 0).toLinearMap),
    Nat.lt_succ_of_le hle⟩
  have hS_sub := subset_dichotomyRankSet_of_isPreconnected hA hS hsub h₁
    (k := k) ⟨P₁, hP₁, rfl⟩
  obtain ⟨P₂', hP₂', hrk₂'⟩ := hS_sub h₂
  exact hrk₂'.symm.trans (finrank_range_eq_of_hasNUEDOn_same hA hP₂' hP₂)

/-- An invariant projector of full rank `n` along `[0, +∞)` equals the identity operator
everywhere on `[0, +∞)`. -/
theorem eq_id_of_finrank_range_eq_dim {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {P : ℝ → Op n}
    (hP : HasNUEDOn A (Ici 0) P)
    (hrk : Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = n)
    {t : ℝ} (ht : 0 ≤ t) :
    P t = ContinuousLinearMap.id ℝ (Euc n) := by
  obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨_, hidemp, _, _, _, _, _, _, _⟩ := hasNUEDOnWith_iff.mp hP'
  have hrk_t : Module.finrank ℝ (LinearMap.range (P t).toLinearMap) =
      Module.finrank ℝ (Euc n) := by
    rw [finrank_range_eq_of_hasNUEDOn hA hP ht le_rfl, hrk, finrank_euclideanSpace_fin]
  have htop : LinearMap.range (P t).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrk_t
  ext1 v
  have hv : v ∈ LinearMap.range (P t).toLinearMap := htop ▸ Submodule.mem_top
  obtain ⟨w, hw⟩ := hv
  rw [← hw, ContinuousLinearMap.id_apply]
  have hid := congrArg (fun L : Op n ↦ L w) (hidemp t ht)
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe] using hid

/-- An invariant projector of rank `0` along `[0, +∞)` vanishes everywhere on `[0, +∞)`. -/
theorem eq_zero_of_finrank_range_eq_zero {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {P : ℝ → Op n}
    (hP : HasNUEDOn A (Ici 0) P)
    (hrk : Module.finrank ℝ (LinearMap.range (P 0).toLinearMap) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P t = 0 := by
  have hrk_t : Module.finrank ℝ (LinearMap.range (P t).toLinearMap) = 0 := by
    rw [finrank_range_eq_of_hasNUEDOn hA hP ht le_rfl, hrk]
  have hbot : LinearMap.range (P t).toLinearMap = ⊥ := Submodule.finrank_eq_zero.mp hrk_t
  ext1 v
  have hv : (P t).toLinearMap v ∈ (⊥ : Submodule ℝ (Euc n)) := hbot ▸ LinearMap.mem_range_self _ v
  exact (Submodule.mem_bot ℝ).mp hv

/-- Downward closure of `dichotomyRankSet A 0`: if `lam₁ ≤ lam₂` and `lam₂` has a zero-rank
dichotomy, so does `lam₁`. -/
theorem lowerSet_dichotomyRankSet_zero {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂)
    (h₂ : lam₂ ∈ dichotomyRankSet A 0) :
    lam₁ ∈ dichotomyRankSet A 0 := by
  obtain ⟨P, hP, hrk⟩ := h₂
  obtain ⟨K, α, ε, hP'⟩ := hasNUEDOn_iff.mp hP
  obtain ⟨hJ, _, hK, hα, hε0, hεα, _, _, hbwd⟩ := hasNUEDOnWith_iff.mp hP'
  have hB₂ : LocallyIntegrableOn (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n))
      (Ici 0) volume := locallyIntegrableOn_sub_smul_id hA lam₂
  have hP0 : ∀ t : ℝ, 0 ≤ t → P t = 0 := fun t ht ↦ eq_zero_of_finrank_range_eq_zero hB₂ hP hrk ht
  refine ⟨fun _ ↦ 0, hasNUEDOn_iff.mpr ⟨K, α + (lam₂ - lam₁), ε,
    hasNUEDOnWith_iff.mpr ⟨hJ, fun _ _ ↦ by simp only [IsIdempotentElem, mul_zero],
      hK, by linarith, hε0, by linarith,
      fun _ _ _ _ ↦ by simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero],
      fun t ht s hs _ ↦ ?_, fun t ht s hs hts ↦ ?_⟩⟩, by simp⟩
  · rw [ContinuousLinearMap.comp_zero, norm_zero]
    exact mul_nonneg (zero_le_one.trans hK) (Real.exp_nonneg _)
  · have hP2s : P s = 0 := hP0 s hs
    have hb2 := hbwd t ht s hs hts
    rw [hP2s, sub_zero] at hb2
    rw [sub_zero, linEvol_shift_param hA lam₂ lam₁ ht hs, ContinuousLinearMap.smul_comp,
      norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc Real.exp (-(lam₁ - lam₂) * (t - s)) *
          ‖(linEvol (fun τ ↦ A τ - lam₂ • ContinuousLinearMap.id ℝ (Euc n)) t s).comp
            (ContinuousLinearMap.id ℝ (Euc n))‖
      _ ≤ Real.exp (-(lam₁ - lam₂) * (t - s)) * (K * Real.exp (-α * (s - t) + ε * s)) :=
          mul_le_mul_of_nonneg_left hb2 (Real.exp_nonneg _)
      _ = K * Real.exp (-(α + (lam₂ - lam₁)) * (s - t) + ε * s) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

end ResolventAndConvexity

end Papers.arxiv_2108_06416
