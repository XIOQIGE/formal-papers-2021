module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Dozsa, Ferenc Schipp, "A
   generalization of the root function", arXiv:2108.02042, https://arxiv.org/abs/2108.02042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2108_02042.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Newton Continuation Algorithm and Logarithmic Derivative for Blaschke Products

This module formalizes Section 3 (*Inverse algorithm*) of Tamás Dózsa and Ferenc Schipp,
*A generalization of the root function* (`arXiv:2108.02042`, lines 368–496).

## Main declarations

- `Papers.arxiv_2108_02042.deriv_blaschkeProd_eq_mul_sum`: the logarithmic derivative identity
  $\mathrm{B}'(z) = \mathrm{B}(z) \bigl(\sum_{a \in A} (z - a)^{-1} + \sum_{a \in A}
  \overline{a} / (1 - \overline{a} z)\bigr)$ away from zeros and poles.
- `Papers.arxiv_2108_02042.theorem_three_newton_continuation`: uniform local contraction,
  self-mapping, unique unit-disc solution, and quadratic convergence of the Newton step
  $g_w(z) = z - (\mathrm{B}(z) - w) / \mathrm{B}'(z)$ along compact curves $\Gamma \subset
  \overline{\mathbb{D}}$ disjoint from the critical values of $\mathrm{B}$.
- `Papers.arxiv_2108_02042.exists_finite_newton_chain_along_curve`: finite step-by-step Newton
  continuation along any continuous curve $\gamma : [0, 1] \to \Gamma$.
- `Papers.arxiv_2108_02042.blaschkeNewtonStepPaperTypo_counterexample`,
  `Papers.arxiv_2108_02042.preimagePolyPaperTypo_counterexample`: explicit counterexamples to
  the two typographical errors in Section 3 of the source manuscript.
- `Papers.arxiv_2108_02042.theorem_three_sampleBlaschkeZeros_witness`: concrete intended-domain
  instantiation of Theorem 3 on `sampleBlaschkeZeros` and `nestedCircle (4 / 5)`.
-/

public section

namespace Papers.arxiv_2108_02042

open Complex Filter Metric Real Set
open scoped ComplexConjugate NNReal Topology

/-! ### Logarithmic derivative of a finite Blaschke product -/

section LogarithmicDerivative

/-- Complex derivative of a single Blaschke factor $B_a(z) = (z - a) / (1 - \overline{a} z)$ away
from its pole $\overline{a} z = 1$. -/
theorem hasDerivAt_blaschkeFn (a z : ℂ) (hden : starRingEnd ℂ a * z ≠ 1) :
    HasDerivAt (blaschkeFn a)
      ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have hden' : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm hden)
  have hnum : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-starRingEnd ℂ a) z := by
    simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
  have hfn : blaschkeFn a = (fun w ↦ w - a) / (fun w ↦ 1 - starRingEnd ℂ a * w) :=
    funext (blaschkeFn_def a)
  rw [hfn]
  convert hnum.div hsub hden' using 1
  ring

/-- Logarithmic derivative of a single Blaschke factor away from its zero and pole. -/
theorem deriv_blaschkeFn_eq_mul (a z : ℂ) (hza : z ≠ a) (hden : starRingEnd ℂ a * z ≠ 1) :
    deriv (blaschkeFn a) z =
      blaschkeFn a z * ((z - a)⁻¹ + starRingEnd ℂ a / (1 - starRingEnd ℂ a * z)) := by
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hden' : 1 - starRingEnd ℂ a * z ≠ 0 := sub_ne_zero.mpr (Ne.symm hden)
  rw [(hasDerivAt_blaschkeFn a z hden).deriv, blaschkeFn_def]
  field_simp [hza', hden']
  ring

/-- Logarithmic derivative formula for a finite Blaschke product away from its zeros and poles:
$\mathrm{B}'(z) = \mathrm{B}(z) \bigl(\sum_{a \in A} (z - a)^{-1} +
\sum_{a \in A} \overline{a} / (1 - \overline{a} z)\bigr)$. -/
theorem deriv_blaschkeProd_eq_mul_sum (u : Circle) (A : Multiset ℂ) (z : ℂ)
    (hz : z ∉ A) (hden : ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1) :
    deriv (blaschkeProd u A) z =
      blaschkeProd u A z *
        ((A.map fun a ↦ (z - a)⁻¹).sum +
          (A.map fun a ↦ starRingEnd ℂ a / (1 - starRingEnd ℂ a * z)).sum) := by
  induction A using Multiset.induction_on with
  | empty =>
    have hconst : blaschkeProd u 0 = fun _ : ℂ ↦ (u : ℂ) := funext (blaschkeProd_zero u)
    rw [hconst]
    simp
  | cons a s ih =>
    have hza : z ≠ a := fun h ↦ hz (h ▸ Multiset.mem_cons_self a s)
    have hzs : z ∉ s := fun h ↦ hz (Multiset.mem_cons_of_mem h)
    have haden : starRingEnd ℂ a * z ≠ 1 := hden a (Multiset.mem_cons_self a s)
    have hsden : ∀ b ∈ s, starRingEnd ℂ b * z ≠ 1 :=
      fun b hb ↦ hden b (Multiset.mem_cons_of_mem hb)
    have hf_diff : DifferentiableAt ℂ (blaschkeFn a) z :=
      (hasDerivAt_blaschkeFn a z haden).differentiableAt
    have hs_diff : DifferentiableAt ℂ (blaschkeProd u s) z := by
      have h_eq : blaschkeProd u s = Complex.blaschkeProduct u s :=
        funext (blaschkeProd_eq_blaschkeProduct u s)
      rw [h_eq]
      exact (Complex.analyticOnNhd_blaschkeProduct u s z hsden).differentiableAt
    have hprod : blaschkeProd u (a ::ₘ s) = fun w ↦ blaschkeFn a w * blaschkeProd u s w :=
      funext (blaschkeProd_cons u a s)
    rw [hprod, (hf_diff.hasDerivAt.fun_mul hs_diff.hasDerivAt).deriv,
      deriv_blaschkeFn_eq_mul a z hza haden, ih hzs hsden]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring

end LogarithmicDerivative

/-! ### Second-order Taylor bound and derivatives of the Newton iteration map -/

section SecondOrderAndNewtonDerivatives

private lemma exists_unit_mul_re_eq_norm (w : ℂ) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ (u₀ * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · subst hw
    exact ⟨1, by simp, by simp⟩
  · refine ⟨starRingEnd ℂ w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
    · have hnorm_ne : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hw
      have hmul : (starRingEnd ℂ w / (‖w‖ : ℂ)) * w = ((‖w‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hnorm_ne)]
      rw [hmul, Complex.ofReal_re]

/-- Second-order Taylor remainder estimate on a convex subset of $\mathbb{C}$: if $\lVert f''(\zeta)
\rVert \le M$ on convex $s$, then $\lVert f(y) - f(x) - f'(x)(y - x) \rVert \le (M / 2)
\lVert y - x \rVert^2$ for all $x, y \in s$. -/
private lemma norm_sub_sub_mul_le_of_norm_second_deriv_le {s : Set ℂ} (hs : Convex ℝ s)
    {f f' f'' : ℂ → ℂ} {M : ℝ} (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ s, HasDerivAt f' (f'' x) x) (hM : ∀ x ∈ s, ‖f'' x‖ ≤ M)
    {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - f' x * (y - x)‖ ≤ (M / 2) * ‖y - x‖ ^ 2 := by
  set d : ℂ := y - x
  set γ : ℝ → ℂ := fun t ↦ x + (t : ℂ) * d
  set φ : ℝ → ℂ := fun t ↦ f (γ t) - f x - (t : ℂ) * d * f' x
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := by
    intro t ht
    have hcomb : (1 - t) • x + t • y ∈ s := hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • x + t • y = γ t := by
      simp only [γ, d, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rwa [heq] at hcomb
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * d) d t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d
    simpa [γ] using h1.const_add x
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ ((f' (γ t) - f' x) * d) t := by
    intro t ht
    have hfγ : HasDerivAt (fun s : ℝ ↦ f (γ s)) (f' (γ t) * d) t :=
      HasDerivAt.comp t (hf (γ t) (hγ_mem t ht)) (hγ_deriv t)
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * d * f' x) (d * f' x) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).mul_const (f' x)
    convert (hfγ.sub_const (f x)).sub hlin using 1
    ring
  have hf'_lip : ∀ t ∈ Icc (0 : ℝ) 1, ‖f' (γ t) - f' x‖ ≤ M * t * ‖d‖ := by
    intro t ht
    have hdiff : ∀ z ∈ s, DifferentiableAt ℂ f' z := fun z hz ↦ (hf' z hz).differentiableAt
    have hbound : ∀ z ∈ s, ‖deriv f' z‖ ≤ M := fun z hz ↦ by
      rw [(hf' z hz).deriv]
      exact hM z hz
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound hs hx (hγ_mem t ht)
    have hsub : γ t - x = (t : ℂ) * d := by simp [γ]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hmv
    linarith [mul_assoc M t ‖d‖]
  obtain ⟨u₀, hu₀_norm, hu₀_re⟩ := exists_unit_mul_re_eq_norm (φ 1)
  set θ : ℝ → ℝ := fun t ↦ (u₀ * φ t).re - (M / 2) * ‖d‖ ^ 2 * t ^ 2
  set θ' : ℝ → ℝ := fun t ↦ (u₀ * ((f' (γ t) - f' x) * d)).re - M * ‖d‖ ^ 2 * t
  have hθ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt θ (θ' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (u₀ * φ s).re) (u₀ * ((f' (γ t) - f' x) * d)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hφ_deriv t ht).const_mul u₀)
    have h2 : HasDerivAt (fun s : ℝ ↦ (M / 2) * ‖d‖ ^ 2 * s ^ 2) (M * ‖d‖ ^ 2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((M / 2) * ‖d‖ ^ 2)) using 1
      ring
    exact h1.sub h2
  have hθ_cont : ContinuousOn θ (Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hθ_deriv t ht).continuousAt.continuousWithinAt
  have hθ_anti : AntitoneOn θ (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hθ_cont
      (fun t ht ↦ (hθ_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        have hre : (u₀ * ((f' (γ t) - f' x) * d)).re ≤ M * ‖d‖ ^ 2 * t := by
          calc (u₀ * ((f' (γ t) - f' x) * d)).re
              ≤ ‖u₀ * ((f' (γ t) - f' x) * d)‖ := Complex.re_le_norm _
            _ = ‖u₀‖ * (‖f' (γ t) - f' x‖ * ‖d‖) := by rw [norm_mul, norm_mul]
            _ = ‖f' (γ t) - f' x‖ * ‖d‖ := by rw [hu₀_norm, one_mul]
            _ ≤ (M * t * ‖d‖) * ‖d‖ :=
                mul_le_mul_of_nonneg_right (hf'_lip t ht_mem) (norm_nonneg d)
            _ = M * ‖d‖ ^ 2 * t := by ring
        dsimp only [θ']
        linarith)
  have h01 : θ 1 ≤ θ 0 := hθ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hθ0 : θ 0 = 0 := by simp [θ, φ, γ]
  have hφ1 : φ 1 = f y - f x - f' x * (y - x) := by
    simp only [φ, γ, d, Complex.ofReal_one, one_mul, add_sub_cancel]
    ring
  have hθ1 : θ 1 = ‖f y - f x - f' x * (y - x)‖ - (M / 2) * ‖y - x‖ ^ 2 := by
    dsimp only [θ]
    rw [hu₀_re, hφ1]
    simp [d]
  linarith

/-- First complex derivative formula $g_w'(z) = (\mathrm{B}(z) - w) \mathrm{B}''(z) /
\mathrm{B}'(z)^2$ for `blaschkeNewtonStep u A w` on the regular open locus. -/
private lemma hasDerivAt_blaschkeNewtonStep (u : Circle) {A : Multiset ℂ} (w : ℂ)
    {U : Set ℂ} (hU_open : IsOpen U)
    (hB_an : AnalyticOnNhd ℂ (blaschkeProd u A) U)
    {z : ℂ} (hzU : z ∈ U) (hz_deriv : deriv (blaschkeProd u A) z ≠ 0) :
    HasDerivAt (blaschkeNewtonStep u A w)
      (((blaschkeProd u A z - w) * deriv (deriv (blaschkeProd u A)) z) /
        deriv (blaschkeProd u A) z ^ 2) z := by
  set B := blaschkeProd u A
  set B' := deriv B
  set B'' := deriv B'
  have hB_diff : HasDerivAt B (B' z) z := (hB_an z hzU).differentiableAt.hasDerivAt
  have hB'_diff : HasDerivAt B' (B'' z) z :=
    ((hB_an.deriv_of_isOpen hU_open) z hzU).differentiableAt.hasDerivAt
  have hquot : HasDerivAt ((fun ζ ↦ B ζ - w) / B')
      ((B' z * B' z - (B z - w) * B'' z) / B' z ^ 2) z :=
    (hB_diff.sub_const w).div hB'_diff hz_deriv
  have hg_eq : blaschkeNewtonStep u A w = id - ((fun ζ ↦ B ζ - w) / B') :=
    funext (blaschkeNewtonStep_def u A w)
  rw [hg_eq]
  convert (hasDerivAt_id z).sub hquot using 1
  field_simp [hz_deriv]
  ring

/-- Second complex derivative formula $g_w''(z) = \mathrm{B}''(z) / \mathrm{B}'(z) +
(\mathrm{B}(z) - w) \mathrm{B}'''(z) / \mathrm{B}'(z)^2 - 2(\mathrm{B}(z) - w)\mathrm{B}''(z)^2 /
\mathrm{B}'(z)^3$ on the regular open locus. -/
private lemma hasDerivAt_deriv_blaschkeNewtonStep (u : Circle) {A : Multiset ℂ} (w : ℂ)
    {U : Set ℂ} (hU_open : IsOpen U)
    (hB_an : AnalyticOnNhd ℂ (blaschkeProd u A) U)
    {z : ℂ} (hzU : z ∈ U) (hz_deriv : deriv (blaschkeProd u A) z ≠ 0) :
    HasDerivAt (deriv (blaschkeNewtonStep u A w))
      (deriv (deriv (blaschkeProd u A)) z / deriv (blaschkeProd u A) z +
        ((blaschkeProd u A z - w) * deriv (deriv (deriv (blaschkeProd u A))) z) /
          deriv (blaschkeProd u A) z ^ 2 -
        2 * ((blaschkeProd u A z - w) * deriv (deriv (blaschkeProd u A)) z ^ 2) /
          deriv (blaschkeProd u A) z ^ 3) z := by
  set B := blaschkeProd u A
  set B' := deriv B
  set B'' := deriv B'
  set B''' := deriv B''
  have hB'_an : AnalyticOnNhd ℂ B' U := hB_an.deriv_of_isOpen hU_open
  have hB''_an : AnalyticOnNhd ℂ B'' U := hB'_an.deriv_of_isOpen hU_open
  have hB'''_an : AnalyticOnNhd ℂ B''' U := hB''_an.deriv_of_isOpen hU_open
  have hB_diff : HasDerivAt B (B' z) z := (hB_an z hzU).differentiableAt.hasDerivAt
  have hB'_diff : HasDerivAt B' (B'' z) z := (hB'_an z hzU).differentiableAt.hasDerivAt
  have hB''_diff : HasDerivAt B'' (B''' z) z := (hB''_an z hzU).differentiableAt.hasDerivAt
  set V : Set ℂ := U ∩ {ζ : ℂ | B' ζ ≠ 0}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro ζ hζ
    exact Filter.inter_mem (hU_open.mem_nhds hζ.1)
      ((hB'_an ζ hζ.1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hζ.2))
  have hzV : z ∈ V := ⟨hzU, hz_deriv⟩
  have hev : deriv (blaschkeNewtonStep u A w) =ᶠ[𝓝 z]
      (fun ζ ↦ (B ζ - w) * B'' ζ) / (fun ζ ↦ B' ζ ^ 2) := by
    filter_upwards [hV_open.mem_nhds hzV] with ζ hζ
    exact (hasDerivAt_blaschkeNewtonStep u w hU_open hB_an hζ.1 hζ.2).deriv
  have hnum : HasDerivAt (fun ζ ↦ (B ζ - w) * B'' ζ)
      (B' z * B'' z + (B z - w) * B''' z) z :=
    (hB_diff.sub_const w).mul hB''_diff
  have hden : HasDerivAt (fun ζ ↦ B' ζ ^ 2) (2 * B' z ^ (2 - 1) * B'' z) z :=
    hB'_diff.pow 2
  have hden_ne : B' z ^ 2 ≠ 0 := pow_ne_zero 2 hz_deriv
  rw [Filter.EventuallyEq.hasDerivAt_iff hev]
  convert hnum.div hden hden_ne using 1
  field_simp [hz_deriv]
  ring

end SecondOrderAndNewtonDerivatives

/-! ### Uniform local Newton contraction and continuation (Theorem 3) -/

section TheoremThree

private lemma exists_radius_gt_one_closedBall_subset_poleFree {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    ∃ R : ℝ, 1 < R ∧ closedBall (0 : ℂ) R ⊆ {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1} := by
  by_cases hA0 : A = 0
  · subst hA0
    exact ⟨2, by norm_num, by simp⟩
  · have hfin_ne : A.toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA0
      exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
    set μ : ℝ := A.toFinset.sup' hfin_ne norm
    have hμ_nonneg : 0 ≤ μ := by
      obtain ⟨a, ha⟩ := hfin_ne
      exact le_trans (norm_nonneg a) (Finset.le_sup' norm ha)
    have hμ_lt : μ < 1 := by
      rw [Finset.sup'_lt_iff]
      intro a ha
      exact hA a (Multiset.mem_toFinset.mp ha)
    refine ⟨1 + (1 - μ) / 2, by linarith, ?_⟩
    intro z hz a ha hmul
    have ha_le : ‖a‖ ≤ μ := Finset.le_sup' norm (Multiset.mem_toFinset.mpr ha)
    have hz_le : ‖z‖ ≤ 1 + (1 - μ) / 2 := mem_closedBall_zero_iff.mp hz
    have hnorm1 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [hmul, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm1
    have hprod_le : ‖a‖ * ‖z‖ ≤ μ * (1 + (1 - μ) / 2) :=
      mul_le_mul ha_le hz_le (norm_nonneg z) hμ_nonneg
    nlinarith

/-- **Theorem 3 (Newton continuation along non-critical curves).**
Let $\mathrm{B}$ be a nonconstant finite Blaschke product with unit-disc zeros and let
$\Gamma \subset \overline{\mathbb{D}}$ be compact and disjoint from the critical values of
$\mathrm{B}$. There exist uniform radii $r_0, r_1 > 0$ and a constant $M_1 \ge 0$ such that for
every initial solution $\mathrm{B}(z_0) = w_0 \in \Gamma$ with $|z_0| \le 1$ and every
$w \in \overline{B}(w_0, r_1) \cap \Gamma$, the Newton map $g_w$ maps $\overline{B}(z_0, r_0)$
into itself as a $(1/2)$-contraction whose unique fixed point $z \in \overline{B}(z_0, r_0)$ lies in
$\overline{\mathbb{D}}$, solves $\mathrm{B}(z) = w$, and attracts $z_0$ quadratically. -/
theorem theorem_three_newton_continuation (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {Γ : Set ℂ}
    (hΓ_compact : IsCompact Γ) (hΓ_sub : Γ ⊆ closedBall (0 : ℂ) 1)
    (hΓ_disj : Disjoint Γ (criticalValues u A)) :
    ∃ r₀ > 0, ∃ r₁ > 0, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ {z₀ w₀ w : ℂ}, z₀ ∈ closedBall (0 : ℂ) 1 → blaschkeProd u A z₀ = w₀ →
        w₀ ∈ Γ → w ∈ closedBall w₀ r₁ ∩ Γ →
        (∃ hmaps : MapsTo (blaschkeNewtonStep u A w) (closedBall z₀ r₀) (closedBall z₀ r₀),
          ContractingWith (1 / 2 : ℝ≥0)
            (hmaps.restrict (blaschkeNewtonStep u A w) (closedBall z₀ r₀) (closedBall z₀ r₀)) ∧
          (∃! z ∈ closedBall z₀ r₀, z ∈ closedBall (0 : ℂ) 1 ∧ blaschkeProd u A z = w) ∧
          ∀ z ∈ closedBall z₀ r₀, z ∈ closedBall (0 : ℂ) 1 → blaschkeProd u A z = w →
            (∀ j : ℕ, (blaschkeNewtonStep u A w)^[j] z₀ ∈ closedBall z₀ r₀) ∧
            Tendsto (fun j ↦ (blaschkeNewtonStep u A w)^[j] z₀) atTop (𝓝 z) ∧
            ∀ j : ℕ, ‖(blaschkeNewtonStep u A w)^[j + 1] z₀ - z‖ ≤
              (M₁ / 2) * ‖(blaschkeNewtonStep u A w)^[j] z₀ - z‖ ^ 2) := by
  by_cases h_exist : ∃ z₀ ∈ closedBall (0 : ℂ) 1, blaschkeProd u A z₀ ∈ Γ
  · obtain ⟨z_sample, hz_sample_ball, hw_sample_Γ⟩ := h_exist
    obtain ⟨R, hR_gt_one, hR_sub⟩ := exists_radius_gt_one_closedBall_subset_poleFree hA
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
    set U₀ : Set ℂ := {z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1}
    have hU₀_open : IsOpen U₀ := Complex.isOpen_setOf_conj_mul_ne_one A
    set B := blaschkeProd u A
    set B' := deriv B
    set B'' := deriv B'
    set B''' := deriv B''
    have hB_an : AnalyticOnNhd ℂ B U₀ := by
      have h_eq : B = Complex.blaschkeProduct u A := funext (blaschkeProd_eq_blaschkeProduct u A)
      rw [h_eq]
      exact Complex.analyticOnNhd_blaschkeProduct u A
    have hB'_an : AnalyticOnNhd ℂ B' U₀ := hB_an.deriv_of_isOpen hU₀_open
    have hB''_an : AnalyticOnNhd ℂ B'' U₀ := hB'_an.deriv_of_isOpen hU₀_open
    have hB'''_an : AnalyticOnNhd ℂ B''' U₀ := hB''_an.deriv_of_isOpen hU₀_open
    have hDR_compact : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have hDR_ne : (closedBall (0 : ℂ) R).Nonempty := ⟨0, mem_closedBall_self hR_pos.le⟩
    have hB''_cont : ContinuousOn (fun z ↦ ‖B'' z‖) (closedBall (0 : ℂ) R) :=
      fun z hz ↦ (hB''_an z (hR_sub hz)).continuousAt.norm.continuousWithinAt
    obtain ⟨z_M, _, hM_max⟩ := hDR_compact.exists_isMaxOn hDR_ne hB''_cont
    set M : ℝ := max 1 ‖B'' z_M‖
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hM_bound : ∀ z ∈ closedBall (0 : ℂ) R, ‖B'' z‖ ≤ M :=
      fun z hz ↦ le_trans (hM_max hz) (le_max_right 1 _)
    set CritR : Set ℂ := {z ∈ closedBall (0 : ℂ) R | B' z = 0}
    have hCritR_compact : IsCompact CritR := by
      have hB'_cont : ContinuousOn B' (closedBall (0 : ℂ) R) :=
        fun z hz ↦ (hB'_an z (hR_sub hz)).continuousAt.continuousWithinAt
      have hclosed : IsClosed CritR :=
        hB'_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
      exact hDR_compact.of_isClosed_subset hclosed (fun _ hz ↦ hz.1)
    have hCritR_sub_crit : CritR ⊆ criticalPoints u A :=
      fun z hz ↦ ⟨hR_sub hz.1, hz.2⟩
    have hρ_exists : ∃ ρ₁ > 0, ∀ z₀ ∈ closedBall (0 : ℂ) 1, B z₀ ∈ Γ →
        closedBall z₀ ρ₁ ⊆ closedBall (0 : ℂ) R ∧
        ∀ z ∈ closedBall z₀ ρ₁, ∀ b ∈ CritR, ρ₁ ≤ dist z b := by
      by_cases hCritR_ne : CritR.Nonempty
      · have hKR_compact : IsCompact (B '' CritR) :=
          hCritR_compact.image_of_continuousOn
            (fun z hz ↦ (hB_an z (hR_sub hz.1)).continuousAt.continuousWithinAt)
        have hΓ_ne : Γ.Nonempty := ⟨B z_sample, hw_sample_Γ⟩
        have hKR_img_ne : (B '' CritR).Nonempty := hCritR_ne.image B
        have hprod_compact : IsCompact (Γ ×ˢ (B '' CritR)) := hΓ_compact.prod hKR_compact
        have hprod_ne : (Γ ×ˢ (B '' CritR)).Nonempty := hΓ_ne.prod hKR_img_ne
        have hdist_cont : ContinuousOn (fun p : ℂ × ℂ ↦ dist p.1 p.2) (Γ ×ˢ (B '' CritR)) :=
          (continuous_fst.dist continuous_snd).continuousOn
        obtain ⟨p_min, hp_min_mem, hd_min⟩ := hprod_compact.exists_isMinOn hprod_ne hdist_cont
        set d : ℝ := dist p_min.1 p_min.2
        have hd_pos : 0 < d := by
          rw [dist_pos]
          intro heq
          obtain ⟨b, hb, hBb⟩ := hp_min_mem.2
          have hmem_critVal : p_min.1 ∈ criticalValues u A :=
            ⟨b, hCritR_sub_crit hb, hBb.trans heq.symm⟩
          exact Set.disjoint_left.mp hΓ_disj hp_min_mem.1 hmem_critVal
        set ρ₀ : ℝ := min (R - 1) (Real.sqrt (d / M))
        have hρ₀_pos : 0 < ρ₀ :=
          lt_min (sub_pos.mpr hR_gt_one) (Real.sqrt_pos.mpr (div_pos hd_pos hM_pos))
        refine ⟨ρ₀ / 2, half_pos hρ₀_pos, ?_⟩
        intro z₀ hz₀_ball hw₀_Γ
        have hz₀_R : z₀ ∈ closedBall (0 : ℂ) R :=
          closedBall_subset_closedBall hR_gt_one.le hz₀_ball
        constructor
        · intro z hz
          rw [mem_closedBall_zero_iff]
          rw [mem_closedBall, dist_eq_norm] at hz
          rw [mem_closedBall_zero_iff] at hz₀_ball
          have hρ_le : ρ₀ / 2 ≤ R - 1 := by linarith [min_le_left (R - 1) (Real.sqrt (d / M))]
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ρ₀ / 2 + 1 := add_le_add hz hz₀_ball
            _ ≤ R := by linarith
        · intro z hz b hb
          have hd_le : d ≤ dist (B b) (B z₀) := by
            rw [dist_comm]
            exact hd_min (a := (B z₀, B b)) ⟨hw₀_Γ, ⟨b, hb, rfl⟩⟩
          have htaylor := norm_sub_sub_mul_le_of_norm_second_deriv_le (convex_closedBall (0 : ℂ) R)
            (fun ζ hζ ↦ (hB_an ζ (hR_sub hζ)).differentiableAt.hasDerivAt)
            (fun ζ hζ ↦ (hB'_an ζ (hR_sub hζ)).differentiableAt.hasDerivAt)
            hM_bound hb.1 hz₀_R
          have hb' : deriv B b = 0 := hb.2
          rw [hb', zero_mul, sub_zero, ← dist_eq_norm, dist_comm] at htaylor
          have hd_le_M : d ≤ M * ‖z₀ - b‖ ^ 2 := by
            have hhalf : (M / 2) * ‖z₀ - b‖ ^ 2 ≤ M * ‖z₀ - b‖ ^ 2 := by
              nlinarith [sq_nonneg ‖z₀ - b‖]
            linarith
          have hdiv_le : d / M ≤ ‖z₀ - b‖ ^ 2 :=
            (div_le_iff₀ hM_pos).mpr (by linarith [mul_comm M (‖z₀ - b‖ ^ 2)])
          have hsqrt_le : Real.sqrt (d / M) ≤ ‖z₀ - b‖ := by
            calc Real.sqrt (d / M) ≤ Real.sqrt (‖z₀ - b‖ ^ 2) := Real.sqrt_le_sqrt hdiv_le
              _ = ‖z₀ - b‖ := Real.sqrt_sq (norm_nonneg _)
          have hρ₀_le_dist : ρ₀ ≤ dist b z₀ := by
            rw [dist_comm, dist_eq_norm]
            exact le_trans (min_le_right (R - 1) _) hsqrt_le
          rw [mem_closedBall] at hz
          have htri : dist b z₀ ≤ dist b z + dist z z₀ := dist_triangle b z z₀
          rw [dist_comm b z] at htri
          linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hCritR_ne
        refine ⟨(R - 1) / 2, half_pos (sub_pos.mpr hR_gt_one), ?_⟩
        intro z₀ hz₀_ball _
        constructor
        · intro z hz
          rw [mem_closedBall_zero_iff]
          rw [mem_closedBall, dist_eq_norm] at hz
          rw [mem_closedBall_zero_iff] at hz₀_ball
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ (R - 1) / 2 + 1 := add_le_add hz hz₀_ball
            _ ≤ R := by linarith
        · intro z _ b hb
          rw [hCritR_ne] at hb
          exact False.elim hb
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_prop⟩ := hρ_exists
    set H : Set ℂ := {z ∈ closedBall (0 : ℂ) R | ∀ b ∈ CritR, ρ₁ ≤ dist z b}
    have hH_compact : IsCompact H := by
      have hH_eq : H = closedBall (0 : ℂ) R ∩ ⋂ b ∈ CritR, {z : ℂ | ρ₁ ≤ dist z b} := by
        ext z
        simp [H]
      rw [hH_eq]
      refine hDR_compact.inter_right (isClosed_biInter fun b _ ↦ ?_)
      exact isClosed_le continuous_const (continuous_id.dist continuous_const)
    have hball_sub_H : ∀ {z₀ : ℂ}, z₀ ∈ closedBall (0 : ℂ) 1 → B z₀ ∈ Γ →
        closedBall z₀ ρ₁ ⊆ H := by
      intro z₀ hz₀_ball hw₀_Γ z hz
      obtain ⟨hsubR, hdist⟩ := hρ₁_prop z₀ hz₀_ball hw₀_Γ
      exact ⟨hsubR hz, hdist z hz⟩
    have hH_ne : H.Nonempty :=
      ⟨z_sample, hball_sub_H hz_sample_ball hw_sample_Γ (mem_closedBall_self hρ₁_pos.le)⟩
    have hH_deriv_ne : ∀ z ∈ H, B' z ≠ 0 := by
      intro z hz hBz
      have hzCrit : z ∈ CritR := ⟨hz.1, hBz⟩
      have hle := hz.2 z hzCrit
      rw [dist_self] at hle
      linarith
    have hB'_cont_H : ContinuousOn (fun z ↦ ‖B' z‖) H :=
      fun z hz ↦ (hB'_an z (hR_sub hz.1)).continuousAt.norm.continuousWithinAt
    obtain ⟨z_m, hz_m_H, hm_min⟩ := hH_compact.exists_isMinOn hH_ne hB'_cont_H
    set m : ℝ := ‖B' z_m‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hH_deriv_ne z_m hz_m_H)
    have hm_bound : ∀ z ∈ H, m ≤ ‖B' z‖ := fun z hz ↦ hm_min hz
    have hB_cont_H : ContinuousOn (fun z ↦ ‖B z‖) H :=
      fun z hz ↦ (hB_an z (hR_sub hz.1)).continuousAt.norm.continuousWithinAt
    obtain ⟨z_MB, _, hMB_max⟩ := hH_compact.exists_isMaxOn hH_ne hB_cont_H
    set M_B : ℝ := max 0 ‖B z_MB‖
    have hMB_nonneg : 0 ≤ M_B := le_max_left 0 _
    have hMB_bound : ∀ z ∈ H, ‖B z‖ ≤ M_B := fun z hz ↦ le_trans (hMB_max hz) (le_max_right 0 _)
    have hB'''_cont_H : ContinuousOn (fun z ↦ ‖B''' z‖) H :=
      fun z hz ↦ (hB'''_an z (hR_sub hz.1)).continuousAt.norm.continuousWithinAt
    obtain ⟨z_M3, _, hM3_max⟩ := hH_compact.exists_isMaxOn hH_ne hB'''_cont_H
    set M_3 : ℝ := max 0 ‖B''' z_M3‖
    have hM3_nonneg : 0 ≤ M_3 := le_max_left 0 _
    have hM3_bound : ∀ z ∈ H, ‖B''' z‖ ≤ M_3 := fun z hz ↦ le_trans (hM3_max hz) (le_max_right 0 _)
    set M₁ : ℝ := max 1 (M / m + ((M_B + 1) * M_3) / m ^ 2 + 2 * ((M_B + 1) * M ^ 2) / m ^ 3)
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    set r₀ : ℝ := min ρ₁ (1 / (4 * M₁))
    have hr₀_pos : 0 < r₀ := lt_min hρ₁_pos (one_div_pos.mpr (by positivity))
    set r₁ : ℝ := min (m ^ 2 / (4 * M)) (m * r₀ / 2)
    have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
    refine ⟨r₀, hr₀_pos, r₁, hr₁_pos, M₁, hM₁_pos.le, ?_⟩
    intro z₀ w₀ w hz₀_ball hw₀_eq hw₀_Γ hw_mem
    have hz₀_H : z₀ ∈ H := hball_sub_H hz₀_ball (hw₀_eq ▸ hw₀_Γ) (mem_closedBall_self hρ₁_pos.le)
    have hball_r₀_sub_H : closedBall z₀ r₀ ⊆ H :=
      (closedBall_subset_closedBall (min_le_left ρ₁ _)).trans
        (hball_sub_H hz₀_ball (hw₀_eq ▸ hw₀_Γ))
    have hw_norm_le_one : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hΓ_sub hw_mem.2)
    have hw_dist_r₁ : ‖w - w₀‖ ≤ r₁ := by
      rw [← dist_eq_norm]
      exact hw_mem.1
    set g := blaschkeNewtonStep u A w
    have hg_deriv : ∀ z ∈ H, HasDerivAt g (((B z - w) * B'' z) / B' z ^ 2) z :=
      fun z hz ↦ hasDerivAt_blaschkeNewtonStep u w hU₀_open hB_an (hR_sub hz.1) (hH_deriv_ne z hz)
    have hg_second : ∀ z ∈ H, HasDerivAt (deriv g)
        (B'' z / B' z + ((B z - w) * B''' z) / B' z ^ 2 -
          2 * ((B z - w) * B'' z ^ 2) / B' z ^ 3) z :=
      fun z hz ↦
        hasDerivAt_deriv_blaschkeNewtonStep u w hU₀_open hB_an (hR_sub hz.1) (hH_deriv_ne z hz)
    have hg''_bound : ∀ z ∈ H, ‖deriv (deriv g) z‖ ≤ M₁ := by
      intro z hz
      rw [(hg_second z hz).deriv]
      have hBw : ‖B z - w‖ ≤ M_B + 1 := by
        calc ‖B z - w‖ ≤ ‖B z‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ M_B + 1 := add_le_add (hMB_bound z hz) hw_norm_le_one
      have hB'_ge : m ≤ ‖B' z‖ := hm_bound z hz
      have hB''_le : ‖B'' z‖ ≤ M := hM_bound z hz.1
      have hB'''_le : ‖B''' z‖ ≤ M_3 := hM3_bound z hz
      have ht1 : ‖B'' z / B' z‖ ≤ M / m := by
        rw [norm_div]
        exact div_le_div₀ hM_pos.le hB''_le hm_pos hB'_ge
      have ht2 : ‖((B z - w) * B''' z) / B' z ^ 2‖ ≤ ((M_B + 1) * M_3) / m ^ 2 := by
        rw [norm_div, norm_mul, norm_pow]
        exact div_le_div₀ (by positivity)
          (mul_le_mul hBw hB'''_le (norm_nonneg _) (by positivity))
          (by positivity) (pow_le_pow_left₀ hm_pos.le hB'_ge 2)
      have ht3 : ‖2 * ((B z - w) * B'' z ^ 2) / B' z ^ 3‖ ≤ 2 * ((M_B + 1) * M ^ 2) / m ^ 3 := by
        rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
        have hnum : 2 * (‖B z - w‖ * ‖B'' z‖ ^ 2) ≤ 2 * ((M_B + 1) * M ^ 2) := by
          gcongr
        exact div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ hm_pos.le hB'_ge 3)
      have htri1 := norm_sub_le (B'' z / B' z + ((B z - w) * B''' z) / B' z ^ 2)
        (2 * ((B z - w) * B'' z ^ 2) / B' z ^ 3)
      have htri2 := norm_add_le (B'' z / B' z) (((B z - w) * B''' z) / B' z ^ 2)
      exact le_trans (by linarith) (le_max_right 1 _)
    have hg'_bound : ∀ z ∈ closedBall z₀ r₀, ‖deriv g z‖ ≤ 1 / 2 := by
      intro z hz
      have hdiff_g' : ∀ ζ ∈ closedBall z₀ r₀, DifferentiableAt ℂ (deriv g) ζ :=
        fun ζ hζ ↦ (hg_second ζ (hball_r₀_sub_H hζ)).differentiableAt
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_g'
        (fun ζ hζ ↦ hg''_bound ζ (hball_r₀_sub_H hζ)) (convex_closedBall z₀ r₀)
        (mem_closedBall_self hr₀_pos.le) hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 : ‖deriv g z - deriv g z₀‖ ≤ 1 / 4 := by
        have hr₀_le : r₀ ≤ 1 / (4 * M₁) := min_le_right ρ₁ _
        calc ‖deriv g z - deriv g z₀‖ ≤ M₁ * ‖z - z₀‖ := hmv
          _ ≤ M₁ * r₀ := mul_le_mul_of_nonneg_left hz hM₁_pos.le
          _ ≤ M₁ * (1 / (4 * M₁)) := mul_le_mul_of_nonneg_left hr₀_le hM₁_pos.le
          _ = 1 / 4 := by field_simp [hM₁_pos.ne']
      have h2 : ‖deriv g z₀‖ ≤ 1 / 4 := by
        rw [(hg_deriv z₀ hz₀_H).deriv, hw₀_eq, norm_div, norm_mul, norm_pow]
        have hw₀w : ‖w₀ - w‖ ≤ m ^ 2 / (4 * M) := by
          rw [norm_sub_rev]
          exact le_trans hw_dist_r₁ (min_le_left _ _)
        calc ‖w₀ - w‖ * ‖B'' z₀‖ / ‖B' z₀‖ ^ 2
            ≤ (m ^ 2 / (4 * M)) * M / m ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul hw₀w (hM_bound z₀ hz₀_H.1) (norm_nonneg _) (by positivity))
                (by positivity) (pow_le_pow_left₀ hm_pos.le (hm_bound z₀ hz₀_H) 2)
          _ = 1 / 4 := by field_simp [hm_pos.ne', hM_pos.ne']
      calc ‖deriv g z‖ = ‖(deriv g z - deriv g z₀) + deriv g z₀‖ := by ring_nf
        _ ≤ ‖deriv g z - deriv g z₀‖ + ‖deriv g z₀‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add h1 h2
        _ = 1 / 2 := by norm_num
    have h_lip : ∀ x ∈ closedBall z₀ r₀, ∀ y ∈ closedBall z₀ r₀,
        ‖g y - g x‖ ≤ (1 / 2) * ‖y - x‖ := by
      intro x hx y hy
      exact Convex.norm_image_sub_le_of_norm_deriv_le
        (fun ζ hζ ↦ (hg_deriv ζ (hball_r₀_sub_H hζ)).differentiableAt) hg'_bound
        (convex_closedBall z₀ r₀) hx hy
    have hmaps : MapsTo g (closedBall z₀ r₀) (closedBall z₀ r₀) := by
      intro z hz
      have hz_norm : ‖z - z₀‖ ≤ r₀ := by rwa [mem_closedBall, dist_eq_norm] at hz
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖g z - g z₀‖ ≤ r₀ / 2 := by
        calc ‖g z - g z₀‖ ≤ (1 / 2) * ‖z - z₀‖ := h_lip z₀ (mem_closedBall_self hr₀_pos.le) z hz
          _ ≤ (1 / 2) * r₀ := mul_le_mul_of_nonneg_left hz_norm (by norm_num)
          _ = r₀ / 2 := by ring
      have h2 : ‖g z₀ - z₀‖ ≤ r₀ / 2 := by
        have hstep : g z₀ - z₀ = (w - w₀) / B' z₀ := by
          simp only [g, blaschkeNewtonStep_def, B, B', hw₀_eq]
          ring
        rw [hstep, norm_div]
        calc ‖w - w₀‖ / ‖B' z₀‖
            ≤ (m * r₀ / 2) / m :=
              div_le_div₀ (by positivity) (le_trans hw_dist_r₁ (min_le_right _ _))
                hm_pos (hm_bound z₀ hz₀_H)
          _ = r₀ / 2 := by field_simp [hm_pos.ne']
      calc ‖g z - z₀‖ = ‖(g z - g z₀) + (g z₀ - z₀)‖ := by ring_nf
        _ ≤ ‖g z - g z₀‖ + ‖g z₀ - z₀‖ := norm_add_le _ _
        _ ≤ r₀ / 2 + r₀ / 2 := add_le_add h1 h2
        _ = r₀ := add_halves r₀
    have hcontr : ContractingWith (1 / 2 : ℝ≥0)
        (hmaps.restrict g (closedBall z₀ r₀) (closedBall z₀ r₀)) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa only [MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        Subtype.dist_eq, dist_eq_norm] using h_lip y y.2 x x.2
    let gZ := hmaps.restrict g (closedBall z₀ r₀) (closedBall z₀ r₀)
    have hgZ_contr : ContractingWith (1 / 2 : ℝ≥0) gZ := hcontr
    have : Nonempty (closedBall z₀ r₀) := ⟨⟨z₀, mem_closedBall_self hr₀_pos.le⟩⟩
    have : CompleteSpace (closedBall z₀ r₀) := isClosed_closedBall.completeSpace_coe
    let z_fp : closedBall z₀ r₀ := hgZ_contr.fixedPoint gZ
    have hz_fp_fix : g z_fp = z_fp := congrArg Subtype.val hgZ_contr.fixedPoint_isFixedPt
    have hz_fp_B : B z_fp = w :=
      (blaschkeNewtonStep_eq_self_iff (hH_deriv_ne z_fp (hball_r₀_sub_H z_fp.2))).mp hz_fp_fix
    have hz_fp_ball : (z_fp : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      have h1lt : 1 < ‖B z_fp‖ :=
        Complex.one_lt_norm_blaschkeProduct u hA hne hgt
          (hR_sub (hball_r₀_sub_H z_fp.2).1)
      rw [hz_fp_B] at h1lt
      linarith
    have hiter_eq : ∀ j : ℕ,
        ((gZ^[j] ⟨z₀, mem_closedBall_self hr₀_pos.le⟩ : closedBall z₀ r₀) : ℂ) =
        g^[j] z₀ := by
      intro j
      rw [MapsTo.iterate_restrict]
      rfl
    refine ⟨hmaps, hcontr, ?_, ?_⟩
    · refine ⟨z_fp, ⟨z_fp.2, hz_fp_ball, hz_fp_B⟩, ?_⟩
      rintro z' ⟨hz'_r₀, _, hz'_B⟩
      have hz'_fix : g z' = z' :=
        (blaschkeNewtonStep_eq_self_iff (hH_deriv_ne z' (hball_r₀_sub_H hz'_r₀))).mpr hz'_B
      have hsub_fix : Function.IsFixedPt gZ ⟨z', hz'_r₀⟩ := Subtype.ext hz'_fix
      exact congrArg Subtype.val (hgZ_contr.fixedPoint_unique hsub_fix)
    · intro z hz_r₀ _ hz_B
      have hz_fix : g z = z :=
        (blaschkeNewtonStep_eq_self_iff (hH_deriv_ne z (hball_r₀_sub_H hz_r₀))).mpr hz_B
      have hz_eq_fp : (⟨z, hz_r₀⟩ : closedBall z₀ r₀) = z_fp :=
        hgZ_contr.fixedPoint_unique (Subtype.ext hz_fix)
      have h_in_ball : ∀ j : ℕ, g^[j] z₀ ∈ closedBall z₀ r₀ := fun j ↦ by
        rw [← hiter_eq j]
        exact (gZ^[j] ⟨z₀, mem_closedBall_self hr₀_pos.le⟩).2
      have h_tendsto : Tendsto (fun j ↦ g^[j] z₀) atTop (𝓝 z) := by
        have ht := (continuous_subtype_val.tendsto z_fp).comp
          (hgZ_contr.tendsto_iterate_fixedPoint ⟨z₀, mem_closedBall_self hr₀_pos.le⟩)
        have hz_val : (z_fp : ℂ) = z := (congrArg Subtype.val hz_eq_fp).symm
        rw [hz_val] at ht
        simpa only [Function.comp_def, hiter_eq] using ht
      refine ⟨h_in_ball, h_tendsto, ?_⟩
      intro j
      have hxj : g^[j] z₀ ∈ closedBall z₀ r₀ := h_in_ball j
      have hg'z : deriv g z = 0 := by
        rw [(hg_deriv z (hball_r₀_sub_H hz_r₀)).deriv, hz_B, sub_self, zero_mul, zero_div]
      have hg_deriv' : ∀ ζ ∈ H, HasDerivAt g (deriv g ζ) ζ :=
        fun ζ hζ ↦ (hg_deriv ζ hζ).differentiableAt.hasDerivAt
      have hg_second' : ∀ ζ ∈ H, HasDerivAt (deriv g) (deriv (deriv g) ζ) ζ :=
        fun ζ hζ ↦ (hg_second ζ hζ).differentiableAt.hasDerivAt
      have hquad := norm_sub_sub_mul_le_of_norm_second_deriv_le (f' := deriv g)
        (f'' := deriv (deriv g)) (convex_closedBall z₀ r₀)
        (fun ζ hζ ↦ hg_deriv' ζ (hball_r₀_sub_H hζ))
        (fun ζ hζ ↦ hg_second' ζ (hball_r₀_sub_H hζ))
        (fun ζ hζ ↦ hg''_bound ζ (hball_r₀_sub_H hζ))
        hz_r₀ hxj
      rw [hz_fix, hg'z, zero_mul, sub_zero] at hquad
      rw [Function.iterate_succ_apply']
      exact hquad
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 0, le_rfl, ?_⟩
    intro z₀ w₀ _ hz₀_ball hw₀_eq hw₀_Γ _
    exfalso
    exact h_exist ⟨z₀, hz₀_ball, hw₀_eq ▸ hw₀_Γ⟩

end TheoremThree

/-! ### Finite Newton continuation chain along continuous curves -/

section CurveContinuation

/-- Starting from an initial solution $\mathrm{B}(z_0) = \gamma(0)$ with $|z_0| \le 1$, any
continuous curve $\gamma : [0, 1] \to \Gamma$ avoiding critical values can be partitioned into
finitely many steps $0 = t_0 \le t_1 \le \dots \le t_N = 1$ along which Newton's iteration
converges from $z_k$ to $z_{k+1}$ with $\mathrm{B}(z_k) = \gamma(t_k)$. -/
theorem exists_finite_newton_chain_along_curve (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hne : A ≠ 0) {Γ : Set ℂ}
    (hΓ_compact : IsCompact Γ) (hΓ_sub : Γ ⊆ closedBall (0 : ℂ) 1)
    (hΓ_disj : Disjoint Γ (criticalValues u A))
    {γ : ℝ → ℂ} (hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) Γ)
    {z₀ : ℂ} (hz₀_ball : z₀ ∈ closedBall (0 : ℂ) 1) (hz₀_eq : blaschkeProd u A z₀ = γ 0) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (z w : Fin (N + 1) → ℂ),
      t 0 = 0 ∧
      t (Fin.last N) = 1 ∧
      Monotone t ∧
      z 0 = z₀ ∧
      (∀ k : Fin (N + 1), w k = γ (t k)) ∧
      (∀ k : Fin (N + 1), z k ∈ closedBall (0 : ℂ) 1) ∧
      (∀ k : Fin (N + 1), blaschkeProd u A (z k) = w k) ∧
      ∀ k : Fin N,
        Tendsto (fun j ↦ (blaschkeNewtonStep u A (w k.succ))^[j] (z k.castSucc))
          atTop (𝓝 (z k.succ)) := by
  classical
  obtain ⟨r₀, hr₀_pos, r₁, hr₁_pos, _, _, hstep⟩ :=
    theorem_three_newton_continuation u hA hne hΓ_compact hΓ_sub hΓ_disj
  have hγ_uc : UniformContinuousOn γ (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  rw [Metric.uniformContinuousOn_iff] at hγ_uc
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hγ_uc r₁ hr₁_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < (N : ℝ) := lt_trans (one_div_pos.mpr hδ_pos) hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h_invN_lt : 1 / (N : ℝ) < δ := (div_lt_comm₀ hN_pos hδ_pos).mpr hN_gt
  let grid : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  have hgrid_mem : ∀ k ≤ N, grid k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, ?_⟩
    exact (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
  have hex_next : ∀ (k : ℕ) (z_cur : ℂ),
      k < N → z_cur ∈ closedBall (0 : ℂ) 1 → blaschkeProd u A z_cur = γ (grid k) →
      ∃ z_next : ℂ, z_next ∈ closedBall (0 : ℂ) 1 ∧
        blaschkeProd u A z_next = γ (grid (k + 1)) ∧
        Tendsto (fun j ↦ (blaschkeNewtonStep u A (γ (grid (k + 1))))^[j] z_cur)
          atTop (𝓝 z_next) := by
    intro k z_cur hk hz_cur hB_cur
    have hk_le : k ≤ N := hk.le
    have hk1_le : k + 1 ≤ N := hk
    have hdist_grid : dist (grid (k + 1)) (grid k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg]
      · have hdiff : grid (k + 1) - grid k = 1 / (N : ℝ) := by
          simp only [grid, Nat.cast_add, Nat.cast_one]
          ring
        rw [hdiff]
        exact h_invN_lt
      · exact sub_nonneg.mpr
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hN_pos.le)
    have hdist_γ : dist (γ (grid (k + 1))) (γ (grid k)) < r₁ :=
      hδ_bound (grid (k + 1)) (hgrid_mem (k + 1) hk1_le) (grid k) (hgrid_mem k hk_le) hdist_grid
    have hw_next_mem : γ (grid (k + 1)) ∈ closedBall (γ (grid k)) r₁ ∩ Γ :=
      ⟨hdist_γ.le, hγ_maps (hgrid_mem (k + 1) hk1_le)⟩
    obtain ⟨_, _, ⟨z_next, ⟨hz_r₀, hz_ball, hz_B⟩, _⟩, hconv⟩ :=
      hstep hz_cur hB_cur (hγ_maps (hgrid_mem k hk_le)) hw_next_mem
    exact ⟨z_next, hz_ball, hz_B, (hconv z_next hz_r₀ hz_ball hz_B).2.1⟩
  let zNat : ℕ → ℂ := Nat.rec z₀ fun k z_cur ↦
    if h : k < N ∧ z_cur ∈ closedBall (0 : ℂ) 1 ∧ blaschkeProd u A z_cur = γ (grid k) then
      Classical.choose (hex_next k z_cur h.1 h.2.1 h.2.2)
    else
      z_cur
  have hzNat_succ : ∀ k : ℕ, zNat (k + 1) =
      if h : k < N ∧ zNat k ∈ closedBall (0 : ℂ) 1 ∧ blaschkeProd u A (zNat k) = γ (grid k) then
        Classical.choose (hex_next k (zNat k) h.1 h.2.1 h.2.2)
      else
        zNat k := fun _ ↦ rfl
  have hzNat_prop : ∀ k ≤ N,
      zNat k ∈ closedBall (0 : ℂ) 1 ∧ blaschkeProd u A (zNat k) = γ (grid k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hgrid0 : grid 0 = 0 := by simp [grid]
      rw [hgrid0]
      exact ⟨hz₀_ball, hz₀_eq⟩
    | succ k ih =>
      intro hk1
      have hk : k < N := hk1
      obtain ⟨hz_k_ball, hz_k_B⟩ := ih hk.le
      have hcond : k < N ∧ zNat k ∈ closedBall (0 : ℂ) 1 ∧
          blaschkeProd u A (zNat k) = γ (grid k) :=
        ⟨hk, hz_k_ball, hz_k_B⟩
      have hstep_eq : zNat (k + 1) =
          Classical.choose (hex_next k (zNat k) hk hz_k_ball hz_k_B) := by
        rw [hzNat_succ]
        split_ifs
        rfl
      rw [hstep_eq]
      have hspec := Classical.choose_spec (hex_next k (zNat k) hk hz_k_ball hz_k_B)
      exact ⟨hspec.1, hspec.2.1⟩
  refine ⟨N, fun k ↦ grid k.1, fun k ↦ zNat k.1, fun k ↦ γ (grid k.1), ?_, ?_, ?_, rfl,
    fun _ ↦ rfl, fun k ↦ (hzNat_prop k.1 (Nat.lt_succ_iff.mp k.2)).1,
    fun k ↦ (hzNat_prop k.1 (Nat.lt_succ_iff.mp k.2)).2, ?_⟩
  · simp [grid]
  · simp [grid, div_self hN_ne]
  · intro i j hij
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN_pos.le
  · intro k
    have hk : k.1 < N := k.2
    obtain ⟨hz_k_ball, hz_k_B⟩ := hzNat_prop k.1 hk.le
    have hcond : k.1 < N ∧ zNat k.1 ∈ closedBall (0 : ℂ) 1 ∧
        blaschkeProd u A (zNat k.1) = γ (grid k.1) :=
      ⟨hk, hz_k_ball, hz_k_B⟩
    have hstep_eq : zNat (k.1 + 1) =
        Classical.choose (hex_next k.1 (zNat k.1) hk hz_k_ball hz_k_B) := by
      rw [hzNat_succ]
      split_ifs
      rfl
    have hspec := Classical.choose_spec (hex_next k.1 (zNat k.1) hk hz_k_ball hz_k_B)
    simpa only [Fin.val_castSucc, Fin.val_succ, hstep_eq] using hspec.2.2

end CurveContinuation

/-! ### Errata counterexamples and concrete intended-domain witness -/

section ErrataAndWitness

/-- Counterexample to the verbatim Section 3 Newton formula `blaschkeNewtonStepPaperTypo`:
for $u = 1$, $A = \{0\}$, $z_0 = 1/2$, $w = 1/2$, we have $\mathrm{B}(1/2) = 1/2$, yet the verbatim
formula maps $1/2$ to $0 \ne 1/2$ and has fixed point $0$ with $\mathrm{B}(0) = 0 \ne 1/2$. -/
theorem blaschkeNewtonStepPaperTypo_counterexample :
    blaschkeProd 1 ({(0 : ℂ)} : Multiset ℂ) (1 / 2) = 1 / 2 ∧
      blaschkeNewtonStepPaperTypo 1 ({(0 : ℂ)} : Multiset ℂ) (1 / 2) (1 / 2) (1 / 2) = 0 ∧
      blaschkeNewtonStepPaperTypo 1 ({(0 : ℂ)} : Multiset ℂ) (1 / 2) (1 / 2) (1 / 2) ≠ 1 / 2 ∧
      blaschkeNewtonStepPaperTypo 1 ({(0 : ℂ)} : Multiset ℂ) (1 / 2) (1 / 2) 0 = 0 ∧
      blaschkeProd 1 ({(0 : ℂ)} : Multiset ℂ) 0 = 0 ∧
      blaschkeProd 1 ({(0 : ℂ)} : Multiset ℂ) 0 ≠ 1 / 2 := by
  have hfn : blaschkeProd 1 ({(0 : ℂ)} : Multiset ℂ) = id := by
    ext z
    simp [Complex.blaschkeProduct_singleton]
  have hderiv : deriv (blaschkeProd 1 ({(0 : ℂ)} : Multiset ℂ)) = fun _ : ℂ ↦ 1 := by
    rw [hfn]
    ext z
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfn]
    rfl
  · rw [blaschkeNewtonStepPaperTypo_def, hderiv, hfn]
    norm_num
  · rw [blaschkeNewtonStepPaperTypo_def, hderiv, hfn]
    norm_num
  · rw [blaschkeNewtonStepPaperTypo_def, hderiv, hfn]
    norm_num
  · rw [hfn]
    rfl
  · rw [hfn]
    norm_num

/-- Counterexample to the verbatim Section 3 preimage polynomial `preimagePolyPaperTypo`:
for $u = -1$, $A = \{0\}$, $z_0 = 1/2$, $w_0 = -1/2$, we have $\mathrm{B}(1/2) = -1/2$, yet
`(preimagePolyPaperTypo {0} (-1/2)).eval (1/2) = 1 ≠ 0` whereas
`(preimagePoly (-1) {0} (-1/2)).eval (1/2) = 0`. -/
theorem preimagePolyPaperTypo_counterexample :
    blaschkeProd (-1) ({(0 : ℂ)} : Multiset ℂ) (1 / 2) = -(1 / 2) ∧
      (preimagePolyPaperTypo ({(0 : ℂ)} : Multiset ℂ) (-(1 / 2))).eval (1 / 2) = 1 ∧
      (preimagePolyPaperTypo ({(0 : ℂ)} : Multiset ℂ) (-(1 / 2))).eval (1 / 2) ≠ 0 ∧
      (preimagePoly (-1) ({(0 : ℂ)} : Multiset ℂ) (-(1 / 2))).eval (1 / 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Complex.blaschkeProduct_singleton]
  · simp [preimagePolyPaperTypo_def]
    norm_num
  · simp only [preimagePolyPaperTypo_def, Multiset.map_singleton, Multiset.prod_singleton,
      Polynomial.eval_sub, Polynomial.eval_X, map_zero, zero_mul, sub_zero, ne_eq]
    norm_num
  · simp [eval_preimagePoly]

private lemma sampleBlaschkeZeros_eq :
    sampleBlaschkeZeros = {(1 / 2 : ℂ), (-1 / 2 : ℂ)} := rfl

private lemma blaschkeProd_one_sampleBlaschkeZeros_eq (z : ℂ) :
    blaschkeProd 1 sampleBlaschkeZeros z = (z ^ 2 - 1 / 4) / (1 - (1 / 4) * z ^ 2) := by
  simp only [blaschkeProd_def, sampleBlaschkeZeros_eq, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, blaschkeFn_def,
    Circle.coe_one, one_mul, map_div₀, map_neg, map_one, map_ofNat]
  rw [div_mul_div_comm]
  congr 1 <;> ring

private lemma deriv_blaschkeProd_one_sampleBlaschkeZeros_eq {z : ℂ} (hz : (1 / 4 : ℂ) * z ^ 2 ≠ 1) :
    deriv (blaschkeProd 1 sampleBlaschkeZeros) z =
      ((15 / 8 : ℂ) * z) / (1 - (1 / 4 : ℂ) * z ^ 2) ^ 2 := by
  have hden : 1 - (1 / 4 : ℂ) * z ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hfn : blaschkeProd 1 sampleBlaschkeZeros =
      (fun w : ℂ ↦ w ^ 2 - 1 / 4) / (fun w : ℂ ↦ 1 - (1 / 4) * w ^ 2) :=
    funext blaschkeProd_one_sampleBlaschkeZeros_eq
  have hnum : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1 / 4) (2 * z ^ (2 - 1)) z :=
    (hasDerivAt_pow 2 z).sub_const (1 / 4 : ℂ)
  have hden_d : HasDerivAt (fun w : ℂ ↦ 1 - (1 / 4 : ℂ) * w ^ 2)
      (-((1 / 4 : ℂ) * (2 * z ^ (2 - 1)))) z :=
    ((hasDerivAt_pow 2 z).const_mul (1 / 4 : ℂ)).const_sub (1 : ℂ)
  rw [hfn, (hnum.div hden_d hden).deriv]
  field_simp [hden]
  ring

private lemma criticalValues_one_sampleBlaschkeZeros_subset :
    criticalValues 1 sampleBlaschkeZeros ⊆ {(-(1 / 4 : ℂ))} := by
  rintro w ⟨b, ⟨hb_den, hb_deriv⟩, rfl⟩
  have hb1 : starRingEnd ℂ (1 / 2 : ℂ) * b ≠ 1 := by
    apply hb_den
    rw [sampleBlaschkeZeros_eq]
    exact Multiset.mem_cons_self _ _
  have hb2 : starRingEnd ℂ (-(1 / 2 : ℂ)) * b ≠ 1 := by
    apply hb_den
    rw [sampleBlaschkeZeros_eq, Multiset.insert_eq_cons]
    apply Multiset.mem_cons_of_mem
    rw [Multiset.mem_singleton]
    norm_num
  have hb1' : (1 / 2 : ℂ) * b ≠ 1 := by
    simpa [map_div₀, map_one, map_ofNat] using hb1
  have hb2' : -((1 / 2 : ℂ) * b) ≠ 1 := by
    simpa [map_neg, map_div₀, map_one, map_ofNat] using hb2
  have hden : (1 / 4 : ℂ) * b ^ 2 ≠ 1 := by
    intro h
    have hfac : ((1 / 2 : ℂ) * b - 1) * ((1 / 2 : ℂ) * b + 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hb1' (sub_eq_zero.mp h1)
    · exact hb2' (by linear_combination -h2)
  rw [deriv_blaschkeProd_one_sampleBlaschkeZeros_eq hden, div_eq_zero_iff] at hb_deriv
  have hden_sq : (1 - (1 / 4 : ℂ) * b ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hden))
  have hb0 : b = 0 := by
    rcases hb_deriv with hnum | hden0
    · exact (mul_eq_zero.mp hnum).resolve_left (by norm_num)
    · exact False.elim (hden_sq hden0)
  subst hb0
  rw [Set.mem_singleton_iff, blaschkeProd_one_sampleBlaschkeZeros_eq]
  norm_num

/-- Concrete intended-domain witness theorem instantiating Theorem 3 on `sampleBlaschkeZeros`
($\{1/2, -1/2\}$) and the non-critical circle `nestedCircle (4 / 5)`, together with the explicit
initial solution $z_0 = \sqrt{7/8} \in \overline{\mathbb{D}}$ satisfying
$\mathrm{B}(z_0) = 4/5 \in \text{nestedCircle}(4/5)$. -/
theorem theorem_three_sampleBlaschkeZeros_witness :
    let z₀ : ℂ := ((Real.sqrt (7 / 8) : ℝ) : ℂ)
    IsCompact (nestedCircle (4 / 5)) ∧
      nestedCircle (4 / 5) ⊆ closedBall (0 : ℂ) 1 ∧
      Disjoint (nestedCircle (4 / 5)) (criticalValues 1 sampleBlaschkeZeros) ∧
      z₀ ∈ closedBall (0 : ℂ) 1 ∧
      blaschkeProd 1 sampleBlaschkeZeros z₀ = 4 / 5 ∧
      (4 / 5 : ℂ) ∈ nestedCircle (4 / 5) ∧
      ∃ r₀ > 0, ∃ r₁ > 0, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
        ∀ {z' w' w : ℂ}, z' ∈ closedBall (0 : ℂ) 1 →
          blaschkeProd 1 sampleBlaschkeZeros z' = w' →
          w' ∈ nestedCircle (4 / 5) → w ∈ closedBall w' r₁ ∩ nestedCircle (4 / 5) →
          (∃ hmaps : MapsTo (blaschkeNewtonStep 1 sampleBlaschkeZeros w)
              (closedBall z' r₀) (closedBall z' r₀),
            ContractingWith (1 / 2 : ℝ≥0)
              (hmaps.restrict (blaschkeNewtonStep 1 sampleBlaschkeZeros w)
                (closedBall z' r₀) (closedBall z' r₀)) ∧
            (∃! z ∈ closedBall z' r₀,
              z ∈ closedBall (0 : ℂ) 1 ∧ blaschkeProd 1 sampleBlaschkeZeros z = w)) := by
  dsimp only
  have h_eq_sphere : nestedCircle (4 / 5) = sphere (0 : ℂ) (4 / 5) :=
    nestedCircle_eq_sphere (by norm_num)
  have h_comp : IsCompact (nestedCircle (4 / 5)) := by
    rw [h_eq_sphere]
    exact isCompact_sphere 0 (4 / 5)
  have h_sub : nestedCircle (4 / 5) ⊆ closedBall (0 : ℂ) 1 := by
    rw [h_eq_sphere]
    exact sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have h_disj : Disjoint (nestedCircle (4 / 5)) (criticalValues 1 sampleBlaschkeZeros) := by
    rw [Set.disjoint_left]
    intro w hw hcrit
    have hw_norm : ‖w‖ = 4 / 5 := by
      rw [h_eq_sphere, mem_sphere_zero_iff_norm] at hw
      exact hw
    have hw_eq : w = -(1 / 4 : ℂ) := criticalValues_one_sampleBlaschkeZeros_subset hcrit
    rw [hw_eq, norm_neg, Complex.norm_div, norm_one, Complex.norm_ofNat] at hw_norm
    norm_num at hw_norm
  have hz₀_ball : ((Real.sqrt (7 / 8) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    norm_num
  have hz₀_eq : blaschkeProd 1 sampleBlaschkeZeros ((Real.sqrt (7 / 8) : ℝ) : ℂ) = 4 / 5 := by
    rw [blaschkeProd_one_sampleBlaschkeZeros_eq]
    have hsq : (((Real.sqrt (7 / 8) : ℝ) : ℂ)) ^ 2 = (7 / 8 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast
      ring
    rw [hsq]
    norm_num
  have hw₀_mem : (4 / 5 : ℂ) ∈ nestedCircle (4 / 5) := by
    refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, ?_⟩
    simp
  have hne : sampleBlaschkeZeros ≠ 0 := by
    intro h
    have hc := card_sampleBlaschkeZeros
    rw [h, Multiset.card_zero] at hc
    omega
  obtain ⟨r₀, hr₀, r₁, hr₁, M₁, hM₁, hthm3⟩ :=
    theorem_three_newton_continuation 1 isUnitDiscBlaschkeZeros_sampleBlaschkeZeros hne
      h_comp h_sub h_disj
  refine ⟨h_comp, h_sub, h_disj, hz₀_ball, hz₀_eq, hw₀_mem, r₀, hr₀, r₁, hr₁, M₁, hM₁, ?_⟩
  intro z' w' w hz' hBw' hw' hw
  obtain ⟨hm, hc, hu, _⟩ := hthm3 hz' hBw' hw' hw
  exact ⟨hm, hc, hu⟩

end ErrataAndWitness

end Papers.arxiv_2108_02042

end
