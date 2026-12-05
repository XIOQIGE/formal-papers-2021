module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/


public import Papers.arxiv_2110_06168.Moments

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Invertibility of Causal DTV-ARMA($p, q$) Processes

Formalizes Subsection 6.1 ("Invertibility") of arXiv:2110.06168v1: the constant-$1$ element
`constOneLp` in $L^2(\mu)$, dual MA Green-function absolute summability `HasAbsSummableMAGreen`,
absolute summability of the AR–MA dual coefficients `arMaHessenbergCoeff` and dual drift series,
the invertibility theorem for causal DTV-ARMA($p, q$) processes (`theorem_invertibility`,
`corollary_invertibility_of_uniform`), and a counterexample showing that pointwise backward
Green-function summability alone does not ensure $L^2$-boundedness or convergence of the
invertibility series (`not_summable_invertibility_of_hasAbsSummableGreen`).

## Main declarations (in `Papers.arxiv_2110_06168`)

- `constOneLp`, `constOneLp_eq_toLpOrZero`, `coeFn_constOneLp`, `toLpOrZero_const_eq_smul`,
  `inner_constOneLp`.
- `HasAbsSummableMAGreen`, `hasAbsSummableMAGreen_iff_hasAbsSummableGreen`,
  `summable_abs_arMaHessenbergCoeff`, `summable_abs_maPrincipalDet_mul_drift`,
  `theorem_invertibility`, `corollary_invertibility_of_uniform`,
  `not_summable_invertibility_of_hasAbsSummableGreen`.

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (arXiv:2110.06168v1),
Subsection 6.1 (`Invertibility`, `EPSILON`, `Theta`, `Invertibility1`, `invertibility`, lines
795–864). One source discrepancy in v1 is witnessed: pointwise backward summability
`HasAbsSummableGreen` does not guarantee $L^2$-boundedness of `woldCramerProcess` or convergence
of the invertibility series (`not_summable_invertibility_of_hasAbsSummableGreen`); adding
$L^2$-boundedness of $y$ (automatically implied by `HasUniformAbsSummableGreen`) repairs the
theorem (`theorem_invertibility`, `corollary_invertibility_of_uniform`).
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory InnerProductSpace

/-! ### 0. Shared Private Helpers and Constant-$1$ Element in `Lp ℝ 2 μ` -/

section SharedHelpers

private lemma tendsto_atBot_iff_tendsto_nat_sub {α : Type*} [TopologicalSpace α]
    (f : ℤ → α) (t : ℤ) (L : α) :
    Tendsto f atBot (nhds L) ↔ Tendsto (fun n : ℕ ↦ f (t - (n : ℤ))) atTop (nhds L) := by
  refine ⟨fun h ↦ h.comp (tendsto_atBot.mpr fun b ↦
      eventually_atTop.mpr ⟨(t - b).toNat, fun n hn ↦ by omega⟩), fun h ↦ ?_⟩
  have hc : Tendsto (fun s : ℤ ↦ f (t - ((t - s).toNat : ℤ))) atBot (nhds L) :=
    h.comp (tendsto_atTop.mpr fun N ↦ eventually_atBot.mpr ⟨t - (N : ℤ), fun s hs ↦ by omega⟩)
  exact hc.congr' (by filter_upwards [eventually_le_atBot t] with s hs; congr 1; omega)

private lemma finset_sum_Icc_eq_range {α : Type*} [AddCommMonoid α] (t : ℤ) (N : ℕ) (f : ℤ → α) :
    (∑ r ∈ Finset.Icc (t - (N : ℤ) + 1) t, f r) = ∑ n ∈ Finset.range N, f (t - (n : ℤ)) :=
  Finset.sum_nbij' (fun r ↦ (t - r).toNat) (fun n ↦ t - (n : ℤ))
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hn; omega, by omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun n _ ↦ by omega)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; congr 1; omega)

private lemma coeFn_finset_sum_Lp {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
    simpa only [Finset.sum_empty, Pi.zero_apply] using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma toLpOrZero_add' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω + g ω) = toLpOrZero μ f + toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 μ := hf.add hg
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg, Lp.coeFn_add (toLpOrZero μ f) (toLpOrZero μ g),
    coeFn_toLpOrZero_of_memLp hf, coeFn_toLpOrZero_of_memLp hg] with ω h1 ha hf' hg'
  rw [h1, ha, Pi.add_apply, hf', hg']

private lemma toLpOrZero_sub' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω - g ω) = toLpOrZero μ f - toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω - g ω) 2 μ := hf.sub hg
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg, Lp.coeFn_sub (toLpOrZero μ f) (toLpOrZero μ g),
    coeFn_toLpOrZero_of_memLp hf, coeFn_toLpOrZero_of_memLp hg] with ω h1 hs hf' hg'
  rw [h1, hs, Pi.sub_apply, hf', hg']

private lemma toLpOrZero_sum_smul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, c i * f i ω) 2 μ ∧
      ∑ i ∈ s, c i • toLpOrZero μ (f i) = toLpOrZero μ (fun ω ↦ ∑ i ∈ s, c i * f i ω) := by
  classical
  have hmem : MemLp (fun ω ↦ ∑ i ∈ s, c i * f i ω) 2 μ := by
    have h := memLp_finsetSum' s fun i hi ↦ (hf i hi).const_mul (c i)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  refine ⟨hmem, Lp.ext ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, (c i • toLpOrZero μ (f i) : Lp ℝ 2 μ) ω = c i * f i ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (toLpOrZero μ (f i)),
        coeFn_toLpOrZero_of_memLp (hf i hi)] with ω hsm hf'
      rw [hsm, Pi.smul_apply, smul_eq_mul, hf']
  filter_upwards [coeFn_finset_sum_Lp s (fun i ↦ c i • toLpOrZero μ (f i)),
    coeFn_toLpOrZero_of_memLp hmem, hall] with ω hs hm ha
  rw [hs, hm]; exact Finset.sum_congr rfl fun i hi ↦ ha i hi

/-- The constant-$1$ element in `Lp ℝ 2 μ` on a finite-measure space. -/
noncomputable def constOneLp {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

theorem constOneLp_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] :
    constOneLp μ = (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) := rfl

theorem constOneLp_eq_toLpOrZero {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] : constOneLp μ = toLpOrZero μ (fun _ ↦ (1 : ℝ)) :=
  (toLpOrZero_of_memLp (memLp_const (1 : ℝ))).symm

theorem coeFn_constOneLp {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] : (constOneLp μ : Ω → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

theorem toLpOrZero_const_eq_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (c : ℝ) : toLpOrZero μ (fun _ ↦ c) = c • constOneLp μ := by
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp (memLp_const c),
    Lp.coeFn_smul c (constOneLp μ), coeFn_constOneLp μ] with ω hc hs h1
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]

theorem inner_constOneLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) : ⟪constOneLp μ, f⟫_ℝ = ∫ ω, f ω ∂μ := by
  rw [constOneLp_eq_toLpOrZero, inner_const_one_Lp]

end SharedHelpers

/-! ### 1. Section 6.1: Invertibility of Causal DTV-ARMA($p, q$) Processes -/

section Invertibility

/-- Pointwise absolute summability of the moving-average Green function:
$\sum_{n=0}^{\infty} |\vartheta(t, t - n)| < \infty$ for every $t \in \mathbb{Z}$. -/
def HasAbsSummableMAGreen (q : ℕ) (θ : ℕ → ℤ → ℝ) : Prop :=
  ∀ t : ℤ, Summable (fun n : ℕ ↦ |maPrincipalDet q θ t (t - (n : ℤ))|)

theorem hasAbsSummableMAGreen_def (q : ℕ) (θ : ℕ → ℤ → ℝ) :
    HasAbsSummableMAGreen q θ =
      (∀ t : ℤ, Summable (fun n : ℕ ↦ |maPrincipalDet q θ t (t - (n : ℤ))|)) := rfl

@[grind =] theorem hasAbsSummableMAGreen_iff {q : ℕ} {θ : ℕ → ℤ → ℝ} :
    HasAbsSummableMAGreen q θ ↔
      ∀ t : ℤ, Summable (fun n : ℕ ↦ |maPrincipalDet q θ t (t - (n : ℤ))|) := Iff.rfl

theorem hasAbsSummableMAGreen_iff_hasAbsSummableGreen {q : ℕ} {θ : ℕ → ℤ → ℝ} :
    HasAbsSummableMAGreen q θ ↔ HasAbsSummableGreen q (fun l r ↦ -θ l r) := by
  simp only [hasAbsSummableMAGreen_iff, hasAbsSummableGreen_iff, maPrincipalDet_def]

theorem HasAbsSummableMAGreen.tendsto_atBot_zero {q : ℕ} {θ : ℕ → ℤ → ℝ}
    (habsθ : HasAbsSummableMAGreen q θ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ maPrincipalDet q θ t s) atBot (nhds 0) := by
  simpa only [maPrincipalDet_def] using
    (hasAbsSummableMAGreen_iff_hasAbsSummableGreen.mp habsθ).tendsto_atBot_zero t

/-- Absolute summability of `arMaHessenbergCoeff` under `HasAbsSummableMAGreen` and bounded AR
coefficients $\phi_m(t)$, with explicit bound $(1 + p B_\phi)\sum |\vartheta|$. -/
theorem summable_abs_arMaHessenbergCoeff {p q : ℕ} {φ θ : ℕ → ℤ → ℝ}
    (habsθ : HasAbsSummableMAGreen q θ) {Bφ : ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ) (t : ℤ) :
    Summable (fun n : ℕ ↦ |arMaHessenbergCoeff q p θ φ t (t - (n : ℤ))|) ∧
      ∑' n : ℕ, |arMaHessenbergCoeff q p θ φ t (t - (n : ℤ))| ≤
        (1 + (p : ℝ) * max 0 Bφ) * ∑' n : ℕ, |maPrincipalDet q θ t (t - (n : ℤ))| := by
  have hneg : ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, |-φ m r| ≤ Bφ := fun m hm r ↦ by
    rw [abs_neg]; exact hφ m hm r
  simpa only [← arMaHessenbergCoeff_eq_maHessenbergCoeff, ← maPrincipalDet_def] using
    summable_abs_maHessenbergCoeff (hasAbsSummableMAGreen_iff_hasAbsSummableGreen.mp habsθ) hneg t

/-- Absolute summability of the dual drift series $\sum_{n=0}^\infty \vartheta(t, t-n)\varphi(t-n)$.
-/
theorem summable_abs_maPrincipalDet_mul_drift {q : ℕ} {θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ}
    (habsθ : HasAbsSummableMAGreen q θ) {Bd : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd) (t : ℤ) :
    Summable (fun n : ℕ ↦ |maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
    ((habsθ t).mul_right Bd)

/-- Summability of the dual drift series $\sum_{n=0}^\infty \vartheta(t, t-n)\varphi(t-n)$. -/
theorem summable_maPrincipalDet_mul_drift {q : ℕ} {θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ}
    (habsθ : HasAbsSummableMAGreen q θ) {Bd : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd) (t : ℤ) :
    Summable (fun n : ℕ ↦ maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) :=
  (summable_abs_maPrincipalDet_mul_drift habsθ hd t).of_abs

section InvertibilityTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}

private lemma dual_arma_explicit_rep_Lp {y : ℤ → Ω → ℝ} (hε : IsInnovationProcess ε σSq μ)
    (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ) (hsol : SolvesDTVARMA p q φ θ drift ε y μ)
    {s t : ℤ} (hst : s < t) :
    toLpOrZero μ (ε t) =
      (∑ l ∈ Finset.Icc 1 q,
        fundamentalSol q (fun j k ↦ -θ j k) l t s • toLpOrZero μ (ε (s + 1 - (l : ℤ)))) -
      (∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) • constOneLp μ +
      (∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r • toLpOrZero μ (y r)) +
      (∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
        obsArMaHessenbergCoeff q p θ φ s t r • toLpOrZero μ (y r)) := by
  have heps_eq : ∀ r ∈ Finset.Icc (s + 1) t, ∀ᵐ ω ∂μ,
      ε r ω = (-drift r) + (∑ l ∈ Finset.Icc 1 q, (-θ l r) * ε (r - (l : ℤ)) ω) +
        (y r ω + ∑ m ∈ Finset.Icc 1 p, (-φ m r) * y (r - (m : ℤ)) ω) := fun r _ ↦ by
    filter_upwards [hsol r] with ω hω
    simp only [maProcess_apply, neg_mul, Finset.sum_neg_distrib] at hω ⊢; linarith
  have hrep := arma_explicit_rep_eventually (F := ae μ) (p := q) (q := p)
    (φ := fun l r _ ↦ -θ l r) (θ := fun m r _ ↦ -φ m r) (drift := fun r _ ↦ -drift r)
    (y := ε) (ε := y) heps_eq hst
  obtain ⟨hm1, hs1⟩ := toLpOrZero_sum_smul (μ := μ) (Finset.Icc 1 q)
    (fun l ↦ fundamentalSol q (fun j k ↦ -θ j k) l t s) (fun l ↦ ε (s + 1 - (l : ℤ)))
    fun l _ ↦ hε.memLp _
  have hm2 : MemLp (fun _ : Ω ↦ ∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) 2 μ :=
    memLp_const _
  obtain ⟨hm3, hs3⟩ := toLpOrZero_sum_smul (μ := μ) (Finset.Icc (s + 1) t)
    (fun r ↦ arMaHessenbergCoeff q p θ φ t r) y fun r _ ↦ hyL2 r
  obtain ⟨hm4, hs4⟩ := toLpOrZero_sum_smul (μ := μ) (Finset.Icc (s + 1 - (p : ℤ)) s)
    (fun r ↦ obsArMaHessenbergCoeff q p θ φ s t r) y fun r _ ↦ hyL2 r
  have hm12 : MemLp (fun ω ↦ (∑ l ∈ Finset.Icc 1 q,
      fundamentalSol q (fun j k ↦ -θ j k) l t s * ε (s + 1 - (l : ℤ)) ω) -
      ∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) 2 μ := hm1.sub hm2
  have hm123 : MemLp (fun ω ↦ ((∑ l ∈ Finset.Icc 1 q,
      fundamentalSol q (fun j k ↦ -θ j k) l t s * ε (s + 1 - (l : ℤ)) ω) -
      ∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) +
      ∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r * y r ω) 2 μ := hm12.add hm3
  have hm1234 : MemLp (fun ω ↦ (((∑ l ∈ Finset.Icc 1 q,
      fundamentalSol q (fun j k ↦ -θ j k) l t s * ε (s + 1 - (l : ℤ)) ω) -
      ∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) +
      ∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r * y r ω) +
      ∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s, obsArMaHessenbergCoeff q p θ φ s t r * y r ω) 2 μ :=
    hm123.add hm4
  rw [hs1, ← toLpOrZero_const_eq_smul, hs3, hs4, ← toLpOrZero_sub' hm1 hm2,
    ← toLpOrZero_add' hm12 hm3, ← toLpOrZero_add' hm123 hm4]
  apply Lp.ext
  filter_upwards [hrep, coeFn_toLpOrZero_of_memLp (hε.memLp t),
    coeFn_toLpOrZero_of_memLp hm1234] with ω hr h1 h2
  rw [h1, h2]
  simp only [principalDet_eval, fundamentalSol_eval, maHessenbergCoeff_eval,
    obsMaHessenbergCoeff_eval, ← maPrincipalDet_def, ← arMaHessenbergCoeff_eq_maHessenbergCoeff,
    ← obsArMaHessenbergCoeff_def, mul_neg, Finset.sum_neg_distrib] at hr
  linarith

omit [IsProbabilityMeasure μ] in
private lemma tendsto_obsArMa_tail_L2_zero {y : ℤ → Ω → ℝ}
    (habsθ : HasAbsSummableMAGreen q θ) {Bφ : ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ) {B : ℝ} (hyB : ∀ t : ℤ, ∫ ω, (y t ω) ^ 2 ∂μ ≤ B) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ ∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
      obsArMaHessenbergCoeff q p θ φ s t r • toLpOrZero μ (y r)) atBot (nhds 0) := by
  let Bφ' := max 0 Bφ
  have hBφ'0 : 0 ≤ Bφ' := le_max_left 0 Bφ
  have hnorm_y : ∀ r : ℤ, ‖toLpOrZero μ (y r)‖ ≤ Real.sqrt B := fun r ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLpOrZero_eq_integral_sq (hyL2 r)]
    exact Real.sqrt_le_sqrt (hyB r)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ s : ℤ, ‖∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
        obsArMaHessenbergCoeff q p θ φ s t r • toLpOrZero μ (y r)‖ ≤
      (p : ℝ) * (Bφ' * Real.sqrt B) *
        ∑ j ∈ Finset.Icc 1 p, |maPrincipalDet q θ t (s + (j : ℤ))| := by
    intro s
    set S : ℝ := Bφ' * ∑ j ∈ Finset.Icc 1 p, |maPrincipalDet q θ t (s + (j : ℤ))|
    have hcoeff : ∀ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
        |obsArMaHessenbergCoeff q p θ φ s t r| ≤ S := by
      intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      rw [obsArMaHessenbergCoeff_def, obsMaHessenbergCoeff_of_le q p _ _ hr2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : (∑ m ∈ Finset.Icc (s + 1 - r).toNat p,
            |principalDet q (fun l k ↦ -θ l k) t (r + (m : ℤ)) * (-φ m (r + (m : ℤ)))|) ≤
          Bφ' * ∑ m ∈ Finset.Icc (s + 1 - r).toNat p, |maPrincipalDet q θ t (r + (m : ℤ))| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        rw [← maPrincipalDet_def, abs_mul, abs_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hφ m (Finset.mem_Icc.mpr ⟨by omega, hm2⟩) _).trans (le_max_right 0 Bφ)) (abs_nonneg _)
      refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hBφ'0)
      have hrew : (∑ m ∈ Finset.Icc (s + 1 - r).toNat p, |maPrincipalDet q θ t (r + (m : ℤ))|) =
          ∑ j ∈ Finset.Icc 1 (r + (p : ℤ) - s).toNat, |maPrincipalDet q θ t (s + (j : ℤ))| :=
        Finset.sum_nbij' (fun m ↦ (r + (m : ℤ) - s).toNat) (fun j ↦ (s + (j : ℤ) - r).toNat)
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
            by have := Finset.mem_Icc.mp hm; omega⟩)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
            by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega)
          (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
          (fun m hm ↦ by have := Finset.mem_Icc.mp hm; congr 2; omega)
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ ↦ abs_nonneg _)
    calc ‖∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
            obsArMaHessenbergCoeff q p θ φ s t r • toLpOrZero μ (y r)‖
      _ ≤ ∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
            |obsArMaHessenbergCoeff q p θ φ s t r| * ‖toLpOrZero μ (y r)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ _r ∈ Finset.Icc (s + 1 - (p : ℤ)) s, S * Real.sqrt B :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul (hcoeff r hr) (hnorm_y r) (norm_nonneg _)
            (mul_nonneg hBφ'0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      _ = (p : ℝ) * (Bφ' * Real.sqrt B) *
            ∑ j ∈ Finset.Icc 1 p, |maPrincipalDet q θ t (s + (j : ℤ))| := by
          rw [Finset.sum_const, Int.card_Icc, show (s + 1 - (s + 1 - (p : ℤ))).toNat = p by omega,
            nsmul_eq_mul]; dsimp [S]; ring
  have hlim : Tendsto (fun s : ℤ ↦ (p : ℝ) * (Bφ' * Real.sqrt B) *
      ∑ j ∈ Finset.Icc 1 p, |maPrincipalDet q θ t (s + (j : ℤ))|) atBot (nhds 0) := by
    have h0 : (p : ℝ) * (Bφ' * Real.sqrt B) * (∑ _j ∈ Finset.Icc 1 p, (0 : ℝ)) = 0 := by simp
    rw [← h0]; refine (tendsto_finsetSum (Finset.Icc 1 p) fun j _ ↦ ?_).const_mul _
    have hsh : Tendsto (fun s : ℤ ↦ s + (j : ℤ)) atBot atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b - (j : ℤ), fun s hs ↦ by omega⟩
    simpa only [Function.comp_def, abs_zero] using
      (continuous_abs.tendsto 0).comp ((habsθ.tendsto_atBot_zero t).comp hsh)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound

/-- **Invertibility of causal DTV-ARMA($p, q$) processes** (repaired with $L^2$-boundedness of
$y$): under `HasAbsSummableGreen p φ`, `HasAbsSummableMAGreen q θ`, bounded $\phi, \theta, \varphi$,
`IsInnovationProcess ε σSq μ`, and $L^2$-boundedness of `woldCramerProcess`, both the
observation series in `Lp ℝ 2 μ` and the drift series in `ℝ` converge absolutely, their difference
equals `toLpOrZero μ (ε t)` in `Lp ℝ 2 μ` (and a.e.), and `ε` solves the inverted equation a.e. -/
theorem theorem_invertibility (habs : HasAbsSummableGreen p φ) (habsθ : HasAbsSummableMAGreen q θ)
    {Bd Bφ Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B)
    (t : ℤ) :
    Summable (fun n : ℕ ↦
      ‖arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))‖) ∧
    Summable (fun n : ℕ ↦
      arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))) ∧
    Summable (fun n : ℕ ↦ |maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))|) ∧
    toLpOrZero μ (ε t) =
      (∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))) -
      (∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) • constOneLp μ ∧
    (ε t =ᵐ[μ] fun ω ↦
      ((∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ) ω -
      ∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) ∧
    (ε t =ᵐ[μ] fun ω ↦
      woldCramerProcess p q φ θ drift ε μ t ω - drift t -
        (∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω) -
        ∑ m ∈ Finset.Icc 1 p, φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω) := by
  obtain ⟨B, hB⟩ := hyB
  have hy_norm : ∀ r : ℤ, ‖woldCramerLp p q φ θ drift ε μ r‖ ≤ Real.sqrt B := fun r ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_Lp_eq_integral_sq]; exact Real.sqrt_le_sqrt (hB r)
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hy_norm _) (abs_nonneg _))
      ((summable_abs_arMaHessenbergCoeff habsθ hφ t).1.mul_right (Real.sqrt B))
  have hLp_sum := hnorm_sum.of_norm
  have hdrift_abs := summable_abs_maPrincipalDet_mul_drift habsθ hd t
  have hsol := solvesDTVARMA_woldCramerProcess habs hd hθ hε
  have hhom_lim : Tendsto (fun s : ℤ ↦ ∑ l ∈ Finset.Icc 1 q,
      fundamentalSol q (fun j k ↦ -θ j k) l t s • toLpOrZero μ (ε (s + 1 - (l : ℤ))))
      atBot (nhds 0) := by
    obtain ⟨M, _, hM⟩ := hε.exists_sigmaSq_bound
    have hnorm_ε : ∀ r : ℤ, ‖toLpOrZero μ (ε r)‖ ≤ Real.sqrt M := fun r ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), hε.norm_sq_toLp r]; exact Real.sqrt_le_sqrt (hM r).2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ s : ℤ, ‖∑ l ∈ Finset.Icc 1 q,
          fundamentalSol q (fun j k ↦ -θ j k) l t s • toLpOrZero μ (ε (s + 1 - (l : ℤ)))‖ ≤
        Real.sqrt M * ∑ l ∈ Finset.Icc 1 q, |fundamentalSol q (fun j k ↦ -θ j k) l t s| := fun s ↦
      (norm_sum_le _ _).trans (by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun _ _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hnorm_ε _) (abs_nonneg _))
    have hlim : Tendsto (fun s : ℤ ↦ Real.sqrt M *
        ∑ l ∈ Finset.Icc 1 q, |fundamentalSol q (fun j k ↦ -θ j k) l t s|) atBot (nhds 0) := by
      have h0 : Real.sqrt M * (∑ _l ∈ Finset.Icc 1 q, (0 : ℝ)) = 0 := by simp
      rw [← h0]; refine (tendsto_finsetSum (Finset.Icc 1 q) fun l hl ↦ ?_).const_mul _
      have hnegθ : ∀ j ∈ Finset.Icc 1 q, ∃ C : ℝ, ∀ r : ℤ, |-θ j r| ≤ C := fun j hj ↦
        ⟨Bθ, fun r ↦ by rw [abs_neg]; exact hθ j hj r⟩
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp
        (tendsto_fundamentalSol_atBot_zero hnegθ
          (hasAbsSummableMAGreen_iff_hasAbsSummableGreen.mp habsθ).tendsto_atBot_zero t hl)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ norm_nonneg _) hbound
  have hdrift_lim : Tendsto (fun s : ℤ ↦
      (∑ r ∈ Finset.Icc (s + 1) t, maPrincipalDet q θ t r * drift r) • constOneLp μ)
      atBot (nhds ((∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) •
        constOneLp μ)) := by
    rw [tendsto_atBot_iff_tendsto_nat_sub _ t]
    simp_rw [finset_sum_Icc_eq_range t _ (fun r ↦ maPrincipalDet q θ t r * drift r)]
    exact hdrift_abs.of_abs.hasSum.tendsto_sum_nat.smul_const (constOneLp μ)
  have hobs_lim : Tendsto (fun s : ℤ ↦
      ∑ r ∈ Finset.Icc (s + 1) t, arMaHessenbergCoeff q p θ φ t r •
        woldCramerLp p q φ θ drift ε μ r)
      atBot (nhds (∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ)))) := by
    rw [tendsto_atBot_iff_tendsto_nat_sub _ t]
    simp_rw [finset_sum_Icc_eq_range t _
      (fun r ↦ arMaHessenbergCoeff q p θ φ t r • woldCramerLp p q φ θ drift ε μ r)]
    exact hLp_sum.hasSum.tendsto_sum_nat
  have htail_lim : Tendsto (fun s : ℤ ↦ ∑ r ∈ Finset.Icc (s + 1 - (p : ℤ)) s,
      obsArMaHessenbergCoeff q p θ φ s t r • woldCramerLp p q φ θ drift ε μ r) atBot (nhds 0) := by
    simpa only [toLpOrZero_woldCramerProcess] using
      tendsto_obsArMa_tail_L2_zero habsθ hφ (memLp_woldCramerProcess p q φ θ drift ε μ) hB t
  have hLp_eq : toLpOrZero μ (ε t) =
      (∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))) -
      (∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) • constOneLp μ := by
    have htot : Tendsto (fun _ : ℤ ↦ toLpOrZero μ (ε t)) atBot
        (nhds ((0 - (∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) •
            constOneLp μ) +
          (∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
            woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))) + 0)) := by
      refine (((hhom_lim.sub hdrift_lim).add hobs_lim).add htail_lim).congr' ?_
      filter_upwards [eventually_lt_atBot t] with s hst
      have hrep := dual_arma_explicit_rep_Lp hε (memLp_woldCramerProcess p q φ θ drift ε μ) hsol hst
      simp only [toLpOrZero_woldCramerProcess] at hrep; exact hrep.symm
    rw [tendsto_nhds_unique tendsto_const_nhds htot]; abel
  have hae_eq : ε t =ᵐ[μ] fun ω ↦
      ((∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ) ω -
      ∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ)) := by
    set S : Lp ℝ 2 μ := ∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
      woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))
    set d : ℝ := ∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))
    filter_upwards [coeFn_toLpOrZero_of_memLp (hε.memLp t), Lp.coeFn_sub S (d • constOneLp μ),
      Lp.coeFn_smul d (constOneLp μ), coeFn_constOneLp μ] with ω hεw hsub hsm h1
    rw [← hεw, hLp_eq, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, mul_one]
  have heps_sol : ε t =ᵐ[μ] fun ω ↦
      woldCramerProcess p q φ θ drift ε μ t ω - drift t -
        (∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω) -
        ∑ m ∈ Finset.Icc 1 p, φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω := by
    filter_upwards [hsol t] with ω hω; simp only [maProcess_apply] at hω; linarith
  exact ⟨hnorm_sum, hLp_sum, hdrift_abs, hLp_eq, hae_eq, heps_sol⟩

/-- **Invertibility under uniform Green-function summability**: `HasUniformAbsSummableGreen p φ`
automatically supplies both bounded AR coefficients and $L^2$-boundedness of `woldCramerProcess`.
-/
theorem corollary_invertibility_of_uniform (hunif : HasUniformAbsSummableGreen p φ)
    (habsθ : HasAbsSummableMAGreen q θ) {Bd Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (t : ℤ) :
    Summable (fun n : ℕ ↦
      ‖arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))‖) ∧
    Summable (fun n : ℕ ↦
      arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))) ∧
    Summable (fun n : ℕ ↦ |maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))|) ∧
    toLpOrZero μ (ε t) =
      (∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ))) -
      (∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) • constOneLp μ ∧
    (ε t =ᵐ[μ] fun ω ↦
      ((∑' n : ℕ, arMaHessenbergCoeff q p θ φ t (t - (n : ℤ)) •
        woldCramerLp p q φ θ drift ε μ (t - (n : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ) ω -
      ∑' n : ℕ, maPrincipalDet q θ t (t - (n : ℤ)) * drift (t - (n : ℤ))) ∧
    (ε t =ᵐ[μ] fun ω ↦
      woldCramerProcess p q φ θ drift ε μ t ω - drift t -
        (∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω) -
        ∑ m ∈ Finset.Icc 1 p, φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω) := by
  classical
  have hφ_each := hunif.arCoeff_bounded
  have hφ_unif : ∃ Bφ : ℝ, ∀ m ∈ Finset.Icc 1 p, ∀ r : ℤ, |φ m r| ≤ Bφ := by
    by_cases hp : p = 0
    · subst hp; exact ⟨0, fun m hm ↦ by simp at hm⟩
    · have h1p : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      choose C hC using fun m : {m // m ∈ Finset.Icc 1 p} ↦ hφ_each m.1 m.2
      exact ⟨Finset.univ.sup' ⟨⟨1, h1p⟩, Finset.mem_univ _⟩ C, fun m hm r ↦
        (hC ⟨m, hm⟩ r).trans (Finset.le_sup' C (Finset.mem_univ ⟨m, hm⟩))⟩
  obtain ⟨Bφ, hφ⟩ := hφ_unif
  exact theorem_invertibility hunif.1 habsθ hd hφ hθ hε
    (woldCramerProcess_L2_bounded hunif hd hθ hε) t

end InvertibilityTheorems

/-! ### 1b. Counterexample to Unguarded Theorem 5 Without $L^2$-Boundedness -/

section CounterexampleInvertibility

private def ceInvIdx : ℕ → ℕ
  | 0 => 0
  | m + 1 => ceInvIdx m + 4 ^ (ceInvIdx m + 1)

private lemma strictMono_ceInvIdx : StrictMono ceInvIdx :=
  strictMono_nat_of_lt_succ fun m ↦ by dsimp [ceInvIdx]; exact lt_add_of_pos_right _ (by positivity)

private noncomputable def ceInvWeight (j : ℕ) : ℝ := by
  classical
  exact if ∃ m : ℕ, j = ceInvIdx m then (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) else 1

private noncomputable def ceInvPhi (r : ℤ) : ℝ :=
  if r ≤ 0 then ceInvWeight (-r).toNat else 1 / 2

private noncomputable def ceInvTheta (l : ℕ) (_ : ℤ) : ℝ :=
  if l = 1 then (1 / 2 : ℝ) else 0

private lemma ceInvWeight_bounds (j : ℕ) : 0 < ceInvWeight j ∧ ceInvWeight j ≤ 1 := by
  classical
  dsimp [ceInvWeight]; split_ifs
  · have hp : (1 / 4 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by positivity, by linarith⟩
  · exact ⟨zero_lt_one, le_rfl⟩

private lemma ceInvPhi_bounds (r : ℤ) : 0 < ceInvPhi r ∧ ceInvPhi r ≤ 1 := by
  dsimp [ceInvPhi]; split_ifs
  · exact ceInvWeight_bounds _
  · constructor <;> norm_num

private lemma principalDet_ceInvPhi_pos (t s : ℤ) (hst : s ≤ t) :
    0 < principalDet 1 (fun _ ↦ ceInvPhi) t s := by
  rw [principalDet_arOne _ hst]; exact Finset.prod_pos fun r _ ↦ (ceInvPhi_bounds r).1

private lemma principalDet_ceInvPhi_mul (t u s : ℤ) (hsu : s ≤ u) (hut : u ≤ t) :
    principalDet 1 (fun _ ↦ ceInvPhi) t s =
      principalDet 1 (fun _ ↦ ceInvPhi) t u * principalDet 1 (fun _ ↦ ceInvPhi) u s := by
  rw [principalDet_arOne _ (hsu.trans hut), principalDet_arOne _ hut, principalDet_arOne _ hsu,
    show Finset.Icc (s + 1) t = Finset.Icc (u + 1) t ∪ Finset.Icc (s + 1) u from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega)]

private lemma principalDet_ceInvPhi_neg_eq_prod (ℓ k : ℕ) :
    principalDet 1 (fun _ ↦ ceInvPhi) (-(ℓ : ℤ)) (-(ℓ : ℤ) - (k : ℤ)) =
      ∏ j ∈ Finset.Ico ℓ (ℓ + k), ceInvWeight j := by
  rw [principalDet_arOne _ (by omega)]
  refine Finset.prod_nbij' (fun r ↦ (-r).toNat) (fun j ↦ -(j : ℤ))
    (fun r hr ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
      by have := Finset.mem_Ico.mp hj; omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun j _ ↦ by omega) (fun r hr ↦ by
      have hr2 : r ≤ 0 := by have := (Finset.mem_Icc.mp hr).2; omega
      dsimp [ceInvPhi]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr2))

private lemma prod_ceInvWeight_block_le (m k : ℕ) (hk : ceInvIdx m < k) :
    ∏ j ∈ Finset.range k, ceInvWeight j ≤
      (1 / 2 : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (ceInvIdx m + 1) := by
  classical
  let S : Finset ℕ := (Finset.range (m + 1)).image ceInvIdx
  have hSsub : S ⊆ Finset.range k := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (lt_of_le_of_lt
      (strictMono_ceInvIdx.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hk)
  have hsplit : ∏ j ∈ Finset.range k, ceInvWeight j =
      (∏ j ∈ S, ceInvWeight j) * ∏ j ∈ Finset.range k \ S, ceInvWeight j :=
    (Finset.prod_sdiff hSsub).symm.trans (mul_comm _ _)
  have hrest : ∏ j ∈ Finset.range k \ S, ceInvWeight j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (ceInvWeight_bounds j).1.le) fun j _ ↦ (ceInvWeight_bounds j).2
  have hSpos : 0 ≤ ∏ j ∈ S, ceInvWeight j :=
    Finset.prod_nonneg fun j _ ↦ (ceInvWeight_bounds j).1.le
  have hSle : ∏ j ∈ S, ceInvWeight j ≤ (1 / 2 : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (ceInvIdx m + 1) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ strictMono_ceInvIdx.injective h), Finset.prod_range_succ]
    have hpref : ∏ i ∈ Finset.range m, ceInvWeight (ceInvIdx i) ≤ (1 / 2 : ℝ) ^ m := by
      calc ∏ i ∈ Finset.range m, ceInvWeight (ceInvIdx i)
        _ ≤ ∏ _i ∈ Finset.range m, (1 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (ceInvWeight_bounds _).1.le) fun i _ ↦ by
              dsimp [ceInvWeight]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨i, rfl⟩)]
              have hp : (1 / 4 : ℝ) ^ (ceInvIdx i + 1) ≤ 1 :=
                pow_le_one₀ (by norm_num) (by norm_num)
              linarith
        _ = (1 / 2 : ℝ) ^ m := by rw [Finset.prod_const, Finset.card_range]
    have hlast : ceInvWeight (ceInvIdx m) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (ceInvIdx m + 1) := by
      dsimp [ceInvWeight]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨m, rfl⟩)
    rw [hlast, pow_succ]
    calc _ ≤ (1 / 2 : ℝ) ^ m * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (ceInvIdx m + 1)) :=
          mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = _ := by ring
  rw [hsplit]
  exact ((mul_le_mul_of_nonneg_left hrest hSpos).trans_eq (mul_one _)).trans hSle

private lemma hasAbsSummableGreen_ceInvPhi : HasAbsSummableGreen 1 (fun _ ↦ ceInvPhi) := by
  have hzero_prod : ∀ k : ℕ, principalDet 1 (fun _ ↦ ceInvPhi) 0 (0 - (k : ℤ)) =
      ∏ j ∈ Finset.range k, ceInvWeight j := fun k ↦ by
    simpa only [Nat.cast_zero, neg_zero, zero_add, Nat.Ico_zero_eq_range] using
      principalDet_ceInvPhi_neg_eq_prod 0 k
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range (ceInvIdx n + 1), |principalDet 1 (fun _ ↦ ceInvPhi) 0 (0 - (k : ℤ))| ≤
        1 + ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) := by
    intro n; induction n with
    | zero =>
      simp only [ceInvIdx, zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
        Finset.sum_empty, add_zero, Nat.cast_zero, sub_zero, principalDet_self, abs_one, le_rfl]
    | succ n ih =>
      have hle_idx : ceInvIdx n ≤ ceInvIdx (n + 1) := (strictMono_ceInvIdx (Nat.lt_succ_self n)).le
      rw [show Finset.range (ceInvIdx (n + 1) + 1) =
            Finset.range (ceInvIdx n + 1) ∪ Finset.Ioc (ceInvIdx n) (ceInvIdx (n + 1)) from by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega),
        Finset.sum_range_succ (fun m ↦ (1 / 2 : ℝ) ^ (m + 1)), ← add_assoc]
      refine add_le_add ih ?_
      have hblock : ∑ k ∈ Finset.Ioc (ceInvIdx n) (ceInvIdx (n + 1)),
            |principalDet 1 (fun _ ↦ ceInvPhi) 0 (0 - (k : ℤ))| ≤
          ∑ _k ∈ Finset.Ioc (ceInvIdx n) (ceInvIdx (n + 1)),
            (1 / 2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (ceInvIdx n + 1) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [hzero_prod, abs_of_pos (Finset.prod_pos fun j _ ↦ (ceInvWeight_bounds j).1)]
          exact prod_ceInvWeight_block_le n k (Finset.mem_Ioc.mp hk).1
      refine hblock.trans_eq ?_
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
        show ceInvIdx (n + 1) - ceInvIdx n = 4 ^ (ceInvIdx n + 1) from
          Nat.add_sub_cancel_left (ceInvIdx n) (4 ^ (ceInvIdx n + 1))]
      push_cast
      have hcancel : (4 : ℝ) ^ (ceInvIdx n + 1) * (1 / 4 : ℝ) ^ (ceInvIdx n + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc _ = (1 / 2 : ℝ) ^ (n + 1) *
            ((4 : ℝ) ^ (ceInvIdx n + 1) * (1 / 4 : ℝ) ^ (ceInvIdx n + 1)) := by ring
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [hcancel, mul_one]
  have h0 : Summable (fun k : ℕ ↦ |principalDet 1 (fun _ ↦ ceInvPhi) 0 (0 - (k : ℤ))|) := by
    refine summable_of_sum_range_le (c := 2) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at h; exact h
    have hsum_le : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      rw [show (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1)) =
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']]
      linarith [(hgeom.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans_eq
        hgeom.tsum_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ_of_le (strictMono_ceInvIdx.id_le N)))
      (fun _ _ _ ↦ abs_nonneg _)).trans ((hpart N).trans (by linarith))
  intro t
  rcases le_or_gt t 0 with ht | ht
  · have hpos := principalDet_ceInvPhi_pos 0 t ht
    have hrew : (fun n : ℕ ↦ |principalDet 1 (fun _ ↦ ceInvPhi) t (t - (n : ℤ))|) =
        fun n : ℕ ↦ (principalDet 1 (fun _ ↦ ceInvPhi) 0 t)⁻¹ *
          |principalDet 1 (fun _ ↦ ceInvPhi) 0 (0 - ((n + (-t).toNat : ℕ) : ℤ))| :=
      funext fun n ↦ by
        rw [show (0 : ℤ) - ((n + (-t).toNat : ℕ) : ℤ) = t - (n : ℤ) by omega,
          principalDet_ceInvPhi_mul 0 t (t - (n : ℤ)) (by omega) ht, abs_mul,
          abs_of_pos hpos, inv_mul_cancel_left₀ hpos.ne']
    rw [hrew]; exact (h0.comp_injective (add_left_injective (-t).toNat)).mul_left _
  · rw [← summable_nat_add_iff t.toNat]
    have hrew : (fun n : ℕ ↦ |principalDet 1 (fun _ ↦ ceInvPhi) t (t - ((n + t.toNat : ℕ) : ℤ))|) =
        fun n : ℕ ↦ |principalDet 1 (fun _ ↦ ceInvPhi) t 0| *
          |principalDet 1 (fun _ ↦ ceInvPhi) 0 (0 - (n : ℤ))| := funext fun n ↦ by
      rw [principalDet_ceInvPhi_mul t 0 (t - ((n + t.toNat : ℕ) : ℤ)) (by omega) ht.le, abs_mul,
        show t - ((n + t.toNat : ℕ) : ℤ) = 0 - (n : ℤ) by omega]
    rw [hrew]; exact h0.mul_left _

private lemma maPrincipalDet_ceInvTheta (t : ℤ) (n : ℕ) :
    maPrincipalDet 1 ceInvTheta t (t - (n : ℤ)) = (-1 / 2 : ℝ) ^ n := by
  rw [maPrincipalDet_def, principalDet_arOne _ (by omega)]
  have hcongr : ∏ r ∈ Finset.Icc (t - (n : ℤ) + 1) t, (-ceInvTheta 1 r) =
      ∏ _r ∈ Finset.Icc (t - (n : ℤ) + 1) t, (-1 / 2 : ℝ) :=
    Finset.prod_congr rfl fun _ _ ↦ by dsimp [ceInvTheta]; norm_num
  rw [hcongr, Finset.prod_const, Int.card_Icc, show (t + 1 - (t - (n : ℤ) + 1)).toNat = n by omega]

private lemma hasAbsSummableMAGreen_ceInvTheta : HasAbsSummableMAGreen 1 ceInvTheta := by
  intro t
  have hrew : (fun n : ℕ ↦ |maPrincipalDet 1 ceInvTheta t (t - (n : ℤ))|) =
      fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := funext fun n ↦ by
    rw [maPrincipalDet_ceInvTheta, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  rw [hrew]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- **Counterexample to unguarded Theorem 5 without $L^2$-boundedness of $y$**: on
$(\mathbb{Z} \to \mathrm{Bool})$ with the unit-variance Rademacher innovation process, there
exists a bounded strictly positive AR(1) coefficient $\phi_1(r) \in (0, 1]$ satisfying pointwise
backward absolute summability `HasAbsSummableGreen 1 (fun _ ↦ φ)`, paired with constant
$\theta_1(r) = 1/2$ (which satisfies `HasAbsSummableMAGreen 1 θ`) and zero drift, for which the
invertibility series $\sum_{n=0}^\infty \vartheta_1(0, -n)\, y_{-n}$ diverges in `Lp ℝ 2 μ`. -/
theorem not_summable_invertibility_of_hasAbsSummableGreen :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let θ : ℕ → ℤ → ℝ := fun l _ ↦ if l = 1 then 1 / 2 else 0
    ∃ φ : ℤ → ℝ,
      (∀ r : ℤ, 0 < φ r ∧ φ r ≤ 1) ∧
      HasAbsSummableGreen 1 (fun _ ↦ φ) ∧
      HasAbsSummableMAGreen 1 θ ∧
      ¬ Summable (fun n : ℕ ↦
        arMaHessenbergCoeff 1 1 θ (fun _ ↦ φ) 0 (0 - (n : ℤ)) •
          woldCramerLp 1 1 (fun _ ↦ φ) θ (fun _ ↦ 0) rademacherCoordProcess μ (0 - (n : ℤ))) := by
  intro μ θ
  have hθ_eq : θ = ceInvTheta := rfl
  refine ⟨ceInvPhi, ceInvPhi_bounds, hasAbsSummableGreen_ceInvPhi,
    hθ_eq ▸ hasAbsSummableMAGreen_ceInvTheta, fun hsum ↦ ?_⟩
  have hε := isInnovationProcess_rademacherCoordProcess
  have hθB : ∀ l ∈ Finset.Icc 1 1, ∀ r : ℤ, |ceInvTheta l r| ≤ (1 / 2 : ℝ) := fun l hl _ ↦ by
    obtain rfl : l = 1 := by simp only [Finset.mem_Icc] at hl; omega
    dsimp [ceInvTheta]; norm_num
  have hcoeff_ge : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) ^ n ≤
        |arMaHessenbergCoeff 1 1 ceInvTheta (fun _ ↦ ceInvPhi) 0 (0 - (n : ℤ))| := by
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [arMaHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton,
      show (0 : ℤ) - ((k + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = 0 - (k : ℤ) by push_cast; ring,
      maPrincipalDet_ceInvTheta 0 (k + 1), maPrincipalDet_ceInvTheta 0 k, pow_succ (-1 / 2 : ℝ) k]
    have hfac : (-1 / 2 : ℝ) ^ k * (-1 / 2) - (-1 / 2 : ℝ) ^ k * ceInvPhi (0 - (k : ℤ)) =
        (-1 / 2 : ℝ) ^ k * (-1 / 2 - ceInvPhi (0 - (k : ℤ))) := by ring
    rw [hfac, abs_mul, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, pow_succ (1 / 2 : ℝ) k]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hpos := (ceInvPhi_bounds (0 - (k : ℤ))).1
    rw [abs_of_neg (by linarith)]; linarith
  have hnorm_ge : ∀ m : ℕ, (2 : ℝ) ^ (ceInvIdx m + 1) ≤
      ‖woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0)
        rademacherCoordProcess μ (0 - ((ceInvIdx m + 1 : ℕ) : ℤ))‖ := by
    intro m; set n : ℕ := ceInvIdx m + 1
    have hdet0 : woldCramerDet 1 (fun _ ↦ ceInvPhi) (fun _ ↦ 0) (0 - (n : ℤ)) = 0 := by
      simp [woldCramerDet_def]
    have hyLp : woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0)
        rademacherCoordProcess μ (0 - (n : ℤ)) =
        woldCramerRandLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta
          rademacherCoordProcess μ (0 - (n : ℤ)) := by
      rw [woldCramerLp_def, hdet0, toLpOrZero_const_eq_smul, zero_smul, zero_add]
    have hsq := summable_sq_maHessenbergCoeff_mul_sigmaSq hasAbsSummableGreen_ceInvPhi hθB hε
      (0 - (n : ℤ))
    have hnorm_sq : ‖woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0)
        rademacherCoordProcess μ (0 - (n : ℤ))‖ ^ 2 ≥ (4 : ℝ) ^ n := by
      rw [hyLp, woldCramerRandLp_def, hε.norm_sq_tsum_smul_toLp (fun _ _ h ↦ by omega) hsq]
      refine le_trans ?_ (hsq.sum_le_tsum (Finset.range (4 ^ n)) fun _ _ ↦ by positivity)
      have hterm1 : ∀ k ∈ Finset.range (4 ^ n), (1 : ℝ) ≤
          (maHessenbergCoeff 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (0 - (n : ℤ))
            (0 - (n : ℤ) - (k : ℤ))) ^ 2 * 1 := fun k hk ↦ by
        have hklt : k < 4 ^ n := Finset.mem_range.mp hk
        have hp1 : principalDet 1 (fun _ ↦ ceInvPhi) (0 - (n : ℤ)) (0 - (n : ℤ) - (k : ℤ)) = 1 := by
          rw [zero_sub, principalDet_ceInvPhi_neg_eq_prod]
          refine Finset.prod_eq_one fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          have hnot : ¬ ∃ i : ℕ, j = ceInvIdx i := by
            rintro ⟨i, rfl⟩
            have hstep : ceInvIdx (m + 1) = ceInvIdx m + 4 ^ n := rfl
            have hi1 : m < i := strictMono_ceInvIdx.lt_iff_lt.mp (by omega)
            have hi2 : i < m + 1 := strictMono_ceInvIdx.lt_iff_lt.mp (by omega)
            omega
          classical
          dsimp [ceInvWeight]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
        have hp2_nonneg : 0 ≤ principalDet 1 (fun _ ↦ ceInvPhi) (0 - (n : ℤ))
            (0 - (n : ℤ) - (k : ℤ) + ((1 : ℕ) : ℤ)) *
            ceInvTheta 1 (0 - (n : ℤ) - (k : ℤ) + ((1 : ℕ) : ℤ)) := by
          dsimp [ceInvTheta]
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [principalDet_of_lt _ _ (by omega), zero_mul]
          · exact mul_nonneg (principalDet_ceInvPhi_pos _ _ (by omega)).le (by norm_num)
        have hma_ge : 1 ≤ maHessenbergCoeff 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (0 - (n : ℤ))
            (0 - (n : ℤ) - (k : ℤ)) := by
          rw [maHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton, hp1]; linarith
        rw [mul_one]; nlinarith
      calc (4 : ℝ) ^ n = ∑ _k ∈ Finset.range (4 ^ n), (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
        _ ≤ _ := Finset.sum_le_sum hterm1
    have h4eq : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4eq] at hnorm_sq
    nlinarith [norm_nonneg (woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0)
      rademacherCoordProcess μ (0 - (n : ℤ))), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  have hnorm_lim : Tendsto (fun m : ℕ ↦
      ‖arMaHessenbergCoeff 1 1 ceInvTheta (fun _ ↦ ceInvPhi) 0 (0 - ((ceInvIdx m + 1 : ℕ) : ℤ)) •
        woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0) rademacherCoordProcess μ
          (0 - ((ceInvIdx m + 1 : ℕ) : ℤ))‖) atTop (nhds 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ ceInvIdx m + 1) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N, fun m hm ↦
        Nat.le_succ_of_le (hm.trans (strictMono_ceInvIdx.id_le m))⟩
    have hsum' : Summable (fun n : ℕ ↦
        arMaHessenbergCoeff 1 1 ceInvTheta (fun _ ↦ ceInvPhi) 0 (0 - (n : ℤ)) •
          woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0)
            rademacherCoordProcess μ (0 - (n : ℤ))) := hsum
    exact (tendsto_zero_iff_norm_tendsto_zero.mp hsum'.tendsto_atTop_zero).comp hsub
  have hterm_ge_one : ∀ m : ℕ, (1 : ℝ) ≤
      ‖arMaHessenbergCoeff 1 1 ceInvTheta (fun _ ↦ ceInvPhi) 0 (0 - ((ceInvIdx m + 1 : ℕ) : ℤ)) •
        woldCramerLp 1 1 (fun _ ↦ ceInvPhi) ceInvTheta (fun _ ↦ 0) rademacherCoordProcess μ
          (0 - ((ceInvIdx m + 1 : ℕ) : ℤ))‖ := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs, ← show (1 / 2 : ℝ) ^ (ceInvIdx m + 1) *
      (2 : ℝ) ^ (ceInvIdx m + 1) = 1 from by rw [← mul_pow]; norm_num]
    exact mul_le_mul (hcoeff_ge (ceInvIdx m + 1) (Nat.succ_pos _)) (hnorm_ge m)
      (by positivity) (abs_nonneg _)
  linarith [ge_of_tendsto' hnorm_lim hterm_ge_one]

end CounterexampleInvertibility

end Invertibility

end Papers.arxiv_2110_06168
