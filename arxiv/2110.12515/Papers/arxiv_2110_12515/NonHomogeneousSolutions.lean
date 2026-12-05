module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail T. Huseynov, Nazim I. Mahmudov,
   "Perturbation theory and linear partial differential equations with delay", arXiv:2110.12515,
   https://arxiv.org/abs/2110.12515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12515.Defs
public import Papers.arxiv_2110_12515.ResolventAndConvolution
public import Papers.arxiv_2110_12515.FundamentalSolution

import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Invariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Non-Homogeneous Delay Evolution Equations (Theorem 15, Remark 16, Corollary 17, Eq. (53))

This module formalizes the non-homogeneous linear delay evolution equation results from Section 3
of Huseynov and Mahmudov (`arXiv:2110.12515`) under standard Lean axioms:
- **Superposition, classical-to-mild equivalence, and uniqueness**: `superposition_mild`,
  `superposition_classical`, `isMildNonHomSolution_unique`, `isClassicalNonHomSolution_toMild`,
  and `isClassicalNonHomSolution_unique`.
- **Particular-solution iterates and series**: `particularTerm`, `particularSeries`, and
  `particularTermDeriv`, together with continuity, norm bounds (`norm_particularTerm_le`,
  `norm_particularTerm_deriv_le`), and differentiability (`particularTerm_hasDerivWithinAt`).
- **Volterra equation `\eqref{special}` and Theorem 15**: `particularSeries_volterra`,
  `theorem15_particular_mild`, `theorem15_particular_classical`, and `theorem15_nonHom_classical`.
- **Remark 16, Corollary 17, and variation-of-constants formula `\eqref{last}`**:
  `particularTerm_succ_eq_reverse`, `corollary17_piecewise_particular_solution`,
  `particularTerm_eq_dysonTerm_conv`, and `particularSeries_eq_dysonSeries_conv`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2110_12515

/-- For `0 < τ` and any `t : ℝ`, there exists `N : ℕ` with `t < (N + 1) * τ`. -/
private theorem exists_nat_lt_succ_mul_nh {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∃ N : ℕ, t < ((N + 1 : ℕ) : ℝ) * τ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / τ)
  have h1 : t < (N : ℝ) * τ := (div_lt_iff₀ hτ).mp hN
  have h2 : (N : ℝ) * τ ≤ ((N + 1 : ℕ) : ℝ) * τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le
  exact ⟨N, by linarith⟩

/-- Continuity of a finite `Finset.range` sum of continuous functions. -/
private theorem continuous_range_sum {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → E} (n : ℕ) (hf : ∀ k < n, Continuous (f k)) :
    Continuous (fun t => ∑ k ∈ Finset.range n, f k t) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk => hf k (Nat.lt_succ_of_lt hk)).add (hf n (Nat.lt_succ_self n))

/-- `ContinuousOn` of a finite `Finset.range` sum of `ContinuousOn` functions. -/
private theorem continuousOn_range_sum {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℝ → E} {s : Set ℝ} (n : ℕ) (hf : ∀ k < n, ContinuousOn (f k) s) :
    ContinuousOn (fun t => ∑ k ∈ Finset.range n, f k t) s := by
  induction n with
  | zero => simpa using continuousOn_const
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk => hf k (Nat.lt_succ_of_lt hk)).add (hf n (Nat.lt_succ_self n))

/-- Interval integral of a finite `Finset.range` sum of interval-integrable functions. -/
private theorem intervalIntegral_range_sum_nh {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ → E} {a b : ℝ} (n : ℕ)
    (hf : ∀ k < n, IntervalIntegrable (f k) volume a b) :
    ∫ x in a..b, ∑ k ∈ Finset.range n, f k x = ∑ k ∈ Finset.range n, ∫ x in a..b, f k x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : ∀ k < n, IntervalIntegrable (f k) volume a b :=
      fun k hk => hf k (Nat.lt_succ_of_lt hk)
    have hsum_int : IntervalIntegrable (fun x => ∑ k ∈ Finset.range n, f k x) volume a b := by
      clear ih hf
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact (ihm fun k hk => hprev k (Nat.lt_succ_of_lt hk)).add (hprev m (Nat.lt_succ_self m))
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum_int (hf n (Nat.lt_succ_self n)), ih hprev]

/-- A function vanishing on `(a, b)` (for `a ≤ b`) is interval-integrable on `a..b` with
integral `0`. -/
private theorem intervalIntegrable_zero_of_eq_zero_Ioo_nh {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ s, a < s → s < b → f s = 0) :
    IntervalIntegrable f volume a b ∧ ∫ s in a..b, f s = 0 := by
  have hne : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
  have hae : (fun _ : ℝ => (0 : E)) =ᵐ[volume.restrict (Set.uIoc a b)] f := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
    filter_upwards [hne] with s hne hs using (h0 s hs.1 (lt_of_le_of_ne hs.2 hne)).symm
  refine ⟨(intervalIntegrable_const (c := (0 : E))).congr_ae hae, ?_⟩
  rw [intervalIntegral.integral_of_le hab,
    setIntegral_congr_ae measurableSet_Ioc
      (by filter_upwards [hne] with s hne hs using h0 s hs.1 (lt_of_le_of_ne hs.2 hne))]
  simp

/-- Elementary power integral `∫ s in a..t, (s - a)^k / k! = (t - a)^(k+1) / (k+1)!`. -/
private theorem integral_sub_pow_div_factorial (a t : ℝ) (k : ℕ) :
    ∫ s in a..t, (s - a) ^ k / (k.factorial : ℝ) =
      (t - a) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun u => u ^ k) a, sub_self, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-! ## Section 1: Superposition Principle, Classical-to-Mild, and Uniqueness -/

section SuperpositionAndUniqueness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Superposition principle (mild form)**: the sum of a mild homogeneous solution `u₀` with
initial history `φ` and a mild non-homogeneous solution `u₁` with zero initial history and forcing
`g` is a mild non-homogeneous solution with initial history `φ` and forcing `g`. -/
theorem superposition_mild [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} {φ g u₀ u₁ : ℝ → X}
    (hg : ContinuousOn g (Set.Ici 0))
    (hu₀ : IsMildNonHomSolution T A₁ τ φ 0 u₀)
    (hu₁ : IsMildNonHomSolution T A₁ τ 0 g u₁) :
    IsMildNonHomSolution T A₁ τ φ g (u₀ + u₁) where
  cont := hu₀.cont.add hu₁.cont
  init t h1 h2 := by
    simp only [Pi.add_apply, hu₀.init t h1 h2, hu₁.init t h1 h2, Pi.zero_apply, add_zero]
  volterra t ht := by
    have hshift : ∀ s ∈ Set.Icc (0 : ℝ) t, s - τ ∈ Set.Ici (-τ) := fun s hs => by
      change -τ ≤ s - τ; linarith [hs.1]
    have hint₀ : IntervalIntegrable
        (fun s => T.realOperator (t - s) (A₁ (u₀ (s - τ)) + 0)) volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        ((A₁.continuous.comp_continuousOn
          (hu₀.cont.comp (continuousOn_id.sub continuousOn_const) hshift)).add
            continuousOn_const)).intervalIntegrable_of_Icc ht
    have hint₁ : IntervalIntegrable
        (fun s => T.realOperator (t - s) (A₁ (u₁ (s - τ)) + g s)) volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        ((A₁.continuous.comp_continuousOn
          (hu₁.cont.comp (continuousOn_id.sub continuousOn_const) hshift)).add
            (hg.mono Set.Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht
    simp only [Pi.add_apply]
    rw [hu₀.volterra t ht, hu₁.volterra t ht]
    simp only [Pi.zero_apply, map_zero, zero_add]
    rw [add_assoc, ← intervalIntegral.integral_add hint₀ hint₁]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [add_zero, ← map_add, map_add A₁, add_assoc]

/-- **Superposition principle (classical form)**: the sum of a classical homogeneous solution `u₀`
with initial history `φ` and a classical non-homogeneous solution `u₁` with zero initial history
and forcing `g` is a classical non-homogeneous solution with initial history `φ` and forcing `g`.
-/
theorem superposition_classical
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} {φ g u₀ u₁ : ℝ → X}
    (hu₀ : IsClassicalNonHomSolution T A₁ τ φ 0 u₀)
    (hu₁ : IsClassicalNonHomSolution T A₁ τ 0 g u₁) :
    IsClassicalNonHomSolution T A₁ τ φ g (u₀ + u₁) where
  cont := hu₀.cont.add hu₁.cont
  init t h1 h2 := by
    simp only [Pi.add_apply, hu₀.init t h1 h2, hu₁.init t h1 h2, Pi.zero_apply, add_zero]
  mem_domain t ht := T.domain.add_mem (hu₀.mem_domain t ht) (hu₁.mem_domain t ht)
  hasDeriv t ht := by
    have hadd := (hu₀.hasDeriv t ht).add (hu₁.hasDeriv t ht)
    have hgen :
        T.generator ⟨u₀ t, by rw [T.generator_domain]; exact hu₀.mem_domain t ht⟩ +
          T.generator ⟨u₁ t, by rw [T.generator_domain]; exact hu₁.mem_domain t ht⟩ =
        T.generator ⟨(u₀ + u₁) t, by
          rw [T.generator_domain]
          exact T.domain.add_mem (hu₀.mem_domain t ht) (hu₁.mem_domain t ht)⟩ := by
      rw [← T.generator.map_add]; rfl
    have heq :
        (T.generator ⟨u₀ t, by rw [T.generator_domain]; exact hu₀.mem_domain t ht⟩ +
            A₁ (u₀ (t - τ)) + (0 : ℝ → X) t) +
          (T.generator ⟨u₁ t, by rw [T.generator_domain]; exact hu₁.mem_domain t ht⟩ +
            A₁ (u₁ (t - τ)) + g t) =
        T.generator ⟨(u₀ + u₁) t, by
            rw [T.generator_domain]
            exact T.domain.add_mem (hu₀.mem_domain t ht) (hu₁.mem_domain t ht)⟩ +
          A₁ ((u₀ + u₁) (t - τ)) + g t := by
      rw [← hgen, Pi.zero_apply, Pi.add_apply, map_add]; abel
    simpa only [heq] using hadd
  contDeriv := by
    refine (hu₀.contDeriv.add hu₁.contDeriv).congr fun t ht => ?_
    have hd₀ := (hu₀.hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hd₁ := (hu₁.hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hd := ((hu₀.hasDeriv t ht).add (hu₁.hasDeriv t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
    simp only [Pi.add_apply, hd₀, hd₁, hd]

/-- **Uniqueness of mild non-homogeneous solutions** on `[-τ, ∞)` by step-by-step induction on
intervals `[-τ, n * τ]`. -/
theorem isMildNonHomSolution_unique
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ g u v : ℝ → X}
    (hu : IsMildNonHomSolution T A₁ τ φ g u)
    (hv : IsMildNonHomSolution T A₁ τ φ g v) :
    ∀ t ≥ -τ, u t = v t := by
  have hstep : ∀ (n : ℕ) (t : ℝ), -τ ≤ t → t ≤ (n : ℝ) * τ → u t = v t := by
    intro n
    induction n with
    | zero =>
      intro t h1 h2
      simp only [Nat.cast_zero, zero_mul] at h2
      rw [hu.init t h1 h2, hv.init t h1 h2]
    | succ n ih =>
      intro t h1 h2
      by_cases ht : t ≤ 0
      · rw [hu.init t h1 ht, hv.init t h1 ht]
      · push Not at ht
        rw [hu.volterra t ht.le, hv.volterra t ht.le]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.le] at hs
        rw [ih (s - τ) (by linarith [hs.1]) (by push_cast at h2; linarith [hs.2])]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hstep n t ht ((div_lt_iff₀ hτ).mp hn).le

/-- Product rule for `s ↦ T.realOperator (t - s) (u s)` when `u` is a classical non-homogeneous
solution. -/
private theorem hasDerivAt_realOperator_sub_classical [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} {φ g u : ℝ → X} (hu : IsClassicalNonHomSolution T A₁ τ φ g u)
    {t s : ℝ} (hs0 : 0 < s) (hst : s < t) :
    HasDerivAt (fun r => T.realOperator (t - r) (u r))
      (T.realOperator (t - s) (A₁ (u (s - τ)) + g s)) s := by
  have hmem : u s ∈ T.domain := hu.mem_domain s hs0.le
  set D : X := T.generator ⟨u s, by rw [T.generator_domain]; exact hmem⟩ + A₁ (u (s - τ)) + g s
  have hUd : HasDerivAt u D s := (hu.hasDeriv s hs0.le).hasDerivAt (Ici_mem_nhds hs0)
  have hTd : HasDerivAt (fun r => T.realOperator (t - r) (u s))
      (-(T.realOperator (t - s) (T.generator ⟨u s, by rw [T.generator_domain]; exact hmem⟩)))
      s := by
    have h0 := (T.realOperator_hasDerivWithinAt_Ici ⟨u s, hmem⟩
      (sub_nonneg.mpr hst.le)).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hst))
    rw [T.realOperator_generator_map ⟨u s, hmem⟩] at h0
    simpa [Function.comp_def] using h0.scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  rw [hasDerivAt_iff_tendsto_slope]
  have hsub_t : Tendsto (fun r : ℝ => t - r) (𝓝[≠] s) (𝓝 (t - s)) :=
    ((continuous_const (y := t)).sub continuous_id).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hadd := (T.tendsto_realOperator_apply hsub_t (hasDerivAt_iff_tendsto_slope.mp hUd)).add
    (hasDerivAt_iff_tendsto_slope.mp hTd)
  rw [show T.realOperator (t - s) D +
      -(T.realOperator (t - s) (T.generator ⟨u s, by rw [T.generator_domain]; exact hmem⟩)) =
      T.realOperator (t - s) (A₁ (u (s - τ)) + g s) by
    simp only [D, map_add]; abel] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [slope_def_module, map_smul, map_sub, smul_sub]; abel

/-- Every classical non-homogeneous solution with continuous forcing `g` is a mild
non-homogeneous solution. -/
theorem isClassicalNonHomSolution_toMild [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 ≤ τ) {φ g u : ℝ → X}
    (hg : ContinuousOn g (Set.Ici 0))
    (hu : IsClassicalNonHomSolution T A₁ τ φ g u) :
    IsMildNonHomSolution T A₁ τ φ g u where
  cont := hu.cont
  init := hu.init
  volterra t ht := by
    set F : ℝ → X := fun s => T.realOperator (t - s) (u s)
    set f : ℝ → X := fun s => T.realOperator (t - s) (A₁ (u (s - τ)) + g s)
    have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
      T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hu.cont.mono fun s hs => by change -τ ≤ s; linarith [hs.1])
    have hf_int : IntervalIntegrable f volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        ((A₁.continuous.comp_continuousOn
          (hu.cont.comp (continuousOn_id.sub continuousOn_const) fun s hs => by
            change -τ ≤ s - τ; linarith [hs.1])).add
          (hg.mono Set.Icc_subset_Ici_self))).intervalIntegrable_of_Icc ht
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF_cont
      (fun s hs => hasDerivAt_realOperator_sub_classical T A₁ hu hs.1 hs.2) hf_int
    simp only [F, sub_self, sub_zero, T.realOperator_zero_apply,
      hu.init 0 (by linarith) le_rfl] at hI
    exact eq_add_of_sub_eq' hI.symm

/-- **Uniqueness of classical non-homogeneous solutions** on `[-τ, ∞)`. -/
theorem isClassicalNonHomSolution_unique [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ g u v : ℝ → X}
    (hg : ContinuousOn g (Set.Ici 0))
    (hu : IsClassicalNonHomSolution T A₁ τ φ g u)
    (hv : IsClassicalNonHomSolution T A₁ τ φ g v) :
    ∀ t ≥ -τ, u t = v t :=
  isMildNonHomSolution_unique T A₁ hτ
    (isClassicalNonHomSolution_toMild T A₁ hτ.le hg hu)
    (isClassicalNonHomSolution_toMild T A₁ hτ.le hg hv)

end SuperpositionAndUniqueness

/-! ## Section 2: Particular Solution Iterates `w_n(t, nτ)` and Series `u₁(t)` -/

section ParticularIterates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The particular-solution iterates $w_n(t, n\tau)\mathbf{1}_{t \ge n\tau}$:
- $w_0(t, 0) = \int_0^t \mathcal{T}(t - s) g(s)\,\mathrm{d}s$ for $t \ge 0$ (and $0$ for $t <
  0$),
- $w_{n+1}(t, (n+1)\tau) = \int_{(n+1)\tau}^t \mathcal{T}(t - s) A_1 w_n(s - \tau, n\tau)\,
\mathrm{d}s$ for $t \ge (n+1)\tau$ (and $0$ for $t < (n+1)\tau$). -/
def particularTerm (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) : ℕ → ℝ → X
  | 0, t => if t < 0 then 0 else ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g s)
  | n + 1, t =>
      if t < ((n + 1 : ℕ) : ℝ) * τ then 0
      else ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ)))

/-- Unfolding lemma for `particularTerm` at `n = 0`. -/
@[simp]
theorem particularTerm_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (t : ℝ) :
    particularTerm T A₁ τ g 0 t =
      if t < 0 then 0 else ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g s) := by rfl

/-- Unfolding lemma for `particularTerm` at `n + 1`. -/
theorem particularTerm_succ (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (n : ℕ) (t : ℝ) :
    particularTerm T A₁ τ g (n + 1) t =
      if t < ((n + 1 : ℕ) : ℝ) * τ then 0
      else ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ))) := by rfl

/-- `particularTerm` vanishes for `t < n * τ`. -/
theorem particularTerm_of_lt (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (n : ℕ) {t : ℝ} (ht : t < (n : ℝ) * τ) :
    particularTerm T A₁ τ g n t = 0 := by
  cases n with
  | zero => simp only [Nat.cast_zero, zero_mul] at ht; simp [particularTerm_zero, ht]
  | succ n => simp only [particularTerm_succ, ht, ite_true]

/-- `particularTerm` vanishes at `t = n * τ` for every `n : ℕ`. -/
theorem particularTerm_self (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (n : ℕ) :
    particularTerm T A₁ τ g n ((n : ℝ) * τ) = 0 := by
  cases n with
  | zero => simp [particularTerm_zero]
  | succ n =>
    rw [particularTerm_succ, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl _)),
      intervalIntegral.integral_same]

/-- `particularTerm` vanishes at `t = (n + 1) * τ`. -/
theorem particularTerm_succ_self (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (n : ℕ) :
    particularTerm T A₁ τ g (n + 1) (((n + 1 : ℕ) : ℝ) * τ) = 0 :=
  particularTerm_self T A₁ τ g (n + 1)

/-- For `t ≥ 0`, `particularTerm T A₁ τ g 0 t` coincides with `semigroupConv T g t`. -/
theorem particularTerm_zero_of_nonneg (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) {t : ℝ} (ht : 0 ≤ t) :
    particularTerm T A₁ τ g 0 t = semigroupConv T g t := by
  rw [particularTerm_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht)),
    semigroupConv_def]

/-- Shift identity expressing `particularTerm` at `n + 1` as a `semigroupConv` for `t ≥ (n+1)τ`.
-/
private theorem particularTerm_succ_eq_semigroupConv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) (g : ℝ → X) (n : ℕ) {t : ℝ} (ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t) :
    particularTerm T A₁ τ g (n + 1) t =
      semigroupConv T (fun r => A₁ (particularTerm T A₁ τ g n (r + (n : ℝ) * τ)))
        (t - ((n + 1 : ℕ) : ℝ) * τ) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  rw [particularTerm_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht)),
    semigroupConv_def]
  have hsub := intervalIntegral.integral_comp_add_right
    (f := fun s => T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ))))
    (a := (0 : ℝ)) (b := t - a) a
  simp only [zero_add, sub_add_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [show t - (r + a) = t - a - r by ring,
    show r + a - τ = r + (n : ℝ) * τ by simp only [a, Nat.cast_add, Nat.cast_one]; ring]

/-- Every iterate `particularTerm T A₁ τ g n` is continuous on all of `ℝ` whenever `g` is
continuous on `[0, ∞)`. -/
theorem continuous_particularTerm [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (n : ℕ) :
    Continuous (particularTerm T A₁ τ g n) := by
  induction n with
  | zero =>
    have hle : ContinuousOn (particularTerm T A₁ τ g 0) (Set.Iic 0) :=
      (continuousOn_const (c := (0 : X))).congr fun t ht => by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp
        · exact particularTerm_of_lt T A₁ τ g 0 (by simpa using hlt)
    have hge : ContinuousOn (particularTerm T A₁ τ g 0) (Set.Ici 0) :=
      (continuousOn_semigroupConv T hg).congr fun t ht =>
        particularTerm_zero_of_nonneg T A₁ τ g ht
    rw [← continuousOn_univ, ← show Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ by ext t; simp]
    exact hle.union_of_isClosed hge isClosed_Iic isClosed_Ici
  | succ n ih =>
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    have hle : ContinuousOn (particularTerm T A₁ τ g (n + 1)) (Set.Iic a) :=
      continuousOn_const.congr fun t ht => by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact particularTerm_succ_self T A₁ τ g n
        · exact particularTerm_of_lt T A₁ τ g (n + 1) hlt
    have hf_cont : ContinuousOn
        (fun r => A₁ (particularTerm T A₁ τ g n (r + (n : ℝ) * τ))) (Set.Ici 0) :=
      (A₁.continuous.comp (ih.comp (continuous_id.add continuous_const))).continuousOn
    have hge : ContinuousOn (particularTerm T A₁ τ g (n + 1)) (Set.Ici a) :=
      ((continuousOn_semigroupConv T hf_cont).comp (continuousOn_id.sub continuousOn_const)
        fun t ht => sub_nonneg.mpr ht).congr fun t ht =>
          particularTerm_succ_eq_semigroupConv T A₁ τ g n ht
    rw [← continuousOn_univ, ← show Set.Iic a ∪ Set.Ici a = Set.univ by ext t; simp]
    exact hle.union_of_isClosed hge isClosed_Iic isClosed_Ici

/-- Each iterate `particularTerm T A₁ τ g n` is continuous on `[n * τ, ∞)`. -/
theorem continuousOn_particularTerm_Ici [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (n : ℕ) :
    ContinuousOn (particularTerm T A₁ τ g n) (Set.Ici ((n : ℝ) * τ)) :=
  (continuous_particularTerm T A₁ τ hg n).continuousOn

/-- Each iterate `particularTerm T A₁ τ g (n + 1)` is globally continuous on `ℝ`. -/
theorem continuous_particularTerm_succ [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (n : ℕ) :
    Continuous (particularTerm T A₁ τ g (n + 1)) :=
  continuous_particularTerm T A₁ τ hg (n + 1)

/-- The particular solution series $u_1(t) = \sum_{n=0}^{\infty} w_n(t, n\tau)\mathbf{1}_{t \ge
n\tau}$ (zero for $t < 0$). -/
def particularSeries (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (t : ℝ) : X :=
  if t < 0 then 0 else ∑' n : ℕ, particularTerm T A₁ τ g n t

/-- Unfolding lemma for `particularSeries`. -/
theorem particularSeries_def (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) (t : ℝ) :
    particularSeries T A₁ τ g t =
      if t < 0 then 0 else ∑' n : ℕ, particularTerm T A₁ τ g n t := by rfl

/-- `particularSeries` vanishes for `t < 0`. -/
theorem particularSeries_of_neg (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g : ℝ → X) {t : ℝ} (ht : t < 0) :
    particularSeries T A₁ τ g t = 0 := by
  simp [particularSeries_def, ht]

/-- On `0 ≤ t ≤ (N + 1) * τ`, `particularSeries` truncates to the finite sum over
`Finset.range (N + 1)`. -/
theorem particularSeries_eq_sum (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (g : ℝ → X) (ht : 0 ≤ t) {N : ℕ}
    (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    particularSeries T A₁ τ g t =
      ∑ n ∈ Finset.range (N + 1), particularTerm T A₁ τ g n t := by
  rw [particularSeries_def, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rcases eq_or_lt_of_le hN with rfl | ht_lt
    · exact particularTerm_succ_self T A₁ τ g N
    · exact particularTerm_of_lt T A₁ τ g (N + 1) ht_lt
  · have hmul : ((N + 1 : ℕ) : ℝ) * τ < (n : ℝ) * τ :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hτ
    exact particularTerm_of_lt T A₁ τ g n (lt_of_le_of_lt hN hmul)

/-- On `t ≤ (N + 1) * τ` (including negative `t`), `particularSeries` equals the finite sum over
`Finset.range (N + 1)`. -/
private theorem particularSeries_eq_sum_all (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ t : ℝ} (hτ : 0 < τ) (g : ℝ → X) {N : ℕ}
    (hN : t ≤ ((N + 1 : ℕ) : ℝ) * τ) :
    particularSeries T A₁ τ g t =
      ∑ n ∈ Finset.range (N + 1), particularTerm T A₁ τ g n t := by
  by_cases ht : t < 0
  · rw [particularSeries_of_neg T A₁ τ g ht]
    exact (Finset.sum_eq_zero fun n _ => particularTerm_of_lt T A₁ τ g n
      (lt_of_lt_of_le ht (mul_nonneg (Nat.cast_nonneg n) hτ.le))).symm
  · exact particularSeries_eq_sum T A₁ hτ g (not_lt.mp ht) hN

/-- `particularSeries` vanishes at `t = 0`. -/
theorem particularSeries_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) {τ : ℝ} (hτ : 0 < τ) (g : ℝ → X) :
    particularSeries T A₁ τ g 0 = 0 := by
  rw [particularSeries_eq_sum T A₁ hτ g le_rfl (N := 0) (by simpa using hτ.le)]
  simp

/-- `particularSeries` is continuous on all of `ℝ` whenever `0 < τ` and `g` is continuous on
`[0, ∞)`. -/
theorem continuous_particularSeries [CompleteSpace X]
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) :
    Continuous (particularSeries T A₁ τ g) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul_nh hτ t
  have hcont_sum : ContinuousAt
      (fun r => ∑ n ∈ Finset.range (N + 1), particularTerm T A₁ τ g n r) t :=
    (continuous_range_sum (N + 1) fun n _ => continuous_particularTerm T A₁ τ hg n).continuousAt
  refine hcont_sum.congr ?_
  filter_upwards [Iio_mem_nhds hN] with r hr
  exact (particularSeries_eq_sum_all T A₁ hτ g hr.le).symm

end ParticularIterates

/-! ## Section 3: Norm Bounds, Derivatives, Volterra Equation `\eqref{special}`, and Theorem 15 -/

section Theorem15

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Derivative iterates $w_n^{\prime}(t, n\tau)\mathbf{1}_{t \ge n\tau}$:
- $w_0^{\prime}(t, 0) = \mathcal{T}(t) g(0) + \int_0^t \mathcal{T}(t - s) g'(s)\,\mathrm{d}s$
  for $t \ge 0$,
- $w_{n+1}^{\prime}(t, (n+1)\tau) = \int_{(n+1)\tau}^t \mathcal{T}(t - s) A_1
  w_n^{\prime}(s - \tau, n\tau)\,\mathrm{d}s$ for $t \ge (n+1)\tau$. -/
def particularTermDeriv (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g g' : ℝ → X) : ℕ → ℝ → X
  | 0, t =>
      if t < 0 then 0
      else T.realOperator t (g 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g' s)
  | n + 1, t =>
      if t < ((n + 1 : ℕ) : ℝ) * τ then 0
      else ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ)))

/-- Unfolding lemma for `particularTermDeriv` at `n = 0`. -/
@[simp]
theorem particularTermDeriv_zero (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g g' : ℝ → X) (t : ℝ) :
    particularTermDeriv T A₁ τ g g' 0 t =
      if t < 0 then 0
      else T.realOperator t (g 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g' s) := by rfl

/-- Unfolding lemma for `particularTermDeriv` at `n + 1`. -/
theorem particularTermDeriv_succ (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g g' : ℝ → X) (n : ℕ) (t : ℝ) :
    particularTermDeriv T A₁ τ g g' (n + 1) t =
      if t < ((n + 1 : ℕ) : ℝ) * τ then 0
      else ∫ s in (((n + 1 : ℕ) : ℝ) * τ)..t,
        T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ))) := by rfl

/-- `particularTermDeriv` vanishes for `t < n * τ`. -/
theorem particularTermDeriv_of_lt (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g g' : ℝ → X) (n : ℕ) {t : ℝ} (ht : t < (n : ℝ) * τ) :
    particularTermDeriv T A₁ τ g g' n t = 0 := by
  cases n with
  | zero => simp only [Nat.cast_zero, zero_mul] at ht; simp [particularTermDeriv_zero, ht]
  | succ n => simp only [particularTermDeriv_succ, ht, ite_true]

/-- `particularTermDeriv` at `n + 1` vanishes at `t = (n + 1) * τ`. -/
private theorem particularTermDeriv_succ_self
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (A₁ : X →L[ℝ] X) (τ : ℝ) (g g' : ℝ → X) (n : ℕ) :
    particularTermDeriv T A₁ τ g g' (n + 1) (((n + 1 : ℕ) : ℝ) * τ) = 0 := by
  rw [particularTermDeriv_succ, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl _)),
    intervalIntegral.integral_same]

/-- Shift identity expressing `particularTermDeriv` at `n + 1` as a `semigroupConv` for
`t ≥ (n + 1) * τ`. -/
private theorem particularTermDeriv_succ_eq_semigroupConv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) (g g' : ℝ → X) (n : ℕ) {t : ℝ} (ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t) :
    particularTermDeriv T A₁ τ g g' (n + 1) t =
      semigroupConv T (fun r => A₁ (particularTermDeriv T A₁ τ g g' n (r + (n : ℝ) * τ)))
        (t - ((n + 1 : ℕ) : ℝ) * τ) := by
  set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
  rw [particularTermDeriv_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht)),
    semigroupConv_def]
  have hsub := intervalIntegral.integral_comp_add_right
    (f := fun s => T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ))))
    (a := (0 : ℝ)) (b := t - a) a
  simp only [zero_add, sub_add_cancel] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [show t - (r + a) = t - a - r by ring,
    show r + a - τ = r + (n : ℝ) * τ by simp only [a, Nat.cast_add, Nat.cast_one]; ring]

variable [CompleteSpace X]

/-- Continuity of `particularTermDeriv T A₁ τ g g' n` on `[0, ∞)` when `g'` is continuous on
`[0, ∞)`. -/
private theorem continuousOn_particularTermDeriv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g g' : ℝ → X} (hg' : ContinuousOn g' (Set.Ici 0)) (n : ℕ) :
    ContinuousOn (particularTermDeriv T A₁ τ g g' n) (Set.Ici 0) := by
  induction n with
  | zero =>
    refine ((T.realOperator_continuousOn_Ici (g 0)).add (continuousOn_semigroupConv T hg')).congr
      fun t ht => ?_
    rw [particularTermDeriv_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht)),
      Pi.add_apply, semigroupConv_def]
  | succ n ih =>
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    have hle : ContinuousOn (particularTermDeriv T A₁ τ g g' (n + 1)) (Set.Iic a) :=
      continuousOn_const.congr fun t ht => by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact particularTermDeriv_succ_self T A₁ τ g g' n
        · exact particularTermDeriv_of_lt T A₁ τ g g' (n + 1) hlt
    have hf_cont : ContinuousOn
        (fun r => A₁ (particularTermDeriv T A₁ τ g g' n (r + (n : ℝ) * τ))) (Set.Ici 0) :=
      A₁.continuous.comp_continuousOn
        (ih.comp (continuousOn_id.add continuousOn_const) fun r hr =>
          add_nonneg hr (mul_nonneg (Nat.cast_nonneg n) hτ.le))
    have hge : ContinuousOn (particularTermDeriv T A₁ τ g g' (n + 1)) (Set.Ici a) :=
      ((continuousOn_semigroupConv T hf_cont).comp (continuousOn_id.sub continuousOn_const)
        fun t ht => sub_nonneg.mpr ht).congr fun t ht =>
          particularTermDeriv_succ_eq_semigroupConv T A₁ τ g g' n ht
    have huniv : Set.Iic a ∪ Set.Ici a = Set.univ := by ext t; simp
    exact (hle.union_of_isClosed hge isClosed_Iic isClosed_Ici).mono
      (by rw [huniv]; exact Set.subset_univ _)

/-- Base convolution norm bound for `0 ≤ ω`: `‖∫₀^t T(t - s) f(s) ds‖ ≤ M N exp(ω t) t`. -/
private theorem norm_semigroupConv_le_of_nonneg_omega
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {ω M N t : ℝ} (hω : 0 ≤ ω) (hb : T.HasGrowthBound ω M) (ht : 0 ≤ t)
    {f : ℝ → X} (hf : ContinuousOn f (Set.Ici 0)) (hN : ∀ s ∈ Set.Icc 0 t, ‖f s‖ ≤ N) :
    ‖∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f s)‖ ≤ M * N * Real.exp (ω * t) * t := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hint : IntervalIntegrable (fun s => T.realOperator (t - s) (f s)) volume 0 t :=
    (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (hf.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖T.realOperator (t - s) (f s)‖ ≤ M * N * Real.exp (ω * t) := fun s hs => by
    have hT : ‖T.realOperator (t - s)‖ ≤ M * Real.exp (ω * t) :=
      (hb.bound (t - s) (sub_nonneg.mpr hs.2)).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hω)) hM0)
    calc ‖T.realOperator (t - s) (f s)‖
        ≤ ‖T.realOperator (t - s)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * Real.exp (ω * t)) * N := mul_le_mul hT (hN s hs) (norm_nonneg _) (by positivity)
      _ = M * N * Real.exp (ω * t) := by ring
  calc ‖∫ s in (0 : ℝ)..t, T.realOperator (t - s) (f s)‖
      ≤ ∫ s in (0 : ℝ)..t, ‖T.realOperator (t - s) (f s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _ in (0 : ℝ)..t, M * N * Real.exp (ω * t) :=
        intervalIntegral.integral_mono_on ht hint.norm intervalIntegrable_const hpoint
    _ = M * N * Real.exp (ω * t) * t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- Norm estimate for `particularTerm` (requiring `0 ≤ ω` so `exp (ω (t - s)) ≤ exp (ω t)` for
`0 ≤ s ≤ t`): `‖w_n(t, nτ)‖ ≤ M (M ‖A₁‖ exp(-ωτ))^n N exp(ωt) (t - nτ)^(n+1) / (n+1)!`. -/
theorem norm_particularTerm_le
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ ω M N : ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω) (hb : T.HasGrowthBound ω M)
    {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) * τ ≤ t) (hN : ∀ s ∈ Set.Icc 0 t, ‖g s‖ ≤ N) :
    ‖particularTerm T A₁ τ g n t‖ ≤
      M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * N * Real.exp (ω * t) *
        ((t - (n : ℝ) * τ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, Nat.zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one] at ht ⊢
    rw [particularTerm_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
    exact norm_semigroupConv_le_of_nonneg_omega T hω hb ht hg hN
  | succ n ih =>
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    rw [particularTerm_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
    have hint : IntervalIntegrable
        (fun s => T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ)))) volume a t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (A₁.continuous.comp_continuousOn
          ((continuous_particularTerm T A₁ τ hg n).comp
            (continuous_id.sub continuous_const)).continuousOn)).intervalIntegrable_of_Icc ht
    set C : ℝ := M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ (n + 1) * N * Real.exp (ω * t)
    have hpoint : ∀ s ∈ Set.Icc a t,
        ‖T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ)))‖ ≤
          C * ((s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun s hs => by
      have hs_ge : (n : ℝ) * τ ≤ s - τ := by
        have h1 : a ≤ s := hs.1
        simp only [a, Nat.cast_add, Nat.cast_one] at h1; linarith
      have hih := ih hs_ge fun r hr => hN r ⟨hr.1, by linarith [hr.2, hs.2]⟩
      rw [show s - τ - (n : ℝ) * τ = s - a by simp only [a, Nat.cast_add, Nat.cast_one]; ring]
        at hih
      have hexp : Real.exp (ω * (t - s)) * Real.exp (ω * (s - τ)) =
          Real.exp (-ω * τ) * Real.exp (ω * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ‖T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ)))‖
          ≤ ‖T.realOperator (t - s)‖ * (‖A₁‖ * ‖particularTerm T A₁ τ g n (s - τ)‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (M * Real.exp (ω * (t - s))) *
              (‖A₁‖ * (M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * N * Real.exp (ω * (s - τ)) *
                ((s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)))) :=
            mul_le_mul (hb.bound (t - s) (sub_nonneg.mpr hs.2))
              (mul_le_mul_of_nonneg_left hih (norm_nonneg _)) (by positivity) (by positivity)
        _ = M * (M * ‖A₁‖) * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * N *
              (Real.exp (ω * (t - s)) * Real.exp (ω * (s - τ))) *
              ((s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring
        _ = C * ((s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            rw [hexp]; simp only [C, pow_succ]; ring
    calc ‖∫ s in a..t, T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ)))‖
        ≤ ∫ s in a..t, ‖T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g n (s - τ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in a..t, C * ((s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
          intervalIntegral.integral_mono_on ht hint.norm
            ((continuous_const.mul
              (((continuous_id.sub continuous_const).pow (n + 1)).div_const _)).intervalIntegrable
                a t) hpoint
      _ = C * ((t - a) ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, integral_sub_pow_div_factorial]

/-- Norm estimate for `particularTermDeriv` (requiring `0 ≤ ω`): `‖w_n'(t, nτ)‖ ≤ M (M ‖A₁‖
exp(-ωτ))^n N exp(ωt) ((t - nτ)^n / n! + (t - nτ)^(n+1) / (n+1)!)`. -/
theorem norm_particularTerm_deriv_le
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ ω M N : ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω) (hb : T.HasGrowthBound ω M)
    {g g' : ℝ → X} (hg' : ContinuousOn g' (Set.Ici 0)) (n : ℕ) {t : ℝ}
    (ht : (n : ℝ) * τ ≤ t) (hN0 : ‖g 0‖ ≤ N) (hN' : ∀ s ∈ Set.Icc 0 t, ‖g' s‖ ≤ N) :
    ‖particularTermDeriv T A₁ τ g g' n t‖ ≤
      M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * N * Real.exp (ω * t) *
        ((t - (n : ℝ) * τ) ^ n / (n.factorial : ℝ) +
          (t - (n : ℝ) * τ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, Nat.zero_add, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at ht ⊢
    rw [particularTermDeriv_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
    have h1 : ‖T.realOperator t (g 0)‖ ≤ M * N * Real.exp (ω * t) :=
      calc ‖T.realOperator t (g 0)‖
          ≤ ‖T.realOperator t‖ * ‖g 0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * Real.exp (ω * t)) * N :=
            mul_le_mul (hb.bound t ht) hN0 (norm_nonneg _) (by positivity)
        _ = M * N * Real.exp (ω * t) := by ring
    have h2 := norm_semigroupConv_le_of_nonneg_omega T hω hb ht hg' hN'
    calc ‖T.realOperator t (g 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g' s)‖
        ≤ ‖T.realOperator t (g 0)‖ + ‖∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g' s)‖ :=
          norm_add_le _ _
      _ ≤ M * N * Real.exp (ω * t) + M * N * Real.exp (ω * t) * t := add_le_add h1 h2
      _ = M * N * Real.exp (ω * t) * (1 + t) := by ring
  | succ n ih =>
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    rw [particularTermDeriv_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
    have hint : IntervalIntegrable
        (fun s => T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ))))
        volume a t := by
      refine (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (A₁.continuous.comp_continuousOn
          ((continuousOn_particularTermDeriv T A₁ hτ hg' n).comp
            (continuousOn_id.sub continuousOn_const) fun s hs => ?_))).intervalIntegrable_of_Icc
              ht
      have h1 : a ≤ s := hs.1
      change (0 : ℝ) ≤ s - τ
      have : (n : ℝ) * τ ≤ s - τ := by simp only [a, Nat.cast_add, Nat.cast_one] at h1; linarith
      exact le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) this
    set C : ℝ := M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ (n + 1) * N * Real.exp (ω * t)
    have hpoint : ∀ s ∈ Set.Icc a t,
        ‖T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ)))‖ ≤
          C * ((s - a) ^ n / (n.factorial : ℝ) +
            (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := fun s hs => by
      have hs_ge : (n : ℝ) * τ ≤ s - τ := by
        have h1 : a ≤ s := hs.1
        simp only [a, Nat.cast_add, Nat.cast_one] at h1; linarith
      have hih := ih hs_ge fun r hr => hN' r ⟨hr.1, by linarith [hr.2, hs.2]⟩
      rw [show s - τ - (n : ℝ) * τ = s - a by simp only [a, Nat.cast_add, Nat.cast_one]; ring]
        at hih
      have hexp : Real.exp (ω * (t - s)) * Real.exp (ω * (s - τ)) =
          Real.exp (-ω * τ) * Real.exp (ω * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ‖T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ)))‖
          ≤ ‖T.realOperator (t - s)‖ *
              (‖A₁‖ * ‖particularTermDeriv T A₁ τ g g' n (s - τ)‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (M * Real.exp (ω * (t - s))) *
              (‖A₁‖ * (M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * N * Real.exp (ω * (s - τ)) *
                ((s - a) ^ n / (n.factorial : ℝ) +
                  (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)))) :=
            mul_le_mul (hb.bound (t - s) (sub_nonneg.mpr hs.2))
              (mul_le_mul_of_nonneg_left hih (norm_nonneg _)) (by positivity) (by positivity)
        _ = M * (M * ‖A₁‖) * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n * N *
              (Real.exp (ω * (t - s)) * Real.exp (ω * (s - τ))) *
              ((s - a) ^ n / (n.factorial : ℝ) +
                (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring
        _ = C * ((s - a) ^ n / (n.factorial : ℝ) +
              (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
            rw [hexp]; simp only [C, pow_succ]; ring
    have hint_eval : ∫ s in a..t, C * ((s - a) ^ n / (n.factorial : ℝ) +
          (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        C * ((t - a) ^ (n + 1) / ((n + 1).factorial : ℝ) +
          (t - a) ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
      have h1 : IntervalIntegrable (fun x : ℝ => (x - a) ^ n / (n.factorial : ℝ)) volume a t :=
        (by fun_prop : Continuous fun x : ℝ => (x - a) ^ n / (n.factorial : ℝ)).intervalIntegrable
          a t
      have h2 : IntervalIntegrable
          (fun x : ℝ => (x - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) volume a t :=
        (by fun_prop :
          Continuous fun x : ℝ => (x - a) ^ (n + 1) / ((n + 1).factorial : ℝ)).intervalIntegrable
            a t
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2,
        integral_sub_pow_div_factorial, integral_sub_pow_div_factorial]
    have hdom_int : IntervalIntegrable
        (fun s : ℝ => C * ((s - a) ^ n / (n.factorial : ℝ) +
          (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ))) volume a t :=
      (by fun_prop : Continuous fun s : ℝ => C * ((s - a) ^ n / (n.factorial : ℝ) +
        (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ))).intervalIntegrable a t
    calc ‖∫ s in a..t, T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ)))‖
        ≤ ∫ s in a..t,
            ‖T.realOperator (t - s) (A₁ (particularTermDeriv T A₁ τ g g' n (s - τ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in a..t, C * ((s - a) ^ n / (n.factorial : ℝ) +
            (s - a) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
          intervalIntegral.integral_mono_on ht hint.norm hdom_int hpoint
      _ = C * ((t - a) ^ (n + 1) / ((n + 1).factorial : ℝ) +
            (t - a) ^ (n + 2) / ((n + 2).factorial : ℝ)) := hint_eval

/-- Differentiability, domain membership, and generator identity for every particular-solution
iterate `particularTerm T A₁ τ g n` when `g` is `C¹` on `[0, ∞)`. -/
theorem particularTerm_hasDerivWithinAt
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g g' : ℝ → X}
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hg' : ContinuousOn g' (Set.Ici 0)) (n : ℕ) :
    (∀ t ≥ 0, particularTerm T A₁ τ g n t ∈ T.domain) ∧
    (∀ t ≥ 0, HasDerivWithinAt (particularTerm T A₁ τ g n)
      (particularTermDeriv T A₁ τ g g' n t) (Set.Ici 0) t) ∧
    (∀ t ≥ 0, ∀ (hmem : particularTerm T A₁ τ g n t ∈ T.domain),
      particularTermDeriv T A₁ τ g g' n t =
        Nat.casesOn n (g t) (fun k => A₁ (particularTerm T A₁ τ g k (t - τ))) +
          T.generator ⟨particularTerm T A₁ τ g n t,
            by rw [T.generator_domain]; exact hmem⟩) ∧
    ContinuousOn (particularTermDeriv T A₁ τ g g' n) (Set.Ici 0) := by
  induction n with
  | zero =>
    obtain ⟨hderiv, hmem, hgen, _⟩ := lemma14_semigroupConv_deriv_leibniz T hg hg'
    refine ⟨fun t ht => by
        rw [particularTerm_zero_of_nonneg T A₁ τ g ht]; exact hmem t ht,
      fun t ht => by
        have hd := hderiv t ht
        rw [show T.realOperator t (g 0) + ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (g' s) =
            particularTermDeriv T A₁ τ g g' 0 t by
          rw [particularTermDeriv_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]]
          at hd
        exact hd.congr (fun s hs => particularTerm_zero_of_nonneg T A₁ τ g hs)
          (particularTerm_zero_of_nonneg T A₁ τ g ht),
      fun t ht hmem' => by
        rw [particularTermDeriv_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht)),
          hgen t ht (hmem t ht)]
        congr 2; exact Subtype.ext (particularTerm_zero_of_nonneg T A₁ τ g ht).symm,
      continuousOn_particularTermDeriv T A₁ hτ hg' 0⟩
  | succ n ih =>
    rcases ih with ⟨_, hderiv_n, _, hcont_dn⟩
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    set h : ℝ → X := fun r => A₁ (particularTerm T A₁ τ g n (r + (n : ℝ) * τ))
    set h' : ℝ → X := fun r => A₁ (particularTermDeriv T A₁ τ g g' n (r + (n : ℝ) * τ))
    have hh_deriv : ∀ r ≥ 0, HasDerivWithinAt h (h' r) (Set.Ici 0) r := fun r hr => by
      have hge0 : 0 ≤ r + (n : ℝ) * τ := add_nonneg hr (mul_nonneg (Nat.cast_nonneg n) hτ.le)
      have hshift := (hderiv_n (r + (n : ℝ) * τ) hge0).scomp r
        ((hasDerivWithinAt_id r (Set.Ici 0)).add_const ((n : ℝ) * τ))
        (fun s hs => add_nonneg hs (mul_nonneg (Nat.cast_nonneg n) hτ.le))
      simpa only [Function.comp_def, id_eq, one_smul] using
        A₁.hasFDerivAt.comp_hasDerivWithinAt r hshift
    have hh'_cont : ContinuousOn h' (Set.Ici 0) :=
      A₁.continuous.comp_continuousOn
        (hcont_dn.comp (continuousOn_id.add continuousOn_const) fun r hr =>
          add_nonneg hr (mul_nonneg (Nat.cast_nonneg n) hτ.le))
    obtain ⟨hconv_deriv, hconv_mem, hconv_eq, _⟩ :=
      lemma14_semigroupConv_deriv_leibniz T hh_deriv hh'_cont
    have hh0 : h 0 = 0 := by simp only [h, zero_add, particularTerm_self, map_zero]
    have hderiv_right : ∀ t ≥ a,
        HasDerivWithinAt (particularTerm T A₁ τ g (n + 1))
          (particularTermDeriv T A₁ τ g g' (n + 1) t) (Set.Ici a) t := fun t ht => by
      have hcd := hconv_deriv (t - a) (sub_nonneg.mpr ht)
      rw [hh0, map_zero, zero_add,
        show ∫ r in (0 : ℝ)..(t - a), T.realOperator (t - a - r) (h' r) =
            particularTermDeriv T A₁ τ g g' (n + 1) t by
          rw [particularTermDeriv_succ_eq_semigroupConv T A₁ τ g g' n ht, semigroupConv_def]] at hcd
      have hcomp := hcd.scomp t ((hasDerivWithinAt_id t (Set.Ici a)).sub_const a)
        (fun s hs => sub_nonneg.mpr hs)
      simp only [Function.comp_def, id_eq, one_smul] at hcomp
      exact hcomp.congr (fun s hs => particularTerm_succ_eq_semigroupConv T A₁ τ g n hs)
        (particularTerm_succ_eq_semigroupConv T A₁ τ g n ht)
    have hderiv_left : ∀ t ≤ a,
        HasDerivWithinAt (particularTerm T A₁ τ g (n + 1)) 0 (Set.Iic a) t := fun t ht =>
      (hasDerivWithinAt_const t (Set.Iic a) (0 : X)).congr
        (fun s hs => (eq_or_lt_of_le hs).elim (fun e => e ▸ particularTerm_succ_self T A₁ τ g n)
          (particularTerm_of_lt T A₁ τ g (n + 1)))
        ((eq_or_lt_of_le ht).elim (fun e => e ▸ particularTerm_succ_self T A₁ τ g n)
          (particularTerm_of_lt T A₁ τ g (n + 1)))
    have hmem_all : ∀ t ≥ 0, particularTerm T A₁ τ g (n + 1) t ∈ T.domain := fun t _ => by
      by_cases hta : a ≤ t
      · rw [particularTerm_succ_eq_semigroupConv T A₁ τ g n hta]
        exact hconv_mem (t - a) (sub_nonneg.mpr hta)
      · rw [particularTerm_of_lt T A₁ τ g (n + 1) (not_le.mp hta)]; exact T.domain.zero_mem
    have hderiv_all : ∀ t ≥ 0, HasDerivWithinAt (particularTerm T A₁ τ g (n + 1))
        (particularTermDeriv T A₁ τ g g' (n + 1) t) (Set.Ici 0) t := fun t _ => by
      refine HasDerivAt.hasDerivWithinAt ?_
      rcases lt_trichotomy t a with hlt | rfl | hgt
      · rw [particularTermDeriv_of_lt T A₁ τ g g' (n + 1) hlt]
        exact (hderiv_left t hlt.le).hasDerivAt (Iic_mem_nhds hlt)
      · rw [particularTermDeriv_succ_self T A₁ τ g g' n]
        have hR := hderiv_right a le_rfl
        rw [particularTermDeriv_succ_self T A₁ τ g g' n] at hR
        have hU := (hderiv_left a le_rfl).union hR
        rwa [show Set.Iic a ∪ Set.Ici a = Set.univ by ext s; simp, hasDerivWithinAt_univ] at hU
      · exact (hderiv_right t hgt.le).hasDerivAt (Ici_mem_nhds hgt)
    refine ⟨hmem_all, hderiv_all, fun t _ hmem' => ?_,
      continuousOn_particularTermDeriv T A₁ hτ hg' (n + 1)⟩
    dsimp only
    by_cases hta : a ≤ t
    · have h0 := hconv_eq (t - a) (sub_nonneg.mpr hta) (hconv_mem (t - a) (sub_nonneg.mpr hta))
      rw [hh0, map_zero, zero_add] at h0
      rw [← show ∫ r in (0 : ℝ)..(t - a), T.realOperator (t - a - r) (h' r) =
            particularTermDeriv T A₁ τ g g' (n + 1) t by
          rw [particularTermDeriv_succ_eq_semigroupConv T A₁ τ g g' n hta, semigroupConv_def], h0]
      have harg : t - a + (n : ℝ) * τ = t - τ := by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring
      simp only [h, harg]
      congr 2; exact Subtype.ext (particularTerm_succ_eq_semigroupConv T A₁ τ g n hta).symm
    · push Not at hta
      have hlt_prev : t - τ < (n : ℝ) * τ := by
        simp only [a, Nat.cast_add, Nat.cast_one] at hta; linarith
      rw [particularTermDeriv_of_lt T A₁ τ g g' (n + 1) hta,
        particularTerm_of_lt T A₁ τ g n hlt_prev, map_zero, zero_add]
      have hzero : (⟨particularTerm T A₁ τ g (n + 1) t,
          by rw [T.generator_domain]; exact hmem'⟩ : T.generator.domain) = 0 :=
        Subtype.ext (particularTerm_of_lt T A₁ τ g (n + 1) hta)
      rw [hzero, T.generator.map_zero]

/-- Recursive integral formula for `particularTerm` extended to `[0, t]` with
`IntervalIntegrable`. -/
private theorem particularTerm_succ_eq_integral_zero
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (ht : 0 ≤ t) (k : ℕ) :
    IntervalIntegrable
      (fun s => T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g k (s - τ)))) volume 0 t ∧
    particularTerm T A₁ τ g (k + 1) t =
      ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g k (s - τ))) := by
  set a : ℝ := ((k + 1 : ℕ) : ℝ) * τ
  set f : ℝ → X := fun s => T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g k (s - τ)))
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hzero_lt : ∀ s < a, f s = 0 := fun s hs => by
    have hlt : s - τ < (k : ℝ) * τ := by simp only [a, Nat.cast_add, Nat.cast_one] at hs; linarith
    simp [f, particularTerm_of_lt T A₁ τ g k hlt]
  have hf_int : ∀ c d, c ≤ d → IntervalIntegrable f volume c d := fun c d hcd =>
    (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
      (A₁.continuous.comp_continuousOn
        ((continuous_particularTerm T A₁ τ hg k).comp
          (continuous_id.sub continuous_const)).continuousOn)).intervalIntegrable_of_Icc hcd
  refine ⟨hf_int 0 t ht, ?_⟩
  by_cases hta : a ≤ t
  · obtain ⟨hint1, hI1⟩ := intervalIntegrable_zero_of_eq_zero_Ioo_nh ha0 fun s _ hs => hzero_lt s hs
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 (hf_int a t hta), hI1, zero_add,
      particularTerm_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hta))]
  · push Not at hta
    obtain ⟨_, hI⟩ := intervalIntegrable_zero_of_eq_zero_Ioo_nh ht
      fun s _ hs => hzero_lt s (lt_trans hs hta)
    rw [hI, particularTerm_of_lt T A₁ τ g (k + 1) hta]

/-- Volterra integral equation for `particularSeries`: `u₁(t) = semigroupConv T g t + ∫₀^t T(t -
s) A₁ u₁(s - τ) ds` for `t ≥ 0`. -/
theorem particularSeries_volterra
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (ht : 0 ≤ t) :
    particularSeries T A₁ τ g t =
      semigroupConv T g t +
        ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (particularSeries T A₁ τ g (s - τ))) := by
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul_nh hτ t
  have hle2 : t ≤ ((N + 2 : ℕ) : ℝ) * τ :=
    le_trans hN.le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (N + 1)) hτ.le)
  rw [particularSeries_eq_sum T A₁ hτ g ht hle2, Finset.sum_range_succ',
    particularTerm_zero_of_nonneg T A₁ τ g ht, add_comm]
  congr 1
  have hsum : ∑ k ∈ Finset.range (N + 1), particularTerm T A₁ τ g (k + 1) t =
      ∑ k ∈ Finset.range (N + 1),
        ∫ s in (0 : ℝ)..t, T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g k (s - τ))) :=
    Finset.sum_congr rfl fun k _ => (particularTerm_succ_eq_integral_zero T A₁ hτ hg ht k).2
  rw [hsum, ← intervalIntegral_range_sum_nh (N + 1) fun k _ =>
    (particularTerm_succ_eq_integral_zero T A₁ hτ hg ht k).1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [← map_sum, ← map_sum]
  congr 2
  exact (particularSeries_eq_sum_all T A₁ hτ g (N := N) (by linarith [hs.2])).symm

/-- For continuous `g` on `[0, ∞)`, `particularSeries` is a mild non-homogeneous solution with
zero initial history. -/
theorem theorem15_particular_mild
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) :
    IsMildNonHomSolution T A₁ τ 0 g (particularSeries T A₁ τ g) where
  cont := (continuous_particularSeries T A₁ hτ hg).continuousOn
  init t _ h2 := (eq_or_lt_of_le h2).elim (fun e => e ▸ particularSeries_zero T A₁ hτ g)
    (particularSeries_of_neg T A₁ τ g)
  volterra t ht := by
    simp only [Pi.zero_apply, map_zero, zero_add]
    rw [particularSeries_volterra T A₁ hτ hg ht, semigroupConv_def]
    have hint1 : IntervalIntegrable (fun s => T.realOperator (t - s) (g s)) volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (hg.mono Set.Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht
    have hint2 : IntervalIntegrable
        (fun s => T.realOperator (t - s) (A₁ (particularSeries T A₁ τ g (s - τ)))) volume 0 t :=
      (T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_id)
        (A₁.continuous.comp_continuousOn
          ((continuous_particularSeries T A₁ hτ hg).comp
            (continuous_id.sub continuous_const)).continuousOn)).intervalIntegrable_of_Icc ht
    rw [add_comm, ← intervalIntegral.integral_add hint2 hint1]
    exact intervalIntegral.integral_congr fun s _ => (map_add _ _ _).symm

omit [CompleteSpace X] in
/-- Finite-sum helper for `T.generator` applied to a sum of elements in `T.domain`. -/
private theorem generator_sum_mem
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {f : ℕ → X} (hf : ∀ k, f k ∈ T.domain) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) ∈ T.domain ∧
    ∀ (hmem : (∑ k ∈ Finset.range n, f k) ∈ T.domain),
      T.generator ⟨∑ k ∈ Finset.range n, f k, by rw [T.generator_domain]; exact hmem⟩ =
        ∑ k ∈ Finset.range n, T.generator ⟨f k, by rw [T.generator_domain]; exact hf k⟩ := by
  induction n with
  | zero =>
    refine ⟨by simp, fun hmem => ?_⟩
    have h0 : (⟨∑ k ∈ Finset.range 0, f k, by rw [T.generator_domain]; exact hmem⟩ :
        T.generator.domain) = 0 := Subtype.ext (by simp)
    rw [h0, T.generator.map_zero, Finset.sum_range_zero]
  | succ n ih =>
    obtain ⟨hsum_mem, hsum_eq⟩ := ih
    have hmem_succ : (∑ k ∈ Finset.range (n + 1), f k) ∈ T.domain := by
      rw [Finset.sum_range_succ]; exact T.domain.add_mem hsum_mem (hf n)
    refine ⟨hmem_succ, fun hmem => ?_⟩
    have hsplit : (⟨∑ k ∈ Finset.range (n + 1), f k, by rw [T.generator_domain]; exact hmem⟩ :
        T.generator.domain) =
        ⟨∑ k ∈ Finset.range n, f k, by rw [T.generator_domain]; exact hsum_mem⟩ +
        ⟨f n, by rw [T.generator_domain]; exact hf n⟩ := Subtype.ext (Finset.sum_range_succ f n)
    rw [hsplit, T.generator.map_add, hsum_eq hsum_mem, Finset.sum_range_succ]

/-- Local finite-sum derivative of `particularSeries` on `[0, (N + 1) * τ)`. -/
private theorem particularSeries_hasDerivWithinAt_range
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g g' : ℝ → X}
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hg' : ContinuousOn g' (Set.Ici 0)) {N : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hrN : r < ((N + 1 : ℕ) : ℝ) * τ) :
    HasDerivWithinAt (particularSeries T A₁ τ g)
      (∑ k ∈ Finset.range (N + 1), particularTermDeriv T A₁ τ g g' k r) (Set.Ici 0) r := by
  have hsd : HasDerivWithinAt
      (fun u => ∑ k ∈ Finset.range (N + 1), particularTerm T A₁ τ g k u)
      (∑ k ∈ Finset.range (N + 1), particularTermDeriv T A₁ τ g g' k r) (Set.Ici 0) r :=
    HasDerivWithinAt.fun_sum fun k _ =>
      (particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).2.1 r hr0
  refine hsd.congr_of_eventuallyEq ?_ (particularSeries_eq_sum T A₁ hτ g hr0 hrN.le)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hrN)] with u hu
  exact particularSeries_eq_sum_all T A₁ hτ g hu.le

/-- For `C¹` forcing `g` on `[0, ∞)`, `particularSeries T A₁ τ g` is a classical non-homogeneous
solution with zero initial history. -/
theorem theorem15_particular_classical
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g g' : ℝ → X}
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hg' : ContinuousOn g' (Set.Ici 0)) :
    IsClassicalNonHomSolution T A₁ τ 0 g (particularSeries T A₁ τ g) := by
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun t ht => (hg t ht).continuousWithinAt
  have hmem_all : ∀ t ≥ 0, particularSeries T A₁ τ g t ∈ T.domain := fun t ht => by
    obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul_nh hτ t
    rw [particularSeries_eq_sum T A₁ hτ g ht hN.le]
    exact (generator_sum_mem T (fun k =>
      (particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).1 t ht) (N + 1)).1
  have hderiv_all : ∀ (t : ℝ) (ht : 0 ≤ t),
      HasDerivWithinAt (particularSeries T A₁ τ g)
        (T.generator ⟨particularSeries T A₁ τ g t,
            by rw [T.generator_domain]; exact hmem_all t ht⟩ +
          A₁ (particularSeries T A₁ τ g (t - τ)) + g t)
        (Set.Ici 0) t := fun t ht => by
    obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul_nh hτ t
    have hderiv_eq := particularSeries_hasDerivWithinAt_range T A₁ hτ hg hg' ht hN
    have hrhs : ∑ k ∈ Finset.range (N + 1), particularTermDeriv T A₁ τ g g' k t =
        T.generator ⟨particularSeries T A₁ τ g t,
            by rw [T.generator_domain]; exact hmem_all t ht⟩ +
          A₁ (particularSeries T A₁ τ g (t - τ)) + g t := by
      have hterm : ∀ k ∈ Finset.range (N + 1),
          particularTermDeriv T A₁ τ g g' k t =
            Nat.casesOn k (g t) (fun j => A₁ (particularTerm T A₁ τ g j (t - τ))) +
            T.generator ⟨particularTerm T A₁ τ g k t, by
              rw [T.generator_domain]
              exact (particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).1 t ht⟩ := fun k _ =>
        (particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).2.2.1 t ht
          ((particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).1 t ht)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hgen_sum := (generator_sum_mem T (fun k =>
        (particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).1 t ht) (N + 1)).2
      have hgen_eq :
          ∑ k ∈ Finset.range (N + 1),
            T.generator ⟨particularTerm T A₁ τ g k t, by
              rw [T.generator_domain]
              exact (particularTerm_hasDerivWithinAt T A₁ hτ hg hg' k).1 t ht⟩ =
          T.generator ⟨particularSeries T A₁ τ g t,
              by rw [T.generator_domain]; exact hmem_all t ht⟩ := by
        rw [← hgen_sum (by rw [← particularSeries_eq_sum T A₁ hτ g ht hN.le]; exact hmem_all t ht)]
        exact congrArg T.generator (Subtype.ext (particularSeries_eq_sum T A₁ hτ g ht hN.le).symm)
      rw [hgen_eq, Finset.sum_range_succ']
      have hshift_eq : ∑ j ∈ Finset.range N, A₁ (particularTerm T A₁ τ g j (t - τ)) =
          A₁ (particularSeries T A₁ τ g (t - τ)) := by
        rw [← map_sum]; congr 1
        cases N with
        | zero =>
          have hneg : t - τ < 0 := by simp at hN; linarith
          simp [particularSeries_of_neg T A₁ τ g hneg]
        | succ M =>
          have hleM : t - τ ≤ ((M + 1 : ℕ) : ℝ) * τ := by
            simp only [Nat.cast_add, Nat.cast_one] at hN ⊢; linarith
          exact (particularSeries_eq_sum_all T A₁ hτ g hleM).symm
      rw [hshift_eq]
      change A₁ (particularSeries T A₁ τ g (t - τ)) + g t +
          T.generator ⟨particularSeries T A₁ τ g t,
            by rw [T.generator_domain]; exact hmem_all t ht⟩ = _
      abel
    rwa [hrhs] at hderiv_eq
  refine ⟨(continuous_particularSeries T A₁ hτ hg_cont).continuousOn,
    fun t _ h2 => (eq_or_lt_of_le h2).elim (fun e => e ▸ particularSeries_zero T A₁ hτ g)
      (particularSeries_of_neg T A₁ τ g),
    hmem_all, hderiv_all, fun t ht => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul_nh hτ t
  have hcont_sum : ContinuousWithinAt
      (fun r => ∑ k ∈ Finset.range (N + 1), particularTermDeriv T A₁ τ g g' k r) (Set.Ici 0) t :=
    (continuousOn_range_sum (N + 1) fun k _ =>
      continuousOn_particularTermDeriv T A₁ hτ hg' k) t ht
  refine hcont_sum.congr_of_eventuallyEq ?_
    ((particularSeries_hasDerivWithinAt_range T A₁ hτ hg hg' ht hN).derivWithin
      (uniqueDiffOn_Ici 0 t ht))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hN), self_mem_nhdsWithin] with r hr hr0
  exact (particularSeries_hasDerivWithinAt_range T A₁ hτ hg hg' hr0 hr).derivWithin
    (uniqueDiffOn_Ici 0 r hr0)

/-- Given a classical homogeneous solution `u₀` with initial data `φ` and `C¹` forcing `g` on
`[0, ∞)`, `u₀ + particularSeries T A₁ τ g` is the unique classical solution of the
non-homogeneous delay evolution equation. -/
theorem theorem15_nonHom_classical
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {φ g g' u₀ : ℝ → X}
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hg' : ContinuousOn g' (Set.Ici 0))
    (hu₀ : IsClassicalNonHomSolution T A₁ τ φ 0 u₀) :
    IsClassicalNonHomSolution T A₁ τ φ g (u₀ + particularSeries T A₁ τ g) ∧
    ∀ v, IsClassicalNonHomSolution T A₁ τ φ g v →
      ∀ t ≥ -τ, v t = (u₀ + particularSeries T A₁ τ g) t := by
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun t ht => (hg t ht).continuousWithinAt
  have hsol : IsClassicalNonHomSolution T A₁ τ φ g (u₀ + particularSeries T A₁ τ g) :=
    superposition_classical T A₁ hu₀ (theorem15_particular_classical T A₁ hτ hg hg')
  exact ⟨hsol, fun v hv => isClassicalNonHomSolution_unique T A₁ hτ hg_cont hv hsol⟩

end Theorem15

/-! ## Section 4: Remark 16, Corollary 17, and Variation-of-Constants Formula Eq. (53) -/

section Remark16Corollary17AndEq33

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Reversed-variable integral representation of `particularTerm` at `n + 1` for `t ≥ (n + 1) *
τ`: `w_{n+1}(t, (n+1)τ) = ∫₀^{t - (n+1)τ} T(s) A₁ w_n(t - s - τ, nτ) ds`. -/
theorem particularTerm_succ_eq_reverse
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    (τ : ℝ) (g : ℝ → X) (n : ℕ) {t : ℝ} (ht : ((n + 1 : ℕ) : ℝ) * τ ≤ t) :
    particularTerm T A₁ τ g (n + 1) t =
      ∫ s in (0 : ℝ)..(t - ((n + 1 : ℕ) : ℝ) * τ),
        T.realOperator s (A₁ (particularTerm T A₁ τ g n (t - s - τ))) := by
  rw [particularTerm_succ_eq_semigroupConv T A₁ τ g n ht, semigroupConv_eq_reverse]
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 3; push_cast; ring

/-- Piecewise finite-sum representation of `particularSeries` on `n * τ < t ≤ (n + 1) * τ`,
together with both integral representations of each iterate `k + 1 ≤ n`. -/
theorem corollary17_piecewise_particular_solution
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) (g : ℝ → X) (n : ℕ)
    (ht : t ∈ Set.Ioc ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ)) :
    particularSeries T A₁ τ g t =
      ∑ k ∈ Finset.range (n + 1), particularTerm T A₁ τ g k t ∧
    (∀ k < n,
      particularTerm T A₁ τ g (k + 1) t =
        ∫ s in (((k + 1 : ℕ) : ℝ) * τ)..t,
          T.realOperator (t - s) (A₁ (particularTerm T A₁ τ g k (s - τ))) ∧
      particularTerm T A₁ τ g (k + 1) t =
        ∫ s in (0 : ℝ)..(t - ((k + 1 : ℕ) : ℝ) * τ),
          T.realOperator s (A₁ (particularTerm T A₁ τ g k (t - s - τ)))) := by
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) ht.1.le
  refine ⟨particularSeries_eq_sum T A₁ hτ g ht0 ht.2, fun k hk => ?_⟩
  have hkt : ((k + 1 : ℕ) : ℝ) * τ ≤ t :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hτ.le).trans ht.1.le
  exact ⟨by rw [particularTerm_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hkt))],
    particularTerm_succ_eq_reverse T A₁ τ g k hkt⟩

variable [CompleteSpace X]

/-- Joint strong continuity of `(r, y) ↦ dysonTerm T A₁ τ n r y` on `Set.Ici (n * τ) ×ˢ univ`. -/
private theorem continuousOn_dysonTerm_apply_prod_nh
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ContinuousOn (fun p : ℝ × X => dysonTerm T A₁ τ n p.1 p.2)
      (Set.Ici ((n : ℝ) * τ) ×ˢ Set.univ) := by
  obtain ⟨ω, M, hb⟩ := T.existsGrowthBound
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  intro ⟨r₀, y₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set R := r₀ + 1
  have hr₀ : (n : ℝ) * τ ≤ r₀ := hp₀.1
  have hRn : 0 ≤ R - (n : ℝ) * τ := by linarith
  set C := M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
    ((R - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (max ω 0 * R) + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousWithinAt_iff.mp (continuousOn_dysonTerm_apply_Ici T A₁ hτ n y₀ r₀ hr₀)
      (ε / 2) (half_pos hε)
  set δ₂ := ε / (2 * C)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁_pos (div_pos hε (by positivity))) zero_lt_one,
    fun ⟨r, y⟩ hp hdist => ?_⟩
  have hdr : dist r r₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdy : dist y y₀ < min (min δ₁ δ₂) 1 := lt_of_le_of_lt (le_max_right _ _) hdist
  have hr_ge : (n : ℝ) * τ ≤ r := hp.1
  have hr_le_R : r ≤ R := by
    have h1 : |r - r₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hdr (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have hnorm_le : ‖dysonTerm T A₁ τ n r‖ ≤ C := by
    have h1 := norm_dysonTerm_le T A₁ hτ hb n hr_ge
    have hrn : 0 ≤ r - (n : ℝ) * τ := sub_nonneg.mpr hr_ge
    have hr0 : 0 ≤ r := le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) hr_ge
    have hexp : Real.exp (ω * r) ≤ Real.exp (max ω 0 * R) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left ω 0) hr0).trans
        (mul_le_mul_of_nonneg_left hr_le_R (le_max_right ω 0)))
    have hC1 : M * (M * ‖A₁‖ * Real.exp (-ω * τ)) ^ n *
          ((r - (n : ℝ) * τ) ^ n / (n.factorial : ℝ)) * Real.exp (ω * r) ≤ C - 1 := by
      simp only [C, add_sub_cancel_right]; gcongr
    linarith
  have h1 : ‖dysonTerm T A₁ τ n r (y - y₀)‖ < ε / 2 := by
    have hy_lt : ‖y - y₀‖ < δ₂ := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hdy (le_trans (min_le_left _ _) (min_le_right _ _))
    calc ‖dysonTerm T A₁ τ n r (y - y₀)‖
        ≤ ‖dysonTerm T A₁ τ n r‖ * ‖y - y₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y - y₀‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
      _ < C * δ₂ := mul_lt_mul_of_pos_left hy_lt hC_pos
      _ = ε / 2 := by simp only [δ₂]; field_simp [hC_pos.ne']
  have h2 : ‖dysonTerm T A₁ τ n r y₀ - dysonTerm T A₁ τ n r₀ y₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hδ₁ hr_ge (lt_of_lt_of_le hdr (le_trans (min_le_left _ _) (min_le_left _ _)))
  rw [dist_eq_norm, show dysonTerm T A₁ τ n r y - dysonTerm T A₁ τ n r₀ y₀ =
      dysonTerm T A₁ τ n r (y - y₀) + (dysonTerm T A₁ τ n r y₀ - dysonTerm T A₁ τ n r₀ y₀) by
    rw [map_sub]; abel]
  exact ((norm_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)

/-- Interval integrability of `s ↦ dysonTerm T A₁ τ n (t - s) (g s)` on `[0, t]` and truncation
to `[0, t - n * τ]` when `n * τ ≤ t`. -/
private theorem dysonTerm_conv_intervalIntegrable
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (ht : 0 ≤ t) (n : ℕ) :
    IntervalIntegrable (fun s => dysonTerm T A₁ τ n (t - s) (g s)) volume 0 t ∧
    ((n : ℝ) * τ ≤ t →
      ∫ s in (0 : ℝ)..t, dysonTerm T A₁ τ n (t - s) (g s) =
        ∫ s in (0 : ℝ)..(t - (n : ℝ) * τ), dysonTerm T A₁ τ n (t - s) (g s)) := by
  set a : ℝ := (n : ℝ) * τ
  set f : ℝ → X := fun s => dysonTerm T A₁ τ n (t - s) (g s)
  have hzero_gt : ∀ s, t - a < s → f s = 0 := fun s hs => by
    simp [f, dysonTerm_of_lt T A₁ hτ n (by linarith : t - s < a)]
  by_cases hta : a ≤ t
  · have hint1 : IntervalIntegrable f volume 0 (t - a) :=
      ((continuousOn_dysonTerm_apply_prod_nh T A₁ hτ n).comp
        ((continuousOn_const.sub continuousOn_id).prodMk (hg.mono Set.Icc_subset_Ici_self))
        fun s hs => ⟨by change a ≤ t - s; linarith [hs.2], trivial⟩).intervalIntegrable_of_Icc
          (sub_nonneg.mpr hta)
    have hta_le : t - a ≤ t := by linarith [mul_nonneg (Nat.cast_nonneg n) hτ.le]
    obtain ⟨hint2, hI2⟩ := intervalIntegrable_zero_of_eq_zero_Ioo_nh hta_le
      fun s hs _ => hzero_gt s hs
    refine ⟨hint1.trans hint2, fun _ => ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI2, add_zero]
  · push Not at hta
    obtain ⟨hint, _⟩ := intervalIntegrable_zero_of_eq_zero_Ioo_nh ht
      fun s hs _ => hzero_gt s (by linarith)
    exact ⟨hint, fun h => absurd h (not_le.mpr hta)⟩

/-- Each particular-solution iterate `w_n(t, nτ)` is the convolution of the `n`-th delayed
Dyson–Phillips iterate `S_n(t - s, nτ)` with `g(s)`:
`particularTerm T A₁ τ g n t = ∫₀^t dysonTerm T A₁ τ n (t - s) (g s) ds` for `t ≥ 0`. -/
theorem particularTerm_eq_dysonTerm_conv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    particularTerm T A₁ τ g n t =
      ∫ s in (0 : ℝ)..t, dysonTerm T A₁ τ n (t - s) (g s) := by
  induction n generalizing t with
  | zero =>
    rw [particularTerm_zero, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht))]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    rw [dysonTerm_zero_of_nonneg T A₁ hτ (sub_nonneg.mpr hs.2)]
  | succ n ih =>
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    by_cases hta : a ≤ t
    · have hta0 : 0 ≤ t - a := sub_nonneg.mpr hta
      rw [particularTerm_succ, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hta))]
      set F : ℝ × ℝ → X := fun p =>
        T.realOperator (t - p.1) (A₁ (dysonTerm T A₁ τ n (p.1 - p.2 - τ) (g p.2)))
      have hrewrite : ∫ u in a..t,
            T.realOperator (t - u) (A₁ (particularTerm T A₁ τ g n (u - τ))) =
          ∫ u in a..t, ∫ s in (0 : ℝ)..(u - a), F (u, s) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hta] at hu
        have hu_ge : (n : ℝ) * τ ≤ u - τ := by
          have h1 : a ≤ u := hu.1
          simp only [a, Nat.cast_add, Nat.cast_one] at h1; linarith
        have hu_nonneg : 0 ≤ u - τ := le_trans (mul_nonneg (Nat.cast_nonneg n) hτ.le) hu_ge
        rw [ih hu_nonneg, (dysonTerm_conv_intervalIntegrable T A₁ hτ hg hu_nonneg n).2 hu_ge,
          show u - τ - (n : ℝ) * τ = u - a by simp only [a, Nat.cast_add, Nat.cast_one]; ring]
        have hint_s : IntervalIntegrable
            (fun s => dysonTerm T A₁ τ n (u - τ - s) (g s)) volume 0 (u - a) := by
          refine ((continuousOn_dysonTerm_apply_prod_nh T A₁ hτ n).comp
            ((continuousOn_const.sub continuousOn_id).prodMk (hg.mono Set.Icc_subset_Ici_self))
            fun s hs => ⟨?_, trivial⟩).intervalIntegrable_of_Icc (sub_nonneg.mpr hu.1)
          have hs2 : s ≤ u - a := hs.2
          change (n : ℝ) * τ ≤ u - τ - s
          simp only [a, Nat.cast_add, Nat.cast_one] at hs2; linarith
        have hcomp := ContinuousLinearMap.intervalIntegral_comp_comm
          ((T.realOperator (t - u)).comp A₁) hint_s
        simp only [ContinuousLinearMap.comp_apply] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun s _ => by
          simp only [F, show u - τ - s = u - s - τ by ring]
      rw [hrewrite]
      set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1 - a}
      have hS_meas : MeasurableSet S :=
        measurableSet_le measurable_snd (measurable_fst.sub measurable_const)
      set μ₁ : Measure ℝ := volume.restrict (Set.Ioc a t)
      set μ₂ : Measure ℝ := volume.restrict (Set.Ioc 0 (t - a))
      have hK_cont : ContinuousOn F ((Set.Icc a t ×ˢ Set.Icc 0 (t - a)) ∩ S) := by
        refine T.continuousOn_realOperator_apply (continuousOn_const.sub continuousOn_fst)
          (A₁.continuous.comp_continuousOn
            ((continuousOn_dysonTerm_apply_prod_nh T A₁ hτ n).comp
              (((continuousOn_fst.sub continuousOn_snd).sub continuousOn_const).prodMk
                (hg.comp continuousOn_snd
                  fun p (hp : p ∈ (Set.Icc a t ×ˢ Set.Icc (0 : ℝ) (t - a)) ∩ S) => hp.1.2.1))
              fun p hp => ⟨?_, trivial⟩))
        have hpS : p.2 ≤ p.1 - a := hp.2
        change (n : ℝ) * τ ≤ p.1 - p.2 - τ
        simp only [a, Nat.cast_add, Nat.cast_one] at hpS; linarith
      obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_snd (continuous_fst.sub continuous_const))
        ).exists_bound_of_continuousOn hK_cont
      have hF_int : Integrable (Function.uncurry fun u s => S.indicator F (u, s))
          (μ₁.prod μ₂) := by
        have hsub : Set.Ioc a t ×ˢ Set.Ioc 0 (t - a) ⊆ Set.Icc a t ×ˢ Set.Icc 0 (t - a) :=
          Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
        have hmeas : AEStronglyMeasurable (S.indicator F) (μ₁.prod μ₂) := by
          rw [Measure.prod_restrict, aestronglyMeasurable_indicator_iff hS_meas,
            Measure.restrict_restrict hS_meas]
          exact (hK_cont.aestronglyMeasurable
            (((isClosed_Icc.prod isClosed_Icc).measurableSet).inter hS_meas)).mono_measure
              (Measure.restrict_mono (show S ∩ (Set.Ioc a t ×ˢ Set.Ioc 0 (t - a)) ⊆
                (Set.Icc a t ×ˢ Set.Icc 0 (t - a)) ∩ S from fun p hp => ⟨hsub hp.2, hp.1⟩) le_rfl)
        have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
        have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
        refine Integrable.of_bound hmeas (max B 0) ?_
        rw [Measure.prod_restrict,
          MeasureTheory.ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
        filter_upwards with p hp
        change ‖S.indicator F p‖ ≤ max B 0
        by_cases hpS : p ∈ S
        · rw [Set.indicator_of_mem hpS]; exact (hB p ⟨hsub hp, hpS⟩).trans (le_max_left B 0)
        · rw [Set.indicator_of_notMem hpS, norm_zero]; exact le_max_right B 0
      have hLHS : ∫ u in a..t, ∫ s in (0 : ℝ)..(u - a), F (u, s) =
          ∫ u, ∫ s, S.indicator F (u, s) ∂μ₂ ∂μ₁ := by
        rw [intervalIntegral.integral_of_le hta]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.1.le),
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        by_cases h1 : s ∈ Set.Ioc (0 : ℝ) (u - a)
        · rw [Set.indicator_of_mem h1,
            Set.indicator_of_mem (Set.Ioc_subset_Ioc_right (sub_le_sub_right hu.2 a) h1),
            Set.indicator_of_mem (show (u, s) ∈ S from h1.2)]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : s ∈ Set.Ioc (0 : ℝ) (t - a)
          · rw [Set.indicator_of_mem h2,
              Set.indicator_of_notMem (show (u, s) ∉ S from fun h => h1 ⟨h2.1, h⟩)]
          · rw [Set.indicator_of_notMem h2]
      have hRHS : ∫ s, ∫ u, S.indicator F (u, s) ∂μ₁ ∂μ₂ =
          ∫ s in (0 : ℝ)..(t - a), dysonTerm T A₁ τ (n + 1) (t - s) (g s) := by
        rw [intervalIntegral.integral_of_le hta0]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hsa : s + a ≤ t := by linarith [hs.2]
        rw [dysonTerm_succ_apply T A₁ hτ n (by linarith [hs.2]) (g s)]
        have hshift := intervalIntegral.integral_comp_sub_right
          (f := fun w => T.realOperator (t - s - w) (A₁ (dysonTerm T A₁ τ n (w - τ) (g s))))
          (a := s + a) (b := t) s
        rw [add_sub_cancel_left] at hshift
        rw [← hshift, intervalIntegral.integral_of_le hsa,
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine MeasureTheory.integral_congr_ae ?_
        have hne : ∀ᵐ u ∂volume, u ≠ s + a := by rw [ae_iff]; simp
        filter_upwards [hne] with u hne
        by_cases h1 : u ∈ Set.Ioc (s + a) t
        · rw [Set.indicator_of_mem h1,
            Set.indicator_of_mem (Set.Ioc_subset_Ioc_left (by linarith [hs.1]) h1),
            Set.indicator_of_mem (show (u, s) ∈ S by change s ≤ u - a; linarith [h1.1])]
          simp only [F, show t - s - (u - s) = t - u by ring]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : u ∈ Set.Ioc a t
          · have hlt : u < s + a := lt_of_le_of_ne (not_lt.mp fun h => h1 ⟨h, h2.2⟩) hne
            rw [Set.indicator_of_mem h2,
              Set.indicator_of_notMem (show (u, s) ∉ S by change ¬ s ≤ u - a; linarith)]
          · rw [Set.indicator_of_notMem h2]
      rw [hLHS, MeasureTheory.integral_integral_swap hF_int, hRHS,
        ← (dysonTerm_conv_intervalIntegrable T A₁ hτ hg ht (n + 1)).2 hta]
    · push Not at hta
      rw [particularTerm_of_lt T A₁ τ g (n + 1) hta]
      exact (intervalIntegrable_zero_of_eq_zero_Ioo_nh ht fun s hs _ => by
        simp [dysonTerm_of_lt T A₁ hτ (n + 1) (by linarith : t - s < a)]).2.symm

/-- For continuous `g` on `[0, ∞)` and `t ≥ 0`, the particular solution series equals the
convolution of the delayed fundamental solution `dysonSeries T A₁ τ` with `g`: `u₁(t) = ∫₀^t S(t
- s; τ) g(s) ds`. -/
theorem particularSeries_eq_dysonSeries_conv
    (T : TauCeti.Semigroups.StronglyContinuousSemigroup X) (A₁ : X →L[ℝ] X)
    {τ t : ℝ} (hτ : 0 < τ) {g : ℝ → X} (hg : ContinuousOn g (Set.Ici 0)) (ht : 0 ≤ t) :
    particularSeries T A₁ τ g t =
      ∫ s in (0 : ℝ)..t, dysonSeries T A₁ τ (t - s) (g s) := by
  obtain ⟨N, hN⟩ := exists_nat_lt_succ_mul_nh hτ t
  rw [particularSeries_eq_sum T A₁ hτ g ht hN.le]
  have hsum : ∑ n ∈ Finset.range (N + 1), particularTerm T A₁ τ g n t =
      ∑ n ∈ Finset.range (N + 1), ∫ s in (0 : ℝ)..t, dysonTerm T A₁ τ n (t - s) (g s) :=
    Finset.sum_congr rfl fun n _ => particularTerm_eq_dysonTerm_conv T A₁ hτ hg n ht
  rw [hsum, ← intervalIntegral_range_sum_nh (N + 1) fun n _ =>
    (dysonTerm_conv_intervalIntegrable T A₁ hτ hg ht n).1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  rw [dysonSeries_eq_sum T A₁ hτ (sub_nonneg.mpr hs.2) (N := N) (by linarith [hs.1]),
    FunLike.coe_sum, Finset.sum_apply]

end Remark16Corollary17AndEq33

end Papers.arxiv_2110_12515

end
