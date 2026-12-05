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

public import Papers.arxiv_2110_06168.Hessenberg
public import Papers.arxiv_2110_06168.TimeInvariantStability
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.Integration

/-!
# $L^2$ Asymptotic Stability and Wold–Cramér Decomposition

Formalizes the core stochastic $L^2$ theory of TV-ARMA($p, q$) processes (arXiv:2110.06168v1,
Sections 2.1, 4.1, and 5.1): innovation processes and orthogonal Hilbert-space series in
$L^2(\mu)$, TV-ARMA and DTV-ARMA equations, $L^2$ asymptotic stability for deterministic,
time-invariant (Widom characteristic root equivalence), and stochastic coefficients (under
moment factorization or `iIndepFun`), and the Wold–Cramér existence, compact representation,
$L^2$ convergence equivalence, tail convergence, stability, uniqueness, and $L^2$-boundedness
theorems.
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory InnerProductSpace

/-! ### 1. Innovations, Orthogonal $L^2$ Series, TV-ARMA Equations, and $L^2$ Stability -/

section Helpers

private lemma tendsto_atBot_iff_tendsto_nat_sub {α : Type*} [TopologicalSpace α]
    (f : ℤ → α) (t : ℤ) (L : α) :
    Tendsto f atBot (nhds L) ↔ Tendsto (fun n : ℕ ↦ f (t - (n : ℤ))) atTop (nhds L) := by
  refine ⟨fun h ↦ h.comp (tendsto_atBot.mpr fun b ↦
      eventually_atTop.mpr ⟨(t - b).toNat, fun n hn ↦ by omega⟩), fun h ↦ ?_⟩
  have hc : Tendsto (fun s : ℤ ↦ f (t - ((t - s).toNat : ℤ))) atBot (nhds L) :=
    h.comp (tendsto_atTop.mpr fun N ↦ eventually_atBot.mpr ⟨t - (N : ℤ), fun s hs ↦ by omega⟩)
  exact hc.congr' (by filter_upwards [eventually_le_atBot t] with s hs; congr 1; omega)
private lemma summable_sq_of_summable_abs {c : ℕ → ℝ} (hc : Summable (fun n ↦ |c n|)) :
    Summable (fun n ↦ (c n) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hc.le_tsum n fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
    (hc.mul_left (∑' k : ℕ, |c k|))
private lemma tsum_sq_le_sq_tsum_abs {c : ℕ → ℝ} (hc : Summable (fun n ↦ |c n|)) :
    ∑' n : ℕ, (c n) ^ 2 ≤ (∑' n : ℕ, |c n|) ^ 2 := by
  calc ∑' n : ℕ, (c n) ^ 2
    _ ≤ ∑' n : ℕ, (∑' k : ℕ, |c k|) * |c n| :=
        (summable_sq_of_summable_abs hc).tsum_le_tsum (fun n ↦ by
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (hc.le_tsum n fun _ _ ↦ abs_nonneg _) (abs_nonneg _))
          (hc.mul_left _)
    _ = (∑' n : ℕ, |c n|) ^ 2 := by rw [tsum_mul_left, sq]
private lemma finset_sum_Icc_eq_range {α : Type*} [AddCommMonoid α] (t : ℤ) (N : ℕ) (f : ℤ → α) :
    (∑ r ∈ Finset.Icc (t - (N : ℤ) + 1) t, f r) = ∑ n ∈ Finset.range N, f (t - (n : ℤ)) :=
  Finset.sum_nbij' (fun r ↦ (t - r).toNat) (fun n ↦ t - (n : ℤ))
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hn; omega, by omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun n _ ↦ by omega)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; congr 1; omega)
private lemma hasSum_nat_shift_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f g : ℕ → E} {a : E} (k : ℕ)
    (h0 : ∀ i < k, f i = 0) (hsh : ∀ n : ℕ, f (n + k) = g n) (hg : HasSum g a) : HasSum f a := by
  rw [← hasSum_nat_add_iff' k]
  rw [Finset.sum_eq_zero fun i hi ↦ h0 i (Finset.mem_range.mp hi), sub_zero]
  exact (funext hsh).symm ▸ hg

end Helpers

section InnovationsAndL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- A discrete-time real-valued innovation process $\{\varepsilon_t\}_{t \in \mathbb{Z}}$ with
time-varying variances $\sigma^2(t) \in (0, M]$: each $\varepsilon_t \in L^2(\mu)$ has mean zero,
variance $\sigma^2(t)$, pairwise zero covariance for $t \ne s$, and strictly positive uniformly
bounded variances. -/
def IsInnovationProcess (ε : ℤ → Ω → ℝ) (σSq : ℤ → ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (ε t) 2 μ) ∧ (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
    (∀ t : ℤ, Var[ε t; μ] = σSq t) ∧ (∀ t s : ℤ, t ≠ s → cov[ε t, ε s; μ] = 0) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ t : ℤ, 0 < σSq t ∧ σSq t ≤ M)
theorem isInnovationProcess_def (ε : ℤ → Ω → ℝ) (σSq : ℤ → ℝ) (μ : Measure Ω) :
    IsInnovationProcess ε σSq μ = ((∀ t : ℤ, MemLp (ε t) 2 μ) ∧
      (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧ (∀ t : ℤ, Var[ε t; μ] = σSq t) ∧
      (∀ t s : ℤ, t ≠ s → cov[ε t, ε s; μ] = 0) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ t : ℤ, 0 < σSq t ∧ σSq t ≤ M)) := rfl
@[grind =]
theorem isInnovationProcess_iff {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ} {μ : Measure Ω} :
    IsInnovationProcess ε σSq μ ↔ (∀ t : ℤ, MemLp (ε t) 2 μ) ∧
      (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧ (∀ t : ℤ, Var[ε t; μ] = σSq t) ∧
      (∀ t s : ℤ, t ≠ s → cov[ε t, ε s; μ] = 0) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ t : ℤ, 0 < σSq t ∧ σSq t ≤ M) := Iff.rfl

variable {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ} {μ : Measure Ω}
theorem IsInnovationProcess.memLp (h : IsInnovationProcess ε σSq μ) (t : ℤ) :
    MemLp (ε t) 2 μ := h.1 t
theorem IsInnovationProcess.integral_eq_zero (h : IsInnovationProcess ε σSq μ) (t : ℤ) :
    ∫ ω, ε t ω ∂μ = 0 := h.2.1 t
theorem IsInnovationProcess.variance_eq (h : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Var[ε t; μ] = σSq t := h.2.2.1 t
theorem IsInnovationProcess.cov_eq_zero (h : IsInnovationProcess ε σSq μ) {t s : ℤ} (hts : t ≠ s) :
    cov[ε t, ε s; μ] = 0 := h.2.2.2.1 t s hts
theorem IsInnovationProcess.exists_sigmaSq_bound (h : IsInnovationProcess ε σSq μ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℤ, 0 < σSq t ∧ σSq t ≤ M := h.2.2.2.2
theorem IsInnovationProcess.sigmaSq_pos (h : IsInnovationProcess ε σSq μ) (t : ℤ) : 0 < σSq t :=
  let ⟨_, _, hM⟩ := h.exists_sigmaSq_bound; (hM t).1
theorem IsInnovationProcess.sigmaSq_nonneg (h : IsInnovationProcess ε σSq μ) (t : ℤ) : 0 ≤ σSq t :=
  (h.sigmaSq_pos t).le
/-- On a probability space, every innovation coordinate satisfies $\mathbb{E}[\varepsilon_t^2] =
\sigma^2(t)$. -/
theorem IsInnovationProcess.integral_sq_eq [IsProbabilityMeasure μ]
    (h : IsInnovationProcess ε σSq μ) (t : ℤ) : ∫ ω, (ε t ω) ^ 2 ∂μ = σSq t := by
  have hv := variance_eq_sub (h.memLp t)
  rw [h.variance_eq t, h.integral_eq_zero t] at hv
  simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    using hv.symm
/-- On a probability space, distinct innovation coordinates are orthogonal in $L^2(\mu)$. -/
theorem IsInnovationProcess.integral_mul_eq_zero [IsProbabilityMeasure μ]
    (h : IsInnovationProcess ε σSq μ) {t s : ℤ} (hts : t ≠ s) :
    ∫ ω, ε t ω * ε s ω ∂μ = 0 := by
  have hc := covariance_eq_sub (h.memLp t) (h.memLp s)
  rw [h.cov_eq_zero hts, h.integral_eq_zero t, h.integral_eq_zero s, zero_mul, sub_zero] at hc
  simpa only [Pi.mul_apply] using hc.symm
/-- Canonical embedding of an $L^2(\mu)$ function into `Lp ℝ 2 μ` (returning `0` outside $L^2$). -/
noncomputable def toLpOrZero (μ : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 μ := by
  classical
  exact if h : MemLp f 2 μ then h.toLp f else 0
theorem toLpOrZero_of_memLp {f : Ω → ℝ} (hf : MemLp f 2 μ) : toLpOrZero μ f = hf.toLp f := by
  classical
  unfold toLpOrZero
  split_ifs with h
  · rfl
  · exact absurd hf h
theorem coeFn_toLpOrZero_of_memLp {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (toLpOrZero μ f : Ω → ℝ) =ᵐ[μ] f := by
  rw [toLpOrZero_of_memLp hf]; exact hf.coeFn_toLp
private lemma coeFn_finset_sum_Lp {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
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
private lemma toLpOrZero_add {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω + g ω) = toLpOrZero μ f + toLpOrZero μ g := by
  apply Lp.ext
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 μ := hf.add hg
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg, Lp.coeFn_add (toLpOrZero μ f) (toLpOrZero μ g),
    coeFn_toLpOrZero_of_memLp hf, coeFn_toLpOrZero_of_memLp hg] with ω h1 ha hf' hg'
  rw [h1, ha, Pi.add_apply, hf', hg']
private lemma toLpOrZero_smul (c : ℝ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    toLpOrZero μ (fun ω ↦ c * f ω) = c • toLpOrZero μ f := by
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp (hf.const_mul c),
    Lp.coeFn_smul c (toLpOrZero μ f), coeFn_toLpOrZero_of_memLp hf] with ω hcf hsm hf'
  rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf']
private lemma toLpOrZero_const [IsFiniteMeasure μ] (c : ℝ) :
    toLpOrZero μ (fun _ ↦ c) = c • (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) := by
  rw [← toLpOrZero_of_memLp (memLp_const (1 : ℝ))]
  simpa only [mul_one] using toLpOrZero_smul (μ := μ) c (memLp_const (1 : ℝ))
private lemma toLpOrZero_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    toLpOrZero μ (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, toLpOrZero μ (f i) := by
  classical
  have hmem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
    have h := memLp_finsetSum' s hf; convert h using 1; ext ω; simp only [Finset.sum_apply]
  apply Lp.ext
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, (toLpOrZero μ (f i) : Ω → ℝ) ω = f i ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ coeFn_toLpOrZero_of_memLp (hf i hi)
  filter_upwards [coeFn_toLpOrZero_of_memLp hmem,
    coeFn_finset_sum_Lp s (fun i ↦ toLpOrZero μ (f i)), hall] with ω hm hs ha
  rw [hm, hs]; exact (Finset.sum_congr rfl fun i hi ↦ ha i hi).symm
theorem inner_toLpOrZero_eq_integral {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪toLpOrZero μ f, toLpOrZero μ g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((coeFn_toLpOrZero_of_memLp hf).mp
    ((coeFn_toLpOrZero_of_memLp hg).mono fun ω hgw hfw ↦ ?_))
  dsimp only; rw [Real.inner_apply, hfw, hgw]
theorem norm_sq_Lp_eq_integral_sq (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.inner_apply, sq])
theorem norm_sq_toLpOrZero_eq_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖toLpOrZero μ f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLpOrZero_eq_integral hf hf]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (sq (f ω)).symm)
theorem inner_const_one_Lp [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪toLpOrZero μ (fun _ ↦ (1 : ℝ)), f⟫_ℝ = ∫ ω, f ω ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((coeFn_toLpOrZero_of_memLp (memLp_const (1 : ℝ))).mono fun ω hω ↦ ?_)
  dsimp only; rw [Real.inner_apply, hω, one_mul]
/-- Inner product of embedded innovation coordinates in `Lp ℝ 2 μ`. -/
theorem IsInnovationProcess.inner_toLp [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) (t s : ℤ) :
    ⟪toLpOrZero μ (ε t), toLpOrZero μ (ε s)⟫_ℝ = if t = s then σSq t else 0 := by
  rw [inner_toLpOrZero_eq_integral (hε.memLp t) (hε.memLp s)]
  split_ifs with h
  · subst h; simpa only [sq] using hε.integral_sq_eq t
  · exact hε.integral_mul_eq_zero h
theorem IsInnovationProcess.norm_sq_toLp [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) : ‖toLpOrZero μ (ε t)‖ ^ 2 = σSq t := by
  rw [norm_sq_toLpOrZero_eq_integral_sq (hε.memLp t), hε.integral_sq_eq t]
theorem IsInnovationProcess.orthonormal_normalized [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) :
    Orthonormal ℝ (fun t : ℤ ↦ (Real.sqrt (σSq t))⁻¹ • toLpOrZero μ (ε t)) := by
  refine ⟨fun t ↦ ?_, fun t s hts ↦ ?_⟩
  · have hpos : 0 < Real.sqrt (σSq t) := Real.sqrt_pos.mpr (hε.sigmaSq_pos t)
    have hnorm : ‖toLpOrZero μ (ε t)‖ = Real.sqrt (σSq t) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hε.norm_sq_toLp t]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), hnorm,
      inv_mul_cancel₀ hpos.ne']
  · dsimp only
    rw [inner_smul_left, inner_smul_right, hε.inner_toLp t s,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hts h)), mul_zero, mul_zero]
/-- Necessary and sufficient $L^2(\mu)$ convergence criterion for orthogonal innovation series. -/
theorem IsInnovationProcess.summable_smul_toLp_iff {ι : Type*} [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) {idx : ι → ℤ} (hidx : Function.Injective idx) (a : ι → ℝ) :
    Summable (fun i : ι ↦ a i • toLpOrZero μ (ε (idx i))) ↔
      Summable (fun i : ι ↦ (a i) ^ 2 * σSq (idx i)) := by
  have horth := hε.orthonormal_normalized.comp idx hidx
  have hiff := horth.orthogonalFamily.summable_iff_norm_sq_summable
    (fun i : ι ↦ a i * Real.sqrt (σSq (idx i)))
  have hlhs : (fun i : ι ↦ LinearIsometry.toSpanSingleton ℝ (Lp ℝ 2 μ) (horth.1 i)
        (a i * Real.sqrt (σSq (idx i)))) = fun i : ι ↦ a i • toLpOrZero μ (ε (idx i)) := by
    ext i : 1
    change (a i * Real.sqrt (σSq (idx i))) • ((Real.sqrt (σSq (idx i)))⁻¹ •
      toLpOrZero μ (ε (idx i))) = _
    have hpos : Real.sqrt (σSq (idx i)) ≠ 0 := (Real.sqrt_pos.mpr (hε.sigmaSq_pos (idx i))).ne'
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos, mul_one]
  have hrhs : (fun i : ι ↦ ‖a i * Real.sqrt (σSq (idx i))‖ ^ 2) =
      fun i : ι ↦ (a i) ^ 2 * σSq (idx i) := funext fun i ↦ by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hε.sigmaSq_nonneg (idx i))]
  rwa [hlhs, hrhs] at hiff
/-- Exact inner product of two convergent orthogonal innovation series in `Lp ℝ 2 μ`. -/
theorem IsInnovationProcess.inner_tsum_smul_toLp {ι : Type*} [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) {idx : ι → ℤ} (hidx : Function.Injective idx)
    {a b : ι → ℝ} (ha : Summable (fun i : ι ↦ (a i) ^ 2 * σSq (idx i)))
    (hb : Summable (fun i : ι ↦ (b i) ^ 2 * σSq (idx i))) :
    ⟪∑' i : ι, a i • toLpOrZero μ (ε (idx i)), ∑' i : ι, b i • toLpOrZero μ (ε (idx i))⟫_ℝ =
      ∑' i : ι, a i * b i * σSq (idx i) := by
  have haL := (hε.summable_smul_toLp_iff hidx a).mpr ha
  have hbL := (hε.summable_smul_toLp_iff hidx b).mpr hb
  set y : Lp ℝ 2 μ := ∑' j : ι, b j • toLpOrZero μ (ε (idx j))
  have h1 : ⟪∑' i : ι, a i • toLpOrZero μ (ε (idx i)), y⟫_ℝ =
      ∑' i : ι, a i * ⟪toLpOrZero μ (ε (idx i)), y⟫_ℝ := by
    rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) y, (innerSL ℝ y).map_tsum haL]
    exact tsum_congr fun i ↦ by
      simp only [innerSL_apply_apply, real_inner_comm, inner_smul_left, conj_trivial]
  have h2 : ∀ i : ι, ⟪toLpOrZero μ (ε (idx i)), y⟫_ℝ = b i * σSq (idx i) := fun i ↦ by
    rw [← innerSL_apply_apply (𝕜 := ℝ) (toLpOrZero μ (ε (idx i))),
      (innerSL ℝ (toLpOrZero μ (ε (idx i)))).map_tsum hbL, tsum_eq_single i]
    · simp only [innerSL_apply_apply, inner_smul_right, hε.inner_toLp, ↓reduceIte]
    · intro j hji
      simp only [innerSL_apply_apply, inner_smul_right, hε.inner_toLp,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hji (hidx h).symm)), mul_zero]
  rw [h1]; exact tsum_congr fun i ↦ by rw [h2 i]; ring
theorem IsInnovationProcess.norm_sq_tsum_smul_toLp {ι : Type*} [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) {idx : ι → ℤ} (hidx : Function.Injective idx)
    {a : ι → ℝ} (ha : Summable (fun i : ι ↦ (a i) ^ 2 * σSq (idx i))) :
    ‖∑' i : ι, a i • toLpOrZero μ (ε (idx i))‖ ^ 2 = ∑' i : ι, (a i) ^ 2 * σSq (idx i) := by
  rw [← real_inner_self_eq_norm_sq, hε.inner_tsum_smul_toLp hidx ha ha]
  exact tsum_congr fun i ↦ by ring
theorem IsInnovationProcess.integral_tsum_smul_toLp_eq_zero {ι : Type*} [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) {idx : ι → ℤ} (hidx : Function.Injective idx)
    {a : ι → ℝ} (ha : Summable (fun i : ι ↦ (a i) ^ 2 * σSq (idx i))) :
    ∫ ω, ((∑' i : ι, a i • toLpOrZero μ (ε (idx i)) : Lp ℝ 2 μ) : Ω → ℝ) ω ∂μ = 0 := by
  have haL := (hε.summable_smul_toLp_iff hidx a).mpr ha
  rw [← inner_const_one_Lp, ← innerSL_apply_apply (𝕜 := ℝ),
    (innerSL ℝ (toLpOrZero μ (fun _ ↦ (1 : ℝ)))).map_tsum haL]
  rw [tsum_congr fun i ↦ ?_, tsum_zero]
  simp only [innerSL_apply_apply, inner_smul_right, inner_const_one_Lp]
  rw [integral_congr_ae (coeFn_toLpOrZero_of_memLp (hε.memLp (idx i))),
    hε.integral_eq_zero (idx i), mul_zero]
theorem IsInnovationProcess.variance_tsum_smul_toLp {ι : Type*} [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) {idx : ι → ℤ} (hidx : Function.Injective idx)
    {a : ι → ℝ} (ha : Summable (fun i : ι ↦ (a i) ^ 2 * σSq (idx i))) :
    Var[((∑' i : ι, a i • toLpOrZero μ (ε (idx i)) : Lp ℝ 2 μ) : Ω → ℝ); μ] =
      ∑' i : ι, (a i) ^ 2 * σSq (idx i) := by
  set X : Lp ℝ 2 μ := ∑' i : ι, a i • toLpOrZero μ (ε (idx i))
  rw [variance_eq_sub (Lp.memLp X), hε.integral_tsum_smul_toLp_eq_zero hidx ha]
  simpa only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    ← norm_sq_Lp_eq_integral_sq] using hε.norm_sq_tsum_smul_toLp hidx ha
theorem IsInnovationProcess.cov_tsum_smul_toLp {ι : Type*} [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) {idx : ι → ℤ} (hidx : Function.Injective idx)
    {a b : ι → ℝ} (ha : Summable (fun i : ι ↦ (a i) ^ 2 * σSq (idx i)))
    (hb : Summable (fun i : ι ↦ (b i) ^ 2 * σSq (idx i))) :
    cov[((∑' i : ι, a i • toLpOrZero μ (ε (idx i)) : Lp ℝ 2 μ) : Ω → ℝ),
      ((∑' i : ι, b i • toLpOrZero μ (ε (idx i)) : Lp ℝ 2 μ) : Ω → ℝ); μ] =
      ∑' i : ι, a i * b i * σSq (idx i) := by
  set X : Lp ℝ 2 μ := ∑' i : ι, a i • toLpOrZero μ (ε (idx i))
  set Y : Lp ℝ 2 μ := ∑' i : ι, b i • toLpOrZero μ (ε (idx i))
  rw [covariance_eq_sub (Lp.memLp X) (Lp.memLp Y),
    hε.integral_tsum_smul_toLp_eq_zero hidx ha, hε.integral_tsum_smul_toLp_eq_zero hidx hb,
    zero_mul, sub_zero]
  have hinner : ∫ ω, X ω * Y ω ∂μ = ⟪X, Y⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.inner_apply])
  simpa only [Pi.mul_apply, hinner] using hε.inner_tsum_smul_toLp hidx ha hb
theorem IsInnovationProcess.norm_sq_finset_sum_toLp [IsProbabilityMeasure μ]
    (hε : IsInnovationProcess ε σSq μ) (s : Finset ℤ) (a : ℤ → ℝ) :
    ‖∑ r ∈ s, a r • toLpOrZero μ (ε r)‖ ^ 2 = ∑ r ∈ s, (a r) ^ 2 * σSq r := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [inner_sum, Finset.sum_eq_single r]
  · simp only [inner_smul_left, inner_smul_right, hε.inner_toLp, ↓reduceIte, conj_trivial]; ring
  · intro u _ hur
    rw [inner_smul_left, inner_smul_right, hε.inner_toLp,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hur h.symm)), mul_zero, mul_zero]
  · intro h; exact False.elim (h hr)
/-- Moving-average term $u_t = \varepsilon_t + \sum_{l=1}^q \theta_l(t)\varepsilon_{t-l}$. -/
def maProcess (q : ℕ) (θ : ℕ → ℤ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω
theorem maProcess_def (q : ℕ) (θ : ℕ → ℤ → ℝ) (ε : ℤ → Ω → ℝ) :
    maProcess q θ ε = fun t ω ↦ ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω := rfl
@[simp, grind =] theorem maProcess_apply (q : ℕ) (θ : ℕ → ℤ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    maProcess q θ ε t ω = ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω := rfl
/-- Moving-average term with possibly stochastic MA coefficients. -/
def maProcessStoch (q : ℕ) (θ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t ω * ε (t - (l : ℤ)) ω
theorem maProcessStoch_def (q : ℕ) (θ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) :
    maProcessStoch q θ ε = fun t ω ↦ ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t ω * ε (t - (l : ℤ)) ω :=
  rfl
@[simp, grind =] theorem maProcessStoch_apply (q : ℕ) (θ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) :
    maProcessStoch q θ ε t ω = ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t ω * ε (t - (l : ℤ)) ω := rfl
theorem IsInnovationProcess.memLp_maProcess (hε : IsInnovationProcess ε σSq μ) (q : ℕ)
    (θ : ℕ → ℤ → ℝ) (t : ℤ) : MemLp (maProcess q θ ε t) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω) 2 μ := by
    have h := memLp_finsetSum' (Finset.Icc 1 q) fun l _ ↦ (hε.memLp (t - (l : ℤ))).const_mul (θ l t)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  exact (hε.memLp t).add hsum
theorem IsInnovationProcess.toLp_maProcess (hε : IsInnovationProcess ε σSq μ) (q : ℕ)
    (θ : ℕ → ℤ → ℝ) (t : ℤ) : toLpOrZero μ (maProcess q θ ε t) =
      toLpOrZero μ (ε t) + ∑ l ∈ Finset.Icc 1 q, θ l t • toLpOrZero μ (ε (t - (l : ℤ))) := by
  have hsum : MemLp (fun ω ↦ ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω) 2 μ := by
    have h := memLp_finsetSum' (Finset.Icc 1 q) fun l _ ↦ (hε.memLp (t - (l : ℤ))).const_mul (θ l t)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  change toLpOrZero μ (fun ω ↦ ε t ω + ∑ l ∈ Finset.Icc 1 q, θ l t * ε (t - (l : ℤ)) ω) = _
  rw [toLpOrZero_add (hε.memLp t) hsum,
    toLpOrZero_finset_sum (Finset.Icc 1 q) (fun l ω ↦ θ l t * ε (t - (l : ℤ)) ω)
      (fun l _ ↦ (hε.memLp (t - (l : ℤ))).const_mul (θ l t))]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ toLpOrZero_smul (θ l t) (hε.memLp (t - (l : ℤ)))
/-- A process `y` solves the general TV-ARMA($p, q$) equation almost everywhere under `μ`. -/
def SolvesTVARMA (p q : ℕ) (φ θ : ℕ → ℤ → Ω → ℝ) (drift : ℤ → Ω → ℝ)
    (ε y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ t : ℤ, y t =ᵐ[μ] fun ω ↦
    drift t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - (m : ℤ)) ω) + maProcessStoch q θ ε t ω
theorem solvesTVARMA_def (p q : ℕ) (φ θ : ℕ → ℤ → Ω → ℝ) (drift : ℤ → Ω → ℝ)
    (ε y : ℤ → Ω → ℝ) (μ : Measure Ω) : SolvesTVARMA p q φ θ drift ε y μ = (∀ t : ℤ, y t =ᵐ[μ]
      fun ω ↦ drift t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - (m : ℤ)) ω) +
        maProcessStoch q θ ε t ω) := rfl
@[grind =] theorem solvesTVARMA_iff {p q : ℕ} {φ θ : ℕ → ℤ → Ω → ℝ} {drift : ℤ → Ω → ℝ}
    {ε y : ℤ → Ω → ℝ} {μ : Measure Ω} : SolvesTVARMA p q φ θ drift ε y μ ↔ ∀ t : ℤ, y t =ᵐ[μ]
      fun ω ↦ drift t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - (m : ℤ)) ω) +
        maProcessStoch q θ ε t ω := Iff.rfl
/-- A process `y` solves the deterministic-coefficient DTV-ARMA($p, q$) equation a.e. under `μ`. -/
def SolvesDTVARMA (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ)
    (ε y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ t : ℤ, y t =ᵐ[μ] fun ω ↦
    drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - (m : ℤ)) ω) + maProcess q θ ε t ω
theorem solvesDTVARMA_def (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ)
    (ε y : ℤ → Ω → ℝ) (μ : Measure Ω) : SolvesDTVARMA p q φ θ drift ε y μ = (∀ t : ℤ, y t =ᵐ[μ]
      fun ω ↦ drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - (m : ℤ)) ω) +
        maProcess q θ ε t ω) := rfl
@[grind =] theorem solvesDTVARMA_iff {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ}
    {ε y : ℤ → Ω → ℝ} {μ : Measure Ω} : SolvesDTVARMA p q φ θ drift ε y μ ↔ ∀ t : ℤ, y t =ᵐ[μ]
      fun ω ↦ drift t + (∑ m ∈ Finset.Icc 1 p, φ m t * y (t - (m : ℤ)) ω) +
        maProcess q θ ε t ω := Iff.rfl
/-- $L^2$ asymptotic stability: for every $t \in \mathbb{Z}$, $y_{t, s}^{\mathrm{hom}} \in L^2(\mu)$
eventually as $s \to -\infty$ and $\mathbb{E}[(y_{t, s}^{\mathrm{hom}})^2] \to 0$. -/
def IsAsymptoticallyStableL2 (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (y : ℤ → Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  ∀ t : ℤ,
    (∀ᶠ s : ℤ in atBot,
      MemLp (fun ω ↦ homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) 2 μ) ∧
    Tendsto
      (fun s : ℤ ↦ ∫ ω, (homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) ^ 2 ∂μ)
      atBot (nhds 0)
theorem isAsymptoticallyStableL2_def (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (y : ℤ → Ω → ℝ)
    (μ : Measure Ω) : IsAsymptoticallyStableL2 p φ y μ = (∀ t : ℤ,
      (∀ᶠ s : ℤ in atBot,
        MemLp (fun ω ↦ homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) 2 μ) ∧
      Tendsto
        (fun s : ℤ ↦ ∫ ω, (homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) ^ 2 ∂μ)
        atBot (nhds 0)) := rfl
@[grind =] theorem isAsymptoticallyStableL2_iff {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {y : ℤ → Ω → ℝ}
    {μ : Measure Ω} : IsAsymptoticallyStableL2 p φ y μ ↔ ∀ t : ℤ,
      (∀ᶠ s : ℤ in atBot,
        MemLp (fun ω ↦ homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) 2 μ) ∧
      Tendsto
        (fun s : ℤ ↦ ∫ ω, (homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) ^ 2 ∂μ)
        atBot (nhds 0) := Iff.rfl

end InnovationsAndL2

/-! ### 2. $L^2$ Asymptotic Stability (Deterministic, Time-Invariant, and Stochastic) -/

section AsymptoticStability

/-- Under bounded deterministic AR coefficients, $\xi(t, s) \to 0$ as $s \to -\infty$ implies
$\xi^{(m)}(t, s) \to 0$ as $s \to -\infty$ for every $1 \le m \le p$. -/
theorem tendsto_fundamentalSol_atBot_zero {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ t : ℤ, |φ m t| ≤ C)
    (hξ : ∀ t : ℤ, Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0))
    (t : ℤ) {m : ℕ} (hm : m ∈ Finset.Icc 1 p) :
    Tendsto (fun s : ℤ ↦ fundamentalSol p φ m t s) atBot (nhds 0) := by
  classical
  choose C hC using fun k : {k // k ∈ Finset.Icc 1 p} ↦ hφ k.1 k.2
  let M : ℝ := Finset.univ.sup' ⟨⟨m, hm⟩, Finset.mem_univ _⟩ (fun k ↦ max 0 (C k))
  have hMbound : ∀ k ∈ Finset.Icc 1 p, ∀ u : ℤ, |φ k u| ≤ M := fun k hk u ↦
    (hC ⟨k, hk⟩ u).trans ((le_max_right 0 _).trans
      (Finset.le_sup' (fun j ↦ max 0 (C j)) (Finset.mem_univ ⟨k, hk⟩)))
  have hsum_lim : Tendsto (fun s : ℤ ↦
      M * ∑ r ∈ Finset.Icc 1 (p + 1 - m), |principalDet p φ t (s + (r : ℤ))|) atBot (nhds 0) := by
    have h0 : M * (∑ _r ∈ Finset.Icc 1 (p + 1 - m), (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine (tendsto_finsetSum (Finset.Icc 1 (p + 1 - m)) fun r _ ↦ ?_).const_mul M
    have hsh : Tendsto (fun s : ℤ ↦ s + (r : ℤ)) atBot atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b - (r : ℤ), fun s hs ↦ by omega⟩
    simpa only [Function.comp_def, abs_zero] using
      (continuous_abs.tendsto 0).comp ((hξ t).comp hsh)
  refine squeeze_zero_norm' ?_ hsum_lim
  filter_upwards [eventually_lt_atBot t] with s hst
  rw [Real.norm_eq_abs, fundamentalSol_of_lt p φ m hst]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (hMbound (m - 1 + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) _) (abs_nonneg _)
/-- **Deterministic $L^2$ asymptotic stability**: bounded deterministic AR coefficients,
$L^2$-bounded `y`, and $\xi(t, s) \to 0$ as $s \to -\infty$ imply `IsAsymptoticallyStableL2`. -/
theorem theorem_asymptotic_stability_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → Ω → ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ t : ℤ, |φ m t| ≤ C)
    (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (y t ω) ^ 2 ∂μ ≤ B)
    (hξ : ∀ t : ℤ, Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0)) :
    IsAsymptoticallyStableL2 p (fun m r _ ↦ φ m r) y μ := by
  obtain ⟨B, hB⟩ := hyB; intro t
  have hmem_all : ∀ s : ℤ, MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) 2 μ := fun s ↦ by
    have h := memLp_finsetSum' (Finset.Icc 1 p) fun m _ ↦
      (hyL2 (s + 1 - (m : ℤ))).const_mul (fundamentalSol p φ m t s)
    convert h using 1; ext ω; simp only [homSol_def, Finset.sum_apply]
  have hbound : ∀ s : ℤ, ∫ ω, (homSol p φ (fun r ↦ y r ω) t s) ^ 2 ∂μ ≤
      (Real.sqrt B * ∑ m ∈ Finset.Icc 1 p, |fundamentalSol p φ m t s|) ^ 2 := fun s ↦ by
    have hH : toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) =
        ∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s • toLpOrZero μ (y (s + 1 - (m : ℤ))) := by
      rw [show (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) = fun ω ↦ ∑ m ∈ Finset.Icc 1 p,
          fundamentalSol p φ m t s * y (s + 1 - (m : ℤ)) ω from rfl,
        toLpOrZero_finset_sum (Finset.Icc 1 p) _ fun m _ ↦ (hyL2 _).const_mul _]
      exact Finset.sum_congr rfl fun m _ ↦ toLpOrZero_smul _ (hyL2 _)
    rw [← norm_sq_toLpOrZero_eq_integral_sq (hmem_all s), hH]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
    rw [mul_comm, Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLpOrZero_eq_integral_sq (hyL2 _)]
    exact Real.sqrt_le_sqrt (hB _)
  have hlim : Tendsto (fun s : ℤ ↦
      (Real.sqrt B * ∑ m ∈ Finset.Icc 1 p, |fundamentalSol p φ m t s|) ^ 2) atBot (nhds 0) := by
    have h0 : (Real.sqrt B * ∑ _m ∈ Finset.Icc 1 p, (0 : ℝ)) ^ 2 = 0 := by simp
    rw [← h0]
    refine ((tendsto_finsetSum (Finset.Icc 1 p) fun m hm ↦ ?_).const_mul _).pow 2
    simpa only [Function.comp_def, abs_zero] using
      (continuous_abs.tendsto 0).comp (tendsto_fundamentalSol_atBot_zero hφ hξ t hm)
  exact ⟨Eventually.of_forall hmem_all, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound⟩

/-- **Repaired stochastic $L^2$ asymptotic stability**: under $L^2$-integrable, uniformly
$L^2$-bounded stochastic AR coefficients, $L^2$-bounded `y`, $L^2$-integrable $\xi(t, s) \to 0$
in $L^2(\mu)$, and a triple-product second-moment factorization bound on
$\phi_{m-1+r}(s+r)\,\xi(t, s+r)\,y_{s+1-m}$, `y` is asymptotically stable in $L^2(\mu)$. -/
theorem theorem_asymptotic_stability_stoch {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {y : ℤ → Ω → ℝ}
    (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ)
    (hφB : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ t : ℤ, ∫ ω, (φ m t ω) ^ 2 ∂μ ≤ C)
    (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (y t ω) ^ 2 ∂μ ≤ B)
    (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ)
    (hξ : ∀ t : ℤ, Tendsto
      (fun s : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ) atBot (nhds 0))
    (hprod : ∀ t s : ℤ, s < t → ∀ m ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc 1 (p + 1 - m),
      MemLp (fun ω ↦ φ (m - 1 + r) (s + (r : ℤ)) ω *
        principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)) * y (s + 1 - (m : ℤ)) ω) 2 μ ∧
      ∫ ω, (φ (m - 1 + r) (s + (r : ℤ)) ω *
        principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)) * y (s + 1 - (m : ℤ)) ω) ^ 2 ∂μ ≤
        (∫ ω, (φ (m - 1 + r) (s + (r : ℤ)) ω) ^ 2 ∂μ) *
        (∫ ω, (principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ))) ^ 2 ∂μ) *
        (∫ ω, (y (s + 1 - (m : ℤ)) ω) ^ 2 ∂μ)) :
    IsAsymptoticallyStableL2 p φ y μ := by
  classical
  obtain ⟨B, hB⟩ := hyB
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ Finset.Icc 1 p, ∀ u : ℤ,
      ‖toLpOrZero μ (φ k u)‖ ^ 2 ≤ C := by
    by_cases hp : p = 0
    · subst hp; exact ⟨0, le_rfl, fun k hk ↦ by simp at hk⟩
    · have h1p : 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      choose C hC using fun k : {k // k ∈ Finset.Icc 1 p} ↦ hφB k.1 k.2
      refine ⟨Finset.univ.sup' ⟨⟨1, h1p⟩, Finset.mem_univ _⟩ (fun k ↦ max 0 (C k)),
        le_trans (le_max_left 0 _)
          (Finset.le_sup' (fun k ↦ max 0 (C k)) (Finset.mem_univ ⟨1, h1p⟩)), fun k hk u ↦ ?_⟩
      rw [norm_sq_toLpOrZero_eq_integral_sq (hφL2 k hk u)]
      exact (hC ⟨k, hk⟩ u).trans ((le_max_right 0 _).trans
        (Finset.le_sup' (fun j ↦ max 0 (C j)) (Finset.mem_univ ⟨k, hk⟩)))
  obtain ⟨C, hC0, hCbound⟩ := hC; intro t
  have hmem_m : ∀ {s : ℤ}, s < t → ∀ m ∈ Finset.Icc 1 p,
      MemLp (fun ω ↦ ∑ r ∈ Finset.Icc 1 (p + 1 - m), φ (m - 1 + r) (s + (r : ℤ)) ω *
        principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)) * y (s + 1 - (m : ℤ)) ω) 2 μ :=
    fun {s} hst m hm ↦ by
      have h := memLp_finsetSum' (Finset.Icc 1 (p + 1 - m)) fun r hr ↦ (hprod t s hst m hm r hr).1
      convert h using 1; ext ω; simp only [Finset.sum_apply]
  have hmem_of_lt : ∀ {s : ℤ}, s < t →
      MemLp (fun ω ↦ homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) 2 μ := fun hst ↦ by
    have h := memLp_finsetSum' (Finset.Icc 1 p) (hmem_m hst)
    convert h using 1; ext ω; rw [homSol_eq_double_sum _ _ _ hst, Finset.sum_apply]
  have hbound : ∀ᶠ s : ℤ in atBot,
      ∫ ω, (homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) ^ 2 ∂μ ≤
        (∑ m ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m), Real.sqrt (C * B *
          ∫ ω, (principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ))) ^ 2 ∂μ)) ^ 2 := by
    filter_upwards [eventually_lt_atBot t] with s hst
    have hH : toLpOrZero μ (fun ω ↦ homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) =
        ∑ m ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m), toLpOrZero μ (fun ω ↦
          φ (m - 1 + r) (s + (r : ℤ)) ω * principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)) *
            y (s + 1 - (m : ℤ)) ω) := by
      have hfun : (fun ω ↦ homSol p (fun m r ↦ φ m r ω) (fun r ↦ y r ω) t s) =
          fun ω ↦ ∑ m ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m),
            φ (m - 1 + r) (s + (r : ℤ)) ω * principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)) *
              y (s + 1 - (m : ℤ)) ω := funext fun ω ↦ homSol_eq_double_sum _ _ _ hst
      rw [hfun, toLpOrZero_finset_sum (Finset.Icc 1 p) _ (hmem_m hst)]
      exact Finset.sum_congr rfl fun m hm ↦
        toLpOrZero_finset_sum (Finset.Icc 1 (p + 1 - m)) _ fun r hr ↦ (hprod t s hst m hm r hr).1
    rw [← norm_sq_toLpOrZero_eq_integral_sq (hmem_of_lt hst), hH]
    refine pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans ?_)) 2
    refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨hmt, hfac⟩ := hprod t s hst m hm r hr
    obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hmr : m - 1 + r ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLpOrZero_eq_integral_sq hmt]
    refine Real.sqrt_le_sqrt (hfac.trans ?_)
    rw [← norm_sq_toLpOrZero_eq_integral_sq (hφL2 _ hmr (s + (r : ℤ))),
      ← norm_sq_toLpOrZero_eq_integral_sq (hξL2 t (s + (r : ℤ))),
      ← norm_sq_toLpOrZero_eq_integral_sq (hyL2 (s + 1 - (m : ℤ)))]
    have hB' : ‖toLpOrZero μ (y (s + 1 - (m : ℤ)))‖ ^ 2 ≤ B := by
      rw [norm_sq_toLpOrZero_eq_integral_sq (hyL2 _)]; exact hB _
    calc _ ≤ C * ‖toLpOrZero μ (fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)))‖ ^ 2 *
          B := mul_le_mul (mul_le_mul_of_nonneg_right (hCbound _ hmr _) (sq_nonneg _)) hB'
            (sq_nonneg _) (mul_nonneg hC0 (sq_nonneg _))
      _ = C * B * ‖toLpOrZero μ (fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)))‖ ^ 2 :=
          by ring
  have hlim : Tendsto (fun s : ℤ ↦ (∑ m ∈ Finset.Icc 1 p, ∑ r ∈ Finset.Icc 1 (p + 1 - m),
      Real.sqrt (C * B * ∫ ω, (principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ))) ^ 2 ∂μ)) ^ 2)
      atBot (nhds 0) := by
    rw [← show (∑ m ∈ Finset.Icc 1 p, ∑ _r ∈ Finset.Icc 1 (p + 1 - m), (0 : ℝ)) ^ 2 = 0 by simp]
    refine (tendsto_finsetSum (Finset.Icc 1 p) fun m _ ↦
      tendsto_finsetSum (Finset.Icc 1 (p + 1 - m)) fun r _ ↦ ?_).pow 2
    have hsh : Tendsto (fun s : ℤ ↦ s + (r : ℤ)) atBot atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b - (r : ℤ), fun s hs ↦ by omega⟩
    have hcb : Tendsto (fun s : ℤ ↦ C * B *
        ∫ ω, (principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ))) ^ 2 ∂μ) atBot (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using ((hξ t).comp hsh).const_mul (C * B)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hcb
  exact ⟨(eventually_lt_atBot t).mono fun _ hst ↦ hmem_of_lt hst,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound⟩
/-- Mutual independence of three $L^2(\mu)$ random variables implies their product belongs to
$L^2(\mu)$ with exact factorized second moment. -/
theorem memLp_and_integral_sq_triple_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hind : iIndepFun ![X, Y, Z] μ) :
    MemLp (fun ω ↦ X ω * Y ω * Z ω) 2 μ ∧
      ∫ ω, (X ω * Y ω * Z ω) ^ 2 ∂μ =
        (∫ ω, (X ω) ^ 2 ∂μ) * (∫ ω, (Y ω) ^ 2 ∂μ) * (∫ ω, (Z ω) ^ 2 ∂μ) := by
  have hsq_ind : iIndepFun (fun i : Fin 3 ↦ (fun x : ℝ ↦ x ^ 2) ∘ (![X, Y, Z] i)) μ :=
    hind.comp (fun _ ↦ fun x : ℝ ↦ x ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hXY2 : Integrable (fun ω ↦ (X ω) ^ 2 * (Y ω) ^ 2) μ :=
    (hsq_ind.indepFun (by decide : (0 : Fin 3) ≠ 1)).integrable_mul
      hX.integrable_sq hY.integrable_sq
  have hXY_Z : (fun ω ↦ (X ω) ^ 2 * (Y ω) ^ 2) ⟂ᵢ[μ] (fun ω ↦ (Z ω) ^ 2) := by
    have hcomp := hsq_ind.indepFun_finsetProd_of_notMem₀ (s := ({0, 1} : Finset (Fin 3))) (i := 2)
      (fun i ↦ by fin_cases i <;> [exact hX.aemeasurable.pow_const 2;
        exact hY.aemeasurable.pow_const 2; exact hZ.aemeasurable.pow_const 2]) (by decide)
    convert hcomp using 1 <;> (ext ω; simp)
  have hXYZ2 : Integrable (fun ω ↦ (X ω * Y ω * Z ω) ^ 2) μ := by
    have h := hXY_Z.integrable_mul hXY2 hZ.integrable_sq
    convert h using 1; ext ω; simp only [Pi.mul_apply]; ring
  refine ⟨(memLp_two_iff_integrable_sq
    ((hX.aestronglyMeasurable.mul hY.aestronglyMeasurable).mul hZ.aestronglyMeasurable)).mpr hXYZ2,
    ?_⟩
  have hprod_eq := hsq_ind.integral_fun_prod_eq_prod_integral (fun i ↦ by
    fin_cases i <;> [exact hX.integrable_sq.aestronglyMeasurable;
      exact hY.integrable_sq.aestronglyMeasurable; exact hZ.integrable_sq.aestronglyMeasurable])
  simp only [Fin.prod_univ_three, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hprod_eq
  simpa only [mul_pow] using hprod_eq
/-- **Stochastic $L^2$ asymptotic stability under past–present–future independence**: mutual
independence (`iIndepFun`) of $\phi_{m-1+r}(s+r)$, $\xi(t, s+r)$, and $y_{s+1-m}$ discharges the
moment-factorization hypothesis of `theorem_asymptotic_stability_stoch`. -/
theorem theorem_asymptotic_stability_stoch_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {y : ℤ → Ω → ℝ}
    (hφL2 : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, MemLp (φ m t) 2 μ)
    (hφB : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ t : ℤ, ∫ ω, (φ m t ω) ^ 2 ∂μ ≤ C)
    (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (y t ω) ^ 2 ∂μ ≤ B)
    (hξL2 : ∀ t s : ℤ, MemLp (fun ω ↦ principalDet p (fun m r ↦ φ m r ω) t s) 2 μ)
    (hξ : ∀ t : ℤ, Tendsto
      (fun s : ℤ ↦ ∫ ω, (principalDet p (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ) atBot (nhds 0))
    (hind : ∀ t s : ℤ, s < t → ∀ m ∈ Finset.Icc 1 p, ∀ r ∈ Finset.Icc 1 (p + 1 - m),
      iIndepFun ![φ (m - 1 + r) (s + (r : ℤ)),
        fun ω ↦ principalDet p (fun j u ↦ φ j u ω) t (s + (r : ℤ)), y (s + 1 - (m : ℤ))] μ) :
    IsAsymptoticallyStableL2 p φ y μ := by
  refine theorem_asymptotic_stability_stoch hφL2 hφB hyL2 hyB hξL2 hξ fun t s hst m hm r hr ↦ ?_
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  have hres := memLp_and_integral_sq_triple_of_iIndepFun
    (hφL2 (m - 1 + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (s + (r : ℤ)))
    (hξL2 t (s + (r : ℤ))) (hyL2 (s + 1 - (m : ℤ))) (hind t s hst m hm r hr)
  exact ⟨hres.1, hres.2.le⟩

end AsymptoticStability

/-! ### 3. Wold–Cramér Decomposition (Existence, Compact Form, $L^2$ Tail Convergence, Uniqueness)
-/

section WoldCramer

/-- Pointwise absolute summability of the Green function:
$\sum_{n=0}^{\infty} |\xi(t, t - n)| < \infty$ for all $t \in \mathbb{Z}$. -/
def HasAbsSummableGreen (p : ℕ) (φ : ℕ → ℤ → ℝ) : Prop :=
  ∀ t : ℤ, Summable (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))|)
theorem hasAbsSummableGreen_def (p : ℕ) (φ : ℕ → ℤ → ℝ) : HasAbsSummableGreen p φ =
    (∀ t : ℤ, Summable (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))|)) := rfl
@[grind =] theorem hasAbsSummableGreen_iff {p : ℕ} {φ : ℕ → ℤ → ℝ} : HasAbsSummableGreen p φ ↔
    ∀ t : ℤ, Summable (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))|) := Iff.rfl
/-- Uniform absolute summability of the Green function (explicitly guarding `tsum`). -/
def HasUniformAbsSummableGreen (p : ℕ) (φ : ℕ → ℤ → ℝ) : Prop :=
  HasAbsSummableGreen p φ ∧
    ∃ C : ℝ, ∀ t : ℤ, ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| ≤ C
theorem hasUniformAbsSummableGreen_def (p : ℕ) (φ : ℕ → ℤ → ℝ) : HasUniformAbsSummableGreen p φ =
    (HasAbsSummableGreen p φ ∧
      ∃ C : ℝ, ∀ t : ℤ, ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| ≤ C) := rfl
@[grind =] theorem hasUniformAbsSummableGreen_iff {p : ℕ} {φ : ℕ → ℤ → ℝ} :
    HasUniformAbsSummableGreen p φ ↔ HasAbsSummableGreen p φ ∧
      ∃ C : ℝ, ∀ t : ℤ, ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| ≤ C := Iff.rfl
theorem HasUniformAbsSummableGreen.hasAbsSummableGreen {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (h : HasUniformAbsSummableGreen p φ) : HasAbsSummableGreen p φ := h.1
theorem HasAbsSummableGreen.one_le_bound {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) {C : ℝ}
    (hC : ∀ t : ℤ, ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| ≤ C) : 1 ≤ C := by
  have h0 := (habs 0).le_tsum 0 (fun _ _ ↦ abs_nonneg _)
  simp only [Nat.cast_zero, sub_zero, principalDet_self, abs_one] at h0
  exact h0.trans (hC 0)
theorem HasUniformAbsSummableGreen.exists_gt_one_bound {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (h : HasUniformAbsSummableGreen p φ) :
    ∃ C : ℝ, 1 < C ∧ ∀ t : ℤ, ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| ≤ C := by
  obtain ⟨C, hC⟩ := h.2
  exact ⟨C + 1, by linarith [h.1.one_le_bound hC], fun t ↦ (hC t).trans (by linarith)⟩
/-- Uniform absolute summability of $\xi(t, r)$ implies uniform boundedness of all $\phi_m(t)$. -/
theorem HasUniformAbsSummableGreen.arCoeff_bounded {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (h : HasUniformAbsSummableGreen p φ) :
    ∀ m ∈ Finset.Icc 1 p, ∃ B : ℝ, ∀ t : ℤ, |φ m t| ≤ B := by
  obtain ⟨C, hC⟩ := h.2
  have hpart : ∀ t : ℤ, ∑ r ∈ Finset.Icc (t - (p : ℤ)) t, |principalDet p φ t r| ≤ C := fun t ↦ by
    have hrew := finset_sum_Icc_eq_range t (p + 1) (fun r ↦ |principalDet p φ t r|)
    rw [show t - ((p + 1 : ℕ) : ℤ) + 1 = t - (p : ℤ) by push_cast; ring] at hrew
    rw [hrew]
    exact ((h.1 t).sum_le_tsum (Finset.range (p + 1)) (fun _ _ ↦ abs_nonneg _)).trans (hC t)
  exact fun m hm ↦ ⟨C * (1 + C) ^ (p - 1), abs_arCoeff_le_of_sum_abs_principalDet_le hpart m hm⟩
theorem HasAbsSummableGreen.tendsto_atBot_zero {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0) :=
  (tendsto_atBot_iff_tendsto_nat_sub _ t 0).mpr (habs t).of_abs.tendsto_atTop_zero
/-- Absolute summability of `maHessenbergCoeff` with explicit bound $(1 + q B_\theta)\sum |\xi|$.
-/
theorem summable_abs_maHessenbergCoeff {p q : ℕ} {φ θ : ℕ → ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (t : ℤ) :
    Summable (fun n : ℕ ↦ |maHessenbergCoeff p q φ θ t (t - (n : ℤ))|) ∧
      ∑' n : ℕ, |maHessenbergCoeff p q φ θ t (t - (n : ℤ))| ≤
        (1 + (q : ℝ) * max 0 Bθ) * ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| := by
  let B := max 0 Bθ
  let g (l n : ℕ) : ℝ := if l ≤ n then |principalDet p φ t (t - ((n - l : ℕ) : ℤ))| else 0
  have hg : ∀ l : ℕ, HasSum (g l) (∑' k : ℕ, |principalDet p φ t (t - (k : ℤ))|) := fun l ↦
    hasSum_nat_shift_zero l (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
      (fun k ↦ by simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]) (habs t).hasSum
  have hmaj : HasSum (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))| +
        B * ∑ l ∈ Finset.Icc 1 q, g l n)
      ((1 + (q : ℝ) * B) * ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))|) := by
    have h1 := (habs t).hasSum.add ((hasSum_sum (s := Finset.Icc 1 q) fun l _ ↦ hg l).mul_left B)
    convert h1 using 1
    rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]; ring
  have hle : ∀ n : ℕ, |maHessenbergCoeff p q φ θ t (t - (n : ℤ))| ≤
      |principalDet p φ t (t - (n : ℤ))| + B * ∑ l ∈ Finset.Icc 1 q, g l n := fun n ↦ by
    rw [maHessenbergCoeff_def]
    refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [abs_mul]; by_cases hln : l ≤ n
    · rw [show t - (n : ℤ) + (l : ℤ) = t - ((n - l : ℕ) : ℤ) by omega, mul_comm]
      have hge : g l n = |principalDet p φ t (t - ((n - l : ℕ) : ℤ))| := by simp [g, hln]
      rw [hge]
      exact mul_le_mul_of_nonneg_right ((hθ l hl _).trans (le_max_right 0 Bθ)) (abs_nonneg _)
    · rw [principalDet_of_lt _ _ (by omega), abs_zero, zero_mul]
      have hge : g l n = 0 := by simp [g, hln]
      rw [hge, mul_zero]
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hmaj.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hmaj.summable).trans_eq hmaj.tsum_eq⟩
theorem summable_sq_maHessenbergCoeff {p q : ℕ} {φ θ : ℕ → ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (t : ℤ) :
    Summable (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2) :=
  summable_sq_of_summable_abs (summable_abs_maHessenbergCoeff habs hθ t).1
theorem summable_sq_maHessenbergCoeff_mul_sigmaSq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Summable (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ))) := by
  obtain ⟨M, _, hM⟩ := hε.exists_sigmaSq_bound
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hε.sigmaSq_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left (hM _).2 (sq_nonneg _))
    ((summable_sq_maHessenbergCoeff habs hθ t).mul_right M)
theorem summable_principalDet_mul_drift {p : ℕ} {φ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) {Bd : ℝ} (hBd : ∀ t : ℤ, |drift t| ≤ Bd) (t : ℤ) :
    Summable (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) :=
  (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBd _) (abs_nonneg _))
    ((habs t).mul_right Bd)).of_abs
/-- Deterministic component $\sum_{n=0}^{\infty} \xi(t, t - n)\,\varphi(t - n)$. -/
noncomputable def woldCramerDet (p : ℕ) (φ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))
theorem woldCramerDet_def (p : ℕ) (φ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (t : ℤ) :
    woldCramerDet p φ drift t =
      ∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)) := rfl

section WoldCramerDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Mean-zero stochastic component $\sum_{n=0}^{\infty} \xi_q(t, t - n)\,\varepsilon_{t - n}$
in `Lp ℝ 2 μ`. -/
noncomputable def woldCramerRandLp (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω)
    (t : ℤ) : Lp ℝ 2 μ :=
  ∑' n : ℕ, maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))
theorem woldCramerRandLp_def (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω)
    (t : ℤ) : woldCramerRandLp p q φ θ ε μ t =
      ∑' n : ℕ, maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ))) := rfl
/-- Full Wold–Cramér decomposition element in `Lp ℝ 2 μ`. -/
noncomputable def woldCramerLp (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) : Lp ℝ 2 μ :=
  toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t) + woldCramerRandLp p q φ θ ε μ t
theorem woldCramerLp_def (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) : woldCramerLp p q φ θ drift ε μ t =
      toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t) + woldCramerRandLp p q φ θ ε μ t := rfl
/-- Canonical real-valued stochastic process representing `woldCramerLp`. -/
noncomputable def woldCramerProcess (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) (ω : Ω) : ℝ :=
  (woldCramerLp p q φ θ drift ε μ t : Ω → ℝ) ω
theorem woldCramerProcess_def (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) :
    woldCramerProcess p q φ θ drift ε μ t = (woldCramerLp p q φ θ drift ε μ t : Ω → ℝ) := rfl
theorem memLp_woldCramerProcess (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) : MemLp (woldCramerProcess p q φ θ drift ε μ t) 2 μ :=
  Lp.memLp _
theorem toLpOrZero_woldCramerProcess (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (μ : Measure Ω) (t : ℤ) :
    toLpOrZero μ (woldCramerProcess p q φ θ drift ε μ t) = woldCramerLp p q φ θ drift ε μ t := by
  rw [toLpOrZero_of_memLp (memLp_woldCramerProcess p q φ θ drift ε μ t)]
  exact Lp.ext (MemLp.coeFn_toLp _)

end WoldCramerDefs

/-- Exact recurrence for `woldCramerDet`. -/
theorem woldCramerDet_rec {p : ℕ} {φ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ}
    (habs : HasAbsSummableGreen p φ) {Bd : ℝ} (hBd : ∀ t : ℤ, |drift t| ≤ Bd) (t : ℤ) :
    woldCramerDet p φ drift t =
      drift t + ∑ m ∈ Finset.Icc 1 p, φ m t * woldCramerDet p φ drift (t - (m : ℤ)) := by
  rw [woldCramerDet_def, (summable_principalDet_mul_drift habs hBd t).tsum_eq_zero_add]
  simp only [Nat.cast_zero, sub_zero, principalDet_self, one_mul]; congr 1
  have hshift : ∀ m ∈ Finset.Icc 1 p,
      HasSum (fun n : ℕ ↦ φ m t * (principalDet p φ (t - (m : ℤ)) (t - ((n + 1 : ℕ) : ℤ)) *
          drift (t - ((n + 1 : ℕ) : ℤ)))) (φ m t * woldCramerDet p φ drift (t - (m : ℤ))) := by
    intro m hm; obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    refine HasSum.mul_left (φ m t) (hasSum_nat_shift_zero (m - 1)
      (fun i hi ↦ by rw [principalDet_of_lt _ _ (by omega), zero_mul])
      (fun k ↦ by rw [show t - ((k + (m - 1) + 1 : ℕ) : ℤ) = (t - (m : ℤ)) - (k : ℤ) by omega])
      (summable_principalDet_mul_drift habs hBd (t - (m : ℤ))).hasSum)
  have hterm : (fun n : ℕ ↦ principalDet p φ t (t - ((n + 1 : ℕ) : ℤ)) *
      drift (t - ((n + 1 : ℕ) : ℤ))) = fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 p,
        φ m t * (principalDet p φ (t - (m : ℤ)) (t - ((n + 1 : ℕ) : ℤ)) *
          drift (t - ((n + 1 : ℕ) : ℤ))) := funext fun n ↦ by
    rw [principalDet_forward_rec p φ (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hterm, (hasSum_sum hshift).tsum_eq]
private lemma principalDet_all_rec (p : ℕ) (φ : ℕ → ℤ → ℝ) (t u : ℤ) :
    principalDet p φ t u =
      (if u = t then 1 else 0) +
        ∑ m ∈ Finset.Icc 1 p, φ m t * principalDet p φ (t - (m : ℤ)) u := by
  rcases lt_trichotomy u t with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt.ne h)), zero_add]
    exact principalDet_forward_rec p φ hlt
  · rw [principalDet_self, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      Finset.sum_eq_zero fun m hm ↦ by
        rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hm).1; omega), mul_zero],
      add_zero]
  · rw [principalDet_of_lt _ _ hgt, ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt.ne' h)), zero_add]
    exact (Finset.sum_eq_zero fun m hm ↦ by
      rw [principalDet_of_lt _ _ (by have := (Finset.mem_Icc.mp hm).1; omega), mul_zero]).symm
private lemma maHessenbergCoeff_all_rec (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (t : ℤ) (n : ℕ) :
    maHessenbergCoeff p q φ θ t (t - (n : ℤ)) =
      (if n = 0 then (1 : ℝ) else 0) + (∑ l ∈ Finset.Icc 1 q, if n = l then θ l t else 0) +
        ∑ m ∈ Finset.Icc 1 p, φ m t * maHessenbergCoeff p q φ θ (t - (m : ℤ)) (t - (n : ℤ)) := by
  rw [maHessenbergCoeff_def, principalDet_all_rec p φ t (t - (n : ℤ))]
  have h1 : (if t - (n : ℤ) = t then (1 : ℝ) else 0) = if n = 0 then 1 else 0 := by
    split_ifs <;> first | rfl | (exfalso; omega)
  have h2 : (∑ l ∈ Finset.Icc 1 q,
      principalDet p φ t (t - (n : ℤ) + (l : ℤ)) * θ l (t - (n : ℤ) + (l : ℤ))) =
      (∑ l ∈ Finset.Icc 1 q, if n = l then θ l t else 0) +
        ∑ m ∈ Finset.Icc 1 p, φ m t * ∑ l ∈ Finset.Icc 1 q,
          principalDet p φ (t - (m : ℤ)) (t - (n : ℤ) + (l : ℤ)) * θ l (t - (n : ℤ) + (l : ℤ)) := by
    have hs : ∀ l ∈ Finset.Icc 1 q,
        principalDet p φ t (t - (n : ℤ) + (l : ℤ)) * θ l (t - (n : ℤ) + (l : ℤ)) =
          (if n = l then θ l t else 0) + ∑ m ∈ Finset.Icc 1 p,
            φ m t * (principalDet p φ (t - (m : ℤ)) (t - (n : ℤ) + (l : ℤ)) *
              θ l (t - (n : ℤ) + (l : ℤ))) := fun l _ ↦ by
      rw [principalDet_all_rec p φ t (t - (n : ℤ) + (l : ℤ)), add_mul, Finset.sum_mul]; congr 1
      · by_cases hnl : n = l
        · subst hnl; simp
        · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_mul,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnl h))]
      · exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, h2]
  have hsum : (∑ m ∈ Finset.Icc 1 p, φ m t * principalDet p φ (t - (m : ℤ)) (t - (n : ℤ))) +
      (∑ m ∈ Finset.Icc 1 p, φ m t * ∑ l ∈ Finset.Icc 1 q,
        principalDet p φ (t - (m : ℤ)) (t - (n : ℤ) + (l : ℤ)) * θ l (t - (n : ℤ) + (l : ℤ))) =
      ∑ m ∈ Finset.Icc 1 p, φ m t * maHessenbergCoeff p q φ θ (t - (m : ℤ)) (t - (n : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_add, ← maHessenbergCoeff_def]
  linarith

section WoldCramerTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}
omit [IsProbabilityMeasure μ] in
private lemma memLp_homSol {y : ℤ → Ω → ℝ} (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ) (t s : ℤ) :
    MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) 2 μ := by
  have h := memLp_finsetSum' (Finset.Icc 1 p) fun m _ ↦
    (hyL2 (s + 1 - (m : ℤ))).const_mul (fundamentalSol p φ m t s)
  convert h using 1; ext ω; simp only [homSol_def, Finset.sum_apply]
/-- Exact TV-ARMA($p, q$) recurrence for `woldCramerLp` in `Lp ℝ 2 μ`. -/
theorem woldCramerLp_rec (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    woldCramerLp p q φ θ drift ε μ t = toLpOrZero μ (fun _ ↦ drift t) +
      (∑ m ∈ Finset.Icc 1 p, φ m t • woldCramerLp p q φ θ drift ε μ (t - (m : ℤ))) +
      toLpOrZero μ (maProcess q θ ε t) := by
  have hdetLp : toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t) =
      toLpOrZero μ (fun _ ↦ drift t) + ∑ m ∈ Finset.Icc 1 p,
        φ m t • toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift (t - (m : ℤ))) := by
    simp_rw [toLpOrZero_const (μ := μ), smul_smul, ← Finset.sum_smul, ← add_smul]
    rw [woldCramerDet_rec habs hd t]
  have hrandLp : woldCramerRandLp p q φ θ ε μ t = toLpOrZero μ (maProcess q θ ε t) +
      ∑ m ∈ Finset.Icc 1 p, φ m t • woldCramerRandLp p q φ θ ε μ (t - (m : ℤ)) := by
    have h0 : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) • toLpOrZero μ (ε (t - (n : ℤ))))
        (toLpOrZero μ (ε t)) := by
      have heq : (fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) • toLpOrZero μ (ε (t - (n : ℤ)))) =
          fun n ↦ if n = 0 then toLpOrZero μ (ε t) else 0 :=
        funext fun n ↦ by split_ifs with h <;> simp [h]
      rw [heq]; exact hasSum_ite_eq 0 _
    have hma : HasSum (fun n : ℕ ↦ (∑ l ∈ Finset.Icc 1 q, if n = l then θ l t else 0) •
          toLpOrZero μ (ε (t - (n : ℤ))))
        (∑ l ∈ Finset.Icc 1 q, θ l t • toLpOrZero μ (ε (t - (l : ℤ)))) := by
      simpa only [Finset.sum_smul] using hasSum_sum fun l _ ↦ by
        have heq : (fun n : ℕ ↦ (if n = l then θ l t else 0) • toLpOrZero μ (ε (t - (n : ℤ)))) =
            fun n ↦ if n = l then θ l t • toLpOrZero μ (ε (t - (l : ℤ))) else 0 :=
          funext fun n ↦ by split_ifs with h <;> simp [h]
        rw [heq]; exact hasSum_ite_eq l _
    have har : HasSum (fun n : ℕ ↦ (∑ m ∈ Finset.Icc 1 p,
          φ m t * maHessenbergCoeff p q φ θ (t - (m : ℤ)) (t - (n : ℤ))) •
            toLpOrZero μ (ε (t - (n : ℤ))))
        (∑ m ∈ Finset.Icc 1 p, φ m t • woldCramerRandLp p q φ θ ε μ (t - (m : ℤ))) := by
      simpa only [Finset.sum_smul] using hasSum_sum fun m _ ↦ by
        have hbase : HasSum (fun k : ℕ ↦
            maHessenbergCoeff p q φ θ (t - (m : ℤ)) ((t - (m : ℤ)) - (k : ℤ)) •
              toLpOrZero μ (ε ((t - (m : ℤ)) - (k : ℤ))))
            (woldCramerRandLp p q φ θ ε μ (t - (m : ℤ))) :=
          ((hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr
            (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε (t - (m : ℤ)))).hasSum
        have hsh : HasSum (fun n : ℕ ↦
            maHessenbergCoeff p q φ θ (t - (m : ℤ)) (t - (n : ℤ)) •
              toLpOrZero μ (ε (t - (n : ℤ))))
            (woldCramerRandLp p q φ θ ε μ (t - (m : ℤ))) :=
          hasSum_nat_shift_zero m
            (fun i hi ↦ by rw [maHessenbergCoeff_of_lt _ _ _ _ (by omega), zero_smul])
            (fun k ↦ by rw [show t - ((k + m : ℕ) : ℤ) = (t - (m : ℤ)) - (k : ℤ) by omega]) hbase
        simpa only [mul_smul] using hsh.const_smul (φ m t)
    have heq : (fun n : ℕ ↦ maHessenbergCoeff p q φ θ t (t - (n : ℤ)) •
        toLpOrZero μ (ε (t - (n : ℤ)))) = fun n : ℕ ↦
        ((if n = 0 then (1 : ℝ) else 0) • toLpOrZero μ (ε (t - (n : ℤ))) +
          (∑ l ∈ Finset.Icc 1 q, if n = l then θ l t else 0) • toLpOrZero μ (ε (t - (n : ℤ)))) +
          (∑ m ∈ Finset.Icc 1 p, φ m t * maHessenbergCoeff p q φ θ (t - (m : ℤ)) (t - (n : ℤ))) •
            toLpOrZero μ (ε (t - (n : ℤ))) := funext fun n ↦ by
      rw [maHessenbergCoeff_all_rec p q φ θ t n, add_smul, add_smul]
    rw [woldCramerRandLp_def, heq, ((h0.add hma).add har).tsum_eq, hε.toLp_maProcess q θ t]
  rw [woldCramerLp_def, hdetLp, hrandLp]
  simp_rw [woldCramerLp_def, smul_add, Finset.sum_add_distrib]; abel
/-- **Wold–Cramér Existence**: `woldCramerProcess` is an $L^2(\mu)$ solution of DTV-ARMA($p, q$).
-/
theorem solvesDTVARMA_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) :
    SolvesDTVARMA p q φ θ drift ε (woldCramerProcess p q φ θ drift ε μ) μ := by
  intro t
  have hmem_ar : MemLp (fun ω ↦ ∑ m ∈ Finset.Icc 1 p,
      φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω) 2 μ := by
    have h := memLp_finsetSum' (Finset.Icc 1 p) fun m _ ↦
      (memLp_woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ))).const_mul (φ m t)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  have hmem_da : MemLp (fun ω ↦ drift t + ∑ m ∈ Finset.Icc 1 p,
      φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω) 2 μ :=
    (memLp_const (drift t)).add hmem_ar
  have hmem_rhs : MemLp (fun ω ↦ drift t + (∑ m ∈ Finset.Icc 1 p,
      φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω) +
      maProcess q θ ε t ω) 2 μ := hmem_da.add (hε.memLp_maProcess q θ t)
  have heq : woldCramerLp p q φ θ drift ε μ t = toLpOrZero μ (fun ω ↦ drift t +
      (∑ m ∈ Finset.Icc 1 p, φ m t * woldCramerProcess p q φ θ drift ε μ (t - (m : ℤ)) ω) +
      maProcess q θ ε t ω) := by
    rw [woldCramerLp_rec habs hd hθ hε t,
      toLpOrZero_add hmem_da (hε.memLp_maProcess q θ t),
      toLpOrZero_add (memLp_const (drift t)) hmem_ar,
      toLpOrZero_finset_sum (Finset.Icc 1 p) _ fun m _ ↦ (memLp_woldCramerProcess ..).const_mul _]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [toLpOrZero_smul _ (memLp_woldCramerProcess ..), toLpOrZero_woldCramerProcess]
  filter_upwards [coeFn_toLpOrZero_of_memLp hmem_rhs] with ω hω
  rw [woldCramerProcess_def, heq, hω]
/-- **Compact forcing-term representation**: in `Lp ℝ 2 μ`,
$y_t = \sum_{n=0}^{\infty} \xi(t, t - n)\,(\varphi(t - n) + u_{t - n})$. -/
theorem woldCramerLp_eq_compact_tsum (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    woldCramerLp p q φ θ drift ε μ t = ∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) •
      toLpOrZero μ (fun ω ↦ drift (t - (n : ℤ)) + maProcess q θ ε (t - (n : ℤ)) ω) := by
  let B := max 0 Bθ
  obtain ⟨M, _, hM⟩ := hε.exists_sigmaSq_bound
  have hnorm_ε : ∀ r : ℤ, ‖toLpOrZero μ (ε r)‖ ≤ Real.sqrt M := fun r ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), hε.norm_sq_toLp r]; exact Real.sqrt_le_sqrt (hM r).2
  have hdet : HasSum (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) •
      toLpOrZero μ (fun _ ↦ drift (t - (n : ℤ))))
      (toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t)) := by
    simp_rw [toLpOrZero_const (μ := μ), smul_smul]
    exact (summable_principalDet_mul_drift habs hd t).hasSum.smul_const _
  have he0 : Summable (fun n : ℕ ↦
      principalDet p φ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))) :=
    Summable.of_norm_bounded (g := fun n ↦ |principalDet p φ t (t - (n : ℤ))| * Real.sqrt M)
      ((habs t).mul_right (Real.sqrt M)) fun n ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hnorm_ε _) (abs_nonneg _)
  have hel : ∀ l ∈ Finset.Icc 1 q,
      HasSum (fun n : ℕ ↦ (principalDet p φ t (t - (n : ℤ)) * θ l (t - (n : ℤ))) •
          toLpOrZero μ (ε (t - (n : ℤ) - (l : ℤ))))
        (∑' k : ℕ, (principalDet p φ t (t - (k : ℤ) + (l : ℤ)) * θ l (t - (k : ℤ) + (l : ℤ))) •
          toLpOrZero μ (ε (t - (k : ℤ)))) ∧
      Summable (fun k : ℕ ↦ (principalDet p φ t (t - (k : ℤ) + (l : ℤ)) *
          θ l (t - (k : ℤ) + (l : ℤ))) • toLpOrZero μ (ε (t - (k : ℤ)))) := by
    intro l hl
    have hs : Summable (fun n : ℕ ↦ (principalDet p φ t (t - (n : ℤ)) * θ l (t - (n : ℤ))) •
        toLpOrZero μ (ε (t - (n : ℤ) - (l : ℤ)))) :=
      Summable.of_norm_bounded (g := fun n ↦ |principalDet p φ t (t - (n : ℤ))| * B * Real.sqrt M)
        (((habs t).mul_right B).mul_right (Real.sqrt M)) fun n ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left ((hθ l hl _).trans (le_max_right 0 Bθ)) (abs_nonneg _))
          (hnorm_ε _) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (le_max_left 0 Bθ))
    have hsh : HasSum (fun k : ℕ ↦ (principalDet p φ t (t - (k : ℤ) + (l : ℤ)) *
          θ l (t - (k : ℤ) + (l : ℤ))) • toLpOrZero μ (ε (t - (k : ℤ))))
        (∑' n : ℕ, (principalDet p φ t (t - (n : ℤ)) * θ l (t - (n : ℤ))) •
          toLpOrZero μ (ε (t - (n : ℤ) - (l : ℤ)))) :=
      hasSum_nat_shift_zero l
        (fun i hi ↦ by rw [principalDet_of_lt _ _ (by omega), zero_mul, zero_smul])
        (fun n ↦ by
          rw [show t - ((n + l : ℕ) : ℤ) + (l : ℤ) = t - (n : ℤ) by omega,
            show t - ((n + l : ℕ) : ℤ) = t - (n : ℤ) - (l : ℤ) by omega]) hs.hasSum
    exact ⟨hsh.tsum_eq.symm ▸ hs.hasSum, hsh.summable⟩
  have hsum_u : HasSum (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) •
      toLpOrZero μ (maProcess q θ ε (t - (n : ℤ)))) (woldCramerRandLp p q φ θ ε μ t) := by
    have hsplit : (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) •
        toLpOrZero μ (maProcess q θ ε (t - (n : ℤ)))) = fun n : ℕ ↦
        principalDet p φ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ))) +
          ∑ l ∈ Finset.Icc 1 q, (principalDet p φ t (t - (n : ℤ)) * θ l (t - (n : ℤ))) •
            toLpOrZero μ (ε (t - (n : ℤ) - (l : ℤ))) := funext fun n ↦ by
      rw [hε.toLp_maProcess q θ (t - (n : ℤ)), smul_add, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
    rw [hsplit]
    have htot := he0.hasSum.add (hasSum_sum fun l hl ↦ (hel l hl).1)
    have hcomb := he0.hasSum.add (hasSum_sum fun l hl ↦ (hel l hl).2.hasSum)
    have htarget : (∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))) +
        (∑ l ∈ Finset.Icc 1 q, ∑' k : ℕ, (principalDet p φ t (t - (k : ℤ) + (l : ℤ)) *
          θ l (t - (k : ℤ) + (l : ℤ))) • toLpOrZero μ (ε (t - (k : ℤ)))) =
        woldCramerRandLp p q φ θ ε μ t := by
      rw [← hcomb.tsum_eq, woldCramerRandLp_def]
      exact tsum_congr fun k ↦ by rw [maHessenbergCoeff_def, add_smul, Finset.sum_smul]
    rwa [htarget] at htot
  have htot := hdet.add hsum_u
  have hcongr : (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) •
      toLpOrZero μ (fun _ ↦ drift (t - (n : ℤ))) +
      principalDet p φ t (t - (n : ℤ)) • toLpOrZero μ (maProcess q θ ε (t - (n : ℤ)))) =
      fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) •
        toLpOrZero μ (fun ω ↦ drift (t - (n : ℤ)) + maProcess q θ ε (t - (n : ℤ)) ω) :=
    funext fun n ↦ by
      rw [← smul_add, ← toLpOrZero_add (memLp_const _) (hε.memLp_maProcess q θ _)]
  rw [woldCramerLp_def, ← htot.tsum_eq, hcongr]
/-- Orthogonality in `Lp ℝ 2 μ` of the deterministic and random parts of `woldCramerLp`. -/
theorem inner_woldCramerDet_woldCramerRandLp_eq_zero (drift : ℤ → ℝ)
    (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    ⟪toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t), woldCramerRandLp p q φ θ ε μ t⟫_ℝ = 0 := by
  rw [toLpOrZero_const, ← toLpOrZero_of_memLp (memLp_const (1 : ℝ)), inner_smul_left, conj_trivial,
    inner_const_one_Lp, woldCramerRandLp_def,
    hε.integral_tsum_smul_toLp_eq_zero (fun _ _ h ↦ by omega)
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t), mul_zero]
/-- $L^2$ convergence equivalence: the Wold–Cramér innovation series converges in `Lp ℝ 2 μ` if and
only if $\sum_{n=0}^\infty \xi_q(t, t - n)^2\,\sigma^2(t - n) < \infty$. -/
theorem summable_woldCramerRandLp_iff (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Summable (fun n : ℕ ↦
      maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))) ↔
      Summable (fun n : ℕ ↦
        (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ))) :=
  hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _
/-- Under a uniform positive variance lower bound $0 < c \le \sigma^2(r) \le M$, $L^2$ convergence
of the innovation series is equivalent to $\sum_{n=0}^\infty \xi_q(t, t - n)^2 < \infty$. -/
theorem summable_woldCramerRandLp_iff_sq (hε : IsInnovationProcess ε σSq μ) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ r : ℤ, c ≤ σSq r) (t : ℤ) :
    Summable (fun n : ℕ ↦
      maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))) ↔
      Summable (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2) := by
  rw [summable_woldCramerRandLp_iff hε t]; obtain ⟨M, _, hM⟩ := hε.exists_sigmaSq_bound
  refine ⟨fun h ↦ Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) (h.mul_right c⁻¹),
    fun h ↦ Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (hε.sigmaSq_nonneg _))
      (fun _ ↦ mul_le_mul_of_nonneg_left (hM _).2 (sq_nonneg _)) (h.mul_right M)⟩
  calc (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2
    _ = (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * c * c⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlow _) (sq_nonneg _)) (inv_nonneg.mpr hc.le)
/-- Second $L^2$ tail limit: $\sum_{r = s + 1 - q}^s \xi_{s, q}(t, r)\,\varepsilon_r \to 0$ in
$L^2(\mu)$ as $s \to -\infty$. -/
theorem tendsto_obsMa_tail_L2_zero
    (hξ : ∀ t : ℤ, Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0))
    {Bθ : ℝ} (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦ ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
        obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)) atBot (nhds 0) := by
  let B := max 0 Bθ; have hB0 : 0 ≤ B := le_max_left 0 Bθ
  obtain ⟨M, hMpos, hM⟩ := hε.exists_sigmaSq_bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ s : ℤ, ‖∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
      obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)‖ ≤
      Real.sqrt ((q : ℝ) * M) * B * ∑ j ∈ Finset.Icc 1 q, |principalDet p φ t (s + (j : ℤ))| := by
    intro s
    set S : ℝ := B * ∑ j ∈ Finset.Icc 1 q, |principalDet p φ t (s + (j : ℤ))|
    have hcoeff : ∀ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
        |obsMaHessenbergCoeff p q φ θ s t r| ≤ S := by
      intro r hr; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      rw [obsMaHessenbergCoeff_of_le p q φ θ hr2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub : (∑ l ∈ Finset.Icc (s + 1 - r).toNat q,
            |principalDet p φ t (r + (l : ℤ)) * θ l (r + (l : ℤ))|) ≤
          B * ∑ l ∈ Finset.Icc (s + 1 - r).toNat q, |principalDet p φ t (r + (l : ℤ))| := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
        obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl; rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hθ l (Finset.mem_Icc.mpr ⟨by omega, hl2⟩) _).trans (le_max_right 0 Bθ)) (abs_nonneg _)
      refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hB0)
      have hrew : (∑ l ∈ Finset.Icc (s + 1 - r).toNat q, |principalDet p φ t (r + (l : ℤ))|) =
          ∑ j ∈ Finset.Icc 1 (r + (q : ℤ) - s).toNat, |principalDet p φ t (s + (j : ℤ))| :=
        Finset.sum_nbij' (fun l ↦ (r + (l : ℤ) - s).toNat) (fun j ↦ (s + (j : ℤ) - r).toNat)
          (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
            by have := Finset.mem_Icc.mp hl; omega⟩)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hj; omega,
            by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun l hl ↦ by have := Finset.mem_Icc.mp hl; omega)
          (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
          (fun l hl ↦ by have := Finset.mem_Icc.mp hl; congr 2; omega)
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ ↦ abs_nonneg _)
    have hS0 : 0 ≤ S := mul_nonneg hB0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsq : ‖∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
        obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)‖ ^ 2 ≤
        (Real.sqrt ((q : ℝ) * M) * S) ^ 2 := by
      rw [hε.norm_sq_finset_sum_toLp]
      have hle : ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
            (obsMaHessenbergCoeff p q φ θ s t r) ^ 2 * σSq r ≤
          ∑ _r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, S ^ 2 * M :=
        Finset.sum_le_sum fun r hr ↦ mul_le_mul
          (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoeff r hr) 2)
          (hM r).2 (hε.sigmaSq_nonneg r) (sq_nonneg S)
      refine hle.trans ?_
      rw [Finset.sum_const, Int.card_Icc, show (s + 1 - (s + 1 - (q : ℤ))).toNat = q by omega,
        nsmul_eq_mul, mul_pow (Real.sqrt _),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg q) hMpos.le)]
      exact le_of_eq (by ring)
    have hnr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hS0)] at hnr
    simpa only [S, mul_assoc] using hnr
  have hlim : Tendsto (fun s : ℤ ↦ Real.sqrt ((q : ℝ) * M) * B *
      ∑ j ∈ Finset.Icc 1 q, |principalDet p φ t (s + (j : ℤ))|) atBot (nhds 0) := by
    have h0 : Real.sqrt ((q : ℝ) * M) * B * (∑ _j ∈ Finset.Icc 1 q, (0 : ℝ)) = 0 := by simp
    rw [← h0]; refine (tendsto_finsetSum (Finset.Icc 1 q) fun j _ ↦ ?_).const_mul _
    have hsh : Tendsto (fun s : ℤ ↦ s + (j : ℤ)) atBot atBot :=
      tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b - (j : ℤ), fun s hs ↦ by omega⟩
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp ((hξ t).comp hsh)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) hbound
private lemma arma_explicit_rep_Lp {y : ℤ → Ω → ℝ} (hε : IsInnovationProcess ε σSq μ)
    (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ) (hsol : SolvesDTVARMA p q φ θ drift ε y μ)
    {s t : ℤ} (hst : s < t) :
    toLpOrZero μ (y t) = toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) +
      toLpOrZero μ (fun _ ↦ ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r)) +
      (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
        obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)) := by
  have hhomL2 : MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) 2 μ := memLp_homSol hyL2 t s
  have hs1L2 : MemLp (fun ω ↦ ∑ r ∈ Finset.Icc (s + 1) t,
      maHessenbergCoeff p q φ θ t r * ε r ω) 2 μ := by
    have h := memLp_finsetSum' (Finset.Icc (s + 1) t) fun r _ ↦
      (hε.memLp r).const_mul (maHessenbergCoeff p q φ θ t r)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  have hs2L2 : MemLp (fun ω ↦ ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
      obsMaHessenbergCoeff p q φ θ s t r * ε r ω) 2 μ := by
    have h := memLp_finsetSum' (Finset.Icc (s + 1 - (q : ℤ)) s) fun r _ ↦
      (hε.memLp r).const_mul (obsMaHessenbergCoeff p q φ θ s t r)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  have hs1 : (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r)) =
      toLpOrZero μ (fun ω ↦ ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r ω) := by
    rw [toLpOrZero_finset_sum (Finset.Icc (s + 1) t) _ fun r _ ↦ (hε.memLp r).const_mul _]
    exact Finset.sum_congr rfl fun r _ ↦ (toLpOrZero_smul _ (hε.memLp r)).symm
  have hs2 : (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
        obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)) =
      toLpOrZero μ (fun ω ↦ ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
        obsMaHessenbergCoeff p q φ θ s t r * ε r ω) := by
    rw [toLpOrZero_finset_sum (Finset.Icc (s + 1 - (q : ℤ)) s) _ fun r _ ↦ (hε.memLp r).const_mul _]
    exact Finset.sum_congr rfl fun r _ ↦ (toLpOrZero_smul _ (hε.memLp r)).symm
  have hm12 : MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s +
      ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) 2 μ :=
    hhomL2.add (memLp_const _)
  have hm123 : MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r ω) 2 μ := hm12.add hs1L2
  have hm1234 : MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s +
      (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r ω) +
      ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r ω) 2 μ :=
    hm123.add hs2L2
  rw [hs1, hs2, ← toLpOrZero_add hhomL2 (memLp_const _), ← toLpOrZero_add hm12 hs1L2,
    ← toLpOrZero_add hm123 hs2L2]
  have hrep := arma_explicit_rep_eventually (F := ae μ) (p := p) (q := q)
    (φ := fun m r _ ↦ φ m r) (θ := fun l r _ ↦ θ l r) (drift := fun r _ ↦ drift r)
    (y := y) (ε := ε) (fun r _ ↦ by
      filter_upwards [hsol r] with ω hω; simpa only [maProcess_apply] using hω) hst
  apply Lp.ext
  filter_upwards [hrep, coeFn_toLpOrZero_of_memLp (hyL2 t),
    coeFn_toLpOrZero_of_memLp hm1234] with ω hr hy1 h2
  rw [hy1, h2]; simp only [principalDet_eval, fundamentalSol_eval, maHessenbergCoeff_eval,
    obsMaHessenbergCoeff_eval] at hr
  simpa only [homSol_def] using hr
private lemma tendsto_partial_det_and_rand_Lp (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Tendsto (fun s : ℤ ↦
      toLpOrZero μ (fun _ ↦ ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
        ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r))
      atBot (nhds (woldCramerLp p q φ θ drift ε μ t)) := by
  rw [tendsto_atBot_iff_tendsto_nat_sub _ t]
  have hrew : ∀ N : ℕ,
      toLpOrZero μ (fun _ ↦ ∑ r ∈ Finset.Icc (t - (N : ℤ) + 1) t, principalDet p φ t r * drift r) +
        (∑ r ∈ Finset.Icc (t - (N : ℤ) + 1) t,
          maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r)) =
      (∑ n ∈ Finset.range N, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) •
        (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) +
        ∑ n ∈ Finset.range N,
          maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ))) := fun N ↦ by
    rw [toLpOrZero_const (μ := μ),
      finset_sum_Icc_eq_range t N (fun r ↦ principalDet p φ t r * drift r),
      finset_sum_Icc_eq_range t N (fun r ↦ maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r))]
  simp_rw [hrew]; rw [woldCramerLp_def, toLpOrZero_const (μ := μ)]
  exact ((summable_principalDet_mul_drift habs hd t).hasSum.tendsto_sum_nat.smul_const _).add
    (((hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t)).hasSum.tendsto_sum_nat)
/-- **Asymptotic stability of the Wold–Cramér decomposition** (without assuming bounded AR
coefficients). -/
theorem isAsymptoticallyStableL2_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) :
    IsAsymptoticallyStableL2 p (fun m r _ ↦ φ m r) (woldCramerProcess p q φ θ drift ε μ) μ := by
  intro t
  have hsol := solvesDTVARMA_woldCramerProcess habs hd hθ hε
  have hhom_L2 : Tendsto (fun s : ℤ ↦ toLpOrZero μ
      (fun ω ↦ homSol p φ (fun r ↦ woldCramerProcess p q φ θ drift ε μ r ω) t s))
      atBot (nhds 0) := by
    have h0 : woldCramerLp p q φ θ drift ε μ t - woldCramerLp p q φ θ drift ε μ t - 0 = 0 := by
      simp
    have hdiff : Tendsto (fun s : ℤ ↦ woldCramerLp p q φ θ drift ε μ t -
        (toLpOrZero μ (fun _ ↦ ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
          ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r)) -
        ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
          obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)) atBot (nhds 0) := by
      rw [← h0]
      exact (tendsto_const_nhds.sub (tendsto_partial_det_and_rand_Lp habs hd hθ hε t)).sub
        (tendsto_obsMa_tail_L2_zero habs.tendsto_atBot_zero hθ hε t)
    refine hdiff.congr' ?_
    filter_upwards [eventually_lt_atBot t] with s hst
    have hrep := arma_explicit_rep_Lp hε (memLp_woldCramerProcess p q φ θ drift ε μ) hsol hst
    rw [toLpOrZero_woldCramerProcess] at hrep; rw [hrep]; abel
  have hnsq : Tendsto (fun s : ℤ ↦ ‖toLpOrZero μ
      (fun ω ↦ homSol p φ (fun r ↦ woldCramerProcess p q φ θ drift ε μ r ω) t s)‖ ^ 2)
      atBot (nhds 0) := by
    simpa only [Function.comp_def, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      ((continuous_norm.tendsto 0).comp hhom_L2).pow 2
  exact ⟨Eventually.of_forall fun s ↦
    memLp_homSol (memLp_woldCramerProcess p q φ θ drift ε μ) t s,
    hnsq.congr fun s ↦ norm_sq_toLpOrZero_eq_integral_sq
      (memLp_homSol (memLp_woldCramerProcess p q φ θ drift ε μ) t s)⟩
/-- **Wold–Cramér Uniqueness**: every $L^2(\mu)$ asymptotically stable solution of DTV-ARMA($p, q$)
coincides a.e. with `woldCramerProcess`. -/
theorem theorem_woldCramer_unique {y : ℤ → Ω → ℝ} (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (hyL2 : ∀ t : ℤ, MemLp (y t) 2 μ)
    (hsol : SolvesDTVARMA p q φ θ drift ε y μ)
    (hstab : IsAsymptoticallyStableL2 p (fun m r _ ↦ φ m r) y μ) :
    ∀ t : ℤ, y t =ᵐ[μ] woldCramerProcess p q φ θ drift ε μ t := by
  intro t
  have hhom_L2 : Tendsto (fun s : ℤ ↦ toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s))
      atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun s : ℤ ↦ Real.sqrt (∫ ω, (homSol p φ (fun r ↦ y r ω) t s) ^ 2 ∂μ))
        atBot (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (hstab t).2
    refine hsq.congr fun s ↦ ?_
    rw [← norm_sq_toLpOrZero_eq_integral_sq (memLp_homSol hyL2 t s), Real.sqrt_sq (norm_nonneg _)]
  have hlim : Tendsto (fun _ : ℤ ↦ toLpOrZero μ (y t)) atBot
      (nhds (woldCramerLp p q φ θ drift ε μ t)) := by
    have hsum : Tendsto (fun s : ℤ ↦ toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) +
        (toLpOrZero μ (fun _ ↦ ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
          ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r)) +
        ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
          obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r))
        atBot (nhds (woldCramerLp p q φ θ drift ε μ t)) := by
      simpa only [zero_add, add_zero] using
        (hhom_L2.add (tendsto_partial_det_and_rand_Lp habs hd hθ hε t)).add
          (tendsto_obsMa_tail_L2_zero habs.tendsto_atBot_zero hθ hε t)
    refine hsum.congr' ?_
    filter_upwards [eventually_lt_atBot t] with s hst
    rw [arma_explicit_rep_Lp hε hyL2 hsol hst]; abel
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  filter_upwards [coeFn_toLpOrZero_of_memLp (hyL2 t)] with ω hω
  rw [← hω, heq, woldCramerProcess_def]
/-- Under uniform absolute summability of the Green function, `woldCramerProcess` is uniformly
$L^2$-bounded across all $t \in \mathbb{Z}$. -/
theorem woldCramerProcess_L2_bounded (hunif : HasUniformAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) :
    ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B := by
  obtain ⟨C, hC⟩ := hunif.2
  have hBd0 : 0 ≤ Bd := le_trans (abs_nonneg _) (hd 0)
  obtain ⟨M, hMpos, hM⟩ := hε.exists_sigmaSq_bound
  refine ⟨(Bd * C) ^ 2 + M * ((1 + (q : ℝ) * max 0 Bθ) * C) ^ 2, fun t ↦ ?_⟩
  have hpyth : ‖woldCramerLp p q φ θ drift ε μ t‖ ^ 2 =
      ‖toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t)‖ ^ 2 +
        ‖woldCramerRandLp p q φ θ ε μ t‖ ^ 2 := by
    rw [woldCramerLp_def, norm_add_sq_real,
      inner_woldCramerDet_woldCramerRandLp_eq_zero drift hunif.1 hθ hε t, mul_zero, add_zero]
  have hdet_le : |woldCramerDet p φ drift t| ≤ Bd * C := by
    rw [woldCramerDet_def, ← Real.norm_eq_abs]
    have hnorm : Summable (fun n : ℕ ↦ ‖principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _))
        ((hunif.1 t).mul_right Bd)
    calc ‖∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))‖
      _ ≤ ∑' n : ℕ, |principalDet p φ t (t - (n : ℤ))| * Bd :=
          (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hd _) (abs_nonneg _)) ((hunif.1 t).mul_right Bd))
      _ ≤ Bd * C := by rw [tsum_mul_right, mul_comm]; exact mul_le_mul_of_nonneg_left (hC t) hBd0
  have hdet_sq : ‖toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t)‖ ^ 2 ≤ (Bd * C) ^ 2 := by
    rw [norm_sq_toLpOrZero_eq_integral_sq (memLp_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdet_le 2
  have hrand_sq :
      ‖woldCramerRandLp p q φ θ ε μ t‖ ^ 2 ≤ M * ((1 + (q : ℝ) * max 0 Bθ) * C) ^ 2 := by
    have hsq := summable_sq_maHessenbergCoeff_mul_sigmaSq hunif.1 hθ hε t
    have hma := summable_abs_maHessenbergCoeff hunif.1 hθ t
    rw [woldCramerRandLp_def, hε.norm_sq_tsum_smul_toLp (fun _ _ h ↦ by omega) hsq]
    calc ∑' n : ℕ, (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ))
      _ ≤ M * ∑' n : ℕ, (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 := by
          rw [mul_comm, ← tsum_mul_right]
          exact hsq.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hM _).2 (sq_nonneg _))
            ((summable_sq_of_summable_abs hma.1).mul_right M)
      _ ≤ M * (∑' n : ℕ, |maHessenbergCoeff p q φ θ t (t - (n : ℤ))|) ^ 2 :=
          mul_le_mul_of_nonneg_left (tsum_sq_le_sq_tsum_abs hma.1) hMpos.le
      _ ≤ M * ((1 + (q : ℝ) * max 0 Bθ) * C) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _)
            (hma.2.trans (mul_le_mul_of_nonneg_left (hC t) (by positivity))) 2) hMpos.le
  rw [woldCramerProcess_def, ← norm_sq_Lp_eq_integral_sq, hpyth]
  exact add_le_add hdet_sq hrand_sq
/-- **Uniqueness among $L^2$-bounded solutions**: under uniform absolute summability of the Green
function, `woldCramerProcess` is the unique a.e. $L^2$-bounded solution of DTV-ARMA($p, q$). -/
theorem corollary_woldCramer_unique_L2_bounded (hunif : HasUniformAbsSummableGreen p φ)
    {Bd Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ) :
    (SolvesDTVARMA p q φ θ drift ε (woldCramerProcess p q φ θ drift ε μ) μ ∧
      ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B) ∧
    ∀ y : ℤ → Ω → ℝ, (∀ t : ℤ, MemLp (y t) 2 μ) →
      (∃ B : ℝ, ∀ t : ℤ, ∫ ω, (y t ω) ^ 2 ∂μ ≤ B) →
      SolvesDTVARMA p q φ θ drift ε y μ →
      ∀ t : ℤ, y t =ᵐ[μ] woldCramerProcess p q φ θ drift ε μ t :=
  ⟨⟨solvesDTVARMA_woldCramerProcess hunif.1 hd hθ hε,
    woldCramerProcess_L2_bounded hunif hd hθ hε⟩, fun _ hyL2 hyB hsol ↦
    theorem_woldCramer_unique hunif.1 hd hθ hε hyL2 hsol
      (theorem_asymptotic_stability_det hunif.arCoeff_bounded hyL2 hyB hunif.1.tendsto_atBot_zero)⟩

end WoldCramerTheorems

end WoldCramer

end Papers.arxiv_2110_06168
