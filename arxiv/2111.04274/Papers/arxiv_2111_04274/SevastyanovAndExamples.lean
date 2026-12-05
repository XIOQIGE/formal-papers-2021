module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Papers.arxiv_2111_04274.Defs

/-!
# Parameter Identities, Sevastyanov Processes, and Concrete GWO Process Instances

Formalizes Section 1 and Section 3 parameter identities, Bellman–Harris and Sevastyanov life laws,
and concrete non-degenerate intended-domain critical GWO process instances ($d = 0$ and $d = 1 > 0$)
for Serik Sagitov, *Critical branching as a pure death process coming down from infinity*
(`arXiv:2111.04274`).

## Main declarations

- `Papers.arxiv_2111_04274.one_le_meanGenerationLength`,
  `Papers.arxiv_2111_04274.integral_offspringMulSubOne_eq_two_mul_offspringHalfVar`,
  `Papers.arxiv_2111_04274.asymptoticSurvivalConst_quad_eq`,
  `Papers.arxiv_2111_04274.asymptoticSurvivalConst_eq_of_gwoCompoundParam`:
  fundamental parameter bounds $a \ge 1$, $\mathrm{E}(N(N-1)) = 2b$, quadratic equation (3.19)
  $b h^2 = a h + d$, and compound-parameter representation $h = \frac{a(1 + \sqrt{1 + c})}{2b}$.
- `Papers.arxiv_2111_04274.IsSevastyanovLaw`,
  `Papers.arxiv_2111_04274.IsSevastyanovLaw.meanGenerationLength_eq_cov_add_expect`,
  `Papers.arxiv_2111_04274.IsBellmanHarrisLaw`,
  `Papers.arxiv_2111_04274.IsBellmanHarrisLaw.meanGenerationLength_eq_expect_lifespan`:
  Sevastyanov and Bellman–Harris GWO life laws and the identity $a = \mathrm{Cov}(L, N) +
  \mathrm{E}(L)$ from Section 1.
- `Papers.arxiv_2111_04274.binaryCriticalGWLaw`,
  `Papers.arxiv_2111_04274.heavyTailCriticalGWOLaw`:
  concrete non-degenerate critical GWO life laws satisfying all Theorem 1 hypotheses for $d = 0$
  ($c = 0$) and $d = 1 > 0$ ($c = 2$).
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Fundamental Parameter Identities (Section 1 and (3.19) `\label{stop}`) -/

private theorem list_length_le_sum_of_one_le {l : List ℕ} (hl : ∀ s ∈ l, 1 ≤ s) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 1 ≤ a := hl a List.mem_cons_self
    have ht : t.length ≤ t.sum := ih fun s hs ↦ hl s (List.mem_cons_of_mem a hs)
    omega

/-- For any ordered life record $r = (L, \tau)$, every birth age satisfies $\tau_j \ge 1$, so
$N = \mathrm{length}(\tau) \le \sum_{j=1}^N \tau_j$. -/
theorem length_le_sum_of_isOrderedBirthLife {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r) :
    r.2.length ≤ r.2.sum := by
  rw [isOrderedBirthLife_iff] at hr
  exact list_length_le_sum_of_one_le fun s hs ↦ (hr.2.2 s hs).1

/-- Real-cast version of `length_le_sum_of_isOrderedBirthLife`. -/
theorem cast_length_le_cast_sum_of_isOrderedBirthLife {r : ℕ × List ℕ}
    (hr : IsOrderedBirthLife r) : (r.2.length : ℝ) ≤ (r.2.sum : ℝ) :=
  Nat.cast_le.mpr (length_le_sum_of_isOrderedBirthLife hr)

/-- Under any GWO life law $\mu$, $N \le \sum_{j=1}^N \tau_j$ holds $\mu$-almost everywhere. -/
theorem ae_length_le_sum_of_isGWOLifeLaw (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    ∀ᵐ r ∂μ, (r.2.length : ℝ) ≤ (r.2.sum : ℝ) :=
  (IsGWOLifeLaw.ae_orderedBirthLife (μ := μ)).mono fun _ hr ↦
    cast_length_le_cast_sum_of_isOrderedBirthLife hr

/-- Finite mean generation length $a < \infty$ implies integrability of the offspring number $N$
under any GWO life law. -/
theorem integrable_offspring_of_hasFiniteGenerationLength (μ : Measure (ℕ × List ℕ))
    [IsGWOLifeLaw μ] (hfin : HasFiniteGenerationLength μ) :
    Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ)) μ := by
  rw [hasFiniteGenerationLength_iff] at hfin
  refine hfin.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_length_le_sum_of_isGWOLifeLaw μ).mono fun r hr ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hr

/-- Under any GWO life law with finite mean generation length, $\mathrm{E}(N) \le a$. -/
theorem offspringMean_le_meanGenerationLength (μ : Measure (ℕ × List ℕ))
    [IsGWOLifeLaw μ] (hfin : HasFiniteGenerationLength μ) :
    offspringMean μ ≤ meanGenerationLength μ := by
  rw [offspringMean_def, meanGenerationLength_def]
  exact integral_mono_ae (integrable_offspring_of_hasFiniteGenerationLength μ hfin)
    ((hasFiniteGenerationLength_iff μ).mp hfin) (ae_length_le_sum_of_isGWOLifeLaw μ)

/-- Section 1 lower bound $a \ge 1$ (line 136): under any GWO life law with $a < \infty$ and
$\mathrm{E}(N) = 1$, the mean generation length satisfies $1 \le a$. -/
theorem one_le_meanGenerationLength_of_offspringMean_eq_one (μ : Measure (ℕ × List ℕ))
    [IsGWOLifeLaw μ] (hfin : HasFiniteGenerationLength μ) (hm : offspringMean μ = 1) :
    1 ≤ meanGenerationLength μ := by
  linarith [offspringMean_le_meanGenerationLength μ hfin]

/-- Section 1 lower bound $a \ge 1$ (line 136) for a critical GWO life law with finite mean
generation length. -/
theorem one_le_meanGenerationLength (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) : 1 ≤ meanGenerationLength μ :=
  one_le_meanGenerationLength_of_offspringMean_eq_one μ hfin
    (IsCriticalGWOLaw.offspringMean_eq_one (μ := μ))

/-- Strict positivity $a > 0$ of the mean generation length for a critical GWO life law. -/
theorem meanGenerationLength_pos (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) : 0 < meanGenerationLength μ :=
  lt_of_lt_of_le zero_lt_one (one_le_meanGenerationLength μ hfin)

/-- Under a critical GWO life law, the offspring count $N$ is integrable. -/
theorem integrable_offspring (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ)) μ := by
  refine (IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.le_self_pow two_ne_zero r.2.length

/-- Under a critical GWO life law, $(N - 1)^2$ is integrable. -/
theorem integrable_offspringSubOneSq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    Integrable (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2) μ := by
  have hEq : (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2) =
      fun r ↦ ((r.2.length : ℝ) ^ 2 - 2 * (r.2.length : ℝ)) + 1 := by ext r; ring
  rw [hEq]
  exact ((IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).sub
    ((integrable_offspring μ).const_mul 2)).add (integrable_const 1)

/-- Under a critical GWO life law, $N(N - 1)$ is integrable. -/
theorem integrable_offspringMulSubOne (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) μ := by
  have hEq : (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) =
      fun r ↦ (r.2.length : ℝ) ^ 2 - (r.2.length : ℝ) := by ext r; ring
  rw [hEq]
  exact (IsCriticalGWOLaw.integrable_offspringSq (μ := μ)).sub (integrable_offspring μ)

/-- Critical factorial moment identity $\mathrm{E}(N(N - 1)) = 2b$ (used in Section 3.4,
line 764): when $\mathrm{E}(N) = 1$, $\mathrm{E}(N(N - 1)) = \mathrm{E}((N - 1)^2) = 2b$. -/
theorem integral_offspringMulSubOne_eq_two_mul_offspringHalfVar (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] :
    (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) ∂μ) =
      2 * offspringHalfVar μ := by
  have hEq : (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2) =
      fun r ↦ ((r.2.length : ℝ) * ((r.2.length : ℝ) - 1) - (r.2.length : ℝ)) + 1 := by
    ext r; ring
  have h1_int : Integrable (fun r : ℕ × List ℕ ↦
      (r.2.length : ℝ) * ((r.2.length : ℝ) - 1) - (r.2.length : ℝ)) μ :=
    (integrable_offspringMulSubOne μ).sub (integrable_offspring μ)
  have hint : (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) - 1) ^ 2 ∂μ) =
      ∫ r : ℕ × List ℕ, ((r.2.length : ℝ) * ((r.2.length : ℝ) - 1)) ∂μ := by
    rw [hEq, integral_add h1_int (integrable_const 1),
      integral_sub (integrable_offspringMulSubOne μ) (integrable_offspring μ),
      integral_const, probReal_univ, one_smul, ← offspringMean_def,
      IsCriticalGWOLaw.offspringMean_eq_one (μ := μ)]
    ring
  rw [offspringHalfVar_def, hint]; ring

/-- Second moment identity $\mathrm{E}(N^2) = 2b + 1$ for a critical GWO life law. -/
theorem integral_offspringSq_eq_two_mul_offspringHalfVar_add_one (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] :
    (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) ^ 2) ∂μ) = 2 * offspringHalfVar μ + 1 := by
  have hEq : (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) ^ 2)) =
      fun r ↦ (r.2.length : ℝ) * ((r.2.length : ℝ) - 1) + (r.2.length : ℝ) := by ext r; ring
  rw [hEq, integral_add (integrable_offspringMulSubOne μ) (integrable_offspring μ),
    integral_offspringMulSubOne_eq_two_mul_offspringHalfVar, ← offspringMean_def,
    IsCriticalGWOLaw.offspringMean_eq_one (μ := μ)]

/-- Lower bound $a / b \le h$ for the asymptotic survival constant $h$ when $d \ge 0$
(used in Section 3.4, line 768, as $b h \ge a$). -/
theorem div_offspringHalfVar_le_asymptoticSurvivalConst (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) {d : ℝ} (hd : 0 ≤ d) :
    meanGenerationLength μ / offspringHalfVar μ ≤ asymptoticSurvivalConst μ d := by
  rw [asymptoticSurvivalConst_def]
  have ha : 0 < meanGenerationLength μ := meanGenerationLength_pos μ hfin
  have hb : 0 < offspringHalfVar μ := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
  have hle : meanGenerationLength μ ^ 2 ≤
      meanGenerationLength μ ^ 2 + 4 * offspringHalfVar μ * d :=
    le_add_of_nonneg_right (by positivity)
  have hsqrt : meanGenerationLength μ ≤
      Real.sqrt (meanGenerationLength μ ^ 2 + 4 * offspringHalfVar μ * d) := by
    calc meanGenerationLength μ = Real.sqrt (meanGenerationLength μ ^ 2) :=
          (Real.sqrt_sq ha.le).symm
      _ ≤ Real.sqrt (meanGenerationLength μ ^ 2 + 4 * offspringHalfVar μ * d) :=
          Real.sqrt_le_sqrt hle
  rw [div_le_div_iff₀ hb (by positivity)]
  nlinarith

/-- Strict positivity $h > 0$ of the asymptotic survival constant when $d \ge 0$. -/
theorem asymptoticSurvivalConst_pos (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) {d : ℝ} (hd : 0 ≤ d) :
    0 < asymptoticSurvivalConst μ d :=
  lt_of_lt_of_le
    (div_pos (meanGenerationLength_pos μ hfin) (IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)))
    (div_offspringHalfVar_le_asymptoticSurvivalConst μ hfin hd)

/-- Quadratic identity (3.19) (`\label{stop}`, line 632): $b h^2 = a h + d$. -/
theorem asymptoticSurvivalConst_quad_eq (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) {d : ℝ} (hd : 0 ≤ d) :
    offspringHalfVar μ * (asymptoticSurvivalConst μ d) ^ 2 =
      meanGenerationLength μ * asymptoticSurvivalConst μ d + d := by
  rw [asymptoticSurvivalConst_def]
  set a := meanGenerationLength μ
  set b := offspringHalfVar μ
  have ha : 0 < a := meanGenerationLength_pos μ hfin
  have hb : 0 < b := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
  have hrad : 0 ≤ a ^ 2 + 4 * b * d := by positivity
  set S := Real.sqrt (a ^ 2 + 4 * b * d)
  have hS : S ^ 2 = a ^ 2 + 4 * b * d := Real.sq_sqrt hrad
  have hbne : b ≠ 0 := hb.ne'
  calc
    b * ((a + S) / (2 * b)) ^ 2 = (a ^ 2 + 2 * a * S + S ^ 2) / (4 * b) := by field_simp; ring
    _ = (a ^ 2 + 2 * a * S + (a ^ 2 + 4 * b * d)) / (4 * b) := by rw [hS]
    _ = a * ((a + S) / (2 * b)) + d := by field_simp; ring

/-- At $d = 0$, the asymptotic survival constant reduces to $h = a / b$ (line 130). -/
theorem asymptoticSurvivalConst_zero (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) :
    asymptoticSurvivalConst μ 0 = meanGenerationLength μ / offspringHalfVar μ := by
  rw [asymptoticSurvivalConst_def]
  have ha : 0 < meanGenerationLength μ := meanGenerationLength_pos μ hfin
  have hb : (offspringHalfVar μ) ≠ 0 := (IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)).ne'
  simp only [mul_zero, add_zero, Real.sqrt_sq ha.le]
  field_simp; ring

/-- Non-negativity $c \ge 0$ of the compound parameter $c = 4 b d a^{-2}$ when $d \ge 0$. -/
theorem gwoCompoundParam_nonneg (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {d : ℝ} (hd : 0 ≤ d) : 0 ≤ gwoCompoundParam μ d := by
  rw [gwoCompoundParam_def]
  have hb : 0 < offspringHalfVar μ := IsCriticalGWOLaw.offspringHalfVar_pos (μ := μ)
  positivity

/-- Expression of the asymptotic survival constant $h$ in terms of the compound parameter
$c = 4 b d a^{-2}$: $h = \frac{a (1 + \sqrt{1 + c})}{2b}$. -/
theorem asymptoticSurvivalConst_eq_of_gwoCompoundParam (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ) (d : ℝ) :
    asymptoticSurvivalConst μ d =
      meanGenerationLength μ * (1 + Real.sqrt (1 + gwoCompoundParam μ d)) /
        (2 * offspringHalfVar μ) := by
  rw [asymptoticSurvivalConst_def, gwoCompoundParam_def]
  set a := meanGenerationLength μ
  set b := offspringHalfVar μ
  have ha : 0 < a := meanGenerationLength_pos μ hfin
  have hane : a ≠ 0 := ha.ne'
  have hfac : a ^ 2 + 4 * b * d = a ^ 2 * (1 + 4 * b * d / a ^ 2) := by field_simp
  rw [hfac, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]; ring

/-! ### 2. Bellman–Harris and Sevastyanov Processes (Section 1, lines 143–175) -/

/-- A GWO life law $\mu$ is a *Sevastyanov law* (Section 1, lines 145 and 160) if all births occur
at the moment of the parent's death, i.e., $\tau_1 = \dots = \tau_N = L$ almost surely. -/
def IsSevastyanovLaw (μ : Measure (ℕ × List ℕ)) : Prop :=
  IsGWOLifeLaw μ ∧ ∀ᵐ r ∂μ, ∀ s ∈ r.2, s = r.1

/-- Definitional unfolding of `IsSevastyanovLaw`. -/
theorem isSevastyanovLaw_def (μ : Measure (ℕ × List ℕ)) :
    IsSevastyanovLaw μ = (IsGWOLifeLaw μ ∧ ∀ᵐ r ∂μ, ∀ s ∈ r.2, s = r.1) := by rfl

/-- Characterization of `IsSevastyanovLaw`. -/
@[simp, grind =]
theorem isSevastyanovLaw_iff (μ : Measure (ℕ × List ℕ)) :
    IsSevastyanovLaw μ ↔ IsGWOLifeLaw μ ∧ ∀ᵐ r ∂μ, ∀ s ∈ r.2, s = r.1 := by rfl

private theorem list_sum_eq_length_mul_of_forall_eq {l : List ℕ} {x : ℕ} (hl : ∀ s ∈ l, s = x) :
    l.sum = l.length * x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [hl a List.mem_cons_self, ih fun s hs ↦ hl s (List.mem_cons_of_mem a hs)]
    ring

/-- Under a Sevastyanov law, the birth-age list satisfies $\tau = \mathrm{replicate}(N, L)$
almost surely. -/
theorem IsSevastyanovLaw.ae_snd_eq_replicate {μ : Measure (ℕ × List ℕ)}
    (hSev : IsSevastyanovLaw μ) : ∀ᵐ r ∂μ, r.2 = List.replicate r.2.length r.1 :=
  hSev.2.mono fun _ hr ↦ List.eq_replicate_iff.mpr ⟨rfl, hr⟩

/-- Under a Sevastyanov law, $\sum_{j=1}^N \tau_j = N L$ holds almost surely. -/
theorem IsSevastyanovLaw.ae_sum_eq_length_mul_fst {μ : Measure (ℕ × List ℕ)}
    (hSev : IsSevastyanovLaw μ) : ∀ᵐ r ∂μ, r.2.sum = r.2.length * r.1 :=
  hSev.2.mono fun _ hr ↦ list_sum_eq_length_mul_of_forall_eq hr

/-- Under a Sevastyanov law, the mean generation length is $a = \mathrm{E}(L N)$ (line 160). -/
theorem IsSevastyanovLaw.meanGenerationLength_eq_integral_mul {μ : Measure (ℕ × List ℕ)}
    (hSev : IsSevastyanovLaw μ) :
    meanGenerationLength μ = ∫ r : ℕ × List ℕ, (r.1 : ℝ) * (r.2.length : ℝ) ∂μ := by
  rw [meanGenerationLength_def]
  refine integral_congr_ae (hSev.ae_sum_eq_length_mul_fst.mono fun r hr ↦ ?_)
  dsimp only
  have hcast : (r.2.sum : ℝ) = ((r.2.length * r.1 : ℕ) : ℝ) := congrArg Nat.cast hr
  rw [hcast, Nat.cast_mul, mul_comm]

/-- Sevastyanov mean generation length decomposition (Section 1, line 161):
$a = \mathrm{Cov}(L, N) + \mathrm{E}(L)$ for a critical Sevastyanov law with $a < \infty$ and
$\mathrm{E}(L) < \infty$. -/
theorem IsSevastyanovLaw.meanGenerationLength_eq_cov_add_expect {μ : Measure (ℕ × List ℕ)}
    (hSev : IsSevastyanovLaw μ) [IsCriticalGWOLaw μ] (hfin : HasFiniteGenerationLength μ)
    (hL : Integrable (fun r : ℕ × List ℕ ↦ (r.1 : ℝ)) μ) :
    meanGenerationLength μ =
      (∫ r, ((r.1 : ℝ) - ∫ r', (r'.1 : ℝ) ∂μ) * ((r.2.length : ℝ) - 1) ∂μ) +
        ∫ r, (r.1 : ℝ) ∂μ := by
  set mL : ℝ := ∫ r', (r'.1 : ℝ) ∂μ
  have hLN_ae : (fun r : ℕ × List ℕ ↦ (r.2.sum : ℝ)) =ᵐ[μ]
      fun r : ℕ × List ℕ ↦ (r.1 : ℝ) * (r.2.length : ℝ) := by
    refine hSev.ae_sum_eq_length_mul_fst.mono fun r hr ↦ ?_
    dsimp only
    have hcast : (r.2.sum : ℝ) = ((r.2.length * r.1 : ℕ) : ℝ) := congrArg Nat.cast hr
    rw [hcast, Nat.cast_mul, mul_comm]
  have hLN_int : Integrable (fun r : ℕ × List ℕ ↦ (r.1 : ℝ) * (r.2.length : ℝ)) μ :=
    ((hasFiniteGenerationLength_iff μ).mp hfin).congr hLN_ae
  have hN_int : Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ)) μ := integrable_offspring μ
  have h1_int : Integrable (fun r : ℕ × List ℕ ↦ (r.1 : ℝ) * (r.2.length : ℝ) - (r.1 : ℝ)) μ :=
    hLN_int.sub hL
  have h2_int : Integrable (fun r : ℕ × List ℕ ↦ mL * ((r.2.length : ℝ) - 1)) μ :=
    (hN_int.sub (integrable_const 1)).const_mul mL
  have hpt : (fun r : ℕ × List ℕ ↦ ((r.1 : ℝ) - mL) * ((r.2.length : ℝ) - 1)) =
      fun r ↦ ((r.1 : ℝ) * (r.2.length : ℝ) - (r.1 : ℝ)) - mL * ((r.2.length : ℝ) - 1) := by
    ext r; ring
  rw [hpt, integral_sub h1_int h2_int, integral_sub hLN_int hL, integral_const_mul,
    integral_sub hN_int (integrable_const 1), integral_const, probReal_univ, one_smul,
    ← offspringMean_def, IsCriticalGWOLaw.offspringMean_eq_one (μ := μ), sub_self, mul_zero,
    sub_zero, ← hSev.meanGenerationLength_eq_integral_mul, sub_add_cancel]

/-- When $L$ and $N$ are uncorrelated ($\mathrm{Cov}(L, N) = 0$) in a critical Sevastyanov law,
$a = \mathrm{E}(L)$. -/
theorem IsSevastyanovLaw.meanGenerationLength_eq_expect_of_cov_eq_zero
    {μ : Measure (ℕ × List ℕ)} (hSev : IsSevastyanovLaw μ) [IsCriticalGWOLaw μ]
    (hfin : HasFiniteGenerationLength μ) (hL : Integrable (fun r : ℕ × List ℕ ↦ (r.1 : ℝ)) μ)
    (hcov : (∫ r, ((r.1 : ℝ) - ∫ r', (r'.1 : ℝ) ∂μ) * ((r.2.length : ℝ) - 1) ∂μ) = 0) :
    meanGenerationLength μ = ∫ r, (r.1 : ℝ) ∂μ := by
  rw [hSev.meanGenerationLength_eq_cov_add_expect hfin hL, hcov, zero_add]

/-- A GWO life law $\mu$ is a *Bellman–Harris law* (Section 1, lines 144–148) if all births occur
at the parent's death and the lifespan $L$ and offspring count $N$ are independent. -/
def IsBellmanHarrisLaw (μ : Measure (ℕ × List ℕ)) : Prop :=
  IsSevastyanovLaw μ ∧ IndepFun (fun r : ℕ × List ℕ ↦ r.1) (fun r : ℕ × List ℕ ↦ r.2.length) μ

/-- Definitional unfolding of `IsBellmanHarrisLaw`. -/
theorem isBellmanHarrisLaw_def (μ : Measure (ℕ × List ℕ)) :
    IsBellmanHarrisLaw μ =
      (IsSevastyanovLaw μ ∧
        IndepFun (fun r : ℕ × List ℕ ↦ r.1) (fun r : ℕ × List ℕ ↦ r.2.length) μ) := by rfl

/-- Characterization of `IsBellmanHarrisLaw`. -/
@[simp, grind =]
theorem isBellmanHarrisLaw_iff (μ : Measure (ℕ × List ℕ)) :
    IsBellmanHarrisLaw μ ↔
      IsSevastyanovLaw μ ∧
        IndepFun (fun r : ℕ × List ℕ ↦ r.1) (fun r : ℕ × List ℕ ↦ r.2.length) μ := by rfl

/-- For a critical Bellman–Harris law, $a = \mathrm{E}(L)$ (Section 1, line 148). -/
theorem IsBellmanHarrisLaw.meanGenerationLength_eq_expect_lifespan
    {μ : Measure (ℕ × List ℕ)} (hBH : IsBellmanHarrisLaw μ) [IsCriticalGWOLaw μ] :
    meanGenerationLength μ = ∫ r : ℕ × List ℕ, (r.1 : ℝ) ∂μ := by
  rw [hBH.1.meanGenerationLength_eq_integral_mul]
  have hind : IndepFun (fun r : ℕ × List ℕ ↦ (r.1 : ℝ))
      (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ)) μ :=
    hBH.2.comp (measurable_of_countable _) (measurable_of_countable _)
  have hmul := hind.integral_mul_eq_mul_integral
    (Measurable.aestronglyMeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))
  change (∫ r : ℕ × List ℕ, (r.1 : ℝ) * (r.2.length : ℝ) ∂μ) =
    (∫ r : ℕ × List ℕ, (r.1 : ℝ) ∂μ) * (∫ r : ℕ × List ℕ, (r.2.length : ℝ) ∂μ) at hmul
  rw [hmul, ← offspringMean_def, IsCriticalGWOLaw.offspringMean_eq_one (μ := μ), mul_one]

/-! ### 3. Concrete Non-Degenerate Intended-Domain GWO Process Instances -/

/-! #### 3.1 Example 1 ($d = 0$): Critical Binary Galton–Watson Process -/

/-- Critical binary Galton–Watson life law ($L \equiv 1$, $\mathrm{P}(N = 0) = \mathrm{P}(N = 2) =
1/2$, with birth ages $\tau = []$ or $\tau = [1, 1]$), representing a non-degenerate short-lived
critical GWO process with $a = 1$, $b = 1/2$, $d = 0$, $h = 2$, and $c = 0$. -/
def binaryCriticalGWLaw : Measure (ℕ × List ℕ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1, []) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, [1, 1])

/-- Definitional unfolding of `binaryCriticalGWLaw`. -/
theorem binaryCriticalGWLaw_def :
    binaryCriticalGWLaw =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1, []) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1, [1, 1]) := by rfl

private theorem one_half_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp

private theorem toReal_one_half_ennreal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp

private theorem integrable_binaryCriticalGWLaw (f : ℕ × List ℕ → ℝ) :
    Integrable f binaryCriticalGWLaw := by
  rw [binaryCriticalGWLaw_def]
  exact integrable_add_measure.mpr
    ⟨(integrable_dirac (by simp)).smul_measure one_half_ne_top,
     (integrable_dirac (by simp)).smul_measure one_half_ne_top⟩

private theorem integral_binaryCriticalGWLaw (f : ℕ × List ℕ → ℝ) :
    (∫ r, f r ∂binaryCriticalGWLaw) = (f (1, []) + f (1, [1, 1])) / 2 := by
  rw [binaryCriticalGWLaw_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure one_half_ne_top)
      ((integrable_dirac (by simp)).smul_measure one_half_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    toReal_one_half_ennreal, smul_eq_mul, smul_eq_mul]
  ring

/-- `binaryCriticalGWLaw` is a probability measure. -/
instance instIsProbabilityMeasureBinaryCriticalGWLaw :
    IsProbabilityMeasure binaryCriticalGWLaw where
  measure_univ := by simp [binaryCriticalGWLaw_def, ENNReal.inv_two_add_inv_two]

/-- `binaryCriticalGWLaw` is a valid GWO life law. -/
instance instIsGWOLifeLawBinaryCriticalGWLaw : IsGWOLifeLaw binaryCriticalGWLaw where
  ae_orderedBirthLife := by rw [ae_iff, binaryCriticalGWLaw_def]; simp [isOrderedBirthLife_iff]

/-- The mean offspring number of `binaryCriticalGWLaw` is $\mathrm{E}(N) = 1$. -/
@[simp]
theorem offspringMean_binaryCriticalGWLaw : offspringMean binaryCriticalGWLaw = 1 := by
  rw [offspringMean_def, integral_binaryCriticalGWLaw]; norm_num

/-- The half-variance of `binaryCriticalGWLaw` is $b = 1/2$. -/
@[simp]
theorem offspringHalfVar_binaryCriticalGWLaw : offspringHalfVar binaryCriticalGWLaw = 1 / 2 := by
  rw [offspringHalfVar_def, integral_binaryCriticalGWLaw]; norm_num

/-- `binaryCriticalGWLaw` satisfies the criticality and positive finite variance condition (1.1). -/
instance instIsCriticalGWOLawBinaryCriticalGWLaw : IsCriticalGWOLaw binaryCriticalGWLaw where
  integrable_offspringSq := integrable_binaryCriticalGWLaw _
  offspringMean_eq_one := offspringMean_binaryCriticalGWLaw
  offspringHalfVar_pos := by rw [offspringHalfVar_binaryCriticalGWLaw]; norm_num

/-- `binaryCriticalGWLaw` satisfies the lifespan tail condition (1.3) with $d = 0$. -/
theorem hasLifespanTailIndex_binaryCriticalGWLaw :
    HasLifespanTailIndex binaryCriticalGWLaw 0 := by
  rw [hasLifespanTailIndex_iff]
  refine ⟨le_rfl, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hzero : binaryCriticalGWLaw {r : ℕ × List ℕ | t < r.1} = 0 := by
    rw [binaryCriticalGWLaw_def]
    have hnot : ¬ (t < 1) := not_lt.mpr ht
    simp [hnot]
  simp [Measure.real, hzero]

/-- `binaryCriticalGWLaw` has finite mean generation length $a < \infty$. -/
theorem hasFiniteGenerationLength_binaryCriticalGWLaw :
    HasFiniteGenerationLength binaryCriticalGWLaw := by
  rw [hasFiniteGenerationLength_iff]; exact integrable_binaryCriticalGWLaw _

/-- The mean generation length of `binaryCriticalGWLaw` is $a = 1$. -/
@[simp]
theorem meanGenerationLength_binaryCriticalGWLaw :
    meanGenerationLength binaryCriticalGWLaw = 1 := by
  rw [meanGenerationLength_def, integral_binaryCriticalGWLaw]; norm_num

/-- The asymptotic survival constant of `binaryCriticalGWLaw` at $d = 0$ is $h = 2$. -/
@[simp]
theorem asymptoticSurvivalConst_binaryCriticalGWLaw :
    asymptoticSurvivalConst binaryCriticalGWLaw 0 = 2 := by
  rw [asymptoticSurvivalConst_zero binaryCriticalGWLaw
    hasFiniteGenerationLength_binaryCriticalGWLaw,
    meanGenerationLength_binaryCriticalGWLaw, offspringHalfVar_binaryCriticalGWLaw]
  norm_num

/-- The compound parameter of `binaryCriticalGWLaw` at $d = 0$ is $c = 0$. -/
@[simp]
theorem gwoCompoundParam_binaryCriticalGWLaw : gwoCompoundParam binaryCriticalGWLaw 0 = 0 := by
  simp [gwoCompoundParam_def]

/-- For `binaryCriticalGWLaw`, the generating-function remainder is $\Phi(z) = z^2 / 2$. -/
@[simp]
theorem gwoPhi_binaryCriticalGWLaw (z : ℝ) : gwoPhi binaryCriticalGWLaw z = z ^ 2 / 2 := by
  rw [gwoPhi_def, integral_binaryCriticalGWLaw]
  simp only [List.length_nil, List.length_cons, Nat.cast_zero, pow_zero]; ring

/-- `binaryCriticalGWLaw` is a Sevastyanov life law. -/
theorem isSevastyanovLaw_binaryCriticalGWLaw : IsSevastyanovLaw binaryCriticalGWLaw := by
  refine ⟨inferInstance, ?_⟩
  rw [ae_iff, binaryCriticalGWLaw_def]; simp

/-! #### 3.2 Example 2 ($d = 1 > 0$): Critical Heavy-Tailed Lifespan GWO Process -/

/-- Lifespan PMF weight $w(k) := \frac{1}{(k + 1)^2} - \frac{1}{(k + 2)^2}$ for $k \in \mathbb{N}$
(representing lifespan $L = k + 1 \ge 1$ with tail $\mathrm{P}(L > t) = \frac{1}{(t + 1)^2}$ and
tail index $d = 1$). -/
def heavyTailLifespanWeight (k : ℕ) : ℝ :=
  1 / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2)

/-- Definitional unfolding of `heavyTailLifespanWeight`. -/
theorem heavyTailLifespanWeight_def (k : ℕ) :
    heavyTailLifespanWeight k = 1 / ((k + 1 : ℝ) ^ 2) - 1 / ((k + 2 : ℝ) ^ 2) := by rfl

/-- Each weight `heavyTailLifespanWeight k` is non-negative. -/
theorem heavyTailLifespanWeight_nonneg (k : ℕ) : 0 ≤ heavyTailLifespanWeight k := by
  rw [heavyTailLifespanWeight_def, sub_nonneg]; gcongr; linarith

private theorem sum_range_heavyTailLifespanWeight_shift (t n : ℕ) :
    (∑ k ∈ Finset.range n, heavyTailLifespanWeight (t + k)) =
      1 / ((t + 1 : ℝ) ^ 2) - 1 / ((t + n + 1 : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, heavyTailLifespanWeight_def]; push_cast; ring

private theorem tendsto_inv_add_sq_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + c) ^ 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((Filter.tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- Shifted tail series identity $\sum_{k=0}^\infty w(t + k) = \frac{1}{(t + 1)^2}$. -/
theorem hasSum_heavyTailLifespanWeight_shift (t : ℕ) :
    HasSum (fun k : ℕ ↦ heavyTailLifespanWeight (t + k)) (1 / ((t + 1 : ℝ) ^ 2)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ heavyTailLifespanWeight_nonneg (t + k))]
  simp_rw [sum_range_heavyTailLifespanWeight_shift]
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + ((t : ℝ) + 1)) ^ 2)) atTop (𝓝 0) :=
    tendsto_inv_add_sq_atTop ((t : ℝ) + 1)
  have hcongr : (fun n : ℕ ↦ 1 / ((t + 1 : ℝ) ^ 2) - 1 / ((t + n + 1 : ℝ) ^ 2)) =
      fun n : ℕ ↦ 1 / ((t + 1 : ℝ) ^ 2) - 1 / (((n : ℝ) + ((t : ℝ) + 1)) ^ 2) := by
    ext n; ring_nf
  rw [hcongr]
  simpa using (tendsto_const_nhds.sub hlim)

/-- The weights `heavyTailLifespanWeight` sum to $1$. -/
theorem hasSum_heavyTailLifespanWeight : HasSum heavyTailLifespanWeight 1 := by
  simpa using hasSum_heavyTailLifespanWeight_shift 0

/-- Heavy-tailed lifespan probability measure $\nu_L = \sum_{k=0}^\infty w(k) \delta_{k+1}$ on
$\mathbb{N}$. -/
def heavyTailLifespanMeasure : Measure ℕ :=
  Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (heavyTailLifespanWeight k) • Measure.dirac (k + 1))

/-- Definitional unfolding of `heavyTailLifespanMeasure`. -/
theorem heavyTailLifespanMeasure_def :
    heavyTailLifespanMeasure =
      Measure.sum
        (fun k : ℕ ↦ ENNReal.ofReal (heavyTailLifespanWeight k) • Measure.dirac (k + 1)) := by rfl

private theorem heavyTailLifespanMeasure_tail_ennreal (t : ℕ) :
    heavyTailLifespanMeasure {L : ℕ | t < L} = ENNReal.ofReal (1 / ((t + 1 : ℝ) ^ 2)) := by
  rw [heavyTailLifespanMeasure_def, Measure.sum_apply_of_countable]
  have hhas : HasSum
      (fun k : ℕ ↦
        (ENNReal.ofReal (heavyTailLifespanWeight k) • Measure.dirac (k + 1)) {L : ℕ | t < L})
      (ENNReal.ofReal (1 / ((t + 1 : ℝ) ^ 2))) := by
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have hreal : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal (∑ k ∈ Finset.range m, heavyTailLifespanWeight (t + k)))
        atTop (𝓝 (ENNReal.ofReal (1 / ((t + 1 : ℝ) ^ 2)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((hasSum_iff_tendsto_nat_of_nonneg
          (fun k ↦ heavyTailLifespanWeight_nonneg (t + k)) _).mp
          (hasSum_heavyTailLifespanWeight_shift t))
    have hshift : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (∑ k ∈ Finset.range (n - t), heavyTailLifespanWeight (t + k)))
        atTop (𝓝 (ENNReal.ofReal (1 / ((t + 1 : ℝ) ^ 2)))) :=
      hreal.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.sub_le_sub_right h t)
        fun m ↦ ⟨m + t, by omega⟩)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop t] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, Finset.sum_range_add]
    have hfirst : (∑ i ∈ Finset.range t,
        (ENNReal.ofReal (heavyTailLifespanWeight i) • Measure.dirac (i + 1))
          {L : ℕ | t < L}) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ (t < i + 1) := by rw [Finset.mem_range] at hi; omega
      simp [hnot]
    have hsecond : (∑ i ∈ Finset.range m,
        (ENNReal.ofReal (heavyTailLifespanWeight (t + i)) • Measure.dirac (t + i + 1))
          {L : ℕ | t < L}) =
        ENNReal.ofReal (∑ i ∈ Finset.range m, heavyTailLifespanWeight (t + i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ heavyTailLifespanWeight_nonneg (t + i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : t < t + i + 1 := by omega
      simp [hlt]
    rw [hfirst, zero_add, hsecond]
  exact hhas.tsum_eq

/-- `heavyTailLifespanMeasure` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureHeavyTailLifespanMeasure :
    IsProbabilityMeasure heavyTailLifespanMeasure where
  measure_univ := by
    have hEq : heavyTailLifespanMeasure Set.univ = heavyTailLifespanMeasure {L : ℕ | 0 < L} := by
      rw [heavyTailLifespanMeasure_def, Measure.sum_apply_of_countable,
        Measure.sum_apply_of_countable]
      congr 1; ext k; simp
    rw [hEq, heavyTailLifespanMeasure_tail_ennreal 0]; norm_num

private theorem ae_one_le_heavyTailLifespanMeasure :
    ∀ᵐ L ∂heavyTailLifespanMeasure, 1 ≤ L := by
  rw [ae_iff, heavyTailLifespanMeasure_def, Measure.sum_apply_eq_zero]; intro k; simp

/-- Heavy-tailed critical GWO life law with tail index $d = 1 > 0$: the founder lifespan $L \ge 1$
has law `heavyTailLifespanMeasure` with $\mathrm{P}(L > t) = (t + 1)^{-2}$, and independently the
birth-age list is $[]$ ($N = 0$) or $[1, 1]$ ($N = 2$) with probability $1/2$ each. -/
def heavyTailCriticalGWOLaw : Measure (ℕ × List ℕ) :=
  (1 / 2 : ℝ≥0∞) • Measure.map (fun L : ℕ ↦ (L, ([] : List ℕ))) heavyTailLifespanMeasure +
    (1 / 2 : ℝ≥0∞) • Measure.map (fun L : ℕ ↦ (L, [1, 1])) heavyTailLifespanMeasure

/-- Definitional unfolding of `heavyTailCriticalGWOLaw`. -/
theorem heavyTailCriticalGWOLaw_def :
    heavyTailCriticalGWOLaw =
      (1 / 2 : ℝ≥0∞) • Measure.map (fun L : ℕ ↦ (L, ([] : List ℕ))) heavyTailLifespanMeasure +
        (1 / 2 : ℝ≥0∞) • Measure.map (fun L : ℕ ↦ (L, [1, 1])) heavyTailLifespanMeasure := by rfl

/-- `heavyTailCriticalGWOLaw` is a probability measure. -/
instance instIsProbabilityMeasureHeavyTailCriticalGWOLaw :
    IsProbabilityMeasure heavyTailCriticalGWOLaw where
  measure_univ := by
    rw [heavyTailCriticalGWOLaw_def]
    simp [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      ENNReal.inv_two_add_inv_two]

/-- `heavyTailCriticalGWOLaw` is a valid GWO life law ($1 \le \tau_1 \le \dots \le \tau_N \le L$
almost surely). -/
instance instIsGWOLifeLawHeavyTailCriticalGWOLaw : IsGWOLifeLaw heavyTailCriticalGWOLaw where
  ae_orderedBirthLife := by
    rw [heavyTailCriticalGWOLaw_def, ae_add_measure_iff]
    refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure ?_ _⟩
    · rw [ae_map_iff (measurable_of_countable _).aemeasurable MeasurableSet.of_discrete]
      refine ae_one_le_heavyTailLifespanMeasure.mono fun L hL ↦ ?_
      rw [isOrderedBirthLife_iff]; exact ⟨hL, by simp, by simp⟩
    · rw [ae_map_iff (measurable_of_countable _).aemeasurable MeasurableSet.of_discrete]
      refine ae_one_le_heavyTailLifespanMeasure.mono fun L hL ↦ ?_
      rw [isOrderedBirthLife_iff]; exact ⟨hL, by simp, by simp [hL]⟩

private theorem integrable_snd_heavyTailCriticalGWOLaw (g : List ℕ → ℝ) :
    Integrable (fun r : ℕ × List ℕ ↦ g r.2) heavyTailCriticalGWOLaw := by
  rw [heavyTailCriticalGWOLaw_def]
  refine integrable_add_measure.mpr ⟨?_, ?_⟩
  · refine (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (measurable_of_countable _).aemeasurable).mpr ?_ |>.smul_measure one_half_ne_top
    exact integrable_const (g [])
  · refine (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (measurable_of_countable _).aemeasurable).mpr ?_ |>.smul_measure one_half_ne_top
    exact integrable_const (g [1, 1])

private theorem integral_snd_heavyTailCriticalGWOLaw (g : List ℕ → ℝ) :
    (∫ r : ℕ × List ℕ, g r.2 ∂heavyTailCriticalGWOLaw) = (g [] + g [1, 1]) / 2 := by
  have hi := integrable_add_measure.mp (integrable_snd_heavyTailCriticalGWOLaw g)
  rw [heavyTailCriticalGWOLaw_def, integral_add_measure hi.1 hi.2,
    integral_smul_measure, integral_smul_measure,
    integral_map (measurable_of_countable _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (measurable_of_countable _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  dsimp only
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul,
    toReal_one_half_ennreal, smul_eq_mul, smul_eq_mul]
  ring

/-- The mean offspring number of `heavyTailCriticalGWOLaw` is $\mathrm{E}(N) = 1$. -/
@[simp]
theorem offspringMean_heavyTailCriticalGWOLaw : offspringMean heavyTailCriticalGWOLaw = 1 := by
  rw [offspringMean_def, integral_snd_heavyTailCriticalGWOLaw (fun l : List ℕ ↦ (l.length : ℝ))]
  norm_num

/-- The half-variance of `heavyTailCriticalGWOLaw` is $b = 1/2$. -/
@[simp]
theorem offspringHalfVar_heavyTailCriticalGWOLaw :
    offspringHalfVar heavyTailCriticalGWOLaw = 1 / 2 := by
  rw [offspringHalfVar_def,
    integral_snd_heavyTailCriticalGWOLaw (fun l : List ℕ ↦ ((l.length : ℝ) - 1) ^ 2)]
  norm_num

/-- `heavyTailCriticalGWOLaw` satisfies the criticality and positive finite variance condition
(1.1). -/
instance instIsCriticalGWOLawHeavyTailCriticalGWOLaw :
    IsCriticalGWOLaw heavyTailCriticalGWOLaw where
  integrable_offspringSq :=
    integrable_snd_heavyTailCriticalGWOLaw (fun l : List ℕ ↦ (l.length : ℝ) ^ 2)
  offspringMean_eq_one := offspringMean_heavyTailCriticalGWOLaw
  offspringHalfVar_pos := by rw [offspringHalfVar_heavyTailCriticalGWOLaw]; norm_num

/-- Exact lifespan tail probability $\mathrm{P}(L > t) = \frac{1}{(t + 1)^2}$ for
`heavyTailCriticalGWOLaw` at every $t \in \mathbb{N}$. -/
theorem heavyTailCriticalGWOLaw_tail (t : ℕ) :
    heavyTailCriticalGWOLaw.real {r : ℕ × List ℕ | t < r.1} = 1 / ((t + 1 : ℝ) ^ 2) := by
  have hmeas : heavyTailCriticalGWOLaw {r : ℕ × List ℕ | t < r.1} =
      ENNReal.ofReal (1 / ((t + 1 : ℝ) ^ 2)) := by
    rw [heavyTailCriticalGWOLaw_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    have hpre0 : (fun L : ℕ ↦ (L, ([] : List ℕ))) ⁻¹' {r : ℕ × List ℕ | t < r.1} =
        {L : ℕ | t < L} := rfl
    have hpre2 : (fun L : ℕ ↦ (L, [1, 1])) ⁻¹' {r : ℕ × List ℕ | t < r.1} =
        {L : ℕ | t < L} := rfl
    rw [hpre0, hpre2, heavyTailLifespanMeasure_tail_ennreal t, ← add_mul,
      show (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 by simp [ENNReal.inv_two_add_inv_two], one_mul]
  rw [Measure.real, hmeas, ENNReal.toReal_ofReal (by positivity)]

/-- `heavyTailCriticalGWOLaw` satisfies the heavy-tailed lifespan condition (1.3) with strictly
positive tail index $d = 1 > 0$. -/
theorem hasLifespanTailIndex_heavyTailCriticalGWOLaw :
    HasLifespanTailIndex heavyTailCriticalGWOLaw 1 := by
  rw [hasLifespanTailIndex_iff]
  refine ⟨zero_le_one, ?_⟩
  simp_rw [heavyTailCriticalGWOLaw_tail]
  have hlim : Tendsto (fun t : ℕ ↦ (1 - 1 / ((t : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun t : ℕ ↦ 1 - 1 / ((t : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    simpa using h2.pow 2
  refine hlim.congr fun t ↦ ?_
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- `heavyTailCriticalGWOLaw` has finite mean generation length $a < \infty$. -/
theorem hasFiniteGenerationLength_heavyTailCriticalGWOLaw :
    HasFiniteGenerationLength heavyTailCriticalGWOLaw := by
  rw [hasFiniteGenerationLength_iff]
  exact integrable_snd_heavyTailCriticalGWOLaw (fun l : List ℕ ↦ (l.sum : ℝ))

/-- The mean generation length of `heavyTailCriticalGWOLaw` is $a = 1$. -/
@[simp]
theorem meanGenerationLength_heavyTailCriticalGWOLaw :
    meanGenerationLength heavyTailCriticalGWOLaw = 1 := by
  rw [meanGenerationLength_def,
    integral_snd_heavyTailCriticalGWOLaw (fun l : List ℕ ↦ (l.sum : ℝ))]
  norm_num

/-- The compound parameter of `heavyTailCriticalGWOLaw` at $d = 1$ is $c = 4 b d a^{-2} = 2 > 0$. -/
@[simp]
theorem gwoCompoundParam_heavyTailCriticalGWOLaw :
    gwoCompoundParam heavyTailCriticalGWOLaw 1 = 2 := by
  rw [gwoCompoundParam_def, offspringHalfVar_heavyTailCriticalGWOLaw,
    meanGenerationLength_heavyTailCriticalGWOLaw]
  norm_num

/-- For `heavyTailCriticalGWOLaw`, the generating-function remainder is $\Phi(z) = z^2 / 2$. -/
@[simp]
theorem gwoPhi_heavyTailCriticalGWOLaw (z : ℝ) :
    gwoPhi heavyTailCriticalGWOLaw z = z ^ 2 / 2 := by
  rw [gwoPhi_def,
    integral_snd_heavyTailCriticalGWOLaw
      (fun l : List ℕ ↦ (1 - z) ^ l.length - 1 + (l.length : ℝ) * z)]
  simp only [List.length_nil, List.length_cons, Nat.cast_zero, pow_zero]; ring

/-- Unconditional joint standing-hypothesis non-vacuity witness for the short-lived regime
$d = 0$: `binaryCriticalGWLaw` satisfies criticality and positive finite variance (1.1),
lifespan tail index (1.3) with $d = 0$, and finite mean generation length $a < \infty$. -/
theorem exists_critical_gwo_zero_tail_index :
    ∃ μ : Measure (ℕ × List ℕ),
      IsCriticalGWOLaw μ ∧ HasLifespanTailIndex μ 0 ∧ HasFiniteGenerationLength μ :=
  ⟨binaryCriticalGWLaw, inferInstance, hasLifespanTailIndex_binaryCriticalGWLaw,
    hasFiniteGenerationLength_binaryCriticalGWLaw⟩

end Papers.arxiv_2111_04274
