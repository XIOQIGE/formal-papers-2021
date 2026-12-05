module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09887.OffspringBounds
public import Papers.arxiv_2112_09887.StepProcesses

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Lindeberg Condition (`Ispány–Pap Condition (iii) / c)` in Section 3)

This module formalizes the complete verification of Condition (iii) (`c)` in Section 3) of the
Ispány–Pap functional limit theorem from González, Martín-Chávez, and
del Puerto (`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248) under standard Lean
axioms:

1. **Centered offspring sums $S_{k, l}$, $S_k(z)$, and $N_k$**:
   - `ControlledBranchingProcess.centeredOffspringSumAt` ($S_{k, l} = \sum_{j=0}^{l-1}
     (X_{k-1,j} - m)$), `fixedControlCenteredOffspringSum` ($S_k(z)$), and
     `randomCenteredOffspringSum` ($N_k$).
   - `IsCriticalCBP.martingaleDiff_eq_randomCenteredOffspringSum_add`:
     $M_k = N_k + m(\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1}))$.
   - `IsCriticalCBP.martingaleDiff_sq_indicator_le`: three-term decomposition of
     $M_k^2 \mathbb{I}_{\{|M_k| > (n+1)\theta\}}$ into `c.1)`, `c.2)`, and `c.3)`.
2. **Conditioning on the control mechanism and $A_{n+1, k}(z), B_{n+1, k}(z), G_{n+1, k}(z)$**:
   - `lindebergTruncatedSum` ($F_{n+1, k}(z)$), `lindebergDiagTerm` ($A_{n+1, k}(z)$),
     `lindebergOffDiagTerm` ($B_{n+1, k}(z)$), and `lindebergControlTailTerm` ($G_{n+1, k}(z)$).
   - `lindebergTruncatedSum_eq_diag_add_offDiag`: $F_{n+1, k}(z) = A_{n+1, k}(z) + B_{n+1, k}(z)$.
   - `lindebergDiagTerm_le`: bound on $A_{n+1, k}(z)$ via Lemma 2.1(1).
   - `abs_lindebergOffDiagTerm_le`: bound on $|B_{n+1, k}(z)|$ via Cauchy–Schwarz, Markov,
     Lemma 2.1(2), and concave fractional-moment inequality.
   - `lindebergControlTailTerm_le`: bound on $G_{n+1, k}(z)$ via Cauchy–Schwarz and Chebyshev.
3. **Asymptotic convergence in $L^1(P)$ and in probability (`c.1)`, `c.2)`, `c.3)`, and `c)`)**:
   - `tendsto_offspringTailVar`: dominated convergence
     $E[(X_{0,0} - m)^2 \mathbb{I}_{\{|X_{0,0} - m| > (n+1)\theta / 2\}}] \to 0$.
   - `IsCriticalCBP.tendsto_expectation_lindebergDiagTerm_sum`,
     `IsCriticalCBP.tendsto_expectation_lindebergOffDiagTerm_sum`,
     `IsCriticalCBP.tendsto_expectation_lindebergControlTailTerm_sum`,
     `IsCriticalCBP.tendstoInMeasure_condExp_control_sub_sq` (`c.3)`), and
     `IsCriticalCBP.tendstoInMeasure_lindebergCondition` (`c)`).

## Main declarations

* `Papers.arxiv_2112_09887.ControlledBranchingProcess.randomCenteredOffspringSum`:
  $N_k = \sum_{j=0}^{\phi_{k-1}(Z_{k-1})-1} (X_{k-1,j} - m)$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.martingaleDiff_sq_indicator_le`:
  truncated quadratic inequality splitting `c)` into `c.1)`, `c.2)`, and `c.3)`.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.lindebergDiagTerm_le`:
  pointwise bound on $A_{n+1, k}(z)$ using Lemma 2.1(1).
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.abs_lindebergOffDiagTerm_le`:
  pointwise bound on $|B_{n+1, k}(z)|$ using Lemma 2.1(2).
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.lindebergControlTailTerm_le`:
  pointwise bound on $G_{n+1, k}(z)$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.tendstoInMeasure_lindebergCondition`:
  full Ispány–Pap Condition (iii) (`c)` in Section 3).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 3, Condition c), substeps c.1), c.2), c.3), $F_{n,k}(z)$, $A_{n,k}(z)$, $B_{n,k}(z)$,
  $G_{n,k}(z)$, eqs. (15)–(16): all declarations in this
  module.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Papers.arxiv_2112_09887

namespace Papers.arxiv_2112_09887

/-! ### 1. Elementary Cauchy–Schwarz and indicator integrability helpers -/

section CauchySchwarzHelper

/-- Multiplying an integrable function by the indicator `Set.indicator S 1` of a measurable set
preserves integrability. -/
lemma integrable_mul_indicator_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {S : Set Ω} (hf : Integrable f μ) (hS : MeasurableSet S) :
    Integrable (fun ω ↦ f ω * Set.indicator S 1 ω) μ := by
  have heq : (fun ω ↦ f ω * Set.indicator S 1 ω) = Set.indicator S f := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  rw [heq]
  exact hf.indicator hS

/-- Elementary Cauchy–Schwarz inequality for nonnegative $L^2$ functions on any measure space:
if $\int f^2\,\mathrm{d}\mu \le A$ and $\int g^2\,\mathrm{d}\mu \le B$ with $0 \le A, B$, then
$\int |f \cdot g|\,\mathrm{d}\mu \le \sqrt{A} \cdot \sqrt{B}$. -/
lemma integral_abs_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : Integrable (fun ω ↦ (f ω) ^ 2) μ)
    (hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ)
    (hf_le : ∫ ω, (f ω) ^ 2 ∂μ ≤ A) (hg_le : ∫ ω, (g ω) ^ 2 ∂μ ≤ B) :
    ∫ ω, |f ω * g ω| ∂μ ≤ Real.sqrt A * Real.sqrt B := by
  let r : ℝ := Real.sqrt A
  let s : ℝ := Real.sqrt B
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg A
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg B
  have hfg_int : Integrable (fun ω ↦ |f ω * g ω|) μ := by
    refine Integrable.mono' ((hf_int.add hg_int).const_mul (1 / 2 : ℝ))
      (continuous_abs.measurable.comp (hf_meas.mul hg_meas)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hA0 : A = 0 := by
      have hsq : r ^ 2 = A := Real.sq_sqrt hA
      rw [← hr0] at hsq; linarith
    have hf2_zero : ∫ ω, (f ω) ^ 2 ∂μ = 0 :=
      le_antisymm (hA0 ▸ hf_le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae_f2 : (fun ω ↦ (f ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_int).mp hf2_zero
    have hae_fg : (fun ω ↦ |f ω * g ω|) =ᵐ[μ] 0 := by
      filter_upwards [hae_f2] with ω hω
      have hf0 : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [hf0]
    rw [integral_congr_ae hae_fg, Pi.zero_def, integral_zero]
    exact mul_nonneg hr_nn hs_nn
  · rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hB0 : B = 0 := by
        have hsq : s ^ 2 = B := Real.sq_sqrt hB
        rw [← hs0] at hsq; linarith
      have hg2_zero : ∫ ω, (g ω) ^ 2 ∂μ = 0 :=
        le_antisymm (hB0 ▸ hg_le) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae_g2 : (fun ω ↦ (g ω) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_int).mp hg2_zero
      have hae_fg : (fun ω ↦ |f ω * g ω|) =ᵐ[μ] 0 := by
        filter_upwards [hae_g2] with ω hω
        have hg0 : g ω = 0 := sq_eq_zero_iff.mp hω
        simp [hg0]
      rw [integral_congr_ae hae_fg, Pi.zero_def, integral_zero]
      exact mul_nonneg hr_nn hs_nn
    · have hpt : ∀ ω, 2 * r * s * |f ω * g ω| ≤ s ^ 2 * (f ω) ^ 2 + r ^ 2 * (g ω) ^ 2 := by
        intro ω
        rw [abs_mul]
        nlinarith [sq_nonneg (s * |f ω| - r * |g ω|), sq_abs (f ω), sq_abs (g ω)]
      have hint_lhs : Integrable (fun ω ↦ 2 * r * s * |f ω * g ω|) μ := hfg_int.const_mul _
      have hint_rhs : Integrable (fun ω ↦ s ^ 2 * (f ω) ^ 2 + r ^ 2 * (g ω) ^ 2) μ :=
        (hf_int.const_mul _).add (hg_int.const_mul _)
      have hmono := integral_mono hint_lhs hint_rhs hpt
      rw [integral_const_mul, integral_add (hf_int.const_mul _) (hg_int.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
      have hr2 : r ^ 2 = A := Real.sq_sqrt hA
      have hs2 : s ^ 2 = B := Real.sq_sqrt hB
      have hbound : 2 * r * s * ∫ ω, |f ω * g ω| ∂μ ≤ 2 * r * s * (r * s) := by
        calc 2 * r * s * ∫ ω, |f ω * g ω| ∂μ
            ≤ s ^ 2 * (∫ ω, (f ω) ^ 2 ∂μ) + r ^ 2 * (∫ ω, (g ω) ^ 2 ∂μ) := hmono
          _ ≤ s ^ 2 * A + r ^ 2 * B := by gcongr
          _ = B * A + A * B := by rw [hr2, hs2]
          _ = r ^ 2 * s ^ 2 + r ^ 2 * s ^ 2 := by rw [hr2, hs2]; ring
          _ = 2 * r * s * (r * s) := by ring
      exact le_of_mul_le_mul_left hbound (by positivity)

end CauchySchwarzHelper

/-! ### 2. Centered offspring sums and $A_{n+1,k}(z), B_{n+1,k}(z), G_{n+1,k}(z)$ -/

namespace ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Deterministic-length centered offspring sum
$S_{k, l} = \sum_{j=0}^{l-1} (X_{k-1,j} - m)$ for $k \ge 1$ and $l \in \mathbb{N}$. -/
noncomputable def centeredOffspringSumAt (cbp : ControlledBranchingProcess Ω P)
    (k l : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range l, cbp.centeredOffspring (k - 1) j ω

/-- Definitional unfolding of `ControlledBranchingProcess.centeredOffspringSumAt`. -/
lemma centeredOffspringSumAt_def (cbp : ControlledBranchingProcess Ω P)
    (k l : ℕ) (ω : Ω) :
    cbp.centeredOffspringSumAt k l ω =
      ∑ j ∈ Finset.range l, cbp.centeredOffspring (k - 1) j ω := rfl

/-- Measurability of `cbp.centeredOffspringSumAt k l`. -/
theorem measurable_centeredOffspringSumAt (cbp : ControlledBranchingProcess Ω P) (k l : ℕ) :
    Measurable (cbp.centeredOffspringSumAt k l) :=
  Finset.measurable_sum _ fun j _ ↦ cbp.measurable_centeredOffspring (k - 1) j

/-- Square-integrability of `cbp.centeredOffspringSumAt k l`. -/
theorem memLp_centeredOffspringSumAt (cbp : ControlledBranchingProcess Ω P)
    [IsFiniteMeasure P] (k l : ℕ) :
    MemLp (cbp.centeredOffspringSumAt k l) 2 P :=
  memLp_finsetSum _ fun j _ ↦ cbp.memLp_centeredOffspring (k - 1) j

/-- Second moment $E[S_{k, l}^2] = l \sigma^2$. -/
theorem integral_sq_centeredOffspringSumAt (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k l : ℕ) :
    ∫ ω, (cbp.centeredOffspringSumAt k l ω) ^ 2 ∂P = (l : ℝ) * cbp.offspringVar := by
  have heq : cbp.centeredOffspringSumAt k l =
      fun ω ↦ cbp.fixedOffspringSum (k - 1) l ω - (l : ℝ) * cbp.offspringMean := by
    ext ω
    simp only [centeredOffspringSumAt_def, fixedOffspringSum_def, centeredOffspring_def,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [heq]
  exact cbp.integral_sq_fixedOffspringSum_sub (k - 1) l

/-- Fixed-parent centered offspring sum
$S_k(z) = \sum_{j=0}^{\phi_{k-1}(z)-1} (X_{k-1,j} - m)$. -/
noncomputable def fixedControlCenteredOffspringSum (cbp : ControlledBranchingProcess Ω P)
    (k z : ℕ) (ω : Ω) : ℝ :=
  cbp.centeredOffspringSumAt k (cbp.control (k - 1) z ω) ω

/-- Definitional unfolding of `ControlledBranchingProcess.fixedControlCenteredOffspringSum`. -/
lemma fixedControlCenteredOffspringSum_def (cbp : ControlledBranchingProcess Ω P)
    (k z : ℕ) (ω : Ω) :
    cbp.fixedControlCenteredOffspringSum k z ω =
      cbp.centeredOffspringSumAt k (cbp.control (k - 1) z ω) ω := rfl

/-- Random-parent centered offspring sum
$N_k = \sum_{j=0}^{\phi_{k-1}(Z_{k-1})-1} (X_{k-1,j} - m)$. -/
noncomputable def randomCenteredOffspringSum (cbp : ControlledBranchingProcess Ω P)
    (k : ℕ) (ω : Ω) : ℝ :=
  cbp.centeredOffspringSumAt k (cbp.control (k - 1) (cbp.gen (k - 1) ω) ω) ω

/-- Relation between `cbp.randomCenteredOffspringSum k ω` and `cbp.genReal k ω` for $k \ge 1$:
$N_k(\omega) = Z_k(\omega) - m \, \phi_{k-1}(Z_{k-1}(\omega))(\omega)$. -/
theorem randomCenteredOffspringSum_eq_genReal_sub (cbp : ControlledBranchingProcess Ω P)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    cbp.randomCenteredOffspringSum k ω =
      cbp.genReal k ω -
        cbp.offspringMean * (cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, randomCenteredOffspringSum, centeredOffspringSumAt_def,
    centeredOffspring_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, genReal_def, gen_succ, Nat.cast_sum]
  ring

private lemma indepFun_indicator_control_sub (cbp : ControlledBranchingProcess Ω P)
    (r z : ℕ) {S : Set Ω}
    (hS : MeasurableSet[cbp.natFiltration r] S) :
    IndepFun (Set.indicator S (fun _ ↦ (1 : ℝ)))
      (fun ω ↦ ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2) P := by
  have h_fut : Measurable[cbp.futureSigma r]
      (fun ω ↦ ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2) :=
    ((measurable_from_top.comp
      (cbp.measurable_control_blockSigma (S := futureIdx r) rfl z)).sub
      measurable_const).pow_const 2
  have h_raw : Indep (MeasurableSpace.comap
      (fun ω ↦ ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2) inferInstance)
      (cbp.natFiltration r) P :=
    indep_of_indep_of_le_left (cbp.indep_futureSigma_natFiltration r) h_fut.comap_le
  exact (indep_of_indep_of_le_right h_raw
    ((measurable_const.indicator hS).comap_le)).symm

/-- Measurability of `cbp.fixedControlCenteredOffspringSum k z`. -/
theorem measurable_fixedControlCenteredOffspringSum (cbp : ControlledBranchingProcess Ω P)
    (k z : ℕ) : Measurable (cbp.fixedControlCenteredOffspringSum k z) := by
  have hsum : Measurable (fun p : ℕ × Ω ↦ cbp.centeredOffspringSumAt k p.1 p.2) :=
    measurable_from_prod_countable_right fun l ↦ cbp.measurable_centeredOffspringSumAt k l
  exact hsum.comp ((cbp.measurable_control (k - 1) z).prodMk measurable_id)

@[instance_reducible]
private noncomputable def offspringBlockSigma (cbp : ControlledBranchingProcess Ω P) (r : ℕ) :
    MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma cbp.ingredient {i | ∃ j, i = Sum.inl (r, j)}

private lemma measurable_centeredOffspring_offspringBlockSigma
    (cbp : ControlledBranchingProcess Ω P) (r j : ℕ) :
    Measurable[cbp.offspringBlockSigma r] (cbp.centeredOffspring r j) :=
  (measurable_from_top.comp
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := cbp.ingredient)
      (S := {i | ∃ j', i = Sum.inl (r, j')}) (i := Sum.inl (r, j)) ⟨j, rfl⟩)).sub measurable_const

private lemma integrable_of_controlLevel_nonneg (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (r z : ℕ) (H : ℕ → Ω → ℝ)
    (hH_meas : ∀ l, Measurable[cbp.offspringBlockSigma r] (H l))
    (hH_nn : ∀ l ω, 0 ≤ H l ω)
    (hH_int : ∀ l, Integrable (H l) P)
    (hH_mean : ∀ l, ∫ ω, H l ω ∂P = (l : ℝ) * cbp.offspringVar) :
    Integrable (fun ω ↦ H (cbp.control r z ω) ω) P := by
  let E : ℕ → Set Ω := fun l ↦ {ω | cbp.control r z ω = l}
  have hE_meas : ∀ l, MeasurableSet (E l) := fun l ↦
    (cbp.measurable_control r z) (measurableSet_singleton l)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun l₁ l₂ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hE_union : (⋃ l, E l) = Set.univ := by ext ω; simp [E]
  have h_on : ∀ l, IntegrableOn (fun ω ↦ H (cbp.control r z ω) ω) (E l) P := fun l ↦
    (hH_int l).integrableOn.congr_fun (fun ω (hω : cbp.control r z ω = l) ↦ by simp [hω])
      (hE_meas l)
  have h_sum_ctrl : Summable (fun l : ℕ ↦ P.real (E l) * (l : ℝ)) := by
    have hs := (hasSum_integral_iUnion hE_meas hE_disj
      ((cbp.memLp_control_at r z).integrable one_le_two).integrableOn).summable
    refine hs.congr fun l ↦ ?_
    rw [setIntegral_congr_fun (hE_meas l) (g := fun _ ↦ (l : ℝ))
        (fun ω (hω : cbp.control r z ω = l) ↦ by simp [hω]),
      setIntegral_const, smul_eq_mul]
  have h_piece : ∀ l, ∫ ω in E l, ‖H (cbp.control r z ω) ω‖ ∂P =
      cbp.offspringVar * (P.real (E l) * (l : ℝ)) := by
    intro l
    rw [setIntegral_congr_fun (hE_meas l) (g := H l)
        (fun ω (hω : cbp.control r z ω = l) ↦ by
          rw [Real.norm_of_nonneg (hH_nn _ _)]; simp [hω])]
    have hdisj : Disjoint ({Sum.inr (Sum.inl r)} : Set CBPIngredientIdx)
        {i | ∃ j, i = Sum.inl (r, j)} := by
      rw [Set.disjoint_singleton_left]
      rintro ⟨j, h⟩; cases h
    have hblock : Indep (TauCeti.Probability.blockSigma cbp.ingredient {Sum.inr (Sum.inl r)})
        (cbp.offspringBlockSigma r) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint cbp.iIndep cbp.measurable_ingredient hdisj
    have hind_meas : Measurable[TauCeti.Probability.blockSigma cbp.ingredient
        {Sum.inr (Sum.inl r)}] (Set.indicator (E l) (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator
        ((cbp.measurable_control_blockSigma (S := {Sum.inr (Sum.inl r)}) (mem_singleton _) z)
          (measurableSet_singleton l))
    have hind : IndepFun (Set.indicator (E l) (fun _ ↦ (1 : ℝ))) (H l) P :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right hblock (hH_meas l).comap_le)
        hind_meas.comap_le
    have hmul : ∫ ω, ((Set.indicator (E l) (fun _ ↦ (1 : ℝ))) * H l) ω ∂P =
        ∫ ω in E l, H l ω ∂P := by
      rw [← integral_indicator (hE_meas l)]
      congr 1 with ω; simp only [Pi.mul_apply]; by_cases hω : ω ∈ E l <;> simp [hω]
    rw [← hmul, hind.integral_mul_eq_mul_integral
      (measurable_const.indicator (hE_meas l)).aestronglyMeasurable
      (hH_int l).aestronglyMeasurable,
      integral_indicator (hE_meas l), setIntegral_const, smul_eq_mul, mul_one, hH_mean l]
    ring
  rw [← integrableOn_univ, ← hE_union]
  refine integrableOn_iUnion_of_summable_integral_norm h_on ?_
  simp_rw [h_piece]
  exact h_sum_ctrl.mul_left cbp.offspringVar

/-- Integrability of the diagonal sum $\sum_{j < \phi_{k-1}(z)} (X_{k-1,j} - m)^2$ for every
$k, z \in \mathbb{N}$ (its expectation equals $\sigma^2 \varepsilon(z) < \infty$). -/
theorem integrable_sum_sq_centeredOffspring (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k z : ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
      (cbp.centeredOffspring (k - 1) j ω) ^ 2) P :=
  cbp.integrable_of_controlLevel_nonneg (k - 1) z
    (fun l ω ↦ ∑ j ∈ Finset.range l, (cbp.centeredOffspring (k - 1) j ω) ^ 2)
    (fun _ ↦ Finset.measurable_sum _ fun j _ ↦
      (cbp.measurable_centeredOffspring_offspringBlockSigma (k - 1) j).pow_const 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (fun _ ↦ integrable_finsetSum _ fun j _ ↦ (cbp.memLp_centeredOffspring (k - 1) j).integrable_sq)
    (fun l ↦ by
      rw [integral_finsetSum _ fun j _ ↦ (cbp.memLp_centeredOffspring (k - 1) j).integrable_sq]
      simp [cbp.integral_sq_centeredOffspring])

/-- Integrability of $S_k(z)^2 = (\sum_{j < \phi_{k-1}(z)} (X_{k-1,j} - m))^2$ for every
$k, z \in \mathbb{N}$ (its expectation equals $\sigma^2 \varepsilon(z) < \infty$). -/
theorem integrable_sq_fixedControlCenteredOffspringSum (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k z : ℕ) :
    Integrable (fun ω ↦ (cbp.fixedControlCenteredOffspringSum k z ω) ^ 2) P :=
  cbp.integrable_of_controlLevel_nonneg (k - 1) z
    (fun l ω ↦ (cbp.centeredOffspringSumAt k l ω) ^ 2)
    (fun _ ↦ (Finset.measurable_sum _ fun j _ ↦
      cbp.measurable_centeredOffspring_offspringBlockSigma (k - 1) j).pow_const 2)
    (fun _ _ ↦ sq_nonneg _)
    (fun l ↦ (cbp.memLp_centeredOffspringSumAt k l).integrable_sq)
    (fun l ↦ cbp.integral_sq_centeredOffspringSumAt k l)

private lemma sum_sq_eq_diag_add_offDiag {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    (∑ j ∈ s, f j) ^ 2 =
      (∑ j ∈ s, (f j) ^ 2) + ∑ j ∈ s, ∑ j' ∈ s.erase j, f j * f j' := by
  rw [sq, Finset.sum_mul_sum]
  have hrow : ∀ j ∈ s, ∑ j' ∈ s, f j * f j' = (f j) ^ 2 + ∑ j' ∈ s.erase j, f j * f j' := by
    intro j hj
    rw [← Finset.add_sum_erase s (fun j' ↦ f j * f j') hj, sq]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]

/-- Integrability of the off-diagonal cross sum
$\sum_{j \ne j' < \phi_{k-1}(z)} (X_{k-1,j} - m)(X_{k-1,j'} -
  m)$ for every $k, z \in \mathbb{N}$. -/
theorem integrable_offDiag_centeredOffspring (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (k z : ℕ) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
      ∑ j' ∈ (Finset.range (cbp.control (k - 1) z ω)).erase j,
        cbp.centeredOffspring (k - 1) j ω * cbp.centeredOffspring (k - 1) j' ω) P := by
  have heq : (fun ω ↦ ∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
        ∑ j' ∈ (Finset.range (cbp.control (k - 1) z ω)).erase j,
          cbp.centeredOffspring (k - 1) j ω * cbp.centeredOffspring (k - 1) j' ω) =
      fun ω ↦ (cbp.fixedControlCenteredOffspringSum k z ω) ^ 2 -
        ∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
          (cbp.centeredOffspring (k - 1) j ω) ^ 2 := by
    ext ω
    have hsplit := sum_sq_eq_diag_add_offDiag (Finset.range (cbp.control (k - 1) z ω))
      (fun j ↦ cbp.centeredOffspring (k - 1) j ω)
    change _ = (∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
        cbp.centeredOffspring (k - 1) j ω) ^ 2 - _
    linarith
  rw [heq]
  exact (cbp.integrable_sq_fixedControlCenteredOffspringSum k z).sub
    (cbp.integrable_sum_sq_centeredOffspring k z)

/-- Conditional expectation of $(\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1}))^2$ given
$\mathcal{F}_{k-1}$ equals $\nu^2(Z_{k-1})$ almost surely (Section 3, substep `c.3)`). -/
theorem condExp_control_sub_controlMean_sq_eq (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    (hint : Integrable (fun ω ↦
      ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
        cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) P) :
    P[(fun ω ↦ ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
        cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) | cbp.natFiltration (k - 1)] =ᵐ[P]
      fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hint ⊢
  let g : Ω → ℝ := fun ω ↦ cbp.controlVar (cbp.gen r ω)
  have hg_meas : StronglyMeasurable[cbp.natFiltration r] g :=
    ((measurable_from_top : Measurable cbp.controlVar).comp
      (cbp.measurable_gen_natFiltration r)).stronglyMeasurable
  have h_piece_gen : ∀ (S : Set Ω) (z : ℕ), MeasurableSet[cbp.natFiltration r] S →
      (∀ ω ∈ S, cbp.gen r ω = z) →
      ∫ ω in S, ((cbp.control r (cbp.gen r ω) ω : ℝ) - cbp.controlMean (cbp.gen r ω)) ^ 2 ∂P =
        ∫ ω in S, g ω ∂P := by
    intro S z hS_fil hS_eq
    have hS_amb : MeasurableSet S := (cbp.natFiltration.le r) _ hS_fil
    have hcongr1 : Set.EqOn
        (fun ω ↦ ((cbp.control r (cbp.gen r ω) ω : ℝ) - cbp.controlMean (cbp.gen r ω)) ^ 2)
        (fun ω ↦ ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2) S := fun ω hω ↦ by
      simp [hS_eq ω hω]
    have hcongr2 : Set.EqOn g (fun _ ↦ cbp.controlVar z) S := fun ω hω ↦ by
      simp [g, hS_eq ω hω]
    rw [setIntegral_congr_fun hS_amb hcongr1, setIntegral_congr_fun hS_amb hcongr2,
      setIntegral_const, smul_eq_mul]
    have hmul : ∫ ω, ((Set.indicator S (fun _ ↦ (1 : ℝ))) *
        fun ω' ↦ ((cbp.control r z ω' : ℝ) - cbp.controlMean z) ^ 2) ω ∂P =
        ∫ ω in S, ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2 ∂P := by
      rw [← integral_indicator hS_amb]
      congr 1 with ω; simp only [Pi.mul_apply]; by_cases hω : ω ∈ S <;> simp [hω]
    have hvar_eq : ∫ ω, ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2 ∂P =
        cbp.controlVar z := by
      have hvar := cbp.variance_control_eq r z
      have hae : AEMeasurable (fun ω ↦ (cbp.control r z ω : ℝ)) P :=
        (measurable_from_top.comp (cbp.measurable_control r z)).aemeasurable
      rw [variance_eq_integral hae, cbp.integral_control_eq r z] at hvar
      exact hvar
    rw [← hmul, (cbp.indepFun_indicator_control_sub r z hS_fil).integral_mul_eq_mul_integral
      (measurable_const.indicator hS_amb).aestronglyMeasurable
      (((measurable_from_top.comp (cbp.measurable_control r z)).sub
        measurable_const).pow_const 2).aestronglyMeasurable,
      integral_indicator hS_amb, setIntegral_const, smul_eq_mul, mul_one, hvar_eq]
  have hg_int : Integrable g P := by
    let U : ℕ → Set Ω := fun z ↦ {ω | cbp.gen r ω = z}
    have hU_fil : ∀ z, MeasurableSet[cbp.natFiltration r] (U z) := fun z ↦
      (cbp.measurable_gen_natFiltration r) (measurableSet_singleton z)
    have hU_amb : ∀ z, MeasurableSet (U z) := fun z ↦ (cbp.natFiltration.le r) _ (hU_fil z)
    have hU_disj : Pairwise (Function.onFun Disjoint U) := fun z₁ z₂ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hU_union : (⋃ z, U z) = Set.univ := by ext ω; simp [U]
    have hg_on : ∀ z, IntegrableOn g (U z) P := fun z ↦
      (integrableOn_const (C := cbp.controlVar z) (hs := measure_ne_top P (U z))).congr_fun
        (fun ω (hω : cbp.gen r ω = z) ↦ by simp [g, hω]) (hU_amb z)
    have h_sum : Summable (fun z ↦ ∫ ω in U z, ‖g ω‖ ∂P) := by
      have hs := (hasSum_integral_iUnion hU_amb hU_disj
        (by rw [hU_union]; exact hint.integrableOn)).summable
      refine hs.congr fun z ↦ ?_
      rw [setIntegral_congr_fun (hU_amb z)
        (fun ω _ ↦ Real.norm_of_nonneg (cbp.controlVar_nonneg _))]
      exact h_piece_gen (U z) z (hU_fil z) fun _ hω ↦ hω
    rw [← integrableOn_univ, ← hU_union]
    exact integrableOn_iUnion_of_summable_integral_norm hg_on h_sum
  refine (ae_eq_condExp_of_forall_setIntegral_eq (cbp.natFiltration.le r) hint
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_meas.aestronglyMeasurable).symm
  -- Partition A by the value z = Z_r(ω)
  let B : ℕ → Set Ω := fun z ↦ A ∩ {ω | cbp.gen r ω = z}
  have hB_meas : ∀ z, MeasurableSet[cbp.natFiltration r] (B z) := fun z ↦
    hA.inter ((cbp.measurable_gen_natFiltration r) (measurableSet_singleton z))
  have hB_amb : ∀ z, MeasurableSet (B z) := fun z ↦ (cbp.natFiltration.le r) _ (hB_meas z)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun z₁ z₂ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hB_union : (⋃ z, B z) = A := by
    ext ω; simp [B]
  rw [← hB_union, integral_iUnion hB_amb hB_disj hint.integrableOn,
    integral_iUnion hB_amb hB_disj hg_int.integrableOn]
  simp_rw [fun z ↦ h_piece_gen (B z) z (hB_meas z) fun _ hω ↦ hω.2]

/-- Truncated conditional second moment $F_{n+1, k}(z) = E[S_k(z)^2 \mathbb{I}_{\{|S_k(z)| >
(n+1)\theta\}}]$ from Section 3 (`c.1)`). -/
noncomputable def lindebergTruncatedSum (cbp : ControlledBranchingProcess Ω P)
    (n k : ℕ) (θ : ℝ) (z : ℕ) : ℝ :=
  ∫ ω, (cbp.fixedControlCenteredOffspringSum k z ω) ^ 2 *
    Set.indicator {ω' | ((n : ℝ) + 1) * θ < |cbp.fixedControlCenteredOffspringSum k z ω'|} 1 ω ∂P

/-- Diagonal component $A_{n+1, k}(z) = E[\sum_{j < \phi_{k-1}(z)} (X_{k-1,j} - m)^2
\mathbb{I}_{\{|S_k(z)| > (n+1)\theta\}}]$ from Section 3 (`c.1)`). -/
noncomputable def lindebergDiagTerm (cbp : ControlledBranchingProcess Ω P)
    (n k : ℕ) (θ : ℝ) (z : ℕ) : ℝ :=
  ∫ ω, (∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
      (cbp.centeredOffspring (k - 1) j ω) ^ 2) *
    Set.indicator {ω' | ((n : ℝ) + 1) * θ < |cbp.fixedControlCenteredOffspringSum k z ω'|} 1 ω ∂P

/-- Off-diagonal component $B_{n+1, k}(z) = E[\sum_{j \ne j' < \phi_{k-1}(z)} (X_{k-1,j} - m)
(X_{k-1,j'} - m) \mathbb{I}_{\{|S_k(z)| > (n+1)\theta\}}]$ from Section 3 (`c.1)`). -/
noncomputable def lindebergOffDiagTerm (cbp : ControlledBranchingProcess Ω P)
    (n k : ℕ) (θ : ℝ) (z : ℕ) : ℝ :=
  ∫ ω, (∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
      ∑ j' ∈ (Finset.range (cbp.control (k - 1) z ω)).erase j,
        cbp.centeredOffspring (k - 1) j ω * cbp.centeredOffspring (k - 1) j' ω) *
    Set.indicator {ω' | ((n : ℝ) + 1) * θ < |cbp.fixedControlCenteredOffspringSum k z ω'|} 1 ω ∂P

/-- Control-tail component $G_{n+1, k}(z) = E[S_k(z)^2 \mathbb{I}_{\{|\phi_{k-1}(z) -
\varepsilon(z)| > (n+1)\theta\}}]$ from Section 3 (`c.2)`). -/
noncomputable def lindebergControlTailTerm (cbp : ControlledBranchingProcess Ω P)
    (n k : ℕ) (θ : ℝ) (z : ℕ) : ℝ :=
  ∫ ω, (cbp.fixedControlCenteredOffspringSum k z ω) ^ 2 *
    Set.indicator {ω' | ((n : ℝ) + 1) * θ <
      |(cbp.control (k - 1) z ω' : ℝ) - cbp.controlMean z|} 1 ω ∂P

/-- **Decomposition $F_{n+1, k}(z) = A_{n+1, k}(z) + B_{n+1, k}(z)$**
(Section 3, substep `c.1)`). -/
theorem lindebergTruncatedSum_eq_diag_add_offDiag (cbp : ControlledBranchingProcess Ω P)
    [IsProbabilityMeasure P] (n k : ℕ) (θ : ℝ) (z : ℕ) :
    cbp.lindebergTruncatedSum n k θ z =
      cbp.lindebergDiagTerm n k θ z + cbp.lindebergOffDiagTerm n k θ z := by
  have hS : MeasurableSet
      {ω' | ((n : ℝ) + 1) * θ < |cbp.fixedControlCenteredOffspringSum k z ω'|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (cbp.measurable_fixedControlCenteredOffspringSum k z))
  have hint_diag := integrable_mul_indicator_one (cbp.integrable_sum_sq_centeredOffspring k z) hS
  have hint_off := integrable_mul_indicator_one (cbp.integrable_offDiag_centeredOffspring k z) hS
  simp only [lindebergTruncatedSum, lindebergDiagTerm, lindebergOffDiagTerm,
    fixedControlCenteredOffspringSum, centeredOffspringSumAt] at hint_diag hint_off ⊢
  have hpt : ∀ ω,
      (∑ j ∈ Finset.range (cbp.control (k - 1) z ω), cbp.centeredOffspring (k - 1) j ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ <
          |∑ j ∈ Finset.range (cbp.control (k - 1) z ω'),
            cbp.centeredOffspring (k - 1) j ω'|} 1 ω =
      (∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
          (cbp.centeredOffspring (k - 1) j ω) ^ 2) *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ <
          |∑ j ∈ Finset.range (cbp.control (k - 1) z ω'),
            cbp.centeredOffspring (k - 1) j ω'|} 1 ω +
      (∑ j ∈ Finset.range (cbp.control (k - 1) z ω),
          ∑ j' ∈ (Finset.range (cbp.control (k - 1) z ω)).erase j,
            cbp.centeredOffspring (k - 1) j ω * cbp.centeredOffspring (k - 1) j' ω) *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ <
          |∑ j ∈ Finset.range (cbp.control (k - 1) z ω'),
            cbp.centeredOffspring (k - 1) j ω'|} 1 ω := by
    intro ω
    rw [sum_sq_eq_diag_add_offDiag, add_mul]
  simp_rw [hpt]
  exact integral_add hint_diag hint_off

end ControlledBranchingProcess

/-! ### 3. Truncated quadratic decomposition and asymptotic convergence (`c.1)`, `c.2)`, `c.3)`) -/

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

/-- **Martingale difference representation via $N_k$** (Section 3, eq. before `c.1)`):
$M_k(\omega) =
N_k(\omega) + m(\phi_{k-1}(Z_{k-1}(\omega))(\omega) - \varepsilon(Z_{k-1}(\omega)))$. -/
theorem martingaleDiff_eq_randomCenteredOffspringSum_add (hcrit : IsCriticalCBP cbp)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    hcrit.martingaleDiff k ω =
      cbp.randomCenteredOffspringSum k ω +
        cbp.offspringMean *
          ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω)) := by
  rw [martingaleDiff_def, cbp.randomCenteredOffspringSum_eq_genReal_sub hk ω,
    hcrit.controlMean_eq]
  simp only [genReal_def]
  field_simp [hcrit.offspringMean_pos.ne']
  ring

/-- **Pointwise truncated quadratic inequality for $M_k^2 \mathbb{I}_{\{|M_k| > (n+1)\theta\}}$**
(Section 3, inequality splitting `c)` into `c.1)`, `c.2)`, and `c.3)`). -/
theorem martingaleDiff_sq_indicator_le (hcrit : IsCriticalCBP cbp)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {θ : ℝ} (_hθ : 0 < θ) (ω : Ω) :
    (hcrit.martingaleDiff k ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ < |hcrit.martingaleDiff k ω'|} 1 ω ≤
      2 * ((cbp.randomCenteredOffspringSum k ω) ^ 2 *
          Set.indicator {ω' | ((n : ℝ) + 1) * θ / 2 <
            |cbp.randomCenteredOffspringSum k ω'|} 1 ω) +
        2 * ((cbp.randomCenteredOffspringSum k ω) ^ 2 *
          Set.indicator {ω' | ((n : ℝ) + 1) * θ / (2 * cbp.offspringMean) <
            |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
              cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω) +
        2 * cbp.offspringMean ^ 2 *
          ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2 := by
  let M : ℝ := ((n : ℝ) + 1) * θ
  let Nk : ℝ := cbp.randomCenteredOffspringSum k ω
  let Dk : ℝ := (cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
    cbp.controlMean (cbp.gen (k - 1) ω)
  have hMk : hcrit.martingaleDiff k ω = Nk + cbp.offspringMean * Dk :=
    hcrit.martingaleDiff_eq_randomCenteredOffspringSum_add hk ω
  have hsq : (hcrit.martingaleDiff k ω) ^ 2 ≤
      2 * Nk ^ 2 + 2 * cbp.offspringMean ^ 2 * Dk ^ 2 := by
    rw [hMk]
    nlinarith [sq_nonneg (Nk - cbp.offspringMean * Dk)]
  have hnonneg1 : 0 ≤ 2 * (Nk ^ 2 *
      Set.indicator {ω' | M / 2 < |cbp.randomCenteredOffspringSum k ω'|} 1 ω) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hnonneg2 : 0 ≤ 2 * (Nk ^ 2 *
      Set.indicator {ω' | M / (2 * cbp.offspringMean) <
        |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
          cbp.controlMean (cbp.gen (k - 1) ω')|} 1 ω) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hnonneg3 : 0 ≤ 2 * cbp.offspringMean ^ 2 * Dk ^ 2 := by positivity
  by_cases hM : M < |hcrit.martingaleDiff k ω|
  · have hmem : ω ∈ {ω' | M < |hcrit.martingaleDiff k ω'|} := hM
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have habs : M < |Nk| + cbp.offspringMean * |Dk| := by
      rw [hMk] at hM
      calc M < |Nk + cbp.offspringMean * Dk| := hM
        _ ≤ |Nk| + |cbp.offspringMean * Dk| := abs_add_le _ _
        _ = |Nk| + cbp.offspringMean * |Dk| := by
            rw [abs_mul, abs_of_pos hcrit.offspringMean_pos]
    have hsplit : M / 2 < |Nk| ∨ M / (2 * cbp.offspringMean) < |Dk| := by
      by_contra! hnot
      have hm1 : |Nk| ≤ M / 2 := hnot.1
      have hm2 : cbp.offspringMean * |Dk| ≤ M / 2 := by
        have h2 := (le_div_iff₀' (mul_pos (by norm_num) hcrit.offspringMean_pos)).mp hnot.2
        linarith
      linarith
    rcases hsplit with hN_gt | hD_gt
    · have hmemN : ω ∈ {ω' | M / 2 < |cbp.randomCenteredOffspringSum k ω'|} := hN_gt
      rw [Set.indicator_of_mem hmemN, Pi.one_apply, mul_one]
      dsimp only [M, Nk, Dk] at hsq hnonneg2 ⊢
      linarith
    · have hmemD : ω ∈ {ω' | M / (2 * cbp.offspringMean) <
          |(cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω')|} := hD_gt
      rw [Set.indicator_of_mem hmemD, Pi.one_apply, mul_one]
      dsimp only [M, Nk, Dk] at hsq hnonneg1 ⊢
      linarith
  · rw [Set.indicator_of_notMem hM, mul_zero]
    dsimp only [M, Nk, Dk] at hnonneg1 hnonneg2 hnonneg3
    linarith

/-- **Dominated convergence for the centered offspring truncated variance** (Section 3, eq.
`\label{eq:conv1}`):
$E[(X_{0,0} - m)^2 \mathbb{I}_{\{|X_{0,0} - m| > (n+1)\theta / 2\}}] \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_sq_centeredOffspring_indicator_zero
    (cbp : ControlledBranchingProcess Ω P) [IsProbabilityMeasure P] {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, (cbp.centeredOffspring 0 0 ω) ^ 2 *
        Set.indicator {ω' | ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω'|} 1 ω ∂P)
      atTop (𝓝 0) := by
  let F : ℕ → Ω → ℝ := fun n ω ↦ (cbp.centeredOffspring 0 0 ω) ^ 2 *
    Set.indicator {ω' | ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω'|} 1 ω
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) P := fun n ↦ by
    have hset : MeasurableSet {ω' | ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω'|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (cbp.measurable_centeredOffspring 0 0))
    exact (((cbp.measurable_centeredOffspring 0 0).pow_const 2).mul
      (measurable_const.indicator hset)).aestronglyMeasurable
  have hbound_int : Integrable (fun ω ↦ (cbp.centeredOffspring 0 0 ω) ^ 2) P :=
    (cbp.memLp_centeredOffspring 0 0).integrable_sq
  have hF_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ (cbp.centeredOffspring 0 0 ω) ^ 2 := fun n ↦
    Eventually.of_forall fun ω ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))]
      by_cases hω : ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω|
      · simp [hω]
      · simp [hω, sq_nonneg]
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * |cbp.centeredOffspring 0 0 ω| / θ)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [F]
      have hnot : ¬ ((n : ℝ) + 1) * θ / 2 < |cbp.centeredOffspring 0 0 ω| := by
        rw [not_lt]
        have hnN : (N : ℝ) ≤ (n : ℝ) + 1 := by
          have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have h2 : 2 * |cbp.centeredOffspring 0 0 ω| / θ < ((n : ℝ) + 1) := hN.trans_le hnN
        have h3 : 2 * |cbp.centeredOffspring 0 0 ω| < ((n : ℝ) + 1) * θ :=
          (div_lt_iff₀ hθ).mp h2
        linarith
      simp [hnot]
  simpa using tendsto_integral_of_dominated_convergence
    (fun ω ↦ (cbp.centeredOffspring 0 0 ω) ^ 2) hF_meas hbound_int hF_bound hF_lim

/-- Integrability of $(\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1}))^2$ for a critical CBP
($E[(\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1}))^2] = E[\nu^2(Z_{k-1})] < \infty$). -/
theorem integrable_sq_control_sub_controlMean (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦
      ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
        cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) P := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  let U : ℕ → Set Ω := fun z ↦ {ω | cbp.gen r ω = z}
  have hU_fil : ∀ z, MeasurableSet[cbp.natFiltration r] (U z) := fun z ↦
    (cbp.measurable_gen_natFiltration r) (measurableSet_singleton z)
  have hU_amb : ∀ z, MeasurableSet (U z) := fun z ↦ (cbp.natFiltration.le r) _ (hU_fil z)
  have hU_disj : Pairwise (Function.onFun Disjoint U) := fun z₁ z₂ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hU_union : (⋃ z, U z) = Set.univ := by ext ω; simp [U]
  have hint_ν : Integrable (fun ω ↦ cbp.controlVar (cbp.gen r ω)) P := by
    obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
    refine Integrable.mono'
      ((((hcrit.memLp_genReal r).integrable one_le_two).const_mul C₁).add
        (integrable_const (cbp.controlVar 0)))
      ((measurable_from_top : Measurable cbp.controlVar).comp
        (cbp.measurable_gen r)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
    rcases eq_or_ne (cbp.gen r ω) 0 with h0 | hne
    · simp [h0, genReal_def]
    · have hle := hC₁ (cbp.gen r ω) (Nat.one_le_iff_ne_zero.mpr hne)
      simp only [Pi.add_apply, ← genReal_def] at hle ⊢
      linarith [cbp.controlVar_nonneg 0]
  have h_sum_ν : Summable (fun z : ℕ ↦ P.real (U z) * cbp.controlVar z) := by
    have hs := (hasSum_integral_iUnion hU_amb hU_disj
      (by rw [hU_union]; exact hint_ν.integrableOn)).summable
    refine hs.congr fun z ↦ ?_
    rw [setIntegral_congr_fun (hU_amb z) (g := fun _ ↦ cbp.controlVar z)
        (fun ω (hω : cbp.gen r ω = z) ↦ by simp [hω]),
      setIntegral_const, smul_eq_mul]
  have h_on : ∀ z, IntegrableOn
      (fun ω ↦ ((cbp.control r (cbp.gen r ω) ω : ℝ) - cbp.controlMean (cbp.gen r ω)) ^ 2)
      (U z) P := fun z ↦
    (((cbp.memLp_control_at r z).sub
      (memLp_const (cbp.controlMean z))).integrable_sq.integrableOn).congr_fun
      (fun ω (hω : cbp.gen r ω = z) ↦ by simp [hω]) (hU_amb z)
  have h_piece : ∀ z, ∫ ω in U z,
      ‖((cbp.control r (cbp.gen r ω) ω : ℝ) - cbp.controlMean (cbp.gen r ω)) ^ 2‖ ∂P =
      P.real (U z) * cbp.controlVar z := by
    intro z
    rw [setIntegral_congr_fun (hU_amb z)
        (g := fun ω ↦ ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2)
        (fun ω (hω : cbp.gen r ω = z) ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; simp [hω])]
    have hmul : ∫ ω, ((Set.indicator (U z) (fun _ ↦ (1 : ℝ))) *
        fun ω' ↦ ((cbp.control r z ω' : ℝ) - cbp.controlMean z) ^ 2) ω ∂P =
        ∫ ω in U z, ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2 ∂P := by
      rw [← integral_indicator (hU_amb z)]
      congr 1 with ω; simp only [Pi.mul_apply]; by_cases hω : ω ∈ U z <;> simp [hω]
    have hvar_eq : ∫ ω, ((cbp.control r z ω : ℝ) - cbp.controlMean z) ^ 2 ∂P =
        cbp.controlVar z := by
      have hvar := cbp.variance_control_eq r z
      have hae : AEMeasurable (fun ω ↦ (cbp.control r z ω : ℝ)) P :=
        (measurable_from_top.comp (cbp.measurable_control r z)).aemeasurable
      rw [variance_eq_integral hae, cbp.integral_control_eq r z] at hvar
      exact hvar
    rw [← hmul, (cbp.indepFun_indicator_control_sub r z (hU_fil z)).integral_mul_eq_mul_integral
      (measurable_const.indicator (hU_amb z)).aestronglyMeasurable
      (((measurable_from_top.comp (cbp.measurable_control r z)).sub
        measurable_const).pow_const 2).aestronglyMeasurable,
      integral_indicator (hU_amb z), setIntegral_const, smul_eq_mul, mul_one, hvar_eq]
  rw [← integrableOn_univ, ← hU_union]
  refine integrableOn_iUnion_of_summable_integral_norm h_on ?_
  simp_rw [h_piece]
  exact h_sum_ν

/-- Unconditional conditional expectation of $(\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1}))^2$ given
$\mathcal{F}_{k-1}$ for a critical CBP (Section 3, substep `c.3)`). -/
theorem condExp_control_sub_controlMean_sq_eq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) :
    P[(fun ω ↦ ((cbp.control (k - 1) (cbp.gen (k - 1) ω) ω : ℝ) -
        cbp.controlMean (cbp.gen (k - 1) ω)) ^ 2) | cbp.natFiltration (k - 1)] =ᵐ[P]
      fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω) :=
  cbp.condExp_control_sub_controlMean_sq_eq hk (hcrit.integrable_sq_control_sub_controlMean hk)

/-- **Ispány–Pap Condition (iii), substep `c.3)`** (Section 3, eqs. (14) and `c.3)`):
$\frac{1}{(n+1)^2} \sum_{k=1}^{\lfloor (n+1)T \rfloor}
E[(\phi_{k-1}(Z_{k-1}) - \varepsilon(Z_{k-1}))^2 \mid \mathcal{F}_{k-1}] \xrightarrow{P} 0$
as $n \to \infty$ for every $T \ge 0$. -/
theorem tendstoInMeasure_condExp_control_sub_sq (hcrit : IsCriticalCBP cbp)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) :
    TendstoInMeasure P
      (fun (n : ℕ) (ω : Ω) ↦ (1 / ((n : ℝ) + 1) ^ 2) *
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          P[(fun ω' ↦ ((cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω')) ^ 2) |
            cbp.natFiltration (k - 1)] ω)
      atTop 0 := by
  have hae_eq : ∀ n : ℕ,
      (fun ω ↦ (1 / ((n : ℝ) + 1) ^ 2) *
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          P[(fun ω' ↦ ((cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
            cbp.controlMean (cbp.gen (k - 1) ω')) ^ 2) |
            cbp.natFiltration (k - 1)] ω) =ᵐ[P]
      fun ω ↦ (1 / ((n : ℝ) + 1) ^ 2) *
        ∑ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
          cbp.controlVar (cbp.gen (k - 1) ω) := by
    intro n
    have hall : ∀ k ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊,
        P[(fun ω' ↦ ((cbp.control (k - 1) (cbp.gen (k - 1) ω') ω' : ℝ) -
          cbp.controlMean (cbp.gen (k - 1) ω')) ^ 2) |
          cbp.natFiltration (k - 1)] =ᵐ[P]
        fun ω ↦ cbp.controlVar (cbp.gen (k - 1) ω) := fun k hk ↦
      hcrit.condExp_control_sub_controlMean_sq_eq (Finset.mem_Icc.mp hk).1
    have hall' := (Filter.eventually_all_finset (Finset.Icc 1 ⌊((n : ℝ) + 1) * T⌋₊)).mpr hall
    filter_upwards [hall'] with ω hω
    rw [Finset.sum_congr rfl hω]
  refine (tendstoInMeasure_of_tendsto_integral_nonneg
    (fun n ω ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ cbp.controlVar_nonneg _))
    (fun n ↦ ?_)
    (hcrit.tendsto_expectation_sum_controlVar_div_sq hT)).congr'
    (Eventually.of_forall fun n ↦ (hae_eq n).symm) EventuallyEq.rfl
  obtain ⟨C₁, _, hC₁⟩ := hcrit.exists_controlVar_le_linear
  refine (integrable_finsetSum _ fun k _ ↦ ?_).const_mul _
  refine Integrable.mono'
    ((((hcrit.memLp_genReal (k - 1)).integrable one_le_two).const_mul C₁).add
      (integrable_const (cbp.controlVar 0)))
    ((measurable_from_top : Measurable cbp.controlVar).comp
      (cbp.measurable_gen (k - 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (cbp.controlVar_nonneg _)]
  rcases eq_or_ne (cbp.gen (k - 1) ω) 0 with h0 | hne
  · simp [h0, genReal_def]
  · have hle := hC₁ (cbp.gen (k - 1) ω) (Nat.one_le_iff_ne_zero.mpr hne)
    simp only [Pi.add_apply, ← genReal_def] at hle ⊢
    linarith [cbp.controlVar_nonneg 0]

end IsCriticalCBP

end Papers.arxiv_2112_09887
