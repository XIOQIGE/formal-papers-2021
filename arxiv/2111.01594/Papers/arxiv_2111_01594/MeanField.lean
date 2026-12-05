module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01594.FlowSensitivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generator Comparison, Taylor Remainder Bounds, and Mean-Field Accuracy

Generator comparison identity, first- and second-order Taylor generator decompositions,
multivariable Taylor remainder scaling bounds, and the $O(1/n)$ mean-field accuracy theorem of
Allmeier and Gast (`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `HeterogeneousPopulation.IsRateBounded.rBar_nonneg`,
  `HeterogeneousPopulation.ctmcExpect_sub_comp_meanFieldFlow_eq_integral`,
  `HeterogeneousPopulation.generator_comparison`: rate-bound nonnegativity and generator comparison.
* `HeterogeneousPopulation.ctmcExpect_sub_eq_integral_taylorRemainder1`,
  `HeterogeneousPopulation.expectedState_sub_eq_integral_taylorRemainder1`,
  `HeterogeneousPopulation.ctmcExpect_sub_eq_integral_quad_add_taylorRemainder2`,
  `HeterogeneousPopulation.expectedState_sub_eq_integral_quad_add_taylorRemainder2`:
  first- and second-order Taylor generator decompositions.
* `taylorRemConst1`, `taylorRemConst2`, `HeterogeneousPopulation.flowHessianSup`,
  `HeterogeneousPopulation.flowDeriv3Sup`,
  `HeterogeneousPopulation.abs_sum_configRate_taylorRemainder1_le_of_hessian`,
  `HeterogeneousPopulation.abs_sum_configRate_taylorRemainder2_le_of_deriv3`,
  `HeterogeneousPopulation.abs_sum_configRate_taylorRemainder1_flow_le`,
  `HeterogeneousPopulation.taylor_remainder_r1`,
  `HeterogeneousPopulation.abs_sum_configRate_taylorRemainder2_flow_le`,
  `HeterogeneousPopulation.taylor_remainder_r2`: Taylor remainder bounds (`O(1/n)` and `O(1/n^2)`).
* `mfErrorConst`, `HeterogeneousPopulation.abs_expectedState_sub_meanFieldFlow_le`,
  `HeterogeneousPopulation.abs_objectStateProb_sub_meanFieldFlow_le`,
  `HeterogeneousPopulation.mean_field_accuracy`,
  `HeterogeneousPopulation.mean_field_state_fraction_accuracy`: $O(1/n)$ mean-field accuracy.

## Source correspondence

* Theorem 4.1 (`\label{th:MF}`, `draft.tex:500–508`) & `draft.tex:526`.
* Lemma 6.1, Section 6.3, Section 6.4, and Lemma E.2.

## Formalization Notes

* Equation `\eqref{eq:expansion3}` (`draft.tex:985`) writes $Q_{i, j}(\mathbf{x})$ before summing
  over $\mathbf{x}'$, whereas `\eqref{eq:proof_R3}` (`draft.tex:996`) restores
  $\frac{1}{2} Q_{i,j}$.
* Lemma E.2 (`\label{lemma:taylor_remainder}`, `draft.tex:1537–1538`) places a single point
  $\mathbf{y} \in \mathrm{conv}(\mathcal{X})$ outside the coordinate-index sum; formalized via
  entrywise suprema `flowHessianSup` and `flowDeriv3Sup` on `simplexHull n S`. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2111_01594

private theorem continuous_sum_real {X ι : Type*} [TopologicalSpace X] (u : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ a ∈ u, Continuous (f a)) : Continuous (fun x ↦ ∑ a ∈ u, f a x) := by
  classical
  induction u using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a u ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self _ _)).fun_add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### 1. Rate-Bound Nonnegativity and Smooth-Observable Generator Comparison -/

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Any uniform upper bound on the transition rate parameters of a heterogeneous population is
nonnegative. -/
theorem IsRateBounded.rBar_nonneg {M : HeterogeneousPopulation n S dMax} {rBar : ℝ}
    (hM : M.IsRateBounded rBar) : 0 ≤ rBar := by
  simpa [M.rate_zero_arity] using isRateBounded_iff.mp hM 0 Fin.elim0 Fin.elim0 Fin.elim0

private theorem ctmcExpect_sum [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    {ι : Type*} (u : Finset ι) (f : ι → (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ a ∈ u, f a cfg) = ∑ a ∈ u, M.ctmcExpect cfg₀ t (f a) := by
  have hf : (fun cfg ↦ ∑ a ∈ u, f a cfg) = ∑ a ∈ u, f a := by ext cfg; simp [Finset.sum_apply]
  rw [hf, M.ctmcExpect_def, map_sum, Finset.sum_apply]; simp_rw [← M.ctmcExpect_def]

private theorem ctmcExpect_eq_sum_ind [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t g = ∑ cfg : Fin n → S,
      M.ctmcExpect cfg₀ t (fun c ↦ if c = cfg then 1 else 0) * g cfg := by
  have hg : g = fun c ↦ ∑ cfg : Fin n → S, g cfg * (if c = cfg then (1 : ℝ) else 0) := by
    ext c; simp
  conv_lhs => rw [hg]
  rw [M.ctmcExpect_sum]; refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  simpa [Pi.smul_def, mul_comm] using
    M.ctmcExpect_smul cfg₀ t (g cfg) (fun c ↦ if c = cfg then 1 else 0)

private theorem ctmcExpect_jumpGenerator_eq_sum_ind [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (jumpGenerator M.configRate g) = ∑ cfg : Fin n → S,
      M.ctmcExpect cfg₀ t (jumpGenerator M.configRate (fun c ↦ if c = cfg then 1 else 0)) *
        g cfg := by
  let δ : (Fin n → S) → (Fin n → S) → ℝ := fun cfg c ↦ if c = cfg then 1 else 0
  have hg : g = ∑ cfg : Fin n → S, g cfg • δ cfg := by ext c; simp [δ, Finset.sum_apply]
  have hgen : jumpGenerator M.configRate g = fun c ↦
      ∑ cfg : Fin n → S, g cfg * jumpGenerator M.configRate (δ cfg) c := by
    ext c; simpa [jumpGeneratorCLM_apply, map_sum, map_smul, Finset.sum_apply] using
      congrFun (congrArg (jumpGeneratorCLM M.configRate) hg) c
  rw [hgen, M.ctmcExpect_sum]; refine Finset.sum_congr rfl fun cfg _ ↦ ?_
  simpa [δ, Pi.smul_def, mul_comm] using
    M.ctmcExpect_smul cfg₀ t (g cfg) (jumpGenerator M.configRate (δ cfg))

private theorem continuous_ctmcExpect_timeDep [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S)
    {G : ℝ → (Fin n → S) → ℝ} (hG : ∀ cfg, Continuous (fun r ↦ G r cfg)) :
    Continuous (fun r ↦ M.ctmcExpect cfg₀ r (G r)) := by
  simp_rw [fun r ↦ M.ctmcExpect_eq_sum_ind cfg₀ r (G r)]
  exact continuous_sum_real Finset.univ fun cfg _ ↦ (M.continuous_ctmcExpect cfg₀ _).mul (hG cfg)

private theorem hasDerivAt_ctmcExpect_timeDep [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S)
    {Φ Φ' : ℝ → (Fin n → S) → ℝ} (τ : ℝ)
    (hΦ : ∀ cfg, HasDerivAt (fun r ↦ Φ r cfg) (Φ' τ cfg) τ) :
    HasDerivAt (fun r ↦ M.ctmcExpect cfg₀ r (Φ r))
      (M.ctmcExpect cfg₀ τ (fun cfg ↦ jumpGenerator M.configRate (Φ τ) cfg + Φ' τ cfg)) τ := by
  let δ : (Fin n → S) → (Fin n → S) → ℝ := fun cfg c ↦ if c = cfg then 1 else 0
  simp_rw [fun r ↦ M.ctmcExpect_eq_sum_ind cfg₀ r (Φ r)]
  have hsum : HasDerivAt (fun r ↦ ∑ cfg : Fin n → S, M.ctmcExpect cfg₀ r (δ cfg) * Φ r cfg)
      (∑ cfg : Fin n → S, (M.ctmcExpect cfg₀ τ (jumpGenerator M.configRate (δ cfg)) * Φ τ cfg +
        M.ctmcExpect cfg₀ τ (δ cfg) * Φ' τ cfg)) τ := by
    refine HasDerivAt.fun_sum fun cfg _ ↦ ?_
    have hsemi : HasDerivAt (fun r ↦ M.ctmcExpect cfg₀ r (δ cfg))
        (M.ctmcExpect cfg₀ τ (jumpGenerator M.configRate (δ cfg))) τ := by
      simp_rw [M.ctmcExpect_def]
      exact hasDerivAt_jumpSemigroup_backward M.configRate (δ cfg) cfg₀ τ
    exact hsemi.fun_mul (hΦ cfg)
  rwa [Finset.sum_add_distrib, ← M.ctmcExpect_jumpGenerator_eq_sum_ind cfg₀ τ (Φ τ),
    ← M.ctmcExpect_eq_sum_ind cfg₀ τ (Φ' τ), ← M.ctmcExpect_add] at hsum

private theorem continuous_generatorDiff_obs [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (t : ℝ) (cfg : Fin n → S) :
    Continuous (fun τ : ℝ ↦
      (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        (h (M.meanFieldFlow (binaryState cfg') (t - τ)) -
          h (M.meanFieldFlow (binaryState cfg) (t - τ)))) -
      ∑ j : Fin n × S,
        coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))) (binaryState cfg) *
          M.drift (binaryState cfg) j) := by
  have hjoint : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ h (M.meanFieldFlow p.1 p.2)) :=
    hh.comp M.contDiff_meanFieldFlow_uncurry
  have hflow : ∀ x, Continuous (fun τ : ℝ ↦ h (M.meanFieldFlow x (t - τ))) :=
    fun _ ↦ hjoint.continuous.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hpart : ∀ j, Continuous (fun τ : ℝ ↦
      coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))) (binaryState cfg)) := fun j ↦
    (ContDiff.coordPartial_fst (i := j)
      (Φ := fun y u ↦ h (M.meanFieldFlow y u)) hjoint).continuous.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  exact (continuous_sum_real Finset.univ fun cfg' _ ↦
    continuous_const.mul ((hflow (binaryState cfg')).sub (hflow (binaryState cfg)))).sub
    (continuous_sum_real Finset.univ fun j _ ↦ (hpart j).mul continuous_const)

/-- Smooth-observable generator comparison identity between the Markov-chain expectation
$\mathbb{E}[h(\mathbf{X}(t))]$ and $h(\phi(\mathbf{X}(0), t))$. -/
theorem ctmcExpect_sub_comp_meanFieldFlow_eq_integral [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (cfg₀ : Fin n → S) (t : ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ h (binaryState cfg)) -
        h (M.meanFieldFlow (binaryState cfg₀) t) =
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          (h (M.meanFieldFlow (binaryState cfg') (t - τ)) -
            h (M.meanFieldFlow (binaryState cfg) (t - τ)))) -
        ∑ j : Fin n × S,
          coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))) (binaryState cfg) *
            M.drift (binaryState cfg) j) := by
  let Φ : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦ h (M.meanFieldFlow (binaryState cfg) (t - τ))
  let Φ' : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦ -(∑ j : Fin n × S,
    coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))) (binaryState cfg) *
      M.drift (binaryState cfg) j)
  let G : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' * (Φ τ cfg' - Φ τ cfg)) + Φ' τ cfg
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ M.ctmcExpect cfg₀ r (Φ r)) (M.ctmcExpect cfg₀ τ (G τ)) τ := fun τ _ ↦ by
    simpa only [jumpGenerator_apply, G] using
      M.hasDerivAt_ctmcExpect_timeDep cfg₀ (Φ := Φ) (Φ' := Φ') τ fun cfg ↦
        M.hasDerivAt_comp_meanFieldFlow_sub (binaryState_mem_simplexHull cfg) t τ
          (hh.differentiable (by simp) _)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((M.continuous_ctmcExpect_timeDep cfg₀ (M.continuous_generatorDiff_obs hh t)).intervalIntegrable
      0 t)
  have hψt : M.ctmcExpect cfg₀ t (Φ t) = M.ctmcExpect cfg₀ t (fun cfg ↦ h (binaryState cfg)) := by
    dsimp [Φ]; simp only [sub_self, M.meanFieldFlow_zero]
  have hψ0 : M.ctmcExpect cfg₀ 0 (Φ 0) = h (M.meanFieldFlow (binaryState cfg₀) t) := by
    dsimp [Φ]; rw [M.ctmcExpect_zero, sub_zero]
  rw [← hψt, ← hψ0, ← hint]; rfl

/-- Coordinatewise generator comparison identity between `M.expectedState cfg₀ t p` and
`M.meanFieldFlow (binaryState cfg₀) t p` for every coordinate `p : Fin n × S` and time `t : ℝ`. -/
theorem generator_comparison [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (p : Fin n × S) :
    M.expectedState cfg₀ t p - M.meanFieldFlow (binaryState cfg₀) t p =
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          (M.meanFieldFlow (binaryState cfg') (t - τ) p -
            M.meanFieldFlow (binaryState cfg) (t - τ) p)) -
        ∑ j : Fin n × S,
          coordPartial j (fun y ↦ M.meanFieldFlow y (t - τ) p) (binaryState cfg) *
            M.drift (binaryState cfg) j) := by
  rw [M.expectedState_apply]
  exact M.ctmcExpect_sub_comp_meanFieldFlow_eq_integral (contDiff_apply ℝ (fun _ ↦ ℝ) p) cfg₀ t

/-! ### 2. First- and Second-Order Taylor Generator Decompositions -/

private theorem sum_configRate_linear_eq_drift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (g : (Fin n × S → ℝ) → ℝ) (cfg : Fin n → S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        ∑ j : Fin n × S, coordPartial j g (binaryState cfg) *
          (binaryState cfg' j - binaryState cfg j)) =
      ∑ j : Fin n × S, coordPartial j g (binaryState cfg) * M.drift (binaryState cfg) j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← M.jumpGenerator_coord_eq_drift cfg j, jumpGenerator_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun cfg' _ ↦ by ring

private theorem sum_configRate_sub_drift_eq_taylorRemainder1 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (cfg : Fin n → S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' * (g (binaryState cfg') - g (binaryState cfg))) -
        (∑ j : Fin n × S, coordPartial j g (binaryState cfg) * M.drift (binaryState cfg) j) =
      ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 g (binaryState cfg) (binaryState cfg') := by
  simp_rw [sub_eq_sum_coordPartial_add_taylorRemainder1 hg (binaryState cfg), mul_add,
    Finset.sum_add_distrib, M.sum_configRate_linear_eq_drift g cfg, add_sub_cancel_left]

private theorem sum_configRate_sub_drift_eq_quad_add_taylorRemainder2 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (cfg : Fin n → S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' * (g (binaryState cfg') - g (binaryState cfg))) -
        (∑ j : Fin n × S, coordPartial j g (binaryState cfg) * M.drift (binaryState cfg) j) =
      (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j * coordPartial i (coordPartial j g) (binaryState cfg)) +
      ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 g (binaryState cfg) (binaryState cfg') := by
  simp_rw [sub_eq_sum_coordPartial_add_taylorRemainder2 hg (binaryState cfg), mul_add,
    Finset.sum_add_distrib, M.sum_configRate_linear_eq_drift g cfg]
  have hquad : (∑ cfg' : Fin n → S, M.configRate cfg cfg' * ((1 / 2 : ℝ) *
        ∑ i : Fin n × S, ∑ j : Fin n × S, coordPartial i (coordPartial j g) (binaryState cfg) *
          (binaryState cfg' i - binaryState cfg i) * (binaryState cfg' j - binaryState cfg j))) =
      (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.covTensor (binaryState cfg) i j *
          coordPartial i (coordPartial j g) (binaryState cfg) := by
    simp_rw [← mul_assoc, mul_comm (M.configRate cfg _) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← M.sum_configRate_mul_sq_eq_covTensor cfg i j, Finset.sum_mul]
    exact Finset.sum_congr rfl fun cfg' _ ↦ by ring
  rw [hquad]; ring

private theorem continuous_ctmcExpect_taylorRemainder1 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (cfg₀ : Fin n → S) (t : ℝ) :
    Continuous (fun τ : ℝ ↦ M.ctmcExpect cfg₀ τ (fun cfg ↦ ∑ cfg' : Fin n → S,
      M.configRate cfg cfg' * taylorRemainder1 (fun y ↦ h (M.meanFieldFlow y (t - τ)))
        (binaryState cfg) (binaryState cfg'))) := by
  refine M.continuous_ctmcExpect_timeDep cfg₀ fun cfg ↦
    (M.continuous_generatorDiff_obs hh t cfg).congr fun τ ↦ ?_
  have hgτ : ContDiff ℝ ∞ (fun y ↦ h (M.meanFieldFlow y (t - τ))) :=
    hh.comp (M.contDiff_meanFieldFlow (t - τ))
  exact M.sum_configRate_sub_drift_eq_taylorRemainder1 hgτ cfg

/-- First-order Taylor generator decomposition for any smooth observable `h`, cancelling the linear
drift term against the first spatial derivative of `y ↦ h (M.meanFieldFlow y (t - τ))`. -/
theorem ctmcExpect_sub_eq_integral_taylorRemainder1 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (cfg₀ : Fin n → S) (t : ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ h (binaryState cfg)) -
        h (M.meanFieldFlow (binaryState cfg₀) t) =
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder1 (fun y ↦ h (M.meanFieldFlow y (t - τ)))
            (binaryState cfg) (binaryState cfg')) := by
  rw [M.ctmcExpect_sub_comp_meanFieldFlow_eq_integral hh cfg₀ t]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hgτ : ContDiff ℝ ∞ (fun y ↦ h (M.meanFieldFlow y (t - τ))) :=
    hh.comp (M.contDiff_meanFieldFlow (t - τ))
  congr 1; ext cfg; exact M.sum_configRate_sub_drift_eq_taylorRemainder1 hgτ cfg

/-- Coordinatewise first-order Taylor generator representation of
`M.expectedState cfg₀ t p - M.meanFieldFlow (binaryState cfg₀) t p`. -/
theorem expectedState_sub_eq_integral_taylorRemainder1 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (p : Fin n × S) :
    M.expectedState cfg₀ t p - M.meanFieldFlow (binaryState cfg₀) t p =
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder1 (fun y ↦ M.meanFieldFlow y (t - τ) p)
            (binaryState cfg) (binaryState cfg')) := by
  rw [M.expectedState_apply]
  exact M.ctmcExpect_sub_eq_integral_taylorRemainder1 (contDiff_apply ℝ (fun _ ↦ ℝ) p) cfg₀ t

private theorem continuous_covTensor_hessian_obs [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (t : ℝ) (cfg : Fin n → S) :
    Continuous (fun τ : ℝ ↦ ∑ i : Fin n × S, ∑ j : Fin n × S,
      M.covTensor (binaryState cfg) i j *
        coordPartial i (coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))))
          (binaryState cfg)) := by
  have hjoint : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ h (M.meanFieldFlow p.1 p.2)) :=
    hh.comp M.contDiff_meanFieldFlow_uncurry
  refine continuous_sum_real Finset.univ fun i _ ↦
    continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul ?_
  exact (ContDiff.iteratedCoordPartial_fst (is := [i, j])
    (Φ := fun y u ↦ h (M.meanFieldFlow y u)) hjoint).continuous.comp
    (continuous_const.prodMk (continuous_const.sub continuous_id))

private theorem continuous_ctmcExpect_taylorRemainder2 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (cfg₀ : Fin n → S) (t : ℝ) :
    Continuous (fun τ : ℝ ↦ M.ctmcExpect cfg₀ τ (fun cfg ↦ ∑ cfg' : Fin n → S,
      M.configRate cfg cfg' * taylorRemainder2 (fun y ↦ h (M.meanFieldFlow y (t - τ)))
        (binaryState cfg) (binaryState cfg'))) := by
  refine M.continuous_ctmcExpect_timeDep cfg₀ fun cfg ↦
    ((M.continuous_generatorDiff_obs hh t cfg).fun_sub
      ((M.continuous_covTensor_hessian_obs hh t cfg).const_mul (1 / 2 : ℝ))).congr fun τ ↦ ?_
  have hgτ : ContDiff ℝ ∞ (fun y ↦ h (M.meanFieldFlow y (t - τ))) :=
    hh.comp (M.contDiff_meanFieldFlow (t - τ))
  linarith [M.sum_configRate_sub_drift_eq_quad_add_taylorRemainder2 hgτ cfg]

/-- Second-order Taylor generator decomposition for any smooth observable `h`, separating the
quadratic covariance-tensor integral from the expected weighted second-order Taylor remainder. -/
theorem ctmcExpect_sub_eq_integral_quad_add_taylorRemainder2 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (cfg₀ : Fin n → S) (t : ℝ) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ h (binaryState cfg)) -
        h (M.meanFieldFlow (binaryState cfg₀) t) =
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          M.covTensor (binaryState cfg) i j *
            coordPartial i (coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ))))
              (binaryState cfg))) +
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder2 (fun y ↦ h (M.meanFieldFlow y (t - τ)))
            (binaryState cfg) (binaryState cfg')) := by
  let qf : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦ ∑ i : Fin n × S, ∑ j : Fin n × S,
    M.covTensor (binaryState cfg) i j *
      coordPartial i (coordPartial j (fun y ↦ h (M.meanFieldFlow y (t - τ)))) (binaryState cfg)
  let rf : ℝ → (Fin n → S) → ℝ := fun τ cfg ↦ ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
    taylorRemainder2 (fun y ↦ h (M.meanFieldFlow y (t - τ))) (binaryState cfg) (binaryState cfg')
  have hQ2_int : IntervalIntegrable (fun τ ↦ (1 / 2 : ℝ) * M.ctmcExpect cfg₀ τ (qf τ)) volume 0 t :=
    ((M.continuous_ctmcExpect_timeDep cfg₀
      (M.continuous_covTensor_hessian_obs hh t)).const_mul (1 / 2 : ℝ)).intervalIntegrable 0 t
  have hR_int : IntervalIntegrable (fun τ ↦ M.ctmcExpect cfg₀ τ (rf τ)) volume 0 t :=
    (M.continuous_ctmcExpect_taylorRemainder2 hh cfg₀ t).intervalIntegrable 0 t
  rw [M.ctmcExpect_sub_comp_meanFieldFlow_eq_integral hh cfg₀ t]
  trans (∫ τ in (0 : ℝ)..t, ((1 / 2 : ℝ) * M.ctmcExpect cfg₀ τ (qf τ) + M.ctmcExpect cfg₀ τ (rf τ)))
  · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hgτ : ContDiff ℝ ∞ (fun y ↦ h (M.meanFieldFlow y (t - τ))) :=
      hh.comp (M.contDiff_meanFieldFlow (t - τ))
    have hpt := funext fun cfg ↦ M.sum_configRate_sub_drift_eq_quad_add_taylorRemainder2 hgτ cfg
    change M.ctmcExpect cfg₀ τ _ = _
    rw [hpt]; exact (M.ctmcExpect_add cfg₀ τ ((1 / 2 : ℝ) • qf τ) (rf τ)).trans
      (congrArg (· + _) (M.ctmcExpect_smul cfg₀ τ (1 / 2 : ℝ) (qf τ)))
  · rw [intervalIntegral.integral_add hQ2_int hR_int, intervalIntegral.integral_const_mul]

/-- Coordinatewise second-order Taylor generator decomposition of
`M.expectedState cfg₀ t p - M.meanFieldFlow (binaryState cfg₀) t p`. -/
theorem expectedState_sub_eq_integral_quad_add_taylorRemainder2 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (p : Fin n × S) :
    M.expectedState cfg₀ t p - M.meanFieldFlow (binaryState cfg₀) t p =
      (1 / 2 : ℝ) * (∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          M.covTensor (binaryState cfg) i j *
            coordPartial i (coordPartial j (fun y ↦ M.meanFieldFlow y (t - τ) p))
              (binaryState cfg))) +
      ∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder2 (fun y ↦ M.meanFieldFlow y (t - τ) p)
            (binaryState cfg) (binaryState cfg')) := by
  rw [M.expectedState_apply]
  exact M.ctmcExpect_sub_eq_integral_quad_add_taylorRemainder2
    (contDiff_apply ℝ (fun _ ↦ ℝ) p) cfg₀ t

end HeterogeneousPopulation

/-! ### 3. Reusable Remainder-Bounding Helpers and Taylor Remainder Scaling Bounds -/

/-- Population-size-independent constant bounding the first-order Taylor generator remainder at
horizon `τ` by `taylorRemConst1 (Fintype.card S) dMax rBar τ / n`. -/
def taylorRemConst1 (cardS dMax : ℕ) (rBar τ : ℝ) : ℝ :=
  4 * (cardS : ℝ) ^ 2 * (rBar * (dMax : ℝ) ^ 3 * (cardS : ℝ) ^ (2 * dMax)) *
    phiDerivConst2 cardS dMax rBar τ

/-- Definitional expansion of `taylorRemConst1`. -/
theorem taylorRemConst1_def (cardS dMax : ℕ) (rBar τ : ℝ) :
    taylorRemConst1 cardS dMax rBar τ =
      4 * (cardS : ℝ) ^ 2 * (rBar * (dMax : ℝ) ^ 3 * (cardS : ℝ) ^ (2 * dMax)) *
        phiDerivConst2 cardS dMax rBar τ := by rfl

/-- Nonnegativity of `taylorRemConst1` for `0 ≤ rBar`. -/
theorem taylorRemConst1_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (τ : ℝ) :
    0 ≤ taylorRemConst1 cardS dMax rBar τ := by
  have := phiDerivConst2_nonneg cardS dMax hrBar τ; rw [taylorRemConst1_def]; positivity

/-- Monotonicity of `taylorRemConst1` in `τ` for `0 ≤ rBar`. -/
theorem taylorRemConst1_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) : taylorRemConst1 cardS dMax rBar τ₁ ≤ taylorRemConst1 cardS dMax rBar τ₂ := by
  rw [taylorRemConst1_def, taylorRemConst1_def]
  exact mul_le_mul_of_nonneg_left (phiDerivConst2_mono cardS dMax hrBar hτ) (by positivity)

/-- Population-size-independent constant bounding the second-order Taylor generator remainder at
horizon `τ` by `taylorRemConst2 (Fintype.card S) dMax rBar τ / n ^ 2`. -/
def taylorRemConst2 (cardS dMax : ℕ) (rBar τ : ℝ) : ℝ :=
  21 * (cardS : ℝ) ^ 3 * (rBar * (dMax : ℝ) ^ 4 * (cardS : ℝ) ^ (2 * dMax)) *
    phiDerivConst3 cardS dMax rBar τ

/-- Definitional expansion of `taylorRemConst2`. -/
theorem taylorRemConst2_def (cardS dMax : ℕ) (rBar τ : ℝ) :
    taylorRemConst2 cardS dMax rBar τ =
      21 * (cardS : ℝ) ^ 3 * (rBar * (dMax : ℝ) ^ 4 * (cardS : ℝ) ^ (2 * dMax)) *
        phiDerivConst3 cardS dMax rBar τ := by rfl

/-- Nonnegativity of `taylorRemConst2` for `0 ≤ rBar`. -/
theorem taylorRemConst2_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (τ : ℝ) :
    0 ≤ taylorRemConst2 cardS dMax rBar τ := by
  have := phiDerivConst3_nonneg cardS dMax hrBar τ; rw [taylorRemConst2_def]; positivity

/-- Monotonicity of `taylorRemConst2` in `τ` for `0 ≤ rBar`. -/
theorem taylorRemConst2_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) : taylorRemConst2 cardS dMax rBar τ₁ ≤ taylorRemConst2 cardS dMax rBar τ₂ := by
  rw [taylorRemConst2_def, taylorRemConst2_def]
  exact mul_le_mul_of_nonneg_left (phiDerivConst3_mono cardS dMax hrBar hτ) (by positivity)

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Entrywise supremum over `simplexHull n S` of
$\left|\frac{\partial^2 \phi_p(\mathbf{y}, \tau)}{\partial x_i \partial x_j}\right|$. -/
def flowHessianSup [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (τ : ℝ) (p i j : Fin n × S) : ℝ :=
  sSup ((fun y ↦ |coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z τ p)) y|) ''
    simplexHull n S)

/-- Definitional expansion of `flowHessianSup`. -/
theorem flowHessianSup_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (τ : ℝ) (p i j : Fin n × S) :
    M.flowHessianSup τ p i j =
      sSup ((fun y ↦ |coordPartial i (coordPartial j (fun z ↦ M.meanFieldFlow z τ p)) y|) ''
        simplexHull n S) := by rfl

/-- Entrywise supremum over `simplexHull n S` of
$\left|\frac{\partial^3 \phi_p(\mathbf{y}, \tau)}{\partial x_i \partial x_j \partial x_u}\right|$.
-/
def flowDeriv3Sup [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (τ : ℝ) (p i j u : Fin n × S) : ℝ :=
  sSup ((fun y ↦ |coordPartial i (coordPartial j
    (coordPartial u (fun z ↦ M.meanFieldFlow z τ p))) y|) '' simplexHull n S)

/-- Definitional expansion of `flowDeriv3Sup`. -/
theorem flowDeriv3Sup_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (τ : ℝ) (p i j u : Fin n × S) :
    M.flowDeriv3Sup τ p i j u =
      sSup ((fun y ↦ |coordPartial i (coordPartial j
        (coordPartial u (fun z ↦ M.meanFieldFlow z τ p))) y|) '' simplexHull n S) := by rfl

private theorem segment_mem_simplexHull [Fintype S]
    {x x' : Fin n × S → ℝ} (hx : x ∈ simplexHull n S) (hx' : x' ∈ simplexHull n S)
    {ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) : x + ν • (x' - x) ∈ simplexHull n S := by
  have heq : x + ν • (x' - x) = (1 - ν) • x + ν • x' := by ext p; simp; ring
  rw [heq]; exact convex_simplexHull hx hx' (sub_nonneg.mpr hν.2) hν.1 (sub_add_cancel 1 ν)

private theorem le_sSup_image_simplexHull [Fintype S]
    {F : (Fin n × S → ℝ) → ℝ} (hF : Continuous F) {z : Fin n × S → ℝ} (hz : z ∈ simplexHull n S) :
    F z ≤ sSup (F '' simplexHull n S) :=
  le_csSup (isCompact_simplexHull.image hF).bddAbove (mem_image_of_mem F hz)

private theorem sSup_image_simplexHull_le [Fintype S]
    (cfg : Fin n → S) {F : (Fin n × S → ℝ) → ℝ} {C : ℝ} (hC : ∀ z ∈ simplexHull n S, F z ≤ C) :
    sSup (F '' simplexHull n S) ≤ C := by
  classical
  refine csSup_le ⟨F (binaryState cfg), mem_image_of_mem F (binaryState_mem_simplexHull cfg)⟩ ?_
  rintro _ ⟨z, hz, rfl⟩; exact hC z hz

/-- Reusable Hessian bound on the transition-rate-weighted first-order Taylor remainder in terms of
entrywise bounds on the second coordinate partials of `g` over `simplexHull n S`. -/
theorem abs_sum_configRate_taylorRemainder1_le_of_hessian [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (cfg : Fin n → S) {B : (Fin n × S) → (Fin n × S) → ℝ}
    (hB : ∀ y ∈ simplexHull n S, ∀ i j, |coordPartial i (coordPartial j g) y| ≤ B i j) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 g (binaryState cfg) (binaryState cfg')| ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        B i j * |M.covTensor (binaryState cfg) i j| := by
  have hx := binaryState_mem_simplexHull cfg
  trans (∑ cfg' : Fin n → S, M.configRate cfg cfg' * ((1 / 2 : ℝ) * ∑ i : Fin n × S,
    ∑ j : Fin n × S, B i j * |binaryState cfg' i - binaryState cfg i| *
      |binaryState cfg' j - binaryState cfg j|))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cfg' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (M.configRate_nonneg cfg cfg')]
    exact mul_le_mul_of_nonneg_left (abs_taylorRemainder1_le hg fun ν hν i j ↦
      hB _ (segment_mem_simplexHull hx (binaryState_mem_simplexHull cfg') hν) i j)
      (M.configRate_nonneg cfg cfg')
  · refine le_of_eq ?_
    simp_rw [← mul_assoc, mul_comm (M.configRate cfg _) (1 / 2 : ℝ), mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← M.sum_configRate_mul_abs_sq_eq_abs_covTensor cfg i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun cfg' _ ↦ by ring

/-- Reusable third-derivative bound on the transition-rate-weighted second-order Taylor remainder in
terms of entrywise bounds on the third coordinate partials of `g` over `simplexHull n S`. -/
theorem abs_sum_configRate_taylorRemainder2_le_of_deriv3 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (cfg : Fin n → S) {B : (Fin n × S) → (Fin n × S) → (Fin n × S) → ℝ}
    (hB : ∀ y ∈ simplexHull n S, ∀ i j u,
      |coordPartial i (coordPartial j (coordPartial u g)) y| ≤ B i j u) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 g (binaryState cfg) (binaryState cfg')| ≤
      (1 / 6 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
        B i j u * |M.thirdMomentTensor (binaryState cfg) i j u| := by
  have hx := binaryState_mem_simplexHull cfg
  trans (∑ cfg' : Fin n → S, M.configRate cfg cfg' * ((1 / 6 : ℝ) * ∑ i : Fin n × S,
    ∑ j : Fin n × S, ∑ u : Fin n × S, B i j u * |binaryState cfg' i - binaryState cfg i| *
      |binaryState cfg' j - binaryState cfg j| * |binaryState cfg' u - binaryState cfg u|))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun cfg' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (M.configRate_nonneg cfg cfg')]
    exact mul_le_mul_of_nonneg_left (abs_taylorRemainder2_le hg fun ν hν i j u ↦
      hB _ (segment_mem_simplexHull hx (binaryState_mem_simplexHull cfg') hν) i j u)
      (M.configRate_nonneg cfg cfg')
  · refine le_of_eq ?_
    simp_rw [← mul_assoc, mul_comm (M.configRate cfg _) (1 / 6 : ℝ), mul_assoc, ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← M.sum_configRate_mul_abs_cube_eq_abs_thirdMomentTensor cfg i j u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun cfg' _ ↦ by ring

private theorem sum_covTensor_hessian_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (k : Fin n) (τ : ℝ) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {H : Fin n × S → Fin n × S → ℝ}
    (hH : ∀ i j, H i j ≤ (phiDerivConst2 (Fintype.card S) dMax rBar τ / (n : ℝ)) *
      (interactionWeight k i.1 + interactionWeight k j.1)) :
    (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S, H i j * |M.covTensor x i j|) ≤
      taylorRemConst1 (Fintype.card S) dMax rBar τ / (n : ℝ) := by
  have hrBar := hM.rBar_nonneg
  let K₂ := phiDerivConst2 (Fintype.card S) dMax rBar τ; let Q₀ := covDerivConst S dMax rBar 0
  have hK₂ := phiDerivConst2_nonneg (Fintype.card S) dMax hrBar τ
  have hQ₀ := covDerivConst_nonneg S dMax hrBar 0
  have half1 : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      interactionWeight k k₁ * interactionWeight k₁ k₂ ≤ 4 := by
    calc ∑ k₁ : Fin n, ∑ k₂ : Fin n, interactionWeight k k₁ * interactionWeight k₁ k₂
        ≤ ∑ k₁ : Fin n, interactionWeight k k₁ * 2 := Finset.sum_le_sum fun k₁ _ ↦ by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_interactionWeight_le_two k₁)
            (interactionWeight_nonneg k k₁)
      _ ≤ 2 * 2 := by rw [← Finset.sum_mul]; gcongr; exact sum_interactionWeight_le_two k
      _ = 4 := by norm_num
  have hw : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
      (interactionWeight k k₁ + interactionWeight k k₂) * interactionWeight k₁ k₂ ≤ 8 := by
    have half2 : ∑ k₁ : Fin n, ∑ k₂ : Fin n,
        interactionWeight k k₂ * interactionWeight k₁ k₂ ≤ 4 := by
      rw [Finset.sum_comm]; simpa [interactionWeight_comm] using half1
    simp only [add_mul, Finset.sum_add_distrib]; linarith
  have hstep : (∑ i : Fin n × S, ∑ j : Fin n × S, H i j * |M.covTensor x i j|) ≤
      (Fintype.card S : ℝ) ^ 2 * (Q₀ * (K₂ / (n : ℝ))) * 8 := by
    trans (∑ i : Fin n × S, ∑ j : Fin n × S,
      ((K₂ / (n : ℝ)) * (interactionWeight k i.1 + interactionWeight k j.1)) *
        (Q₀ * interactionWeight i.1 j.1))
    · exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul (hH i j) (M.abs_covTensor_le hM hrBar i.1 j.1 i.2 j.2 hx) (abs_nonneg _)
          (mul_nonneg (by positivity)
            (add_nonneg (interactionWeight_nonneg _ _) (interactionWeight_nonneg _ _)))
    · have hprod : (∑ i : Fin n × S, ∑ j : Fin n × S,
          ((K₂ / (n : ℝ)) * (interactionWeight k i.1 + interactionWeight k j.1)) *
            (Q₀ * interactionWeight i.1 j.1)) =
          (Fintype.card S : ℝ) ^ 2 * (Q₀ * (K₂ / (n : ℝ))) * ∑ k₁ : Fin n, ∑ k₂ : Fin n,
            (interactionWeight k k₁ + interactionWeight k k₂) * interactionWeight k₁ k₂ := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
      rw [hprod]; exact mul_le_mul_of_nonneg_left hw (by positivity)
  refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_
  dsimp [K₂, Q₀]; rw [taylorRemConst1_def, covDerivConst_def]; ring

/-- Pointwise first-order Taylor remainder bound for the mean-field flow at configuration `cfg`. -/
theorem abs_sum_configRate_taylorRemainder1_flow_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg : Fin n → S) (k : Fin n) (s : S) {τ : ℝ} (hτ : 0 ≤ τ) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 (fun y ↦ M.meanFieldFlow y τ (k, s))
          (binaryState cfg) (binaryState cfg')| ≤
      (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.flowHessianSup τ (k, s) i j * |M.covTensor (binaryState cfg) i j|) ∧
    (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S,
        M.flowHessianSup τ (k, s) i j * |M.covTensor (binaryState cfg) i j|) ≤
      taylorRemConst1 (Fintype.card S) dMax rBar τ / (n : ℝ) :=
  ⟨M.abs_sum_configRate_taylorRemainder1_le_of_hessian
    (M.contDiff_meanFieldFlow_apply τ (k, s)) cfg fun _ hy _ _ ↦
      le_sSup_image_simplexHull (ContDiff.coordPartial (ContDiff.coordPartial
        (M.contDiff_meanFieldFlow_apply τ (k, s)))).continuous.abs hy,
    M.sum_covTensor_hessian_le hM k τ (binaryState_mem_simplexHull cfg) fun i j ↦
      sSup_image_simplexHull_le cfg fun _ hy ↦
        M.abs_coordPartial2_meanFieldFlow_le hM hM.rBar_nonneg hy hτ k s i j⟩

/-- Expected first-order Taylor remainder bound for the mean-field flow, including both the
supremum quadratic covariance-Hessian bound and the explicit `O(1/n)` bound. -/
theorem taylor_remainder_r1 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) :
    |M.ctmcExpect cfg₀ u (fun cfg ↦ ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 (fun y ↦ M.meanFieldFlow y τ (k, s))
          (binaryState cfg) (binaryState cfg'))| ≤
      sSup ((fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.flowHessianSup τ (k, s) i j * |M.covTensor x i j|) '' simplexHull n S) ∧
    sSup ((fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        M.flowHessianSup τ (k, s) i j * |M.covTensor x i j|) '' simplexHull n S) ≤
      taylorRemConst1 (Fintype.card S) dMax rBar τ / (n : ℝ) := by
  have hF_cont : Continuous (fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
      M.flowHessianSup τ (k, s) i j * |M.covTensor x i j|) :=
    continuous_const.mul (continuous_sum_real Finset.univ fun i _ ↦
      continuous_sum_real Finset.univ fun j _ ↦
        continuous_const.mul (M.contDiff_covTensor i j).continuous.abs)
  exact ⟨M.abs_ctmcExpect_le cfg₀ hu fun cfg ↦
      (M.abs_sum_configRate_taylorRemainder1_flow_le hM cfg k s hτ).1.trans
        (le_sSup_image_simplexHull hF_cont (binaryState_mem_simplexHull cfg)),
    sSup_image_simplexHull_le cfg₀ fun _ hx ↦
      M.sum_covTensor_hessian_le hM k τ hx fun i j ↦
        sSup_image_simplexHull_le cfg₀ fun _ hy ↦
          M.abs_coordPartial2_meanFieldFlow_le hM hM.rBar_nonneg hy hτ k s i j⟩

private theorem sum_thirdMoment_deriv3_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (k : Fin n) (τ : ℝ) {x : Fin n × S → ℝ} (hx : x ∈ simplexHull n S)
    {D : Fin n × S → Fin n × S → Fin n × S → ℝ}
    (hD : ∀ i j u, D i j u ≤ (phiDerivConst3 (Fintype.card S) dMax rBar τ / (n : ℝ) ^ 2) *
      (interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k u.1)) :
    (1 / 6 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
        D i j u * |M.thirdMomentTensor x i j u|) ≤
      taylorRemConst2 (Fintype.card S) dMax rBar τ / (n : ℝ) ^ 2 := by
  have hrBar := hM.rBar_nonneg
  let K₃ := phiDerivConst3 (Fintype.card S) dMax rBar τ; let R₀ := thirdMomentConst S dMax rBar
  have hK₃ := phiDerivConst3_nonneg (Fintype.card S) dMax hrBar τ
  have hR₀ := thirdMomentConst_nonneg S dMax hrBar
  have hstep : (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
        D i j u * |M.thirdMomentTensor x i j u|) ≤
      (Fintype.card S : ℝ) ^ 3 * (R₀ * (K₃ / (n : ℝ) ^ 2)) * 126 := by
    trans (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
      ((K₃ / (n : ℝ) ^ 2) *
        (interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k u.1)) *
        (R₀ * tripleInteractionWeight i.1 j.1 u.1))
    · exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
        mul_le_mul (hD i j u)
          (M.abs_thirdMomentTensor_le hM hrBar i.1 j.1 u.1 i.2 j.2 u.2 hx) (abs_nonneg _)
          (mul_nonneg (by positivity) (add_nonneg (add_nonneg (interactionWeight_nonneg _ _)
            (interactionWeight_nonneg _ _)) (interactionWeight_nonneg _ _)))
    · have hprod : (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
          ((K₃ / (n : ℝ) ^ 2) *
            (interactionWeight k i.1 + interactionWeight k j.1 + interactionWeight k u.1)) *
            (R₀ * tripleInteractionWeight i.1 j.1 u.1)) =
          (Fintype.card S : ℝ) ^ 3 * (R₀ * (K₃ / (n : ℝ) ^ 2)) *
            ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ k₃ : Fin n, tripleInteractionWeight k₁ k₂ k₃ *
              (interactionWeight k k₁ + interactionWeight k k₂ + interactionWeight k k₃) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
          Finset.sum_congr rfl fun k₃ _ ↦ by ring
      rw [hprod]
      exact mul_le_mul_of_nonneg_left (sum_tripleInteractionWeight_sum3_le k) (by positivity)
  refine (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_
  dsimp [K₃, R₀]; rw [taylorRemConst2_def, thirdMomentConst_def]; ring

/-- Pointwise second-order Taylor remainder bound for the mean-field flow at configuration `cfg`. -/
theorem abs_sum_configRate_taylorRemainder2_flow_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg : Fin n → S) (k : Fin n) (s : S) {τ : ℝ} (hτ : 0 ≤ τ) :
    |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 (fun y ↦ M.meanFieldFlow y τ (k, s))
          (binaryState cfg) (binaryState cfg')| ≤
      (1 / 6 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
        M.flowDeriv3Sup τ (k, s) i j u * |M.thirdMomentTensor (binaryState cfg) i j u|) ∧
    (1 / 6 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
        M.flowDeriv3Sup τ (k, s) i j u * |M.thirdMomentTensor (binaryState cfg) i j u|) ≤
      taylorRemConst2 (Fintype.card S) dMax rBar τ / (n : ℝ) ^ 2 :=
  ⟨M.abs_sum_configRate_taylorRemainder2_le_of_deriv3
    (M.contDiff_meanFieldFlow_apply τ (k, s)) cfg fun _ hy _ _ _ ↦
      le_sSup_image_simplexHull (ContDiff.coordPartial (ContDiff.coordPartial
        (ContDiff.coordPartial (M.contDiff_meanFieldFlow_apply τ (k, s))))).continuous.abs hy,
    M.sum_thirdMoment_deriv3_le hM k τ (binaryState_mem_simplexHull cfg) fun i j u ↦
      sSup_image_simplexHull_le cfg fun _ hy ↦
        M.abs_coordPartial3_meanFieldFlow_le hM hM.rBar_nonneg hy hτ k s i j u⟩

/-- Expected second-order Taylor remainder bound for the mean-field flow, including both the
supremum cubic third-moment-tensor bound and the explicit `O(1/n^2)` bound. -/
theorem taylor_remainder_r2 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) :
    |M.ctmcExpect cfg₀ u (fun cfg ↦ ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder2 (fun y ↦ M.meanFieldFlow y τ (k, s))
          (binaryState cfg) (binaryState cfg'))| ≤
      sSup ((fun x ↦ (1 / 6 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        M.flowDeriv3Sup τ (k, s) i j w * |M.thirdMomentTensor x i j w|) '' simplexHull n S) ∧
    sSup ((fun x ↦ (1 / 6 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ w : Fin n × S,
        M.flowDeriv3Sup τ (k, s) i j w * |M.thirdMomentTensor x i j w|) '' simplexHull n S) ≤
      taylorRemConst2 (Fintype.card S) dMax rBar τ / (n : ℝ) ^ 2 := by
  have hF_cont : Continuous (fun x ↦ (1 / 6 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
      ∑ w : Fin n × S, M.flowDeriv3Sup τ (k, s) i j w * |M.thirdMomentTensor x i j w|) :=
    continuous_const.mul (continuous_sum_real Finset.univ fun i _ ↦
      continuous_sum_real Finset.univ fun j _ ↦ continuous_sum_real Finset.univ fun w _ ↦
        continuous_const.mul (M.contDiff_thirdMomentTensor i j w).continuous.abs)
  exact ⟨M.abs_ctmcExpect_le cfg₀ hu fun cfg ↦
      (M.abs_sum_configRate_taylorRemainder2_flow_le hM cfg k s hτ).1.trans
        (le_sSup_image_simplexHull hF_cont (binaryState_mem_simplexHull cfg)),
    sSup_image_simplexHull_le cfg₀ fun _ hx ↦
      M.sum_thirdMoment_deriv3_le hM k τ hx fun i j w ↦
        sSup_image_simplexHull_le cfg₀ fun _ hy ↦
          M.abs_coordPartial3_meanFieldFlow_le hM hM.rBar_nonneg hy hτ k s i j w⟩

end HeterogeneousPopulation

/-! ### 4. Accuracy of the Mean-Field Approximation -/

/-- Population-size-independent constant bounding the $O(1/n)$ mean-field approximation error at
time `t` by `mfErrorConst (Fintype.card S) dMax rBar t / n`. -/
def mfErrorConst (cardS dMax : ℕ) (rBar t : ℝ) : ℝ :=
  max t 0 * taylorRemConst1 cardS dMax rBar t

/-- Definitional expansion of `mfErrorConst`. -/
theorem mfErrorConst_def (cardS dMax : ℕ) (rBar t : ℝ) :
    mfErrorConst cardS dMax rBar t = max t 0 * taylorRemConst1 cardS dMax rBar t := by rfl

/-- Nonnegativity of `mfErrorConst` for `0 ≤ rBar`. -/
theorem mfErrorConst_nonneg (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) (t : ℝ) :
    0 ≤ mfErrorConst cardS dMax rBar t := by
  rw [mfErrorConst_def]
  exact mul_nonneg (le_max_right t 0) (taylorRemConst1_nonneg cardS dMax hrBar t)

/-- Monotonicity of `mfErrorConst` in `t` for `0 ≤ rBar`. -/
theorem mfErrorConst_mono (cardS dMax : ℕ) {rBar : ℝ} (hrBar : 0 ≤ rBar) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : mfErrorConst cardS dMax rBar t₁ ≤ mfErrorConst cardS dMax rBar t₂ := by
  rw [mfErrorConst_def, mfErrorConst_def]
  exact mul_le_mul (max_le_max_right 0 ht) (taylorRemConst1_mono cardS dMax hrBar ht)
    (taylorRemConst1_nonneg cardS dMax hrBar t₁) (le_max_right t₂ 0)

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Smooth-observable error bound from a uniform bound `C` on the transition-rate-weighted
first-order Taylor remainder over `τ ∈ [0, t]`. -/
theorem abs_ctmcExpect_sub_le_of_taylorRemainder1 [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h)
    (cfg₀ : Fin n → S) {t C : ℝ} (ht : 0 ≤ t)
    (hC : ∀ τ ∈ Icc 0 t, ∀ cfg : Fin n → S,
      |∑ cfg' : Fin n → S, M.configRate cfg cfg' *
        taylorRemainder1 (fun y ↦ h (M.meanFieldFlow y (t - τ)))
          (binaryState cfg) (binaryState cfg')| ≤ C) :
    |M.ctmcExpect cfg₀ t (fun cfg ↦ h (binaryState cfg)) -
        h (M.meanFieldFlow (binaryState cfg₀) t)| ≤ t * C := by
  have hR := M.continuous_ctmcExpect_taylorRemainder1 hh cfg₀ t
  rw [M.ctmcExpect_sub_eq_integral_taylorRemainder1 hh cfg₀ t]
  refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
    ((intervalIntegral.integral_mono_on ht (hR.abs.intervalIntegrable 0 t) intervalIntegrable_const
      fun τ hτ ↦ M.abs_ctmcExpect_le cfg₀ hτ.1 (hC τ hτ)).trans_eq ?_)
  simp [smul_eq_mul]

/-- Time-integrated second-order Taylor remainder bound for the mean-field flow (`0 ≤ t`). -/
theorem abs_integral_ctmcExpect_taylorRemainder2_flow_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |∫ τ in (0 : ℝ)..t, M.ctmcExpect cfg₀ τ (fun cfg ↦
        ∑ cfg' : Fin n → S, M.configRate cfg cfg' *
          taylorRemainder2 (fun y ↦ M.meanFieldFlow y (t - τ) (k, s))
            (binaryState cfg) (binaryState cfg'))| ≤
      (t * taylorRemConst2 (Fintype.card S) dMax rBar t) / (n : ℝ) ^ 2 := by
  have hR := M.continuous_ctmcExpect_taylorRemainder2 (contDiff_apply ℝ (fun _ ↦ ℝ) (k, s)) cfg₀ t
  trans (∫ _τ in (0 : ℝ)..t, taylorRemConst2 (Fintype.card S) dMax rBar t / (n : ℝ) ^ 2)
  · refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
      (intervalIntegral.integral_mono_on ht (hR.abs.intervalIntegrable 0 t) intervalIntegrable_const
        fun τ hτ ↦ ?_)
    have hrem := M.taylor_remainder_r2 hM cfg₀ k s hτ.1 (sub_nonneg.mpr hτ.2)
    exact (hrem.1.trans hrem.2).trans (div_le_div_of_nonneg_right
      (taylorRemConst2_mono (Fintype.card S) dMax hM.rBar_nonneg (sub_le_self t hτ.1))
      (sq_nonneg (n : ℝ)))
  · refine le_of_eq ?_; simp [smul_eq_mul, mul_div_assoc]

/-- Coordinatewise $O(1/n)$ error bound between `M.expectedState cfg₀ t (k, s)` and
`M.meanFieldFlow (binaryState cfg₀) t (k, s)` for `0 ≤ t`. -/
theorem abs_expectedState_sub_meanFieldFlow_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |M.expectedState cfg₀ t (k, s) - M.meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
      mfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) := by
  rw [M.expectedState_apply]
  refine (M.abs_ctmcExpect_sub_le_of_taylorRemainder1
    (contDiff_apply ℝ (fun _ ↦ ℝ) (k, s)) cfg₀ ht
    (C := taylorRemConst1 (Fintype.card S) dMax rBar t / (n : ℝ)) fun τ hτ cfg ↦ ?_).trans_eq ?_
  · have hrem := M.abs_sum_configRate_taylorRemainder1_flow_le hM cfg k s (sub_nonneg.mpr hτ.2)
    exact (hrem.1.trans hrem.2).trans (div_le_div_of_nonneg_right
      (taylorRemConst1_mono (Fintype.card S) dMax hM.rBar_nonneg (sub_le_self t hτ.1))
      (Nat.cast_nonneg n))
  · rw [mfErrorConst_def, max_eq_left ht, mul_div_assoc]

/-- Marginal-probability $O(1/n)$ error bound between `M.objectStateProb cfg₀ t k s` and
`M.meanFieldFlow (binaryState cfg₀) t (k, s)` for `0 ≤ t`. -/
theorem abs_objectStateProb_sub_meanFieldFlow_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    |M.objectStateProb cfg₀ t k s - M.meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
      mfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) := by
  rw [M.objectStateProb_eq_expectedState]
  exact M.abs_expectedState_sub_meanFieldFlow_le hM cfg₀ k s ht

/-- Mean-field approximation accuracy for heterogeneous population models: under `M.IsRateBounded
rBar`, for every `cfg₀`, `k`, `s`, and `0 ≤ t`, $\mathbb{P}(S_k^{(n)}(t) = s)$ equals
$\mathbb{E}[X_{(k, s)}^{(n)}(t)]$ and differs from $\phi_{(k, s)}^{(n)}(\mathbf{x}, t)$ by at most
`mfErrorConst (Fintype.card S) dMax rBar t / n`. -/
theorem mean_field_accuracy [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (k : Fin n) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    M.objectStateProb cfg₀ t k s = M.expectedState cfg₀ t (k, s) ∧
      |M.objectStateProb cfg₀ t k s - M.meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
        mfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) :=
  ⟨M.objectStateProb_eq_expectedState cfg₀ t k s,
    M.abs_objectStateProb_sub_meanFieldFlow_le hM cfg₀ k s ht⟩

/-- Empirical state-fraction accuracy: for any nonempty population (`0 < n`) satisfying
`M.IsRateBounded rBar` and any `0 ≤ t`, the expected empirical fraction of objects in state `s`
equals $\sum_{k=1}^n \frac{1}{n} \mathbb{P}(S_k^{(n)}(t) = s)$ and is approximated by
$\sum_{k=1}^n \frac{1}{n} \phi_{(k, s)}^{(n)}(\mathbf{x}, t)$ within
`mfErrorConst (Fintype.card S) dMax rBar t / n`. -/
theorem mean_field_state_fraction_accuracy [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (hn : 0 < n) {rBar : ℝ} (hM : M.IsRateBounded rBar)
    (cfg₀ : Fin n → S) (s : S) {t : ℝ} (ht : 0 ≤ t) :
    M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ k : Fin n, (1 / (n : ℝ)) * binaryState cfg (k, s)) =
        ∑ k : Fin n, (1 / (n : ℝ)) * M.objectStateProb cfg₀ t k s ∧
      |M.ctmcExpect cfg₀ t (fun cfg ↦ ∑ k : Fin n, (1 / (n : ℝ)) * binaryState cfg (k, s)) -
          ∑ k : Fin n, (1 / (n : ℝ)) * M.meanFieldFlow (binaryState cfg₀) t (k, s)| ≤
        mfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : M.ctmcExpect cfg₀ t
        (fun cfg ↦ ∑ k : Fin n, (1 / (n : ℝ)) * binaryState cfg (k, s)) =
      ∑ k : Fin n, (1 / (n : ℝ)) * M.objectStateProb cfg₀ t k s := by
    rw [M.ctmcExpect_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [M.objectStateProb_eq_expectedState, M.expectedState_apply]
    simpa [Pi.smul_def] using
      M.ctmcExpect_smul cfg₀ t (1 / (n : ℝ)) (fun cfg ↦ binaryState cfg (k, s))
  refine ⟨hexp, ?_⟩
  rw [hexp, ← Finset.sum_sub_distrib]
  trans (∑ _k : Fin n, (1 / (n : ℝ)) * (mfErrorConst (Fintype.card S) dMax rBar t / (n : ℝ)))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (M.abs_objectStateProb_sub_meanFieldFlow_le hM cfg₀ k s ht) (by positivity)
  · refine le_of_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
