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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2110_06168.RandomCoeffARCore

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Random-Coefficient Autoregressive Model (RC-AR($p$))

Formalizes Section 7.2 of Karanasos, Paraskevopoulos, Magdalinos, and Canepa (`arXiv:2110.06168v1`,
lines 1028–1053) under standard Lean axioms, building on `RandomCoeffARCore`: Condition 1
(`CondRC`), the almost-sure bridge from $\xi(t, s) \to 0$ to $\|\mathbf{C}_{t,s}\| \to 0$
(`tendsto_spectralNorm_companionProd_zero_of_condRC`,
`tendsto_spectralNorm_companionProd_zero_of_condRC_iid`), the state-space companion recursion
(`SolvesRCARVec`, `solvesRCARVec_unroll`), and Theorem 6 (`theorem_rcar_left_equiv_four`,
`theorem_rcar_equiv_of_iid_joint`, `theorem_rcar_equiv`, `theorem_rcar_one_equiv`). Genuine
probability-space counterexamples (`rcar_omitted_drift_counterexample`,
`rcar_left_vs_right_product_counterexample`) and a non-vacuous RC-AR(1) witness
(`rcar_concrete_witness`) live in `RandomCoeffARExamples.lean`.

## Main declarations (in `Papers.arxiv_2110_06168`)

- `CondRC`, `CondRC_def`, `CondRC_iff`,
  `tendsto_spectralNorm_companionProd_zero_of_condRC`,
  `tendsto_spectralNorm_companionProd_zero_of_condRC_iid`.
- `SolvesRCARVec`, `SolvesRCARVec_def`, `SolvesRCARVec_iff`, `solvesRCARVec_stateVec`,
  `leftProd_companionMatrix_eq`, `rightProd_companionMatrix_eq`, `solvesRCARVec_unroll`.
- `theorem_rcar_left_equiv_four`, `theorem_rcar_equiv_of_iid_joint`,
  `theorem_rcar_equiv`, `theorem_rcar_one_equiv`.

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (`arXiv:2110.06168v1`),
Section 7.2 (Condition 1 `CONDRC`, Bridge text line 1037, Theorem 6 `THEORRCAR`, Remark line 1053).
Two discrepancies in v1 of Theorem 6 are documented in `RandomCoeffARExamples.lean` and repaired
here: (1) omitting the i.i.d. random drift $\boldsymbol{\phi}_{0,r}$ from `(ii)–(v)` breaks
equivalence with `(i)` (`rcar_omitted_drift_counterexample`); (2) for general $p \ge 2$, the
perpetuity associated with $\mathbf{y}_t$ uses the right-multiplied product
$\tilde{\mathbf{C}}_{r-1,s} = \mathbf{\Phi}_{s+1} \cdots \mathbf{\Phi}_{r-1}$ rather than the
left-multiplied product $\mathbf{C}_{r-1,s} = \mathbf{\Phi}_{r-1} \cdots \mathbf{\Phi}_{s+1}$
(`rcar_left_vs_right_product_counterexample`), while for $p = 1$ they coincide
(`theorem_rcar_one_equiv`).
-/

public section

namespace Papers.arxiv_2110_06168

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix ProbabilityTheory ENNReal Topology

/-! ### 1. Condition 1 and Almost-Sure Bridge Theorem -/

section CondRCAndBridge

/-- Condition 1 (`CONDRC`, Section 7.2, line 1035): the principal determinant satisfies
$\xi(t, s) \to 0$ almost surely as $t \to \infty$. -/
def CondRC {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ)
    (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun t : ℤ ↦ principalDet p (fun m r ↦ φ m r ω) t s) atTop (𝓝 0)

/-- Definitional formula for `CondRC`. -/
theorem CondRC_def {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ)
    (μ : Measure Ω) :
    CondRC p φ s μ =
      (∀ᵐ ω ∂μ, Tendsto (fun t : ℤ ↦ principalDet p (fun m r ↦ φ m r ω) t s) atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem CondRC_iff {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (s : ℤ)
    (μ : Measure Ω) :
    CondRC p φ s μ ↔
      ∀ᵐ ω ∂μ, Tendsto (fun t : ℤ ↦ principalDet p (fun m r ↦ φ m r ω) t s) atTop (𝓝 0) := by
  rfl

private def coeffOfSeq {p : ℕ} (s : ℤ) (x : ℕ → Fin p → ℝ) (m : ℕ) (r : ℤ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ p ∧ s + 1 ≤ r then x (r - (s + 1)).toNat ⟨m - 1, by omega⟩ else 0

private lemma measurable_principalDet_coeffOfSeq {p : ℕ} (s : ℤ) (n : ℕ) :
    Measurable (fun x : ℕ → Fin p → ℝ ↦ principalDet p (coeffOfSeq s x) (s + n) s) := by
  have hdet : (fun x : ℕ → Fin p → ℝ ↦ principalDet p (coeffOfSeq s x) (s + n) s) =
      fun x ↦ (principalMatrix p (coeffOfSeq s x) (s + n) s).det := by
    ext x; exact principalDet_eq_det_of_le p _ (by omega)
  rw [hdet]
  have hmat : Measurable
      (fun x : ℕ → Fin p → ℝ ↦ principalMatrix p (coeffOfSeq s x) (s + n) s) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [principalMatrix_apply]
    split_ifs with h1 h2
    · exact measurable_const
    · dsimp only [coeffOfSeq]
      have hcond : 1 ≤ (i : ℕ) - (j : ℕ) + 1 ∧ (i : ℕ) - (j : ℕ) + 1 ≤ p ∧
          s + 1 ≤ s + 1 + ((i : ℕ) : ℤ) := ⟨by omega, h2.2, by omega⟩
      simp only [hcond]
      exact (measurable_pi_apply _).comp (measurable_pi_apply _)
    · exact measurable_const
  have hcont : Continuous (Matrix.det : Matrix (Fin (s + (n : ℤ) - s).toNat)
      (Fin (s + (n : ℤ) - s).toNat) ℝ → ℝ) := by
    let m := (s + (n : ℤ) - s).toNat
    change Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M.det)
    simp_rw [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ (continuous_finsetProd _ fun i _ ↦
      (continuous_apply i).comp (continuous_apply (σ i))).const_smul _
  exact hcont.measurable.comp hmat

private lemma measurableSet_tendsto_zero {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x : α | Tendsto (fun n ↦ f n x) atTop (𝓝 0)} := by
  have heq : {x : α | Tendsto (fun n ↦ f n x) atTop (𝓝 0)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x : α | |f n x| < ((m : ℝ) + 1)⁻¹} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop,
      Real.dist_eq, sub_zero]
    constructor
    · intro h m
      exact h ((m : ℝ) + 1)⁻¹ (by positivity)
    · intro h ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
      simpa [one_div] using hm
  rw [heq]
  exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp (hf n)) measurable_const

/-- **Bridge Theorem (Section 7.2, line 1037)**: if the forward AR($p$) coefficient vector process
$n \mapsto (\phi_{1, s+1+n}, \dots, \phi_{p, s+1+n})$ is shift-invariant in law, then Condition 1
(`CondRC`) implies $\|\mathbf{C}_{t,s}\| \to 0$ almost surely as $t \to \infty$. -/
theorem tendsto_spectralNorm_companionProd_zero_of_condRC {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {s : ℤ}
    (hshift : ∀ k : ℕ, IdentDistrib
      (fun ω (n : ℕ) (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + (n + k : ℕ)) ω)
      (fun ω (n : ℕ) (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω) μ μ)
    (hcond : CondRC p φ s μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℤ ↦ spectralNorm (companionProd p (fun m r ↦ φ m r ω) t s))
      atTop (𝓝 0) := by
  let S : Set (ℕ → Fin p → ℝ) :=
    {x | Tendsto (fun n : ℕ ↦ principalDet p (coeffOfSeq s x) (s + n) s) atTop (𝓝 0)}
  have hS_meas : MeasurableSet S :=
    measurableSet_tendsto_zero (fun n ↦ measurable_principalDet_coeffOfSeq s n)
  have hdet_eq : ∀ (k : ℕ) (ω : Ω) (n : ℕ),
      principalDet p
        (coeffOfSeq (p := p) s
          (fun (i : ℕ) (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + (i + k : ℕ)) ω))
        (s + n) s =
      principalDet p (fun m r ↦ φ m r ω) (s + k + n) (s + k) := by
    intro k ω n
    rw [show s + (k : ℤ) + (n : ℤ) = (s + (n : ℤ)) + (k : ℤ) by ring, ← principalDet_shift]
    refine principalDet_congr fun m hm r hr ↦ ?_
    obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    dsimp only [coeffOfSeq]
    have hcond' : 1 ≤ m ∧ m ≤ p ∧ s + 1 ≤ r := ⟨hm1, hmp, hr1⟩
    simp only [hcond']
    exact congrArg₂ (fun a b ↦ φ a b ω) (by omega) (by omega)
  have hbase : ∀ᵐ ω ∂μ, (fun (n : ℕ) (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω) ∈ S := by
    filter_upwards [CondRC_iff p φ s μ |>.mp hcond] with ω hω
    change Tendsto (fun n : ℕ ↦ principalDet p
      (coeffOfSeq (p := p) s (fun (i : ℕ) (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + i) ω))
      (s + n) s) atTop (𝓝 0)
    have h0 : (fun n : ℕ ↦ principalDet p
        (coeffOfSeq (p := p) s (fun (i : ℕ) (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + i) ω))
        (s + n) s) =
        fun n : ℕ ↦ principalDet p (fun m r ↦ φ m r ω) (s + n) s := by
      ext n; simpa using hdet_eq 0 ω n
    rw [h0]
    exact (tendsto_int_atTop_iff_nat_shift _ s).mp hω
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Tendsto (fun t : ℤ ↦ principalDet p (fun m r ↦ φ m r ω) t (s + k)) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    have hk_ae := (hshift k).symm.ae_mem_snd hS_meas hbase
    filter_upwards [hk_ae] with ω hω
    rw [tendsto_int_atTop_iff_nat_shift _ (s + k)]
    simpa only [S, Set.mem_ofPred_eq, hdet_eq k ω] using hω
  filter_upwards [hall] with ω hω
  refine tendsto_spectralNorm_zero_of_entrywise fun n m ↦ ?_
  have hsum : Tendsto (fun t : ℤ ↦ ∑ r ∈ Finset.Icc 1 (p + 1 - ((m : ℕ) + 1)),
      φ ((m : ℕ) + r) (s + r) ω *
        principalDet p (fun j u ↦ φ j u ω) (t - (n : ℕ)) (s + r)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ r ∈ Finset.Icc 1 (p + 1 - ((m : ℕ) + 1)),
        φ ((m : ℕ) + r) (s + r) ω * (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun r _ ↦ Tendsto.const_mul _ ?_
    exact (hω r).comp (tendsto_atTop_add_const_right atTop (-(n : ℤ)) tendsto_id)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (s + (n : ℕ))] with t ht
  rw [companionProd_apply_eq_fundamentalSol p _ (by omega) n m,
    fundamentalSol_of_lt p _ _ (by omega)]
  refine Finset.sum_congr rfl fun r _ ↦ by simp

/-- Specialization of `tendsto_spectralNorm_companionProd_zero_of_condRC` to i.i.d. forward
AR($p$) coefficient vectors. -/
theorem tendsto_spectralNorm_companionProd_zero_of_condRC_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {s : ℤ}
    (hmeas : ∀ n : ℕ, Measurable (fun ω (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
    (hindep : iIndepFun (fun (n : ℕ) ω (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω) μ)
    (hident : ∀ n : ℕ, IdentDistrib
      (fun ω (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)
      (fun ω (j : Fin p) ↦ φ ((j : ℕ) + 1) (s + 1) ω) μ μ)
    (hcond : CondRC p φ s μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℤ ↦ spectralNorm (companionProd p (fun m r ↦ φ m r ω) t s))
      atTop (𝓝 0) :=
  tendsto_spectralNorm_companionProd_zero_of_condRC
    (fun k ↦ identDistrib_of_iid_inj hmeas hindep
      (fun n ↦ by simpa [add_zero] using hident n)
      (fun _ _ h ↦ Nat.add_right_cancel h) Function.injective_id)
    hcond

end CondRCAndBridge

/-! ### 2. RC-AR($p$) State-Vector Recursion, Unrolling, and Product Bridges -/

section RCARRecursion

/-- Almost-sure state-space companion recursion (`COMPFORM`, Section 7.1–7.2): for all $t > s$,
$\mathbf{y}_t = \mathbf{\Phi}_t \mathbf{y}_{t-1} + (\phi_{0,t} + \varepsilon_t)\mathbf{e}_0$
almost surely under `μ`. -/
def SolvesRCARVec {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (φ₀ : ℤ → Ω → ℝ)
    (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (y : ℤ → Ω → Fin p → ℝ) (s : ℤ)
    (μ : Measure Ω) : Prop :=
  ∀ t : ℤ, s < t → ∀ᵐ ω ∂μ,
    y t ω = companionMatrix p (fun m r ↦ φ m r ω) t *ᵥ y (t - 1) ω +
      e0Vec p (φ₀ t ω + ε t ω)

/-- Definitional formula for `SolvesRCARVec`. -/
theorem SolvesRCARVec_def {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (φ₀ : ℤ → Ω → ℝ)
    (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (y : ℤ → Ω → Fin p → ℝ) (s : ℤ)
    (μ : Measure Ω) :
    SolvesRCARVec p φ₀ φ ε y s μ =
      (∀ t : ℤ, s < t → ∀ᵐ ω ∂μ,
        y t ω = companionMatrix p (fun m r ↦ φ m r ω) t *ᵥ y (t - 1) ω +
          e0Vec p (φ₀ t ω + ε t ω)) := by
  rfl

@[simp, grind =]
theorem SolvesRCARVec_iff {Ω : Type*} [MeasurableSpace Ω] (p : ℕ) (φ₀ : ℤ → Ω → ℝ)
    (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (y : ℤ → Ω → Fin p → ℝ) (s : ℤ)
    (μ : Measure Ω) :
    SolvesRCARVec p φ₀ φ ε y s μ ↔
      ∀ t : ℤ, s < t → ∀ᵐ ω ∂μ,
        y t ω = companionMatrix p (fun m r ↦ φ m r ω) t *ᵥ y (t - 1) ω +
          e0Vec p (φ₀ t ω + ε t ω) := by
  rfl

/-- Scalar STV-AR($p$) solutions (`STVAR`, Section 7.1) lift via `stateVec` to `SolvesRCARVec`. -/
theorem solvesRCARVec_stateVec {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ} {ε x : ℤ → Ω → ℝ} {s : ℤ} {μ : Measure Ω}
    (hx : ∀ t : ℤ, s < t → ∀ᵐ ω ∂μ,
      x t ω = φ₀ t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * x (t - m) ω) + ε t ω) :
    SolvesRCARVec p φ₀ φ ε (fun t ω ↦ stateVec p (fun r ↦ x r ω) t) s μ := by
  rw [SolvesRCARVec_iff]
  intro t ht
  filter_upwards [hx t ht] with ω hω
  exact stateVec_eq_companionMatrix_mulVec_add (y := fun r ↦ x r ω)
    (drift := fun r ↦ φ₀ r ω) (u := fun r ↦ ε r ω) hω

/-- Identification of `leftProd` of shifted companion matrices with `companionProd`. -/
theorem leftProd_companionMatrix_eq (p : ℕ) (φ : ℕ → ℤ → ℝ) (s : ℤ) (n : ℕ) :
    leftProd (fun k ↦ companionMatrix p φ (s + 1 + k)) n = companionProd p φ (s + n) s := by
  induction n with
  | zero => simp [leftProd_zero]
  | succ n ih =>
    have hlt : s < s + ((n + 1 : ℕ) : ℤ) := by omega
    have hsub : s + ((n + 1 : ℕ) : ℤ) - 1 = s + (n : ℤ) := by push_cast; ring
    have hidx : s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [leftProd_succ, ih, hidx, companionProd_succ p φ hlt, hsub]

/-- Identification of `rightProd` of shifted companion matrices with `revCompanionProd`. -/
theorem rightProd_companionMatrix_eq (p : ℕ) (φ : ℕ → ℤ → ℝ) (s : ℤ) (n : ℕ) :
    rightProd (fun k ↦ companionMatrix p φ (s + 1 + k)) n = revCompanionProd p φ (s + n) s := by
  induction n with
  | zero => simp [rightProd_zero]
  | succ n ih =>
    have hlt : s < s + ((n + 1 : ℕ) : ℤ) := by omega
    have hsub : s + ((n + 1 : ℕ) : ℤ) - 1 = s + (n : ℤ) := by push_cast; ring
    have hidx : s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [rightProd_succ, ih, hidx, revCompanionProd_succ p φ hlt, hsub]

/-- Almost-sure unrolled forward companion representation (`GSCOMPFORM`) for `SolvesRCARVec`. -/
theorem solvesRCARVec_unroll {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ} {ε : ℤ → Ω → ℝ}
    {y : ℤ → Ω → Fin p → ℝ} {s : ℤ} {μ : Measure Ω}
    (hsol : SolvesRCARVec p φ₀ φ ε y s μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, y (s + n) ω =
      companionProd p (fun m r ↦ φ m r ω) (s + n) s *ᵥ y s ω +
        fwdSum (fun k ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + k))
          (fun k ↦ e0Vec p (φ₀ (s + 1 + k) ω + ε (s + 1 + k) ω)) n := by
  induction n with
  | zero =>
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp [fwdSum_zero]
  | succ n ih =>
    have hlt : s < s + ((n + 1 : ℕ) : ℤ) := by omega
    filter_upwards [ih, (SolvesRCARVec_iff p φ₀ φ ε y s μ).mp hsol (s + (n + 1 : ℕ)) hlt] with
      ω hω hstep
    have hsub : s + ((n + 1 : ℕ) : ℤ) - 1 = s + (n : ℤ) := by push_cast; ring
    have hidx : s + 1 + (n : ℤ) = s + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hstep, hsub, hω, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← hsub, ← companionProd_succ p _ hlt, fwdSum_succ, hidx, add_assoc]

private lemma iIndepFun_bool_of_indepFun {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f₀ f₁ : Ω → γ}
    (h : IndepFun f₀ f₁ μ) :
    iIndepFun (fun b : Bool ↦ if b then f₁ else f₀) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · have hS : S = {false, true} := by
      ext b; cases b <;> simp [hf, ht]
    subst hS
    rw [Finset.prod_pair Bool.false_ne_true]
    have hinter : (⋂ i ∈ ({false, true} : Finset Bool),
        (if i then f₁ else f₀) ⁻¹' sets i) =
        f₀ ⁻¹' sets false ∩ f₁ ⁻¹' sets true := by
      ext ω; simp
    rw [hinter]
    simpa using h.measure_inter_preimage_eq_mul _ _
      (hsets false (by simp)) (hsets true (by simp))
  · have hS : S = {false} := by
      ext b; cases b <;> simp [hf, ht]
    subst hS; simp
  · have hS : S = {true} := by
      ext b; cases b <;> simp [hf, ht]
    subst hS; simp
  · have hS : S = ∅ := by
      ext b; cases b <;> simp [hf, ht]
    subst hS; simp

private lemma iid_joint_of_indep_iid {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Ω → α} {E : ℕ → Ω → β}
    (hA_meas : ∀ n, Measurable (A n)) (hE_meas : ∀ n, Measurable (E n))
    (hA_indep : iIndepFun A μ) (hE_indep : iIndepFun E μ)
    (hA_ident : ∀ n, IdentDistrib (A n) (A 0) μ μ)
    (hE_ident : ∀ n, IdentDistrib (E n) (E 0) μ μ)
    (hAE_indep : IndepFun (fun ω n ↦ A n ω) (fun ω n ↦ E n ω) μ) :
    iIndepFun (fun n ω ↦ (A n ω, E n ω)) μ ∧
      ∀ n, IdentDistrib (fun ω ↦ (A n ω, E n ω)) (fun ω ↦ (A 0 ω, E 0 ω)) μ μ := by
  have hAE_n : ∀ n, IndepFun (A n) (E n) μ := fun n ↦
    hAE_indep.comp (measurable_pi_apply n) (measurable_pi_apply n)
  have hident : ∀ n, IdentDistrib (fun ω ↦ (A n ω, E n ω)) (fun ω ↦ (A 0 ω, E 0 ω)) μ μ := by
    intro n
    refine ⟨((hA_meas n).prodMk (hE_meas n)).aemeasurable,
      ((hA_meas 0).prodMk (hE_meas 0)).aemeasurable, ?_⟩
    rw [(hAE_n n).map_prod_eq_prod_map_map (hA_meas n).aemeasurable (hE_meas n).aemeasurable,
      (hAE_n 0).map_prod_eq_prod_map_map (hA_meas 0).aemeasurable (hE_meas 0).aemeasurable,
      (hA_ident n).map_eq, (hE_ident n).map_eq]
  refine ⟨?_, hident⟩
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  let a₀ : α := A 0 ω₀
  let b₀ : β := E 0 ω₀
  let X : Bool → ℕ → Ω → α × β := fun b n ω ↦ if b then (a₀, E n ω) else (A n ω, b₀)
  have hX_meas : ∀ b n, Measurable (X b n) := fun b n ↦ by
    cases b
    · exact (hA_meas n).prodMk measurable_const
    · exact measurable_const.prodMk (hE_meas n)
  have hX_row : ∀ b, iIndepFun (X b) μ := fun b ↦ by
    cases b
    · exact hA_indep.comp (fun _ a ↦ (a, b₀)) (fun _ ↦ measurable_id.prodMk measurable_const)
    · exact hE_indep.comp (fun _ e ↦ (a₀, e)) (fun _ ↦ measurable_const.prodMk measurable_id)
  have hX_bool : iIndepFun (fun b ω n ↦ X b n ω) μ := by
    have hind : IndepFun (fun ω n ↦ X false n ω) (fun ω n ↦ X true n ω) μ := by
      have h1 : (fun ω n ↦ X false n ω) =
          (fun (f : ℕ → α) n ↦ (f n, b₀)) ∘ (fun ω n ↦ A n ω) := rfl
      have h2 : (fun ω n ↦ X true n ω) =
          (fun (g : ℕ → β) n ↦ (a₀, g n)) ∘ (fun ω n ↦ E n ω) := rfl
      rw [h1, h2]
      exact hAE_indep.comp
        (Measurable.of_eval fun n ↦ (measurable_pi_apply n).prodMk measurable_const)
        (Measurable.of_eval fun n ↦ measurable_const.prodMk (measurable_pi_apply n))
    have heq : (fun b ω n ↦ X b n ω) =
        fun b : Bool ↦ if b then (fun ω n ↦ X true n ω) else (fun ω n ↦ X false n ω) := by
      funext b; cases b <;> rfl
    rw [heq]
    exact iIndepFun_bool_of_indepFun hind
  have hunc : iIndepFun (fun (p : Bool × ℕ) ω ↦ X p.1 p.2 ω) μ :=
    iIndepFun_uncurry' (𝓧 := fun _ _ ↦ α × β) hX_meas hX_bool hX_row
  have hswap : iIndepFun (fun (q : Sigma fun _ : ℕ ↦ Bool) ω ↦ X q.2 q.1 ω) μ :=
    iIndepFun.precomp
      (g := fun q : Sigma fun _ : ℕ ↦ Bool ↦ (q.2, q.1))
      (fun q₁ q₂ h ↦ by cases q₁; cases q₂; cases h; rfl) hunc
  have hcur : iIndepFun (fun (n : ℕ) ω (b : Bool) ↦ X b n ω) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun n ↦ Measurable.of_eval fun b ↦ hX_meas b n)]
    have hcomp : (fun ω (n : ℕ) (b : Bool) ↦ X b n ω) =
        (MeasurableEquiv.piCurry (fun (_ : ℕ) (_ : Bool) ↦ α × β)) ∘
          (fun ω (q : Sigma fun _ : ℕ ↦ Bool) ↦ X q.snd q.fst ω) := rfl
    have hswap_meas : Measurable (fun ω (q : Sigma fun _ : ℕ ↦ Bool) ↦ X q.snd q.fst ω) :=
      Measurable.of_eval fun q ↦ hX_meas q.snd q.fst
    have hswap_map : Measure.map (fun ω (q : Sigma fun _ : ℕ ↦ Bool) ↦ X q.snd q.fst ω) μ =
        Measure.infinitePi (fun q : Sigma fun _ : ℕ ↦ Bool ↦
          (fun n b ↦ Measure.map (X b n) μ) q.fst q.snd) :=
      (iIndepFun_iff_map_fun_eq_infinitePi_map
        (X := fun (q : Sigma fun _ : ℕ ↦ Bool) ↦ X q.snd q.fst)
        (fun q ↦ hX_meas q.snd q.fst)).mp hswap
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hswap_meas, hswap_map,
      Measure.infinitePi_map_piCurry (fun n b ↦ Measure.map (X b n) μ)]
    congr 1; funext n
    have hi_n : iIndepFun (fun b : Bool ↦ X b n) μ :=
      iIndepFun.precomp
        (g := fun b : Bool ↦ (⟨n, b⟩ : Sigma fun _ : ℕ ↦ Bool))
        (fun b₁ b₂ h ↦ by cases h; rfl) hswap
    exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (fun b ↦ hX_meas b n)).mp hi_n).symm
  have hproj := hcur.comp (fun (_ : ℕ) (g : Bool → α × β) ↦ ((g false).1, (g true).2))
    (fun _ ↦ (measurable_fst.comp (measurable_pi_apply false)).prodMk
      (measurable_snd.comp (measurable_pi_apply true)))
  simpa [Function.comp_def, X] using hproj

end RCARRecursion

/-! ### 3. Tightness, First-Passage Stopping Time, and Theorem 6 (`THEORRCAR`) -/

section Theorem6

private noncomputable def radialCutoff {p : ℕ} (R : ℝ) :
    BoundedContinuousFunction (Fin p → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (min 1 (euclideanVecNorm x - R)),
      continuous_const.max
        (continuous_const.min (continuous_euclideanVecNorm.sub continuous_const))⟩
    1
    (fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ max 0 (min 1 (euclideanVecNorm x - R)) := le_max_left _ _
      have hx1 : max 0 (min 1 (euclideanVecNorm x - R)) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max 0 (min 1 (euclideanVecNorm y - R)) := le_max_left _ _
      have hy1 : max 0 (min 1 (euclideanVecNorm y - R)) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩)

private lemma radialCutoff_apply {p : ℕ} (R : ℝ) (x : Fin p → ℝ) :
    radialCutoff R x = max 0 (min 1 (euclideanVecNorm x - R)) :=
  rfl

private lemma tendsto_integral_radialCutoff {p : ℕ} (μ : Measure (Fin p → ℝ))
    [IsProbabilityMeasure μ] :
    Tendsto (fun m : ℕ ↦ ∫ x, radialCutoff m x ∂μ) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∫ _x : Fin p → ℝ, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun m ↦ (radialCutoff m).continuous.aestronglyMeasurable) (integrable_const 1)
    (fun m ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, radialCutoff_apply, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · obtain ⟨N, hN⟩ := exists_nat_gt (euclideanVecNorm x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    rw [radialCutoff_apply]
    exact (max_eq_left (le_trans (min_le_right _ _) (by linarith))).symm

private lemma measure_tail_le_of_radialCutoff_lt {p : ℕ} (μ : Measure (Fin p → ℝ))
    [IsProbabilityMeasure μ] {m : ℕ} {ε : ℝ}
    (hlt : ∫ x, radialCutoff m x ∂μ < ε) :
    μ {x | (m : ℝ) + 1 < euclideanVecNorm x} ≤ ENNReal.ofReal ε := by
  let S : Set (Fin p → ℝ) := {x | (m : ℝ) + 1 < euclideanVecNorm x}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const measurable_euclideanVecNorm
  have hind_le : ∀ x : Fin p → ℝ, S.indicator (fun _ ↦ (1 : ℝ)) x ≤ radialCutoff m x := fun x ↦ by
    by_cases hx : (m : ℝ) + 1 < euclideanVecNorm x
    · have h1 : min 1 (euclideanVecNorm x - (m : ℝ)) = 1 := min_eq_left (by linarith)
      simp [S, Set.indicator, hx, radialCutoff_apply, h1]
    · simp only [S, Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte, radialCutoff_apply]
      exact le_max_left _ _
  have hmeas_le : (μ S).toReal ≤ ∫ x, radialCutoff m x ∂μ := by
    rw [← show ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = (μ S).toReal by
      rw [integral_indicator_const (1 : ℝ) hS_meas, Measure.real_def, smul_eq_mul, mul_one]]
    exact integral_mono ((integrable_const 1).indicator hS_meas)
      ((radialCutoff m).integrable μ) hind_le
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
  exact ENNReal.ofReal_le_ofReal (hmeas_le.trans hlt.le)

private lemma single_measure_tail_lt {p : ℕ} (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, μ {x | (M : ℝ) + 1 < euclideanVecNorm x} ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_integral_radialCutoff μ) ε hε
  refine ⟨M, measure_tail_le_of_radialCutoff_lt μ ?_⟩
  have hnn : 0 ≤ ∫ x, radialCutoff M x ∂μ :=
    integral_nonneg fun x ↦ by rw [radialCutoff_apply]; exact le_max_left _ _
  have h := hM M le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h

private lemma tight_tail_of_tendsto_probabilityMeasure {p : ℕ}
    {νs : ℕ → ProbabilityMeasure (Fin p → ℝ)} {ν : ProbabilityMeasure (Fin p → ℝ)}
    (hlim : Tendsto νs atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (νs n : Measure (Fin p → ℝ)) {x | K < euclideanVecNorm x} ≤ ENNReal.ofReal ε := by
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_radialCutoff (ν : Measure (Fin p → ℝ))) (ε / 2) (half_pos hε)
  have hm₀_lt : ∫ x, radialCutoff m₀ x ∂(ν : Measure (Fin p → ℝ)) < ε / 2 := by
    have hnn : 0 ≤ ∫ x, radialCutoff m₀ x ∂(ν : Measure (Fin p → ℝ)) :=
      integral_nonneg fun x ↦ by rw [radialCutoff_apply]; exact le_max_left _ _
    have h := hm₀ m₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
  have hport := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) (radialCutoff m₀)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hport (ε / 2) (half_pos hε)
  choose M hM using fun n : ℕ ↦ single_measure_tail_lt (νs n : Measure (Fin p → ℝ)) hε
  let K : ℝ := ((m₀ : ℝ) + 1) + ∑ j ∈ Finset.range N₀, ((M j : ℝ) + 1)
  have hK_pos : 0 < K := by
    have : 0 ≤ ∑ j ∈ Finset.range N₀, ((M j : ℝ) + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have hK_ge : (m₀ : ℝ) + 1 ≤ K :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
    refine (measure_mono fun x hx ↦ lt_of_le_of_lt hK_ge hx).trans
      (measure_tail_le_of_radialCutoff_lt (νs n : Measure (Fin p → ℝ)) ?_)
    have hd := hN₀ n hn
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (not_le.mp hn)
    have hK_ge : (M n : ℝ) + 1 ≤ K := by
      have hle := Finset.single_le_sum (f := fun j : ℕ ↦ (M j : ℝ) + 1)
        (fun _ _ ↦ by positivity) hmem
      linarith [show (0 : ℝ) ≤ (m₀ : ℝ) + 1 by positivity]
    exact (measure_mono fun x hx ↦ lt_of_le_of_lt hK_ge hx).trans (hM n)

private def perpHitAt {p : ℕ} (B : ℕ) (C : ℝ)
    (P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) (k : ℕ) : Prop :=
  2 * C < euclideanVecNorm (perpSum (fun i ↦ (P i).1) (fun i ↦ (P i).2) k) ∧
    ∀ j ≤ k, spectralNorm (rightProd (fun i ↦ (P i).1) j) ≤ (B : ℝ) + 1

private def perpFirstHit {p : ℕ} (B : ℕ) (C : ℝ)
    (P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) (k : ℕ) : Prop :=
  perpHitAt B C P k ∧ ∀ i < k, ¬ perpHitAt B C P i

private lemma perpHitAt_trunc_iff {p : ℕ} (B : ℕ) (C : ℝ)
    (P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) {n j : ℕ} (hj : j ≤ n) :
    perpHitAt B C (truncPath n fun r : Set.Iio n ↦ P r.1) j ↔ perpHitAt B C P j := by
  have hp_eq : perpSum (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ P r.1) i).1)
      (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ P r.1) i).2) j =
      perpSum (fun i ↦ (P i).1) (fun i ↦ (P i).2) j := by
    simpa using perpSum_truncPath_eq (M := fun i ↦ (P i).1) (Q := fun i ↦ (P i).2) hj
  have hr_eq : ∀ m ≤ j, rightProd (fun i ↦ (truncPath n (fun r : Set.Iio n ↦ P r.1) i).1) m =
      rightProd (fun i ↦ (P i).1) m := by
    intro m hm
    have hmn : m ≤ n := le_trans hm hj
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [rightProd_succ, rightProd_succ, ih (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmn)]
      simp [truncPath, show m < n by omega]
  simp only [perpHitAt, hp_eq]
  exact and_congr Iff.rfl (forall_congr' fun m ↦
    imp_congr_right fun hm ↦ by rw [hr_eq m hm])

private lemma perpFirstHit_trunc_iff {p : ℕ} (B : ℕ) (C : ℝ)
    (P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) (k : ℕ) :
    perpFirstHit B C (truncPath k fun r : Set.Iio k ↦ P r.1) k ↔ perpFirstHit B C P k :=
  and_congr (perpHitAt_trunc_iff B C P le_rfl)
    (forall_congr' fun _i ↦ imp_congr_right fun hi ↦
      not_congr (perpHitAt_trunc_iff B C P (le_of_lt hi)))

private lemma measurableSet_perpHitAt {p : ℕ} (B : ℕ) (C : ℝ) (k : ℕ) :
    MeasurableSet {P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) | perpHitAt B C P k} := by
  have hm_perp : Measurable (fun P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      euclideanVecNorm (perpSum (fun i ↦ (P i).1) (fun i ↦ (P i).2) k)) :=
    measurable_euclideanVecNorm.comp
      (measurable_perpSum (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
        (fun i ↦ measurable_snd.comp (measurable_pi_apply i)) k)
  have hm_rp : ∀ j : ℕ, Measurable (fun P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦
      spectralNorm (rightProd (fun i ↦ (P i).1) j)) := fun j ↦
    measurable_spectralNorm.comp
      (measurable_rightProd (fun i ↦ measurable_fst.comp (measurable_pi_apply i)) j)
  have heq : {P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) | perpHitAt B C P k} =
      {P | 2 * C < euclideanVecNorm (perpSum (fun i ↦ (P i).1) (fun i ↦ (P i).2) k)} ∩
        ⋂ j : Fin (k + 1),
          {P | spectralNorm (rightProd (fun i ↦ (P i).1) (j : ℕ)) ≤ (B : ℝ) + 1} := by
    ext P
    simp only [Set.mem_ofPred_eq, perpHitAt, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr Iff.rfl ⟨fun h j ↦ h j (Nat.le_of_lt_succ j.isLt),
      fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩⟩
  rw [heq]
  exact (measurableSet_lt measurable_const hm_perp).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hm_rp j) measurable_const)

private lemma measurableSet_perpFirstHit {p : ℕ} (B : ℕ) (C : ℝ) (k : ℕ) :
    MeasurableSet {P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) | perpFirstHit B C P k} := by
  have heq : {P : ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) | perpFirstHit B C P k} =
      {P | perpHitAt B C P k} ∩ ⋂ i : Fin k, {P | ¬ perpHitAt B C P i} := by
    ext P; simp [perpFirstHit, Fin.forall_iff]
  rw [heq]
  exact (measurableSet_perpHitAt B C k).inter
    (MeasurableSet.iInter fun i ↦ (measurableSet_perpHitAt B C i).compl)

private lemma ae_bddAbove_of_perpSum_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    {Q : ℕ → Ω → Fin p → ℝ}
    (hM : ∀ n, Measurable (M n)) (hQ : ∀ n, Measurable (Q n))
    (hindep : iIndepFun (fun n ω ↦ (M n ω, Q n ω)) μ)
    (hident : ∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hrstab : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ spectralNorm (rightProd (fun i ↦ M i ω) n))
      atTop (𝓝 0))
    (hconv : ∃ ν : ProbabilityMeasure (Fin p → ℝ),
      Tendsto (fun n : ℕ ↦
        (μ.map (fun ω ↦ perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n)).toProbabilityMeasure)
        atTop (𝓝 ν)) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n : ℕ ↦
      euclideanVecNorm (rightProd (fun i ↦ M i ω) n *ᵥ Q n ω)) := by
  obtain ⟨ν, hν⟩ := hconv
  let Z : ℕ → Ω → Fin p → ℝ := fun n ω ↦ perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ measurable_perpSum hM hQ n
  have hmap_tail : ∀ (n : ℕ) (R : ℝ),
      ((μ.map (Z n)).toProbabilityMeasure : Measure (Fin p → ℝ)) {x | R < euclideanVecNorm x} =
        μ {ω | R < euclideanVecNorm (Z n ω)} := fun n R ↦
    Measure.map_apply (hZ_meas n) (measurableSet_lt measurable_const measurable_euclideanVecNorm)
  obtain ⟨K₀, hK₀_pos, hK₀_tail⟩ :=
    tight_tail_of_tendsto_probabilityMeasure hν (ε := 1 / 2) (by norm_num)
  have hK₀_le : ∀ m : ℕ, (2 : ℝ≥0∞)⁻¹ ≤ μ {ω | euclideanVecNorm (Z m ω) ≤ K₀} := by
    intro m
    have hcompl : {ω | euclideanVecNorm (Z m ω) ≤ K₀}ᶜ = {ω | K₀ < euclideanVecNorm (Z m ω)} := by
      ext ω; simp
    have htail : μ {ω | K₀ < euclideanVecNorm (Z m ω)} ≤ (2 : ℝ≥0∞)⁻¹ := by
      have h1 := hK₀_tail m
      rw [hmap_tail] at h1
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rwa [hhalf] at h1
    have huniv : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤
        μ {ω | euclideanVecNorm (Z m ω) ≤ K₀} + (2 : ℝ≥0∞)⁻¹ := by
      calc (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹
        _ = 1 := ENNReal.inv_two_add_inv_two
        _ = μ Set.univ := (measure_univ (μ := μ)).symm
        _ = μ ({ω | euclideanVecNorm (Z m ω) ≤ K₀} ∪ {ω | euclideanVecNorm (Z m ω) ≤ K₀}ᶜ) := by
            rw [Set.union_compl_self]
        _ ≤ μ {ω | euclideanVecNorm (Z m ω) ≤ K₀} +
              μ {ω | euclideanVecNorm (Z m ω) ≤ K₀}ᶜ := measure_union_le _ _
        _ ≤ μ {ω | euclideanVecNorm (Z m ω) ≤ K₀} + (2 : ℝ≥0∞)⁻¹ := by
            rw [hcompl]; exact add_le_add_right htail _
    exact (ENNReal.add_le_add_iff_right (ENNReal.inv_ne_top.mpr two_ne_zero)).mp huniv
  let G : ℕ → Set Ω := fun B ↦
    {ω | ∀ j : ℕ, spectralNorm (rightProd (fun i ↦ M i ω) j) ≤ (B : ℝ) + 1}
  have hGB_null : ∀ B : ℕ,
      μ (G B ∩ {ω | ¬ BddAbove (Set.range fun n : ℕ ↦ euclideanVecNorm (Z n ω))}) = 0 := by
    intro B
    refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    rw [zero_add]
    by_cases htop : δ = ⊤
    · subst htop; exact le_top
    · have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      obtain ⟨C₁, _, hC₁_tail⟩ :=
        tight_tail_of_tendsto_probabilityMeasure hν (hε := half_pos hδ_pos)
      let C : ℝ := max C₁ (((B : ℝ) + 1) * K₀)
      have hC_ge_BK : ((B : ℝ) + 1) * K₀ ≤ C := le_max_right _ _
      have hC_ge_C₁ : C₁ ≤ C := le_max_left _ _
      let S : ℕ → Set Ω := fun N ↦ G B ∩ {ω | ∃ k ≤ N, 2 * C < euclideanVecNorm (Z k ω)}
      have hS_mono : Monotone S := fun N₁ N₂ hle ω ⟨hG, k, hk, hgt⟩ ↦
        ⟨hG, k, le_trans hk hle, hgt⟩
      have hS_bound : ∀ N : ℕ, μ (S N) ≤ δ := by
        intro N
        let E : ℕ → Set Ω := fun k ↦ {ω | perpFirstHit B C (fun i ↦ (M i ω, Q i ω)) k}
        let F : ℕ → Set Ω := fun k ↦
          {ω | euclideanVecNorm
            (perpSum (fun j ↦ M (k + j) ω) (fun j ↦ Q (k + j) ω) (N - k)) ≤ K₀}
        have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
          (measurableSet_perpFirstHit B C k).preimage
            (Measurable.of_eval fun i ↦ (hM i).prodMk (hQ i))
        have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦
          measurableSet_le (measurable_euclideanVecNorm.comp
            (measurable_perpSum (fun j ↦ hM (k + j)) (fun j ↦ hQ (k + j)) (N - k)))
            measurable_const
        have hEF_indep : ∀ k, μ (E k ∩ F k) = μ (E k) * μ (F k) := by
          intro k
          have hdisj : Disjoint (Set.Iio k) (Set.Ici k) := by
            rw [Set.disjoint_left]; intro x hx1 hx2
            simp only [Set.mem_Iio, Set.mem_Ici] at hx1 hx2; omega
          have hi := hindep.indepFun_set (Set.Iio k) (Set.Ici k) hdisj
            (fun i ↦ (hM i).prodMk (hQ i))
          have hE_pre : E k = (fun ω (r : Set.Iio k) ↦ (M r.1 ω, Q r.1 ω)) ⁻¹'
              (truncPath k ⁻¹' {P | perpFirstHit B C P k}) := by
            ext ω; exact (perpFirstHit_trunc_iff B C (fun i ↦ (M i ω, Q i ω)) k).symm
          let tailSet : Set (ℕ → Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ)) :=
            {P | euclideanVecNorm (perpSum (fun j ↦ (P j).1) (fun j ↦ (P j).2) (N - k)) ≤ K₀}
          have htail_meas : MeasurableSet tailSet :=
            measurableSet_le (measurable_euclideanVecNorm.comp
              (measurable_perpSum (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
                (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) (N - k)))
              measurable_const
          have hF_pre : F k = (fun ω (r : Set.Ici k) ↦ (M r.1 ω, Q r.1 ω)) ⁻¹'
              (shiftPath k ⁻¹' tailSet) := rfl
          rw [hE_pre, hF_pre, hi.measure_inter_preimage_eq_mul _ _
            ((measurableSet_perpFirstHit B C k).preimage (measurable_truncPath k))
            (htail_meas.preimage (measurable_shiftPath k))]
        have hF_ge : ∀ k, (2 : ℝ≥0∞)⁻¹ ≤ μ (F k) := by
          intro k
          have hid := identDistrib_perpSum_shift hM hQ hindep hident k (N - k)
          have hmset : MeasurableSet {x : Fin p → ℝ | euclideanVecNorm x ≤ K₀} :=
            measurableSet_le measurable_euclideanVecNorm measurable_const
          have heq : μ (F k) = μ {ω | euclideanVecNorm (Z (N - k) ω) ≤ K₀} :=
            hid.measure_mem_eq hmset
          rw [heq]; exact hK₀_le (N - k)
        have hE_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (E k₁) (E k₂) := by
          intro k₁ k₂ hne
          rw [Set.disjoint_left]
          intro ω h₁ h₂
          rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
          · exact h₂.2 k₁ hlt h₁.1
          · exact hne rfl
          · exact h₁.2 k₂ hgt h₂.1
        have hEF_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 1))) (fun k ↦ E k ∩ F k) :=
          fun k₁ _ k₂ _ hne ↦ (hE_disj k₁ k₂ hne).mono Set.inter_subset_left Set.inter_subset_left
        have hEF_sub : (⋃ k ∈ Finset.range (N + 1), (E k ∩ F k)) ⊆
            {ω | C < euclideanVecNorm (Z N ω)} := by
          intro ω hω
          simp only [Set.mem_iUnion, Finset.mem_range] at hω
          obtain ⟨k, hk_lt, ⟨⟨⟨hZ_gt, hR_le⟩, _⟩, hF_ω⟩⟩ := hω
          have hk_le : k ≤ N := Nat.le_of_lt_succ hk_lt
          have hdiff : Z N ω - Z k ω =
              rightProd (fun i ↦ M i ω) k *ᵥ
                perpSum (fun j ↦ M (k + j) ω) (fun j ↦ Q (k + j) ω) (N - k) := by
            have := perpSum_add_sub (fun i ↦ M i ω) (fun i ↦ Q i ω) k (N - k)
            rwa [Nat.add_sub_cancel' hk_le] at this
          have hdiff_le : euclideanVecNorm (Z N ω - Z k ω) ≤ C := by
            rw [hdiff]
            calc euclideanVecNorm (rightProd (fun i ↦ M i ω) k *ᵥ
                    perpSum (fun j ↦ M (k + j) ω) (fun j ↦ Q (k + j) ω) (N - k))
              _ ≤ spectralNorm (rightProd (fun i ↦ M i ω) k) *
                    euclideanVecNorm
                      (perpSum (fun j ↦ M (k + j) ω) (fun j ↦ Q (k + j) ω) (N - k)) :=
                  euclideanVecNorm_mulVec_le _ _
              _ ≤ ((B : ℝ) + 1) * K₀ :=
                  mul_le_mul (hR_le k le_rfl) hF_ω (euclideanVecNorm_nonneg _) (by positivity)
              _ ≤ C := hC_ge_BK
          have htri : euclideanVecNorm (Z k ω) ≤
              euclideanVecNorm (Z N ω) + euclideanVecNorm (Z N ω - Z k ω) := by
            have h1 : Z k ω = Z N ω - (Z N ω - Z k ω) := by abel
            conv_lhs => rw [h1]
            exact euclideanVecNorm_sub_le _ _
          change C < euclideanVecNorm (Z N ω)
          linarith
        have hSN_sub : S N ⊆ ⋃ k ∈ Finset.range (N + 1), E k := by
          intro ω ⟨hG, k, hk_le, hgt⟩
          have hex : ∃ m : ℕ, perpHitAt B C (fun i ↦ (M i ω, Q i ω)) m :=
            ⟨k, hgt, fun j _ ↦ hG j⟩
          classical
          let k₀ := Nat.find hex
          have hk₀_spec := Nat.find_spec hex
          have hk₀_le : k₀ ≤ N := le_trans (Nat.find_min' hex ⟨hgt, fun j _ ↦ hG j⟩) hk_le
          refine Set.mem_iUnion₂.mpr ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le), ?_⟩
          exact ⟨hk₀_spec, fun i hi ↦ Nat.find_min hex hi⟩
        have hsum_le : (2 : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range (N + 1), μ (E k)) ≤
            μ {ω | C < euclideanVecNorm (Z N ω)} := by
          calc (2 : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range (N + 1), μ (E k))
            _ = ∑ k ∈ Finset.range (N + 1), μ (E k) * (2 : ℝ≥0∞)⁻¹ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
            _ ≤ ∑ k ∈ Finset.range (N + 1), μ (E k ∩ F k) :=
                Finset.sum_le_sum fun k _ ↦ by rw [hEF_indep k]; gcongr; exact hF_ge k
            _ = μ (⋃ k ∈ Finset.range (N + 1), (E k ∩ F k)) :=
                (measure_biUnion_finset hEF_disj fun k _ ↦ (hE_meas k).inter (hF_meas k)).symm
            _ ≤ μ {ω | C < euclideanVecNorm (Z N ω)} := measure_mono hEF_sub
        have hZN_tail : μ {ω | C < euclideanVecNorm (Z N ω)} ≤ ENNReal.ofReal (δ.toReal / 2) := by
          refine (measure_mono (s := {ω | C < euclideanVecNorm (Z N ω)})
            (t := {ω | C₁ < euclideanVecNorm (Z N ω)})
            fun ω hω ↦ lt_of_le_of_lt hC_ge_C₁ hω).trans ?_
          have h1 := hC₁_tail N
          rwa [hmap_tail] at h1
        calc μ (S N)
          _ ≤ μ (⋃ k ∈ Finset.range (N + 1), E k) := measure_mono hSN_sub
          _ ≤ ∑ k ∈ Finset.range (N + 1), μ (E k) := measure_biUnion_finset_le _ _
          _ = 2 * ((2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (N + 1), μ (E k)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]
          _ ≤ 2 * ENNReal.ofReal (δ.toReal / 2) := by gcongr; exact hsum_le.trans hZN_tail
          _ = δ := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
              ring_nf
              exact ENNReal.ofReal_toReal htop
      have hcov : G B ∩ {ω | ¬ BddAbove (Set.range fun n : ℕ ↦ euclideanVecNorm (Z n ω))} ⊆
          ⋃ N : ℕ, S N := by
        intro ω ⟨hG, hnot⟩
        have hnot_ub : ¬ (2 * C) ∈ upperBounds (Set.range fun n : ℕ ↦ euclideanVecNorm (Z n ω)) :=
          fun hub ↦ hnot ⟨2 * C, hub⟩
        simp only [upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
          Set.mem_ofPred_eq] at hnot_ub
        push Not at hnot_ub
        obtain ⟨k, hk⟩ := hnot_ub
        exact Set.mem_iUnion.mpr ⟨k, hG, k, le_rfl, hk⟩
      calc μ (G B ∩ {ω | ¬ BddAbove (Set.range fun n : ℕ ↦ euclideanVecNorm (Z n ω))})
        _ ≤ μ (⋃ N : ℕ, S N) := measure_mono hcov
        _ = ⨆ N : ℕ, μ (S N) := hS_mono.measure_iUnion
        _ ≤ δ := iSup_le hS_bound
  have hZ_bdd : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n : ℕ ↦ euclideanVecNorm (Z n ω)) := by
    rw [ae_iff]
    let H : Set Ω := {ω | ¬ BddAbove (Set.range fun n : ℕ ↦ euclideanVecNorm (Z n ω))}
    let S₀ : Set Ω :=
      {ω | Tendsto (fun n : ℕ ↦ spectralNorm (rightProd (fun i ↦ M i ω) n)) atTop (𝓝 0)}
    have hsub : H ⊆ S₀ᶜ ∪ ⋃ B : ℕ, (G B ∩ H) := by
      intro ω hω
      by_cases hs : ω ∈ S₀
      · obtain ⟨b, hb⟩ := hs.bddAbove_range
        obtain ⟨B, hBb⟩ := exists_nat_ge b
        refine Or.inr (Set.mem_iUnion.mpr ⟨B, ?_, hω⟩)
        intro j
        exact le_trans (hb ⟨j, rfl⟩) (le_trans hBb (by linarith))
      · exact Or.inl hs
    have hS₀c : μ S₀ᶜ = 0 := ae_iff.mp hrstab
    refine nonpos_iff_eq_zero.mp ?_
    calc μ H
      _ ≤ μ (S₀ᶜ ∪ ⋃ B : ℕ, (G B ∩ H)) := measure_mono hsub
      _ ≤ μ S₀ᶜ + μ (⋃ B : ℕ, (G B ∩ H)) := measure_union_le _ _
      _ = 0 + 0 := by rw [hS₀c, measure_iUnion_null hGB_null]
      _ = 0 := zero_add 0
  filter_upwards [hZ_bdd] with ω ⟨A, hA⟩
  refine ⟨2 * A, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have hstep : rightProd (fun i ↦ M i ω) n *ᵥ Q n ω = Z (n + 1) ω - Z n ω := by
    simp [Z, perpSum_def, Finset.sum_range_succ]
  rw [hstep]
  calc euclideanVecNorm (Z (n + 1) ω - Z n ω)
    _ ≤ euclideanVecNorm (Z (n + 1) ω) + euclideanVecNorm (Z n ω) :=
        euclideanVecNorm_sub_le _ _
    _ ≤ A + A := add_le_add (hA ⟨n + 1, rfl⟩) (hA ⟨n, rfl⟩)
    _ = 2 * A := by ring

private lemma probMeasure_mk_eq {E : Type*} [MeasurableSpace E] (m : Measure E)
    (h : IsProbabilityMeasure m) :
    (⟨m, h⟩ : ProbabilityMeasure E) = @Measure.toProbabilityMeasure E _ m h :=
  Subtype.ext rfl

private lemma y_conv_iff_perpSum_conv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {ε : ℤ → Ω → ℝ} {y : ℤ → Ω → Fin p → ℝ} {s : ℤ}
    (hsol : SolvesRCARVec p φ₀ φ ε y s μ)
    (hy_meas : ∀ t : ℤ, Measurable (y t))
    (hM_meas : ∀ n : ℕ, Measurable (fun ω ↦
      companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n)))
    (hQ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)))
    (hindep : iIndepFun (fun (n : ℕ) ω ↦
      (companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n),
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω))) μ)
    (hident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n),
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)))
      (fun ω ↦ (companionMatrix p (fun m r ↦ φ m r ω) (s + 1),
        e0Vec p (φ₀ (s + 1) ω + ε (s + 1) ω))) μ μ)
    (hlstab : ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℤ ↦ spectralNorm (companionProd p (fun m r ↦ φ m r ω) t s)) atTop (𝓝 0)) :
    (∃ ν : ProbabilityMeasure (Fin p → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν)) ↔
      (∃ ν : ProbabilityMeasure (Fin p → ℝ),
        Tendsto (fun n : ℕ ↦ (μ.map (fun ω ↦
          perpSum (fun k ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + k))
            (fun k ↦ e0Vec p (φ₀ (s + 1 + k) ω + ε (s + 1 + k) ω)) n)).toProbabilityMeasure)
          atTop (𝓝 ν)) := by
  let M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n)
  let Q : ℕ → Ω → Fin p → ℝ :=
    fun n ω ↦ e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
  let F : ℕ → Ω → Fin p → ℝ := fun n ω ↦ fwdSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n
  let Z : ℕ → Ω → Fin p → ℝ := fun n ω ↦ perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) n
  let Y : ℕ → Ω → Fin p → ℝ := fun n ↦ y (s + n)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ measurable_fwdSum hM_meas hQ_meas n
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ hy_meas (s + n)
  have hident0 : ∀ n : ℕ, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ :=
    fun n ↦ by simpa [M, Q, add_zero] using hident n
  have hFZ_map : ∀ n, (μ.map (F n)).toProbabilityMeasure = (μ.map (Z n)).toProbabilityMeasure := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    exact (identDistrib_fwdSum_perpSum hM_meas hQ_meas hindep hident0 n).map_eq
  have hdiff_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Y n ω - F n ω) atTop (𝓝 0) := by
    have hunroll : ∀ᵐ ω ∂μ, ∀ n : ℕ,
        Y n ω - F n ω = companionProd p (fun m r ↦ φ m r ω) (s + n) s *ᵥ y s ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [solvesRCARVec_unroll hsol n] with ω hω
      dsimp only [Y, F, M, Q]
      rw [hω, add_sub_cancel_right]
    filter_upwards [hunroll, hlstab] with ω hω hc
    have hc_nat : Tendsto (fun n : ℕ ↦
        spectralNorm (companionProd p (fun m r ↦ φ m r ω) (s + n) s)) atTop (𝓝 0) :=
      (tendsto_int_atTop_iff_nat_shift _ s).mp hc
    have hnorm0 : Tendsto (fun n : ℕ ↦ euclideanVecNorm (Y n ω - F n ω)) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun n : ℕ ↦
          spectralNorm (companionProd p (fun m r ↦ φ m r ω) (s + n) s) * euclideanVecNorm (y s ω))
        (fun n ↦ euclideanVecNorm_nonneg _) (fun n ↦ ?_) ?_
      · rw [hω n]; exact euclideanVecNorm_mulVec_le _ _
      · simpa using hc_nat.mul_const (euclideanVecNorm (y s ω))
    rw [tendsto_pi_nhds]
    intro i
    exact squeeze_zero_norm (fun n ↦ by
      rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanVecNorm _ i) hnorm0
  have hYF_inm : TendstoInMeasure μ (Y - F) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ ((hY_meas n).sub (hF_meas n)).aestronglyMeasurable)
      hdiff_ae
  have hFY_inm : TendstoInMeasure μ (F - Y) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((hF_meas n).sub (hY_meas n)).aestronglyMeasurable) ?_
    filter_upwards [hdiff_ae] with ω hω
    simpa using hω.neg
  have hshift_y : ∀ ν : ProbabilityMeasure (Fin p → ℝ),
      Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν) ↔
        Tendsto (fun n : ℕ ↦ (μ.map (Y n)).toProbabilityMeasure) atTop (𝓝 ν) :=
    fun ν ↦ tendsto_int_atTop_iff_nat_shift (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) s
  have hν_id : ∀ (ν : ProbabilityMeasure (Fin p → ℝ))
      (h : IsProbabilityMeasure ((ν : Measure (Fin p → ℝ)).map id)),
      (⟨(ν : Measure (Fin p → ℝ)).map id, h⟩ : ProbabilityMeasure (Fin p → ℝ)) = ν := by
    intro ν h; apply ProbabilityMeasure.toMeasure_injective; simp
  constructor
  · rintro ⟨ν, hν⟩
    refine ⟨ν, ?_⟩
    have hY_lim := (hshift_y ν).mp hν
    have hY_dist : TendstoInDistribution Y atTop (id : (Fin p → ℝ) → (Fin p → ℝ))
        (fun _ ↦ μ) (ν : Measure (Fin p → ℝ)) :=
      ⟨fun n ↦ (hY_meas n).aemeasurable, measurable_id.aemeasurable,
        by simpa only [probMeasure_mk_eq, hν_id ν] using hY_lim⟩
    have hF_dist := tendstoInDistribution_of_tendstoInMeasure_sub F id hY_dist hFY_inm
      (fun n ↦ (hF_meas n).aemeasurable)
    have hF_lim : Tendsto (fun n : ℕ ↦ (μ.map (F n)).toProbabilityMeasure) atTop (𝓝 ν) := by
      have ht := hF_dist.tendsto
      simpa only [probMeasure_mk_eq, hν_id ν] using ht
    change Tendsto (fun n : ℕ ↦ (μ.map (Z n)).toProbabilityMeasure) atTop (𝓝 ν)
    simpa only [← hFZ_map] using hF_lim
  · rintro ⟨ν, hν⟩
    refine ⟨ν, (hshift_y ν).mpr ?_⟩
    change Tendsto (fun n : ℕ ↦ (μ.map (Z n)).toProbabilityMeasure) atTop (𝓝 ν) at hν
    have hF_lim : Tendsto (fun n : ℕ ↦ (μ.map (F n)).toProbabilityMeasure) atTop (𝓝 ν) := by
      simpa only [hFZ_map] using hν
    have hF_dist : TendstoInDistribution F atTop (id : (Fin p → ℝ) → (Fin p → ℝ))
        (fun _ ↦ μ) (ν : Measure (Fin p → ℝ)) :=
      ⟨fun n ↦ (hF_meas n).aemeasurable, measurable_id.aemeasurable,
        by simpa only [probMeasure_mk_eq, hν_id ν] using hF_lim⟩
    have hY_dist := tendstoInDistribution_of_tendstoInMeasure_sub Y id hF_dist hYF_inm
      (fun n ↦ (hY_meas n).aemeasurable)
    have ht := hY_dist.tendsto
    simpa only [probMeasure_mk_eq, hν_id ν] using ht

private def companionStepPair {p : ℕ}
    (z : (ℝ × (Fin p → ℝ)) × ℝ) : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) :=
  (Matrix.of fun i j ↦
      if (i : ℕ) = 0 then z.1.2 j else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0,
    e0Vec p (z.1.1 + z.2))

private lemma measurable_companionStepPair {p : ℕ} :
    Measurable (companionStepPair (p := p)) := by
  refine (Measurable.of_eval_matrix _ fun i j ↦ ?_).prodMk
    (Measurable.of_eval fun i ↦ ?_)
  · by_cases hi : (i : ℕ) = 0
    · simp only [Matrix.of_apply, hi, ↓reduceIte]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    · simp [hi]
  · by_cases hi : (i : ℕ) = 0
    · simp only [e0Vec_apply, hi, ↓reduceIte]
      exact (measurable_fst.comp measurable_fst).add measurable_snd
    · simp [e0Vec_apply, hi]

private lemma companionStepPair_eq {Ω : Type*} {p : ℕ} (φ₀ : ℤ → Ω → ℝ)
    (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (r : ℤ) (ω : Ω) :
    (companionMatrix p (fun m u ↦ φ m u ω) r, e0Vec p (φ₀ r ω + ε r ω)) =
      companionStepPair ((φ₀ r ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) r ω), ε r ω) := by
  ext <;> simp [companionStepPair, companionMatrix_apply]

private lemma companionMQ_of_iid_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {ε : ℤ → Ω → ℝ} {s : ℤ}
    (hjoint_meas : ∀ n : ℕ, Measurable (fun ω ↦
      ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω)))
    (hjoint_indep : iIndepFun (fun (n : ℕ) ω ↦
      ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω)) μ)
    (hjoint_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω))
      (fun ω ↦ ((φ₀ (s + 1) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1) ω),
        ε (s + 1) ω)) μ μ) :
    let M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n)
    let Q : ℕ → Ω → Fin p → ℝ :=
      fun n ω ↦ e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
    (∀ n, Measurable (M n)) ∧ (∀ n, Measurable (Q n)) ∧
      iIndepFun (fun (n : ℕ) ω ↦ (M n ω, Q n ω)) μ ∧
      (∀ n, IdentDistrib (fun ω ↦ (M n ω, Q n ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ) := by
  intro M Q
  have hMQ_eq : ∀ n : ℕ, ∀ ω, (M n ω, Q n ω) =
      companionStepPair ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω) := fun n ω ↦ companionStepPair_eq φ₀ φ ε (s + 1 + n) ω
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, ?_, fun n ↦ ?_⟩
  · rw [show M n = Prod.fst ∘ companionStepPair ∘ fun ω ↦
        ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω), ε (s + 1 + n) ω)
      from funext fun ω ↦ congrArg Prod.fst (hMQ_eq n ω)]
    exact measurable_fst.comp (measurable_companionStepPair.comp (hjoint_meas n))
  · rw [show Q n = Prod.snd ∘ companionStepPair ∘ fun ω ↦
        ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω), ε (s + 1 + n) ω)
      from funext fun ω ↦ congrArg Prod.snd (hMQ_eq n ω)]
    exact measurable_snd.comp (measurable_companionStepPair.comp (hjoint_meas n))
  · rw [show (fun (n : ℕ) ω ↦ (M n ω, Q n ω)) = fun (n : ℕ) ↦ companionStepPair ∘ fun ω ↦
        ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω), ε (s + 1 + n) ω)
      from funext fun n ↦ funext fun ω ↦ hMQ_eq n ω]
    exact hjoint_indep.comp (fun _ ↦ companionStepPair) (fun _ ↦ measurable_companionStepPair)
  · have hcomp := (hjoint_ident n).comp measurable_companionStepPair
    have h1 : companionStepPair ∘ (fun ω ↦
        ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
          ε (s + 1 + n) ω)) = fun ω ↦ (M n ω, Q n ω) := funext fun ω ↦ (hMQ_eq n ω).symm
    have h2 : companionStepPair ∘ (fun ω ↦
        ((φ₀ (s + 1) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1) ω),
          ε (s + 1) ω)) = fun ω ↦ (M 0 ω, Q 0 ω) := by
      funext ω; simpa [add_zero] using (hMQ_eq 0 ω).symm
    rwa [h1, h2] at hcomp

/-- **Left-product 4-way equivalence (`theorem_rcar_left_equiv_four`, Section 7.2)**: under
`CondRC p φ s μ` and the RC-AR($p$) i.i.d. specification (line 1030), conditions `(ii)`, `(iii)`,
`(iv)`, and `(v)` for the left-multiplied sequence
$n \mapsto \mathbf{C}_{s+n, s}(\boldsymbol{\phi}_{0, s+1+n} + \boldsymbol{\varepsilon}_{s+1+n})$
are pairwise equivalent. -/
theorem theorem_rcar_left_equiv_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {ε : ℤ → Ω → ℝ} {s : ℤ}
    (hφ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)))
    (hφ_indep : iIndepFun (fun (n : ℕ) ω ↦
      (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)) μ)
    (hφ_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω ↦ (φ₀ (s + 1) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1) ω)) μ μ)
    (hε_meas : ∀ n : ℕ, Measurable (ε (s + 1 + n)))
    (hε_indep : iIndepFun (fun (n : ℕ) ω ↦ ε (s + 1 + n) ω) μ)
    (hε_ident : ∀ n : ℕ, IdentDistrib (ε (s + 1 + n)) (ε (s + 1)) μ μ)
    (hφε_indep : IndepFun
      (fun ω (n : ℕ) ↦ (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω (n : ℕ) ↦ ε (s + 1 + n) ω) μ)
    (hcond : CondRC p φ s μ) :
    let v : ℕ → Ω → Fin p → ℝ := fun n ω ↦
      companionProd p (fun m r ↦ φ m r ω) (s + n) s *ᵥ
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
    ((∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω)) ↔
      (∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L))) ∧
    ((∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L)) ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0))) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (v n ω)))) := by
  intro v
  obtain ⟨hjoint_indep, hjoint_ident⟩ :=
    iid_joint_of_indep_iid hφ_meas hε_meas hφ_indep hε_indep
      (fun n ↦ by simpa [add_zero] using hφ_ident n)
      (fun n ↦ by simpa [add_zero] using hε_ident n) hφε_indep
  let M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n)
  let Q : ℕ → Ω → Fin p → ℝ :=
    fun n ω ↦ e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
  obtain ⟨hM_meas, hQ_meas, hMQ_indep, hMQ_ident⟩ :=
    companionMQ_of_iid_joint (fun n ↦ (hφ_meas n).prodMk (hε_meas n)) hjoint_indep
      (fun n ↦ by simpa [add_zero] using hjoint_ident n)
  have hstab_int := tendsto_spectralNorm_companionProd_zero_of_condRC_iid
    (fun n ↦ measurable_snd.comp (hφ_meas n))
    (hφ_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
    (fun n ↦ (hφ_ident n).comp measurable_snd) hcond
  have hstab_left : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ spectralNorm (leftProd (fun i ↦ M i ω) n)) atTop (𝓝 0) := by
    filter_upwards [hstab_int] with ω hω
    simpa [M, leftProd_companionMatrix_eq] using (tendsto_int_atTop_iff_nat_shift _ s).mp hω
  have hv_eq : ∀ n ω, v n ω = leftProd (fun i ↦ M i ω) n *ᵥ Q n ω := fun n ω ↦ by
    simp [v, M, Q, leftProd_companionMatrix_eq]
  have hv_eq' : ∀ n ω, v n ω =
      leftProd (fun i ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + i)) n *ᵥ
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω) := hv_eq
  have hchain := rcar_implications_ae (μ := μ) v
  have h52 : (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (v n ω))) →
      ∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω) := by
    intro hbdd
    have hbdd' : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦
        euclideanVecNorm (leftProd (fun i ↦ M i ω) n *ᵥ Q n ω)) := by
      filter_upwards [hbdd] with ω hω
      simpa only [← hv_eq] using hω
    have hsum' := ae_summable_of_ae_bdd_left hM_meas hQ_meas hMQ_indep hMQ_ident hstab_left hbdd'
    filter_upwards [hsum'] with ω hω
    simpa only [← hv_eq'] using hω
  exact ⟨⟨hchain.1, fun h3 ↦ h52 (hchain.2.2 (hchain.2.1 h3))⟩,
    ⟨hchain.2.1, fun h4 ↦ hchain.1 (h52 (hchain.2.2 h4))⟩,
    ⟨hchain.2.2, fun h5 ↦ hchain.2.1 (hchain.1 (h52 h5))⟩⟩

/-- **Theorem 6 (joint-i.i.d. forward tuples)**: for any measurable state-vector process `y`
solving `SolvesRCARVec p φ₀ φ ε y s μ` with i.i.d. forward tuples
$n \mapsto ((\phi_{0, s+1+n}, \boldsymbol{\phi}_{s+1+n}), \varepsilon_{s+1+n})$, Condition 1
(`CondRC p φ s μ`), and right-product stability $\|\tilde{\mathbf{C}}_{t,s}\| \to 0$ a.s., all five
conditions `(i)–(v)` (with drift included and right-multiplied companion product
$\tilde{\mathbf{C}}_{s+n, s}$) are equivalent. -/
theorem theorem_rcar_equiv_of_iid_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {ε : ℤ → Ω → ℝ} {y : ℤ → Ω → Fin p → ℝ} {s : ℤ}
    (hsol : SolvesRCARVec p φ₀ φ ε y s μ)
    (hy_meas : ∀ t : ℤ, Measurable (y t))
    (hjoint_meas : ∀ n : ℕ, Measurable (fun ω ↦
      ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω)))
    (hjoint_indep : iIndepFun (fun (n : ℕ) ω ↦
      ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω)) μ)
    (hjoint_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ ((φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω),
        ε (s + 1 + n) ω))
      (fun ω ↦ ((φ₀ (s + 1) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1) ω),
        ε (s + 1) ω)) μ μ)
    (hcond : CondRC p φ s μ)
    (hrstab : ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℤ ↦ spectralNorm (revCompanionProd p (fun m r ↦ φ m r ω) t s)) atTop (𝓝 0)) :
    let u : ℕ → Ω → Fin p → ℝ := fun n ω ↦
      revCompanionProd p (fun m r ↦ φ m r ω) (s + n) s *ᵥ
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
    ((∃ ν : ProbabilityMeasure (Fin p → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν)) ↔
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω))) ∧
    ((∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω)) ↔
      (∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n ω) atTop (𝓝 L))) ∧
    ((∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n ω) atTop (𝓝 L)) ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 0))) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (u n ω)))) := by
  intro u
  let M : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n)
  let Q : ℕ → Ω → Fin p → ℝ :=
    fun n ω ↦ e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
  obtain ⟨hM_meas, hQ_meas, hMQ_indep, hMQ_ident⟩ :=
    companionMQ_of_iid_joint hjoint_meas hjoint_indep hjoint_ident
  have hMQ_ident_s1 : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + n),
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)))
      (fun ω ↦ (companionMatrix p (fun m r ↦ φ m r ω) (s + 1),
        e0Vec p (φ₀ (s + 1) ω + ε (s + 1) ω))) μ μ :=
    fun n ↦ by simpa [M, Q, add_zero] using hMQ_ident n
  have hlstab := tendsto_spectralNorm_companionProd_zero_of_condRC_iid
    (fun n ↦ measurable_snd.comp (measurable_fst.comp (hjoint_meas n)))
    (hjoint_indep.comp (fun _ z ↦ z.1.2) (fun _ ↦ measurable_snd.comp measurable_fst))
    (fun n ↦ (hjoint_ident n).comp (measurable_snd.comp measurable_fst)) hcond
  have hlstab_nat : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ spectralNorm (leftProd (fun i ↦ M i ω) n)) atTop (𝓝 0) := by
    filter_upwards [hlstab] with ω hω
    simpa [M, leftProd_companionMatrix_eq] using (tendsto_int_atTop_iff_nat_shift _ s).mp hω
  have hrstab_nat : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ spectralNorm (rightProd (fun i ↦ M i ω) n)) atTop (𝓝 0) := by
    filter_upwards [hrstab] with ω hω
    simpa [M, rightProd_companionMatrix_eq] using (tendsto_int_atTop_iff_nat_shift _ s).mp hω
  have hu_eq : ∀ n ω, u n ω = rightProd (fun i ↦ M i ω) n *ᵥ Q n ω := fun n ω ↦ by
    simp [u, M, Q, rightProd_companionMatrix_eq]
  have hu_eq' : ∀ n ω, u n ω =
      rightProd (fun i ↦ companionMatrix p (fun m r ↦ φ m r ω) (s + 1 + i)) n *ᵥ
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω) := hu_eq
  have hy_perp := y_conv_iff_perpSum_conv hsol hy_meas hM_meas hQ_meas hMQ_indep hMQ_ident_s1 hlstab
  have hchain := rcar_implications_ae (μ := μ) u
  have h52 : (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (u n ω))) →
      ∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω) := by
    intro hbdd
    have hbdd' : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦
        euclideanVecNorm (rightProd (fun i ↦ M i ω) n *ᵥ Q n ω)) := by
      filter_upwards [hbdd] with ω hω
      simpa only [← hu_eq] using hω
    have hsum' := ae_summable_of_ae_bdd_right hM_meas hQ_meas hMQ_indep hMQ_ident hlstab_nat hbdd'
    filter_upwards [hsum'] with ω hω
    simpa only [← hu_eq'] using hω
  have h15 : (∃ ν : ProbabilityMeasure (Fin p → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν)) →
      ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (u n ω)) := by
    intro h1
    have hp_conv := hy_perp.mp h1
    have hbdd' := ae_bddAbove_of_perpSum_tendsto hM_meas hQ_meas hMQ_indep hMQ_ident
      hrstab_nat hp_conv
    filter_upwards [hbdd'] with ω hω
    simpa only [← hu_eq'] using hω
  have h31 : (∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ,
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n ω) atTop (𝓝 L)) →
      ∃ ν : ProbabilityMeasure (Fin p → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν) := by
    intro h3
    rw [hy_perp]
    let Z : ℕ → Ω → Fin p → ℝ := fun N ω ↦ perpSum (fun k ↦ M k ω) (fun k ↦ Q k ω) N
    have hZ_meas : ∀ N, Measurable (Z N) := fun N ↦ measurable_perpSum hM_meas hQ_meas N
    have hZ_conv : ∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ Z N ω) atTop (𝓝 L) := by
      filter_upwards [h3] with ω hω
      simpa only [Z, perpSum_def, ← hu_eq] using hω
    let Lfun : Ω → Fin p → ℝ := fun ω ↦ limUnder atTop (fun N : ℕ ↦ Z N ω)
    have hZ_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ Z N ω) atTop (𝓝 (Lfun ω)) := by
      filter_upwards [hZ_conv] with ω ⟨L, hL⟩
      change Tendsto (fun N ↦ Z N ω) atTop (𝓝 (limUnder atTop fun N : ℕ ↦ Z N ω))
      rw [hL.limUnder_eq]
      exact hL
    have hL_aemeas : AEMeasurable Lfun μ :=
      aemeasurable_of_tendsto_metrizable_ae atTop (fun N ↦ (hZ_meas N).aemeasurable) hZ_lim
    have hdist := tendstoInDistribution_of_ae_tendsto (fun N ↦ (hZ_meas N).aemeasurable)
      hL_aemeas hZ_lim
    refine ⟨(μ.map Lfun).toProbabilityMeasure, ?_⟩
    have ht := hdist.tendsto
    simpa only [probMeasure_mk_eq] using ht
  exact ⟨⟨fun h1 ↦ h52 (h15 h1), fun h2 ↦ h31 (hchain.1 h2)⟩,
    ⟨hchain.1, fun h3 ↦ h52 (hchain.2.2 (hchain.2.1 h3))⟩,
    ⟨hchain.2.1, fun h4 ↦ hchain.1 (h52 (hchain.2.2 h4))⟩,
    ⟨hchain.2.2, fun h5 ↦ hchain.2.1 (hchain.1 (h52 h5))⟩⟩

/-- **Repaired Theorem 6 (`THEORRCAR`, Section 7.2, lines 1038–1052)**: for the RC-AR($p$) model
with i.i.d. $(p+1)$-dimensional random coefficients $\boldsymbol{\phi}_t^* =
(\phi_{0t}, \boldsymbol{\phi}_t')'$ independent of i.i.d. errors $\varepsilon_t$ ($t \ge s + 1$),
under Condition 1 (`CondRC p φ s μ`) and right-product stability
$\|\tilde{\mathbf{C}}_{t,s}\| \to 0$ a.s., the five conditions `(i)–(v)` are equivalent. -/
theorem theorem_rcar_equiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {ε : ℤ → Ω → ℝ} {y : ℤ → Ω → Fin p → ℝ} {s : ℤ}
    (hsol : SolvesRCARVec p φ₀ φ ε y s μ)
    (hy_meas : ∀ t : ℤ, Measurable (y t))
    (hφ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)))
    (hφ_indep : iIndepFun (fun (n : ℕ) ω ↦
      (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)) μ)
    (hφ_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω ↦ (φ₀ (s + 1) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1) ω)) μ μ)
    (hε_meas : ∀ n : ℕ, Measurable (ε (s + 1 + n)))
    (hε_indep : iIndepFun (fun (n : ℕ) ω ↦ ε (s + 1 + n) ω) μ)
    (hε_ident : ∀ n : ℕ, IdentDistrib (ε (s + 1 + n)) (ε (s + 1)) μ μ)
    (hφε_indep : IndepFun
      (fun ω (n : ℕ) ↦ (φ₀ (s + 1 + n) ω, fun j : Fin p ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω (n : ℕ) ↦ ε (s + 1 + n) ω) μ)
    (hcond : CondRC p φ s μ)
    (hrstab : ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℤ ↦ spectralNorm (revCompanionProd p (fun m r ↦ φ m r ω) t s)) atTop (𝓝 0)) :
    let u : ℕ → Ω → Fin p → ℝ := fun n ω ↦
      revCompanionProd p (fun m r ↦ φ m r ω) (s + n) s *ᵥ
        e0Vec p (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
    ((∃ ν : ProbabilityMeasure (Fin p → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν)) ↔
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω))) ∧
    ((∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (u n ω)) ↔
      (∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n ω) atTop (𝓝 L))) ∧
    ((∀ᵐ ω ∂μ, ∃ L : Fin p → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, u n ω) atTop (𝓝 L)) ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 0))) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (u n ω)))) := by
  obtain ⟨hjoint_indep, hjoint_ident⟩ :=
    iid_joint_of_indep_iid hφ_meas hε_meas hφ_indep hε_indep
      (fun n ↦ by simpa [add_zero] using hφ_ident n)
      (fun n ↦ by simpa [add_zero] using hε_ident n) hφε_indep
  exact theorem_rcar_equiv_of_iid_joint hsol hy_meas
    (fun n ↦ (hφ_meas n).prodMk (hε_meas n)) hjoint_indep
    (fun n ↦ by simpa [add_zero] using hjoint_ident n) hcond hrstab

/-- **Specialization of Theorem 6 to $p = 1$ (`theorem_rcar_one_equiv`)**: for $p = 1$, $1 \times 1$
companion matrices commute (`revCompanionProd_one`), so `CondRC 1 φ s μ` alone yields the full
5-way equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv) ↔ (v)` with the paper's left-multiplied product
$\mathbf{C}_{s+n, s}$. -/
theorem theorem_rcar_one_equiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ₀ : ℤ → Ω → ℝ} {φ : ℕ → ℤ → Ω → ℝ}
    {ε : ℤ → Ω → ℝ} {y : ℤ → Ω → Fin 1 → ℝ} {s : ℤ}
    (hsol : SolvesRCARVec 1 φ₀ φ ε y s μ)
    (hy_meas : ∀ t : ℤ, Measurable (y t))
    (hφ_meas : ∀ n : ℕ, Measurable (fun ω ↦
      (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)))
    (hφ_indep : iIndepFun (fun (n : ℕ) ω ↦
      (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω)) μ)
    (hφ_ident : ∀ n : ℕ, IdentDistrib
      (fun ω ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω ↦ (φ₀ (s + 1) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1) ω)) μ μ)
    (hε_meas : ∀ n : ℕ, Measurable (ε (s + 1 + n)))
    (hε_indep : iIndepFun (fun (n : ℕ) ω ↦ ε (s + 1 + n) ω) μ)
    (hε_ident : ∀ n : ℕ, IdentDistrib (ε (s + 1 + n)) (ε (s + 1)) μ μ)
    (hφε_indep : IndepFun
      (fun ω (n : ℕ) ↦ (φ₀ (s + 1 + n) ω, fun j : Fin 1 ↦ φ ((j : ℕ) + 1) (s + 1 + n) ω))
      (fun ω (n : ℕ) ↦ ε (s + 1 + n) ω) μ)
    (hcond : CondRC 1 φ s μ) :
    let v : ℕ → Ω → Fin 1 → ℝ := fun n ω ↦
      companionProd 1 (fun m r ↦ φ m r ω) (s + n) s *ᵥ
        e0Vec 1 (φ₀ (s + 1 + n) ω + ε (s + 1 + n) ω)
    ((∃ ν : ProbabilityMeasure (Fin 1 → ℝ),
        Tendsto (fun t : ℤ ↦ (μ.map (y t)).toProbabilityMeasure) atTop (𝓝 ν)) ↔
      (∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω))) ∧
    ((∀ᵐ ω ∂μ, Summable fun n ↦ euclideanVecNorm (v n ω)) ↔
      (∀ᵐ ω ∂μ, ∃ L : Fin 1 → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L))) ∧
    ((∀ᵐ ω ∂μ, ∃ L : Fin 1 → ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, v n ω) atTop (𝓝 L)) ↔
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0))) ∧
    ((∀ᵐ ω ∂μ, Tendsto (fun n ↦ v n ω) atTop (𝓝 0)) ↔
      (∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ euclideanVecNorm (v n ω)))) := by
  have hlstab := tendsto_spectralNorm_companionProd_zero_of_condRC_iid
    (fun n ↦ measurable_snd.comp (hφ_meas n))
    (hφ_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
    (fun n ↦ (hφ_ident n).comp measurable_snd) hcond
  have hrstab : ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℤ ↦ spectralNorm (revCompanionProd 1 (fun m r ↦ φ m r ω) t s)) atTop (𝓝 0) := by
    simpa only [revCompanionProd_one] using hlstab
  have heq := theorem_rcar_equiv hsol hy_meas hφ_meas hφ_indep hφ_ident
    hε_meas hε_indep hε_ident hφε_indep hcond hrstab
  simpa only [revCompanionProd_one] using heq

end Theorem6

end Papers.arxiv_2110_06168
