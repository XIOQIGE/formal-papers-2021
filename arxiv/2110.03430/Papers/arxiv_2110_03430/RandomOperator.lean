module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Moment and exponential tail estimations for norms of random variables and random operators
   in mixed (anisotropic) Lebesgue-Riesz spaces", arXiv:2110.03430,
   https://arxiv.org/abs/2110.03430. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_03430.GrandLebesgue
public import Papers.arxiv_2110_03430.RandomOperatorBase

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Random Integral Operators: Regional Grand Lebesgue Bounds, Tails, and Sharpness

This module builds on `Papers.arxiv_2110_03430.RandomOperatorBase` and
`Papers.arxiv_2110_03430.GrandLebesgue` to formalize Theorem 3.1 and Remarks B–D of Section 4 of
Formica, Ostrovsky, and Sirota (`arXiv:2110.03430v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_03430.eGrandLebesgueNorm_randomIntegralOp_le`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_randomIntegralOp_le_one`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_randomIntegralOp_le`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_detKernelNorm_le_one`,
  `Papers.arxiv_2110_03430.measure_gt_anisotropicNorm_randomIntegralOp_le_one`,
  `Papers.arxiv_2110_03430.measure_gt_anisotropicNorm_randomIntegralOp_le`:
  regional Grand Lebesgue bounds and regional Young–Fenchel exponential tail estimations.
* `Papers.arxiv_2110_03430.not_eGrandLebesgueNormReal_randomIntegralOp_le_one_unnormalized`:
  standing-assumption counterexample showing the necessity of unit normalization
  $\|g\|_{p, Y} \le 1$ in the unit-ball formulation.
* `Papers.arxiv_2110_03430.detIntegralOp_eq_of_degenerate`,
  `Papers.arxiv_2110_03430.grandLebesgueNormReal_randomIntegralOp_eq_one_of_degenerate`,
  `Papers.arxiv_2110_03430.exists_degenerate_kernel_memLp_infinite_majorant`,
  `Papers.arxiv_2110_03430.anisotropicNorm_detIntegralOp_eq_of_factorable`,
  `Papers.arxiv_2110_03430.lpNorm_anisotropicNorm_randomIntegralOp_eq_of_factorable`,
  `Papers.arxiv_2110_03430.grandLebesgueNormReal_randomIntegralOp_eq_one_of_factorable_prod`,
  `Papers.arxiv_2110_03430.exists_nontrivial_anisotropic_randomOperator_witness`:
  unimprovability witnesses in dimensions $1$ and $(l, d)$, Remark C counterexample, and a
  non-degenerate anisotropic random-operator witness on $(0, 1)^2 \times (0, 1)^2$.

## Source correspondence

* `main.tex`, Section 3 (lines 475–488) and Section 4 (Remarks B,
  C, D, lines 536–565).

## Formalization Notes

* In `arXiv:2110.03430v1`, Section 3, Eq. (21) (line 482) writes
  $\|\|U[g]\|_{r, X}\|_{G\theta_{a, b}} \le 1$ without explicitly recalling $\|g\|_{p, Y} \le 1$ in
  the statement of Theorem 3.1 (scaling $g \mapsto 2 g$ violates the unit bound even on
  $(0, 1)^2 \to (0, 1)^2$ with $K \equiv 1$ and $p = q = r = (2, 2)$, verified in
  `not_eGrandLebesgueNormReal_randomIntegralOp_le_one_unnormalized`).
* As in Section 2 (`GrandLebesgue.lean`), the regional Young–Fenchel tail estimate in Theorem 3.1
  (line 485) evaluates $g_\theta$ at $\ln(u / \|g\|_{p, Y})$ (and $\ln u$ on the unit ball).
* In Remark C (line 553), assuming only $\xi \in L_r(\Omega)$ ($r > 1$) does not ensure
  $\theta_{p, r}(s) < \infty$ on any admissible interval $(a, b)$ with $a \ge A = \max(r, q)$
  when $q > r$ (`exists_degenerate_kernel_memLp_infinite_majorant`); the sharp condition is
  $\xi \in L^s(\Omega)$ across $s \in (a, b)$
  (`grandLebesgueNormReal_randomIntegralOp_eq_one_of_degenerate`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_03430

open scoped Papers.arxiv_2110_03430

/-! ### 3. Theorem 3.1: Regional Grand Lebesgue Bounds, Tails, and Unit-Normalization Erratum -/

section Theorem3_1

/-- **Extended Homogeneous Grand Lebesgue Operator Bound**: under `operatorExpBound r q ≤ a < b`,
`‖ ω ↦ ‖U[g](·, ω)‖_{r, X} ‖_{Gθ_{a, b}} ≤ ‖g‖_{p, Y}` in `ℝ≥0∞`. -/
theorem eGrandLebesgueNorm_randomIntegralOp_le (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : AEStronglyMeasurable g (Measure.pi ν))
    {a : ℝ} (ha : operatorExpBound r q ≤ a) (b : EReal) :
    eGrandLebesgueNorm (eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P ≤
      eAnisotropicNorm d g (ofRealVec p) ν := by
  rw [eGrandLebesgueNorm_def]
  refine iSup₂_le fun s ⟨has, _⟩ ↦ ?_
  have hs : operatorExpBound r q ≤ s := ha.trans has.le
  have hle : eLpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
        (ofRealVec r) μ) (ENNReal.ofReal s) P ≤
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s *
        eAnisotropicNorm d g (ofRealVec p) ν := by
    have hK_swap_ω : AEStronglyMeasurable
        (fun w : ((∀ k, X k) × Ω) × (∀ j, Y j) ↦ K (w.1.1, w.2, w.1.2))
        (((Measure.pi μ).prod P).prod (Measure.pi ν)) := by
      have hmp := (((MeasurePreserving.id (Measure.pi μ)).prod
          (Measure.measurePreserving_swap (μ := P) (ν := Measure.pi ν))).comp
        (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) P (Measure.pi ν)))
      exact hK.comp_measurePreserving hmp
    have hU_meas_prod : AEStronglyMeasurable
        (fun w : (∀ k, X k) × Ω ↦ randomIntegralOp d ν K g w.1 w.2)
        ((Measure.pi μ).prod P) := by
      have hKg := hK_swap_ω.mul (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      exact hKg.integral_prod_right'
    have h_real_meas := aestronglyMeasurable_anisotropicNorm_prod_left l hU_meas_prod (ofRealVec r)
    have h1 : eLpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
          (ofRealVec r) μ) (ENNReal.ofReal s) P ≤
        eLpNorm (fun ω ↦ eAnisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
          (ENNReal.ofReal s) P := by
      refine eLpNorm_mono_eNorm h_real_meas fun ω ↦ ?_
      simp [anisotropicNorm_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal_le]
    exact h1.trans (eLpNorm_eAnisotropicNorm_randomIntegralOp_le l d hpq hK hg hs)
  exact ENNReal.div_le_of_le_mul' hle

/-- **Unit-Ball Grand Lebesgue Operator Bound**: when `‖g‖_{p, Y} ≤ 1`,
`‖ ω ↦ ‖U[g](·, ω)‖_{r, X} ‖_{Gθ_{a, b}} ≤ 1` in `eGrandLebesgueNormReal` without requiring
positivity of `θ(s)`. -/
theorem eGrandLebesgueNormReal_randomIntegralOp_le_one (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g (ofRealVec p) ν)
    (hg_le : anisotropicNorm d g (ofRealVec p) ν ≤ 1)
    {a : ℝ} (ha : operatorExpBound r q ≤ a) {b : EReal}
    (hθ : ∀ s : ℝ, a < s → (s : EReal) < b →
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞) :
    eGrandLebesgueNormReal
        (operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P ≤
      1 := by
  rw [eGrandLebesgueNormReal_le_one_iff]
  intro s has hsb
  have h1 := lpNorm_anisotropicNorm_randomIntegralOp_le l d hpq hK hg
    (ha.trans has.le) (hθ s has hsb)
  have hle : lpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
        (ofRealVec r) μ) (ENNReal.ofReal s) P ≤
      operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s :=
    h1.2.trans (mul_le_of_le_one_right (operatorMomentMajorant_nonneg _ _ _ _ _ _ _ _ _) hg_le)
  have heq : ENNReal.ofReal (lpNorm (fun ω ↦ anisotropicNorm l
      (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P) =
      eLpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
        (ofRealVec r) μ) (ENNReal.ofReal s) P :=
    ENNReal.ofReal_toReal h1.1.eLpNorm_ne_top
  rw [← heq]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Real-Majorant Homogeneous Operator Bound & Membership**: when `0 < θ(s) < ∞` on `(a, b)`,
`eGrandLebesgueNormReal (operatorMomentMajorant ...) a b ... ≤ ENNReal.ofReal ‖g‖_{p, Y}` and
`MemGrandLebesgueReal`. -/
theorem eGrandLebesgueNormReal_randomIntegralOp_le (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g (ofRealVec p) ν)
    {a : ℝ} (ha : operatorExpBound r q ≤ a) {b : EReal} (hab : (a : EReal) < b)
    (hθ_pos : ∀ s : ℝ, a < s → (s : EReal) < b →
      0 < operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s)
    (hθ_fin : ∀ s : ℝ, a < s → (s : EReal) < b →
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞) :
    eGrandLebesgueNormReal
        (operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P ≤
        ENNReal.ofReal (anisotropicNorm d g (ofRealVec p) ν) ∧
      MemGrandLebesgueReal
        (operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P := by
  have hle : eGrandLebesgueNormReal
      (operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
      (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P ≤
      ENNReal.ofReal (anisotropicNorm d g (ofRealVec p) ν) := by
    rw [eGrandLebesgueNormReal_le_iff _ _ _ hθ_pos]
    intro s has hsb
    have h1 := lpNorm_anisotropicNorm_randomIntegralOp_le l d hpq hK hg
      (ha.trans has.le) (hθ_fin s has hsb)
    have heq : eLpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
        (ofRealVec r) μ) (ENNReal.ofReal s) P =
        ENNReal.ofReal (lpNorm (fun ω ↦ anisotropicNorm l
          (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P) :=
      (ENNReal.ofReal_toReal h1.1.eLpNorm_ne_top).symm
    rw [heq, ← ENNReal.ofReal_mul (anisotropicNorm_nonneg _ _ _ _)]
    exact ENNReal.ofReal_le_ofReal (h1.2.trans_eq (mul_comm _ _))
  obtain ⟨s₀, has₀, hs₀b⟩ := grandExponentSet_nonempty_iff.mpr hab
  have hmemLp := (lpNorm_anisotropicNorm_randomIntegralOp_le l d hpq hK hg
    (ha.trans has₀.le) (hθ_fin s₀ has₀ hs₀b)).1
  exact ⟨hle, ⟨hmemLp.aestronglyMeasurable, hle.trans_lt ENNReal.ofReal_lt_top⟩⟩

/-- **Operator Kernel Grand Lebesgue Bound**: `‖ ω ↦ detKernelNorm(K(·, ·, ω)) ‖_{Gθ_{a, b}} ≤ 1`.
-/
theorem eGrandLebesgueNormReal_detKernelNorm_le_one (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {q : Fin d → ℝ} {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {a : ℝ} (ha : operatorExpBound r q ≤ a) {b : EReal}
    (hθ : ∀ s : ℝ, a < s → (s : EReal) < b →
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞) :
    eGrandLebesgueNormReal
        (operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (fun ω ↦ detKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) (ofRealVec q) (ofRealVec r) ν μ)
        P ≤ 1 := by
  have h_eDet_meas : AEStronglyMeasurable
      (fun ω ↦ eAnisotropicNorm l (fun x ↦ eAnisotropicNorm d (fun y ↦ K (x, y, ω))
        (ofRealVec q) ν) (ofRealVec r) μ) P := by
    have hK_swap_y : AEStronglyMeasurable
        (fun w : (∀ j, Y j) × ((∀ k, X k) × Ω) ↦ K (w.2.1, w.1, w.2.2))
        ((Measure.pi ν).prod ((Measure.pi μ).prod P)) := by
      have hmp := (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) (Measure.pi ν) P).comp
        (((Measure.measurePreserving_swap (μ := Measure.pi ν) (ν := Measure.pi μ)).prod
          (MeasurePreserving.id P)).comp
          (MeasureTheory.measurePreserving_prodAssoc (Measure.pi ν) (Measure.pi μ) P).symm)
      exact hK.comp_measurePreserving hmp
    have h_inner_m : AEStronglyMeasurable
        (fun w : (∀ k, X k) × Ω ↦
          eAnisotropicNorm d (fun y ↦ K (w.1, y, w.2)) (ofRealVec q) ν)
        ((Measure.pi μ).prod P) :=
      aestronglyMeasurable_eAnisotropicNorm_prod_left d hK_swap_y (ofRealVec q)
    exact aestronglyMeasurable_eAnisotropicNorm_prod_left l h_inner_m (ofRealVec r)
  have h_real_meas : AEStronglyMeasurable
      (fun ω ↦ detKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) (ofRealVec q) (ofRealVec r) ν μ)
      P :=
    (ENNReal.measurable_toReal.comp_aemeasurable h_eDet_meas.aemeasurable).aestronglyMeasurable
  rw [eGrandLebesgueNormReal_le_one_iff]
  intro s has hsb
  have h_le : eLpNorm (fun ω ↦ detKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω))
        (ofRealVec q) (ofRealVec r) ν μ) (ENNReal.ofReal s) P ≤
      eLpNorm (fun ω ↦ eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω))
        (ofRealVec q) (ofRealVec r) ν μ) (ENNReal.ofReal s) P := by
    refine eLpNorm_mono_eNorm h_real_meas fun ω ↦ ?_
    simp [detKernelNorm_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal_le]
  have hperm := eLpNorm_eDetKernelNorm_le_eOperatorMomentMajorant l d hK (ha.trans has.le)
  have hfin : eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s ≠ ∞ :=
    (hθ s has hsb).ne
  exact (h_le.trans hperm).trans_eq (ENNReal.ofReal_toReal hfin).symm

/-- **Unit-Ball Operator Tail Bound**: for `‖g‖_{p, Y} ≤ 1` and `0 < u`,
`P {ω | u < ‖U[g](·, ω)‖_{r, X}} ≤ EReal.exp (- eRegionalYoungFenchel θ_{p, r} a b (Real.log u))`.
-/
theorem measure_gt_anisotropicNorm_randomIntegralOp_le_one (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g (ofRealVec p) ν)
    (hg_le : anisotropicNorm d g (ofRealVec p) ν ≤ 1)
    {a : ℝ} (ha : operatorExpBound r q ≤ a) {b : EReal} {u : ℝ} (hu : 0 < u) :
    P {ω | u < anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ} ≤
      EReal.exp (- eRegionalYoungFenchel
        (eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b (Real.log u)) := by
  have ha0 : 0 ≤ a := ((hpq ⟨0, NeZero.pos d⟩).symm.pos.le.trans
    (le_operatorExpBound_right r q ⟨0, NeZero.pos d⟩)).trans ha
  have hnorm : eGrandLebesgueNorm
      (eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
      (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P ≤
      1 := by
    refine (eGrandLebesgueNorm_randomIntegralOp_le l d hpq hK hg.1 ha b).trans ?_
    rw [← ofReal_anisotropicNorm hg]
    exact ENNReal.ofReal_le_one.mpr hg_le
  refine (measure_mono (ofPred_subset_ofPred.mpr fun ω hω ↦ ?_)).trans
    (measure_abs_gt_le_exp_neg_eRegionalYoungFenchel ha0 hnorm hu)
  rwa [abs_of_nonneg (anisotropicNorm_nonneg _ _ _ _)]

/-- **General Scaled Operator Tail Bound**: for `0 < ‖g‖_{p, Y}` and `0 < u`,
`P {ω | u < ‖U[g](·, ω)‖_{r, X}} ≤
 EReal.exp (- eRegionalYoungFenchel θ_{p, r} a b (Real.log (u / ‖g‖_{p, Y})))`. -/
theorem measure_gt_anisotropicNorm_randomIntegralOp_le (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g (ofRealVec p) ν)
    (hg_pos : 0 < anisotropicNorm d g (ofRealVec p) ν)
    {a : ℝ} (ha : operatorExpBound r q ≤ a) {b : EReal} {u : ℝ} (hu : 0 < u) :
    P {ω | u < anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ} ≤
      EReal.exp (- eRegionalYoungFenchel
        (eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (Real.log (u / anisotropicNorm d g (ofRealVec p) ν))) := by
  have ha0 : 0 ≤ a := ((hpq ⟨0, NeZero.pos d⟩).symm.pos.le.trans
    (le_operatorExpBound_right r q ⟨0, NeZero.pos d⟩)).trans ha
  have hnorm : eGrandLebesgueNorm
      (eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
      (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P ≤
      ENNReal.ofReal (anisotropicNorm d g (ofRealVec p) ν) := by
    rw [ofReal_anisotropicNorm hg]
    exact eGrandLebesgueNorm_randomIntegralOp_le l d hpq hK hg.1 ha b
  refine (measure_mono (ofPred_subset_ofPred.mpr fun ω hω ↦ ?_)).trans
    (measure_ge_le_exp_neg_eRegionalYoungFenchel_div ha0 hg_pos hnorm hu)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (anisotropicNorm_nonneg _ _ _ _)]
  exact ENNReal.ofReal_le_ofReal hω.le

private theorem eLpNorm_const_prob {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] {c : ℝ} {t : ℝ≥0∞} (ht : t ≠ 0) :
    eLpNorm (fun _ : α ↦ c) t ρ = ‖c‖ₑ := by
  rw [eLpNorm_const c ht (NeZero.ne ρ), measure_univ, ENNReal.one_rpow, mul_one]

private theorem eAnisotropicNorm_const_prob {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {c : ℝ} :
    ∀ (n : ℕ) (v : Fin n → ℝ), (∀ i, 0 < v i) →
      eAnisotropicNorm n (fun _ : Fin n → α ↦ c) (ofRealVec v) (fun _ ↦ ρ) = ‖c‖ₑ
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    rw [eAnisotropicNorm_succ]
    have ih := eAnisotropicNorm_const_prob ρ (c := c) n (Fin.init v) (fun i ↦ hv i.castSucc)
    have hinit : Fin.init (ofRealVec v) = ofRealVec (Fin.init v) := by ext i; rfl
    have h_eq : (fun x_last : α ↦ eAnisotropicNorm n (fun _ : Fin n → α ↦ c)
        (Fin.init (ofRealVec v)) (Fin.init fun _ ↦ ρ)) = fun _ ↦ ‖c‖ₑ := by
      ext _; rw [hinit]; exact ih
    simp_rw [h_eq, eLpNorm_const _ (ofRealVec_ne_zero hv (Fin.last n)) (NeZero.ne ρ),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]

private theorem eAnisotropicNorm_const_enn_prob {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {c : ℝ≥0∞} :
    ∀ (n : ℕ) (v : Fin n → ℝ), (∀ i, 0 < v i) →
      eAnisotropicNorm n (fun _ : Fin n → α ↦ c) (ofRealVec v) (fun _ ↦ ρ) = c
  | 0, _, _ => rfl
  | n + 1, v, hv => by
    rw [eAnisotropicNorm_succ]
    have ih := eAnisotropicNorm_const_enn_prob ρ (c := c) n (Fin.init v) (fun i ↦ hv i.castSucc)
    have hinit : Fin.init (ofRealVec v) = ofRealVec (Fin.init v) := by ext i; rfl
    have h_eq : (fun x_last : α ↦ eAnisotropicNorm n (fun _ : Fin n → α ↦ c)
        (Fin.init (ofRealVec v)) (Fin.init fun _ ↦ ρ)) = fun _ ↦ c := by
      ext _; rw [hinit]; exact ih
    simp_rw [h_eq, eLpNorm_const _ (ofRealVec_ne_zero hv (Fin.last n)) (NeZero.ne ρ),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]

private lemma unitIntervalMeasure_props :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    IsProbabilityMeasure μ₀ ∧ IsSeparableMeasure μ₀ ∧ NeZero μ₀ := by
  dsimp only
  have hμ₀_univ : (volume : Measure ℝ).restrict (Set.Ioo 0 1) Set.univ = 1 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]; norm_num
  exact ⟨⟨hμ₀_univ⟩, isSeparableMeasure_volume_restrict_Ioo 0 1,
    ⟨fun h ↦ by simp [h] at hμ₀_univ⟩⟩

/-- **Standing-Assumption Erratum Counterexample to Unnormalized Unit-Ball Bound**:
On `l = 2, d = 2` with Lebesgue measure on `(0, 1)`, probability space `(0, 1)`,
`p = q = r = ![2, 2]`, `K ≡ 1`, and `g ≡ 2`, ALL standing and local hypotheses of the regional
Grand Lebesgue operator bound hold, yet `eGrandLebesgueNormReal θ 2 b (‖U[g]‖_{r, X}) P ≤ 1` fails
for both `b = ⊤` and `b = 4`. -/
theorem not_eGrandLebesgueNormReal_randomIntegralOp_le_one_unnormalized :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let μ : Fin 2 → Measure ℝ := fun _ ↦ μ₀
    let ν : Fin 2 → Measure ℝ := fun _ ↦ μ₀
    let P : Measure ℝ := μ₀
    let p : Fin 2 → ℝ := ![2, 2]
    let q : Fin 2 → ℝ := ![2, 2]
    let r : Fin 2 → ℝ := ![2, 2]
    let K : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ → ℝ := fun _ ↦ 1
    let g : (Fin 2 → ℝ) → ℝ := fun _ ↦ 2
    IsProbabilityMeasure P ∧
      (∀ k : Fin 2, SigmaFinite (μ k) ∧ IsSeparableMeasure (μ k) ∧ NeZero (μ k)) ∧
      (∀ j : Fin 2, SigmaFinite (ν j) ∧ IsSeparableMeasure (ν j) ∧ NeZero (ν j)) ∧
      (∀ j : Fin 2, (p j).HolderConjugate (q j)) ∧ (∀ k : Fin 2, 1 < r k) ∧
      operatorExpBound r q = 2 ∧
      ((2 : ℝ) : EReal) < (4 : ℝ) ∧ ((2 : ℝ) : EReal) < ⊤ ∧
      AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)) ∧
      (∀ s : ℝ, 2 < s → eOperatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P s = 1) ∧
      MemAnisotropicLp 2 g (ofRealVec p) ν ∧
      ¬ (eGrandLebesgueNormReal
          (operatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P) 2 ⊤
          (fun ω ↦ anisotropicNorm 2 (fun x ↦ randomIntegralOp 2 ν K g x ω) (ofRealVec r) μ)
          P ≤ 1) ∧
      ¬ (eGrandLebesgueNormReal
          (operatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P) 2 (4 : ℝ)
          (fun ω ↦ anisotropicNorm 2 (fun x ↦ randomIntegralOp 2 ν K g x ω) (ofRealVec r) μ)
          P ≤ 1) := by
  dsimp only
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  obtain ⟨hprob, hsep, hne⟩ := unitIntervalMeasure_props
  have hpq : ∀ j : Fin 2, ((![(2 : ℝ), 2] : Fin 2 → ℝ) j).HolderConjugate (![2, 2] j) := by
    intro j; fin_cases j <;> exact Real.HolderConjugate.two_two
  have hr : ∀ k : Fin 2, 1 < (![(2 : ℝ), 2] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hexp : operatorExpBound (![(2 : ℝ), 2]) (![2, 2]) = 2 := by
    rw [operatorExpBound_def]
    have hm : maxExp (![(2 : ℝ), 2]) = 2 := by
      refine le_antisymm (maxExp_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num) ?_
      exact le_trans (by norm_num) (le_maxExp (![(2 : ℝ), 2]) 0)
    rw [hm, max_self]
  have hK_meas : AEStronglyMeasurable (fun _ : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ (1 : ℝ))
      ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)) :=
    aestronglyMeasurable_const
  have h_pi_univ : (Measure.pi (fun _ : Fin 2 ↦ μ₀)) Set.univ = 1 := by simp
  have hpos2 : ∀ i : Fin 2, 0 < (![(2 : ℝ), 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have h_maj : ∀ s : ℝ, 2 < s →
      eOperatorMomentMajorant 2 2 (fun _ ↦ (1 : ℝ))
        (ofRealVec (![2, 2])) (ofRealVec (![2, 2])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s = 1 := by
    intro s hs
    rw [eOperatorMomentMajorant_def]
    have h_inner : ∀ x y : Fin 2 → ℝ,
        eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal s) μ₀ = 1 := fun _ _ ↦ by
      rw [eLpNorm_const_prob μ₀ (ENNReal.ofReal_pos.mpr (by linarith)).ne', eNorm_one]
    have h_eq1 : (fun x : Fin 2 → ℝ ↦ eAnisotropicNorm 2
        (fun y : Fin 2 → ℝ ↦ eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal s) μ₀)
        (ofRealVec (![2, 2])) (fun _ ↦ μ₀)) =
        fun x : Fin 2 → ℝ ↦ eAnisotropicNorm 2 (fun _ : Fin 2 → ℝ ↦ (1 : ℝ≥0∞))
          (ofRealVec (![2, 2])) (fun _ ↦ μ₀) := by
      ext x; congr 1; ext y; exact h_inner x y
    rw [h_eq1, eAnisotropicNorm_const_enn_prob μ₀ 2 _ hpos2,
      eAnisotropicNorm_const_enn_prob μ₀ 2 _ hpos2]
  have hg_mem : MemAnisotropicLp 2 (fun _ : Fin 2 → ℝ ↦ (2 : ℝ))
      (ofRealVec (![2, 2])) (fun _ ↦ μ₀) := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    rw [eAnisotropicNorm_const_prob μ₀ 2 _ hpos2]; simp
  have h_op_val : ∀ ω : ℝ,
      anisotropicNorm 2
        (fun x ↦ randomIntegralOp 2 (fun _ ↦ μ₀) (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (2 : ℝ)) x ω)
        (ofRealVec (![2, 2])) (fun _ ↦ μ₀) = 2 := fun ω ↦ by
    have h_int : ∀ x : Fin 2 → ℝ,
        randomIntegralOp 2 (fun _ ↦ μ₀) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (2 : ℝ)) x ω = 2 := fun x ↦ by
      simp [randomIntegralOp_def, integral_const, smul_eq_mul, measureReal_def, h_pi_univ]
    simp_rw [h_int]
    rw [anisotropicNorm_def, eAnisotropicNorm_const_prob μ₀ 2 _ hpos2, Real.eNorm_of_nonneg
      (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have h_not_le : ∀ b : EReal, ((2 : ℝ) : EReal) < b →
      ¬ (eGrandLebesgueNormReal
          (operatorMomentMajorant 2 2 (fun _ ↦ (1 : ℝ))
            (ofRealVec (![2, 2])) (ofRealVec (![2, 2])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀)
          2 b (fun ω ↦ anisotropicNorm 2
            (fun x ↦ randomIntegralOp 2 (fun _ ↦ μ₀) (fun _ ↦ (1 : ℝ))
              (fun _ ↦ (2 : ℝ)) x ω) (ofRealVec (![2, 2])) (fun _ ↦ μ₀)) μ₀ ≤ 1) := by
    intro b hb hle
    obtain ⟨s, hs2, hsb⟩ := grandExponentSet_nonempty_iff.mpr hb
    have h_lp := (eGrandLebesgueNormReal_le_one_iff _ _ _ _ _).mp hle s hs2 hsb
    have hm_real : operatorMomentMajorant 2 2 (fun _ ↦ (1 : ℝ))
        (ofRealVec (![2, 2])) (ofRealVec (![2, 2])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s = 1 := by
      rw [operatorMomentMajorant_def, h_maj s hs2]; simp
    have h_lhs : eLpNorm (fun ω ↦ anisotropicNorm 2
        (fun x ↦ randomIntegralOp 2 (fun _ ↦ μ₀) (fun _ ↦ (1 : ℝ))
          (fun _ ↦ (2 : ℝ)) x ω) (ofRealVec (![2, 2])) (fun _ ↦ μ₀))
        (ENNReal.ofReal s) μ₀ = (2 : ℝ≥0∞) := by
      simp_rw [h_op_val]
      rw [eLpNorm_const_prob μ₀ (ENNReal.ofReal_pos.mpr (by linarith)).ne',
        Real.eNorm_of_nonneg (by norm_num)]
      norm_num
    rw [h_lhs, hm_real, ENNReal.ofReal_one] at h_lp
    exact absurd h_lp (by norm_num)
  exact ⟨hprob, fun _ ↦ ⟨inferInstance, hsep, hne⟩, fun _ ↦ ⟨inferInstance, hsep, hne⟩,
    hpq, hr, hexp, by exact_mod_cast (by norm_num : (2 : ℝ) < 4), by simp, hK_meas, h_maj,
    hg_mem, h_not_le ⊤ (by simp), h_not_le (4 : ℝ) (by exact_mod_cast (by norm_num : (2 : ℝ) < 4))⟩

end Theorem3_1

/-! ### 4. Section 4 Remarks B, C, D: Unimprovability and Sharpness -/

section RemarksBCD

/-- **1D Deterministic Operator Sharpness**: on `l = d = 1` with `ν(Y) = 1`, `g ≡ 1`, and
degenerate kernel `V (x, y) = v (x 0)`, both sides of the deterministic Kantorovich–Akilov
inequality equal `‖v‖_{r, X}` with `‖g‖_{p, Y} = 1`. -/
theorem detIntegralOp_eq_of_degenerate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : X → ℝ} (hv : AEStronglyMeasurable v μ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    let V : (Fin 1 → X) × (Fin 1 → Y) → ℝ := fun xy ↦ v (xy.1 0)
    let g : (Fin 1 → Y) → ℝ := fun _ ↦ 1
    (∀ x : Fin 1 → X, detIntegralOp 1 (fun _ ↦ ν) V g x = v (x 0)) ∧
      anisotropicNorm 1 (detIntegralOp 1 (fun _ ↦ ν) V g) (ofRealVec ![r]) (fun _ ↦ μ) =
        lpNorm v (ENNReal.ofReal r) μ ∧
      detKernelNorm 1 1 V (ofRealVec ![q]) (ofRealVec ![r]) (fun _ ↦ ν) (fun _ ↦ μ) =
        lpNorm v (ENNReal.ofReal r) μ ∧
      anisotropicNorm 1 g (ofRealVec ![p]) (fun _ ↦ ν) = 1 := by
  dsimp only
  have hpi_ν : IsProbabilityMeasure (Measure.pi (fun _ : Fin 1 ↦ ν)) := inferInstance
  have hint_eq : ∀ x : Fin 1 → X,
      detIntegralOp 1 (fun _ ↦ ν) (fun xy : (Fin 1 → X) × (Fin 1 → Y) ↦ v (xy.1 0))
        (fun _ ↦ 1) x = v (x 0) := fun x ↦ by
    simp [detIntegralOp_def, integral_const, smul_eq_mul, measureReal_def, measure_univ]
  have hp_pos : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq_pos : (ENNReal.ofReal q) ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have h_aniso_v : anisotropicNorm 1 (fun x : Fin 1 → X ↦ v (x 0))
      (ofRealVec ![r]) (fun _ ↦ μ) = lpNorm v (ENNReal.ofReal r) μ := by
    have h_v : ofRealVec ![r] = fun _ ↦ ENNReal.ofReal r := by ext i; fin_cases i; rfl
    rw [anisotropicNorm_def, h_v, eAnisotropicNorm_one_const hv, lpNorm]
  have h_norm_op : anisotropicNorm 1
      (detIntegralOp 1 (fun _ ↦ ν) (fun xy : (Fin 1 → X) × (Fin 1 → Y) ↦ v (xy.1 0))
        (fun _ ↦ 1)) (ofRealVec ![r]) (fun _ ↦ μ) = lpNorm v (ENNReal.ofReal r) μ := by
    have h_fn : detIntegralOp 1 (fun _ ↦ ν) (fun xy : (Fin 1 → X) × (Fin 1 → Y) ↦ v (xy.1 0))
        (fun _ ↦ 1) = fun x ↦ v (x 0) := funext hint_eq
    rw [h_fn, h_aniso_v]
  have h_norm_ker : detKernelNorm 1 1 (fun xy : (Fin 1 → X) × (Fin 1 → Y) ↦ v (xy.1 0))
      (ofRealVec ![q]) (ofRealVec ![r]) (fun _ ↦ ν) (fun _ ↦ μ) =
      lpNorm v (ENNReal.ofReal r) μ := by
    rw [detKernelNorm_def, eDetKernelNorm_def]
    have h_q : ofRealVec ![q] = fun _ ↦ ENNReal.ofReal q := by ext i; fin_cases i; rfl
    have h_in : ∀ x : Fin 1 → X,
        eAnisotropicNorm 1 (fun _ : Fin 1 → Y ↦ v (x 0)) (ofRealVec ![q]) (fun _ ↦ ν) =
          ‖v (x 0)‖ₑ := fun x ↦ by
      rw [h_q, eAnisotropicNorm_one_const aestronglyMeasurable_const, eLpNorm_const_prob ν hq_pos]
    simp_rw [h_in]
    rw [eAnisotropicNorm_enorm 1 (fun x : Fin 1 → X ↦ v (x 0)) (ofRealVec ![r]) (fun _ ↦ μ),
      ← anisotropicNorm_def, h_aniso_v]
  have h_norm_g : anisotropicNorm 1 (fun _ : Fin 1 → Y ↦ (1 : ℝ))
      (ofRealVec ![p]) (fun _ ↦ ν) = 1 := by
    have h_p : ofRealVec ![p] = fun _ ↦ ENNReal.ofReal p := by ext i; fin_cases i; rfl
    rw [anisotropicNorm_def, h_p, eAnisotropicNorm_one_const aestronglyMeasurable_const,
      eLpNorm_const_prob ν hp_pos, eNorm_one, ENNReal.toReal_one]
  exact ⟨hint_eq, h_norm_op, h_norm_ker, h_norm_g⟩

/-- **1D Random Operator Sharpness**: with `l = d = 1`, `ν(Y) = 1`, `g ≡ 1`,
`K(x, y, ω) = v(x 0) * ξ ω` for non-zero `v ∈ L^r(μ)` and non-zero `ξ ∈ L^s(P)` across
`s ∈ (a, b)`, both the random operator norm and its `Gθ_{a, b}` norm realize exact sharpness
(`‖‖U[g]‖_{r, X}‖_{Gθ_{a, b}} = 1 = ‖g‖_{p, Y}`). -/
theorem grandLebesgueNormReal_randomIntegralOp_eq_one_of_degenerate {X Y Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
    {μ : Measure X} [SigmaFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : Measure Ω} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {v : X → ℝ} (hv : MemLp v (ENNReal.ofReal r) μ) (hv_ne : ¬ v =ᵐ[μ] 0)
    {ξ : Ω → ℝ} (hξ_ne : ¬ ξ =ᵐ[P] 0)
    {a : ℝ} {b : EReal} (hab : (a : EReal) < b) (ha : 0 ≤ a)
    (hξ_mem : ∀ s : ℝ, a < s → (s : EReal) < b → MemLp ξ (ENNReal.ofReal s) P) :
    let K : (Fin 1 → X) × (Fin 1 → Y) × Ω → ℝ := fun xyω ↦ v (xyω.1 0) * ξ xyω.2.2
    let g : (Fin 1 → Y) → ℝ := fun _ ↦ 1
    (∀ ω, anisotropicNorm 1 (fun x ↦ randomIntegralOp 1 (fun _ ↦ ν) K g x ω)
        (ofRealVec ![r]) (fun _ ↦ μ) = |ξ ω| * lpNorm v (ENNReal.ofReal r) μ) ∧
      (∀ s : ℝ, a < s → (s : EReal) < b →
        operatorMomentMajorant 1 1 K (ofRealVec ![q]) (ofRealVec ![r])
          (fun _ ↦ ν) (fun _ ↦ μ) P s =
          lpNorm v (ENNReal.ofReal r) μ * lpNorm ξ (ENNReal.ofReal s) P) ∧
      grandLebesgueNormReal
        (operatorMomentMajorant 1 1 K (ofRealVec ![q]) (ofRealVec ![r])
          (fun _ ↦ ν) (fun _ ↦ μ) P) a b
        (fun ω ↦ anisotropicNorm 1 (fun x ↦ randomIntegralOp 1 (fun _ ↦ ν) K g x ω)
          (ofRealVec ![r]) (fun _ ↦ μ)) P = 1 ∧
      anisotropicNorm 1 g (ofRealVec ![p]) (fun _ ↦ ν) = 1 := by
  dsimp only
  have h_r : ofRealVec ![r] = fun _ ↦ ENNReal.ofReal r := by ext i; fin_cases i; rfl
  have h_q : ofRealVec ![q] = fun _ ↦ ENNReal.ofReal q := by ext i; fin_cases i; rfl
  have h_p : ofRealVec ![p] = fun _ ↦ ENNReal.ofReal p := by ext i; fin_cases i; rfl
  have hv_meas : AEStronglyMeasurable v μ := hv.aestronglyMeasurable
  have hv_e0 : eLpNorm v (ENNReal.ofReal r) μ ≠ 0 :=
    fun h0 ↦ hv_ne ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hr).ne').mp h0)
  have h_op_val : ∀ ω,
      anisotropicNorm 1 (fun x ↦ randomIntegralOp 1 (fun _ ↦ ν)
        (fun xyω : (Fin 1 → X) × (Fin 1 → Y) × Ω ↦ v (xyω.1 0) * ξ xyω.2.2)
        (fun _ ↦ 1) x ω) (ofRealVec ![r]) (fun _ ↦ μ) =
        |ξ ω| * lpNorm v (ENNReal.ofReal r) μ := fun ω ↦ by
    have h_int : ∀ x : Fin 1 → X,
        randomIntegralOp 1 (fun _ ↦ ν)
          (fun xyω : (Fin 1 → X) × (Fin 1 → Y) × Ω ↦ v (xyω.1 0) * ξ xyω.2.2)
          (fun _ ↦ 1) x ω = ξ ω * v (x 0) := fun x ↦ by
      simp [randomIntegralOp_def, mul_comm, integral_const, smul_eq_mul, measureReal_def,
        measure_univ]
    simp_rw [h_int]
    change anisotropicNorm 1 (ξ ω • fun x : Fin 1 → X ↦ v (x 0)) (ofRealVec ![r]) (fun _ ↦ μ) = _
    have hm1 : AEStronglyMeasurable (fun x : Fin 1 → X ↦ v (x 0)) (Measure.pi (fun _ ↦ μ)) :=
      hv_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ 0)
    rw [anisotropicNorm_const_smul 1 (ξ ω) hm1 (ofRealVec ![r]),
      anisotropicNorm_def, h_r, eAnisotropicNorm_one_const hv_meas, Real.norm_eq_abs, lpNorm]
  have h_maj : ∀ s : ℝ, a < s → (s : EReal) < b →
      operatorMomentMajorant 1 1
        (fun xyω : (Fin 1 → X) × (Fin 1 → Y) × Ω ↦ v (xyω.1 0) * ξ xyω.2.2)
        (ofRealVec ![q]) (ofRealVec ![r]) (fun _ ↦ ν) (fun _ ↦ μ) P s =
        lpNorm v (ENNReal.ofReal r) μ * lpNorm ξ (ENNReal.ofReal s) P := by
    intro s has hsb
    rw [operatorMomentMajorant_def, eOperatorMomentMajorant_def]
    have h_in : ∀ x : Fin 1 → X, ∀ y : Fin 1 → Y,
        eLpNorm (fun ω ↦ v (x 0) * ξ ω) (ENNReal.ofReal s) P =
          eLpNorm ξ (ENNReal.ofReal s) P * ‖v (x 0)‖ₑ := fun x y ↦ by
      change eLpNorm (v (x 0) • ξ) (ENNReal.ofReal s) P = _
      rw [eLpNorm_const_smul, mul_comm]
    have h_fn1 : (fun x : Fin 1 → X ↦ eAnisotropicNorm 1
        (fun y : Fin 1 → Y ↦ eLpNorm (fun ω ↦ v (x 0) * ξ ω) (ENNReal.ofReal s) P)
        (ofRealVec ![q]) (fun _ ↦ ν)) =
        fun x : Fin 1 → X ↦ eAnisotropicNorm 1
          (fun _ : Fin 1 → Y ↦ eLpNorm ξ (ENNReal.ofReal s) P * ‖v (x 0)‖ₑ)
          (ofRealVec ![q]) (fun _ ↦ ν) := by
      ext x; congr 1; ext y; exact h_in x y
    rw [h_fn1]
    have h_mid : ∀ x : Fin 1 → X,
        eAnisotropicNorm 1 (fun _ : Fin 1 → Y ↦ eLpNorm ξ (ENNReal.ofReal s) P * ‖v (x 0)‖ₑ)
          (ofRealVec ![q]) (fun _ ↦ ν) =
          eLpNorm ξ (ENNReal.ofReal s) P * ‖v (x 0)‖ₑ := fun x ↦ by
      rw [h_q, eAnisotropicNorm_one_const aestronglyMeasurable_const,
        eLpNorm_const _ (ENNReal.ofReal_pos.mpr hq).ne' (NeZero.ne ν), measure_univ,
        ENNReal.one_rpow, mul_one, eNorm_eq_self]
    simp_rw [h_mid]
    have hm1 : AEStronglyMeasurable (fun x : Fin 1 → X ↦ v (x 0))
        (Measure.pi (fun _ : Fin 1 ↦ μ)) :=
      hv_meas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ 0)
    rw [eAnisotropicNorm_ennreal_const_mul 1 (eLpNorm ξ (ENNReal.ofReal s) P)
      hm1.eNorm.aestronglyMeasurable, eAnisotropicNorm_enorm, h_r,
      eAnisotropicNorm_one_const hv_meas, ENNReal.toReal_mul, mul_comm]
    rfl
  have h_norm_g : anisotropicNorm 1 (fun _ : Fin 1 → Y ↦ (1 : ℝ))
      (ofRealVec ![p]) (fun _ ↦ ν) = 1 := by
    rw [anisotropicNorm_def, h_p, eAnisotropicNorm_one_const aestronglyMeasurable_const,
      eLpNorm_const_prob ν (ENNReal.ofReal_pos.mpr hp).ne', eNorm_one, ENNReal.toReal_one]
  refine ⟨h_op_val, h_maj, ?_, h_norm_g⟩
  simp_rw [h_op_val]
  have heq_g : ∀ s : ℝ, a < s → (s : EReal) < b →
      eLpNorm (fun ω ↦ |ξ ω| * lpNorm v (ENNReal.ofReal r) μ) (ENNReal.ofReal s) P /
        ENNReal.ofReal (operatorMomentMajorant 1 1
          (fun xyω : (Fin 1 → X) × (Fin 1 → Y) × Ω ↦ v (xyω.1 0) * ξ xyω.2.2)
          (ofRealVec ![q]) (ofRealVec ![r]) (fun _ ↦ ν) (fun _ ↦ μ) P s) = 1 := by
    intro s has hsb
    rw [h_maj s has hsb]
    have hmem := hξ_mem s has hsb
    have hs_pos : 0 < s := ha.trans_lt has
    have hξ_e0 : eLpNorm ξ (ENNReal.ofReal s) P ≠ 0 :=
      fun h0 ↦ hξ_ne ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hs_pos).ne').mp h0)
    have hsm : (fun ω ↦ |ξ ω| * lpNorm v (ENNReal.ofReal r) μ) =
        lpNorm v (ENNReal.ofReal r) μ • fun ω ↦ |ξ ω| := by
      ext ω; exact mul_comm _ _
    have hξ_abs : AEStronglyMeasurable (fun ω ↦ |ξ ω|) P :=
      continuous_abs.comp_aestronglyMeasurable hmem.aestronglyMeasurable
    have h_abs_eq : eLpNorm (fun ω ↦ |ξ ω|) (ENNReal.ofReal s) P =
        eLpNorm ξ (ENNReal.ofReal s) P :=
      eLpNorm_congr_norm_ae hξ_abs hmem.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
    rw [hsm, eLpNorm_const_smul, Real.eNorm_of_nonneg lpNorm_nonneg, h_abs_eq,
      ENNReal.ofReal_mul lpNorm_nonneg, lpNorm, lpNorm, ENNReal.ofReal_toReal hv.eLpNorm_ne_top,
      ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.div_self (mul_ne_zero hv_e0 hξ_e0)
      (ENNReal.mul_ne_top hv.eLpNorm_ne_top hmem.eLpNorm_ne_top)
  rw [grandLebesgueNormReal_def, eGrandLebesgueNormReal_def, eGrandLebesgueNorm_def]
  obtain ⟨s₀, has₀, hs₀b⟩ := grandExponentSet_nonempty_iff.mpr hab
  have hsup : (⨆ s ∈ grandExponentSet a b,
      eLpNorm (fun ω ↦ |ξ ω| * lpNorm v (ENNReal.ofReal r) μ) (ENNReal.ofReal s) P /
        ENNReal.ofReal (operatorMomentMajorant 1 1
          (fun xyω : (Fin 1 → X) × (Fin 1 → Y) × Ω ↦ v (xyω.1 0) * ξ xyω.2.2)
          (ofRealVec ![q]) (ofRealVec ![r]) (fun _ ↦ ν) (fun _ ↦ μ) P s)) = 1 := by
    refine le_antisymm (iSup₂_le fun s ⟨has, hsb⟩ ↦ (heq_g s has hsb).le) ?_
    exact le_iSup₂_of_le s₀ (⟨has₀, hs₀b⟩ : s₀ ∈ grandExponentSet a b) (heq_g s₀ has₀ hs₀b).ge
  change (⨆ s ∈ grandExponentSet a b,
      eLpNorm (fun ω ↦ |ξ ω| * lpNorm v (ENNReal.ofReal r) μ) (ENNReal.ofReal s) P /
        ENNReal.ofReal (operatorMomentMajorant 1 1
          (fun xyω : (Fin 1 → X) × (Fin 1 → Y) × Ω ↦ v (xyω.1 0) * ξ xyω.2.2)
          (ofRealVec ![q]) (ofRealVec ![r]) (fun _ ↦ ν) (fun _ ↦ μ) P s)).toReal = 1
  rw [hsup, ENNReal.toReal_one]

/-- **Standing-Assumption Erratum Counterexample for Degenerate Random Kernels (`ξ ∈ L_r(Ω)`)**:
On `l = d = 1` with `X = Y = Ω = ℝ` and `μ = ν = P = volume.restrict (0, 1)` (probability,
`σ`-finite, separable, non-zero), conjugate exponents `p = 3 / 2`, `q = 3`, spatial exponent
`r = 2 > 1` (so `A = operatorExpBound ![r] ![q] = 3`), `v ≡ 1`, `g ≡ 1`, and
`ξ(ω) = ω ^ (-1 / 3)`, ALL standing hypotheses and degenerate-kernel assumptions hold
(`ξ ∈ L_r(P)`, `¬ ξ =ᵐ[P] 0`, `ν(Y) = 1`), yet for EVERY admissible interval `(a, b)` with
`A ≤ a < b` and every `s ∈ (a, b)`, `¬ MemLp ξ s P`, `eOperatorMomentMajorant ... s = ∞`, and
`eLpNorm (ω ↦ ‖U[g](·, ω)‖_{r, X}) s P = ∞`. -/
theorem exists_degenerate_kernel_memLp_infinite_majorant :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let p : ℝ := 3 / 2
    let q : ℝ := 3
    let r : ℝ := 2
    let v : ℝ → ℝ := fun _ ↦ 1
    let ξ : ℝ → ℝ := fun ω ↦ ω ^ (-1 / 3 : ℝ)
    let K : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ → ℝ := fun xyω ↦ v (xyω.1 0) * ξ xyω.2.2
    let g : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ₀ ∧ SigmaFinite μ₀ ∧ IsSeparableMeasure μ₀ ∧ NeZero μ₀ ∧
      p.HolderConjugate q ∧ 1 < r ∧ operatorExpBound ![r] ![q] = 3 ∧
      MemLp v (ENNReal.ofReal r) μ₀ ∧ MemAnisotropicLp 1 g (ofRealVec ![p]) (fun _ ↦ μ₀) ∧
      anisotropicNorm 1 g (ofRealVec ![p]) (fun _ ↦ μ₀) = 1 ∧
      MemLp ξ (ENNReal.ofReal r) μ₀ ∧ ¬ (ξ =ᵐ[μ₀] 0) ∧
      ∀ (a : ℝ) (b : EReal), operatorExpBound ![r] ![q] ≤ a → (a : EReal) < b →
        ∀ s : ℝ, a < s → (s : EReal) < b →
          ¬ MemLp ξ (ENNReal.ofReal s) μ₀ ∧
            eOperatorMomentMajorant 1 1 K (ofRealVec ![q]) (ofRealVec ![r])
              (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s = ∞ ∧
            eLpNorm (fun ω ↦ anisotropicNorm 1
              (fun x ↦ randomIntegralOp 1 (fun _ ↦ μ₀) K g x ω)
              (ofRealVec ![r]) (fun _ ↦ μ₀)) (ENNReal.ofReal s) μ₀ = ∞ := by
  dsimp only
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  obtain ⟨hprob, hsep, hne⟩ := unitIntervalMeasure_props
  have hpq : ((3 / 2 : ℝ)).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hexp : operatorExpBound ![(2 : ℝ)] ![3] = 3 := by
    rw [operatorExpBound_def]
    have hm2 : maxExp ![(2 : ℝ)] = 2 :=
      le_antisymm (maxExp_le_iff.mpr fun i ↦ by fin_cases i; norm_num) (le_maxExp ![(2 : ℝ)] 0)
    have hm3 : maxExp ![(3 : ℝ)] = 3 :=
      le_antisymm (maxExp_le_iff.mpr fun i ↦ by fin_cases i; norm_num) (le_maxExp ![(3 : ℝ)] 0)
    rw [hm2, hm3]; norm_num
  have hv_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ₀ := memLp_const 1
  have hpos_p : ∀ i : Fin 1, 0 < (![(3 / 2 : ℝ)] : Fin 1 → ℝ) i := fun i ↦ by
    fin_cases i; norm_num
  have hg_mem : MemAnisotropicLp 1 (fun _ : Fin 1 → ℝ ↦ (1 : ℝ))
      (ofRealVec ![(3 / 2 : ℝ)]) (fun _ ↦ μ₀) := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    rw [eAnisotropicNorm_const_prob μ₀ 1 _ hpos_p]; simp
  have hg_norm : anisotropicNorm 1 (fun _ : Fin 1 → ℝ ↦ (1 : ℝ))
      (ofRealVec ![(3 / 2 : ℝ)]) (fun _ ↦ μ₀) = 1 := by
    rw [anisotropicNorm_def, eAnisotropicNorm_const_prob μ₀ 1 _ hpos_p]; simp
  let ξ : ℝ → ℝ := fun ω ↦ ω ^ (-1 / 3 : ℝ)
  have hξ_meas : AEStronglyMeasurable ξ μ₀ := (by fun_prop : Measurable ξ).aestronglyMeasurable
  have hξ_mem2 : MemLp ξ (ENNReal.ofReal 2) μ₀ := by
    have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h2]
    simpa [ξ, neg_div] using TauCeti.memLp_rpow_neg_restrict_Ioo
      (a := 1 / 3) (c := 1) (p := 2) one_pos ENNReal.ofNat_ne_top (by norm_num)
  have hξ_ne : ¬ (ξ =ᵐ[μ₀] 0) := by
    intro hae
    have hnull : μ₀ (Set.Ioo 0 1) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      exact (Real.rpow_pos_of_pos hω.1 _).ne'
    have h1 : μ₀ (Set.Ioo 0 1) = 1 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]; norm_num
    rw [h1] at hnull; exact one_ne_zero hnull
  refine ⟨hprob, inferInstance, hsep, hne, hpq, by norm_num, hexp, hv_mem, hg_mem, hg_norm,
    hξ_mem2, hξ_ne, fun a b ha _ s has _ ↦ ?_⟩
  have hs3 : 3 < s := by linarith [hexp]
  have hs_pos : 0 < s := by linarith
  have hξ_not_mem : ¬ MemLp ξ (ENNReal.ofReal s) μ₀ := by
    intro hmem
    have hint : IntegrableOn (fun ω : ℝ ↦ ‖ξ ω‖ ^ s) (Set.Ioo 0 1) := by
      have h1 := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs_pos).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hs_pos.le] at h1
    have hint' : IntegrableOn (fun ω : ℝ ↦ ω ^ (-s / 3)) (Set.Ioo 0 1) := by
      refine (integrableOn_congr_fun (fun ω hω ↦ ?_) measurableSet_Ioo).mp hint
      dsimp only [ξ]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.1.le _), ← Real.rpow_mul hω.1.le]
      congr 1; ring
    have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -s / 3) one_pos).mp hint'
    linarith
  have hξ_top : eLpNorm ξ (ENNReal.ofReal s) μ₀ = ∞ :=
    by_contra fun hne_top ↦ hξ_not_mem (lt_top_iff_ne_top.mpr hne_top)
  have h_maj_top : eOperatorMomentMajorant 1 1
      (fun xyω : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ 1 * ξ xyω.2.2)
      (ofRealVec ![(3 : ℝ)]) (ofRealVec ![(2 : ℝ)]) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s = ∞ := by
    rw [eOperatorMomentMajorant_def]
    have hsec : ∀ x y : Fin 1 → ℝ,
        eLpNorm (fun ω ↦ (1 : ℝ) * ξ ω) (ENNReal.ofReal s) μ₀ = ∞ := fun _ _ ↦ by
      simpa only [one_mul] using hξ_top
    have h_fn : (fun x : Fin 1 → ℝ ↦ eAnisotropicNorm 1
        (fun y : Fin 1 → ℝ ↦ eLpNorm (fun ω ↦ (1 : ℝ) * ξ ω) (ENNReal.ofReal s) μ₀)
        (ofRealVec ![(3 : ℝ)]) (fun _ ↦ μ₀)) =
        fun x : Fin 1 → ℝ ↦ eAnisotropicNorm 1 (fun _ : Fin 1 → ℝ ↦ (∞ : ℝ≥0∞))
          (ofRealVec ![(3 : ℝ)]) (fun _ ↦ μ₀) := by
      ext x; congr 1; ext y; exact hsec x y
    rw [h_fn]
    have hpos3 : ∀ i : Fin 1, 0 < (![(3 : ℝ)] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
    have hpos2 : ∀ i : Fin 1, 0 < (![(2 : ℝ)] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
    simp_rw [eAnisotropicNorm_const_enn_prob μ₀ 1 _ hpos3]
    exact eAnisotropicNorm_const_enn_prob μ₀ 1 _ hpos2
  have h_op_top : eLpNorm (fun ω ↦ anisotropicNorm 1
      (fun x ↦ randomIntegralOp 1 (fun _ ↦ μ₀)
        (fun xyω : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ 1 * ξ xyω.2.2) (fun _ ↦ 1) x ω)
      (ofRealVec ![(2 : ℝ)]) (fun _ ↦ μ₀)) (ENNReal.ofReal s) μ₀ = ∞ := by
    have h_val : ∀ ω : ℝ, anisotropicNorm 1
        (fun x ↦ randomIntegralOp 1 (fun _ ↦ μ₀)
          (fun xyω : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ 1 * ξ xyω.2.2) (fun _ ↦ 1) x ω)
        (ofRealVec ![(2 : ℝ)]) (fun _ ↦ μ₀) = |ξ ω| := fun ω ↦ by
      have h_int : ∀ x : Fin 1 → ℝ,
          randomIntegralOp 1 (fun _ ↦ μ₀)
            (fun xyω : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ 1 * ξ xyω.2.2) (fun _ ↦ 1) x ω = ξ ω :=
        fun _ ↦ by
          simp [randomIntegralOp_def, integral_const, smul_eq_mul, measureReal_def, measure_univ]
      simp_rw [h_int]
      have hpos2 : ∀ i : Fin 1, 0 < (![(2 : ℝ)] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
      rw [anisotropicNorm_def, eAnisotropicNorm_const_prob μ₀ 1 _ hpos2,
        Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    simp_rw [h_val]
    have hξ_abs : AEStronglyMeasurable (fun ω ↦ |ξ ω|) μ₀ :=
      continuous_abs.comp_aestronglyMeasurable hξ_meas
    rw [eLpNorm_congr_norm_ae hξ_abs hξ_meas (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])]
    exact hξ_top
  exact ⟨hξ_not_mem, h_maj_top, h_op_top⟩

/-- **Deterministic Factorable Sharpness**: in general `(l, d)`, for
`V(x, y) = (∏ k, v k (x k)) * (∏ j, h j (y j))` and `g(y) = ∏ j, g_j(y_j)` saturating 1D Hölder
equality (`∫ h_j g_j = ‖h_j‖_{q_j} * ‖g_j‖_{p_j}`), the deterministic Kantorovich–Akilov bound
is an exact equality. -/
theorem anisotropicNorm_detIntegralOp_eq_of_factorable (l d : ℕ)
    {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {p q : Fin d → ℝ} {r : Fin l → ℝ}
    {v : ∀ k, X k → ℝ} (hv : ∀ k, MemLp (v k) (ENNReal.ofReal (r k)) (μ k))
    {h gfac : ∀ j, Y j → ℝ}
    (hh : ∀ j, MemLp (h j) (ENNReal.ofReal (q j)) (ν j))
    (hg : ∀ j, MemLp (gfac j) (ENNReal.ofReal (p j)) (ν j))
    (hhold : ∀ j, ∫ y, h j y * gfac j y ∂ν j =
      lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
        lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j)) :
    let V : (∀ k, X k) × (∀ j, Y j) → ℝ :=
      fun xy ↦ (∏ k, v k (xy.1 k)) * (∏ j, h j (xy.2 j))
    let g : (∀ j, Y j) → ℝ := fun y ↦ ∏ j, gfac j (y j)
    anisotropicNorm l (detIntegralOp d ν V g) (ofRealVec r) μ =
      detKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ *
        anisotropicNorm d g (ofRealVec p) ν := by
  dsimp only
  have hh_meas : ∀ j, AEStronglyMeasurable (h j) (ν j) := fun j ↦ (hh j).aestronglyMeasurable
  have hg_meas : ∀ j, AEStronglyMeasurable (gfac j) (ν j) := fun j ↦ (hg j).aestronglyMeasurable
  have hv_meas : ∀ k, AEStronglyMeasurable (v k) (μ k) := fun k ↦ (hv k).aestronglyMeasurable
  have hint_prod : ∫ y : ∀ j, Y j, (∏ j, h j (y j)) * (∏ j, gfac j (y j)) ∂Measure.pi ν =
      ∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
        lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j)) := by
    have hprod_fun : (fun y : ∀ j, Y j ↦ (∏ j, h j (y j)) * (∏ j, gfac j (y j))) =
        fun y ↦ ∏ j, (h j (y j) * gfac j (y j)) := by
      ext y; exact (Finset.prod_mul_distrib).symm
    rw [hprod_fun, integral_fintype_prod_eq_prod (μ := ν) (f := fun j y ↦ h j y * gfac j y)]
    exact Finset.prod_congr rfl fun j _ ↦ hhold j
  have h_op_val : ∀ x : ∀ k, X k,
      detIntegralOp d ν
          (fun xy : (∀ k, X k) × (∀ j, Y j) ↦ (∏ k, v k (xy.1 k)) * (∏ j, h j (xy.2 j)))
          (fun y ↦ ∏ j, gfac j (y j)) x =
        (∏ k, v k (x k)) *
          (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
            lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j))) := fun x ↦ by
    simp only [detIntegralOp_def, mul_assoc, integral_const_mul, hint_prod]
  have h_op_fn : detIntegralOp d ν
      (fun xy : (∀ k, X k) × (∀ j, Y j) ↦ (∏ k, v k (xy.1 k)) * (∏ j, h j (xy.2 j)))
      (fun y ↦ ∏ j, gfac j (y j)) =
      fun x ↦ (∏ k, v k (x k)) *
        (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
           lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j))) := funext h_op_val
  rw [h_op_fn]
  have hV_prod_meas : AEStronglyMeasurable (fun x : ∀ k, X k ↦ ∏ k, v k (x k)) (Measure.pi μ) :=
    (MemAnisotropicLp.prod l hv).aestronglyMeasurable
  have h_lhs : anisotropicNorm l
      (fun x ↦ (∏ k, v k (x k)) *
        (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
          lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j))))
      (ofRealVec r) μ =
      (∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k)) *
        (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
          lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j))) := by
    have hcomm : (fun x : ∀ k, X k ↦ (∏ k, v k (x k)) *
        (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
          lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j)))) =
        (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
          lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j))) • fun x ↦ ∏ k, v k (x k) := by
      ext x; exact mul_comm _ _
    have h_nn : 0 ≤ ∏ j : Fin d, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
        lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j)) :=
      Finset.prod_nonneg fun j _ ↦
        mul_nonneg (lpNorm_nonneg (f := h j)) (lpNorm_nonneg (f := gfac j))
    rw [hcomm, anisotropicNorm_const_smul l _ hV_prod_meas (ofRealVec r),
      anisotropicNorm_prod l hv_meas (ofRealVec r), Real.norm_of_nonneg h_nn, mul_comm]
    rfl
  have h_ker : detKernelNorm l d
      (fun xy : (∀ k, X k) × (∀ j, Y j) ↦ (∏ k, v k (xy.1 k)) * (∏ j, h j (xy.2 j)))
      (ofRealVec q) (ofRealVec r) ν μ =
      (∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k)) *
        (∏ j, lpNorm (h j) (ENNReal.ofReal (q j)) (ν j)) := by
    rw [detKernelNorm_def, eDetKernelNorm_def]
    have hH_meas : AEStronglyMeasurable (fun y : ∀ j, Y j ↦ ∏ j, h j (y j)) (Measure.pi ν) :=
      (MemAnisotropicLp.prod d hh).aestronglyMeasurable
    have h_sec : ∀ x : ∀ k, X k,
        eAnisotropicNorm d (fun y ↦ (∏ k, v k (x k)) * (∏ j, h j (y j)))
          (ofRealVec q) ν =
          (∏ j, eLpNorm (h j) (ENNReal.ofReal (q j)) (ν j)) * ‖∏ k, v k (x k)‖ₑ := fun x ↦ by
      change eAnisotropicNorm d ((∏ k, v k (x k)) • fun y ↦ ∏ j, h j (y j)) (ofRealVec q) ν = _
      rw [eAnisotropicNorm_const_smul d _ hH_meas (ofRealVec q),
        eAnisotropicNorm_prod d hh_meas (ofRealVec q), mul_comm]
      rfl
    simp_rw [h_sec]
    rw [eAnisotropicNorm_ennreal_const_mul l (∏ j, eLpNorm (h j) (ENNReal.ofReal (q j)) (ν j))
      hV_prod_meas.eNorm.aestronglyMeasurable (ofRealVec r), eAnisotropicNorm_enorm,
      eAnisotropicNorm_prod l hv_meas (ofRealVec r), ENNReal.toReal_mul,
      ENNReal.toReal_prod, ENNReal.toReal_prod, mul_comm]
    rfl
  have h_g : anisotropicNorm d (fun y ↦ ∏ j, gfac j (y j)) (ofRealVec p) ν =
      ∏ j, lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j) :=
    anisotropicNorm_prod d hg_meas (ofRealVec p)
  rw [h_lhs, h_ker, h_g, mul_assoc, Finset.prod_mul_distrib]

/-- **Random Operator Factorable Sharpness**: for general `(l, d)` and
`K(x, y, ω) = (∏ k, v k (x k)) * (∏ j, h j (y j)) * τ ω` and `g(y) = ∏ j, gfac j (y j)`,
exact moment equality `‖‖U[g]‖_{r, X}‖_{s, Ω} = θ_{p, r}(s) * ‖g‖_{p, Y}` holds for ALL `s`
(even without `s ≥ A`). -/
theorem lpNorm_anisotropicNorm_randomIntegralOp_eq_of_factorable (l d : ℕ)
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω}
    {p q : Fin d → ℝ} {r : Fin l → ℝ} {s : ℝ}
    {v : ∀ k, X k → ℝ} (hv : ∀ k, MemLp (v k) (ENNReal.ofReal (r k)) (μ k))
    {h gfac : ∀ j, Y j → ℝ}
    (hh : ∀ j, MemLp (h j) (ENNReal.ofReal (q j)) (ν j))
    (hg : ∀ j, MemLp (gfac j) (ENNReal.ofReal (p j)) (ν j))
    {τ : Ω → ℝ} (hτ : MemLp τ (ENNReal.ofReal s) P)
    (hhold : ∀ j, ∫ y, h j y * gfac j y ∂ν j =
      lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
        lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j)) :
    let K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ :=
      fun xyω ↦ (∏ k, v k (xyω.1 k)) * (∏ j, h j (xyω.2.1 j)) * τ xyω.2.2
    let g : (∀ j, Y j) → ℝ := fun y ↦ ∏ j, gfac j (y j)
    lpNorm (fun ω ↦ anisotropicNorm l
        (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P =
      operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s *
        anisotropicNorm d g (ofRealVec p) ν := by
  dsimp only
  have hv_meas : ∀ k, AEStronglyMeasurable (v k) (μ k) := fun k ↦ (hv k).aestronglyMeasurable
  have hh_meas : ∀ j, AEStronglyMeasurable (h j) (ν j) := fun j ↦ (hh j).aestronglyMeasurable
  have hdet := anisotropicNorm_detIntegralOp_eq_of_factorable l d hv hh hg hhold
  dsimp only at hdet
  let V₀ : (∀ k, X k) × (∀ j, Y j) → ℝ := fun xy ↦ (∏ k, v k (xy.1 k)) * (∏ j, h j (xy.2 j))
  let g₀ : (∀ j, Y j) → ℝ := fun y ↦ ∏ j, gfac j (y j)
  have hU_eq : ∀ ω : Ω, ∀ x : ∀ k, X k,
      randomIntegralOp d ν (fun xyω ↦ V₀ (xyω.1, xyω.2.1) * τ xyω.2.2) g₀ x ω =
        τ ω * detIntegralOp d ν V₀ g₀ x := fun ω x ↦ by
    simp only [randomIntegralOp_def, detIntegralOp_def]
    have hmul : (fun y ↦ V₀ (x, y) * τ ω * g₀ y) = fun y ↦ τ ω * (V₀ (x, y) * g₀ y) := by
      ext y; ring
    rw [hmul, integral_const_mul]
  have h_det_meas : AEStronglyMeasurable (detIntegralOp d ν V₀ g₀) (Measure.pi μ) := by
    have h_int_eq : ∫ y : ∀ j, Y j, (∏ j, h j (y j)) * (∏ j, gfac j (y j)) ∂Measure.pi ν =
        ∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
          lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j)) := by
      have hpf : (fun y : ∀ j, Y j ↦ (∏ j, h j (y j)) * (∏ j, gfac j (y j))) =
          fun y ↦ ∏ j, (h j (y j) * gfac j (y j)) := by
        ext y; exact (Finset.prod_mul_distrib).symm
      rw [hpf, integral_fintype_prod_eq_prod (μ := ν) (f := fun j y ↦ h j y * gfac j y)]
      exact Finset.prod_congr rfl fun j _ ↦ hhold j
    have hfn : detIntegralOp d ν V₀ g₀ =
        (∏ j, (lpNorm (h j) (ENNReal.ofReal (q j)) (ν j) *
          lpNorm (gfac j) (ENNReal.ofReal (p j)) (ν j))) • fun x ↦ ∏ k, v k (x k) := by
      ext x
      simp only [detIntegralOp_def, V₀, g₀, mul_assoc, integral_const_mul, h_int_eq,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfn]
    exact (MemAnisotropicLp.prod l hv).aestronglyMeasurable.const_smul _
  have h_aniso_ω : ∀ ω : Ω,
      anisotropicNorm l (fun x ↦ randomIntegralOp d ν
        (fun xyω ↦ V₀ (xyω.1, xyω.2.1) * τ xyω.2.2) g₀ x ω) (ofRealVec r) μ =
        ‖τ ω‖ * anisotropicNorm l (detIntegralOp d ν V₀ g₀) (ofRealVec r) μ := fun ω ↦ by
    have hfn : (fun x ↦ randomIntegralOp d ν (fun xyω ↦ V₀ (xyω.1, xyω.2.1) * τ xyω.2.2)
        g₀ x ω) = τ ω • detIntegralOp d ν V₀ g₀ := by
      ext x; exact hU_eq ω x
    rw [hfn, anisotropicNorm_const_smul l (τ ω) h_det_meas (ofRealVec r)]
  have h_lhs : lpNorm (fun ω ↦ anisotropicNorm l
        (fun x ↦ randomIntegralOp d ν (fun xyω ↦ V₀ (xyω.1, xyω.2.1) * τ xyω.2.2) g₀ x ω)
        (ofRealVec r) μ) (ENNReal.ofReal s) P =
      lpNorm τ (ENNReal.ofReal s) P *
        anisotropicNorm l (detIntegralOp d ν V₀ g₀) (ofRealVec r) μ := by
    simp_rw [h_aniso_ω]
    have hsm : (fun ω ↦ ‖τ ω‖ * anisotropicNorm l (detIntegralOp d ν V₀ g₀) (ofRealVec r) μ) =
        anisotropicNorm l (detIntegralOp d ν V₀ g₀) (ofRealVec r) μ • fun ω ↦ ‖τ ω‖ := by
      ext ω; exact mul_comm _ _
    have h_nn : ‖anisotropicNorm l (detIntegralOp d ν V₀ g₀) (ofRealVec r) μ‖ =
        anisotropicNorm l (detIntegralOp d ν V₀ g₀) (ofRealVec r) μ :=
      Real.norm_of_nonneg (anisotropicNorm_nonneg _ _ _ _)
    rw [hsm, lpNorm_const_smul, coe_nnNorm, h_nn, lpNorm_norm hτ.aestronglyMeasurable, mul_comm]
  have h_maj : operatorMomentMajorant l d (fun xyω ↦ V₀ (xyω.1, xyω.2.1) * τ xyω.2.2)
      (ofRealVec q) (ofRealVec r) ν μ P s =
      detKernelNorm l d V₀ (ofRealVec q) (ofRealVec r) ν μ *
        lpNorm τ (ENNReal.ofReal s) P := by
    rw [operatorMomentMajorant_def, eOperatorMomentMajorant_def]
    have hsec1 : ∀ x : ∀ k, X k, ∀ y : ∀ j, Y j,
        eLpNorm (fun ω ↦ V₀ (x, y) * τ ω) (ENNReal.ofReal s) P =
          eLpNorm τ (ENNReal.ofReal s) P * ‖V₀ (x, y)‖ₑ := fun x y ↦ by
      change eLpNorm (V₀ (x, y) • τ) (ENNReal.ofReal s) P = _
      rw [eLpNorm_const_smul, mul_comm]
    simp_rw [hsec1]
    have hH_meas : AEStronglyMeasurable (fun y : ∀ j, Y j ↦ ∏ j, h j (y j)) (Measure.pi ν) :=
      (MemAnisotropicLp.prod d hh).aestronglyMeasurable
    have hV₀_x : ∀ x : ∀ k, X k, AEStronglyMeasurable (fun y ↦ V₀ (x, y)) (Measure.pi ν) :=
      fun x ↦ by
        change AEStronglyMeasurable ((∏ k, v k (x k)) • fun y ↦ ∏ j, h j (y j)) (Measure.pi ν)
        exact hH_meas.const_smul _
    have hsec2 : ∀ x : ∀ k, X k,
        eAnisotropicNorm d (fun y ↦ eLpNorm τ (ENNReal.ofReal s) P * ‖V₀ (x, y)‖ₑ)
          (ofRealVec q) ν =
          eLpNorm τ (ENNReal.ofReal s) P * eAnisotropicNorm d (fun y ↦ V₀ (x, y))
            (ofRealVec q) ν := fun x ↦ by
      rw [eAnisotropicNorm_ennreal_const_mul d (eLpNorm τ (ENNReal.ofReal s) P)
        (hV₀_x x).eNorm.aestronglyMeasurable (ofRealVec q), eAnisotropicNorm_enorm]
    simp_rw [hsec2]
    have h_inner_m : AEStronglyMeasurable
        (fun x : ∀ k, X k ↦ eAnisotropicNorm d (fun y ↦ V₀ (x, y)) (ofRealVec q) ν)
        (Measure.pi μ) := by
      have h_eq : (fun x : ∀ k, X k ↦ eAnisotropicNorm d (fun y ↦ V₀ (x, y)) (ofRealVec q) ν) =
          fun x ↦ eAnisotropicNorm d (fun y ↦ ∏ j, h j (y j)) (ofRealVec q) ν *
            ‖∏ k, v k (x k)‖ₑ := by
        ext x
        change eAnisotropicNorm d ((∏ k, v k (x k)) • fun y ↦ ∏ j, h j (y j)) (ofRealVec q) ν = _
        rw [eAnisotropicNorm_const_smul d _ hH_meas (ofRealVec q), mul_comm]
      rw [h_eq]
      exact ((MemAnisotropicLp.prod l hv).aestronglyMeasurable.eNorm.const_mul
        _).aestronglyMeasurable
    rw [eAnisotropicNorm_ennreal_const_mul l (eLpNorm τ (ENNReal.ofReal s) P) h_inner_m,
      ← eDetKernelNorm_def, detKernelNorm_def, lpNorm, ENNReal.toReal_mul, mul_comm]
  rw [h_lhs, h_maj]
  change lpNorm τ (ENNReal.ofReal s) P * anisotropicNorm l (detIntegralOp d ν V₀ g₀)
      (ofRealVec r) μ =
    detKernelNorm l d V₀ (ofRealVec q) (ofRealVec r) ν μ * lpNorm τ (ENNReal.ofReal s) P *
      anisotropicNorm d g₀ (ofRealVec p) ν
  rw [hdet]
  ring

/-- **Multidimensional Factorable Grand Lebesgue Sharpness**:
For general `(l, d)` with probability measures `ν_j`, factorable kernel
`K(x, y, ω) = (∏ k, v k (x k)) * ξ ω` (`V(x, y) = ∏ k, v k (x k)`),
non-zero `v k ∈ L^{r_k}(μ_k)`, non-zero `ξ ∈ L^s(P)` on `(a, b)`, and `g ≡ 1`, the regional
Grand Lebesgue norm satisfies `‖‖U[g]‖_{r, X}‖_{Gθ_{a, b}} = 1 = ‖g‖_{p, Y}`. -/
theorem grandLebesgueNormReal_randomIntegralOp_eq_one_of_factorable_prod (l d : ℕ)
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, IsProbabilityMeasure (ν j)] {P : Measure Ω}
    {p q : Fin d → ℝ} (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j)
    {r : Fin l → ℝ} (hr : ∀ k, 0 < r k)
    {v : ∀ k, X k → ℝ} (hv : ∀ k, MemLp (v k) (ENNReal.ofReal (r k)) (μ k))
    (hv_ne : ∀ k, ¬ v k =ᵐ[μ k] 0)
    {ξ : Ω → ℝ} (hξ_ne : ¬ ξ =ᵐ[P] 0)
    {a : ℝ} {b : EReal} (hab : (a : EReal) < b) (ha : 0 ≤ a)
    (hξ_mem : ∀ s : ℝ, a < s → (s : EReal) < b → MemLp ξ (ENNReal.ofReal s) P) :
    let K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ := fun xyω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2
    let g : (∀ j, Y j) → ℝ := fun _ ↦ 1
    anisotropicNorm d g (ofRealVec p) ν = 1 ∧
      grandLebesgueNormReal
        (operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P) a b
        (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
        P = 1 := by
  dsimp only
  have hv_meas : ∀ k, AEStronglyMeasurable (v k) (μ k) := fun k ↦ (hv k).aestronglyMeasurable
  have hV_meas : AEStronglyMeasurable (fun x : ∀ k, X k ↦ ∏ k, v k (x k)) (Measure.pi μ) :=
    (MemAnisotropicLp.prod l hv).aestronglyMeasurable
  have h1_p : ∀ j, MemLp (fun _ : Y j ↦ (1 : ℝ)) (ENNReal.ofReal (p j)) (ν j) :=
    fun _ ↦ memLp_const 1
  have h1_q : ∀ j, MemLp (fun _ : Y j ↦ (1 : ℝ)) (ENNReal.ofReal (q j)) (ν j) :=
    fun _ ↦ memLp_const 1
  have hlp1_p : ∀ j, lpNorm (fun _ : Y j ↦ (1 : ℝ)) (ENNReal.ofReal (p j)) (ν j) = 1 := fun j ↦ by
    rw [lpNorm, eLpNorm_const_prob (ν j) (ENNReal.ofReal_pos.mpr (hp j)).ne', eNorm_one,
      ENNReal.toReal_one]
  have hlp1_q : ∀ j, lpNorm (fun _ : Y j ↦ (1 : ℝ)) (ENNReal.ofReal (q j)) (ν j) = 1 := fun j ↦ by
    rw [lpNorm, eLpNorm_const_prob (ν j) (ENNReal.ofReal_pos.mpr (hq j)).ne', eNorm_one,
      ENNReal.toReal_one]
  have hhold1 : ∀ j, ∫ _ : Y j, (1 : ℝ) * 1 ∂ν j =
      lpNorm (fun _ : Y j ↦ (1 : ℝ)) (ENNReal.ofReal (q j)) (ν j) *
        lpNorm (fun _ : Y j ↦ (1 : ℝ)) (ENNReal.ofReal (p j)) (ν j) := fun j ↦ by
    simp [hlp1_q j, hlp1_p j, integral_const, smul_eq_mul, measureReal_def, measure_univ]
  have hg_eq : (fun _ : ∀ j, Y j ↦ (1 : ℝ)) = fun y ↦ ∏ _ : Fin d, (1 : ℝ) := by ext; simp
  have hg_norm : anisotropicNorm d (fun _ : ∀ j, Y j ↦ (1 : ℝ)) (ofRealVec p) ν = 1 := by
    rw [hg_eq, anisotropicNorm_prod d (fun _ ↦ aestronglyMeasurable_const) (ofRealVec p)]
    simp [hlp1_p]
  have hv_prod_pos : 0 < ∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k) := by
    refine Finset.prod_pos fun k _ ↦ ?_
    have he0 : eLpNorm (v k) (ENNReal.ofReal (r k)) (μ k) ≠ 0 :=
      fun h0 ↦ hv_ne k ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr (hr k)).ne').mp h0)
    exact ENNReal.toReal_pos he0 (hv k).eLpNorm_ne_top
  refine ⟨hg_norm, ?_⟩
  have heq_ratio : ∀ s : ℝ, a < s → (s : EReal) < b →
      eLpNorm (fun ω ↦ anisotropicNorm l
          (fun x ↦ randomIntegralOp d ν
            (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
            (fun _ ↦ 1) x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P /
        ENNReal.ofReal (operatorMomentMajorant l d
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (ofRealVec q) (ofRealVec r) ν μ P s) = 1 := by
    intro s has hsb
    have hξs := hξ_mem s has hsb
    have hmom := lpNorm_anisotropicNorm_randomIntegralOp_eq_of_factorable l d
      (p := p) (q := q) hv h1_q h1_p hξs hhold1
    dsimp only at hmom
    have hK_eq : (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦
        (∏ k, v k (xyω.1 k)) * (∏ _ : Fin d, (1 : ℝ)) * ξ xyω.2.2) =
        fun xyω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2 := by ext; simp
    rw [hK_eq, ← hg_eq, hg_norm, mul_one] at hmom
    have h_op_ω : ∀ ω : Ω, anisotropicNorm l
        (fun x ↦ randomIntegralOp d ν
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (fun _ ↦ 1) x ω) (ofRealVec r) μ =
        |ξ ω| * ∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k) := fun ω ↦ by
      have hint : ∀ x : ∀ k, X k, randomIntegralOp d ν
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (fun _ ↦ 1) x ω = ξ ω * ∏ k, v k (x k) := fun x ↦ by
        simp [randomIntegralOp_def, mul_comm, integral_const, smul_eq_mul, measureReal_def,
          measure_univ]
      simp_rw [hint]
      change anisotropicNorm l (ξ ω • fun x : ∀ k, X k ↦ ∏ k, v k (x k)) (ofRealVec r) μ = _
      rw [anisotropicNorm_const_smul l (ξ ω) hV_meas (ofRealVec r),
        anisotropicNorm_prod l hv_meas (ofRealVec r), Real.norm_eq_abs]
      rfl
    have hU_mem : MemLp (fun ω ↦ anisotropicNorm l
        (fun x ↦ randomIntegralOp d ν
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (fun _ ↦ 1) x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P := by
      simp_rw [h_op_ω]
      have hsm : (fun ω ↦ |ξ ω| * ∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k)) =
          (∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k)) • fun ω ↦ ‖ξ ω‖ := by
        ext ω; simp [Real.norm_eq_abs, mul_comm]
      rw [hsm]; exact hξs.norm.const_smul _
    have hs_pos : 0 < s := ha.trans_lt has
    have hξ_pos : 0 < lpNorm ξ (ENNReal.ofReal s) P := by
      have he0 : eLpNorm ξ (ENNReal.ofReal s) P ≠ 0 :=
        fun h0 ↦ hξ_ne ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hs_pos).ne').mp h0)
      exact ENNReal.toReal_pos he0 hξs.eLpNorm_ne_top
    have hU_pos : 0 < lpNorm (fun ω ↦ anisotropicNorm l
        (fun x ↦ randomIntegralOp d ν
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (fun _ ↦ 1) x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P := by
      simp_rw [h_op_ω]
      have hsm : (fun ω ↦ |ξ ω| * ∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k)) =
          (∏ k, lpNorm (v k) (ENNReal.ofReal (r k)) (μ k)) • fun ω ↦ ‖ξ ω‖ := by
        ext ω; simp [Real.norm_eq_abs, mul_comm]
      rw [hsm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hv_prod_pos.le,
        lpNorm_norm hξs.aestronglyMeasurable]
      exact mul_pos hv_prod_pos hξ_pos
    rw [← hmom, lpNorm, ENNReal.ofReal_toReal hU_mem.eLpNorm_ne_top]
    have hne0 : eLpNorm (fun ω ↦ anisotropicNorm l
        (fun x ↦ randomIntegralOp d ν
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (fun _ ↦ 1) x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P ≠ 0 := by
      intro h0; rw [lpNorm, h0, ENNReal.toReal_zero] at hU_pos; exact lt_irrefl 0 hU_pos
    exact ENNReal.div_self hne0 hU_mem.eLpNorm_ne_top
  rw [grandLebesgueNormReal_def, eGrandLebesgueNormReal_def, eGrandLebesgueNorm_def]
  obtain ⟨s₀, has₀, hs₀b⟩ := grandExponentSet_nonempty_iff.mpr hab
  have hsup : (⨆ s ∈ grandExponentSet a b,
      eLpNorm (fun ω ↦ anisotropicNorm l
          (fun x ↦ randomIntegralOp d ν
            (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
            (fun _ ↦ 1) x ω) (ofRealVec r) μ) (ENNReal.ofReal s) P /
        ENNReal.ofReal (operatorMomentMajorant l d
          (fun xyω : (∀ k, X k) × (∀ j, Y j) × Ω ↦ (∏ k, v k (xyω.1 k)) * ξ xyω.2.2)
          (ofRealVec q) (ofRealVec r) ν μ P s)) = 1 := by
    refine le_antisymm (iSup₂_le fun s ⟨has, hsb⟩ ↦ (heq_ratio s has hsb).le) ?_
    exact le_iSup₂_of_le s₀ (⟨has₀, hs₀b⟩ : s₀ ∈ grandExponentSet a b)
      (heq_ratio s₀ has₀ hs₀b).ge
  exact (congrArg ENNReal.toReal hsup).trans ENNReal.toReal_one

end RemarksBCD

/-! ### 6. Non-Degenerate Intended-Domain Witness (`l = 2, d = 2`) -/

section Witness

/-- **Non-Degenerate Anisotropic Random Operator Witness**: on `l = 2, d = 2` with Lebesgue
measure on `(0, 1)` (separable, `σ`-finite, non-atomic probability measure), anisotropic exponents
`p = ![2, 3]`, `q = ![2, 3/2]`, `r = ![2, 4]`, `A = 4`, kernel
`K (x, y, ω) = (x 0 + y 1 + 1) * ω` on `(0, 1)`, ALL standing and regional Grand Lebesgue operator
hypotheses hold simultaneously, `0 < θ(s) < ∞`, and the conclusion gives a non-trivial
`eGrandLebesgueNormReal` and exponential tail estimate on `‖U[g]‖_{r, X}`. -/
theorem exists_nontrivial_anisotropic_randomOperator_witness :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let μ : Fin 2 → Measure ℝ := fun _ ↦ μ₀
    let ν : Fin 2 → Measure ℝ := fun _ ↦ μ₀
    let P : Measure ℝ := μ₀
    let p : Fin 2 → ℝ := ![2, 3]
    let q : Fin 2 → ℝ := ![2, 3 / 2]
    let r : Fin 2 → ℝ := ![2, 4]
    let K : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ → ℝ := fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2
    let g : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0
    IsProbabilityMeasure P ∧
      (∀ k : Fin 2, SigmaFinite (μ k) ∧ IsSeparableMeasure (μ k) ∧ NeZero (μ k)) ∧
      (∀ j : Fin 2, SigmaFinite (ν j) ∧ IsSeparableMeasure (ν j) ∧ NeZero (ν j)) ∧
      (∀ j : Fin 2, (p j).HolderConjugate (q j)) ∧
      (∀ k : Fin 2, 1 ≤ r k) ∧
      operatorExpBound r q = 4 ∧
      MemAnisotropicLp 2 g (ofRealVec p) ν ∧
      0 < anisotropicNorm 2 g (ofRealVec p) ν ∧
      anisotropicNorm 2 g (ofRealVec p) ν ≤ 1 ∧
      (∀ s : ℝ, 4 < s →
        0 < operatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P s ∧
        eOperatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P s < ∞) ∧
      eGrandLebesgueNormReal
        (operatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P) 4 ⊤
        (fun ω ↦ anisotropicNorm 2 (fun x ↦ randomIntegralOp 2 ν K g x ω) (ofRealVec r) μ) P ≤
        1 ∧
      ∀ u : ℝ, 0 < u →
        P {ω | u < anisotropicNorm 2 (fun x ↦ randomIntegralOp 2 ν K g x ω) (ofRealVec r) μ} ≤
          EReal.exp (- eRegionalYoungFenchel
            (eOperatorMomentMajorant 2 2 K (ofRealVec q) (ofRealVec r) ν μ P) 4 ⊤
            (Real.log u)) := by
  dsimp only
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  obtain ⟨hprob, hsep, hne⟩ := unitIntervalMeasure_props
  have hpq : ∀ j : Fin 2, ((![(2 : ℝ), 3] : Fin 2 → ℝ) j).HolderConjugate (![2, 3 / 2] j) := by
    intro j; fin_cases j
    · exact Real.HolderConjugate.two_two
    · rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have hr : ∀ k : Fin 2, 1 ≤ (![(2 : ℝ), 4] : Fin 2 → ℝ) k := by
    intro k; fin_cases k <;> norm_num
  have hexp : operatorExpBound (![(2 : ℝ), 4]) (![2, 3 / 2]) = 4 := by
    rw [operatorExpBound_def]
    have hm1 : maxExp (![(2 : ℝ), 4]) = 4 := by
      refine le_antisymm (maxExp_le_iff.mpr fun k ↦ by fin_cases k <;> norm_num) ?_
      exact le_trans (by norm_num) (le_maxExp (![(2 : ℝ), 4]) 1)
    have hm2 : maxExp (![(2 : ℝ), 3 / 2]) = 2 := by
      refine le_antisymm (maxExp_le_iff.mpr fun j ↦ by fin_cases j <;> norm_num) ?_
      exact le_trans (by norm_num) (le_maxExp (![(2 : ℝ), 3 / 2]) 0)
    rw [hm1, hm2]; norm_num
  have hg_meas : AEStronglyMeasurable (fun y : Fin 2 → ℝ ↦ y 0)
      (Measure.pi (fun _ : Fin 2 ↦ μ₀)) :=
    (continuous_apply (0 : Fin 2)).measurable.aestronglyMeasurable
  have hg_ae : ∀ᵐ y ∂Measure.pi (fun _ : Fin 2 ↦ μ₀), ‖y 0‖ₑ ≤ ‖(1 : ℝ)‖ₑ := by
    have h_coord : ∀ᵐ y ∂Measure.pi (fun _ : Fin 2 ↦ μ₀), y 0 ∈ Set.Ioo (0 : ℝ) 1 := by
      have h0 : ∀ᵐ t ∂μ₀, t ∈ Set.Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).ae h0
    filter_upwards [h_coord] with y hy
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hy.1, Real.eNorm_eq_ofReal_abs, abs_of_pos zero_lt_one]
    exact ENNReal.ofReal_le_ofReal hy.2.le
  have hpos_p : ∀ j : Fin 2, 0 < (![(2 : ℝ), 3] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hpos_q : ∀ j : Fin 2, 0 < (![(2 : ℝ), 3 / 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hpos_r : ∀ k : Fin 2, 0 < (![(2 : ℝ), 4] : Fin 2 → ℝ) k := fun k ↦ by
    fin_cases k <;> norm_num
  have hg_le1 : eAnisotropicNorm 2 (fun y : Fin 2 → ℝ ↦ y 0)
      (ofRealVec (![2, 3])) (fun _ ↦ μ₀) ≤ 1 := by
    refine (eAnisotropicNorm_mono_enorm_ae 2 hg_meas hg_ae _).trans_eq ?_
    rw [eAnisotropicNorm_const_prob μ₀ 2 _ hpos_p]; simp
  have hg_mem : MemAnisotropicLp 2 (fun y : Fin 2 → ℝ ↦ y 0)
      (ofRealVec (![2, 3])) (fun _ ↦ μ₀) :=
    ⟨hg_meas, hg_le1.trans_lt ENNReal.one_lt_top⟩
  have hg_norm_le : anisotropicNorm 2 (fun y : Fin 2 → ℝ ↦ y 0)
      (ofRealVec (![2, 3])) (fun _ ↦ μ₀) ≤ 1 := by
    rw [anisotropicNorm_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg_le1)
  have hg_pos : 0 < anisotropicNorm 2 (fun y : Fin 2 → ℝ ↦ y 0)
      (ofRealVec (![2, 3])) (fun _ ↦ μ₀) := by
    have hS : MeasurableSet (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have h_ae_ge : ∀ᵐ y ∂Measure.pi (fun _ : Fin 2 ↦ μ₀),
        ‖Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1)
          (fun _ ↦ (1 / 2 : ℝ)) y‖ₑ ≤ ‖y 0‖ₑ := by
      have h0 : ∀ᵐ y ∂Measure.pi (fun _ : Fin 2 ↦ μ₀), y 0 ∈ Set.Ioo (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).ae
          (ae_restrict_mem measurableSet_Ioo)
      filter_upwards [h0] with y hy
      by_cases hym : y ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1)
      · have hy0 : 1 / 2 < y 0 := (hym 0 (Set.mem_univ _)).1
        rw [Set.indicator_of_mem hym, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (by norm_num), abs_of_pos hy.1]
        exact ENNReal.ofReal_le_ofReal hy0.le
      · rw [Set.indicator_of_notMem hym, eNorm_zero]; simp
    have hs_meas : AEStronglyMeasurable
        (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1)
          (fun _ ↦ (1 / 2 : ℝ))) (Measure.pi (fun _ : Fin 2 ↦ μ₀)) :=
      aestronglyMeasurable_const.indicator hS
    have hI : μ₀ (Set.Ioo (1 / 2 : ℝ) 1) = (1 / 2 : ℝ≥0∞) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (by norm_num)), Real.volume_Ioo]
      norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_ind_pos : 0 < eAnisotropicNorm 2
        (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1)
          (fun _ ↦ (1 / 2 : ℝ))) (ofRealVec (![2, 3])) (fun _ ↦ μ₀) := by
      let f₀ : ℝ → ℝ := Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ 1 / 2)
      let f₁ : ℝ → ℝ := Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ 1)
      have hf₀ : AEStronglyMeasurable f₀ μ₀ :=
        aestronglyMeasurable_const.indicator measurableSet_Ioo
      have hf₁ : AEStronglyMeasurable f₁ μ₀ :=
        aestronglyMeasurable_const.indicator measurableSet_Ioo
      have hprod_eq :
          (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1)
            (fun _ ↦ (1 / 2 : ℝ))) = fun y : Fin 2 → ℝ ↦ f₀ (y 0) * f₁ (y 1) := by
        ext y
        by_cases h0 : y 0 ∈ Set.Ioo (1 / 2 : ℝ) 1
        · by_cases h1 : y 1 ∈ Set.Ioo (1 / 2 : ℝ) 1
          · have hy : y ∈ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1 := by
              intro j _; fin_cases j <;> assumption
            rw [Set.indicator_of_mem hy]
            dsimp only [f₀, f₁]
            rw [Set.indicator_of_mem h0, Set.indicator_of_mem h1]; norm_num
          · have hy : y ∉ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1 := fun h ↦
              h1 (h 1 (Set.mem_univ _))
            rw [Set.indicator_of_notMem hy]
            dsimp only [f₀, f₁]
            rw [Set.indicator_of_notMem h1, mul_zero]
        · have hy : y ∉ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (1 / 2 : ℝ) 1 := fun h ↦
            h0 (h 0 (Set.mem_univ _))
          rw [Set.indicator_of_notMem hy]
          dsimp only [f₀, f₁]
          rw [Set.indicator_of_notMem h0, zero_mul]
      rw [hprod_eq, eAnisotropicNorm_two_mul hf₀ hf₁]
      have hp0 : eLpNorm f₀ (ofRealVec (![2, 3]) 0) μ₀ ≠ 0 := by
        intro h0
        have hae := (eLpNorm_eq_zero_iff (ofRealVec_ne_zero hpos_p 0)).mp h0
        have hnull : μ₀ (Set.Ioo (1 / 2 : ℝ) 1) = 0 :=
          measure_mono_null (fun t ht ↦ by
            intro hft
            have : f₀ t = 1 / 2 := Set.indicator_of_mem ht _
            rw [hft] at this; norm_num at this) (ae_iff.mp hae)
        rw [hI] at hnull; norm_num at hnull
      have hp1 : eLpNorm f₁ (ofRealVec (![2, 3]) 1) μ₀ ≠ 0 := by
        intro h0
        have hae := (eLpNorm_eq_zero_iff (ofRealVec_ne_zero hpos_p 1)).mp h0
        have hnull : μ₀ (Set.Ioo (1 / 2 : ℝ) 1) = 0 :=
          measure_mono_null (fun t ht ↦ by
            intro hft
            have : f₁ t = 1 := Set.indicator_of_mem ht _
            rw [hft] at this; norm_num at this) (ae_iff.mp hae)
        rw [hI] at hnull; norm_num at hnull
      exact ENNReal.mul_pos hp0 hp1
    have he_pos : 0 < eAnisotropicNorm 2 (fun y : Fin 2 → ℝ ↦ y 0) (ofRealVec (![2, 3]))
        (fun _ ↦ μ₀) :=
      h_ind_pos.trans_le (eAnisotropicNorm_mono_enorm_ae 2 hs_meas h_ae_ge _)
    rw [anisotropicNorm_def]
    exact ENNReal.toReal_pos he_pos.ne' hg_mem.2.ne
  have hK_meas : AEStronglyMeasurable
      (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2)
      ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)) := by
    have hm1 : Measurable (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ w.1 0) :=
      (continuous_apply (0 : Fin 2)).measurable.comp (measurable_fst (α := Fin 2 → ℝ))
    have hm2 : Measurable (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦ w.2.1 1) :=
      (continuous_apply (1 : Fin 2)).measurable.comp
        ((measurable_fst (α := Fin 2 → ℝ)).comp measurable_snd)
    exact (((hm1.add hm2).add measurable_const).mul
      (measurable_snd.comp measurable_snd)).aestronglyMeasurable
  have hK_bounds : ∀ s : ℝ, 4 < s →
      1 / 4 ≤ operatorMomentMajorant 2 2
        (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2) (ofRealVec (![2, 3 / 2]))
        (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s ∧
      eOperatorMomentMajorant 2 2
        (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2) (ofRealVec (![2, 3 / 2]))
        (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s ≤ 3 := by
    intro s hs4
    have hs0 : 0 < s := by linarith
    have hs_pos : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs0).ne'
    have h_x0 : ∀ᵐ w ∂((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod
        ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)), w.1 0 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).ae
          (ae_restrict_mem measurableSet_Ioo))
    have h_y1 : ∀ᵐ w ∂((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod
        ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)), w.2.1 1 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 1).ae
          (ae_restrict_mem measurableSet_Ioo))
    have h_ω : ∀ᵐ w ∂((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod
        ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)), w.2.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae
        (ae_restrict_mem measurableSet_Ioo)
    have h_up : eOperatorMomentMajorant 2 2 (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2)
        (ofRealVec (![2, 3 / 2])) (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s ≤ 3 := by
      have hle_ae : ∀ᵐ w ∂((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod
          ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)),
          ‖(w.1 0 + w.2.1 1 + 1) * w.2.2‖ₑ ≤ ‖(3 : ℝ)‖ₑ := by
        filter_upwards [h_x0, h_y1, h_ω] with w hx hy hω
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (mul_pos (by linarith [hx.1, hy.1]) hω.1), abs_of_pos (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hx.2, hy.2, hω.1, hω.2])
      refine (eOperatorMomentMajorant_mono_enorm_ae 2 2 hK_meas hle_ae _ _ s).trans_eq ?_
      rw [eOperatorMomentMajorant_def]
      have h1 : ∀ x y : Fin 2 → ℝ,
          eLpNorm (fun _ : ℝ ↦ (3 : ℝ)) (ENNReal.ofReal s) μ₀ = (3 : ℝ≥0∞) := fun _ _ ↦ by
        rw [eLpNorm_const_prob μ₀ hs_pos, Real.eNorm_of_nonneg (by norm_num)]; norm_num
      have h_eq1 : (fun x : Fin 2 → ℝ ↦ eAnisotropicNorm 2
          (fun y : Fin 2 → ℝ ↦ eLpNorm (fun _ : ℝ ↦ (3 : ℝ)) (ENNReal.ofReal s) μ₀)
          (ofRealVec (![2, 3 / 2])) (fun _ ↦ μ₀)) =
          fun x : Fin 2 → ℝ ↦ eAnisotropicNorm 2 (fun _ : Fin 2 → ℝ ↦ (3 : ℝ≥0∞))
            (ofRealVec (![2, 3 / 2])) (fun _ ↦ μ₀) := by
        ext x; congr 1; ext y; exact h1 x y
      rw [h_eq1]
      simp_rw [eAnisotropicNorm_const_enn_prob μ₀ 2 _ hpos_q]
      exact eAnisotropicNorm_const_enn_prob μ₀ 2 _ hpos_r
    have h_lo_e : 1 / 4 ≤ eOperatorMomentMajorant 2 2
        (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2) (ofRealVec (![2, 3 / 2]))
        (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s := by
      have hle_ae : ∀ᵐ w ∂((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod
          ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)),
          ‖Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) w.2.2‖ₑ ≤
            ‖(w.1 0 + w.2.1 1 + 1) * w.2.2‖ₑ := by
        filter_upwards [h_x0, h_y1, h_ω] with w hx hy hω
        by_cases hmem : w.2.2 ∈ Set.Ioo (1 / 2 : ℝ) 1
        · rw [Set.indicator_of_mem hmem, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            abs_of_pos (by norm_num), abs_of_pos (mul_pos (by linarith [hx.1, hy.1]) hω.1)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hx.1, hy.1, hmem.1])
        · rw [Set.indicator_of_notMem hmem, eNorm_zero]; simp
      have h_ind_meas : AEStronglyMeasurable
          (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ ↦
            Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) w.2.2)
          ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod
            ((Measure.pi (fun _ : Fin 2 ↦ μ₀)).prod μ₀)) :=
        (aestronglyMeasurable_const.indicator measurableSet_Ioo).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      have h_mono := eOperatorMomentMajorant_mono_enorm_ae 2 2 h_ind_meas hle_ae
        (ofRealVec (![2, 3 / 2])) (ofRealVec (![2, 4])) s
      refine le_trans ?_ h_mono
      rw [eOperatorMomentMajorant_def]
      have hI : μ₀ (Set.Ioo (1 / 2 : ℝ) 1) = (1 / 2 : ℝ≥0∞) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (by norm_num)), Real.volume_Ioo]
        norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h_eLp_ind : (1 / 4 : ℝ≥0∞) ≤
          eLpNorm (Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)))
            (ENNReal.ofReal s) μ₀ := by
        have htop : ENNReal.ofReal s ≠ ∞ := ENNReal.ofReal_ne_top
        rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet hs_pos htop, hI,
          Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num), ENNReal.toReal_ofReal hs0.le]
        have hpow : (1 / 2 : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) ^ (1 / s) := by
          have h1s : 1 / s ≤ 1 := by rw [div_le_one hs0]; linarith
          calc (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
            _ ≤ (1 / 2 : ℝ≥0∞) ^ (1 / s) := ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num) h1s
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
          norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hquarter : (1 / 4 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by
          rw [one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
        rw [hhalf]
        exact hquarter.trans_le (mul_le_mul_right hpow (1 / 2 : ℝ≥0∞))
      have h_mid : ∀ x : Fin 2 → ℝ,
          (1 / 4 : ℝ≥0∞) ≤ eAnisotropicNorm 2
            (fun y : Fin 2 → ℝ ↦ eLpNorm
              (Set.indicator (Set.Ioo (1 / 2 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)))
              (ENNReal.ofReal s) μ₀) (ofRealVec (![2, 3 / 2])) (fun _ ↦ μ₀) := fun x ↦ by
        rw [← eAnisotropicNorm_const_enn_prob μ₀ 2 _ (c := (1 / 4 : ℝ≥0∞)) hpos_q]
        exact eAnisotropicNorm_mono_enorm_ae 2 aestronglyMeasurable_const
          (ae_of_all _ fun y ↦ by simpa only [eNorm_eq_self] using h_eLp_ind) _
      rw [← eAnisotropicNorm_const_enn_prob μ₀ 2 _ (c := (1 / 4 : ℝ≥0∞)) hpos_r]
      exact eAnisotropicNorm_mono_enorm_ae 2 aestronglyMeasurable_const
        (ae_of_all _ fun x ↦ by simpa only [eNorm_eq_self] using h_mid x) _
    have h_lo : 1 / 4 ≤ operatorMomentMajorant 2 2
        (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2) (ofRealVec (![2, 3 / 2]))
        (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s := by
      rw [operatorMomentMajorant_def]
      have htop : eOperatorMomentMajorant 2 2
          (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2) (ofRealVec (![2, 3 / 2]))
          (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s ≠ ∞ :=
        (h_up.trans_lt (by norm_num)).ne
      have hle' : ENNReal.ofReal (1 / 4) ≤ eOperatorMomentMajorant 2 2
          (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2) (ofRealVec (![2, 3 / 2]))
          (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s := by
        simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)] using h_lo_e
      exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hle'
    exact ⟨h_lo, h_up⟩
  have hθ_fin : ∀ s : ℝ, 4 < s → (s : EReal) < ⊤ →
      eOperatorMomentMajorant 2 2 (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2)
        (ofRealVec (![2, 3 / 2])) (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s < ∞ :=
    fun s hs _ ↦ (hK_bounds s hs).2.trans_lt (by norm_num)
  have hθ_pos : ∀ s : ℝ, 4 < s →
      0 < operatorMomentMajorant 2 2 (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2)
        (ofRealVec (![2, 3 / 2])) (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s ∧
      eOperatorMomentMajorant 2 2 (fun w ↦ (w.1 0 + w.2.1 1 + 1) * w.2.2)
        (ofRealVec (![2, 3 / 2])) (ofRealVec (![2, 4])) (fun _ ↦ μ₀) (fun _ ↦ μ₀) μ₀ s < ∞ :=
    fun s hs ↦ ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans_le (hK_bounds s hs).1,
      (hK_bounds s hs).2.trans_lt (by norm_num)⟩
  refine ⟨hprob, fun _ ↦ ⟨inferInstance, hsep, hne⟩, fun _ ↦ ⟨inferInstance, hsep, hne⟩,
    hpq, hr, hexp, hg_mem, hg_pos, hg_norm_le, hθ_pos,
    eGrandLebesgueNormReal_randomIntegralOp_le_one 2 2 hpq hK_meas hg_mem hg_norm_le hexp.le
      hθ_fin,
    fun u hu ↦ measure_gt_anisotropicNorm_randomIntegralOp_le_one 2 2 hpq hK_meas hg_mem
      hg_norm_le hexp.le hu⟩

end Witness

end Papers.arxiv_2110_03430
end
