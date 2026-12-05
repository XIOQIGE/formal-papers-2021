module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.AcyclicBackprop
public import Papers.arxiv_2104_00539.AugmentationBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polynomial Error-Gradient Bounds and Adequate Augmentations for Acyclic Neural Networks

Formalization of the repaired polynomial weight-gradient bound for squared Euclidean error
(``, ``) and adequacy of the three
sample radial augmentation families (``) on finite acyclic neural networks
(`AcyclicNetwork`) from Section 3.2 of Hao Wu, *A Stochastic Gradient Descent Theorem and the
Back-Propagation Algorithm* (`main.tex`, lines 668–731,
`arXiv:2104.00539v1`).

## Main declarations

- `AcyclicNetwork.exists_nodeSensitivity_and_backpropGrad_squaredError_bound`:
  reverse-height inductive bounds on `|∂E/∂z(v)|` and `|∂E/∂λ(e)|` for `squaredError` under
  `IsTwoSidedC1Bounded` (``).
- `Papers.arxiv_2104_00539.AcyclicNetwork.exists_grad_squaredError_bound`:
  repaired `` proving
  `‖∇_Λ squaredError (net.eval x Λ) (g x)‖ ≤ Θ * (‖Λ‖ ^ net.height + 1)` on `‖x‖ ≤ ρ`.
- `Papers.arxiv_2104_00539.AcyclicNetwork.isAdequateAugmentation_radialPowerAug`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.isAdequateAugmentation_hingePowerAug`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.isAdequateAugmentation_expTaylorAug`:
  repaired `` establishing `IsAdequateAugmentation` for `radialPowerAug`,
  `hingePowerAug`, and `expTaylorAug` with respect to `squaredError` under `IsTwoSidedC1Bounded`
  and `IsLocallyBounded`.
- `Papers.arxiv_2104_00539.AcyclicNetwork.isAdequateAugmentationOn_radialPowerAug`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.isAdequateAugmentationOn_hingePowerAug`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.isAdequateAugmentationOn_expTaylorAug`:
  ball-localized corollaries establishing `IsAdequateAugmentationOn ... ρ` when `g` is bounded
  by `G` on `Metric.ball 0 ρ`.
- `Papers.arxiv_2104_00539.AcyclicNetwork.exists_grad_squaredError_bound_witness`,
  `Papers.arxiv_2104_00539.AcyclicNetwork.exists_sample_aa_witness`:
  unconditional non-degenerate joint-satisfiability witnesses on `ofChain 1 (fun _ ↦ Real.sin)`.

## Source correspondence

- ``, `` (`main.tex`, L668–713):
  `AcyclicNetwork.exists_nodeSensitivity_and_backpropGrad_squaredError_bound`,
  `AcyclicNetwork.exists_grad_squaredError_bound`.
- `` (`main.tex`, L715–731):
  `AcyclicNetwork.isAdequateAugmentation_radialPowerAug`,
  `AcyclicNetwork.isAdequateAugmentation_hingePowerAug`,
  `AcyclicNetwork.isAdequateAugmentation_expTaylorAug`,
  `AcyclicNetwork.isAdequateAugmentationOn_radialPowerAug`,
  `AcyclicNetwork.isAdequateAugmentationOn_hingePowerAug`,
  `AcyclicNetwork.isAdequateAugmentationOn_expTaylorAug`.

## Formalization notes

In `main.tex` line 671, `` (and consequently ``)
states uniform `C^1`-boundedness without absolute values (`σ_v(t) ≤ M` and `(σ_v)'(t) ≤ M`),
whereas lines 695 and 705 require two-sided bounds `|σ_v(t)| ≤ M` and `|(σ_v)'(t)| ≤ M`; see
`Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`). Here both results are proved under
`AcyclicNetwork.IsTwoSidedC1Bounded`, and `+ 1` is included in `Θ` so `Θ > 0` holds strictly even
when `edgeCount = 0`.
-/

public section

open Set
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2104_00539

namespace AcyclicNetwork

section ErrorBound

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

private lemma pow_add_one_mul_le {s : ℝ} (hs : 0 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) :
    (s ^ (a + 1) + 1) * s ≤ 2 * (s ^ (b + 1) + 1) := by
  have hexp : (s ^ (a + 1) + 1) * s = s ^ (a + 2) + s := by ring
  rw [hexp]
  rcases le_or_gt s 1 with hs1 | hs1
  · have hpow : s ^ (a + 2) ≤ 1 := pow_le_one₀ hs hs1
    have hsb : 0 ≤ s ^ (b + 1) := pow_nonneg hs _
    linarith
  · have ha2 : s ^ (a + 2) ≤ s ^ (b + 1) := pow_le_pow_right₀ hs1.le (by omega)
    have hs_le : s ≤ s ^ (b + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hs1.le (show 1 ≤ b + 1 by omega)
    linarith

private lemma pow_add_one_le_pow_add_two {s : ℝ} (hs : 0 ≤ s) {a H : ℕ} (haH : a + 1 ≤ H) :
    s ^ (a + 1) + 1 ≤ 2 * (s ^ H + 1) := by
  rcases le_or_gt s 1 with hs1 | hs1
  · have hpow : s ^ (a + 1) ≤ 1 := pow_le_one₀ hs hs1
    have hsH : 0 ≤ s ^ H := pow_nonneg hs _
    linarith
  · have hpow : s ^ (a + 1) ≤ s ^ H := pow_le_pow_right₀ hs1.le haH
    have hsH : 0 ≤ s ^ H := pow_nonneg hs _
    linarith

private lemma norm_euclidean_le_sum_abs {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) :
    ‖w‖ ≤ ∑ k : Fin N, |w k| := by
  have hsum_nn : 0 ≤ ∑ k : Fin N, |w k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (w k)
  have hsq : ‖w‖ ^ 2 ≤ (∑ k : Fin N, |w k|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have heq : (∑ k : Fin N, (w k) ^ 2) = ∑ k : Fin N, |w k| ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (sq_abs (w k)).symm
    rw [heq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (w k)
  exact (abs_le_of_sq_le_sq' hsq hsum_nn).2

private lemma abs_nodeValue_le_of_notMem_outputs (net : AcyclicNetwork V nIn nOut edgeCount)
    {M₀ ρ : ℝ} {x : EuclideanSpace ℝ (Fin nIn)} (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (hx : ‖x‖ ≤ ρ)
    (hbd : ∀ v ∈ net.hiddenVertices, ∀ t : ℝ, |net.act v t| ≤ M₀ ∧ |deriv (net.act v) t| ≤ M₀)
    {u : V} (hu : u ∉ Set.range net.outputs) :
    |net.nodeValue x Λ u| ≤ max M₀ (max ρ 1) := by
  by_cases huIn : u ∈ Set.range net.inputs
  · obtain ⟨i, rfl⟩ := huIn
    rw [net.nodeValue_input x Λ i]
    have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact (hxi.trans hx).trans ((le_max_left ρ 1).trans (le_max_right M₀ _))
  · have huHid : u ∈ net.hiddenVertices := (net.mem_hiddenVertices_iff u).mpr ⟨huIn, hu⟩
    rw [net.nodeValue_hidden_eq_act_weightedInSum x Λ huHid]
    exact ((hbd u huHid _).1).trans (le_max_left M₀ _)

private lemma abs_actDerivFactor_le_of_notMem_inputs (net : AcyclicNetwork V nIn nOut edgeCount)
    {M₀ ρ : ℝ} (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount))
    (hbd : ∀ v ∈ net.hiddenVertices, ∀ t : ℝ, |net.act v t| ≤ M₀ ∧ |deriv (net.act v) t| ≤ M₀)
    {w : V} (hw : w ∉ Set.range net.inputs) :
    |net.actDerivFactor x Λ w| ≤ max M₀ (max ρ 1) := by
  by_cases hwOut : w ∈ Set.range net.outputs
  · rw [net.actDerivFactor_of_mem_outputs x Λ hwOut, abs_one]
    exact (le_max_right ρ 1).trans (le_max_right M₀ _)
  · have hwHid : w ∈ net.hiddenVertices := (net.mem_hiddenVertices_iff w).mpr ⟨hw, hwOut⟩
    rw [net.actDerivFactor_hidden x Λ hwHid]
    exact ((hbd w hwHid _).2).trans (le_max_left M₀ _)

private lemma sum_inEdges_weight_sq_le_norm_sq (net : AcyclicNetwork V nIn nOut edgeCount)
    (Λ : EuclideanSpace ℝ (Fin edgeCount)) (v : V) :
    (∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
      (fun h ↦ (Λ (net.edgeEquiv ⟨(u, v), h⟩)) ^ 2) (fun _ ↦ 0)) ≤ ‖Λ‖ ^ 2 := by
  classical
  let row : V → ℝ := fun v' ↦
    ∑ u : V, @dite ℝ (net.graph.Adj u v') (Classical.propDecidable _)
      (fun h ↦ (Λ (net.edgeEquiv ⟨(u, v'), h⟩)) ^ 2) (fun _ ↦ 0)
  have hrow_nn : ∀ v' ∈ (Finset.univ : Finset V), 0 ≤ row v' := fun v' _ ↦
    Finset.sum_nonneg fun u _ ↦ by
      by_cases h : net.graph.Adj u v'
      · rw [dite_eq_left_of_eq_true (eq_true h)]; exact sq_nonneg _
      · rw [dite_eq_right_of_eq_false (eq_false h)]
  have hsingle : row v ≤ ∑ v' : V, row v' := Finset.single_le_sum hrow_nn (Finset.mem_univ v)
  let ψ : V × V → ℝ := fun p ↦
    @dite ℝ (net.graph.Adj p.1 p.2) (Classical.propDecidable _)
      (fun h ↦ (Λ (net.edgeEquiv ⟨(p.1, p.2), h⟩)) ^ 2) (fun _ ↦ 0)
  let t : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ net.graph.Adj p.1 p.2
  have htot : (∑ v' : V, row v') = ‖Λ‖ ^ 2 := by
    have hcomm : (∑ v' : V, row v') = ∑ p : V × V, ψ p := by
      dsimp only [row, ψ]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    have hsub : (∑ p ∈ t, ψ p) = ∑ p : V × V, ψ p :=
      Finset.sum_subset (Finset.subset_univ t) fun p _ hpt ↦
        dite_eq_right_of_eq_false (eq_false (by simpa [t] using hpt))
    have htype : (∑ e : {p : V × V // net.graph.Adj p.1 p.2}, ψ e.1) = ∑ p ∈ t, ψ p :=
      (Finset.sum_subtype t (fun p ↦ by simp [t]) ψ).symm
    have hequiv : (∑ k : Fin edgeCount, (Λ k) ^ 2) =
        ∑ e : {p : V × V // net.graph.Adj p.1 p.2}, ψ e.1 := by
      rw [← net.edgeEquiv.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ψ]
      rw [dite_eq_left_of_eq_true (eq_true (net.edgeEquiv.symm k).2), Equiv.apply_symm_apply]
    rw [hcomm, ← hsub, ← htype, ← hequiv, ← EuclideanSpace.real_norm_sq_eq]
  exact hsingle.trans_eq htot

private noncomputable def inDegree (net : AcyclicNetwork V nIn nOut edgeCount) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : V ↦ net.graph.Adj u v).card

private lemma abs_weightedInSum_le (net : AcyclicNetwork V nIn nOut edgeCount)
    {M₀ ρ : ℝ} (hM₀ : 0 < M₀) {x : EuclideanSpace ℝ (Fin nIn)}
    (Λ : EuclideanSpace ℝ (Fin edgeCount)) (hx : ‖x‖ ≤ ρ)
    (hbd : ∀ v ∈ net.hiddenVertices, ∀ t : ℝ, |net.act v t| ≤ M₀ ∧ |deriv (net.act v) t| ≤ M₀)
    (v : V) :
    |net.weightedInSum x Λ v| ≤
      ‖Λ‖ * max M₀ (max ρ 1) * Real.sqrt (inDegree net v : ℝ) := by
  classical
  set M : ℝ := max M₀ (max ρ 1)
  have hM_pos : 0 < M := hM₀.trans_le (le_max_left M₀ _)
  let s : Finset V := Finset.univ.filter fun u : V ↦ net.graph.Adj u v
  let fw : V → ℝ := fun u ↦
    @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
      (fun h ↦ |Λ (net.edgeEquiv ⟨(u, v), h⟩)|) (fun _ ↦ 0)
  let fz : V → ℝ := fun u ↦
    @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
      (fun _ ↦ |net.nodeValue x Λ u|) (fun _ ↦ 0)
  have habs : |net.weightedInSum x Λ v| ≤ ∑ u ∈ s, fw u * fz u := by
    rw [net.weightedInSum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    have hsub : (∑ u ∈ s, fw u * fz u) = ∑ u : V, fw u * fz u :=
      Finset.sum_subset (Finset.subset_univ s) fun u _ hus ↦ by
        have hn : ¬ net.graph.Adj u v := by simpa [s] using hus
        simp [fw, fz, dite_eq_right_of_eq_false (eq_false hn)]
    rw [hsub]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : net.graph.Adj u v
    · simp only [fw, fz, dite_eq_left_of_eq_true (eq_true h), abs_mul]
    · simp only [fw, fz, dite_eq_right_of_eq_false (eq_false h), abs_zero, mul_zero]
  have hw_sq : (∑ u ∈ s, fw u ^ 2) ≤ ‖Λ‖ ^ 2 := by
    have heq : (∑ u ∈ s, fw u ^ 2) =
        ∑ u : V, @dite ℝ (net.graph.Adj u v) (Classical.propDecidable _)
          (fun h ↦ (Λ (net.edgeEquiv ⟨(u, v), h⟩)) ^ 2) (fun _ ↦ 0) := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun u _ hus ↦ ?_).trans ?_
      · have hn : ¬ net.graph.Adj u v := by simpa [s] using hus
        simp [fw, dite_eq_right_of_eq_false (eq_false hn)]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases h : net.graph.Adj u v
        · simp only [fw, dite_eq_left_of_eq_true (eq_true h), sq_abs]
        · simp only [fw, dite_eq_right_of_eq_false (eq_false h), zero_pow two_ne_zero]
    exact heq.trans_le (sum_inEdges_weight_sq_le_norm_sq net Λ v)
  have hz_sq : (∑ u ∈ s, fz u ^ 2) ≤ (s.card : ℝ) * M ^ 2 := by
    have hterm : ∀ u ∈ s, fz u ^ 2 ≤ M ^ 2 := fun u hu ↦ by
      have hadj : net.graph.Adj u v := (Finset.mem_filter.mp hu).2
      have hnotOut : u ∉ Set.range net.outputs := fun huOut ↦
        Digraph.isSink_iff.mp ((net.mem_range_outputs_iff).mp huOut) v hadj
      have hz_le : |net.nodeValue x Λ u| ≤ M :=
        abs_nodeValue_le_of_notMem_outputs net Λ hx hbd hnotOut
      dsimp only [fz]
      rw [dite_eq_left_of_eq_true (eq_true hadj)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz_le 2
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq s fw fz).trans
    (mul_le_mul hw_sq hz_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
  have hrhs : ‖Λ‖ ^ 2 * ((s.card : ℝ) * M ^ 2) =
      (‖Λ‖ * M * Real.sqrt (inDegree net v : ℝ)) ^ 2 := by
    have hcard : s.card = inDegree net v := by dsimp only [inDegree]
    rw [hcard, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hsum_le : ∑ u ∈ s, fw u * fz u ≤ ‖Λ‖ * M * Real.sqrt (inDegree net v : ℝ) :=
    (abs_le_of_sq_le_sq' (hcs.trans_eq hrhs) (by positivity)).2
  exact habs.trans hsum_le

private noncomputable def errorBoundTheta (net : AcyclicNetwork V nIn nOut edgeCount)
    (M Ω : ℝ) : V → ℝ :=
  (wf_swap_adj net).fix fun v rec ↦
    @dite ℝ (v ∈ Set.range net.outputs) (Classical.propDecidable _)
      (fun _ ↦ max (2 * M * Real.sqrt (inDegree net v : ℝ)) (2 * Ω))
      (fun _ ↦ 2 * M * ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
        (fun h ↦ rec w h) (fun _ ↦ 0))

private lemma errorBoundTheta_eq_fix (net : AcyclicNetwork V nIn nOut edgeCount)
    (M Ω : ℝ) (v : V) :
    errorBoundTheta net M Ω v =
      @dite ℝ (v ∈ Set.range net.outputs) (Classical.propDecidable _)
        (fun _ ↦ max (2 * M * Real.sqrt (inDegree net v : ℝ)) (2 * Ω))
        (fun _ ↦ 2 * M * ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
          (fun _ ↦ errorBoundTheta net M Ω w) (fun _ ↦ 0)) :=
  WellFounded.fix_eq (wf_swap_adj net) _ v

private lemma errorBoundTheta_pos (net : AcyclicNetwork V nIn nOut edgeCount)
    {M Ω : ℝ} (hM : 0 < M) (hΩ : 0 < Ω) (v : V) :
    0 < errorBoundTheta net M Ω v := by
  induction v using (wf_swap_adj net).induction with
  | h v ih =>
    rw [errorBoundTheta_eq_fix]
    by_cases hvOut : v ∈ Set.range net.outputs
    · rw [dite_eq_left_of_eq_true (eq_true hvOut)]
      exact lt_max_of_lt_right (by positivity)
    · rw [dite_eq_right_of_eq_false (eq_false hvOut)]
      have hnotSink : ¬ net.graph.IsSink v :=
        fun hs ↦ hvOut ((net.mem_range_outputs_iff).mpr hs)
      rw [Digraph.isSink_iff] at hnotSink
      push Not at hnotSink
      obtain ⟨w₀, hw₀⟩ := hnotSink
      have hterm_nn : ∀ w ∈ (Finset.univ : Finset V),
          0 ≤ @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
            (fun _ ↦ errorBoundTheta net M Ω w) (fun _ ↦ 0) := fun w _ ↦ by
        by_cases h : net.graph.Adj v w
        · rw [dite_eq_left_of_eq_true (eq_true h)]; exact (ih w h).le
        · rw [dite_eq_right_of_eq_false (eq_false h)]
      have hw₀_pos : 0 < @dite ℝ (net.graph.Adj v w₀) (Classical.propDecidable _)
          (fun _ ↦ errorBoundTheta net M Ω w₀) (fun _ ↦ 0) := by
        rw [dite_eq_left_of_eq_true (eq_true hw₀)]
        exact ih w₀ hw₀
      have hsum_pos : 0 < ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
          (fun _ ↦ errorBoundTheta net M Ω w) (fun _ ↦ 0) :=
        hw₀_pos.trans_le (Finset.single_le_sum hterm_nn (Finset.mem_univ w₀))
      exact mul_pos (by positivity) hsum_pos

/-- Reverse-height inductive bounds (``, `main.tex` L679–705)
on vertex sensitivities `|∂E/∂z(v)|` and edge-weight derivatives `|∂E/∂λ(e)|` for
`squaredError` on an acyclic neural network under `IsTwoSidedC1Bounded`. -/
theorem exists_nodeSensitivity_and_backpropGrad_squaredError_bound
    (net : AcyclicNetwork V nIn nOut edgeCount) (hact : net.IsTwoSidedC1Bounded)
    (ρ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ M > 0, ∃ θ : V → ℝ, (∀ v : V, 0 < θ v) ∧
      ∀ (x : EuclideanSpace ℝ (Fin nIn)) (y : EuclideanSpace ℝ (Fin nOut))
        (Λ : EuclideanSpace ℝ (Fin edgeCount)),
        ‖x‖ ≤ ρ → ‖y‖ ≤ Ω →
          (∀ v : V, |net.nodeSensitivity squaredError x Λ y v| ≤
            θ v * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1)) ∧
          (∀ u v : V, (h : net.graph.Adj u v) →
            |net.backpropGrad squaredError x Λ y (net.edgeEquiv ⟨(u, v), h⟩)| ≤
              M ^ 2 * θ v * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1)) := by
  obtain ⟨-, M₀, hM₀, hbd⟩ := (net.isTwoSidedC1Bounded_iff).mp hact
  let M : ℝ := max M₀ (max ρ 1)
  have hM_pos : 0 < M := hM₀.trans_le (le_max_left M₀ _)
  let θ : V → ℝ := errorBoundTheta net M Ω
  refine ⟨M, hM_pos, θ, errorBoundTheta_pos net hM_pos hΩ, fun x y Λ hx hy ↦ ?_⟩
  have hsens : ∀ v : V, |net.nodeSensitivity squaredError x Λ y v| ≤
      θ v * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1) := by
    intro v
    induction v using (wf_swap_adj net).induction with
    | h v ih =>
      by_cases hvOut : v ∈ Set.range net.outputs
      · obtain ⟨j, rfl⟩ := hvOut
        have hθ : θ (net.outputs j) =
            max (2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) (2 * Ω) := by
          dsimp only [θ]
          rw [errorBoundTheta_eq_fix, dite_eq_left_of_eq_true (eq_true ⟨j, rfl⟩)]
        rw [net.nodeSensitivity_output, gradient_squaredError, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, net.eval_apply, net.nodeValue_output_eq_weightedInSum x Λ ⟨j, rfl⟩,
          net.vertexHeight_output ⟨j, rfl⟩, zero_add, pow_one, hθ]
        have h1 : |2 * (net.weightedInSum x Λ (net.outputs j) - y j)| ≤
            2 * |net.weightedInSum x Λ (net.outputs j)| + 2 * |y j| := by
          rw [abs_mul, abs_of_nonneg zero_le_two, ← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two
        have hwsum := abs_weightedInSum_le net hM₀ Λ hx hbd (net.outputs j)
        have hyj : |y j| ≤ Ω := by
          have hnorm : |y j| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j
          exact hnorm.trans hy
        have hθ1 : 2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ) ≤
            max (2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) (2 * Ω) := le_max_left _ _
        have hθ2 : 2 * Ω ≤
            max (2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) (2 * Ω) := le_max_right _ _
        have hmul1 : 2 * (‖Λ‖ * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) ≤
            max (2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) (2 * Ω) * ‖Λ‖ := by
          calc 2 * (‖Λ‖ * M * Real.sqrt (inDegree net (net.outputs j) : ℝ))
              = (2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) * ‖Λ‖ := by ring
            _ ≤ max (2 * M * Real.sqrt (inDegree net (net.outputs j) : ℝ)) (2 * Ω) * ‖Λ‖ :=
                mul_le_mul_of_nonneg_right hθ1 (norm_nonneg Λ)
        linarith
      · have hθ : θ v = 2 * M * ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
            (fun _ ↦ θ w) (fun _ ↦ 0) := by
          dsimp only [θ]
          rw [errorBoundTheta_eq_fix, dite_eq_right_of_eq_false (eq_false hvOut)]
        rw [net.nodeSensitivity_of_notMem_outputs squaredError x Λ y hvOut, hθ]
        calc |∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
              (fun h ↦ net.nodeSensitivity squaredError x Λ y w *
                Λ (net.edgeEquiv ⟨(v, w), h⟩) * net.actDerivFactor x Λ w) (fun _ ↦ 0)|
            ≤ ∑ w : V, |@dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
                (fun h ↦ net.nodeSensitivity squaredError x Λ y w *
                  Λ (net.edgeEquiv ⟨(v, w), h⟩) * net.actDerivFactor x Λ w) (fun _ ↦ 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
                (fun _ ↦ 2 * M * θ w * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1)) (fun _ ↦ 0) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              by_cases hvw : net.graph.Adj v w
              · rw [dite_eq_left_of_eq_true (eq_true hvw), dite_eq_left_of_eq_true (eq_true hvw),
                  abs_mul, abs_mul]
                have hnotIn : w ∉ Set.range net.inputs := fun hwIn ↦
                  Digraph.isSource_iff.mp ((net.mem_range_inputs_iff).mp hwIn) v hvw
                have hact_w : |net.actDerivFactor x Λ w| ≤ M :=
                  abs_actDerivFactor_le_of_notMem_inputs net x Λ hbd hnotIn
                have hΛe : |Λ (net.edgeEquiv ⟨(v, w), hvw⟩)| ≤ ‖Λ‖ := by
                  simpa only [Real.norm_eq_abs] using
                    PiLp.norm_apply_le Λ (net.edgeEquiv ⟨(v, w), hvw⟩)
                have hθw_pos : 0 < θ w := errorBoundTheta_pos net hM_pos hΩ w
                have hprod1 : |net.nodeSensitivity squaredError x Λ y w| *
                    |Λ (net.edgeEquiv ⟨(v, w), hvw⟩)| * |net.actDerivFactor x Λ w| ≤
                    (θ w * (‖Λ‖ ^ (net.vertexHeight w + 1) + 1)) * ‖Λ‖ * M := by
                  refine mul_le_mul (mul_le_mul (ih w hvw) hΛe (abs_nonneg _) (by positivity))
                    hact_w (abs_nonneg _) (by positivity)
                have hpow := pow_add_one_mul_le (norm_nonneg Λ)
                  (net.vertexHeight_adj_add_one_le hvw)
                calc |net.nodeSensitivity squaredError x Λ y w| *
                      |Λ (net.edgeEquiv ⟨(v, w), hvw⟩)| * |net.actDerivFactor x Λ w|
                    ≤ M * θ w * ((‖Λ‖ ^ (net.vertexHeight w + 1) + 1) * ‖Λ‖) := by linarith
                  _ ≤ M * θ w * (2 * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1)) :=
                      mul_le_mul_of_nonneg_left hpow (mul_nonneg hM_pos.le hθw_pos.le)
                  _ = 2 * M * θ w * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1) := by ring
              · rw [dite_eq_right_of_eq_false (eq_false hvw),
                  dite_eq_right_of_eq_false (eq_false hvw), abs_zero]
          _ = (2 * M * ∑ w : V, @dite ℝ (net.graph.Adj v w) (Classical.propDecidable _)
                (fun _ ↦ θ w) (fun _ ↦ 0)) * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              by_cases hvw : net.graph.Adj v w
              · rw [dite_eq_left_of_eq_true (eq_true hvw), dite_eq_left_of_eq_true (eq_true hvw)]
              · simp only [dite_eq_right_of_eq_false (eq_false hvw), mul_zero, zero_mul]
  refine ⟨hsens, fun u v huv ↦ ?_⟩
  rw [net.backpropGrad_edgeEquiv squaredError x Λ y huv, abs_mul, abs_mul]
  have huOut : u ∉ Set.range net.outputs := fun hu ↦
    Digraph.isSink_iff.mp ((net.mem_range_outputs_iff).mp hu) v huv
  have hvIn : v ∉ Set.range net.inputs := fun hv ↦
    Digraph.isSource_iff.mp ((net.mem_range_inputs_iff).mp hv) u huv
  have hzu : |net.nodeValue x Λ u| ≤ M := abs_nodeValue_le_of_notMem_outputs net Λ hx hbd huOut
  have hactv : |net.actDerivFactor x Λ v| ≤ M :=
    abs_actDerivFactor_le_of_notMem_inputs net x Λ hbd hvIn
  have hθv_pos : 0 < θ v := errorBoundTheta_pos net hM_pos hΩ v
  calc |net.nodeSensitivity squaredError x Λ y v| * |net.nodeValue x Λ u| *
        |net.actDerivFactor x Λ v|
      ≤ (θ v * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1)) * M * M :=
        mul_le_mul (mul_le_mul (hsens v) hzu (abs_nonneg _) (by positivity)) hactv (abs_nonneg _)
          (by positivity)
    _ = M ^ 2 * θ v * (‖Λ‖ ^ (net.vertexHeight v + 1) + 1) := by ring

/-- Repaired `` (`main.tex`, L668–713): when all hidden activations of
an acyclic neural network are two-sided uniformly `C^1`-bounded and `g` is locally bounded, for
every `ρ > 0` there exists `Θ > 0` such that
`‖∇_Λ squaredError (net.eval x Λ) (g x)‖ ≤ Θ * (‖Λ‖ ^ net.height + 1)` whenever `‖x‖ ≤ ρ`. -/
theorem exists_grad_squaredError_bound (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g) :
    ∀ ρ > 0, ∃ Θ > 0,
      ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)),
        ‖x‖ ≤ ρ →
          ‖gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ‖ ≤
            Θ * (‖Λ‖ ^ net.height + 1) := by
  intro ρ hρ
  obtain ⟨hact_diff, -⟩ := (net.isTwoSidedC1Bounded_iff).mp hact
  obtain ⟨Ω, hΩ, hg_bd⟩ := (isLocallyBounded_iff g).mp hg ρ hρ
  obtain ⟨M, hM, θ, hθ_pos, hind⟩ :=
    net.exists_nodeSensitivity_and_backpropGrad_squaredError_bound hact ρ hΩ
  let S : ℝ := ∑ k : Fin edgeCount, θ (net.edgeEquiv.symm k).1.2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ (hθ_pos _).le
  let Θ : ℝ := 2 * M ^ 2 * S + 1
  refine ⟨Θ, by positivity, fun x Λ hx ↦ ?_⟩
  have hgrad_eq : gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ =
      net.backpropGrad squaredError x Λ (g x) :=
    net.gradient_eval_error hact_diff (hasGradientAt_squaredError _ _).differentiableAt
  rw [hgrad_eq]
  have hbd_edges := (hind x (g x) Λ hx (hg_bd x hx)).2
  calc ‖net.backpropGrad squaredError x Λ (g x)‖
      ≤ ∑ k : Fin edgeCount, |net.backpropGrad squaredError x Λ (g x) k| :=
        norm_euclidean_le_sum_abs _
    _ ≤ ∑ k : Fin edgeCount,
          2 * M ^ 2 * θ (net.edgeEquiv.symm k).1.2 * (‖Λ‖ ^ net.height + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let e := net.edgeEquiv.symm k
        have hk : k = net.edgeEquiv ⟨(e.1.1, e.1.2), e.2⟩ := (Equiv.apply_symm_apply _ k).symm
        have he_bd : |net.backpropGrad squaredError x Λ (g x) k| ≤
            M ^ 2 * θ e.1.2 * (‖Λ‖ ^ (net.vertexHeight e.1.2 + 1) + 1) := by
          conv_lhs => rw [hk]
          exact hbd_edges e.1.1 e.1.2 e.2
        have hht : net.vertexHeight e.1.2 + 1 ≤ net.height :=
          (net.vertexHeight_adj_add_one_le e.2).trans (net.vertexHeight_le_height e.1.1)
        have hpow := pow_add_one_le_pow_add_two (norm_nonneg Λ) hht
        have hcoeff_nn : 0 ≤ M ^ 2 * θ e.1.2 := mul_nonneg (sq_nonneg M) (hθ_pos e.1.2).le
        calc |net.backpropGrad squaredError x Λ (g x) k|
            ≤ M ^ 2 * θ e.1.2 * (2 * (‖Λ‖ ^ net.height + 1)) :=
              he_bd.trans (mul_le_mul_of_nonneg_left hpow hcoeff_nn)
          _ = 2 * M ^ 2 * θ e.1.2 * (‖Λ‖ ^ net.height + 1) := by ring
    _ = (2 * M ^ 2 * S) * (‖Λ‖ ^ net.height + 1) := by
        dsimp only [S]
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ Θ * (‖Λ‖ ^ net.height + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [Θ]
        linarith

end ErrorBound

section SampleAdequate

variable {V : Type*} [Fintype V] [DecidableEq V] {nIn nOut edgeCount : ℕ}

private lemma isAdequateAugmentation_of_dominance (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    {α : EuclideanSpace ℝ (Fin edgeCount) → ℝ}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    (hα_diff : Differentiable ℝ α)
    (hα_lip : ∀ r > 0, ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin edgeCount),
      ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r → ‖gradient α Λ - gradient α Λ'‖ ≤ c * ‖Λ - Λ'‖)
    (hα_dom : ∀ Θ > 0, ∃ R > 0, ∀ Λ : EuclideanSpace ℝ (Fin edgeCount),
      R ≤ ‖Λ‖ → Θ * ‖Λ‖ * (‖Λ‖ ^ net.height + 1) ≤ ⟪Λ, gradient α Λ⟫_ℝ) :
    IsAdequateAugmentation squaredError net.eval g α := by
  rw [isAdequateAugmentation_iff]
  obtain ⟨hact_diff, -⟩ := (net.isTwoSidedC1Bounded_iff).mp hact
  refine ⟨hα_diff, hα_lip, fun ρ hρ ↦ ?_⟩
  obtain ⟨Θ, hΘ, hgrad_bd⟩ := net.exists_grad_squaredError_bound hact hg ρ hρ
  obtain ⟨R, hR, hdom⟩ := hα_dom Θ hΘ
  refine ⟨R, hR, fun x Λ hx hΛ ↦ ?_⟩
  let gE := gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ
  have hgE : HasFDerivAt (fun Λ' ↦ squaredError (net.eval x Λ') (g x))
      (InnerProductSpace.toDual ℝ _ gE) Λ :=
    hasGradientAt_iff_hasFDerivAt.mp
      ((net.hasGradientAt_eval_error hact_diff
        (hasGradientAt_squaredError _ _).differentiableAt).differentiableAt.hasGradientAt)
  have hgα : HasFDerivAt α (InnerProductSpace.toDual ℝ _ (gradient α Λ)) Λ :=
    hasGradientAt_iff_hasFDerivAt.mp (hα_diff Λ).hasGradientAt
  have hsum : HasGradientAt (fun Λ' ↦ squaredError (net.eval x Λ') (g x) + α Λ')
      (gE + gradient α Λ) Λ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hgE.add hgα
  rw [hsum.gradient, inner_add_right]
  have hcs : -⟪Λ, gE⟫_ℝ ≤ ‖Λ‖ * ‖gE‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm Λ gE)
  have herr : ‖Λ‖ * ‖gE‖ ≤ Θ * ‖Λ‖ * (‖Λ‖ ^ net.height + 1) := by
    calc ‖Λ‖ * ‖gE‖ ≤ ‖Λ‖ * (Θ * (‖Λ‖ ^ net.height + 1)) :=
          mul_le_mul_of_nonneg_left (hgrad_bd x Λ hx) (norm_nonneg Λ)
      _ = Θ * ‖Λ‖ * (‖Λ‖ ^ net.height + 1) := by ring
  have hα_ge := hdom Λ hΛ
  linarith

private lemma two_le_or_subsingleton_of_height_add_one_lt
    (net : AcyclicNetwork V nIn nOut edgeCount) {t : ℝ} (ht : (net.height : ℝ) + 1 < t) :
    2 ≤ t ∨ (Subsingleton (EuclideanSpace ℝ (Fin edgeCount)) ∧ 1 < t) := by
  have ht1 : 1 < t := by linarith [show (0 : ℝ) ≤ net.height from Nat.cast_nonneg net.height]
  rcases Nat.eq_zero_or_pos edgeCount with rfl | hpos
  · exact Or.inr ⟨inferInstance, ht1⟩
  · have h1 : (1 : ℝ) ≤ (net.height : ℝ) :=
      Nat.one_le_cast.mpr (net.one_le_height_of_edgeCount_pos hpos)
    exact Or.inl (by linarith)

/-- Repaired `` Part (1) (`main.tex`, L718): `radialPowerAug δ t`
(`α₁(Λ) = δ * ‖Λ‖ ^ t`) is an adequate augmentation for `squaredError` on `net` whenever `0 < δ`,
`(net.height : ℝ) + 1 < t`, `net.IsTwoSidedC1Bounded`, and `IsLocallyBounded g`. -/
theorem isAdequateAugmentation_radialPowerAug (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    {δ t : ℝ} (hδ : 0 < δ) (ht : (net.height : ℝ) + 1 < t) :
    IsAdequateAugmentation squaredError net.eval g (radialPowerAug δ t) := by
  have ht1 : 1 < t := by linarith [show (0 : ℝ) ≤ net.height from Nat.cast_nonneg net.height]
  have hlip_cond := two_le_or_subsingleton_of_height_add_one_lt net ht
  exact isAdequateAugmentation_of_dominance net hact hg
    (differentiable_radialPowerAug δ ht1)
    (fun _ hr' ↦ exists_lipschitz_closedBall_gradient_radialPowerAug δ hlip_cond hr')
    (fun _ hΘ ↦ exists_radialDominance_gradient_radialPowerAug hδ net.height ht hΘ)

/-- Repaired `` Part (2) (`main.tex`, L719): `hingePowerAug δ r t` is an
adequate augmentation for `squaredError` on `net` whenever `0 < δ`, `0 < r`,
`(net.height : ℝ) + 1 < t`, `net.IsTwoSidedC1Bounded`, and `IsLocallyBounded g`. -/
theorem isAdequateAugmentation_hingePowerAug (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    {δ r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : (net.height : ℝ) + 1 < t) :
    IsAdequateAugmentation squaredError net.eval g (hingePowerAug δ r t) := by
  have ht1 : 1 < t := by linarith [show (0 : ℝ) ≤ net.height from Nat.cast_nonneg net.height]
  have hlip_cond := two_le_or_subsingleton_of_height_add_one_lt net ht
  exact isAdequateAugmentation_of_dominance net hact hg
    (differentiable_hingePowerAug δ hr ht1)
    (fun _ hr' ↦ exists_lipschitz_closedBall_gradient_hingePowerAug δ hr hlip_cond hr')
    (fun _ hΘ ↦ exists_radialDominance_gradient_hingePowerAug hδ hr net.height ht hΘ)

/-- Repaired `` Part (3) (`main.tex`, L720): `expTaylorAug r q` is an
adequate augmentation for `squaredError` on `net` whenever `0 < r`, `1 ≤ q`,
`net.IsTwoSidedC1Bounded`, and `IsLocallyBounded g`. -/
theorem isAdequateAugmentation_expTaylorAug (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    {r : ℝ} {q : ℕ} (hr : 0 < r) (hq : 1 ≤ q) :
    IsAdequateAugmentation squaredError net.eval g (expTaylorAug r q) :=
  isAdequateAugmentation_of_dominance net hact hg
    (differentiable_expTaylorAug hr hq)
    (fun _ hr' ↦ exists_lipschitz_closedBall_gradient_expTaylorAug hr hq hr')
    (fun _ hΘ ↦ exists_radialDominance_gradient_expTaylorAug hr hq net.height hΘ)

private noncomputable def ballTrunc {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  @ite _ (x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) (Classical.propDecidable _) (g x) 0

private lemma ballTrunc_eq_of_mem {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :
    ballTrunc g ρ x = g x := by
  classical
  dsimp only [ballTrunc]
  exact ite_eq_left_iff.mpr fun hnx ↦ False.elim (hnx hx)

private lemma isLocallyBounded_ballTrunc {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ, ‖g x‖ ≤ G) :
    IsLocallyBounded (ballTrunc g ρ) := by
  classical
  rw [isLocallyBounded_iff]
  intro ρ' _
  refine ⟨max G 0 + 1, by positivity, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ
  · rw [ballTrunc_eq_of_mem g ρ hx]
    exact (hg x hx).trans ((le_max_left G 0).trans (by linarith))
  · have hzero : ballTrunc g ρ x = 0 := by
      dsimp only [ballTrunc]
      exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx hmem)
    rw [hzero, norm_zero]
    positivity

/-- Ball-localized adequacy corollary for `radialPowerAug δ t`: if `g` is bounded by `G` on
`Metric.ball 0 ρ`, `0 < δ`, `(net.height : ℝ) + 1 < t`, and `net.IsTwoSidedC1Bounded`, then
`radialPowerAug δ t` satisfies `IsAdequateAugmentationOn` on `Metric.ball 0 ρ`. -/
theorem isAdequateAugmentationOn_radialPowerAug (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin nIn)) ρ, ‖g x‖ ≤ G)
    {δ t : ℝ} (hδ : 0 < δ) (ht : (net.height : ℝ) + 1 < t) :
    IsAdequateAugmentationOn squaredError net.eval g (radialPowerAug δ t) ρ := by
  have htrunc := (net.isAdequateAugmentation_radialPowerAug hact
    (isLocallyBounded_ballTrunc g ρ G hg) hδ ht).isAdequateAugmentationOn ρ
  exact (IsAdequateAugmentationOn.congr_ball fun x hx ↦ ballTrunc_eq_of_mem g ρ hx).mp htrunc

/-- Ball-localized adequacy corollary for `hingePowerAug δ r t`: if `g` is bounded by `G` on
`Metric.ball 0 ρ`, `0 < δ`, `0 < r`, `(net.height : ℝ) + 1 < t`, and `net.IsTwoSidedC1Bounded`,
then `hingePowerAug δ r t` satisfies `IsAdequateAugmentationOn` on `Metric.ball 0 ρ`. -/
theorem isAdequateAugmentationOn_hingePowerAug (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin nIn)) ρ, ‖g x‖ ≤ G)
    {δ r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : (net.height : ℝ) + 1 < t) :
    IsAdequateAugmentationOn squaredError net.eval g (hingePowerAug δ r t) ρ := by
  have htrunc := (net.isAdequateAugmentation_hingePowerAug hact
    (isLocallyBounded_ballTrunc g ρ G hg) hδ hr ht).isAdequateAugmentationOn ρ
  exact (IsAdequateAugmentationOn.congr_ball fun x hx ↦ ballTrunc_eq_of_mem g ρ hx).mp htrunc

/-- Ball-localized adequacy corollary for `expTaylorAug r q`: if `g` is bounded by `G` on
`Metric.ball 0 ρ`, `0 < r`, `1 ≤ q`, and `net.IsTwoSidedC1Bounded`, then `expTaylorAug r q`
satisfies `IsAdequateAugmentationOn` on `Metric.ball 0 ρ`. -/
theorem isAdequateAugmentationOn_expTaylorAug (net : AcyclicNetwork V nIn nOut edgeCount)
    {g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)}
    (hact : net.IsTwoSidedC1Bounded) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin nIn)) ρ, ‖g x‖ ≤ G)
    {r : ℝ} {q : ℕ} (hr : 0 < r) (hq : 1 ≤ q) :
    IsAdequateAugmentationOn squaredError net.eval g (expTaylorAug r q) ρ := by
  have htrunc := (net.isAdequateAugmentation_expTaylorAug hact
    (isLocallyBounded_ballTrunc g ρ G hg) hr hq).isAdequateAugmentationOn ρ
  exact (IsAdequateAugmentationOn.congr_ball fun x hx ↦ ballTrunc_eq_of_mem g ρ hx).mp htrunc

end SampleAdequate

section Witnesses

private lemma ofChain_sin_isTwoSidedC1Bounded (l : ℕ) :
    (ofChain l (fun _ ↦ Real.sin)).IsTwoSidedC1Bounded := by
  rw [isTwoSidedC1Bounded_iff]
  refine ⟨fun v hv ↦ ?_, 1, zero_lt_one, fun v hv t ↦ ?_⟩
  · rw [ofChain_hiddenVertices] at hv
    rw [ofChain_act, dite_eq_left_of_eq_true (eq_true hv)]
    exact Real.differentiable_sin
  · rw [ofChain_hiddenVertices] at hv
    rw [ofChain_act, dite_eq_left_of_eq_true (eq_true hv), Real.deriv_sin]
    exact ⟨Real.abs_sin_le_one t, Real.abs_cos_le_one t⟩

/-- Unconditional non-degenerate joint-satisfiability witness for
`AcyclicNetwork.exists_grad_squaredError_bound`: the 1-hidden-layer sinusoidal chain network
`ofChain 1 (fun _ ↦ Real.sin)` and constant non-zero target `g x = e₀` satisfy all hypotheses
and the polynomial gradient bound conclusion. -/
theorem exists_grad_squaredError_bound_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (nIn nOut edgeCount : ℕ)
      (net : AcyclicNetwork V nIn nOut edgeCount)
      (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut)),
      net.hiddenVertices.Nonempty ∧
      g ≠ 0 ∧
      net.IsTwoSidedC1Bounded ∧
      IsLocallyBounded g ∧
      ∀ ρ > 0, ∃ Θ > 0,
        ∀ (x : EuclideanSpace ℝ (Fin nIn)) (Λ : EuclideanSpace ℝ (Fin edgeCount)),
          ‖x‖ ≤ ρ →
            ‖gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ‖ ≤
              Θ * (‖Λ‖ ^ net.height + 1) := by
  let net := ofChain 1 (fun _ ↦ Real.sin)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hhid : net.hiddenVertices.Nonempty :=
    ⟨⟨1, by omega⟩, (ofChain_hiddenVertices 1 _ _).2 ⟨by decide, by decide⟩⟩
  have hg_ne : g ≠ 0 := by
    intro h
    have h0 := congrArg (fun f ↦ f 0 0) h
    simp [g] at h0
  have hact : net.IsTwoSidedC1Bounded := ofChain_sin_isTwoSidedC1Bounded 1
  have hg_bd : IsLocallyBounded g :=
    (isLocallyBounded_iff g).mpr fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp [g]⟩
  exact ⟨Fin 3, inferInstance, inferInstance, 1, 1, 2, net, g, hhid, hg_ne, hact, hg_bd,
    net.exists_grad_squaredError_bound hact hg_bd⟩

/-- Unconditional non-degenerate joint-satisfiability witness for the three ball-localized
sample adequacy corollaries (`isAdequateAugmentationOn_radialPowerAug`,
`isAdequateAugmentationOn_hingePowerAug`, and `isAdequateAugmentationOn_expTaylorAug`) on a
non-trivial acyclic network with a hidden vertex and non-zero target `g`. -/
theorem exists_sample_aa_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (nIn nOut edgeCount : ℕ)
      (net : AcyclicNetwork V nIn nOut edgeCount)
      (g : EuclideanSpace ℝ (Fin nIn) → EuclideanSpace ℝ (Fin nOut))
      (k : ℕ) (m μ c ρ G : ℝ),
      net.hiddenVertices.Nonempty ∧
      g ≠ 0 ∧
      1 ≤ k ∧
      (2 : ℝ) ≤ m ∧
      0 < μ ∧
      0 < c ∧
      0 < ρ ∧
      0 < G ∧
      net.IsTwoSidedC1Bounded ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin nIn)) ρ, ‖g x‖ ≤ G) ∧
      IsAdequateAugmentationOn squaredError net.eval g (radialPowerAug c m) ρ ∧
      IsAdequateAugmentationOn squaredError net.eval g (hingePowerAug c μ m) ρ ∧
      IsAdequateAugmentationOn squaredError net.eval g (expTaylorAug μ k) ρ := by
  let net := ofChain 1 (fun _ ↦ Real.sin)
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hhid : net.hiddenVertices.Nonempty :=
    ⟨⟨1, by omega⟩, (ofChain_hiddenVertices 1 _ _).2 ⟨by decide, by decide⟩⟩
  have hg_ne : g ≠ 0 := by
    intro h
    have h0 := congrArg (fun f ↦ f 0 0) h
    simp [g] at h0
  have hact : net.IsTwoSidedC1Bounded := ofChain_sin_isTwoSidedC1Bounded 1
  have hg_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖g x‖ ≤ 1 := fun _ _ ↦ by
    simp [g]
  have hm_ht : (net.height : ℝ) + 1 < (4 : ℝ) := by
    have hht : net.height = 2 := ofChain_height 1 _
    rw [hht]
    norm_num
  exact ⟨Fin 3, inferInstance, inferInstance, 1, 1, 2, net, g, 1, 4, 1, 1, 1, 1,
    hhid, hg_ne, le_rfl, by norm_num, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    hact, hg_ball,
    net.isAdequateAugmentationOn_radialPowerAug hact 1 1 hg_ball zero_lt_one hm_ht,
    net.isAdequateAugmentationOn_hingePowerAug hact 1 1 hg_ball zero_lt_one zero_lt_one hm_ht,
    net.isAdequateAugmentationOn_expTaylorAug hact 1 1 hg_ball zero_lt_one le_rfl⟩

end Witnesses

end AcyclicNetwork

end Papers.arxiv_2104_00539
