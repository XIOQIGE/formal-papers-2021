module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Mirzapour, Andrzej Cegielski, Tommy
   Elfving, "Convergence and Semi-convergence of a class of constrained block iterative
   methods", arXiv:2111.00344, https://arxiv.org/abs/2111.00344. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00344.CuttersAndAveraging
public import Papers.arxiv_2111_00344.Defs

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import PaperLib.Optimization.QuasiFejer.MetricSubregularity
import PaperLib.Optimization.QuasiFejer.QuasiFejer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of the Block Split Feasibility Problem Algorithm

Formalization under standard Lean axioms of Section 2.2 of `arXiv:2111.00344` ("Convergence and
Semi-convergence of a Class of Constrained Block Iterative Methods", Mahdi Mirzapour, Andrzej
Cegielski, Tommy Elfving):

- Weak convergence of `blockSFPSeq` under repaired almost cyclic control `IsAlmostCyclicControl`
  (`t-1`, `Final-black.tex:732-738`), proved directly from Fejér monotonicity, summability of
  half-step residuals, and Opial's weak cluster-point principle without external `[CRZ18]` axioms.
- Concrete counterexample showing that the literal `\subseteq I` control condition
  `IsAlmostCyclicControlLiteral` (`Final-black.tex:728`) fails both weak convergence (`t-1`) and
  polyhedral linear convergence (`t-2`).
- Cyclic-control CQ specialization (`e-xk-CQ`, `Final-black.tex:775-784`) for metric projections
  onto closed convex sets `C_i` and `Q_i`.
- Geometric linear convergence (`t-2`, `Final-black.tex:814-820`) for polyhedral `C_i`,
  singleton `Q_i = {b_i}`, and finite-dimensional targets `H₀ i` via uniform linear regularity of
  `blockSFPOp`, infinite-dimensional Hoffman error bounds, and block-step `infDist` contraction.

## Source correspondence

- `Final-black.tex:371-373, 726-728`: `isAlmostCyclicControl_cyclicControl`
- `Final-black.tex:732-738` (Theorem `t-1`):
  `blockSFPSeq_tendsto_toWeakSpace_of_isAlmostCyclicControl`
- `Final-black.tex:728` (literal `\subseteq I` control discrepancy):
  `exists_not_tendsto_of_isAlmostCyclicControlLiteral`
- `Final-black.tex:775-784` (Corollary `e-xk-CQ`): `blockSFPSeq_cq_tendsto_toWeakSpace`
- `Final-black.tex:814-820` (Theorem `t-2`): `blockSFPSeq_linear_convergence`

## Source discrepancies

- `Final-black.tex:728` writes `\{i_{k+1}, ..., i_{k+s}\} \subseteq I` instead of `= I` in the
  definition of almost cyclic control; `exists_not_tendsto_of_isAlmostCyclicControlLiteral` shows
  that the literal `\subseteq I` condition allows a stationary non-convergent sequence `idx ≡ 0`
  satisfying all remaining hypotheses of Theorems `t-1` and `t-2`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2111_00344

open MonotoneOperator

/-! ### Control Lemmas and Helper Equivalences -/

section ControlHelpers

/-- Cyclic control `cyclicControl p k = k mod p` (`[NeZero p]`) is almost cyclic with window
length `s = p`. -/
theorem isAlmostCyclicControl_cyclicControl (p : ℕ) [NeZero p] :
    IsAlmostCyclicControl (cyclicControl p) p := by
  refine isAlmostCyclicControl_iff.mpr ⟨le_rfl, fun k i ↦ ?_⟩
  have hp : 0 < p := NeZero.pos p
  let d : ℕ := (i.val + p - (k + 1) % p) % p
  refine ⟨k + 1 + d, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, ?_⟩, ?_⟩
  · have hd : d < p := Nat.mod_lt _ hp
    omega
  · apply Fin.ext
    rw [cyclicControl_val]
    have hk_lt : (k + 1) % p < p := Nat.mod_lt _ hp
    have hi_lt : i.val < p := i.isLt
    have hmod_sum :
        (k + 1 + d) % p = ((k + 1) % p + (i.val + p - (k + 1) % p)) % p := by
      dsimp only [d]
      rw [Nat.add_mod (k + 1), Nat.mod_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
    have hsum : (k + 1) % p + (i.val + p - (k + 1) % p) = i.val + p := by omega
    rw [hmod_sum, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]

/-- Pointwise equality between `blockSFPSeq` using singleton projections `nearestPointProj {b i}`
and constant operators `fun _ ↦ b i`. -/
theorem blockSFPSeq_nearestPointProj_singleton {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    (b : ∀ i, H₀ i) (U : ι → H → H) (A : ∀ i, H →L[ℝ] H₀ i)
    (idx : ℕ → ι) (lam mu : ℕ → ℝ) (x₀ : H) :
    blockSFPSeq (fun i ↦ Metric.nearestPointProj {b i}) U A idx lam mu x₀ =
      blockSFPSeq (fun i _ ↦ b i) U A idx lam mu x₀ := by
  have hS : (fun i ↦ Metric.nearestPointProj {b i}) = fun i _ ↦ b i :=
    funext fun i ↦ funext fun y ↦ nearestPointProj_singleton (b i) y
  rw [hS]

end ControlHelpers

/-! ### Fejér Monotonicity, Residuals, and Cluster Points for Block-SFP -/

section BlockSFPAnalysis

private lemma norm_add_dist_walk_le {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (k₀ : ℕ) :
    ∀ d : ℕ, ‖x (k₀ + d) - x k₀‖ ≤ ∑ m ∈ Finset.range d, ‖x (k₀ + m + 1) - x (k₀ + m)‖
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    calc ‖x (k₀ + d + 1) - x k₀‖
        = ‖(x (k₀ + d + 1) - x (k₀ + d)) + (x (k₀ + d) - x k₀)‖ := by abel_nf
      _ ≤ ‖x (k₀ + d + 1) - x (k₀ + d)‖ + ‖x (k₀ + d) - x k₀‖ := norm_add_le _ _
      _ ≤ ‖x (k₀ + d + 1) - x (k₀ + d)‖ +
            ∑ m ∈ Finset.range d, ‖x (k₀ + m + 1) - x (k₀ + m)‖ :=
          add_le_add le_rfl (norm_add_dist_walk_le x k₀ d)
      _ = ∑ m ∈ Finset.range d, ‖x (k₀ + m + 1) - x (k₀ + m)‖ +
            ‖x (k₀ + d + 1) - x (k₀ + d)‖ := add_comm _ _

private lemma blockSFP_halfStep_sq_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : ι → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hU : ∀ i, IsCutter (U i)) (hA : ∀ i, A i ≠ 0)
    (hne : ∀ i, (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty)
    {ε lam mu : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc ε (2 - ε)) (hmu : mu ∈ Set.Icc ε (2 - ε))
    (i : ι) (x z : H)
    (hz : z ∈ Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)) :
    let y : H := krasnoselskiiAvg lam (landweberOp (S i) (A i)) x
    ‖blockSFPOp S U A lam mu i x - z‖ ^ 2 +
        (ε / (2 - ε)) * (‖x - y‖ ^ 2 + ‖y - blockSFPOp S U A lam mu i x‖ ^ 2) ≤
      ‖x - z‖ ^ 2 := by
  intro y
  have hε0 : 0 < ε := hε.1
  have hlam0 : 0 < lam := lt_of_lt_of_le hε0 hlam.1
  have hmu0 : 0 < mu := lt_of_lt_of_le hε0 hmu.1
  have hTi_cutter : IsCutter (landweberOp (S i) (A i)) :=
    isCutter_landweberOp (hS i) (hA i) ⟨(hne i).some, (hne i).some_mem.2⟩
  have hTi_sqne :
      IsStronglyQuasiNonexpansive (ε / (2 - ε))
        (krasnoselskiiAvg lam (landweberOp (S i) (A i))) :=
    (hTi_cutter.isStronglyQuasiNonexpansive_krasnoselskiiAvg hlam0).mono
      (div_le_div₀ (by linarith [hlam.2]) (by linarith [hlam.2]) hlam0 hlam.2)
  have hUi_sqne : IsStronglyQuasiNonexpansive (ε / (2 - ε)) (krasnoselskiiAvg mu (U i)) :=
    ((hU i).isStronglyQuasiNonexpansive_krasnoselskiiAvg hmu0).mono
      (div_le_div₀ (by linarith [hmu.2]) (by linarith [hmu.2]) hmu0 hmu.2)
  have hzT : z ∈ Function.fixedPoints (krasnoselskiiAvg lam (landweberOp (S i) (A i))) := by
    rw [fixedPoints_krasnoselskiiAvg hlam0.ne',
      fixedPoints_landweberOp (hS i) (hA i) ⟨(hne i).some, (hne i).some_mem.2⟩]
    exact hz.2
  have hzU : z ∈ Function.fixedPoints (krasnoselskiiAvg mu (U i)) := by
    rw [fixedPoints_krasnoselskiiAvg hmu0.ne']
    exact hz.1
  have h1 := (isStronglyQuasiNonexpansive_iff.mp hTi_sqne) x z hzT
  have h2 := (isStronglyQuasiNonexpansive_iff.mp hUi_sqne) y z hzU
  rw [blockSFPOp_apply]
  change ‖krasnoselskiiAvg mu (U i) y - z‖ ^ 2 +
      ε / (2 - ε) * (‖x - y‖ ^ 2 + ‖y - krasnoselskiiAvg mu (U i) y‖ ^ 2) ≤ ‖x - z‖ ^ 2
  linarith

private lemma blockSFPSeq_isFejerMonotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : ι → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hU : ∀ i, IsCutter (U i)) (hA : ∀ i, A i ≠ 0)
    (hne : ((⋂ i, Function.fixedPoints (U i)) ∩
      (⋂ i, A i ⁻¹' Function.fixedPoints (S i))).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {lam mu : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hmu : ∀ k, mu k ∈ Set.Icc ε (2 - ε))
    (idx : ℕ → ι) (x₀ : H) :
    Metric.IsFejerMonotone
      ((⋂ i, Function.fixedPoints (U i)) ∩ (⋂ i, A i ⁻¹' Function.fixedPoints (S i)))
      (blockSFPSeq S U A idx lam mu x₀) := by
  obtain ⟨z₀, hz₀⟩ := id hne
  have hne_i (i : ι) :
      (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty :=
    ⟨z₀, Set.mem_iInter.mp hz₀.1 i, Set.mem_iInter.mp hz₀.2 i⟩
  rw [Metric.isFejerMonotone_iff]
  intro z hz k
  have hz_k :
      z ∈ Function.fixedPoints (U (idx k)) ∩ A (idx k) ⁻¹' Function.fixedPoints (S (idx k)) :=
    ⟨Set.mem_iInter.mp hz.1 (idx k), Set.mem_iInter.mp hz.2 (idx k)⟩
  have hlam0 : 0 < lam k := lt_of_lt_of_le hε.1 (hlam k).1
  have hlam2 : lam k < 2 := lt_of_le_of_lt (hlam k).2 (by linarith [hε.1])
  have hmu0 : 0 < mu k := lt_of_lt_of_le hε.1 (hmu k).1
  have hmu2 : mu k < 2 := lt_of_le_of_lt (hmu k).2 (by linarith [hε.1])
  have hsqne := isStronglyQuasiNonexpansive_blockSFPOp_of_mem_Icc hS hU hA hne_i hε.1 hε.2
    (hlam k) (hmu k) (idx k)
  have hfix :
      z ∈ Function.fixedPoints (blockSFPOp S U A (lam k) (mu k) (idx k)) := by
    rw [fixedPoints_blockSFPOp hS hU hA hne_i hlam0 hlam2 hmu0 hmu2]
    exact hz_k
  have hstep := (isStronglyQuasiNonexpansive_iff.mp hsqne)
    (blockSFPSeq S U A idx lam mu x₀ k) z hfix
  have hρ : 0 ≤ ε / (4 - 2 * ε) := div_nonneg hε.1.le (by linarith [hε.2])
  have hsq : ‖blockSFPSeq S U A idx lam mu x₀ (k + 1) - z‖ ^ 2 ≤
      ‖blockSFPSeq S U A idx lam mu x₀ k - z‖ ^ 2 := by
    rw [blockSFPSeq_succ]
    linarith [mul_nonneg hρ (sq_nonneg
      ‖blockSFPSeq S U A idx lam mu x₀ k -
        blockSFPOp S U A (lam k) (mu k) (idx k) (blockSFPSeq S U A idx lam mu x₀ k)‖)]
  rw [dist_eq_norm, dist_eq_norm]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma blockSFPSeq_tendsto_residuals {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {H₀ : ι → Type*}
    [∀ i, NormedAddCommGroup (H₀ i)] [∀ i, InnerProductSpace ℝ (H₀ i)]
    [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : ι → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hU : ∀ i, IsCutter (U i)) (hA : ∀ i, A i ≠ 0)
    (hne : ((⋂ i, Function.fixedPoints (U i)) ∩
      (⋂ i, A i ⁻¹' Function.fixedPoints (S i))).Nonempty)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {lam mu : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hmu : ∀ k, mu k ∈ Set.Icc ε (2 - ε))
    (idx : ℕ → ι) (x₀ : H) :
    let x := blockSFPSeq S U A idx lam mu x₀
    let y := fun k ↦ krasnoselskiiAvg (lam k) (landweberOp (S (idx k)) (A (idx k))) (x k)
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖landweberOp (S (idx k)) (A (idx k)) (x k) - x k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖U (idx k) (y k) - y k‖) atTop (𝓝 0) := by
  intro x y
  obtain ⟨z₀, hz₀⟩ := id hne
  have hne_i (i : ι) :
      (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty :=
    ⟨z₀, Set.mem_iInter.mp hz₀.1 i, Set.mem_iInter.mp hz₀.2 i⟩
  let α : ℝ := ε / (2 - ε)
  have hα_pos : 0 < α := div_pos hε.1 (by linarith [hε.2])
  have hdesc : ∀ k : ℕ,
      ‖x (k + 1) - z₀‖ ^ 2 ≤
        ‖x k - z₀‖ ^ 2 - α * (‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2) + 0 := by
    intro k
    have hz_k : z₀ ∈
        Function.fixedPoints (U (idx k)) ∩ A (idx k) ⁻¹' Function.fixedPoints (S (idx k)) :=
      ⟨Set.mem_iInter.mp hz₀.1 (idx k), Set.mem_iInter.mp hz₀.2 (idx k)⟩
    have hstep := blockSFP_halfStep_sq_le hS hU hA hne_i hε (hlam k) (hmu k) (idx k) (x k) z₀ hz_k
    dsimp only at hstep
    rw [← blockSFPSeq_succ S U A idx lam mu x₀ k] at hstep
    change ‖x (k + 1) - z₀‖ ^ 2 + α * (‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2) ≤
      ‖x k - z₀‖ ^ 2 at hstep
    linarith
  have hqf := quasi_fejer_additive
    (u := fun k ↦ ‖x k - z₀‖ ^ 2)
    (b := fun k ↦ α * (‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2))
    (ε := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _)
    (fun _ ↦ mul_nonneg hα_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun _ ↦ le_rfl) hdesc summable_zero
  have hb_zero := hqf.2.1
  have hxy_zero : Tendsto (fun k ↦ ‖y k - x k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖y k - x k‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [zero_div] using hb_zero.div_const α)
      rw [norm_sub_rev (y k) (x k)]
      have hle : ‖x k - y k‖ ^ 2 ≤ ‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      calc ‖x k - y k‖ ^ 2
          ≤ ‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2 := hle
        _ = α * (‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2) / α := by
            field_simp [hα_pos.ne']
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hyx_zero : Tendsto (fun k ↦ ‖x (k + 1) - y k‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖x (k + 1) - y k‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa only [zero_div] using hb_zero.div_const α)
      rw [norm_sub_rev (x (k + 1)) (y k)]
      have hle : ‖y k - x (k + 1)‖ ^ 2 ≤ ‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      calc ‖y k - x (k + 1)‖ ^ 2
          ≤ ‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2 := hle
        _ = α * (‖x k - y k‖ ^ 2 + ‖y k - x (k + 1)‖ ^ 2) / α := by
            field_simp [hα_pos.ne']
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hstep_zero : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [add_zero] using hyx_zero.add hxy_zero)
    calc ‖x (k + 1) - x k‖ = ‖(x (k + 1) - y k) + (y k - x k)‖ := by abel_nf
      _ ≤ ‖x (k + 1) - y k‖ + ‖y k - x k‖ := norm_add_le _ _
  have hT_zero : Tendsto (fun k ↦ ‖landweberOp (S (idx k)) (A (idx k)) (x k) - x k‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hxy_zero.div_const ε)
    have hlam_pos : 0 < lam k := lt_of_lt_of_le hε.1 (hlam k).1
    have hyk : ‖y k - x k‖ = lam k * ‖landweberOp (S (idx k)) (A (idx k)) (x k) - x k‖ := by
      dsimp only [y]
      rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hε_le := mul_le_mul_of_nonneg_right (hlam k).1
      (norm_nonneg (landweberOp (S (idx k)) (A (idx k)) (x k) - x k))
    rw [← hyk] at hε_le
    exact (le_div_iff₀' hε.1).mpr hε_le
  have hU_zero : Tendsto (fun k ↦ ‖U (idx k) (y k) - y k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_div] using hyx_zero.div_const ε)
    have hmu_pos : 0 < mu k := lt_of_lt_of_le hε.1 (hmu k).1
    have hxk1 : ‖x (k + 1) - y k‖ = mu k * ‖U (idx k) (y k) - y k‖ := by
      dsimp only [x, y]
      rw [blockSFPSeq_succ, blockSFPOp_apply, krasnoselskiiAvg_sub_self, norm_smul,
        Real.norm_of_nonneg hmu_pos.le]
    have hε_le := mul_le_mul_of_nonneg_right (hmu k).1 (norm_nonneg (U (idx k) (y k) - y k))
    rw [← hxk1] at hε_le
    exact (le_div_iff₀' hε.1).mpr hε_le
  exact ⟨hstep_zero, hxy_zero, hT_zero, hU_zero⟩

end BlockSFPAnalysis

/-! ### Weak Convergence (`t-1`), Literal-Control Counterexample, and CQ Corollary (`e-xk-CQ`) -/

section WeakConvergence

/-- **Theorem `t-1`** (`Final-black.tex:732-738`): under weakly regular cutters `S_i`, `U_i`,
nonzero bounded linear operators `A_i`, relaxation parameters `λ_k, μ_k ∈ [ε, 2 - ε]` for
`ε ∈ (0, 1)`, and repaired almost cyclic control `IsAlmostCyclicControl idx s`, the block-SFP
sequence converges weakly to a unique common solution `xStar ∈ Ω`. -/
theorem blockSFPSeq_tendsto_toWeakSpace_of_isAlmostCyclicControl
    {p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {H₀ : Fin p → Type*} [∀ i, NormedAddCommGroup (H₀ i)]
    [∀ i, InnerProductSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)]
    {S : ∀ i, H₀ i → H₀ i} {U : Fin p → H → H} {A : ∀ i, H →L[ℝ] H₀ i}
    (hS : ∀ i, IsCutter (S i)) (hS_demi : ∀ i, IsWeaklyDemiclosedAtZero (S i))
    (hU : ∀ i, IsCutter (U i)) (hU_demi : ∀ i, IsWeaklyDemiclosedAtZero (U i))
    (hA : ∀ i, A i ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {lam mu : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hmu : ∀ k, mu k ∈ Set.Icc ε (2 - ε))
    {idx : ℕ → Fin p} {s : ℕ} (hidx : IsAlmostCyclicControl idx s)
    (hne : ((⋂ i, Function.fixedPoints (U i)) ∩
      (⋂ i, A i ⁻¹' Function.fixedPoints (S i))).Nonempty)
    (x₀ : H) :
    ∃! xStar : H,
      xStar ∈ (⋂ i, Function.fixedPoints (U i)) ∩
        (⋂ i, A i ⁻¹' Function.fixedPoints (S i)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (blockSFPSeq S U A idx lam mu x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  let Ω : Set H :=
    (⋂ i, Function.fixedPoints (U i)) ∩ (⋂ i, A i ⁻¹' Function.fixedPoints (S i))
  let x := blockSFPSeq S U A idx lam mu x₀
  let y := fun k ↦ krasnoselskiiAvg (lam k) (landweberOp (S (idx k)) (A (idx k))) (x k)
  have hfejer : Metric.IsFejerMonotone Ω x :=
    blockSFPSeq_isFejerMonotone hS hU hA hne hε hlam hmu idx x₀
  have hlim_norm : ∀ z ∈ Ω, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k - z‖) atTop (𝓝 l) := by
    intro z hz
    obtain ⟨l, _, hl⟩ := hfejer.exists_tendsto_dist hz
    refine ⟨l, hl.congr fun k ↦ ?_⟩
    rw [dist_eq_norm]
  obtain ⟨hstep_zero, hxy_zero, hT_zero, hU_zero⟩ :=
    blockSFPSeq_tendsto_residuals hS hU hA hne hε hlam hmu idx x₀
  obtain ⟨z₀, hz₀⟩ := id hne
  have hsub : Optimization.weakSeqClusterSet x ⊆ Ω := by
    intro w hw
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := Optimization.mem_weakSeqClusterSet_iff.mp hw
    have hidx_spec := (isAlmostCyclicControl_iff.mp hidx).2
    have hmem_both : ∀ i : Fin p,
        w ∈ Function.fixedPoints (U i) ∧ w ∈ A i ⁻¹' Function.fixedPoints (S i) := by
      intro i
      choose j hj_mem hj_idx using fun n : ℕ ↦ hidx_spec (φ n) i
      have hj_bounds (n : ℕ) : φ n ≤ j n ∧ j n ≤ φ n + s := by
        have hm := Finset.mem_Icc.mp (hj_mem n)
        omega
      have hj_atTop : Tendsto j atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ ?_⟩
        exact le_trans hn (le_trans (hφ_mono.id_le n) (hj_bounds n).1)
      have hwalk_zero : Tendsto (fun n ↦ ‖x (j n) - x (φ n)‖) atTop (𝓝 0) := by
        have hsum_zero :
            Tendsto (fun n ↦ ∑ m ∈ Finset.range s, ‖x (φ n + m + 1) - x (φ n + m)‖)
              atTop (𝓝 0) := by
          have hzero_sum : (∑ _m ∈ Finset.range s, (0 : ℝ)) = 0 := Finset.sum_const_zero
          rw [← hzero_sum]
          refine tendsto_finsetSum _ fun m _ ↦ ?_
          have hm_atTop : Tendsto (fun n ↦ φ n + m) atTop atTop :=
            tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦
              le_trans hn (le_trans (hφ_mono.id_le n) (Nat.le_add_right _ _))⟩
          exact hstep_zero.comp hm_atTop
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_zero
        have hdiff : j n = φ n + (j n - φ n) := (Nat.add_sub_cancel' (hj_bounds n).1).symm
        have hwalk := norm_add_dist_walk_le x (φ n) (j n - φ n)
        rw [← hdiff] at hwalk
        refine hwalk.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _)
        have hj_sub : j n - φ n ≤ s := by
          have hb := hj_bounds n
          omega
        intro m hm
        rw [Finset.mem_range] at hm ⊢
        omega
      have hj_weak :
          Tendsto (fun n ↦ toWeakSpace ℝ H (x (j n))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hφ_lim ⊢
        intro f
        have hdiff_zero : Tendsto (fun n ↦ f (x (j n)) - f (x (φ n))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa only [mul_zero] using hwalk_zero.const_mul ‖f‖)
          rw [← map_sub]
          exact f.le_opNorm _
        simpa using hdiff_zero.add (hφ_lim f)
      have hy_weak :
          Tendsto (fun n ↦ toWeakSpace ℝ H (y (j n))) atTop (𝓝 (toWeakSpace ℝ H w)) := by
        rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hj_weak ⊢
        intro f
        have hdiff_zero : Tendsto (fun n ↦ f (y (j n)) - f (x (j n))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa only [mul_zero] using (hxy_zero.comp hj_atTop).const_mul ‖f‖)
          rw [← map_sub]
          exact f.le_opNorm _
        simpa using hdiff_zero.add (hj_weak f)
      have hAi_ne : (A i ⁻¹' Function.fixedPoints (S i)).Nonempty :=
        ⟨z₀, Set.mem_iInter.mp hz₀.2 i⟩
      have hTi_demi : IsWeaklyDemiclosedAtZero (landweberOp (S i) (A i)) :=
        isWeaklyDemiclosedAtZero_landweberOp (hS i) (hS_demi i) (hA i) hAi_ne
      have hw_T : w ∈ Function.fixedPoints (landweberOp (S i) (A i)) := by
        refine (isWeaklyDemiclosedAtZero_iff.mp hTi_demi) (fun n ↦ x (j n)) w hj_weak ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (hT_zero.comp hj_atTop).congr fun n ↦ ?_
        dsimp only [Function.comp_apply, x]
        rw [norm_sub_rev, hj_idx n]
      have hw_S : w ∈ A i ⁻¹' Function.fixedPoints (S i) := by
        rwa [← fixedPoints_landweberOp (hS i) (hA i) hAi_ne]
      have hw_U : w ∈ Function.fixedPoints (U i) := by
        refine (isWeaklyDemiclosedAtZero_iff.mp (hU_demi i)) (fun n ↦ y (j n)) w hy_weak ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine (hU_zero.comp hj_atTop).congr fun n ↦ ?_
        dsimp only [Function.comp_apply, y]
        rw [norm_sub_rev, hj_idx n]
      exact ⟨hw_U, hw_S⟩
    exact ⟨Set.mem_iInter.mpr fun i ↦ (hmem_both i).1,
      Set.mem_iInter.mpr fun i ↦ (hmem_both i).2⟩
  exact Optimization.existsUnique_mem_and_tendsto_toWeakSpace_of_forall_tendsto_norm_sub
    hne hlim_norm hsub

/-- Counterexample to the literal `\subseteq I` almost-cyclic control definition at
`Final-black.tex:728`: with `p = 2`, `H = EuclideanSpace ℝ (Fin 2)`, `H₀ _ = ℝ`,
`C _ = Set.univ`, `b _ = 0`, `A 0 = proj 1`, `A 1 = proj 0`, `idx _ = 0`, `s = 2`, `lam _ = 1`,
`mu _ = 1`, and `x₀ = single 0 1`, all remaining hypotheses of Theorems `t-1` and `t-2` hold
together with `IsAlmostCyclicControlLiteral idx 2`, yet `blockSFPSeq ... k = x₀` for all `k`
while `Ω = {0}`, so neither weak nor strong convergence to `Ω` holds. -/
theorem exists_not_tendsto_of_isAlmostCyclicControlLiteral :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (H₀ : Fin 2 → Type) (_ : ∀ i, NormedAddCommGroup (H₀ i))
      (_ : ∀ i, InnerProductSpace ℝ (H₀ i)) (_ : ∀ i, FiniteDimensional ℝ (H₀ i))
      (C : Fin 2 → Set H) (b : ∀ i, H₀ i) (A : ∀ i, H →L[ℝ] H₀ i)
      (idx : ℕ → Fin 2) (lam mu : ℕ → ℝ) (x₀ : H),
      (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
      (∀ i, IsCutter (Metric.nearestPointProj {b i})) ∧
      (∀ i, IsWeaklyDemiclosedAtZero (Metric.nearestPointProj {b i})) ∧
      (∀ i, IsCutter (Metric.nearestPointProj (C i))) ∧
      (∀ i, IsWeaklyDemiclosedAtZero (Metric.nearestPointProj (C i))) ∧
      (∀ i, A i ≠ 0) ∧
      (∃ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ k, lam k ∈ Set.Icc ε (2 - ε)) ∧ (∀ k, mu k ∈ Set.Icc ε (2 - ε))) ∧
      IsAlmostCyclicControlLiteral idx 2 ∧
      ((⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i})).Nonempty ∧
      (∀ k : ℕ, blockSFPSeq (fun i ↦ Metric.nearestPointProj {b i})
        (fun i ↦ Metric.nearestPointProj (C i)) A idx lam mu x₀ k = x₀) ∧
      x₀ ∉ (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i}) ∧
      (¬ ∃ xStar ∈ (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i}),
        Tendsto (fun k ↦ toWeakSpace ℝ H
          (blockSFPSeq (fun i ↦ Metric.nearestPointProj {b i})
            (fun i ↦ Metric.nearestPointProj (C i)) A idx lam mu x₀ k))
          atTop (𝓝 (toWeakSpace ℝ H xStar))) ∧
      ¬ ∃ xStar ∈ (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i}),
        ∃ c ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
          ∀ k : ℕ, ‖blockSFPSeq (fun i ↦ Metric.nearestPointProj {b i})
            (fun i ↦ Metric.nearestPointProj (C i)) A idx lam mu x₀ k - xStar‖ ≤
            c * r ^ k := by
  let H := EuclideanSpace ℝ (Fin 2)
  let H₀ : Fin 2 → Type := fun _ ↦ ℝ
  let C : Fin 2 → Set H := fun _ ↦ Set.univ
  let b : ∀ i : Fin 2, H₀ i := fun _ ↦ 0
  let A : ∀ i : Fin 2, H →L[ℝ] H₀ i := fun i ↦ if i = 0 then EuclideanSpace.proj 1 else
    EuclideanSpace.proj 0
  let idx : ℕ → Fin 2 := fun _ ↦ 0
  let lam : ℕ → ℝ := fun _ ↦ 1
  let mu : ℕ → ℝ := fun _ ↦ 1
  let x₀ : H := EuclideanSpace.single 0 (1 : ℝ)
  have hA_ne : ∀ i : Fin 2, A i ≠ 0 := by
    intro i hi
    fin_cases i
    · have h1 := DFunLike.congr_fun hi (EuclideanSpace.single 1 (1 : ℝ))
      change (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single 1 (1 : ℝ)) = 0 at h1
      rw [PiLp.proj_apply, PiLp.single_apply] at h1
      simp at h1
    · have h1 := DFunLike.congr_fun hi (EuclideanSpace.single 0 (1 : ℝ))
      change (EuclideanSpace.proj (0 : Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) = 0 at h1
      rw [PiLp.proj_apply, PiLp.single_apply] at h1
      simp at h1
  have hC_poly : ∀ i : Fin 2, TauCeti.IsConvexPolyhedron (C i) :=
    fun _ ↦ TauCeti.isConvexPolyhedron_univ
  have hS_cut : ∀ i : Fin 2, IsCutter (Metric.nearestPointProj {b i}) :=
    fun i ↦ isCutter_nearestPointProj (Set.singleton_nonempty _) isClosed_singleton
      (convex_singleton _)
  have hS_demi : ∀ i : Fin 2, IsWeaklyDemiclosedAtZero (Metric.nearestPointProj {b i}) :=
    fun i ↦ isWeaklyDemiclosedAtZero_nearestPointProj (Set.singleton_nonempty _)
      isClosed_singleton (convex_singleton _)
  have hU_cut : ∀ i : Fin 2, IsCutter (Metric.nearestPointProj (C i)) :=
    fun _ ↦ isCutter_nearestPointProj Set.univ_nonempty isClosed_univ convex_univ
  have hU_demi : ∀ i : Fin 2, IsWeaklyDemiclosedAtZero (Metric.nearestPointProj (C i)) :=
    fun _ ↦ isWeaklyDemiclosedAtZero_nearestPointProj Set.univ_nonempty isClosed_univ convex_univ
  have hne_Ω : ((⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i})).Nonempty := by
    refine ⟨0, Set.mem_iInter.mpr fun _ ↦ Set.mem_univ _, Set.mem_iInter.mpr fun i ↦ ?_⟩
    simp [b]
  have hseq_const : ∀ k : ℕ, blockSFPSeq (fun i ↦ Metric.nearestPointProj {b i})
      (fun i ↦ Metric.nearestPointProj (C i)) A idx lam mu x₀ k = x₀ := by
    intro k
    induction k with
    | zero => exact blockSFPSeq_zero _ _ _ _ _ _ _
    | succ k ih =>
      rw [blockSFPSeq_succ, ih, blockSFPOp_apply]
      have hAx₀ : A (idx k) x₀ = 0 := by
        change (EuclideanSpace.proj (1 : Fin 2)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0
        rw [PiLp.proj_apply, PiLp.single_apply]
        simp
      have hT : landweberOp (Metric.nearestPointProj {b (idx k)}) (A (idx k)) x₀ = x₀ := by
        rw [landweberOp_apply, hAx₀, nearestPointProj_singleton,
          show b (idx k) = (0 : ℝ) from rfl, sub_self, map_zero, smul_zero, add_zero]
      have hTlam : krasnoselskiiAvg (lam k)
          (landweberOp (Metric.nearestPointProj {b (idx k)}) (A (idx k))) x₀ = x₀ := by
        rw [krasnoselskiiAvg_apply, hT]
        dsimp only [lam]
        module
      have hU0 : Metric.nearestPointProj (C (idx k)) x₀ = x₀ := by
        have hdist := Metric.norm_sub_nearestPointProj_eq_infDist
          Set.univ_nonempty isClosed_univ convex_univ x₀
        rw [Metric.infDist_zero_of_mem (Set.mem_univ x₀), norm_eq_zero, sub_eq_zero] at hdist
        exact hdist.symm
      rw [krasnoselskiiAvg_apply, hTlam, show C (idx k) = Set.univ from rfl, hU0]
      dsimp only [mu]
      module
  have hx₀_not_mem : x₀ ∉ (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i}) := by
    intro hx₀
    have h1 := Set.mem_iInter.mp hx₀.2 (1 : Fin 2)
    change (EuclideanSpace.proj (0 : Fin 2)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 at h1
    rw [PiLp.proj_apply, PiLp.single_apply] at h1
    simp at h1
  refine ⟨H, inferInstance, inferInstance, inferInstance, H₀, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, C, b, A, idx, lam, mu, x₀,
    hC_poly, hS_cut, hS_demi, hU_cut, hU_demi, hA_ne,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
    isAlmostCyclicControlLiteral_iff.mpr le_rfl, hne_Ω, hseq_const, hx₀_not_mem, ?_, ?_⟩
  · rintro ⟨xStar, hxStar_mem, hxStar_lim⟩
    have hlim_const : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ H x₀) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) :=
      hxStar_lim.congr fun k ↦ by rw [hseq_const k]
    have heq : x₀ = xStar :=
      (toWeakSpace ℝ H).injective (tendsto_nhds_unique tendsto_const_nhds hlim_const)
    exact hx₀_not_mem (heq ▸ hxStar_mem)
  · rintro ⟨xStar, hxStar_mem, c, _, r, ⟨hr0, hr1⟩, hbound⟩
    have hzero : Tendsto (fun k : ℕ ↦ c * r ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul c
    have hle0 : ‖x₀ - xStar‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hzero
        (Eventually.of_forall fun k ↦ by simpa only [hseq_const k] using hbound k)
    have heq : x₀ = xStar := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
    exact hx₀_not_mem (heq ▸ hxStar_mem)

/-- **Corollary `e-xk-CQ`** (`Final-black.tex:775-784`): specialization of Theorem `t-1` to metric
projections `S_i = P_{Q_i}`, `U_i = P_{C_i}`, unit outer relaxation `μ_k = 1`, and cyclic control
`cyclicControl p`. -/
theorem blockSFPSeq_cq_tendsto_toWeakSpace
    {p : ℕ} [NeZero p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {H₀ : Fin p → Type*} [∀ i, NormedAddCommGroup (H₀ i)]
    [∀ i, InnerProductSpace ℝ (H₀ i)] [∀ i, CompleteSpace (H₀ i)]
    {C : Fin p → Set H} (hC_closed : ∀ i, IsClosed (C i)) (hC_conv : ∀ i, Convex ℝ (C i))
    {Q : ∀ i, Set (H₀ i)} (hQ_closed : ∀ i, IsClosed (Q i)) (hQ_conv : ∀ i, Convex ℝ (Q i))
    (A : ∀ i, H →L[ℝ] H₀ i) (hA : ∀ i, A i ≠ 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hne : ((⋂ i, C i) ∩ (⋂ i, A i ⁻¹' Q i)).Nonempty)
    (x₀ : H) :
    ∃! xStar : H,
      xStar ∈ (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' Q i) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H
        (blockSFPSeq (fun i ↦ Metric.nearestPointProj (Q i))
          (fun i ↦ Metric.nearestPointProj (C i)) A (cyclicControl p) lam (fun _ ↦ 1) x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := id hne
  have hCi_ne (i : Fin p) : (C i).Nonempty := ⟨z₀, Set.mem_iInter.mp hz₀.1 i⟩
  have hQi_ne (i : Fin p) : (Q i).Nonempty := ⟨A i z₀, Set.mem_iInter.mp hz₀.2 i⟩
  have hS_fix (i : Fin p) : Function.fixedPoints (Metric.nearestPointProj (Q i)) = Q i :=
    fixedPoints_nearestPointProj (hQi_ne i) (hQ_closed i) (hQ_conv i)
  have hU_fix (i : Fin p) : Function.fixedPoints (Metric.nearestPointProj (C i)) = C i :=
    fixedPoints_nearestPointProj (hCi_ne i) (hC_closed i) (hC_conv i)
  have hΩ : ((⋂ i, Function.fixedPoints (Metric.nearestPointProj (C i))) ∩
      (⋂ i, A i ⁻¹' Function.fixedPoints (Metric.nearestPointProj (Q i)))) =
      (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' Q i) := by
    simp only [hU_fix, hS_fix]
  have hres := blockSFPSeq_tendsto_toWeakSpace_of_isAlmostCyclicControl
    (fun i ↦ isCutter_nearestPointProj (hQi_ne i) (hQ_closed i) (hQ_conv i))
    (fun i ↦ isWeaklyDemiclosedAtZero_nearestPointProj (hQi_ne i) (hQ_closed i) (hQ_conv i))
    (fun i ↦ isCutter_nearestPointProj (hCi_ne i) (hC_closed i) (hC_conv i))
    (fun i ↦ isWeaklyDemiclosedAtZero_nearestPointProj (hCi_ne i) (hC_closed i) (hC_conv i))
    hA hε hlam (fun _ ↦ ⟨hε.2.le, by linarith [hε.2]⟩)
    (isAlmostCyclicControl_cyclicControl p) (hΩ ▸ hne) x₀
  simpa only [hΩ] using hres

end WeakConvergence

/-! ### Linear Convergence in the Polyhedral Affine Setting (`t-2`) -/

section LinearConvergence

/-- **Theorem `t-2`** (`Final-black.tex:814-820`): when `H₀ i` are finite-dimensional, `C_i` are
convex polyhedra, `Q_i = {b_i}` (`S_i = P_{{b_i}}`), `U_i = P_{C_i}`, `A_i ≠ 0`,
`λ_k, μ_k ∈ [ε, 2 - ε]`, `idx` satisfies repaired almost cyclic control
`IsAlmostCyclicControl idx s`, and `Ω = (⋂ i, C_i) ∩ (⋂ i, A_i⁻¹({b_i}))` is nonempty,
`blockSFPSeq` converges geometrically (R-linearly) to a point `xStar ∈ Ω`. -/
theorem blockSFPSeq_linear_convergence
    {p : ℕ} [NeZero p] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {H₀ : Fin p → Type*} [∀ i, NormedAddCommGroup (H₀ i)]
    [∀ i, InnerProductSpace ℝ (H₀ i)] [∀ i, FiniteDimensional ℝ (H₀ i)]
    {C : Fin p → Set H} (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (A : ∀ i, H →L[ℝ] H₀ i) (hA : ∀ i, A i ≠ 0) (b : ∀ i, H₀ i)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {lam mu : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    (hmu : ∀ k, mu k ∈ Set.Icc ε (2 - ε))
    {idx : ℕ → Fin p} {s : ℕ} (hidx : IsAlmostCyclicControl idx s)
    (hne : ((⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i})).Nonempty)
    (x₀ : H) :
    ∃ xStar ∈ (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i}),
      ∃ c ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
        ∀ k : ℕ, ‖blockSFPSeq (fun i ↦ Metric.nearestPointProj {b i})
          (fun i ↦ Metric.nearestPointProj (C i)) A idx lam mu x₀ k - xStar‖ ≤
          c * r ^ k := by
  let S : ∀ i, H₀ i → H₀ i := fun i ↦ Metric.nearestPointProj {b i}
  let U : Fin p → H → H := fun i ↦ Metric.nearestPointProj (C i)
  let x : ℕ → H := blockSFPSeq S U A idx lam mu x₀
  let F : Fin p → Set H := fun i ↦ C i ∩ A i ⁻¹' {b i}
  let Ω : Set H := (⋂ i, C i) ∩ (⋂ i, A i ⁻¹' {b i})
  have hΩ_eq_iInter : Ω = ⋂ i, F i := by
    ext z
    simp [Ω, F, Set.mem_iInter, forall_and]
  obtain ⟨z₀, hz₀⟩ := id hne
  have hCi_ne (i : Fin p) : (C i).Nonempty := ⟨z₀, Set.mem_iInter.mp hz₀.1 i⟩
  have hS_cut (i : Fin p) : IsCutter (S i) :=
    isCutter_nearestPointProj (Set.singleton_nonempty (b i)) isClosed_singleton
      (convex_singleton (b i))
  have hU_cut (i : Fin p) : IsCutter (U i) :=
    isCutter_nearestPointProj (hCi_ne i) (hC i).isClosed (hC i).convex
  have hS_fix (i : Fin p) : Function.fixedPoints (S i) = {b i} :=
    fixedPoints_nearestPointProj (Set.singleton_nonempty (b i)) isClosed_singleton
      (convex_singleton (b i))
  have hU_fix (i : Fin p) : Function.fixedPoints (U i) = C i :=
    fixedPoints_nearestPointProj (hCi_ne i) (hC i).isClosed (hC i).convex
  have hΩ_fix :
      ((⋂ i, Function.fixedPoints (U i)) ∩
        (⋂ i, A i ⁻¹' Function.fixedPoints (S i))) = Ω := by
    simp only [hU_fix, hS_fix]
    rfl
  have hne_i (i : Fin p) :
      (Function.fixedPoints (U i) ∩ A i ⁻¹' Function.fixedPoints (S i)).Nonempty :=
    ⟨z₀, by rw [hU_fix, hS_fix]; exact ⟨Set.mem_iInter.mp hz₀.1 i, Set.mem_iInter.mp hz₀.2 i⟩⟩
  have hx_fejer : Metric.IsFejerMonotone Ω x :=
    hΩ_fix ▸ blockSFPSeq_isFejerMonotone hS_cut hU_cut hA (hΩ_fix.symm ▸ hne) hε hlam hmu idx x₀
  have hΩ_closed : IsClosed Ω :=
    (isClosed_iInter fun i ↦ (hC i).isClosed).inter
      (isClosed_iInter fun i ↦ isClosed_singleton.preimage (A i).continuous)
  obtain ⟨δ_fam, hδ_fam_pos, hfam_reg⟩ :=
    exists_linearlyRegularFamily_hilbert_polyhedral_inter hC A b (hΩ_eq_iInter ▸ hne)
  obtain ⟨δ_op, hδ_op_pos, hop_reg⟩ :=
    exists_uniform_isLinearlyRegularOp_blockSFPOp hC A hA b (hΩ_eq_iInter ▸ hne) hε.1 hε.2
  let ρ : ℝ := ε / (4 - 2 * ε)
  have hρ_pos : 0 < ρ := div_pos hε.1 (by linarith [hε.2])
  let M : ℝ := δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((s : ℝ) + 1) + ρ
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hρ_lt_M : ρ < M := by
    dsimp only [M]
    linarith [show 0 < δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((s : ℝ) + 1) by positivity]
  let μ_sq : ℝ := 1 - ρ / M
  have hμ_sq_pos : 0 < μ_sq := by
    dsimp only [μ_sq]; rw [sub_pos, div_lt_one hM_pos]; exact hρ_lt_M
  have hμ_sq_lt : μ_sq < 1 := by
    dsimp only [μ_sq]
    linarith [div_pos hρ_pos hM_pos]
  let μ : ℝ := Real.sqrt μ_sq
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hμ_sq_pos
  have hμ_lt : μ < 1 := by
    calc μ = Real.sqrt μ_sq := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hμ_sq_pos.le hμ_sq_lt
      _ = 1 := Real.sqrt_one
  have hblock_contr (k₀ : ℕ) :
      Metric.infDist (x (k₀ + (s + 1))) Ω ≤ μ * Metric.infDist (x k₀) Ω := by
    let R_sum : ℝ := ∑ m ∈ Finset.range (s + 1), ‖x (k₀ + m + 1) - x (k₀ + m)‖
    let R_sq : ℝ := ∑ m ∈ Finset.range (s + 1), ‖x (k₀ + m + 1) - x (k₀ + m)‖ ^ 2
    have hR_cs : R_sum ^ 2 ≤ ((s : ℝ) + 1) * R_sq := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (s + 1))
        (f := fun m ↦ ‖x (k₀ + m + 1) - x (k₀ + m)‖)
      simpa only [R_sum, R_sq, Finset.card_range, Nat.cast_add, Nat.cast_one] using hcs
    have hinf_walk : ∀ i : Fin p, Metric.infDist (x k₀) (F i) ≤ (δ_op + 1) * R_sum := by
      intro i
      obtain ⟨j, hj_mem, hj_idx⟩ := (isAlmostCyclicControl_iff.mp hidx).2 k₀ i
      have hj_bounds := Finset.mem_Icc.mp hj_mem
      have hj_sub : j - k₀ < s + 1 := by omega
      have hj_eq : k₀ + (j - k₀) = j := Nat.add_sub_cancel' (by omega)
      have hop_j := hop_reg (idx j) (hlam j) (hmu j)
      have hfix_j :
          Function.fixedPoints (blockSFPOp S U A (lam j) (mu j) (idx j)) = F i := by
        have hlam0 : 0 < lam j := lt_of_lt_of_le hε.1 (hlam j).1
        have hlam2 : lam j < 2 := lt_of_le_of_lt (hlam j).2 (by linarith [hε.1])
        have hmu0 : 0 < mu j := lt_of_lt_of_le hε.1 (hmu j).1
        have hmu2 : mu j < 2 := lt_of_le_of_lt (hmu j).2 (by linarith [hε.1])
        rw [fixedPoints_blockSFPOp hS_cut hU_cut hA hne_i hlam0 hlam2 hmu0 hmu2,
          hj_idx, hU_fix, hS_fix]
      have hinf_xj : Metric.infDist (x j) (F i) ≤ δ_op * ‖x (j + 1) - x j‖ := by
        rw [← hfix_j]
        have hreg_j := (isLinearlyRegularOp_iff.mp hop_j).2.2 (x j)
        simpa only [x, blockSFPSeq_succ] using hreg_j
      have hstep_le : ‖x (j + 1) - x j‖ ≤ R_sum := by
        have hmem_r : j - k₀ ∈ Finset.range (s + 1) := Finset.mem_range.mpr hj_sub
        have hsingle := Finset.single_le_sum
          (fun m _ ↦ norm_nonneg (x (k₀ + m + 1) - x (k₀ + m))) hmem_r
        simpa only [hj_eq] using hsingle
      have hwalk_le : dist (x k₀) (x j) ≤ R_sum := by
        rw [dist_eq_norm, norm_sub_rev]
        have hwalk := norm_add_dist_walk_le x k₀ (j - k₀)
        rw [hj_eq] at hwalk
        refine hwalk.trans
          (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ norm_nonneg _)
        intro m hm
        rw [Finset.mem_range] at hm ⊢
        omega
      calc Metric.infDist (x k₀) (F i)
          ≤ Metric.infDist (x j) (F i) + dist (x k₀) (x j) :=
            Metric.infDist_le_infDist_add_dist
        _ ≤ δ_op * ‖x (j + 1) - x j‖ + R_sum := add_le_add hinf_xj hwalk_le
        _ ≤ δ_op * R_sum + R_sum :=
            add_le_add (mul_le_mul_of_nonneg_left hstep_le hδ_op_pos.le) le_rfl
        _ = (δ_op + 1) * R_sum := by ring
    have hinf_k0 : Metric.infDist (x k₀) Ω ≤ δ_fam * ((δ_op + 1) * R_sum) := by
      have hfam := (isLinearlyRegularFamily_iff.mp hfam_reg).2.2 (x k₀)
      rw [← hΩ_eq_iInter] at hfam
      refine hfam.trans (mul_le_mul_of_nonneg_left ?_ hδ_fam_pos.le)
      exact Finset.sup'_le _ _ fun i _ ↦ hinf_walk i
    have hinf_sq_M : Metric.infDist (x k₀) Ω ^ 2 ≤ M * R_sq := by
      have h1 : Metric.infDist (x k₀) Ω ^ 2 ≤ (δ_fam * ((δ_op + 1) * R_sum)) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hinf_k0 2
      have h2 : (δ_fam * ((δ_op + 1) * R_sum)) ^ 2 =
          δ_fam ^ 2 * (δ_op + 1) ^ 2 * R_sum ^ 2 := by ring
      have h3 : δ_fam ^ 2 * (δ_op + 1) ^ 2 * R_sum ^ 2 ≤
          δ_fam ^ 2 * (δ_op + 1) ^ 2 * (((s : ℝ) + 1) * R_sq) :=
        mul_le_mul_of_nonneg_left hR_cs (by positivity)
      have hR_sq_nn : 0 ≤ R_sq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hM_le : δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((s : ℝ) + 1) ≤ M := by
        dsimp only [M]; linarith
      calc Metric.infDist (x k₀) Ω ^ 2
          ≤ δ_fam ^ 2 * (δ_op + 1) ^ 2 * (((s : ℝ) + 1) * R_sq) := by linarith
        _ = (δ_fam ^ 2 * (δ_op + 1) ^ 2 * ((s : ℝ) + 1)) * R_sq := by ring
        _ ≤ M * R_sq := mul_le_mul_of_nonneg_right hM_le hR_sq_nn
    have htele (z : H) (hz : z ∈ Ω) :
        ‖x (k₀ + (s + 1)) - z‖ ^ 2 + ρ * R_sq ≤ ‖x k₀ - z‖ ^ 2 := by
      have hstep (m : ℕ) :
          ρ * ‖x (k₀ + m + 1) - x (k₀ + m)‖ ^ 2 ≤
            ‖x (k₀ + m) - z‖ ^ 2 - ‖x (k₀ + m + 1) - z‖ ^ 2 := by
        have hsqne := isStronglyQuasiNonexpansive_blockSFPOp_of_mem_Icc hS_cut hU_cut hA hne_i
          hε.1 hε.2 (hlam (k₀ + m)) (hmu (k₀ + m)) (idx (k₀ + m))
        have hfix :
            z ∈ Function.fixedPoints
              (blockSFPOp S U A (lam (k₀ + m)) (mu (k₀ + m)) (idx (k₀ + m))) := by
          have hlam0 : 0 < lam (k₀ + m) := lt_of_lt_of_le hε.1 (hlam (k₀ + m)).1
          have hlam2 : lam (k₀ + m) < 2 := lt_of_le_of_lt (hlam (k₀ + m)).2 (by linarith [hε.1])
          have hmu0 : 0 < mu (k₀ + m) := lt_of_lt_of_le hε.1 (hmu (k₀ + m)).1
          have hmu2 : mu (k₀ + m) < 2 := lt_of_le_of_lt (hmu (k₀ + m)).2 (by linarith [hε.1])
          rw [fixedPoints_blockSFPOp hS_cut hU_cut hA hne_i hlam0 hlam2 hmu0 hmu2,
            hU_fix, hS_fix]
          exact ⟨Set.mem_iInter.mp hz.1 _, Set.mem_iInter.mp hz.2 _⟩
        have hineq := (isStronglyQuasiNonexpansive_iff.mp hsqne) (x (k₀ + m)) z hfix
        dsimp only [x] at hineq ⊢
        rw [← blockSFPSeq_succ S U A idx lam mu x₀ (k₀ + m),
          norm_sub_rev (blockSFPSeq S U A idx lam mu x₀ (k₀ + m))
            (blockSFPSeq S U A idx lam mu x₀ (k₀ + m + 1))] at hineq
        linarith
      have hsum :
          ρ * R_sq ≤ ∑ m ∈ Finset.range (s + 1),
            (‖x (k₀ + m) - z‖ ^ 2 - ‖x (k₀ + m + 1) - z‖ ^ 2) := by
        have hmul : ρ * R_sq =
            ∑ m ∈ Finset.range (s + 1), ρ * ‖x (k₀ + m + 1) - x (k₀ + m)‖ ^ 2 := by
          dsimp only [R_sq]
          exact Finset.mul_sum _ _ _
        rw [hmul]
        exact Finset.sum_le_sum fun m _ ↦ hstep m
      have hts := Finset.sum_range_sub' (fun m ↦ ‖x (k₀ + m) - z‖ ^ 2) (s + 1)
      simp only [Nat.add_zero] at hts
      have hts' :
          ∑ m ∈ Finset.range (s + 1), (‖x (k₀ + m) - z‖ ^ 2 - ‖x (k₀ + m + 1) - z‖ ^ 2) =
            ‖x k₀ - z‖ ^ 2 - ‖x (k₀ + (s + 1)) - z‖ ^ 2 := by
        simpa only [Nat.add_assoc] using hts
      rw [hts'] at hsum
      linarith
    have hforall_z : ∀ z ∈ Ω,
        Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2 + (ρ / M) * Metric.infDist (x k₀) Ω ^ 2 ≤
          dist (x k₀) z ^ 2 := by
      intro z hz
      have hL : Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2 ≤ ‖x (k₀ + (s + 1)) - z‖ ^ 2 := by
        refine pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
        simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz
      have hR : (ρ / M) * Metric.infDist (x k₀) Ω ^ 2 ≤ ρ * R_sq := by
        calc (ρ / M) * Metric.infDist (x k₀) Ω ^ 2
            ≤ (ρ / M) * (M * R_sq) :=
              mul_le_mul_of_nonneg_left hinf_sq_M (div_nonneg hρ_pos.le hM_pos.le)
          _ = ρ * R_sq := by field_simp [hM_pos.ne']
      rw [dist_eq_norm]
      linarith [htele z hz]
    have hsqrt_le :
        Real.sqrt (Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2 +
            (ρ / M) * Metric.infDist (x k₀) Ω ^ 2) ≤
          Metric.infDist (x k₀) Ω := by
      refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
      have hsq : Real.sqrt (Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2 +
          (ρ / M) * Metric.infDist (x k₀) Ω ^ 2) ≤ Real.sqrt (dist (x k₀) z ^ 2) :=
        Real.sqrt_le_sqrt (hforall_z z hz)
      rwa [Real.sqrt_sq dist_nonneg] at hsq
    have hsq_le :
        Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2 + (ρ / M) * Metric.infDist (x k₀) Ω ^ 2 ≤
          Metric.infDist (x k₀) Ω ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hinf_sq_le :
        Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2 ≤ μ_sq * Metric.infDist (x k₀) Ω ^ 2 := by
      dsimp only [μ_sq]
      linarith
    calc Metric.infDist (x (k₀ + (s + 1))) Ω
        = Real.sqrt (Metric.infDist (x (k₀ + (s + 1))) Ω ^ 2) :=
          (Real.sqrt_sq Metric.infDist_nonneg).symm
      _ ≤ Real.sqrt (μ_sq * Metric.infDist (x k₀) Ω ^ 2) := Real.sqrt_le_sqrt hinf_sq_le
      _ = μ * Metric.infDist (x k₀) Ω := by
          rw [Real.sqrt_mul hμ_sq_pos.le, Real.sqrt_sq Metric.infDist_nonneg]
  let y : ℕ → H := fun m ↦ x (m * (s + 1))
  have hy_fejer : Metric.IsFejerMonotone Ω y := by
    rw [Metric.isFejerMonotone_iff]
    intro z hz m
    exact hx_fejer.dist_le_of_le hz (Nat.mul_le_mul_right (s + 1) (Nat.le_succ m))
  have hy_contr : ∀ m ≥ 0, Metric.infDist (y (m + 1)) Ω ≤ μ * Metric.infDist (y m) Ω := by
    intro m _
    dsimp only [y]
    rw [Nat.add_mul, one_mul]
    exact hblock_contr (m * (s + 1))
  obtain ⟨xStar, hxStar_mem, -, hy_bound⟩ :=
    hy_fejer.exists_mem_and_dist_le_two_mul_pow hne hΩ_closed hμ_pos.le hμ_lt hy_contr
  let r : ℝ := μ ^ (1 / ((s : ℝ) + 1))
  have hr_nn : 0 ≤ r := (Real.rpow_pos_of_pos hμ_pos _).le
  have hr_lt : r < 1 := Real.rpow_lt_one hμ_pos.le hμ_lt (by positivity)
  let c : ℝ := 2 * μ⁻¹ * Metric.infDist x₀ Ω
  have hc_nn : 0 ≤ c :=
    mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hμ_pos.le)) Metric.infDist_nonneg
  refine ⟨xStar, hxStar_mem, c, hc_nn, r, ⟨hr_nn, hr_lt⟩, fun k ↦ ?_⟩
  let m : ℕ := k / (s + 1)
  have hm_le : m * (s + 1) ≤ k := Nat.div_mul_le_self k (s + 1)
  have hk_lt : k < (m + 1) * (s + 1) := by
    rw [Nat.add_mul, one_mul]
    exact Nat.lt_div_mul_add (Nat.succ_pos s)
  have h1 : ‖x k - xStar‖ ≤ dist (y m) xStar := by
    rw [← dist_eq_norm]
    exact hx_fejer.dist_le_of_le hxStar_mem hm_le
  have h2 : dist (y m) xStar ≤ 2 * μ ^ m * Metric.infDist x₀ Ω := by
    have hb := hy_bound m (Nat.zero_le m)
    dsimp only [y, x] at hb
    simpa only [Nat.sub_zero, zero_mul, blockSFPSeq_zero] using hb
  have hexp_le : (k : ℝ) / ((s : ℝ) + 1) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hk_lt.le
  have hpow_le : μ ^ (m + 1) ≤ r ^ k := by
    have hpow_r : r ^ k = μ ^ ((k : ℝ) / ((s : ℝ) + 1)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast (μ ^ (1 / ((s : ℝ) + 1))) k, ← Real.rpow_mul hμ_pos.le,
        one_div_mul_eq_div]
    rw [hpow_r, ← Real.rpow_natCast μ (m + 1)]
    exact Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ_lt.le hexp_le
  have hμ_pow_m : μ ^ m = μ⁻¹ * μ ^ (m + 1) := by
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hμ_pos.ne', one_mul]
  calc ‖x k - xStar‖ ≤ dist (y m) xStar := h1
    _ ≤ 2 * μ ^ m * Metric.infDist x₀ Ω := h2
    _ = (2 * μ⁻¹ * Metric.infDist x₀ Ω) * μ ^ (m + 1) := by rw [hμ_pow_m]; ring
    _ ≤ c * r ^ k := mul_le_mul_of_nonneg_left hpow_le hc_nn

end LinearConvergence

end Papers.arxiv_2111_00344
