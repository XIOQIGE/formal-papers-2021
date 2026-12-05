module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Georgios Piliouras,
   Kelly Spendlove, "Exploration-Exploitation in Multi-Agent Competition: Convergence with
   Bounded Rationality", arXiv:2106.12928 (v1), https://arxiv.org/abs/2106.12928. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12928.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Quantal Response Equilibria, Forward Invariance, and Exponential Convergence of Q-Learning

Formalization of Theorem 3.2, forward invariance and global ODE
well-posedness of smooth Q-learning on `profileInterior S`, Lemma 4.2,
and Theorem 4.1 for Stefanos Leonardos, Georgios Piliouras, and Kelly
Spendlove, *Exploration-Exploitation in Multi-Agent Competition: Convergence with Bounded
Rationality* (`arXiv:2106.12928v1`), on canonical `GameTheory.PolymatrixGame`,
`ProbabilityTheory.IsProbDist`, and `InformationTheory.discreteKLDiv` carriers under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12928.interior_fixedPt_iff_isQRE`,
  `Papers.arxiv_2106_12928.isQRE_zero_temp_iff_interior_isMixedNash`,
  `Papers.arxiv_2106_12928.isQRE_iff_boltzmann_fixedPt`,
  `Papers.arxiv_2106_12928.exists_isQRE`, `Papers.arxiv_2106_12928.isQRE_orthogonality`,
  `Papers.arxiv_2106_12928.theorem_3_2_interior_fixed_points`: Theorem 3.2 and zero-exploration
  mixed Nash characterization.
* `Papers.arxiv_2106_12928.sum_qLearningField_eq`,
  `Papers.arxiv_2106_12928.IsQLearningTrajectory.mem_profileInterior`,
  `Papers.arxiv_2106_12928.isQLearningTrajectory_eqOn_Ici`,
  `Papers.arxiv_2106_12928.exists_isQLearningTrajectory`,
  `Papers.arxiv_2106_12928.existsUnique_isQLearningTrajectory`,
  `Papers.arxiv_2106_12928.apply_eq_zero_of_qLearning_boundary`,
  `Papers.arxiv_2106_12928.apply_eq_one_of_qLearning_boundary`,
  `Papers.arxiv_2106_12928.mem_stdSimplexBoundary_of_qLearning_boundary`: forward invariance of
  `profileInterior S` and `TauCeti.stdSimplexBoundary`, and global forward existence and uniqueness
  of smooth Q-learning flows.
* `Papers.arxiv_2106_12928.hasDerivWithinAt_discreteKLDiv_trajectory`: Lemma 4.2.
* `Papers.arxiv_2106_12928.minExplorationRate`, `Papers.arxiv_2106_12928.minWeight`,
  `Papers.arxiv_2106_12928.hasDerivWithinAt_weightedKLDiv_trajectory`,
  `Papers.arxiv_2106_12928.weightedKLDiv_deriv_neg_of_ne`,
  `Papers.arxiv_2106_12928.weightedKLDiv_deriv_le_neg_minExplorationRate`,
  `Papers.arxiv_2106_12928.weightedKLDiv_le_exp_decay`,
  `Papers.arxiv_2106_12928.norm_trajectory_sub_qre_le_exp`,
  `Papers.arxiv_2106_12928.tendsto_weightedKLDiv_zero`,
  `Papers.arxiv_2106_12928.tendsto_qLearningTrajectory_qre`,
  `Papers.arxiv_2106_12928.existsUnique_isQRE_of_isWeightedZeroSum`,
  `Papers.arxiv_2106_12928.theorem_4_1_convergence`: Theorem 4.1.

## Source correspondence

* `polymatrix.tex` (`arXiv:2106.12928v1`): boundary invariance
  (line 65), Theorem 3.2 (lines 83–93), zero-exploration note (line 119), Theorem 4.1 (lines
  282–288), Lemma 4.2 (lines 291–296).
* `appendix_v2.tex` (`arXiv:2106.12928v1`): Appendix A.2 (lines
  154–185) and Appendix B (lines 207–234, 302–343).

## Formalization Notes

None in the results of this module; see `README.md#formalization-notes` for Appendix A/C notes.
-/

public section

namespace Papers.arxiv_2106_12928

open Filter GameTheory InformationTheory ProbabilityTheory Matrix Set Topology
open scoped BigOperators

/-! ### 1. Theorem 3.2: Interior fixed points and Quantal Response Equilibria -/

section Theorem32

variable {V : Type*} [Fintype V] {S : V → Type*} [∀ k, Fintype (S k)]

/-- A profile `p` is an interior fixed point of `qLearningField Γ T` if and only if `p` is a
Quantal Response Equilibrium (`IsQRE Γ T p`). -/
theorem interior_fixedPt_iff_isQRE {Γ : PolymatrixGame V S} {T : V → ℝ}
    {p : ∀ k, S k → ℝ} :
    (p ∈ profileInterior S ∧ qLearningField Γ T p = 0) ↔ IsQRE Γ T p := by
  rw [isQRE_iff]
  refine ⟨fun ⟨hp, hf⟩ ↦ ⟨hp, fun k i ↦ ?_⟩, fun ⟨hp, heq⟩ ↦ ⟨hp, ?_⟩⟩
  · have hki : qLearningField Γ T p k i = 0 := by rw [hf]; rfl
    rw [qLearningField_apply] at hki
    rcases mul_eq_zero.mp hki with h0 | hsub
    · exact ((mem_profileInterior_iff.mp hp k).ne_zero i h0).elim
    · linarith
  · ext k i
    have hki := heq k i
    rw [qLearningField_apply]
    change _ = (0 : ℝ)
    have hzero : Γ.pureActionReward k p i - (p k ⬝ᵥ Γ.pureActionReward k p) -
        T k * (Real.log (p k i) - ∑ j : S k, p k j * Real.log (p k j)) = 0 := by linarith
    rw [hzero, mul_zero]

/-- At zero exploration rates `T = 0`, Quantal Response Equilibria coincide with interior mixed
Nash equilibria (`polymatrix.tex:119`). -/
theorem isQRE_zero_temp_iff_interior_isMixedNash [DecidableEq V]
    {Γ : PolymatrixGame V S} {p : ∀ k, S k → ℝ} :
    IsQRE Γ 0 p ↔ p ∈ profileInterior S ∧ Γ.IsMixedNash p := by
  rw [isQRE_iff, PolymatrixGame.isMixedNash_iff_pure]
  refine ⟨fun ⟨hp, heq⟩ ↦ ⟨hp, fun k ↦ (mem_profileInterior_iff.mp hp k).isProbDist, fun k i ↦ ?_⟩,
    fun ⟨hp, _, hle⟩ ↦ ⟨hp, fun k i ↦ ?_⟩⟩
  · rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward]
    have h := heq k i
    simp only [Pi.zero_apply, zero_mul, add_zero] at h
    exact h.le
  · simp only [Pi.zero_apply, zero_mul, add_zero]
    let u : ℝ := p k ⬝ᵥ Γ.pureActionReward k p
    have hpk := mem_profileInterior_iff.mp hp k
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (S k)),
        0 ≤ p k j * (u - Γ.pureActionReward k p j) := fun j _ ↦ by
      have hj := hle k j
      rw [PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward] at hj
      exact mul_nonneg (hpk.pos j).le (sub_nonneg.mpr hj)
    have hsum : ∑ j : S k, p k j * (u - Γ.pureActionReward k p j) = 0 := by
      have h1 : ∑ j : S k, p k j * Γ.pureActionReward k p j = u := rfl
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpk.isProbDist.sum_eq_one,
        one_mul, h1, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi0 with h0 | hsub
    · exact (hpk.ne_zero i h0).elim
    · linarith

/-- Boltzmann fixed-point characterization of `IsQRE` (`\eqref{eq:qre}`, `\eqref{eq:appendix:qre}`)
under positive exploration rates `∀ k, 0 < T k`. -/
theorem isQRE_iff_boltzmann_fixedPt [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {T : V → ℝ} (hT : ∀ k, 0 < T k) {p : ∀ k, S k → ℝ} :
    IsQRE Γ T p ↔
      ∀ (k : V) (i : S k), p k i = gibbsWeight (T k) (Γ.pureActionReward k p) i := by
  rw [isQRE_iff]
  refine ⟨fun ⟨hp, heq⟩ k i ↦ ?_, fun hboltz ↦ ?_⟩
  · have hTk : T k ≠ 0 := (hT k).ne'
    have hpk := mem_profileInterior_iff.mp hp k
    let c : ℝ := (-(p k ⬝ᵥ Γ.pureActionReward k p) +
      T k * ∑ j : S k, p k j * Real.log (p k j)) / T k
    have hexp_j : ∀ j : S k,
        p k j = Real.exp (Γ.pureActionReward k p j / T k) * Real.exp c := fun j ↦ by
      have hj := heq k j
      have hlog : Real.log (p k j) = Γ.pureActionReward k p j / T k + c := by
        dsimp only [c]; field_simp [hTk]; linarith
      rw [← Real.exp_add, ← hlog, Real.exp_log (hpk.pos j)]
    have hsum1 : (∑ j : S k, Real.exp (Γ.pureActionReward k p j / T k)) * Real.exp c = 1 := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl fun j _ ↦ hexp_j j]
      exact hpk.isProbDist.sum_eq_one
    have hZ : ∑ j : S k, Real.exp (Γ.pureActionReward k p j / T k) ≠ 0 :=
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
    rw [gibbsWeight_def, hexp_j i, eq_div_iff hZ, mul_assoc,
      mul_comm (Real.exp c), hsum1, mul_one]
  · have hp_int : p ∈ profileInterior S := mem_profileInterior_iff.mpr fun k ↦ by
      rw [funext (hboltz k)]
      exact isInteriorProbDist_gibbsWeight (T k) (Γ.pureActionReward k p)
    refine ⟨hp_int, fun k i ↦ ?_⟩
    have hTk : T k ≠ 0 := (hT k).ne'
    have hpk := mem_profileInterior_iff.mp hp_int k
    let Z : ℝ := ∑ j : S k, Real.exp (Γ.pureActionReward k p j / T k)
    have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hlog_j : ∀ j : S k,
        Real.log (p k j) = Γ.pureActionReward k p j / T k - Real.log Z := fun j ↦ by
      rw [hboltz k j, gibbsWeight_def, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    have hsum_log : ∑ j : S k, p k j * Real.log (p k j) =
        (p k ⬝ᵥ Γ.pureActionReward k p) / T k - Real.log Z := by
      have h1 : ∑ j : S k, p k j * Γ.pureActionReward k p j = p k ⬝ᵥ Γ.pureActionReward k p := rfl
      calc ∑ j : S k, p k j * Real.log (p k j)
          = ∑ j : S k, p k j * (Γ.pureActionReward k p j / T k - Real.log Z) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hlog_j j]
        _ = (p k ⬝ᵥ Γ.pureActionReward k p) / T k - Real.log Z := by
            simp_rw [mul_sub, mul_div_assoc', Finset.sum_sub_distrib, ← Finset.sum_div,
              ← Finset.sum_mul, h1, hpk.isProbDist.sum_eq_one, one_mul]
    rw [hlog_j i, hsum_log]
    field_simp [hTk]
    ring

/-- Existence of a Quantal Response Equilibrium (`polymatrix.tex:89`, `appendix_v2.tex:180`) in any
finite polymatrix game with positive exploration rates `∀ k, 0 < T k`, via Brouwer's fixed-point
theorem on `mixedProfiles S`. -/
theorem exists_isQRE [∀ k, Nonempty (S k)] (Γ : PolymatrixGame V S) {T : V → ℝ}
    (hT : ∀ k, 0 < T k) :
    ∃ p, IsQRE Γ T p := by
  let F : (∀ k, S k → ℝ) → (∀ k, S k → ℝ) :=
    fun x k ↦ gibbsWeight (T k) (Γ.pureActionReward k x)
  have hF_cont : Continuous F :=
    continuous_pi fun k ↦ (continuous_gibbsWeight (T k)).comp (Γ.continuous_pureActionReward k)
  have hF_mem : ∀ x, F x ∈ mixedProfiles S := fun x ↦
    mem_mixedProfiles_iff.mpr fun k ↦
      (isInteriorProbDist_gibbsWeight (T k) (Γ.pureActionReward k x)).isProbDist
  let f : C(mixedProfiles S, mixedProfiles S) :=
    ⟨fun x ↦ ⟨F x.1, hF_mem x.1⟩, (hF_cont.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨⟨p, _⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex
    isCompact_mixedProfiles convex_mixedProfiles nonempty_mixedProfiles f
  have hp_eq : F p = p := congrArg Subtype.val hfix
  exact ⟨p, (isQRE_iff_boltzmann_fixedPt hT).mpr fun k i ↦ (congrFun (congrFun hp_eq k) i).symm⟩

/-- QRE orthogonality identity (`\eqref{eq:eqprop}`, `\eqref{eq:appendix:eqprop}`): for any QRE `p`
and any mixed strategy `xk` of player `k`,
$(x_k - p_k)^\top (r_k(p) - T_k \ln p_k) = 0$. -/
theorem isQRE_orthogonality {Γ : PolymatrixGame V S} {T : V → ℝ} {p : ∀ k, S k → ℝ}
    (hp : IsQRE Γ T p) (k : V) {xk : S k → ℝ} (hxk : IsProbDist xk) :
    (xk - p k) ⬝ᵥ (fun i ↦ Γ.pureActionReward k p i - T k * Real.log (p k i)) = 0 := by
  obtain ⟨hp_int, hp_eq⟩ := isQRE_iff.mp hp
  let c : ℝ := (p k ⬝ᵥ Γ.pureActionReward k p) - T k * ∑ j : S k, p k j * Real.log (p k j)
  have hconst : ∀ i : S k, Γ.pureActionReward k p i - T k * Real.log (p k i) = c := fun i ↦ by
    have hi := hp_eq k i; dsimp only [c]; linarith
  have hpk := (mem_profileInterior_iff.mp hp_int k).isProbDist
  simp only [dotProduct, Pi.sub_apply, hconst]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, hxk.sum_eq_one, hpk.sum_eq_one, sub_self,
    zero_mul]

/-- **Theorem 3.2 (`\label{thm:preliminary}`, Interior Fixed Points of the Q-Learning Dynamics)**:
in any polymatrix game `Γ` with positive exploration rates `∀ k, 0 < T k`, the interior fixed
points of `qLearningField Γ T` are the solutions of the Boltzmann system `\eqref{eq:qre}`, always
exist, coincide with `IsQRE Γ T`, and satisfy the orthogonality identity `\eqref{eq:eqprop}` for
all `k : V` and `xk ∈ Δ(S k)`. -/
theorem theorem_3_2_interior_fixed_points [∀ k, Nonempty (S k)]
    (Γ : PolymatrixGame V S) {T : V → ℝ} (hT : ∀ k, 0 < T k) :
    (∀ p : ∀ k, S k → ℝ,
      ((p ∈ profileInterior S ∧ qLearningField Γ T p = 0) ↔
        ∀ (k : V) (i : S k), p k i = gibbsWeight (T k) (Γ.pureActionReward k p) i) ∧
      ((p ∈ profileInterior S ∧ qLearningField Γ T p = 0) ↔ IsQRE Γ T p)) ∧
    (∃ p, p ∈ profileInterior S ∧ qLearningField Γ T p = 0) ∧
    (∀ p : ∀ k, S k → ℝ, p ∈ profileInterior S → qLearningField Γ T p = 0 →
      ∀ (k : V) {xk : S k → ℝ}, IsProbDist xk →
        (xk - p k) ⬝ᵥ (fun i ↦ Γ.pureActionReward k p i - T k * Real.log (p k i)) = 0) := by
  refine ⟨fun p ↦ ⟨interior_fixedPt_iff_isQRE.trans (isQRE_iff_boltzmann_fixedPt hT),
    interior_fixedPt_iff_isQRE⟩, ?_, fun p hp hf k _ hxk ↦
      isQRE_orthogonality (interior_fixedPt_iff_isQRE.mp ⟨hp, hf⟩) k hxk⟩
  obtain ⟨p, hp⟩ := exists_isQRE Γ hT
  exact ⟨p, interior_fixedPt_iff_isQRE.mpr hp⟩

end Theorem32

/-! ### 2. Forward invariance of `profileInterior S` and global ODE well-posedness -/

section ForwardInvariance

private def coordCLM {V : Type*} {S : V → Type*} (k : V) (i : S k) :
    (∀ l, S l → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S k ↦ ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun l : V ↦ S l → ℝ) k)

private def posOrthant {V : Type*} (S : V → Type*) : Set (∀ k, S k → ℝ) :=
  {y | ∀ k i, 0 < y k i}

private lemma isOpen_posOrthant {V : Type*} [Finite V] {S : V → Type*} [∀ k, Finite (S k)] :
    IsOpen (posOrthant S) := by
  have heq : posOrthant S = ⋂ k : V, ⋂ i : S k, (coordCLM k i) ⁻¹' Ioi 0 := by
    ext y; simp [posOrthant, coordCLM]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (coordCLM k i).continuous

private lemma hasDerivWithinAt_coord {V : Type*} [Finite V] {S : V → Type*} [∀ k, Finite (S k)]
    {x : ℝ → ∀ k, S k → ℝ} {v : ∀ k, S k → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (k : V) (i : S k) :
    HasDerivWithinAt (fun u ↦ x u k i) (v k i) s t := by
  let _ := Fintype.ofFinite V
  let _ := fun l ↦ Fintype.ofFinite (S l)
  exact (coordCLM k i).hasFDerivAt.comp_hasDerivWithinAt t hx

variable {V : Type*} [Fintype V] {S : V → Type*} [∀ k, Fintype (S k)]

/-- Algebraic sum identity for `qLearningField`: for any profile `x : ∀ k, S k → ℝ`,
$\sum_{i \in S_k} f_{ki}(x) = (1 - \sum_{i \in S_k} x_{ki})(x_k^\top r_k(x) - T_k \sum_j x_{kj}
\ln x_{kj})$. -/
theorem sum_qLearningField_eq (Γ : PolymatrixGame V S) (T : V → ℝ)
    (x : ∀ k, S k → ℝ) (k : V) :
    ∑ i : S k, qLearningField Γ T x k i =
      (1 - ∑ i : S k, x k i) *
        ((x k ⬝ᵥ Γ.pureActionReward k x) - T k * ∑ j : S k, x k j * Real.log (x k j)) := by
  have hdot : ∑ i : S k, x k i * Γ.pureActionReward k x i = x k ⬝ᵥ Γ.pureActionReward k x := rfl
  let u : ℝ := x k ⬝ᵥ Γ.pureActionReward k x
  let h : ℝ := ∑ j : S k, x k j * Real.log (x k j)
  have hexp : ∀ i : S k, qLearningField Γ T x k i =
      x k i * Γ.pureActionReward k x i - x k i * u -
        T k * (x k i * Real.log (x k i)) + x k i * (T k * h) := fun i ↦ by
    simp only [qLearningField_apply, u, h]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hdot]
  change u - (∑ i : S k, x k i) * u - T k * h + (∑ i : S k, x k i) * (T k * h) =
    (1 - ∑ i : S k, x k i) * (u - T k * h)
  ring

private lemma contDiffOn_qLearningField (Γ : PolymatrixGame V S) (T : V → ℝ) :
    ContDiffOn ℝ 1 (qLearningField Γ T) (posOrthant S) := by
  classical
  refine contDiffOn_pi.mpr fun k ↦ contDiffOn_pi.mpr fun i x hx ↦ ?_
  have hc : ∀ (l : V) (m : S l), ContDiffAt ℝ 1 (fun y : ∀ k', S k' → ℝ ↦ y l m) x :=
    fun l m ↦ (coordCLM l m).contDiff.contDiffAt
  have hrew : ∀ j : S k, ContDiffAt ℝ 1 (fun y : ∀ l, S l → ℝ ↦ Γ.pureActionReward k y j) x :=
    fun j ↦ by
      simp_rw [Γ.pureActionReward_eq_sum]
      exact ContDiffAt.sum fun l _ ↦ ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (hc l m)
  have hdot : ContDiffAt ℝ 1 (fun y : ∀ l, S l → ℝ ↦ y k ⬝ᵥ Γ.pureActionReward k y) x :=
    ContDiffAt.sum fun j _ ↦ (hc k j).mul (hrew j)
  have hlog : ∀ j : S k, ContDiffAt ℝ 1 (fun y : ∀ l, S l → ℝ ↦ Real.log (y k j)) x :=
    fun j ↦ (hc k j).log (hx k j).ne'
  have hent : ContDiffAt ℝ 1
      (fun y : ∀ l, S l → ℝ ↦ ∑ j : S k, y k j * Real.log (y k j)) x :=
    ContDiffAt.sum fun j _ ↦ (hc k j).mul (hlog j)
  simp_rw [qLearningField_apply]
  exact ((hc k i).mul (((hrew i).sub hdot).sub
    ((contDiffAt_const (c := T k)).mul ((hlog i).sub hent)))).contDiffWithinAt

private lemma hasDerivWithinAt_sum_fn {α : Type*} (u : Finset α) {f : α → ℝ → ℝ}
    {f' : α → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : ∀ a ∈ u, HasDerivWithinAt (f a) (f' a) s t) :
    HasDerivWithinAt (fun x ↦ ∑ a ∈ u, f a x) (∑ a ∈ u, f' a) s t := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivWithinAt_const t s (0 : ℝ)
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_sum_finset {α X : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_Icc_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {b : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) b, HasDerivWithinAt f (f' s) (Ici 0) s) :
    ContinuousOn f (Icc 0 b) := fun s hs ↦
  hs.1.eq_or_lt.elim (fun h ↦ h ▸ (hf 0 (h ▸ hs)).continuousWithinAt.mono Icc_subset_Ici_self)
    fun hs_pos ↦ ((hf s hs).hasDerivAt (Ici_mem_nhds hs_pos)).continuousAt.continuousWithinAt

private lemma continuousOn_Ici_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E}
    (hf : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' s) (Ici 0) s) :
    ContinuousOn f (Ici 0) := fun s hs ↦
  (show (0 : ℝ) ≤ s from hs).eq_or_lt.elim (fun h ↦ h ▸ (hf 0 (h ▸ hs)).continuousWithinAt)
    fun hs_pos ↦ ((hf s hs).hasDerivAt (Ici_mem_nhds hs_pos)).continuousAt.continuousWithinAt

private lemma continuous_dot_pureActionReward (Γ : PolymatrixGame V S) (k : V) :
    Continuous (fun y : ∀ l, S l → ℝ ↦ y k ⬝ᵥ Γ.pureActionReward k y) := by
  simp_rw [← PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward]
  exact Γ.continuous_mixedPayoff k

omit [Fintype V] in
private lemma continuous_sum_mul_log (S : V → Type*) [∀ k, Fintype (S k)] (k : V) :
    Continuous (fun y : ∀ l, S l → ℝ ↦ ∑ j : S k, y k j * Real.log (y k j)) :=
  continuous_sum_finset Finset.univ fun j _ ↦
    Real.continuous_mul_log.comp (coordCLM k j).continuous

private lemma continuous_qLearningLogRate (Γ : PolymatrixGame V S) (T : V → ℝ) (k : V) (i : S k) :
    Continuous (fun y : ∀ l, S l → ℝ ↦
      Γ.pureActionReward k y i - (y k ⬝ᵥ Γ.pureActionReward k y) +
        T k * ∑ j : S k, y k j * Real.log (y k j)) :=
  (((continuous_apply i).comp (Γ.continuous_pureActionReward k)).sub
    (continuous_dot_pureActionReward Γ k)).add
    (continuous_const.mul (continuous_sum_mul_log S k))

private lemma sum_eq_one_on_Icc {Γ : PolymatrixGame V S} {T : V → ℝ}
    {γ : ℝ → ∀ k, S k → ℝ} {b : ℝ} (h0 : γ 0 ∈ profileInterior S)
    (hderiv : ∀ s ∈ Icc 0 b, HasDerivWithinAt γ (qLearningField Γ T (γ s)) (Ici 0) s) :
    ∀ t ∈ Icc 0 b, ∀ k : V, ∑ i : S k, γ t k i = 1 := by
  have hcont : ContinuousOn γ (Icc 0 b) := continuousOn_Icc_of_hasDerivWithinAt_Ici hderiv
  intro t ht k
  let g : ℝ → ℝ := fun s ↦ (∑ i : S k, γ s k i) - 1
  let φ : ℝ → ℝ := fun s ↦
    (γ s k ⬝ᵥ Γ.pureActionReward k (γ s)) - T k * ∑ j : S k, γ s k j * Real.log (γ s k j)
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    ((continuous_sum_finset Finset.univ fun i _ ↦ (coordCLM k i).continuous).comp_continuousOn
      hcont).sub continuousOn_const
  have hφ_cont : ContinuousOn φ (Icc 0 b) :=
    ((continuous_dot_pureActionReward Γ k).sub
      (continuous_const.mul (continuous_sum_mul_log S k))).comp_continuousOn hcont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [(mem_profileInterior_iff.mp h0 k).isProbDist.sum_eq_one, sub_self]
  have hgd : ∀ s ∈ Ico 0 b, HasDerivWithinAt g (-g s * φ s) (Ici s) s := fun s hs ↦ by
    have hsum_d := hasDerivWithinAt_sum_fn Finset.univ fun i _ ↦
      (hasDerivWithinAt_coord (hderiv s ⟨hs.1, hs.2.le⟩) k i).mono (Ici_subset_Ici.mpr hs.1)
    refine (hsum_d.sub_const 1).congr_deriv ?_
    rw [sum_qLearningField_eq]; dsimp only [g, φ]; ring
  have hbound : ∀ s ∈ Ico 0 b, ‖-g s * φ s‖ ≤ M * ‖g s‖ := fun s hs ↦ by
    rw [norm_mul, norm_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg_cont hgd hg0 hbound t ht
  dsimp only [g] at hzero; linarith

private lemma exists_barrierRate (Γ : PolymatrixGame V S) {T : V → ℝ} (hT : ∀ k, 0 ≤ T k) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ mixedProfiles S, ∀ (k : V) (i : S k), 0 < y k i →
      -C * y k i ≤ qLearningField Γ T y k i := by
  let ψ : (∀ l, S l → ℝ) → ∀ k, S k → ℝ := fun y k i ↦
    Γ.pureActionReward k y i - (y k ⬝ᵥ Γ.pureActionReward k y) +
      T k * ∑ j : S k, y k j * Real.log (y k j)
  have hψ_cont : Continuous ψ :=
    continuous_pi fun k ↦ continuous_pi fun i ↦ continuous_qLearningLogRate Γ T k i
  obtain ⟨M, hM⟩ := isCompact_mixedProfiles.exists_bound_of_continuousOn hψ_cont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun y hy k i hy_pos ↦ ?_⟩
  have hyk := mem_mixedProfiles_iff.mp hy k
  have hy_le_one : y k i ≤ 1 := by
    rw [← hyk.sum_eq_one]
    exact Finset.single_le_sum (f := y k) (fun j _ ↦ hyk.nonneg j) (Finset.mem_univ i)
  have hψ_abs : |ψ y k i| ≤ max M 0 + 1 := by
    have h1 : ‖ψ y k i‖ ≤ ‖ψ y‖ :=
      (norm_le_pi_norm (ψ y k) i).trans (norm_le_pi_norm (ψ y) k)
    rw [Real.norm_eq_abs] at h1
    linarith [h1, hM y hy, le_max_left M 0]
  have hlog_nn : 0 ≤ -T k * Real.log (y k i) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (hT k) (Real.log_nonpos hy_pos.le hy_le_one)]
  have hbr : -(max M 0 + 1) ≤ ψ y k i - T k * Real.log (y k i) := by
    linarith [neg_le_of_abs_le hψ_abs]
  have hq : qLearningField Γ T y k i = y k i * (ψ y k i - T k * Real.log (y k i)) := by
    rw [qLearningField_apply]; dsimp only [ψ]; ring
  rw [hq, mul_comm (-(max M 0 + 1))]
  exact mul_le_mul_of_nonneg_left hbr hy_pos.le

private lemma coord_exp_lower_bound_on_Icc {Γ : PolymatrixGame V S} {T : V → ℝ} {C : ℝ}
    (hC : ∀ y ∈ mixedProfiles S, ∀ (k : V) (i : S k), 0 < y k i →
      -C * y k i ≤ qLearningField Γ T y k i)
    {γ : ℝ → ∀ k, S k → ℝ} {b : ℝ} (hb : 0 ≤ b) (h0 : γ 0 ∈ profileInterior S)
    (hderiv : ∀ s ∈ Icc 0 b, HasDerivWithinAt γ (qLearningField Γ T (γ s)) (Ici 0) s)
    (hpos : ∀ s ∈ Ico 0 b, γ s ∈ posOrthant S) (k : V) (i : S k) :
    γ 0 k i * Real.exp (-C * b) ≤ γ b k i := by
  have hsum : ∀ s ∈ Icc 0 b, ∀ l : V, ∑ j : S l, γ s l j = 1 := sum_eq_one_on_Icc h0 hderiv
  have hcont : ContinuousOn γ (Icc 0 b) := continuousOn_Icc_of_hasDerivWithinAt_Ici hderiv
  let W : ℝ → ℝ := fun s ↦ -(Real.exp (C * s) * γ s k i)
  let W' : ℝ → ℝ := fun s ↦ -(Real.exp (C * s) * (C * γ s k i + qLearningField Γ T (γ s) k i))
  have hW_cont : ContinuousOn W (Icc 0 b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((coordCLM k i).continuous.comp_continuousOn hcont)).neg
  have hW_deriv : ∀ s ∈ Ico 0 b, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦ by
    have hexp_d : HasDerivWithinAt (fun u ↦ Real.exp (C * u)) (C * Real.exp (C * s)) (Ici s) s := by
      simpa only [id_eq, mul_one, mul_comm (Real.exp (C * s)) C] using
        (((hasDerivAt_id s).const_mul C).exp).hasDerivWithinAt (s := Ici s)
    have hγ_d : HasDerivWithinAt (fun u ↦ γ u k i) (qLearningField Γ T (γ s) k i) (Ici s) s :=
      (hasDerivWithinAt_coord (hderiv s ⟨hs.1, hs.2.le⟩) k i).mono (Ici_subset_Ici.mpr hs.1)
    exact (hexp_d.mul hγ_d).neg.congr_deriv (by dsimp only [W']; ring)
  have hW_le : ∀ s ∈ Ico 0 b, W' s ≤ -(0 : ℝ) * W s := fun s hs ↦ by
    simp only [neg_zero, zero_mul]
    have hmem : γ s ∈ mixedProfiles S := mem_mixedProfiles_iff.mpr fun l ↦
      ⟨fun j ↦ (hpos s hs l j).le, hsum s ⟨hs.1, hs.2.le⟩ l⟩
    have hge := hC (γ s) hmem k i (hpos s hs k i)
    have := mul_nonneg (Real.exp_pos (C * s)).le (by linarith : 0 ≤ C * γ s k i + _)
    dsimp only [W']; linarith
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le
    ⟨hb, le_rfl⟩
  simp only [W, mul_zero, zero_mul, sub_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at hcomp
  have hmul := mul_le_mul_of_nonneg_right (by linarith : γ 0 k i ≤ Real.exp (C * b) * γ b k i)
    (Real.exp_pos (-C * b)).le
  rwa [mul_comm (Real.exp (C * b)), mul_assoc, ← Real.exp_add,
    show C * b + -C * b = 0 by ring, Real.exp_zero, mul_one] at hmul

/-- Forward invariance of `profileInterior S` under smooth Q-learning: for nonnegative exploration
rates `∀ k, 0 ≤ T k`, every trajectory `IsQLearningTrajectory Γ T x` remains in
`profileInterior S` for all `t ≥ 0`. -/
theorem IsQLearningTrajectory.mem_profileInterior {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x) :
    ∀ t ∈ Ici (0 : ℝ), x t ∈ profileInterior S := by
  obtain ⟨hx0, hx_deriv⟩ := isQLearningTrajectory_iff.mp hx
  obtain ⟨C, _, hC⟩ := exists_barrierRate Γ hT
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt_Ici hx_deriv
  have hsum : ∀ t ∈ Ici (0 : ℝ), ∀ k : V, ∑ i : S k, x t k i = 1 := fun t ht k ↦
    sum_eq_one_on_Icc hx0 (fun s hs ↦ hx_deriv s hs.1) t ⟨ht, le_rfl⟩ k
  have hpos_all : ∀ t ∈ Ici (0 : ℝ), x t ∈ posOrthant S := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hnot_pos⟩ := hnot
    let B : Set ℝ := {t ∈ Ici (0 : ℝ) | x t ∉ posOrthant S}
    have hB_closed : IsClosed B :=
      hx_cont.preimage_isClosed_of_isClosed isClosed_Ici isOpen_posOrthant.isClosed_compl
    have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1⟩
    let tstar : ℝ := sInf B
    have htstar_mem : tstar ∈ B := hB_closed.csInf_mem ⟨t₁, ht₁, hnot_pos⟩ hB_bdd
    have h0_pos : x 0 ∈ posOrthant S := fun k i ↦ (mem_profileInterior_iff.mp hx0 k).pos i
    have hIco_pos : ∀ s ∈ Ico 0 tstar, x s ∈ posOrthant S := fun s hs ↦ by
      by_contra hs_not; exact (not_le_of_gt hs.2) (csInf_le hB_bdd ⟨hs.1, hs_not⟩)
    refine htstar_mem.2 fun k i ↦ ?_
    have hlb := coord_exp_lower_bound_on_Icc hC htstar_mem.1 hx0
      (fun s hs ↦ hx_deriv s hs.1) hIco_pos k i
    exact lt_of_lt_of_le (mul_pos (h0_pos k i) (Real.exp_pos _)) hlb
  exact fun t ht ↦ mem_profileInterior_iff.mpr fun k ↦
    isInteriorProbDist_iff.mpr ⟨⟨fun i ↦ (hpos_all t ht k i).le, hsum t ht k⟩,
      fun i ↦ hpos_all t ht k i⟩

/-- Forward uniqueness on `[0, ∞)` for smooth Q-learning trajectories starting from the same
initial profile `x 0 = y 0`. -/
theorem isQLearningTrajectory_eqOn_Ici {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x y : ℝ → ∀ k, S k → ℝ}
    (hx : IsQLearningTrajectory Γ T x) (hy : IsQLearningTrajectory Γ T y)
    (h0 : x 0 = y 0) :
    EqOn x y (Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_posOrthant (contDiffOn_qLearningField Γ T)
    (fun t ht ↦ ⟨fun k i ↦ (mem_profileInterior_iff.mp (hx.mem_profileInterior hT t ht) k).pos i,
      (isQLearningTrajectory_iff.mp hx).2 t ht⟩)
    (fun t ht ↦ ⟨fun k i ↦ (mem_profileInterior_iff.mp (hy.mem_profileInterior hT t ht) k).pos i,
      (isQLearningTrajectory_iff.mp hy).2 t ht⟩)
    h0

/-- Global forward existence and uniqueness of a smooth Q-learning trajectory starting at any
interior profile `x₀ ∈ profileInterior S` (extended constantly by `x₀` on `(-∞, 0)`). -/
theorem existsUnique_isQLearningTrajectory {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x₀ : ∀ k, S k → ℝ} (hx₀ : x₀ ∈ profileInterior S) :
    ∃! x : ℝ → ∀ k, S k → ℝ,
      (∀ t < 0, x t = x₀) ∧ x 0 = x₀ ∧ IsQLearningTrajectory Γ T x := by
  have hx₀_pos : x₀ ∈ posOrthant S := fun k i ↦ (mem_profileInterior_iff.mp hx₀ k).pos i
  obtain ⟨C, hC_pos, hC⟩ := exists_barrierRate Γ hT
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_posOrthant (contDiffOn_qLearningField Γ T) hx₀_pos
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      let b : ℝ := sSup J
      have hb_pos : 0 < b :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco_sub : Ico 0 b ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      let Kb : Set (∀ k, S k → ℝ) :=
        mixedProfiles S ∩ ⋂ k : V, ⋂ i : S k, (coordCLM k i) ⁻¹' Ici (x₀ k i * Real.exp (-C * b))
      have hKb_compact : IsCompact Kb := isCompact_mixedProfiles.inter_right
        (isClosed_iInter fun k ↦ isClosed_iInter fun i ↦
          isClosed_Ici.preimage (coordCLM k i).continuous)
      have hKb_sub : Kb ⊆ posOrthant S := fun y hy k i ↦
        lt_of_lt_of_le (mul_pos (hx₀_pos k i) (Real.exp_pos _))
          (by simpa [coordCLM] using mem_iInter.mp (mem_iInter.mp hy.2 k) i)
      have hγ_trap : ∀ t ∈ Ico 0 b, γ t ∈ Kb := fun t ht ↦ by
        have hsub_t : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        have hd_t : ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (qLearningField Γ T (γ s)) (Ici 0) s :=
          fun s hs ↦ (hγ_sol s (hsub_t hs)).2.hasDerivWithinAt
        have h0_γ : γ 0 ∈ profileInterior S := hγ0.symm ▸ hx₀
        refine ⟨mem_mixedProfiles_iff.mpr fun k ↦
          ⟨fun i ↦ ((hγ_sol t (hIco_sub ht)).1 k i).le,
            sum_eq_one_on_Icc h0_γ hd_t t ⟨ht.1, le_rfl⟩ k⟩,
          mem_iInter.mpr fun k ↦ mem_iInter.mpr fun i ↦ ?_⟩
        have hlb := coord_exp_lower_bound_on_Icc hC ht.1 h0_γ hd_t
          (fun s hs ↦ (hγ_sol s (hsub_t ⟨hs.1, hs.2.le⟩)).1) k i
        rw [hγ0] at hlb
        have hexp_mono : Real.exp (-C * b) ≤ Real.exp (-C * t) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2])
        exact (mul_le_mul_of_nonneg_left hexp_mono (hx₀_pos k i).le).trans hlb
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
          (hescape hbdd Kb hKb_compact hKb_sub)).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  let x : ℝ → ∀ k, S k → ℝ := fun t ↦ if t < 0 then x₀ else γ t
  have hx0_eq : x 0 = x₀ := by simp [x, hγ0]
  have hx_eqOn : EqOn x γ (Ici 0) := fun t ht ↦ by simp [x, not_lt.mpr ht]
  have hx_traj : IsQLearningTrajectory Γ T x := by
    refine isQLearningTrajectory_iff.mpr ⟨hx0_eq.symm ▸ hx₀, fun t ht ↦ ?_⟩
    have hd := (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt (s := Ici 0)
    rw [← hx_eqOn ht] at hd
    exact hd.congr hx_eqOn (hx_eqOn ht)
  refine ⟨x, ⟨fun t ht ↦ by simp [x, ht], hx0_eq, hx_traj⟩, fun y ⟨hy_neg, hy0, hy_traj⟩ ↦ ?_⟩
  ext t k i
  rcases lt_or_ge t 0 with ht_neg | ht_nn
  · rw [hy_neg t ht_neg]; simp [x, ht_neg]
  · exact congrFun (congrFun
      (isQLearningTrajectory_eqOn_Ici hT hy_traj hx_traj (hy0.trans hx0_eq.symm) ht_nn) k) i

/-- Global forward existence of a smooth Q-learning trajectory from any interior initial profile
`x₀ ∈ profileInterior S` under nonnegative exploration rates `∀ k, 0 ≤ T k`. -/
theorem exists_isQLearningTrajectory {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x₀ : ∀ k, S k → ℝ} (hx₀ : x₀ ∈ profileInterior S) :
    ∃ x : ℝ → ∀ k, S k → ℝ, x 0 = x₀ ∧ IsQLearningTrajectory Γ T x := by
  obtain ⟨x, ⟨-, hx0, hx⟩, -⟩ := existsUnique_isQLearningTrajectory hT hx₀
  exact ⟨x, hx0, hx⟩

/-- Boundary invariance for zero coordinates (`polymatrix.tex:65`): under nonnegative exploration
rates `∀ k, 0 ≤ T k`, any simplex-valued forward trajectory of `qLearningField Γ T` starting with
`x 0 k i = 0` satisfies `x t k i = 0` for all `t ≥ 0`. -/
theorem apply_eq_zero_of_qLearning_boundary {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x : ℝ → ∀ k, S k → ℝ}
    (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ mixedProfiles S)
    (hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (qLearningField Γ T (x t)) (Ici 0) t)
    {k : V} {i : S k} (hx0 : x 0 k i = 0) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    x t k i = 0 := by
  by_contra hne
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt_Ici hx_deriv
  have hx_coord_cont : ContinuousOn (fun s ↦ x s k i) (Icc 0 t) :=
    (coordCLM k i).continuous.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self)
  have hxt_pos : 0 < x t k i :=
    lt_of_le_of_ne ((mem_mixedProfiles_iff.mp (hx_mem t ht) k).nonneg i) (Ne.symm hne)
  let Z : Set ℝ := {s ∈ Icc 0 t | x s k i = 0}
  have hZ_closed : IsClosed Z :=
    hx_coord_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hx0⟩
  have hZ_bdd : BddAbove Z := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have ht₀_lt : t₀ < t :=
    lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ hxt_pos.ne' (heq ▸ ht₀_mem.2)
  have hIoc_pos : ∀ s ∈ Ioc t₀ t, 0 < x s k i := fun s hs ↦ by
    have hs_Icc : s ∈ Icc 0 t := ⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩
    have hs_ne : x s k i ≠ 0 := fun h0 ↦
      (not_le_of_gt hs.1) (le_csSup hZ_bdd ⟨hs_Icc, h0⟩)
    exact lt_of_le_of_ne
      ((mem_mixedProfiles_iff.mp (hx_mem s (Icc_subset_Ici_self hs_Icc)) k).nonneg i)
      (Ne.symm hs_ne)
  let φ : (∀ l, S l → ℝ) → ℝ := fun y ↦
    -(Γ.pureActionReward k y i - (y k ⬝ᵥ Γ.pureActionReward k y) +
      T k * ∑ j : S k, y k j * Real.log (y k j))
  have hφ_cont : Continuous φ := (continuous_qLearningLogRate Γ T k i).neg
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ_cont.comp_continuousOn (hx_cont.mono Icc_subset_Ici_self))
  let M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right M0 0
  have hφ_le : ∀ s ∈ Icc 0 t, |φ (x s)| ≤ M := fun s hs ↦
    (Real.norm_eq_abs _ ▸ hM0 s hs).trans (le_max_left M0 0)
  let B : ℝ := Real.exp (T k * t) * (-Real.log (x t k i)) + M * Real.exp (T k * t) * t
  have hlb : ∀ δ ∈ Ioo t₀ t, Real.exp (-B) ≤ x δ k i := fun δ hδ ↦ by
    let g : ℝ → ℝ := fun s ↦
      -(Real.exp (T k * s) * (-Real.log (x s k i)) + M * Real.exp (T k * t) * s)
    have hg_cont : ContinuousOn g (Icc δ t) := by
      have hsub : Icc δ t ⊆ Ioc t₀ t := fun s hs ↦ ⟨lt_of_lt_of_le hδ.1 hs.1, hs.2⟩
      have hsub0 : Icc δ t ⊆ Icc 0 t := fun s hs ↦ ⟨ht₀_mem.1.1.trans (hsub hs).1.le, hs.2⟩
      have hexp : ContinuousOn (fun s : ℝ ↦ Real.exp (T k * s)) (Icc δ t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hlog : ContinuousOn (fun s ↦ Real.log (x s k i)) (Icc δ t) :=
        (hx_coord_cont.mono hsub0).log fun s hs ↦ (hIoc_pos s (hsub hs)).ne'
      exact ((hexp.mul hlog.neg).add (continuousOn_const.mul continuousOn_id)).neg
    have hg_deriv : ∀ s ∈ Ico δ t,
        HasDerivWithinAt g (-(Real.exp (T k * s) * φ (x s) + M * Real.exp (T k * t)))
          (Ici s) s := fun s hs ↦ by
      have hs_Ioc : s ∈ Ioc t₀ t := ⟨lt_of_lt_of_le hδ.1 hs.1, hs.2.le⟩
      have hs_pos : 0 < s := lt_of_le_of_lt ht₀_mem.1.1 hs_Ioc.1
      have hxs_pos : 0 < x s k i := hIoc_pos s hs_Ioc
      have hxd : HasDerivAt (fun u ↦ x u k i) (qLearningField Γ T (x s) k i) s :=
        (hasDerivWithinAt_coord (hx_deriv s hs_pos.le) k i).hasDerivAt (Ici_mem_nhds hs_pos)
      have hlogd : HasDerivAt (fun u ↦ Real.log (x u k i))
          (-φ (x s) - T k * Real.log (x s k i)) s := by
        refine (hxd.log hxs_pos.ne').congr_deriv ?_
        rw [qLearningField_apply, mul_div_cancel_left₀ _ hxs_pos.ne']
        dsimp only [φ]; ring
      have hexpd : HasDerivAt (fun u : ℝ ↦ Real.exp (T k * u)) (T k * Real.exp (T k * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (T k)).exp
      have hprod : HasDerivAt (fun u ↦ Real.exp (T k * u) * (-Real.log (x u k i)))
          (Real.exp (T k * s) * φ (x s)) s := by
        convert hexpd.mul hlogd.neg using 1
        dsimp only [Pi.neg_apply]
        ring
      have hline : HasDerivAt (fun u : ℝ ↦ M * Real.exp (T k * t) * u)
          (M * Real.exp (T k * t)) s := by
        simpa using (hasDerivAt_id s).const_mul (M * Real.exp (T k * t))
      exact (hprod.add hline).neg.hasDerivWithinAt
    have hg_np : ∀ s ∈ Ico δ t,
        -(Real.exp (T k * s) * φ (x s) + M * Real.exp (T k * t)) ≤ -(0 : ℝ) * g s := by
      intro s hs
      simp only [neg_zero, zero_mul]
      have hs_Icc : s ∈ Icc 0 t := ⟨ht₀_mem.1.1.trans (hδ.1.trans_le hs.1).le, hs.2.le⟩
      have h1 : -M ≤ φ (x s) := neg_le_of_abs_le (hφ_le s hs_Icc)
      have hexp_le : Real.exp (T k * s) ≤ Real.exp (T k * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.le (hT k))
      have h2 : -M * Real.exp (T k * s) ≤ Real.exp (T k * s) * φ (x s) := by
        nlinarith [Real.exp_pos (T k * s)]
      have h3 : M * Real.exp (T k * s) ≤ M * Real.exp (T k * t) :=
        mul_le_mul_of_nonneg_left hexp_le hM_nn
      linarith
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hg_cont hg_deriv hg_np
      ⟨hδ.2.le, le_rfl⟩
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, g] at hcomp
    have hδ_Icc : δ ∈ Icc 0 t := ⟨ht₀_mem.1.1.trans hδ.1.le, hδ.2.le⟩
    have hδ_pos : 0 < x δ k i := hIoc_pos δ ⟨hδ.1, hδ.2.le⟩
    have hδ_le_one : x δ k i ≤ 1 := by
      have hk := mem_mixedProfiles_iff.mp (hx_mem δ (Icc_subset_Ici_self hδ_Icc)) k
      rw [← hk.sum_eq_one]
      exact Finset.single_le_sum (f := x δ k) (fun j _ ↦ hk.nonneg j) (Finset.mem_univ i)
    have hlog_nn : 0 ≤ -Real.log (x δ k i) :=
      neg_nonneg.mpr (Real.log_nonpos hδ_pos.le hδ_le_one)
    have hexp_ge1 : 1 ≤ Real.exp (T k * δ) :=
      Real.one_le_exp (mul_nonneg (hT k) hδ_Icc.1)
    have hB : -Real.log (x δ k i) ≤ B := by
      have hMδ : 0 ≤ M * Real.exp (T k * t) * δ :=
        mul_nonneg (mul_nonneg hM_nn (Real.exp_pos _).le) hδ_Icc.1
      nlinarith
    rw [← Real.exp_log hδ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have htend : Tendsto (fun δ ↦ x δ k i) (𝓝[>] t₀) (𝓝 (x t₀ k i)) := by
    have hcont_at : ContinuousWithinAt (fun s ↦ x s k i) (Ici t₀) t₀ :=
      (coordCLM k i).continuous.continuousAt.comp_continuousWithinAt
        ((hx_cont t₀ (Icc_subset_Ici_self ht₀_mem.1)).mono (Ici_subset_Ici.mpr ht₀_mem.1.1))
    exact hcont_at.tendsto.mono_left (nhdsWithin_mono _ fun _ hs ↦ hs.le)
  have hev : ∀ᶠ δ in 𝓝[>] t₀, Real.exp (-B) ≤ x δ k i :=
    mem_of_superset (Ioo_mem_nhdsGT ht₀_lt) fun δ hδ ↦ hlb δ hδ
  have hle0 : Real.exp (-B) ≤ x t₀ k i := ge_of_tendsto htend hev
  rw [ht₀_mem.2] at hle0
  linarith [Real.exp_pos (-B)]

/-- Boundary invariance for unit coordinates (`polymatrix.tex:65`): under nonnegative exploration
rates `∀ k, 0 ≤ T k`, any simplex-valued forward trajectory of `qLearningField Γ T` starting with
`x 0 k i = 1` satisfies `x t k i = 1` for all `t ≥ 0`. -/
theorem apply_eq_one_of_qLearning_boundary {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x : ℝ → ∀ k, S k → ℝ}
    (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ mixedProfiles S)
    (hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (qLearningField Γ T (x t)) (Ici 0) t)
    {k : V} {i : S k} (hx1 : x 0 k i = 1) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    x t k i = 1 := by
  classical
  have hx0_prob := mem_mixedProfiles_iff.mp (hx_mem 0 le_rfl) k
  have hzero0 : ∀ j : S k, j ≠ i → x 0 k j = 0 := fun j hji ↦ by
    have hsum : x 0 k i + ∑ m ∈ Finset.univ.erase i, x 0 k m = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hx0_prob.sum_eq_one]
    have hrest : ∑ m ∈ Finset.univ.erase i, x 0 k m = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hx0_prob.nonneg m).mp hrest j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have hzerot : ∀ j : S k, j ≠ i → x t k j = 0 := fun j hji ↦
    apply_eq_zero_of_qLearning_boundary hT hx_mem hx_deriv (hzero0 j hji) ht
  have hxt_prob := mem_mixedProfiles_iff.mp (hx_mem t ht) k
  have hsumt : x t k i + ∑ m ∈ Finset.univ.erase i, x t k m = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hxt_prob.sum_eq_one]
  have hrestt : ∑ m ∈ Finset.univ.erase i, x t k m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ hzerot m (Finset.ne_of_mem_erase hm)
  linarith

/-- Boundary invariance of `TauCeti.stdSimplexBoundary (S k)` (`polymatrix.tex:65`): if player `k`
starts on `TauCeti.stdSimplexBoundary (S k)` along a simplex-valued trajectory under
`∀ k, 0 ≤ T k`, then `x t k` remains on `TauCeti.stdSimplexBoundary (S k)` for all `t ≥ 0`. -/
theorem mem_stdSimplexBoundary_of_qLearning_boundary {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {x : ℝ → ∀ k, S k → ℝ}
    (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ mixedProfiles S)
    (hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (qLearningField Γ T (x t)) (Ici 0) t)
    {k : V} (hx0 : x 0 k ∈ TauCeti.stdSimplexBoundary (S k)) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    x t k ∈ TauCeti.stdSimplexBoundary (S k) := by
  obtain ⟨_, i, hi⟩ := mem_stdSimplexBoundary_iff_isProbDist.mp hx0
  exact mem_stdSimplexBoundary_iff_isProbDist.mpr ⟨mem_mixedProfiles_iff.mp (hx_mem t ht) k,
    i, apply_eq_zero_of_qLearning_boundary hT hx_mem hx_deriv hi ht⟩

end ForwardInvariance

/-! ### 3. Lemma 4.2: Time derivative of component KL divergence -/

section Lemma42

variable {V : Type*} [Fintype V] {S : V → Type*} [∀ k, Fintype (S k)]

/-- **Lemma 4.2 (`\label{lem:tderivative}`, `\eqref{eq:appendix:timederivative}`)**: along any
smooth Q-learning trajectory `x` (with `∀ k, 0 ≤ T k`) and any Quantal Response Equilibrium `p`,
for each player `k : V` and `t ≥ 0`,
$\frac{d}{dt} D_{\mathrm{KL}}(p_k \| x_k(t)) = (x_k(t) - p_k)^\top (r_k(x(t)) - r_k(p)) -
T_k (D_{\mathrm{KL}}(p_k \| x_k(t)) + D_{\mathrm{KL}}(x_k(t) \| p_k))$. -/
theorem hasDerivWithinAt_discreteKLDiv_trajectory {Γ : PolymatrixGame V S} {T : V → ℝ}
    (hT : ∀ k, 0 ≤ T k) {p : ∀ k, S k → ℝ} (hp : IsQRE Γ T p)
    {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x) (k : V)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ discreteKLDiv (p k) (x s k))
      ((x t k - p k) ⬝ᵥ (Γ.pureActionReward k (x t) - Γ.pureActionReward k p) -
        T k * (discreteKLDiv (p k) (x t k) + discreteKLDiv (x t k) (p k)))
      (Ici 0) t := by
  have hpk : IsInteriorProbDist (p k) := mem_profileInterior_iff.mp (isQRE_iff.mp hp).1 k
  have hxtk : IsInteriorProbDist (x t k) :=
    mem_profileInterior_iff.mp (hx.mem_profileInterior hT t ht) k
  have heqOn : EqOn (fun s ↦ discreteKLDiv (p k) (x s k))
      (fun s ↦ ∑ i : S k, (p k i * Real.log (p k i) - p k i * Real.log (x s k i))) (Ici 0) :=
    fun s hs ↦ by
      dsimp only
      have hxsk := mem_profileInterior_iff.mp (hx.mem_profileInterior hT s hs) k
      rw [discreteKLDiv_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.log_div (hpk.ne_zero i) (hxsk.ne_zero i), mul_sub]
  let g : S k → ℝ := fun i ↦
    Γ.pureActionReward k (x t) i - (x t k ⬝ᵥ Γ.pureActionReward k (x t)) -
      T k * (Real.log (x t k i) - ∑ j : S k, x t k j * Real.log (x t k j))
  have hterm : ∀ i : S k,
      HasDerivWithinAt (fun s ↦ p k i * Real.log (p k i) - p k i * Real.log (x s k i))
        (-(p k i * g i)) (Ici 0) t := fun i ↦ by
    have hxd := hasDerivWithinAt_coord ((isQLearningTrajectory_iff.mp hx).2 t ht) k i
    have hlogd : HasDerivWithinAt (fun s ↦ Real.log (x s k i)) (g i) (Ici 0) t := by
      refine ((Real.hasDerivAt_log (hxtk.ne_zero i)).comp_hasDerivWithinAt t hxd).congr_deriv ?_
      rw [qLearningField_apply, inv_mul_cancel_left₀ (hxtk.ne_zero i)]
    exact ((hlogd.const_mul (p k i)).const_sub (p k i * Real.log (p k i))).congr_deriv (by ring)
  have hsumd : HasDerivWithinAt (fun s ↦ discreteKLDiv (p k) (x s k))
      (∑ i : S k, -(p k i * g i)) (Ici 0) t :=
    (hasDerivWithinAt_sum_fn Finset.univ fun i _ ↦ hterm i).congr heqOn (heqOn ht)
  refine hsumd.congr_deriv ?_
  have horth := isQRE_orthogonality hp k hxtk.isProbDist
  have hsymm := discreteKLDiv_add_symm_eq_dotProduct hpk hxtk
  have h1 : ∑ i : S k, -(p k i * g i) =
      (x t k - p k) ⬝ᵥ (fun i ↦ Γ.pureActionReward k (x t) i - T k * Real.log (x t k i)) := by
    let u : ℝ := x t k ⬝ᵥ Γ.pureActionReward k (x t)
    let h : ℝ := ∑ j : S k, x t k j * Real.log (x t k j)
    have hdot_x : ∑ i : S k, x t k i * Γ.pureActionReward k (x t) i = u := rfl
    have hstep1 : ∀ i : S k, -(p k i * g i) =
        -(p k i * Γ.pureActionReward k (x t) i) + p k i * u +
          T k * (p k i * Real.log (x t k i)) - p k i * (T k * h) := fun i ↦ by
      dsimp only [g, u, h]; ring
    have hstep2 : (x t k - p k) ⬝ᵥ
        (fun i ↦ Γ.pureActionReward k (x t) i - T k * Real.log (x t k i)) =
        u - ∑ i : S k, p k i * Γ.pureActionReward k (x t) i - T k * h +
          T k * ∑ i : S k, p k i * Real.log (x t k i) := by
      have hexp : ∀ i : S k,
          (x t k i - p k i) * (Γ.pureActionReward k (x t) i - T k * Real.log (x t k i)) =
            x t k i * Γ.pureActionReward k (x t) i - p k i * Γ.pureActionReward k (x t) i -
              T k * (x t k i * Real.log (x t k i)) + T k * (p k i * Real.log (x t k i)) :=
        fun _ ↦ by ring
      simp only [dotProduct, Pi.sub_apply]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdot_x]
      rfl
    rw [hstep2]
    simp_rw [hstep1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hpk.isProbDist.sum_eq_one, one_mul]
    ring
  rw [h1, hsymm]
  have h2 : (x t k - p k) ⬝ᵥ (fun i ↦ Γ.pureActionReward k (x t) i - T k * Real.log (x t k i)) -
      (x t k - p k) ⬝ᵥ (fun i ↦ Γ.pureActionReward k p i - T k * Real.log (p k i)) =
      (x t k - p k) ⬝ᵥ (Γ.pureActionReward k (x t) - Γ.pureActionReward k p) -
        T k * ((x t k - p k) ⬝ᵥ fun i ↦ Real.log (x t k i) - Real.log (p k i)) := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [horth, h2]

end Lemma42

/-! ### 4. Theorem 4.1: Exponential convergence and uniqueness of QRE -/

section Theorem41

variable {V : Type*} [Fintype V] {S : V → Type*} [∀ k, Fintype (S k)]

/-- Minimum exploration rate $\min_{k \in V} T_k$ across a nonempty player set `V`. -/
noncomputable def minExplorationRate [Nonempty V] (T : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty T

/-- Definitional equality for `minExplorationRate`. -/
theorem minExplorationRate_def [Nonempty V] (T : V → ℝ) :
    minExplorationRate T = Finset.univ.inf' Finset.univ_nonempty T := by
  rfl

/-- `minExplorationRate T ≤ T k` for every player `k : V`. -/
theorem minExplorationRate_le [Nonempty V] (T : V → ℝ) (k : V) :
    minExplorationRate T ≤ T k :=
  Finset.inf'_le T (Finset.mem_univ k)

/-- Strict positivity of `minExplorationRate T` when `∀ k, 0 < T k`. -/
theorem minExplorationRate_pos [Nonempty V] {T : V → ℝ} (hT : ∀ k, 0 < T k) :
    0 < minExplorationRate T :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hT k

/-- Minimum weight $\min_{k \in V} w_k$ across a nonempty player set `V`. -/
noncomputable def minWeight [Nonempty V] (w : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w

/-- Definitional equality for `minWeight`. -/
theorem minWeight_def [Nonempty V] (w : V → ℝ) :
    minWeight w = Finset.univ.inf' Finset.univ_nonempty w := by
  rfl

/-- `minWeight w ≤ w k` for every player `k : V`. -/
theorem minWeight_le [Nonempty V] (w : V → ℝ) (k : V) :
    minWeight w ≤ w k :=
  Finset.inf'_le w (Finset.mem_univ k)

/-- Strict positivity of `minWeight w` when `∀ k, 0 < w k`. -/
theorem minWeight_pos [Nonempty V] {w : V → ℝ} (hw : ∀ k, 0 < w k) :
    0 < minWeight w :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hw k

private lemma discreteKLDiv_nonneg_of_interior {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsInteriorProbDist p) (hq : IsInteriorProbDist q) :
    0 ≤ discreteKLDiv p q :=
  discreteKLDiv_nonneg hp.isProbDist.nonneg hq.isProbDist.nonneg hp.isProbDist.sum_eq_one
    hq.isProbDist.sum_eq_one fun i hi ↦ (hq.ne_zero i hi).elim

/-- Weighted KL Lyapunov derivative identity (`\eqref{eqn:KLlyapunov}`,
`\eqref{eqn:appendix:KLlyapunov}`): in any weighted zero-sum polymatrix game `Γ` with weights `w`,
along any Q-learning trajectory `x` (with `∀ k, 0 ≤ T k`) and any QRE `p`,
$\frac{d}{dt} D_{\mathrm{KL}(w)}(p \| x(t)) = -\sum_{k \in V} w_k T_k (D_{\mathrm{KL}}(p_k \|
x_k(t)) + D_{\mathrm{KL}}(x_k(t) \| p_k))$. -/
theorem hasDerivWithinAt_weightedKLDiv_trajectory [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 ≤ T k)
    {p : ∀ k, S k → ℝ} (hp : IsQRE Γ T p)
    {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ weightedKLDiv w p (x s))
      (-∑ k : V, w k * T k * (discreteKLDiv (p k) (x t k) + discreteKLDiv (x t k) (p k)))
      (Ici 0) t := by
  have hd : HasDerivWithinAt (fun s ↦ weightedKLDiv w p (x s))
      (∑ k : V, w k * ((x t k - p k) ⬝ᵥ (Γ.pureActionReward k (x t) - Γ.pureActionReward k p) -
        T k * (discreteKLDiv (p k) (x t k) + discreteKLDiv (x t k) (p k)))) (Ici 0) t := by
    simp only [weightedKLDiv_def]
    exact hasDerivWithinAt_sum_fn Finset.univ fun k _ ↦
      (hasDerivWithinAt_discreteKLDiv_trajectory hT hp hx k ht).const_mul (w k)
  refine hd.congr_deriv ?_
  have hpay0 := weighted_payoff_diff_sum_eq_zero hw
    (profileInterior_subset_mixedProfiles (isQRE_iff.mp hp).1)
    (profileInterior_subset_mixedProfiles (hx.mem_profileInterior hT t ht))
  have hsplit : ∑ k : V, w k *
      ((x t k - p k) ⬝ᵥ (Γ.pureActionReward k (x t) - Γ.pureActionReward k p) -
        T k * (discreteKLDiv (p k) (x t k) + discreteKLDiv (x t k) (p k))) =
      (∑ k : V, w k * ((x t k - p k) ⬝ᵥ (Γ.pureActionReward k (x t) - Γ.pureActionReward k p))) -
        ∑ k : V, w k * T k * (discreteKLDiv (p k) (x t k) + discreteKLDiv (x t k) (p k)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hpay0, zero_sub]

/-- Strict Lyapunov negativity (`appendix_v2.tex:336`): when `∀ k, 0 < w k`, `∀ k, 0 < T k`,
`p, y ∈ profileInterior S`, and `y ≠ p`, the weighted KL derivative expression is strictly
negative. -/
theorem weightedKLDiv_deriv_neg_of_ne {w T : V → ℝ} (hw : ∀ k, 0 < w k) (hT : ∀ k, 0 < T k)
    {p y : ∀ k, S k → ℝ} (hp : p ∈ profileInterior S) (hy : y ∈ profileInterior S)
    (hne : y ≠ p) :
    -∑ k : V, w k * T k * (discreteKLDiv (p k) (y k) + discreteKLDiv (y k) (p k)) < 0 := by
  have ⟨k₀, hk₀⟩ : ∃ k, p k ≠ y k := by
    by_contra hall; push Not at hall; exact hne (funext hall).symm
  have hpos : 0 < ∑ k : V, w k * T k * (discreteKLDiv (p k) (y k) + discreteKLDiv (y k) (p k)) := by
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hpk := mem_profileInterior_iff.mp hp k
      have hyk := mem_profileInterior_iff.mp hy k
      exact mul_nonneg (mul_pos (hw k) (hT k)).le
        (add_nonneg (discreteKLDiv_nonneg_of_interior hpk hyk)
          (discreteKLDiv_nonneg_of_interior hyk hpk))
    · have hpk₀ := mem_profileInterior_iff.mp hp k₀
      have hyk₀ := mem_profileInterior_iff.mp hy k₀
      exact mul_pos (mul_pos (hw k₀) (hT k₀))
        (add_pos_of_pos_of_nonneg (discreteKLDiv_pos_of_ne hpk₀.isProbDist hyk₀ hk₀)
          (discreteKLDiv_nonneg_of_interior hyk₀ hpk₀))
  linarith

/-- Exponential differential inequality (`\eqref{eqn:phiexpstability}`, `appendix_v2.tex:338`):
for `∀ k, 0 ≤ w k` and `∀ k, 0 ≤ T k`,
$-\sum_{k \in V} w_k T_k (D_{\mathrm{KL}}(p_k \| y_k) + D_{\mathrm{KL}}(y_k \| p_k)) \le
-(\min_k T_k) D_{\mathrm{KL}(w)}(p \| y)$. -/
theorem weightedKLDiv_deriv_le_neg_minExplorationRate [Nonempty V]
    {w T : V → ℝ} (hw : ∀ k, 0 ≤ w k) (hT : ∀ k, 0 ≤ T k) {p y : ∀ k, S k → ℝ}
    (hp : p ∈ profileInterior S) (hy : y ∈ profileInterior S) :
    -∑ k : V, w k * T k * (discreteKLDiv (p k) (y k) + discreteKLDiv (y k) (p k)) ≤
      -minExplorationRate T * weightedKLDiv w p y := by
  rw [neg_mul, neg_le_neg_iff, weightedKLDiv_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpk := mem_profileInterior_iff.mp hp k
  have hyk := mem_profileInterior_iff.mp hy k
  have h1 := discreteKLDiv_nonneg_of_interior hpk hyk
  have hrem : 0 ≤ w k * T k * discreteKLDiv (y k) (p k) :=
    mul_nonneg (mul_nonneg (hw k) (hT k)) (discreteKLDiv_nonneg_of_interior hyk hpk)
  calc minExplorationRate T * (w k * discreteKLDiv (p k) (y k))
      = w k * (minExplorationRate T * discreteKLDiv (p k) (y k)) := by ring
    _ ≤ w k * (T k * discreteKLDiv (p k) (y k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (minExplorationRate_le T k) h1)
          (hw k)
    _ ≤ w k * T k * (discreteKLDiv (p k) (y k) + discreteKLDiv (y k) (p k)) := by linarith

/-- Exponential decay of `weightedKLDiv w p (x t)` along any smooth Q-learning trajectory in a
weighted zero-sum polymatrix game (`\eqref{eqn:phiexpstability}`). -/
theorem weightedKLDiv_le_exp_decay [Nonempty V] [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 < T k)
    {p : ∀ k, S k → ℝ} (hp : IsQRE Γ T p)
    {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    weightedKLDiv w p (x t) ≤ weightedKLDiv w p (x 0) * Real.exp (-minExplorationRate T * t) := by
  have hT_nn : ∀ k, 0 ≤ T k := fun k ↦ (hT k).le
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ ((isWeightedZeroSum_iff.mp hw).1 k).le
  let Vfn : ℝ → ℝ := fun s ↦ weightedKLDiv w p (x s)
  let V' : ℝ → ℝ := fun s ↦
    -∑ k : V, w k * T k * (discreteKLDiv (p k) (x s k) + discreteKLDiv (x s k) (p k))
  have hd_Ici0 : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Vfn (V' s) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_weightedKLDiv_trajectory hw hT_nn hp hx hs
  have hcont : ContinuousOn Vfn (Ici 0) := continuousOn_Ici_of_hasDerivWithinAt_Ici hd_Ici0
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Vfn (V' s) (Ici s) s :=
    fun s hs ↦ (hd_Ici0 s hs).mono (Ici_subset_Ici.mpr hs)
  have hle : ∀ s ∈ Ici (0 : ℝ), V' s ≤ -minExplorationRate T * Vfn s := fun s hs ↦
    weightedKLDiv_deriv_le_neg_minExplorationRate hw_nn hT_nn (isQRE_iff.mp hp).1
      (hx.mem_profileInterior hT_nn s hs)
  simpa only [Vfn, sub_zero] using
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont hd hle ht

/-- Exponential `L^\infty` norm bound on `x t - p` along any smooth Q-learning trajectory in a
weighted zero-sum polymatrix game, deduced from `weightedKLDiv_le_exp_decay` via Pinsker's
inequality. -/
theorem norm_trajectory_sub_qre_le_exp [Nonempty V] [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 < T k)
    {p : ∀ k, S k → ℝ} (hp : IsQRE Γ T p)
    {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    ‖x t - p‖ ≤ Real.sqrt ((2 / minWeight w) * weightedKLDiv w p (x 0)) *
      Real.exp (-(minExplorationRate T / 2) * t) := by
  have hw_pos : ∀ k, 0 < w k := (isWeightedZeroSum_iff.mp hw).1
  have hw_min : 0 < minWeight w := minWeight_pos hw_pos
  have hp_int : p ∈ profileInterior S := (isQRE_iff.mp hp).1
  have hx0_int : x 0 ∈ profileInterior S := (isQLearningTrajectory_iff.mp hx).1
  have hxt_int : x t ∈ profileInterior S := hx.mem_profileInterior (fun k ↦ (hT k).le) t ht
  let C0 : ℝ := (2 / minWeight w) * weightedKLDiv w p (x 0)
  have hC0_nn : 0 ≤ C0 := mul_nonneg (div_pos zero_lt_two hw_min).le
    (weightedKLDiv_nonneg (fun k ↦ (hw_pos k).le)
      (profileInterior_subset_mixedProfiles hp_int) hx0_int)
  let R : ℝ := Real.sqrt C0 * Real.exp (-(minExplorationRate T / 2) * t)
  have hR_nn : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun k ↦
    (pi_norm_le_iff_of_nonneg hR_nn).mpr fun i ↦ ?_
  have hcoord : ‖(x t - p) k i‖ ≤ l1NormVec (p k - x t k) := by
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
    rw [l1NormVec_apply]
    exact Finset.single_le_sum (f := fun j ↦ |p k j - x t k j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hpin := half_mul_l1NormVec_sq_le_discreteKLDiv
    (mem_profileInterior_iff.mp hp_int k).isProbDist (mem_profileInterior_iff.mp hxt_int k)
  have hkl_nn : ∀ l : V, 0 ≤ discreteKLDiv (p l) (x t l) := fun l ↦
    discreteKLDiv_nonneg_of_interior (mem_profileInterior_iff.mp hp_int l)
      (mem_profileInterior_iff.mp hxt_int l)
  have hkl_le_wkl : minWeight w * discreteKLDiv (p k) (x t k) ≤ weightedKLDiv w p (x t) := by
    refine (mul_le_mul_of_nonneg_right (minWeight_le w k) (hkl_nn k)).trans ?_
    rw [weightedKLDiv_def]
    exact Finset.single_le_sum (f := fun l ↦ w l * discreteKLDiv (p l) (x t l))
      (fun l _ ↦ mul_nonneg (hw_pos l).le (hkl_nn l)) (Finset.mem_univ k)
  have hdecay := weightedKLDiv_le_exp_decay hw hT hp hx ht
  have hsq_le : l1NormVec (p k - x t k) ^ 2 ≤ R ^ 2 := by
    have h1 : (minWeight w / 2) * l1NormVec (p k - x t k) ^ 2 ≤
        weightedKLDiv w p (x 0) * Real.exp (-minExplorationRate T * t) := by
      linarith [mul_le_mul_of_nonneg_left hpin hw_min.le]
    have h2 : l1NormVec (p k - x t k) ^ 2 ≤ C0 * Real.exp (-minExplorationRate T * t) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (div_pos zero_lt_two hw_min).le
      have hcancel : (2 / minWeight w) * (minWeight w / 2) = 1 := by field_simp [hw_min.ne']
      dsimp only [C0]
      linarith [show (2 / minWeight w) * ((minWeight w / 2) * l1NormVec (p k - x t k) ^ 2) =
        l1NormVec (p k - x t k) ^ 2 by rw [← mul_assoc, hcancel, one_mul]]
    have hR_sq : R ^ 2 = C0 * Real.exp (-minExplorationRate T * t) := by
      dsimp only [R]; rw [mul_pow, Real.sq_sqrt hC0_nn, sq, ← Real.exp_add]; congr 2; ring
    rwa [hR_sq]
  have hl1_le : l1NormVec (p k - x t k) ≤ R := by
    nlinarith [l1NormVec_nonneg (p k - x t k), hR_nn]
  exact hcoord.trans hl1_le

private lemma tendsto_const_mul_exp_neg_atTop (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-c * t)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ c * t) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp h1).congr fun t ↦ (neg_mul c t).symm
  have h3 : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp h2
  simpa only [mul_zero] using tendsto_const_nhds.mul h3

/-- Convergence of `weightedKLDiv w p (x t)` to `0` as `t → ∞` along any smooth Q-learning
trajectory in a weighted zero-sum polymatrix game with positive exploration rates. -/
theorem tendsto_weightedKLDiv_zero [Nonempty V] [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 < T k)
    {p : ∀ k, S k → ℝ} (hp : IsQRE Γ T p)
    {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x) :
    Tendsto (fun t ↦ weightedKLDiv w p (x t)) atTop (nhds 0) := by
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ ((isWeightedZeroSum_iff.mp hw).1 k).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_exp_neg_atTop (weightedKLDiv w p (x 0)) (minExplorationRate_pos hT)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact weightedKLDiv_nonneg hw_nn
      (profileInterior_subset_mixedProfiles (isQRE_iff.mp hp).1)
      (hx.mem_profileInterior (fun k ↦ (hT k).le) t ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact weightedKLDiv_le_exp_decay hw hT hp hx ht

/-- Trajectory convergence `x t → p` as `t → ∞` along any smooth Q-learning trajectory in a
weighted zero-sum polymatrix game with positive exploration rates. -/
theorem tendsto_qLearningTrajectory_qre [Nonempty V] [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 < T k)
    {p : ∀ k, S k → ℝ} (hp : IsQRE Γ T p)
    {x : ℝ → ∀ k, S k → ℝ} (hx : IsQLearningTrajectory Γ T x) :
    Tendsto x atTop (nhds p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_exp_neg_atTop (Real.sqrt ((2 / minWeight w) * weightedKLDiv w p (x 0)))
      (half_pos (minExplorationRate_pos hT))) ?_ ?_
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_trajectory_sub_qre_le_exp hw hT hp hx ht

/-- Existence and uniqueness of the Quantal Response Equilibrium (`polymatrix.tex:283`,
`appendix_v2.tex:341-342`) in any weighted zero-sum polymatrix game with positive exploration
rates `∀ k, 0 < T k`. -/
theorem existsUnique_isQRE_of_isWeightedZeroSum [Nonempty V] [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 < T k) :
    ∃! p, IsQRE Γ T p := by
  obtain ⟨p, hp⟩ := exists_isQRE Γ hT
  refine ⟨p, hp, fun p' hp' ↦ ?_⟩
  obtain ⟨hp'_int, hf'⟩ := interior_fixedPt_iff_isQRE.mpr hp'
  have hc_traj : IsQLearningTrajectory Γ T (fun _ ↦ p') :=
    isQLearningTrajectory_iff.mpr ⟨hp'_int, fun t _ ↦ by
      rw [hf']; exact hasDerivWithinAt_const t (Ici 0) p'⟩
  exact tendsto_nhds_unique tendsto_const_nhds (tendsto_qLearningTrajectory_qre hw hT hp hc_traj)

/-- **Theorem 4.1 (`\label{thm:main}`, Last-Iterate Exponential Convergence of Q-Learning)**:
in any weighted zero-sum polymatrix game `Γ` with weights `w` (`IsWeightedZeroSum Γ w`) and
positive exploration rates `∀ k, 0 < T k`, there exists a unique Quantal Response Equilibrium `p`
such that every interior smooth Q-learning trajectory `x` satisfies the Lyapunov identity
`\eqref{eqn:KLlyapunov}`, exponential decay of `weightedKLDiv w p (x t)` and `‖x t - p‖`, and
last-iterate convergence `x t → p` as `t → ∞`. -/
theorem theorem_4_1_convergence [Nonempty V] [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} {w T : V → ℝ} (hw : IsWeightedZeroSum Γ w) (hT : ∀ k, 0 < T k) :
    ∃! p, IsQRE Γ T p ∧
      ∀ x, IsQLearningTrajectory Γ T x →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s ↦ weightedKLDiv w p (x s))
            (-∑ k : V, w k * T k *
              (discreteKLDiv (p k) (x t k) + discreteKLDiv (x t k) (p k)))
            (Ici 0) t) ∧
        (∀ t ∈ Ici (0 : ℝ),
          weightedKLDiv w p (x t) ≤
            weightedKLDiv w p (x 0) * Real.exp (-minExplorationRate T * t)) ∧
        (∀ t ∈ Ici (0 : ℝ),
          ‖x t - p‖ ≤ Real.sqrt ((2 / minWeight w) * weightedKLDiv w p (x 0)) *
            Real.exp (-(minExplorationRate T / 2) * t)) ∧
        Tendsto x atTop (nhds p) := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_isQRE_of_isWeightedZeroSum hw hT
  refine ⟨p, ⟨hp, fun x hx ↦ ⟨fun t ht ↦
    hasDerivWithinAt_weightedKLDiv_trajectory hw (fun k ↦ (hT k).le) hp hx ht,
    fun t ht ↦ weightedKLDiv_le_exp_decay hw hT hp hx ht,
    fun t ht ↦ norm_trajectory_sub_qre_le_exp hw hT hp hx ht,
    tendsto_qLearningTrajectory_qre hw hT hp hx⟩⟩, fun p' ⟨hp', _⟩ ↦ huniq p' hp'⟩

end Theorem41

end Papers.arxiv_2106_12928

end
