module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Van Vu, Minh Hoang Trinh,
   "Decentralized sliding-mode control laws for the bearing-based formation tracking problem",
   arXiv:2110.05153 (v1), https://arxiv.org/abs/2110.05153. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2110_05153.ControlWithoutEstimators
public import Papers.arxiv_2110_05153.Defs
public import Papers.arxiv_2110_05153.StabilityTools

import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Decentralized Control With Estimators (`arXiv:2110.05153v1`, Section 3.2)

Formalizes the estimator-augmented decentralized sliding-mode formation tracking control law and
Theorem 2 from Section 3.2 of `arXiv:2110.05153v1` (building on
`Papers.arxiv_2110_05153.ControlWithoutEstimators`):

- `slidingVar2`: virtual sliding variable `s_i` for `(p̄, v̄)` (Eq. (18)).
- `IsClosedLoopControl2`: coupled Filippov virtual estimator (`p̄_i, v̄_i`), consensus position/
  velocity observer (`p̂_i, v̂_i`), and PD-like tracking controller (Eqs. (13)–(18)).
- `theorem2_control_with_estimators` (**Theorem 2**, line 181): exponential convergence of the
  virtual desired trajectory `(p̄_F, v̄_F) → (p_F^*, 1_f ⊗ v_c)` (Eq. (19)) and observer states
  `(p̂_F, v̂_F) → (p_F, v_F)` (Eqs. (20)–(21)), ISS vanishing-input convergence of the cascaded
  tracking system (Eqs. (22)–(23)), and `SolvesProblem1`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped Kronecker NNReal

namespace Papers.arxiv_2110_05153

section ControlWithEstimators

variable {l f d : ℕ}

/-- Virtual sliding surface `s_i` for the desired-position estimator `(p̄, v̄)` (Eq. (18)). -/
def slidingVar2 (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (k₄ : ℝ)
    (pBar vBar : (Fin l ⊕ Fin f) → Fin d → ℝ)
    (i : Fin f) : Fin d → ℝ :=
  slidingVar1 G gStar k₄ pBar vBar i

/-- Closed-loop trajectory predicate for Control Law 2 with consensus observers and virtual
sliding-mode desired-trajectory estimators (Eqs. (1), (2), (13)–(18)):
- Leaders satisfy `p̄_k = p̂_k = p_k` and `v̄_k = v̂_k = v_k` for `k ∈ ℒ` (line 166);
- Virtual states `(p̄, v̄)` obey `p̄̇_i = v̄_i` and
  `v̄̇_F = ū_F ∈ -k_4 v̄_F - k_5 SGN(s_F)` (Eqs. (16)–(18));
- Observer states `(p̂_i, v̂_i)` and plant states `(p_i, v_i)` obey Eqs. (2), (13)–(15). -/
structure IsClosedLoopControl2 (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (k₁ k₂ k₃ k₄ k₅ k₆ : ℝ)
    (p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ) : Prop where
  /-- True kinematics `ṗ_i(t) = v_i(t)` for all agents `i ∈ 𝒱`. -/
  hasDeriv_p : ∀ t (i : Fin l ⊕ Fin f), HasDerivAt (fun s ↦ p s i) (v t i) t
  /-- Virtual kinematics `p̄̇_i(t) = v̄_i(t)` for all agents `i ∈ 𝒱` (Eq. (16)). -/
  hasDeriv_pBar : ∀ t (i : Fin l ⊕ Fin f), HasDerivAt (fun s ↦ pBar s i) (vBar t i) t
  /-- Observer position kinematics `p̂̇_i(t) = v̂_i(t)` for all agents `i ∈ 𝒱` (Eq. (14)). -/
  hasDeriv_pHat : ∀ t (i : Fin l ⊕ Fin f), HasDerivAt (fun s ↦ pHat s i) (vHat t i) t
  /-- Continuity of true velocities on `[0, ∞)`. -/
  continuous_v : ContinuousOn v (Set.Ici 0)
  /-- Continuity of observer velocities on `[0, ∞)`. -/
  continuous_vHat : ContinuousOn vHat (Set.Ici 0)
  /-- Leaders' virtual and estimated positions equal their true positions (line 166). -/
  leader_pos_eq : ∀ t (k : Fin l),
    pBar t (Sum.inl k) = p t (Sum.inl k) ∧ pHat t (Sum.inl k) = p t (Sum.inl k)
  /-- Leaders' virtual and estimated velocities equal their true velocities (line 166). -/
  leader_vel_eq : ∀ t (k : Fin l),
    vBar t (Sum.inl k) = v t (Sum.inl k) ∧ vHat t (Sum.inl k) = v t (Sum.inl k)
  /-- Coupled integral dynamics for `(v̄_F, v_F, v̂_F)` on every `[0, T]`
  (Eqs. (2), (13), (15), (17)). -/
  coupled_acc : ∀ T > (0 : ℝ),
    ∃ (uBarF : ℝ → Fin f × Fin d → ℝ) (η : ℝ → EuclideanSpace ℝ (Fin f × Fin d)),
      IntervalIntegrable uBarF volume 0 T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (i : Fin f) (a : Fin d),
        vBar t (Sum.inr i) a = vBar 0 (Sum.inr i) a + ∫ s in (0 : ℝ)..t, uBarF s (i, a)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        η t ∈ ODE.euclideanSetValuedSgn
          (WithLp.toLp 2 (fun q : Fin f × Fin d ↦
            slidingVar2 G gStar k₄ (pBar t) (vBar t) q.1 q.2)) ∧
        ∀ (i : Fin f) (a : Fin d),
          uBarF t (i, a) = -k₄ * vBar t (Sum.inr i) a - k₅ * (WithLp.ofLp (η t)) (i, a)) ∧
      let uF : ℝ → Fin f × Fin d → ℝ := fun s q ↦
        uBarF s q + k₁ * (pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2) +
          k₂ * (vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2)
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (i : Fin f) (a : Fin d),
        v t (Sum.inr i) a = v 0 (Sum.inr i) a + ∫ s in (0 : ℝ)..t, uF s (i, a)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (i : Fin f) (a : Fin d),
        vHat t (Sum.inr i) a = vHat 0 (Sum.inr i) a + ∫ s in (0 : ℝ)..t,
          (uF s (i, a) +
            k₃ * ∑ j ∈ G.neighbors (Sum.inr i),
              ((pHat s j a - pHat s (Sum.inr i) a) - (p s j a - p s (Sum.inr i) a)) +
            k₆ * ∑ j ∈ G.neighbors (Sum.inr i),
              ((vHat s j a - vHat s (Sum.inr i) a) - (v s j a - v s (Sum.inr i) a))))

private lemma isClosedLoopControl1_of_control2
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {k₁ k₂ k₃ k₄ k₅ k₆ : ℝ}
    {p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    (hcl : IsClosedLoopControl2 G gStar k₁ k₂ k₃ k₄ k₅ k₆ p v pHat vHat pBar vBar) :
    IsClosedLoopControl1 G gStar k₄ k₅ pBar vBar := by
  refine ⟨hcl.hasDeriv_pBar, fun T hT ↦ ?_⟩
  obtain ⟨uBarF, η, huBar_int, hvBar_int, hae, _⟩ := hcl.coupled_acc T hT
  exact ⟨uBarF, η, huBar_int, hvBar_int, hae⟩

private lemma assumption1_pBar_of_control2
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc : ℝ → Fin d → ℝ}
    {k₁ k₂ k₃ k₄ k₅ k₆ : ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (hcl : IsClosedLoopControl2 G gStar k₁ k₂ k₃ k₄ k₅ k₆ p v pHat vHat pBar vBar) :
    Assumption1 G gStar pStar pBar vc where
  dim_ge_two := hA1.dim_ge_two
  leaders_ge_two := hA1.leaders_ge_two
  matches_leaders t k := (hA1.matches_leaders t k).trans (hcl.leader_pos_eq t k).1.symm
  leaders_distinct := hA1.leaders_distinct
  hasDeriv_pStar := hA1.hasDeriv_pStar
  realizes_bearings := hA1.realizes_bearings
  infinitesimally_bearing_rigid := hA1.infinitesimally_bearing_rigid

private lemma assumption2_pBar_of_control2
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc dvc : ℝ → Fin d → ℝ} {δ₁ δ₂ k₁ k₂ k₃ k₄ k₅ k₆ : ℝ}
    (hA2 : Assumption2 p vc dvc δ₁ δ₂)
    (hcl : IsClosedLoopControl2 G gStar k₁ k₂ k₃ k₄ k₅ k₆ p v pHat vHat pBar vBar) :
    Assumption2 pBar vc dvc δ₁ δ₂ where
  δ₁_pos := hA2.δ₁_pos
  δ₂_pos := hA2.δ₂_pos
  leader_motion t k := by
    have heq : (fun s ↦ pBar s (Sum.inl k)) = fun s ↦ p s (Sum.inl k) :=
      funext fun s ↦ (hcl.leader_pos_eq s k).1
    rw [heq]
    exact hA2.leader_motion t k
  hasDeriv_vc := hA2.hasDeriv_vc
  continuous_dvc := hA2.continuous_dvc
  vc_bound := hA2.vc_bound
  dvc_bound := hA2.dvc_bound

private lemma vBar_follower_continuousOn_Ici
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {k₁ k₂ k₃ k₄ k₅ k₆ : ℝ}
    {p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    (hcl : IsClosedLoopControl2 G gStar k₁ k₂ k₃ k₄ k₅ k₆ p v pHat vHat pBar vBar) :
    ContinuousOn (fun s (q : Fin f × Fin d) ↦ vBar s (Sum.inr q.1) q.2) (Set.Ici 0) := by
  refine continuousOn_Ici_of_Icc fun T' hT' ↦ ?_
  obtain ⟨uBarF, _, huBar_int, hvBar_int, _⟩ := hcl.coupled_acc T' hT'
  have hac : ODE.IsAbsolutelyContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, uBarF s) 0 T' :=
    ⟨uBarF, huBar_int, fun t _ ↦ by simp⟩
  have hx₀ : ContinuousOn (fun _ (q : Fin f × Fin d) ↦ vBar 0 (Sum.inr q.1) q.2) (Set.Icc 0 T') :=
    continuousOn_const
  refine (hx₀.add (hac.continuousOn hT'.le)).congr fun s hs ↦ ?_
  ext ⟨i, a⟩
  have hsub : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) T' := by
    rw [uIcc_of_le hs.1, uIcc_of_le hT'.le]; exact Set.Icc_subset_Icc_right hs.2
  simp only [Pi.add_apply]
  rw [coord_intervalIntegral (huBar_int.mono_set hsub) (i, a)]
  exact hvBar_int s hs i a

private lemma uF_intervalIntegrable_of_control2
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {k₁ k₂ k₃ k₄ k₅ k₆ : ℝ}
    {p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    (hcl : IsClosedLoopControl2 G gStar k₁ k₂ k₃ k₄ k₅ k₆ p v pHat vHat pBar vBar)
    {T : ℝ} (hT : 0 < T) :
    IntervalIntegrable
      (fun s (q : Fin f × Fin d) ↦ (hcl.coupled_acc T hT).choose s q +
        k₁ * (pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2) +
        k₂ * (vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2)) volume 0 T := by
  have huBar_int := (hcl.coupled_acc T hT).choose_spec.choose_spec.1
  have hpBar_cont : Continuous pBar := continuous_pi fun u ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hcl.hasDeriv_pBar s u).continuousAt
  have hpHat_cont : Continuous pHat := continuous_pi fun u ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hcl.hasDeriv_pHat s u).continuousAt
  have hvHat_f_cont : ContinuousOn (fun s (q : Fin f × Fin d) ↦ vHat s (Sum.inr q.1) q.2)
      (Set.Ici 0) :=
    continuousOn_pi.mpr fun q : Fin f × Fin d ↦
      (continuous_apply q.2).comp_continuousOn
        ((continuous_apply (Sum.inr q.1)).comp_continuousOn hcl.continuous_vHat)
  have h1 : IntervalIntegrable (fun s (q : Fin f × Fin d) ↦
      k₁ * (pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2)) volume 0 T :=
    (continuous_pi fun q : Fin f × Fin d ↦ continuous_const.mul
      (((continuous_apply q.2).comp ((continuous_apply (Sum.inr q.1)).comp hpBar_cont)).sub
        ((continuous_apply q.2).comp
          ((continuous_apply (Sum.inr q.1)).comp hpHat_cont)))).intervalIntegrable 0 T
  have h2_cont : ContinuousOn (fun s (q : Fin f × Fin d) ↦
      k₂ * (vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2)) (Set.Ici 0) :=
    continuousOn_pi.mpr fun q : Fin f × Fin d ↦
      continuousOn_const.mul
        (((continuous_apply q).comp_continuousOn (vBar_follower_continuousOn_Ici hcl)).sub
          ((continuous_apply q).comp_continuousOn hvHat_f_cont))
  have h2 : IntervalIntegrable (fun s (q : Fin f × Fin d) ↦
      k₂ * (vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2)) volume 0 T :=
    (h2_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  exact (huBar_int.add h1).add h2

private lemma consensus_sum_eq_kronecker_followerLaplacian
    (G : LeaderFollowerGraph l f)
    {e : (Fin l ⊕ Fin f) → Fin d → ℝ}
    (hlead : ∀ k : Fin l, e (Sum.inl k) = 0)
    (i : Fin f) (a : Fin d) :
    ∑ j ∈ G.neighbors (Sum.inr i), (e (Sum.inr i) a - e j a) =
      ((G.followerLaplacian ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (fun q : Fin f × Fin d ↦ e (Sum.inr q.1) q.2)) (i, a) := by
  have hlead_a : ∀ k : Fin l, e (Sum.inl k) a = 0 := fun k ↦ congrFun (hlead k) a
  rw [LeaderFollowerGraph.neighbors_def, Finset.sum_filter, Fintype.sum_sum_type]
  have hlead_sum : ∑ k : Fin l,
      (if G.adj (Sum.inr i) (Sum.inl k) then e (Sum.inr i) a - e (Sum.inl k) a else 0) =
      ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) *
        e (Sum.inr i) a := by
    simp only [hlead_a, sub_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hlead_sum]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hkron : ∀ j : Fin f,
      ∑ b : Fin d, (G.followerLaplacian ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) (i, a) (j, b) *
        e (Sum.inr j) b =
      G.followerLaplacian i j * e (Sum.inr j) a := fun j ↦ by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ]
  simp_rw [hkron]
  have hcard : ((G.neighbors (Sum.inr i)).card : ℝ) =
      ((Finset.univ.filter fun k : Fin l ↦ G.adj (Sum.inr i) (Sum.inl k)).card : ℝ) +
      ((Finset.univ.filter fun j : Fin f ↦ G.adj (Sum.inr i) (Sum.inr j)).card : ℝ) := by
    have h1 : ((G.neighbors (Sum.inr i)).card : ℝ) =
        ∑ u : Fin l ⊕ Fin f, (if G.adj (Sum.inr i) u then (1 : ℝ) else 0) := by
      simp [LeaderFollowerGraph.neighbors_def, Finset.sum_boole]
    rw [h1, Fintype.sum_sum_type]
    simp [Finset.sum_boole]
  have hdiag : ∀ j : Fin f, G.followerLaplacian i j * e (Sum.inr j) a =
      (if i = j then ((G.neighbors (Sum.inr i)).card : ℝ) * e (Sum.inr i) a else 0) +
      (if G.adj (Sum.inr i) (Sum.inr j) then -e (Sum.inr j) a else 0) := by
    intro j
    rw [G.followerLaplacian_apply]
    by_cases hij : i = j
    · subst hij; simp [G.loopless (Sum.inr i)]
    · by_cases hadj : G.adj (Sum.inr i) (Sum.inr j) <;> simp [hij, hadj]
  simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte,
    hcard, add_mul]
  rw [add_assoc]
  congr 1
  have hcnt : ((Finset.univ.filter fun j : Fin f ↦ G.adj (Sum.inr i) (Sum.inr j)).card : ℝ) *
      e (Sum.inr i) a =
      ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then e (Sum.inr i) a else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hcnt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.adj (Sum.inr i) (Sum.inr j) <;> simp [hadj, sub_eq_add_neg]

private lemma blockCompanionMatrix_mulVec_elim
    {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (ka kb : ℝ) (u w : m → ℝ) :
    blockCompanionMatrix A ka kb *ᵥ Sum.elim u w =
      Sum.elim w (-ka • (A *ᵥ u) - kb • (A *ᵥ w)) := by
  ext x
  cases x with
  | inl i =>
    simp [blockCompanionMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.mem_univ]
  | inr i =>
    simp only [blockCompanionMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma blockCompanionMatrix_one_mulVec_elim
    {m : Type*} [Fintype m] [DecidableEq m]
    (ka kb : ℝ) (u w : m → ℝ) :
    blockCompanionMatrix (1 : Matrix m m ℝ) ka kb *ᵥ Sum.elim u w =
      Sum.elim w (-ka • u - kb • w) := by
  rw [blockCompanionMatrix_mulVec_elim, Matrix.one_mulVec, Matrix.one_mulVec]

/-- **Theorem 2** (Section 3.2.2, line 181): Under Control Law 2 with consensus observers and
virtual sliding-mode estimators (Eqs. (13)–(18)), assuming `L_{ff} > 0`
(`EveryFollowerReachesLeader`), positive gains `k_1, ..., k_6 > 0`, and `k_5 > δ_2 + k_4 δ_1`:
1. The virtual desired states converge to the true desired states:
   `p̄_i(t) - p_i^*(t) → 0` and `v̄_i(t) - v_c(t) → 0` as `t → ∞`;
2. The consensus observer states converge to the true agent states:
   `p̂_i(t) - p_i(t) → 0` and `v̂_i(t) - v_i(t) → 0` as `t → ∞`;
3. `SolvesProblem1 G gStar pStar p v vc` holds (`g_{ij}(t) → g_{ij}^*`, `p_i(t) - p_i^*(t) → 0`,
   and `v_i(t) - v_c(t) → 0` as `t → ∞`). -/
theorem theorem2_control_with_estimators
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v pHat vHat pBar vBar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc dvc : ℝ → Fin d → ℝ} {δ₁ δ₂ k₁ k₂ k₃ k₄ k₅ k₆ : ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (hA2 : Assumption2 p vc dvc δ₁ δ₂)
    (hconn : G.EveryFollowerReachesLeader)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) (hk₆ : 0 < k₆)
    (hgain : δ₂ + k₄ * δ₁ < k₅)
    (hcl : IsClosedLoopControl2 G gStar k₁ k₂ k₃ k₄ k₅ k₆ p v pHat vHat pBar vBar) :
    ((∀ i : Fin f, Tendsto (fun t ↦ pBar t (Sum.inr i) - pStar t (Sum.inr i)) atTop (𝓝 0)) ∧
     (∀ i : Fin f, Tendsto (fun t ↦ vBar t (Sum.inr i) - vc t) atTop (𝓝 0))) ∧
    ((∀ i : Fin f, Tendsto (fun t ↦ pHat t (Sum.inr i) - p t (Sum.inr i)) atTop (𝓝 0)) ∧
     (∀ i : Fin f, Tendsto (fun t ↦ vHat t (Sum.inr i) - v t (Sum.inr i)) atTop (𝓝 0))) ∧
    SolvesProblem1 G gStar pStar p v vc := by
  have hv_lead : ∀ t (k : Fin l), v t (Sum.inl k) = vc t := leader_vel_eq_vc hA2 hcl.hasDeriv_p
  -- Step 1: Virtual estimator `(p̄, v̄)` satisfies Theorem 1 with `(k_4, k_5)`
  obtain ⟨⟨T_s, hT_s, _, hpBar_exp, hvBar_exp⟩, hpBar_prob⟩ :=
    theorem1_control_without_estimators (assumption1_pBar_of_control2 hA1 hcl)
      (assumption2_pBar_of_control2 hA2 hcl) hk₄ hk₅ hgain (isClosedLoopControl1_of_control2 hcl)
  -- Step 2: Observer error `(γ, δ) = (p_F - p̂_F, v_F - v̂_F)` obeys Eqs. (20)–(21) and decays
  -- exponentially on `[1, ∞)`.
  let Amat : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ :=
    G.followerLaplacian ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hAmat_posDef : Amat.PosDef := kronecker_posDef_one (G.followerLaplacian_posDef hconn)
  let Mobs : Matrix ((Fin f × Fin d) ⊕ (Fin f × Fin d))
      ((Fin f × Fin d) ⊕ (Fin f × Fin d)) ℝ :=
    blockCompanionMatrix Amat k₃ k₆
  have hMobs_hurwitz : Mobs.IsHurwitzStable :=
    blockCompanionMatrix_isHurwitzStable hAmat_posDef hk₃ hk₆
  let γ : ℝ → Fin f × Fin d → ℝ := fun t q ↦ p t (Sum.inr q.1) q.2 - pHat t (Sum.inr q.1) q.2
  let δ : ℝ → Fin f × Fin d → ℝ := fun t q ↦ v t (Sum.inr q.1) q.2 - vHat t (Sum.inr q.1) q.2
  let η : ℝ → (Fin f × Fin d) ⊕ (Fin f × Fin d) → ℝ := fun t ↦ Sum.elim (γ t) (δ t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (δ t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro ⟨i, a⟩
    exact (hasDerivAt_pi.mp (hcl.hasDeriv_p t (Sum.inr i)) a).sub
      (hasDerivAt_pi.mp (hcl.hasDeriv_pHat t (Sum.inr i)) a)
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ_deriv t).continuousAt
  have hδ_cont_Ici : ContinuousOn δ (Set.Ici 0) := by
    refine continuousOn_pi.mpr fun q : Fin f × Fin d ↦ ?_
    have hv_ia : ContinuousOn (fun t ↦ v t (Sum.inr q.1) q.2) (Set.Ici 0) :=
      (continuous_apply q.2).comp_continuousOn
        ((continuous_apply (Sum.inr q.1)).comp_continuousOn hcl.continuous_v)
    have hvHat_ia : ContinuousOn (fun t ↦ vHat t (Sum.inr q.1) q.2) (Set.Ici 0) :=
      (continuous_apply q.2).comp_continuousOn
        ((continuous_apply (Sum.inr q.1)).comp_continuousOn hcl.continuous_vHat)
    exact hv_ia.sub hvHat_ia
  let rhsδ : ℝ → Fin f × Fin d → ℝ := fun s ↦ -k₃ • (Amat *ᵥ γ s) - k₆ • (Amat *ᵥ δ s)
  have hrhsδ_cont : ContinuousOn rhsδ (Set.Ici 0) := by
    have hlin : Continuous (fun z : Fin f × Fin d → ℝ ↦ Amat *ᵥ z) :=
      (LinearMap.toContinuousLinearMap Amat.mulVecLin).continuous
    refine continuousOn_pi.mpr fun q ↦ ?_
    have h1 : ContinuousOn (fun s ↦ -k₃ * (Amat *ᵥ γ s) q) (Set.Ici 0) :=
      continuousOn_const.mul ((continuous_apply q).comp_continuousOn
        (hlin.comp_continuousOn hγ_cont.continuousOn))
    have h2 : ContinuousOn (fun s ↦ k₆ * (Amat *ᵥ δ s) q) (Set.Ici 0) :=
      continuousOn_const.mul ((continuous_apply q).comp_continuousOn
        (hlin.comp_continuousOn hδ_cont_Ici))
    exact h1.sub h2
  have hδ_int : ∀ T > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) T,
      δ t = δ 0 + ∫ s in (0 : ℝ)..t, rhsδ s := by
    intro T hT t ht
    obtain ⟨_, _, _, hv_int, hvHat_int⟩ := (hcl.coupled_acc T hT).choose_spec.choose_spec
    let uF : ℝ → Fin f × Fin d → ℝ := fun s q ↦
      (hcl.coupled_acc T hT).choose s q +
        k₁ * (pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2) +
        k₂ * (vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2)
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
    have huF_sub : IntervalIntegrable uF volume 0 t :=
      (uF_intervalIntegrable_of_control2 hcl hT).mono_set hsub
    have hrhs_sub : IntervalIntegrable rhsδ volume 0 t :=
      ((hrhsδ_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le).mono_set hsub
    have hobs_sub : IntervalIntegrable (fun s ↦ uF s - rhsδ s) volume 0 t :=
      huF_sub.sub hrhs_sub
    have hdiff_int :
        (∫ s in (0 : ℝ)..t, uF s) - (∫ s in (0 : ℝ)..t, (uF s - rhsδ s)) =
          ∫ s in (0 : ℝ)..t, rhsδ s := by
      rw [← intervalIntegral.integral_sub huF_sub hobs_sub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      abel
    rw [← hdiff_int]
    ext ⟨i, a⟩
    rw [Pi.add_apply, Pi.sub_apply, coord_intervalIntegral huF_sub (i, a),
      coord_intervalIntegral hobs_sub (i, a)]
    have hcongr_coord : ∫ s in (0 : ℝ)..t, (uF s - rhsδ s) (i, a) =
        ∫ s in (0 : ℝ)..t, (uF s (i, a) +
          k₃ * ∑ j ∈ G.neighbors (Sum.inr i),
            ((pHat s j a - pHat s (Sum.inr i) a) - (p s j a - p s (Sum.inr i) a)) +
          k₆ * ∑ j ∈ G.neighbors (Sum.inr i),
            ((vHat s j a - vHat s (Sum.inr i) a) - (v s j a - v s (Sum.inr i) a))) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hcp := consensus_sum_eq_kronecker_followerLaplacian G
        (e := fun u ↦ p s u - pHat s u)
        (fun k ↦ by ext b; simp [(hcl.leader_pos_eq s k).2]) i a
      have hcv := consensus_sum_eq_kronecker_followerLaplacian G
        (e := fun u ↦ v s u - vHat s u)
        (fun k ↦ by ext b; simp [(hcl.leader_vel_eq s k).2]) i a
      have hp_terms : ∑ j ∈ G.neighbors (Sum.inr i),
          ((pHat s j a - pHat s (Sum.inr i) a) - (p s j a - p s (Sum.inr i) a)) =
          ∑ j ∈ G.neighbors (Sum.inr i), ((p s (Sum.inr i) - pHat s (Sum.inr i)) a -
            (p s j - pHat s j) a) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.sub_apply]; ring
      have hv_terms : ∑ j ∈ G.neighbors (Sum.inr i),
          ((vHat s j a - vHat s (Sum.inr i) a) - (v s j a - v s (Sum.inr i) a)) =
          ∑ j ∈ G.neighbors (Sum.inr i), ((v s (Sum.inr i) - vHat s (Sum.inr i)) a -
            (v s j - vHat s j) a) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.sub_apply]; ring
      rw [hp_terms, hcp, hv_terms, hcv]
      simp only [rhsδ, Amat, γ, δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcongr_coord]
    have hv1 := hv_int t ht i a
    have hv2 := hvHat_int t ht i a
    simp only [δ]
    linarith
  have hη_deriv : ∀ t ≥ (1 : ℝ), HasDerivAt η (Mobs *ᵥ η t) t := by
    intro t ht
    have hδ_d : HasDerivAt δ (rhsδ t) t :=
      hasDerivAt_of_eq_add_intervalIntegral_Ioi le_rfl
        (fun T hT ↦ (hrhsδ_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le)
        hδ_int hrhsδ_cont (fun _ _ ↦ EventuallyEq.rfl) (by linarith)
    have hsum_d : HasDerivAt η (Sum.elim (δ t) (rhsδ t)) t := by
      rw [hasDerivAt_pi]
      intro x
      cases x with
      | inl r => exact hasDerivAt_pi.mp (hγ_deriv t) r
      | inr r => exact hasDerivAt_pi.mp hδ_d r
    refine hsum_d.congr_deriv ?_
    exact (blockCompanionMatrix_mulVec_elim Amat k₃ k₆ (γ t) (δ t)).symm
  obtain ⟨C_η, α_η, hCη_nonneg, hαη_pos, hη_decay⟩ :=
    exp_decay_of_hasDerivAt_linear_Ici hMobs_hurwitz hη_deriv
  -- Step 3: Tracking error `(x, y) = (p_F - p_F^*, v_F - 1_f ⊗ v_c)` obeys Eqs. (22)–(23) on
  -- `[T_s + 1, ∞)` with exponentially decaying input `z(t)`.
  let x : ℝ → Fin f × Fin d → ℝ := fun t q ↦ p t (Sum.inr q.1) q.2 - pStar t (Sum.inr q.1) q.2
  let y : ℝ → Fin f × Fin d → ℝ := fun t q ↦ v t (Sum.inr q.1) q.2 - vc t q.2
  let ζ : ℝ → (Fin f × Fin d) ⊕ (Fin f × Fin d) → ℝ := fun t ↦ Sum.elim (x t) (y t)
  let e₀ : Fin f × Fin d → ℝ := fun q ↦ pBar T_s (Sum.inr q.1) q.2 - pStar T_s (Sum.inr q.1) q.2
  let uBarCl : ℝ → Fin f × Fin d → ℝ := fun s ↦
    kroneckerOneVec f d (dvc s) + (k₄ ^ 2 * Real.exp (-k₄ * (s - T_s))) • e₀
  have huBarCl_cont : Continuous uBarCl :=
    (continuous_pi fun q : Fin f × Fin d ↦ (continuous_apply q.2).comp hA2.continuous_dvc).add
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).smul continuous_const))
  let zInput : ℝ → Fin f × Fin d → ℝ := fun s ↦
    (uBarCl s - kroneckerOneVec f d (dvc s)) +
      (k₁ * Real.exp (-k₄ * (s - T_s))) • e₀ +
      k₁ • γ s +
      (-k₂ * k₄ * Real.exp (-k₄ * (s - T_s))) • e₀ +
      k₂ • δ s
  have hI_posDef : (1 : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ).PosDef := by
    refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, star_trivial,
      Finsupp.sum, Finset.sum_ite_eq, Finsupp.mem_support_iff]
    obtain ⟨q₀, hq₀⟩ := Finsupp.ne_iff.mp hv
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hq₀
    refine Finset.sum_pos' (fun q _ ↦ ?_) ⟨q₀, Finsupp.mem_support_iff.mpr hq₀, ?_⟩
    · split_ifs
      · exact mul_self_nonneg (v q)
      · exact le_rfl
    · split_ifs
      exact mul_self_pos.mpr hq₀
  let Mtrk : Matrix ((Fin f × Fin d) ⊕ (Fin f × Fin d))
      ((Fin f × Fin d) ⊕ (Fin f × Fin d)) ℝ :=
    blockCompanionMatrix 1 k₁ k₂
  have hMtrk_hurwitz : Mtrk.IsHurwitzStable :=
    blockCompanionMatrix_isHurwitzStable hI_posDef hk₁ hk₂
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (y t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro ⟨i, a⟩
    exact (hasDerivAt_pi.mp (hcl.hasDeriv_p t (Sum.inr i)) a).sub
      (hasDerivAt_pi.mp (hA1.hasDeriv_pStar t (Sum.inr i)) a)
  have hy_int : ∀ (T : ℝ) (hT : 0 < T), ∀ t ∈ Set.Icc (0 : ℝ) T,
      y t = y 0 + ∫ s in (0 : ℝ)..t,
        ((hcl.coupled_acc T hT).choose s +
          k₁ • (fun q : Fin f × Fin d ↦
            pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2) +
          k₂ • (fun q : Fin f × Fin d ↦
            vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2) -
          kroneckerOneVec f d (dvc s)) := by
    intro T hT t ht
    have hvc_int : vc t - vc 0 = ∫ s in (0 : ℝ)..t, dvc s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hA2.hasDeriv_vc s) (hA2.continuous_dvc.intervalIntegrable 0 t)).symm
    obtain ⟨_, _, _, hv_int, _⟩ := (hcl.coupled_acc T hT).choose_spec.choose_spec
    have h1_int : IntervalIntegrable (fun s ↦ (hcl.coupled_acc T hT).choose s +
        k₁ • (fun q : Fin f × Fin d ↦ pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2) +
        k₂ • (fun q : Fin f × Fin d ↦ vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2))
        volume 0 t :=
      (uF_intervalIntegrable_of_control2 hcl hT).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have h2_int : IntervalIntegrable (fun s ↦ kroneckerOneVec f d (dvc s)) volume 0 t :=
      (continuous_pi fun q : Fin f × Fin d ↦
        (continuous_apply q.2).comp hA2.continuous_dvc).intervalIntegrable 0 t
    rw [intervalIntegral.integral_sub h1_int h2_int]
    ext ⟨i, a⟩
    rw [Pi.add_apply, Pi.sub_apply, coord_intervalIntegral h1_int (i, a),
      coord_intervalIntegral h2_int (i, a)]
    have hv_eq := hv_int t ht i a
    have hvc_eq := congrFun hvc_int a
    rw [coord_intervalIntegral (hA2.continuous_dvc.intervalIntegrable 0 t) a] at hvc_eq
    simp only [y, kroneckerOneVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hvc_eq ⊢
    linarith
  have hζ_deriv : ∀ t ≥ T_s + 1,
      HasDerivAt ζ (Mtrk *ᵥ ζ t + Sum.elim (0 : Fin f × Fin d → ℝ) (zInput t)) t := by
    intro t ht
    let T₁ : ℝ := t + 1
    have hT₁_pos : 0 < T₁ := by linarith
    have hT₁_gt : T_s < T₁ := by linarith
    let uBarF := (hcl.coupled_acc T₁ hT₁_pos).choose
    obtain ⟨huBar_int, hvBar_int, _⟩ := (hcl.coupled_acc T₁ hT₁_pos).choose_spec.choose_spec
    have hae_uBar : ∀ᵐ s ∂(volume.restrict (Set.Icc T_s T₁)), uBarF s = uBarCl s := by
      have hae_d : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T₁)),
          HasDerivAt (fun τ (q : Fin f × Fin d) ↦ vBar τ (Sum.inr q.1) q.2) (uBarF s) s :=
        ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT₁_pos.le huBar_int
          (fun s hs ↦ by
            ext ⟨i, a⟩
            have hsub : uIcc (0 : ℝ) s ⊆ uIcc (0 : ℝ) T₁ := by
              rw [uIcc_of_le hs.1, uIcc_of_le hT₁_pos.le]; exact Set.Icc_subset_Icc_right hs.2
            dsimp only
            rw [Pi.add_apply, coord_intervalIntegral (huBar_int.mono_set hsub) (i, a)]
            exact hvBar_int s hs i a)
      have hae_sub : ∀ᵐ s ∂(volume.restrict (Set.Icc T_s T₁)),
          HasDerivAt (fun τ (q : Fin f × Fin d) ↦ vBar τ (Sum.inr q.1) q.2) (uBarF s) s :=
        ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left hT_s) hae_d
      have hae_ioo : ∀ᵐ s ∂(volume.restrict (Set.Icc T_s T₁)), s ∈ Set.Ioo T_s T₁ := by
        have hdiff : Set.Icc T_s T₁ \ Set.Ioo T_s T₁ ⊆ {T_s, T₁} := fun s hs ↦ by
          rcases hs.1.1.eq_or_lt with rfl | h1
          · exact Or.inl rfl
          · rcases hs.1.2.eq_or_lt with rfl | h2
            · exact Or.inr rfl
            · exact absurd ⟨h1, h2⟩ hs.2
        have hnull : volume (Set.Icc T_s T₁ \ Set.Ioo T_s T₁) = 0 :=
          measure_mono_null hdiff ((Set.toFinite _).measure_zero volume)
        exact ae_iff.mpr (by
          have : {s | s ∉ Set.Ioo T_s T₁} ∩ Set.Icc T_s T₁ =
              Set.Icc T_s T₁ \ Set.Ioo T_s T₁ := Set.inter_comm _ _
          rw [Measure.restrict_apply' measurableSet_Icc, this, hnull])
      filter_upwards [hae_sub, hae_ioo] with s hd hs_ioo
      have hvBar_cl : HasDerivAt (fun τ (q : Fin f × Fin d) ↦ vBar τ (Sum.inr q.1) q.2)
          (uBarCl s) s := by
        rw [hasDerivAt_pi]
        intro ⟨i, a⟩
        have heq_on : ∀ τ ∈ Set.Ici T_s, vBar τ (Sum.inr i) a =
            vc τ a + (-k₄ * Real.exp (-k₄ * (τ - T_s))) * e₀ (i, a) := fun τ hτ ↦ by
          have hv1 := congrFun (hvBar_exp τ hτ i) a
          simp only [e₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv1 ⊢
          linarith
        have hd_vc := hasDerivAt_pi.mp (hA2.hasDeriv_vc s) a
        have hd_exp : HasDerivAt (fun τ : ℝ ↦ (-k₄ * Real.exp (-k₄ * (τ - T_s))) * e₀ (i, a))
            ((k₄ ^ 2 * Real.exp (-k₄ * (s - T_s))) * e₀ (i, a)) s := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-k₄ * (τ - T_s)))
              (Real.exp (-k₄ * (s - T_s)) * (-k₄)) s := by
            simpa [mul_comm] using (((hasDerivAt_id s).sub_const T_s).const_mul (-k₄)).exp
          refine ((h1.const_mul (-k₄)).mul_const (e₀ (i, a))).congr_deriv ?_
          ring
        exact ((hd_vc.add hd_exp).hasDerivWithinAt.congr_of_eventuallyEq
          (eventuallyEq_of_mem self_mem_nhdsWithin heq_on)
          (heq_on s hs_ioo.1.le)).hasDerivAt (Ici_mem_nhds hs_ioo.1)
      exact hd.unique hvBar_cl
    have hmem_Ioo : t ∈ Set.Ioo T_s T₁ := ⟨by linarith, by dsimp [T₁]; linarith⟩
    have hmem_Icc : t ∈ Set.Icc T_s T₁ := Set.Ioo_subset_Icc_self hmem_Ioo
    have hnhds : Set.Icc T_s T₁ ∈ 𝓝 t := Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2
    let w : ℝ → Fin f × Fin d → ℝ := fun s ↦
      uBarF s +
        k₁ • (fun q : Fin f × Fin d ↦ pBar s (Sum.inr q.1) q.2 - pHat s (Sum.inr q.1) q.2) +
        k₂ • (fun q : Fin f × Fin d ↦ vBar s (Sum.inr q.1) q.2 - vHat s (Sum.inr q.1) q.2) -
        kroneckerOneVec f d (dvc s)
    let wCont : ℝ → Fin f × Fin d → ℝ := fun s ↦ -k₁ • x s - k₂ • y s + zInput s
    have hw_int : IntervalIntegrable w volume 0 T₁ :=
      (uF_intervalIntegrable_of_control2 hcl hT₁_pos).sub
        ((continuous_pi fun q : Fin f × Fin d ↦
          (continuous_apply q.2).comp hA2.continuous_dvc).intervalIntegrable 0 T₁)
    have hwCont_cont : ContinuousOn wCont (Set.Ici T_s) := by
      have hx_cont : Continuous x :=
        continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
      have hy_cont : ContinuousOn y (Set.Ici 0) := by
        refine continuousOn_pi.mpr fun q : Fin f × Fin d ↦ ?_
        have hv_ia : ContinuousOn (fun s ↦ v s (Sum.inr q.1) q.2) (Set.Ici 0) :=
          (continuous_apply q.2).comp_continuousOn
            ((continuous_apply (Sum.inr q.1)).comp_continuousOn hcl.continuous_v)
        have hvc_ia : Continuous (fun s ↦ vc s q.2) := (continuous_apply q.2).comp
          (continuous_iff_continuousAt.mpr fun s ↦ (hA2.hasDeriv_vc s).continuousAt)
        exact hv_ia.sub hvc_ia.continuousOn
      have hz_cont : ContinuousOn zInput (Set.Ici 0) := by
        have hexp_c : Continuous fun s : ℝ ↦ Real.exp (-k₄ * (s - T_s)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
        have hdvc_c : Continuous fun s ↦ kroneckerOneVec f d (dvc s) :=
          continuous_pi fun q : Fin f × Fin d ↦ (continuous_apply q.2).comp hA2.continuous_dvc
        refine continuousOn_pi.mpr fun q : Fin f × Fin d ↦ ?_
        have h1 : Continuous (fun s ↦ (uBarCl s - kroneckerOneVec f d (dvc s)) q) :=
          (continuous_apply q).comp (huBarCl_cont.sub hdvc_c)
        have h2 : Continuous (fun s ↦ ((k₁ * Real.exp (-k₄ * (s - T_s))) • e₀) q) :=
          (continuous_const.mul hexp_c).mul continuous_const
        have h3 : ContinuousOn (fun s ↦ (k₁ • γ s) q) (Set.Ici 0) :=
          continuousOn_const.mul ((continuous_apply q).comp_continuousOn hγ_cont.continuousOn)
        have h4 : Continuous (fun s ↦ ((-k₂ * k₄ * Real.exp (-k₄ * (s - T_s))) • e₀) q) :=
          (continuous_const.mul hexp_c).mul continuous_const
        have h5 : ContinuousOn (fun s ↦ (k₂ • δ s) q) (Set.Ici 0) :=
          continuousOn_const.mul ((continuous_apply q).comp_continuousOn hδ_cont_Ici)
        exact (((h1.continuousOn.add h2.continuousOn).add h3).add h4.continuousOn).add h5
      have hsub_Ici : Set.Ici T_s ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr hT_s
      refine continuousOn_pi.mpr fun q : Fin f × Fin d ↦ ?_
      have hx_q : ContinuousOn (fun s ↦ -k₁ * x s q) (Set.Ici T_s) :=
        continuousOn_const.mul ((continuous_apply q).comp_continuousOn hx_cont.continuousOn)
      have hy_q : ContinuousOn (fun s ↦ k₂ * y s q) (Set.Ici T_s) :=
        continuousOn_const.mul ((continuous_apply q).comp_continuousOn (hy_cont.mono hsub_Ici))
      have hz_q : ContinuousOn (fun s ↦ zInput s q) (Set.Ici T_s) :=
        (continuous_apply q).comp_continuousOn (hz_cont.mono hsub_Ici)
      exact (hx_q.sub hy_q).add hz_q
    have hae_w : ∀ᵐ s ∂(volume.restrict (Set.Icc T_s T₁)), w s = wCont s := by
      filter_upwards [hae_uBar, ae_restrict_mem measurableSet_Icc] with s hu_eq hs_mem
      ext ⟨i, a⟩
      have hu_ia := congrFun hu_eq (i, a)
      have hpBar_ia := congrFun (hpBar_exp s hs_mem.1 i) a
      have hvBar_ia := congrFun (hvBar_exp s hs_mem.1 i) a
      simp only [w, wCont, zInput, x, y, γ, δ, e₀, uBarCl, kroneckerOneVec_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu_ia hpBar_ia hvBar_ia ⊢
      calc uBarF s (i, a) + k₁ * (pBar s (Sum.inr i) a - pHat s (Sum.inr i) a) +
              k₂ * (vBar s (Sum.inr i) a - vHat s (Sum.inr i) a) - dvc s a
          = (dvc s a + k₄ ^ 2 * Real.exp (-k₄ * (s - T_s)) *
              (pBar T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a)) +
              k₁ * ((pBar s (Sum.inr i) a - pStar s (Sum.inr i) a) +
                (p s (Sum.inr i) a - pHat s (Sum.inr i) a) -
                (p s (Sum.inr i) a - pStar s (Sum.inr i) a)) +
              k₂ * ((vBar s (Sum.inr i) a - vc s a) +
                (v s (Sum.inr i) a - vHat s (Sum.inr i) a) -
                (v s (Sum.inr i) a - vc s a)) - dvc s a := by
            rw [hu_ia]; ring
        _ = -k₁ * (p s (Sum.inr i) a - pStar s (Sum.inr i) a) -
              k₂ * (v s (Sum.inr i) a - vc s a) +
              (dvc s a + k₄ ^ 2 * Real.exp (-k₄ * (s - T_s)) *
                  (pBar T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a) - dvc s a +
                k₁ * Real.exp (-k₄ * (s - T_s)) *
                  (pBar T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a) +
                k₁ * (p s (Sum.inr i) a - pHat s (Sum.inr i) a) +
                -k₂ * k₄ * Real.exp (-k₄ * (s - T_s)) *
                  (pBar T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a) +
                k₂ * (v s (Sum.inr i) a - vHat s (Sum.inr i) a)) := by
            rw [hpBar_ia, hvBar_ia]; ring
    have hw_0Ts : IntervalIntegrable w volume 0 T_s := hw_int.mono_set (by
      rw [uIcc_of_le hT_s, uIcc_of_le hT₁_pos.le]; exact Set.Icc_subset_Icc_right hT₁_gt.le)
    have hw_TsT1 : IntervalIntegrable w volume T_s T₁ := hw_int.mono_set (by
      rw [uIcc_of_le hT₁_gt.le, uIcc_of_le hT₁_pos.le]; exact Set.Icc_subset_Icc_left hT_s)
    have hwCont_Icc : ContinuousOn wCont (Set.Icc T_s T₁) :=
      hwCont_cont.mono Set.Icc_subset_Ici_self
    have hwCont_int : IntervalIntegrable wCont volume T_s T₁ :=
      hwCont_Icc.intervalIntegrable_of_Icc hT₁_gt.le
    have heq_on : ∀ s ∈ Set.Icc T_s T₁, y s = (y 0 + ∫ τ in (0 : ℝ)..T_s, w τ) +
        ∫ τ in T_s..s, wCont τ := by
      intro s hs
      have hs0T1 : s ∈ Set.Icc (0 : ℝ) T₁ := ⟨hT_s.trans hs.1, hs.2⟩
      have hw_Tss : IntervalIntegrable w volume T_s s := hw_TsT1.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le hT₁_gt.le]; exact Set.Icc_subset_Icc_right hs.2)
      have hae_s : ∀ᵐ τ ∂volume, τ ∈ uIoc T_s s → w τ = wCont τ := by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hs.1]
        exact ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2)) hae_w
      rw [hy_int T₁ hT₁_pos s hs0T1,
        ← intervalIntegral.integral_add_adjacent_intervals hw_0Ts hw_Tss,
        add_assoc, intervalIntegral.integral_congr_ae hae_s]
    have hwCont_int_t : IntervalIntegrable wCont volume T_s t := hwCont_int.mono_set (by
      rw [uIcc_of_le hmem_Ioo.1.le, uIcc_of_le hT₁_gt.le]
      exact Set.Icc_subset_Icc_right hmem_Icc.2)
    have hmeas : StronglyMeasurableAtFilter wCont (𝓝 t) volume :=
      (hwCont_Icc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t hmem_Ioo
    have hy_d : HasDerivAt y (wCont t) t := by
      have hderiv_int : HasDerivAt (fun s ↦ (y 0 + ∫ τ in (0 : ℝ)..T_s, w τ) +
          ∫ τ in T_s..s, wCont τ) (wCont t) t :=
        (intervalIntegral.integral_hasDerivAt_right hwCont_int_t hmeas
          (hwCont_Icc.continuousAt hnhds)).const_add _
      exact hderiv_int.congr_of_eventuallyEq (eventuallyEq_of_mem hnhds heq_on)
    have hsum_d : HasDerivAt ζ (Sum.elim (y t) (wCont t)) t := by
      rw [hasDerivAt_pi]
      intro q
      cases q with
      | inl r => exact hasDerivAt_pi.mp (hx_deriv t) r
      | inr r => exact hasDerivAt_pi.mp hy_d r
    refine hsum_d.congr_deriv ?_
    ext q
    cases q with
    | inl r =>
      have h1 := congrFun (blockCompanionMatrix_one_mulVec_elim k₁ k₂ (x t) (y t)) (Sum.inl r)
      simp only [Mtrk, ζ, Sum.elim_inl, Pi.add_apply, Pi.zero_apply, add_zero] at h1 ⊢
      exact h1.symm
    | inr r =>
      have h1 := congrFun (blockCompanionMatrix_one_mulVec_elim k₁ k₂ (x t) (y t)) (Sum.inr r)
      simp only [Mtrk, ζ, wCont, Sum.elim_inr, Pi.add_apply] at h1 ⊢
      rw [h1]
  -- Exponential decay bound for the input `Sum.elim 0 (zInput t)` for `t ≥ max (T_s + 1) 1`
  let T_iss : ℝ := max (T_s + 1) 1
  let β : ℝ := min k₄ α_η
  have hβ_pos : 0 < β := lt_min hk₄ hαη_pos
  let Cz : ℝ := (k₄ ^ 2 + k₁ + k₂ * k₄) * Real.exp (k₄ * T_s) * ‖e₀‖ + (k₁ + k₂) * C_η
  have hz_bound : ∀ t ≥ T_iss, ‖Sum.elim (0 : Fin f × Fin d → ℝ) (zInput t)‖ ≤
      Cz * Real.exp (-β * t) := by
    intro t ht
    have ht_1 : (1 : ℝ) ≤ t := (le_max_right _ _).trans ht
    have ht_nonneg : 0 ≤ t := by linarith
    have hnorm_elim : ‖Sum.elim (0 : Fin f × Fin d → ℝ) (zInput t)‖ ≤ ‖zInput t‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg (zInput t))]
      intro q
      cases q with
      | inl _ => simp
      | inr r => exact norm_le_pi_norm (zInput t) r
    have hγ_le : ‖γ t‖ ≤ ‖η t‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg (η t))]
      intro r
      exact norm_le_pi_norm (η t) (Sum.inl r)
    have hδ_le : ‖δ t‖ ≤ ‖η t‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg (η t))]
      intro r
      exact norm_le_pi_norm (η t) (Sum.inr r)
    have hexp_k4 : Real.exp (-k₄ * (t - T_s)) ≤ Real.exp (k₄ * T_s) * Real.exp (-β * t) := by
      have hsplit : Real.exp (-k₄ * (t - T_s)) = Real.exp (k₄ * T_s) * Real.exp (-k₄ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmono : Real.exp (-k₄ * t) ≤ Real.exp (-β * t) := by
        refine Real.exp_le_exp.mpr ?_
        have hβ_le : β ≤ k₄ := min_le_left _ _
        nlinarith
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _)
    have hexp_α : Real.exp (-α_η * t) ≤ Real.exp (-β * t) := by
      refine Real.exp_le_exp.mpr ?_
      have hβ_le : β ≤ α_η := min_le_right _ _
      nlinarith
    have huBar_diff : uBarCl t - kroneckerOneVec f d (dvc t) =
        (k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) • e₀ := by
      dsimp only [uBarCl]; abel
    have hz_norm : ‖zInput t‖ ≤
        (k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) * ‖e₀‖ +
        (k₁ * Real.exp (-k₄ * (t - T_s))) * ‖e₀‖ +
        k₁ * ‖γ t‖ +
        (k₂ * k₄ * Real.exp (-k₄ * (t - T_s))) * ‖e₀‖ +
        k₂ * ‖δ t‖ := by
      dsimp only [zInput]
      rw [huBar_diff]
      have h1 := norm_add_le
        ((k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) • e₀ +
          (k₁ * Real.exp (-k₄ * (t - T_s))) • e₀ + k₁ • γ t +
          (-k₂ * k₄ * Real.exp (-k₄ * (t - T_s))) • e₀)
        (k₂ • δ t)
      have h2 := norm_add_le
        ((k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) • e₀ +
          (k₁ * Real.exp (-k₄ * (t - T_s))) • e₀ + k₁ • γ t)
        ((-k₂ * k₄ * Real.exp (-k₄ * (t - T_s))) • e₀)
      have h3 := norm_add_le
        ((k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) • e₀ +
          (k₁ * Real.exp (-k₄ * (t - T_s))) • e₀)
        (k₁ • γ t)
      have h0 := norm_add_le
        ((k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) • e₀)
        ((k₁ * Real.exp (-k₄ * (t - T_s))) • e₀)
      have hk24 : 0 < k₂ * k₄ := mul_pos hk₂ hk₄
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk₂] at h1
      rw [norm_smul, Real.norm_eq_abs,
        show |-k₂ * k₄ * Real.exp (-k₄ * (t - T_s))| = k₂ * k₄ * Real.exp (-k₄ * (t - T_s)) by
          rw [abs_of_neg (by nlinarith [Real.exp_pos (-k₄ * (t - T_s))])]; ring] at h2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk₁] at h3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (sq_pos_of_pos hk₄) (Real.exp_pos _)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hk₁ (Real.exp_pos _))] at h0
      linarith
    have hη_t := (hη_decay t ht_1).trans
      (mul_le_mul_of_nonneg_left hexp_α hCη_nonneg)
    have hγ_t : ‖γ t‖ ≤ C_η * Real.exp (-β * t) := hγ_le.trans hη_t
    have hδ_t : ‖δ t‖ ≤ C_η * Real.exp (-β * t) := hδ_le.trans hη_t
    refine hnorm_elim.trans (hz_norm.trans ?_)
    have h1 : (k₄ ^ 2 * Real.exp (-k₄ * (t - T_s))) * ‖e₀‖ ≤
        (k₄ ^ 2 * (Real.exp (k₄ * T_s) * Real.exp (-β * t))) * ‖e₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_k4 (sq_nonneg k₄)) (norm_nonneg e₀)
    have h2 : (k₁ * Real.exp (-k₄ * (t - T_s))) * ‖e₀‖ ≤
        (k₁ * (Real.exp (k₄ * T_s) * Real.exp (-β * t))) * ‖e₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_k4 hk₁.le) (norm_nonneg e₀)
    have h3 : (k₂ * k₄ * Real.exp (-k₄ * (t - T_s))) * ‖e₀‖ ≤
        (k₂ * k₄ * (Real.exp (k₄ * T_s) * Real.exp (-β * t))) * ‖e₀‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_k4 (mul_pos hk₂ hk₄).le) (norm_nonneg e₀)
    have h4 : k₁ * ‖γ t‖ ≤ k₁ * (C_η * Real.exp (-β * t)) :=
      mul_le_mul_of_nonneg_left hγ_t hk₁.le
    have h5 : k₂ * ‖δ t‖ ≤ k₂ * (C_η * Real.exp (-β * t)) :=
      mul_le_mul_of_nonneg_left hδ_t hk₂.le
    dsimp only [Cz]
    linarith
  have hζ_tendsto : Tendsto ζ atTop (𝓝 0) :=
    hurwitz_exp_input_tendsto_zero hMtrk_hurwitz
      (fun t ht ↦ hζ_deriv t ((le_max_left _ _).trans ht)) hz_bound hβ_pos
  have hη_tendsto : Tendsto η atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C_η * Real.exp (-α_η * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact hη_decay t ht
    · have harg : Tendsto (fun t : ℝ ↦ -α_η * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hαη_pos)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C_η
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun i ↦ hpBar_prob.2.1 (Sum.inr i)
  · exact fun i ↦ hpBar_prob.2.2 (Sum.inr i)
  · intro i
    refine tendsto_pi_nhds.mpr fun a ↦ ?_
    have hcoord := tendsto_pi_nhds.mp hη_tendsto (Sum.inl (i, a))
    have hneg : Tendsto (fun t ↦ -(γ t (i, a))) atTop (𝓝 (-0)) := hcoord.neg
    simpa [γ] using hneg
  · intro i
    refine tendsto_pi_nhds.mpr fun a ↦ ?_
    have hcoord := tendsto_pi_nhds.mp hη_tendsto (Sum.inr (i, a))
    have hneg : Tendsto (fun t ↦ -(δ t (i, a))) atTop (𝓝 (-0)) := hcoord.neg
    simpa [δ] using hneg
  · refine solvesProblem1_of_follower_tendsto hA1 hv_lead ?_ ?_
    · intro i
      refine tendsto_pi_nhds.mpr fun a ↦ ?_
      simpa [ζ, x] using tendsto_pi_nhds.mp hζ_tendsto (Sum.inl (i, a))
    · intro i
      refine tendsto_pi_nhds.mpr fun a ↦ ?_
      simpa [ζ, y] using tendsto_pi_nhds.mp hζ_tendsto (Sum.inr (i, a))

end ControlWithEstimators

end Papers.arxiv_2110_05153
