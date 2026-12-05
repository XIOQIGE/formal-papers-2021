module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03057.CantorPartition
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Papers.arxiv_2108_03057.HaglerStegallTree
import Papers.arxiv_2108_03057.HobbyRiceBisection
import Papers.arxiv_2108_03057.SeparableTree

/-!
# Step 5: Separable Normed Spaces and Dual-Complemented Quotients onto $C(\Delta)$

This module formalizes **Step 5** of the proof of Theorem A (`Thm:B`) in Chen, Kania, and Ruan
(`arXiv:2108.03057`, Section 3, lines 422–442): when $X$ is a separable real normed space (in
particular, a separable Banach space), $\theta_{C(\Delta)}(X) \le \beta_{L_1([0,1])}(X^*)$.

## Main declarations

- `Papers.arxiv_2108_03057.step5_theta_CCantor_le_beta_L1`: Step 5,
  $\theta_{C(\Delta)}(X) \le \beta_{L_1([0,1])}(X^*)$ for separable real normed spaces $X$.

## Source correspondence

- `main.tex` (Section 3, lines 422–442): shrinking-diameter
  weak*-compact sets $W_{n,i}$ with $K = \bigcap_{n=0}^\infty \bigcup_{i=0}^{2^n-1} W_{n,i}
  \simeq \Delta$, finite-dimensional lifting through $T : X \to C(K)$, dual right inverse
  $S : X^* \to C(K)^*$, and $\theta_{C(\Delta)}(X) \le \beta_{L_1}(X^*)$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetStep5 : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

private noncomputable local instance instNormedAddCommGroupL1Step5 :
    NormedAddCommGroup L1UnitInterval :=
  MeasureTheory.Lp.instNormedAddCommGroup

private noncomputable local instance instNormedSpaceL1Step5 :
    NormedSpace ℝ L1UnitInterval :=
  MeasureTheory.Lp.instNormedSpace

private noncomputable local instance instNormedAddCommGroupStrongDualStep5
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (StrongDual ℝ Y) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := Y) (F := ℝ)

private noncomputable local instance instNormedSpaceStrongDualStep5
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (StrongDual ℝ Y) :=
  ContinuousLinearMap.toNormedSpace

/-! ### 1. Shrinking-diameter weak*-compact Cantor set $K \simeqₜ \Delta$ -/

section CantorCompactSpace

private structure WStarBallPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) where
  val : StrongDual ℝ X
  mem_closedBall : val ∈ closedBall (0 : StrongDual ℝ X) 1

@[instance_reducible]
private noncomputable def instMetricSpaceWStarBallPoint {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ) :
    MetricSpace (WStarBallPoint d) where
  dist u v := wstarDist d u.val v.val
  dist_self u := wstarDist_self d u.val
  dist_comm u v := wstarDist_comm d u.val v.val
  dist_triangle u v w := wstarDist_triangle hd_norm u.val v.val w.val
  eq_of_dist_eq_zero {u v} h := by
    have hval := eq_of_wstarDist_eq_zero hd_norm hd_dense u.mem_closedBall v.mem_closedBall h
    cases u; cases v; subst hval; rfl
  edist_dist u v := (ENNReal.ofReal_eq_coe_nnreal (wstarDist_nonneg d u.val v.val)).symm

private noncomputable def sepWeight (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * n + 3)

private lemma sepWeight_pos (n : ℕ) : 0 < sepWeight n := by
  dsimp [sepWeight]; positivity

private lemma sepWeight_lt_half (n : ℕ) : sepWeight n < 1 / 2 := by
  dsimp [sepWeight]
  have hp : 2 ≤ 2 * n + 3 := by omega
  have hle : (1 / 2 : ℝ) ^ (2 * n + 3) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
  norm_num at hle
  linarith

private lemma two_pow_mul_sepWeight (n : ℕ) :
    (2 : ℝ) ^ n * sepWeight n = (1 / 2 : ℝ) ^ (n + 3) := by
  dsimp [sepWeight]
  have hsub : 2 * n + 3 = n + (n + 3) := by omega
  rw [hsub, pow_add, one_div, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n two_ne_zero), one_mul, inv_pow]

/-- The local weak*-compact cylinder condition at node `(n, i)` in Step 5 (`main.tex:427`). -/
private def localWeakCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    (n : ℕ) (i : Fin (2 ^ n)) : Set (WeakDual ℝ X) :=
  { φ | WeakDual.toStrongDual φ ∈ closedBall (0 : StrongDual ℝ X) 1 ∧
      (∀ j : Fin (2 ^ n), |φ (x n j) - (if j = i then 1 else 0)| ≤ sepWeight n) ∧
      wstarDist d (WeakDual.toStrongDual φ) (φCenter n i) ≤ (1 / 2 : ℝ) ^ (n + 2) }

private lemma isClosed_localWeakCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1) (x : (n : ℕ) → Fin (2 ^ n) → X)
    {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1)
    (n : ℕ) (i : Fin (2 ^ n)) :
    IsClosed (localWeakCone d x φCenter n i) := by
  let BWeak := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) 1
  have hB_closed : IsClosed BWeak := WeakDual.isClosed_closedBall 0 1
  let S_ball : Set BWeak :=
    { u | (∀ j : Fin (2 ^ n), |u.1 (x n j) - (if j = i then 1 else 0)| ≤ sepWeight n) ∧
      wstarDist d (WeakDual.toStrongDual u.1) (φCenter n i) ≤ (1 / 2 : ℝ) ^ (n + 2) }
  have hS_closed : IsClosed S_ball := by
    have hset : S_ball =
        (⋂ j : Fin (2 ^ n),
          { u : BWeak | |u.1 (x n j) - (if j = i then 1 else 0)| ≤ sepWeight n }) ∩
        { u : BWeak |
          wstarDist d (WeakDual.toStrongDual u.1) (φCenter n i) ≤ (1 / 2 : ℝ) ^ (n + 2) } := by
      ext u
      simp [S_ball]
    rw [hset]
    refine IsClosed.inter (isClosed_iInter fun j ↦ ?_) ?_
    · have heval : Continuous (fun u : BWeak ↦ u.1 (x n j)) :=
        (WeakDual.eval_continuous (x n j)).comp continuous_subtype_val
      exact isClosed_Iic.preimage (heval.sub continuous_const).norm
    · exact isClosed_Iic.preimage (continuous_wstarDist_weakDual hd_norm (hφCenter n i))
  have heq : localWeakCone d x φCenter n i = Subtype.val '' S_ball := by
    ext φ
    constructor
    · intro hφ
      exact ⟨⟨φ, hφ.1⟩, ⟨hφ.2.1, hφ.2.2⟩, rfl⟩
    · rintro ⟨⟨_, hball⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨hball, h1, h2⟩
  rw [heq]
  exact hB_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hS_closed

/-- The nested weak*-compact sets $W_{n,i} \subseteq B_{X^*}$ (`main.tex:427`). -/
private def sepW {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X) :
    (n : ℕ) → Fin (2 ^ n) → Set (WeakDual ℝ X)
  | 0, i => localWeakCone d x φCenter 0 i
  | n + 1, i =>
    sepW d x φCenter n
        ⟨i.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le i.2 (by rw [pow_succ']))⟩ ∩
      localWeakCone d x φCenter (n + 1) i

private lemma isClosed_sepW {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1) (x : (n : ℕ) → Fin (2 ^ n) → X)
    {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1)
    (n : ℕ) (i : Fin (2 ^ n)) :
    IsClosed (sepW d x φCenter n i) := by
  induction n with
  | zero => exact isClosed_localWeakCone hd_norm x hφCenter 0 i
  | succ n ih =>
    dsimp [sepW]
    exact (ih _).inter (isClosed_localWeakCone hd_norm x hφCenter (n + 1) i)

private lemma sepW_subset_closedBall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    (n : ℕ) (i : Fin (2 ^ n)) :
    sepW d x φCenter n i ⊆ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) 1 := by
  cases n with
  | zero => intro φ hφ; exact hφ.1
  | succ n => intro φ hφ; exact hφ.2.1

private lemma sepW_subset_localWeakCone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    (n : ℕ) (i : Fin (2 ^ n)) :
    sepW d x φCenter n i ⊆ localWeakCone d x φCenter n i := by
  cases n with
  | zero => exact Subset.rfl
  | succ n => intro φ hφ; exact hφ.2

private lemma sepW_succ_subset {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    (n : ℕ) (i : Fin (2 ^ n)) (b : Fin 2) :
    sepW d x φCenter (n + 1) ⟨2 * i.1 + b.1, by
      have hb := b.2; rw [pow_succ']; omega⟩ ⊆ sepW d x φCenter n i := by
  intro φ hφ
  have hpar : (⟨(2 * i.1 + b.1) / 2,
      Nat.div_lt_of_lt_mul (by
        rw [← pow_succ']
        have hb := b.2; rw [pow_succ']; omega)⟩ : Fin (2 ^ n)) = i := by
    ext; have hb := b.2; dsimp; omega
  have h1 := hφ.1
  rwa [hpar] at h1

private lemma sepW_disjoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    {n : ℕ} {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    Disjoint (sepW d x φCenter n i) (sepW d x φCenter n j) := by
  rw [Set.disjoint_left]
  intro φ hφi hφj
  have hi := (sepW_subset_localWeakCone d x φCenter n i hφi).2.1 i
  have hj := (sepW_subset_localWeakCone d x φCenter n j hφj).2.1 i
  simp only [↓reduceIte, hij, sub_zero] at hi hj
  rw [abs_le] at hi hj
  have hlt := sepWeight_lt_half n
  linarith

private lemma center_mem_sepW_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1)
    (heval : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      m ≤ n → φCenter n i (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0)
    (hdist : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ →
        wstarDist d (φCenter n i) (φCenter m j) ≤ (1 / 2 : ℝ) ^ (m + 3))
    {n : ℕ} {i : Fin (2 ^ n)} {m : ℕ} {j : Fin (2 ^ m)}
    (hle : TreeIndex.le ⟨n, i⟩ ⟨m, j⟩) :
    WeakDual.toStrongDual.symm (φCenter n i) ∈ sepW d x φCenter m j := by
  induction m with
  | zero =>
    refine ⟨by simpa using hφCenter n i, fun j' ↦ ?_, ?_⟩
    · have hj_eq : j' = j := Fin.ext (by have := j'.2; have := j.2; omega)
      subst hj_eq
      have h1 : (WeakDual.toStrongDual.symm (φCenter n i)) (x 0 j') = 1 := by
        change φCenter n i (x 0 j') = 1
        rw [heval n i 0 j' hle.1, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
      rw [h1]
      simp [le_of_lt (sepWeight_pos 0)]
    · calc wstarDist d (φCenter n i) (φCenter 0 j)
          ≤ (1 / 2 : ℝ) ^ (0 + 3) := hdist n i 0 j hle
        _ ≤ (1 / 2 : ℝ) ^ (0 + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  | succ m ih =>
    let par : Fin (2 ^ m) :=
      ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩
    have hle_par : TreeIndex.le ⟨n, i⟩ ⟨m, par⟩ := by
      refine TreeIndex.le_trans hle ⟨Nat.le_succ m, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel_left, pow_one, par]; omega
      · simp only [Nat.add_sub_cancel_left, pow_one, par]; omega
    refine ⟨ih hle_par, by simpa using hφCenter n i, fun j' ↦ ?_, ?_⟩
    · have h1 : (WeakDual.toStrongDual.symm (φCenter n i)) (x (m + 1) j') =
          if TreeIndex.le ⟨n, i⟩ ⟨m + 1, j'⟩ then 1 else 0 :=
        heval n i (m + 1) j' hle.1
      rw [h1]
      by_cases hjj : j' = j
      · subst hjj
        simp [hle, le_of_lt (sepWeight_pos (m + 1))]
      · have hnot : ¬ TreeIndex.le ⟨n, i⟩ ⟨m + 1, j'⟩ := fun hle' ↦ by
          have hlo1 := hle.2.1; have hhi1 := hle.2.2
          have hlo2 := hle'.2.1; have hhi2 := hle'.2.2
          dsimp at hlo1 hhi1 hlo2 hhi2
          have hj_ne : j'.1 ≠ j.1 := Fin.val_ne_of_ne hjj
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · have hmul : 2 ^ (n - (m + 1)) * (j'.1 + 1) ≤ 2 ^ (n - (m + 1)) * j.1 :=
              Nat.mul_le_mul_left _ hlt
            have hpos : 1 ≤ 2 ^ (n - (m + 1)) * (j'.1 + 1) :=
              Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
            have hstep : i.1 + 1 ≤ 2 ^ (n - (m + 1)) * (j'.1 + 1) := by omega
            linarith
          · have hmul : 2 ^ (n - (m + 1)) * (j.1 + 1) ≤ 2 ^ (n - (m + 1)) * j'.1 :=
              Nat.mul_le_mul_left _ hgt
            have hpos : 1 ≤ 2 ^ (n - (m + 1)) * (j.1 + 1) :=
              Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
            have hstep : i.1 + 1 ≤ 2 ^ (n - (m + 1)) * (j.1 + 1) := by omega
            linarith
        simp [hnot, hjj, le_of_lt (sepWeight_pos (m + 1))]
    · calc wstarDist d (φCenter n i) (φCenter (m + 1) j)
          ≤ (1 / 2 : ℝ) ^ (m + 1 + 3) := hdist n i (m + 1) j hle
        _ ≤ (1 / 2 : ℝ) ^ (m + 1 + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- The weak*-compact Cantor set $K = \bigcap_{n=0}^\infty \bigcup_{i=0}^{2^n-1} W_{n,i}$
(`main.tex:429–431`). -/
private def sepCantorWeakSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X) : Set (WeakDual ℝ X) :=
  ⋂ n : ℕ, ⋃ i : Fin (2 ^ n), sepW d x φCenter n i

private lemma isCompact_sepCantorWeakSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1) (x : (n : ℕ) → Fin (2 ^ n) → X)
    {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1) :
    IsCompact (sepCantorWeakSet d x φCenter) := by
  refine IsCompact.of_isClosed_subset (WeakDual.isCompact_closedBall 0 1)
    (isClosed_iInter fun n ↦ isClosed_iUnion_of_finite fun i ↦
      isClosed_sepW hd_norm x hφCenter n i) ?_
  intro φ hφ
  have h0 := mem_iInter.mp hφ 0
  obtain ⟨i, hi⟩ := mem_iUnion.mp h0
  exact sepW_subset_closedBall d x φCenter 0 i hi

/-- Points of $K$ equipped with the weak*-compatible metric `wstarDist d` (`main.tex:429–432`). -/
private structure SepCantorPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X) where
  pt : WStarBallPoint d
  mem_weak : WeakDual.toStrongDual.symm pt.val ∈ sepCantorWeakSet d x φCenter

@[instance_reducible]
private noncomputable def instMetricSpaceSepCantorPoint {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ)
    (x : (n : ℕ) → Fin (2 ^ n) → X) (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X) :
    MetricSpace (SepCantorPoint d x φCenter) :=
  let instW := instMetricSpaceWStarBallPoint hd_norm hd_dense
  @MetricSpace.induced (SepCantorPoint d x φCenter) (WStarBallPoint d)
    SepCantorPoint.pt (fun u v h ↦ by cases u; cases v; subst h; rfl) instW

private noncomputable def homeoSepCantorWeak {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ)
    (x : (n : ℕ) → Fin (2 ^ n) → X) {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1) :
    @Homeomorph (sepCantorWeakSet d x φCenter) (SepCantorPoint d x φCenter) _
      (instMetricSpaceSepCantorPoint hd_norm hd_dense
        x φCenter).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (SepCantorPoint d x φCenter) :=
    instMetricSpaceSepCantorPoint hd_norm hd_dense x φCenter
  let KWeak := sepCantorWeakSet d x φCenter
  have _ : CompactSpace KWeak :=
    isCompact_iff_compactSpace.mp (isCompact_sepCantorWeakSet hd_norm x hφCenter)
  have hKWeak_ball : ∀ φ : KWeak,
      WeakDual.toStrongDual φ.1 ∈ closedBall (0 : StrongDual ℝ X) 1 := fun φ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp φ.2 0)
    exact sepW_subset_closedBall d x φCenter 0 i hi
  let toK : KWeak → SepCantorPoint d x φCenter := fun φ ↦
    { pt := ⟨WeakDual.toStrongDual φ.1, hKWeak_ball φ⟩
      mem_weak := φ.2 }
  have htoK_bij : Function.Bijective toK := by
    refine ⟨fun φ₁ φ₂ h ↦ ?_, fun u ↦ ?_⟩
    · exact Subtype.ext (WeakDual.toStrongDual.injective
        (congrArg (fun z : SepCantorPoint d x φCenter ↦ z.pt.val) h))
    · refine ⟨⟨WeakDual.toStrongDual.symm u.pt.val, u.mem_weak⟩, ?_⟩
      cases u with
      | mk pt hw =>
        cases pt with
        | mk val hval => rfl
  have htoK_cont : Continuous toK := by
    refine continuous_iff_continuousAt.mpr fun φ₀ ↦ ?_
    refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε hε ↦ ?_
    let BWeak := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ X) 1
    let g : BWeak → ℝ := fun ψ ↦
      wstarDist d (WeakDual.toStrongDual ψ.1) (WeakDual.toStrongDual φ₀.1)
    have hg_cont : Continuous g := continuous_wstarDist_weakDual hd_norm (hKWeak_ball φ₀)
    have hnhds : {ψ : BWeak | g ψ < ε} ∈ nhds (⟨φ₀.1, hKWeak_ball φ₀⟩ : BWeak) :=
      (isOpen_lt hg_cont continuous_const).mem_nhds (by simp [g, wstarDist_self, hε])
    obtain ⟨t, ht_sub, ht_open, hφ₀t⟩ := mem_nhds_iff.mp hnhds
    obtain ⟨U, hU_open, hUt⟩ := isOpen_induced_iff.mp ht_open
    subst hUt
    refine Filter.mem_of_superset
      ((hU_open.preimage continuous_subtype_val).mem_nhds hφ₀t) fun φ hφU ↦ ?_
    exact @ht_sub ⟨φ.1, hKWeak_ball φ⟩ hφU
  exact htoK_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toK htoK_bij)

private lemma compactSpace_sepCantorPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ)
    (x : (n : ℕ) → Fin (2 ^ n) → X) {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1) :
    @CompactSpace (SepCantorPoint d x φCenter)
      (instMetricSpaceSepCantorPoint hd_norm hd_dense
        x φCenter).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (SepCantorPoint d x φCenter) :=
    instMetricSpaceSepCantorPoint hd_norm hd_dense x φCenter
  have _ : CompactSpace (sepCantorWeakSet d x φCenter) :=
    isCompact_iff_compactSpace.mp (isCompact_sepCantorWeakSet hd_norm x hφCenter)
  exact (homeoSepCantorWeak hd_norm hd_dense x hφCenter).compactSpace

private lemma sepW_nonempty_inter_cantor {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (x : (n : ℕ) → Fin (2 ^ n) → X) {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1)
    (heval : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      m ≤ n → φCenter n i (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0)
    (hdist : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ →
        wstarDist d (φCenter n i) (φCenter m j) ≤ (1 / 2 : ℝ) ^ (m + 3))
    (n : ℕ) (i : Fin (2 ^ n)) :
    (sepW d x φCenter n i ∩ sepCantorWeakSet d x φCenter).Nonempty := by
  let desc : (k : ℕ) → Fin (2 ^ (n + k)) := fun k ↦
    ⟨2 ^ k * i.1, by
      have hmul : 2 ^ k * i.1 < 2 ^ k * 2 ^ n := Nat.mul_lt_mul_of_pos_left i.2 (Nat.two_pow_pos k)
      rwa [Nat.add_comm n k, pow_add]⟩
  let F : ℕ → Set (WeakDual ℝ X) := fun k ↦ sepW d x φCenter (n + k) (desc k)
  have hF_anti : Antitone F := antitone_nat_of_succ_le fun k ↦ by
    have hdesc : desc (k + 1) =
        ⟨2 * (desc k).1 + (⟨0, by norm_num⟩ : Fin 2).1, by
          have hpow : 2 ^ (n + (k + 1)) = 2 * 2 ^ (n + k) := by
            have h1 : n + (k + 1) = (n + k) + 1 := by omega
            rw [h1, pow_succ']
          have hklt := (desc k).2
          dsimp [desc] at hklt ⊢
          omega⟩ := by
      ext; dsimp [desc]; rw [pow_succ']; ring
    dsimp [F]; rw [hdesc]
    exact sepW_succ_subset d x φCenter (n + k) (desc k) ⟨0, by norm_num⟩
  have hF_cpt : ∀ k, IsCompact (F k) := fun k ↦
    IsCompact.of_isClosed_subset (WeakDual.isCompact_closedBall 0 1)
      (isClosed_sepW hd_norm x hφCenter _ _) (sepW_subset_closedBall d x φCenter _ _)
  have hF_ne : ∀ k, (F k).Nonempty := fun k ↦
    ⟨WeakDual.toStrongDual.symm (φCenter (n + k) (desc k)),
      center_mem_sepW_of_le d x φCenter hφCenter heval hdist (TreeIndex.le_refl _)⟩
  obtain ⟨φ, hφ_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun k ↦ hF_anti (Nat.le_succ k)) hF_ne (hF_cpt 0) (fun k ↦ (hF_cpt k).isClosed)
  rw [mem_iInter] at hφ_inter
  have hφ0 : φ ∈ sepW d x φCenter n i := by
    have h0 := hφ_inter 0
    have hdesc0 : desc 0 = i := Fin.ext (by simp [desc])
    simpa [F, hdesc0] using h0
  refine ⟨φ, hφ0, mem_iInter.mpr fun m ↦ ?_⟩
  by_cases hmn : m ≤ n
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hmn
    subst hr
    have hsub : ∀ r' : ℕ, ∀ j : Fin (2 ^ (m + r')),
        ∃ j₀ : Fin (2 ^ m), sepW d x φCenter (m + r') j ⊆ sepW d x φCenter m j₀ := by
      intro r'
      induction r' with
      | zero => intro j; exact ⟨j, Subset.rfl⟩
      | succ r' ih =>
        intro j
        let par : Fin (2 ^ (m + r')) :=
          ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩
        obtain ⟨j₀, hj₀⟩ := ih par
        refine ⟨j₀, ?_⟩
        by_cases hmod : j.1 % 2 = 0
        · have hjeq : j = ⟨2 * par.1 + (⟨0, by norm_num⟩ : Fin 2).1, by
              have hpow : 2 ^ (m + (r' + 1)) = 2 * 2 ^ (m + r') := by
                have h1 : m + (r' + 1) = (m + r') + 1 := by omega
                rw [h1, pow_succ']
              dsimp [par]; omega⟩ := by ext; dsimp [par]; omega
          rw [hjeq]
          exact (sepW_succ_subset d x φCenter (m + r') par ⟨0, by norm_num⟩).trans hj₀
        · have hjeq : j = ⟨2 * par.1 + (⟨1, by norm_num⟩ : Fin 2).1, by
              have hpow : 2 ^ (m + (r' + 1)) = 2 * 2 ^ (m + r') := by
                have h1 : m + (r' + 1) = (m + r') + 1 := by omega
                rw [h1, pow_succ']
              dsimp [par]; omega⟩ := by ext; dsimp [par]; omega
          rw [hjeq]
          exact (sepW_succ_subset d x φCenter (m + r') par ⟨1, by norm_num⟩).trans hj₀
    obtain ⟨j₀, hj₀⟩ := hsub r i
    exact mem_iUnion.mpr ⟨j₀, hj₀ hφ0⟩
  · push Not at hmn
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmn.le
    subst hk
    exact mem_iUnion.mpr ⟨desc k, hφ_inter k⟩

/-- The canonical dyadic clopen partition $(K_{n,i})$ on `SepCantorPoint d x φCenter`. -/
private noncomputable def sepCantorPartition {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ)
    (x : (n : ℕ) → Fin (2 ^ n) → X) {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1)
    (heval : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      m ≤ n → φCenter n i (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0)
    (hdist : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ →
        wstarDist d (φCenter n i) (φCenter m j) ≤ (1 / 2 : ℝ) ^ (m + 3)) :
    @DyadicClopenPartition (SepCantorPoint d x φCenter)
      (instMetricSpaceSepCantorPoint hd_norm hd_dense
        x φCenter).toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (SepCantorPoint d x φCenter) :=
    instMetricSpaceSepCantorPoint hd_norm hd_dense x φCenter
  have _ : CompactSpace (SepCantorPoint d x φCenter) :=
    compactSpace_sepCantorPoint hd_norm hd_dense x hφCenter
  let Kclopen : (n : ℕ) → Fin (2 ^ n) → Set (SepCantorPoint d x φCenter) := fun n i ↦
    { u | WeakDual.toStrongDual.symm u.pt.val ∈ sepW d x φCenter n i }
  have hK_disj : ∀ {n : ℕ} {i j : Fin (2 ^ n)}, i ≠ j → Disjoint (Kclopen n i) (Kclopen n j) := by
    intro n i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    exact Set.disjoint_left.mp (sepW_disjoint d x φCenter hij) hui huj
  have hK_union : ∀ n : ℕ, (⋃ i : Fin (2 ^ n), Kclopen n i) = Set.univ := by
    intro n
    ext u
    simp only [Kclopen, mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact mem_iUnion.mp (mem_iInter.mp u.mem_weak n)
  have hK_closed : ∀ n i, IsClosed (Kclopen n i) := by
    intro n i
    let e := homeoSepCantorWeak hd_norm hd_dense x hφCenter
    have hpre : e ⁻¹' Kclopen n i = Subtype.val ⁻¹' sepW d x φCenter n i := by ext φ; rfl
    rw [← e.isClosed_preimage, hpre]
    exact (isClosed_sepW hd_norm x hφCenter n i).preimage continuous_subtype_val
  refine {
    clopen := Kclopen
    isClopen := fun n i ↦ ⟨hK_closed n i, ?_⟩
    nonempty := fun n i ↦ by
      obtain ⟨φ, hφW, hφK⟩ := sepW_nonempty_inter_cantor hd_norm x hφCenter heval hdist n i
      have hball : WeakDual.toStrongDual φ ∈ closedBall (0 : StrongDual ℝ X) 1 :=
        sepW_subset_closedBall d x φCenter n i hφW
      refine ⟨⟨⟨WeakDual.toStrongDual φ, hball⟩, ?_⟩, ?_⟩
      · simpa using hφK
      · simpa [Kclopen] using hφW
    zero_eq_univ := by
      ext u
      simp only [Kclopen, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp u.mem_weak 0)
      have hj0 : j = ⟨0, by norm_num⟩ := Fin.ext (by have := j.2; omega)
      rwa [hj0] at hj
    split := fun n i ↦ by
      ext u
      simp only [Kclopen, mem_union, mem_ofPred_eq]
      constructor
      · rintro (h0 | h1)
        · exact sepW_succ_subset d x φCenter n i ⟨0, by norm_num⟩ h0
        · exact sepW_succ_subset d x φCenter n i ⟨1, by norm_num⟩ h1
      · intro hu
        obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp u.mem_weak (n + 1))
        let par : Fin (2 ^ n) :=
          ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩
        have hpar_mem : WeakDual.toStrongDual.symm u.pt.val ∈ sepW d x φCenter n par := hj.1
        have hpar_eq : par = i := by
          by_contra hne
          exact Set.disjoint_left.mp (sepW_disjoint d x φCenter hne) hpar_mem hu
        have hpar_val : j.1 / 2 = i.1 := congrArg Fin.val hpar_eq
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
        by_cases hmod : j.1 % 2 = 0
        · have hjeq : j = ⟨2 * i.1, by omega⟩ := by ext; dsimp; omega
          exact Or.inl (hjeq ▸ hj)
        · have hjeq : j = ⟨2 * i.1 + 1, by omega⟩ := by ext; dsimp; omega
          exact Or.inr (hjeq ▸ hj)
    disjoint := hK_disj }
  · have hcompl : (Kclopen n i)ᶜ = ⋃ (j : Fin (2 ^ n)) (_ : j ≠ i), Kclopen n j := by
      ext u
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      constructor
      · intro hnot
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hK_union n ▸ mem_univ u)
        exact ⟨j, fun hji ↦ hnot (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hi
        exact Set.disjoint_left.mp (hK_disj hji) hj hi
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hK_closed n j

private lemma sepCantorPartition_diam_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} (hd_norm : ∀ k, ‖d k‖ ≤ 1)
    (hd_dense : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ)
    (x : (n : ℕ) → Fin (2 ^ n) → X) {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    (hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1)
    (heval : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      m ≤ n → φCenter n i (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0)
    (hdist : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ →
        wstarDist d (φCenter n i) (φCenter m j) ≤ (1 / 2 : ℝ) ^ (m + 3))
    (n : ℕ) (i : Fin (2 ^ n)) :
    let _ : MetricSpace (SepCantorPoint d x φCenter) :=
      instMetricSpaceSepCantorPoint hd_norm hd_dense x φCenter
    ∀ u ∈ (sepCantorPartition hd_norm hd_dense x hφCenter heval hdist).clopen n i,
    ∀ v ∈ (sepCantorPartition hd_norm hd_dense x hφCenter heval hdist).clopen n i,
      dist u v ≤ (1 / 2 : ℝ) ^ n := by
  let _ : MetricSpace (SepCantorPoint d x φCenter) :=
    instMetricSpaceSepCantorPoint hd_norm hd_dense x φCenter
  dsimp only
  intro u hu v hv
  have hu_c : wstarDist d u.pt.val (φCenter n i) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
    (sepW_subset_localWeakCone d x φCenter n i hu).2.2
  have hv_c : wstarDist d v.pt.val (φCenter n i) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
    (sepW_subset_localWeakCone d x φCenter n i hv).2.2
  calc dist u v = wstarDist d u.pt.val v.pt.val := rfl
    _ ≤ wstarDist d u.pt.val (φCenter n i) + wstarDist d (φCenter n i) v.pt.val :=
        wstarDist_triangle hd_norm u.pt.val (φCenter n i) v.pt.val
    _ = wstarDist d u.pt.val (φCenter n i) + wstarDist d v.pt.val (φCenter n i) := by
        rw [wstarDist_comm d (φCenter n i) v.pt.val]
    _ ≤ (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) := add_le_add hu_c hv_c
    _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
    _ ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)

end CantorCompactSpace

/-! ### 4. Evaluation operator $T : X \toL[\mathbb{R}] C(K, \mathbb{R})$ and Step 5 -/

section StepFiveMain

private class DenseBallSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) : Prop where
  norm_le_one : ∀ k : ℕ, ‖d k‖ ≤ 1
  dense_closedBall : ∀ x ∈ closedBall (0 : X) 1, ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ‖x - d k‖ < δ

private noncomputable local instance instMetricSpaceSepCantorPointLocal
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} [hd : DenseBallSeq d]
    {x : (n : ℕ) → Fin (2 ^ n) → X} {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X} :
    MetricSpace (SepCantorPoint d x φCenter) :=
  instMetricSpaceSepCantorPoint hd.norm_le_one hd.dense_closedBall x φCenter

private class CenterBallBounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (x : (n : ℕ) → Fin (2 ^ n) → X)
    (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X) : Prop where
  mem_ball : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1
  eval_le : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
    m ≤ n → φCenter n i (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0
  dist_le : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
    TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ →
      wstarDist d (φCenter n i) (φCenter m j) ≤ (1 / 2 : ℝ) ^ (m + 3)

private local instance instCompactSpaceSepCantorPointLocal
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ → X} [hd : DenseBallSeq d]
    {x : (n : ℕ) → Fin (2 ^ n) → X} {φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X}
    [hc : CenterBallBounds d x φCenter] :
    CompactSpace (SepCantorPoint d x φCenter) :=
  compactSpace_sepCantorPoint hd.norm_le_one hd.dense_closedBall x hc.mem_ball

private noncomputable def evalSepCantorOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) [hd : DenseBallSeq d]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    [hc : CenterBallBounds d x φCenter] :
    X →L[ℝ] C(SepCantorPoint d x φCenter, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        { toFun := fun u ↦ u.pt.val v
          continuous_toFun := by
            let e := homeoSepCantorWeak hd.norm_le_one hd.dense_closedBall x hc.mem_ball
            have heq : (fun u : SepCantorPoint d x φCenter ↦ u.pt.val v) =
                fun u ↦ (e.symm u).1 v := by
              ext u
              have h := e.apply_symm_apply u
              exact (congrArg (fun z : SepCantorPoint d x φCenter ↦ z.pt.val v) h).symm
            rw [heq]
            exact (WeakDual.eval_continuous v).comp
              (continuous_subtype_val.comp e.symm.continuous) }
      map_add' := fun v₁ v₂ ↦ by ext u; exact map_add u.pt.val v₁ v₂
      map_smul' := fun r v ↦ by ext u; exact map_smul u.pt.val r v }
    1
    fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro u
      have hu_norm : ‖u.pt.val‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using u.pt.mem_closedBall
      calc ‖u.pt.val v‖ ≤ ‖u.pt.val‖ * ‖v‖ := u.pt.val.le_opNorm v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg v)
        _ = ‖v‖ := one_mul _

private lemma norm_evalSepCantorOp_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) [DenseBallSeq d]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    [CenterBallBounds d x φCenter] :
    ‖evalSepCantorOp d x φCenter‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma norm_evalSepCantorOp_sub_indicator_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (d : ℕ → X) [hd : DenseBallSeq d]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X)
    [hc : CenterBallBounds d x φCenter] (n : ℕ) (i : Fin (2 ^ n)) :
    ‖evalSepCantorOp d x φCenter (x n i) -
      (sepCantorPartition hd.norm_le_one hd.dense_closedBall x hc.mem_ball hc.eval_le
        hc.dist_le).indicator n i‖ ≤ sepWeight n := by
  let P := sepCantorPartition hd.norm_le_one hd.dense_closedBall x hc.mem_ball hc.eval_le hc.dist_le
  rw [ContinuousMap.norm_le _ (sepWeight_pos n).le]
  intro u
  by_cases hu : u ∈ P.clopen n i
  · rw [ContinuousMap.sub_apply, P.indicator_apply_of_mem hu]
    have h1 := (sepW_subset_localWeakCone d x φCenter n i hu).2.1 i
    simpa [evalSepCantorOp] using h1
  · rw [ContinuousMap.sub_apply, P.indicator_apply_of_notMem hu, sub_zero]
    obtain ⟨j, hj⟩ := P.exists_mem n u
    have hji : j ≠ i := fun h ↦ hu (h ▸ hj)
    have h1 := (sepW_subset_localWeakCone d x φCenter n j hj).2.1 i
    simp only [hji.symm, ↓reduceIte, sub_zero] at h1
    simpa [evalSepCantorOp] using h1

private def parentIdxSep (m n : ℕ) (hmn : m ≤ n) (j : Fin (2 ^ n)) : Fin (2 ^ m) :=
  ⟨j.1 / 2 ^ (n - m), Nat.div_lt_of_lt_mul (by
    have hadd : (n - m) + m = n := Nat.sub_add_cancel hmn
    rw [← pow_add, hadd]; exact j.2)⟩

private lemma clopen_subset_parentIdxSep {K : Type*} [TopologicalSpace K]
    (P : DyadicClopenPartition K) {m n : ℕ} (hmn : m ≤ n) (j : Fin (2 ^ n)) :
    P.clopen n j ⊆ P.clopen m (parentIdxSep m n hmn j) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
  subst hd
  induction d with
  | zero =>
    intro u hu
    have hj_eq : parentIdxSep m (m + 0) hmn j = ⟨j.1, by simp⟩ := by
      ext; simp [parentIdxSep]
    rw [hj_eq]
    exact hu
  | succ d ih =>
    intro u hu
    let par : Fin (2 ^ (m + d)) :=
      ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩
    have hpow : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
      have h1 : m + (d + 1) = (m + d) + 1 := by omega
      rw [h1, pow_succ']
    have hpar_mem : u ∈ P.clopen (m + d) par := by
      rw [← P.split (m + d) par, mem_union]
      by_cases hmod : j.1 % 2 = 0
      · have hjeq : j = ⟨2 * par.1, by dsimp [par]; omega⟩ := by ext; dsimp [par]; omega
        exact Or.inl (hjeq ▸ hu)
      · have hjeq : j = ⟨2 * par.1 + 1, by dsimp [par]; omega⟩ := by ext; dsimp [par]; omega
        exact Or.inr (hjeq ▸ hu)
    have hpar_idx : parentIdxSep m (m + d) (Nat.le_add_right m d) par =
        parentIdxSep m (m + (d + 1)) hmn j := by
      ext
      dsimp [parentIdxSep, par]
      have h1 : m + d - m = d := by omega
      have h2 : m + (d + 1) - m = d + 1 := by omega
      rw [h1, h2, pow_succ', Nat.div_div_eq_div_mul]
    rw [← hpar_idx]
    exact ih (Nat.le_add_right m d) par hpar_mem

private lemma sum_indicator_lift_partition {K : Type*} [TopologicalSpace K]
    (P : DyadicClopenPartition K) {m n : ℕ} (hmn : m ≤ n) (t : Fin (2 ^ m) → ℝ) :
    (∑ i : Fin (2 ^ m), t i • P.indicator m i) =
      ∑ j : Fin (2 ^ n), t (parentIdxSep m n hmn j) • P.indicator n j := by
  ext u
  obtain ⟨j₀, hj₀⟩ := P.exists_mem n u
  have hi₀ : u ∈ P.clopen m (parentIdxSep m n hmn j₀) :=
    clopen_subset_parentIdxSep P hmn j₀ hj₀
  have hsum_apply : ∀ {l : ℕ} (c : Fin (2 ^ l) → ℝ) {k₀ : Fin (2 ^ l)},
      u ∈ P.clopen l k₀ → (∑ k : Fin (2 ^ l), c k • P.indicator l k) u = c k₀ := by
    intro l c k₀ hk₀
    rw [ContinuousMap.sum_apply, Finset.sum_eq_single k₀]
    · simp [P.indicator_apply_of_mem hk₀]
    · intro k _ hki
      have hnot : u ∉ P.clopen l k := Set.disjoint_left.mp (P.disjoint hki.symm) hk₀
      simp [P.indicator_apply_of_notMem hnot]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  rw [hsum_apply t hi₀, hsum_apply (fun j ↦ t (parentIdxSep m n hmn j)) hj₀]

/-- **Finite-dimensional lifting through $T : X \toL[\mathbb{R}] C(K, \mathbb{R})$
(`main.tex:436`)**: for every finite-dimensional normed space `W`, every `S : W →L[ℝ] C(K, ℝ)`,
and every `ε > 0`, there exists `S_hat : W →L[ℝ] X` such that `‖S_hat‖ ≤ c * (1 + ε) * ‖S‖`
and `‖S - T.comp S_hat‖ ≤ ε`. -/
private theorem claim1_separable_lift {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace K] [CompactSpace K] (P : DyadicClopenPartition K)
    (eK : C(K, ℝ) ≃ₗᵢ[ℝ] C(cantorSet, ℝ))
    (heK_ind : ∀ n i, eK (P.indicator n i) = cantorIndicator n i)
    (T : X →L[ℝ] C(K, ℝ)) (x : (n : ℕ) → Fin (2 ^ n) → X) {c : ℝ} (hc : 0 < c)
    (hx_approx : ∀ n i, ‖T (x n i) - P.indicator n i‖ ≤ sepWeight n)
    (hx_block : ∀ n (t : Fin (2 ^ n) → ℝ),
      ‖∑ i : Fin (2 ^ n), t i • x n i‖ ≤
        c * (1 + sepWeight n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : W →L[ℝ] C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S_hat : W →L[ℝ] X,
      ‖S_hat‖ ≤ c * (1 + ε) * ‖S‖ ∧ ‖S - T.comp S_hat‖ ≤ ε := by
  set N := Module.finrank ℝ W
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · have : Subsingleton W := Module.finrank_zero_iff.mp hN0
    have hS0 : S = 0 := by ext w; simp [Subsingleton.elim w 0]
    refine ⟨0, ?_, ?_⟩
    · rw [norm_zero]; exact mul_nonneg (mul_nonneg hc.le (by linarith)) (norm_nonneg S)
    · rw [hS0]; simp [hε.le]
  · rcases eq_or_ne ‖S‖ 0 with hS0 | hSne
    · have hS_eq : S = 0 := (norm_le_zero_iff (E := W →L[ℝ] C(K, ℝ))).mp hS0.le
      refine ⟨0, ?_, ?_⟩
      · rw [norm_zero, hS0, mul_zero]
      · rw [hS_eq]; simp [hε.le]
    · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hS_pos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hSne)
      obtain ⟨b, hb⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℝ) (E := W)
      let δ : ℝ := min ((ε / 2) * ‖S‖ / ((1 + ε / 2) * N)) (ε / (2 * N))
      have hδ : 0 < δ :=
        lt_min (div_pos (mul_pos (by linarith) hS_pos) (by positivity)) (div_pos hε (by positivity))
      have hδN_S : δ * N ≤ (ε / 2) * ‖S‖ / (1 + ε / 2) := by
        calc δ * N ≤ ((ε / 2) * ‖S‖ / ((1 + ε / 2) * N)) * N :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le
          _ = (ε / 2) * ‖S‖ / (1 + ε / 2) := by field_simp
      have hδN_ε : δ * N ≤ ε / 2 := by
        calc δ * N ≤ (ε / (2 * N)) * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le
          _ = ε / 2 := by field_simp
      choose n_k t_k ht_k using fun k : Fin N ↦
        exists_cantorIndicator_approx (eK (S (b k))) (by linarith : 0 < δ / 2)
      have htend_pow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 3) * (‖S‖ + δ / 2))
          Filter.atTop (nhds 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const ((1 / 2 : ℝ) ^ 3 * (‖S‖ + δ / 2))
        rw [zero_mul] at h1
        refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
        rw [← mul_assoc, ← pow_add]
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend_pow) (δ / 2) (by linarith)
      have htend_sep : Filter.Tendsto sepWeight Filter.atTop (nhds 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ) ^ 2)
          (by norm_num) (by norm_num)).mul_const ((1 / 2 : ℝ) ^ 3)
        rw [zero_mul] at h1
        refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
        dsimp [sepWeight]; rw [pow_add, pow_mul]
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_sep) (ε / 2) (by linarith)
      let n : ℕ := max (max N₀ N₁) (Finset.univ.sup n_k)
      have hn_le : ∀ k : Fin N, n_k k ≤ n := fun k ↦
        (Finset.le_sup (Finset.mem_univ k)).trans (le_max_right _ _)
      have hn_N₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans (le_max_left _ _)
      have hn_N₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans (le_max_left _ _)
      have heps_n : sepWeight n ≤ ε / 2 := by
        have h := hN₁ n hn_N₁
        rw [Real.dist_eq, sub_zero, abs_of_pos (sepWeight_pos n)] at h
        exact h.le
      have h2pow_eps : (2 : ℝ) ^ n * sepWeight n * (‖S‖ + δ / 2) ≤ δ / 2 := by
        rw [two_pow_mul_sepWeight n]
        have h := hN₀ n hn_N₀
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
        exact h.le
      let a_k : Fin N → Fin (2 ^ n) → ℝ := fun k i ↦ t_k k (parentIdxSep (n_k k) n (hn_le k) i)
      let f_k : Fin N → C(K, ℝ) := fun k ↦ ∑ i : Fin (2 ^ n), a_k k i • P.indicator n i
      have hf_close : ∀ k : Fin N, ‖S (b k) - f_k k‖ ≤ δ / 2 := fun k ↦ by
        have heK_fk : eK (f_k k) =
            ∑ i : Fin (2 ^ (n_k k)), t_k k i • cantorIndicator (n_k k) i := by
          have hlift : f_k k = ∑ i : Fin (2 ^ (n_k k)), t_k k i • P.indicator (n_k k) i :=
            (sum_indicator_lift_partition P (hn_le k) (t_k k)).symm
          rw [hlift, map_sum]
          simp only [map_smul, heK_ind]
        calc ‖S (b k) - f_k k‖ = ‖eK (S (b k) - f_k k)‖ := (eK.norm_map _).symm
          _ = ‖eK (S (b k)) - eK (f_k k)‖ := by rw [map_sub]
          _ = ‖eK (S (b k)) - ∑ i, t_k k i • cantorIndicator (n_k k) i‖ := by rw [heK_fk]
          _ ≤ δ / 2 := (ht_k k).le
      have ha_coord_bound : ∀ (k : Fin N) (i : Fin (2 ^ n)), |a_k k i| ≤ ‖S‖ + δ / 2 := by
        intro k i
        obtain ⟨u, hu⟩ := P.nonempty n i
        have hfk_u : f_k k u = a_k k i := by
          dsimp [f_k]
          rw [ContinuousMap.sum_apply, Finset.sum_eq_single i]
          · simp [P.indicator_apply_of_mem hu]
          · intro j _ hji
            have hnot : u ∉ P.clopen n j := Set.disjoint_left.mp (P.disjoint hji.symm) hu
            simp [P.indicator_apply_of_notMem hnot]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        have hbk_norm : ‖b k‖ = 1 := (Module.Basis.isAuerbach_iff.mp hb).1 k
        calc |a_k k i| = ‖f_k k u‖ := by rw [hfk_u, Real.norm_eq_abs]
          _ ≤ ‖f_k k‖ := (f_k k).norm_coe_le_norm u
          _ = ‖S (b k) - (S (b k) - f_k k)‖ := by ring_nf
          _ ≤ ‖S (b k)‖ + ‖S (b k) - f_k k‖ := norm_sub_le _ _
          _ ≤ ‖S‖ * ‖b k‖ + δ / 2 := add_le_add (S.le_opNorm _) (hf_close k)
          _ = ‖S‖ + δ / 2 := by rw [hbk_norm, mul_one]
      let S_hat_lin : W →ₗ[ℝ] X :=
        b.constr ℝ fun k : Fin N ↦ ∑ i : Fin (2 ^ n), a_k k i • x n i
      have hS_hat_apply : ∀ w : W,
          S_hat_lin w = ∑ i : Fin (2 ^ n), (∑ k : Fin N, b.repr w k * a_k k i) • x n i := by
        intro w
        conv_lhs => rw [← b.sum_repr w]
        rw [map_sum]
        have hterm : ∀ k : Fin N,
            S_hat_lin (b.repr w k • b k) =
              ∑ i : Fin (2 ^ n), (b.repr w k * a_k k i) • x n i := by
          intro k
          rw [map_smul, Module.Basis.constr_basis, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_smul]
      have hsup_bound : ∀ w : W,
          ((Finset.univ.sup fun i : Fin (2 ^ n) ↦ ‖∑ k : Fin N, b.repr w k * a_k k i‖₊ : ℝ≥0) :
            ℝ) ≤ (‖S‖ + δ * N) * ‖w‖ := by
        intro w
        suffices h : (Finset.univ.sup fun i : Fin (2 ^ n) ↦ ‖∑ k : Fin N, b.repr w k * a_k k i‖₊) ≤
            Real.toNNReal ((‖S‖ + δ * N) * ‖w‖) by
          calc ((Finset.univ.sup fun i : Fin (2 ^ n) ↦
                  ‖∑ k : Fin N, b.repr w k * a_k k i‖₊ : ℝ≥0) : ℝ)
              ≤ (Real.toNNReal ((‖S‖ + δ * N) * ‖w‖) : ℝ) := NNReal.coe_le_coe.mpr h
            _ = (‖S‖ + δ * N) * ‖w‖ := Real.coe_toNNReal _ (by positivity)
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
        obtain ⟨u, hu⟩ := P.nonempty n i
        have hcoeff_u : (∑ k : Fin N, b.repr w k * a_k k i) =
            (∑ k : Fin N, b.repr w k • f_k k) u := by
          rw [ContinuousMap.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ContinuousMap.smul_apply, smul_eq_mul]
          congr 1
          dsimp [f_k]
          rw [ContinuousMap.sum_apply, Finset.sum_eq_single i]
          · simp [P.indicator_apply_of_mem hu]
          · intro j _ hji
            have hnot : u ∉ P.clopen n j := Set.disjoint_left.mp (P.disjoint hji.symm) hu
            simp [P.indicator_apply_of_notMem hnot]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        have hSw : S w = ∑ k : Fin N, b.repr w k • S (b k) := by
          conv_lhs => rw [← b.sum_repr w]
          simp only [map_sum, map_smul]; rfl
        have hfk_eq : (∑ k : Fin N, b.repr w k • f_k k) =
            S w - ∑ k : Fin N, b.repr w k • (S (b k) - f_k k) := by
          rw [hSw, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_sub]
          abel
        rw [hcoeff_u]
        calc ‖(∑ k : Fin N, b.repr w k • f_k k) u‖
            ≤ ‖∑ k : Fin N, b.repr w k • f_k k‖ :=
              (∑ k : Fin N, b.repr w k • f_k k).norm_coe_le_norm u
          _ = ‖S w - ∑ k : Fin N, b.repr w k • (S (b k) - f_k k)‖ := by rw [hfk_eq]
          _ ≤ ‖S w‖ + ‖∑ k : Fin N, b.repr w k • (S (b k) - f_k k)‖ := norm_sub_le _ _
          _ ≤ ‖S‖ * ‖w‖ + ∑ k : Fin N, ‖b.repr w k • (S (b k) - f_k k)‖ :=
              add_le_add (S.le_opNorm w) (norm_sum_le _ _)
          _ = ‖S‖ * ‖w‖ + ∑ k : Fin N, ‖b.repr w k‖ * ‖S (b k) - f_k k‖ := by
              simp only [norm_smul]
          _ ≤ ‖S‖ * ‖w‖ + ∑ _k : Fin N, ‖w‖ * (δ / 2) := by
              gcongr with k
              · exact hb.norm_repr_le w k
              · exact hf_close k
          _ ≤ (‖S‖ + δ * N) * ‖w‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hhalf : (N : ℝ) * (‖w‖ * (δ / 2)) ≤ (δ * N) * ‖w‖ := by
                have hnonneg : 0 ≤ (N : ℝ) * ‖w‖ * δ := by positivity
                linarith [show (N : ℝ) * (‖w‖ * (δ / 2)) = ((N : ℝ) * ‖w‖ * δ) / 2 by ring,
                  show (δ * N) * ‖w‖ = (N : ℝ) * ‖w‖ * δ by ring]
              linarith [show (‖S‖ + δ * N) * ‖w‖ = ‖S‖ * ‖w‖ + (δ * N) * ‖w‖ by ring]
      let S_hat : W →L[ℝ] X :=
        S_hat_lin.mkContinuous (c * (1 + ε) * ‖S‖) fun w ↦ by
          rw [hS_hat_apply w]
          calc ‖∑ i : Fin (2 ^ n), (∑ k : Fin N, b.repr w k * a_k k i) • x n i‖
              ≤ c * (1 + sepWeight n) *
                  ((Finset.univ.sup fun i : Fin (2 ^ n) ↦
                    ‖∑ k : Fin N, b.repr w k * a_k k i‖₊ : ℝ≥0) : ℝ) := hx_block n _
            _ ≤ c * (1 + ε / 2) * ((‖S‖ + δ * N) * ‖w‖) := by
                refine mul_le_mul ?_ (hsup_bound w) (by positivity) (by positivity)
                gcongr
            _ ≤ c * (1 + ε / 2) * ((‖S‖ + (ε / 2) * ‖S‖ / (1 + ε / 2)) * ‖w‖) := by
                gcongr
            _ = c * (1 + ε) * ‖S‖ * ‖w‖ := by
                have hpos : (0 : ℝ) < 1 + ε / 2 := by linarith
                field_simp
                ring
      refine ⟨S_hat, LinearMap.mkContinuous_norm_le _ (by positivity) _, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun w ↦ ?_
      change ‖S w - T (S_hat_lin w)‖ ≤ ε * ‖w‖
      have hSw : S w = ∑ k : Fin N, b.repr w k • S (b k) := by
        conv_lhs => rw [← b.sum_repr w]
        simp only [map_sum, map_smul]; rfl
      have hTSw : T (S_hat_lin w) =
          ∑ k : Fin N, b.repr w k • T (∑ i : Fin (2 ^ n), a_k k i • x n i) := by
        conv_lhs => rw [← b.sum_repr w]
        simp only [map_sum, map_smul, S_hat_lin, Module.Basis.constr_basis]; rfl
      have hterm_close : ∀ k : Fin N,
          ‖S (b k) - T (∑ i : Fin (2 ^ n), a_k k i • x n i)‖ ≤ δ := fun k ↦ by
        have hfk_diff : f_k k - T (∑ i : Fin (2 ^ n), a_k k i • x n i) =
            ∑ i : Fin (2 ^ n), a_k k i • (P.indicator n i - T (x n i)) := by
          dsimp [f_k]
          rw [map_sum, ← Finset.sum_sub_distrib]
          simp only [map_smul, smul_sub]
        calc ‖S (b k) - T (∑ i : Fin (2 ^ n), a_k k i • x n i)‖
            ≤ ‖S (b k) - f_k k‖ + ‖f_k k - T (∑ i : Fin (2 ^ n), a_k k i • x n i)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ δ / 2 + ∑ i : Fin (2 ^ n), ‖a_k k i • (P.indicator n i - T (x n i))‖ := by
              rw [hfk_diff]
              exact add_le_add (hf_close k) (norm_sum_le _ _)
          _ ≤ δ / 2 + ∑ _i : Fin (2 ^ n), (‖S‖ + δ / 2) * sepWeight n := by
              gcongr with i
              rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
              exact mul_le_mul (ha_coord_bound k i) (hx_approx n i) (norm_nonneg _) (by positivity)
          _ ≤ δ / 2 + δ / 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              have hmul : (2 : ℝ) ^ n * ((‖S‖ + δ / 2) * sepWeight n) =
                  (2 : ℝ) ^ n * sepWeight n * (‖S‖ + δ / 2) := by ring
              rw [hmul]
              gcongr
          _ = δ := add_halves δ
      rw [hSw, hTSw, ← Finset.sum_sub_distrib]
      calc ‖∑ k : Fin N, (b.repr w k • S (b k) -
              b.repr w k • T (∑ i : Fin (2 ^ n), a_k k i • x n i))‖
          ≤ ∑ k : Fin N, ‖b.repr w k • (S (b k) -
              T (∑ i : Fin (2 ^ n), a_k k i • x n i))‖ := by
            simp only [← smul_sub]
            exact norm_sum_le _ _
        _ = ∑ k : Fin N, ‖b.repr w k‖ *
              ‖S (b k) - T (∑ i : Fin (2 ^ n), a_k k i • x n i)‖ := by
            simp only [norm_smul]
        _ ≤ ∑ _k : Fin N, ‖w‖ * δ :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul (hb.norm_repr_le w k) (hterm_close k) (norm_nonneg _) (norm_nonneg w)
        _ = (δ * N) * ‖w‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (ε / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hδN_ε (norm_nonneg w)
        _ ≤ ε * ‖w‖ := by nlinarith [norm_nonneg w]

private theorem exists_dual_rightInverse_separable {X K : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [TopologicalSpace K] [CompactSpace K] (P : DyadicClopenPartition K)
    (eK : C(K, ℝ) ≃ₗᵢ[ℝ] C(cantorSet, ℝ))
    (heK_ind : ∀ n i, eK (P.indicator n i) = cantorIndicator n i)
    (T : X →L[ℝ] C(K, ℝ)) (x : (n : ℕ) → Fin (2 ^ n) → X) {c : ℝ} (hc : 0 < c)
    (hx_approx : ∀ n i, ‖T (x n i) - P.indicator n i‖ ≤ sepWeight n)
    (hx_block : ∀ n (t : Fin (2 ^ n) → ℝ),
      ‖∑ i : Fin (2 ^ n), t i • x n i‖ ≤
        c * (1 + sepWeight n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : StrongDual ℝ X →L[ℝ] StrongDual ℝ C(K, ℝ),
      ‖S‖ ≤ c * (1 + ε) ^ 2 ∧
      S.comp (ContinuousLinearMap.precomp ℝ T) =
        ContinuousLinearMap.id ℝ (StrongDual ℝ C(K, ℝ)) := by
  let E_K : ℕ → C(K, ℝ) →L[ℝ] C(K, ℝ) := fun n ↦
    eK.symm.toLinearIsometry.toContinuousLinearMap.comp
      ((cantorApproxOp n).comp eK.toLinearIsometry.toContinuousLinearMap)
  have hEK_norm : ∀ n : ℕ, ‖E_K n‖ ≤ 1 := fun n ↦ by
    calc ‖E_K n‖ ≤ ‖eK.symm.toLinearIsometry.toContinuousLinearMap‖ *
          (‖cantorApproxOp n‖ * ‖eK.toLinearIsometry.toContinuousLinearMap‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * 1) :=
          mul_le_mul eK.symm.toLinearIsometry.norm_toContinuousLinearMap_le
            (mul_le_mul (norm_cantorApproxOp_le n) eK.toLinearIsometry.norm_toContinuousLinearMap_le
              (norm_nonneg _) zero_le_one)
            (by positivity) zero_le_one
      _ = 1 := by ring
  have hEK_fin : ∀ n : ℕ, FiniteDimensional ℝ (LinearMap.range (E_K n).toLinearMap) := fun n ↦ by
    have _ := finiteDimensional_range_cantorApproxOp n
    let phi : LinearMap.range (E_K n).toLinearMap →ₗ[ℝ]
        LinearMap.range (cantorApproxOp n).toLinearMap :=
      { toFun := fun y ↦ ⟨eK y.1, by
          rcases y with ⟨_, f, rfl⟩
          exact ⟨eK f, by
            change cantorApproxOp n (eK f) = eK (eK.symm (cantorApproxOp n (eK f)))
            rw [eK.apply_symm_apply]⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add eK _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eK _ _) }
    have hphi_inj : Function.Injective phi := fun y₁ y₂ h ↦
      Subtype.ext (eK.injective (congrArg Subtype.val h))
    exact (LinearEquiv.ofInjective phi hphi_inj).symm.finiteDimensional
  have hEK_tendsto : ∀ f : C(K, ℝ), Filter.Tendsto (fun n ↦ E_K n f) Filter.atTop (nhds f) := by
    intro f
    have h1 := (eK.symm.continuous.tendsto (eK f)).comp (tendsto_cantorApproxOp_apply (eK f))
    rw [eK.symm_apply_apply] at h1
    change Filter.Tendsto (fun n ↦ eK.symm (cantorApproxOp n (eK f))) Filter.atTop (nhds f)
    exact h1
  obtain ⟨A, hA_norm, hTA_tendsto⟩ :
      ∃ A : ℕ → C(K, ℝ) →L[ℝ] X,
        (∀ n : ℕ, ‖A n‖ ≤ c * (1 + ε)) ∧
        (∀ f : C(K, ℝ), Filter.Tendsto (fun n ↦ T (A n f)) Filter.atTop (nhds f)) := by
    have hstep : ∀ n : ℕ, ∃ A_n : C(K, ℝ) →L[ℝ] X,
        ‖A_n‖ ≤ c * (1 + ε) ∧
        ∀ f : C(K, ℝ), ‖T (A_n f) - f‖ ≤ (n + 1 : ℝ)⁻¹ * ‖f‖ + ‖E_K n f - f‖ := by
      intro n
      have _ := hEK_fin n
      let ε_n : ℝ := min ε ((n + 1 : ℝ)⁻¹)
      have hε_n : 0 < ε_n := lt_min hε (inv_pos.mpr (Nat.cast_add_one_pos n))
      let inc_n : LinearMap.range (E_K n).toLinearMap →L[ℝ] C(K, ℝ) :=
        (LinearMap.range (E_K n).toLinearMap).subtypeL
      obtain ⟨lift, hlift_norm, hlift_err⟩ :=
        claim1_separable_lift P eK heK_ind T x hc hx_approx hx_block inc_n hε_n
      let proj : C(K, ℝ) →L[ℝ] LinearMap.range (E_K n).toLinearMap :=
        (E_K n).codRestrict _ fun f ↦ LinearMap.mem_range.mpr ⟨f, rfl⟩
      have hproj_norm : ‖proj‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
        rw [one_mul]
        change ‖E_K n f‖ ≤ ‖f‖
        exact ((E_K n).le_opNorm f).trans
          (by simpa using mul_le_mul_of_nonneg_right (hEK_norm n) (norm_nonneg f))
      refine ⟨lift.comp proj, ?_, fun f ↦ ?_⟩
      · calc ‖lift.comp proj‖ ≤ ‖lift‖ * ‖proj‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (c * (1 + ε_n) * ‖inc_n‖) * 1 :=
              mul_le_mul hlift_norm hproj_norm (norm_nonneg _) (by positivity)
          _ ≤ c * (1 + ε) * 1 * 1 := by
              gcongr
              · exact min_le_left _ _
              · exact Submodule.norm_subtypeL_le _
          _ = c * (1 + ε) := by ring
      · let D : LinearMap.range (E_K n).toLinearMap →L[ℝ] C(K, ℝ) :=
          inc_n - T.comp lift
        have hsub : T ((lift.comp proj) f) - f = -(D (proj f)) + (E_K n f - f) := by
          have hproj : (inc_n (proj f) : C(K, ℝ)) = E_K n f := rfl
          rw [← hproj]
          simp only [D, ContinuousLinearMap.comp_apply, sub_apply]
          abel
        have h2 : ‖proj f‖ ≤ ‖f‖ :=
          (proj.le_opNorm f).trans
            (by simpa using mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg f))
        calc ‖T ((lift.comp proj) f) - f‖
            = ‖-(D (proj f)) + (E_K n f - f)‖ := by rw [hsub]
          _ ≤ ‖-(D (proj f))‖ + ‖E_K n f - f‖ := norm_add_le _ _
          _ = ‖D (proj f)‖ + ‖E_K n f - f‖ := by rw [norm_neg]
          _ ≤ ‖D‖ * ‖proj f‖ + ‖E_K n f - f‖ := add_le_add_left (D.le_opNorm (proj f)) _
          _ ≤ (n + 1 : ℝ)⁻¹ * ‖f‖ + ‖E_K n f - f‖ :=
              add_le_add_left (mul_le_mul (hlift_err.trans (min_le_right _ _)) h2
                (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_add_one_pos n).le)) _
    choose A hA_norm hA_err using hstep
    refine ⟨A, hA_norm, fun f ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hA_err n f) ?_
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * ‖f‖) Filter.atTop (nhds (0 * ‖f‖)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const ‖f‖
    have hEn : Filter.Tendsto (fun n : ℕ ↦ ‖E_K n f - f‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hEK_tendsto f)
    simpa using hinv.add hEn
  let KProd : Set (StrongDual ℝ X → C(K, ℝ) → ℝ) :=
    { Φ | ∀ (ψ : StrongDual ℝ X) (f : C(K, ℝ)),
      Φ ψ f ∈ Set.Icc (-(c * (1 + ε) * ‖ψ‖ * ‖f‖)) (c * (1 + ε) * ‖ψ‖ * ‖f‖) }
  have hKProd : IsCompact KProd :=
    isCompact_pi_infinite fun _ ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  let ΦSeq : ℕ → (StrongDual ℝ X → C(K, ℝ) → ℝ) :=
    fun n ψ f ↦ (ContinuousLinearMap.precomp ℝ (A n) ψ) f
  have hΦSeq_mem : ∀ n : ℕ, ΦSeq n ∈ KProd := by
    intro n ψ f
    have hb : ‖ΦSeq n ψ f‖ ≤ c * (1 + ε) * ‖ψ‖ * ‖f‖ := by
      simp only [ΦSeq, ContinuousLinearMap.precomp_apply]
      calc ‖ψ (A n f)‖ ≤ ‖ψ‖ * ‖A n f‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (‖A n‖ * ‖f‖) := mul_le_mul_of_nonneg_left ((A n).le_opNorm f) (norm_nonneg ψ)
        _ ≤ ‖ψ‖ * ((c * (1 + ε)) * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hA_norm n) (norm_nonneg f)) (norm_nonneg ψ)
        _ = c * (1 + ε) * ‖ψ‖ * ‖f‖ := by ring
    rw [Real.norm_eq_abs, abs_le] at hb
    exact hb
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_cl⟩ := hKProd.exists_mapClusterPt (f := Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hΦSeq_mem))
  have : Filter.NeBot (nhds Φ₀ ⊓ Filter.map ΦSeq Filter.atTop) := hΦ₀_cl
  let U : Ultrafilter (StrongDual ℝ X → C(K, ℝ) → ℝ) :=
    Ultrafilter.of (nhds Φ₀ ⊓ Filter.map ΦSeq Filter.atTop)
  have hU_nhds : (U : Filter _) ≤ nhds Φ₀ := (Ultrafilter.of_le _).trans inf_le_left
  have hU_map : (U : Filter _) ≤ Filter.map ΦSeq Filter.atTop :=
    (Ultrafilter.of_le _).trans inf_le_right
  have hev_tendsto : ∀ (ψ : StrongDual ℝ X) (f : C(K, ℝ)),
      Filter.Tendsto (fun Φ : StrongDual ℝ X → C(K, ℝ) → ℝ ↦ Φ ψ f)
        (U : Filter _) (nhds (Φ₀ ψ f)) := fun ψ f ↦
    ((continuous_apply f).comp (continuous_apply ψ)).continuousAt.tendsto.mono_left hU_nhds
  have hΦ₀_bound : ∀ (ψ : StrongDual ℝ X) (f : C(K, ℝ)),
      ‖Φ₀ ψ f‖ ≤ c * (1 + ε) * ‖ψ‖ * ‖f‖ := fun ψ f ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact hΦ₀_mem ψ f
  have hΦ₀_add_f : ∀ ψ f₁ f₂, Φ₀ ψ (f₁ + f₂) = Φ₀ ψ f₁ + Φ₀ ψ f₂ := fun ψ f₁ f₂ ↦ by
    have heq : (fun Φ : StrongDual ℝ X → C(K, ℝ) → ℝ ↦ Φ ψ (f₁ + f₂)) =ᶠ[U]
        fun Φ ↦ Φ ψ f₁ + Φ ψ f₂ :=
      hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ by simp [ΦSeq]))
    exact tendsto_nhds_unique (hev_tendsto ψ (f₁ + f₂))
      (((hev_tendsto ψ f₁).add (hev_tendsto ψ f₂)).congr' heq.symm)
  have hΦ₀_smul_f : ∀ ψ (r : ℝ) f, Φ₀ ψ (r • f) = r * Φ₀ ψ f := fun ψ r f ↦ by
    have heq : (fun Φ : StrongDual ℝ X → C(K, ℝ) → ℝ ↦ Φ ψ (r • f)) =ᶠ[U]
        fun Φ ↦ r * Φ ψ f :=
      hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ by simp [ΦSeq]))
    exact tendsto_nhds_unique (hev_tendsto ψ (r • f))
      (((hev_tendsto ψ f).const_mul r).congr' heq.symm)
  have hΦ₀_add_ψ : ∀ ψ₁ ψ₂ f, Φ₀ (ψ₁ + ψ₂) f = Φ₀ ψ₁ f + Φ₀ ψ₂ f := fun ψ₁ ψ₂ f ↦ by
    have heq : (fun Φ : StrongDual ℝ X → C(K, ℝ) → ℝ ↦ Φ (ψ₁ + ψ₂) f) =ᶠ[U]
        fun Φ ↦ Φ ψ₁ f + Φ ψ₂ f :=
      hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ by simp [ΦSeq]))
    exact tendsto_nhds_unique (hev_tendsto (ψ₁ + ψ₂) f)
      (((hev_tendsto ψ₁ f).add (hev_tendsto ψ₂ f)).congr' heq.symm)
  have hΦ₀_smul_ψ : ∀ (r : ℝ) ψ f, Φ₀ (r • ψ) f = r * Φ₀ ψ f := fun r ψ f ↦ by
    have heq : (fun Φ : StrongDual ℝ X → C(K, ℝ) → ℝ ↦ Φ (r • ψ) f) =ᶠ[U]
        fun Φ ↦ r * Φ ψ f :=
      hU_map (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ by simp [ΦSeq]))
    exact tendsto_nhds_unique (hev_tendsto (r • ψ) f)
      (((hev_tendsto ψ f).const_mul r).congr' heq.symm)
  let S_raw : StrongDual ℝ X → StrongDual ℝ C(K, ℝ) := fun ψ ↦
    LinearMap.mkContinuous
      { toFun := Φ₀ ψ
        map_add' := hΦ₀_add_f ψ
        map_smul' := fun r f ↦ by simpa [smul_eq_mul] using hΦ₀_smul_f ψ r f }
      (c * (1 + ε) * ‖ψ‖)
      (hΦ₀_bound ψ)
  let S : StrongDual ℝ X →L[ℝ] StrongDual ℝ C(K, ℝ) :=
    LinearMap.mkContinuous
      { toFun := S_raw
        map_add' := fun ψ₁ ψ₂ ↦ by ext f; exact hΦ₀_add_ψ ψ₁ ψ₂ f
        map_smul' := fun r ψ ↦ by ext f; exact hΦ₀_smul_ψ r ψ f }
      (c * (1 + ε))
      fun ψ ↦ LinearMap.mkContinuous_norm_le _ (by positivity) (hΦ₀_bound ψ)
  have hS_norm : ‖S‖ ≤ c * (1 + ε) ^ 2 := by
    calc ‖S‖ ≤ c * (1 + ε) := LinearMap.mkContinuous_norm_le _ (by positivity) _
      _ = (c * (1 + ε)) * 1 := (mul_one _).symm
      _ ≤ (c * (1 + ε)) * (1 + ε) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c * (1 + ε) ^ 2 := by ring
  refine ⟨S, hS_norm, ?_⟩
  ext μ f
  change Φ₀ (ContinuousLinearMap.precomp ℝ T μ) f = μ f
  have hlim_μ : Filter.Tendsto (fun n : ℕ ↦ μ (T (A n f))) Filter.atTop (nhds (μ f)) :=
    (μ.continuous.tendsto f).comp (hTA_tendsto f)
  have hlim_U : Filter.Tendsto
      (fun Φ : StrongDual ℝ X → C(K, ℝ) → ℝ ↦ Φ (ContinuousLinearMap.precomp ℝ T μ) f)
      (U : Filter _) (nhds (μ f)) := by
    rw [tendsto_def] at hlim_μ ⊢
    intro s hs
    exact hU_map (Filter.mem_map.mpr (hlim_μ s hs))
  exact tendsto_nhds_unique (hev_tendsto (ContinuousLinearMap.precomp ℝ T μ) f) hlim_U

private lemma nontrivial_L1UnitInterval : Nontrivial L1UnitInterval := by
  have hmem : MemLp ((unitInterval : Set ℝ).indicator (1 : ℝ → ℝ)) 1
      (volume.restrict unitInterval) := by
    rw [← unitIntervalMeasure_def]
    exact memLp_indicator_const' measurableSet_Icc (1 : ℝ)
  let f₁ : L1UnitInterval := hmem.toLp ((unitInterval : Set ℝ).indicator 1)
  have hnorm : ‖f₁‖ = 1 := by
    have hunit : (unitInterval : Set ℝ) = Icc 0 1 := rfl
    dsimp [f₁]
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp,
      eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
    have hfun : (fun t ↦ ‖((unitInterval : Set ℝ).indicator (1 : ℝ → ℝ)) t‖ₑ) =
        (unitInterval : Set ℝ).indicator 1 := by
      ext t; by_cases ht : t ∈ (unitInterval : Set ℝ) <;> simp [ht]
    rw [hfun, hunit, lintegral_indicator_one measurableSet_Icc,
      Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  refine ⟨⟨f₁, 0, fun h ↦ ?_⟩⟩
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

/-- **Step 5 (`main.tex`, lines 422–442)**: for every separable real normed space $X$,
$\theta_{C(\Delta)}(X) \le \beta_{L_1([0,1])}(X^*)$. -/
theorem step5_theta_CCantor_le_beta_L1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace.SeparableSpace X] :
    theta C(cantorSet, ℝ) X ≤ beta L1UnitInterval (StrongDual ℝ X) := by
  have : Nontrivial L1UnitInterval := nontrivial_L1UnitInterval
  refine le_sInf ?_
  rintro d ⟨A₀, B₀, hA₀B₀, rfl⟩
  have hprod_ge_one : 1 ≤ ‖A₀‖ * ‖B₀‖ := by
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ L1UnitInterval‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖A₀.comp B₀‖ := by rw [hA₀B₀]
      _ ≤ ‖A₀‖ * ‖B₀‖ := ContinuousLinearMap.opNorm_comp_le A₀ B₀
  have hB₀_pos : 0 < ‖B₀‖ := by
    by_contra h0
    have heq : ‖B₀‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg B₀)
    rw [heq, mul_zero] at hprod_ge_one
    linarith
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let c : ℝ := ‖A₀‖ * ‖B₀‖ + (δ : ℝ) / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let A : L1UnitInterval →L[ℝ] StrongDual ℝ X := (‖B₀‖⁻¹) • B₀
  let B : StrongDual ℝ X →L[ℝ] L1UnitInterval := ‖B₀‖ • A₀
  have hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval := by
    ext g
    have hg : A₀ (B₀ g) = g := DFunLike.congr_fun hA₀B₀ g
    simp only [A, B, ContinuousLinearMap.comp_apply, smul_apply,
      map_smul, smul_smul, ContinuousLinearMap.id_apply]
    rw [inv_mul_cancel₀ hB₀_pos.ne', one_smul, hg]
  have hA_norm : ‖A‖ = 1 := by
    dsimp [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB₀_pos),
      inv_mul_cancel₀ hB₀_pos.ne']
  have hB_norm : ‖B‖ < c := by
    have hBn : ‖B‖ = ‖B₀‖ * ‖A₀‖ := by
      dsimp [B]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB₀_pos]
    dsimp [c]
    linarith [show ‖B₀‖ * ‖A₀‖ = ‖A₀‖ * ‖B₀‖ by ring]
  obtain ⟨d, hd_norm, hd_dense⟩ := exists_dense_seq_closedBall X
  have : DenseBallSeq d := ⟨hd_norm, hd_dense⟩
  obtain ⟨f, hf_mem, x, _, hf_norm, _, heval, hdist, hblock⟩ :=
    haglerStegall_tree_separable A B hBA hA_norm hB_norm sepWeight_pos hd_norm
  let φCenter : (n : ℕ) → Fin (2 ^ n) → StrongDual ℝ X := fun n i ↦
    A ((hf_mem n i).toLp (f n i))
  have hφCenter : ∀ n i, φCenter n i ∈ closedBall (0 : StrongDual ℝ X) 1 := fun n i ↦ by
    simp only [φCenter, mem_closedBall, dist_zero_right]
    calc ‖A ((hf_mem n i).toLp (f n i))‖
        ≤ ‖A‖ * ‖(hf_mem n i).toLp (f n i)‖ := A.le_opNorm _
      _ = 1 * 1 := by rw [hA_norm, hf_norm n i]
      _ = 1 := one_mul 1
  have : CenterBallBounds d x φCenter := ⟨hφCenter, heval, hdist⟩
  let P := sepCantorPartition hd_norm hd_dense x hφCenter heval hdist
  have hdiam := sepCantorPartition_diam_le hd_norm hd_dense x hφCenter heval hdist
  let eK : C(SepCantorPoint d x φCenter, ℝ) ≃ₗᵢ[ℝ] C(cantorSet, ℝ) :=
    P.continuousMapEquivCantor hdiam
  let T : X →L[ℝ] C(SepCantorPoint d x φCenter, ℝ) := evalSepCantorOp d x φCenter
  have hT_norm : ‖T‖ ≤ 1 := norm_evalSepCantorOp_le d x φCenter
  have hx_approx : ∀ n i, ‖T (x n i) - P.indicator n i‖ ≤ sepWeight n :=
    norm_evalSepCantorOp_sub_indicator_le d x φCenter
  have hx_block : ∀ n (t : Fin (2 ^ n) → ℝ),
      ‖∑ i : Fin (2 ^ n), t i • x n i‖ ≤
        c * (1 + sepWeight n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) :=
    fun n t ↦ (hblock n t).2
  let ε : ℝ := min 1 ((δ : ℝ) / (6 * c))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
  obtain ⟨S, hS_norm, hST⟩ :=
    exists_dual_rightInverse_separable P eK (P.continuousMapEquivCantor_indicator hdiam)
      T x hc_pos hx_approx hx_block hε
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ (δ : ℝ) / (6 * c) := min_le_right _ _
  have hsq : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by
    have h1 : (1 + ε) ^ 2 = 1 + 2 * ε + ε ^ 2 := by ring
    rw [h1]; nlinarith [sq_nonneg ε]
  have hprod : ‖T‖ * ‖S‖ ≤ ‖A₀‖ * ‖B₀‖ + (δ : ℝ) := by
    calc ‖T‖ * ‖S‖ ≤ 1 * (c * (1 + ε) ^ 2) :=
          mul_le_mul hT_norm hS_norm (norm_nonneg _) zero_le_one
      _ = c * (1 + ε) ^ 2 := one_mul _
      _ ≤ c * (1 + 3 * ε) := mul_le_mul_of_nonneg_left hsq hc_pos.le
      _ = c + (3 * c) * ε := by ring
      _ ≤ c + (3 * c) * ((δ : ℝ) / (6 * c)) := by gcongr
      _ = ‖A₀‖ * ‖B₀‖ + (δ : ℝ) := by
          dsimp [c]
          field_simp
          ring
  have htheta_K : theta C(SepCantorPoint d x φCenter, ℝ) X ≤
      ENNReal.ofReal (‖A₀‖ * ‖B₀‖) + (δ : ℝ≥0∞) := by
    calc theta C(SepCantorPoint d x φCenter, ℝ) X
        ≤ ENNReal.ofReal (‖T‖ * ‖S‖) := theta_le_of_factor T S hST
      _ ≤ ENNReal.ofReal (‖A₀‖ * ‖B₀‖ + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hprod
      _ = ENNReal.ofReal (‖A₀‖ * ‖B₀‖) + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg δ),
            ENNReal.ofReal_coe_nnreal]
  rwa [theta_congr_left eK] at htheta_K

end StepFiveMain

end Papers.arxiv_2108_03057
