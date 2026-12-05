/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weibo Fu, Guanyang Wang, Jun Yan, "On the
   minimax spherical designs", arXiv:2102.04599, https://arxiv.org/abs/2102.04599, DOI:
   https://doi.org/10.1002/rsa.21087. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Minimax Spherical Designs: Core Definitions, Discrete Reformulation, and Orthogonal Case

Core definitions, symmetry invariances, discrete hypercube reformulation, orthogonal-regime
characterization, one-dimensional exact energy, collinear-pair lower bound, and three-dimensional
cube and triangular-pyramid configuration types for minimax spherical designs on the Euclidean unit
sphere.

## Main declarations

- `Papers.«arxiv-2102.04599».UnitSphere`, `Papers.«arxiv-2102.04599».directionalEnergy`,
  `Papers.«arxiv-2102.04599».maxEnergy`, `Papers.«arxiv-2102.04599».minimalEnergy`,
  `Papers.«arxiv-2102.04599».IsMinimaxSphericalDesign`: unit sphere $S^{p-1}$, directional $L^1$
  projection sum, worst-direction energy $E_{n,p}(u)$, minimal energy $\mathcal{E}_{n,p}$, and
  minimax spherical design predicate, with boundedness, compactness attainment, and continuity.
- `Papers.«arxiv-2102.04599».SignVec`, `Papers.«arxiv-2102.04599».signFlip`,
  `Papers.«arxiv-2102.04599».maxEnergy_signFlip`, `Papers.«arxiv-2102.04599».maxEnergy_comp_perm`,
  `Papers.«arxiv-2102.04599».maxEnergy_comp_linearIsometryEquiv`,
  `Papers.«arxiv-2102.04599».minimalEnergy_add_le`,
  `Papers.«arxiv-2102.04599».minimalEnergy_two_mul_le`:
  sign hypercube $\{-1, 1\}^n$, reflection/permutation/orthogonal invariances, and concatenation
  subadditivity.
- `Papers.«arxiv-2102.04599».signedSum`, `Papers.«arxiv-2102.04599».discreteEnergy`,
  `Papers.«arxiv-2102.04599».discreteEnergySq`,
  `Papers.«arxiv-2102.04599».maxEnergy_eq_discreteEnergy`,
  `Papers.«arxiv-2102.04599».maxEnergy_sq_eq_discreteEnergySq`,
  `Papers.«arxiv-2102.04599».minimalEnergy_eq_sInf_discreteEnergy`,
  `Papers.«arxiv-2102.04599».sum_signVec_norm_signedSum_sq`: discrete hypercube reformulation and
  Parseval identity $\sum_{\delta \in \{\pm 1\}^n} \|\sum_i \delta_i u_i\|^2 = n 2^n$.
- `Papers.«arxiv-2102.04599».sqrt_le_minimalEnergy`,
  `Papers.«arxiv-2102.04599».maxEnergy_eq_sqrt_iff_pairwise_ortho`,
  `Papers.«arxiv-2102.04599».minimalEnergy_eq_sqrt_iff_le`,
  `Papers.«arxiv-2102.04599».isMinimaxSphericalDesign_iff_pairwise_ortho_of_le`,
  `Papers.«arxiv-2102.04599».minimalEnergy_one_right`,
  `Papers.«arxiv-2102.04599».six_le_discreteEnergySq_of_collinear`: orthogonal-regime
  characterization, exact formula $\mathcal{E}_{n,1} = n$, and collinear-pair lower bound
  $l(v) \ge 6$ on $(S^2)^4$.
- `Papers.«arxiv-2102.04599».cubeGramMatrix`, `Papers.«arxiv-2102.04599».IsCubeType`,
  `Papers.«arxiv-2102.04599».standardCubeConfig`, `Papers.«arxiv-2102.04599».isCubeType_iff_gram`,
  `Papers.«arxiv-2102.04599».discreteEnergySq_of_isCubeType`,
  `Papers.«arxiv-2102.04599».maxEnergy_of_isCubeType`,
  `Papers.«arxiv-2102.04599».triangularPyramidGramMatrix`,
  `Papers.«arxiv-2102.04599».IsTriangularPyramidType`,
  `Papers.«arxiv-2102.04599».standardTriangularPyramidConfig`,
  `Papers.«arxiv-2102.04599».isTriangularPyramidType_iff_gram`,
  `Papers.«arxiv-2102.04599».discreteEnergySq_of_isTriangularPyramidType`,
  `Papers.«arxiv-2102.04599».maxEnergy_of_isTriangularPyramidType`: cube and triangular-pyramid
  types in $(S^2)^4$, Gram-matrix characterizations, and exact energies $4 / \sqrt{3}$ and
  $\sqrt{5}$.

## Source correspondence

References `journal_submission.tex` (`arXiv:2102.04599`):
- Section 1 (`\label{sec: intro}`, `\eqref{eqn: minimal energy}`–`\eqref{eqn: minimax design}`) and
  Section 3 (`\label{conj: average energy}` discussion, line 1121): `UnitSphere`,
  `directionalEnergy`, `maxEnergy`, `minimalEnergy`, `IsMinimaxSphericalDesign`, `SignVec`,
  `signFlip`, `maxEnergy_signFlip`, `maxEnergy_comp_perm`, `maxEnergy_comp_linearIsometryEquiv`,
  `minimalEnergy_add_le`, `minimalEnergy_two_mul_le`.
- Section 2, Lemma `\label{lem: discrete optimization}`,
  `\eqref{eqn:minimal energy, alternative form}`, and Proposition `\label{prop:case1}`:
  `signedSum`, `discreteEnergy`, `discreteEnergySq`, `discreteEnergy_sq_eq_discreteEnergySq`,
  `maxEnergy_eq_discreteEnergy`, `maxEnergy_sq_eq_discreteEnergySq`,
  `minimalEnergy_eq_sInf_discreteEnergy`, `sum_signVec_norm_signedSum_sq`,
  `sqrt_le_minimalEnergy`, `maxEnergy_eq_sqrt_iff_pairwise_ortho`, `minimalEnergy_eq_sqrt_iff_le`,
  `isMinimaxSphericalDesign_iff_pairwise_ortho_of_le`, `minimalEnergy_one_right`.
- Section 2.3, Definitions `\label{def: cube}` and `\label{def: triangular pryamid}`, Gram matrices
  (lines 837–843 and 901–907), and Proposition `\label{prop: case3}` collinear bound
  (lines 780–782): `six_le_discreteEnergySq_of_collinear`, `sInf_discreteEnergySq_eq_zero_one`,
  `cubeGramMatrix`, `IsCubeType`, `standardCubeConfig`, `isCubeType_iff_gram`,
  `discreteEnergySq_of_isCubeType`, `maxEnergy_of_isCubeType`, `triangularPyramidGramMatrix`,
  `IsTriangularPyramidType`, `standardTriangularPyramidConfig`, `isTriangularPyramidType_iff_gram`,
  `discreteEnergySq_of_isTriangularPyramidType`, `maxEnergy_of_isTriangularPyramidType`.

## Formalization notes

None.
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2102_04599

private lemma continuous_sum_univ {α ι E : Type*} [TopologicalSpace α] [Fintype ι]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {f : ι → α → E}
    (hf : ∀ i, Continuous (f i)) : Continuous fun a ↦ ∑ i, f i a := by
  classical
  exact Finset.univ.induction_on (by simp [continuous_const]) fun i s hi ih ↦ by
    simpa only [Finset.sum_insert hi, Pi.add_def] using (hf i).add ih

/-! ### Core Energy and Minimax Spherical Design Definitions -/

/-- The unit sphere $S^{p-1}$ in $\mathbb{R}^p$, modeled as
`Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1`. -/
abbrev UnitSphere (p : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1

/-- For `1 ≤ p`, `UnitSphere p` is nonempty. -/
theorem nonempty_unitSphere {p : ℕ} (hp : 1 ≤ p) : Nonempty (UnitSphere p) :=
  ⟨⟨EuclideanSpace.single ⟨0, hp⟩ 1, by simp⟩⟩

private lemma isEmpty_unitSphere_zero : IsEmpty (UnitSphere 0) :=
  ⟨fun x ↦ zero_ne_one (α := ℝ) <| by
    simpa [Subsingleton.elim x.1 0] using norm_eq_of_mem_sphere x⟩

/-- Directional $L^1$ projection sum $\sum_{i=1}^n |\langle u_i, v \rangle|$ of `u` along `v`. -/
def directionalEnergy {n p : ℕ} (u : Fin n → UnitSphere p) (v : UnitSphere p) : ℝ :=
  ∑ i : Fin n, |⟪(u i : EuclideanSpace ℝ (Fin p)), (v : EuclideanSpace ℝ (Fin p))⟫_ℝ|

/-- Explicit sum formula for `directionalEnergy`. -/
theorem directionalEnergy_def {n p : ℕ} (u : Fin n → UnitSphere p) (v : UnitSphere p) :
    directionalEnergy u v =
      ∑ i : Fin n, |⟪(u i : EuclideanSpace ℝ (Fin p)), (v : EuclideanSpace ℝ (Fin p))⟫_ℝ| :=
  (rfl)

private lemma continuous_uncurry_directionalEnergy {n p : ℕ} :
    Continuous (Function.uncurry (directionalEnergy (n := n) (p := p))) :=
  continuous_sum_univ fun i ↦ Continuous.abs <| Continuous.inner
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))
    (continuous_subtype_val.comp continuous_snd)

/-- Continuity of `directionalEnergy u` in the direction `v`. -/
theorem continuous_directionalEnergy {n p : ℕ} (u : Fin n → UnitSphere p) :
    Continuous (directionalEnergy u) :=
  continuous_uncurry_directionalEnergy.comp (continuous_const.prodMk continuous_id)

/-- Continuity of `directionalEnergy · v` in the configuration `u`. -/
theorem continuous_directionalEnergy_left {n p : ℕ} (v : UnitSphere p) :
    Continuous fun u : Fin n → UnitSphere p ↦ directionalEnergy u v :=
  continuous_uncurry_directionalEnergy.comp (continuous_id.prodMk continuous_const)

/-- `directionalEnergy u v` is nonnegative. -/
theorem directionalEnergy_nonneg {n p : ℕ} (u : Fin n → UnitSphere p) (v : UnitSphere p) :
    0 ≤ directionalEnergy u v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `directionalEnergy u v` is at most `n`. -/
theorem directionalEnergy_le_natCast {n p : ℕ} (u : Fin n → UnitSphere p) (v : UnitSphere p) :
    directionalEnergy u v ≤ n := by
  calc
    directionalEnergy u v ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
      (abs_real_inner_le_norm (u i).1 v.1).trans_eq <| by
        rw [norm_eq_of_mem_sphere (u i), norm_eq_of_mem_sphere v, mul_one]
    _ = n := by simp

@[simp, grind =]
theorem directionalEnergy_neg_right {n p : ℕ} (u : Fin n → UnitSphere p) (v : UnitSphere p) :
    directionalEnergy u (-v) = directionalEnergy u v := by
  simp [directionalEnergy]

/-- Worst-direction energy
$E_{n,p}(u) = \sup_{v \in S^{p-1}} \sum_{i=1}^n |\langle u_i, v \rangle|$. -/
def maxEnergy {n p : ℕ} (u : Fin n → UnitSphere p) : ℝ :=
  sSup (Set.range (directionalEnergy u))

/-- Explicit `sSup` formula for `maxEnergy`. -/
theorem maxEnergy_def {n p : ℕ} (u : Fin n → UnitSphere p) :
    maxEnergy u = sSup (Set.range (directionalEnergy u)) :=
  (rfl)

/-- The range of `directionalEnergy u` is bounded above. -/
theorem bddAbove_range_directionalEnergy {n p : ℕ} (u : Fin n → UnitSphere p) :
    BddAbove (Set.range (directionalEnergy u)) :=
  ⟨n, Set.forall_mem_range.mpr (directionalEnergy_le_natCast u)⟩

/-- Every directional energy is bounded above by `maxEnergy u`. -/
theorem directionalEnergy_le_maxEnergy {n p : ℕ} (u : Fin n → UnitSphere p) (v : UnitSphere p) :
    directionalEnergy u v ≤ maxEnergy u :=
  le_csSup (bddAbove_range_directionalEnergy u) (Set.mem_range_self v)

/-- For `1 ≤ p`, `maxEnergy u` is attained at some direction `v : UnitSphere p`. -/
theorem exists_directionalEnergy_eq_maxEnergy {n p : ℕ} (hp : 1 ≤ p)
    (u : Fin n → UnitSphere p) :
    ∃ v : UnitSphere p, directionalEnergy u v = maxEnergy u := by
  have := nonempty_unitSphere hp
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_directionalEnergy u).continuousOn
  exact ⟨v, le_antisymm (directionalEnergy_le_maxEnergy u v) <|
    csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun w ↦ hv (Set.mem_univ w))⟩

/-- For `1 ≤ p`, `maxEnergy u ≤ c` holds iff `directionalEnergy u v ≤ c` for all `v`. -/
theorem maxEnergy_le_iff {n p : ℕ} (hp : 1 ≤ p) {u : Fin n → UnitSphere p} {c : ℝ} :
    maxEnergy u ≤ c ↔ ∀ v : UnitSphere p, directionalEnergy u v ≤ c := by
  have := nonempty_unitSphere hp
  rw [maxEnergy_def, csSup_le_iff (bddAbove_range_directionalEnergy u) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- `maxEnergy u` is nonnegative. -/
theorem maxEnergy_nonneg {n p : ℕ} (u : Fin n → UnitSphere p) : 0 ≤ maxEnergy u :=
  Real.sSup_nonneg <| Set.forall_mem_range.mpr (directionalEnergy_nonneg u)

/-- `maxEnergy u` is bounded above by `n`. -/
theorem maxEnergy_le_natCast {n p : ℕ} (u : Fin n → UnitSphere p) : maxEnergy u ≤ n := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := isEmpty_unitSphere_zero
    rw [maxEnergy_def, Set.range_eq_empty, Real.sSup_empty]; exact Nat.cast_nonneg n
  · exact (maxEnergy_le_iff hp).mpr (directionalEnergy_le_natCast u)

private lemma maxEnergy_sub_le_sum_dist {n p : ℕ} (u w : Fin n → UnitSphere p) :
    maxEnergy u - maxEnergy w ≤ ∑ i : Fin n, dist (u i) (w i) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := isEmpty_unitSphere_zero
    simp only [maxEnergy_def, Set.range_eq_empty, Real.sSup_empty, sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · rw [sub_le_iff_le_add', maxEnergy_le_iff hp]
    intro v
    have hdiff : directionalEnergy u v - directionalEnergy w v ≤
        ∑ i : Fin n, dist (u i) (w i) := by
      rw [directionalEnergy_def, directionalEnergy_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        |⟪(u i).1, v.1⟫_ℝ| - |⟪(w i).1, v.1⟫_ℝ|
          ≤ |⟪(u i).1 - (w i).1, v.1⟫_ℝ| := by
            rw [inner_sub_left]; exact abs_sub_abs_le_abs_sub _ _
        _ ≤ ‖(u i).1 - (w i).1‖ * ‖v.1‖ := abs_real_inner_le_norm _ _
        _ = dist (u i) (w i) := by
            rw [norm_eq_of_mem_sphere v, mul_one, Subtype.dist_eq, dist_eq_norm]
    linarith [directionalEnergy_le_maxEnergy w v]

/-- `maxEnergy` is continuous on `Fin n → UnitSphere p`. -/
theorem continuous_maxEnergy {n p : ℕ} : Continuous (maxEnergy (n := n) (p := p)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  by_cases hn : n = 0
  · subst hn; exact ⟨1, zero_lt_one, fun w _ ↦ by simpa [Subsingleton.elim w u] using hε⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine ⟨ε / n, div_pos hε hn_pos, fun w hw ↦ ?_⟩
    have hsum : ∀ x y : Fin n → UnitSphere p, dist x y < ε / n →
        ∑ i : Fin n, dist (x i) (y i) < ε := fun x y hxy ↦
      (Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist x y i).trans_lt <| by
        simpa [mul_div_cancel₀ ε hn_pos.ne'] using mul_lt_mul_of_pos_left hxy hn_pos
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [maxEnergy_sub_le_sum_dist u w, hsum u w (by rwa [dist_comm])],
      by linarith [maxEnergy_sub_le_sum_dist w u, hsum w u hw]⟩

/-- Minimal worst-case spherical energy
$\mathcal{E}_{n,p} = \inf_{u \in (S^{p-1})^n} E_{n,p}(u)$. -/
def minimalEnergy (n p : ℕ) : ℝ :=
  sInf (Set.range (maxEnergy (n := n) (p := p)))

/-- Explicit `sInf` formula for `minimalEnergy`. -/
theorem minimalEnergy_def (n p : ℕ) :
    minimalEnergy n p = sInf (Set.range (maxEnergy (n := n) (p := p))) :=
  (rfl)

/-- The range of `maxEnergy` is bounded below by `0`. -/
theorem bddBelow_range_maxEnergy (n p : ℕ) :
    BddBelow (Set.range (maxEnergy (n := n) (p := p))) :=
  ⟨0, Set.forall_mem_range.mpr maxEnergy_nonneg⟩

/-- `minimalEnergy n p ≤ maxEnergy u` for every configuration `u`. -/
theorem minimalEnergy_le_maxEnergy {n p : ℕ} (u : Fin n → UnitSphere p) :
    minimalEnergy n p ≤ maxEnergy u :=
  csInf_le (bddBelow_range_maxEnergy n p) (Set.mem_range_self u)

/-- For `1 ≤ p`, `minimalEnergy n p` is attained on `Fin n → UnitSphere p`. -/
theorem exists_maxEnergy_eq_minimalEnergy {n p : ℕ} (hp : 1 ≤ p) :
    ∃ u : Fin n → UnitSphere p, maxEnergy u = minimalEnergy n p := by
  have := nonempty_unitSphere hp
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_maxEnergy (n := n) (p := p)).continuousOn
  exact ⟨u, le_antisymm
    (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun w ↦ hu (Set.mem_univ w)))
    (minimalEnergy_le_maxEnergy u)⟩

/-- For `1 ≤ p`, `c ≤ minimalEnergy n p` holds iff `c ≤ maxEnergy u` for all `u`. -/
theorem le_minimalEnergy_iff {n p : ℕ} (hp : 1 ≤ p) {c : ℝ} :
    c ≤ minimalEnergy n p ↔ ∀ u : Fin n → UnitSphere p, c ≤ maxEnergy u := by
  have := nonempty_unitSphere hp
  rw [minimalEnergy_def, le_csInf_iff (bddBelow_range_maxEnergy n p) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- `minimalEnergy n p` is nonnegative. -/
theorem minimalEnergy_nonneg (n p : ℕ) : 0 ≤ minimalEnergy n p :=
  Real.sInf_nonneg <| Set.forall_mem_range.mpr maxEnergy_nonneg

/-- `minimalEnergy n p` is at most `n`. -/
theorem minimalEnergy_le_natCast (n p : ℕ) : minimalEnergy n p ≤ n := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · by_cases hn : n = 0
    · subst hn; exact (minimalEnergy_le_maxEnergy Fin.elim0).trans (maxEnergy_le_natCast _)
    · have : IsEmpty (Fin n → UnitSphere 0) :=
        ⟨fun u ↦ isEmpty_unitSphere_zero.false (u ⟨0, Nat.pos_of_ne_zero hn⟩)⟩
      rw [minimalEnergy_def, Set.range_eq_empty, Real.sInf_empty]; exact Nat.cast_nonneg n
  · obtain ⟨v⟩ := nonempty_unitSphere hp
    exact (minimalEnergy_le_maxEnergy fun _ ↦ v).trans (maxEnergy_le_natCast _)

/-- Predicate that `u` minimizes `maxEnergy` on `(UnitSphere p)^n`. -/
def IsMinimaxSphericalDesign {n p : ℕ} (u : Fin n → UnitSphere p) : Prop :=
  maxEnergy u = minimalEnergy n p

/-- Explicit equation characterizing `IsMinimaxSphericalDesign`. -/
theorem isMinimaxSphericalDesign_def {n p : ℕ} (u : Fin n → UnitSphere p) :
    IsMinimaxSphericalDesign u ↔ maxEnergy u = minimalEnergy n p := by
  rfl

/-- `IsMinimaxSphericalDesign u` holds iff `maxEnergy u ≤ maxEnergy w` for all `w`. -/
theorem isMinimaxSphericalDesign_iff_forall_le {n p : ℕ} (u : Fin n → UnitSphere p) :
    IsMinimaxSphericalDesign u ↔ ∀ w : Fin n → UnitSphere p, maxEnergy u ≤ maxEnergy w := by
  rw [isMinimaxSphericalDesign_def]
  exact ⟨fun h w ↦ h ▸ minimalEnergy_le_maxEnergy w, fun h ↦
    le_antisymm (le_csInf ⟨maxEnergy u, u, rfl⟩ (Set.forall_mem_range.mpr h))
      (minimalEnergy_le_maxEnergy u)⟩

/-- For `1 ≤ p`, there exists a minimax spherical design in `Fin n → UnitSphere p`. -/
theorem exists_isMinimaxSphericalDesign {n p : ℕ} (hp : 1 ≤ p) :
    ∃ u : Fin n → UnitSphere p, IsMinimaxSphericalDesign u :=
  exists_maxEnergy_eq_minimalEnergy hp

/-! ### Symmetries, Invariances, and Concatenation Subadditivity -/

/-- The hypercube of sign vectors $\{-1, 1\}^n$. -/
abbrev SignVec (n : ℕ) : Type :=
  { δ : Fin n → ℝ // ∀ i, δ i = 1 ∨ δ i = -1 }

/-- Equivalence between `SignVec n` and `Fin n → Bool`. -/
def signVecEquivBool (n : ℕ) : SignVec n ≃ (Fin n → Bool) where
  toFun δ i :=
    let _ := Classical.propDecidable
    decide (δ.1 i = 1)
  invFun b := ⟨fun i ↦ if b i = true then 1 else -1, fun i ↦ by
    dsimp only; by_cases hb : b i = true <;> simp [hb]⟩
  left_inv δ := by ext i; rcases δ.2 i with h | h <;> norm_num [h]
  right_inv b := by ext i; rcases hb : b i <;> norm_num [hb]

/-- Finite type instance on `SignVec n`. -/
instance instFintypeSignVec (n : ℕ) : Fintype (SignVec n) :=
  Fintype.ofEquiv (Fin n → Bool) (signVecEquivBool n).symm

/-- Decidable equality on `SignVec n`. -/
instance instDecidableEqSignVec (n : ℕ) : DecidableEq (SignVec n) :=
  (signVecEquivBool n).decidableEq

/-- The all-ones vector inhabits `SignVec n`. -/
instance instInhabitedSignVec (n : ℕ) : Inhabited (SignVec n) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl⟩⟩

/-- Componentwise negation on `SignVec n`. -/
instance instNegSignVec (n : ℕ) : Neg (SignVec n) :=
  ⟨fun δ ↦ ⟨fun i ↦ -δ.1 i, fun i ↦
    (δ.2 i).elim (fun h ↦ Or.inr (by simp [h])) (fun h ↦ Or.inl (by simp [h]))⟩⟩

/-- Negation on `SignVec n` is involutive. -/
instance instInvolutiveNegSignVec (n : ℕ) : InvolutiveNeg (SignVec n) where
  neg_neg δ := Subtype.ext <| funext fun i ↦ neg_neg (δ.1 i)

@[simp, grind =]
theorem coe_neg_signVec {n : ℕ} (δ : SignVec n) (i : Fin n) : (-δ).1 i = -δ.1 i :=
  (rfl)

/-- `SignVec n` has cardinality $2^n$. -/
@[simp]
theorem card_signVec (n : ℕ) : Fintype.card (SignVec n) = 2 ^ n := by
  rw [Fintype.card_congr (signVecEquivBool n), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

@[simp, grind =]
theorem signVec_sq {n : ℕ} (δ : SignVec n) (i : Fin n) : δ.1 i ^ 2 = 1 := by
  rcases δ.2 i with h | h <;> norm_num [h]

@[simp, grind =]
theorem signVec_mul_self {n : ℕ} (δ : SignVec n) (i : Fin n) : δ.1 i * δ.1 i = 1 := by
  rcases δ.2 i with h | h <;> norm_num [h]

@[simp, grind =]
theorem abs_signVec {n : ℕ} (δ : SignVec n) (i : Fin n) : |δ.1 i| = 1 := by
  rcases δ.2 i with h | h <;> norm_num [h]

/-- Every coordinate of `δ : SignVec n` is nonzero. -/
theorem signVec_ne_zero {n : ℕ} (δ : SignVec n) (i : Fin n) : δ.1 i ≠ 0 := by
  rcases δ.2 i with h | h <;> norm_num [h]

/-- For `1 ≤ n`, no sign vector equals its negation. -/
theorem signVec_ne_neg_self {n : ℕ} (hn : 1 ≤ n) (δ : SignVec n) : δ ≠ -δ := fun h ↦
  signVec_ne_zero δ ⟨0, hn⟩ <| by
    have h0 : δ.1 ⟨0, hn⟩ = -δ.1 ⟨0, hn⟩ := congrFun (congrArg Subtype.val h) ⟨0, hn⟩
    linarith

/-- Elementwise sign reflection `(u_1, \dots, u_n) \mapsto (\delta_1 u_1, \dots, \delta_n u_n)`. -/
def signFlip {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p) : Fin n → UnitSphere p :=
  fun i ↦ ⟨δ.1 i • (u i).1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_signVec, one_mul,
      norm_eq_of_mem_sphere (u i)]⟩

/-- Explicit subtype formula for `signFlip`. -/
theorem signFlip_def {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p) (i : Fin n) :
    signFlip δ u i = ⟨δ.1 i • (u i).1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_signVec, one_mul,
        norm_eq_of_mem_sphere (u i)]⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_signFlip_apply {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p) (i : Fin n) :
    ((signFlip δ u i : UnitSphere p) : EuclideanSpace ℝ (Fin p)) =
      δ.1 i • (u i : EuclideanSpace ℝ (Fin p)) :=
  (rfl)

@[simp, grind =]
theorem signFlip_signFlip {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p) :
    signFlip δ (signFlip δ u) = u := by
  ext i : 1; exact Subtype.ext (by simp [smul_smul])

@[simp, grind =]
theorem directionalEnergy_signFlip {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p)
    (v : UnitSphere p) :
    directionalEnergy (signFlip δ u) v = directionalEnergy u v := by
  simp [directionalEnergy, inner_smul_left, abs_mul]

/-- `maxEnergy` is invariant under `signFlip`. -/
@[simp, grind =]
theorem maxEnergy_signFlip {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p) :
    maxEnergy (signFlip δ u) = maxEnergy u := by
  rw [maxEnergy_def, maxEnergy_def, funext (directionalEnergy_signFlip δ u)]

/-- `IsMinimaxSphericalDesign` is invariant under `signFlip`. -/
@[simp, grind =]
theorem isMinimaxSphericalDesign_signFlip_iff {n p : ℕ} (δ : SignVec n)
    (u : Fin n → UnitSphere p) :
    IsMinimaxSphericalDesign (signFlip δ u) ↔ IsMinimaxSphericalDesign u := by
  rw [isMinimaxSphericalDesign_def, isMinimaxSphericalDesign_def, maxEnergy_signFlip]

@[simp, grind =]
theorem directionalEnergy_comp_perm {n p : ℕ} (u : Fin n → UnitSphere p)
    (σ : Equiv.Perm (Fin n)) (v : UnitSphere p) :
    directionalEnergy (u ∘ σ) v = directionalEnergy u v :=
  Equiv.sum_comp σ fun i ↦ |⟪(u i).1, v.1⟫_ℝ|

/-- `maxEnergy` is invariant under index permutations. -/
@[simp, grind =]
theorem maxEnergy_comp_perm {n p : ℕ} (u : Fin n → UnitSphere p) (σ : Equiv.Perm (Fin n)) :
    maxEnergy (u ∘ σ) = maxEnergy u := by
  rw [maxEnergy_def, maxEnergy_def, funext (directionalEnergy_comp_perm u σ)]

/-- `IsMinimaxSphericalDesign` is invariant under index permutations. -/
@[simp, grind =]
theorem isMinimaxSphericalDesign_comp_perm_iff {n p : ℕ} (u : Fin n → UnitSphere p)
    (σ : Equiv.Perm (Fin n)) :
    IsMinimaxSphericalDesign (u ∘ σ) ↔ IsMinimaxSphericalDesign u := by
  rw [isMinimaxSphericalDesign_def, isMinimaxSphericalDesign_def, maxEnergy_comp_perm]

@[simp, grind =]
theorem directionalEnergy_comp_linearIsometryEquiv_apply {n p : ℕ}
    (U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (u : Fin n → UnitSphere p) (v : UnitSphere p) :
    directionalEnergy (U.unitSphereEquiv ∘ u) (U.unitSphereEquiv v) = directionalEnergy u v := by
  simp [directionalEnergy]

/-- `maxEnergy` is invariant under ambient linear isometry equivalences. -/
@[simp, grind =]
theorem maxEnergy_comp_linearIsometryEquiv {n p : ℕ}
    (U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (u : Fin n → UnitSphere p) :
    maxEnergy (U.unitSphereEquiv ∘ u) = maxEnergy u := by
  rw [maxEnergy_def, maxEnergy_def]
  congr 1; ext y; constructor
  · rintro ⟨w, rfl⟩
    refine ⟨U.symm.unitSphereEquiv w, ?_⟩
    rw [← directionalEnergy_comp_linearIsometryEquiv_apply U u (U.symm.unitSphereEquiv w)]
    exact congrArg (directionalEnergy _) (Subtype.ext (by simp))
  · rintro ⟨v, rfl⟩
    exact ⟨U.unitSphereEquiv v, directionalEnergy_comp_linearIsometryEquiv_apply U u v⟩

/-- `IsMinimaxSphericalDesign` is invariant under ambient linear isometry equivalences. -/
@[simp, grind =]
theorem isMinimaxSphericalDesign_comp_linearIsometryEquiv_iff {n p : ℕ}
    (U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (u : Fin n → UnitSphere p) :
    IsMinimaxSphericalDesign (U.unitSphereEquiv ∘ u) ↔ IsMinimaxSphericalDesign u := by
  rw [isMinimaxSphericalDesign_def, isMinimaxSphericalDesign_def,
    maxEnergy_comp_linearIsometryEquiv]

/-- Subadditivity of `minimalEnergy` in the point count: for `1 ≤ p`,
$\mathcal{E}_{m+n,p} \le \mathcal{E}_{m,p} + \mathcal{E}_{n,p}$. -/
theorem minimalEnergy_add_le {m n p : ℕ} (hp : 1 ≤ p) :
    minimalEnergy (m + n) p ≤ minimalEnergy m p + minimalEnergy n p := by
  obtain ⟨u, hu⟩ := exists_maxEnergy_eq_minimalEnergy (n := m) hp
  obtain ⟨w, hw⟩ := exists_maxEnergy_eq_minimalEnergy (n := n) hp
  refine (minimalEnergy_le_maxEnergy (Fin.append u w)).trans ?_
  rw [← hu, ← hw, maxEnergy_le_iff hp]
  intro v
  have happ : directionalEnergy (Fin.append u w) v =
      directionalEnergy u v + directionalEnergy w v := by
    simp [directionalEnergy, Fin.sum_univ_add]
  exact happ.le.trans
    (add_le_add (directionalEnergy_le_maxEnergy u v) (directionalEnergy_le_maxEnergy w v))

/-- For `1 ≤ p`, $\mathcal{E}_{2n,p} \le 2 \mathcal{E}_{n,p}$. -/
theorem minimalEnergy_two_mul_le {n p : ℕ} (hp : 1 ≤ p) :
    minimalEnergy (2 * n) p ≤ 2 * minimalEnergy n p := by
  simpa [two_mul] using minimalEnergy_add_le (m := n) (n := n) hp

/-! ### Discrete Hypercube Reformulation and Parseval Identity -/

/-- Signed vector sum $\sum_{i=1}^n \delta_i u_i \in \mathbb{R}^p$. -/
def signedSum {n p : ℕ} (u : Fin n → UnitSphere p) (δ : SignVec n) :
    EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin n, δ.1 i • (u i : EuclideanSpace ℝ (Fin p))

/-- Explicit sum formula for `signedSum`. -/
theorem signedSum_def {n p : ℕ} (u : Fin n → UnitSphere p) (δ : SignVec n) :
    signedSum u δ = ∑ i : Fin n, δ.1 i • (u i : EuclideanSpace ℝ (Fin p)) :=
  (rfl)

@[simp, grind =]
theorem signedSum_neg {n p : ℕ} (u : Fin n → UnitSphere p) (δ : SignVec n) :
    signedSum u (-δ) = -signedSum u δ := by
  simp [signedSum, neg_smul, Finset.sum_neg_distrib]

@[grind =]
theorem norm_signedSum_neg {n p : ℕ} (u : Fin n → UnitSphere p) (δ : SignVec n) :
    ‖signedSum u (-δ)‖ = ‖signedSum u δ‖ := by
  rw [signedSum_neg, norm_neg]

/-- Discrete hypercube energy $\max_{\delta \in \{-1,1\}^n} \|\sum_{i=1}^n \delta_i u_i\|$. -/
def discreteEnergy {n p : ℕ} (u : Fin n → UnitSphere p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun δ : SignVec n ↦ ‖signedSum u δ‖

/-- Explicit `Finset.sup'` formula for `discreteEnergy`. -/
theorem discreteEnergy_def {n p : ℕ} (u : Fin n → UnitSphere p) :
    discreteEnergy u =
      Finset.univ.sup' Finset.univ_nonempty fun δ : SignVec n ↦ ‖signedSum u δ‖ :=
  (rfl)

/-- Squared discrete hypercube energy
$l(u) = \max_{\delta \in \{-1,1\}^n} \|\sum_{i=1}^n \delta_i u_i\|^2$. -/
def discreteEnergySq {n p : ℕ} (u : Fin n → UnitSphere p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun δ : SignVec n ↦ ‖signedSum u δ‖ ^ 2

/-- Explicit `Finset.sup'` formula for `discreteEnergySq`. -/
theorem discreteEnergySq_def {n p : ℕ} (u : Fin n → UnitSphere p) :
    discreteEnergySq u =
      Finset.univ.sup' Finset.univ_nonempty fun δ : SignVec n ↦ ‖signedSum u δ‖ ^ 2 :=
  (rfl)

/-- Every signed-sum norm is bounded above by `discreteEnergy u`. -/
theorem norm_signedSum_le_discreteEnergy {n p : ℕ} (u : Fin n → UnitSphere p) (δ : SignVec n) :
    ‖signedSum u δ‖ ≤ discreteEnergy u :=
  Finset.le_sup' (f := fun ε : SignVec n ↦ ‖signedSum u ε‖) (Finset.mem_univ δ)

theorem discreteEnergy_le_iff {n p : ℕ} {u : Fin n → UnitSphere p} {c : ℝ} :
    discreteEnergy u ≤ c ↔ ∀ δ : SignVec n, ‖signedSum u δ‖ ≤ c := by
  rw [discreteEnergy_def, Finset.sup'_le_iff]
  exact ⟨fun h δ ↦ h δ (Finset.mem_univ δ), fun h δ _ ↦ h δ⟩

/-- Existence of a sign vector attaining `discreteEnergy u`. -/
theorem exists_norm_signedSum_eq_discreteEnergy {n p : ℕ} (u : Fin n → UnitSphere p) :
    ∃ δ : SignVec n, ‖signedSum u δ‖ = discreteEnergy u := by
  obtain ⟨δ, -, hδ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun ε : SignVec n ↦ ‖signedSum u ε‖
  exact ⟨δ, hδ.symm⟩

/-- `discreteEnergy u` is nonnegative. -/
theorem discreteEnergy_nonneg {n p : ℕ} (u : Fin n → UnitSphere p) : 0 ≤ discreteEnergy u :=
  (norm_nonneg _).trans (norm_signedSum_le_discreteEnergy u default)

/-- Every squared signed-sum norm is bounded above by `discreteEnergySq u`. -/
theorem norm_signedSum_sq_le_discreteEnergySq {n p : ℕ} (u : Fin n → UnitSphere p)
    (δ : SignVec n) :
    ‖signedSum u δ‖ ^ 2 ≤ discreteEnergySq u :=
  Finset.le_sup' (f := fun ε : SignVec n ↦ ‖signedSum u ε‖ ^ 2) (Finset.mem_univ δ)

theorem discreteEnergySq_le_iff {n p : ℕ} {u : Fin n → UnitSphere p} {c : ℝ} :
    discreteEnergySq u ≤ c ↔ ∀ δ : SignVec n, ‖signedSum u δ‖ ^ 2 ≤ c := by
  rw [discreteEnergySq_def, Finset.sup'_le_iff]
  exact ⟨fun h δ ↦ h δ (Finset.mem_univ δ), fun h δ _ ↦ h δ⟩

/-- Existence of a sign vector attaining `discreteEnergySq u`. -/
theorem exists_norm_signedSum_sq_eq_discreteEnergySq {n p : ℕ} (u : Fin n → UnitSphere p) :
    ∃ δ : SignVec n, ‖signedSum u δ‖ ^ 2 = discreteEnergySq u := by
  obtain ⟨δ, -, hδ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun ε : SignVec n ↦ ‖signedSum u ε‖ ^ 2
  exact ⟨δ, hδ.symm⟩

/-- `discreteEnergySq u` is nonnegative. -/
theorem discreteEnergySq_nonneg {n p : ℕ} (u : Fin n → UnitSphere p) : 0 ≤ discreteEnergySq u :=
  (sq_nonneg _).trans (norm_signedSum_sq_le_discreteEnergySq u default)

/-- Squaring `discreteEnergy u` yields `discreteEnergySq u`. -/
theorem discreteEnergy_sq_eq_discreteEnergySq {n p : ℕ} (u : Fin n → UnitSphere p) :
    discreteEnergy u ^ 2 = discreteEnergySq u := by
  obtain ⟨δ, hδ⟩ := exists_norm_signedSum_eq_discreteEnergy u
  exact le_antisymm (hδ ▸ norm_signedSum_sq_le_discreteEnergySq u δ) <|
    discreteEnergySq_le_iff.mpr fun ε ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_signedSum_le_discreteEnergy u ε) 2

@[simp, grind =]
theorem discreteEnergySq_signFlip {n p : ℕ} (δ : SignVec n) (u : Fin n → UnitSphere p) :
    discreteEnergySq (signFlip δ u) = discreteEnergySq u := by
  have hle : ∀ (ε : SignVec n) (w : Fin n → UnitSphere p),
      discreteEnergySq (signFlip ε w) ≤ discreteEnergySq w := fun ε w ↦
    discreteEnergySq_le_iff.mpr fun α ↦ by
      let β : SignVec n := ⟨fun i ↦ α.1 i * ε.1 i, fun i ↦ by
        rcases α.2 i with hα | hα <;> rcases ε.2 i with hε | hε <;> norm_num [hα, hε]⟩
      have hsum : signedSum (signFlip ε w) α = signedSum w β := by simp [signedSum, β, mul_smul]
      exact hsum ▸ norm_signedSum_sq_le_discreteEnergySq w β
  exact le_antisymm (hle δ u) (by simpa using hle δ (signFlip δ u))

@[simp, grind =]
theorem discreteEnergySq_comp_perm {n p : ℕ} (u : Fin n → UnitSphere p)
    (σ : Equiv.Perm (Fin n)) :
    discreteEnergySq (u ∘ σ) = discreteEnergySq u := by
  have hle : ∀ (w : Fin n → UnitSphere p) (τ : Equiv.Perm (Fin n)),
      discreteEnergySq (w ∘ τ) ≤ discreteEnergySq w := fun w τ ↦
    discreteEnergySq_le_iff.mpr fun α ↦ by
      let β : SignVec n := ⟨α.1 ∘ τ.symm, fun i ↦ α.2 (τ.symm i)⟩
      have hsum : signedSum (w ∘ τ) α = signedSum w β := by
        calc
          signedSum (w ∘ τ) α = ∑ i : Fin n, β.1 (τ i) • (w (τ i)).1 := by
            simp [signedSum_def, β]
          _ = signedSum w β := Equiv.sum_comp τ fun j ↦ β.1 j • (w j).1
      exact hsum ▸ norm_signedSum_sq_le_discreteEnergySq w β
  have hcomp : (u ∘ σ) ∘ σ.symm = u := by ext i; simp
  exact le_antisymm (hle u σ) (by simpa [hcomp] using hle (u ∘ σ) σ.symm)

@[simp, grind =]
theorem discreteEnergySq_comp_linearIsometryEquiv {n p : ℕ}
    (U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (u : Fin n → UnitSphere p) :
    discreteEnergySq (U.unitSphereEquiv ∘ u) = discreteEnergySq u := by
  simp only [discreteEnergySq_def]; congr 1; ext δ
  have hsum : signedSum (U.unitSphereEquiv ∘ u) δ = U (signedSum u δ) := by
    simp [signedSum, map_sum, map_smul]
  rw [hsum, LinearIsometryEquiv.norm_map]

/-- Discrete reformulation of worst-case spherical energy: for `1 ≤ p`,
`maxEnergy u = discreteEnergy u`. -/
theorem maxEnergy_eq_discreteEnergy {n p : ℕ} (hp : 1 ≤ p) (u : Fin n → UnitSphere p) :
    maxEnergy u = discreteEnergy u := by
  apply le_antisymm
  · rw [maxEnergy_le_iff hp]
    intro v
    classical
    let δ : SignVec n :=
      ⟨fun i ↦ if 0 ≤ ⟪(u i).1, v.1⟫_ℝ then 1 else -1,
        fun i ↦ by dsimp only; split_ifs <;> simp⟩
    have hdir : directionalEnergy u v = ⟪signedSum u δ, v.1⟫_ℝ := by
      rw [directionalEnergy_def, signedSum_def, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      dsimp only [δ]; split_ifs with h
      · simp [abs_of_nonneg h]
      · push Not at h; simp [abs_of_neg h]
    exact (hdir.trans_le (real_inner_le_norm _ _)).trans <| by
      simpa [norm_eq_of_mem_sphere v] using norm_signedSum_le_discreteEnergy u δ
  · rw [discreteEnergy_le_iff]
    intro δ
    set S := signedSum u δ
    by_cases hS : S = 0
    · obtain ⟨v⟩ := nonempty_unitSphere hp
      rw [hS, norm_zero]
      exact (directionalEnergy_nonneg u v).trans (directionalEnergy_le_maxEnergy u v)
    · have hnorm_ne : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hS
      let v : UnitSphere p := ⟨‖S‖⁻¹ • S, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg S),
          inv_mul_cancel₀ hnorm_ne]⟩
      calc
        ‖S‖ = ‖S‖⁻¹ * ‖S‖ ^ 2 := by field_simp
        _ = ⟪S, v.1⟫_ℝ := by rw [inner_smul_right, real_inner_self_eq_norm_sq]
        _ = ∑ i : Fin n, δ.1 i * ⟪(u i).1, v.1⟫_ℝ := by
            simp [S, signedSum, sum_inner, inner_smul_left]
        _ ≤ ∑ i : Fin n, |δ.1 i * ⟪(u i).1, v.1⟫_ℝ| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = directionalEnergy u v := by simp [directionalEnergy, abs_mul]
        _ ≤ maxEnergy u := directionalEnergy_le_maxEnergy u v

/-- Explicit `Finset.sup'` form of the discrete optimization identity for `maxEnergy u`. -/
theorem maxEnergy_eq_sup'_norm_sum {n p : ℕ} (hp : 1 ≤ p) (u : Fin n → UnitSphere p) :
    maxEnergy u = Finset.univ.sup' Finset.univ_nonempty
      fun δ : SignVec n ↦ ‖∑ i : Fin n, δ.1 i • (u i : EuclideanSpace ℝ (Fin p))‖ := by
  rw [maxEnergy_eq_discreteEnergy hp, discreteEnergy_def]; rfl

/-- For `1 ≤ p`, `maxEnergy u ^ 2 = discreteEnergySq u`. -/
theorem maxEnergy_sq_eq_discreteEnergySq {n p : ℕ} (hp : 1 ≤ p) (u : Fin n → UnitSphere p) :
    maxEnergy u ^ 2 = discreteEnergySq u := by
  rw [maxEnergy_eq_discreteEnergy hp, discreteEnergy_sq_eq_discreteEnergySq]

/-- For `1 ≤ p`, `minimalEnergy n p` equals the infimum of `discreteEnergy` on
`(UnitSphere p)^n`. -/
theorem minimalEnergy_eq_sInf_discreteEnergy {n p : ℕ} (hp : 1 ≤ p) :
    minimalEnergy n p = sInf (Set.range (discreteEnergy (n := n) (p := p))) := by
  rw [minimalEnergy_def, funext (maxEnergy_eq_discreteEnergy hp)]

/-- For `1 ≤ p`, `minimalEnergy n p` is attained by `discreteEnergy` on `(UnitSphere p)^n`. -/
theorem exists_discreteEnergy_eq_minimalEnergy {n p : ℕ} (hp : 1 ≤ p) :
    ∃ u : Fin n → UnitSphere p, discreteEnergy u = minimalEnergy n p := by
  obtain ⟨u, hu⟩ := exists_maxEnergy_eq_minimalEnergy (n := n) hp
  exact ⟨u, (maxEnergy_eq_discreteEnergy hp u).symm.trans hu⟩

/-- For `1 ≤ p`, the infimum of `discreteEnergySq` equals `minimalEnergy n p ^ 2`. -/
theorem sInf_range_discreteEnergySq_eq_minimalEnergy_sq {n p : ℕ} (hp : 1 ≤ p) :
    sInf (Set.range (discreteEnergySq (n := n) (p := p))) = minimalEnergy n p ^ 2 := by
  obtain ⟨u₀, hu₀⟩ := exists_maxEnergy_eq_minimalEnergy (n := n) hp
  refine le_antisymm
    (csInf_le ⟨0, Set.forall_mem_range.mpr discreteEnergySq_nonneg⟩
      ⟨u₀, (maxEnergy_sq_eq_discreteEnergySq hp u₀).symm.trans (by rw [hu₀])⟩)
    (le_csInf ⟨discreteEnergySq u₀, u₀, rfl⟩ <| Set.forall_mem_range.mpr fun w ↦ ?_)
  rw [← maxEnergy_sq_eq_discreteEnergySq hp w]
  exact pow_le_pow_left₀ (minimalEnergy_nonneg n p) (minimalEnergy_le_maxEnergy w) 2

/-- General hypercube norm-square Parseval identity for arbitrary vectors in $\mathbb{R}^p$:
$\sum_{\delta \in \{-1,1\}^n} \|\sum_{i=1}^n \delta_i w_i\|^2 = 2^n \sum_{i=1}^n \|w_i\|^2$. -/
theorem sum_signVec_norm_sum_sq {n p : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∑ δ : SignVec n, ‖∑ i : Fin n, δ.1 i • w i‖ ^ 2 =
      (2 : ℝ) ^ n * ∑ i : Fin n, ‖w i‖ ^ 2 := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]; norm_num
  | succ n ih =>
    let splitEquiv : (Bool × SignVec n) ≃ SignVec (n + 1) :=
      { toFun := fun ⟨b, δ⟩ ↦
          ⟨Fin.cons (if b = true then 1 else -1) δ.1,
            Fin.cases (by by_cases hb : b = true <;> simp [hb]) fun j ↦ δ.2 j⟩
        invFun := fun ε ↦
          (let _ := Classical.propDecidable; decide (ε.1 0 = 1),
            ⟨fun j ↦ ε.1 j.succ, fun j ↦ ε.2 j.succ⟩)
        left_inv := fun ⟨b, δ⟩ ↦ by
          ext i
          · rcases hb : b <;> norm_num [hb]
          · simp
        right_inv := fun ε ↦ by
          ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
          rcases ε.2 0 with h | h <;> norm_num [h] }
    rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type_right]
    have hpair : ∀ δ : SignVec n,
        (∑ b : Bool, ‖∑ i : Fin (n + 1), (splitEquiv (b, δ)).1 i • w i‖ ^ 2) =
          2 * ‖w 0‖ ^ 2 + 2 * ‖∑ j : Fin n, δ.1 j • w j.succ‖ ^ 2 := fun δ ↦ by
      set S := ∑ j : Fin n, δ.1 j • w j.succ
      rw [Fintype.sum_bool]
      have ht : (∑ i : Fin (n + 1), (splitEquiv (true, δ)).1 i • w i) = S + w 0 := by
        simp [splitEquiv, Fin.sum_univ_succ, S, add_comm]
      have hf : (∑ i : Fin (n + 1), (splitEquiv (false, δ)).1 i • w i) = S - w 0 := by
        simp [splitEquiv, Fin.sum_univ_succ, S, sub_eq_neg_add]
      rw [ht, hf, norm_add_sq_real, norm_sub_sq_real]; ring
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, ih (fun j ↦ w j.succ),
      Finset.sum_const, Finset.card_univ, card_signVec, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, Fin.sum_univ_succ]
    ring

/-- Hypercube Parseval identity for unit-sphere configurations:
$\sum_{\delta \in \{-1,1\}^n} \|\sum_{i=1}^n \delta_i u_i\|^2 = n 2^n$. -/
theorem sum_signVec_norm_signedSum_sq {n p : ℕ} (u : Fin n → UnitSphere p) :
    ∑ δ : SignVec n, ‖signedSum u δ‖ ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
  simp_rw [signedSum_def]
  rw [sum_signVec_norm_sum_sq]
  simp_rw [norm_eq_of_mem_sphere]
  simp [mul_comm]

/-! ### Orthogonal Case ($n \le p$), One-Dimensional Exact Formula, and Collinear Lower Bound -/

/-- For every `u : Fin n → UnitSphere p`, `n ≤ discreteEnergySq u`. -/
theorem natCast_le_discreteEnergySq {n p : ℕ} (u : Fin n → UnitSphere p) :
    (n : ℝ) ≤ discreteEnergySq u := by
  have hsum : (n : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * discreteEnergySq u :=
    (sum_signVec_norm_signedSum_sq u).symm.trans_le <|
      (Finset.sum_le_sum fun δ _ ↦ norm_signedSum_sq_le_discreteEnergySq u δ).trans_eq
        (by simp [card_signVec])
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith

/-- Universal $\sqrt{n}$ lower bound: for `1 ≤ p`, `Real.sqrt n ≤ minimalEnergy n p`. -/
theorem sqrt_le_minimalEnergy {n p : ℕ} (hp : 1 ≤ p) :
    Real.sqrt n ≤ minimalEnergy n p :=
  (le_minimalEnergy_iff hp).mpr fun u ↦
    Real.sqrt_le_iff.mpr ⟨maxEnergy_nonneg u,
      (maxEnergy_sq_eq_discreteEnergySq hp u).symm ▸ natCast_le_discreteEnergySq u⟩

/-- `discreteEnergySq u = n` holds iff the vectors `u i` are pairwise orthogonal. -/
theorem discreteEnergySq_eq_natCast_iff_pairwise_ortho {n p : ℕ}
    (u : Fin n → UnitSphere p) :
    discreteEnergySq u = n ↔
      Pairwise fun i j ↦
        ⟪(u i : EuclideanSpace ℝ (Fin p)), (u j : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0 := by
  constructor
  · intro hEq
    have hdiff_sum : ∑ δ : SignVec n, ((n : ℝ) - ‖signedSum u δ‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, sum_signVec_norm_signedSum_sq]
      simp [card_signVec]; ring
    have hall : ∀ δ : SignVec n, ‖signedSum u δ‖ ^ 2 = n := fun δ ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ε _ ↦ sub_nonneg.mpr
        (hEq ▸ norm_signedSum_sq_le_discreteEnergySq u ε)).mp hdiff_sum δ (Finset.mem_univ δ)
      linarith
    intro i j hij
    classical
    let s : Finset (Fin n) := (Finset.univ.erase i).erase j
    set W : EuclideanSpace ℝ (Fin p) := ∑ k ∈ s, (u k).1
    have hval : ∀ (a b : ℝ), (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        ‖(a • (u i).1 + b • (u j).1) + W‖ ^ 2 = n := fun a b ha hb ↦ by
      let δ : SignVec n := ⟨fun k ↦ if k = i then a else if k = j then b else 1, fun k ↦ by
        dsimp only; split_ifs; exacts [ha, hb, Or.inl rfl]⟩
      have hsplit : signedSum u δ = (a • (u i).1 + b • (u j).1) + W := by
        rw [signedSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ s, δ.1 k • (u k).1 = W :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [δ, (Finset.mem_erase.mp hk).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
        rw [hrest]; simp [δ, hij.symm, add_assoc]
      exact hsplit ▸ hall δ
    have hpp := hval 1 1 (Or.inl rfl) (Or.inl rfl)
    have hmm := hval (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    have hpm := hval 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have hmp := hval (-1) 1 (Or.inr rfl) (Or.inl rfl)
    simp only [one_smul, neg_one_smul] at hpp hmm hpm hmp
    rw [show -(u i).1 + -(u j).1 = -((u i).1 + (u j).1) by abel] at hmm
    rw [← sub_eq_add_neg] at hpm
    rw [show -(u i).1 + (u j).1 = -((u i).1 - (u j).1) by abel] at hmp
    rw [norm_add_sq_real] at hpp hmm hpm hmp
    rw [norm_neg, inner_neg_left] at hmm hmp
    have hab : ‖(u i).1 + (u j).1‖ ^ 2 = ‖(u i).1 - (u j).1‖ ^ 2 := by linarith
    rw [norm_add_sq_real, norm_sub_sq_real] at hab
    linarith
  · intro hortho
    refine le_antisymm (discreteEnergySq_le_iff.mpr fun δ ↦ ?_) (natCast_le_discreteEnergySq u)
    rw [signedSum_def, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hdiag : ∀ i : Fin n, (∑ j : Fin n, δ.1 i * (δ.1 j * ⟪(u i).1, (u j).1⟫_ℝ)) = 1 :=
      fun i ↦ by
        classical
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (u i), one_pow, mul_one,
            signVec_mul_self]
        · exact fun j _ hji ↦ by rw [hortho hji.symm, mul_zero, mul_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    simp [hdiag]

/-- For `1 ≤ p`, `maxEnergy u = Real.sqrt n` holds iff the vectors `u i` are pairwise orthogonal. -/
theorem maxEnergy_eq_sqrt_iff_pairwise_ortho {n p : ℕ} (hp : 1 ≤ p)
    (u : Fin n → UnitSphere p) :
    maxEnergy u = Real.sqrt n ↔
      Pairwise fun i j ↦
        ⟪(u i : EuclideanSpace ℝ (Fin p)), (u j : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0 := by
  rw [← sq_eq_sq₀ (maxEnergy_nonneg u) (Real.sqrt_nonneg n),
    maxEnergy_sq_eq_discreteEnergySq hp, Real.sq_sqrt (Nat.cast_nonneg n),
    discreteEnergySq_eq_natCast_iff_pairwise_ortho]

/-- Orthogonal-regime characterization: for `1 ≤ p`, $\mathcal{E}_{n,p} = \sqrt{n} \iff n \le p$. -/
theorem minimalEnergy_eq_sqrt_iff_le {n p : ℕ} (hp : 1 ≤ p) :
    minimalEnergy n p = Real.sqrt n ↔ n ≤ p := by
  constructor
  · intro hEq
    obtain ⟨u, hu⟩ := exists_maxEnergy_eq_minimalEnergy (n := n) hp
    have hortho := (maxEnergy_eq_sqrt_iff_pairwise_ortho hp u).mp (hu.trans hEq)
    have hon : Orthonormal ℝ (fun i : Fin n ↦ (u i).1) :=
      orthonormal_iff_ite.mpr fun i j ↦ by
        split_ifs with hij
        · subst hij; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (u i), one_pow]
        · exact hortho hij
    simpa [finrank_euclideanSpace_fin] using hon.linearIndependent.fintype_card_le_finrank
  · intro hnp
    let u : Fin n → UnitSphere p := fun i ↦
      ⟨EuclideanSpace.single ⟨i.1, lt_of_lt_of_le i.2 hnp⟩ 1, by simp⟩
    have hortho : Pairwise fun i j ↦ ⟪(u i).1, (u j).1⟫_ℝ = 0 := fun i j hij ↦ by
      have hne : (⟨i.1, lt_of_lt_of_le i.2 hnp⟩ : Fin p) ≠ ⟨j.1, lt_of_lt_of_le j.2 hnp⟩ :=
        fun h ↦ hij (Fin.ext (Fin.mk.inj h))
      simp [u, EuclideanSpace.inner_single_right, hne.symm]
    exact le_antisymm
      ((minimalEnergy_le_maxEnergy u).trans
        ((maxEnergy_eq_sqrt_iff_pairwise_ortho hp u).mpr hortho).le)
      (sqrt_le_minimalEnergy hp)

/-- For `1 ≤ p` and `n ≤ p`, `IsMinimaxSphericalDesign u` holds iff `u` is pairwise orthogonal. -/
theorem isMinimaxSphericalDesign_iff_pairwise_ortho_of_le {n p : ℕ} (hp : 1 ≤ p) (hnp : n ≤ p)
    (u : Fin n → UnitSphere p) :
    IsMinimaxSphericalDesign u ↔
      Pairwise fun i j ↦
        ⟪(u i : EuclideanSpace ℝ (Fin p)), (u j : EuclideanSpace ℝ (Fin p))⟫_ℝ = 0 := by
  rw [isMinimaxSphericalDesign_def, (minimalEnergy_eq_sqrt_iff_le hp).mpr hnp,
    maxEnergy_eq_sqrt_iff_pairwise_ortho hp]

/-- In dimension `p = 1`, every configuration `u : Fin n → UnitSphere 1` has `maxEnergy u = n`. -/
@[simp, grind =]
theorem maxEnergy_one_right {n : ℕ} (u : Fin n → UnitSphere 1) : maxEnergy u = n := by
  refine le_antisymm (maxEnergy_le_natCast u) ?_
  let e₀ : UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcoord : ∀ i : Fin n, |(u i).1 0| = 1 := fun i ↦ by
    have hnorm : ‖(u i).1‖ ^ 2 = 1 ^ 2 := by rw [norm_eq_of_mem_sphere (u i)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs] at hnorm
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hnorm
  exact (directionalEnergy_le_maxEnergy u e₀).trans' <| by
    simp [directionalEnergy, e₀, EuclideanSpace.inner_single_right, hcoord]

/-- In dimension `p = 1`, $\mathcal{E}_{n,1} = n$ for all `n : ℕ`. -/
@[simp, grind =]
theorem minimalEnergy_one_right (n : ℕ) : minimalEnergy n 1 = n := by
  let e₀ : UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact le_antisymm (by simpa using minimalEnergy_le_maxEnergy fun _ : Fin n ↦ e₀)
    ((le_minimalEnergy_iff (le_refl 1)).mpr fun _ ↦ by simp)

/-- For `v : Fin 4 → UnitSphere 3` with `v 0 = v 1`, `6 ≤ discreteEnergySq v`. -/
theorem six_le_discreteEnergySq_of_eq_zero_one {v : Fin 4 → UnitSphere 3} (h : v 0 = v 1) :
    6 ≤ discreteEnergySq v := by
  let w : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • (v 0).1, (v 2).1, (v 3).1]
  let liftSign (ε : SignVec 3) : SignVec 4 :=
    ⟨![ε.1 0, ε.1 0, ε.1 1, ε.1 2], fun i ↦ by
      fin_cases i; exacts [ε.2 0, ε.2 0, ε.2 1, ε.2 2]⟩
  have hsum_eq : ∀ ε : SignVec 3, signedSum v (liftSign ε) = ∑ k : Fin 3, ε.1 k • w k := fun ε ↦ by
    rw [signedSum_def, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [liftSign, w, ← h, two_smul, smul_add, add_assoc]
  have hparseval : ∑ ε : SignVec 3, ‖signedSum v (liftSign ε)‖ ^ 2 = 48 := by
    simp_rw [hsum_eq]; rw [sum_signVec_norm_sum_sq, Fin.sum_univ_three]
    simp only [w, norm_smul, norm_eq_of_mem_sphere, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hbound : (48 : ℝ) ≤ 8 * discreteEnergySq v :=
    hparseval.symm.trans_le <|
      (Finset.sum_le_sum fun ε _ ↦ norm_signedSum_sq_le_discreteEnergySq v (liftSign ε)).trans_eq
        (by simp [card_signVec])
  linarith

/-- Collinear-pair lower bound on $(S^2)^4$: if two distinct vectors in `v` are equal or antipodal,
then `6 ≤ discreteEnergySq v`. -/
theorem six_le_discreteEnergySq_of_collinear {v : Fin 4 → UnitSphere 3}
    (h : ∃ i j : Fin 4, i ≠ j ∧
      ((v i : EuclideanSpace ℝ (Fin 3)) = v j ∨
        (v i : EuclideanSpace ℝ (Fin 3)) = -(v j : EuclideanSpace ℝ (Fin 3)))) :
    6 ≤ discreteEnergySq v := by
  obtain ⟨i, j, hij, hcol⟩ := h
  obtain ⟨δ₀, hδ₀⟩ : ∃ δ₀ : SignVec 4, signFlip δ₀ v i = signFlip δ₀ v j := by
    rcases hcol with heq | hneg
    · exact ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl⟩, Subtype.ext (by simpa using heq)⟩
    · refine ⟨⟨fun k ↦ if k = j then -1 else 1, fun k ↦ by dsimp only; split_ifs <;> simp⟩, ?_⟩
      exact Subtype.ext (by simp [hij, hneg])
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hj' : σ₁.symm j ≠ 0 := fun h0 ↦
    hij.symm (by simpa [σ₁] using (Equiv.apply_symm_apply σ₁ j).symm.trans (congrArg σ₁ h0))
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 (σ₁.symm j)).trans σ₁
  have hσ0 : σ 0 = i := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hj'.symm,
      Equiv.swap_apply_left]
  have hσ1 : σ 1 = j := by simp [σ, σ₁]
  have heq01 : (signFlip δ₀ v ∘ σ) 0 = (signFlip δ₀ v ∘ σ) 1 := by
    simpa [Function.comp_apply, hσ0, hσ1] using hδ₀
  simpa [discreteEnergySq_comp_perm, discreteEnergySq_signFlip] using
    six_le_discreteEnergySq_of_eq_zero_one heq01

/-- When `v 0 = v 1` and `v 0, v 2, v 3` are mutually orthogonal, `discreteEnergySq v = 6`. -/
theorem discreteEnergySq_eq_six_of_eq_zero_one_of_ortho {v : Fin 4 → UnitSphere 3}
    (h01 : v 0 = v 1)
    (h02 : ⟪(v 0 : EuclideanSpace ℝ (Fin 3)), (v 2 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (h03 : ⟪(v 0 : EuclideanSpace ℝ (Fin 3)), (v 3 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0)
    (h23 : ⟪(v 2 : EuclideanSpace ℝ (Fin 3)), (v 3 : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0) :
    discreteEnergySq v = 6 := by
  refine le_antisymm (discreteEnergySq_le_iff.mpr fun δ ↦ ?_)
    (six_le_discreteEnergySq_of_eq_zero_one h01)
  have hsum : signedSum v δ =
      (δ.1 0 + δ.1 1) • (v 0).1 + δ.1 2 • (v 2).1 + δ.1 3 • (v 3).1 := by
    rw [signedSum_def, Fin.sum_univ_four, ← h01, add_smul]
  have h20 : ⟪(v 2).1, (v 0).1⟫_ℝ = 0 := by rwa [real_inner_comm]
  have h30 : ⟪(v 3).1, (v 0).1⟫_ℝ = 0 := by rwa [real_inner_comm]
  have h32 : ⟪(v 3).1, (v 2).1⟫_ℝ = 0 := by rwa [real_inner_comm]
  rw [hsum, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h02, h03, h23, h20, h30, h32, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow]
  nlinarith [signVec_sq δ 0, signVec_sq δ 1, signVec_sq δ 2, signVec_sq δ 3,
    sq_nonneg (δ.1 0 - δ.1 1)]

/-- Standard collinear-orthogonal witness `(e_0, e_0, e_1, e_2)` on `UnitSphere 3`. -/
def collinearOrthoConfig : Fin 4 → UnitSphere 3 :=
  ![⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩,
    ⟨EuclideanSpace.single 1 1, by simp⟩, ⟨EuclideanSpace.single 2 1, by simp⟩]

/-- Minimum of `discreteEnergySq` on `{v : Fin 4 → UnitSphere 3 | v 0 = v 1}` equals `6`. -/
theorem sInf_discreteEnergySq_eq_zero_one :
    sInf { y : ℝ | ∃ v : Fin 4 → UnitSphere 3, v 0 = v 1 ∧ y = discreteEnergySq v } = 6 := by
  have hmem : (6 : ℝ) ∈
      { y : ℝ | ∃ v : Fin 4 → UnitSphere 3, v 0 = v 1 ∧ y = discreteEnergySq v } :=
    ⟨collinearOrthoConfig, rfl,
      (discreteEnergySq_eq_six_of_eq_zero_one_of_ortho rfl
        (by simp [collinearOrthoConfig, EuclideanSpace.inner_single_right])
        (by simp [collinearOrthoConfig, EuclideanSpace.inner_single_right])
        (by simp [collinearOrthoConfig, EuclideanSpace.inner_single_right])).symm⟩
  refine le_antisymm (csInf_le ⟨6, ?_⟩ hmem) (le_csInf ⟨6, hmem⟩ ?_)
  · rintro y ⟨v, hv, rfl⟩; exact six_le_discreteEnergySq_of_eq_zero_one hv
  · rintro y ⟨v, hv, rfl⟩; exact six_le_discreteEnergySq_of_eq_zero_one hv

/-! ### Cube Type and Triangular Pyramid Type Configurations in $(S^2)^4$ -/

/-- Canonical Gram matrix of a cube-type configuration in $(S^2)^4$. -/
def cubeGramMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1 / 3, 1 / 3, -1 / 3], ![1 / 3, 1, -1 / 3, 1 / 3],
    ![1 / 3, -1 / 3, 1, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3, 1]]

/-- Explicit `Matrix.of` formula for `cubeGramMatrix`. -/
theorem cubeGramMatrix_def :
    cubeGramMatrix = Matrix.of ![![1, 1 / 3, 1 / 3, -1 / 3], ![1 / 3, 1, -1 / 3, 1 / 3],
      ![1 / 3, -1 / 3, 1, 1 / 3], ![-1 / 3, 1 / 3, 1 / 3, 1]] :=
  (rfl)

/-- Canonical Gram matrix of a triangular-pyramid-type configuration in $(S^2)^4$. -/
def triangularPyramidGramMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 1 / 2, -1 / 2],
    ![0, 1 / 2, 1, 1 / 2], ![0, -1 / 2, 1 / 2, 1]]

/-- Explicit `Matrix.of` formula for `triangularPyramidGramMatrix`. -/
theorem triangularPyramidGramMatrix_def :
    triangularPyramidGramMatrix = Matrix.of ![![1, 0, 0, 0], ![0, 1, 1 / 2, -1 / 2],
      ![0, 1 / 2, 1, 1 / 2], ![0, -1 / 2, 1 / 2, 1]] :=
  (rfl)

/-- Cube-type configuration predicate on `Fin 4 → UnitSphere 3`: up to an ambient orthogonal
transformation $U \in \mathrm{O}(3)$, $\{\pm U v_i\}$ is the inscribed cube
$\{x \in \mathbb{R}^3 \mid \forall k,\, |x_k| = 1 / \sqrt{3}\}$. -/
def IsCubeType (v : Fin 4 → UnitSphere 3) : Prop :=
  ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    { x : EuclideanSpace ℝ (Fin 3) | ∃ i : Fin 4, x = U (v i) ∨ x = -U (v i) } =
      { x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |x k| = 1 / Real.sqrt 3 }

/-- Explicit definition of `IsCubeType`. -/
theorem isCubeType_def (v : Fin 4 → UnitSphere 3) :
    IsCubeType v ↔
      ∃ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
        { x : EuclideanSpace ℝ (Fin 3) | ∃ i : Fin 4, x = U (v i) ∨ x = -U (v i) } =
          { x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |x k| = 1 / Real.sqrt 3 } := by
  rfl

private def cubeSigns : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]

/-- Standard cube-type configuration in `UnitSphere 3` with Gram matrix `cubeGramMatrix`. -/
def standardCubeConfig : Fin 4 → UnitSphere 3 := fun i ↦
  ⟨WithLp.toLp 2 fun k ↦ cubeSigns i k / Real.sqrt 3, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    fin_cases i <;> norm_num [cubeSigns]⟩

/-- The Gram matrix of `standardCubeConfig` is `cubeGramMatrix`. -/
@[simp, grind =]
theorem gram_standardCubeConfig :
    Matrix.gram ℝ (fun i ↦ (standardCubeConfig i : EuclideanSpace ℝ (Fin 3))) =
      cubeGramMatrix := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiv : ∀ a b c d e f : ℝ,
      d / Real.sqrt 3 * (a / Real.sqrt 3) + e / Real.sqrt 3 * (b / Real.sqrt 3) +
        f / Real.sqrt 3 * (c / Real.sqrt 3) = (d * a + e * b + f * c) / 3 := fun _ _ _ _ _ _ ↦ by
    field_simp; rw [hsq]; ring
  ext i j
  rw [Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [standardCubeConfig, RCLike.inner_apply, conj_trivial, hdiv]
  fin_cases i <;> fin_cases j <;> norm_num [cubeSigns, cubeGramMatrix]

private lemma antipodalSet_standardCubeConfig :
    { x : EuclideanSpace ℝ (Fin 3) |
        ∃ i : Fin 4, x = (standardCubeConfig i).1 ∨ x = -(standardCubeConfig i).1 } =
      { x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |x k| = 1 / Real.sqrt 3 } := by
  have hc_pos : 0 < 1 / Real.sqrt 3 := by positivity
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  ext x; constructor
  · rintro ⟨i, rfl | rfl⟩ k
    · have h1 : |cubeSigns i k| = 1 := by fin_cases i <;> fin_cases k <;> norm_num [cubeSigns]
      simp [standardCubeConfig, abs_div, h1, abs_of_pos hs_pos]
    · have h1 : |cubeSigns i k| = 1 := by fin_cases i <;> fin_cases k <;> norm_num [cubeSigns]
      simp [standardCubeConfig, abs_div, h1, abs_of_pos hs_pos]
  · intro hx
    have hcoord : ∀ k : Fin 3, x k = 1 / Real.sqrt 3 ∨ x k = -(1 / Real.sqrt 3) := fun k ↦
      (abs_eq hc_pos.le).mp (hx k)
    have hmk : ∀ y : EuclideanSpace ℝ (Fin 3),
        (∀ k : Fin 3, y k = 1 / Real.sqrt 3 ∨ y k = -(1 / Real.sqrt 3)) →
        y 0 = 1 / Real.sqrt 3 → ∃ i : Fin 4, y = (standardCubeConfig i).1 := fun y hy hy0 ↦ by
      have hext (i : Fin 4) (h0 : y 0 = cubeSigns i 0 / Real.sqrt 3)
          (h1 : y 1 = cubeSigns i 1 / Real.sqrt 3) (h2 : y 2 = cubeSigns i 2 / Real.sqrt 3) :
          y = (standardCubeConfig i).1 := by
        ext k; fin_cases k; exacts [h0, h1, h2]
      rcases hy 1 with hy1 | hy1 <;> rcases hy 2 with hy2 | hy2
      · exact ⟨0, hext 0 (by simpa [cubeSigns] using hy0)
          (by simpa [cubeSigns] using hy1) (by simpa [cubeSigns] using hy2)⟩
      · exact ⟨1, hext 1 (by simpa [cubeSigns] using hy0)
          (by simpa [cubeSigns] using hy1) (by simpa [cubeSigns, neg_div] using hy2)⟩
      · exact ⟨2, hext 2 (by simpa [cubeSigns] using hy0)
          (by simpa [cubeSigns, neg_div] using hy1) (by simpa [cubeSigns] using hy2)⟩
      · exact ⟨3, hext 3 (by simpa [cubeSigns] using hy0)
          (by simpa [cubeSigns, neg_div] using hy1) (by simpa [cubeSigns, neg_div] using hy2)⟩
    rcases hcoord 0 with hx0 | hx0
    · obtain ⟨i, hi⟩ := hmk x hcoord hx0; exact ⟨i, Or.inl hi⟩
    · have hneg : ∀ k : Fin 3, (-x) k = 1 / Real.sqrt 3 ∨ (-x) k = -(1 / Real.sqrt 3) := fun k ↦
        (hcoord k).elim (fun hk ↦ Or.inr (by simp [hk])) (fun hk ↦ Or.inl (by simp [hk]))
      obtain ⟨i, hi⟩ := hmk (-x) hneg (by simp [hx0])
      exact ⟨i, Or.inr (neg_eq_iff_eq_neg.mp hi)⟩

/-- `standardCubeConfig` satisfies `IsCubeType`. -/
theorem isCubeType_standardCubeConfig : IsCubeType standardCubeConfig :=
  ⟨LinearIsometryEquiv.refl ℝ _, by simpa using antipodalSet_standardCubeConfig⟩

private lemma pm_eq_iff_of_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℝ}
    (hs : s = 1 ∨ s = -1) {a b : E} (h : s • a = b) (x : E) :
    (x = a ∨ x = -a) ↔ (x = b ∨ x = -b) := by
  rcases hs with rfl | rfl
  · simp [← h]
  · rw [neg_one_smul] at h; subst h; simp [or_comm]

/-- Gram-matrix characterization of `IsCubeType`: `IsCubeType v` holds iff some permutation and
sign-flip of `v` has Gram matrix `cubeGramMatrix`. -/
theorem isCubeType_iff_gram (v : Fin 4 → UnitSphere 3) :
    IsCubeType v ↔
      ∃ (σ : Equiv.Perm (Fin 4)) (δ : SignVec 4),
        Matrix.gram ℝ (fun i ↦ δ.1 i • (v (σ i) : EuclideanSpace ℝ (Fin 3))) =
          cubeGramMatrix := by
  have hc_pos : 0 < (Real.sqrt 3)⁻¹ := by positivity
  constructor
  · rintro ⟨U, hU⟩
    rw [← antipodalSet_standardCubeConfig] at hU
    have hex : ∀ i : Fin 4, ∃ (j : Fin 4) (s : ℝ),
        (s = 1 ∨ s = -1) ∧ (standardCubeConfig i).1 = s • U (v j).1 := fun i ↦ by
      have hi : (standardCubeConfig i).1 ∈
          { x : EuclideanSpace ℝ (Fin 3) | ∃ j : Fin 4, x = U (v j) ∨ x = -U (v j) } := by
        rw [hU]; exact ⟨i, Or.inl rfl⟩
      obtain ⟨j, hj | hj⟩ := hi
      · exact ⟨j, 1, Or.inl rfl, by simp [hj]⟩
      · exact ⟨j, -1, Or.inr rfl, by simp [hj]⟩
    choose f s hs hfs using hex
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi
      have hrel : (standardCubeConfig i₁).1 = (s i₁ * s i₂) • (standardCubeConfig i₂).1 := by
        have h2 : s i₂ • (standardCubeConfig i₂).1 = U (v (f i₂)).1 := by
          rw [hfs i₂, smul_smul]; rcases hs i₂ with h2 | h2 <;> simp [h2]
        rw [hfs i₁, hfi, ← h2, smul_smul]
      have h0eq : ∀ k : Fin 4, (standardCubeConfig k).1 0 = (Real.sqrt 3)⁻¹ := fun k ↦ by
        fin_cases k <;> simp [standardCubeConfig, cubeSigns]
      have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hrel
      rw [PiLp.smul_apply, smul_eq_mul, h0eq i₁, h0eq i₂] at hc0
      have hprod : s i₁ * s i₂ = 1 := mul_right_cancel₀ hc_pos.ne' (by simpa using hc0.symm)
      rw [hprod, one_smul] at hrel
      have hinner : cubeGramMatrix i₁ i₂ = 1 := by
        rw [← gram_standardCubeConfig, Matrix.gram_apply, hrel, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere, one_pow]
      fin_cases i₁ <;> fin_cases i₂ <;> try rfl
      all_goals norm_num [cubeGramMatrix] at hinner
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let δ : SignVec 4 := ⟨s, hs⟩
    refine ⟨σ, δ, ?_⟩
    rw [← gram_standardCubeConfig]; ext i j
    have hi : U (δ.1 i • (v (σ i)).1) = (standardCubeConfig i).1 := by
      simpa [σ, δ, map_smul] using (hfs i).symm
    have hj : U (δ.1 j • (v (σ j)).1) = (standardCubeConfig j).1 := by
      simpa [σ, δ, map_smul] using (hfs j).symm
    rw [Matrix.gram_apply, Matrix.gram_apply, ← U.inner_map_map, hi, hj]
  · rintro ⟨σ, δ, hgram⟩
    rw [← gram_standardCubeConfig, TauCeti.gram_eq_iff_exists_linearIsometryEquiv] at hgram
    obtain ⟨U, hU⟩ := hgram
    refine ⟨U, ?_⟩
    rw [← antipodalSet_standardCubeConfig]; ext x
    exact (σ.exists_congr fun i ↦
      (pm_eq_iff_of_smul (δ.2 i) (by simpa [map_smul] using hU i) x).symm).symm

/-- Every cube-type configuration satisfies `discreteEnergySq v = 16 / 3`. -/
theorem discreteEnergySq_of_isCubeType {v : Fin 4 → UnitSphere 3} (hv : IsCubeType v) :
    discreteEnergySq v = 16 / 3 := by
  obtain ⟨σ, δ, hgram⟩ := (isCubeType_iff_gram v).mp hv
  rw [← gram_standardCubeConfig, TauCeti.gram_eq_iff_exists_linearIsometryEquiv] at hgram
  obtain ⟨U, hU⟩ := hgram
  have heq : U.unitSphereEquiv ∘ signFlip δ (v ∘ σ) = standardCubeConfig := by
    ext i : 1; exact Subtype.ext (by simpa using hU i)
  rw [show discreteEnergySq v = discreteEnergySq standardCubeConfig by
    rw [← heq, discreteEnergySq_comp_linearIsometryEquiv, discreteEnergySq_signFlip,
      discreteEnergySq_comp_perm]]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : ∀ ε : SignVec 4,
      ‖signedSum standardCubeConfig ε‖ ^ 2 =
        (16 - (ε.1 0 - ε.1 1 - ε.1 2 + ε.1 3) ^ 2) / 3 := fun ε ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [signedSum_def, Fin.sum_univ_four, standardCubeConfig, cubeSigns, Real.norm_eq_abs,
      sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring_nf
    rw [hsq3, signVec_sq, signVec_sq, signVec_sq, signVec_sq]; ring
  refine le_antisymm (discreteEnergySq_le_iff.mpr fun ε ↦ ?_) ?_
  · rw [hval ε]; linarith [sq_nonneg (ε.1 0 - ε.1 1 - ε.1 2 + ε.1 3)]
  · refine (norm_signedSum_sq_le_discreteEnergySq standardCubeConfig default).trans' ?_
    rw [hval default]
    change (16 : ℝ) / 3 ≤ (16 - ((1 : ℝ) - 1 - 1 + 1) ^ 2) / 3; norm_num

/-- Every cube-type configuration satisfies `maxEnergy v = 4 / Real.sqrt 3`. -/
theorem maxEnergy_of_isCubeType {v : Fin 4 → UnitSphere 3} (hv : IsCubeType v) :
    maxEnergy v = 4 / Real.sqrt 3 := by
  have hsq : maxEnergy v ^ 2 = (4 / Real.sqrt 3) ^ 2 := by
    rw [maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 3), discreteEnergySq_of_isCubeType hv,
      div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (sq_eq_sq₀ (maxEnergy_nonneg v) (by positivity)).mp hsq

/-- Triangular-pyramid-type configuration predicate on `Fin 4 → UnitSphere 3`: up to
$U \in \mathrm{O}(3)$, permutation `σ`, and sign vector `δ`, the first vector is $e_3$ and the
remaining three form an equilateral triangle on the equator $\{x_3 = 0\}$. -/
def IsTriangularPyramidType (v : Fin 4 → UnitSphere 3) : Prop :=
  ∃ (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Equiv.Perm (Fin 4)) (δ : SignVec 4),
    let w : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ δ.1 i • U (v (σ i))
    w 0 = EuclideanSpace.single 2 1 ∧
      (∀ i : {j : Fin 4 // j ≠ 0}, (w i.1) 2 = 0) ∧
      Pairwise fun (i j : {k : Fin 4 // k ≠ 0}) ↦ ⟪w i.1, w j.1⟫_ℝ = -1 / 2

/-- Explicit definition of `IsTriangularPyramidType`. -/
theorem isTriangularPyramidType_def (v : Fin 4 → UnitSphere 3) :
    IsTriangularPyramidType v ↔
      ∃ (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (σ : Equiv.Perm (Fin 4)) (δ : SignVec 4),
        let w : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ δ.1 i • U (v (σ i))
        w 0 = EuclideanSpace.single 2 1 ∧
          (∀ i : {j : Fin 4 // j ≠ 0}, (w i.1) 2 = 0) ∧
          Pairwise fun (i j : {k : Fin 4 // k ≠ 0}) ↦ ⟪w i.1, w j.1⟫_ℝ = -1 / 2 := by
  rfl

private def pyrA : Fin 4 → ℝ := ![0, 1, 1 / 2, -1 / 2]
private def pyrB : Fin 4 → ℝ := ![0, 0, -1 / 2, -1 / 2]
private def pyrC : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Standard triangular-pyramid-type configuration in `UnitSphere 3` with Gram matrix
`triangularPyramidGramMatrix`. -/
def standardTriangularPyramidConfig : Fin 4 → UnitSphere 3 := fun i ↦
  ⟨WithLp.toLp 2 ![pyrA i, pyrB i * Real.sqrt 3, pyrC i], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    fin_cases i <;> norm_num [pyrA, pyrB, pyrC]⟩

/-- The Gram matrix of `standardTriangularPyramidConfig` is `triangularPyramidGramMatrix`. -/
@[simp, grind =]
theorem gram_standardTriangularPyramidConfig :
    Matrix.gram ℝ (fun i ↦ (standardTriangularPyramidConfig i : EuclideanSpace ℝ (Fin 3))) =
      triangularPyramidGramMatrix := by
  have hmul : ∀ a b : ℝ, b * Real.sqrt 3 * (a * Real.sqrt 3) = 3 * a * b := fun a b ↦ by
    calc
      b * Real.sqrt 3 * (a * Real.sqrt 3) = a * b * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 3 * a * b := by rw [Real.mul_self_sqrt (by norm_num)]; ring
  ext i j
  rw [Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [standardTriangularPyramidConfig, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmul]
  fin_cases i <;> fin_cases j <;> norm_num [pyrA, pyrB, pyrC, triangularPyramidGramMatrix]

private lemma flipped_standardPyramid_props :
    let flip2 : Fin 4 → ℝ := ![1, 1, -1, 1]
    let w₀ : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ flip2 i • (standardTriangularPyramidConfig i).1
    w₀ 0 = EuclideanSpace.single 2 1 ∧
      (∀ i : {j : Fin 4 // j ≠ 0}, (w₀ i.1) 2 = 0) ∧
      Pairwise fun (i j : {k : Fin 4 // k ≠ 0}) ↦ ⟪w₀ i.1, w₀ j.1⟫_ℝ = -1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; fin_cases k
    · simp [standardTriangularPyramidConfig, pyrA]
    · simp [standardTriangularPyramidConfig, pyrB]
    · simp [standardTriangularPyramidConfig, pyrC]
  · rintro ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · simp [standardTriangularPyramidConfig, pyrC]
    · simp [standardTriangularPyramidConfig, pyrC]
    · simp [standardTriangularPyramidConfig, pyrC]
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i ≠ j := fun h ↦ hij (Subtype.ext h)
    have hg : ⟪(standardTriangularPyramidConfig i).1, (standardTriangularPyramidConfig j).1⟫_ℝ =
        triangularPyramidGramMatrix i j := by
      rw [← gram_standardTriangularPyramidConfig, Matrix.gram_apply]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hg]
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hi
    all_goals try exact absurd rfl hj
    all_goals try exact absurd rfl hij'
    all_goals norm_num [triangularPyramidGramMatrix]

/-- `standardTriangularPyramidConfig` satisfies `IsTriangularPyramidType`. -/
theorem isTriangularPyramidType_standardTriangularPyramidConfig :
    IsTriangularPyramidType standardTriangularPyramidConfig :=
  ⟨LinearIsometryEquiv.refl ℝ _, Equiv.refl _,
    ⟨![1, 1, -1, 1], fun i ↦ by fin_cases i <;> simp⟩, flipped_standardPyramid_props⟩

private lemma pyramid_inner_eq {w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnorm : ∀ i, ‖w i‖ = 1) (hw0 : w 0 = EuclideanSpace.single 2 1)
    (hweq : ∀ i : {j : Fin 4 // j ≠ 0}, (w i.1) 2 = 0)
    (hwpair : Pairwise fun (i j : {k : Fin 4 // k ≠ 0}) ↦ ⟪w i.1, w j.1⟫_ℝ = -1 / 2)
    (i j : Fin 4) :
    ⟪w i, w j⟫_ℝ = if i = j then 1 else if i = 0 ∨ j = 0 then 0 else -1 / 2 := by
  split_ifs with hij h0
  · subst hij; rw [real_inner_self_eq_norm_sq, hnorm i, one_pow]
  · rcases h0 with rfl | rfl
    · rw [hw0, EuclideanSpace.inner_single_left]; simpa using hweq ⟨j, Ne.symm hij⟩
    · rw [real_inner_comm, hw0, EuclideanSpace.inner_single_left]; simpa using hweq ⟨i, hij⟩
  · push Not at h0
    exact hwpair (show (⟨i, h0.1⟩ : {k : Fin 4 // k ≠ 0}) ≠ ⟨j, h0.2⟩ from
      fun h ↦ hij (congrArg Subtype.val h))

/-- Gram-matrix characterization of `IsTriangularPyramidType`: `IsTriangularPyramidType v` holds
iff some permutation and sign-flip of `v` has Gram matrix `triangularPyramidGramMatrix`. -/
theorem isTriangularPyramidType_iff_gram (v : Fin 4 → UnitSphere 3) :
    IsTriangularPyramidType v ↔
      ∃ (σ : Equiv.Perm (Fin 4)) (δ : SignVec 4),
        Matrix.gram ℝ (fun i ↦ δ.1 i • (v (σ i) : EuclideanSpace ℝ (Fin 3))) =
          triangularPyramidGramMatrix := by
  let flip2 : Fin 4 → ℝ := ![1, 1, -1, 1]
  have hflip2 : ∀ i : Fin 4, flip2 i = 1 ∨ flip2 i = -1 := fun i ↦ by
    fin_cases i <;> simp [flip2]
  have hflip2_sq : ∀ i : Fin 4, flip2 i * flip2 i = 1 := fun i ↦ by
    rcases hflip2 i with h | h <;> norm_num [h]
  constructor
  · rintro ⟨U, σ, δ, hw0, hweq, hwpair⟩
    set w : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ δ.1 i • U (v (σ i))
    set w₀ : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      fun i ↦ flip2 i • (standardTriangularPyramidConfig i).1
    have hw₀_props := flipped_standardPyramid_props
    let δ' : SignVec 4 := ⟨fun i ↦ flip2 i * δ.1 i, fun i ↦ by
      rcases hflip2 i with hf | hf <;> rcases δ.2 i with hδ | hδ <;> norm_num [hf, hδ]⟩
    refine ⟨σ, δ', ?_⟩
    rw [← gram_standardTriangularPyramidConfig]; ext i j
    have hw_eq_w₀ : ⟪w i, w j⟫_ℝ = ⟪w₀ i, w₀ j⟫_ℝ := by
      rw [pyramid_inner_eq (fun k ↦ by simp [w, norm_smul, norm_eq_of_mem_sphere])
        hw0 hweq hwpair,
        pyramid_inner_eq (fun k ↦ by
          rcases hflip2 k with hk | hk <;> simp [w₀, hk, norm_eq_of_mem_sphere])
          hw₀_props.1 hw₀_props.2.1 hw₀_props.2.2]
    rw [Matrix.gram_apply, Matrix.gram_apply, ← U.inner_map_map]
    simp only [δ', map_smul, mul_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    calc
      _ = flip2 i * flip2 j * ⟪w i, w j⟫_ℝ := by
          simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      _ = flip2 i * flip2 j * ⟪w₀ i, w₀ j⟫_ℝ := by rw [hw_eq_w₀]
      _ = (flip2 i * flip2 i) * (flip2 j * flip2 j) *
            ⟪(standardTriangularPyramidConfig i).1, (standardTriangularPyramidConfig j).1⟫_ℝ := by
          simp only [w₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      _ = ⟪(standardTriangularPyramidConfig i).1, (standardTriangularPyramidConfig j).1⟫_ℝ := by
          rw [hflip2_sq i, hflip2_sq j, one_mul, one_mul]
  · rintro ⟨σ, δ, hgram⟩
    rw [← gram_standardTriangularPyramidConfig,
      TauCeti.gram_eq_iff_exists_linearIsometryEquiv] at hgram
    obtain ⟨U, hU⟩ := hgram
    obtain ⟨U₀, σ₀, δ₀, hw0, hweq, hwpair⟩ :=
      isTriangularPyramidType_standardTriangularPyramidConfig
    let σ' : Equiv.Perm (Fin 4) := σ₀.trans σ
    let δ' : SignVec 4 := ⟨fun i ↦ δ₀.1 i * δ.1 (σ₀ i), fun i ↦ by
      rcases δ₀.2 i with h0 | h0 <;> rcases δ.2 (σ₀ i) with h1 | h1 <;> norm_num [h0, h1]⟩
    refine ⟨U.trans U₀, σ', δ', ?_⟩
    have hw_eq : ∀ i : Fin 4, δ'.1 i • (U.trans U₀) (v (σ' i)) =
        δ₀.1 i • U₀ (standardTriangularPyramidConfig (σ₀ i)) := fun i ↦ by
      calc
        (δ₀.1 i * δ.1 (σ₀ i)) • U₀ (U (v (σ (σ₀ i))))
          = δ₀.1 i • U₀ (U (δ.1 (σ₀ i) • (v (σ (σ₀ i))).1)) := by simp [mul_smul, map_smul]
        _ = δ₀.1 i • U₀ (standardTriangularPyramidConfig (σ₀ i)) := by rw [hU (σ₀ i)]
    dsimp only; simp_rw [hw_eq]; exact ⟨hw0, hweq, hwpair⟩

/-- Every triangular-pyramid-type configuration satisfies `discreteEnergySq v = 5`. -/
theorem discreteEnergySq_of_isTriangularPyramidType {v : Fin 4 → UnitSphere 3}
    (hv : IsTriangularPyramidType v) :
    discreteEnergySq v = 5 := by
  obtain ⟨σ, δ, hgram⟩ := (isTriangularPyramidType_iff_gram v).mp hv
  rw [← gram_standardTriangularPyramidConfig,
    TauCeti.gram_eq_iff_exists_linearIsometryEquiv] at hgram
  obtain ⟨U, hU⟩ := hgram
  have heq : U.unitSphereEquiv ∘ signFlip δ (v ∘ σ) = standardTriangularPyramidConfig := by
    ext i : 1; exact Subtype.ext (by simpa using hU i)
  rw [show discreteEnergySq v = discreteEnergySq standardTriangularPyramidConfig by
    rw [← heq, discreteEnergySq_comp_linearIsometryEquiv, discreteEnergySq_signFlip,
      discreteEnergySq_comp_perm]]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : ∀ ε : SignVec 4,
      ‖signedSum standardTriangularPyramidConfig ε‖ ^ 2 =
        5 - (1 - ε.1 1 * ε.1 2) * (1 - ε.1 2 * ε.1 3) := fun ε ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [signedSum_def, Fin.sum_univ_four, standardTriangularPyramidConfig, pyrA, pyrB, pyrC,
      Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
    rw [hsq3, signVec_sq, signVec_sq, signVec_sq, signVec_sq]; ring
  refine le_antisymm (discreteEnergySq_le_iff.mpr fun ε ↦ ?_) ?_
  · rw [hval ε]
    have h12 : ε.1 1 * ε.1 2 ≤ 1 :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_signVec, abs_signVec, mul_one])
    have h23 : ε.1 2 * ε.1 3 ≤ 1 :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_signVec, abs_signVec, mul_one])
    nlinarith [mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr h23)]
  · refine (norm_signedSum_sq_le_discreteEnergySq standardTriangularPyramidConfig default).trans' ?_
    rw [hval default]
    change (5 : ℝ) ≤ 5 - (1 - (1 : ℝ) * 1) * (1 - (1 : ℝ) * 1); norm_num

/-- Every triangular-pyramid-type configuration satisfies `maxEnergy v = Real.sqrt 5`. -/
theorem maxEnergy_of_isTriangularPyramidType {v : Fin 4 → UnitSphere 3}
    (hv : IsTriangularPyramidType v) :
    maxEnergy v = Real.sqrt 5 := by
  have hsq : maxEnergy v ^ 2 = Real.sqrt 5 ^ 2 := by
    rw [maxEnergy_sq_eq_discreteEnergySq (by decide : 1 ≤ 3),
      discreteEnergySq_of_isTriangularPyramidType hv, Real.sq_sqrt (by norm_num)]
  exact (sq_eq_sq₀ (maxEnergy_nonneg v) (Real.sqrt_nonneg 5)).mp hsq

end Papers.arxiv_2102_04599
