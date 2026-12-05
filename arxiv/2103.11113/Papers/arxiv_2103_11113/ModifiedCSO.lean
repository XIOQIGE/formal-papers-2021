module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok Pui Choi, Enzio Hai Hong Kam,
Tze Leung Lai, Xin T. Tong, and Weng Kee Wong, "Exploration Enhancement of Nature-Inspired
Swarm-based Optimization Algorithms", arXiv:2103.11113 (v1), https://arxiv.org/abs/2103.11113.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2103_11113.ExplorationConvergence
public import Papers.arxiv_2103_11113.TestFunctions

/-!
# Competitive Swarm Optimizer and Perturbation-Projection Convergence

This module formalizes the Competitive Swarm Optimizer (CSO), its full perturbation-projection
modification (`mCSO`), and its heterogeneous perturbation-projection modification (`hmCSO`) from
Sections III-C, IV, and V of Choi, Kam, Lai, Tong, and Wong, *Exploration Enhancement of
Nature-Inspired Swarm-based Optimization Algorithms* (arXiv:2103.11113v1):

1. **Even-sized CSO state space and random tournament pairing**: `CSOState m d` represents positions
   and velocities of `2 * m` agents in `EuclideanSpace ℝ (Fin d)` equipped with the product Borel
   measurable structure via `csoStateEquivProd`. At each iteration, a uniform permutation
   `π : Equiv.Perm (Fin (2 * m))` pairs agents `csoPairFirst π r` and `csoPairSecond π r` for
   `r : Fin m`, declaring `csoWinner` and `csoLoser` by objective comparison while leaving winners
   unchanged and updating losers toward the pair winner and the swarm mean `csoSwarmMean`.
2. **Original, full PP, and heterogeneous PP CSO dynamics**: `csoStep` formalizes the original CSO
   step; `hmCSOStep` applies `ppUpdate D` to losers in an exploration pair set `explPairs` and
   pure `CompactProjection.metricProjection D` to losers outside `explPairs`; `mCSOStep` specializes
   `explPairs = Set.univ`, and `csoFirstHalfPairs` models the first-half exploration pair split
   `{r : Fin m | r.1 < m / 2}`.
3. **Verification of `(C1)`–`(C3)` and almost-sure global convergence**: on the canonical product
   probability space `mCSOMeasure m d σ`, we verify domain invariance (`hmCSO_isDomainInvariant`,
   `mCSO_isDomainInvariant`), adaptedness (`hmCSO_adapted`, `mCSO_adapted`), uniform conditional
   exploration (`hmCSO_isExploratory`, `mCSO_isExploratory`), and deterministic step-by-step
   objective non-increase (`cso_isTimeImproving`, `hmCSO_isTimeImproving`,
   `mCSO_isTimeImproving`), deducing almost-sure global convergence (`mCSO_ae_tendsto_sInf`,
   `hmCSO_ae_tendsto_sInf`, `hmCSO_firstHalf_ae_tendsto_sInf`).
4. **Intended-domain multi-modal benchmark instantiation**: we instantiate both `mCSO` and
   first-half `hmCSO` on the multi-modal Rastrigin benchmark `rastriginFun d` over
   `hypercubeBox d 5` with `32 = 2 * 16` agents (`m = 16`), `φ = 0`, and Gaussian perturbation
   variance `σ = 0.005 ^ 2`, contrasting almost-sure convergence to `0` against original `CSO`
   stagnating at a strict suboptimal interior local minimum.

## Main declarations

- `Papers.arxiv_2103_11113.CSOState`, `Papers.arxiv_2103_11113.csoStateEquivProd`,
  `Papers.arxiv_2103_11113.csoSwarmMean`: CSO state space and swarm mean position.
- `Papers.arxiv_2103_11113.csoPairFirst`, `Papers.arxiv_2103_11113.csoPairSecond`,
  `Papers.arxiv_2103_11113.csoPairOfAgent`, `Papers.arxiv_2103_11113.csoWinner`,
  `Papers.arxiv_2103_11113.csoLoser`, `Papers.arxiv_2103_11113.csoLoserVel`: random tournament
  pairing, winner
  and loser selection, and loser velocity update.
- `Papers.arxiv_2103_11113.csoStep`, `Papers.arxiv_2103_11113.hmCSOStep`,
  `Papers.arxiv_2103_11113.mCSOStep`,
  `Papers.arxiv_2103_11113.csoFirstHalfPairs`, `Papers.arxiv_2103_11113.mCSOStepMeasure`,
  `Papers.arxiv_2103_11113.mCSOMeasure`, `Papers.arxiv_2103_11113.csoTrajectory`,
  `Papers.arxiv_2103_11113.hmCSOTrajectory`, `Papers.arxiv_2103_11113.mCSOTrajectory`:
  single-step transitions,
  product innovation measures, and infinite-horizon trajectories for CSO, `hmCSO`, and `mCSO`.
- `Papers.arxiv_2103_11113.hmCSO_isDomainInvariant`,
  `Papers.arxiv_2103_11113.mCSO_isDomainInvariant`,
  `Papers.arxiv_2103_11113.hmCSO_isExploratory`, `Papers.arxiv_2103_11113.mCSO_isExploratory`,
  `Papers.arxiv_2103_11113.hmCSO_isTimeImproving`,
  `Papers.arxiv_2103_11113.mCSO_isTimeImproving`: verification
  of global convergence conditions `(C1)`, `(C2)`, and `(C3)`.
- `Papers.arxiv_2103_11113.mCSO_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.hmCSO_ae_tendsto_sInf`,
  `Papers.arxiv_2103_11113.hmCSO_firstHalf_ae_tendsto_sInf`: almost-sure global convergence of
  `mCSO` and
  `hmCSO` to `sInf (f '' D)`.
- `Papers.arxiv_2103_11113.mCSO_rastrigin_ae_tendsto_zero`,
  `Papers.arxiv_2103_11113.hmCSO_firstHalf_rastrigin_ae_tendsto_zero`,
  `Papers.arxiv_2103_11113.mCSO_and_hmCSO_escape_rastrigin_localMin`: multi-modal Rastrigin
  benchmark
  instantiations under the Section V parameter configuration (`m = 16`, `φ = 0`, `σ = 0.005 ^ 2`).

## Source correspondence

Anchored to `TCYB-mA-arxiv.tex` (arXiv:2103.11113v1):

- Section III-C, lines 877–901 (``): CSO pairing, winner/loser rules, velocity
  update, original CSO step `csoStep`, and full PP modification `mCSOStep`.
- Section III-C, `` (lines 902–938): `mCSO_isDomainInvariant`,
  `mCSO_isExploratory`, `mCSO_isTimeImproving`, and `mCSO_ae_tendsto_sInf`.
- Section IV, lines 1018–1032: heterogeneous perturbation-projection `hmCSOStep`,
  `csoFirstHalfPairs`, `hmCSO_ae_tendsto_sInf`, and `hmCSO_firstHalf_ae_tendsto_sInf`.
- Section V-A, lines 1048–1055: benchmark parameter instantiation (`2 * 16 = 32` agents, `φ = 0`,
  `σ = 0.005 ^ 2`) on `rastriginFun d` over `hypercubeBox d 5`
  (`mCSO_rastrigin_ae_tendsto_zero`, `hmCSO_firstHalf_rastrigin_ae_tendsto_zero`,
  `mCSO_and_hmCSO_escape_rastrigin_localMin`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2103_11113

/-! ### 1. CSO State Space, Swarm Mean, and Discrete Permutation Space -/

section StateAndSwarmMean

/-- For any nonzero pair count `m`, the even swarm size `2 * m` is nonzero. -/
scoped instance csoInstNeZeroTwoMul (m : ℕ) [NeZero m] : NeZero (2 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

/-- Discrete σ-algebra on finite permutation groups `Equiv.Perm (Fin n)` modeling uniform random
tournament pairings. -/
scoped instance csoInstMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Every subset of `Equiv.Perm (Fin n)` is measurable under `csoInstMeasurableSpacePerm`. -/
scoped instance csoInstDiscreteMeasurableSpacePerm (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) :=
  ⟨fun _ ↦ trivial⟩

/-- Configuration `(pos, vel)` of a Competitive Swarm Optimizer swarm of `2 * m` agents in
`EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure CSOState (m d : ℕ) where
  /-- Current positions `x_i(t)` of the `2 * m` agents. -/
  pos : Fin (2 * m) → EuclideanSpace ℝ (Fin d)
  /-- Current velocities `v_i(t)` of the `2 * m` agents. -/
  vel : Fin (2 * m) → EuclideanSpace ℝ (Fin d)

/-- Canonical equivalence between `CSOState m d` and the product of position and velocity swarm
configurations. -/
def csoStateEquivProd (m d : ℕ) :
    CSOState m d ≃
      (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) where
  toFun s := (s.pos, s.vel)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem csoStateEquivProd_apply (m d : ℕ) (s : CSOState m d) :
    csoStateEquivProd m d s = (s.pos, s.vel) :=
  rfl

@[simp, grind =]
theorem csoStateEquivProd_symm_apply (m d : ℕ)
    (p : (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :
    (csoStateEquivProd m d).symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- Product Borel measurable structure on `CSOState m d` induced by `csoStateEquivProd`. -/
instance csoInstMeasurableSpaceState (m d : ℕ) : MeasurableSpace (CSOState m d) :=
  MeasurableSpace.comap (csoStateEquivProd m d) inferInstance

/-- Projection `CSOState.pos` is Borel measurable. -/
@[fun_prop]
theorem csoState_measurable_pos {m d : ℕ} :
    Measurable (CSOState.pos (m := m) (d := d)) :=
  measurable_fst.comp (comap_measurable (csoStateEquivProd m d))

/-- Projection `CSOState.vel` is Borel measurable. -/
@[fun_prop]
theorem csoState_measurable_vel {m d : ℕ} :
    Measurable (CSOState.vel (m := m) (d := d)) :=
  measurable_snd.comp (comap_measurable (csoStateEquivProd m d))

/-- Constructing a `CSOState m d` from measurable position and velocity maps is measurable with
respect to any domain measurable space `mα`. -/
theorem csoState_measurable_mk {α : Type*} {mα : MeasurableSpace α} {m d : ℕ}
    {pos vel : α → Fin (2 * m) → EuclideanSpace ℝ (Fin d)}
    (hpos : Measurable[mα] pos) (hvel : Measurable[mα] vel) :
    Measurable[mα] (fun a ↦ CSOState.mk (pos a) (vel a)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun a ↦ CSOState.mk (pos a) (vel a))
    (MeasurableSpace.comap (csoStateEquivProd m d) inferInstance) ≤ mα
  rw [MeasurableSpace.comap_comp]
  exact (hpos.prodMk hvel).comap_le

/-- Empirical mean position `(2 * m)⁻¹ • ∑ k, pos k` of an even-sized CSO swarm. -/
def csoSwarmMean {m d : ℕ} (pos : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((2 * m : ℝ))⁻¹ • ∑ k : Fin (2 * m), pos k

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoSwarmMean`. -/
theorem csoSwarmMean_def {m d : ℕ} (pos : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    csoSwarmMean pos = ((2 * m : ℝ))⁻¹ • ∑ k : Fin (2 * m), pos k :=
  rfl

@[simp, grind =]
theorem csoSwarmMean_apply {m d : ℕ} (pos : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    csoSwarmMean pos j = ((2 * m : ℝ))⁻¹ * ∑ k : Fin (2 * m), pos k j := by
  simp [csoSwarmMean, PiLp.smul_apply]

/-- If every agent sits at the same point `x` in a nonempty swarm (`m ≠ 0`), `csoSwarmMean` equals
`x`. -/
@[simp]
theorem csoSwarmMean_const {m d : ℕ} [NeZero m] (x : EuclideanSpace ℝ (Fin d)) :
    csoSwarmMean (fun _ : Fin (2 * m) ↦ x) = x := by
  have hm : (2 * (m : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
  ext j
  simp only [csoSwarmMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]

/-- `csoSwarmMean` is Borel measurable on `(Fin (2 * m) → EuclideanSpace ℝ (Fin d))`. -/
@[fun_prop]
theorem csoMeasurable_swarmMean {m d : ℕ} :
    Measurable (csoSwarmMean (m := m) (d := d)) := by
  unfold csoSwarmMean
  fun_prop

end StateAndSwarmMean

/-! ### 2. Random Pairing, Tournament Winners and Losers, and Loser Velocity -/

section PairingAndWinnerLoser

/-- First agent `π ⟨2 * r, _⟩` in tournament pair `r : Fin m` under permutation `π`. -/
def csoPairFirst {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) : Fin (2 * m) :=
  π ⟨2 * r.1, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoPairFirst`. -/
theorem csoPairFirst_def {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairFirst π r = π ⟨2 * r.1, by omega⟩ :=
  rfl

/-- Second agent `π ⟨2 * r + 1, _⟩` in tournament pair `r : Fin m` under permutation `π`. -/
def csoPairSecond {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) : Fin (2 * m) :=
  π ⟨2 * r.1 + 1, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoPairSecond`. -/
theorem csoPairSecond_def {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairSecond π r = π ⟨2 * r.1 + 1, by omega⟩ :=
  rfl

/-- Unique pair index `⟨(π.symm k).1 / 2, _⟩` to which agent `k : Fin (2 * m)` belongs under
permutation `π`. -/
def csoPairOfAgent {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) : Fin m :=
  ⟨(π.symm k).1 / 2, by omega⟩

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoPairOfAgent`. -/
theorem csoPairOfAgent_def {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) :
    csoPairOfAgent π k = ⟨(π.symm k).1 / 2, by omega⟩ :=
  rfl

/-- The two paired agents `csoPairFirst π r` and `csoPairSecond π r` in any pair `r` are
distinct. -/
theorem csoPairFirst_ne_csoPairSecond {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairFirst π r ≠ csoPairSecond π r := by
  intro h
  have hinj := π.injective h
  have hval : 2 * r.1 = 2 * r.1 + 1 := congrArg Fin.val hinj
  omega

@[simp, grind =]
theorem csoPairOfAgent_csoPairFirst {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairOfAgent π (csoPairFirst π r) = r := by
  ext
  simp only [csoPairOfAgent, csoPairFirst, Equiv.symm_apply_apply]
  omega

@[simp, grind =]
theorem csoPairOfAgent_csoPairSecond {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairOfAgent π (csoPairSecond π r) = r := by
  ext
  simp only [csoPairOfAgent, csoPairSecond, Equiv.symm_apply_apply]
  omega

/-- Every agent `k : Fin (2 * m)` is either the first or the second member of its unique pair
`csoPairOfAgent π k`. -/
theorem csoEq_pairFirst_or_pairSecond {m : ℕ} (π : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) :
    k = csoPairFirst π (csoPairOfAgent π k) ∨ k = csoPairSecond π (csoPairOfAgent π k) := by
  have hmod : (π.symm k).1 % 2 = 0 ∨ (π.symm k).1 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · left
    have hidx : (⟨2 * ((π.symm k).1 / 2), by omega⟩ : Fin (2 * m)) = π.symm k := by
      ext
      dsimp only
      omega
    simp [csoPairFirst, csoPairOfAgent, hidx]
  · right
    have hidx : (⟨2 * ((π.symm k).1 / 2) + 1, by omega⟩ : Fin (2 * m)) = π.symm k := by
      ext
      dsimp only
      omega
    simp [csoPairSecond, csoPairOfAgent, hidx]

/-- Tournament winner of pair `r : Fin m`: if `f (s.pos i) < f (s.pos j)` where
`i = csoPairFirst π r` and `j = csoPairSecond π r`, then `i`, else `j`. -/
def csoWinner {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) : Fin (2 * m) :=
  if f (s.pos (csoPairFirst π r)) < f (s.pos (csoPairSecond π r)) then
    csoPairFirst π r
  else
    csoPairSecond π r

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoWinner`. -/
theorem csoWinner_def {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoWinner f s π r =
      if f (s.pos (csoPairFirst π r)) < f (s.pos (csoPairSecond π r)) then
        csoPairFirst π r
      else
        csoPairSecond π r :=
  rfl

/-- Tournament loser of pair `r : Fin m`: if `f (s.pos i) < f (s.pos j)` where
`i = csoPairFirst π r` and `j = csoPairSecond π r`, then `j`, else `i`. -/
def csoLoser {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) : Fin (2 * m) :=
  if f (s.pos (csoPairFirst π r)) < f (s.pos (csoPairSecond π r)) then
    csoPairSecond π r
  else
    csoPairFirst π r

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoLoser`. -/
theorem csoLoser_def {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoLoser f s π r =
      if f (s.pos (csoPairFirst π r)) < f (s.pos (csoPairSecond π r)) then
        csoPairSecond π r
      else
        csoPairFirst π r :=
  rfl

/-- In any pair `r`, the winner and loser are distinct agents. -/
theorem csoWinner_ne_csoLoser {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoWinner f s π r ≠ csoLoser f s π r := by
  rw [csoWinner_def, csoLoser_def]
  split_ifs
  · exact csoPairFirst_ne_csoPairSecond π r
  · exact (csoPairFirst_ne_csoPairSecond π r).symm

@[simp, grind =]
theorem csoPairOfAgent_csoWinner {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairOfAgent π (csoWinner f s π r) = r := by
  rw [csoWinner_def]
  split_ifs <;> simp

@[simp, grind =]
theorem csoPairOfAgent_csoLoser {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    csoPairOfAgent π (csoLoser f s π r) = r := by
  rw [csoLoser_def]
  split_ifs <;> simp

/-- Every agent `k : Fin (2 * m)` is either the winner or the loser of `csoPairOfAgent π k`. -/
theorem csoEq_winner_or_loser {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) :
    k = csoWinner f s π (csoPairOfAgent π k) ∨ k = csoLoser f s π (csoPairOfAgent π k) := by
  rcases csoEq_pairFirst_or_pairSecond π k with hk | hk <;>
    by_cases hlt :
      f (s.pos (csoPairFirst π (csoPairOfAgent π k))) <
        f (s.pos (csoPairSecond π (csoPairOfAgent π k)))
  · exact Or.inl (by simpa [csoWinner, hlt] using hk)
  · exact Or.inr (by simpa [csoLoser, hlt] using hk)
  · exact Or.inr (by simpa [csoLoser, hlt] using hk)
  · exact Or.inl (by simpa [csoWinner, hlt] using hk)

/-- The winner of pair `r` achieves `min (f (s.pos i)) (f (s.pos j))` across the two paired
agents. -/
theorem csoWinner_obj_eq_min {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (r : Fin m) :
    f (s.pos (csoWinner f s π r)) =
      min (f (s.pos (csoPairFirst π r))) (f (s.pos (csoPairSecond π r))) := by
  rw [csoWinner_def]
  split_ifs with hlt
  · exact (min_eq_left hlt.le).symm
  · exact (min_eq_right (not_lt.mp hlt)).symm

/-- For every agent `k : Fin (2 * m)`, the winner of `k`'s pair has objective value at most
`f (s.pos k)`. -/
theorem csoWinner_obj_le_of_pairOfAgent {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : CSOState m d) (π : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) :
    f (s.pos (csoWinner f s π (csoPairOfAgent π k))) ≤ f (s.pos k) := by
  rw [csoWinner_obj_eq_min f s π (csoPairOfAgent π k)]
  rcases csoEq_pairFirst_or_pairSecond π k with hk | hk
  · rw [← hk]
    exact min_le_left _ _
  · rw [← hk]
    exact min_le_right _ _

/-- Loser velocity update for pair `r : Fin m`:
`u₁ r ∘ v_ℓ + u₂ r ∘ (x_w - x_ℓ) + φ • (u₃ r ∘ (x̄ - x_ℓ))`. -/
def csoLoserVel {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (u₁ u₂ u₃ : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  let w := csoWinner f s π r
  let l := csoLoser f s π r
  hadamard (u₁ r) (s.vel l) + hadamard (u₂ r) (s.pos w - s.pos l) +
    φ • hadamard (u₃ r) (csoSwarmMean s.pos - s.pos l)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoLoserVel`. -/
theorem csoLoserVel_def {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (π : Equiv.Perm (Fin (2 * m))) (u₁ u₂ u₃ : Fin m → EuclideanSpace ℝ (Fin d)) (r : Fin m) :
    csoLoserVel f φ s π u₁ u₂ u₃ r =
      hadamard (u₁ r) (s.vel (csoLoser f s π r)) +
        hadamard (u₂ r) (s.pos (csoWinner f s π r) - s.pos (csoLoser f s π r)) +
          φ • hadamard (u₃ r) (csoSwarmMean s.pos - s.pos (csoLoser f s π r)) :=
  rfl

end PairingAndWinnerLoser

/-! ### 3. CSO, `hmCSO`, and `mCSO` Single-Step Transitions, Product Laws, and Trajectories -/

section DynamicsAndMeasures

/-- Pre-perturbation random innovation at one CSO iteration: a random pairing permutation
`π ∈ Equiv.Perm (Fin (2 * m))` together with three `[0, 1]^d` random vector families `(u₁, u₂, u₃)`
indexed by the `m` pairs. -/
abbrev CSOPreNoise (m d : ℕ) : Type :=
  Equiv.Perm (Fin (2 * m)) ×
    ((Fin m → EuclideanSpace ℝ (Fin d)) ×
      (Fin m → EuclideanSpace ℝ (Fin d)) ×
        (Fin m → EuclideanSpace ℝ (Fin d)))

/-- Full single-step innovation for `hmCSO` and `mCSO`, pairing a `CSOPreNoise m d` tuple with the
`2 * m` additive perturbation vectors `wNoise : Fin (2 * m) → EuclideanSpace ℝ (Fin d)`. -/
abbrev CSOInnovation (m d : ℕ) : Type :=
  CSOPreNoise m d × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))

/-- Original CSO single-step transition: winners retain their position and velocity, while each
loser updates velocity by `csoLoserVel` and position by `s.pos l + vel' l`. -/
def csoStep {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ξ : CSOPreNoise m d) : CSOState m d where
  pos k :=
    let r := csoPairOfAgent ξ.1 k
    if k = csoWinner f s ξ.1 r then
      s.pos k
    else
      s.pos k + csoLoserVel f φ s ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2 r
  vel k :=
    let r := csoPairOfAgent ξ.1 k
    if k = csoWinner f s ξ.1 r then
      s.vel k
    else
      csoLoserVel f φ s ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2 r

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoStep`. -/
theorem csoStep_def {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ξ : CSOPreNoise m d) :
    csoStep f φ s ξ =
      { pos := fun k ↦
          let r := csoPairOfAgent ξ.1 k
          if k = csoWinner f s ξ.1 r then s.pos k
          else s.pos k + csoLoserVel f φ s ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2 r
        vel := fun k ↦
          let r := csoPairOfAgent ξ.1 k
          if k = csoWinner f s ξ.1 r then s.vel k
          else csoLoserVel f φ s ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2 r } :=
  rfl

@[simp, grind =]
theorem csoStep_pos_winner {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ξ : CSOPreNoise m d) (r : Fin m) :
    (csoStep f φ s ξ).pos (csoWinner f s ξ.1 r) = s.pos (csoWinner f s ξ.1 r) := by
  simp [csoStep]

@[simp, grind =]
theorem csoStep_vel_winner {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ξ : CSOPreNoise m d) (r : Fin m) :
    (csoStep f φ s ξ).vel (csoWinner f s ξ.1 r) = s.vel (csoWinner f s ξ.1 r) := by
  simp [csoStep]

@[simp, grind =]
theorem csoStep_pos_loser {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ξ : CSOPreNoise m d) (r : Fin m) :
    (csoStep f φ s ξ).pos (csoLoser f s ξ.1 r) =
      s.pos (csoLoser f s ξ.1 r) + csoLoserVel f φ s ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2 r := by
  have hne : csoLoser f s ξ.1 r ≠ csoWinner f s ξ.1 r := (csoWinner_ne_csoLoser f s ξ.1 r).symm
  simp [csoStep, hne]

@[simp, grind =]
theorem csoStep_vel_loser {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ξ : CSOPreNoise m d) (r : Fin m) :
    (csoStep f φ s ξ).vel (csoLoser f s ξ.1 r) =
      csoLoserVel f φ s ξ.1 ξ.2.1 ξ.2.2.1 ξ.2.2.2 r := by
  have hne : csoLoser f s ξ.1 r ≠ csoWinner f s ξ.1 r := (csoWinner_ne_csoLoser f s ξ.1 r).symm
  simp [csoStep, hne]

/-- Heterogeneous perturbation-projection CSO (`hmCSO`) single-step transition parameterized by an
exploration pair subset `explPairs : Set (Fin m)`: winners remain unchanged, losers in pairs
`r ∈ explPairs` update position via `ppUpdate D (s.pos l + vel' l) (ω.2 l)`, and losers in pairs
`r ∉ explPairs` update position via `CompactProjection.metricProjection D (s.pos l + vel' l)`. -/
def hmCSOStep {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (explPairs : Set (Fin m))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ω : CSOInnovation m d) : CSOState m d where
  pos k :=
    let r := csoPairOfAgent ω.1.1 k
    if k = csoWinner f s ω.1.1 r then
      s.pos k
    else by
      classical
      exact if r ∈ explPairs then
        ppUpdate D (s.pos k + csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r) (ω.2 k)
      else
        CompactProjection.metricProjection D
          (s.pos k + csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r)
  vel k :=
    let r := csoPairOfAgent ω.1.1 k
    if k = csoWinner f s ω.1.1 r then
      s.vel k
    else
      csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r

/-- Definitional unfolding of `Papers.arxiv_2103_11113.hmCSOStep`. -/
theorem hmCSOStep_def {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (explPairs : Set (Fin m))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d) (ω : CSOInnovation m d) :
    hmCSOStep D explPairs f φ s ω =
      { pos := fun k ↦
          let r := csoPairOfAgent ω.1.1 k
          if k = csoWinner f s ω.1.1 r then
            s.pos k
          else by
            classical
            exact if r ∈ explPairs then
              ppUpdate D
                (s.pos k + csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r) (ω.2 k)
            else
              CompactProjection.metricProjection D
                (s.pos k + csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r)
        vel := fun k ↦
          let r := csoPairOfAgent ω.1.1 k
          if k = csoWinner f s ω.1.1 r then
            s.vel k
          else
            csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r } :=
  rfl

@[simp, grind =]
theorem hmCSOStep_pos_winner {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ω : CSOInnovation m d) (r : Fin m) :
    (hmCSOStep D explPairs f φ s ω).pos (csoWinner f s ω.1.1 r) =
      s.pos (csoWinner f s ω.1.1 r) := by
  simp [hmCSOStep]

@[simp, grind =]
theorem hmCSOStep_vel_winner {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ω : CSOInnovation m d) (r : Fin m) :
    (hmCSOStep D explPairs f φ s ω).vel (csoWinner f s ω.1.1 r) =
      s.vel (csoWinner f s ω.1.1 r) := by
  simp [hmCSOStep]

@[simp, grind =]
theorem hmCSOStep_pos_loser_of_mem {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {explPairs : Set (Fin m)} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ω : CSOInnovation m d) {r : Fin m} (hr : r ∈ explPairs) :
    (hmCSOStep D explPairs f φ s ω).pos (csoLoser f s ω.1.1 r) =
      ppUpdate D
        (s.pos (csoLoser f s ω.1.1 r) +
          csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r)
        (ω.2 (csoLoser f s ω.1.1 r)) := by
  have hne : csoLoser f s ω.1.1 r ≠ csoWinner f s ω.1.1 r :=
    (csoWinner_ne_csoLoser f s ω.1.1 r).symm
  simp [hmCSOStep, hne, hr]

@[simp, grind =]
theorem hmCSOStep_pos_loser_of_notMem {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {explPairs : Set (Fin m)} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ω : CSOInnovation m d) {r : Fin m} (hr : r ∉ explPairs) :
    (hmCSOStep D explPairs f φ s ω).pos (csoLoser f s ω.1.1 r) =
      CompactProjection.metricProjection D
        (s.pos (csoLoser f s ω.1.1 r) +
          csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r) := by
  have hne : csoLoser f s ω.1.1 r ≠ csoWinner f s ω.1.1 r :=
    (csoWinner_ne_csoLoser f s ω.1.1 r).symm
  simp [hmCSOStep, hne, hr]

@[simp, grind =]
theorem hmCSOStep_vel_loser {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ω : CSOInnovation m d) (r : Fin m) :
    (hmCSOStep D explPairs f φ s ω).vel (csoLoser f s ω.1.1 r) =
      csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r := by
  have hne : csoLoser f s ω.1.1 r ≠ csoWinner f s ω.1.1 r :=
    (csoWinner_ne_csoLoser f s ω.1.1 r).symm
  simp [hmCSOStep, hne]

/-- Full perturbation-projection CSO (`mCSO`) single-step transition, applying `ppUpdate D` to the
loser agent of every pair (`explPairs = Set.univ`). -/
def mCSOStep {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ω : CSOInnovation m d) : CSOState m d :=
  hmCSOStep D Set.univ f φ s ω

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mCSOStep`. -/
theorem mCSOStep_def {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d) (ω : CSOInnovation m d) :
    mCSOStep D f φ s ω = hmCSOStep D Set.univ f φ s ω :=
  rfl

@[simp, grind =]
theorem mCSOStep_pos_winner {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ω : CSOInnovation m d) (r : Fin m) :
    (mCSOStep D f φ s ω).pos (csoWinner f s ω.1.1 r) = s.pos (csoWinner f s ω.1.1 r) := by
  simp [mCSOStep]

@[simp, grind =]
theorem mCSOStep_vel_winner {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ω : CSOInnovation m d) (r : Fin m) :
    (mCSOStep D f φ s ω).vel (csoWinner f s ω.1.1 r) = s.vel (csoWinner f s ω.1.1 r) := by
  simp [mCSOStep]

@[simp, grind =]
theorem mCSOStep_pos_loser {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ω : CSOInnovation m d) (r : Fin m) :
    (mCSOStep D f φ s ω).pos (csoLoser f s ω.1.1 r) =
      ppUpdate D
        (s.pos (csoLoser f s ω.1.1 r) +
          csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r)
        (ω.2 (csoLoser f s ω.1.1 r)) := by
  simp [mCSOStep]

@[simp, grind =]
theorem mCSOStep_vel_loser {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ) (s : CSOState m d)
    (ω : CSOInnovation m d) (r : Fin m) :
    (mCSOStep D f φ s ω).vel (csoLoser f s ω.1.1 r) =
      csoLoserVel f φ s ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2 r := by
  simp [mCSOStep]

/-- First-half exploration pair set `{r : Fin m | r.1 < m / 2}` for `hmCSO`, perturbing the losers
in the first half of the randomly formed pairs while projecting the remaining losers without
noise. -/
def csoFirstHalfPairs (m : ℕ) : Set (Fin m) :=
  {r : Fin m | r.1 < m / 2}

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoFirstHalfPairs`. -/
theorem csoFirstHalfPairs_def (m : ℕ) :
    csoFirstHalfPairs m = {r : Fin m | r.1 < m / 2} :=
  rfl

@[simp, grind =]
theorem csoFirstHalfPairs_mem_iff {m : ℕ} {r : Fin m} :
    r ∈ csoFirstHalfPairs m ↔ r.1 < m / 2 :=
  Iff.rfl

/-- Whenever `2 ≤ m` (at least four agents, i.e., at least two pairs), `csoFirstHalfPairs m` is
nonempty. -/
theorem csoFirstHalfPairs_nonempty {m : ℕ} (hm : 2 ≤ m) :
    (csoFirstHalfPairs m).Nonempty :=
  ⟨⟨0, by omega⟩, by simp; omega⟩

/-- Sharpness of the `2 ≤ m` threshold: for `m < 2` (`0` or `2` agents), `csoFirstHalfPairs m` is
empty. -/
theorem csoFirstHalfPairs_eq_empty_of_lt_two {m : ℕ} (hm : m < 2) :
    csoFirstHalfPairs m = ∅ := by
  ext r
  simp only [csoFirstHalfPairs_mem_iff, Set.mem_empty_iff_false, iff_false]
  omega

/-- Uniform probability measure on the finite permutation group `Equiv.Perm (Fin (2 * m))`. -/
def csoPermMeasure (m : ℕ) : Measure (Equiv.Perm (Fin (2 * m))) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoPermMeasure`. -/
theorem csoPermMeasure_def (m : ℕ) :
    csoPermMeasure m = ProbabilityTheory.uniformOn Set.univ :=
  rfl

/-- `csoPermMeasure m` is a probability measure for every `m : ℕ`. -/
instance csoInstIsProbabilityMeasurePerm (m : ℕ) :
    IsProbabilityMeasure (csoPermMeasure m) := by
  rw [csoPermMeasure_def]
  infer_instance

/-- Product uniform `[0, 1]^d` measure across the `m` tournament pairs. -/
def csoPairCubeMeasure (m d : ℕ) : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin m ↦ uniformCubeMeasure d

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoPairCubeMeasure`. -/
theorem csoPairCubeMeasure_def (m d : ℕ) :
    csoPairCubeMeasure m d = Measure.pi fun _ : Fin m ↦ uniformCubeMeasure d :=
  rfl

/-- `csoPairCubeMeasure m d` is a probability measure for all `m, d : ℕ`. -/
instance csoInstIsProbabilityMeasurePairCube (m d : ℕ) :
    IsProbabilityMeasure (csoPairCubeMeasure m d) := by
  rw [csoPairCubeMeasure_def]
  infer_instance

/-- Single-step pre-perturbation law on `CSOPreNoise m d` combining a uniform pairing permutation
with three independent uniform `[0, 1]^d` vector families `(u₁, u₂, u₃)`. -/
def csoPreNoiseMeasure (m d : ℕ) : Measure (CSOPreNoise m d) :=
  (csoPermMeasure m).prod
    ((csoPairCubeMeasure m d).prod ((csoPairCubeMeasure m d).prod (csoPairCubeMeasure m d)))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoPreNoiseMeasure`. -/
theorem csoPreNoiseMeasure_def (m d : ℕ) :
    csoPreNoiseMeasure m d =
      (csoPermMeasure m).prod
        ((csoPairCubeMeasure m d).prod ((csoPairCubeMeasure m d).prod (csoPairCubeMeasure m d))) :=
  rfl

/-- `csoPreNoiseMeasure m d` is a probability measure for all `m, d : ℕ`. -/
instance csoInstIsProbabilityMeasurePreNoise (m d : ℕ) :
    IsProbabilityMeasure (csoPreNoiseMeasure m d) := by
  rw [csoPreNoiseMeasure_def]
  infer_instance

/-- Infinite-horizon product probability measure for original CSO over `ℕ → CSOPreNoise m d`. -/
def csoMeasure (m d : ℕ) : Measure (ℕ → CSOPreNoise m d) :=
  Measure.infinitePi fun _ : ℕ ↦ csoPreNoiseMeasure m d

/-- Definitional unfolding of `Papers.arxiv_2103_11113.csoMeasure`. -/
theorem csoMeasure_def (m d : ℕ) :
    csoMeasure m d = Measure.infinitePi fun _ : ℕ ↦ csoPreNoiseMeasure m d :=
  rfl

/-- `csoMeasure m d` is a probability measure for all `m, d : ℕ`. -/
instance csoInstIsProbabilityMeasure (m d : ℕ) :
    IsProbabilityMeasure (csoMeasure m d) := by
  rw [csoMeasure_def]
  infer_instance

/-- Joint Gaussian perturbation law across the `2 * m` agents with independent isotropic
`N(0, σ I_d)` components. -/
def mCSOGaussianVecMeasure (m d : ℕ) (σ : ℝ) :
    Measure (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin (2 * m) ↦
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mCSOGaussianVecMeasure`. -/
theorem mCSOGaussianVecMeasure_def (m d : ℕ) (σ : ℝ) :
    mCSOGaussianVecMeasure m d σ =
      Measure.pi fun _ : Fin (2 * m) ↦
        ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- `mCSOGaussianVecMeasure m d σ` is a probability measure for all `m, d : ℕ` and `σ : ℝ`. -/
instance mCSOInstIsProbabilityMeasureGaussianVec (m d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (mCSOGaussianVecMeasure m d σ) := by
  rw [mCSOGaussianVecMeasure_def]
  infer_instance

/-- Canonical single-step product measure
`(csoPreNoiseMeasure m d).prod (mCSOGaussianVecMeasure m d σ)` driving `hmCSO` and `mCSO`. -/
def mCSOStepMeasure (m d : ℕ) (σ : ℝ) : Measure (CSOInnovation m d) :=
  (csoPreNoiseMeasure m d).prod (mCSOGaussianVecMeasure m d σ)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mCSOStepMeasure`. -/
theorem mCSOStepMeasure_def (m d : ℕ) (σ : ℝ) :
    mCSOStepMeasure m d σ = (csoPreNoiseMeasure m d).prod (mCSOGaussianVecMeasure m d σ) :=
  rfl

/-- `mCSOStepMeasure m d σ` is a probability measure for all `m, d : ℕ` and `σ : ℝ`. -/
instance mCSOInstIsProbabilityMeasureStep (m d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (mCSOStepMeasure m d σ) := by
  rw [mCSOStepMeasure_def]
  infer_instance

/-- Infinite-horizon product innovation measure `Measure.infinitePi (fun _ ↦ mCSOStepMeasure m d σ)`
for `hmCSO` and `mCSO`. -/
def mCSOMeasure (m d : ℕ) (σ : ℝ) : Measure (ℕ → CSOInnovation m d) :=
  Measure.infinitePi fun _ : ℕ ↦ mCSOStepMeasure m d σ

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mCSOMeasure`. -/
theorem mCSOMeasure_def (m d : ℕ) (σ : ℝ) :
    mCSOMeasure m d σ = Measure.infinitePi fun _ : ℕ ↦ mCSOStepMeasure m d σ :=
  rfl

/-- `mCSOMeasure m d σ` is a probability measure for all `m, d : ℕ` and `σ : ℝ`. -/
instance mCSOInstIsProbabilityMeasure (m d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (mCSOMeasure m d σ) := by
  rw [mCSOMeasure_def]
  infer_instance

/-- Canonical prefix innovation filtration `innovationFiltration (CSOInnovation m d)` for `hmCSO`
and `mCSO`. -/
def mCSOFiltration (m d : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → CSOInnovation m d)) :=
  innovationFiltration (CSOInnovation m d)

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mCSOFiltration`. -/
theorem mCSOFiltration_def (m d : ℕ) :
    mCSOFiltration m d = innovationFiltration (CSOInnovation m d) :=
  rfl

/-- Trajectory of the original CSO algorithm from initial positions `X₀` and velocities `V₀`. -/
def csoTrajectory {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → CSOPreNoise m d) → CSOState m d
  | 0, _ => ⟨X₀, V₀⟩
  | t + 1, ω => csoStep f φ (csoTrajectory f φ X₀ V₀ t ω) (ω t)

@[simp, grind =]
theorem csoTrajectory_zero {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → CSOPreNoise m d) :
    csoTrajectory f φ X₀ V₀ 0 ω = ⟨X₀, V₀⟩ :=
  rfl

@[simp, grind =]
theorem csoTrajectory_succ {m d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → CSOPreNoise m d) :
    csoTrajectory f φ X₀ V₀ (t + 1) ω = csoStep f φ (csoTrajectory f φ X₀ V₀ t ω) (ω t) :=
  rfl

/-- Trajectory of the heterogeneous perturbation-projection CSO (`hmCSO`) algorithm with
exploration pair set `explPairs` from initial positions `X₀` and velocities `V₀`. -/
def hmCSOTrajectory {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) (explPairs : Set (Fin m))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → CSOInnovation m d) → CSOState m d
  | 0, _ => ⟨X₀, V₀⟩
  | t + 1, ω => hmCSOStep D explPairs f φ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω) (ω t)

@[simp, grind =]
theorem hmCSOTrajectory_zero {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → CSOInnovation m d) :
    hmCSOTrajectory D explPairs f φ X₀ V₀ 0 ω = ⟨X₀, V₀⟩ :=
  rfl

@[simp, grind =]
theorem hmCSOTrajectory_succ {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → CSOInnovation m d) :
    hmCSOTrajectory D explPairs f φ X₀ V₀ (t + 1) ω =
      hmCSOStep D explPairs f φ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω) (ω t) :=
  rfl

/-- Trajectory of the full perturbation-projection CSO (`mCSO`) algorithm (`explPairs = Set.univ`)
from initial positions `X₀` and velocities `V₀`. -/
def mCSOTrajectory {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ℕ → CSOInnovation m d) → CSOState m d :=
  hmCSOTrajectory D Set.univ f φ X₀ V₀

/-- Definitional unfolding of `Papers.arxiv_2103_11113.mCSOTrajectory`. -/
theorem mCSOTrajectory_def {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    mCSOTrajectory D f φ X₀ V₀ = hmCSOTrajectory D Set.univ f φ X₀ V₀ :=
  rfl

@[simp, grind =]
theorem mCSOTrajectory_zero {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → CSOInnovation m d) :
    mCSOTrajectory D f φ X₀ V₀ 0 ω = ⟨X₀, V₀⟩ :=
  rfl

@[simp, grind =]
theorem mCSOTrajectory_succ {m d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → CSOInnovation m d) :
    mCSOTrajectory D f φ X₀ V₀ (t + 1) ω =
      mCSOStep D f φ (mCSOTrajectory D f φ X₀ V₀ t ω) (ω t) :=
  rfl

end DynamicsAndMeasures

/-! ### 4. Verification of `(C1)`–`(C3)` and Almost-Sure Global Convergence -/

section ConvergenceProofs

/-- Single-step domain preservation for `hmCSOStep`: if `D` is compact and all agents of `s` lie in
`D`, then all agents of `hmCSOStep D explPairs f φ s ω` lie in `D`. -/
theorem hmCSOStep_pos_mem {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    {s : CSOState m d} (hs : ∀ k, s.pos k ∈ D) (ω : CSOInnovation m d) (k : Fin (2 * m)) :
    (hmCSOStep D explPairs f φ s ω).pos k ∈ D := by
  have hne : D.Nonempty := ⟨s.pos k, hs k⟩
  rcases csoEq_winner_or_loser f s ω.1.1 k with hwin | hlos
  · rw [hwin, hmCSOStep_pos_winner]
    exact hs _
  · rw [hlos]
    by_cases hr : csoPairOfAgent ω.1.1 k ∈ explPairs
    · rw [hmCSOStep_pos_loser_of_mem D f φ s ω hr]
      exact ppUpdate_mem hD hne _ _
    · rw [hmCSOStep_pos_loser_of_notMem D f φ s ω hr]
      exact CompactProjection.metricProjection_mem hD hne _

/-- **Condition `(C1)` for `hmCSO`**: if `D` is compact and every initial position `X₀ i` belongs
to `D`, then the `hmCSO` position swarm remains inside `D` at all iterations and sample paths. -/
theorem hmCSO_isDomainInvariant {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ D) :
    IsDomainInvariantSwarm D
      (fun t ω ↦ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos) := by
  rw [isDomainInvariantSwarm_iff]
  intro t
  induction t with
  | zero => exact fun _ i ↦ hX₀ i
  | succ t ih => exact fun ω i ↦ hmCSOStep_pos_mem hD explPairs f φ (ih ω) (ω t) i

/-- **Condition `(C1)` for `mCSO`**: if `D` is compact and every initial position `X₀ i` belongs to
`D`, then the `mCSO` position swarm remains inside `D` at all iterations and sample paths. -/
theorem mCSO_isDomainInvariant {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ D) :
    IsDomainInvariantSwarm D (fun t ω ↦ (mCSOTrajectory D f φ X₀ V₀ t ω).pos) :=
  hmCSO_isDomainInvariant hD Set.univ f φ V₀ hX₀

private lemma measurable_obj_at_pos {Ω : Type*} {m₀ : MeasurableSpace Ω} {m d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {S : Ω → CSOState m d} (hS : Measurable[m₀] S)
    (hmem : ∀ ω k, (S ω).pos k ∈ D) (k : Fin (2 * m)) :
    Measurable[m₀] (fun ω ↦ f ((S ω).pos k)) := by
  have hf_meas : Measurable (D.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  have hpos_k : Measurable[m₀] (fun ω ↦ (S ω).pos k) :=
    (measurable_pi_apply k).comp (csoState_measurable_pos.comp hS)
  exact hf_meas.comp (hpos_k.subtype_mk (h := fun ω ↦ hmem ω k))

private lemma measurableSet_csoCmp {Ω : Type*} {m₀ : MeasurableSpace Ω} {m d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {S : Ω → CSOState m d} (hS : Measurable[m₀] S)
    (hmem : ∀ ω k, (S ω).pos k ∈ D) {ξ : Ω → CSOPreNoise m d} (hξ : Measurable[m₀] ξ)
    (r : Fin m) :
    MeasurableSet[m₀]
      {ω | f ((S ω).pos (csoPairFirst (ξ ω).1 r)) <
        f ((S ω).pos (csoPairSecond (ξ ω).1 r))} := by
  let _ : MeasurableSpace Ω := m₀
  have hπ : Measurable (fun ω ↦ (ξ ω).1) := measurable_fst.comp hξ
  have hp1 : Measurable (fun ω ↦ csoPairFirst (ξ ω).1 r) :=
    (Measurable.of_discrete (f := fun π ↦ csoPairFirst π r)).comp hπ
  have hp2 : Measurable (fun ω ↦ csoPairSecond (ξ ω).1 r) :=
    (Measurable.of_discrete (f := fun π ↦ csoPairSecond π r)).comp hπ
  have hf1 : Measurable (fun ω ↦ f ((S ω).pos (csoPairFirst (ξ ω).1 r))) :=
    measurable_select_of_measurableSet_fiber
      (Y := fun ω k ↦ f ((S ω).pos k)) (idx := fun ω ↦ csoPairFirst (ξ ω).1 r)
      (fun k ↦ measurable_obj_at_pos hf hS hmem k)
      (fun k ↦ hp1 (measurableSet_singleton k))
  have hf2 : Measurable (fun ω ↦ f ((S ω).pos (csoPairSecond (ξ ω).1 r))) :=
    measurable_select_of_measurableSet_fiber
      (Y := fun ω k ↦ f ((S ω).pos k)) (idx := fun ω ↦ csoPairSecond (ξ ω).1 r)
      (fun k ↦ measurable_obj_at_pos hf hS hmem k)
      (fun k ↦ hp2 (measurableSet_singleton k))
  exact measurableSet_lt hf1 hf2

private lemma measurable_ite_on {Ω β : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace β]
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet[m₀] {ω | P ω})
    {f g : Ω → β} (hf : Measurable[m₀] f) (hg : Measurable[m₀] g) :
    Measurable[m₀] (fun ω ↦ if P ω then f ω else g ω) := by
  let _ : MeasurableSpace Ω := m₀
  intro U hU
  have hpre : (fun ω ↦ if P ω then f ω else g ω) ⁻¹' U =
      ({ω | P ω} ∩ f ⁻¹' U) ∪ ({ω | P ω}ᶜ ∩ g ⁻¹' U) := by
    ext ω
    by_cases h : P ω <;> simp [h]
  rw [hpre]
  exact (hP.inter (hf hU)).union (hP.compl.inter (hg hU))

private lemma measurable_csoWinner_on {Ω : Type*} {m₀ : MeasurableSpace Ω} {m d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {S : Ω → CSOState m d} (hS : Measurable[m₀] S)
    (hmem : ∀ ω k, (S ω).pos k ∈ D) {ξ : Ω → CSOPreNoise m d} (hξ : Measurable[m₀] ξ)
    (r : Fin m) :
    Measurable[m₀] (fun ω ↦ csoWinner f (S ω) (ξ ω).1 r) := by
  let _ : MeasurableSpace Ω := m₀
  have hπ : Measurable (fun ω ↦ (ξ ω).1) := measurable_fst.comp hξ
  exact measurable_ite_on (measurableSet_csoCmp hf hS hmem hξ r)
    ((Measurable.of_discrete (f := fun π ↦ csoPairFirst π r)).comp hπ)
    ((Measurable.of_discrete (f := fun π ↦ csoPairSecond π r)).comp hπ)

private lemma measurable_csoLoser_on {Ω : Type*} {m₀ : MeasurableSpace Ω} {m d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) {S : Ω → CSOState m d} (hS : Measurable[m₀] S)
    (hmem : ∀ ω k, (S ω).pos k ∈ D) {ξ : Ω → CSOPreNoise m d} (hξ : Measurable[m₀] ξ)
    (r : Fin m) :
    Measurable[m₀] (fun ω ↦ csoLoser f (S ω) (ξ ω).1 r) := by
  let _ : MeasurableSpace Ω := m₀
  have hπ : Measurable (fun ω ↦ (ξ ω).1) := measurable_fst.comp hξ
  exact measurable_ite_on (measurableSet_csoCmp hf hS hmem hξ r)
    ((Measurable.of_discrete (f := fun π ↦ csoPairSecond π r)).comp hπ)
    ((Measurable.of_discrete (f := fun π ↦ csoPairFirst π r)).comp hπ)

private lemma measurable_csoLoserVel_on {Ω : Type*} {m₀ : MeasurableSpace Ω} {m d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f D) (φ : ℝ) {S : Ω → CSOState m d} (hS : Measurable[m₀] S)
    (hmem : ∀ ω k, (S ω).pos k ∈ D) {ξ : Ω → CSOPreNoise m d} (hξ : Measurable[m₀] ξ)
    (r : Fin m) :
    Measurable[m₀]
      (fun ω ↦ csoLoserVel f φ (S ω) (ξ ω).1 (ξ ω).2.1 (ξ ω).2.2.1 (ξ ω).2.2.2 r) := by
  let _ : MeasurableSpace Ω := m₀
  have hwin : Measurable (fun ω ↦ csoWinner f (S ω) (ξ ω).1 r) :=
    measurable_csoWinner_on hf hS hmem hξ r
  have hlos : Measurable (fun ω ↦ csoLoser f (S ω) (ξ ω).1 r) :=
    measurable_csoLoser_on hf hS hmem hξ r
  have hpos_all : ∀ k, Measurable (fun ω ↦ (S ω).pos k) := fun k ↦
    (measurable_pi_apply k).comp (csoState_measurable_pos.comp hS)
  have hvel_all : ∀ k, Measurable (fun ω ↦ (S ω).vel k) := fun k ↦
    (measurable_pi_apply k).comp (csoState_measurable_vel.comp hS)
  have hvel_los : Measurable (fun ω ↦ (S ω).vel (csoLoser f (S ω) (ξ ω).1 r)) :=
    measurable_select_of_measurableSet_fiber
      (Y := fun ω k ↦ (S ω).vel k) (idx := fun ω ↦ csoLoser f (S ω) (ξ ω).1 r)
      hvel_all (fun k ↦ hlos (measurableSet_singleton k))
  have hpos_win : Measurable (fun ω ↦ (S ω).pos (csoWinner f (S ω) (ξ ω).1 r)) :=
    measurable_select_of_measurableSet_fiber
      (Y := fun ω k ↦ (S ω).pos k) (idx := fun ω ↦ csoWinner f (S ω) (ξ ω).1 r)
      hpos_all (fun k ↦ hwin (measurableSet_singleton k))
  have hpos_los : Measurable (fun ω ↦ (S ω).pos (csoLoser f (S ω) (ξ ω).1 r)) :=
    measurable_select_of_measurableSet_fiber
      (Y := fun ω k ↦ (S ω).pos k) (idx := fun ω ↦ csoLoser f (S ω) (ξ ω).1 r)
      hpos_all (fun k ↦ hlos (measurableSet_singleton k))
  have hmean : Measurable (fun ω ↦ csoSwarmMean (S ω).pos) :=
    csoMeasurable_swarmMean.comp (csoState_measurable_pos.comp hS)
  have hu1 : Measurable (fun ω ↦ (ξ ω).2.1 r) :=
    (measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp hξ))
  have hu2 : Measurable (fun ω ↦ (ξ ω).2.2.1 r) :=
    (measurable_pi_apply r).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hξ)))
  have hu3 : Measurable (fun ω ↦ (ξ ω).2.2.2 r) :=
    (measurable_pi_apply r).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hξ)))
  exact Measurable.add
    (Measurable.add (Measurable.hadamard hu1 hvel_los)
      (Measurable.hadamard hu2 (Measurable.sub hpos_win hpos_los)))
    (Measurable.const_smul (Measurable.hadamard hu3 (Measurable.sub hmean hpos_los)) φ)

private lemma measurable_hmCSOStep_on {Ω : Type*} {m₀ : MeasurableSpace Ω} {m d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (explPairs : Set (Fin m))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (φ : ℝ)
    {S : Ω → CSOState m d} (hS : Measurable[m₀] S) (hmem : ∀ ω k, (S ω).pos k ∈ D)
    {ξ : Ω → CSOPreNoise m d} (hξ : Measurable[m₀] ξ)
    {W : Ω → Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (hW : Measurable[m₀] W) :
    Measurable[m₀] (fun ω ↦ hmCSOStep D explPairs f φ (S ω) (ξ ω, W ω)) := by
  let _ : MeasurableSpace Ω := m₀
  have hπ : Measurable (fun ω ↦ (ξ ω).1) := measurable_fst.comp hξ
  have hpair : ∀ k, Measurable (fun ω ↦ csoPairOfAgent (ξ ω).1 k) := fun k ↦
    (Measurable.of_discrete (f := fun π ↦ csoPairOfAgent π k)).comp hπ
  have hWk : ∀ k, MeasurableSet
      {ω | k = csoWinner f (S ω) (ξ ω).1 (csoPairOfAgent (ξ ω).1 k)} := fun k ↦
    measurableSet_eq_fun measurable_const <|
      measurable_select_of_measurableSet_fiber
        (Y := fun ω r ↦ csoWinner f (S ω) (ξ ω).1 r)
        (idx := fun ω ↦ csoPairOfAgent (ξ ω).1 k)
        (fun r ↦ measurable_csoWinner_on hf hS hmem hξ r)
        (fun r ↦ hpair k (measurableSet_singleton r))
  have hvel_sel : ∀ k, Measurable
      (fun ω ↦ csoLoserVel f φ (S ω) (ξ ω).1 (ξ ω).2.1 (ξ ω).2.2.1 (ξ ω).2.2.2
        (csoPairOfAgent (ξ ω).1 k)) := fun k ↦
    measurable_select_of_measurableSet_fiber
      (Y := fun ω r ↦ csoLoserVel f φ (S ω) (ξ ω).1 (ξ ω).2.1 (ξ ω).2.2.1 (ξ ω).2.2.2 r)
      (idx := fun ω ↦ csoPairOfAgent (ξ ω).1 k)
      (fun r ↦ measurable_csoLoserVel_on hf φ hS hmem hξ r)
      (fun r ↦ hpair k (measurableSet_singleton r))
  refine csoState_measurable_mk
    (pos := fun ω ↦ (hmCSOStep D explPairs f φ (S ω) (ξ ω, W ω)).pos)
    (vel := fun ω ↦ (hmCSOStep D explPairs f φ (S ω) (ξ ω, W ω)).vel)
    (measurable_pi_iff.mpr fun k ↦ ?_)
    (measurable_pi_iff.mpr fun k ↦ ?_)
  · have hpos_k : Measurable (fun ω ↦ (S ω).pos k) :=
      (measurable_pi_apply k).comp (csoState_measurable_pos.comp hS)
    have hcand : Measurable
        (fun ω ↦ (S ω).pos k +
          csoLoserVel f φ (S ω) (ξ ω).1 (ξ ω).2.1 (ξ ω).2.2.1 (ξ ω).2.2.2
            (csoPairOfAgent (ξ ω).1 k)) :=
      Measurable.add hpos_k (hvel_sel k)
    have hWk_noise : Measurable (fun ω ↦ W ω k) := (measurable_pi_apply k).comp hW
    let branch : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun r ↦ by
      classical
      exact if r ∈ explPairs then
        fun ω ↦ ppUpdate D
          ((S ω).pos k + csoLoserVel f φ (S ω) (ξ ω).1 (ξ ω).2.1 (ξ ω).2.2.1 (ξ ω).2.2.2
            (csoPairOfAgent (ξ ω).1 k)) (W ω k)
      else
        fun ω ↦ CompactProjection.metricProjection D
          ((S ω).pos k + csoLoserVel f φ (S ω) (ξ ω).1 (ξ ω).2.1 (ξ ω).2.2.1 (ξ ω).2.2.2
            (csoPairOfAgent (ξ ω).1 k))
    have hbranch : ∀ r, Measurable (branch r) := fun r ↦ by
      classical
      dsimp only [branch]
      split_ifs
      · exact (measurable_ppUpdate D).comp (Measurable.prodMk hcand hWk_noise)
      · exact (CompactProjection.measurable_metricProjection D).comp hcand
    have hlos_update : Measurable (fun ω ↦ branch (csoPairOfAgent (ξ ω).1 k) ω) :=
      measurable_select_of_measurableSet_fiber
        (Y := fun ω r ↦ branch r ω) (idx := fun ω ↦ csoPairOfAgent (ξ ω).1 k)
        hbranch (fun r ↦ hpair k (measurableSet_singleton r))
    have heq : (fun ω ↦ (hmCSOStep D explPairs f φ (S ω) (ξ ω, W ω)).pos k) =
        fun ω ↦ if k = csoWinner f (S ω) (ξ ω).1 (csoPairOfAgent (ξ ω).1 k) then
          (S ω).pos k
        else
          branch (csoPairOfAgent (ξ ω).1 k) ω := by
      funext ω
      dsimp only [hmCSOStep, branch]
      congr 1
      classical
      split_ifs <;> rfl
    rw [heq]
    exact measurable_ite_on (hWk k) hpos_k hlos_update
  · exact measurable_ite_on (hWk k)
      ((measurable_pi_apply k).comp (csoState_measurable_vel.comp hS)) (hvel_sel k)

/-- When `D` is compact, `f` is continuous on `D`, and `∀ i, X₀ i ∈ D`, the full state trajectory
`hmCSOTrajectory D explPairs f φ X₀ V₀` is adapted to `mCSOFiltration m d`. -/
theorem hmCSO_adapted {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (explPairs : Set (Fin m)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (φ : ℝ) {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)}
    (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    Adapted (mCSOFiltration m d) (hmCSOTrajectory D explPairs f φ X₀ V₀) := by
  have hinv := hmCSO_isDomainInvariant hD explPairs f φ V₀ hX₀
  rw [mCSOFiltration_def]
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable[innovationFiltration (CSOInnovation m d) (t + 1)]
        (hmCSOTrajectory D explPairs f φ X₀ V₀ t) :=
      ih.mono ((innovationFiltration (CSOInnovation m d)).mono (Nat.le_succ t)) le_rfl
    have hcur : Measurable[innovationFiltration (CSOInnovation m d) (t + 1)]
        (fun ω : ℕ → CSOInnovation m d ↦ ω t) :=
      measurable_eval_lt_innovationFiltration (Nat.lt_succ_self t)
    exact measurable_hmCSOStep_on explPairs hf φ hprev (hinv.mem t)
      (measurable_fst.comp hcur) (measurable_snd.comp hcur)

/-- When `D` is compact, `f` is continuous on `D`, and `∀ i, X₀ i ∈ D`, the position process of
`hmCSOTrajectory` is adapted to `mCSOFiltration m d`. -/
theorem hmCSO_pos_adapted {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    (explPairs : Set (Fin m)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (φ : ℝ) {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)}
    (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    Adapted (mCSOFiltration m d)
      (fun t ω ↦ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos) :=
  fun t ↦ csoState_measurable_pos.comp (hmCSO_adapted hD explPairs hf φ V₀ hX₀ t)

/-- Adaptedness of `mCSOTrajectory` to `mCSOFiltration m d`. -/
theorem mCSO_adapted {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (φ : ℝ)
    {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ D) :
    Adapted (mCSOFiltration m d) (mCSOTrajectory D f φ X₀ V₀) :=
  hmCSO_adapted hD Set.univ hf φ V₀ hX₀

/-- Adaptedness of the `mCSOTrajectory` position process to `mCSOFiltration m d`. -/
theorem mCSO_pos_adapted {m d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (φ : ℝ)
    {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ D) :
    Adapted (mCSOFiltration m d) (fun t ω ↦ (mCSOTrajectory D f φ X₀ V₀ t ω).pos) :=
  hmCSO_pos_adapted hD Set.univ hf φ V₀ hX₀

private lemma mCSOMeasure_map_noise_coord {m d : ℕ} {σ : ℝ} (hσ : 0 < σ) (t : ℕ)
    (k : Fin (2 * m)) :
    (mCSOMeasure m d σ).map (fun ω ↦ (ω t).2 k) =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal 0
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) z)) := by
  have hcomp : (fun ω : ℕ → CSOInnovation m d ↦ (ω t).2 k) =
      (fun w : Fin (2 * m) → EuclideanSpace ℝ (Fin d) ↦ w k) ∘ (fun ω ↦ (ω t).2) := rfl
  have hsnd : Measurable (fun ω : ℕ → CSOInnovation m d ↦ (ω t).2) :=
    measurable_snd.comp (measurable_pi_apply t)
  rw [mCSOMeasure_def, mCSOStepMeasure_def, hcomp,
    ← Measure.map_map (measurable_pi_apply k) hsnd,
    map_snd_infinitePi_prod (csoPreNoiseMeasure m d) (mCSOGaussianVecMeasure m d σ) t,
    mCSOGaussianVecMeasure_def,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (2 * m) ↦
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (σ • (1 : Matrix (Fin d) (Fin d) ℝ))) k).map_eq,
    multivariateGaussian_zero_smul_one_eq_withDensity hσ]

/-- **Condition `(C2)` for `hmCSO`**: whenever `explPairs` is nonempty and `0 < σ`, the `hmCSO`
position swarm on a compact domain `D` satisfies `IsExploratorySwarm` under `mCSOMeasure m d σ`
with respect to `mCSOFiltration m d`. -/
theorem hmCSO_isExploratory {d m : ℕ} [NeZero m]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {explPairs : Set (Fin m)} (hexpl : explPairs.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (φ : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ D) :
    IsExploratorySwarm (mCSOMeasure m d σ) (mCSOFiltration m d) D f
      (fun t ω ↦ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos) := by
  obtain ⟨r₀, hr₀⟩ := hexpl
  have hne : D.Nonempty := ⟨X₀ 0, hX₀ 0⟩
  have hinv := hmCSO_isDomainInvariant hD explPairs f φ V₀ hX₀
  have hadapt := hmCSO_adapted hD explPairs hf φ V₀ hX₀
  have hpos_adapt := hmCSO_pos_adapted hD explPairs hf φ V₀ hX₀
  obtain ⟨α, hα_pos, hp⟩ := exists_hasUniformLowerDensityOn_multivariateGaussian hD hσ
  let 𝒢 : ℕ → MeasurableSpace (ℕ → CSOInnovation m d) :=
    splitInnovationSigma (CSOPreNoise m d) (Fin (2 * m) → EuclideanSpace ℝ (Fin d))
  let idx : ℕ → (ℕ → CSOInnovation m d) → Fin (2 * m) :=
    fun t ω ↦ csoLoser f (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω) (ω t).1.1 r₀
  let X' : ℕ → (ℕ → CSOInnovation m d) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦
      (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos (idx t ω) +
        csoLoserVel f φ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω)
          (ω t).1.1 (ω t).1.2.1 (ω t).1.2.2.1 (ω t).1.2.2.2 r₀
  have hS_G : ∀ t, Measurable[𝒢 t] (hmCSOTrajectory D explPairs f φ X₀ V₀ t) := fun t ↦
    measurable_of_innovationFiltration_splitInnovationSigma
      (mCSOFiltration_def m d ▸ hadapt t)
  have hξ_G : ∀ t, Measurable[𝒢 t] (fun ω : ℕ → CSOInnovation m d ↦ (ω t).1) :=
    fun t ↦ measurable_fst_splitInnovationSigma t
  have hidx_meas : ∀ t, Measurable[𝒢 t] (idx t) := fun t ↦
    measurable_csoLoser_on hf (hS_G t) (hinv.mem t) (hξ_G t) r₀
  have hX'_meas : ∀ t, Measurable[𝒢 t] (X' t) := fun t ↦ by
    have hpos_los : Measurable[𝒢 t]
        (fun ω ↦ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos (idx t ω)) :=
      measurable_select_of_measurableSet_fiber
        (fun k ↦ (measurable_pi_apply k).comp (csoState_measurable_pos.comp (hS_G t)))
        (fun k ↦ hidx_meas t (measurableSet_singleton k))
    exact hpos_los.add (measurable_csoLoserVel_on hf φ (hS_G t) (hinv.mem t) (hξ_G t) r₀)
  refine (isDomainInvariant_and_isExploratory_of_random_pp
    (μ := mCSOMeasure m d σ) (ℱ := mCSOFiltration m d) hD hne f
    (X := fun t ω ↦ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos)
    (fun _ i ↦ hX₀ i)
    (fun t ω i ↦ ⟨(hmCSOTrajectory D explPairs f φ X₀ V₀ (t + 1) ω).pos i,
      (CompactProjection.metricProjection_eq_self hD (hinv.mem (t + 1) ω i)).symm⟩)
    (fun t i ↦ (measurable_pi_apply i).comp
      ((hpos_adapt (t + 1)).mono ((mCSOFiltration m d).le (t + 1)) le_rfl))
    (𝒢 := 𝒢)
    (fun t ↦ mCSOFiltration_def m d ▸ le_splitInnovationSigma _ _ t)
    (fun t ↦ splitInnovationSigma_le _ _ t)
    (idx := idx) (fun t i ↦ hidx_meas t (measurableSet_singleton i))
    (X' := X') hX'_meas
    (W := fun t ω ↦ (ω t).2) (fun t ↦ measurable_snd.comp (measurable_pi_apply t))
    (fun t ↦ by
      rw [mCSOMeasure_def]
      exact indep_splitInnovationSigma_snd
        (csoPreNoiseMeasure m d) (mCSOGaussianVecMeasure m d σ) t)
    (p := fun _ _ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ)))
    hα_pos
    (fun t i ↦ mCSOMeasure_map_noise_coord hσ t i)
    (fun _ _ ↦ hp)
    (fun t ω ↦ hmCSOStep_pos_loser_of_mem D f φ _ (ω t) hr₀)).2

/-- **Condition `(C2)` for `mCSO`**: for `m ≠ 0` and `0 < σ`, the `mCSO` position swarm on a
compact domain `D` satisfies `IsExploratorySwarm` under `mCSOMeasure m d σ` with respect to
`mCSOFiltration m d`. -/
theorem mCSO_isExploratory {d m : ℕ} [NeZero m]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (φ : ℝ)
    {σ : ℝ} (hσ : 0 < σ)
    {X₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)} (V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ D) :
    IsExploratorySwarm (mCSOMeasure m d σ) (mCSOFiltration m d) D f
      (fun t ω ↦ (mCSOTrajectory D f φ X₀ V₀ t ω).pos) :=
  hmCSO_isExploratory hD ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩, Set.mem_univ _⟩ hf φ hσ V₀ hX₀

/-- Deterministic step-by-step objective non-increase for original `csoStep`: the swarm minimum
after `csoStep` never exceeds the swarm minimum before the step. -/
theorem csoStep_swarmMinVal_le {d m : ℕ} [NeZero m] (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ξ : CSOPreNoise m d) :
    swarmMinVal f (csoStep f φ s ξ).pos ≤ swarmMinVal f s.pos := by
  obtain ⟨kStar, hkStar⟩ := exists_eq_swarmMinVal f s.pos
  let wStar := csoWinner f s ξ.1 (csoPairOfAgent ξ.1 kStar)
  calc
    swarmMinVal f (csoStep f φ s ξ).pos
      ≤ f ((csoStep f φ s ξ).pos wStar) := swarmMinVal_le f _ wStar
    _ = f (s.pos wStar) := by rw [csoStep_pos_winner]
    _ ≤ f (s.pos kStar) := csoWinner_obj_le_of_pairOfAgent f s ξ.1 kStar
    _ = swarmMinVal f s.pos := hkStar

/-- Deterministic step-by-step objective non-increase for `hmCSOStep`: because every pair winner
retains its position, the swarm minimum after `hmCSOStep` never exceeds the prior swarm minimum. -/
theorem hmCSOStep_swarmMinVal_le {d m : ℕ} [NeZero m] (D : Set (EuclideanSpace ℝ (Fin d)))
    (explPairs : Set (Fin m)) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (s : CSOState m d) (ω : CSOInnovation m d) :
    swarmMinVal f (hmCSOStep D explPairs f φ s ω).pos ≤ swarmMinVal f s.pos := by
  obtain ⟨kStar, hkStar⟩ := exists_eq_swarmMinVal f s.pos
  let wStar := csoWinner f s ω.1.1 (csoPairOfAgent ω.1.1 kStar)
  calc
    swarmMinVal f (hmCSOStep D explPairs f φ s ω).pos
      ≤ f ((hmCSOStep D explPairs f φ s ω).pos wStar) := swarmMinVal_le f _ wStar
    _ = f (s.pos wStar) := by rw [hmCSOStep_pos_winner]
    _ ≤ f (s.pos kStar) := csoWinner_obj_le_of_pairOfAgent f s ω.1.1 kStar
    _ = swarmMinVal f s.pos := hkStar

/-- **Condition `(C3)` for original CSO**: the original CSO trajectory is time-improving under any
measure `μ` on `ℕ → CSOPreNoise m d`. -/
theorem cso_isTimeImproving {d m : ℕ} [NeZero m] (μ : Measure (ℕ → CSOPreNoise m d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f (fun t ω ↦ (csoTrajectory f φ X₀ V₀ t ω).pos) := by
  rw [isTimeImprovingSwarm_iff]
  exact fun t ↦ Eventually.of_forall fun ω ↦
    csoStep_swarmMinVal_le f φ (csoTrajectory f φ X₀ V₀ t ω) (ω t)

/-- **Condition `(C3)` for `hmCSO`**: the `hmCSO` trajectory is time-improving under any measure
`μ` on `ℕ → CSOInnovation m d`. -/
theorem hmCSO_isTimeImproving {d m : ℕ} [NeZero m] (μ : Measure (ℕ → CSOInnovation m d))
    (D : Set (EuclideanSpace ℝ (Fin d))) (explPairs : Set (Fin m))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f (fun t ω ↦ (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos) := by
  rw [isTimeImprovingSwarm_iff]
  exact fun t ↦ Eventually.of_forall fun ω ↦
    hmCSOStep_swarmMinVal_le D explPairs f φ
      (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω) (ω t)

/-- **Condition `(C3)` for `mCSO`**: the `mCSO` trajectory is time-improving under any measure `μ`
on `ℕ → CSOInnovation m d`. -/
theorem mCSO_isTimeImproving {d m : ℕ} [NeZero m] (μ : Measure (ℕ → CSOInnovation m d))
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    IsTimeImprovingSwarm μ f (fun t ω ↦ (mCSOTrajectory D f φ X₀ V₀ t ω).pos) :=
  hmCSO_isTimeImproving μ D Set.univ f φ X₀ V₀

/-- **Almost-sure global convergence of `hmCSO`**: if `D ⊆ EuclideanSpace ℝ (Fin d)` is compact,
`f` is continuous on `D` and attains its global minimum on `D` at an interior point of `D`,
`explPairs` is nonempty, `0 < σ`, and all initial agents `X₀ i` lie in `D`, then
`swarmMinVal f (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos` converges almost surely under
`mCSOMeasure m d σ` to `sInf (f '' D)`. -/
theorem hmCSO_ae_tendsto_sInf {d m : ℕ} [NeZero m]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {explPairs : Set (Fin m)} (hexpl : explPairs.Nonempty)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (φ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mCSOMeasure m d σ,
      Filter.Tendsto (fun t ↦ swarmMinVal f (hmCSOTrajectory D explPairs f φ X₀ V₀ t ω).pos)
        Filter.atTop (nhds (sInf (f '' D))) :=
  ae_tendsto_swarmMinVal_sInf hD hf hmin
    (hmCSO_pos_adapted hD explPairs hf φ V₀ hX₀)
    (hmCSO_isDomainInvariant hD explPairs f φ V₀ hX₀)
    (hmCSO_isExploratory hD hexpl hf φ hσ V₀ hX₀)
    (hmCSO_isTimeImproving (mCSOMeasure m d σ) D explPairs f φ X₀ V₀)

/-- **Almost-sure global convergence of `mCSO`**: if `D ⊆ EuclideanSpace ℝ (Fin d)` is compact,
`f` is continuous on `D` and attains its global minimum on `D` at an interior point of `D`,
`0 < σ`, and all initial agents `X₀ i` lie in `D`, then
`swarmMinVal f (mCSOTrajectory D f φ X₀ V₀ t ω).pos` converges almost surely under
`mCSOMeasure m d σ` to `sInf (f '' D)`. -/
theorem mCSO_ae_tendsto_sInf
    {d m : ℕ} [NeZero m]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (φ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mCSOMeasure m d σ,
      Filter.Tendsto (fun t ↦ swarmMinVal f (mCSOTrajectory D f φ X₀ V₀ t ω).pos)
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmCSO_ae_tendsto_sInf hD ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩, Set.mem_univ _⟩
    hf hmin φ hσ X₀ V₀ hX₀

/-- **Almost-sure global convergence of first-half `hmCSO`**: for `2 ≤ m` (`2 * m ≥ 4` agents),
perturbing only losers in `csoFirstHalfPairs m` yields almost-sure global convergence to
`sInf (f '' D)` under `mCSOMeasure m d σ`. -/
theorem hmCSO_firstHalf_ae_tendsto_sInf {d m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D)
    (hmin : ∃ x₀ ∈ interior D, IsMinOn f D x₀)
    (φ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (X₀ V₀ : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (hX₀ : ∀ i, X₀ i ∈ D) :
    ∀ᵐ ω ∂mCSOMeasure m d σ,
      Filter.Tendsto
        (fun t ↦ swarmMinVal f (hmCSOTrajectory D (csoFirstHalfPairs m) f φ X₀ V₀ t ω).pos)
        Filter.atTop (nhds (sInf (f '' D))) :=
  hmCSO_ae_tendsto_sInf hD (csoFirstHalfPairs_nonempty hm) hf hmin φ hσ X₀ V₀ hX₀

end ConvergenceProofs

/-! ### 5. Multi-Modal Rastrigin Benchmark Instantiation (Section V Settings) -/

section BenchmarkInstantiation

/-- When all `2 * m` (`m ≠ 0`) agents start at a common point `x₀` with zero initial velocity, the
original unperturbed CSO trajectory remains immobilized at `(pos = const x₀, vel = 0)` for all
iterations `t : ℕ` and all pre-noise sample paths `ω`. -/
theorem csoTrajectory_const_zero_eq {m d : ℕ} [NeZero m] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : ℕ → CSOPreNoise m d) :
    csoTrajectory f φ (fun _ ↦ x₀) 0 t ω = ⟨fun _ ↦ x₀, 0⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [csoTrajectory_succ, ih]
    have hvel_zero : ∀ r : Fin m,
        csoLoserVel f φ ⟨fun _ ↦ x₀, 0⟩ (ω t).1 (ω t).2.1 (ω t).2.2.1 (ω t).2.2.2 r = 0 := by
      intro r
      rw [csoLoserVel_def]
      ext j
      simp [hadamard_apply]
    ext k j <;> simp [csoStep, hvel_zero]

/-- **Intended-domain instantiation of `mCSO` on the Rastrigin benchmark**: for `32 = 2 * 16`
agents (`m = 16`), social factor `φ = 0`, and Gaussian perturbation variance `σ = 0.005 ^ 2` over
the compact hypercube `hypercubeBox d 5`, `mCSOTrajectory` converges almost surely to the global
minimum `0` of `rastriginFun d` from any initial swarm in `hypercubeBox d 5`. -/
theorem mCSO_rastrigin_ae_tendsto_zero {d : ℕ}
    (X₀ V₀ : Fin (2 * 16) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ hypercubeBox d 5) :
    ∀ᵐ ω ∂mCSOMeasure 16 d (0.005 ^ 2),
      Filter.Tendsto
        (fun t ↦ swarmMinVal (rastriginFun d)
          (mCSOTrajectory (hypercubeBox d 5) (rastriginFun d) 0 X₀ V₀ t ω).pos)
        Filter.atTop (nhds 0) := by
  have hconv := mCSO_ae_tendsto_sInf (d := d) (m := 16)
    (isCompact_hypercubeBox d 5) (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (d := d) (r := 5) (by norm_num))
    0 (σ := 0.005 ^ 2) (by norm_num) X₀ V₀ hX₀
  rwa [sInf_rastriginFun_hypercubeBox (d := d) (r := 5) (by norm_num)] at hconv

/-- **Intended-domain instantiation of first-half `hmCSO` on the Rastrigin benchmark**: for
`32 = 2 * 16` agents (`m = 16`), `φ = 0`, and `σ = 0.005 ^ 2` over `hypercubeBox d 5`,
`hmCSOTrajectory` with `csoFirstHalfPairs 16` converges almost surely to the global minimum `0` of
`rastriginFun d` from any initial swarm in `hypercubeBox d 5`. -/
theorem hmCSO_firstHalf_rastrigin_ae_tendsto_zero {d : ℕ}
    (X₀ V₀ : Fin (2 * 16) → EuclideanSpace ℝ (Fin d))
    (hX₀ : ∀ i, X₀ i ∈ hypercubeBox d 5) :
    ∀ᵐ ω ∂mCSOMeasure 16 d (0.005 ^ 2),
      Filter.Tendsto
        (fun t ↦ swarmMinVal (rastriginFun d)
          (hmCSOTrajectory (hypercubeBox d 5) (csoFirstHalfPairs 16)
            (rastriginFun d) 0 X₀ V₀ t ω).pos)
        Filter.atTop (nhds 0) := by
  have hconv := hmCSO_firstHalf_ae_tendsto_sInf (d := d) (m := 16) (by norm_num)
    (isCompact_hypercubeBox d 5) (continuous_rastriginFun d).continuousOn
    (exists_interior_isMinOn_rastriginFun_hypercubeBox (d := d) (r := 5) (by norm_num))
    0 (σ := 0.005 ^ 2) (by norm_num) X₀ V₀ hX₀
  rwa [sInf_rastriginFun_hypercubeBox (d := d) (r := 5) (by norm_num)] at hconv

/-- **Escape from a strict suboptimal local minimum on multi-modal Rastrigin**: in any positive
dimension `d` (`[NeZero d]`), `rastriginFun d` admits a strict suboptimal local minimum
`x_loc ∈ interior (hypercubeBox d 5)` (`0 < rastriginFun d x_loc`) such that when all `32` agents
start at `x_loc` with zero initial velocity (`φ = 0`, `σ = 0.005 ^ 2`), original `csoTrajectory`
remains permanently trapped at objective value `rastriginFun d x_loc > 0`, whereas both
`mCSOTrajectory` and first-half `hmCSOTrajectory` converge almost surely to the global minimum
`0`. -/
theorem mCSO_and_hmCSO_escape_rastrigin_localMin (d : ℕ) [NeZero d] :
    ∃ x_loc ∈ interior (hypercubeBox d 5),
      IsLocalMin (rastriginFun d) x_loc ∧
      0 < rastriginFun d x_loc ∧
      (∀ (t : ℕ) (ω : ℕ → CSOPreNoise 16 d),
        swarmMinVal (rastriginFun d)
          (csoTrajectory (rastriginFun d) 0 (fun _ : Fin (2 * 16) ↦ x_loc) 0 t ω).pos =
            rastriginFun d x_loc) ∧
      (∀ᵐ ω ∂mCSOMeasure 16 d (0.005 ^ 2),
        Filter.Tendsto
          (fun t ↦ swarmMinVal (rastriginFun d)
            (mCSOTrajectory (hypercubeBox d 5) (rastriginFun d) 0
              (fun _ ↦ x_loc) 0 t ω).pos)
          Filter.atTop (nhds 0)) ∧
      (∀ᵐ ω ∂mCSOMeasure 16 d (0.005 ^ 2),
        Filter.Tendsto
          (fun t ↦ swarmMinVal (rastriginFun d)
            (hmCSOTrajectory (hypercubeBox d 5) (csoFirstHalfPairs 16) (rastriginFun d) 0
              (fun _ ↦ x_loc) 0 t ω).pos)
          Filter.atTop (nhds 0)) := by
  obtain ⟨x_loc, hx_int, hx_loc, hx_pos⟩ :=
    exists_strict_suboptimal_localMin_rastriginFun (d := d) (r := 5) (by norm_num)
  have hx_mem : ∀ i : Fin (2 * 16), x_loc ∈ hypercubeBox d 5 :=
    fun _ ↦ interior_subset hx_int
  refine ⟨x_loc, hx_int, hx_loc, hx_pos, fun t ω ↦ ?_,
    mCSO_rastrigin_ae_tendsto_zero (fun _ ↦ x_loc) 0 hx_mem,
    hmCSO_firstHalf_rastrigin_ae_tendsto_zero (fun _ ↦ x_loc) 0 hx_mem⟩
  rw [csoTrajectory_const_zero_eq]
  exact le_antisymm
    (swarmMinVal_le (rastriginFun d) (fun _ : Fin (2 * 16) ↦ x_loc) 0)
    (le_swarmMinVal_iff.mpr fun _ ↦ le_rfl)

end BenchmarkInstantiation

end Papers.arxiv_2103_11113
