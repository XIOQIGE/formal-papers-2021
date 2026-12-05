module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Khai Nguyen, Ha H. Nguyen, Ebrahim
   Bedeer, "Concurrent Transmission and Multiuser Detection of LoRa Signals", arXiv:2111.10022
   (v1), https://arxiv.org/abs/2111.10022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10022.SystemModel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Power Control via Jaccard Similarity and Successive Convex Approximation

This module formalizes Section V (``, Equations `(31)`–`(48)`, `Remark 1`, and
the offline power-control phase of `Algorithm 1`) of The Khai Nguyen, Ha H. Nguyen, and Ebrahim
Bedeer, *Concurrent Transmission and Multiuser Detection of LoRa Signals* (`arXiv:2111.10022v1`).

## Main declarations

- `Papers.arxiv_2111_10022.vecJaccard`, `vecJaccard_nonneg`, `vecJaccard_le_one`,
  `vecJaccard_eq_one_iff`: vector Jaccard similarity coefficient in `EuclideanSpace ℝ (Fin L)` and
  its bounds in `[0, 1]`.
- `Papers.arxiv_2111_10022.jaccardSingle`, `jaccardPair`, `jaccardSingle_mem_Ioc`,
  `jaccardPair_mem_Ioc`: single-ED and same-chirp pair expected bin power Jaccard similarity
  coefficients `J_{g,g'}` (`Eq. (31)`) and `J_{g,g'}^{(2)}` (`Eq. (32)`), lying in `(0, 1]`.
- `Papers.arxiv_2111_10022.IsPowerBudgetFeasible`, `IsOP2Feasible`, `op1MaxSimilarity`,
  `isOP2Feasible_iff_op1MaxSimilarity_le`: power-budget and average-SNR constraints
  (`Eqs. (33)–(34)`) and exact epigraph equivalence between `𝒪𝒫_1` and `𝒪𝒫_2` (`Eqs. (35)–(36)`).
- `Papers.arxiv_2111_10022.thetaSingle`, `thetaPair`, `inv_jaccardSingle_ge_iff`,
  `inv_jaccardPair_ge_iff`: exact algebraic reformulations of the inverse Jaccard constraints
  (`Eqs. (37)–(39), (42)`).
- `Papers.arxiv_2111_10022.quad_div_linear_ge_tangent`, `mul_le_weighted_amgm_sq`,
  `IsOP3Feasible`, `convex_isOP3Feasible`, `isOP3Feasible_self`, `isOP2Feasible_of_isOP3Feasible`,
  `sca_monotone_objective`, and `tendsto_sca_monotone_sequence`: tangent and weighted AM-GM bounds
  (`Eqs. (40), (43)`), the convex SCA subproblem `𝒪𝒫_3^(κ)` (`Eqs. (45)–(48)`, `Remark 1`),
  convexity of the feasible set, inner-approximation soundness, monotone improvement, and objective
  convergence (`Algorithm 1`).

## Source correspondence

- `main.tex`: Section V (``, lines 412–564),
  Equations `(31)`–`(48)`, `Remark 1`, and `Algorithm 1`.

## Formalization Notes

- `Eq. (37)` (``, `main.tex:466`) and `Eq. (38)` (`main.tex:473`) retain
  the shifted denominator `λ^(κ) + 3`, whereas `Eqs. (41), (45), (46)` (`main.tex:488, 509, 517`)
  omit `+ 3` and write `λ^(κ)` and `λ^(κ - 1)` in the denominators of the tangent linearization.
- In `Eqs. (42), (44), (45), (46)` (`main.tex:494, 503, 511, 519`), expanding the inner product
  of `M β_{g,ℓ} p_g + σ^2` and `M β_{g',ℓ} p_{g'} + σ^2` yields `σ^2` (rather than `σ`) in the
  noise-cross term `σ^2 (M β_{g,ℓ} p_g + M β_{g',ℓ} p_{g'} + σ^2)`, and `main.tex:500` describes
  `Eq. (44)` as a "lower bound" rather than an upper bound on `Eq. (42)`.
- In `Eqs. (46)–(48)` (`main.tex:518–530`), summing `μ̂_{g,g',ℓ} + μ̂_{g',ℓ}` yields factor `2`
  on `M β_{g',ℓ} p_{g'}` in `θ_{g,g',ℓ}^{(2,κ)} = M β_{g,ℓ} p_g + 2 M β_{g',ℓ} p_{g'} + 2 σ^2`,
  and expanding `μ̂_{g,g'}^T μ̂_{g'}` includes the self-interference sum
  `p_{g'}^2 ∑_ℓ M^2 β_{g',ℓ}^2`.
- In `Remark 1` (`main.tex:529, 536`), scaling `θ^{(2,κ)}` by `α > 1` relaxes the pair-Jaccard
  constraint so optimal solutions of `𝒪𝒫_3^(κ)` need not be feasible for `𝒪𝒫_2`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2111_10022

/-! ### Vector Jaccard Similarity Coefficients (`Eqs. (31)–(32)`) -/

/-- Vector Jaccard similarity coefficient `J(u, v) = (u^T v) / (‖u‖^2 + ‖v‖^2 - u^T v)`. -/
noncomputable def vecJaccard {L : ℕ} (u v : EuclideanSpace ℝ (Fin L)) : ℝ :=
  inner ℝ u v / (‖u‖ ^ 2 + ‖v‖ ^ 2 - inner ℝ u v)

/-- Unfolding lemma for `vecJaccard`. -/
lemma vecJaccard_def {L : ℕ} (u v : EuclideanSpace ℝ (Fin L)) :
    vecJaccard u v = inner ℝ u v / (‖u‖ ^ 2 + ‖v‖ ^ 2 - inner ℝ u v) := by
  unfold vecJaccard
  rfl

/-- Coordinate-sum expansion of `vecJaccard` in `EuclideanSpace ℝ (Fin L)`. -/
theorem vecJaccard_eq_sum {L : ℕ} (u v : EuclideanSpace ℝ (Fin L)) :
    vecJaccard u v =
      (∑ l : Fin L, u l * v l) /
        (∑ l : Fin L, (u l) ^ 2 + ∑ l : Fin L, (v l) ^ 2 - ∑ l : Fin L, u l * v l) := by
  rw [vecJaccard_def, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [mul_comm]

private lemma vecJaccard_denom_eq {L : ℕ} (u v : EuclideanSpace ℝ (Fin L)) :
    ‖u‖ ^ 2 + ‖v‖ ^ 2 - inner ℝ u v = (1 / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖u - v‖ ^ 2) := by
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  linarith

private lemma vecJaccard_denom_pos {L : ℕ} {u v : EuclideanSpace ℝ (Fin L)}
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 - inner ℝ u v := by
  rw [vecJaccard_denom_eq]
  have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hv0 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have huv0 : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rcases huv with hu | hv
  · have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    linarith
  · have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    linarith

/-- Non-negativity of `vecJaccard` whenever `0 ≤ inner ℝ u v` and `(u ≠ 0 ∨ v ≠ 0)`. -/
theorem vecJaccard_nonneg {L : ℕ} {u v : EuclideanSpace ℝ (Fin L)}
    (hinn : 0 ≤ inner ℝ u v) (huv : u ≠ 0 ∨ v ≠ 0) : 0 ≤ vecJaccard u v := by
  rw [vecJaccard_def]
  exact div_nonneg hinn (vecJaccard_denom_pos huv).le

/-- Upper bound `vecJaccard u v ≤ 1` whenever `(u ≠ 0 ∨ v ≠ 0)`. -/
theorem vecJaccard_le_one {L : ℕ} {u v : EuclideanSpace ℝ (Fin L)}
    (huv : u ≠ 0 ∨ v ≠ 0) : vecJaccard u v ≤ 1 := by
  rw [vecJaccard_def, div_le_one (vecJaccard_denom_pos huv)]
  have hsub : 0 ≤ ‖u - v‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsub
  linarith

/-- Equality `vecJaccard u v = 1` holds if and only if `u = v` when `(u ≠ 0 ∨ v ≠ 0)`. -/
theorem vecJaccard_eq_one_iff {L : ℕ} {u v : EuclideanSpace ℝ (Fin L)}
    (huv : u ≠ 0 ∨ v ≠ 0) : vecJaccard u v = 1 ↔ u = v := by
  rw [vecJaccard_def, div_eq_one_iff_eq (vecJaccard_denom_pos huv).ne']
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  constructor
  · intro heq
    have hsq0 : ‖u - v‖ ^ 2 = 0 := by linarith
    have hnorm0 : ‖u - v‖ = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    rw [real_inner_self_eq_norm_sq]
    ring

/-- Expected single-ED bin power vector `μ̂_g = [μ̂_{g,1}, …, μ̂_{g,L}]^T` across the `L`
gateways. -/
noncomputable def singleEdBinPowerVec (sys : LoRaSystem) (g : Fin sys.Nu) :
    EuclideanSpace ℝ (Fin sys.L) :=
  (WithLp.equiv 2 (Fin sys.L → ℝ)).symm fun l ↦ singleEdBinPower sys g l

/-- Unfolding lemma for `singleEdBinPowerVec`. -/
lemma singleEdBinPowerVec_def (sys : LoRaSystem) (g : Fin sys.Nu) :
    singleEdBinPowerVec sys g =
      (WithLp.equiv 2 (Fin sys.L → ℝ)).symm fun l ↦ singleEdBinPower sys g l := by
  unfold singleEdBinPowerVec
  rfl

/-- Entrywise evaluation of `singleEdBinPowerVec`. -/
@[simp]
lemma singleEdBinPowerVec_apply (sys : LoRaSystem) (g : Fin sys.Nu) (l : Fin sys.L) :
    singleEdBinPowerVec sys g l = singleEdBinPower sys g l := by
  rw [singleEdBinPowerVec_def]
  rfl

/-- Non-vanishing of `singleEdBinPowerVec` since `L > 0` and every entry is strictly positive. -/
lemma singleEdBinPowerVec_ne_zero (sys : LoRaSystem) (g : Fin sys.Nu) :
    singleEdBinPowerVec sys g ≠ 0 := by
  intro h0
  let l0 : Fin sys.L := ⟨0, sys.hL⟩
  have hval : singleEdBinPowerVec sys g l0 = 0 := by simp [h0]
  rw [singleEdBinPowerVec_apply] at hval
  exact (singleEdBinPower_pos sys g l0).ne' hval

/-- Expected two-ED same-chirp bin power vector `μ̂_{g,g'} = [μ̂_{g,g',1}, …, μ̂_{g,g',L}]^T`
across the `L` gateways. -/
noncomputable def pairEdBinPowerVec (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    EuclideanSpace ℝ (Fin sys.L) :=
  (WithLp.equiv 2 (Fin sys.L → ℝ)).symm fun l ↦ pairEdBinPower sys g g' l

/-- Unfolding lemma for `pairEdBinPowerVec`. -/
lemma pairEdBinPowerVec_def (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    pairEdBinPowerVec sys g g' =
      (WithLp.equiv 2 (Fin sys.L → ℝ)).symm fun l ↦ pairEdBinPower sys g g' l := by
  unfold pairEdBinPowerVec
  rfl

/-- Entrywise evaluation of `pairEdBinPowerVec`. -/
@[simp]
lemma pairEdBinPowerVec_apply (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    pairEdBinPowerVec sys g g' l = pairEdBinPower sys g g' l := by
  rw [pairEdBinPowerVec_def]
  rfl

/-- Non-vanishing of `pairEdBinPowerVec` since `L > 0` and every entry is strictly positive. -/
lemma pairEdBinPowerVec_ne_zero (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    pairEdBinPowerVec sys g g' ≠ 0 := by
  intro h0
  let l0 : Fin sys.L := ⟨0, sys.hL⟩
  have hval : pairEdBinPowerVec sys g g' l0 = 0 := by simp [h0]
  rw [pairEdBinPowerVec_apply] at hval
  exact (pairEdBinPower_pos sys g g' l0).ne' hval

/-- Single-ED Jaccard similarity coefficient `J_{g,g'}`. -/
noncomputable def jaccardSingle (sys : LoRaSystem) (g g' : Fin sys.Nu) : ℝ :=
  vecJaccard (singleEdBinPowerVec sys g) (singleEdBinPowerVec sys g')

/-- Unfolding lemma for `jaccardSingle`. -/
lemma jaccardSingle_def (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    jaccardSingle sys g g' =
      vecJaccard (singleEdBinPowerVec sys g) (singleEdBinPowerVec sys g') := by
  unfold jaccardSingle
  rfl

/-- Coordinate-sum formula for `jaccardSingle`. -/
theorem jaccardSingle_eq_sum (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    jaccardSingle sys g g' =
      (∑ l : Fin sys.L, singleEdBinPower sys g l * singleEdBinPower sys g' l) /
        (∑ l : Fin sys.L, (singleEdBinPower sys g l) ^ 2 +
          ∑ l : Fin sys.L, (singleEdBinPower sys g' l) ^ 2 -
          ∑ l : Fin sys.L, singleEdBinPower sys g l * singleEdBinPower sys g' l) := by
  rw [jaccardSingle_def, vecJaccard_eq_sum]
  simp

private lemma inner_singleEdBinPowerVec_pos (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    0 < inner ℝ (singleEdBinPowerVec sys g) (singleEdBinPowerVec sys g') := by
  rw [PiLp.inner_apply]
  have hne : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  refine Finset.sum_pos (fun l _ ↦ ?_) hne
  simp only [singleEdBinPowerVec_apply, RCLike.inner_apply, conj_trivial]
  exact mul_pos (singleEdBinPower_pos sys g' l) (singleEdBinPower_pos sys g l)

/-- Strict positivity and unit upper bound `J_{g,g'} ∈ (0, 1]`. -/
theorem jaccardSingle_mem_Ioc (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    jaccardSingle sys g g' ∈ Set.Ioc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [jaccardSingle_def, vecJaccard_def]
    exact div_pos (inner_singleEdBinPowerVec_pos sys g g')
      (vecJaccard_denom_pos (Or.inl (singleEdBinPowerVec_ne_zero sys g)))
  · rw [jaccardSingle_def]
    exact vecJaccard_le_one (Or.inl (singleEdBinPowerVec_ne_zero sys g))

/-- Same-chirp pair Jaccard similarity coefficient `J_{g,g'}^{(2)}`. -/
noncomputable def jaccardPair (sys : LoRaSystem) (g g' : Fin sys.Nu) : ℝ :=
  vecJaccard (pairEdBinPowerVec sys g g') (singleEdBinPowerVec sys g')

/-- Unfolding lemma for `jaccardPair`. -/
lemma jaccardPair_def (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    jaccardPair sys g g' =
      vecJaccard (pairEdBinPowerVec sys g g') (singleEdBinPowerVec sys g') := by
  unfold jaccardPair
  rfl

/-- Coordinate-sum formula for `jaccardPair`. -/
theorem jaccardPair_eq_sum (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    jaccardPair sys g g' =
      (∑ l : Fin sys.L, pairEdBinPower sys g g' l * singleEdBinPower sys g' l) /
        (∑ l : Fin sys.L, (pairEdBinPower sys g g' l) ^ 2 +
          ∑ l : Fin sys.L, (singleEdBinPower sys g' l) ^ 2 -
          ∑ l : Fin sys.L, pairEdBinPower sys g g' l * singleEdBinPower sys g' l) := by
  rw [jaccardPair_def, vecJaccard_eq_sum]
  simp

private lemma inner_pairEdBinPowerVec_pos (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    0 < inner ℝ (pairEdBinPowerVec sys g g') (singleEdBinPowerVec sys g') := by
  rw [PiLp.inner_apply]
  have hne : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  refine Finset.sum_pos (fun l _ ↦ ?_) hne
  simp only [pairEdBinPowerVec_apply, singleEdBinPowerVec_apply, RCLike.inner_apply, conj_trivial]
  exact mul_pos (singleEdBinPower_pos sys g' l) (pairEdBinPower_pos sys g g' l)

/-- Strict positivity and unit upper bound `J_{g,g'}^{(2)} ∈ (0, 1]`. -/
theorem jaccardPair_mem_Ioc (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    jaccardPair sys g g' ∈ Set.Ioc 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [jaccardPair_def, vecJaccard_def]
    exact div_pos (inner_pairEdBinPowerVec_pos sys g g')
      (vecJaccard_denom_pos (Or.inl (pairEdBinPowerVec_ne_zero sys g g')))
  · rw [jaccardPair_def]
    exact vecJaccard_le_one (Or.inl (pairEdBinPowerVec_ne_zero sys g g'))

/-! ### Power Control Problem `𝒪𝒫_1` and Epigraph Reformulation `𝒪𝒫_2` (`Eqs. (33)–(36)`) -/

/-- Replace the transmit power allocation of `sys` with a non-negative vector `p`. -/
@[expose] def withPowers (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    LoRaSystem :=
  { sys with p := p, hp := hp }

/-- Unfolding lemma for `withPowers`. -/
lemma withPowers_def (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    withPowers sys p hp = { sys with p := p, hp := hp } := by
  unfold withPowers
  rfl

@[simp]
lemma withPowers_M (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).M = sys.M := rfl

@[simp]
lemma withPowers_Nu (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).Nu = sys.Nu := rfl

@[simp]
lemma withPowers_L (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).L = sys.L := rfl

@[simp]
lemma withPowers_Nt (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).Nt = sys.Nt := rfl

@[simp]
lemma withPowers_p (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).p = p := rfl

@[simp]
lemma withPowers_β (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).β = sys.β := rfl

@[simp]
lemma withPowers_σSq (sys : LoRaSystem) (p : Fin sys.Nu → ℝ) (hp : ∀ g, 0 ≤ p g) :
    (withPowers sys p hp).σSq = sys.σSq := rfl

/-- Transmit power budget `0 ≤ p_g ≤ p_max` and average received SNR constraint
`(1 / (L σ^2)) ∑_{ℓ=1}^L M β_{g,ℓ} p_g ≥ ε`. -/
def IsPowerBudgetFeasible (sys : LoRaSystem) (pmax ε : ℝ) (p : Fin sys.Nu → ℝ) : Prop :=
  (∀ g, 0 ≤ p g ∧ p g ≤ pmax) ∧
    (∀ g, ε ≤ (1 / ((sys.L : ℝ) * sys.σSq)) *
      ∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * p g)

/-- Unfolding lemma for `IsPowerBudgetFeasible`. -/
lemma isPowerBudgetFeasible_iff (sys : LoRaSystem) (pmax ε : ℝ) (p : Fin sys.Nu → ℝ) :
    IsPowerBudgetFeasible sys pmax ε p ↔
      (∀ g, 0 ≤ p g ∧ p g ≤ pmax) ∧
        (∀ g, ε ≤ (1 / ((sys.L : ℝ) * sys.σSq)) *
          ∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * p g) := by
  unfold IsPowerBudgetFeasible
  rfl

/-- Feasibility predicate for the epigraph power-control problem `𝒪𝒫_2`. -/
def IsOP2Feasible (sys : LoRaSystem) (pmax ε : ℝ) (p : Fin sys.Nu → ℝ) (lam : ℝ) : Prop :=
  ∃ hp : ∀ g, 0 ≤ p g,
    IsPowerBudgetFeasible sys pmax ε p ∧
      0 < lam ∧
      ∀ g g' : Fin sys.Nu, g < g' →
        lam ≤ (jaccardSingle (withPowers sys p hp) g g')⁻¹ ∧
        lam ≤ (jaccardPair (withPowers sys p hp) g g')⁻¹

/-- Unfolding lemma for `IsOP2Feasible`. -/
lemma isOP2Feasible_iff (sys : LoRaSystem) (pmax ε : ℝ) (p : Fin sys.Nu → ℝ) (lam : ℝ) :
    IsOP2Feasible sys pmax ε p lam ↔
      ∃ hp : ∀ g, 0 ≤ p g,
        IsPowerBudgetFeasible sys pmax ε p ∧
          0 < lam ∧
          ∀ g g' : Fin sys.Nu, g < g' →
            lam ≤ (jaccardSingle (withPowers sys p hp) g g')⁻¹ ∧
            lam ≤ (jaccardPair (withPowers sys p hp) g g')⁻¹ := by
  unfold IsOP2Feasible
  rfl

/-- Worst-case pairwise Jaccard similarity `max_{g < g'} max {J_{g,g'}, J_{g,g'}^{(2)}}` in
`𝒪𝒫_1`, when `2 ≤ N_u`. -/
noncomputable def op1MaxSimilarity (sys : LoRaSystem) (p : Fin sys.Nu → ℝ)
    (hp : ∀ g, 0 ≤ p g) : ℝ :=
  if h : 2 ≤ sys.Nu then
    let pairs := (Finset.univ ×ˢ Finset.univ).filter
      (fun q : Fin sys.Nu × Fin sys.Nu ↦ q.1 < q.2)
    have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
      simp [pairs]⟩
    pairs.sup' hne fun q ↦
      max (jaccardSingle (withPowers sys p hp) q.1 q.2)
        (jaccardPair (withPowers sys p hp) q.1 q.2)
  else 0

/-- Unfolding lemma for `op1MaxSimilarity` when `2 ≤ N_u`. -/
lemma op1MaxSimilarity_eq_sup' {sys : LoRaSystem} (hNu : 2 ≤ sys.Nu) (p : Fin sys.Nu → ℝ)
    (hp : ∀ g, 0 ≤ p g) :
    op1MaxSimilarity sys p hp =
      let pairs := (Finset.univ ×ˢ Finset.univ).filter
        (fun q : Fin sys.Nu × Fin sys.Nu ↦ q.1 < q.2)
      have hne : pairs.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
        simp [pairs]⟩
      pairs.sup' hne fun q ↦
        max (jaccardSingle (withPowers sys p hp) q.1 q.2)
          (jaccardPair (withPowers sys p hp) q.1 q.2) := by
  unfold op1MaxSimilarity
  split_ifs
  rfl

private lemma le_inv_iff_le_inv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ≤ a⁻¹ ↔ a ≤ b⁻¹ := by
  rw [le_inv_comm₀ hb ha]

/-- Exact epigraph equivalence between `𝒪𝒫_1` and `𝒪𝒫_2`: for `2 ≤ N_u` and `0 < λ`, `(p, λ)` is
feasible for `𝒪𝒫_2` if and only if `p` satisfies the power-budget and SNR constraints and
`max_{g < g'} max {J_{g,g'}, J_{g,g'}^{(2)}} ≤ λ⁻¹`. -/
theorem isOP2Feasible_iff_op1MaxSimilarity_le {sys : LoRaSystem} (hNu : 2 ≤ sys.Nu)
    {pmax ε : ℝ} {p : Fin sys.Nu → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    IsOP2Feasible sys pmax ε p lam ↔
      ∃ hp : ∀ g, 0 ≤ p g,
        IsPowerBudgetFeasible sys pmax ε p ∧ op1MaxSimilarity sys p hp ≤ lam⁻¹ := by
  rw [isOP2Feasible_iff]
  constructor
  · rintro ⟨hp, hbud, _, hjac⟩
    refine ⟨hp, hbud, ?_⟩
    rw [op1MaxSimilarity_eq_sup' hNu]
    refine Finset.sup'_le _ _ fun ⟨g, g'⟩ hmem ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
    obtain ⟨h1, h2⟩ := hjac g g' hmem
    have hpos1 : 0 < jaccardSingle (withPowers sys p hp) g g' :=
      (jaccardSingle_mem_Ioc (withPowers sys p hp) g g').1
    have hpos2 : 0 < jaccardPair (withPowers sys p hp) g g' :=
      (jaccardPair_mem_Ioc (withPowers sys p hp) g g').1
    exact max_le ((le_inv_iff_le_inv_of_pos hpos1 hlam).mp h1)
      ((le_inv_iff_le_inv_of_pos hpos2 hlam).mp h2)
  · rintro ⟨hp, hbud, hsup⟩
    refine ⟨hp, hbud, hlam, ?_⟩
    rw [op1MaxSimilarity_eq_sup' hNu] at hsup
    intro g g' hlt
    have hmem : (g, g') ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun q : Fin sys.Nu × Fin sys.Nu ↦ q.1 < q.2) := by
      simp [hlt]
    have hle :
        max (jaccardSingle (withPowers sys p hp) g g')
            (jaccardPair (withPowers sys p hp) g g') ≤
          ((Finset.univ ×ˢ Finset.univ).filter
            (fun q : Fin sys.Nu × Fin sys.Nu ↦ q.1 < q.2)).sup'
            ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
            (fun q ↦ max (jaccardSingle (withPowers sys p hp) q.1 q.2)
              (jaccardPair (withPowers sys p hp) q.1 q.2)) :=
      Finset.le_sup' (f := fun q : Fin sys.Nu × Fin sys.Nu ↦
        max (jaccardSingle (withPowers sys p hp) q.1 q.2)
          (jaccardPair (withPowers sys p hp) q.1 q.2)) hmem
    have hmax := le_trans hle hsup
    rw [max_le_iff] at hmax
    have hpos1 : 0 < jaccardSingle (withPowers sys p hp) g g' :=
      (jaccardSingle_mem_Ioc (withPowers sys p hp) g g').1
    have hpos2 : 0 < jaccardPair (withPowers sys p hp) g g' :=
      (jaccardPair_mem_Ioc (withPowers sys p hp) g g').1
    exact ⟨(le_inv_iff_le_inv_of_pos hpos1 hlam).mpr hmax.1,
      (le_inv_iff_le_inv_of_pos hpos2 hlam).mpr hmax.2⟩

/-! ### Algebraic Reformulation of Inverse Jaccard Constraints (`Eqs. (37)–(39), (42), (46)–(47)`)
-/

/-- Auxiliary linear expression `θ_{g,g',ℓ} = M β_{g,ℓ} p_g + M β_{g',ℓ} p_{g'} + 2 σ^2`. -/
noncomputable def thetaSingle (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) : ℝ :=
  (sys.M : ℝ) * sys.β g l * sys.p g + (sys.M : ℝ) * sys.β g' l * sys.p g' + 2 * sys.σSq

/-- Unfolding lemma for `thetaSingle`. -/
lemma thetaSingle_def (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    thetaSingle sys g g' l =
      (sys.M : ℝ) * sys.β g l * sys.p g + (sys.M : ℝ) * sys.β g' l * sys.p g' + 2 * sys.σSq := by
  unfold thetaSingle
  rfl

/-- Strict positivity of `thetaSingle`. -/
lemma thetaSingle_pos (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    0 < thetaSingle sys g g' l := by
  rw [thetaSingle_def]
  have h1 : 0 ≤ (sys.M : ℝ) * sys.β g l * sys.p g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hβ g l).le) (sys.hp g)
  have h2 : 0 ≤ (sys.M : ℝ) * sys.β g' l * sys.p g' :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hβ g' l).le) (sys.hp g')
  linarith [sys.hσSq]

/-- Auxiliary linear expression
`θ_{g,g',ℓ}^{(2)} = M β_{g,ℓ} p_g + 2 M β_{g',ℓ} p_{g'} + 2 σ^2`. -/
noncomputable def thetaPair (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) : ℝ :=
  (sys.M : ℝ) * sys.β g l * sys.p g + 2 * (sys.M : ℝ) * sys.β g' l * sys.p g' + 2 * sys.σSq

/-- Unfolding lemma for `thetaPair`. -/
lemma thetaPair_def (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    thetaPair sys g g' l =
      (sys.M : ℝ) * sys.β g l * sys.p g +
        2 * (sys.M : ℝ) * sys.β g' l * sys.p g' + 2 * sys.σSq := by
  unfold thetaPair
  rfl

/-- Strict positivity of `thetaPair`. -/
lemma thetaPair_pos (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    0 < thetaPair sys g g' l := by
  rw [thetaPair_def]
  have h1 : 0 ≤ (sys.M : ℝ) * sys.β g l * sys.p g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hβ g l).le) (sys.hp g)
  have h2 : 0 ≤ 2 * (sys.M : ℝ) * sys.β g' l * sys.p g' :=
    mul_nonneg (mul_nonneg (by positivity) (sys.hβ g' l).le) (sys.hp g')
  linarith [sys.hσSq]

private lemma sum_singleEdBinPower_mul_eq (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    (∑ l : Fin sys.L, singleEdBinPower sys g l * singleEdBinPower sys g' l) =
      sys.p g * sys.p g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
        ∑ l : Fin sys.L, sys.σSq *
          ((sys.M : ℝ) * sys.β g l * sys.p g + (sys.M : ℝ) * sys.β g' l * sys.p g' + sys.σSq) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [singleEdBinPower_def, singleEdBinPower_def]
  ring

private lemma sum_thetaSingle_sq_eq (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    (∑ l : Fin sys.L, (thetaSingle sys g g' l) ^ 2) =
      (∑ l : Fin sys.L, (singleEdBinPower sys g l) ^ 2) +
        (∑ l : Fin sys.L, (singleEdBinPower sys g' l) ^ 2) +
        2 * (∑ l : Fin sys.L, singleEdBinPower sys g l * singleEdBinPower sys g' l) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [thetaSingle_def, singleEdBinPower_def, singleEdBinPower_def]
  ring

/-- Exact algebraic reformulation of the inverse single-ED Jaccard constraint
`J_{g,g'}^{-1} ≥ λ`. -/
theorem inv_jaccardSingle_ge_iff (sys : LoRaSystem) (g g' : Fin sys.Nu)
    {lam : ℝ} (hlam : 0 < lam) :
    lam ≤ (jaccardSingle sys g g')⁻¹ ↔
      (∑ l : Fin sys.L, (thetaSingle sys g g' l) ^ 2) / (lam + 3) ≥
        sys.p g * sys.p g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
          ∑ l : Fin sys.L, sys.σSq *
            ((sys.M : ℝ) * sys.β g l * sys.p g +
              (sys.M : ℝ) * sys.β g' l * sys.p g' + sys.σSq) := by
  have hne : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  have hnum_pos : 0 < ∑ l : Fin sys.L, singleEdBinPower sys g l * singleEdBinPower sys g' l :=
    Finset.sum_pos (fun l _ ↦ mul_pos (singleEdBinPower_pos sys g l)
      (singleEdBinPower_pos sys g' l)) hne
  have hlam3 : 0 < lam + 3 := by linarith
  rw [ge_iff_le, le_div_iff₀ hlam3, ← sum_singleEdBinPower_mul_eq, sum_thetaSingle_sq_eq,
    jaccardSingle_eq_sum, inv_div, le_div_iff₀ hnum_pos]
  constructor <;> intro h <;> linarith

private lemma sum_pairEdBinPower_mul_eq (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    (∑ l : Fin sys.L, pairEdBinPower sys g g' l * singleEdBinPower sys g' l) =
      sys.p g * sys.p g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
        (sys.p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
        ∑ l : Fin sys.L, sys.σSq *
          ((sys.M : ℝ) * sys.β g l * sys.p g +
            2 * (sys.M : ℝ) * sys.β g' l * sys.p g' + sys.σSq) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pairEdBinPower_def, singleEdBinPower_def]
  ring

private lemma sum_thetaPair_sq_eq (sys : LoRaSystem) (g g' : Fin sys.Nu) :
    (∑ l : Fin sys.L, (thetaPair sys g g' l) ^ 2) =
      (∑ l : Fin sys.L, (pairEdBinPower sys g g' l) ^ 2) +
        (∑ l : Fin sys.L, (singleEdBinPower sys g' l) ^ 2) +
        2 * (∑ l : Fin sys.L, pairEdBinPower sys g g' l * singleEdBinPower sys g' l) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [thetaPair_def, pairEdBinPower_def, singleEdBinPower_def]
  ring

/-- Exact algebraic reformulation of the inverse same-chirp pair Jaccard constraint
`(J_{g,g'}^{(2)})^{-1} ≥ λ`. -/
theorem inv_jaccardPair_ge_iff (sys : LoRaSystem) (g g' : Fin sys.Nu)
    {lam : ℝ} (hlam : 0 < lam) :
    lam ≤ (jaccardPair sys g g')⁻¹ ↔
      (∑ l : Fin sys.L, (thetaPair sys g g' l) ^ 2) / (lam + 3) ≥
        sys.p g * sys.p g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
          (sys.p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
          ∑ l : Fin sys.L, sys.σSq *
            ((sys.M : ℝ) * sys.β g l * sys.p g +
              2 * (sys.M : ℝ) * sys.β g' l * sys.p g' + sys.σSq) := by
  have hne : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  have hnum_pos : 0 < ∑ l : Fin sys.L, pairEdBinPower sys g g' l * singleEdBinPower sys g' l :=
    Finset.sum_pos (fun l _ ↦ mul_pos (pairEdBinPower_pos sys g g' l)
      (singleEdBinPower_pos sys g' l)) hne
  have hlam3 : 0 < lam + 3 := by linarith
  rw [ge_iff_le, le_div_iff₀ hlam3, ← sum_pairEdBinPower_mul_eq, sum_thetaPair_sq_eq,
    jaccardPair_eq_sum, inv_div, le_div_iff₀ hnum_pos]
  constructor <;> intro h <;> linarith

/-! ### Convex Bounds & SCA Subproblem `𝒪𝒫_3^(κ)` (`Eqs. (40), (43), (45)–(48)`, `Remark 1`) -/

/-- Tangent linear lower bound for the quadratic-over-linear function `x^2 / y`:
for `y, ȳ > 0`, `x^2 / y ≥ (2 x̄ / ȳ) x - (x̄^2 / ȳ^2) y`. -/
theorem quad_div_linear_ge_tangent {x xbar y ybar : ℝ} (hy : 0 < y) (hybar : 0 < ybar) :
    x ^ 2 / y ≥ (2 * xbar / ybar) * x - (xbar ^ 2 / ybar ^ 2) * y := by
  rw [ge_iff_le, ← sub_nonneg]
  have hiden :
      x ^ 2 / y - ((2 * xbar / ybar) * x - (xbar ^ 2 / ybar ^ 2) * y) =
        (x * ybar - xbar * y) ^ 2 / (y * ybar ^ 2) := by
    field_simp [hy.ne', hybar.ne']
    ring
  rw [hiden]
  exact div_nonneg (sq_nonneg _) (mul_nonneg hy.le (sq_nonneg _))

/-- Exactness of the quadratic-over-linear tangent bound at the expansion point `(x, y)`. -/
theorem quad_div_linear_eq_tangent {x y : ℝ} (hy : 0 < y) :
    x ^ 2 / y = (2 * x / y) * x - (x ^ 2 / y ^ 2) * y := by
  field_simp [hy.ne']
  ring

/-- Weighted AM-GM convex quadratic upper bound for a bilinear product `x y`:
for `x̄, ȳ > 0`, `x y ≤ (x̄ ȳ / 4) (x / x̄ + y / ȳ)^2`. -/
theorem mul_le_weighted_amgm_sq {x y xbar ybar : ℝ} (hxbar : 0 < xbar) (hybar : 0 < ybar) :
    x * y ≤ (xbar * ybar / 4) * (x / xbar + y / ybar) ^ 2 := by
  rw [← sub_nonneg]
  have hiden :
      (xbar * ybar / 4) * (x / xbar + y / ybar) ^ 2 - x * y =
        (x * ybar - y * xbar) ^ 2 / (4 * xbar * ybar) := by
    field_simp [hxbar.ne', hybar.ne']
    ring
  rw [hiden]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- Exactness of the weighted AM-GM bound at the expansion point `(x, y)`. -/
theorem mul_eq_weighted_amgm_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y = (x * y / 4) * (x / x + y / y) ^ 2 := by
  field_simp [hx.ne', hy.ne']
  ring

/-- Feasibility predicate for the `κ`-th convex SCA subproblem `𝒪𝒫_3^(κ)` linearized around a
strictly positive expansion point `(pPrev, lamPrev)` with priority scaling factor `α`. -/
def IsOP3Feasible (sys : LoRaSystem) (pmax ε α : ℝ) (pPrev : Fin sys.Nu → ℝ)
    (lamPrev : ℝ) (p : Fin sys.Nu → ℝ) (lam : ℝ) : Prop :=
  ∃ (hp : ∀ g, 0 ≤ p g) (hpPrev : ∀ g, 0 ≤ pPrev g),
    (∀ g, 0 < pPrev g) ∧ 0 < lamPrev ∧
    IsPowerBudgetFeasible sys pmax ε p ∧
      0 < lam ∧
      ∀ g g' : Fin sys.Nu, g < g' →
        let sysCur := withPowers sys p hp
        let sysPrev := withPowers sys pPrev hpPrev
        (∑ l : Fin sys.L,
          ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysCur g g' l -
            ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≥
          (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
            (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
            ∑ l : Fin sys.L, sys.σSq *
              ((sys.M : ℝ) * sys.β g l * p g + (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq) ∧
        (∑ l : Fin sys.L,
          ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
              (α * thetaPair sysCur g g' l) -
            ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≥
          (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
            (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
            (p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
            ∑ l : Fin sys.L, sys.σSq *
              ((sys.M : ℝ) * sys.β g l * p g +
                2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)

/-- Unfolding lemma for `IsOP3Feasible`. -/
lemma isOP3Feasible_iff (sys : LoRaSystem) (pmax ε α : ℝ) (pPrev : Fin sys.Nu → ℝ)
    (lamPrev : ℝ) (p : Fin sys.Nu → ℝ) (lam : ℝ) :
    IsOP3Feasible sys pmax ε α pPrev lamPrev p lam ↔
      ∃ (hp : ∀ g, 0 ≤ p g) (hpPrev : ∀ g, 0 ≤ pPrev g),
        (∀ g, 0 < pPrev g) ∧ 0 < lamPrev ∧
        IsPowerBudgetFeasible sys pmax ε p ∧
          0 < lam ∧
          ∀ g g' : Fin sys.Nu, g < g' →
            let sysCur := withPowers sys p hp
            let sysPrev := withPowers sys pPrev hpPrev
            (∑ l : Fin sys.L,
              ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysCur g g' l -
                ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≥
              (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
                (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
                ∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq) ∧
            (∑ l : Fin sys.L,
              ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
                  (α * thetaPair sysCur g g' l) -
                ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≥
              (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
                (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
                (p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
                ∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq) := by
  unfold IsOP3Feasible
  rfl

/-- Any strictly positive feasible point `(pPrev, lamPrev)` of `𝒪𝒫_2` is feasible for the SCA
subproblem `𝒪𝒫_3^(κ)` at `(pPrev, lamPrev)` for every scaling factor `α ≥ 1`. -/
theorem isOP3Feasible_self_of_one_le {sys : LoRaSystem} {pmax ε α : ℝ} (hα : 1 ≤ α)
    {pPrev : Fin sys.Nu → ℝ} (hpPrev_pos : ∀ g, 0 < pPrev g) {lamPrev : ℝ}
    (hPrev : IsOP2Feasible sys pmax ε pPrev lamPrev) :
    IsOP3Feasible sys pmax ε α pPrev lamPrev pPrev lamPrev := by
  obtain ⟨hpPrev, hbud, hlamPrev, hjac⟩ := (isOP2Feasible_iff sys pmax ε pPrev lamPrev).mp hPrev
  rw [isOP3Feasible_iff]
  refine ⟨hpPrev, hpPrev, hpPrev_pos, hlamPrev, hbud, hlamPrev, ?_⟩
  intro g g' hlt
  obtain ⟨hJ1, hJ2⟩ := hjac g g' hlt
  set sysPrev := withPowers sys pPrev hpPrev
  have hlam3 : 0 < lamPrev + 3 := by linarith
  have hS1 := (inv_jaccardSingle_ge_iff sysPrev g g' hlamPrev).mp hJ1
  have hS2 := (inv_jaccardPair_ge_iff sysPrev g g' hlamPrev).mp hJ2
  have hLHS1 :
      (∑ l : Fin sys.L,
        ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysPrev g g' l -
          ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lamPrev + 3))) =
        (∑ l : Fin sys.L, (thetaSingle sysPrev g g' l) ^ 2) / (lamPrev + 3) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (quad_div_linear_eq_tangent hlam3).symm
  have hLHS2 :
      (∑ l : Fin sys.L,
        ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
            (α * thetaPair sysPrev g g' l) -
          ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lamPrev + 3))) =
        α ^ 2 * ((∑ l : Fin sys.L, (thetaPair sysPrev g g' l) ^ 2) / (lamPrev + 3)) := by
    have hsum :
        (∑ l : Fin sys.L,
          ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
              (α * thetaPair sysPrev g g' l) -
            ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lamPrev + 3))) =
          ∑ l : Fin sys.L, (α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact (quad_div_linear_eq_tangent hlam3).symm
    rw [hsum, ← Finset.sum_div, ← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hamgm :
      (pPrev g * pPrev g' / 4) * (pPrev g / pPrev g + pPrev g' / pPrev g') ^ 2 =
        pPrev g * pPrev g' :=
    (mul_eq_weighted_amgm_sq (hpPrev_pos g) (hpPrev_pos g')).symm
  have hαsq : 1 ≤ α ^ 2 := one_le_pow₀ hα
  have hnonneg2 : 0 ≤ (∑ l : Fin sys.L, (thetaPair sysPrev g g' l) ^ 2) / (lamPrev + 3) :=
    div_nonneg (Finset.sum_nonneg fun l _ ↦ sq_nonneg _) hlam3.le
  refine ⟨?_, ?_⟩
  · rw [hLHS1, hamgm]
    exact hS1
  · rw [hLHS2, hamgm]
    calc
      pPrev g * pPrev g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
          (pPrev g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
          ∑ l : Fin sys.L, sys.σSq *
            ((sys.M : ℝ) * sys.β g l * pPrev g +
              2 * (sys.M : ℝ) * sys.β g' l * pPrev g' + sys.σSq)
        ≤ 1 * ((∑ l : Fin sys.L, (thetaPair sysPrev g g' l) ^ 2) / (lamPrev + 3)) := by
            rw [one_mul]
            exact hS2
      _ ≤ α ^ 2 * ((∑ l : Fin sys.L, (thetaPair sysPrev g g' l) ^ 2) / (lamPrev + 3)) :=
            mul_le_mul_of_nonneg_right hαsq hnonneg2

/-- Self-feasibility of `(pPrev, lamPrev)` in the unscaled SCA subproblem `α = 1`. -/
theorem isOP3Feasible_self {sys : LoRaSystem} {pmax ε : ℝ}
    {pPrev : Fin sys.Nu → ℝ} (hpPrev_pos : ∀ g, 0 < pPrev g) {lamPrev : ℝ}
    (hPrev : IsOP2Feasible sys pmax ε pPrev lamPrev) :
    IsOP3Feasible sys pmax ε 1 pPrev lamPrev pPrev lamPrev :=
  isOP3Feasible_self_of_one_le le_rfl hpPrev_pos hPrev

/-- For every scaling parameter `α`, any feasible point `(p, λ)` of `𝒪𝒫_3^(κ)` satisfies the
power-budget and SNR constraints, `0 < λ`, and the exact inverse single-ED Jaccard bound
`λ ≤ J_{g,g'}^{-1}` for all `g < g'`. -/
theorem isOP3Feasible_single_jaccard_le {sys : LoRaSystem} {pmax ε α : ℝ}
    {pPrev : Fin sys.Nu → ℝ} {lamPrev : ℝ} {p : Fin sys.Nu → ℝ} {lam : ℝ}
    (h3 : IsOP3Feasible sys pmax ε α pPrev lamPrev p lam) :
    ∃ hp : ∀ g, 0 ≤ p g,
      IsPowerBudgetFeasible sys pmax ε p ∧
        0 < lam ∧
        ∀ g g' : Fin sys.Nu, g < g' → lam ≤ (jaccardSingle (withPowers sys p hp) g g')⁻¹ := by
  obtain ⟨hp, hpPrev, hpPrev_pos, hlamPrev, hbud, hlam, hcon⟩ :=
    (isOP3Feasible_iff sys pmax ε α pPrev lamPrev p lam).mp h3
  refine ⟨hp, hbud, hlam, ?_⟩
  intro g g' hlt
  obtain ⟨hc1, _⟩ := hcon g g' hlt
  set sysCur := withPowers sys p hp
  set sysPrev := withPowers sys pPrev hpPrev
  have hlam3 : 0 < lam + 3 := by linarith
  have hlamPrev3 : 0 < lamPrev + 3 := by linarith
  have hbeta_nonneg : 0 ≤ ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sys.hβ g l).le) (sys.hβ g' l).le
  have hamgm_le :
      p g * p g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) ≤
        (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
          (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_weighted_amgm_sq (hpPrev_pos g) (hpPrev_pos g')) hbeta_nonneg
  have htan1 :
      (∑ l : Fin sys.L,
        ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysCur g g' l -
          ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≤
        (∑ l : Fin sys.L, (thetaSingle sysCur g g' l) ^ 2) / (lam + 3) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun l _ ↦ quad_div_linear_ge_tangent hlam3 hlamPrev3
  refine (inv_jaccardSingle_ge_iff sysCur g g' hlam).mpr ?_
  calc
    sysCur.p g * sysCur.p g' *
        (∑ l : Fin sysCur.L, (sysCur.M : ℝ) ^ 2 * sysCur.β g l * sysCur.β g' l) +
        ∑ l : Fin sysCur.L, sysCur.σSq *
          ((sysCur.M : ℝ) * sysCur.β g l * sysCur.p g +
            (sysCur.M : ℝ) * sysCur.β g' l * sysCur.p g' + sysCur.σSq)
      ≤ (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
          (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
          ∑ l : Fin sys.L, sys.σSq *
            ((sys.M : ℝ) * sys.β g l * p g +
              (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq) :=
        add_le_add_left hamgm_le _
    _ ≤ ∑ l : Fin sys.L,
          ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysCur g g' l -
            ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3)) := hc1
    _ ≤ (∑ l : Fin sysCur.L, (thetaSingle sysCur g g' l) ^ 2) / (lam + 3) := htan1

/-- Every feasible solution `(p, λ)` of the SCA subproblem `𝒪𝒫_3^(κ)` with `0 < α ≤ 1` (in
particular `α = 1`) is feasible for the original non-convex problem `𝒪𝒫_2`. -/
theorem isOP2Feasible_of_isOP3Feasible {sys : LoRaSystem} {pmax ε α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {pPrev : Fin sys.Nu → ℝ} {lamPrev : ℝ} {p : Fin sys.Nu → ℝ} {lam : ℝ}
    (h3 : IsOP3Feasible sys pmax ε α pPrev lamPrev p lam) :
    IsOP2Feasible sys pmax ε p lam := by
  obtain ⟨hp, hpPrev, hpPrev_pos, hlamPrev, hbud, hlam, hcon⟩ :=
    (isOP3Feasible_iff sys pmax ε α pPrev lamPrev p lam).mp h3
  rw [isOP2Feasible_iff]
  refine ⟨hp, hbud, hlam, ?_⟩
  intro g g' hlt
  obtain ⟨hc1, hc2⟩ := hcon g g' hlt
  set sysCur := withPowers sys p hp
  set sysPrev := withPowers sys pPrev hpPrev
  have hlam3 : 0 < lam + 3 := by linarith
  have hlamPrev3 : 0 < lamPrev + 3 := by linarith
  have hbeta_nonneg : 0 ≤ ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sys.hβ g l).le) (sys.hβ g' l).le
  have hamgm_le :
      p g * p g' * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) ≤
        (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
          (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) :=
    mul_le_mul_of_nonneg_right
      (mul_le_weighted_amgm_sq (hpPrev_pos g) (hpPrev_pos g')) hbeta_nonneg
  have htan1 :
      (∑ l : Fin sys.L,
        ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysCur g g' l -
          ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≤
        (∑ l : Fin sys.L, (thetaSingle sysCur g g' l) ^ 2) / (lam + 3) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun l _ ↦ quad_div_linear_ge_tangent hlam3 hlamPrev3
  have htan2 :
      (∑ l : Fin sys.L,
        ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
            (α * thetaPair sysCur g g' l) -
          ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≤
        α ^ 2 * ((∑ l : Fin sys.L, (thetaPair sysCur g g' l) ^ 2) / (lam + 3)) := by
    have hsum :
        (∑ l : Fin sys.L,
          ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
              (α * thetaPair sysCur g g' l) -
            ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) ≤
          ∑ l : Fin sys.L, (α * thetaPair sysCur g g' l) ^ 2 / (lam + 3) :=
      Finset.sum_le_sum fun l _ ↦ quad_div_linear_ge_tangent hlam3 hlamPrev3
    have heq :
        (∑ l : Fin sys.L, (α * thetaPair sysCur g g' l) ^ 2 / (lam + 3)) =
          α ^ 2 * ((∑ l : Fin sys.L, (thetaPair sysCur g g' l) ^ 2) / (lam + 3)) := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    linarith
  have hαsq : α ^ 2 ≤ 1 := by nlinarith
  have hnonneg2 : 0 ≤ (∑ l : Fin sys.L, (thetaPair sysCur g g' l) ^ 2) / (lam + 3) :=
    div_nonneg (Finset.sum_nonneg fun l _ ↦ sq_nonneg _) hlam3.le
  refine ⟨?_, ?_⟩
  · refine (inv_jaccardSingle_ge_iff sysCur g g' hlam).mpr ?_
    calc
      sysCur.p g * sysCur.p g' *
          (∑ l : Fin sysCur.L, (sysCur.M : ℝ) ^ 2 * sysCur.β g l * sysCur.β g' l) +
          ∑ l : Fin sysCur.L, sysCur.σSq *
            ((sysCur.M : ℝ) * sysCur.β g l * sysCur.p g +
              (sysCur.M : ℝ) * sysCur.β g' l * sysCur.p g' + sysCur.σSq)
        ≤ (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
            (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
            ∑ l : Fin sys.L, sys.σSq *
              ((sys.M : ℝ) * sys.β g l * p g +
                (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq) :=
          add_le_add_left hamgm_le _
      _ ≤ ∑ l : Fin sys.L,
            ((2 * thetaSingle sysPrev g g' l / (lamPrev + 3)) * thetaSingle sysCur g g' l -
              ((thetaSingle sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3)) := hc1
      _ ≤ (∑ l : Fin sysCur.L, (thetaSingle sysCur g g' l) ^ 2) / (lam + 3) := htan1
  · refine (inv_jaccardPair_ge_iff sysCur g g' hlam).mpr ?_
    calc
      sysCur.p g * sysCur.p g' *
            (∑ l : Fin sysCur.L, (sysCur.M : ℝ) ^ 2 * sysCur.β g l * sysCur.β g' l) +
          (sysCur.p g') ^ 2 * (∑ l : Fin sysCur.L, (sysCur.M : ℝ) ^ 2 * (sysCur.β g' l) ^ 2) +
          ∑ l : Fin sysCur.L, sysCur.σSq *
            ((sysCur.M : ℝ) * sysCur.β g l * sysCur.p g +
              2 * (sysCur.M : ℝ) * sysCur.β g' l * sysCur.p g' + sysCur.σSq)
        ≤ (pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
              (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
            (p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
            ∑ l : Fin sys.L, sys.σSq *
              ((sys.M : ℝ) * sys.β g l * p g +
                2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq) :=
          add_le_add_left (add_le_add_left hamgm_le _) _
      _ ≤ ∑ l : Fin sys.L,
            ((2 * (α * thetaPair sysPrev g g' l) / (lamPrev + 3)) *
                (α * thetaPair sysCur g g' l) -
              ((α * thetaPair sysPrev g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3)) := hc2
      _ ≤ α ^ 2 * ((∑ l : Fin sysCur.L, (thetaPair sysCur g g' l) ^ 2) / (lam + 3)) := htan2
      _ ≤ 1 * ((∑ l : Fin sysCur.L, (thetaPair sysCur g g' l) ^ 2) / (lam + 3)) :=
          mul_le_mul_of_nonneg_right hαsq hnonneg2
      _ = (∑ l : Fin sysCur.L, (thetaPair sysCur g g' l) ^ 2) / (lam + 3) := one_mul _

private lemma convexOn_sq_linear {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : E ↦ c * (L x) ^ 2) := by
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := even_two.convexOn_pow
  have hcomp : ConvexOn ℝ Set.univ (fun x : E ↦ (L x) ^ 2) := by
    simpa [Function.comp_def] using hsq.comp_linearMap L
  simpa [smul_eq_mul] using hcomp.smul hc

private lemma singleEdBinPower_withPowers (sys : LoRaSystem) (p : Fin sys.Nu → ℝ)
    (hp : ∀ g, 0 ≤ p g) (g : Fin sys.Nu) (l : Fin sys.L) :
    singleEdBinPower (withPowers sys p hp) g l =
      (sys.M : ℝ) * sys.β g l * p g + sys.σSq := by
  erw [singleEdBinPower_def]
  rfl

private lemma thetaSingle_withPowers (sys : LoRaSystem) (p : Fin sys.Nu → ℝ)
    (hp : ∀ g, 0 ≤ p g) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    thetaSingle (withPowers sys p hp) g g' l =
      (sys.M : ℝ) * sys.β g l * p g + (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq := by
  erw [thetaSingle_def]
  rfl

private lemma thetaPair_withPowers (sys : LoRaSystem) (p : Fin sys.Nu → ℝ)
    (hp : ∀ g, 0 ≤ p g) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    thetaPair (withPowers sys p hp) g g' l =
      (sys.M : ℝ) * sys.β g l * p g + 2 * (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq := by
  erw [thetaPair_def]
  rfl

/-- Convexity of the feasible set `{(p, λ) | IsOP3Feasible sys pmax ε α pPrev lamPrev p λ}`
of the `κ`-th SCA subproblem `𝒪𝒫_3^(κ)`. -/
theorem convex_isOP3Feasible (sys : LoRaSystem) (pmax ε α : ℝ)
    (pPrev : Fin sys.Nu → ℝ) (lamPrev : ℝ) :
    Convex ℝ {x : (Fin sys.Nu → ℝ) × ℝ | IsOP3Feasible sys pmax ε α pPrev lamPrev x.1 x.2} := by
  by_cases hbase : (∀ g, 0 < pPrev g) ∧ 0 < lamPrev
  · obtain ⟨hpPrev_pos, hlamPrev⟩ := hbase
    have hpPrev : ∀ g, 0 ≤ pPrev g := fun g ↦ (hpPrev_pos g).le
    let th1Bar : Fin sys.Nu → Fin sys.Nu → Fin sys.L → ℝ := fun g g' l ↦
      (sys.M : ℝ) * sys.β g l * pPrev g + (sys.M : ℝ) * sys.β g' l * pPrev g' + 2 * sys.σSq
    let th2Bar : Fin sys.Nu → Fin sys.Nu → Fin sys.L → ℝ := fun g g' l ↦
      (sys.M : ℝ) * sys.β g l * pPrev g + 2 * (sys.M : ℝ) * sys.β g' l * pPrev g' + 2 * sys.σSq
    let S_p : Fin sys.Nu → Set ((Fin sys.Nu → ℝ) × ℝ) := fun g ↦
      {x | 0 ≤ x.1 g} ∩ {x | x.1 g ≤ pmax}
    let S_snr : Fin sys.Nu → Set ((Fin sys.Nu → ℝ) × ℝ) := fun g ↦
      {x | ε ≤ (1 / ((sys.L : ℝ) * sys.σSq)) *
        ∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * x.1 g}
    let S_lam : Set ((Fin sys.Nu → ℝ) × ℝ) := {x | 0 < x.2}
    let f1 : Fin sys.Nu → Fin sys.Nu → ((Fin sys.Nu → ℝ) × ℝ) → ℝ := fun g g' x ↦
      (pPrev g * pPrev g' / 4) * (x.1 g / pPrev g + x.1 g' / pPrev g') ^ 2 *
          (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
        (∑ l : Fin sys.L, sys.σSq *
          ((sys.M : ℝ) * sys.β g l * x.1 g + (sys.M : ℝ) * sys.β g' l * x.1 g')) -
        ∑ l : Fin sys.L,
          ((2 * th1Bar g g' l / (lamPrev + 3)) *
              ((sys.M : ℝ) * sys.β g l * x.1 g + (sys.M : ℝ) * sys.β g' l * x.1 g') -
            ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * x.2)
    let c1 : Fin sys.Nu → Fin sys.Nu → ℝ := fun g g' ↦
      (∑ l : Fin sys.L,
        ((2 * th1Bar g g' l / (lamPrev + 3)) * (2 * sys.σSq) -
          ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * 3)) -
        ∑ l : Fin sys.L, sys.σSq * sys.σSq
    let f2 : Fin sys.Nu → Fin sys.Nu → ((Fin sys.Nu → ℝ) × ℝ) → ℝ := fun g g' x ↦
      (pPrev g * pPrev g' / 4) * (x.1 g / pPrev g + x.1 g' / pPrev g') ^ 2 *
          (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
        (x.1 g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
        (∑ l : Fin sys.L, sys.σSq *
          ((sys.M : ℝ) * sys.β g l * x.1 g + 2 * (sys.M : ℝ) * sys.β g' l * x.1 g')) -
        ∑ l : Fin sys.L,
          ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
              (α * ((sys.M : ℝ) * sys.β g l * x.1 g +
                2 * (sys.M : ℝ) * sys.β g' l * x.1 g')) -
            ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * x.2)
    let c2 : Fin sys.Nu → Fin sys.Nu → ℝ := fun g g' ↦
      (∑ l : Fin sys.L,
        ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) * (α * (2 * sys.σSq)) -
          ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * 3)) -
        ∑ l : Fin sys.L, sys.σSq * sys.σSq
    have hset :
        {x : (Fin sys.Nu → ℝ) × ℝ | IsOP3Feasible sys pmax ε α pPrev lamPrev x.1 x.2} =
          (⋂ g : Fin sys.Nu, S_p g) ∩ (⋂ g : Fin sys.Nu, S_snr g) ∩ S_lam ∩
            (⋂ g : Fin sys.Nu, ⋂ g' : Fin sys.Nu, ⋂ (_ : g < g'),
              {x ∈ Set.univ | f1 g g' x ≤ c1 g g'} ∩ {x ∈ Set.univ | f2 g g' x ≤ c2 g g'}) := by
      ext ⟨p, lam⟩
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_univ, true_and,
        S_p, S_snr, S_lam]
      rw [isOP3Feasible_iff]
      constructor
      · rintro ⟨hp, hpPrev', _, _, hbud, hlam, hcon⟩
        rw [isPowerBudgetFeasible_iff] at hbud
        refine ⟨⟨⟨hbud.1, hbud.2⟩, hlam⟩, ?_⟩
        intro g g' hlt
        obtain ⟨hc1, hc2⟩ := hcon g g' hlt
        simp only [thetaSingle_withPowers, thetaPair_withPowers] at hc1 hc2
        constructor
        · have hdiff : f1 g g' (p, lam) - c1 g g' =
              ((pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
                  (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
                ∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
              (∑ l : Fin sys.L,
                ((2 * th1Bar g g' l / (lamPrev + 3)) *
                    ((sys.M : ℝ) * sys.β g l * p g +
                      (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq) -
                  ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
            dsimp [f1, c1]
            have hsum :
                (∑ l : Fin sys.L,
                  sys.σSq * ((sys.M : ℝ) * sys.β g l * p g + (sys.M : ℝ) * sys.β g' l * p g')) -
                (∑ l : Fin sys.L,
                  ((2 * th1Bar g g' l / (lamPrev + 3)) *
                      ((sys.M : ℝ) * sys.β g l * p g + (sys.M : ℝ) * sys.β g' l * p g') -
                    ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * lam)) -
                ((∑ l : Fin sys.L,
                  ((2 * th1Bar g g' l / (lamPrev + 3)) * (2 * sys.σSq) -
                    ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * 3)) -
                  ∑ l : Fin sys.L, sys.σSq * sys.σSq) =
                (∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
                (∑ l : Fin sys.L,
                  ((2 * th1Bar g g' l / (lamPrev + 3)) *
                      ((sys.M : ℝ) * sys.β g l * p g +
                        (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq) -
                    ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
            linarith [hsum]
          linarith
        · have hdiff : f2 g g' (p, lam) - c2 g g' =
              ((pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
                  (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
                (p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
                ∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
              (∑ l : Fin sys.L,
                ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
                    (α * ((sys.M : ℝ) * sys.β g l * p g +
                      2 * (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq)) -
                  ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
            dsimp [f2, c2]
            have hsum :
                (∑ l : Fin sys.L,
                  sys.σSq *
                    ((sys.M : ℝ) * sys.β g l * p g + 2 * (sys.M : ℝ) * sys.β g' l * p g')) -
                (∑ l : Fin sys.L,
                  ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
                      (α * ((sys.M : ℝ) * sys.β g l * p g +
                        2 * (sys.M : ℝ) * sys.β g' l * p g')) -
                    ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * lam)) -
                ((∑ l : Fin sys.L,
                  ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) * (α * (2 * sys.σSq)) -
                    ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * 3)) -
                  ∑ l : Fin sys.L, sys.σSq * sys.σSq) =
                (∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
                (∑ l : Fin sys.L,
                  ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
                      (α * ((sys.M : ℝ) * sys.β g l * p g +
                        2 * (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq)) -
                    ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
            linarith [hsum]
          linarith
      · rintro ⟨⟨⟨hbud1, hbud2⟩, hlam⟩, hcon⟩
        have hp : ∀ g, 0 ≤ p g := fun g ↦ (hbud1 g).1
        refine ⟨hp, hpPrev, hpPrev_pos, hlamPrev, ⟨hbud1, hbud2⟩, hlam, ?_⟩
        intro g g' hlt
        obtain ⟨hf1, hf2⟩ := hcon g g' hlt
        simp only [thetaSingle_withPowers, thetaPair_withPowers]
        constructor
        · have hdiff : f1 g g' (p, lam) - c1 g g' =
              ((pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
                  (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
                ∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
              (∑ l : Fin sys.L,
                ((2 * th1Bar g g' l / (lamPrev + 3)) *
                    ((sys.M : ℝ) * sys.β g l * p g +
                      (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq) -
                  ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
            dsimp [f1, c1]
            have hsum :
                (∑ l : Fin sys.L,
                  sys.σSq * ((sys.M : ℝ) * sys.β g l * p g + (sys.M : ℝ) * sys.β g' l * p g')) -
                (∑ l : Fin sys.L,
                  ((2 * th1Bar g g' l / (lamPrev + 3)) *
                      ((sys.M : ℝ) * sys.β g l * p g + (sys.M : ℝ) * sys.β g' l * p g') -
                    ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * lam)) -
                ((∑ l : Fin sys.L,
                  ((2 * th1Bar g g' l / (lamPrev + 3)) * (2 * sys.σSq) -
                    ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * 3)) -
                  ∑ l : Fin sys.L, sys.σSq * sys.σSq) =
                (∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
                (∑ l : Fin sys.L,
                  ((2 * th1Bar g g' l / (lamPrev + 3)) *
                      ((sys.M : ℝ) * sys.β g l * p g +
                        (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq) -
                    ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
            linarith [hsum]
          linarith
        · have hdiff : f2 g g' (p, lam) - c2 g g' =
              ((pPrev g * pPrev g' / 4) * (p g / pPrev g + p g' / pPrev g') ^ 2 *
                  (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) +
                (p g') ^ 2 * (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) +
                ∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
              (∑ l : Fin sys.L,
                ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
                    (α * ((sys.M : ℝ) * sys.β g l * p g +
                      2 * (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq)) -
                  ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
            dsimp [f2, c2]
            have hsum :
                (∑ l : Fin sys.L,
                  sys.σSq *
                    ((sys.M : ℝ) * sys.β g l * p g + 2 * (sys.M : ℝ) * sys.β g' l * p g')) -
                (∑ l : Fin sys.L,
                  ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
                      (α * ((sys.M : ℝ) * sys.β g l * p g +
                        2 * (sys.M : ℝ) * sys.β g' l * p g')) -
                    ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * lam)) -
                ((∑ l : Fin sys.L,
                  ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) * (α * (2 * sys.σSq)) -
                    ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * 3)) -
                  ∑ l : Fin sys.L, sys.σSq * sys.σSq) =
                (∑ l : Fin sys.L, sys.σSq *
                  ((sys.M : ℝ) * sys.β g l * p g +
                    2 * (sys.M : ℝ) * sys.β g' l * p g' + sys.σSq)) -
                (∑ l : Fin sys.L,
                  ((2 * (α * th2Bar g g' l) / (lamPrev + 3)) *
                      (α * ((sys.M : ℝ) * sys.β g l * p g +
                        2 * (sys.M : ℝ) * sys.β g' l * p g' + 2 * sys.σSq)) -
                    ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * (lam + 3))) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
            linarith [hsum]
          linarith
    rw [hset]
    refine (((Convex.inter (convex_iInter fun g ↦ ?_) (convex_iInter fun g ↦ ?_)).inter
      ?_).inter (convex_iInter fun g ↦ convex_iInter fun g' ↦ convex_iInter fun _ ↦
        Convex.inter ?_ ?_))
    · refine Convex.inter (convex_halfSpace_ge ?_ 0) (convex_halfSpace_le ?_ pmax)
      · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · refine convex_halfSpace_ge ⟨fun x y ↦ ?_, fun c x ↦ ?_⟩ ε
      · change (1 / ((sys.L : ℝ) * sys.σSq)) *
            (∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * (x.1 g + y.1 g)) =
          (1 / ((sys.L : ℝ) * sys.σSq)) * (∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * x.1 g) +
            (1 / ((sys.L : ℝ) * sys.σSq)) * (∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * y.1 g)
        simp only [mul_add, Finset.sum_add_distrib]
      · change (1 / ((sys.L : ℝ) * sys.σSq)) *
            (∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * (c * x.1 g)) =
          c * ((1 / ((sys.L : ℝ) * sys.σSq)) * (∑ l : Fin sys.L, (sys.M : ℝ) * sys.β g l * x.1 g))
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
    · exact convex_halfSpace_gt ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0
    · refine ConvexOn.convex_le ?_ (c1 g g')
      let Lq : ((Fin sys.Nu → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x.1 g / pPrev g + x.1 g' / pPrev g'
          map_add' := fun x y ↦ by simp [add_div]; ring
          map_smul' := fun r x ↦ by simp [mul_div_assoc]; ring }
      let L1 : ((Fin sys.Nu → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦
            ∑ l : Fin sys.L,
              ((sys.σSq - 2 * th1Bar g g' l / (lamPrev + 3)) *
                  ((sys.M : ℝ) * sys.β g l * x.1 g + (sys.M : ℝ) * sys.β g' l * x.1 g') +
                ((th1Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * x.2)
          map_add' := fun x y ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
            ring
          map_smul' := fun r x ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring }
      have hc : 0 ≤ (pPrev g * pPrev g' / 4) *
          ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l :=
        mul_nonneg (div_nonneg (mul_nonneg (hpPrev_pos g).le (hpPrev_pos g').le) (by norm_num))
          (Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg (sq_nonneg _) (sys.hβ g l).le) (sys.hβ g' l).le)
      have hf1_eq : f1 g g' =
          (fun x ↦ ((pPrev g * pPrev g' / 4) *
            ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) * (Lq x) ^ 2) +
          (L1 : ((Fin sys.Nu → ℝ) × ℝ) → ℝ) := by
        ext x
        dsimp [f1, Lq, L1]
        rw [add_sub_assoc]
        congr 1
        · ring
        · rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      rw [hf1_eq]
      exact (convexOn_sq_linear Lq hc).add (L1.convexOn convex_univ)
    · refine ConvexOn.convex_le ?_ (c2 g g')
      let Lq : ((Fin sys.Nu → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x.1 g / pPrev g + x.1 g' / pPrev g'
          map_add' := fun x y ↦ by simp [add_div]; ring
          map_smul' := fun r x ↦ by simp [mul_div_assoc]; ring }
      let Lself : ((Fin sys.Nu → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x.1 g'
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let L2 : ((Fin sys.Nu → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦
            ∑ l : Fin sys.L,
              ((sys.σSq - 2 * α ^ 2 * th2Bar g g' l / (lamPrev + 3)) *
                  ((sys.M : ℝ) * sys.β g l * x.1 g + 2 * (sys.M : ℝ) * sys.β g' l * x.1 g') +
                ((α * th2Bar g g' l) ^ 2 / (lamPrev + 3) ^ 2) * x.2)
          map_add' := fun x y ↦ by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
            ring
          map_smul' := fun r x ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ring }
      have hc1 : 0 ≤ (pPrev g * pPrev g' / 4) *
          ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l :=
        mul_nonneg (div_nonneg (mul_nonneg (hpPrev_pos g).le (hpPrev_pos g').le) (by norm_num))
          (Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg (sq_nonneg _) (sys.hβ g l).le) (sys.hβ g' l).le)
      have hc2 : 0 ≤ ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2 :=
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hf2_eq : f2 g g' =
          ((fun x ↦ ((pPrev g * pPrev g' / 4) *
            ∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g l * sys.β g' l) * (Lq x) ^ 2) +
           fun x ↦ (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * (sys.β g' l) ^ 2) * (Lself x) ^ 2) +
          (L2 : ((Fin sys.Nu → ℝ) × ℝ) → ℝ) := by
        ext x
        dsimp [f2, Lq, Lself, L2]
        rw [add_sub_assoc]
        congr 1
        · ring
        · rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
      rw [hf2_eq]
      exact ((convexOn_sq_linear Lq hc1).add (convexOn_sq_linear Lself hc2)).add
        (L2.convexOn convex_univ)
  · have hempty :
        {x : (Fin sys.Nu → ℝ) × ℝ | IsOP3Feasible sys pmax ε α pPrev lamPrev x.1 x.2} = ∅ := by
      ext ⟨p, lam⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hpPrev_pos, hlamPrev, _⟩
      exact hbase ⟨hpPrev_pos, hlamPrev⟩
    rw [hempty]
    exact convex_empty

/-- Monotone objective improvement and `𝒪𝒫_2`-feasibility of any optimal solution `(pOpt, lamOpt)`
of the SCA subproblem `𝒪𝒫_3^(κ)`. -/
theorem sca_monotone_objective {sys : LoRaSystem} {pmax ε : ℝ}
    {pPrev : Fin sys.Nu → ℝ} {lamPrev : ℝ}
    (hSelf : IsOP3Feasible sys pmax ε 1 pPrev lamPrev pPrev lamPrev)
    {pOpt : Fin sys.Nu → ℝ} {lamOpt : ℝ}
    (hOpt : IsOP3Feasible sys pmax ε 1 pPrev lamPrev pOpt lamOpt)
    (hMax : ∀ p' lam', IsOP3Feasible sys pmax ε 1 pPrev lamPrev p' lam' → lam' ≤ lamOpt) :
    lamPrev ≤ lamOpt ∧ IsOP2Feasible sys pmax ε pOpt lamOpt :=
  ⟨hMax pPrev lamPrev hSelf, isOP2Feasible_of_isOP3Feasible zero_lt_one le_rfl hOpt⟩

/-- Uniform upper bound on `(jaccardSingle (withPowers sys p hp) g g')⁻¹` over power-budget
feasible points `0 ≤ p_g ≤ p_max`, yielding boundedness of the `𝒪𝒫_2` objective `λ` whenever
`2 ≤ N_u`. -/
theorem jaccardSingle_inv_le_of_le_pmax (sys : LoRaSystem) {pmax : ℝ}
    {p : Fin sys.Nu → ℝ} (hp : ∀ g, 0 ≤ p g) (hle : ∀ g, p g ≤ pmax) (g g' : Fin sys.Nu) :
    (jaccardSingle (withPowers sys p hp) g g')⁻¹ ≤
      (∑ l : Fin sys.L,
        (((sys.M : ℝ) * sys.β g l * pmax + sys.σSq) ^ 2 +
          ((sys.M : ℝ) * sys.β g' l * pmax + sys.σSq) ^ 2)) /
        ((sys.L : ℝ) * sys.σSq ^ 2) := by
  have hne : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  have hnum_pos : 0 < ∑ l : Fin sys.L,
      singleEdBinPower (withPowers sys p hp) g l * singleEdBinPower (withPowers sys p hp) g' l :=
    Finset.sum_pos (fun l _ ↦ mul_pos (singleEdBinPower_pos (withPowers sys p hp) g l)
      (singleEdBinPower_pos (withPowers sys p hp) g' l)) hne
  have hnum_lb :
      (sys.L : ℝ) * sys.σSq ^ 2 ≤
        ∑ l : Fin sys.L,
          singleEdBinPower (withPowers sys p hp) g l *
            singleEdBinPower (withPowers sys p hp) g' l := by
    calc
      (sys.L : ℝ) * sys.σSq ^ 2 = ∑ _ : Fin sys.L, sys.σSq * sys.σSq := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ l : Fin sys.L,
          singleEdBinPower (withPowers sys p hp) g l *
            singleEdBinPower (withPowers sys p hp) g' l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hg_ge : sys.σSq ≤ singleEdBinPower (withPowers sys p hp) g l := by
          rw [singleEdBinPower_withPowers]
          have : 0 ≤ (sys.M : ℝ) * sys.β g l * p g :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sys.hβ g l).le) (hp g)
          linarith
        have hg'_ge : sys.σSq ≤ singleEdBinPower (withPowers sys p hp) g' l := by
          rw [singleEdBinPower_withPowers]
          have : 0 ≤ (sys.M : ℝ) * sys.β g' l * p g' :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sys.hβ g' l).le) (hp g')
          linarith
        exact mul_le_mul hg_ge hg'_ge sys.hσSq.le
          (singleEdBinPower_pos (withPowers sys p hp) g l).le
  have hden_ub :
      (∑ l : Fin sys.L, (singleEdBinPower (withPowers sys p hp) g l) ^ 2 +
        ∑ l : Fin sys.L, (singleEdBinPower (withPowers sys p hp) g' l) ^ 2 -
        ∑ l : Fin sys.L,
          singleEdBinPower (withPowers sys p hp) g l *
            singleEdBinPower (withPowers sys p hp) g' l) ≤
      ∑ l : Fin sys.L,
        (((sys.M : ℝ) * sys.β g l * pmax + sys.σSq) ^ 2 +
          ((sys.M : ℝ) * sys.β g' l * pmax + sys.σSq) ^ 2) := by
    have hsum1 :
        ∑ l : Fin sys.L, (singleEdBinPower (withPowers sys p hp) g l) ^ 2 ≤
          ∑ l : Fin sys.L, ((sys.M : ℝ) * sys.β g l * pmax + sys.σSq) ^ 2 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have h0 : 0 ≤ singleEdBinPower (withPowers sys p hp) g l :=
        (singleEdBinPower_pos (withPowers sys p hp) g l).le
      have h1 : singleEdBinPower (withPowers sys p hp) g l ≤
          (sys.M : ℝ) * sys.β g l * pmax + sys.σSq := by
        rw [singleEdBinPower_withPowers]
        have hcoef : 0 ≤ (sys.M : ℝ) * sys.β g l :=
          mul_nonneg (Nat.cast_nonneg _) (sys.hβ g l).le
        linarith [mul_le_mul_of_nonneg_left (hle g) hcoef]
      exact pow_le_pow_left₀ h0 h1 2
    have hsum2 :
        ∑ l : Fin sys.L, (singleEdBinPower (withPowers sys p hp) g' l) ^ 2 ≤
          ∑ l : Fin sys.L, ((sys.M : ℝ) * sys.β g' l * pmax + sys.σSq) ^ 2 := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have h0 : 0 ≤ singleEdBinPower (withPowers sys p hp) g' l :=
        (singleEdBinPower_pos (withPowers sys p hp) g' l).le
      have h1 : singleEdBinPower (withPowers sys p hp) g' l ≤
          (sys.M : ℝ) * sys.β g' l * pmax + sys.σSq := by
        rw [singleEdBinPower_withPowers]
        have hcoef : 0 ≤ (sys.M : ℝ) * sys.β g' l :=
          mul_nonneg (Nat.cast_nonneg _) (sys.hβ g' l).le
        linarith [mul_le_mul_of_nonneg_left (hle g') hcoef]
      exact pow_le_pow_left₀ h0 h1 2
    rw [Finset.sum_add_distrib]
    linarith [hnum_pos]
  have hden_pos : 0 < (sys.L : ℝ) * sys.σSq ^ 2 :=
    mul_pos (Nat.cast_pos.mpr sys.hL) (sq_pos_of_pos sys.hσSq)
  erw [jaccardSingle_eq_sum (withPowers sys p hp) g g', inv_div]
  exact div_le_div₀
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    hden_ub hden_pos hnum_lb

/-- Objective convergence of the `α = 1` SCA sequence: if `(pSeq κ, lamSeq κ)` solves each
convex subproblem `𝒪𝒫_3^(κ)` with `α = 1` for `2 ≤ N_u`, then `lamSeq` is non-decreasing, uniformly
bounded above, and converges to `⨆ κ, lamSeq κ`. -/
theorem tendsto_sca_monotone_sequence {sys : LoRaSystem} (hNu : 2 ≤ sys.Nu)
    {pmax ε : ℝ} (pSeq : ℕ → Fin sys.Nu → ℝ) (lamSeq : ℕ → ℝ)
    (hstep : ∀ κ : ℕ,
      IsOP3Feasible sys pmax ε 1 (pSeq κ) (lamSeq κ) (pSeq (κ + 1)) (lamSeq (κ + 1)))
    (hopt : ∀ κ : ℕ, ∀ p' lam', IsOP3Feasible sys pmax ε 1 (pSeq κ) (lamSeq κ) p' lam' →
      lam' ≤ lamSeq (κ + 1))
    (hinit : IsOP2Feasible sys pmax ε (pSeq 0) (lamSeq 0)) :
    Monotone lamSeq ∧ BddAbove (Set.range lamSeq) ∧
      Filter.Tendsto lamSeq Filter.atTop (nhds (⨆ κ, lamSeq κ)) := by
  have hfeas2 : ∀ κ : ℕ, IsOP2Feasible sys pmax ε (pSeq κ) (lamSeq κ) := by
    intro κ
    induction κ with
    | zero => exact hinit
    | succ κ _ => exact isOP2Feasible_of_isOP3Feasible zero_lt_one le_rfl (hstep κ)
  have hmono : Monotone lamSeq := by
    refine monotone_nat_of_le_succ fun κ ↦ ?_
    have hppos : ∀ g, 0 < pSeq κ g := by
      obtain ⟨_, _, hppos, _⟩ := (isOP3Feasible_iff _ _ _ _ _ _ _ _).mp (hstep κ)
      exact hppos
    have hself := isOP3Feasible_self hppos (hfeas2 κ)
    exact (sca_monotone_objective hself (hstep κ) (hopt κ)).1
  let g0 : Fin sys.Nu := ⟨0, by omega⟩
  let g1 : Fin sys.Nu := ⟨1, by omega⟩
  let U : ℝ :=
    (∑ l : Fin sys.L,
      (((sys.M : ℝ) * sys.β g0 l * pmax + sys.σSq) ^ 2 +
        ((sys.M : ℝ) * sys.β g1 l * pmax + sys.σSq) ^ 2)) /
      ((sys.L : ℝ) * sys.σSq ^ 2)
  have hbdd : BddAbove (Set.range lamSeq) := by
    refine ⟨U, ?_⟩
    rintro _ ⟨κ, rfl⟩
    obtain ⟨hp, hbud, _, hjac⟩ := (isOP2Feasible_iff _ _ _ _ _).mp (hfeas2 κ)
    have hlt01 : g0 < g1 := by simp [g0, g1, Fin.lt_def]
    have hlam_le : lamSeq κ ≤ (jaccardSingle (withPowers sys (pSeq κ) hp) g0 g1)⁻¹ :=
      (hjac g0 g1 hlt01).1
    exact le_trans hlam_le
      (jaccardSingle_inv_le_of_le_pmax sys hp (fun g ↦ (hbud.1 g).2) g0 g1)
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono hbdd⟩

end Papers.arxiv_2111_10022
