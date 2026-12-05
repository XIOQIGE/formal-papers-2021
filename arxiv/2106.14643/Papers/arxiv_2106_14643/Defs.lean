module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu,
   "Privacy-Utility Trade-Offs Against Limited Adversaries", arXiv:2106.14643 (v1),
   https://arxiv.org/abs/2106.14643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Foundations for Privacy-Utility Trade-Offs Against Limited Adversaries

Core probability, channel, matrix, Euclidean simplex, adversary-support, information-theoretic cost,
distortion, and census-domain definitions for Duan–Xu–Yan–Topcu (`arXiv:2106.14643v1`), Sections
2, 3, 4.1, 5.2, and 6.1.

## Main declarations

- Joint and marginal laws and discrete channels: `margX`, `margY`, `jointXYZ`, `jointXZ`, `margZ`,
  `jointProdXZ`, `condXGivenZ`.
- Matrix and Euclidean simplex bridges: `jointMatrix`, `channelMatrix`, `jointEuclidean`,
  `toPMFOfSimplex`, `frobeniusDist`, `IsSimplexRowMatrix`, `channelOfMatrix`.
- Standing support assumptions: `Assump1`, `Assump2a`, `Assump2b`, `Assump2c`,
  `assump2c_implies_assump2a_and_assump2b`.
- Inference costs, leakage, and baseline optimality: `priorCost`, `priorCostReal`, `optPriorCost`,
  `optPriorCostReal`, `adOptPriorCost`, `adOptPriorCostReal`, `PosteriorWellDefined`,
  `condPriorCostAt`, `optCondCostAt`, `postCost`, `postCostReal`, `adPostCost`, `adPostCostReal`,
  `infoLeakage`, `adLeakageEReal`, `adLeakageReal`, `bitsOfNats`.
- Distortion, direct-release embedding, and census erasure domain: `expectedDistortion`,
  `IsValidDistortion`, `IsFeasibleMapping`, `identityChannel`, `CensusPrivate`, `CensusAge`,
  `CensusGender`, `CensusEducation`, `CensusPublic`, `CensusReleased`, `censusEmbed`,
  `censusDistortion`, `pmfOfCounts`.

## Source correspondence

In `main.tex` (`arXiv:2106.14643v1`):
- Section 2: notation, probability simplex, Frobenius norm, entropy,
  conditional entropy, mutual information, KL divergence.
- Section 3: inference costs `\eqref{eq:adcost}`, `\eqref{eq:optq}`,
  `\eqref{eq:conditionalcost}`, `\eqref{eq:optqwithz}`, `\eqref{eq:utilityprivacy}`,
  and Assumption 1.
- Section 4.1: Assumption 2, biased
  posteriors, and mismatch costs.
- Section 5.2 (`\eqref{eq:postcost}`): real-valued adversary posterior cost representation.
- Section 6.1: census attribute domain, empirical count PMF, and erasure
  distortion.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2106_14643

/-! ### Census attribute types and direct-release embedding -/

section CensusDomain

/-- Binary private income attribute in the census example (`high` = `≥ 50K`, `low` = `< 50K`). -/
inductive CensusPrivate : Type
  | high
  | low
  deriving DecidableEq

instance : Fintype CensusPrivate where
  elems := ⟨Multiset.ofList [.high, .low], by decide⟩
  complete x := by cases x <;> decide

/-- Discretized age attribute (`[0, 30]`, `(30, 60]`, `(60, 100]`) in the census example. -/
inductive CensusAge : Type
  | young
  | middleAged
  | senior
  deriving DecidableEq

instance : Fintype CensusAge where
  elems := ⟨Multiset.ofList [.young, .middleAged, .senior], by decide⟩
  complete x := by cases x <;> decide

/-- Gender attribute in the census example. -/
inductive CensusGender : Type
  | male
  | female
  deriving DecidableEq

instance : Fintype CensusGender where
  elems := ⟨Multiset.ofList [.male, .female], by decide⟩
  complete x := by cases x <;> decide

/-- Discretized education attribute in the census example. -/
inductive CensusEducation : Type
  | others
  | college
  | graduate
  deriving DecidableEq

instance : Fintype CensusEducation where
  elems := ⟨Multiset.ofList [.others, .college, .graduate], by decide⟩
  complete x := by cases x <;> decide

/-- Public attribute tuple `(age, gender, education)` of cardinality `18`. -/
abbrev CensusPublic : Type := CensusAge × CensusGender × CensusEducation

/-- Released attribute tuple obtained by erasing zero, one, or two dimensions of `CensusPublic`
(so at least one coordinate remains unerased), of cardinality `47`. -/
abbrev CensusReleased : Type :=
  {z : Option CensusAge × Option CensusGender × Option CensusEducation //
    z.1.isSome ∨ z.2.1.isSome ∨ z.2.2.isSome}

/-- Cardinality of `CensusPrivate` equals `2`. -/
theorem card_censusPrivate : Fintype.card CensusPrivate = 2 := by decide

/-- Cardinality of `CensusPublic` equals `18`. -/
theorem card_censusPublic : Fintype.card CensusPublic = 18 := by decide

/-- Cardinality of `CensusReleased` equals `47`. -/
theorem card_censusReleased : Fintype.card CensusReleased = 47 := by decide

/-- Direct-release embedding `CensusPublic ↪ CensusReleased` with zero erasures. -/
def censusEmbed : CensusPublic ↪ CensusReleased where
  toFun y := ⟨(some y.1, some y.2.1, some y.2.2), by simp⟩
  inj' a b h := by
    rcases a with ⟨a1, a2, a3⟩
    rcases b with ⟨b1, b2, b3⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl

/-- Evaluation of `censusEmbed` at `(age, gender, education)`. -/
@[simp, grind =]
theorem censusEmbed_apply (y : CensusPublic) :
    censusEmbed y = ⟨(some y.1, some y.2.1, some y.2.2), by simp⟩ := rfl

end CensusDomain

noncomputable section

/-! ### Joint and marginal PMFs, discrete channels, and conditional posteriors -/

section JointAndChannelPMFs

variable {X Y Z : Type*}

/-- Marginal probability mass function of the private variable `X` extracted from `pXY`. -/
def margX (pXY : PMF (X × Y)) : PMF X := pXY.map Prod.fst

/-- Definitional unfolding of `margX`. -/
lemma margX_def (pXY : PMF (X × Y)) : margX pXY = pXY.map Prod.fst := rfl

/-- Marginal probability mass function of the useful variable `Y` extracted from `pXY`. -/
def margY (pXY : PMF (X × Y)) : PMF Y := pXY.map Prod.snd

/-- Definitional unfolding of `margY`. -/
lemma margY_def (pXY : PMF (X × Y)) : margY pXY = pXY.map Prod.snd := rfl

/-- Infinite-sum evaluation of `margX pXY` at `x`. -/
theorem margX_apply_tsum (pXY : PMF (X × Y)) (x : X) :
    margX pXY x = ∑' y : Y, pXY (x, y) :=
  PMF.map_fst_apply pXY x

/-- Infinite-sum evaluation of `margY pXY` at `y`. -/
theorem margY_apply_tsum (pXY : PMF (X × Y)) (y : Y) :
    margY pXY y = ∑' x : X, pXY (x, y) :=
  PMF.map_snd_apply pXY y

/-- Finite-sum evaluation of `margX pXY` at `x`. -/
@[simp, grind =]
theorem margX_apply [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    margX pXY x = ∑ y : Y, pXY (x, y) :=
  PMF.map_fst_apply_fintype pXY x

/-- Finite-sum evaluation of `margY pXY` at `y`. -/
@[simp, grind =]
theorem margY_apply [Fintype X] (pXY : PMF (X × Y)) (y : Y) :
    margY pXY y = ∑ x : X, pXY (x, y) :=
  PMF.map_snd_apply_fintype pXY y

/-- Real-valued finite-sum evaluation of `(margX pXY x).toReal`. -/
theorem toReal_margX_apply [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    (margX pXY x).toReal = ∑ y : Y, (pXY (x, y)).toReal := by
  rw [margX_apply, ENNReal.toReal_sum fun y _ ↦ pXY.apply_ne_top (x, y)]

/-- Real-valued finite-sum evaluation of `(margY pXY y).toReal`. -/
theorem toReal_margY_apply [Fintype X] (pXY : PMF (X × Y)) (y : Y) :
    (margY pXY y).toReal = ∑ x : X, (pXY (x, y)).toReal := by
  rw [margY_apply, ENNReal.toReal_sum fun x _ ↦ pXY.apply_ne_top (x, y)]

/-- Joint probability mass function on `X × Y × Z` induced by `pXY` and privacy mapping `m`
via the Markov chain `X — Y — Z`. -/
def jointXYZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : PMF (X × Y × Z) :=
  pXY.bind fun xy ↦ (m xy.2).map fun z ↦ (xy.1, xy.2, z)

/-- Definitional unfolding of `jointXYZ`. -/
lemma jointXYZ_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    jointXYZ pXY m = pXY.bind fun xy ↦ (m xy.2).map fun z ↦ (xy.1, xy.2, z) := rfl

/-- Pointwise mass of `jointXYZ pXY m` at `(x, y, z)` equals `pXY (x, y) * m y z`. -/
@[simp, grind =]
theorem jointXYZ_apply (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (x : X) (y : Y) (z : Z) :
    jointXYZ pXY m (x, y, z) = pXY (x, y) * m y z := by
  classical
  rw [jointXYZ_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single z] <;> [simp; (intro z' hz'; simp [hz'.symm])]
  · intro xy' hxy'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by
      split_ifs with heq
      · exfalso; apply hxy'; cases heq; rfl
      · rfl, mul_zero]

/-- Real-valued pointwise mass of `jointXYZ pXY m` at `(x, y, z)`. -/
theorem toReal_jointXYZ_apply (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (y : Y) (z : Z) :
    (jointXYZ pXY m (x, y, z)).toReal = (pXY (x, y)).toReal * (m y z).toReal := by
  rw [jointXYZ_apply, ENNReal.toReal_mul]

/-- Joint probability mass function of `(X, Z)` induced by `pXY` and privacy mapping `m`. -/
def jointXZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : PMF (X × Z) :=
  (jointXYZ pXY m).map fun xyz ↦ (xyz.1, xyz.2.2)

/-- Definitional unfolding of `jointXZ`. -/
lemma jointXZ_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    jointXZ pXY m = (jointXYZ pXY m).map fun xyz ↦ (xyz.1, xyz.2.2) := rfl

/-- Bind representation of `jointXZ pXY m`. -/
theorem jointXZ_eq_bind (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    jointXZ pXY m = pXY.bind fun xy ↦ (m xy.2).map fun z ↦ (xy.1, z) := by
  rw [jointXZ_def, jointXYZ_def, PMF.map_bind]
  congr 1; funext xy; rw [PMF.map_comp]; rfl

/-- Infinite-sum formula for `jointXZ pXY m (x, z)`. -/
theorem jointXZ_apply_tsum (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (x : X) (z : Z) :
    jointXZ pXY m (x, z) = ∑' y : Y, pXY (x, y) * m y z := by
  classical
  rw [jointXZ_eq_bind, PMF.bind_apply, _root_.tsum_prod']
  rw [tsum_eq_single x]
  · refine tsum_congr fun y ↦ ?_
    rw [PMF.map_apply, tsum_eq_single z] <;> [simp; (intro z' hz'; simp [hz'.symm])]
  · intro x' hx'
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun z' ↦ by simp [hx'.symm], mul_zero]

/-- Finite-sum formula for `jointXZ pXY m (x, z)`. -/
@[simp, grind =]
theorem jointXZ_apply [Fintype Y] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) : jointXZ pXY m (x, z) = ∑ y : Y, pXY (x, y) * m y z := by
  rw [jointXZ_apply_tsum, tsum_fintype]

/-- Real-valued finite-sum formula for `(jointXZ pXY m (x, z)).toReal`. -/
theorem toReal_jointXZ_apply [Fintype Y] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) :
    (jointXZ pXY m (x, z)).toReal = ∑ y : Y, (pXY (x, y)).toReal * (m y z).toReal := by
  rw [jointXZ_apply, ENNReal.toReal_sum fun y _ ↦
    ENNReal.mul_ne_top (pXY.apply_ne_top (x, y)) ((m y).apply_ne_top z)]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

/-- Marginal distribution of the released variable `Z` induced by `pXY` and channel `m`. -/
def margZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : PMF Z :=
  channelOutputPMF (margY pXY) m

/-- Definitional unfolding of `margZ`. -/
lemma margZ_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    margZ pXY m = channelOutputPMF (margY pXY) m := rfl

/-- Finite-sum formula for `margZ pXY m z`. -/
@[simp, grind =]
theorem margZ_apply [Fintype Y] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z) :
    margZ pXY m z = ∑ y : Y, margY pXY y * m y z :=
  channelOutputPMF_apply_fintype (margY pXY) m z

/-- Real-valued finite-sum formula for `(margZ pXY m z).toReal`. -/
theorem toReal_margZ_apply [Fintype Y] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z) :
    (margZ pXY m z).toReal = ∑ y : Y, (margY pXY y).toReal * (m y z).toReal :=
  toReal_channelOutputPMF_apply (margY pXY) m z

/-- First coordinate marginal of `jointXZ pXY m` equals `margX pXY`. -/
@[simp, grind =]
theorem map_fst_jointXZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    (jointXZ pXY m).map Prod.fst = margX pXY := by
  rw [jointXZ_eq_bind, PMF.map_bind, margX_def]
  have hrow : (fun xy : X × Y ↦ ((m xy.2).map fun z ↦ (xy.1, z)).map Prod.fst) =
      fun xy ↦ PMF.pure xy.1 := funext fun xy ↦ by
    rw [PMF.map_comp, show (Prod.fst ∘ fun z : Z ↦ (xy.1, z)) = Function.const Z xy.1 from rfl,
      PMF.map_const]
  rw [hrow]; rfl

/-- Second coordinate marginal of `jointXZ pXY m` equals `margZ pXY m`. -/
@[simp, grind =]
theorem map_snd_jointXZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    (jointXZ pXY m).map Prod.snd = margZ pXY m := by
  rw [jointXZ_eq_bind, PMF.map_bind, margZ_def, channelOutputPMF_def, margY_def]
  have hrow : (fun xy : X × Y ↦ ((m xy.2).map fun z ↦ (xy.1, z)).map Prod.snd) =
      fun xy ↦ m xy.2 := funext fun xy ↦ by
    rw [PMF.map_comp, show (Prod.snd ∘ fun z : Z ↦ (xy.1, z)) = id from rfl, PMF.map_id]
  rw [hrow, PMF.bind_map]; rfl

/-- Summing `jointXZ pXY m (x, z)` over `x : X` recovers `margZ pXY m z`. -/
theorem margZ_apply_eq_sum_jointXZ [Fintype X] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (z : Z) : margZ pXY m z = ∑ x : X, jointXZ pXY m (x, z) := by
  rw [← map_snd_jointXZ, PMF.map_snd_apply_fintype]

/-- Real-valued sum over `x : X` of `(jointXZ pXY m (x, z)).toReal` equals `(margZ pXY m z).toReal`.
-/
theorem toReal_margZ_apply_eq_sum_jointXZ [Fintype X] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) (z : Z) :
    (margZ pXY m z).toReal = ∑ x : X, (jointXZ pXY m (x, z)).toReal := by
  rw [margZ_apply_eq_sum_jointXZ,
    ENNReal.toReal_sum fun x _ ↦ (jointXZ pXY m).apply_ne_top (x, z)]

/-- Linearity of `jointXZ` in convex channel mixtures. -/
theorem jointXZ_channelMix {a b : ℝ≥0} (hab : a + b = 1) (pXY : PMF (X × Y))
    (m₁ m₂ : DiscreteChannel Y Z) :
    jointXZ pXY (channelMix hab m₁ m₂) = (jointXZ pXY m₁).mix hab (jointXZ pXY m₂) := by
  ext ⟨x, z⟩
  simp only [jointXZ_apply_tsum, channelMix_apply, PMF.mix_apply, mul_add, mul_left_comm,
    tsum_add, ENNReal.tsum_mul_left]

/-- Linearity of `margZ` in convex channel mixtures. -/
theorem margZ_channelMix {a b : ℝ≥0} (hab : a + b = 1) (pXY : PMF (X × Y))
    (m₁ m₂ : DiscreteChannel Y Z) :
    margZ pXY (channelMix hab m₁ m₂) = (margZ pXY m₁).mix hab (margZ pXY m₂) :=
  channelOutputPMF_channelMix hab (margY pXY) m₁ m₂

/-- Product probability mass function on `X × Z` with marginals `margX pXY` and
`margZ phatXY m`. -/
def jointProdXZ (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : PMF (X × Z) :=
  channelJointPMF (margX pXY) (fun _ ↦ margZ phatXY m)

/-- Definitional unfolding of `jointProdXZ`. -/
lemma jointProdXZ_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    jointProdXZ pXY phatXY m = channelJointPMF (margX pXY) (fun _ ↦ margZ phatXY m) := rfl

/-- Pointwise evaluation of `jointProdXZ pXY phatXY m` at `(x, z)`. -/
@[simp, grind =]
theorem jointProdXZ_apply (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) : jointProdXZ pXY phatXY m (x, z) = margX pXY x * margZ phatXY m z :=
  channelJointPMF_apply (margX pXY) (fun _ ↦ margZ phatXY m) x z

/-- Real-valued pointwise evaluation of `jointProdXZ pXY phatXY m` at `(x, z)`. -/
theorem toReal_jointProdXZ_apply (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) :
    (jointProdXZ pXY phatXY m (x, z)).toReal = (margX pXY x).toReal * (margZ phatXY m z).toReal :=
  by rw [jointProdXZ_apply, ENNReal.toReal_mul]

/-- First coordinate marginal of `jointProdXZ pXY phatXY m` equals `margX pXY`. -/
@[simp, grind =]
theorem map_fst_jointProdXZ (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    (jointProdXZ pXY phatXY m).map Prod.fst = margX pXY :=
  map_fst_channelJointPMF (margX pXY) (fun _ ↦ margZ phatXY m)

/-- Second coordinate marginal of `jointProdXZ pXY phatXY m` equals `margZ phatXY m`. -/
@[simp, grind =]
theorem map_snd_jointProdXZ (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    (jointProdXZ pXY phatXY m).map Prod.snd = margZ phatXY m := by
  rw [jointProdXZ_def, map_snd_channelJointPMF, channelOutputPMF_def, PMF.bind_const]

/-- Posterior distribution `p_{X|Z}(\cdot | z)` conditioned on `z` when `margZ pXY m z ≠ 0`. -/
def condXGivenZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) : PMF X :=
  ((jointXZ pXY m).fiberCond Prod.snd z (by simpa [map_snd_jointXZ] using hz)).map Prod.fst

/-- Definitional unfolding of `condXGivenZ`. -/
lemma condXGivenZ_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) :
    condXGivenZ pXY m z hz =
      ((jointXZ pXY m).fiberCond Prod.snd z (by simpa [map_snd_jointXZ] using hz)).map Prod.fst :=
  rfl

/-- Pointwise evaluation of `condXGivenZ pXY m z hz` at `x` equals
`jointXZ pXY m (x, z) / margZ pXY m z`. -/
@[simp, grind =]
theorem condXGivenZ_apply (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) (x : X) :
    condXGivenZ pXY m z hz x = jointXZ pXY m (x, z) / margZ pXY m z := by
  classical
  rw [condXGivenZ_def, PMF.map_apply, tsum_eq_single (x, z)]
  · simp [PMF.fiberCond_apply, map_snd_jointXZ, div_eq_mul_inv]
  · intro xz hxz
    by_cases hfst : x = xz.1
    · have hsnd : xz.2 ≠ z := fun h ↦ hxz (Prod.ext hfst.symm h)
      simp [PMF.fiberCond_apply, hsnd]
    · simp [hfst]

/-- Real-valued pointwise evaluation of `condXGivenZ pXY m z hz` at `x`. -/
theorem toReal_condXGivenZ_apply (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) (x : X) :
    (condXGivenZ pXY m z hz x).toReal =
      (jointXZ pXY m (x, z)).toReal / (margZ pXY m z).toReal := by
  rw [condXGivenZ_apply, ENNReal.toReal_div]

/-- Chain-rule factorization `margZ pXY m z * condXGivenZ pXY m z hz x = jointXZ pXY m (x, z)`. -/
theorem margZ_mul_condXGivenZ (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) (x : X) :
    margZ pXY m z * condXGivenZ pXY m z hz x = jointXZ pXY m (x, z) := by
  rw [condXGivenZ_apply, div_eq_mul_inv, mul_left_comm,
    ENNReal.mul_inv_cancel hz ((margZ pXY m).apply_ne_top z), mul_one]

end JointAndChannelPMFs

/-! ### Matrix and Euclidean simplex bridges -/

section MatrixAndSimplexBridges

variable {X Y Z : Type*}

/-- Matrix representation `P ∈ ℝ^{|X| × |Y|}` of a joint probability mass function `pXY`. -/
def jointMatrix (pXY : PMF (X × Y)) : Matrix X Y ℝ :=
  Matrix.of fun x y ↦ (pXY (x, y)).toReal

/-- Definitional unfolding of `jointMatrix`. -/
lemma jointMatrix_def (pXY : PMF (X × Y)) :
    jointMatrix pXY = Matrix.of fun x y ↦ (pXY (x, y)).toReal := rfl

/-- Entry `(x, y)` of `jointMatrix pXY` equals `(pXY (x, y)).toReal`. -/
@[simp, grind =]
theorem jointMatrix_apply (pXY : PMF (X × Y)) (x : X) (y : Y) :
    jointMatrix pXY x y = (pXY (x, y)).toReal := rfl

/-- Matrix representation `M ∈ ℝ^{|Y| × |Z|}` of a discrete channel `m : DiscreteChannel Y Z`. -/
def channelMatrix (m : DiscreteChannel Y Z) : Matrix Y Z ℝ :=
  Matrix.of fun y z ↦ (m y z).toReal

/-- Definitional unfolding of `channelMatrix`. -/
lemma channelMatrix_def (m : DiscreteChannel Y Z) :
    channelMatrix m = Matrix.of fun y z ↦ (m y z).toReal := rfl

/-- Entry `(y, z)` of `channelMatrix m` equals `(m y z).toReal`. -/
@[simp, grind =]
theorem channelMatrix_apply (m : DiscreteChannel Y Z) (y : Y) (z : Z) :
    channelMatrix m y z = (m y z).toReal := rfl

/-- Matrix product bridge `(jointMatrix pXY * channelMatrix m) x z = (jointXZ pXY m (x, z)).toReal`.
-/
theorem jointMatrix_mul_channelMatrix [Fintype Y] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) :
    (jointMatrix pXY * channelMatrix m) x z = (jointXZ pXY m (x, z)).toReal := by
  rw [Matrix.mul_apply, toReal_jointXZ_apply]
  rfl

/-- Row-stochastic matrix predicate: every entry is nonnegative and each row sums to `1`. -/
def IsSimplexRowMatrix [Fintype Z] (M : Y → Z → ℝ) : Prop :=
  (∀ y z, 0 ≤ M y z) ∧ ∀ y, ∑ z : Z, M y z = 1

/-- Definitional unfolding of `IsSimplexRowMatrix`. -/
lemma isSimplexRowMatrix_def [Fintype Z] (M : Y → Z → ℝ) :
    IsSimplexRowMatrix M ↔ (∀ y z, 0 ≤ M y z) ∧ ∀ y, ∑ z : Z, M y z = 1 := Iff.rfl

/-- Every `channelMatrix m` satisfies `IsSimplexRowMatrix`. -/
theorem isSimplexRowMatrix_channelMatrix [Fintype Z] (m : DiscreteChannel Y Z) :
    IsSimplexRowMatrix (fun y z ↦ channelMatrix m y z) :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun y ↦ (m y).sum_toReal_eq_one⟩

/-- Construct a `DiscreteChannel Y Z` from a row-stochastic matrix `M : Y → Z → ℝ`. -/
def channelOfMatrix [Fintype Z] (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M) :
    DiscreteChannel Y Z :=
  fun y ↦ PMF.ofFintype (fun z ↦ ENNReal.ofReal (M y z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hM.1 y z, hM.2 y, ENNReal.ofReal_one])

/-- Definitional unfolding of `channelOfMatrix`. -/
lemma channelOfMatrix_def [Fintype Z] (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M) :
    channelOfMatrix M hM = fun y ↦ PMF.ofFintype (fun z ↦ ENNReal.ofReal (M y z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hM.1 y z, hM.2 y, ENNReal.ofReal_one]) := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `channelOfMatrix M hM`. -/
@[simp, grind =]
theorem channelOfMatrix_apply [Fintype Z] (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M)
    (y : Y) (z : Z) : channelOfMatrix M hM y z = ENNReal.ofReal (M y z) := rfl

/-- Real-valued entry of `channelOfMatrix M hM` recovers `M y z`. -/
theorem toReal_channelOfMatrix_apply [Fintype Z] (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M)
    (y : Y) (z : Z) : (channelOfMatrix M hM y z).toReal = M y z := by
  rw [channelOfMatrix_apply, ENNReal.toReal_ofReal (hM.1 y z)]

/-- Converting `channelOfMatrix M hM` back to `channelMatrix` recovers `Matrix.of M`. -/
@[simp, grind =]
theorem channelMatrix_channelOfMatrix [Fintype Z] (M : Y → Z → ℝ) (hM : IsSimplexRowMatrix M) :
    channelMatrix (channelOfMatrix M hM) = Matrix.of M := by
  ext y z; rw [channelMatrix_apply, toReal_channelOfMatrix_apply]; rfl

/-- Converting `channelMatrix m` via `channelOfMatrix` recovers `m`. -/
theorem channelOfMatrix_channelMatrix [Fintype Z] (m : DiscreteChannel Y Z) :
    channelOfMatrix (fun y z ↦ channelMatrix m y z) (isSimplexRowMatrix_channelMatrix m) = m := by
  ext y z
  rw [channelOfMatrix_apply, channelMatrix_apply, ENNReal.ofReal_toReal ((m y).apply_ne_top z)]

/-- Embedding of `PMF (X × Y)` into `EuclideanSpace ℝ (X × Y)`. -/
def jointEuclidean (pXY : PMF (X × Y)) : EuclideanSpace ℝ (X × Y) :=
  WithLp.toLp 2 fun xy ↦ (pXY xy).toReal

/-- Definitional unfolding of `jointEuclidean`. -/
lemma jointEuclidean_def (pXY : PMF (X × Y)) :
    jointEuclidean pXY = WithLp.toLp 2 fun xy ↦ (pXY xy).toReal := rfl

/-- Coordinate evaluation of `jointEuclidean pXY` at `xy`. -/
@[simp, grind =]
theorem jointEuclidean_apply (pXY : PMF (X × Y)) (xy : X × Y) :
    jointEuclidean pXY xy = (pXY xy).toReal := rfl

/-- Conversion from a simplex vector in `EuclideanSpace ℝ (X × Y)` to `PMF (X × Y)`. -/
def toPMFOfSimplex [Fintype X] [Fintype Y] (q : EuclideanSpace ℝ (X × Y))
    (hq_nn : ∀ xy, 0 ≤ q xy) (hq_sum : ∑ xy, q xy = 1) : PMF (X × Y) :=
  PMF.ofFintype (fun xy ↦ ENNReal.ofReal (q xy)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun xy _ ↦ hq_nn xy, hq_sum, ENNReal.ofReal_one])

/-- Definitional unfolding of `toPMFOfSimplex`. -/
lemma toPMFOfSimplex_def [Fintype X] [Fintype Y] (q : EuclideanSpace ℝ (X × Y))
    (hq_nn : ∀ xy, 0 ≤ q xy) (hq_sum : ∑ xy, q xy = 1) :
    toPMFOfSimplex q hq_nn hq_sum =
      PMF.ofFintype (fun xy ↦ ENNReal.ofReal (q xy)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun xy _ ↦ hq_nn xy, hq_sum, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `toPMFOfSimplex q hq_nn hq_sum`. -/
@[simp, grind =]
theorem toPMFOfSimplex_apply [Fintype X] [Fintype Y] (q : EuclideanSpace ℝ (X × Y))
    (hq_nn : ∀ xy, 0 ≤ q xy) (hq_sum : ∑ xy, q xy = 1) (xy : X × Y) :
    toPMFOfSimplex q hq_nn hq_sum xy = ENNReal.ofReal (q xy) := rfl

/-- Real-valued evaluation of `toPMFOfSimplex q hq_nn hq_sum`. -/
theorem toReal_toPMFOfSimplex_apply [Fintype X] [Fintype Y] (q : EuclideanSpace ℝ (X × Y))
    (hq_nn : ∀ xy, 0 ≤ q xy) (hq_sum : ∑ xy, q xy = 1) (xy : X × Y) :
    (toPMFOfSimplex q hq_nn hq_sum xy).toReal = q xy :=
  ENNReal.toReal_ofReal (hq_nn xy)

/-- Round-trip identity `jointEuclidean (toPMFOfSimplex q hq_nn hq_sum) = q`. -/
@[simp, grind =]
theorem jointEuclidean_toPMFOfSimplex [Fintype X] [Fintype Y] (q : EuclideanSpace ℝ (X × Y))
    (hq_nn : ∀ xy, 0 ≤ q xy) (hq_sum : ∑ xy, q xy = 1) :
    jointEuclidean (toPMFOfSimplex q hq_nn hq_sum) = q := by
  ext xy; rw [jointEuclidean_apply, toReal_toPMFOfSimplex_apply]

/-- Round-trip identity `toPMFOfSimplex (jointEuclidean pXY) ... = pXY`. -/
@[simp, grind =]
theorem toPMFOfSimplex_jointEuclidean [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    toPMFOfSimplex (jointEuclidean pXY) (fun _ ↦ ENNReal.toReal_nonneg)
      (PMF.sum_toReal_eq_one pXY) = pXY := by
  ext xy
  dsimp [toPMFOfSimplex, jointEuclidean]
  exact ENNReal.ofReal_toReal (pXY.apply_ne_top xy)

/-- Frobenius norm distance `‖P - Q‖_F` between two joint distributions on `X × Y`. -/
def frobeniusDist [Fintype X] [Fintype Y] (p q : PMF (X × Y)) : ℝ :=
  ‖jointEuclidean p - jointEuclidean q‖

/-- Definitional unfolding of `frobeniusDist`. -/
lemma frobeniusDist_def [Fintype X] [Fintype Y] (p q : PMF (X × Y)) :
    frobeniusDist p q = ‖jointEuclidean p - jointEuclidean q‖ := rfl

/-- Squared Frobenius distance equals the sum of squared pointwise mass differences. -/
theorem frobeniusDist_sq_eq_sum [Fintype X] [Fintype Y] (p q : PMF (X × Y)) :
    frobeniusDist p q ^ 2 = ∑ xy : X × Y, ((p xy).toReal - (q xy).toReal) ^ 2 := by
  rw [frobeniusDist_def, EuclideanSpace.real_norm_sq_eq]; rfl

/-- `frobeniusDist p p = 0`. -/
@[simp, grind =]
theorem frobeniusDist_self [Fintype X] [Fintype Y] (p : PMF (X × Y)) : frobeniusDist p p = 0 := by
  simp [frobeniusDist_def]

/-- Symmetry of `frobeniusDist`. -/
theorem frobeniusDist_comm [Fintype X] [Fintype Y] (p q : PMF (X × Y)) :
    frobeniusDist p q = frobeniusDist q p := by
  simp [frobeniusDist_def, norm_sub_rev]

/-- Nonnegativity of `frobeniusDist`. -/
theorem frobeniusDist_nonneg [Fintype X] [Fintype Y] (p q : PMF (X × Y)) :
    0 ≤ frobeniusDist p q :=
  norm_nonneg _

/-- Triangle inequality for `frobeniusDist`. -/
theorem frobeniusDist_triangle [Fintype X] [Fintype Y] (p q r : PMF (X × Y)) :
    frobeniusDist p r ≤ frobeniusDist p q + frobeniusDist q r :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Identity of indiscernibles for `frobeniusDist`. -/
@[simp, grind =]
theorem frobeniusDist_eq_zero_iff [Fintype X] [Fintype Y] {p q : PMF (X × Y)} :
    frobeniusDist p q = 0 ↔ p = q := by
  rw [frobeniusDist_def, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ PMF.ext fun xy ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hxy : (p xy).toReal = (q xy).toReal := by simpa using congrArg (fun v ↦ v xy) h
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top xy) (q.apply_ne_top xy)).1 hxy

end MatrixAndSimplexBridges

/-! ### Support assumptions on true and biased joint distributions -/

section Assumptions

variable {X Y : Type*}

/-- Standing assumption that every realization in `X` and `Y` has positive marginal probability
under `pXY`. -/
def Assump1 (pXY : PMF (X × Y)) : Prop :=
  (∀ x : X, margX pXY x ≠ 0) ∧ (∀ y : Y, margY pXY y ≠ 0)

/-- Definitional unfolding of `Assump1`. -/
lemma assump1_def (pXY : PMF (X × Y)) :
    Assump1 pXY ↔ (∀ x : X, margX pXY x ≠ 0) ∧ (∀ y : Y, margY pXY y ≠ 0) := Iff.rfl

/-- Real-valued characterization of `Assump1`. -/
theorem assump1_iff (pXY : PMF (X × Y)) :
    Assump1 pXY ↔
      (∀ x : X, 0 < (margX pXY x).toReal) ∧ (∀ y : Y, 0 < (margY pXY y).toReal) := by
  simp only [assump1_def]
  exact and_congr
    (forall_congr' fun x ↦ ⟨fun h ↦ ENNReal.toReal_pos h ((margX pXY).apply_ne_top x),
      fun h ↦ (ENNReal.toReal_ne_zero.mp h.ne').1⟩)
    (forall_congr' fun y ↦ ⟨fun h ↦ ENNReal.toReal_pos h ((margY pXY).apply_ne_top y),
      fun h ↦ (ENNReal.toReal_ne_zero.mp h.ne').1⟩)

/-- Adversary support assumption (a): the biased `Y`-marginal has full support `Y`. -/
def Assump2a (phatXY : PMF (X × Y)) : Prop :=
  ∀ y : Y, margY phatXY y ≠ 0

/-- Definitional unfolding of `Assump2a`. -/
lemma assump2a_def (phatXY : PMF (X × Y)) :
    Assump2a phatXY ↔ ∀ y : Y, margY phatXY y ≠ 0 := Iff.rfl

/-- Real-valued characterization of `Assump2a`. -/
theorem assump2a_iff (phatXY : PMF (X × Y)) :
    Assump2a phatXY ↔ ∀ y : Y, 0 < (margY phatXY y).toReal :=
  forall_congr' fun y ↦ ⟨fun h ↦ ENNReal.toReal_pos h ((margY phatXY).apply_ne_top y),
    fun h ↦ (ENNReal.toReal_ne_zero.mp h.ne').1⟩

/-- Adversary support assumption (b): the biased `X`-marginal has full support `X`. -/
def Assump2b (phatXY : PMF (X × Y)) : Prop :=
  ∀ x : X, margX phatXY x ≠ 0

/-- Definitional unfolding of `Assump2b`. -/
lemma assump2b_def (phatXY : PMF (X × Y)) :
    Assump2b phatXY ↔ ∀ x : X, margX phatXY x ≠ 0 := Iff.rfl

/-- Real-valued characterization of `Assump2b`. -/
theorem assump2b_iff (phatXY : PMF (X × Y)) :
    Assump2b phatXY ↔ ∀ x : X, 0 < (margX phatXY x).toReal :=
  forall_congr' fun x ↦ ⟨fun h ↦ ENNReal.toReal_pos h ((margX phatXY).apply_ne_top x),
    fun h ↦ (ENNReal.toReal_ne_zero.mp h.ne').1⟩

/-- Adversary support assumption (c): the support of `pXY` is contained in that of `phatXY`. -/
def Assump2c (pXY phatXY : PMF (X × Y)) : Prop :=
  ∀ x y, pXY (x, y) ≠ 0 → phatXY (x, y) ≠ 0

/-- Definitional unfolding of `Assump2c`. -/
lemma assump2c_def (pXY phatXY : PMF (X × Y)) :
    Assump2c pXY phatXY ↔ ∀ x y, pXY (x, y) ≠ 0 → phatXY (x, y) ≠ 0 := Iff.rfl

/-- Real-valued characterization of `Assump2c`. -/
theorem assump2c_iff (pXY phatXY : PMF (X × Y)) :
    Assump2c pXY phatXY ↔ ∀ x y, 0 < (pXY (x, y)).toReal → 0 < (phatXY (x, y)).toReal :=
  forall₂_congr fun x y ↦ ⟨fun h hp ↦ ENNReal.toReal_pos
    (h (ENNReal.toReal_ne_zero.mp hp.ne').1) (phatXY.apply_ne_top (x, y)),
    fun h hp ↦ (ENNReal.toReal_ne_zero.mp
      (h (ENNReal.toReal_pos hp (pXY.apply_ne_top (x, y)))).ne').1⟩

/-- Under `Assump1 pXY`, joint support inclusion `Assump2c pXY phatXY` implies both full
marginal support conditions `Assump2a phatXY` and `Assump2b phatXY`. -/
theorem assump2c_implies_assump2a_and_assump2b {pXY phatXY : PMF (X × Y)}
    (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY) :
    Assump2a phatXY ∧ Assump2b phatXY := by
  refine ⟨fun y hy ↦ h1.2 y ?_, fun x hx ↦ h1.1 x ?_⟩
  · rw [margY_apply_tsum] at hy ⊢
    rw [tsum_eq_zero_iff] at hy ⊢
    intro x
    by_contra hpx
    exact h2c x y hpx (hy x)
  · rw [margX_apply_tsum] at hx ⊢
    rw [tsum_eq_zero_iff] at hx ⊢
    intro y
    by_contra hpx
    exact h2c x y hpx (hx y)

end Assumptions

/-! ### Inference costs, leakage, and baseline optimality -/

section InferenceCostsAndBaseline

variable {X Y Z : Type*}

/-- Adversary expected prior inference cost under log-loss (in nats, `ℝ≥0∞`-valued). -/
def priorCost (pX qX : PMF X) : ℝ≥0∞ := pmfCrossEntropy pX qX

/-- Definitional unfolding of `priorCost`. -/
lemma priorCost_def (pX qX : PMF X) : priorCost pX qX = pmfCrossEntropy pX qX := rfl

/-- Real-valued adversary expected prior inference cost on a finite private alphabet `X`. -/
def priorCostReal [Fintype X] (pX qX : PMF X) : ℝ :=
  ∑ x : X, -(pX x).toReal * Real.log (qX x).toReal

/-- Definitional unfolding of `priorCostReal`. -/
lemma priorCostReal_def [Fintype X] (pX qX : PMF X) :
    priorCostReal pX qX = ∑ x : X, -(pX x).toReal * Real.log (qX x).toReal := rfl

/-- When `pX.support ⊆ qX.support` on a finite type `X`, `priorCost pX qX` equals
`ENNReal.ofReal (priorCostReal pX qX)`. -/
theorem priorCost_eq_ofReal [Fintype X] {pX qX : PMF X} (hsub : pX.support ⊆ qX.support) :
    priorCost pX qX = ENNReal.ofReal (priorCostReal pX qX) :=
  pmfCrossEntropy_fintype hsub

/-- Real-valued identity `(priorCost pX qX).toReal = priorCostReal pX qX` under support
inclusion. -/
theorem toReal_priorCost [Fintype X] {pX qX : PMF X} (hsub : pX.support ⊆ qX.support) :
    (priorCost pX qX).toReal = priorCostReal pX qX := by
  have hnn : 0 ≤ priorCostReal pX qX := Finset.sum_nonneg fun x _ ↦ by
    by_cases hpx : pX x = 0
    · simp [hpx]
    · have hqx : qX x ≠ 0 := hsub ((pX.mem_support_iff x).2 hpx)
      have hlog : Real.log (qX x).toReal ≤ 0 := Real.log_nonpos
        (ENNReal.toReal_pos hqx (qX.apply_ne_top x)).le
        (ENNReal.toReal_mono ENNReal.one_ne_top (qX.coe_le_one x))
      nlinarith [ENNReal.toReal_nonneg (a := pX x)]
  rw [priorCost_eq_ofReal hsub, ENNReal.toReal_ofReal hnn]

/-- Optimal prior inference cost `H(X)` achieved by the true prior `pX` (`ℝ≥0∞`-valued). -/
def optPriorCost (pX : PMF X) : ℝ≥0∞ := pmfShannonEntropy pX

/-- Definitional unfolding of `optPriorCost`. -/
lemma optPriorCost_def (pX : PMF X) : optPriorCost pX = pmfShannonEntropy pX := rfl

/-- Real-valued optimal prior inference cost `H(X)` on a finite private alphabet `X`. -/
def optPriorCostReal [Fintype X] (pX : PMF X) : ℝ := pmfShannonEntropyReal pX

/-- Definitional unfolding of `optPriorCostReal`. -/
lemma optPriorCostReal_def [Fintype X] (pX : PMF X) :
    optPriorCostReal pX = pmfShannonEntropyReal pX := rfl

/-- Bridge `(optPriorCost pX).toReal = optPriorCostReal pX` on a finite alphabet `X`. -/
@[simp, grind =]
theorem toReal_optPriorCost [Fintype X] (pX : PMF X) :
    (optPriorCost pX).toReal = optPriorCostReal pX :=
  toReal_pmfShannonEntropy pX

/-- Optimal prior inference cost `H(X) ≤ c₀(q_X)` is minimized by the true prior `pX`. -/
theorem optPriorCost_le_priorCost (pX qX : PMF X) : optPriorCost pX ≤ priorCost pX qX :=
  pmfShannonEntropy_le_pmfCrossEntropy pX qX

/-- Equality `c₀(q_X) = H(X)` holds iff `q_X = p_X`, provided `H(X) < ∞`. -/
theorem priorCost_eq_optPriorCost_iff {pX qX : PMF X} (hp : optPriorCost pX ≠ ⊤) :
    priorCost pX qX = optPriorCost pX ↔ qX = pX := by
  rw [priorCost_def, optPriorCost_def, pmfCrossEntropy_eq_pmfShannonEntropy_iff hp, eq_comm]

/-- Finite-alphabet equality `c₀(q_X) = H(X)` holds iff `q_X = p_X`. -/
theorem priorCost_eq_optPriorCost_iff_finite [Finite X] (pX qX : PMF X) :
    priorCost pX qX = optPriorCost pX ↔ qX = pX := by
  let _ : Fintype X := Fintype.ofFinite X
  refine priorCost_eq_optPriorCost_iff ?_
  rw [optPriorCost_def, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ENNReal.ofReal_ne_top

/-- Actual prior cost incurred by a limited adversary believing `phatXY` against true `pXY`. -/
def adOptPriorCost (pXY phatXY : PMF (X × Y)) : ℝ≥0∞ :=
  priorCost (margX pXY) (margX phatXY)

/-- Definitional unfolding of `adOptPriorCost`. -/
lemma adOptPriorCost_def (pXY phatXY : PMF (X × Y)) :
    adOptPriorCost pXY phatXY = priorCost (margX pXY) (margX phatXY) := rfl

/-- Real-valued actual prior cost incurred by a limited adversary believing `phatXY`. -/
def adOptPriorCostReal [Fintype X] (pXY phatXY : PMF (X × Y)) : ℝ :=
  priorCostReal (margX pXY) (margX phatXY)

/-- Definitional unfolding of `adOptPriorCostReal`. -/
lemma adOptPriorCostReal_def [Fintype X] (pXY phatXY : PMF (X × Y)) :
    adOptPriorCostReal pXY phatXY = priorCostReal (margX pXY) (margX phatXY) := rfl

/-- Well-definedness predicate for the biased posterior `\hat{p}_{X|Z}` under channel `m`: every
symbol `z` with positive true probability `p_Z(z) ≠ 0` has positive biased probability
`\hat{p}_Z(z) ≠ 0`. -/
def PosteriorWellDefined (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : Prop :=
  ∀ z : Z, margZ pXY m z ≠ 0 → margZ phatXY m z ≠ 0

/-- Definitional unfolding of `PosteriorWellDefined`. -/
lemma posteriorWellDefined_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    PosteriorWellDefined pXY phatXY m ↔ ∀ z : Z, margZ pXY m z ≠ 0 → margZ phatXY m z ≠ 0 :=
  Iff.rfl

/-- Real-valued characterization of `PosteriorWellDefined`. -/
theorem posteriorWellDefined_iff (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    PosteriorWellDefined pXY phatXY m ↔
      ∀ z : Z, 0 < (margZ pXY m z).toReal → 0 < (margZ phatXY m z).toReal :=
  forall_congr' fun z ↦ ⟨fun h hz ↦ ENNReal.toReal_pos
    (h (ENNReal.toReal_ne_zero.mp hz.ne').1) ((margZ phatXY m).apply_ne_top z),
    fun h hz ↦ (ENNReal.toReal_ne_zero.mp
      (h (ENNReal.toReal_pos hz ((margZ pXY m).apply_ne_top z))).ne').1⟩

/-- Conditional inference cost `c_z(q_X)` at a realized output `z` with `margZ pXY m z ≠ 0`. -/
def condPriorCostAt (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) (qXz : PMF X) : ℝ≥0∞ :=
  pmfCrossEntropy (condXGivenZ pXY m z hz) qXz

/-- Definitional unfolding of `condPriorCostAt`. -/
lemma condPriorCostAt_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) (qXz : PMF X) :
    condPriorCostAt pXY m z hz qXz = pmfCrossEntropy (condXGivenZ pXY m z hz) qXz := rfl

/-- Optimal conditional inference cost `H(X | Z = z)` at `z` with `margZ pXY m z ≠ 0`. -/
def optCondCostAt (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) : ℝ≥0∞ :=
  pmfShannonEntropy (condXGivenZ pXY m z hz)

/-- Definitional unfolding of `optCondCostAt`. -/
lemma optCondCostAt_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) :
    optCondCostAt pXY m z hz = pmfShannonEntropy (condXGivenZ pXY m z hz) := rfl

/-- Optimality of the true posterior at `z`: `H(X | Z = z) ≤ c_z(q_{X,z})`. -/
theorem optCondCostAt_le (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) (z : Z)
    (hz : margZ pXY m z ≠ 0) (qXz : PMF X) :
    optCondCostAt pXY m z hz ≤ condPriorCostAt pXY m z hz qXz :=
  pmfShannonEntropy_le_pmfCrossEntropy (condXGivenZ pXY m z hz) qXz

/-- Equality `c_z(q_{X,z}) = H(X | Z = z)` holds iff `q_{X,z} = p_{X|Z}(\cdot | z)`,
provided `H(X | Z = z) < ∞`. -/
theorem condCostAt_eq_opt_iff {pXY : PMF (X × Y)} {m : DiscreteChannel Y Z} {z : Z}
    (hz : margZ pXY m z ≠ 0) {qXz : PMF X} (hfin : optCondCostAt pXY m z hz ≠ ⊤) :
    condPriorCostAt pXY m z hz qXz = optCondCostAt pXY m z hz ↔
      qXz = condXGivenZ pXY m z hz := by
  rw [condPriorCostAt_def, optCondCostAt_def, pmfCrossEntropy_eq_pmfShannonEntropy_iff hfin,
    eq_comm]

/-- Finite-alphabet equality `c_z(q_{X,z}) = H(X | Z = z)` iff `q_{X,z} = p_{X|Z}(\cdot | z)`. -/
theorem condCostAt_eq_opt_iff_finite [Finite X] {pXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {z : Z} (hz : margZ pXY m z ≠ 0) (qXz : PMF X) :
    condPriorCostAt pXY m z hz qXz = optCondCostAt pXY m z hz ↔
      qXz = condXGivenZ pXY m z hz := by
  let _ : Fintype X := Fintype.ofFinite X
  refine condCostAt_eq_opt_iff hz ?_
  rw [optCondCostAt_def, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  exact ENNReal.ofReal_ne_top

/-- Extended average posterior cost `c_Z = H(X | Z)` (`ℝ≥0∞`-valued) for an omniscient
adversary. -/
def postCost (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : ℝ≥0∞ := by
  classical
  exact ∑' z : Z, if hz : margZ pXY m z = 0 then 0
    else margZ pXY m z * optCondCostAt pXY m z hz

/-- Definitional unfolding of `postCost`. -/
lemma postCost_def (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    postCost pXY m = by
      classical
      exact ∑' z : Z, if hz : margZ pXY m z = 0 then 0
        else margZ pXY m z * optCondCostAt pXY m z hz := rfl

/-- Real-valued average posterior cost `c_Z = H(X | Z)` on finite alphabets `X` and `Z`. -/
def postCostReal [Fintype X] [Fintype Z] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : ℝ := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  exact condEntropyReal (jointXZ pXY m).toMeasure

/-- Definitional unfolding of `postCostReal`. -/
lemma postCostReal_def [Fintype X] [Fintype Z] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    postCostReal pXY m = by
      let _ : MeasurableSpace X := ⊤
      let _ : MeasurableSpace Z := ⊤
      exact condEntropyReal (jointXZ pXY m).toMeasure := rfl

private lemma jointXZ_le_margZ [Finite X] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) : jointXZ pXY m (x, z) ≤ margZ pXY m z := by
  let _ : Fintype X := Fintype.ofFinite X
  rw [margZ_apply_eq_sum_jointXZ]
  exact Finset.single_le_sum (f := fun x' ↦ jointXZ pXY m (x', z))
    (fun _ _ ↦ zero_le) (Finset.mem_univ x)

private lemma jointXZ_le_margX [Finite Z] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z)
    (x : X) (z : Z) : jointXZ pXY m (x, z) ≤ margX pXY x := by
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [← map_fst_jointXZ pXY m, PMF.map_fst_apply_fintype]
  exact Finset.single_le_sum (f := fun z' ↦ jointXZ pXY m (x, z'))
    (fun _ _ ↦ zero_le) (Finset.mem_univ z)

private lemma jointXZ_eq_zero_of_margZ [Finite X] {pXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {z : Z} (hz : margZ pXY m z = 0) (x : X) :
    jointXZ pXY m (x, z) = 0 :=
  le_antisymm ((jointXZ_le_margZ pXY m x z).trans_eq hz) zero_le

private lemma jointXZ_eq_zero_of_margX [Finite Z] {pXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {x : X} (hx : margX pXY x = 0) (z : Z) :
    jointXZ pXY m (x, z) = 0 :=
  le_antisymm ((jointXZ_le_margX pXY m x z).trans_eq hx) zero_le

private lemma toMeasure_snd_jointXZ [MeasurableSpace X] [MeasurableSpace Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    (jointXZ pXY m).toMeasure.snd = (margZ pXY m).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_jointXZ]

private lemma toMeasure_fst_jointXZ [MeasurableSpace X] [MeasurableSpace Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    (jointXZ pXY m).toMeasure.fst = (margX pXY).toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_jointXZ]

private lemma condEntropyReal_jointXZ_eq [Fintype X] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    condEntropyReal (jointXZ pXY m).toMeasure =
      ∑ z : Z, ∑ x : X, (jointXZ pXY m (x, z)).toReal *
        Real.log ((margZ pXY m z).toReal / (jointXZ pXY m (x, z)).toReal) := by
  rw [condEntropyReal_def, toMeasure_snd_jointXZ]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real,
    (jointXZ pXY m).toMeasure_apply_singleton (x, z) (measurableSet_singleton _),
    (margZ pXY m).toMeasure_apply_singleton z (measurableSet_singleton _)]

/-- Explicit finite-sum conditional entropy formula for `postCostReal pXY m`. -/
theorem postCostReal_eq_sum [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    postCostReal pXY m = by
      classical
      exact ∑ z : Z, if hz : margZ pXY m z = 0 then 0
        else (margZ pXY m z).toReal * pmfShannonEntropyReal (condXGivenZ pXY m z hz) := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  rw [postCostReal_def, condEntropyReal_jointXZ_eq]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : margZ pXY m z = 0
  · rw [dite_eq_left hz]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [jointXZ_eq_zero_of_margZ hz x]
  · rw [dite_eq_right hz, pmfShannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hz_pos : 0 < (margZ pXY m z).toReal :=
      ENNReal.toReal_pos hz ((margZ pXY m).apply_ne_top z)
    have hfac : (jointXZ pXY m (x, z)).toReal =
        (margZ pXY m z).toReal * (condXGivenZ pXY m z hz x).toReal := by
      rw [← ENNReal.toReal_mul, margZ_mul_condXGivenZ]
    rw [hfac]
    by_cases hc0 : (condXGivenZ pXY m z hz x).toReal = 0
    · rw [hc0]; simp
    · rw [Real.log_div hz_pos.ne' (mul_ne_zero hz_pos.ne' hc0),
        Real.log_mul hz_pos.ne' hc0, Real.negMulLog]
      ring

/-- Nonnegativity of `postCostReal pXY m`. -/
theorem postCostReal_nonneg [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : 0 ≤ postCostReal pXY m := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  rw [postCostReal_def]
  exact condEntropyReal_nonneg _

/-- Exact `ENNReal.ofReal` correspondence `postCost pXY m = ENNReal.ofReal (postCostReal pXY m)`.
-/
theorem postCost_eq_ofReal [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : postCost pXY m = ENNReal.ofReal (postCostReal pXY m) := by
  classical
  rw [postCost_def, tsum_fintype, postCostReal_eq_sum]
  have hnn : ∀ z : Z, 0 ≤ if hz : margZ pXY m z = 0 then (0 : ℝ)
      else (margZ pXY m z).toReal * pmfShannonEntropyReal (condXGivenZ pXY m z hz) := fun z ↦ by
    split_ifs with hz
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hnn z]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : margZ pXY m z = 0
  · simp [hz]
  · rw [dite_eq_right hz, dite_eq_right hz, optCondCostAt_def,
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((margZ pXY m).apply_ne_top z)]

/-- Real-valued bridge `(postCost pXY m).toReal = postCostReal pXY m`. -/
@[simp, grind =]
theorem toReal_postCost [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : (postCost pXY m).toReal = postCostReal pXY m := by
  rw [postCost_eq_ofReal, ENNReal.toReal_ofReal (postCostReal_nonneg pXY m)]

/-- Extended average posterior cost (`ℝ≥0∞`-valued) for a limited adversary believing `phatXY`:
sums `margZ pXY m z * pmfCrossEntropy (condXGivenZ pXY m z hz) (condXGivenZ phatXY m z hzh)`
on `margZ pXY m z ≠ 0`, taking value `⊤` whenever `margZ pXY m z ≠ 0` and
`margZ phatXY m z = 0`. -/
def adPostCost (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : ℝ≥0∞ := by
  classical
  exact ∑' z : Z, if hz : margZ pXY m z = 0 then 0
    else if hzh : margZ phatXY m z = 0 then ⊤
    else margZ pXY m z * pmfCrossEntropy (condXGivenZ pXY m z hz) (condXGivenZ phatXY m z hzh)

/-- Definitional unfolding of `adPostCost`. -/
lemma adPostCost_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    adPostCost pXY phatXY m = by
      classical
      exact ∑' z : Z, if hz : margZ pXY m z = 0 then 0
        else if hzh : margZ phatXY m z = 0 then ⊤
        else margZ pXY m z *
          pmfCrossEntropy (condXGivenZ pXY m z hz) (condXGivenZ phatXY m z hzh) := rfl

/-- Real-valued posterior cost `\hat{c}_Z = \sum_{x, z} p_{X,Z}(x, z) \log(\hat{p}_Z(z) /
\hat{p}_{X,Z}(x, z))` on finite alphabets `X` and `Z`. -/
def adPostCostReal [Fintype X] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : ℝ :=
  ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
    Real.log ((margZ phatXY m z).toReal / (jointXZ phatXY m (x, z)).toReal)

/-- Definitional unfolding of `adPostCostReal`. -/
lemma adPostCostReal_def [Fintype X] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    adPostCostReal pXY phatXY m =
      ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
        Real.log ((margZ phatXY m z).toReal / (jointXZ phatXY m (x, z)).toReal) := rfl

private lemma condXGivenZ_support_subset {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} {z : Z} (hz : margZ pXY m z ≠ 0) (hzh : margZ phatXY m z ≠ 0)
    (hsupp : ∀ x : X, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0) :
    (condXGivenZ pXY m z hz).support ⊆ (condXGivenZ phatXY m z hzh).support := by
  intro x hx
  rw [PMF.mem_support_iff, condXGivenZ_apply] at hx ⊢
  have hxz : jointXZ pXY m (x, z) ≠ 0 := by
    intro h0; apply hx; simp [h0]
  exact ENNReal.div_ne_zero.2 ⟨hsupp x hxz, (margZ phatXY m).apply_ne_top z⟩

private lemma adPostCostReal_summand_nonneg [Finite X] {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z}
    (hsupp : ∀ x : X, ∀ z : Z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0)
    (x : X) (z : Z) :
    0 ≤ (jointXZ pXY m (x, z)).toReal *
      Real.log ((margZ phatXY m z).toReal / (jointXZ phatXY m (x, z)).toReal) := by
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [hxz]
  · have hxz_hat : jointXZ phatXY m (x, z) ≠ 0 := hsupp x z hxz
    have hpos : 0 < (jointXZ phatXY m (x, z)).toReal :=
      ENNReal.toReal_pos hxz_hat ((jointXZ phatXY m).apply_ne_top (x, z))
    have hratio_ge : 1 ≤ (margZ phatXY m z).toReal / (jointXZ phatXY m (x, z)).toReal := by
      rw [one_le_div hpos]
      exact ENNReal.toReal_mono ((margZ phatXY m).apply_ne_top z) (jointXZ_le_margZ phatXY m x z)
    exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hratio_ge)

/-- Under `PosteriorWellDefined` and joint `(X, Z)` support inclusion, `adPostCost pXY phatXY m`
equals `ENNReal.ofReal (adPostCostReal pXY phatXY m)`. -/
theorem adPostCost_eq_ofReal [Fintype X] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} (hwell : PosteriorWellDefined pXY phatXY m)
    (hsupp : ∀ x : X, ∀ z : Z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0) :
    adPostCost pXY phatXY m = ENNReal.ofReal (adPostCostReal pXY phatXY m) := by
  classical
  let inner : Z → ℝ := fun z ↦ ∑ x : X, (jointXZ pXY m (x, z)).toReal *
    Real.log ((margZ phatXY m z).toReal / (jointXZ phatXY m (x, z)).toReal)
  have hinner_nn : ∀ z : Z, 0 ≤ inner z := fun z ↦
    Finset.sum_nonneg fun x _ ↦ adPostCostReal_summand_nonneg hsupp x z
  have hreal_eq : adPostCostReal pXY phatXY m = ∑ z : Z, inner z := by
    rw [adPostCostReal_def, Finset.sum_comm]
  rw [adPostCost_def, tsum_fintype, hreal_eq, ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hinner_nn z]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : margZ pXY m z = 0
  · have hinner0 : inner z = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [jointXZ_eq_zero_of_margZ hz x]
    simp [hz, hinner0]
  · have hzh : margZ phatXY m z ≠ 0 := hwell z hz
    rw [dite_eq_right hz, dite_eq_right hzh,
      pmfCrossEntropy_fintype (condXGivenZ_support_subset hz hzh fun x ↦ hsupp x z),
      ← ENNReal.ofReal_toReal ((margZ pXY m).apply_ne_top z),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxz : jointXZ pXY m (x, z) = 0
    · simp [hxz]
    · have hxz_hat : jointXZ phatXY m (x, z) ≠ 0 := hsupp x z hxz
      have hz_pos : 0 < (margZ pXY m z).toReal :=
        ENNReal.toReal_pos hz ((margZ pXY m).apply_ne_top z)
      have hzh_pos : 0 < (margZ phatXY m z).toReal :=
        ENNReal.toReal_pos hzh ((margZ phatXY m).apply_ne_top z)
      have hhat_pos : 0 < (jointXZ phatXY m (x, z)).toReal :=
        ENNReal.toReal_pos hxz_hat ((jointXZ phatXY m).apply_ne_top (x, z))
      have hlog_inv :
          Real.log ((margZ phatXY m z).toReal / (jointXZ phatXY m (x, z)).toReal) =
            -Real.log ((jointXZ phatXY m (x, z)).toReal / (margZ phatXY m z).toReal) := by
        rw [← Real.log_inv, inv_div]
      rw [toReal_condXGivenZ_apply, toReal_condXGivenZ_apply, hlog_inv]
      have hz_ne : (margZ pXY m z).toReal ≠ 0 := hz_pos.ne'
      have hzh_ne : (margZ phatXY m z).toReal ≠ 0 := hzh_pos.ne'
      have hhat_ne : (jointXZ phatXY m (x, z)).toReal ≠ 0 := hhat_pos.ne'
      field_simp

/-- Real-valued bridge `(adPostCost pXY phatXY m).toReal = adPostCostReal pXY phatXY m` under
`PosteriorWellDefined` and joint `(X, Z)` support inclusion. -/
theorem toReal_adPostCost [Fintype X] [Fintype Z] {pXY phatXY : PMF (X × Y)}
    {m : DiscreteChannel Y Z} (hwell : PosteriorWellDefined pXY phatXY m)
    (hsupp : ∀ x : X, ∀ z : Z, jointXZ pXY m (x, z) ≠ 0 → jointXZ phatXY m (x, z) ≠ 0) :
    (adPostCost pXY phatXY m).toReal = adPostCostReal pXY phatXY m := by
  have hnn : 0 ≤ adPostCostReal pXY phatXY m := Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun z _ ↦ adPostCostReal_summand_nonneg hsupp x z
  rw [adPostCost_eq_ofReal hwell hsupp, ENNReal.toReal_ofReal hnn]

/-- Information leakage `L = c₀^* - c_Z = H(X) - H(X | Z)` against an omniscient adversary. -/
def infoLeakage [Fintype X] [Fintype Z] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : ℝ :=
  optPriorCostReal (margX pXY) - postCostReal pXY m

/-- Definitional unfolding of `infoLeakage`. -/
lemma infoLeakage_def [Fintype X] [Fintype Z] (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    infoLeakage pXY m = optPriorCostReal (margX pXY) - postCostReal pXY m := rfl

/-- Bridge `infoLeakage pXY m = (mutualInfo (jointXZ pXY m).toMeasure).toReal` on measurable
singleton spaces. -/
theorem infoLeakage_eq_toReal_mutualInfo [Fintype X] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    infoLeakage pXY m = (mutualInfo (jointXZ pXY m).toMeasure).toReal := by
  have hchain := shannonEntropyReal_eq_snd_add_condEntropyReal (jointXZ pXY m).toMeasure
  rw [infoLeakage_def, optPriorCostReal_def, toReal_mutualInfo_eq, hchain,
    toMeasure_fst_jointXZ, toMeasure_snd_jointXZ, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure]
  have hcond : condEntropyReal (jointXZ pXY m).toMeasure = postCostReal pXY m := by
    rw [postCostReal_def, condEntropyReal_jointXZ_eq]
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace Z := ⊤
    have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
    exact (condEntropyReal_jointXZ_eq pXY m).symm
  rw [hcond]
  ring

/-- KL-divergence representation
`infoLeakage pXY m = (klDiv (jointXZ pXY m).toMeasure (jointProdXZ pXY pXY m).toMeasure).toReal`. -/
theorem infoLeakage_eq_toReal_klDiv [Fintype X] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    infoLeakage pXY m =
      (klDiv (jointXZ pXY m).toMeasure (jointProdXZ pXY pXY m).toMeasure).toReal := by
  rw [infoLeakage_eq_toReal_mutualInfo, mutualInfo_def, toMeasure_fst_jointXZ,
    toMeasure_snd_jointXZ]
  have hprod : (margX pXY).toMeasure.prod (margZ pXY m).toMeasure =
      (jointProdXZ pXY pXY m).toMeasure := by
    refine Measure.ext fun s _ ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
    refine Finset.sum_congr rfl fun ⟨x, z⟩ _ ↦ ?_
    conv_lhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [(margX pXY).toMeasure_apply_singleton x (measurableSet_singleton _),
      (margZ pXY m).toMeasure_apply_singleton z (measurableSet_singleton _),
      (jointProdXZ pXY pXY m).toMeasure_apply_singleton (x, z) (measurableSet_singleton _),
      jointProdXZ_apply]
  rw [hprod]

/-- Explicit double-sum formula for `infoLeakage pXY m`. -/
theorem infoLeakage_eq_sum [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    infoLeakage pXY m = ∑ x : X, ∑ z : Z, (jointXZ pXY m (x, z)).toReal *
      Real.log ((jointXZ pXY m (x, z)).toReal /
        ((margX pXY x).toReal * (margZ pXY m z).toReal)) := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  rw [infoLeakage_eq_toReal_klDiv]
  have hac : (jointXZ pXY m).toMeasure ≪ (jointProdXZ pXY pXY m).toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun ⟨x, z⟩ hxz ↦ ?_
    have hprod0 : (jointProdXZ pXY pXY m).toMeasure {(x, z)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hxz)) hs
    rw [(jointProdXZ pXY pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
      jointProdXZ_apply, mul_eq_zero] at hprod0
    rw [(jointXZ pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rcases hprod0 with hx0 | hz0
    · exact jointXZ_eq_zero_of_margX hx0 z
    · exact jointXZ_eq_zero_of_margZ hz0 x
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_fintype (f := llr (jointXZ pXY m).toMeasure (jointProdXZ pXY pXY m).toMeasure)
      (μ := (jointXZ pXY m).toMeasure) Integrable.of_finite,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hxz : jointXZ pXY m (x, z) = 0
  · simp [Measure.real,
      (jointXZ pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _), hxz]
  · have hx_ne : margX pXY x ≠ 0 := fun hx0 ↦ hxz (jointXZ_eq_zero_of_margX hx0 z)
    have hz_ne : margZ pXY m z ≠ 0 := fun hz0 ↦ hxz (jointXZ_eq_zero_of_margZ hz0 x)
    have hprod_ne : (jointProdXZ pXY pXY m).toMeasure {(x, z)} ≠ 0 := by
      rw [(jointProdXZ pXY pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
        jointProdXZ_apply]
      exact mul_ne_zero hx_ne hz_ne
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ (x, z) hprod_ne (measure_ne_top _ _),
      Measure.real, Measure.real,
      (jointXZ pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (jointProdXZ pXY pXY m).toMeasure_apply_singleton _ (measurableSet_singleton _),
      toReal_jointProdXZ_apply]

/-- Nonnegativity of `infoLeakage pXY m`. -/
theorem infoLeakage_nonneg [Fintype X] [Fintype Z] (pXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : 0 ≤ infoLeakage pXY m := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  rw [infoLeakage_eq_toReal_mutualInfo]
  exact ENNReal.toReal_nonneg

/-- Extended information leakage `\hat{L} = \hat{c}_0^* - \hat{c}_Z` in `EReal` against a
limited adversary believing `phatXY`. -/
def adLeakageEReal (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) : EReal :=
  (adOptPriorCost pXY phatXY : EReal) - (adPostCost pXY phatXY m : EReal)

/-- Definitional unfolding of `adLeakageEReal`. -/
lemma adLeakageEReal_def (pXY phatXY : PMF (X × Y)) (m : DiscreteChannel Y Z) :
    adLeakageEReal pXY phatXY m =
      (adOptPriorCost pXY phatXY : EReal) - (adPostCost pXY phatXY m : EReal) := rfl

/-- Real-valued information leakage `\hat{L} = \hat{c}_0^* - \hat{c}_Z` against a limited
adversary believing `phatXY` on finite alphabets `X` and `Z`. -/
def adLeakageReal [Fintype X] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) : ℝ :=
  adOptPriorCostReal pXY phatXY - adPostCostReal pXY phatXY m

/-- Definitional unfolding of `adLeakageReal`. -/
lemma adLeakageReal_def [Fintype X] [Fintype Z] (pXY phatXY : PMF (X × Y))
    (m : DiscreteChannel Y Z) :
    adLeakageReal pXY phatXY m = adOptPriorCostReal pXY phatXY - adPostCostReal pXY phatXY m :=
  rfl

/-- Convert an information quantity in nats to bits: `v / Real.log 2`. -/
def bitsOfNats (v : ℝ) : ℝ := v / Real.log 2

/-- Definitional unfolding of `bitsOfNats`. -/
lemma bitsOfNats_def (v : ℝ) : bitsOfNats v = v / Real.log 2 := rfl

end InferenceCostsAndBaseline

/-! ### Distortion, direct-release embedding, and census erasure domain -/

section DistortionAndCensus

variable {X Y Z : Type*}

/-- Expected utility distortion `\mathbb{E}_{Y, Z}[d(y, z)]` induced by `pXY`, distortion `d`,
and privacy mapping `m`. -/
def expectedDistortion [Fintype Y] [Fintype Z] (pXY : PMF (X × Y)) (d : Y → Z → ℝ)
    (m : DiscreteChannel Y Z) : ℝ :=
  ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * (m y z).toReal * d y z

/-- Definitional unfolding of `expectedDistortion`. -/
lemma expectedDistortion_def [Fintype Y] [Fintype Z] (pXY : PMF (X × Y)) (d : Y → Z → ℝ)
    (m : DiscreteChannel Y Z) :
    expectedDistortion pXY d m = ∑ y : Y, ∑ z : Z, (margY pXY y).toReal * (m y z).toReal * d y z :=
  rfl

/-- Validity predicate for a distortion function `d : Y → Z → ℝ` relative to an embedding
`ι : Y ↪ Z`: `d` is everywhere nonnegative and vanishes on directly released symbols `ι y`. -/
def IsValidDistortion (ι : Y ↪ Z) (d : Y → Z → ℝ) : Prop :=
  (∀ y z, 0 ≤ d y z) ∧ ∀ y, d y (ι y) = 0

/-- Definitional unfolding of `IsValidDistortion`. -/
lemma isValidDistortion_def (ι : Y ↪ Z) (d : Y → Z → ℝ) :
    IsValidDistortion ι d ↔ (∀ y z, 0 ≤ d y z) ∧ ∀ y, d y (ι y) = 0 := Iff.rfl

/-- Feasibility predicate `expectedDistortion pXY d m ≤ δ` for a privacy mapping `m` under
distortion tolerance `δ`. -/
def IsFeasibleMapping [Fintype Y] [Fintype Z] (pXY : PMF (X × Y)) (d : Y → Z → ℝ) (δ : ℝ)
    (m : DiscreteChannel Y Z) : Prop :=
  expectedDistortion pXY d m ≤ δ

/-- Definitional unfolding of `IsFeasibleMapping`. -/
lemma isFeasibleMapping_def [Fintype Y] [Fintype Z] (pXY : PMF (X × Y)) (d : Y → Z → ℝ)
    (δ : ℝ) (m : DiscreteChannel Y Z) :
    IsFeasibleMapping pXY d δ m ↔ expectedDistortion pXY d m ≤ δ := Iff.rfl

/-- Direct-release deterministic privacy mapping sending every `y : Y` to `PMF.pure (ι y)`. -/
def identityChannel (ι : Y ↪ Z) : DiscreteChannel Y Z :=
  fun y ↦ PMF.pure (ι y)

/-- Definitional unfolding of `identityChannel`. -/
lemma identityChannel_def (ι : Y ↪ Z) : identityChannel ι = fun y ↦ PMF.pure (ι y) := rfl

/-- Evaluation of `identityChannel ι` at `y` equals `PMF.pure (ι y)`. -/
@[simp, grind =]
theorem identityChannel_apply (ι : Y ↪ Z) (y : Y) : identityChannel ι y = PMF.pure (ι y) := rfl

/-- Direct release `identityChannel ι` incurs zero expected distortion whenever
`IsValidDistortion ι d`. -/
@[simp, grind =]
theorem expectedDistortion_identityChannel [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    {ι : Y ↪ Z} {d : Y → Z → ℝ} (hd : IsValidDistortion ι d) :
    expectedDistortion pXY d (identityChannel ι) = 0 := by
  classical
  rw [expectedDistortion_def]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hz : z = ι y
  · subst hz; simp [hd.2 y]
  · simp [identityChannel_apply, PMF.pure_apply, hz]

/-- Direct release `identityChannel ι` is feasible for every nonnegative tolerance `0 ≤ δ`. -/
theorem identityChannel_isFeasible [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    {ι : Y ↪ Z} {d : Y → Z → ℝ} (hd : IsValidDistortion ι d) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsFeasibleMapping pXY d δ (identityChannel ι) := by
  rw [isFeasibleMapping_def, expectedDistortion_identityChannel pXY hd]
  exact hδ

/-- Linearity of `expectedDistortion` in convex mixtures of discrete channels. -/
theorem expectedDistortion_channelMix [Fintype Y] [Fintype Z] {a b : ℝ≥0} (hab : a + b = 1)
    (pXY : PMF (X × Y)) (d : Y → Z → ℝ) (m₁ m₂ : DiscreteChannel Y Z) :
    expectedDistortion pXY d (channelMix hab m₁ m₂) =
      (a : ℝ) * expectedDistortion pXY d m₁ + (b : ℝ) * expectedDistortion pXY d m₂ := by
  simp only [expectedDistortion_def, channelMix_apply, PMF.mix_apply]
  have hterm : ∀ (y : Y) (z : Z),
      ((a : ℝ≥0∞) * m₁ y z + (b : ℝ≥0∞) * m₂ y z).toReal =
        (a : ℝ) * (m₁ y z).toReal + (b : ℝ) * (m₂ y z).toReal := fun y z ↦ by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₁ y).apply_ne_top z))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((m₂ y).apply_ne_top z)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  simp_rw [hterm]
  have hsplit : ∀ y : Y, (∑ z : Z, (margY pXY y).toReal *
      ((a : ℝ) * (m₁ y z).toReal + (b : ℝ) * (m₂ y z).toReal) * d y z) =
      (a : ℝ) * (∑ z : Z, (margY pXY y).toReal * (m₁ y z).toReal * d y z) +
      (b : ℝ) * (∑ z : Z, (margY pXY y).toReal * (m₂ y z).toReal * d y z) := fun y ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Convexity of the feasible privacy-mapping set `{m | expectedDistortion pXY d m ≤ δ}`. -/
theorem isFeasibleMapping_channelMix [Fintype Y] [Fintype Z] {a b : ℝ≥0} (hab : a + b = 1)
    {pXY : PMF (X × Y)} {d : Y → Z → ℝ} {δ : ℝ} {m₁ m₂ : DiscreteChannel Y Z}
    (hm₁ : IsFeasibleMapping pXY d δ m₁) (hm₂ : IsFeasibleMapping pXY d δ m₂) :
    IsFeasibleMapping pXY d δ (channelMix hab m₁ m₂) := by
  rw [isFeasibleMapping_def] at hm₁ hm₂ ⊢
  rw [expectedDistortion_channelMix hab pXY d m₁ m₂]
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc (a : ℝ) * expectedDistortion pXY d m₁ + (b : ℝ) * expectedDistortion pXY d m₂
      ≤ (a : ℝ) * δ + (b : ℝ) * δ := by gcongr
    _ = δ := by rw [← add_mul, hab_r, one_mul]

/-- Coordinate-level erasure and mismatch cost used in `censusDistortion`. -/
def censusCoordDist {α : Type*} [DecidableEq α] (a : α) : Option α → ℝ
  | some b => if a = b then 0 else 3
  | none => 1

private lemma censusCoordDist_nonneg {α : Type*} [DecidableEq α] (a : α) :
    ∀ opt : Option α, 0 ≤ censusCoordDist a opt
  | some b => by dsimp [censusCoordDist]; split_ifs <;> norm_num
  | none => by dsimp [censusCoordDist]; norm_num

private lemma censusCoordDist_some_self {α : Type*} [DecidableEq α] (a : α) :
    censusCoordDist a (some a) = 0 := by
  simp [censusCoordDist]

/-- Erasure distortion on the census domain: counts erased coordinates (and penalizes mismatched
unerased coordinates by `3`). -/
def censusDistortion (y : CensusPublic) (z : CensusReleased) : ℝ :=
  censusCoordDist y.1 z.1.1 + censusCoordDist y.2.1 z.1.2.1 + censusCoordDist y.2.2 z.1.2.2

/-- Definitional unfolding of `censusDistortion`. -/
lemma censusDistortion_def (y : CensusPublic) (z : CensusReleased) :
    censusDistortion y z =
      censusCoordDist y.1 z.1.1 + censusCoordDist y.2.1 z.1.2.1 + censusCoordDist y.2.2 z.1.2.2 :=
  rfl

/-- `censusDistortion` is a valid distortion relative to `censusEmbed`. -/
theorem censusDistortion_isValid : IsValidDistortion censusEmbed censusDistortion := by
  refine ⟨fun y z ↦ ?_, fun y ↦ ?_⟩
  · rw [censusDistortion_def]
    exact add_nonneg (add_nonneg (censusCoordDist_nonneg _ _) (censusCoordDist_nonneg _ _))
      (censusCoordDist_nonneg _ _)
  · rw [censusDistortion_def, censusEmbed_apply]
    simp [censusCoordDist_some_self]

/-- Verification of the `7` erasure possibilities and exact erasure counts `(0, 1, 1, 1, 2, 2, 2)`
for `(young, male, college)`. -/
theorem censusDistortion_young_male_college :
    let y : CensusPublic := (.young, .male, .college)
    let z0 : CensusReleased := ⟨(some .young, some .male, some .college), by decide⟩
    let z1a : CensusReleased := ⟨(none, some .male, some .college), by decide⟩
    let z1b : CensusReleased := ⟨(some .young, none, some .college), by decide⟩
    let z1c : CensusReleased := ⟨(some .young, some .male, none), by decide⟩
    let z2a : CensusReleased := ⟨(some .young, none, none), by decide⟩
    let z2b : CensusReleased := ⟨(none, some .male, none), by decide⟩
    let z2c : CensusReleased := ⟨(none, none, some .college), by decide⟩
    censusDistortion y z0 = 0 ∧
      censusDistortion y z1a = 1 ∧
      censusDistortion y z1b = 1 ∧
      censusDistortion y z1c = 1 ∧
      censusDistortion y z2a = 2 ∧
      censusDistortion y z2b = 2 ∧
      censusDistortion y z2c = 2 := by
  norm_num [censusDistortion, censusCoordDist]

/-- Construct a finite probability mass function by normalizing integer counts `counts : α → ℕ`
with positive total count `0 < ∑ a, counts a`. -/
def pmfOfCounts {α : Type*} [Fintype α] (counts : α → ℕ) (hpos : 0 < ∑ a : α, counts a) :
    PMF α :=
  PMF.ofFintype (fun a ↦ (counts a : ℝ≥0∞) / ((∑ b : α, counts b : ℕ) : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)])

/-- Definitional unfolding of `pmfOfCounts`. -/
lemma pmfOfCounts_def {α : Type*} [Fintype α] (counts : α → ℕ) (hpos : 0 < ∑ a : α, counts a) :
    pmfOfCounts counts hpos =
      PMF.ofFintype (fun a ↦ (counts a : ℝ≥0∞) / ((∑ b : α, counts b : ℕ) : ℝ≥0∞)) (by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)]) := rfl

/-- Pointwise evaluation of `pmfOfCounts counts hpos`. -/
@[simp, grind =]
theorem pmfOfCounts_apply {α : Type*} [Fintype α] (counts : α → ℕ)
    (hpos : 0 < ∑ a : α, counts a) (a : α) :
    pmfOfCounts counts hpos a = (counts a : ℝ≥0∞) / ((∑ b : α, counts b : ℕ) : ℝ≥0∞) := rfl

/-- Real-valued pointwise evaluation of `pmfOfCounts counts hpos`. -/
theorem toReal_pmfOfCounts_apply {α : Type*} [Fintype α] (counts : α → ℕ)
    (hpos : 0 < ∑ a : α, counts a) (a : α) :
    (pmfOfCounts counts hpos a).toReal = (counts a : ℝ) / (∑ b : α, counts b : ℕ) := by
  rw [pmfOfCounts_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

end DistortionAndCensus

end

end Papers.arxiv_2106_14643
