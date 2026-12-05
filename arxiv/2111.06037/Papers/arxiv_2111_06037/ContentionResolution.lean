module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06037.Preliminaries

/-!
# Contention Resolution Schemes and Composition Lemma

This module formalizes contention resolution schemes (CRSs) for `arXiv:2111.06037v1` (Section 4.1)
under standard Lean axioms:

1. **Subset product distributions and $(\beta, \gamma)$-balanced CRSs**: independent Bernoulli
   Boolean distributions (`bernoulliBoolPMF`, `subsetBoolPMF`), subset indicator conversion
   (`boolVecToFinset`), membership probability (`crsMemProb`), conditional selection probability
   given item inclusion (`crsCondMemProb`), and monotone $(\beta, \gamma)$-balanced CRSs
   (`IsBalancedCRS`, `IsMonotoneBalancedCRS`).
2. **$\alpha$-CRSs on $[0; B]^I$ and monotonicity**: coordinate selection probability
   (`alphaCRSCoordProb`), conditional selection probability given state $s \in [B]$
   (`alphaCRSCondSelectProb`), and monotone $\alpha$-CRSs (`IsAlphaCRS`, `IsMonotoneAlphaCRS`).
3. **Composition lemma**: combining two monotone CRSs (`combineCRS₂`,
   `alphaCRSCoordProb_combineCRS₂`, `isMonotoneAlphaCRS_combineCRS₂`) via finite-product FKG
   (`prodTypeDist_sum_mul_ge_of_antitone`), and $k$-fold composition over downward-closed
   families (`exists_monotoneAlphaCRS_iInter`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_06037

/-! ### Subset product distributions and $(\beta, \gamma)$-balanced CRSs -/

section BalancedCRS

variable {I : Type*}

/-- Bernoulli `PMF Bool` assigning probability `q` to `true` and `1 - q` to `false`. -/
noncomputable def bernoulliBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Unfolding formula for `bernoulliBoolPMF`. -/
lemma bernoulliBoolPMF_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolPMF q hq0 hq1 =
      PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel,
          ENNReal.ofReal_one]) := by
  unfold bernoulliBoolPMF
  rfl

/-- Probability mass of `true` under `bernoulliBoolPMF q`. -/
@[simp, grind =]
lemma bernoulliBoolPMF_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolPMF q hq0 hq1 true = ENNReal.ofReal q := by
  rw [bernoulliBoolPMF_def, PMF.ofFintype_apply]
  rfl

/-- Probability mass of `false` under `bernoulliBoolPMF q`. -/
@[simp, grind =]
lemma bernoulliBoolPMF_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolPMF q hq0 hq1 false = ENNReal.ofReal (1 - q) := by
  rw [bernoulliBoolPMF_def, PMF.ofFintype_apply]
  rfl

/-- Subset of `I` encoded by a Boolean indicator vector `w : I → Bool`. -/
def boolVecToFinset [Fintype I] (w : I → Bool) : Finset I :=
  Finset.univ.filter (fun i ↦ w i = true)

/-- Unfolding formula for `boolVecToFinset`. -/
lemma boolVecToFinset_def [Fintype I] (w : I → Bool) :
    boolVecToFinset w = Finset.univ.filter (fun i ↦ w i = true) := by
  unfold boolVecToFinset
  rfl

/-- Membership characterization for `boolVecToFinset`. -/
@[simp, grind =]
lemma mem_boolVecToFinset [Fintype I] (w : I → Bool) (i : I) :
    i ∈ boolVecToFinset w ↔ w i = true := by
  simp [boolVecToFinset_def]

/-- `boolVecToFinset` is monotone with respect to the coordinatewise order on `I → Bool`. -/
lemma boolVecToFinset_mono [Fintype I] :
    Monotone (boolVecToFinset (I := I)) := by
  intro w₁ w₂ hw i hi
  rw [mem_boolVecToFinset] at hi ⊢
  have hle : w₁ i ≤ w₂ i := hw i
  rw [hi] at hle
  exact top_le_iff.mp hle

/-- Independent product `PMF` on `I → Bool` including each `i : I` with probability `z i`. -/
noncomputable def subsetBoolPMF [Fintype I] (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) : PMF (I → Bool) :=
  ProbabilityTheory.prodPMF fun i ↦ bernoulliBoolPMF (z i) (hz0 i) (hz1 i)

/-- Unfolding formula for `subsetBoolPMF`. -/
lemma subsetBoolPMF_def [Fintype I] (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) :
    subsetBoolPMF z hz0 hz1 =
      ProbabilityTheory.prodPMF fun i ↦ bernoulliBoolPMF (z i) (hz0 i) (hz1 i) := by
  unfold subsetBoolPMF
  rfl

/-- Pointwise evaluation of `subsetBoolPMF`. -/
@[simp, grind =]
lemma subsetBoolPMF_apply [Fintype I] (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (w : I → Bool) :
    subsetBoolPMF z hz0 hz1 w = ∏ i : I, bernoulliBoolPMF (z i) (hz0 i) (hz1 i) (w i) := by
  rw [subsetBoolPMF_def, ProbabilityTheory.prodPMF_apply]

/-- Real-valued point mass of `subsetBoolPMF z` at `w : I → Bool`. -/
lemma toReal_subsetBoolPMF_apply [Fintype I] (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (w : I → Bool) :
    (subsetBoolPMF z hz0 hz1 w).toReal = ∏ i : I, if w i then z i else 1 - z i := by
  rw [subsetBoolPMF_def, ProbabilityTheory.toReal_prodPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hw : w i
  · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (hz1 i))]
  · simp [ENNReal.toReal_ofReal (hz0 i)]

/-- Probability `Pr[i ∈ χ R]` for a randomized subset map `χ : Finset I → PMF (Finset I)`. -/
noncomputable def crsMemProb [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (R : Finset I) (i : I) : ℝ :=
  ∑ S : Finset I, if i ∈ S then (χ R S).toReal else 0

/-- Unfolding formula for `crsMemProb`. -/
lemma crsMemProb_def [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (R : Finset I) (i : I) :
    crsMemProb χ R i = ∑ S : Finset I, if i ∈ S then (χ R S).toReal else 0 := by
  unfold crsMemProb
  rfl

/-- `crsMemProb χ R i` is nonnegative. -/
lemma crsMemProb_nonneg [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (R : Finset I) (i : I) :
    0 ≤ crsMemProb χ R i := by
  rw [crsMemProb_def]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `crsMemProb χ R i` is at most `1`. -/
lemma crsMemProb_le_one [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (R : Finset I) (i : I) :
    crsMemProb χ R i ≤ 1 := by
  have hsum : (∑ S : Finset I, (χ R S).toReal) = 1 :=
    (χ R).isProbDist_toProbDist.sum_eq_one
  rw [crsMemProb_def, ← hsum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- Conditional probability `Pr_{R ~ z}[i ∈ χ R | i ∈ R]` defined via `otherTypeDist` over
complementary coordinates `j ≠ i`. -/
noncomputable def crsCondMemProb [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (i : I) : ℝ :=
  ∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
    ProbabilityTheory.otherTypeDist
      (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) i wo *
      crsMemProb χ (boolVecToFinset (ProbabilityTheory.extendProfile i true wo)) i

/-- Unfolding formula for `crsCondMemProb`. -/
lemma crsCondMemProb_def [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (i : I) :
    crsCondMemProb χ z hz0 hz1 i =
      ∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
        ProbabilityTheory.otherTypeDist
          (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) i wo *
          crsMemProb χ (boolVecToFinset (ProbabilityTheory.extendProfile i true wo)) i := by
  unfold crsCondMemProb
  rfl

/-- When `0 < z i`, `crsCondMemProb` equals `Pr[i ∈ χ R ∧ i ∈ R] / z i`. -/
lemma crsCondMemProb_eq_div [Fintype I] [DecidableEq I]
    (χ : Finset I → PMF (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) {i : I} (hzi : 0 < z i) :
    crsCondMemProb χ z hz0 hz1 i =
      (∑ w : I → Bool, (subsetBoolPMF z hz0 hz1 w).toReal *
        (if w i = true then crsMemProb χ (boolVecToFinset w) i else 0)) / z i := by
  rw [crsCondMemProb_def,
    ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := fun _ : I ↦ Bool) i,
    Fintype.sum_bool]
  have hfalse : (∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
      (subsetBoolPMF z hz0 hz1 (ProbabilityTheory.extendProfile i false wo)).toReal *
        (if ProbabilityTheory.extendProfile i false wo i = true then
          crsMemProb χ (boolVecToFinset (ProbabilityTheory.extendProfile i false wo)) i
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun wo _ ↦ ?_
    simp
  rw [hfalse, add_zero]
  have htrue : (∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
      (subsetBoolPMF z hz0 hz1 (ProbabilityTheory.extendProfile i true wo)).toReal *
        (if ProbabilityTheory.extendProfile i true wo i = true then
          crsMemProb χ (boolVecToFinset (ProbabilityTheory.extendProfile i true wo)) i
        else 0)) =
      z i * ∑ wo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Bool) i,
        ProbabilityTheory.otherTypeDist
          (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) i wo *
          crsMemProb χ (boolVecToFinset (ProbabilityTheory.extendProfile i true wo)) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wo _ ↦ ?_
    rw [subsetBoolPMF_def, ProbabilityTheory.toReal_prodPMF_apply]
    have hfac := ProbabilityTheory.prodTypeDist_extendProfile
      (fun j b ↦ (bernoulliBoolPMF (z j) (hz0 j) (hz1 j) b).toReal) i true wo
    rw [ProbabilityTheory.prodTypeDist_apply] at hfac
    rw [hfac, bernoulliBoolPMF_true, ENNReal.toReal_ofReal (hz0 i)]
    simp [mul_assoc]
  rw [htrue, mul_div_cancel_left₀ _ hzi.ne']

/-- A $(\beta, \gamma)$-balanced CRS with regards to marginal vector `z`: every output lies in
`outerFamily` and is a subset of `R`, and `Pr_{R ~ z}[i ∈ χ R | i ∈ R] ≥ γ` for all `i : I`. -/
def IsBalancedCRS [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (γ : ℝ)
    (χ : Finset I → PMF (Finset I)) : Prop :=
  (0 ≤ γ ∧ γ ≤ 1) ∧
    (∀ R : Finset I, ∀ S ∈ (χ R).support, S ⊆ R ∧ S ∈ outerFamily) ∧
    (∀ i : I, γ ≤ crsCondMemProb χ z hz0 hz1 i)

/-- Unfolding formula for `IsBalancedCRS`. -/
lemma isBalancedCRS_def [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (γ : ℝ)
    (χ : Finset I → PMF (Finset I)) :
    IsBalancedCRS outerFamily z hz0 hz1 γ χ =
      ((0 ≤ γ ∧ γ ≤ 1) ∧
        (∀ R : Finset I, ∀ S ∈ (χ R).support, S ⊆ R ∧ S ∈ outerFamily) ∧
        (∀ i : I, γ ≤ crsCondMemProb χ z hz0 hz1 i)) := by
  unfold IsBalancedCRS
  rfl

/-- Characterization of `IsBalancedCRS`. -/
@[simp, grind =]
lemma isBalancedCRS_iff [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} {z : I → ℝ}
    {hz0 : ∀ i, 0 ≤ z i} {hz1 : ∀ i, z i ≤ 1} {γ : ℝ}
    {χ : Finset I → PMF (Finset I)} :
    IsBalancedCRS outerFamily z hz0 hz1 γ χ ↔
      (0 ≤ γ ∧ γ ≤ 1) ∧
        (∀ R : Finset I, ∀ S ∈ (χ R).support, S ⊆ R ∧ S ∈ outerFamily) ∧
        (∀ i : I, γ ≤ crsCondMemProb χ z hz0 hz1 i) := by
  unfold IsBalancedCRS
  rfl

/-- Monotone $(\beta, \gamma)$-balanced CRS: a balanced CRS satisfying
`Pr[i ∈ χ R'] ≤ Pr[i ∈ χ R]` whenever `i ∈ R` and `R ⊆ R'`. -/
def IsMonotoneBalancedCRS [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (γ : ℝ)
    (χ : Finset I → PMF (Finset I)) : Prop :=
  IsBalancedCRS outerFamily z hz0 hz1 γ χ ∧
    ∀ ⦃R R' : Finset I⦄, R ⊆ R' → ∀ i ∈ R, crsMemProb χ R' i ≤ crsMemProb χ R i

/-- Unfolding formula for `IsMonotoneBalancedCRS`. -/
lemma isMonotoneBalancedCRS_def [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (z : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i ≤ 1) (γ : ℝ)
    (χ : Finset I → PMF (Finset I)) :
    IsMonotoneBalancedCRS outerFamily z hz0 hz1 γ χ =
      (IsBalancedCRS outerFamily z hz0 hz1 γ χ ∧
        ∀ ⦃R R' : Finset I⦄, R ⊆ R' → ∀ i ∈ R, crsMemProb χ R' i ≤ crsMemProb χ R i) := by
  unfold IsMonotoneBalancedCRS
  rfl

/-- Characterization of `IsMonotoneBalancedCRS`. -/
@[simp, grind =]
lemma isMonotoneBalancedCRS_iff [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} {z : I → ℝ}
    {hz0 : ∀ i, 0 ≤ z i} {hz1 : ∀ i, z i ≤ 1} {γ : ℝ}
    {χ : Finset I → PMF (Finset I)} :
    IsMonotoneBalancedCRS outerFamily z hz0 hz1 γ χ ↔
      IsBalancedCRS outerFamily z hz0 hz1 γ χ ∧
        ∀ ⦃R R' : Finset I⦄, R ⊆ R' → ∀ i ∈ R, crsMemProb χ R' i ≤ crsMemProb χ R i := by
  unfold IsMonotoneBalancedCRS
  rfl

end BalancedCRS

/-! ### $\alpha$-CRSs on $[0; B]^I$ and monotonicity -/

section AlphaCRS

variable {I : Type*} {B : ℕ}

/-- Probability `Pr[ψ v i = v i]` for a randomized scheme `ψ` on `[0; B]^I`. -/
noncomputable def alphaCRSCoordProb [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) (i : I) : ℝ :=
  ∑ z : I → Fin (B + 1), if z i = v i then (ψ v z).toReal else 0

/-- Unfolding formula for `alphaCRSCoordProb`. -/
lemma alphaCRSCoordProb_def [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) (i : I) :
    alphaCRSCoordProb ψ v i =
      ∑ z : I → Fin (B + 1), if z i = v i then (ψ v z).toReal else 0 := by
  unfold alphaCRSCoordProb
  rfl

/-- `alphaCRSCoordProb ψ v i` is nonnegative. -/
lemma alphaCRSCoordProb_nonneg [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) (i : I) :
    0 ≤ alphaCRSCoordProb ψ v i := by
  rw [alphaCRSCoordProb_def]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `alphaCRSCoordProb ψ v i` is at most `1`. -/
lemma alphaCRSCoordProb_le_one [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) (i : I) :
    alphaCRSCoordProb ψ v i ≤ 1 := by
  have hsum : (∑ z : I → Fin (B + 1), (ψ v z).toReal) = 1 :=
    (ψ v).isProbDist_toProbDist.sum_eq_one
  rw [alphaCRSCoordProb_def, ← hsum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- When `v i = 0` and `ψ v` has coordinate support in `{0, v i}`,
`alphaCRSCoordProb ψ v i = 1`. -/
lemma alphaCRSCoordProb_zero_eq_one [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) (i : I)
    (hsupp : ∀ z ∈ (ψ v).support, z i = 0 ∨ z i = v i)
    (hvi : v i = 0) :
    alphaCRSCoordProb ψ v i = 1 := by
  have hsum : (∑ z : I → Fin (B + 1), (ψ v z).toReal) = 1 :=
    (ψ v).isProbDist_toProbDist.sum_eq_one
  rw [alphaCRSCoordProb_def, ← hsum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ (ψ v).support
  · have hzi : z i = v i := by
      rcases hsupp z hz with h0 | hv
      · exact h0.trans hvi.symm
      · exact hv
    simp [hzi]
  · rw [PMF.mem_support_iff, not_not] at hz
    simp [hz]

/-- Conditional selection probability `Pr_{v ~ q}[ψ v i = s | v i = s]` defined via
`otherTypeDist` over complementary coordinates `j ≠ i`. -/
noncomputable def alphaCRSCondSelectProb [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (q : I → PMF (Fin (B + 1))) (i : I) (s : Fin (B + 1)) : ℝ :=
  ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
    ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
      alphaCRSCoordProb ψ (ProbabilityTheory.extendProfile i s vo) i

/-- Unfolding formula for `alphaCRSCondSelectProb`. -/
lemma alphaCRSCondSelectProb_def [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (q : I → PMF (Fin (B + 1))) (i : I) (s : Fin (B + 1)) :
    alphaCRSCondSelectProb ψ q i s =
      ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
          alphaCRSCoordProb ψ (ProbabilityTheory.extendProfile i s vo) i := by
  unfold alphaCRSCondSelectProb
  rfl

/-- When `0 < (q i s).toReal`, `alphaCRSCondSelectProb` equals
`Pr[ψ v i = s ∧ v i = s] / q i s`. -/
lemma alphaCRSCondSelectProb_eq_div [Fintype I] [DecidableEq I]
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (q : I → PMF (Fin (B + 1))) {i : I} {s : Fin (B + 1)}
    (hqis : 0 < (q i s).toReal) :
    alphaCRSCondSelectProb ψ q i s =
      (∑ v : I → Fin (B + 1), (ProbabilityTheory.prodPMF q v).toReal *
        (if v i = s then alphaCRSCoordProb ψ v i else 0)) / (q i s).toReal := by
  rw [alphaCRSCondSelectProb_def,
    ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes (Θ := fun _ : I ↦ Fin (B + 1)) i,
    Finset.sum_eq_single s]
  · have hmul : (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        (ProbabilityTheory.prodPMF q (ProbabilityTheory.extendProfile i s vo)).toReal *
          (if ProbabilityTheory.extendProfile i s vo i = s then
            alphaCRSCoordProb ψ (ProbabilityTheory.extendProfile i s vo) i
          else 0)) =
        (q i s).toReal * ∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo *
            alphaCRSCoordProb ψ (ProbabilityTheory.extendProfile i s vo) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun vo _ ↦ ?_
      rw [ProbabilityTheory.toReal_prodPMF_apply]
      have hfac := ProbabilityTheory.prodTypeDist_extendProfile
        (fun j x ↦ (q j x).toReal) i s vo
      rw [ProbabilityTheory.prodTypeDist_apply] at hfac
      rw [hfac]
      simp [mul_assoc]
    rw [hmul, mul_div_cancel_left₀ _ hqis.ne']
  · intro s' _ hs'
    exact Finset.sum_eq_zero fun vo _ ↦ by simp [hs']
  · simp

/-- An $\alpha$-CRS on `F ⊆ [0; B]^I` with regards to product prior `q`. -/
def IsAlphaCRS [Fintype I] [DecidableEq I]
    (F : Set (I → Fin (B + 1))) (q : I → PMF (Fin (B + 1))) (α : ℝ)
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))) : Prop :=
  (0 ≤ α ∧ α ≤ 1) ∧
    (∀ v : I → Fin (B + 1), ∀ z ∈ (ψ v).support, z ∈ F) ∧
    (∀ v : I → Fin (B + 1), ∀ z ∈ (ψ v).support, ∀ i : I, z i = 0 ∨ z i = v i) ∧
    (∀ i : I, ∀ s : Fin (B + 1), s ≠ 0 → α ≤ alphaCRSCondSelectProb ψ q i s)

/-- Unfolding formula for `IsAlphaCRS`. -/
lemma isAlphaCRS_def [Fintype I] [DecidableEq I]
    (F : Set (I → Fin (B + 1))) (q : I → PMF (Fin (B + 1))) (α : ℝ)
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))) :
    IsAlphaCRS F q α ψ =
      ((0 ≤ α ∧ α ≤ 1) ∧
        (∀ v : I → Fin (B + 1), ∀ z ∈ (ψ v).support, z ∈ F) ∧
        (∀ v : I → Fin (B + 1), ∀ z ∈ (ψ v).support, ∀ i : I, z i = 0 ∨ z i = v i) ∧
        (∀ i : I, ∀ s : Fin (B + 1), s ≠ 0 → α ≤ alphaCRSCondSelectProb ψ q i s)) := by
  unfold IsAlphaCRS
  rfl

/-- Characterization of `IsAlphaCRS`. -/
@[simp, grind =]
lemma isAlphaCRS_iff [Fintype I] [DecidableEq I]
    {F : Set (I → Fin (B + 1))} {q : I → PMF (Fin (B + 1))} {α : ℝ}
    {ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))} :
    IsAlphaCRS F q α ψ ↔
      (0 ≤ α ∧ α ≤ 1) ∧
        (∀ v : I → Fin (B + 1), ∀ z ∈ (ψ v).support, z ∈ F) ∧
        (∀ v : I → Fin (B + 1), ∀ z ∈ (ψ v).support, ∀ i : I, z i = 0 ∨ z i = v i) ∧
        (∀ i : I, ∀ s : Fin (B + 1), s ≠ 0 → α ≤ alphaCRSCondSelectProb ψ q i s) := by
  unfold IsAlphaCRS
  rfl

/-- Monotone $\alpha$-CRS: an $\alpha$-CRS satisfying `Pr[ψ v i = v i] ≤ Pr[ψ u i = u i]`
whenever `u ≤ v` and `u i = v i`. -/
def IsMonotoneAlphaCRS [Fintype I] [DecidableEq I]
    (F : Set (I → Fin (B + 1))) (q : I → PMF (Fin (B + 1))) (α : ℝ)
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))) : Prop :=
  IsAlphaCRS F q α ψ ∧
    ∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ i : I, u i = v i →
      alphaCRSCoordProb ψ v i ≤ alphaCRSCoordProb ψ u i

/-- Unfolding formula for `IsMonotoneAlphaCRS`. -/
lemma isMonotoneAlphaCRS_def [Fintype I] [DecidableEq I]
    (F : Set (I → Fin (B + 1))) (q : I → PMF (Fin (B + 1))) (α : ℝ)
    (ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))) :
    IsMonotoneAlphaCRS F q α ψ =
      (IsAlphaCRS F q α ψ ∧
        ∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ i : I, u i = v i →
          alphaCRSCoordProb ψ v i ≤ alphaCRSCoordProb ψ u i) := by
  unfold IsMonotoneAlphaCRS
  rfl

/-- Characterization of `IsMonotoneAlphaCRS`. -/
@[simp, grind =]
lemma isMonotoneAlphaCRS_iff [Fintype I] [DecidableEq I]
    {F : Set (I → Fin (B + 1))} {q : I → PMF (Fin (B + 1))} {α : ℝ}
    {ψ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))} :
    IsMonotoneAlphaCRS F q α ψ ↔
      IsAlphaCRS F q α ψ ∧
        ∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ i : I, u i = v i →
          alphaCRSCoordProb ψ v i ≤ alphaCRSCoordProb ψ u i := by
  unfold IsMonotoneAlphaCRS
  rfl

end AlphaCRS

/-! ### Composition lemma -/

section Composition

variable {I : Type*} {B : ℕ}

/-- Pointwise coordinatewise intersection of two CRSs `ψ₁` and `ψ₂` on `[0; B]^I`: sample
`z₁ ~ ψ₁ v` and `z₂ ~ ψ₂ v` independently and retain coordinate `i` iff
`z₁ i = v i ∧ z₂ i = v i`. -/
noncomputable def combineCRS₂
    (ψ₁ ψ₂ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) : PMF (I → Fin (B + 1)) :=
  (ψ₁ v).bind fun z₁ ↦ (ψ₂ v).bind fun z₂ ↦
    PMF.pure fun i ↦ if z₁ i = v i ∧ z₂ i = v i then v i else 0

/-- Unfolding formula for `combineCRS₂`. -/
lemma combineCRS₂_def
    (ψ₁ ψ₂ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) :
    combineCRS₂ ψ₁ ψ₂ v =
      (ψ₁ v).bind fun z₁ ↦ (ψ₂ v).bind fun z₂ ↦
        PMF.pure fun i ↦ if z₁ i = v i ∧ z₂ i = v i then v i else 0 := by
  unfold combineCRS₂
  rfl

/-- Support characterization of `combineCRS₂ ψ₁ ψ₂ v`. -/
lemma mem_support_combineCRS₂_iff
    (ψ₁ ψ₂ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v z : I → Fin (B + 1)) :
    z ∈ (combineCRS₂ ψ₁ ψ₂ v).support ↔
      ∃ z₁ ∈ (ψ₁ v).support, ∃ z₂ ∈ (ψ₂ v).support,
        z = fun i ↦ if z₁ i = v i ∧ z₂ i = v i then v i else 0 := by
  rw [combineCRS₂_def]
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]

/-- Coordinate retention probability of `combineCRS₂ ψ₁ ψ₂` factors as the product of the
individual coordinate retention probabilities when `ψ₁` and `ψ₂` have coordinate support in
`{0, v i}`. -/
lemma alphaCRSCoordProb_combineCRS₂ [Fintype I] [DecidableEq I]
    (ψ₁ ψ₂ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1)))
    (v : I → Fin (B + 1)) (i : I)
    (h₁ : ∀ z₁ ∈ (ψ₁ v).support, z₁ i = 0 ∨ z₁ i = v i)
    (h₂ : ∀ z₂ ∈ (ψ₂ v).support, z₂ i = 0 ∨ z₂ i = v i) :
    alphaCRSCoordProb (combineCRS₂ ψ₁ ψ₂) v i =
      alphaCRSCoordProb ψ₁ v i * alphaCRSCoordProb ψ₂ v i := by
  classical
  let g : (I → Fin (B + 1)) → (I → Fin (B + 1)) → (I → Fin (B + 1)) :=
    fun z₁ z₂ j ↦ if z₁ j = v j ∧ z₂ j = v j then v j else 0
  have hcombine : ∀ z : I → Fin (B + 1), (combineCRS₂ ψ₁ ψ₂ v z).toReal =
      ∑ z₁ : I → Fin (B + 1), ∑ z₂ : I → Fin (B + 1),
        (ψ₁ v z₁).toReal * (ψ₂ v z₂).toReal * (if z = g z₁ z₂ then (1 : ℝ) else 0) := by
    intro z
    rw [combineCRS₂_def, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun z₁ _ ↦
        ENNReal.mul_ne_top ((ψ₁ v).apply_ne_top z₁) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_mul,
      ENNReal.toReal_sum fun z₂ _ ↦
        ENNReal.mul_ne_top ((ψ₂ v).apply_ne_top z₂) (PMF.apply_ne_top _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_assoc]
    congr 2
    rw [PMF.pure_apply]
    split_ifs <;> simp
  rw [alphaCRSCoordProb_def]
  simp_rw [hcombine]
  have hswap : (∑ z : I → Fin (B + 1),
      if z i = v i then
        ∑ z₁ : I → Fin (B + 1), ∑ z₂ : I → Fin (B + 1),
          (ψ₁ v z₁).toReal * (ψ₂ v z₂).toReal * (if z = g z₁ z₂ then (1 : ℝ) else 0)
      else 0) =
      ∑ z₁ : I → Fin (B + 1), ∑ z₂ : I → Fin (B + 1),
        (if z₁ i = v i then (ψ₁ v z₁).toReal else 0) *
          (if z₂ i = v i then (ψ₂ v z₂).toReal else 0) := by
    have hpush : ∀ z : I → Fin (B + 1),
        (if z i = v i then
          ∑ z₁ : I → Fin (B + 1), ∑ z₂ : I → Fin (B + 1),
            (ψ₁ v z₁).toReal * (ψ₂ v z₂).toReal * (if z = g z₁ z₂ then (1 : ℝ) else 0)
        else 0) =
        ∑ z₁ : I → Fin (B + 1), ∑ z₂ : I → Fin (B + 1),
          if z i = v i then
            (ψ₁ v z₁).toReal * (ψ₂ v z₂).toReal * (if z = g z₁ z₂ then (1 : ℝ) else 0)
          else 0 := by
      intro z
      split_ifs
      · rfl
      · simp
    simp_rw [hpush]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
    rw [Finset.sum_eq_single (g z₁ z₂)]
    · simp only [↓reduceIte, mul_one]
      by_cases hz₁ : z₁ ∈ (ψ₁ v).support
      · by_cases hz₂ : z₂ ∈ (ψ₂ v).support
        · have hiff : g z₁ z₂ i = v i ↔ z₁ i = v i ∧ z₂ i = v i := by
            refine ⟨fun hg ↦ ?_, fun h ↦ by simp [g, h]⟩
            by_cases h : z₁ i = v i ∧ z₂ i = v i
            · exact h
            · have hv0 : v i = 0 := by simpa [g, h] using hg.symm
              rcases h₁ z₁ hz₁ with h10 | h1v <;> rcases h₂ z₂ hz₂ with h20 | h2v
              · exact ⟨h10.trans hv0.symm, h20.trans hv0.symm⟩
              · exact ⟨h10.trans hv0.symm, h2v⟩
              · exact ⟨h1v, h20.trans hv0.symm⟩
              · exact ⟨h1v, h2v⟩
          by_cases h1 : z₁ i = v i <;> by_cases h2 : z₂ i = v i
          · have hg : g z₁ z₂ i = v i := hiff.mpr ⟨h1, h2⟩
            simp [h1, h2, hg]
          · have hg : g z₁ z₂ i ≠ v i := fun hg ↦ h2 (hiff.mp hg).2
            simp [h1, h2, hg]
          · have hg : g z₁ z₂ i ≠ v i := fun hg ↦ h1 (hiff.mp hg).1
            simp [h1, h2, hg]
          · have hg : g z₁ z₂ i ≠ v i := fun hg ↦ h1 (hiff.mp hg).1
            simp [h1, h2, hg]
        · rw [PMF.mem_support_iff, not_not] at hz₂
          simp [hz₂]
      · rw [PMF.mem_support_iff, not_not] at hz₁
        simp [hz₁]
    · intro z _ hz
      simp [hz]
    · simp
  rw [hswap, alphaCRSCoordProb_def, alphaCRSCoordProb_def, Finset.sum_mul_sum]

/-- Binary composition of monotone $\alpha$-CRSs: if `ψ₁` is a monotone `α₁`-CRS on
downward-closed `F₁` and `ψ₂` is a monotone `α₂`-CRS on downward-closed `F₂` with regards to `q`,
then `combineCRS₂ ψ₁ ψ₂` is a monotone `(α₁ * α₂)`-CRS on `F₁ ∩ F₂` with regards to `q`. -/
theorem isMonotoneAlphaCRS_combineCRS₂ [Fintype I] [DecidableEq I]
    {F₁ F₂ : Set (I → Fin (B + 1))} (hF₁ : IsLowerSet F₁) (hF₂ : IsLowerSet F₂)
    {q : I → PMF (Fin (B + 1))} {α₁ α₂ : ℝ}
    {ψ₁ ψ₂ : (I → Fin (B + 1)) → PMF (I → Fin (B + 1))}
    (hψ₁ : IsMonotoneAlphaCRS F₁ q α₁ ψ₁)
    (hψ₂ : IsMonotoneAlphaCRS F₂ q α₂ ψ₂) :
    IsMonotoneAlphaCRS (F₁ ∩ F₂) q (α₁ * α₂) (combineCRS₂ ψ₁ ψ₂) := by
  rw [isMonotoneAlphaCRS_iff] at hψ₁ hψ₂ ⊢
  rcases hψ₁ with ⟨hA₁, hM₁⟩
  rcases hψ₂ with ⟨hA₂, hM₂⟩
  rw [isAlphaCRS_iff] at hA₁ hA₂
  rcases hA₁ with ⟨⟨hα₁0, hα₁1⟩, hmem₁, hcoord₁, hsel₁⟩
  rcases hA₂ with ⟨⟨hα₂0, hα₂1⟩, hmem₂, hcoord₂, hsel₂⟩
  refine ⟨?_, ?_⟩
  · rw [isAlphaCRS_iff]
    have hmul1 : α₁ * α₂ ≤ 1 := (mul_le_of_le_one_left hα₂0 hα₁1).trans hα₂1
    refine ⟨⟨mul_nonneg hα₁0 hα₂0, hmul1⟩, ?_, ?_, ?_⟩
    · intro v z hz
      rw [mem_support_combineCRS₂_iff] at hz
      rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      have hle₁ : (fun i ↦ if z₁ i = v i ∧ z₂ i = v i then v i else 0) ≤ z₁ := by
        intro i
        dsimp only
        split_ifs with h
        · exact le_of_eq h.1.symm
        · exact Fin.zero_le _
      have hle₂ : (fun i ↦ if z₁ i = v i ∧ z₂ i = v i then v i else 0) ≤ z₂ := by
        intro i
        dsimp only
        split_ifs with h
        · exact le_of_eq h.2.symm
        · exact Fin.zero_le _
      exact ⟨hF₁ hle₁ (hmem₁ v z₁ hz₁), hF₂ hle₂ (hmem₂ v z₂ hz₂)⟩
    · intro v z hz i
      rw [mem_support_combineCRS₂_iff] at hz
      rcases hz with ⟨z₁, _, z₂, _, rfl⟩
      dsimp only
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro i s hs
      have h1 : α₁ ≤ alphaCRSCondSelectProb ψ₁ q i s := hsel₁ i s hs
      have h2 : α₂ ≤ alphaCRSCondSelectProb ψ₂ q i s := hsel₂ i s hs
      have hmul : α₁ * α₂ ≤
          alphaCRSCondSelectProb ψ₁ q i s * alphaCRSCondSelectProb ψ₂ q i s :=
        mul_le_mul h1 h2 hα₂0 (hα₁0.trans h1)
      refine hmul.trans ?_
      rw [alphaCRSCondSelectProb_def, alphaCRSCondSelectProb_def, alphaCRSCondSelectProb_def]
      let P : ∀ j : {j : I // j ≠ i}, Fin (B + 1) → ℝ := fun j x ↦ (q j.1 x).toReal
      have hP : ∀ j : {j : I // j ≠ i}, ProbabilityTheory.IsProbDist (P j) :=
        fun j ↦ (q j.1).isProbDist_toProbDist
      let f₁ : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i → ℝ :=
        fun vo ↦ alphaCRSCoordProb ψ₁ (ProbabilityTheory.extendProfile i s vo) i
      let f₂ : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i → ℝ :=
        fun vo ↦ alphaCRSCoordProb ψ₂ (ProbabilityTheory.extendProfile i s vo) i
      have hext_mono : Monotone
          (fun vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i ↦
            ProbabilityTheory.extendProfile i s vo) := by
        intro vo₁ vo₂ hvo j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj, hvo ⟨j, hj⟩]
      have hf₁_anti : Antitone f₁ := fun vo₁ vo₂ hvo ↦
        hM₁ (hext_mono hvo) i (by simp)
      have hf₂_anti : Antitone f₂ := fun vo₁ vo₂ hvo ↦
        hM₂ (hext_mono hvo) i (by simp)
      have hfkg := prodTypeDist_sum_mul_ge_of_antitone hP hf₁_anti hf₂_anti
      have hother : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
          ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo =
            ProbabilityTheory.prodTypeDist P vo :=
        fun vo ↦ rfl
      simp_rw [hother]
      refine hfkg.trans (Finset.sum_le_sum fun vo _ ↦ ?_)
      have hprod : f₁ vo * f₂ vo =
          alphaCRSCoordProb (combineCRS₂ ψ₁ ψ₂) (ProbabilityTheory.extendProfile i s vo) i :=
        (alphaCRSCoordProb_combineCRS₂ ψ₁ ψ₂ (ProbabilityTheory.extendProfile i s vo) i
          (fun z₁ hz₁ ↦ hcoord₁ _ z₁ hz₁ i) (fun z₂ hz₂ ↦ hcoord₂ _ z₂ hz₂ i)).symm
      rw [hprod]
  · intro u v huv i hi
    rw [alphaCRSCoordProb_combineCRS₂ ψ₁ ψ₂ v i
        (fun z₁ hz₁ ↦ hcoord₁ v z₁ hz₁ i) (fun z₂ hz₂ ↦ hcoord₂ v z₂ hz₂ i),
      alphaCRSCoordProb_combineCRS₂ ψ₁ ψ₂ u i
        (fun z₁ hz₁ ↦ hcoord₁ u z₁ hz₁ i) (fun z₂ hz₂ ↦ hcoord₂ u z₂ hz₂ i)]
    exact mul_le_mul (hM₁ huv i hi) (hM₂ huv i hi)
      (alphaCRSCoordProb_nonneg ψ₂ v i) (alphaCRSCoordProb_nonneg ψ₁ u i)

private lemma isMonotoneAlphaCRS_pure_univ [Fintype I] [DecidableEq I]
    (q : I → PMF (Fin (B + 1))) :
    IsMonotoneAlphaCRS Set.univ q 1 (fun v ↦ PMF.pure v) := by
  rw [isMonotoneAlphaCRS_iff, isAlphaCRS_iff]
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩, ?_⟩
  · intro v z hz i
    rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    exact Or.inr (congr_fun hz i)
  · intro i s _
    rw [alphaCRSCondSelectProb_def]
    have hcoord : ∀ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        alphaCRSCoordProb (fun v ↦ PMF.pure v)
          (ProbabilityTheory.extendProfile i s vo) i = 1 := by
      intro vo
      rw [alphaCRSCoordProb_def, Finset.sum_eq_single (ProbabilityTheory.extendProfile i s vo)]
      · simp
      · intro z _ hz
        simp [PMF.pure_apply, hz]
      · simp
    simp_rw [hcoord, mul_one]
    have hsum : (∑ vo : ProbabilityTheory.OtherTypes (fun _ : I ↦ Fin (B + 1)) i,
        ProbabilityTheory.otherTypeDist (fun j x ↦ (q j x).toReal) i vo) = 1 := by
      simpa [PMF.toProbDist_apply] using
        ProbabilityTheory.sum_otherTypeDist (fun j ↦ (q j).isProbDist_toProbDist) i
    rw [hsum]
  · intro u v _ i _
    have hpure : ∀ w : I → Fin (B + 1),
        alphaCRSCoordProb (fun x ↦ PMF.pure x) w i = 1 := by
      intro w
      rw [alphaCRSCoordProb_def, Finset.sum_eq_single w]
      · simp
      · intro z _ hz
        simp [PMF.pure_apply, hz]
      · simp
    rw [hpure v, hpure u]

/-- **Composition Lemma**: if $\mathcal{F} = \bigcap_{t=1}^k \mathcal{F}^t$
is the intersection of $k$ downward-closed subsets of $[0; B]^I$ and each $\mathcal{F}^t$ admits a
monotone $\alpha_t$-CRS with regards to $q$, then $\mathcal{F}$ admits a monotone
$(\prod_{t=1}^k \alpha_t)$-CRS with regards to $q$. -/
theorem exists_monotoneAlphaCRS_iInter [Fintype I] [DecidableEq I] :
    ∀ {k : ℕ} (F : Fin k → Set (I → Fin (B + 1))), (∀ t, IsLowerSet (F t)) →
      ∀ (q : I → PMF (Fin (B + 1))) (α : Fin k → ℝ),
        (∀ t, ∃ ψ, IsMonotoneAlphaCRS (F t) q (α t) ψ) →
        ∃ ψ, IsMonotoneAlphaCRS (⋂ t, F t) q (∏ t, α t) ψ
  | 0, F, _, q, α, _ =>
    ⟨fun v ↦ PMF.pure v, by simpa using isMonotoneAlphaCRS_pure_univ q⟩
  | k + 1, F, hF, q, α, hψ => by
    obtain ⟨ψ₀, hψ₀⟩ := hψ 0
    obtain ⟨ψ_rest, hψ_rest⟩ := exists_monotoneAlphaCRS_iInter
      (fun t : Fin k ↦ F t.succ) (fun t ↦ hF t.succ) q (fun t : Fin k ↦ α t.succ)
      (fun t ↦ hψ t.succ)
    have hF_rest : IsLowerSet (⋂ t : Fin k, F t.succ) := by
      intro u v huv hv
      rw [Set.mem_iInter] at hv ⊢
      exact fun t ↦ hF t.succ huv (hv t)
    have hcomb := isMonotoneAlphaCRS_combineCRS₂ (hF 0) hF_rest hψ₀ hψ_rest
    have hinter : F 0 ∩ (⋂ t : Fin k, F t.succ) = ⋂ t : Fin (k + 1), F t := by
      ext x
      simp [Fin.forall_fin_succ]
    have hprod : α 0 * (∏ t : Fin k, α t.succ) = ∏ t : Fin (k + 1), α t :=
      (Fin.prod_univ_succ α).symm
    rw [hinter, hprod] at hcomb
    exact ⟨combineCRS₂ ψ₀ ψ_rest, hcomb⟩

end Composition

end Papers.arxiv_2111_06037
