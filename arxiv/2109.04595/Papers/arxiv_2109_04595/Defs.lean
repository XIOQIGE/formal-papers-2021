module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for C-MinHash (arXiv:2109.04595)

This module defines the binary-vector Jaccard similarity, the discrete uniform probability
measures on permutation spaces, the circulant shift operation, Algorithms 1–3 (classical MinHash,
two-permutation C-MinHash-$(\sigma,\pi)$, and one-permutation C-MinHash-$(\pi,\pi)$), and the
location vector of Definition 3.1 (``) from Xiaoyun Li and Ping Li,
*C-MinHash: Practically Reducing Two Permutations to Just One* (`arXiv:2109.04595`).

## Main definitions

* `Papers.arxiv_2109_04595.support`, `commonCard`, `unionCard`, `jaccardVec`:
  support, intersection size `a`, union size `f`, and Jaccard similarity `J = a / f`
  (Eq. `\ref{def:a,f}`), bridged directly to `Cslib.Probability.jaccard`.
* `Papers.arxiv_2109_04595.discreteUniform`, `minHashMeasure`, `twoPermMeasure`,
  `onePermMeasure`: canonical discrete uniform probability measures built from
  `PMF.uniformOfFintype` and `Cslib.Probability.PMF.iid`.
* `Papers.arxiv_2109_04595.circShift`, `shiftPerm`: circulant right-shift permutation and
  shifted permutation $\pi_{\rightarrow k}$.
* `Papers.arxiv_2109_04595.minHashVal`, `minHashEstimator`: Algorithm 1 (``)
  and Eq. (`\ref{MH-estimator}`), reusing `Cslib.Probability.minHash`.
* `Papers.arxiv_2109_04595.cMinHashTwoPermVal`, `cMinHashTwoPermEstimator`:
  Algorithm 2 (``) and Eq. (`\ref{est:2-perm}`).
* `Papers.arxiv_2109_04595.cMinHashOnePermVal`, `cMinHashOnePermEstimator`:
  Algorithm 3 (``) and Eq. (`\ref{est:1-perm}`).
* `Papers.arxiv_2109_04595.LocType`, `locVec`, `locSet`: Definition 3.1 (``).
-/

public section

namespace Papers.arxiv_2109_04595

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

section BinaryVectors

variable {D : ℕ}

/-- The set of coordinates where a binary vector `v : Fin D → Bool` equals `1` (`true`). -/
def support (v : Fin D → Bool) : Finset (Fin D) :=
  Finset.univ.filter fun i ↦ v i = true

/-- Explicit filter characterization of `support v`. -/
theorem support_eq_filter (v : Fin D → Bool) :
    support v = Finset.univ.filter fun i ↦ v i = true := by
  rfl

/-- Membership in `support v` holds iff `v i = true`. -/
@[simp]
theorem mem_support {v : Fin D → Bool} {i : Fin D} : i ∈ support v ↔ v i = true := by
  simp [support]

/-- The number `a = ∑ i, 1{v_i = w_i = 1}` of shared ones of two binary vectors
(Eq. `\ref{def:a,f}`). -/
def commonCard (v w : Fin D → Bool) : ℕ :=
  (support v ∩ support w).card

/-- Characterization of `commonCard` as the intersection cardinality. -/
theorem commonCard_eq (v w : Fin D → Bool) :
    commonCard v w = (support v ∩ support w).card := by
  rfl

/-- The number `f = ∑ i, 1{v_i = 1 ∨ w_i = 1}` of coordinates where at least one binary vector
is one (Eq. `\ref{def:a,f}`). -/
def unionCard (v w : Fin D → Bool) : ℕ :=
  (support v ∪ support w).card

/-- Characterization of `unionCard` as the union cardinality. -/
theorem unionCard_eq (v w : Fin D → Bool) :
    unionCard v w = (support v ∪ support w).card := by
  rfl

/-- The intersection count `a` is at most the union count `f`. -/
theorem commonCard_le_unionCard (v w : Fin D → Bool) : commonCard v w ≤ unionCard v w :=
  Finset.card_le_card Finset.inter_subset_union

/-- The union count `f` is at most the ambient dimension `D`. -/
theorem unionCard_le_dim (v w : Fin D → Bool) : unionCard v w ≤ D := by
  simpa [unionCard] using Finset.card_le_univ (support v ∪ support w)

/-- The real-valued Jaccard similarity `J(v, w)` of two binary vectors, defined via
`Cslib.Probability.jaccard` (Eq. `\ref{def:a,f}`). -/
def jaccardVec (v w : Fin D → Bool) : ℝ :=
  (Cslib.Probability.jaccard (support v) (support w) : ℝ)

/-- Express `jaccardVec` as the real cast of `Cslib.Probability.jaccard`. -/
theorem jaccardVec_eq_ratCast (v w : Fin D → Bool) :
    jaccardVec v w = (Cslib.Probability.jaccard (support v) (support w) : ℝ) := by
  rfl

/-- Whenever `f > 0`, the Jaccard similarity equals `a / f` (Eq. `\ref{def:a,f}`). -/
theorem jaccardVec_eq_div {v w : Fin D → Bool} (hf : 0 < unionCard v w) :
    jaccardVec v w = (commonCard v w : ℝ) / (unionCard v w : ℝ) := by
  have hne : (support v ∪ support w).Nonempty := Finset.card_pos.mp hf
  rw [jaccardVec, Cslib.Probability.jaccard_eq_div hne]
  simp [commonCard, unionCard]

/-- The Jaccard similarity is nonnegative. -/
theorem jaccardVec_nonneg (v w : Fin D → Bool) : 0 ≤ jaccardVec v w := by
  rw [jaccardVec]
  exact_mod_cast Cslib.Probability.jaccard_nonneg (support v) (support w)

/-- The Jaccard similarity is at most `1`. -/
theorem jaccardVec_le_one (v w : Fin D → Bool) : jaccardVec v w ≤ 1 := by
  rw [jaccardVec]
  exact_mod_cast Cslib.Probability.jaccard_le_one (support v) (support w)

/-- Strict membership `J(v, w) ∈ (0, 1)` implies `0 < a < f`. -/
theorem commonCard_pos_and_lt_of_jaccardVec_mem_Ioo {v w : Fin D → Bool}
    (h0 : 0 < jaccardVec v w) (h1 : jaccardVec v w < 1) :
    0 < commonCard v w ∧ commonCard v w < unionCard v w := by
  have hf : 0 < unionCard v w := by
    by_contra h
    have h0' : support v ∪ support w = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (not_lt.mp h))
    have hvw := Finset.union_eq_empty.mp h0'
    have hj : jaccardVec v w = 1 := by
      simp [jaccardVec, hvw.1, hvw.2]
    linarith
  rw [jaccardVec_eq_div hf] at h0 h1
  have hfR : (0 : ℝ) < (unionCard v w : ℝ) := Nat.cast_pos.mpr hf
  have ha_pos : (0 : ℝ) < (commonCard v w : ℝ) := by
    have := (div_pos_iff_of_pos_right hfR).mp h0
    exact this
  have ha_lt : (commonCard v w : ℝ) < (unionCard v w : ℝ) := (div_lt_one hfR).mp h1
  exact ⟨Nat.cast_pos.mp ha_pos, Nat.cast_lt.mp ha_lt⟩

/-- Indicator function `1{a = b}` in `ℝ`. -/
def collisionInd {α : Type*} [DecidableEq α] (a b : α) : ℝ :=
  if a = b then 1 else 0

/-- Evaluation of `collisionInd` as an `if`-expression. -/
theorem collisionInd_eq_ite {α : Type*} [DecidableEq α] (a b : α) :
    collisionInd a b = if a = b then 1 else 0 := by
  rfl

/-- The square of a collision indicator equals itself. -/
@[simp]
theorem collisionInd_sq {α : Type*} [DecidableEq α] (a b : α) :
    collisionInd a b ^ 2 = collisionInd a b := by
  unfold collisionInd
  split_ifs <;> norm_num

/-- A collision indicator lies in `[0, 1]`. -/
theorem collisionInd_nonneg {α : Type*} [DecidableEq α] (a b : α) :
    0 ≤ collisionInd a b := by
  unfold collisionInd
  split_ifs <;> norm_num

/-- A collision indicator is at most `1`. -/
theorem collisionInd_le_one {α : Type*} [DecidableEq α] (a b : α) :
    collisionInd a b ≤ 1 := by
  unfold collisionInd
  split_ifs <;> norm_num

end BinaryVectors

section DiscreteProbability

/-- The discrete uniform probability measure on a nonempty finite type `Ω`, constructed from
`Cslib.Probability.PMF.uniformOfFintype` on the discrete measurable space `⊤`. -/
noncomputable def discreteUniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    @Measure Ω ⊤ :=
  @PMF.toMeasure Ω ⊤ (Cslib.Probability.PMF.uniformOfFintype Ω)

/-- `discreteUniform Ω` is a probability measure. -/
theorem isProbabilityMeasure_discreteUniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    @IsProbabilityMeasure Ω ⊤ (discreteUniform Ω) :=
  @PMF.toMeasure.isProbabilityMeasure Ω ⊤ (Cslib.Probability.PMF.uniformOfFintype Ω)

/-- Every function on a discrete finite space is measurable with respect to `⊤`. -/
theorem measurable_top {Ω β : Type*} [MeasurableSpace β] (f : Ω → β) :
    @Measurable Ω β ⊤ _ f :=
  fun _ _ ↦ trivial

/-- Every real-valued function on a nonempty finite type is `MemLp` of order `2` under
`discreteUniform`. -/
theorem memLp_discreteUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    MemLp (m0 := ⊤) f 2 (discreteUniform Ω) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : IsProbabilityMeasure (discreteUniform Ω) := isProbabilityMeasure_discreteUniform Ω
  have hmeas : AEStronglyMeasurable f (discreteUniform Ω) :=
    (measurable_top f).stronglyMeasurable.aestronglyMeasurable
  exact MemLp.of_bound hmeas (∑ x : Ω, ‖f x‖)
    (Filter.Eventually.of_forall fun x ↦
      Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) (Finset.mem_univ x))

/-- Expectation under `discreteUniform Ω` equals the uniform average over `Ω`. -/
theorem integral_discreteUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    ∫ ω, f ω ∂(discreteUniform Ω) = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  rw [discreteUniform, PMF.integral_eq_sum]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, Finset.mul_sum]

/-- Second-moment formula for covariance under `discreteUniform Ω`. -/
theorem covariance_discreteUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) :
    covariance (mΩ := ⊤) f g (discreteUniform Ω) =
      (∫ ω, f ω * g ω ∂(discreteUniform Ω)) -
        (∫ ω, f ω ∂(discreteUniform Ω)) * (∫ ω, g ω ∂(discreteUniform Ω)) := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : IsProbabilityMeasure (discreteUniform Ω) := isProbabilityMeasure_discreteUniform Ω
  exact covariance_eq_sub (memLp_discreteUniform f) (memLp_discreteUniform g)

/-- Second-moment formula for variance under `discreteUniform Ω`. -/
theorem variance_discreteUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    variance (mΩ := ⊤) f (discreteUniform Ω) =
      (∫ ω, f ω ^ 2 ∂(discreteUniform Ω)) - (∫ ω, f ω ∂(discreteUniform Ω)) ^ 2 := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : IsProbabilityMeasure (discreteUniform Ω) := isProbabilityMeasure_discreteUniform Ω
  simpa using variance_eq_sub (memLp_discreteUniform f)

/-- Expectation of a `{0, 1}`-indicator under `discreteUniform Ω` is the event fraction. -/
theorem integral_discreteUniform_ite {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : Ω → Prop) [DecidablePred p] :
    ∫ ω, (if p ω then (1 : ℝ) else 0) ∂(discreteUniform Ω) =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [integral_discreteUniform, Finset.sum_boole, div_eq_inv_mul]

/-- The probability measure for Algorithm 1 (classical MinHash): `K` independent uniformly random
permutations of `Fin D`, built from `Cslib.Probability.PMF.iid`. -/
noncomputable def minHashMeasure (D K : ℕ) : @Measure (Fin K → Equiv.Perm (Fin D)) ⊤ :=
  @PMF.toMeasure _ ⊤
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin D))) K)

/-- `minHashMeasure D K` equals `discreteUniform (Fin K → Equiv.Perm (Fin D))`. -/
theorem minHashMeasure_eq_discreteUniform (D K : ℕ) :
    minHashMeasure D K = discreteUniform (Fin K → Equiv.Perm (Fin D)) := by
  rw [minHashMeasure, discreteUniform, Cslib.Probability.PMF.iid_uniformOfFintype]

/-- The probability measure for Algorithm 2 (C-MinHash-$(\sigma,\pi)$): two independent uniformly
random permutations `(\sigma, \pi)` of `Fin D`. -/
noncomputable def twoPermMeasure (D : ℕ) :
    @Measure (Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) ⊤ :=
  discreteUniform (Equiv.Perm (Fin D) × Equiv.Perm (Fin D))

/-- `twoPermMeasure D` equals `discreteUniform (Equiv.Perm (Fin D) × Equiv.Perm (Fin D))`. -/
theorem twoPermMeasure_eq_discreteUniform (D : ℕ) :
    twoPermMeasure D = discreteUniform (Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) := by
  rfl

/-- The probability measure for Algorithm 3 (C-MinHash-$(\pi,\pi)$): a single uniformly random
permutation `\pi` of `Fin D`. -/
noncomputable def onePermMeasure (D : ℕ) : @Measure (Equiv.Perm (Fin D)) ⊤ :=
  discreteUniform (Equiv.Perm (Fin D))

/-- `onePermMeasure D` equals `discreteUniform (Equiv.Perm (Fin D))`. -/
theorem onePermMeasure_eq_discreteUniform (D : ℕ) :
    onePermMeasure D = discreteUniform (Equiv.Perm (Fin D)) := by
  rfl

end DiscreteProbability

section CirculantShift

/-- Circulant right shift by `k` units on `Fin D`: sends `i` to `(i + k) mod D`.
In 1-based indexing `1..D`, this corresponds to `i^* = ((i + k - 1) mod D) + 1`, and its inverse
sends `i` to `i^# = ((i - k - 1) mod D) + 1` (Theorem 3.1, `main.tex:292`). -/
def circShift (D k : ℕ) : Equiv.Perm (Fin D) where
  toFun i := ⟨(i.val + k) % D, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  invFun i := ⟨(i.val + (D - k % D)) % D, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  left_inv i := by
    have hD : 0 < D := Nat.zero_lt_of_lt i.isLt
    have hkm : k % D < D := Nat.mod_lt k hD
    ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hsum : i.val + k + (D - k % D) = i.val + D * (k / D + 1) := by
      have hdiv := Nat.div_add_mod k D
      rw [Nat.mul_succ]
      omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    have hD : 0 < D := Nat.zero_lt_of_lt i.isLt
    have hkm : k % D < D := Nat.mod_lt k hD
    ext
    dsimp only
    rw [Nat.mod_add_mod]
    have hsum : i.val + (D - k % D) + k = i.val + D * (k / D + 1) := by
      have hdiv := Nat.div_add_mod k D
      rw [Nat.mul_succ]
      omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Coordinate value of `circShift D k i`. -/
@[simp]
theorem circShift_val (D k : ℕ) (i : Fin D) : (circShift D k i).val = (i.val + k) % D := by
  rfl

/-- Coordinate value of `(circShift D k).symm i`. -/
@[simp]
theorem circShift_symm_val (D k : ℕ) (i : Fin D) :
    ((circShift D k).symm i).val = (i.val + (D - k % D)) % D := by
  rfl

/-- `circShift D 0` is the identity permutation. -/
@[simp]
theorem circShift_zero (D : ℕ) : circShift D 0 = 1 := by
  ext i
  simp [Nat.mod_eq_of_lt i.isLt]

/-- `circShift D` is additive in the shift parameter. -/
theorem circShift_add (D k₁ k₂ : ℕ) :
    circShift D (k₁ + k₂) = circShift D k₂ * circShift D k₁ := by
  ext i
  simp [Equiv.Perm.mul_apply, Nat.add_assoc, Nat.mod_add_mod]

/-- `circShift D k` has no fixed points whenever `¬ D ∣ k`. -/
theorem circShift_ne_self {D k : ℕ} (hndvd : ¬ D ∣ k) (i : Fin D) :
    circShift D k i ≠ i := by
  intro heq
  have hD : 0 < D := Nat.zero_lt_of_lt i.isLt
  have hval : (i.val + k) % D = i.val := congrArg Fin.val heq
  have h1 : (i.val + k) % D = (i.val + k % D) % D := by rw [Nat.add_mod_mod]
  rw [h1] at hval
  have hkm : k % D < D := Nat.mod_lt k hD
  have hkm0 : k % D = 0 := by
    by_cases hlt : i.val + k % D < D
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have hsub : i.val + k % D - D < D := by omega
      have hmod : (i.val + k % D) % D = i.val + k % D - D := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt hsub]
      rw [hmod] at hval
      omega
  exact hndvd (Nat.dvd_of_mod_eq_zero hkm0)

/-- The permutation `\pi_{\rightarrow k}` obtained by shifting the permutation vector `\pi`
circulantly rightwards by `k` units: `\pi_{\rightarrow k}(m) = \pi(m^#)`
(Algorithms 2 and 3; Appendix A, `main.tex:840`). -/
def shiftPerm {D : ℕ} (k : ℕ) (π : Equiv.Perm (Fin D)) : Equiv.Perm (Fin D) :=
  (circShift D k).symm.trans π

/-- Evaluation of `shiftPerm k π` at `m`. -/
@[simp]
theorem shiftPerm_apply {D : ℕ} (k : ℕ) (π : Equiv.Perm (Fin D)) (m : Fin D) :
    shiftPerm k π m = π ((circShift D k).symm m) := by
  rfl

/-- Evaluation of `shiftPerm k π` at a shifted index `i^* = circShift D k i` recovers `π i`. -/
theorem shiftPerm_circShift {D : ℕ} (k : ℕ) (π : Equiv.Perm (Fin D)) (i : Fin D) :
    shiftPerm k π (circShift D k i) = π i := by
  simp [shiftPerm]

end CirculantShift

section Algorithms

variable {D : ℕ}

/-- Classical MinHash hash value `h(\bm v) = \min_{i : v_i \ne 0} \pi(i)`
(Algorithm 1, ``), reusing `Cslib.Probability.minHash`. -/
def minHashVal (π : Equiv.Perm (Fin D)) (v : Fin D → Bool) : WithTop (Fin D) :=
  Cslib.Probability.minHash π (support v)

/-- Express `minHashVal` in terms of `Cslib.Probability.minHash`. -/
theorem minHashVal_eq_minHash (π : Equiv.Perm (Fin D)) (v : Fin D → Bool) :
    minHashVal π v = Cslib.Probability.minHash π (support v) := by
  rfl

/-- Classical MinHash Jaccard estimator `\hat J_{MH}(\bm v, \bm w)` using `K` permutations
(Eq. `\ref{MH-estimator}`). -/
noncomputable def minHashEstimator (K : ℕ) (v w : Fin D → Bool)
    (πs : Fin K → Equiv.Perm (Fin D)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, collisionInd (minHashVal (πs k) v) (minHashVal (πs k) w)

/-- Pointwise evaluation of `minHashEstimator`. -/
theorem minHashEstimator_apply (K : ℕ) (v w : Fin D → Bool)
    (πs : Fin K → Equiv.Perm (Fin D)) :
    minHashEstimator K v w πs =
      (1 / (K : ℝ)) * ∑ k : Fin K, collisionInd (minHashVal (πs k) v) (minHashVal (πs k) w) := by
  rfl

/-- The `k`-th hash value of C-MinHash-$(\sigma,\pi)$ (Algorithm 2,
``): first permute `\bm v` by `\sigma` to `\bm v' = \sigma(\bm v)`,
then apply `\pi_{\rightarrow k}` and take the minimum over non-zero entries of `\bm v'`. -/
def cMinHashTwoPermVal (k : ℕ) (σ π : Equiv.Perm (Fin D)) (v : Fin D → Bool) : WithTop (Fin D) :=
  Cslib.Probability.minHash (shiftPerm k π) ((support v).map σ.toEmbedding)

/-- Express `cMinHashTwoPermVal` via `Cslib.Probability.minHash` on the permuted support. -/
theorem cMinHashTwoPermVal_eq (k : ℕ) (σ π : Equiv.Perm (Fin D)) (v : Fin D → Bool) :
    cMinHashTwoPermVal k σ π v =
      Cslib.Probability.minHash (shiftPerm k π) ((support v).map σ.toEmbedding) := by
  rfl

/-- Rewriting `cMinHashTwoPermVal` as a single `Cslib.Probability.minHash` under the composite
permutation `\sigma.\mathrm{trans}\ (\pi_{\rightarrow k})`. -/
theorem cMinHashTwoPermVal_eq_minHash (k : ℕ) (σ π : Equiv.Perm (Fin D)) (v : Fin D → Bool) :
    cMinHashTwoPermVal k σ π v =
      Cslib.Probability.minHash (σ.trans (shiftPerm k π)) (support v) := by
  simp [cMinHashTwoPermVal, Cslib.Probability.minHash, Finset.inf_map, Function.comp_def]

/-- The C-MinHash-$(\sigma,\pi)$ Jaccard estimator `\hat J_{\sigma,\pi}(\bm v, \bm w)` with `K`
circulant shifts `k = 1, \dots, K` (Eq. `\ref{est:2-perm}`). -/
noncomputable def cMinHashTwoPermEstimator (K : ℕ) (v w : Fin D → Bool)
    (p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    collisionInd (cMinHashTwoPermVal (k.val + 1) p.1 p.2 v)
      (cMinHashTwoPermVal (k.val + 1) p.1 p.2 w)

/-- Pointwise evaluation of `cMinHashTwoPermEstimator`. -/
theorem cMinHashTwoPermEstimator_apply (K : ℕ) (v w : Fin D → Bool)
    (p : Equiv.Perm (Fin D) × Equiv.Perm (Fin D)) :
    cMinHashTwoPermEstimator K v w p =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        collisionInd (cMinHashTwoPermVal (k.val + 1) p.1 p.2 v)
          (cMinHashTwoPermVal (k.val + 1) p.1 p.2 w) := by
  rfl

/-- The `k`-th hash value of C-MinHash-$(\pi,\pi)$ (Algorithm 3, ``):
uses the same permutation `\pi` for both the initial shuffle and circulant shifting. -/
def cMinHashOnePermVal (k : ℕ) (π : Equiv.Perm (Fin D)) (v : Fin D → Bool) : WithTop (Fin D) :=
  cMinHashTwoPermVal k π π v

/-- Express `cMinHashOnePermVal` via `cMinHashTwoPermVal`. -/
theorem cMinHashOnePermVal_eq (k : ℕ) (π : Equiv.Perm (Fin D)) (v : Fin D → Bool) :
    cMinHashOnePermVal k π v = cMinHashTwoPermVal k π π v := by
  rfl

/-- The C-MinHash-$(\pi,\pi)$ Jaccard estimator `\hat J_{\pi,\pi}(\bm v, \bm w)` with `K`
circulant shifts `k = 1, \dots, K` (Eq. `\ref{est:1-perm}`). -/
noncomputable def cMinHashOnePermEstimator (K : ℕ) (v w : Fin D → Bool)
    (π : Equiv.Perm (Fin D)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    collisionInd (cMinHashOnePermVal (k.val + 1) π v)
      (cMinHashOnePermVal (k.val + 1) π w)

/-- Pointwise evaluation of `cMinHashOnePermEstimator`. -/
theorem cMinHashOnePermEstimator_apply (K : ℕ) (v w : Fin D → Bool)
    (π : Equiv.Perm (Fin D)) :
    cMinHashOnePermEstimator K v w π =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        collisionInd (cMinHashOnePermVal (k.val + 1) π v)
          (cMinHashOnePermVal (k.val + 1) π w) := by
  rfl

end Algorithms

section LocationVector

/-- The three point types `O`, `\times`, and `-` in Definition 3.1 (``). -/
inductive LocType : Type
  | O
  | X
  | dash
  deriving DecidableEq, Repr

/-- `Fintype` instance for `LocType`. -/
instance instFintypeLocType : Fintype LocType where
  elems := {.O, .X, .dash}
  complete q := by cases q <;> simp

/-- Cardinality of `LocType` is `3`. -/
@[simp]
theorem card_locType : Fintype.card LocType = 3 := rfl

/-- The location vector `\bm x \in \{O, \times, -\}^D` of two binary vectors `\bm v, \bm w`
(Definition 3.1, ``): `O` when `v_i = w_i = 1`, `\times` when `v_i + w_i = 1`,
and `-` when `v_i = w_i = 0`. -/
def locVec {D : ℕ} (v w : Fin D → Bool) (i : Fin D) : LocType :=
  match v i, w i with
  | true, true => .O
  | false, false => .dash
  | _, _ => .X

/-- The index set `\mathcal B_q = \{i : \bm x_i = q\}` for each location type `q`
(Theorem 3.1, `main.tex:278`). -/
def locSet {D : ℕ} (v w : Fin D → Bool) (q : LocType) : Finset (Fin D) :=
  Finset.univ.filter fun i ↦ locVec v w i = q

/-- Membership in `locSet v w q`. -/
@[simp]
theorem mem_locSet {D : ℕ} {v w : Fin D → Bool} {q : LocType} {i : Fin D} :
    i ∈ locSet v w q ↔ locVec v w i = q := by
  simp [locSet]

/-- `\mathcal B_1` equals the intersection `support v ∩ support w`. -/
theorem locSet_O_eq {D : ℕ} (v w : Fin D → Bool) :
    locSet v w .O = support v ∩ support w := by
  ext i
  cases hv : v i <;> cases hw : w i <;> simp [locVec, hv, hw]

/-- `\mathcal B_2` equals the symmetric difference of `support v` and `support w`. -/
theorem locSet_X_eq {D : ℕ} (v w : Fin D → Bool) :
    locSet v w .X = symmDiff (support v) (support w) := by
  ext i
  cases hv : v i <;> cases hw : w i <;> simp [locVec, hv, hw, symmDiff]

/-- `\mathcal B_3` equals the complement of `support v ∪ support w`. -/
theorem locSet_dash_eq {D : ℕ} (v w : Fin D → Bool) :
    locSet v w .dash = (support v ∪ support w)ᶜ := by
  ext i
  cases hv : v i <;> cases hw : w i <;> simp [locVec, hv, hw]

/-- `\mathcal B_1 ∪ \mathcal B_2 = support v ∪ support w`. -/
theorem locSet_O_union_X {D : ℕ} (v w : Fin D → Bool) :
    locSet v w .O ∪ locSet v w .X = support v ∪ support w := by
  ext i
  cases hv : v i <;> cases hw : w i <;> simp [locVec, hv, hw]

/-- The three location classes `\mathcal B_1, \mathcal B_2, \mathcal B_3` are pairwise disjoint. -/
theorem disjoint_locSet {D : ℕ} (v w : Fin D → Bool) {q₁ q₂ : LocType} (h : q₁ ≠ q₂) :
    Disjoint (locSet v w q₁) (locSet v w q₂) := by
  rw [Finset.disjoint_left]
  intro i h₁ h₂
  rw [mem_locSet] at h₁ h₂
  exact h (h₁.symm.trans h₂)

/-- `|\mathcal B_1| = a`. -/
@[simp]
theorem card_locSet_O {D : ℕ} (v w : Fin D → Bool) :
    (locSet v w .O).card = commonCard v w := by
  rw [locSet_O_eq, commonCard]

/-- `|\mathcal B_2| = f - a`. -/
@[simp]
theorem card_locSet_X {D : ℕ} (v w : Fin D → Bool) :
    (locSet v w .X).card = unionCard v w - commonCard v w := by
  have hdisj := disjoint_locSet v w (by decide : LocType.O ≠ LocType.X)
  have hunion : (locSet v w .O).card + (locSet v w .X).card = unionCard v w := by
    rw [← Finset.card_union_of_disjoint hdisj, locSet_O_union_X, unionCard]
  rw [card_locSet_O] at hunion
  omega

/-- `|\mathcal B_3| = D - f`. -/
@[simp]
theorem card_locSet_dash {D : ℕ} (v w : Fin D → Bool) :
    (locSet v w .dash).card = D - unionCard v w := by
  rw [locSet_dash_eq, Finset.card_compl, Fintype.card_fin, unionCard]

end LocationVector

end Papers.arxiv_2109_04595
