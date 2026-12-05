module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.InhomogeneousLinear
public import PaperLib.Analysis.SequenceSpace.L1Operators
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bilateral Birth-and-Death Process Preliminaries on $\mathbb{Z}$

Formalizes Section 2 (Preliminaries) of Satin, Razumchik, Zeifman, and Kovalev,
*Upper bound on the rate of convergence and truncation bound for non-homogeneous birth and death
processes on $\mathbb{Z}$*, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.BilateralBDP`: time-varying bounded transition intensities
  $\lambda_i(t), \mu_i(t)$ on $\mathbb{Z}$ (`BilateralBDP.ofContinuous`, `lam_le_delta`,
  `mu_le_delta`).
* `Papers.arxiv_2110_02191.IsProbVec`, `exists_finset_probVec_close`, `lpOne_clm_ext_single`,
  `lpOneSumCLM`, `isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable`: probability
  vectors and $\ell^1$ operator/measurability utilities.
* `Papers.arxiv_2110_02191.generatorEntry`, `generatorOp`, `norm_generatorOp_eq`,
  `norm_generatorOp_le`, `logNorm_generatorOp_le_zero`, `lpOneSumCLM_generatorOp`:
  transposed Kolmogorov forward generator $A(t)$.
* `Papers.arxiv_2110_02191.bdpProp`, `bdpProb`, `eq_bdpProb_of_eq_add_intervalIntegral`,
  `hasDerivWithinAt_bdpProb`, `hasDerivAt_bdpProb`, `norm_bdpProp_le_one`,
  `norm_bdpProb_sub_le`, `isProbVec_bdpProp`, `isProbVec_bdpProb`:
  well-posedness, Kolmogorov forward equations, $\ell^1$ contraction, and probability
  preservation, plus `symmetricUnitBDP_witness`.

## Source correspondence

* Section 2 (Preliminaries) of `srzk_2021_10_15.tex`:
  - Transition intensities & uniform bounds: `BilateralBDP`.
  - Transposed generator $A(t)$ & operator norm formula: `generatorEntry`, `generatorOp`,
    `norm_generatorOp_eq`, `norm_generatorOp_le`, `logNorm_generatorOp_le_zero`.
  - Kolmogorov forward equation, well-posedness, contraction, and probability preservation:
    `isStronglyIntegrableLinearOn_generatorOp`, `bdpProp`, `bdpProb`,
    `bdpProb_eq_add_intervalIntegral`, `hasDerivWithinAt_bdpProb`, `norm_bdpProp_le_one`,
    `isProbVec_bdpProp`, `isProbVec_bdpProb`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_02191

/-! ### Section 1: Bilateral birth-and-death process intensities -/

section BilateralBDP

/-- Nonhomogeneous bilateral birth-and-death process on $\mathbb{Z}$ with measurable, uniformly
bounded transition intensities `lam t i` ($\lambda_i(t)$) and `mu t i` ($\mu_i(t)$) on
$[0, \infty)$. -/
@[ext]
structure BilateralBDP where
  /-- Rightward (birth) transition intensity $\lambda_i(t)$ from state $i$ to $i + 1$. -/
  lam : ℝ → ℤ → ℝ
  /-- Leftward (death) transition intensity $\mu_i(t)$ from state $i$ to $i - 1$. -/
  mu : ℝ → ℤ → ℝ
  /-- Statewise uniform upper bound $\overline{\lambda}_i$ for $\lambda_i(t)$. -/
  lamBar : ℤ → ℝ
  /-- Statewise uniform upper bound $\overline{\mu}_i$ for $\mu_i(t)$. -/
  muBar : ℤ → ℝ
  /-- Global uniform bound $\Delta$ on all statewise intensity bounds. -/
  delta : ℝ
  nonneg_lam : ∀ t ≥ 0, ∀ i : ℤ, 0 ≤ lam t i
  nonneg_mu : ∀ t ≥ 0, ∀ i : ℤ, 0 ≤ mu t i
  lam_le_bar : ∀ t ≥ 0, ∀ i : ℤ, lam t i ≤ lamBar i
  mu_le_bar : ∀ t ≥ 0, ∀ i : ℤ, mu t i ≤ muBar i
  lamBar_le_delta : ∀ i : ℤ, lamBar i ≤ delta
  muBar_le_delta : ∀ i : ℤ, muBar i ≤ delta
  delta_nonneg : 0 ≤ delta
  aestronglyMeasurable_lam :
    ∀ i : ℤ, AEStronglyMeasurable (fun t ↦ lam t i) (volume.restrict (Ici 0))
  aestronglyMeasurable_mu :
    ∀ i : ℤ, AEStronglyMeasurable (fun t ↦ mu t i) (volume.restrict (Ici 0))

namespace BilateralBDP

/-- Construct a `BilateralBDP` from intensities continuous on `[0, ∞)`. -/
def ofContinuous (lam mu : ℝ → ℤ → ℝ) (lamBar muBar : ℤ → ℝ) (delta : ℝ)
    (nonneg_lam : ∀ t ≥ 0, ∀ i : ℤ, 0 ≤ lam t i)
    (nonneg_mu : ∀ t ≥ 0, ∀ i : ℤ, 0 ≤ mu t i)
    (lam_le_bar : ∀ t ≥ 0, ∀ i : ℤ, lam t i ≤ lamBar i)
    (mu_le_bar : ∀ t ≥ 0, ∀ i : ℤ, mu t i ≤ muBar i)
    (lamBar_le_delta : ∀ i : ℤ, lamBar i ≤ delta)
    (muBar_le_delta : ∀ i : ℤ, muBar i ≤ delta)
    (delta_nonneg : 0 ≤ delta)
    (continuousOn_lam : ∀ i : ℤ, ContinuousOn (fun t ↦ lam t i) (Ici 0))
    (continuousOn_mu : ∀ i : ℤ, ContinuousOn (fun t ↦ mu t i) (Ici 0)) :
    BilateralBDP where
  lam := lam
  mu := mu
  lamBar := lamBar
  muBar := muBar
  delta := delta
  nonneg_lam := nonneg_lam
  nonneg_mu := nonneg_mu
  lam_le_bar := lam_le_bar
  mu_le_bar := mu_le_bar
  lamBar_le_delta := lamBar_le_delta
  muBar_le_delta := muBar_le_delta
  delta_nonneg := delta_nonneg
  aestronglyMeasurable_lam := fun i ↦ (continuousOn_lam i).aestronglyMeasurable measurableSet_Ici
  aestronglyMeasurable_mu := fun i ↦ (continuousOn_mu i).aestronglyMeasurable measurableSet_Ici

@[simp]
theorem ofContinuous_lam (lam mu : ℝ → ℤ → ℝ) (lamBar muBar : ℤ → ℝ) (delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) :
    (ofContinuous lam mu lamBar muBar delta h1 h2 h3 h4 h5 h6 h7 h8 h9).lam = lam := by rfl

@[simp]
theorem ofContinuous_mu (lam mu : ℝ → ℤ → ℝ) (lamBar muBar : ℤ → ℝ) (delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) :
    (ofContinuous lam mu lamBar muBar delta h1 h2 h3 h4 h5 h6 h7 h8 h9).mu = mu := by rfl

@[simp]
theorem ofContinuous_lamBar (lam mu : ℝ → ℤ → ℝ) (lamBar muBar : ℤ → ℝ) (delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) :
    (ofContinuous lam mu lamBar muBar delta h1 h2 h3 h4 h5 h6 h7 h8 h9).lamBar = lamBar := by
  rfl

@[simp]
theorem ofContinuous_muBar (lam mu : ℝ → ℤ → ℝ) (lamBar muBar : ℤ → ℝ) (delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) :
    (ofContinuous lam mu lamBar muBar delta h1 h2 h3 h4 h5 h6 h7 h8 h9).muBar = muBar := by
  rfl

@[simp]
theorem ofContinuous_delta (lam mu : ℝ → ℤ → ℝ) (lamBar muBar : ℤ → ℝ) (delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9) :
    (ofContinuous lam mu lamBar muBar delta h1 h2 h3 h4 h5 h6 h7 h8 h9).delta = delta := by rfl

/-- Nonnegativity of birth intensity `P.lam t i` for `0 ≤ t`. -/
theorem lam_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (i : ℤ) : 0 ≤ P.lam t i :=
  P.nonneg_lam t ht i

/-- Nonnegativity of death intensity `P.mu t i` for `0 ≤ t`. -/
theorem mu_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (i : ℤ) : 0 ≤ P.mu t i :=
  P.nonneg_mu t ht i

/-- Uniform upper bound `P.lam t i ≤ P.delta` for `0 ≤ t`. -/
theorem lam_le_delta (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (i : ℤ) : P.lam t i ≤ P.delta :=
  (P.lam_le_bar t ht i).trans (P.lamBar_le_delta i)

/-- Uniform upper bound `P.mu t i ≤ P.delta` for `0 ≤ t`. -/
theorem mu_le_delta (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (i : ℤ) : P.mu t i ≤ P.delta :=
  (P.mu_le_bar t ht i).trans (P.muBar_le_delta i)

/-- Uniform upper bound `P.lam t i + P.mu t i ≤ 2 * P.delta` for `0 ≤ t`. -/
theorem lam_add_mu_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (i : ℤ) :
    P.lam t i + P.mu t i ≤ 2 * P.delta := by
  linarith [P.lam_le_delta ht i, P.mu_le_delta ht i]

end BilateralBDP

end BilateralBDP

/-! ### Section 2: Probability vectors and $\ell^1$ utilities -/

section L1Utilities

private lemma lpOne_summable_abs {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable fun i : ι ↦ |x i| := by
  simpa [Real.norm_eq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2

private lemma lpOne_summable {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) : Summable (⇑x) :=
  .of_norm (by simpa [Real.norm_eq_abs] using lpOne_summable_abs x)

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

private lemma lpOne_norm_eq_tsum_of_nonneg {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1)
    (hx : ∀ i : ι, 0 ≤ x i) : ‖x‖ = ∑' i : ι, x i := by
  rw [lpOne_norm_eq_tsum]
  exact tsum_congr fun i ↦ abs_of_nonneg (hx i)

/-- A vector in $\ell^1(\iota)$ is a probability vector if all its coordinates are nonnegative
and sum to `1`. -/
def IsProbVec {ι : Type*} (p : lp (fun _ : ι ↦ ℝ) 1) : Prop :=
  (∀ i : ι, 0 ≤ p i) ∧ ∑' i : ι, p i = 1

/-- Definitional unfolding of `IsProbVec`. -/
theorem isProbVec_def {ι : Type*} (p : lp (fun _ : ι ↦ ℝ) 1) :
    IsProbVec p = ((∀ i : ι, 0 ≤ p i) ∧ ∑' i : ι, p i = 1) := by rfl

/-- Characterization of `IsProbVec`. -/
@[simp, grind =]
theorem isProbVec_iff {ι : Type*} (p : lp (fun _ : ι ↦ ℝ) 1) :
    IsProbVec p ↔ (∀ i : ι, 0 ≤ p i) ∧ ∑' i : ι, p i = 1 := by exact Iff.rfl

/-- Coordinatewise nonnegativity of a probability vector. -/
theorem IsProbVec.nonneg {ι : Type*} {p : lp (fun _ : ι ↦ ℝ) 1} (hp : IsProbVec p) (i : ι) :
    0 ≤ p i :=
  hp.1 i

/-- Total mass of a probability vector equals `1`. -/
theorem IsProbVec.tsum_eq_one {ι : Type*} {p : lp (fun _ : ι ↦ ℝ) 1} (hp : IsProbVec p) :
    ∑' i : ι, p i = 1 :=
  hp.2

/-- Coordinates of a probability vector are summable. -/
theorem IsProbVec.summable {ι : Type*} {p : lp (fun _ : ι ↦ ℝ) 1} (_ : IsProbVec p) :
    Summable (⇑p) :=
  lpOne_summable p

/-- The $\ell^1$ norm of a probability vector equals `1`. -/
theorem IsProbVec.norm_eq_one {ι : Type*} {p : lp (fun _ : ι ↦ ℝ) 1} (hp : IsProbVec p) :
    ‖p‖ = 1 := by
  rw [lpOne_norm_eq_tsum_of_nonneg p hp.nonneg, hp.tsum_eq_one]

/-- The point-mass vector `lp.single 1 i 1` is a probability vector. -/
theorem isProbVec_single {ι : Type*} [DecidableEq ι] (i : ι) :
    IsProbVec (lp.single (E := fun _ : ι ↦ ℝ) 1 i 1) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [lp.single_apply_self]
      exact zero_le_one
    · rw [lp.single_apply_ne (E := fun _ : ι ↦ ℝ) 1 i 1 hji]
  · rw [tsum_eq_single i]
    · exact lp.single_apply_self (E := fun _ : ι ↦ ℝ) 1 i 1
    · intro j hji
      exact lp.single_apply_ne (E := fun _ : ι ↦ ℝ) 1 i 1 hji

/-- **Finite-support probability approximation in $\ell^1(\mathbb{Z})$**: every probability vector
can be approximated arbitrarily closely in $\ell^1$ by a finitely supported probability vector. -/
theorem exists_finset_probVec_close (p : lp (fun _ : ℤ ↦ ℝ) 1) (hp : IsProbVec p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℤ) (q : lp (fun _ : ℤ ↦ ℝ) 1),
      IsProbVec q ∧ (∀ i ∉ S, q i = 0) ∧ ‖p - q‖ < ε := by
  have hhas : HasSum (⇑p) 1 := by
    rw [← hp.tsum_eq_one]
    exact hp.summable.hasSum
  have hev : ∀ᶠ s : Finset ℤ in atTop, 1 - ε / 2 < ∑ i ∈ s, p i :=
    hhas.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨S₀, hS₀⟩ := hev.exists
  let S : Finset ℤ := insert 0 S₀
  have h0S : (0 : ℤ) ∈ S := Finset.mem_insert_self 0 S₀
  have hS_gt : 1 - ε / 2 < ∑ i ∈ S, p i := by
    refine hS₀.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 0 S₀) ?_)
    intro i _ _; exact hp.nonneg i
  have hS_le : ∑ i ∈ S, p i ≤ 1 := by
    rw [← hp.tsum_eq_one]
    exact hp.summable.sum_le_tsum S fun i _ ↦ hp.nonneg i
  let tail : ℝ := 1 - ∑ i ∈ S, p i
  have htail_nn : 0 ≤ tail := sub_nonneg.mpr hS_le
  have htail_lt : tail < ε / 2 := by dsimp [tail]; linarith
  let qFun : ℤ → ℝ := fun i ↦ if i ∈ S then p i + (if i = 0 then tail else 0) else 0
  have hq_mem : Memℓp qFun 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine summable_of_ne_finset_zero (s := S) fun i hi ↦ ?_
    simp [qFun, hi]
  let q : lp (fun _ : ℤ ↦ ℝ) 1 := ⟨qFun, hq_mem⟩
  have hq_prob : IsProbVec q := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · change 0 ≤ qFun i
      dsimp only [qFun]
      split_ifs <;> linarith [hp.nonneg i]
    · change ∑' i : ℤ, qFun i = 1
      rw [tsum_eq_sum (s := S) fun i hi ↦ by simp [qFun, hi]]
      calc ∑ i ∈ S, qFun i
          = ∑ i ∈ S, (p i + if i = 0 then tail else 0) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [qFun, hi]
        _ = (∑ i ∈ S, p i) + ∑ i ∈ S, (if i = 0 then tail else 0) := Finset.sum_add_distrib
        _ = (∑ i ∈ S, p i) + tail := by simp [Finset.sum_ite_eq', h0S]
        _ = 1 := by dsimp [tail]; ring
  have hq_supp : ∀ i ∉ S, q i = 0 := fun i hi ↦ by
    change qFun i = 0
    simp [qFun, hi]
  have hpq_pt : ∀ i : ℤ, |p i - q i| =
      (p i - if i ∈ S then p i else 0) + (if i = 0 then tail else 0) := fun i ↦ by
    change |p i - qFun i| = _
    dsimp only [qFun]
    by_cases hi : i ∈ S
    · by_cases hi0 : i = 0
      · subst hi0; simp [hi, abs_neg, abs_of_nonneg htail_nn]
      · simp [hi, hi0]
    · have hi0 : i ≠ 0 := fun h ↦ hi (h ▸ h0S)
      simp [hi, hi0, abs_of_nonneg (hp.nonneg i)]
  have hs1 : Summable fun i : ℤ ↦ if i ∈ S then p i else 0 :=
    summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [hi]
  have hs2 : Summable fun i : ℤ ↦ if i = 0 then tail else 0 :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun i hi ↦ by
      simp only [Finset.mem_singleton] at hi; simp [hi]
  have hnorm : ‖p - q‖ = 2 * tail := by
    rw [lpOne_norm_eq_tsum]
    simp_rw [lp.coeFn_sub, Pi.sub_apply, hpq_pt]
    rw [(hp.summable.sub hs1).tsum_add hs2, hp.summable.tsum_sub hs1, hp.tsum_eq_one,
      tsum_eq_sum (s := S) fun i hi ↦ by simp [hi],
      tsum_eq_sum (s := ({0} : Finset ℤ)) fun i hi ↦ by
        simp only [Finset.mem_singleton] at hi; simp [hi]]
    have hsum_eq : (∑ i ∈ S, if i ∈ S then p i else 0) = ∑ i ∈ S, p i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hsum_eq]
    simp only [Finset.sum_singleton, ↓reduceIte]
    dsimp [tail]
    ring
  refine ⟨S, q, hq_prob, hq_supp, ?_⟩
  rw [hnorm]
  linarith

/-- **Coordinate-basis extensionality on $\ell^1(\iota)$**: two bounded linear operators out of
$\ell^1(\iota)$ agree iff they agree on every standard basis vector `lp.single 1 j 1`. -/
theorem lpOne_clm_ext_single {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T S : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] E}
    (h : ∀ j : ι, T (lp.single 1 j 1) = S (lp.single 1 j 1)) : T = S := by
  have hnorm : ‖T - S‖ ≤ 0 :=
    (T - S).lpOne_opNorm_le le_rfl fun j ↦ by simp [h j]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Total coordinate sum `x ↦ ∑' i, x i` on $\ell^1(\iota)$ as a bounded linear functional. -/
noncomputable def lpOneSumCLM (ι : Type*) : lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] ℝ :=
  lp.tsumCLM ℝ ι ℝ

/-- Function-level unfolding of `lpOneSumCLM`. -/
theorem lpOneSumCLM_def (ι : Type*) :
    ⇑(lpOneSumCLM ι) = fun x : lp (fun _ : ι ↦ ℝ) 1 ↦ ∑' i : ι, x i := by rfl

/-- Evaluation of `lpOneSumCLM` as a series sum. -/
@[simp, grind =]
theorem lpOneSumCLM_apply (ι : Type*) (x : lp (fun _ : ι ↦ ℝ) 1) :
    lpOneSumCLM ι x = ∑' i : ι, x i := by rfl

/-- Operator norm bound `‖lpOneSumCLM ι‖ ≤ 1`. -/
theorem norm_lpOneSumCLM_le (ι : Type*) : ‖lpOneSumCLM ι‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [lpOneSumCLM] using lp.norm_tsum_le x

/-- **Basis-wise measurability criterion for `ODE.IsStronglyIntegrableLinearOn` on
$\ell^1(\iota)$**: if `t ↦ A t (lp.single 1 j 1)` is a.e. strongly measurable on `[a, b]` for
every `j : ι` and `‖A t‖ ≤ k t` a.e. with `k ∈ L¹([a, b])` nonnegative, then `A` is strongly
integrable on `[a, b]`. -/
theorem isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable {ι : Type*} [DecidableEq ι]
    {A : ℝ → lp (fun _ : ι ↦ ℝ) 1 →L[ℝ] lp (fun _ : ι ↦ ℝ) 1} {a b : ℝ} {k : ℝ → ℝ}
    (hab : a ≤ b) (hk : IntegrableOn k (Icc a b))
    (hk0 : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (hnorm : ∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ k t)
    (hsingle : ∀ j : ι,
      AEStronglyMeasurable (fun t ↦ A t (lp.single 1 j 1)) (volume.restrict (Icc a b))) :
    ODE.IsStronglyIntegrableLinearOn A a b k := by
  rw [ODE.isStronglyIntegrableLinearOn_iff]
  refine ⟨hab, hk, hk0, fun x ↦ ?_, hnorm⟩
  have hhas : Tendsto (fun s : Finset ι ↦ ∑ j ∈ s, lp.single (E := fun _ : ι ↦ ℝ) 1 j (x j))
      atTop (𝓝 x) :=
    lp.hasSum_single ENNReal.one_ne_top x
  have hchoose : ∀ n : ℕ, ∃ s : Finset ι,
      dist (∑ j ∈ s, lp.single (E := fun _ : ι ↦ ℝ) 1 j (x j)) x < 1 / ((n : ℝ) + 1) :=
    fun n ↦ (hhas.eventually (Metric.ball_mem_nhds x (by positivity))).exists
  choose s hs using hchoose
  let approx : ℕ → lp (fun _ : ι ↦ ℝ) 1 :=
    fun n ↦ ∑ j ∈ s n, lp.single (E := fun _ : ι ↦ ℝ) 1 j (x j)
  have happrox : Tendsto approx atTop (𝓝 x) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hs n).trans_le ?_⟩
    refine (one_div_le_one_div_of_le (by positivity) ?_).trans hN.le
    exact_mod_cast Nat.succ_le_succ hn
  have hmeas_n : ∀ n : ℕ,
      AEStronglyMeasurable (fun t ↦ A t (approx n)) (volume.restrict (Icc a b)) := by
    intro n
    have heq : (fun t ↦ A t (approx n)) =
        fun t ↦ ∑ j ∈ s n, x j • A t (lp.single 1 j 1) := by
      funext t
      dsimp only [approx]
      rw [map_sum (A t)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (A t).map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hsingle j).const_smul (x j)
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n (Eventually.of_forall fun t ↦ ?_)
  exact (A t).continuous.continuousAt.tendsto.comp happrox

end L1Utilities

/-! ### Section 3: Transposed generator $A(t)$ on $\ell^1(\mathbb{Z})$ -/

section Generator

/-- Matrix entry $a_{ij}(t) = q_{ji}(t)$ of the transposed generator $A(t) = Q(t)^T$ for a
bilateral birth-and-death process on $\mathbb{Z}$. -/
def generatorEntry (P : BilateralBDP) (t : ℝ) (i j : ℤ) : ℝ :=
  if i = j then -(P.lam t j + P.mu t j)
  else if i = j + 1 then P.lam t j
  else if i = j - 1 then P.mu t j
  else 0

/-- Function-level unfolding of `generatorEntry`. -/
theorem generatorEntry_def (P : BilateralBDP) (t : ℝ) :
    generatorEntry P t = fun i j : ℤ ↦
      if i = j then -(P.lam t j + P.mu t j)
      else if i = j + 1 then P.lam t j
      else if i = j - 1 then P.mu t j
      else 0 := by rfl

/-- Evaluation of `generatorEntry`. -/
@[simp, grind =]
theorem generatorEntry_apply (P : BilateralBDP) (t : ℝ) (i j : ℤ) :
    generatorEntry P t i j =
      if i = j then -(P.lam t j + P.mu t j)
      else if i = j + 1 then P.lam t j
      else if i = j - 1 then P.mu t j
      else 0 := by rfl

/-- Diagonal entry of `generatorEntry`. -/
theorem generatorEntry_self (P : BilateralBDP) (t : ℝ) (j : ℤ) :
    generatorEntry P t j j = -(P.lam t j + P.mu t j) := by
  simp [generatorEntry]

/-- Subdiagonal entry `a_{j+1, j}(t) = λ_j(t)`. -/
theorem generatorEntry_succ (P : BilateralBDP) (t : ℝ) (j : ℤ) :
    generatorEntry P t (j + 1) j = P.lam t j := by
  have h1 : j + 1 ≠ j := by omega
  simp [generatorEntry, h1]

/-- Superdiagonal entry `a_{j-1, j}(t) = μ_j(t)`. -/
theorem generatorEntry_pred (P : BilateralBDP) (t : ℝ) (j : ℤ) :
    generatorEntry P t (j - 1) j = P.mu t j := by
  have h1 : j - 1 ≠ j := by omega
  have h2 : j - 1 ≠ j + 1 := by omega
  simp [generatorEntry, h1, h2]

/-- Off-tridiagonal entries of `generatorEntry` vanish. -/
theorem generatorEntry_eq_zero_of_ne (P : BilateralBDP) (t : ℝ) {i j : ℤ}
    (h0 : i ≠ j) (h1 : i ≠ j + 1) (h2 : i ≠ j - 1) :
    generatorEntry P t i j = 0 := by
  simp [generatorEntry, h0, h1, h2]

/-- Every column of `generatorEntry P t` is absolutely summable. -/
theorem generatorEntry_summable_abs (P : BilateralBDP) (t : ℝ) (j : ℤ) :
    Summable fun i : ℤ ↦ |generatorEntry P t i j| := by
  refine summable_of_ne_finset_zero (s := ({j, j + 1, j - 1} : Finset ℤ)) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [generatorEntry_eq_zero_of_ne P t hi.1 hi.2.1 hi.2.2, abs_zero]

/-- Signed column sum of the transposed generator vanishes: `∑' i, generatorEntry P t i j = 0`. -/
theorem tsum_generatorEntry (P : BilateralBDP) (t : ℝ) (j : ℤ) :
    ∑' i : ℤ, generatorEntry P t i j = 0 := by
  let S : Finset ℤ := {j, j + 1, j - 1}
  rw [tsum_eq_sum (s := S) fun i hi ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact generatorEntry_eq_zero_of_ne P t hi.1 hi.2.1 hi.2.2]
  have h1 : j ∉ ({j + 1, j - 1} : Finset ℤ) := by simp; omega
  have h2 : j + 1 ∉ ({j - 1} : Finset ℤ) := by simp; omega
  dsimp only [S]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
    generatorEntry_self, generatorEntry_succ, generatorEntry_pred]
  ring

/-- Column $\ell^1$ norm of `generatorEntry P t` for `0 ≤ t`:
`∑' i, |generatorEntry P t i j| = 2 * (P.lam t j + P.mu t j)`. -/
theorem tsum_abs_generatorEntry_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (j : ℤ) :
    ∑' i : ℤ, |generatorEntry P t i j| = 2 * (P.lam t j + P.mu t j) := by
  let S : Finset ℤ := {j, j + 1, j - 1}
  rw [tsum_eq_sum (s := S) fun i hi ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [generatorEntry_eq_zero_of_ne P t hi.1 hi.2.1 hi.2.2, abs_zero]]
  have h1 : j ∉ ({j + 1, j - 1} : Finset ℤ) := by simp; omega
  have h2 : j + 1 ∉ ({j - 1} : Finset ℤ) := by simp; omega
  have hlam : 0 ≤ P.lam t j := P.lam_nonneg ht j
  have hmu : 0 ≤ P.mu t j := P.mu_nonneg ht j
  dsimp only [S]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
    generatorEntry_self, generatorEntry_succ, generatorEntry_pred,
    abs_neg, abs_of_nonneg (add_nonneg hlam hmu), abs_of_nonneg hlam, abs_of_nonneg hmu]
  ring

/-- Uniform column $\ell^1$ bound `∑' i, |generatorEntry P t i j| ≤ 4 * P.delta` for `0 ≤ t`. -/
theorem tsum_abs_generatorEntry_le_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (j : ℤ) :
    ∑' i : ℤ, |generatorEntry P t i j| ≤ 4 * P.delta := by
  rw [tsum_abs_generatorEntry_of_nonneg P ht j]
  linarith [P.lam_add_mu_le ht j]

/-- Transposed generator $A(t)$ as a bounded linear operator on $\ell^1(\mathbb{Z})$ for `0 ≤ t`
(extended by `0` for `t < 0`). -/
noncomputable def generatorOp (P : BilateralBDP) (t : ℝ) :
    lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 :=
  if ht : 0 ≤ t then
    SequenceSpace.lpOneMatrixCLM (generatorEntry P t)
      (generatorEntry_summable_abs P t)
      ⟨4 * P.delta, mul_nonneg (by norm_num) P.delta_nonneg,
        fun j ↦ tsum_abs_generatorEntry_le_of_nonneg P ht j⟩
  else 0

/-- Coordinatewise definitional unfolding of `generatorOp`. -/
theorem generatorOp_def (P : BilateralBDP) (t : ℝ) (x : lp (fun _ : ℤ ↦ ℝ) 1) (i : ℤ) :
    generatorOp P t x i = if 0 ≤ t then ∑' j : ℤ, generatorEntry P t i j * x j else 0 := by
  by_cases ht : 0 ≤ t
  · simp [generatorOp, ht, SequenceSpace.lpOneMatrixCLM_apply]
  · simp [generatorOp, ht]

/-- Series action of `generatorOp P t` for `0 ≤ t`. -/
theorem generatorOp_apply_eq_tsum_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (x : lp (fun _ : ℤ ↦ ℝ) 1) (i : ℤ) :
    generatorOp P t x i = ∑' j : ℤ, generatorEntry P t i j * x j := by
  rw [generatorOp_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Explicit tridiagonal coordinate action of `generatorOp P t` for `0 ≤ t`:
`(A(t) x)_i = λ_{i-1}(t) x_{i-1} - (λ_i(t) + μ_i(t)) x_i + μ_{i+1}(t) x_{i+1}`. -/
@[simp]
theorem generatorOp_apply_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (x : lp (fun _ : ℤ ↦ ℝ) 1) (i : ℤ) :
    generatorOp P t x i =
      P.lam t (i - 1) * x (i - 1) - (P.lam t i + P.mu t i) * x i +
        P.mu t (i + 1) * x (i + 1) := by
  rw [generatorOp_apply_eq_tsum_of_nonneg P ht x i]
  let S : Finset ℤ := {i, i - 1, i + 1}
  rw [tsum_eq_sum (s := S) fun j hj ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h0 : i ≠ j := Ne.symm hj.1
    have h1 : i ≠ j + 1 := fun h ↦ hj.2.1 (by omega)
    have h2 : i ≠ j - 1 := fun h ↦ hj.2.2 (by omega)
    rw [generatorEntry_eq_zero_of_ne P t h0 h1 h2, zero_mul]]
  have h1 : i ∉ ({i - 1, i + 1} : Finset ℤ) := by simp; omega
  have h2 : i - 1 ∉ ({i + 1} : Finset ℤ) := by simp; omega
  have ha : generatorEntry P t i i = -(P.lam t i + P.mu t i) := generatorEntry_self P t i
  have hb : generatorEntry P t i (i - 1) = P.lam t (i - 1) := by
    simpa [sub_add_cancel] using generatorEntry_succ P t (i - 1)
  have hc : generatorEntry P t i (i + 1) = P.mu t (i + 1) := by
    simpa [add_sub_cancel_right] using generatorEntry_pred P t (i + 1)
  dsimp only [S]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ha, hb, hc]
  ring

/-- Action of `generatorOp P t` on a single-coordinate vector for `0 ≤ t`. -/
theorem generatorOp_single_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (j : ℤ) (c : ℝ) (i : ℤ) :
    generatorOp P t (lp.single 1 j c) i = c * generatorEntry P t i j := by
  simp only [generatorOp, ht, ↓reduceDIte]
  exact SequenceSpace.lpOneMatrixCLM_single _ _ _ j c i

/-- Vector formula for `generatorOp P t (lp.single 1 j 1)` when `0 ≤ t`. -/
theorem generatorOp_single_one_eq_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (j : ℤ) :
    generatorOp P t (lp.single 1 j 1) =
      (-(P.lam t j + P.mu t j)) • lp.single 1 j 1 +
        (P.lam t j) • lp.single 1 (j + 1) 1 +
        (P.mu t j) • lp.single 1 (j - 1) 1 := by
  ext i
  rw [generatorOp_single_of_nonneg P ht j 1 i, one_mul]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [generatorEntry_self, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (i + 1) 1 (by omega),
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (i - 1) 1 (by omega)]
    ring
  · rcases eq_or_ne i (j + 1) with rfl | hi1
    · rw [generatorEntry_succ, lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 j 1 hij,
        lp.single_apply_self,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (j - 1) 1 (by omega)]
      ring
    · rcases eq_or_ne i (j - 1) with rfl | hi2
      · rw [generatorEntry_pred, lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 j 1 hij,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (j + 1) 1 hi1, lp.single_apply_self]
        ring
      · rw [generatorEntry_eq_zero_of_ne P t hij hi1 hi2,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 j 1 hij,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (j + 1) 1 hi1,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (j - 1) 1 hi2]
        ring

/-- `generatorOp P t = 0` for `t < 0`. -/
@[simp]
theorem generatorOp_of_neg (P : BilateralBDP) {t : ℝ} (ht : t < 0) : generatorOp P t = 0 := by
  simp [generatorOp, not_le.mpr ht]

/-- Uniform operator-norm bound `‖A(t)‖ ≤ 4Δ` for `0 ≤ t`. -/
theorem norm_generatorOp_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    ‖generatorOp P t‖ ≤ 4 * P.delta := by
  simp only [generatorOp, ht, ↓reduceDIte]
  exact SequenceSpace.norm_lpOneMatrixCLM_le _ _ _
    (mul_nonneg (by norm_num) P.delta_nonneg) (tsum_abs_generatorEntry_le_of_nonneg P ht)

/-- Exact $\ell^1$ operator norm of the transposed generator:
`‖A(t)‖ = 2 * ⨆ i : ℤ, (λ_i(t) + μ_i(t))` for `0 ≤ t`. -/
theorem norm_generatorOp_eq (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    ‖generatorOp P t‖ = 2 * ⨆ i : ℤ, (P.lam t i + P.mu t i) := by
  simp only [generatorOp, ht, ↓reduceDIte]
  rw [SequenceSpace.norm_lpOneMatrixCLM_eq_ciSup]
  simp_rw [tsum_abs_generatorEntry_of_nonneg P ht]
  have hbdd1 : BddAbove (Set.range fun i : ℤ ↦ P.lam t i + P.mu t i) :=
    ⟨2 * P.delta, Set.forall_mem_range.2 fun i ↦ P.lam_add_mu_le ht i⟩
  have hbdd2 : BddAbove (Set.range fun i : ℤ ↦ 2 * (P.lam t i + P.mu t i)) :=
    ⟨4 * P.delta, Set.forall_mem_range.2 fun i ↦ by linarith [P.lam_add_mu_le ht i]⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd1 i) (by norm_num)
  · refine (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp (ciSup_le fun i ↦ ?_)
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (le_ciSup hbdd2 i)

/-- Exact $\ell^1$ logarithmic norm of `generatorOp P t` equals `0` for `0 ≤ t`. -/
theorem logNorm_generatorOp_eq_zero (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    (generatorOp P t).logNorm = 0 := by
  simp only [generatorOp, ht, ↓reduceDIte]
  rw [SequenceSpace.lpOneMatrixCLM_logNorm_eq_ciSup_of_nonneg_offDiag]
  · simp_rw [tsum_generatorEntry P t]
    exact ciSup_const
  · intro i j hij
    dsimp only [generatorEntry]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    split_ifs
    · exact P.lam_nonneg ht j
    · exact P.mu_nonneg ht j
    · exact le_rfl

/-- Nonpositivity of the $\ell^1$ logarithmic norm of `generatorOp P t` for `0 ≤ t`. -/
theorem logNorm_generatorOp_le_zero (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    (generatorOp P t).logNorm ≤ 0 :=
  (logNorm_generatorOp_eq_zero P ht).le

/-- Total coordinate sum of `generatorOp P t x` vanishes for `0 ≤ t`. -/
theorem lpOneSumCLM_generatorOp (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneSumCLM ℤ (generatorOp P t x) = 0 := by
  have hcomp : lpOneSumCLM ℤ ∘L generatorOp P t = 0 := by
    refine lpOne_clm_ext_single fun j ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, lpOneSumCLM_apply, zero_apply]
    have heq : (fun i : ℤ ↦ generatorOp P t (lp.single 1 j 1) i) =
        fun i : ℤ ↦ generatorEntry P t i j := by
      ext i
      rw [generatorOp_single_of_nonneg P ht j 1 i, one_mul]
    rw [heq, tsum_generatorEntry]
  exact congrArg (fun L : lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] ℝ ↦ L x) hcomp

end Generator

/-! ### Section 4: Kolmogorov forward propagator, solution, and probability preservation -/

section Propagator

/-- The transposed generator `generatorOp P` is strongly integrable on every `[a, b]` with
`0 ≤ a ≤ b`, with constant dominating weight `4 * P.delta`. -/
theorem isStronglyIntegrableLinearOn_generatorOp (P : BilateralBDP) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsStronglyIntegrableLinearOn (generatorOp P) a b (fun _ ↦ 4 * P.delta) := by
  refine isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable hab
    (integrableOn_const (C := 4 * P.delta) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) P.delta_nonneg) ?_ fun j ↦ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_generatorOp_le P (ha.trans ht.1)
  · have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
    have hlam : AEStronglyMeasurable (fun t ↦ P.lam t j) (volume.restrict (Icc a b)) :=
      (P.aestronglyMeasurable_lam j).mono_set hsub
    have hmu : AEStronglyMeasurable (fun t ↦ P.mu t j) (volume.restrict (Icc a b)) :=
      (P.aestronglyMeasurable_mu j).mono_set hsub
    have hrhs : AEStronglyMeasurable
        (fun t ↦ (-(P.lam t j + P.mu t j)) • lp.single (E := fun _ : ℤ ↦ ℝ) 1 j 1 +
          (P.lam t j) • lp.single (E := fun _ : ℤ ↦ ℝ) 1 (j + 1) 1 +
          (P.mu t j) • lp.single (E := fun _ : ℤ ↦ ℝ) 1 (j - 1) 1)
        (volume.restrict (Icc a b)) :=
      (((hlam.add hmu).neg.smul_const _).add (hlam.smul_const _)).add (hmu.smul_const _)
    refine hrhs.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (generatorOp_single_one_eq_of_nonneg P (ha.trans ht.1) j).symm

/-- Two-time Kolmogorov forward propagator `U(t, s)` solving `∂_t U(t, s) = A(t) U(t, s)` on
$\ell^1(\mathbb{Z})$. -/
noncomputable def bdpProp (P : BilateralBDP) (t s : ℝ) :
    lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 :=
  ODE.strongLinearPropagator (generatorOp P) t s

/-- Kolmogorov forward state-probability solution `p(t) = U(t, 0) p₀` at time `t`. -/
noncomputable def bdpProb (P : BilateralBDP) (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (t : ℝ) :
    lp (fun _ : ℤ ↦ ℝ) 1 :=
  bdpProp P t 0 p₀

/-- Definitional unfolding of `bdpProp`. -/
theorem bdpProp_def (P : BilateralBDP) (t s : ℝ) :
    bdpProp P t s = ODE.strongLinearPropagator (generatorOp P) t s := by rfl

/-- Definitional unfolding of `bdpProb`. -/
theorem bdpProb_def (P : BilateralBDP) (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) (t : ℝ) :
    bdpProb P p₀ t = bdpProp P t 0 p₀ := by rfl

/-- Identity propagator at equal times: `bdpProp P t t = 1`. -/
@[simp]
theorem bdpProp_self (P : BilateralBDP) (t : ℝ) : bdpProp P t t = 1 :=
  ODE.strongLinearPropagator_self (generatorOp P) t

/-- Initial condition at `t = 0`: `bdpProb P p₀ 0 = p₀`. -/
@[simp]
theorem bdpProb_zero (P : BilateralBDP) (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) : bdpProb P p₀ 0 = p₀ := by
  simp [bdpProb_def]

/-- Chapman--Kolmogorov cocycle identity: `U(t, s) ∘ U(s, r) = U(t, r)` for `r, s, t ≥ 0`. -/
theorem bdpProp_comp (P : BilateralBDP) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    bdpProp P t s ∘L bdpProp P s r = bdpProp P t r := by
  let M : ℝ := max (max r s) t
  have hM : 0 ≤ M := hr.trans (le_trans (le_max_left r s) (le_max_left _ t))
  have hrM : r ∈ Icc 0 M := ⟨hr, (le_max_left r s).trans (le_max_left _ t)⟩
  have hsM : s ∈ Icc 0 M := ⟨hs, (le_max_right r s).trans (le_max_left _ t)⟩
  have htM : t ∈ Icc 0 M := ⟨ht, le_max_right _ t⟩
  exact ODE.strongLinearPropagator_comp
    (isStronglyIntegrableLinearOn_generatorOp P le_rfl hM) hrM hsM htM

/-- Volterra integral form of the Kolmogorov forward equation for `bdpProp P t s x`. -/
theorem bdpProp_apply_eq_add_intervalIntegral (P : BilateralBDP) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    bdpProp P t s x = x + ∫ τ in s..t, generatorOp P τ (bdpProp P τ s x) := by
  let M : ℝ := max s t
  have hM : 0 ≤ M := hs.trans (le_max_left s t)
  exact ODE.strongLinearPropagator_apply_eq_add_intervalIntegral
    (isStronglyIntegrableLinearOn_generatorOp P le_rfl hM)
    ⟨hs, le_max_left s t⟩ x t ⟨ht, le_max_right s t⟩

/-- Volterra integral form of the Kolmogorov forward equation for `bdpProb P p₀ t`. -/
theorem bdpProb_eq_add_intervalIntegral (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    bdpProb P p₀ t = p₀ + ∫ τ in (0 : ℝ)..t, generatorOp P τ (bdpProb P p₀ τ) :=
  bdpProp_apply_eq_add_intervalIntegral P le_rfl ht p₀

/-- Continuity of `t ↦ bdpProp P t s x` on `[0, ∞)` for `0 ≤ s`. -/
theorem continuousOn_bdpProp_apply (P : BilateralBDP) {s : ℝ} (hs : 0 ≤ s)
    (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    ContinuousOn (fun t ↦ bdpProp P t s x) (Ici 0) := by
  intro t₀ ht₀
  let M : ℝ := max s (t₀ + 1)
  have hM : 0 ≤ M := hs.trans (le_max_left s _)
  have hc : ContinuousOn (fun t ↦ bdpProp P t s x) (Icc 0 M) :=
    ODE.continuousOn_strongLinearPropagator_apply
      (isStronglyIntegrableLinearOn_generatorOp P le_rfl hM) ⟨hs, le_max_left s _⟩ x
  have ht₀_M : t₀ ∈ Icc 0 M := ⟨ht₀, (by linarith : t₀ ≤ t₀ + 1).trans (le_max_right s _)⟩
  have hnhds : Icc 0 M ∈ 𝓝[Ici 0] t₀ :=
    mem_nhdsWithin.2 ⟨Iio (t₀ + 1), isOpen_Iio, by simp, fun u hu ↦
      ⟨hu.2, hu.1.le.trans (le_max_right s _)⟩⟩
  exact (hc t₀ ht₀_M).mono_left (nhdsWithin_le_iff.mpr hnhds)

/-- Continuity of `bdpProb P p₀` on `[0, ∞)`. -/
theorem continuousOn_bdpProb (P : BilateralBDP) (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    ContinuousOn (bdpProb P p₀) (Ici 0) :=
  continuousOn_bdpProp_apply P le_rfl p₀

/-- Absolute continuity of `bdpProb P p₀` on `[a, b]` for `0 ≤ a ≤ b`. -/
theorem absolutelyContinuousOnInterval_bdpProb (P : BilateralBDP) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    AbsolutelyContinuousOnInterval (bdpProb P p₀) a b :=
  (ODE.absolutelyContinuousOnInterval_strongLinearPropagator_apply
    (isStronglyIntegrableLinearOn_generatorOp P le_rfl (ha.trans hab))
    ⟨le_rfl, ha.trans hab⟩ p₀).mono (by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
      exact Icc_subset_Icc_left ha)

/-- Almost-everywhere Kolmogorov forward ODE for `bdpProb P p₀` on `[a, b]` (`0 ≤ a ≤ b`). -/
theorem ae_hasDerivAt_bdpProb (P : BilateralBDP) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (bdpProb P p₀) (generatorOp P t (bdpProb P p₀ t)) t :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ha)
    (ODE.ae_hasDerivAt_strongLinearPropagator_apply
      (isStronglyIntegrableLinearOn_generatorOp P le_rfl (ha.trans hab))
      ⟨le_rfl, ha.trans hab⟩ p₀)

/-- Uniqueness of continuous integral solutions to the Kolmogorov forward equation on `[0, T]`. -/
theorem eq_bdpProb_of_eq_add_intervalIntegral (P : BilateralBDP)
    {z : ℝ → lp (fun _ : ℤ ↦ ℝ) 1} {T : ℝ}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_int : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ τ in (0 : ℝ)..t, generatorOp P τ (z τ)) :
    ∀ t ∈ Icc 0 T, z t = bdpProb P (z 0) t := by
  intro t ht
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hA : ODE.IsStronglyIntegrableLinearOn (generatorOp P) (min 0 t) (max 0 t)
      (fun _ ↦ 4 * P.delta) := by
    rw [min_eq_left ht.1, max_eq_right ht.1]
    exact isStronglyIntegrableLinearOn_generatorOp P le_rfl ht.1
  exact ODE.eq_strongLinearPropagator_apply hA (hz_cont.mono hsub) fun r hr ↦
    hz_int r (hsub hr)

/-- Uniqueness of AC + a.e. differentiable solutions to the Kolmogorov forward equation on
`[0, T]`. -/
theorem eq_bdpProb_of_ae_hasDerivAt (P : BilateralBDP)
    {z : ℝ → lp (fun _ : ℤ ↦ ℝ) 1} {T : ℝ} (hT : 0 ≤ T)
    (hz_ac : AbsolutelyContinuousOnInterval z 0 T)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt z (generatorOp P t (z t)) t) :
    ∀ t ∈ Icc 0 T, z t = bdpProb P (z 0) t := by
  intro t ht
  have hsub_icc : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rwa [uIcc_of_le hT]
  have hA : ODE.IsStronglyIntegrableLinearOn (generatorOp P) (min 0 t) (max 0 t)
      (fun _ ↦ 4 * P.delta) := by
    rw [min_eq_left ht.1, max_eq_right ht.1]
    exact isStronglyIntegrableLinearOn_generatorOp P le_rfl ht.1
  exact ODE.eq_strongLinearPropagator_apply_of_ae_hasDerivAt hA (hz_ac.mono hsub)
    (ae_restrict_of_ae_restrict_of_subset hsub_icc hz_deriv)

/-- Continuity of `t ↦ generatorOp P t x` on `[0, ∞)` when the intensities are continuous on
`[0, ∞)`. -/
theorem continuousOn_generatorOp_apply (P : BilateralBDP)
    (hlam : ∀ i : ℤ, ContinuousOn (fun t ↦ P.lam t i) (Ici 0))
    (hmu : ∀ i : ℤ, ContinuousOn (fun t ↦ P.mu t i) (Ici 0))
    (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    ContinuousOn (fun t ↦ generatorOp P t x) (Ici 0) := by
  have hsingle : ∀ j : ℤ, ContinuousOn (fun t ↦ generatorOp P t (lp.single 1 j 1)) (Ici 0) := by
    intro j
    have hc : ContinuousOn
        (fun t ↦ (-(P.lam t j + P.mu t j)) • lp.single (E := fun _ : ℤ ↦ ℝ) 1 j 1 +
          (P.lam t j) • lp.single (E := fun _ : ℤ ↦ ℝ) 1 (j + 1) 1 +
          (P.mu t j) • lp.single (E := fun _ : ℤ ↦ ℝ) 1 (j - 1) 1) (Ici 0) :=
      ((((hlam j).add (hmu j)).neg.smul continuousOn_const).add
        ((hlam j).smul continuousOn_const)).add ((hmu j).smul continuousOn_const)
    exact hc.congr fun t ht ↦ generatorOp_single_one_eq_of_nonneg P ht j
  have hhas : Tendsto (fun s : Finset ℤ ↦ ∑ j ∈ s, lp.single (E := fun _ : ℤ ↦ ℝ) 1 j (x j))
      atTop (𝓝 x) :=
    lp.hasSum_single ENNReal.one_ne_top x
  intro t₀ ht₀
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let M : ℝ := 4 * P.delta + 1
  have hM : 0 < M := by dsimp [M]; linarith [P.delta_nonneg]
  have hball : Metric.ball x (ε / (3 * M)) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (by positivity)
  obtain ⟨S, hS⟩ := (hhas.eventually hball).exists
  let y : lp (fun _ : ℤ ↦ ℝ) 1 := ∑ j ∈ S, lp.single (E := fun _ : ℤ ↦ ℝ) 1 j (x j)
  have hxy : 4 * P.delta * ‖x - y‖ < ε / 3 := by
    have hdist : ‖x - y‖ < ε / (3 * M) := by simpa [y, dist_comm, dist_eq_norm] using hS
    calc 4 * P.delta * ‖x - y‖
        ≤ M * ‖x - y‖ := by
          gcongr
          dsimp [M]; linarith
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hdist hM
      _ = ε / 3 := by field_simp [hM.ne']
  have hy_cont : ContinuousOn (fun t ↦ generatorOp P t y) (Ici 0) := by
    have heq : (fun t ↦ generatorOp P t y) =
        fun t ↦ ∑ j ∈ S, x j • generatorOp P t (lp.single 1 j 1) := by
      funext t
      dsimp only [y]
      rw [map_sum (generatorOp P t)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← (generatorOp P t).map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [heq]
    clear heq y hxy hS
    induction S using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert j s hjs ih =>
      have hterm : ContinuousOn (fun t ↦ x j • generatorOp P t (lp.single 1 j 1)) (Ici 0) :=
        (hsingle j).const_smul (x j)
      exact (hterm.add ih).congr fun t _ ↦ by rw [Finset.sum_insert hjs, Pi.add_apply]
  have hy_ev : ∀ᶠ t in 𝓝[Ici 0] t₀, dist (generatorOp P t y) (generatorOp P t₀ y) < ε / 3 :=
    (Metric.tendsto_nhds.mp (hy_cont t₀ ht₀)) (ε / 3) (by positivity)
  filter_upwards [hy_ev, self_mem_nhdsWithin] with t hty ht
  have h1 : ‖generatorOp P t (x - y)‖ ≤ 4 * P.delta * ‖x - y‖ :=
    ((generatorOp P t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_generatorOp_le P ht) (norm_nonneg _))
  have h2 : ‖generatorOp P t₀ (y - x)‖ ≤ 4 * P.delta * ‖x - y‖ := by
    rw [← neg_sub x y, map_neg, norm_neg]
    exact ((generatorOp P t₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_generatorOp_le P ht₀) (norm_nonneg _))
  have h3 : ‖generatorOp P t y - generatorOp P t₀ y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hty
  have hsplit : generatorOp P t x - generatorOp P t₀ x =
      generatorOp P t (x - y) + (generatorOp P t y - generatorOp P t₀ y) +
        generatorOp P t₀ (y - x) := by
    simp only [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  calc ‖generatorOp P t (x - y) + (generatorOp P t y - generatorOp P t₀ y) +
          generatorOp P t₀ (y - x)‖
      ≤ ‖generatorOp P t (x - y) + (generatorOp P t y - generatorOp P t₀ y)‖ +
          ‖generatorOp P t₀ (y - x)‖ := norm_add_le _ _
    _ ≤ (‖generatorOp P t (x - y)‖ + ‖generatorOp P t y - generatorOp P t₀ y‖) +
          ‖generatorOp P t₀ (y - x)‖ := (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma continuousOn_generatorOp_bdpProb (P : BilateralBDP)
    (hlam : ∀ i : ℤ, ContinuousOn (fun t ↦ P.lam t i) (Ici 0))
    (hmu : ∀ i : ℤ, ContinuousOn (fun t ↦ P.mu t i) (Ici 0))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    ContinuousOn (fun t ↦ generatorOp P t (bdpProb P p₀ t)) (Ici 0) := by
  intro t₀ ht₀
  let F : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun t ↦ generatorOp P t (bdpProb P p₀ t)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (g := fun t ↦ (4 * P.delta) * ‖bdpProb P p₀ t - bdpProb P p₀ t₀‖ +
      ‖generatorOp P t (bdpProb P p₀ t₀) - generatorOp P t₀ (bdpProb P p₀ t₀)‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hdiff : F t - F t₀ = generatorOp P t (bdpProb P p₀ t - bdpProb P p₀ t₀) +
        (generatorOp P t (bdpProb P p₀ t₀) - generatorOp P t₀ (bdpProb P p₀ t₀)) := by
      dsimp only [F]
      rw [map_sub]
      abel
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact ((generatorOp P t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_generatorOp_le P ht) (norm_nonneg _))
  · have ht1 : Tendsto (fun t ↦ (4 * P.delta) * ‖bdpProb P p₀ t - bdpProb P p₀ t₀‖)
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        ((continuousOn_bdpProb P p₀ t₀ ht₀).sub_const (bdpProb P p₀ t₀)).norm.const_mul
          (4 * P.delta)
    have ht2 : Tendsto
        (fun t ↦ ‖generatorOp P t (bdpProb P p₀ t₀) - generatorOp P t₀ (bdpProb P p₀ t₀)‖)
        (𝓝[Ici 0] t₀) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((continuousOn_generatorOp_apply P hlam hmu (bdpProb P p₀ t₀) t₀ ht₀).sub_const
          (generatorOp P t₀ (bdpProb P p₀ t₀))).norm
    simpa only [add_zero] using ht1.add ht2

/-- Pointwise classical derivative of `bdpProb P p₀` on `(0, ∞)` when `lam` and `mu` are
continuous on `[0, ∞)`. -/
theorem hasDerivAt_bdpProb (P : BilateralBDP)
    (hlam : ∀ i : ℤ, ContinuousOn (fun t ↦ P.lam t i) (Ici 0))
    (hmu : ∀ i : ℤ, ContinuousOn (fun t ↦ P.mu t i) (Ici 0))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bdpProb P p₀) (generatorOp P t (bdpProb P p₀ t)) t := by
  let F : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun τ ↦ generatorOp P τ (bdpProb P p₀ τ)
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_generatorOp_bdpProb P hlam hmu p₀
  have hF_int : IntervalIntegrable F volume 0 t :=
    (hF_cont.mono (Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht.le
  have hF_sm : StronglyMeasurableAtFilter F (𝓝 t) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hF_cont.mono Ioi_subset_Ici_self) t ht
  have hF_ct : ContinuousAt F t := hF_cont.continuousAt (Ici_mem_nhds ht)
  have hd : HasDerivAt (fun r ↦ p₀ + ∫ τ in (0 : ℝ)..r, F τ) (F t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right hF_int hF_sm hF_ct).const_add p₀
  have hev : (fun r ↦ p₀ + ∫ τ in (0 : ℝ)..r, F τ) =ᶠ[𝓝 t] bdpProb P p₀ := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact (bdpProb_eq_add_intervalIntegral P hr.le p₀).symm
  exact hd.congr_of_eventuallyEq hev.symm

/-- Pointwise right/within derivative of `bdpProb P p₀` on `[0, ∞)` when `lam` and `mu` are
continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_bdpProb (P : BilateralBDP)
    (hlam : ∀ i : ℤ, ContinuousOn (fun t ↦ P.lam t i) (Ici 0))
    (hmu : ∀ i : ℤ, ContinuousOn (fun t ↦ P.mu t i) (Ici 0))
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (bdpProb P p₀) (generatorOp P t (bdpProb P p₀ t)) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · let F : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun τ ↦ generatorOp P τ (bdpProb P p₀ τ)
    have hF_cont : ContinuousOn F (Ici 0) := continuousOn_generatorOp_bdpProb P hlam hmu p₀
    have hF_int : IntervalIntegrable F volume 0 0 := IntervalIntegrable.refl
    have hF_sm : StronglyMeasurableAtFilter F (𝓝[>] 0) :=
      ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin
        (hF_cont.mono Ioi_subset_Ici_self) measurableSet_Ioi 0
    have hF_ct : ContinuousWithinAt F (Ioi 0) 0 :=
      (hF_cont 0 le_rfl).mono Ioi_subset_Ici_self
    have hd : HasDerivWithinAt (fun r ↦ p₀ + ∫ τ in (0 : ℝ)..r, F τ) (F 0) (Ici 0) 0 := by
      simpa using (intervalIntegral.integral_hasDerivWithinAt_right
        hF_int hF_sm hF_ct).const_add p₀
    have hev : (fun r ↦ p₀ + ∫ τ in (0 : ℝ)..r, F τ) =ᶠ[𝓝[Ici 0] 0] bdpProb P p₀ := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (bdpProb_eq_add_intervalIntegral P hr p₀).symm
    exact hd.congr_of_eventuallyEq hev.symm
      (by simp [bdpProb_eq_add_intervalIntegral P le_rfl p₀])
  · exact (hasDerivAt_bdpProb P hlam hmu p₀ hpos).hasDerivWithinAt

/-- **$\ell^1$ contraction of the Kolmogorov forward propagator**: `‖U(t, s)‖ ≤ 1` for
`0 ≤ s ≤ t`. -/
theorem norm_bdpProp_le_one (P : BilateralBDP) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖bdpProp P t s‖ ≤ 1 := by
  have hlog : ∀ᵐ τ ∂volume.restrict (Icc s t), (generatorOp P τ).logNorm ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact logNorm_generatorOp_le_zero P (hs.trans hτ.1)
  have hbd := ODE.norm_strongLinearPropagator_le_exp_integral
    (isStronglyIntegrableLinearOn_generatorOp P hs hst)
    (intervalIntegrable_const (c := (0 : ℝ))) hlog
  simpa [bdpProp_def] using hbd

/-- Norm contraction on individual vectors: `‖bdpProp P t s x‖ ≤ ‖x‖` for `0 ≤ s ≤ t`. -/
theorem norm_bdpProp_apply_le (P : BilateralBDP) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖bdpProp P t s x‖ ≤ ‖x‖ :=
  ((bdpProp P t s).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right (norm_bdpProp_le_one P hs hst) (norm_nonneg x)).trans_eq
      (one_mul _))

/-- **$\ell^1$ nonexpansiveness of the forward evolution**:
`‖p(t) - q(t)‖ ≤ ‖p₀ - q₀‖` for `0 ≤ t`. -/
theorem norm_bdpProb_sub_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) :
    ‖bdpProb P p₁ t - bdpProb P p₂ t‖ ≤ ‖p₁ - p₂‖ := by
  rw [bdpProb_def, bdpProb_def, ← map_sub]
  exact norm_bdpProp_apply_le P le_rfl ht (p₁ - p₂)

/-- **Mass conservation under `bdpProp`**: `∑' i, (U(t, s) x)_i = ∑' i, x_i` for `0 ≤ s ≤ t`. -/
theorem lpOneSumCLM_bdpProp (P : BilateralBDP) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneSumCLM ℤ (bdpProp P t s x) = lpOneSumCLM ℤ x := by
  let M : ℝ := max s t
  have hM : 0 ≤ M := hs.trans (le_max_left s t)
  have hA := isStronglyIntegrableLinearOn_generatorOp P le_rfl hM
  have hsM : s ∈ Icc 0 M := ⟨hs, le_max_left s t⟩
  have hcont := ODE.continuousOn_strongLinearPropagator_apply hA hsM x
  have hint_on : IntegrableOn (fun τ ↦ generatorOp P τ (bdpProp P τ s x)) (Icc 0 M) :=
    hA.isCaratheodoryLipschitzOn.integrableOn_comp hcont
  have hiv : IntervalIntegrable (fun τ ↦ generatorOp P τ (bdpProp P τ s x)) volume s t := by
    rcases le_total s t with hst | hts
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
        (hint_on.mono_set (Icc_subset_Icc hs (le_max_right s t)))
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
        (hint_on.mono_set (Icc_subset_Icc ht (le_max_left s t)))).symm
  rw [bdpProp_apply_eq_add_intervalIntegral P hs ht x, map_add,
    ← (lpOneSumCLM ℤ).intervalIntegral_comp_comm hiv]
  have hzero : (∫ τ in s..t, lpOneSumCLM ℤ (generatorOp P τ (bdpProp P τ s x))) = 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := t)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    have hτ_nn : 0 ≤ τ := by
      rcases le_total s t with hst | hts
      · rw [uIoc_of_le hst] at hτ; exact hs.trans hτ.1.le
      · rw [uIoc_comm, uIoc_of_le hts] at hτ; exact ht.trans hτ.1.le
    exact lpOneSumCLM_generatorOp P hτ_nn _
  rw [hzero, add_zero]

/-- **Mass conservation under `bdpProb`**: `∑' i, (bdpProb P p₀ t)_i = ∑' i, p₀_i` for `0 ≤ t`.
-/
theorem lpOneSumCLM_bdpProb (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (p₀ : lp (fun _ : ℤ ↦ ℝ) 1) :
    lpOneSumCLM ℤ (bdpProb P p₀ t) = lpOneSumCLM ℤ p₀ :=
  lpOneSumCLM_bdpProp P le_rfl ht p₀

/-- **Positivity preservation**: if `0 ≤ x i` for all `i : ℤ` and `0 ≤ s ≤ t`, then
`0 ≤ bdpProp P t s x i` for all `i : ℤ`. -/
theorem bdpProp_nonneg (P : BilateralBDP) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {x : lp (fun _ : ℤ ↦ ℝ) 1} (hx : ∀ i : ℤ, 0 ≤ x i) (i : ℤ) :
    0 ≤ bdpProp P t s x i := by
  let y : lp (fun _ : ℤ ↦ ℝ) 1 := bdpProp P t s x
  have hy_sum_abs : Summable fun j : ℤ ↦ |y j| := lpOne_summable_abs y
  have hy_sum : Summable (⇑y) := lpOne_summable y
  have hdiff_sum : Summable fun j : ℤ ↦ |y j| - y j := hy_sum_abs.sub hy_sum
  have hdiff_le : ∑' j : ℤ, (|y j| - y j) ≤ 0 := by
    rw [hy_sum_abs.tsum_sub hy_sum, ← lpOne_norm_eq_tsum y]
    have hnorm_y : ‖y‖ ≤ ‖x‖ := norm_bdpProp_apply_le P hs hst x
    have hsum_y : ∑' j : ℤ, y j = ∑' j : ℤ, x j := by
      simpa only [lpOneSumCLM_apply] using lpOneSumCLM_bdpProp P hs (hs.trans hst) x
    rw [hsum_y, ← lpOne_norm_eq_tsum_of_nonneg x hx]
    linarith
  have hterm_le : |y i| - y i ≤ 0 := by
    have h1 := hdiff_sum.sum_le_tsum ({i} : Finset ℤ) fun j _ ↦ sub_nonneg.mpr (le_abs_self (y j))
    simp only [Finset.sum_singleton] at h1
    exact h1.trans hdiff_le
  exact (abs_nonneg (y i)).trans (sub_nonpos.mp hterm_le)

/-- **Positivity preservation for `bdpProb`**: `0 ≤ bdpProb P p₀ t i` for `0 ≤ t`. -/
theorem bdpProb_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    {p₀ : lp (fun _ : ℤ ↦ ℝ) 1} (hp₀ : ∀ i : ℤ, 0 ≤ p₀ i) (i : ℤ) :
    0 ≤ bdpProb P p₀ t i :=
  bdpProp_nonneg P le_rfl ht hp₀ i

/-- **Probability-simplex invariance under `bdpProp`**: if `0 ≤ s ≤ t` and `p` is a probability
vector, then `bdpProp P t s p` is a probability vector. -/
theorem isProbVec_bdpProp (P : BilateralBDP) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {p : lp (fun _ : ℤ ↦ ℝ) 1} (hp : IsProbVec p) :
    IsProbVec (bdpProp P t s p) := by
  refine ⟨bdpProp_nonneg P hs hst hp.nonneg, ?_⟩
  simpa only [lpOneSumCLM_apply, hp.tsum_eq_one] using lpOneSumCLM_bdpProp P hs (hs.trans hst) p

/-- **Probability-simplex invariance under `bdpProb`**: if `0 ≤ t` and `p₀` is a probability
vector, then `bdpProb P p₀ t` is a probability vector. -/
theorem isProbVec_bdpProb (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    {p₀ : lp (fun _ : ℤ ↦ ℝ) 1} (hp₀ : IsProbVec p₀) :
    IsProbVec (bdpProb P p₀ t) :=
  isProbVec_bdpProp P le_rfl ht hp₀

/-! ### Section 5: Non-vacuity witness -/

/-- Homogeneous symmetric unit bilateral birth-and-death process (`λ_i(t) = μ_i(t) = 1`, `Δ = 1`).
-/
def symmetricUnitBDP : BilateralBDP :=
  BilateralBDP.ofContinuous
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1
    (fun _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ zero_le_one)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) zero_le_one
    (fun _ ↦ continuousOn_const) (fun _ ↦ continuousOn_const)

@[simp]
theorem symmetricUnitBDP_lam (t : ℝ) (i : ℤ) : symmetricUnitBDP.lam t i = 1 := by rfl

@[simp]
theorem symmetricUnitBDP_mu (t : ℝ) (i : ℤ) : symmetricUnitBDP.mu t i = 1 := by rfl

@[simp]
theorem symmetricUnitBDP_delta : symmetricUnitBDP.delta = 1 := by rfl

/-- **Non-vacuity sanity witness**: on `symmetricUnitBDP` started from the Dirac mass at `0`,
`bdpProb symmetricUnitBDP (lp.single 1 0 1) 1` is a probability vector and
`‖generatorOp symmetricUnitBDP 0‖ = 4`. -/
theorem symmetricUnitBDP_witness :
    let p₀ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 0 1
    IsProbVec (bdpProb symmetricUnitBDP p₀ 1) ∧
      ‖generatorOp symmetricUnitBDP 0‖ = 4 := by
  intro p₀
  refine ⟨isProbVec_bdpProb symmetricUnitBDP zero_le_one (isProbVec_single 0), ?_⟩
  rw [norm_generatorOp_eq symmetricUnitBDP le_rfl]
  simp [ciSup_const]
  norm_num

end Propagator

end Papers.arxiv_2110_02191
