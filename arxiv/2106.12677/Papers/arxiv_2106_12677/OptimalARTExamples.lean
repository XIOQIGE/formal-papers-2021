module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.OptimalART

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Explicit ART Optimal Estimator (`Theorem \ref{qoptHH}`), Eq. `(\ref{Delta})`, and `k = m + d`

Formalization under standard Lean axioms of:
* `Eq. (\ref{Delta})` (`haart_infection_opt_arxiv.tex` L514–522) and `Theorem \ref{qoptHH}`
  (L495–556) for the 8-parameter ART treatment-effect model `exART8Gamma`, together with the
  3-parameter row-deletion submodel `exART3Gamma` and combined preliminary-nuisance optimality
  (`Theorem \ref{prelest}` + `Theorem \ref{qoptHH2}`).
* §6.4 (`haart_infection_opt_arxiv.tex` L582–600): single-lag `k = m + d` (e.g. `d = 12`)
  optimal and working-identity preliminary estimators `qOptSingleLag` and `qWorkingSingleLag`.

## Main declarations

* `deltaVecART8`, `deltaVecLinearFn_exART8_eq_Delta`, `measurable_exART8Features`,
  `exART8Features_bdd`, `qOptART8`, `qoptHH_optimality_eq`, `qoptHH_sandwichVar_le`,
  `qoptHH_exART3_submodel`, `theorem_prelest_optimal_asymptotic_normal`.
* `IsSingleLagWeight`, `condVarHAt`, `qOptSingleLag`, `measurable_qOptSingleLag`,
  `qOptSingleLag_bdd`, `singleLag_optimality_eq`, `singleLag_sandwichVar_le`,
  `qWorkingSingleLag`, `singleLag_workingIdentity_eq`, `singleLag_workingIdentity_unbiased`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix Kronecker

namespace Papers.arxiv_2106_12677

/-! ### 1. 8-Parameter ART Model, Eq. `(\ref{Delta})`, and `Theorem \ref{qoptHH}` -/
section ARTModelAndDelta
variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Explicit 8-row score contrast vector `\vec{\Delta}_m(k)` of `Eq. (\ref{Delta})`
(`haart_infection_opt_arxiv.tex` L514–522) for the 8-parameter ART model. -/
def deltaVecART8 (P : Measure Ω) (lvl : Cov → ℝ) (m k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 8) :=
  let μ1 := sys.overlineAZero (m + 1)
  let Tr : Ω → ℝ := fun ω' ↦ (sys.treatedCount m k ω' : ℝ)
  let T : Ω → ℝ := fun ω' ↦ (sys.initTime ω' : ℝ)
  let lvlT : Ω → ℝ := fun ω' ↦ lvl (sys.L (sys.initTime ω') ω')
  let eTr := condExpOn μ1 (sys.sigmaL m) P Tr ω
  let d : ℝ := (k : ℝ) - (m : ℝ)
  let lv : ℝ := lvl (sys.L m ω)
  toLp 2 ![d - eTr,
    (m : ℝ) * d - condExpOn μ1 (sys.sigmaL m) P (fun ω' ↦ T ω' * Tr ω') ω,
    (m : ℝ) ^ 2 * d - condExpOn μ1 (sys.sigmaL m) P (fun ω' ↦ T ω' ^ 2 * Tr ω') ω,
    (k : ℝ) * (d - eTr),
    (k : ℝ) ^ 2 * (d - eTr),
    d ^ 2 - condExpOn μ1 (sys.sigmaL m) P (fun ω' ↦ Tr ω' ^ 2) ω,
    lv * d - condExpOn μ1 (sys.sigmaL m) P (fun ω' ↦ lvlT ω' * Tr ω') ω,
    lv - condExpOn μ1 (sys.sigmaL m) P (fun ω' ↦ lvlT ω' * boolInd (sys.A (k - 1) ω')) ω]

lemma measurable_exART8Features {lvl : Cov → ℝ} (hlvl : Measurable lvl) (m k : ℕ) :
    Measurable (exART8Features lvl m k) := by
  by_cases hmk : m < k
  · have hfn : exART8Features lvl m k = fun hl ↦ toLp 2 ![((k - m : ℕ) : ℝ),
        (m : ℝ) * ((k - m : ℕ) : ℝ), (m : ℝ) ^ 2 * ((k - m : ℕ) : ℝ),
        (k : ℝ) * ((k - m : ℕ) : ℝ), (k : ℝ) ^ 2 * ((k - m : ℕ) : ℝ),
        ((k - m : ℕ) : ℝ) ^ 2,
        lvl (hl ⟨m, Nat.lt_succ_self m⟩) * ((k - m : ℕ) : ℝ),
        lvl (hl ⟨m, Nat.lt_succ_self m⟩)] :=
      funext fun hl ↦ by simp only [exART8Features_def, ite_eq_left hmk]
    rw [hfn]
    refine (WithLp.measurable_toLp 2 (Fin 8 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hlv : Measurable fun hl : Fin (m + 1) → Cov ↦ lvl (hl ⟨m, Nat.lt_succ_self m⟩) :=
      hlvl.comp (measurable_pi_apply _)
    fin_cases i <;>
      first | exact measurable_const | exact hlv | exact hlv.mul measurable_const
  · have hfn : exART8Features lvl m k = fun _ ↦ 0 :=
      funext fun hl ↦ by simp only [exART8Features_def, ite_eq_right hmk]
    rw [hfn]; exact measurable_const

lemma exART8Features_bdd {P : Measure Ω} {lvl : Cov → ℝ}
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      |lvl (sys.L m ω)| ≤ C) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
        ‖exART8Features lvl m k (sys.histL m ω)‖ ≤ C := fun m hm k hmk hk ↦ by
  obtain ⟨Cl0, hCl⟩ := hlvl_bdd m hm
  let Cl := max Cl0 0
  let d : ℝ := ((k - m : ℕ) : ℝ)
  let M : ℝ := max (max d ((m : ℝ) * d)) (max ((m : ℝ) ^ 2 * d) (max ((k : ℝ) * d)
    (max ((k : ℝ) ^ 2 * d) (max (d ^ 2) (max (Cl * d) Cl)))))
  refine ⟨√((8 : ℝ) * M ^ 2), hCl.mono fun ω hω ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
  have hsum : ∑ i : Fin 8, ‖exART8Features lvl m k (sys.histL m ω) i‖ ^ 2 ≤
      ∑ _i : Fin 8, M ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, exART8Features_def, ite_eq_left hmk, WithLp.ofLp_toLp]
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    have hlv : |lvl (sys.histL m ω ⟨m, Nat.lt_succ_self m⟩)| ≤ Cl :=
      hω.trans (le_max_left _ _)
    have hM : ∀ x : ℝ, |x| ≤ M → x ^ 2 ≤ M ^ 2 := fun x hx ↦ by
      have h := abs_le.mp hx; nlinarith [abs_nonneg x]
    fin_cases i
    · refine hM _ ?_; change |d| ≤ M
      rw [abs_of_nonneg hd0]; exact le_max_of_le_left (le_max_left _ _)
    · refine hM _ ?_; change |(m : ℝ) * d| ≤ M
      rw [abs_of_nonneg (by positivity)]; exact le_max_of_le_left (le_max_right _ _)
    · refine hM _ ?_; change |(m : ℝ) ^ 2 * d| ≤ M
      rw [abs_of_nonneg (by positivity)]; exact le_max_of_le_right (le_max_left _ _)
    · refine hM _ ?_; change |(k : ℝ) * d| ≤ M
      rw [abs_of_nonneg (by positivity)]
      exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    · refine hM _ ?_; change |(k : ℝ) ^ 2 * d| ≤ M
      rw [abs_of_nonneg (by positivity)]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · refine hM _ ?_; change |d ^ 2| ≤ M
      rw [abs_of_nonneg (sq_nonneg _)]
      exact le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    · refine hM _ ?_; change |lvl (sys.histL m ω ⟨m, Nat.lt_succ_self m⟩) * d| ≤ M
      rw [abs_mul, abs_of_nonneg hd0]
      exact (mul_le_mul_of_nonneg_right hlv hd0).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
    · refine hM _ ?_; change |lvl (sys.histL m ω ⟨m, Nat.lt_succ_self m⟩)| ≤ M
      exact hlv.trans (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))
  exact hsum.trans_eq (by simp)

private lemma measurableSet_sigmaL_eq {m : ℕ} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[sys.sigmaL m] f) (hg : StronglyMeasurable[sys.sigmaL m] g) :
    MeasurableSet[sys.sigmaL m] {ω | f ω = g ω} := by
  rw [show {ω | f ω = g ω} = (fun ω ↦ f ω - g ω) ⁻¹' {(0 : ℝ)} from by
    ext ω; simp [sub_eq_zero]]
  exact (hf.measurable.sub hg.measurable) (measurableSet_singleton 0)

private lemma ae_restrict_overlineAZero_condExp_congr {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (hm : m ≤ K)
    (hp_lt_one : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), propensityCondExp sys P m ω < 1)
    {f g : Ω → ℝ}
    (hfg : f =ᵐ[P.restrict (sys.overlineAZero (m + 1))] g) :
    ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P f ω =
        condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P g ω :=
  sys.ae_restrict_overlineAZero_of_ae_restrict_succ hm hp_lt_one
    (measurableSet_sigmaL_eq sys (stronglyMeasurable_condExpOn _ _ _ _)
      (stronglyMeasurable_condExpOn _ _ _ _))
    (condExp_congr_ae hfg)

/-- Equivalence of `deltaVecLinearFn` for `exART8Features` and the explicit 8-row formula
`deltaVecART8` of `Eq. (\ref{Delta})` (`haart_infection_opt_arxiv.tex` L514–522) a.e. on
`\overline{A}_{m-1} = \overline{0}` when `p(m) < 1` a.e. -/
theorem deltaVecLinearFn_exART8_eq_Delta {P : Measure Ω} [IsFiniteMeasure P] (lvl : Cov → ℝ)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1) :
    ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      deltaVecLinearFn sys P (exART8Features lvl) m k (sys.histL m ω) =
        deltaVecART8 sys P lvl m k ω := by
  let μ1 := P.restrict (sys.overlineAZero (m + 1))
  let Tr : Ω → ℝ := fun ω' ↦ (sys.treatedCount m k ω' : ℝ)
  let T : Ω → ℝ := fun ω' ↦ (sys.initTime ω' : ℝ)
  let lvlT : Ω → ℝ := fun ω' ↦ lvl (sys.L (sys.initTime ω') ω')
  have hTr_mem : ∀ {ω' : Ω}, ω' ∈ sys.overlineAZero (m + 1) →
      (if sys.initTime ω' < k then ((k - sys.initTime ω' : ℕ) : ℝ) else 0) = Tr ω' :=
    fun {ω'} hmem ↦ by
      have hm1 : m + 1 ≤ sys.initTime ω' :=
        (sys.mem_overlineAZero_iff_le_initTime (by omega)).mp hmem
      have htc := sys.treatedCount_eq_sub_of_le_initTime (m := m) (by omega) hk (ω := ω')
      dsimp only [Tr]; rw [htc]; split_ifs <;> simp
  have hreal : ∀ {ω' : Ω} (j : Fin 8), ω' ∈ sys.overlineAZero (m + 1) →
      realizedLinearFeature sys (exART8Features lvl) k ω' j =
        (match j with
        | 0 => Tr ω'
        | 1 => T ω' * Tr ω'
        | 2 => T ω' ^ 2 * Tr ω'
        | 3 => (k : ℝ) * Tr ω'
        | 4 => (k : ℝ) ^ 2 * Tr ω'
        | 5 => Tr ω' ^ 2
        | 6 => lvlT ω' * Tr ω'
        | 7 => lvlT ω' * boolInd (sys.A (k - 1) ω')) := fun {ω'} j hmem ↦ by
    have htr := hTr_mem hmem
    rw [realizedLinearFeature_def]
    by_cases hTk : sys.initTime ω' < k
    · rw [ite_eq_left hTk, exART8Features_def, ite_eq_left hTk, WithLp.ofLp_toLp]
      have hT_lt : sys.initTime ω' < sys.initTime ω' + 1 := Nat.lt_succ_self _
      have hlvl_eq : lvl (sys.histL (sys.initTime ω') ω' ⟨sys.initTime ω', hT_lt⟩) = lvlT ω' := rfl
      have hTr_val : Tr ω' = ((k - sys.initTime ω' : ℕ) : ℝ) := by
        simpa [hTk] using htr.symm
      have hA : sys.A (k - 1) ω' = true :=
        (sys.A_eq_true_iff_initTime_le (by omega)).mpr (by omega)
      fin_cases j
      all_goals dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact hTr_val.symm
      · rw [hTr_val]; rfl
      · rw [hTr_val]; rfl
      · rw [hTr_val]; rfl
      · rw [hTr_val]; rfl
      · rw [hTr_val]; rfl
      · rw [hTr_val, hlvl_eq]; rfl
      · rw [hlvl_eq, hA, boolInd_true, mul_one]; rfl
    · rw [ite_eq_right hTk, PiLp.zero_apply]
      have hTr_val : Tr ω' = 0 := by simpa [hTk] using htr.symm
      have hA : sys.A (k - 1) ω' = false := Bool.eq_false_iff.mpr fun ht ↦
        hTk (Nat.lt_of_le_of_lt ((sys.A_eq_true_iff_initTime_le (by omega)).mp ht) (by omega))
      fin_cases j <;> simp [hTr_val, hA, boolInd_false]
  have hae_coord : ∀ j : Fin 8, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
          (fun ω' ↦ realizedLinearFeature sys (exART8Features lvl) k ω' j) ω =
        condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
          (fun ω' ↦ match j with
            | 0 => Tr ω'
            | 1 => T ω' * Tr ω'
            | 2 => T ω' ^ 2 * Tr ω'
            | 3 => (k : ℝ) * Tr ω'
            | 4 => (k : ℝ) ^ 2 * Tr ω'
            | 5 => Tr ω' ^ 2
            | 6 => lvlT ω' * Tr ω'
            | 7 => lvlT ω' * boolInd (sys.A (k - 1) ω')) ω := fun j ↦
    ae_restrict_overlineAZero_condExp_congr sys hm (hp_lt_one m hm)
      (ae_restrict_of_forall_mem (measurableSet_overlineAZero sys (m + 1)) fun ω' hω' ↦
        hreal j hω')
  have hsmul1 : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P (fun ω' ↦ (k : ℝ) * Tr ω') ω =
        (k : ℝ) * condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Tr ω :=
    sys.ae_restrict_overlineAZero_of_ae_restrict_succ hm (hp_lt_one m hm)
      (measurableSet_sigmaL_eq sys (stronglyMeasurable_condExpOn _ _ _ _)
        ((stronglyMeasurable_condExpOn _ _ _ _).const_mul (k : ℝ)))
      (condExp_smul (k : ℝ) Tr (sys.sigmaL m))
  have hsmul2 : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P (fun ω' ↦ (k : ℝ) ^ 2 * Tr ω') ω =
        (k : ℝ) ^ 2 * condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Tr ω :=
    sys.ae_restrict_overlineAZero_of_ae_restrict_succ hm (hp_lt_one m hm)
      (measurableSet_sigmaL_eq sys (stronglyMeasurable_condExpOn _ _ _ _)
        ((stronglyMeasurable_condExpOn _ _ _ _).const_mul ((k : ℝ) ^ 2)))
      (condExp_smul ((k : ℝ) ^ 2) Tr (sys.sigmaL m))
  filter_upwards [Filter.eventually_all.mpr hae_coord, hsmul1, hsmul2] with ω hj hs1 hs2
  apply PiLp.ext fun j ↦ ?_
  rw [deltaVecLinearFn_apply, hj j]
  have hd : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk.le
  rw [exART8Features_def]
  dsimp only [deltaVecART8]
  rw [ite_eq_left hmk]
  fin_cases j
  all_goals dsimp only [WithLp.ofLp_toLp]
  · rw [hd]; rfl
  · rw [hd]; rfl
  · rw [hd]; rfl
  · rw [hs1, hd]
    change (k : ℝ) * ((k : ℝ) - (m : ℝ)) -
        (k : ℝ) * condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Tr ω =
      (k : ℝ) * ((k : ℝ) - (m : ℝ) -
        condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Tr ω)
    ring
  · rw [hs2, hd]
    change (k : ℝ) ^ 2 * ((k : ℝ) - (m : ℝ)) -
        (k : ℝ) ^ 2 * condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Tr ω =
      (k : ℝ) ^ 2 * ((k : ℝ) - (m : ℝ) -
        condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Tr ω)
    ring
  · rw [hd]; rfl
  · rw [hd]; rfl
  · rfl

/-- Optimal weight function `q^{opt}` for the 8-parameter ART model (`Theorem \ref{qoptHH}`). -/
def qOptART8 (P : Measure Ω) (lvl : Cov → ℝ) (ψStar : EuclideanSpace ℝ (Fin 8)) :
    WeightFn 8 Cov :=
  qOptLinear sys P (mimickingHParam sys (exART8Gamma lvl) ψStar) (exART8Features lvl)

/-- Orthogonality optimality criterion (`Eq. (\ref{opteqn})`) for the 8-parameter ART model
(`Theorem \ref{qoptHH}`). -/
theorem qoptHH_optimality_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {lvl : Cov → ℝ} {q : WeightFn 8 Cov} {pMod : PropensityFn Cov}
    {ψStar : EuclideanSpace ℝ (Fin 8)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (exART8Gamma lvl) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (exART8Gamma lvl) ψStar))
    (hlvl_meas : Measurable lvl)
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), |lvl (sys.L m ω)| ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys (exART8Gamma lvl) ψStar) m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (exART8Gamma lvl) ψStar k) 2 P) :
    estGStarCrossMatrix sys P (exART8Gamma lvl) pMod q
        (fun m k hl ↦ -qOptART8 sys P lvl ψStar m k hl) ψStar =
      estGStarDerivMatrix sys P (exART8Features lvl) q :=
  qoptHH2_optimality_eq sys hcons hnuc hmod hpMod hHH
    (fun m _ k ↦ measurable_exART8Features hlvl_meas m k) (exART8Features_bdd sys hlvl_bdd)
    hq_meas hq_bdd hp_lt_one hgamma_pos hY0_int hYm_int hH_lp

/-- Asymptotic sandwich-variance Loewner optimality (`Theorem \ref{qoptHH}`) for `qOptART8`. -/
theorem qoptHH_sandwichVar_le [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lvl : Cov → ℝ} {q : WeightFn 8 Cov} {pMod : PropensityFn Cov}
    {ψStar : EuclideanSpace ℝ (Fin 8)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (exART8Gamma lvl) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (exART8Gamma lvl) ψStar))
    (hlvl_meas : Measurable lvl)
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), |lvl (sys.L m ω)| ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys (exART8Gamma lvl) ψStar) m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (exART8Gamma lvl) ψStar k) 2 P)
    (hDq : IsUnit (estGStarDerivMatrix sys P (exART8Features lvl) q).det)
    (hDopt : IsUnit (estGStarDerivMatrix sys P (exART8Features lvl)
      (qOptART8 sys P lvl ψStar)).det) :
    let Gq := estFnGStar sys P (exART8Gamma lvl) pMod q ψStar
    let Gopt := estFnGStar sys P (exART8Gamma lvl) pMod (qOptART8 sys P lvl ψStar) ψStar
    sandwichVar (estGStarDerivMatrix sys P (exART8Features lvl) (qOptART8 sys P lvl ψStar))
        (estFnCovMatrix P Gopt) = (estFnCovMatrix P Gopt)⁻¹ ∧
      (sandwichVar (estGStarDerivMatrix sys P (exART8Features lvl) q) (estFnCovMatrix P Gq) -
        sandwichVar (estGStarDerivMatrix sys P (exART8Features lvl) (qOptART8 sys P lvl ψStar))
          (estFnCovMatrix P Gopt)).PosSemidef :=
  qoptHH2_sandwichVar_le sys hcons hnuc hmod hpMod hHH
    (fun m _ k ↦ measurable_exART8Features hlvl_meas m k) (exART8Features_bdd sys hlvl_bdd)
    hq_meas hq_bdd hp_lt_one hgamma_pos hY0_int hYm_int hH_lp hDq hDopt

/-- Deleting rows 4–8 of `exART8Features` yields the 3-parameter ART treatment-effect model
`exART3Gamma`, whose optimal weight satisfies `Theorem \ref{qoptHH2}`. -/
theorem qoptHH_exART3_submodel [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lvl : Cov → ℝ} {pMod : PropensityFn Cov} {ψSubStar : EuclideanSpace ℝ (Fin 3)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P exART3Gamma ψSubStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys exART3Gamma ψSubStar))
    (hlvl_meas : Measurable lvl)
    (hlvl_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), |lvl (sys.L m ω)| ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys exART3Gamma ψSubStar) m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys exART3Gamma ψSubStar k) 2 P) :
    let ι : Fin 3 → Fin 8 := Fin.castLE (by decide)
    let ϕ3 : WeightFn 3 Cov := fun m k _ ↦ exART3Features m k
    let H := mimickingHParam sys exART3Gamma ψSubStar
    let qOpt3 : WeightFn 3 Cov := fun m k hl ↦
      toLp 2 fun j : Fin 3 ↦ qOptLinear sys P H (exART8Features lvl) m k hl (ι j)
    (∀ m k, m < k → k ≤ K + 1 → ∀ ω,
      qOpt3 m k (sys.histL m ω) = qOptLinear sys P H ϕ3 m k (sys.histL m ω)) ∧
    (∀ q : WeightFn 3 Cov, (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k)) →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C) →
      estGStarCrossMatrix sys P exART3Gamma pMod q (fun m k hl ↦ -qOpt3 m k hl) ψSubStar =
          estGStarDerivMatrix sys P ϕ3 q ∧
      (IsUnit (estGStarDerivMatrix sys P ϕ3 q).det →
        IsUnit (estGStarDerivMatrix sys P ϕ3 qOpt3).det →
        (sandwichVar (estGStarDerivMatrix sys P ϕ3 q)
            (estFnCovMatrix P (estFnGStar sys P exART3Gamma pMod q ψSubStar)) -
          sandwichVar (estGStarDerivMatrix sys P ϕ3 qOpt3)
            (estFnCovMatrix P
              (estFnGStar sys P exART3Gamma pMod qOpt3 ψSubStar))).PosSemidef)) := by
  intro ι ϕ3 H qOpt3
  have hsub_eq : (fun m k hl ↦ toLp 2 fun j : Fin 3 ↦ exART8Features lvl m k hl (ι j)) = ϕ3 := by
    ext m k hl j
    dsimp only [ϕ3, ι]
    rw [exART8Features_def, exART3Features_def]
    split_ifs
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
      fin_cases j <;> simp
    · simp
  have hγ_eq : linearGamma ϕ3 = exART3Gamma := rfl
  have hsub := qoptHH2_submodel sys (exART8Features lvl) ι hcons hnuc (by
      rw [hsub_eq, hγ_eq]; exact hmod) hpMod (by rw [hsub_eq, hγ_eq]; exact hHH)
    (fun m _ k ↦ measurable_exART8Features hlvl_meas m k) (exART8Features_bdd sys hlvl_bdd)
    hp_lt_one (by rw [hsub_eq, hγ_eq]; exact hgamma_pos) hY0_int hYm_int
    (by rw [hsub_eq, hγ_eq]; exact hH_lp)
  simpa only [hsub_eq, hγ_eq] using hsub

/-- Combined preliminary-nuisance efficiency theorem (`Theorem \ref{prelest}` + `Theorem
\ref{qoptHH2}`): plugging in preliminary `(ψ₂, ξ, θ)` into the optimal `G^*` achieves the exact
efficiency bound `(E[G^*_{opt} G^{*\top}_{opt}])⁻¹`, dominating every other `q` in the class. -/
theorem theorem_prelest_optimal_asymptotic_normal [StandardBorelSpace Ω] {p p₂ dΞ qDim : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ϕ : WeightFn p Cov}
    (pModFamily : EuclideanSpace ℝ (Fin qDim) → PropensityFn Cov)
    (eModFamily : EuclideanSpace ℝ (Fin p₂) → EuclideanSpace ℝ (Fin dΞ) → OutcomeModelFn Cov)
    (qFamily : EuclideanSpace ℝ (Fin p₂) → EuclideanSpace ℝ (Fin dΞ) → WeightFn p Cov)
    {ψStar : EuclideanSpace ℝ (Fin p)} {ψ₂Star : EuclideanSpace ℝ (Fin p₂)}
    {ξStar : EuclideanSpace ℝ (Fin dΞ)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    (S_nuis : Ω → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim))
    (Dnuis : Matrix (NuisIdx3 p₂ dΞ qDim) (NuisIdx3 p₂ dΞ qDim) ℝ)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P (pModFamily θStar))
    (heMod : IsCorrectOutcomeModel sys P (linearGamma ϕ) (eModFamily ψ₂Star ξStar) ψStar)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hq_opt : qFamily ψ₂Star ξStar =
      qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ)
    (hp_meas : ∀ θ, ∀ m ≤ K, Measurable (pModFamily θ m))
    (hp_bdd : ∀ θ, ∀ m ≤ K, ∃ Cp : ℝ, ∀ u, |pModFamily θ m u| ≤ Cp)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (he_meas : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eModFamily ψ₂ ξ m k))
    (he_int : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eModFamily ψ₂ ξ m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) *ᵥ v)
    (hq_meas : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qFamily ψ₂ ξ m k))
    (hq_bdd : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖qFamily ψ₂ ξ m k u‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P)
    (hDψ : IsUnit (estGStarDerivMatrix sys P ϕ (qOptLinear sys P
      (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ)).det) (hDnuis : IsUnit Dnuis.det)
    (hS_nuis_lp : MemLp S_nuis 2 P) (hS_nuis0 : ∫ ω, S_nuis ω ∂P = 0) {ι Ω' ΩG : Type*}
    {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG} [IsProbabilityMeasure PG]
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Φ₁ : EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim) → EuclideanSpace ℝ (Fin p)}
    {Φ_nuis : EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim) → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim) →
      EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {η_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim)}
    {W : ΩG → EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim)} (hr : Tendsto r l atTop)
    (hΦ₁_eq : Φ₁ = fun z ↦ ∫ ω, estFnGStarModel sys (linearGamma ϕ)
      (pModFamily (sndCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim)
        (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))))
      (eModFamily (fstCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim) (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))
        (fstCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim)
          (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))))
      (qFamily (fstCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim) (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))
        (fstCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim)
          (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))))
      (fstCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z) ω ∂P)
    {Ltop : EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hΦ₁_diff : HasFDerivAt Φ₁ Ltop (stackVec4 ψStar ψ₂Star ξStar θStar))
    (hΦ₁_psi : HasFDerivAt (fun ψ ↦ Φ₁ (stackVec4 ψ ψ₂Star ξStar θStar))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (estGStarDerivMatrix sys P ϕ (qOptLinear sys P
        (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ))) ψStar)
    (hΦ_nuis0 : Φ_nuis (stackVec ψ₂Star (stackVec ξStar θStar)) = 0)
    (hΦ_nuis_deriv : HasFDerivAt Φ_nuis (Matrix.toEuclideanCLM (𝕜 := ℝ) Dnuis)
      (stackVec ψ₂Star (stackVec ξStar θStar)))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (η_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (η_hat i ω) - stackVec4 ψStar ψ₂Star ξStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (η_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (η_hat i ω) -
          stackVec4 ψStar ψ₂Star ξStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (η_hat i ω)) -
            stackVec (Φ₁ (stackVec (ψ_hat i ω) (η_hat i ω))) (Φ_nuis (η_hat i ω))) -
          (Ψ_est i ω (stackVec4 ψStar ψ₂Star ξStar θStar) -
            stackVec (Φ₁ (stackVec4 ψStar ψ₂Star ξStar θStar))
              (Φ_nuis (stackVec ψ₂Star (stackVec ξStar θStar))))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun i ω ↦ r i • Ψ_est i ω (stackVec4 ψStar ψ₂Star ξStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0 (estFnCovMatrix P (fun ω ↦ stackVec
      (estFnGStarModel sys (linearGamma ϕ) (pModFamily θStar) (eModFamily ψ₂Star ξStar)
        (qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ) ψStar ω)
      (S_nuis ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar
      (Matrix.fromBlocks (estGStarDerivMatrix sys P ϕ (qOptLinear sys P
        (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ)) 0 0 Dnuis)
      (estFnCovMatrix P (fun ω ↦ stackVec
        (estFnGStarModel sys (linearGamma ϕ) (pModFamily θStar) (eModFamily ψ₂Star ξStar)
          (qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ) ψStar ω)
        (S_nuis ω))))) PG) :
    let qOpt := qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ
    let Gopt := estFnGStar sys P (linearGamma ϕ) (pModFamily θStar) qOpt ψStar
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) (W ω))
      (multivariateGaussian 0 (estFnCovMatrix P Gopt)⁻¹) PG ∧
    (∀ q : WeightFn p Cov, (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k)) →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C) →
      IsUnit (estGStarDerivMatrix sys P ϕ q).det →
      (sandwichVar (estGStarDerivMatrix sys P ϕ q)
          (estFnCovMatrix P (estFnGStar sys P (linearGamma ϕ) (pModFamily θStar) q ψStar)) -
        (estFnCovMatrix P Gopt)⁻¹).PosSemidef) := by
  intro qOpt Gopt
  have hpre := theorem_prelest_asymptotic_normal sys pModFamily eModFamily qFamily qOpt
    S_nuis (estGStarDerivMatrix sys P ϕ qOpt) Dnuis hDψ hDnuis hcons hnuc hmod hpMod heMod hq_opt
    hp_meas hp_bdd he_meas he_int (measurable_linearGamma hϕ_meas ψStar) hq_meas hq_bdd
    hY0_int hYm_int hH_lp hS_nuis_lp hS_nuis0 hr hΦ₁_eq hΦ₁_diff hΦ₁_psi hΦ_nuis0 hΦ_nuis_deriv
    hjoint_meas hjoint_cons hZ_approx heq hCLT hZ hW
  have hopt : ∀ q : WeightFn p Cov,
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k)) →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C) →
      IsUnit (estGStarDerivMatrix sys P ϕ q).det →
      sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt) =
        (estFnCovMatrix P Gopt)⁻¹ ∧
      (sandwichVar (estGStarDerivMatrix sys P ϕ q)
          (estFnCovMatrix P (estFnGStar sys P (linearGamma ϕ) (pModFamily θStar) q ψStar)) -
        (estFnCovMatrix P Gopt)⁻¹).PosSemidef := fun q hqm hqb hDq ↦ by
    have hsw := qoptHH2_sandwichVar_le sys hcons hnuc hmod hpMod hHH hϕ_meas hϕ_bdd hqm hqb
      hp_lt_one hgamma_pos hY0_int hYm_int hH_lp hDq hDψ
    exact ⟨hsw.1, hsw.1 ▸ hsw.2⟩
  have hsw_id := (hopt qOpt (measurable_qOptLinear sys P _ hϕ_meas)
    (qOptLinear_bdd sys _ hϕ_bdd hp_lt_one hgamma_pos) hDψ).1
  exact ⟨hpre.1, hsw_id ▸ hpre.2, fun q hqm hqb hDq ↦ (hopt q hqm hqb hDq).2⟩

end ARTModelAndDelta

/-! ### 2. Single-Lag `k = m + d` (`d = 12`) Preliminary Estimator (§6.4) -/
section SingleLagPreliminaryEstimator
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Class of estimating-equation weights supported strictly at the single lag `k = m + d`
(§6.4, `haart_infection_opt_arxiv.tex` L582–600, applied with `d = 12`). -/
def IsSingleLagWeight (d : ℕ) (q : WeightFn p Cov) : Prop :=
  ∀ m k hl, k ≠ m + d → q m k hl = 0

/-- Conditional variance `Var[H(m + d) | \overline{L}_m, \overline{A}_{m-1} = 0]`. -/
def condVarHAt (P : Measure Ω) (H : ℕ → Ω → ℝ) (m d : ℕ) (hl : Fin (m + 1) → Cov) : ℝ :=
  condCovHFn sys P H m (m + d) (m + d) hl

lemma measurable_condVarHAt (P : Measure Ω) (H : ℕ → Ω → ℝ) (m d : ℕ) :
    Measurable (condVarHAt sys P H m d) :=
  measurable_condCovHFn sys P H m (m + d) (m + d)

/-- Optimal single-lag weight `q_m^{m+d} = Var[H(m+d)|\overline{L}_m, \overline{A}_{m-1}=0]⁻¹
\vec{\Delta}_m(m+d)` (§6.4, `haart_infection_opt_arxiv.tex` L587–590). -/
def qOptSingleLag (d : ℕ) (P : Measure Ω) (H : ℕ → Ω → ℝ) (ϕ : WeightFn p Cov) :
    WeightFn p Cov :=
  fun m k hl ↦ if m < k ∧ k ≤ K + 1 ∧ k = m + d then
    (condVarHAt sys P H m d hl)⁻¹ • deltaVecLinearFn sys P ϕ m (m + d) hl else 0

lemma isSingleLagWeight_qOptSingleLag (d : ℕ) (P : Measure Ω) (H : ℕ → Ω → ℝ)
    (ϕ : WeightFn p Cov) : IsSingleLagWeight d (qOptSingleLag sys d P H ϕ) := fun m k hl hne ↦ by
  dsimp only [qOptSingleLag]; simp [hne]

lemma measurable_qOptSingleLag (d : ℕ) (P : Measure Ω) (H : ℕ → Ω → ℝ) {ϕ : WeightFn p Cov}
    (hϕ : ∀ m ≤ K, ∀ k, Measurable (ϕ m k)) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOptSingleLag sys d P H ϕ m k) :=
  fun m hm k hmk hk ↦ by
    by_cases hkd : k = m + d
    · have hfn : qOptSingleLag sys d P H ϕ m k = fun hl ↦
          (condVarHAt sys P H m d hl)⁻¹ • deltaVecLinearFn sys P ϕ m (m + d) hl :=
        funext fun hl ↦ by
          have hcond : m < k ∧ k ≤ K + 1 ∧ k = m + d := ⟨hmk, hk, hkd⟩
          dsimp only [qOptSingleLag]; rw [ite_eq_left hcond]
      rw [hfn]
      exact (measurable_condVarHAt sys P H m d).inv.smul
        (measurable_deltaVecLinearFn sys P (hϕ m hm (m + d)))
    · have hfn : qOptSingleLag sys d P H ϕ m k = fun _ ↦ 0 :=
        funext fun hl ↦ by simp only [qOptSingleLag, hkd, and_false, ↓reduceIte]
      rw [hfn]; exact measurable_const

lemma qOptSingleLag_bdd {P : Measure Ω} [IsFiniteMeasure P] (d : ℕ) (H : ℕ → Ω → ℝ)
    {ϕ : WeightFn p Cov}
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, m < m + d → m + d ≤ K + 1 → ∃ ε > 0,
      ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ε ≤ condVarHAt sys P H m d (sys.histL m ω)) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
        ‖qOptSingleLag sys d P H ϕ m k (sys.histL m ω)‖ ≤ C := fun m hm k hmk hk ↦ by
  by_cases hkd : k = m + d
  · obtain ⟨ε, hε, hpos⟩ := hvar_pos m hm (hkd ▸ hmk) (hkd ▸ hk)
    obtain ⟨CΔ, hΔ⟩ := deltaVecLinearFn_bdd sys hϕ_bdd hp_lt_one m hm (m + d) (hkd ▸ hmk)
      (hkd ▸ hk)
    refine ⟨ε⁻¹ * max CΔ 0, hpos.mp (hΔ.mono fun ω hΔω hεω ↦ ?_)⟩
    have hcond : m < k ∧ k ≤ K + 1 ∧ k = m + d := ⟨hmk, hk, hkd⟩
    dsimp only [qOptSingleLag]; rw [ite_eq_left hcond, norm_smul, Real.norm_eq_abs]
    have hinv : |(condVarHAt sys P H m d (sys.histL m ω))⁻¹| ≤ ε⁻¹ := by
      rw [abs_inv, abs_of_nonneg (hε.le.trans hεω)]
      exact inv_anti₀ hε hεω
    exact mul_le_mul hinv (hΔω.trans (le_max_left _ _)) (norm_nonneg _) (inv_nonneg.mpr hε.le)
  · refine ⟨0, Eventually.of_forall fun ω ↦ ?_⟩
    simp only [qOptSingleLag, hkd, and_false, ↓reduceIte, norm_zero, le_refl]

/-- Single-lag optimality criterion (`§6.4`, `haart_infection_opt_arxiv.tex` L587–590):
`Var[H(m+d) | \overline{L}_m, \overline{A}_{m-1}=0] • q_m^{m+d} = \vec{\Delta}_m(m+d)` a.e.
and `E[G^*(q) G^*(-q^{m+d})^⊤] = E[\partial_\psi G^*(q)]` for all `IsSingleLagWeight d q`. -/
theorem singleLag_optimality_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (d : ℕ)
    {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hq_lag : IsSingleLagWeight d q)
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, m < m + d → m + d ≤ K + 1 → ∃ ε > 0, ∀ᵐ ω ∂(P.restrict
      (sys.overlineAZero m)), ε ≤ condVarHAt sys P (mimickingHParam sys (linearGamma ϕ) ψStar)
        m d (sys.histL m ω))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P) :
    let H := mimickingHParam sys (linearGamma ϕ) ψStar
    let qOpt := qOptSingleLag sys d P H ϕ
    (∀ m ≤ K, m < m + d → m + d ≤ K + 1 → ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      condVarHAt sys P H m d (sys.histL m ω) • qOpt m (m + d) (sys.histL m ω) =
        deltaVecLinearFn sys P ϕ m (m + d) (sys.histL m ω)) ∧
    estGStarCrossMatrix sys P (linearGamma ϕ) pMod q (fun m k hl ↦ -qOpt m k hl) ψStar =
      estGStarDerivMatrix sys P ϕ q := by
  intro H qOpt
  have hpt : ∀ m ≤ K, m < m + d → m + d ≤ K + 1 → ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      condVarHAt sys P H m d (sys.histL m ω) • qOpt m (m + d) (sys.histL m ω) =
        deltaVecLinearFn sys P ϕ m (m + d) (sys.histL m ω) := fun m hm hmd hmdK ↦ by
    obtain ⟨ε, hε, hpos⟩ := hvar_pos m hm hmd hmdK
    filter_upwards [hpos] with ω hω
    have hne : condVarHAt sys P H m d (sys.histL m ω) ≠ 0 := (hε.trans_le hω).ne'
    have hcond : m < m + d ∧ m + d ≤ K + 1 ∧ m + d = m + d := ⟨hmd, hmdK, rfl⟩
    dsimp only [qOpt, qOptSingleLag]; rw [ite_eq_left hcond, smul_smul, mul_inv_cancel₀ hne,
      one_smul]
  refine ⟨hpt, ?_⟩
  have hqOpt_m := measurable_qOptSingleLag sys d P H hϕ_meas
  have hqOpt_b := qOptSingleLag_bdd sys d H hϕ_bdd hp_lt_one hvar_pos
  have hneg_m : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (fun hl ↦ -qOpt m k hl) :=
    fun m hm k hmk hk ↦ (hqOpt_m m hm k hmk hk).neg
  have hneg_b : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖-qOpt m k (sys.histL m ω)‖ ≤ C :=
    fun m hm k hmk hk ↦ let ⟨C, hC⟩ := hqOpt_b m hm k hmk hk
      ⟨C, hC.mono fun _ hω ↦ (norm_neg _).trans_le hω⟩
  ext i j
  rw [estGStarCrossMatrix_eq sys hcons hnuc hmod hpMod hHH (measurable_linearGamma hϕ_meas ψStar)
    hq_meas hq_bdd hneg_m hneg_b hY0_int hYm_int hH_lp i j, estGStarDerivMatrix_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [← Finset.sum_neg_distrib]
  change (∑ k ∈ Finset.Icc (m + 1) (K + 1), ∑ s ∈ Finset.Icc (m + 1) (K + 1),
      ∫ ω in sys.overlineAZero m, q m k (sys.histL m ω) i * (-qOpt m s (sys.histL m ω)) j *
        propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
        condCovH sys P H m k s ω ∂P) = _
  by_cases hmem_md : m + d ∈ Finset.Icc (m + 1) (K + 1)
  · have h_zero_k : ∀ k ∈ Finset.Icc (m + 1) (K + 1), k ≠ m + d →
        (∑ s ∈ Finset.Icc (m + 1) (K + 1), ∫ ω in sys.overlineAZero m,
          q m k (sys.histL m ω) i * (-qOpt m s (sys.histL m ω)) j *
            propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
            condCovH sys P H m k s ω ∂P) = 0 := fun k _ hne ↦
      Finset.sum_eq_zero fun s _ ↦ by simp [hq_lag m k _ hne]
    have h_zero_k2 : ∀ k ∈ Finset.Icc (m + 1) (K + 1), k ≠ m + d →
        -(∫ ω in sys.overlineAZero m, q m k (sys.histL m ω) i *
            propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
            deltaVecLinearFn sys P ϕ m k (sys.histL m ω) j ∂P) = 0 := fun k _ hne ↦ by
      simp [hq_lag m k _ hne]
    rw [Finset.sum_eq_single (m + d) (fun k hk hne ↦ h_zero_k k hk hne)
        (fun hnot ↦ absurd hmem_md hnot),
      Finset.sum_eq_single (m + d) (fun k hk hne ↦ h_zero_k2 k hk hne)
        (fun hnot ↦ absurd hmem_md hnot),
      Finset.sum_eq_single (m + d) (fun s _ hne ↦ by
        have hs0 : ∀ hl, qOpt m s hl = 0 := fun hl ↦
          isSingleLagWeight_qOptSingleLag sys d P H ϕ m s hl hne
        simp only [hs0, PiLp.zero_apply, neg_zero, mul_zero, zero_mul, integral_zero])
        (fun hnot ↦ absurd hmem_md hnot),
      ← integral_neg]
    have hmd_i := Finset.mem_Icc.mp hmem_md
    refine setIntegral_congr_ae (measurableSet_overlineAZero sys m)
      (((ae_restrict_iff' (measurableSet_overlineAZero sys m)).mp
        (hpt m hmK hmd_i.1 hmd_i.2)).mono fun ω hω hmem ↦ ?_)
    have hj_pt := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) (hω hmem)
    simp only [PiLp.smul_apply, smul_eq_mul] at hj_pt
    have hcov_eq : condCovH sys P H m (m + d) (m + d) ω =
        condVarHAt sys P H m d (sys.histL m ω) :=
      (congrFun (condCovH_eq_comp sys P H m (m + d) (m + d)) ω : _)
    rw [PiLp.neg_apply, hcov_eq]
    linear_combination -q m (m + d) (sys.histL m ω) i * propensityCondExp sys P m ω *
      (1 - propensityCondExp sys P m ω) * hj_pt
  · have h_l : ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        (∑ s ∈ Finset.Icc (m + 1) (K + 1), ∫ ω in sys.overlineAZero m,
          q m k (sys.histL m ω) i * (-qOpt m s (sys.histL m ω)) j *
            propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
            condCovH sys P H m k s ω ∂P) = 0 := fun k hk ↦
      Finset.sum_eq_zero fun s _ ↦ by
        have hne : k ≠ m + d := fun heq ↦ hmem_md (heq ▸ hk)
        simp [hq_lag m k _ hne]
    have h_r : ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        -(∫ ω in sys.overlineAZero m, q m k (sys.histL m ω) i *
            propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
            deltaVecLinearFn sys P ϕ m k (sys.histL m ω) j ∂P) = 0 := fun k hk ↦ by
      have hne : k ≠ m + d := fun heq ↦ hmem_md (heq ▸ hk)
      simp [hq_lag m k _ hne]
    rw [Finset.sum_eq_zero h_l, Finset.sum_eq_zero h_r]

/-- Among all single-lag weights (`k = m + d`), `qOptSingleLag` minimizes the asymptotic sandwich
variance (`§6.4`, `haart_infection_opt_arxiv.tex` L582–590). -/
theorem singleLag_sandwichVar_le [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (d : ℕ) {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hq_lag : IsSingleLagWeight d q)
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hvar_pos : ∀ m ≤ K, m < m + d → m + d ≤ K + 1 → ∃ ε > 0, ∀ᵐ ω ∂(P.restrict
      (sys.overlineAZero m)), ε ≤ condVarHAt sys P (mimickingHParam sys (linearGamma ϕ) ψStar)
        m d (sys.histL m ω))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P)
    (hDq : IsUnit (estGStarDerivMatrix sys P ϕ q).det)
    (hDopt : IsUnit (estGStarDerivMatrix sys P ϕ
      (qOptSingleLag sys d P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ)).det) :
    let H := mimickingHParam sys (linearGamma ϕ) ψStar
    let qOpt := qOptSingleLag sys d P H ϕ
    let Gq := estFnGStar sys P (linearGamma ϕ) pMod q ψStar
    let Gopt := estFnGStar sys P (linearGamma ϕ) pMod qOpt ψStar
    sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt) =
        (estFnCovMatrix P Gopt)⁻¹ ∧
      (sandwichVar (estGStarDerivMatrix sys P ϕ q) (estFnCovMatrix P Gq) -
        sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt)).PosSemidef := by
  intro H qOpt Gq Gopt
  have hγ_m := measurable_linearGamma hϕ_meas ψStar
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hqOpt_m := measurable_qOptSingleLag sys d P H hϕ_meas
  have hqOpt_b := qOptSingleLag_bdd sys d H hϕ_bdd hp_lt_one hvar_pos
  have hq_lp := memLp_estFnGStar_of_ae_bdd sys hpMod hγ_m hq_meas hq_bdd hH_lp
  have hopt_lp := memLp_estFnGStar_of_ae_bdd sys hpMod hγ_m hqOpt_m hqOpt_b hH_lp
  have hq0 := integral_estFnGStar_eq_zero_of_ae_bdd sys hcons hnuc hmod hpMod hγ_m hq_meas hq_bdd
    hY0_int hYm_int hH_int
  have hopt0 := integral_estFnGStar_eq_zero_of_ae_bdd sys hcons hnuc hmod hpMod hγ_m hqOpt_m
    hqOpt_b hY0_int hYm_int hH_int
  have hcross : ∀ q', IsSingleLagWeight d q' →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q' m k)) →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q' m k (sys.histL m ω)‖ ≤ C) →
      estGStarDerivMatrix sys P ϕ q' = (-1 : ℝ) • crossSecondMomentMatrix P
        (estFnGStar sys P (linearGamma ϕ) pMod q' ψStar) Gopt := fun q' hql hqm hqb ↦ by
    have hopt' := (singleLag_optimality_eq sys d hcons hnuc hmod hpMod hHH hql hϕ_meas hϕ_bdd
      hqm hqb hp_lt_one hvar_pos hY0_int hYm_int hH_lp).2
    have hneg : estFnGStar sys P (linearGamma ϕ) pMod (fun m k hl ↦ -qOpt m k hl) ψStar =
        fun ω ↦ -Gopt ω := funext fun ω ↦ by
      simpa only [neg_one_smul] using estFnGStar_smul sys P (linearGamma ϕ) pMod qOpt (-1) ψStar ω
    rw [← hopt']; ext i j
    change _ = (-1 : ℝ) * crossSecondMomentMatrix P _ Gopt i j
    rw [estGStarCrossMatrix_apply, crossSecondMomentMatrix_apply]
    change (∫ ω, _ * (estFnGStar sys P (linearGamma ϕ) pMod (fun m k hl ↦ -qOpt m k hl)
      ψStar ω j) ∂P) = _
    simp only [hneg, PiLp.neg_apply, mul_neg, integral_neg, neg_one_mul]
  have hDq_eq := hcross q hq_lag hq_meas hq_bdd
  have hDopt_eq := hcross qOpt (isSingleLagWeight_qOptSingleLag sys d P H ϕ) hqOpt_m hqOpt_b
  change sandwichVar _ (estFnCovMatrix P Gopt) = _ ∧ _
  rw [estFnCovMatrix_eq_secondMomentMatrix hq_lp hq0,
    estFnCovMatrix_eq_secondMomentMatrix hopt_lp hopt0]
  have hmat := theorem_optprop_matrix hq_lp hopt_lp (c := (-1 : ℝ)) (by norm_num) hDq_eq
    (by simpa [secondMomentMatrix_def] using hDopt_eq) hDq hDopt
  simpa only [show ((-1 : ℝ) * -1)⁻¹ = (1 : ℝ) from by norm_num, one_smul] using hmat

/-- Working-identity preliminary single-lag weight `\tilde{q}_m^{m+d} = \vec{\Delta}_m(m+d)`
(`§6.4`, `haart_infection_opt_arxiv.tex` L595–600, used with `d = 12`). -/
def qWorkingSingleLag (d : ℕ) (P : Measure Ω) (ϕ : WeightFn p Cov) : WeightFn p Cov :=
  fun m k hl ↦ if m < k ∧ k ≤ K + 1 ∧ k = m + d then
    deltaVecLinearFn sys P ϕ m (m + d) hl else 0

lemma isSingleLagWeight_qWorkingSingleLag (d : ℕ) (P : Measure Ω) (ϕ : WeightFn p Cov) :
    IsSingleLagWeight d (qWorkingSingleLag sys d P ϕ) := fun m k hl hne ↦ by
  dsimp only [qWorkingSingleLag]; simp [hne]

lemma measurable_qWorkingSingleLag (d : ℕ) (P : Measure Ω) {ϕ : WeightFn p Cov}
    (hϕ : ∀ m ≤ K, ∀ k, Measurable (ϕ m k)) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qWorkingSingleLag sys d P ϕ m k) :=
  fun m hm k hmk hk ↦ by
    by_cases hkd : k = m + d
    · have hfn : qWorkingSingleLag sys d P ϕ m k = deltaVecLinearFn sys P ϕ m (m + d) :=
        funext fun hl ↦ by
          have hcond : m < k ∧ k ≤ K + 1 ∧ k = m + d := ⟨hmk, hk, hkd⟩
          dsimp only [qWorkingSingleLag]; rw [ite_eq_left hcond]
      rw [hfn]; exact measurable_deltaVecLinearFn sys P (hϕ m hm (m + d))
    · have hfn : qWorkingSingleLag sys d P ϕ m k = fun _ ↦ 0 :=
        funext fun hl ↦ by simp only [qWorkingSingleLag, hkd, and_false, ↓reduceIte]
      rw [hfn]; exact measurable_const

lemma qWorkingSingleLag_bdd {P : Measure Ω} [IsFiniteMeasure P] (d : ℕ) {ϕ : WeightFn p Cov}
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
        ‖qWorkingSingleLag sys d P ϕ m k (sys.histL m ω)‖ ≤ C := fun m hm k hmk hk ↦ by
  by_cases hkd : k = m + d
  · obtain ⟨CΔ, hΔ⟩ := deltaVecLinearFn_bdd sys hϕ_bdd hp_lt_one m hm (m + d) (hkd ▸ hmk)
      (hkd ▸ hk)
    refine ⟨CΔ, hΔ.mono fun ω hω ↦ ?_⟩
    have hcond : m < k ∧ k ≤ K + 1 ∧ k = m + d := ⟨hmk, hk, hkd⟩
    dsimp only [qWorkingSingleLag]; rw [ite_eq_left hcond]; exact hω
  · refine ⟨0, Eventually.of_forall fun ω ↦ ?_⟩
    simp only [qWorkingSingleLag, hkd, and_false, ↓reduceIte, norm_zero, le_refl]

/-- Identity working-covariance equation (`haart_infection_opt_arxiv.tex` L595–596): replacing
`Var[H(m+d)|...]` by `1` gives `\tilde{q}_m^{m+d} = \vec{\Delta}_m(m+d)`. -/
lemma singleLag_workingIdentity_eq (d : ℕ) (P : Measure Ω) (ϕ : WeightFn p Cov) {m : ℕ}
    (hmd : m < m + d) (hmdK : m + d ≤ K + 1) (hl : Fin (m + 1) → Cov) :
    (1 : ℝ) • qWorkingSingleLag sys d P ϕ m (m + d) hl =
      deltaVecLinearFn sys P ϕ m (m + d) hl := by
  have hcond : m < m + d ∧ m + d ≤ K + 1 ∧ m + d = m + d := ⟨hmd, hmdK, rfl⟩
  dsimp only [qWorkingSingleLag]; rw [ite_eq_left hcond, one_smul]

/-- Unbiasedness of the working-identity single-lag preliminary estimator (`§6.4`, L596–600) for
both `G^*` and the doubly-robust `G^*(\cdot, pMod, eMod)`. -/
theorem singleLag_workingIdentity_unbiased [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (d : ℕ) {ϕ : WeightFn p Cov} {pMod : PropensityFn Cov}
    {eMod : OutcomeModelFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨
        IsCorrectOutcomeModel sys P (linearGamma ϕ) eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m))
    (hpMod_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys (linearGamma ϕ) ψStar k) P) :
    let qWork := qWorkingSingleLag sys d P ϕ
    (IsCorrectPropensityModel sys P pMod →
      ∫ ω, estFnGStar sys P (linearGamma ϕ) pMod qWork ψStar ω ∂P = 0) ∧
    ∫ ω, estFnGStarModel sys (linearGamma ϕ) pMod eMod qWork ψStar ω ∂P = 0 := by
  classical
  intro qWork
  have hγ_m := measurable_linearGamma hϕ_meas ψStar
  have hq_m := measurable_qWorkingSingleLag sys d P hϕ_meas
  have hq_b := qWorkingSingleLag_bdd sys d hϕ_bdd hp_lt_one
  refine ⟨fun hp ↦ integral_estFnGStar_eq_zero_of_ae_bdd sys hcons hnuc hmod hp hγ_m hq_m hq_b
    hY0_int hYm_int hH_int, ?_⟩
  let qClamp : WeightFn p Cov := fun m k hl ↦
    if h : m ≤ K ∧ m < k ∧ k ≤ K + 1 then
      if ‖qWork m k hl‖ ≤ (hq_b m h.1 k h.2.1 h.2.2).choose then qWork m k hl else 0
    else 0
  have hqC_m : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qClamp m k) :=
    fun m hm k hmk hk ↦ by
      have hfn : qClamp m k = fun hl ↦
          if ‖qWork m k hl‖ ≤ (hq_b m hm k hmk hk).choose then qWork m k hl else 0 := by
        funext hl; dsimp only [qClamp]; exact dite_eq_left_of_eq_true (eq_true ⟨hm, hmk, hk⟩)
      rw [hfn]
      exact Measurable.ite
        ((continuous_norm.measurable.comp (hq_m m hm k hmk hk)) measurableSet_Iic)
        (hq_m m hm k hmk hk) measurable_const
  have hqC_b : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖qClamp m k x‖ ≤ C :=
    fun m hm k hmk hk ↦ ⟨max (hq_b m hm k hmk hk).choose 0, fun hl ↦ by
      dsimp only [qClamp]; split_ifs with h1 h2
      · exact h2.trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
      · exact absurd ⟨hm, hmk, hk⟩ h1⟩
  have hae : estFnGStarModel sys (linearGamma ϕ) pMod eMod qWork ψStar =ᵐ[P]
      estFnGStarModel sys (linearGamma ϕ) pMod eMod qClamp ψStar := by
    have hterm : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        ∀ᵐ ω ∂P, ω ∈ sys.overlineAZero m →
          qWork m k (sys.histL m ω) = qClamp m k (sys.histL m ω) := fun m hm k hk ↦ by
      have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_i := Finset.mem_Icc.mp hk
      exact ((ae_restrict_iff' (measurableSet_overlineAZero sys m)).mp
        (hq_b m hmK k hk_i.1 hk_i.2).choose_spec).mono fun ω hω hmem ↦ by
        dsimp only [qClamp]; split_ifs with h1 h2
        · rfl
        · exact absurd (hω hmem) h2
        · exact absurd ⟨hmK, hk_i.1, hk_i.2⟩ h1
    filter_upwards [ae_all_finset (Finset.range (K + 1)) fun m hm ↦
      ae_all_finset (Finset.Icc (m + 1) (K + 1)) (hterm m hm)] with ω hall
    rw [estFnGStarModel_def, estFnGStarModel_def]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc), hall m hm k hk hmem]
    · simp [hmem]
  rw [integral_congr_ae hae]
  exact theorem_DR_unbiased sys hcons hnuc hmod hpMod_or_heMod hpMod_meas hpMod_bdd he_meas
    he_int hγ_m hqC_m hqC_b hY0_int hYm_int hH_int

end SingleLagPreliminaryEstimator

end Papers.arxiv_2106_12677

end
