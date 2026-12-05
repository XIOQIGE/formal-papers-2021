module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.OracleReduction

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relaxed Tolerant Junta Testing and Distance Approximation (Theorems 1.4 & 1.3)

Formalizes the conclusion of Section 4.4 (`main-no-comments.tex:899-932`) and the headline
polynomial-query relaxed junta distance-approximation and tolerant-testing results of Section 1.1
(`main-no-comments.tex:167-185`) of Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`) under standard
Lean axioms:

* `algEstimateImplicitL1`: empirical $L^1$-norm estimator for `implicitJunta` on a pruned subset of
  coordinate oracles (`main-no-comments.tex:914-917`).
* **Theorem 1.4 restated (`theorem_improved_dmn_corr`, `main-no-comments.tex:899-905`)** and
  **Theorem 1.4 (`theorem_improved_dmn`, `main-no-comments.tex:174-181`)**: `poly(k, 1/ε)`-query
  junta correlation and distance approximation between $\mathcal{J}_{n, k}$ and
  $\mathcal{J}_{n, O(k / \varepsilon^2)}$ with confidence `0.99`.
* **Theorem 1.3 (`theorem_improved_dmn_intro`, `main-no-comments.tex:167-170`)**:
  `poly(k, 1/ε)`-query `(k, O(k / ε²), γ, γ + ε)` tolerant junta tester.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section ImprovedDMN

/-! ### Universal Correlation / Distance Range and `k = 0` Characterization -/

/-- For any Boolean class `G` containing both constant functions, `corrWithClass (toRealSign f) G`
lies in `[0, 1]`. -/
public theorem corrWithClass_mem_Icc_of_consts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {G : Set ((ι → Bool) → Bool)}
    (hfalse : (fun _ : ι → Bool ↦ false) ∈ G)
    (htrue : (fun _ : ι → Bool ↦ true) ∈ G) :
    0 ≤ corrWithClass (toRealSign f) G ∧ corrWithClass (toRealSign f) G ≤ 1 := by
  classical
  have hbdd : BddAbove ((fun g ↦ corr (toRealSign f) (toRealSign g)) '' G) :=
    Set.Finite.bddAbove ((Set.toFinite G).image _)
  have hsum0 : corr (toRealSign f) (toRealSign fun _ ↦ false) +
      corr (toRealSign f) (toRealSign fun _ ↦ true) = 0 := by
    rw [corr_toRealSign_const_false, corr_toRealSign_const_true]
    ring
  have hge0 : 0 ≤ corrWithClass (toRealSign f) G := by
    by_cases h0 : 0 ≤ corr (toRealSign f) (toRealSign fun _ ↦ false)
    · exact h0.trans (le_csSup hbdd ⟨fun _ ↦ false, hfalse, rfl⟩)
    · have h1 : 0 ≤ corr (toRealSign f) (toRealSign fun _ ↦ true) := by linarith
      exact h1.trans (le_csSup hbdd ⟨fun _ ↦ true, htrue, rfl⟩)
  have hle1 : corrWithClass (toRealSign f) G ≤ 1 := by
    refine csSup_le ⟨_, ⟨fun _ ↦ false, hfalse, rfl⟩⟩ ?_
    rintro _ ⟨g, _, rfl⟩
    exact corr_toRealSign_le_one f g
  exact ⟨hge0, hle1⟩

/-- For every `f` and `k : ℕ`, `0 ≤ corrWithClass (toRealSign f) (juntas ι k) ≤ 1` and
`0 ≤ distToClass f (juntas ι k) ≤ 1 / 2`. -/
public theorem juntas_corr_and_dist_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (k : ℕ) :
    (0 ≤ corrWithClass (toRealSign f) (juntas ι k) ∧
      corrWithClass (toRealSign f) (juntas ι k) ≤ 1) ∧
    (0 ≤ distToClass f (juntas ι k) ∧ distToClass f (juntas ι k) ≤ 1 / 2) := by
  have hc := corrWithClass_mem_Icc_of_consts f (const_mem_juntas k false) (const_mem_juntas k true)
  have hd := distToClass_eq_of_nonempty f (juntas_nonempty k)
  exact ⟨hc, by linarith, by linarith⟩

/-- A `0`-junta is a constant Boolean function, so `corrWithClass (toRealSign f) (juntas ι 0)`
equals `|fourierCoeff (toRealSign f) ∅|`. -/
public theorem corrWithClass_juntas_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    corrWithClass (toRealSign f) (juntas ι 0) = |fourierCoeff (toRealSign f) ∅| := by
  classical
  have hmem_iff (g : (ι → Bool) → Bool) :
      g ∈ juntas ι 0 ↔ g = (fun _ ↦ false) ∨ g = (fun _ ↦ true) := by
    constructor
    · rintro ⟨T, hT0, hg⟩
      have hTe : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hT0)
      subst hTe
      have hconst (x : ι → Bool) : g x = g (fun _ ↦ false) := hg fun i hi ↦ by simp at hi
      cases hb : g (fun _ ↦ false)
      · left; ext x; rw [hconst x, hb]
      · right; ext x; rw [hconst x, hb]
    · rintro (rfl | rfl)
      · exact const_mem_juntas 0 false
      · exact const_mem_juntas 0 true
  have hcf := corr_toRealSign_const_false f
  have hct := corr_toRealSign_const_true f
  have hbdd : BddAbove ((fun g ↦ corr (toRealSign f) (toRealSign g)) '' juntas ι 0) :=
    Set.Finite.bddAbove ((Set.toFinite _).image _)
  apply le_antisymm
  · refine csSup_le ((juntas_nonempty 0).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    rcases (hmem_iff g).mp hg with rfl | rfl
    · dsimp only; rw [hcf]; exact le_abs_self _
    · dsimp only; rw [hct]; exact neg_le_abs _
  · rcases le_total 0 (fourierCoeff (toRealSign f) ∅) with h0 | h0
    · rw [abs_of_nonneg h0, ← hcf]
      exact le_csSup hbdd ⟨fun _ ↦ false, const_mem_juntas 0 false, rfl⟩
    · rw [abs_of_nonpos h0, ← hct]
      exact le_csSup hbdd ⟨fun _ ↦ true, const_mem_juntas 0 true, rfl⟩

/-! ### Reindexing Coordinate Oracles and Empirical Implicit-Junta $L^1$ Estimation -/

/-- Lift a `WithCoordAlg` program on `m'` coordinate oracles along `idx : Fin m' → Fin m`. -/
public noncomputable def reindexCoordAlg {ι : Type*} {m' m : ℕ} {α : Type}
    (idx : Fin m' → Fin m) (P : WithCoordAlg ι m' α) : WithCoordAlg ι m α :=
  substSubOracle
    (fun
      | Sum.inl y => queryFnCoord y
      | Sum.inr (r, y) => queryDictCoord (idx r) y)
    P

/-- Standalone query bound for `reindexCoordAlg` (independent of any handler). -/
public theorem isQueryBounded_reindexCoordAlg {ι : Type*} {m' m : ℕ} {α : Type}
    (idx : Fin m' → Fin m) {P : WithCoordAlg ι m' α} {q : ℕ}
    (hP : ProbOracleComp.IsQueryBounded P q) :
    ProbOracleComp.IsQueryBounded (reindexCoordAlg idx P) q := by
  have hsub_q (w : WithCoordQuery ι m') :
      ProbOracleComp.IsQueryBounded
        ((fun | Sum.inl y => queryFnCoord (m := m) y | Sum.inr (r, y) => queryDictCoord (idx r) y)
          w) 1 := by
    cases w with
    | inl y => exact isQueryBounded_queryFnCoord y
    | inr ry => exact isQueryBounded_queryDictCoord (idx ry.1) ry.2
  exact (isQueryBounded_substSubOracle hP hsub_q).mono (Nat.mul_one q).le

/-- `reindexCoordAlg` preserves query bounds and evaluates against `jFn ∘ idx`. -/
public theorem reindexCoordAlg_spec {ι : Type*} {m' m : ℕ} {α : Type}
    (idx : Fin m' → Fin m) {P : WithCoordAlg ι m' α} {q : ℕ}
    (hP : ProbOracleComp.IsQueryBounded P q)
    (f : (ι → Bool) → Bool) (jFn : Fin m → ι) :
    ProbOracleComp.IsQueryBounded (reindexCoordAlg idx P) q ∧
      evalWithCoord (reindexCoordAlg idx P) f jFn = evalWithCoord P f (jFn ∘ idx) := by
  refine ⟨isQueryBounded_reindexCoordAlg idx hP, ?_⟩
  dsimp [reindexCoordAlg]
  change OracleComp.evalWith _ (substSubOracle _ P) = OracleComp.evalWith _ P
  rw [evalWith_substSubOracle]
  congr 2
  ext w b
  cases w with
  | inl y =>
    have h : OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn))
        (queryFnCoord y) = PMF.pure (f y) :=
      evalWithCoord_queryFnCoord f jFn y
    rw [h]; rfl
  | inr ry =>
    have h : OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn))
        (queryDictCoord (idx ry.1) ry.2) = PMF.pure (dictator (jFn (idx ry.1)) ry.2) :=
      evalWithCoord_queryDictCoord f jFn (idx ry.1) ry.2
    rw [h]; rfl

/-- Worst-case `WithCoordAlg` query count of `algEstimateImplicitL1`. -/
@[expose] public noncomputable def implicitL1QueryBound (m' : ℕ) (ε_est δ_est : ℝ) : ℕ :=
  let R_in := samplingInnerReps m' (ε_est / 8)
  let N_in := max 1 (fourierSampleCount (ε_est / 8) (ε_est / 8))
  let N_x := fourierSampleCount (ε_est / 2) δ_est
  N_x * (N_in * (m' + m' ^ 2 * R_in + 1))

/-- Empirical estimator for
`𝔼 x, |implicitJunta f jFn' x| = corrWithClass (toRealSign f) (juntasSub S')`
(`main-no-comments.tex:914-917`). -/
public noncomputable def algEstimateImplicitL1 {ι : Type} [Fintype ι] [DecidableEq ι]
    (m' : ℕ) (ε_est δ_est : ℝ) : WithCoordAlg ι m' ℝ :=
  let R_in := samplingInnerReps m' (ε_est / 8)
  let N_in := max 1 (fourierSampleCount (ε_est / 8) (ε_est / 8))
  let N_x := fourierSampleCount (ε_est / 2) δ_est
  let trial : WithCoordAlg ι m' ((Fin m' → Bool) × (Fin N_in → Bool)) :=
    sampleUniform (Fin m' → Bool) >>= fun x ↦
      (fun bs ↦ (x, bs)) <$> replicateFin N_in (algImplicitJunta m' R_in x)
  let score (xb : (Fin m' → Bool) × (Fin N_in → Bool)) : ℝ :=
    |(∑ j : Fin N_in, signVal (xb.2 j)) / (N_in : ℝ)|
  empiricalMeanAlg trial score N_x

/-- Standalone query bound for `algEstimateImplicitL1`. -/
public theorem isQueryBounded_algEstimateImplicitL1 {ι : Type} [Fintype ι] [DecidableEq ι]
    (m' : ℕ) (ε_est δ_est : ℝ) :
    ProbOracleComp.IsQueryBounded (algEstimateImplicitL1 (ι := ι) m' ε_est δ_est)
      (implicitL1QueryBound m' ε_est δ_est) := by
  set R_in := samplingInnerReps m' (ε_est / 8)
  set N_in := max 1 (fourierSampleCount (ε_est / 8) (ε_est / 8))
  set N_x := fourierSampleCount (ε_est / 2) δ_est
  have hAq (x : Fin m' → Bool) :
      ProbOracleComp.IsQueryBounded (algImplicitJunta (ι := ι) m' R_in x)
        (m' + m' ^ 2 * R_in + 1) :=
    (isQueryBounded_algSampling m' R_in x).bind fun y ↦ isQueryBounded_queryFnCoord y
  have htrial_q :
      ProbOracleComp.IsQueryBounded
        (sampleUniform (Fin m' → Bool) >>= fun x ↦
          (fun bs ↦ (x, bs)) <$> replicateFin N_in (algImplicitJunta (ι := ι) m' R_in x))
        (N_in * (m' + m' ^ 2 * R_in + 1)) := by
    simpa using (isQueryBounded_sampleUniform (Fin m' → Bool)).bind fun x ↦
      isQueryBounded_map _ (isQueryBounded_replicateFin N_in (hAq x))
  exact isQueryBounded_map _ (isQueryBounded_replicateFin N_x htrial_q)

/-- Concentration and query specification of `algEstimateImplicitL1`: for injective `jFn'`,
`algEstimateImplicitL1 m' ε_est δ_est` estimates
`corrWithClass (toRealSign f) (juntasSub (univ.image jFn'))` within `± ε_est` with failure
probability at most `δ_est`. -/
public theorem algEstimateImplicitL1_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {m' : ℕ} (f : (ι → Bool) → Bool) {jFn' : Fin m' → ι} (hinj' : Function.Injective jFn')
    {ε_est δ_est : ℝ} (hε : 0 < ε_est) (hδ : 0 < δ_est) :
    ProbOracleComp.IsQueryBounded (algEstimateImplicitL1 (ι := ι) m' ε_est δ_est)
        (implicitL1QueryBound m' ε_est δ_est) ∧
      ((evalWithCoord (algEstimateImplicitL1 m' ε_est δ_est) f jFn').toOuterMeasure
        {α_est |
          ε_est ≤ |α_est - corrWithClass (toRealSign f) (juntasSub (univ.image jFn'))|}).toReal ≤
        δ_est := by
  refine ⟨isQueryBounded_algEstimateImplicitL1 m' ε_est δ_est, ?_⟩
  set R_in := samplingInnerReps m' (ε_est / 8)
  set N_in := max 1 (fourierSampleCount (ε_est / 8) (ε_est / 8))
  have hNin_pos : (0 : ℝ) < N_in := by dsimp [N_in]; positivity
  set N_x := fourierSampleCount (ε_est / 2) δ_est
  set Handler := OracleComp.sumHandler ProbComp.unifOracle (exactCoordHandler f jFn')
  let trial : WithCoordAlg ι m' ((Fin m' → Bool) × (Fin N_in → Bool)) :=
    sampleUniform (Fin m' → Bool) >>= fun x ↦
      (fun bs ↦ (x, bs)) <$> replicateFin N_in (algImplicitJunta m' R_in x)
  let score (xb : (Fin m' → Bool) × (Fin N_in → Bool)) : ℝ :=
    |(∑ j : Fin N_in, signVal (xb.2 j)) / (N_in : ℝ)|
  have hscore_le1 (xb : (Fin m' → Bool) × (Fin N_in → Bool)) : |score xb| ≤ 1 := by
    dsimp [score]
    rw [abs_abs, abs_div, abs_of_pos hNin_pos]
    refine (div_le_one hNin_pos).mpr ?_
    calc |∑ j : Fin N_in, signVal (xb.2 j)|
        ≤ ∑ j : Fin N_in, |signVal (xb.2 j)| := abs_sum_le_sum_abs _ _
      _ = (N_in : ℝ) := by simp [abs_signVal]
  have hAq (x : Fin m' → Bool) :
      ProbOracleComp.IsQueryBounded (algImplicitJunta (ι := ι) m' R_in x)
        (m' + m' ^ 2 * R_in + 1) :=
    (isQueryBounded_algSampling m' R_in x).bind fun y ↦ isQueryBounded_queryFnCoord y
  have htrial_q :
      ProbOracleComp.IsQueryBounded trial (N_in * (m' + m' ^ 2 * R_in + 1)) := by
    simpa [trial] using (isQueryBounded_sampleUniform (Fin m' → Bool)).bind fun x ↦
      isQueryBounded_map _ (isQueryBounded_replicateFin N_in (hAq x))
  have hemp := empiricalMeanAlg_spec (ora := exactCoordHandler f jFn') htrial_q score hscore_le1
    (by positivity : 0 < ε_est / 2) hδ le_rfl
  set pTrial := OracleComp.evalWith Handler trial
  set μ_tot := ∑ xb : (Fin m' → Bool) × (Fin N_in → Bool), (pTrial xb).toReal * score xb
  have hbias : |μ_tot - corrWithClass (toRealSign f) (juntasSub (univ.image jFn'))| ≤
      ε_est / 2 := by
    rw [← expect_abs_implicitJunta_eq_corrWithClass f hinj']
    have hpTrial_eq : pTrial =
        (PMF.uniformOfFintype (Fin m' → Bool)).bind fun x ↦
          (Cslib.Probability.PMF.pi fun _ : Fin N_in ↦
            evalWithCoord (algImplicitJunta m' R_in x) f jFn').map (fun bs ↦ (x, bs)) := by
      change evalWithCoord trial f jFn' = _
      simp only [trial, evalWithCoord_bind, evalWithCoord_map,
        evalWithCoord_sampleUniform, evalWithCoord_replicateFin]
    have hμ_eq : μ_tot =
        𝔼 x : Fin m' → Bool,
          ∑ bs : Fin N_in → Bool,
            ((Cslib.Probability.PMF.pi fun _ : Fin N_in ↦
              evalWithCoord (algImplicitJunta m' R_in x) f jFn') bs).toReal * score (x, bs) := by
      dsimp [μ_tot]
      rw [hpTrial_eq, Cslib.Probability.PMF.sum_bind_mul,
        Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
      exact expect_congr rfl fun x _ ↦ Cslib.Probability.PMF.sum_map_mul _ _ _
    rw [hμ_eq, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans
      ((expect_le_expect (g := fun _ ↦ ε_est / 2) fun x _ ↦ ?_).trans
        (expect_const univ_nonempty (ε_est / 2)).le)
    set pA := evalWithCoord (algImplicitJunta m' R_in x) f jFn'
    set pPi := Cslib.Probability.PMF.pi fun _ : Fin N_in ↦ pA
    set μ_A := ∑ b : Bool, (pA b).toReal * signVal b
    have hμ_A_eq : μ_A = pmfSignExpect pA := sum_bool_toReal_mul_signVal pA
    have hμ_A_abs : |μ_A| ≤ 1 := by
      rw [hμ_A_eq]
      exact (isRandomizedBoundedAlg_of_prog (exactCoordHandler f jFn')
        (algImplicitJunta m' R_in)).abs_le_one x
    have hμ_A_diff : |μ_A - implicitJunta f jFn' x| ≤ ε_est / 4 := by
      rw [hμ_A_eq]
      have h := ((theorem_implicit_junta_access f hinj').2 x
        (by positivity : 0 < ε_est / 8) le_rfl).2
      linarith
    have htail_in :
        (pPi.toOuterMeasure
          {bs : Fin N_in → Bool |
            ε_est / 8 ≤ |(∑ j : Fin N_in, signVal (bs j)) / (N_in : ℝ) - μ_A|}).toReal ≤
          ε_est / 8 := by
      have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
        (m := N_in) pA signVal (fun b ↦ (abs_signVal b).le) (by positivity : 0 ≤ ε_est / 8)
      have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
      rw [ENNReal.toReal_ofReal (by positivity)] at htoR
      exact htoR.trans (two_mul_exp_neg_le_of_fourierSampleCount
        (by positivity : 0 < ε_est / 8) (by positivity : 0 < ε_est / 8) (le_max_right 1 _))
    have hconc_abs :
        |(∑ bs : Fin N_in → Bool, (pPi bs).toReal * score (x, bs)) - (|μ_A|)| ≤ ε_est / 4 := by
      rw [show |μ_A| = ∑ bs : Fin N_in → Bool, (pPi bs).toReal * |μ_A| by
        rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul], ← sum_sub_distrib]
      calc |∑ bs : Fin N_in → Bool, ((pPi bs).toReal * score (x, bs) - (pPi bs).toReal * |μ_A|)|
          ≤ ∑ bs : Fin N_in → Bool, |(pPi bs).toReal * (score (x, bs) - |μ_A|)| := by
            simp_rw [← mul_sub]; exact abs_sum_le_sum_abs _ _
        _ ≤ ∑ bs : Fin N_in → Bool, (pPi bs).toReal *
              (ε_est / 8 +
                if bs ∈ {bs | ε_est / 8 ≤ |(∑ j, signVal (bs j)) / (N_in : ℝ) - μ_A|}
                then 1 else 0) := by
            refine sum_le_sum fun bs _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            by_cases hbad : ε_est / 8 ≤ |(∑ j, signVal (bs j)) / (N_in : ℝ) - μ_A|
            · have hmem : bs ∈ {bs | ε_est / 8 ≤ |(∑ j, signVal (bs j)) / (N_in : ℝ) - μ_A|} :=
                hbad
              rw [ite_eq_left hmem]
              have hs0 : 0 ≤ score (x, bs) := abs_nonneg _
              have hs1 : score (x, bs) ≤ 1 := by simpa [score] using hscore_le1 (x, bs)
              have hm0 : 0 ≤ |μ_A| := abs_nonneg _
              have habs1 : |score (x, bs) - (|μ_A|)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
              linarith
            · have hnot : bs ∉ {bs | ε_est / 8 ≤ |(∑ j, signVal (bs j)) / (N_in : ℝ) - μ_A|} :=
                hbad
              rw [ite_eq_right hnot, add_zero]
              exact (abs_abs_sub_abs_le _ _).trans (le_of_not_ge hbad)
        _ = ε_est / 8 +
              (pPi.toOuterMeasure
                {bs | ε_est / 8 ≤ |(∑ j, signVal (bs j)) / (N_in : ℝ) - μ_A|}).toReal := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, Cslib.Probability.PMF.sum_toReal,
              one_mul, ← Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        _ ≤ ε_est / 8 + ε_est / 8 := by linarith
        _ = ε_est / 4 := by ring
    have htri := abs_add_le
      ((∑ bs : Fin N_in → Bool, (pPi bs).toReal * score (x, bs)) - |μ_A|)
      (|μ_A| - |implicitJunta f jFn' x|)
    rw [sub_add_sub_cancel] at htri
    have h2 := (abs_abs_sub_abs_le μ_A (implicitJunta f jFn' x)).trans hμ_A_diff
    linarith
  have hsub_ev :
      {α_est : ℝ |
        ε_est ≤ |α_est - corrWithClass (toRealSign f) (juntasSub (univ.image jFn'))|} ⊆
      {α_est : ℝ | ε_est / 2 ≤ |α_est - μ_tot|} := by
    intro α_est hα
    simp only [Set.mem_ofPred_eq] at hα ⊢
    have htri := abs_add_le (α_est - μ_tot)
      (μ_tot - corrWithClass (toRealSign f) (juntasSub (univ.image jFn')))
    rw [sub_add_sub_cancel] at htri
    linarith
  exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hsub_ev)).trans hemp.2

/-! ### Theorems 1.4 and 1.3: Polynomial-Query Relaxed Junta Distance & Tolerant Testing -/

/-- Pruned coordinate-oracle arity $k' = O(k / \varepsilon^2)$ for correlation estimation
(`main-no-comments.tex:899-900`). -/
@[expose] public noncomputable def dmnPrunedCount (k : ℕ) (ε δ : ℝ) : ℕ :=
  if k = 0 ∨ 1 ≤ ε then 0 else pruneRoundCount k (min 2 (ε / 3)) (δ / 4)

/-- Value of `dmnPrunedCount k ε δ` in the non-trivial regime `k ≠ 0` and `¬(1 ≤ ε)`. -/
public theorem dmnPrunedCount_of_ne_zero {k : ℕ} {ε : ℝ} (hk : k ≠ 0) (hε : ¬1 ≤ ε) (δ : ℝ) :
    dmnPrunedCount k ε δ = pruneRoundCount k (min 2 (ε / 3)) (δ / 4) := by
  simp [dmnPrunedCount, hk, hε]

/-- Homogeneous $O((1 + \log(8/\delta)) k / \varepsilon^2)$ bound on `dmnPrunedCount` valid for all
`k : ℕ`, `0 < ε`, and `0 < δ`. -/
public theorem dmnPrunedCount_le_linear (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (_hδ : 0 < δ) :
    (dmnPrunedCount k ε δ : ℝ) ≤
      (542 + 540 * max 0 (Real.log (8 / δ))) * (k : ℝ) / ε ^ 2 := by
  dsimp [dmnPrunedCount]
  split_ifs with htriv
  · rw [Nat.cast_zero]; positivity
  · push Not at htriv
    obtain ⟨hk0, hε1⟩ := htriv
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have hmin_eq : min 2 (ε / 3) = ε / 3 := min_eq_right (by linarith)
    rw [hmin_eq]
    have hceil_le := pruneRoundCount_cast_le_max_add_two k (ε / 3) (δ / 4)
    have h8 : 2 / (δ / 4) = 8 / δ := by ring
    rw [h8] at hceil_le
    set x := 60 * ((k : ℝ) + Real.log (8 / δ)) / (ε / 3) ^ 2
    have hx_le : max 0 x ≤ (540 + 540 * max 0 (Real.log (8 / δ))) * (k : ℝ) / ε ^ 2 := by
      refine max_le (by positivity) ?_
      dsimp [x]
      have hlog_le : Real.log (8 / δ) ≤ max 0 (Real.log (8 / δ)) * (k : ℝ) := by
        calc Real.log (8 / δ)
            ≤ max 0 (Real.log (8 / δ)) * 1 := by rw [mul_one]; exact le_max_right 0 _
          _ ≤ max 0 (Real.log (8 / δ)) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hkR (le_max_left 0 _)
      rw [show (ε / 3) ^ 2 = ε ^ 2 / 9 by ring]
      have hnum : 60 * ((k : ℝ) + Real.log (8 / δ)) ≤
          60 * (1 + max 0 (Real.log (8 / δ))) * (k : ℝ) := by linarith
      calc 60 * ((k : ℝ) + Real.log (8 / δ)) / (ε ^ 2 / 9)
          = 540 * ((k : ℝ) + Real.log (8 / δ)) / ε ^ 2 := by ring
        _ ≤ 540 * ((1 + max 0 (Real.log (8 / δ))) * (k : ℝ)) / ε ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (540 + 540 * max 0 (Real.log (8 / δ))) * (k : ℝ) / ε ^ 2 := by ring
    have h2_le : (2 : ℝ) ≤ 2 * (k : ℝ) / ε ^ 2 := by
      have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsum :
        (540 + 540 * max 0 (Real.log (8 / δ))) * (k : ℝ) / ε ^ 2 + 2 * (k : ℝ) / ε ^ 2 =
          (542 + 540 * max 0 (Real.log (8 / δ))) * (k : ℝ) / ε ^ 2 := by ring
    linarith

/-- Worst-case `WithCoordAlg` query budget of Steps 2–3 inside `algImprovedDMNCorr`. -/
@[expose] public noncomputable def dmnCoordSubQueryBound (m k : ℕ) (ε δ : ℝ) : ℕ :=
  let δ₄ := δ / 4
  let k'_max := pruneRoundCount k (min 2 (ε / 3)) δ₄
  k'_max * pruneRoundQueryBound m k (ε / 3) δ₄ +
    (range (k'_max + 1)).sup (fun m' ↦ implicitL1QueryBound m' (ε / 3) δ₄)

/-- Worst-case black-box query budget of `algImprovedDMNCorr` (independent of ambient dimension
`Fintype.card ι`). -/
@[expose] public noncomputable def improvedDMNCorrQueryBound (k : ℕ) (ε δ : ℝ) : ℕ :=
  if 1 ≤ ε then 0
  else if k = 0 then fourierSampleCount ε δ
  else
    let δ₄ := δ / 4
    let m_max := rawCandCount k (ε / 6) δ₄
    let q_sim_max := (range (m_max + 1)).sup fun m ↦
      let q_c := dmnCoordSubQueryBound m k ε δ
      q_c * (4 * rawDiscPairs k (ε / 6) * boostReps (3 / 10) (δ₄ / max 1 (q_c : ℝ)))
    getOraclesQueryBound k (ε / 6) δ₄ + q_sim_max

/-- Restated Theorem 1.4 correlation estimator (`main-no-comments.tex:899-932`). -/
public noncomputable def algImprovedDMNCorr {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ε δ : ℝ) : QueryAlg ι ℝ :=
  if 1 ≤ ε then
    pure 1
  else if k = 0 then
    (fun r ↦ min 1 |r|) <$> estimateFourierBool ∅ (fourierSampleCount ε δ)
  else
    let δ₄ := δ / 4
    let m_max := rawCandCount k (ε / 6) δ₄
    let M_pairs := rawDiscPairs k (ε / 6)
    let k'_max := pruneRoundCount k (min 2 (ε / 3)) δ₄
    getApproxOracles k (ε / 6) (1 / 10) δ₄ >>= fun descs ↦
      if descs.length ≤ m_max ∧ ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs then
        let P_coord : WithCoordAlg ι descs.length ℝ :=
          algReduceOracles descs.length k (ε / 3) δ₄ >>= fun chosen ↦
            if #chosen ≤ k'_max then
              reindexCoordAlg (chosen.orderEmbOfFin rfl)
                (algEstimateImplicitL1 #chosen (ε / 3) δ₄)
            else
              pure 0
        let q_c := dmnCoordSubQueryBound descs.length k ε δ
        let R_sim := boostReps (3 / 10) (δ₄ / max 1 (q_c : ℝ))
        simulateExactOracles descs.get R_sim P_coord
      else
        pure 0

/-- Theorem 1.4, restated correlation form (`main-no-comments.tex:899-905`): for any `k : ℕ`,
`0 < ε`, and `0 < δ`, `algImprovedDMNCorr k ε δ` uses at most `improvedDMNCorrQueryBound k ε δ`
queries (`poly(k, 1/ε, log(1/δ))`, independent of `Fintype.card ι`) and with probability at least
`1 - δ` returns `α` satisfying `α ≤ corrWithClass (toRealSign f) (juntas ι k') + ε` and
`corrWithClass (toRealSign f) (juntas ι k) - ε ≤ α`, where `k' = dmnPrunedCount k ε δ`. -/
public theorem theorem_improved_dmn_corr {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → Bool) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let k' := dmnPrunedCount k ε δ
    ProbOracleComp.IsQueryBounded (algImprovedDMNCorr (ι := ι) k ε δ)
        (improvedDMNCorrQueryBound k ε δ) ∧
      ((evalQueryAlg (algImprovedDMNCorr k ε δ) f).toOuterMeasure
        {α : ℝ |
          ¬(α ≤ corrWithClass (toRealSign f) (juntas ι k') + ε ∧
            corrWithClass (toRealSign f) (juntas ι k) - ε ≤ α)}).toReal ≤ δ := by
  intro k'
  set F := toRealSign f
  by_cases hε1 : 1 ≤ ε
  · simp only [algImprovedDMNCorr, improvedDMNCorrQueryBound, hε1, ↓reduceIte]
    refine ⟨OracleComp.IsCostBounded.pure 1 0, ?_⟩
    have hc_k := (juntas_corr_and_dist_bounds f k).1
    have hc_k' := (juntas_corr_and_dist_bounds f k').1
    have hnot : (1 : ℝ) ∉ {α : ℝ |
        ¬(α ≤ corrWithClass F (juntas ι k') + ε ∧
          corrWithClass F (juntas ι k) - ε ≤ α)} := by
      simp only [Set.mem_ofPred_eq, not_not]
      exact ⟨by linarith, by linarith⟩
    simp only [evalQueryAlg_pure, PMF.toOuterMeasure_pure_apply,
      ite_eq_right hnot, ENNReal.toReal_zero]
    exact hδ.le
  · by_cases hk0 : k = 0
    · simp only [algImprovedDMNCorr, improvedDMNCorrQueryBound, hε1, hk0, ↓reduceIte]
      have hk'0 : k' = 0 := by simp [k', dmnPrunedCount, hk0]
      subst hk0
      rw [hk'0]
      obtain ⟨hq_e, hprob_e⟩ := claim_estimate_fourier_bool f ∅ hε hδ le_rfl
      refine ⟨isQueryBounded_map _ hq_e, ?_⟩
      simp only [evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
      refine le_trans ?_ hprob_e
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun r hr ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
      by_contra hlt_e
      push Not at hlt_e
      apply hr
      rw [corrWithClass_juntas_zero f]
      have hfc_le1 : |fourierCoeff F ∅| ≤ 1 := by
        rw [fourierCoeff_empty]
        refine (abs_expect_le _ _).trans ?_
        simp [F]
      have habs_diff : |(|r|) - (|fourierCoeff F ∅|)| ≤ ε :=
        (abs_abs_sub_abs_le r (fourierCoeff F ∅)).trans hlt_e.le
      have hmin_ub : min 1 |r| ≤ |fourierCoeff F ∅| + ε :=
        (min_le_right 1 |r|).trans (by linarith [(abs_le.mp habs_diff).2])
      have hmin_lb : |fourierCoeff F ∅| - ε ≤ min 1 |r| :=
        le_min (by linarith) (by linarith [(abs_le.mp habs_diff).1])
      exact ⟨hmin_ub, hmin_lb⟩
    · simp only [algImprovedDMNCorr, improvedDMNCorrQueryBound, hε1, hk0, ↓reduceIte]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk'_eq : k' = pruneRoundCount k (min 2 (ε / 3)) (δ / 4) := by
        simp [k', dmnPrunedCount, hk0, hε1]
      set δ₄ := δ / 4
      have hδ₄ : 0 < δ₄ := by positivity
      set m_max := rawCandCount k (ε / 6) δ₄
      set M_pairs := rawDiscPairs k (ε / 6)
      set k'_max := pruneRoundCount k (min 2 (ε / 3)) δ₄
      obtain ⟨hq_ora, hprob_ora⟩ :=
        corollary_get_oracles hk1 f (by positivity : 0 < ε / 6)
          (by norm_num : (0 : ℝ) < 1 / 10) hδ₄
      have hP_coord_q (m : ℕ) :
          ProbOracleComp.IsQueryBounded
            (algReduceOracles (ι := ι) m k (ε / 3) δ₄ >>= fun chosen ↦
              if #chosen ≤ k'_max then
                reindexCoordAlg (chosen.orderEmbOfFin rfl)
                  (algEstimateImplicitL1 #chosen (ε / 3) δ₄)
              else pure 0)
            (dmnCoordSubQueryBound m k ε δ) := by
        have hred_q := (algReduceOracles_query_and_card (ι := ι) m k
          (by positivity : 0 < ε / 3) hδ₄).1
        refine hred_q.bind fun chosen ↦ ?_
        split_ifs with hc
        · have hest_q := isQueryBounded_reindexCoordAlg (chosen.orderEmbOfFin rfl)
            (isQueryBounded_algEstimateImplicitL1 (ι := ι) #chosen (ε / 3) δ₄)
          exact hest_q.mono
            (Finset.le_sup (f := fun m' ↦ implicitL1QueryBound m' (ε / 3) δ₄)
              (mem_range.mpr (Nat.lt_succ_of_le hc)))
        · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
      let qSimFn (m : ℕ) : ℕ :=
        let q_c := dmnCoordSubQueryBound m k ε δ
        q_c * (4 * M_pairs * boostReps (3 / 10) (δ₄ / max 1 (q_c : ℝ)))
      have htot_q :
          ProbOracleComp.IsQueryBounded
            (getApproxOracles (ι := ι) k (ε / 6) (1 / 10) δ₄ >>= fun descs ↦
              if descs.length ≤ m_max ∧
                  ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs then
                let P_coord : WithCoordAlg ι descs.length ℝ :=
                  algReduceOracles descs.length k (ε / 3) δ₄ >>= fun chosen ↦
                    if #chosen ≤ k'_max then
                      reindexCoordAlg (chosen.orderEmbOfFin rfl)
                        (algEstimateImplicitL1 #chosen (ε / 3) δ₄)
                    else pure 0
                let q_c := dmnCoordSubQueryBound descs.length k ε δ
                let R_sim := boostReps (3 / 10) (δ₄ / max 1 (q_c : ℝ))
                simulateExactOracles descs.get R_sim P_coord
              else pure 0)
            (getOraclesQueryBound k (ε / 6) δ₄ + (range (m_max + 1)).sup qSimFn) := by
        refine hq_ora.bind fun descs ↦ ?_
        split_ifs with hok
        · have hM1 : 1 ≤ M_pairs := le_max_left 1 _
          set q_c := dmnCoordSubQueryBound descs.length k ε δ
          set R_sim := boostReps (3 / 10) (δ₄ / max 1 (q_c : ℝ))
          have hR1 : 1 ≤ R_sim := boostReps_pos _ _
          have hsim_q := isQueryBounded_simulateExactOracles hM1 hok.2 hR1
            (hP_coord_q descs.length)
          exact hsim_q.mono (Finset.le_sup (f := qSimFn)
            (mem_range.mpr (Nat.lt_succ_of_le hok.1)))
        · exact (OracleComp.IsCostBounded.pure 0 0).mono (Nat.zero_le _)
      refine ⟨htot_q, ?_⟩
      let TargetBad : Set ℝ :=
        {α : ℝ |
          ¬(α ≤ corrWithClass F (juntas ι k') + ε ∧
            corrWithClass F (juntas ι k) - ε ≤ α)}
      let GoodDescs : Set (List (OracleDesc ι)) :=
        {descs | ValidOracleDescs f k (ε / 6) (1 / 10) δ₄ descs}
      have hGoodDescs_c :
          ((evalQueryAlg (getApproxOracles k (ε / 6) (1 / 10) δ₄) f).toOuterMeasure
            GoodDescsᶜ).toReal ≤ δ₄ := hprob_ora
      simp only [evalQueryAlg_bind]
      refine (toOuterMeasure_bind_le_add (δ₂ := 3 * δ₄) _ _ GoodDescs TargetBad
        hGoodDescs_c (by positivity) fun descs hdescs ↦ ?_).trans_eq (by dsimp [δ₄]; ring)
      obtain ⟨hlen, S, jFn, hinj, himg, hcov, hr_props, _⟩ := hdescs
      have hok : descs.length ≤ m_max ∧
          ∀ r : Fin descs.length, (descs.get r).numPairs ≤ M_pairs :=
        ⟨hlen, fun r ↦ ((hr_props r).1).le⟩
      rw [ite_eq_left hok]
      let P_coord : WithCoordAlg ι descs.length ℝ :=
        algReduceOracles descs.length k (ε / 3) δ₄ >>= fun chosen ↦
          if #chosen ≤ k'_max then
            reindexCoordAlg (chosen.orderEmbOfFin rfl)
              (algEstimateImplicitL1 #chosen (ε / 3) δ₄)
          else pure 0
      set q_c := dmnCoordSubQueryBound descs.length k ε δ
      set R_sim := boostReps (3 / 10) (δ₄ / max 1 (q_c : ℝ))
      have hM1 : 1 ≤ M_pairs := le_max_left 1 _
      have hR1 : 1 ≤ R_sim := boostReps_pos _ _
      have hsim_tv := (simulateExactOracles_spec (jFn := jFn) f hM1 (fun r ↦ ((hr_props r).1).le)
        (fun r ↦ ((hr_props r).2.1).mono (by norm_num))
        hR1 (hP_coord_q descs.length) TargetBad).2
      have htv_le :
          |((evalQueryAlg (simulateExactOracles descs.get R_sim P_coord) f).toOuterMeasure
              TargetBad).toReal -
            ((evalWithCoord P_coord f jFn).toOuterMeasure TargetBad).toReal| ≤ δ₄ := by
        refine hsim_tv.trans ?_
        have hexp := exp_boostReps_le (by norm_num : (0 : ℝ) < 3 / 10)
          (by positivity : 0 < δ₄ / max 1 (q_c : ℝ))
        calc (q_c : ℝ) * Real.exp (-2 * (R_sim : ℝ) * (3 / 10 : ℝ) ^ 2)
            ≤ (q_c : ℝ) * (δ₄ / max 1 (q_c : ℝ)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ max 1 (q_c : ℝ) * (δ₄ / max 1 (q_c : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 (q_c : ℝ)) (by positivity)
          _ = δ₄ := mul_div_cancel₀ δ₄ (by positivity)
      have hcoord_corr : corrWithClass F (juntas ι k) - corrWithClass F (juntasOn S k) ≤
          ε / 3 := by
        have hd_S := distToClass_juntasOn_sub_le hk1 f (by positivity : 0 ≤ ε / 6) hcov
        have hd1 := distToClass_eq_of_nonempty f (juntasOn_nonempty S k)
        have hd2 := distToClass_eq_of_nonempty f (juntas_nonempty k)
        have h1 := (abs_le.mp hd_S).2
        linarith
      have hred_prob := (lemma_dmn_improvement_correctness k f hinj
        (by positivity : 0 < ε / 3) hδ₄).2
      let GoodChosen : Set (Finset (Fin descs.length)) :=
        {chosen | #chosen ≤ k'_max ∧
          corrWithClass F (juntasOn (univ.image jFn) k) -
            corrWithClass F (juntasOn (chosen.image jFn) k) ≤ ε / 3}
      have hGoodChosen_c :
          ((evalWithCoord (algReduceOracles descs.length k (ε / 3) δ₄) f jFn).toOuterMeasure
            GoodChosenᶜ).toReal ≤ δ₄ := hred_prob
      have hideal_le :
          ((evalWithCoord P_coord f jFn).toOuterMeasure TargetBad).toReal ≤ 2 * δ₄ := by
        dsimp [P_coord]
        rw [evalWithCoord_bind, show 2 * δ₄ = δ₄ + δ₄ by ring]
        refine toOuterMeasure_bind_le_add _ _ GoodChosen TargetBad
          hGoodChosen_c hδ₄.le fun chosen hchosen ↦ ?_
        obtain ⟨hc_card, hcorr_loss⟩ := hchosen
        rw [ite_eq_left hc_card]
        let idx := chosen.orderEmbOfFin rfl
        have hinj_idx : Function.Injective (jFn ∘ idx) := hinj.comp idx.injective
        have himg_idx : univ.image (jFn ∘ idx) = chosen.image jFn := by
          have h1 : univ.image idx = chosen := by
            refine eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
            · obtain ⟨r, _, rfl⟩ := mem_image.mp hu
              exact Finset.orderEmbOfFin_mem chosen rfl r
            · rw [card_image_of_injective univ idx.injective, card_univ, Fintype.card_fin]
          rw [← image_image, h1]
        have hrw_ev := (reindexCoordAlg_spec idx
          (isQueryBounded_algEstimateImplicitL1 (ι := ι) #chosen (ε / 3) δ₄) f jFn).2
        rw [hrw_ev]
        have hest_sp := (algEstimateImplicitL1_spec f hinj_idx
          (by positivity : 0 < ε / 3) hδ₄).2
        refine le_trans ?_ hest_sp
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono fun α_est hbad ↦ ?_)
        by_contra hlt_est
        simp only [Set.mem_ofPred_eq, not_le] at hlt_est
        apply hbad
        rw [himg_idx] at hlt_est
        set S' := chosen.image jFn
        have hcard_S' : #S' ≤ k' := by
          rw [hk'_eq, card_image_of_injective chosen hinj]
          exact hc_card
        have hbdd_j (G : Set ((ι → Bool) → Bool)) :
            BddAbove ((fun g ↦ corr F (toRealSign g)) '' G) :=
          Set.Finite.bddAbove ((Set.toFinite G).image _)
        have hsub_k' : juntasSub S' ⊆ juntas ι k' := fun g hg ↦ ⟨S', hcard_S', hg⟩
        have hle_k' : corrWithClass F (juntasSub S') ≤ corrWithClass F (juntas ι k') :=
          csSup_le_csSup (hbdd_j _) ((juntasSub_nonempty S').image _) (Set.image_mono hsub_k')
        have hsub_S'k : juntasOn S' k ⊆ juntasSub S' :=
          fun g ⟨T₀, hT₀, _, hg⟩ ↦ hg.mono (Finset.coe_subset.mpr hT₀)
        have hge_S'k : corrWithClass F (juntasOn S' k) ≤ corrWithClass F (juntasSub S') :=
          csSup_le_csSup (hbdd_j _) ((juntasOn_nonempty S' k).image _) (Set.image_mono hsub_S'k)
        rw [himg] at hcorr_loss
        have hest_ub := (abs_lt.mp hlt_est).2
        have hest_lb := (abs_lt.mp hlt_est).1
        exact ⟨by linarith, by linarith⟩
      linarith [(abs_le.mp htv_le).2]

/-- Distance estimator `(1 - α) / 2` wrapping `algImprovedDMNCorr k (2 * ε) δ`
(`theorem:improved-dmn`, `main-no-comments.tex:174-181`). -/
public noncomputable def algImprovedDMN {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (ε δ : ℝ) : QueryAlg ι ℝ :=
  (fun α ↦ (1 - α) / 2) <$> algImprovedDMNCorr k (2 * ε) δ

/-- Theorem 1.4 (`theorem:improved-dmn`, `main-no-comments.tex:174-181`): for every `k : ℕ` and
`0 < ε`, `algImprovedDMN k ε (1 / 100)` uses `improvedDMNCorrQueryBound k (2 * ε) (1 / 100)`
queries (`poly(k, 1/ε)`, independent of `Fintype.card ι`) and with probability at least `0.99`
(failure probability `≤ 1 / 100`) returns `d` satisfying
`d ≤ distToClass f (juntas ι k) + ε` and `distToClass f (juntas ι k') - ε ≤ d` with
`k' = dmnPrunedCount k (2 * ε) (1 / 100) ≤ 1500 * k / ε²`. -/
public theorem theorem_improved_dmn {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (f : (ι → Bool) → Bool) {ε : ℝ} (hε : 0 < ε) :
    let k' := dmnPrunedCount k (2 * ε) (1 / 100)
    (k' : ℝ) ≤ 1500 * (k : ℝ) / ε ^ 2 ∧
      ProbOracleComp.IsQueryBounded (algImprovedDMN (ι := ι) k ε (1 / 100))
        (improvedDMNCorrQueryBound k (2 * ε) (1 / 100)) ∧
      ((evalQueryAlg (algImprovedDMN k ε (1 / 100)) f).toOuterMeasure
        {d : ℝ |
          ¬(d ≤ distToClass f (juntas ι k) + ε ∧
            distToClass f (juntas ι k') - ε ≤ d)}).toReal ≤ 1 / 100 := by
  intro k'
  have hk'_ub : (k' : ℝ) ≤ 1500 * (k : ℝ) / ε ^ 2 := by
    have hlin := dmnPrunedCount_le_linear k (by positivity : 0 < 2 * ε)
      (by norm_num : (0 : ℝ) < 1 / 100)
    have hlog800 : Real.log (8 / (1 / 100 : ℝ)) ≤ 10 := by
      rw [show (8 : ℝ) / (1 / 100) = 800 by norm_num]
      have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h800 : (800 : ℝ) ≤ Real.exp 10 := by
        calc (800 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2_le_exp 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h800
    have hmax10 : max 0 (Real.log (8 / (1 / 100 : ℝ))) ≤ 10 := max_le (by norm_num) hlog800
    calc (k' : ℝ)
        ≤ (542 + 540 * max 0 (Real.log (8 / (1 / 100 : ℝ)))) * (k : ℝ) / (2 * ε) ^ 2 := hlin
      _ ≤ (542 + 540 * 10) * (k : ℝ) / (4 * ε ^ 2) := by
          rw [show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
      _ ≤ 6000 * (k : ℝ) / (4 * ε ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)) (by positivity)
      _ = 1500 * (k : ℝ) / ε ^ 2 := by ring
  obtain ⟨hq, hprob⟩ := theorem_improved_dmn_corr k f (by positivity : 0 < 2 * ε)
    (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨hk'_ub, isQueryBounded_map _ hq, ?_⟩
  simp only [algImprovedDMN, evalQueryAlg_map, PMF.toOuterMeasure_map_apply]
  refine le_trans ?_ hprob
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun α hbad hgood ↦ hbad ?_)
  have hd_k := distToClass_eq_of_nonempty f (juntas_nonempty k)
  have hd_k' := distToClass_eq_of_nonempty f (juntas_nonempty k')
  exact ⟨by linarith [hgood.2], by linarith [hgood.1]⟩

/-- Relaxed `(k, O(k/ε²), γ, γ + ε)` tolerant junta tester from Theorem 1.3
(`theorem:improved-dmn-intro`, `main-no-comments.tex:167-170,182-184`). -/
public noncomputable def algImprovedDMNTester {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (γ ε : ℝ) : QueryAlg ι Bool :=
  (fun α ↦ decide ((1 - α) / 2 < γ + ε / 2)) <$> algImprovedDMNCorr k (2 * ε / 3) (1 / 3)

/-- Arity lower bound `k ≤ k'` for `dmnPrunedCount` in the non-trivial regime `k > 0`,
`2 * ε / 3 < 1` (helper for Theorem 1.3, `main-no-comments.tex:167-170`). -/
public theorem theorem_improved_dmn_intro
    (k : ℕ) {γ ε : ℝ} (_hγ : 0 ≤ γ) (hε : 0 < ε) :
    let k' := dmnPrunedCount k (2 * ε / 3) (1 / 3)
    k ≤ k' ∨ 1 ≤ 2 * ε / 3 ∨ k = 0 := by
  intro k'
  by_cases hk0 : k = 0
  · exact Or.inr (Or.inr hk0)
  · by_cases hε_big : 1 ≤ 2 * ε / 3
    · exact Or.inr (Or.inl hε_big)
    · left
      simp only [k', dmnPrunedCount, hk0, hε_big, or_self, ↓reduceIte]
      push Not at hε_big
      have hmin : min 2 ((2 * ε / 3) / 3) = 2 * ε / 9 := by
        rw [show (2 * ε / 3) / 3 = 2 * ε / 9 by ring]
        exact min_eq_right (by linarith)
      rw [hmin]
      refine pruneRoundCount_ge_of_le ?_
      have hlog_pos : 0 ≤ Real.log (2 / ((1 / 3 : ℝ) / 4)) :=
        Real.log_nonneg (by norm_num)
      have hsq_le : (2 * ε / 9) ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

/-- Full specification of **Theorem 1.3 (`theorem:improved-dmn-intro`,
`main-no-comments.tex:167-170`)**: using `k' = max k (dmnPrunedCount k (2 * ε / 3) (1 / 3))`
(`k ≤ k'` and `(k' : ℝ) ≤ 10000 * k / ε²` whenever `ε ≤ 1`), `algImprovedDMNTester k γ ε` satisfies
`IsTolerantJuntaTester` with worst-case query bound
`improvedDMNCorrQueryBound k (2 * ε / 3) (1 / 3)`. -/
public theorem theorem_improved_dmn_intro_tester {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let k' := max k (dmnPrunedCount k (2 * ε / 3) (1 / 3))
    k ≤ k' ∧
      (dmnPrunedCount k (2 * ε / 3) (1 / 3) : ℝ) ≤ 10000 * (k : ℝ) / ε ^ 2 ∧
      IsTolerantJuntaTester (algImprovedDMNTester (ι := ι) k γ ε) k k' γ (γ + ε)
        (improvedDMNCorrQueryBound k (2 * ε / 3) (1 / 3)) := by
  intro k'
  have hk'_ub : (dmnPrunedCount k (2 * ε / 3) (1 / 3) : ℝ) ≤ 10000 * (k : ℝ) / ε ^ 2 := by
    have hlin := dmnPrunedCount_le_linear k (by positivity : 0 < 2 * ε / 3)
      (by norm_num : (0 : ℝ) < 1 / 3)
    have hlog24 : Real.log (8 / (1 / 3 : ℝ)) ≤ 5 := by
      rw [show (8 : ℝ) / (1 / 3) = 24 by norm_num]
      have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h24 : (24 : ℝ) ≤ Real.exp 5 := by
        calc (24 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2_le_exp 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h24
    have hmax5 : max 0 (Real.log (8 / (1 / 3 : ℝ))) ≤ 5 := max_le (by norm_num) hlog24
    calc (dmnPrunedCount k (2 * ε / 3) (1 / 3) : ℝ)
        ≤ (542 + 540 * max 0 (Real.log (8 / (1 / 3 : ℝ)))) * (k : ℝ) / (2 * ε / 3) ^ 2 := hlin
      _ ≤ (542 + 540 * 5) * (k : ℝ) / (4 * ε ^ 2 / 9) := by
          rw [show (2 * ε / 3) ^ 2 = 4 * ε ^ 2 / 9 by ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
      _ = 7294.5 * (k : ℝ) / ε ^ 2 := by ring
      _ ≤ 10000 * (k : ℝ) / ε ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)) (by positivity)
  refine ⟨le_max_left k _, hk'_ub, ?_⟩
  refine {
    queryBounded := isQueryBounded_map _
      (theorem_improved_dmn_corr (ι := ι) k (fun _ ↦ false)
        (by positivity : 0 < 2 * ε / 3) (by norm_num : (0 : ℝ) < 1 / 3)).1
    accept_close := fun f hclose ↦ by
      obtain ⟨_, hprob⟩ := theorem_improved_dmn_corr k f
        (by positivity : 0 < 2 * ε / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      set pCorr := evalQueryAlg (algImprovedDMNCorr k (2 * ε / 3) (1 / 3)) f
      set pOut := evalQueryAlg (algImprovedDMNTester k γ ε) f
      have hpOut : pOut = pCorr.map (fun α ↦ decide ((1 - α) / 2 < γ + ε / 2)) := by
        simp only [pOut, pCorr, algImprovedDMNTester, evalQueryAlg_map]
      have htot := Cslib.Probability.PMF.sum_toReal pOut
      rw [Fintype.sum_bool] at htot
      have hfalse_le : (pOut false).toReal ≤ 1 / 3 := by
        have hsingleton : (pOut false).toReal = (pOut.toOuterMeasure {false}).toReal := by
          rw [PMF.toOuterMeasure_apply_singleton]
        rw [hsingleton, hpOut, PMF.toOuterMeasure_map_apply]
        refine le_trans ?_ hprob
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono fun α hα hgood ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
          not_lt] at hα
        have hd_k := distToClass_eq_of_nonempty f (juntas_nonempty k)
        linarith [hgood.2]
      change 2 / 3 ≤ (pOut true).toReal
      linarith
    reject_far := fun f hfar ↦ by
      obtain ⟨_, hprob⟩ := theorem_improved_dmn_corr k f
        (by positivity : 0 < 2 * ε / 3) (by norm_num : (0 : ℝ) < 1 / 3)
      set k₀ := dmnPrunedCount k (2 * ε / 3) (1 / 3)
      have hdist_mono : distToClass f (juntas ι k') ≤ distToClass f (juntas ι k₀) := by
        have hsub : juntas ι k₀ ⊆ juntas ι k' := fun g ⟨T, hT, hg⟩ ↦
          ⟨T, hT.trans (le_max_right k k₀), hg⟩
        exact csInf_le_csInf ⟨0, by rintro _ ⟨g, _, rfl⟩; exact relDist_nonneg f g⟩
          ((juntas_nonempty k₀).image _) (Set.image_mono hsub)
      set pCorr := evalQueryAlg (algImprovedDMNCorr k (2 * ε / 3) (1 / 3)) f
      set pOut := evalQueryAlg (algImprovedDMNTester k γ ε) f
      have hpOut : pOut = pCorr.map (fun α ↦ decide ((1 - α) / 2 < γ + ε / 2)) := by
        simp only [pOut, pCorr, algImprovedDMNTester, evalQueryAlg_map]
      have hsingleton : (pOut true).toReal = (pOut.toOuterMeasure {true}).toReal := by
        rw [PMF.toOuterMeasure_apply_singleton]
      change (pOut true).toReal ≤ 1 / 3
      rw [hsingleton, hpOut, PMF.toOuterMeasure_map_apply]
      refine le_trans ?_ hprob
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun α hα hgood ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hα
      have hd_k₀ := distToClass_eq_of_nonempty f (juntas_nonempty k₀)
      linarith [hgood.1]
  }

/-! ### Explicit Parity Far-From-Juntas Witness & Joint Non-Vacuity -/

/-- Full parity function on `Fin n → Bool`, whose `{±1}` truth table equals `chi ℝ univ`. -/
public noncomputable def fullParity (n : ℕ) (x : Fin n → Bool) : Bool :=
  signRound (chi ℝ (univ : Finset (Fin n))) x

/-- Whenever `k' < n`, `fullParity n` has exact distance `1 / 2` to `juntas (Fin n) k'`. -/
public theorem distToClass_fullParity_eq_half {n k' : ℕ} (hk' : k' < n) :
    distToClass (fullParity n) (juntas (Fin n) k') = 1 / 2 := by
  have hsign (x : Fin n → Bool) :
      toRealSign (fullParity n) x = chi ℝ (univ : Finset (Fin n)) x := by
    have habs : |chi ℝ (univ : Finset (Fin n)) x| = 1 := by
      rw [chi, Finset.abs_prod]
      simp
    exact toRealSign_signRound_of_abs_eq_one habs
  have hcorr0 (g : (Fin n → Bool) → Bool) (hg : g ∈ juntas (Fin n) k') :
      corr (toRealSign (fullParity n)) (toRealSign g) = 0 := by
    obtain ⟨T, hTk', hdep⟩ := hg
    have hnot_univ : ¬((univ : Finset (Fin n)) ⊆ T) := by
      intro hsub
      have := card_le_card hsub
      simp only [card_univ, Fintype.card_fin] at this
      omega
    have hdep_sign : DependsOn (toRealSign g) (T : Set (Fin n)) :=
      fun x y hxy ↦ congrArg signVal (hdep hxy)
    have hfc0 : fourierCoeff (toRealSign g) (univ : Finset (Fin n)) = 0 :=
      fourierCoeff_eq_zero_of_dependsOn hdep_sign (by simpa using hnot_univ)
    calc corr (toRealSign (fullParity n)) (toRealSign g)
        = 𝔼 x, chi ℝ (univ : Finset (Fin n)) x * toRealSign g x :=
          expect_congr rfl fun x _ ↦ by rw [hsign x]
      _ = fourierCoeff (toRealSign g) (univ : Finset (Fin n)) := by
          simp [fourierCoeff, mul_comm]
      _ = 0 := hfc0
  rw [distToClass_eq_of_nonempty (fullParity n) (juntas_nonempty k')]
  have hc_eq0 : corrWithClass (toRealSign (fullParity n)) (juntas (Fin n) k') = 0 := by
    apply le_antisymm
    · refine csSup_le ((juntas_nonempty k').image _) ?_
      rintro _ ⟨g, hg, rfl⟩
      dsimp only; rw [hcorr0 g hg]
    · exact (juntas_corr_and_dist_bounds (fullParity n) k').1.1
  rw [hc_eq0]
  ring

/-- Non-degenerate joint non-vacuity witness for Theorem 1.3 (`theorem_improved_dmn_intro_tester`):
for `k = 1`, `γ = 1 / 4`, `ε = 1 / 8`, on ambient hypercube `Fin (k' + 1) → Bool`, both the
completeness hypothesis (`f_close x = xor (x 0) (x 1 && x 2)`) and the soundness hypothesis
(`fullParity (k' + 1)`) are inhabited by genuine non-constant Boolean functions. -/
public theorem improved_dmn_nonvacuous :
    let k' := max 1 (dmnPrunedCount 1 (2 * (1 / 8 : ℝ) / 3) (1 / 3))
    let n := k' + 3
    ∃ (f_close f_far : (Fin n → Bool) → Bool),
      f_close ≠ (fun _ ↦ false) ∧ f_close ≠ (fun _ ↦ true) ∧
      distToClass f_close (juntas (Fin n) 1) ≤ 1 / 4 ∧
      2 / 3 ≤ acceptProb (algImprovedDMNTester 1 (1 / 4) (1 / 8)) f_close ∧
      1 / 4 + 1 / 8 ≤ distToClass f_far (juntas (Fin n) k') ∧
      acceptProb (algImprovedDMNTester 1 (1 / 4) (1 / 8)) f_far ≤ 1 / 3 := by
  intro k' n
  have htester := (theorem_improved_dmn_intro_tester (ι := Fin n) 1 (1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 8)).2.2
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let f_close : (Fin n → Bool) → Bool := fun x ↦ xor (x i0) (x i1 && x i2)
  have hf_ne_f : f_close ≠ (fun _ ↦ false) := by
    intro h
    have := congrFun h (fun i ↦ decide (i = i0))
    simp [f_close, i0, i1, i2] at this
  have hf_ne_t : f_close ≠ (fun _ ↦ true) := by
    intro h
    have := congrFun h (fun _ ↦ false)
    simp [f_close] at this
  have hdist_close : distToClass f_close (juntas (Fin n) 1) ≤ 1 / 4 := by
    have hdict_mem : dictator i0 ∈ juntas (Fin n) 1 :=
      ⟨{i0}, by simp, fun x y hxy ↦ hxy i0 (by simp)⟩
    have hle_d : distToClass f_close (juntas (Fin n) 1) ≤ relDist f_close (dictator i0) :=
      csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact relDist_nonneg _ g⟩ ⟨dictator i0, hdict_mem, rfl⟩
    refine hle_d.trans ?_
    rw [relDist_eq_one_sub_boolCorr_div_two]
    have hbc : boolCorr f_close (dictator i0) = 1 / 2 := by
      have hpt (x : Fin n → Bool) :
          toRealSign f_close x * toRealSign (dictator i0) x =
            if x i1 && x i2 then -1 else 1 := by
        change signVal (xor (x i0) (x i1 && x i2)) * signVal (x i0) = _
        cases x i0 <;> cases x i1 <;> cases x i2 <;> norm_num [signVal]
      change (𝔼 x : Fin n → Bool, toRealSign f_close x * toRealSign (dictator i0) x) = 1 / 2
      simp_rw [hpt]
      have hexp :
          (fun x : Fin n → Bool ↦ if (x i1 && x i2) = true then (-1 : ℝ) else 1) =
          fun x ↦ (1 : ℝ) / 2 + (1 / 2) * chi ℝ {i1} x + (1 / 2) * chi ℝ {i2} x -
            (1 / 2) * chi ℝ ({i1, i2} : Finset (Fin n)) x := by
        ext x
        have h12 : i1 ≠ i2 := by simp [i1, i2]
        rw [chi_singleton, chi_singleton, chi_eq_prod_signVal, prod_pair h12]
        cases x i1 <;> cases x i2 <;> norm_num [signVal]
      rw [hexp, expect_sub_distrib, expect_add_distrib, expect_add_distrib,
        expect_const univ_nonempty, ← mul_expect, ← mul_expect, ← mul_expect,
        expect_chi, expect_chi, expect_chi]
      have hne1 : ({i1} : Finset (Fin n)) ≠ ∅ := singleton_ne_empty i1
      have hne2 : ({i2} : Finset (Fin n)) ≠ ∅ := singleton_ne_empty i2
      have hne12 : ({i1, i2} : Finset (Fin n)) ≠ ∅ := insert_ne_empty i1 {i2}
      simp only [hne1, hne2, hne12, ↓reduceIte, mul_zero, add_zero, sub_zero]
    linarith
  let f_far := fullParity n
  have hdist_far : 1 / 4 + 1 / 8 ≤ distToClass f_far (juntas (Fin n) k') := by
    rw [distToClass_fullParity_eq_half (by omega : k' < n)]
    norm_num
  exact ⟨f_close, f_far, hf_ne_f, hf_ne_t, hdist_close,
    htester.accept_close f_close hdist_close, hdist_far, htester.reject_far f_far hdist_far⟩

end ImprovedDMN

end Papers.arxiv_2106_00287
