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

public import Papers.arxiv_2106_00287.PhaseOneBranching

import CslibFrontier.Foundations.BooleanAnalysis.Noise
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-One Complexity Bounds & Phase-Two Low-Level Analysis (§5.1–5.2 & Appendix A)

Formalizes the Phase-One sub-exponential query-complexity claims, the single-`z` node-sampling
counterexample, and Section 5.2's Phase-Two low-degree correlation estimation of Iyer, Tal, and
Whitmeyer (`arXiv:2106.00287`, `main-no-comments.tex:1193-1368,1523-1545`) under standard Lean
axioms:

* **`phase_one_single_z_counterexample`**: `0-sorry` counterexample showing that drawing a single
  shared restriction `z` per node in Algorithm 5 (`main-no-comments.tex:1099`) caps the per-node
  hit probability at `1 / 2 < 9 / 10` for all `r : ℕ`.
* **Claim 5.5a (`claim_phase_one_query_complexity`, `main-no-comments.tex:1193-1201`)** and
  **Claim A.1 (`claim_phase_one_mass_query_complexity`, `main-no-comments.tex:1523-1529`)**:
  explicit $2^{\tilde{O}(\sqrt{k/\varepsilon})}$ and $2^{\tilde{O}(\sqrt{k}\log(1/\varepsilon))}$
  bounds on `phaseOneTreeQueryBound`.
* **Claim 5.5 (`claim_cor_noise_to_cor_noise_low_deg`, `main-no-comments.tex:1247-1274`)**:
  truncating `T_ρ(f_{B → z})` at degree `⌊√(k/ε) ln(1/ε)⌋` changes `corr(·, J_U)` by at most `ε`.
* **Claim 5.6 (`claim_cor_to_cor_noise`, `main-no-comments.tex:1278-1306`)** and
  **`claim_cor_to_cor_noise_literal_rho_counterexample`**: noise stability of expected
  post-restriction junta correlation at `ρ = 1 - √(ε/k)`, paired with a `0-sorry` counterexample to
  the literal reciprocal formula `1 - √(k/ε)` on line 1279.
* **Lemma 5.7 (`algPhaseTwo`, `lemma_phase_two_correctness`, `main-no-comments.tex:1311-1367`)**:
  simultaneous low-degree Fourier estimation and `k`-junta correlation maximization in
  $\log(1/\delta) \cdot 2^{\tilde{O}(\sqrt{k/\varepsilon})}$ queries.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

/-! ### Single-`z` Node-Sampling Counterexample for Algorithm 5 (`main-no-comments.tex:1099`) -/

section SingleZCounterexample

/-- Test Boolean function on `Fin 6 → Bool` witnessing that drawing a single restriction `z` per
node before sampling `M_1, ..., M_r` (`main-no-comments.tex:1099-1106`) caps the per-node hit
probability at `1 / 2 < 9 / 10` for all `r : ℕ`:
`f(x) = x_4 ⊕ x_5` when `x_0 = true`, and `f(x) = x_1 ⊕ x_2 ⊕ x_3` when `x_0 = false`. -/
@[expose] public def singleZCounterexampleFn (x : Fin 6 → Bool) : Bool :=
  if x 0 then xor (x 4) (x 5) else xor (x 1) (xor (x 2) (x 3))

/-- Counterexample for the literal single-`z`-per-node pseudocode of Algorithm 5
(`main-no-comments.tex:1099-1106,1181`): for `k = 4`, `ε = 1 / 2`, `κ = 2 = ⌈√(ε k)⌉`,
`T = {0, 1, 2, 3}`, and `B = {0} ⊆ T`, `singleZCounterexampleFn` achieves its maximum `4`-junta
correlation on `T`, has post-restriction Fourier mass `1 / 2 > ε² / 4 = 1 / 16` strictly above
level `κ` inside `T \ B`, yet under exact `λ_U`-proportional sampling with a single shared
`zFull` per node, for every `r : ℕ` and every grid resolution `1 ≤ Q_grid`, the probability that
at least one of `M_1, ..., M_r` lands inside `T \ B` is at most `1 / 2 < 9 / 10`. -/
public theorem phase_one_single_z_counterexample (r Q_grid : ℕ) (hQ : 1 ≤ Q_grid) :
    let f := singleZCounterexampleFn
    let T : Finset (Fin 6) := {0, 1, 2, 3}
    let B : Finset (Fin 6) := {0}
    let rem : Finset (Fin 6) := univ \ B
    let e : Fin #rem ↪o Fin 6 := rem.orderEmbOfFin rfl
    have hne : Nonempty (KappaSubset #rem 2) :=
      nonempty_kappaSubset (by decide : 2 ≤ #((univ : Finset (Fin 6)) \ {0}))
    #T = 4 ∧ B ⊆ T ∧
      corrWithClass (toRealSign f) (juntasSub T) =
        corrWithClass (toRealSign f) (juntas (Fin 6) 4) ∧
      (1 / 2 : ℝ) ^ 2 / 4 <
        (𝔼 z : Fin 6 → Bool,
          ∑ S with S ⊆ T \ B ∧ 2 < #S,
            fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2) ∧
      ((((PMF.uniformOfFintype (Fin 6 → Bool)).bind fun zFull ↦
          Cslib.Probability.PMF.pi fun _ : Fin r ↦
            evalWithCoord
              (@sampleProportional _ _ (KappaSubset #rem 2) _ hne
                (fun u ↦ lambdaSet 4 u.1
                  (fun x ↦ implicitJunta f id (embedCoord e x zFull))) Q_grid)
              f id).toOuterMeasure
        {Ms : Fin r → KappaSubset #rem 2 |
          ∃ j : Fin r, (Ms j).1.image e ⊆ T \ B}).toReal ≤ 1 / 2) := by
  intro f T B rem e hne
  have hcardT : #T = 4 := by decide
  have hBT : B ⊆ T := by decide
  have himp_id : implicitJunta f id = toRealSign f := implicitJunta_id f
  have hc123 (x : Fin 6 → Bool) : chi ℝ ({1, 2, 3} : Finset (Fin 6)) x =
      signVal (x 1) * (signVal (x 2) * signVal (x 3)) := by
    rw [chi_eq_prod_signVal, prod_insert (by decide), prod_pair (by decide)]
  have hc0123 (x : Fin 6 → Bool) : chi ℝ ({0, 1, 2, 3} : Finset (Fin 6)) x =
      signVal (x 0) * chi ℝ ({1, 2, 3} : Finset (Fin 6)) x := by
    rw [chi_eq_prod_signVal, prod_insert (by decide), ← chi_eq_prod_signVal]
  have hc45 (x : Fin 6 → Bool) : chi ℝ ({4, 5} : Finset (Fin 6)) x =
      signVal (x 4) * signVal (x 5) := by
    rw [chi_eq_prod_signVal, prod_pair (by decide)]
  have hc045 (x : Fin 6 → Bool) : chi ℝ ({0, 4, 5} : Finset (Fin 6)) x =
      signVal (x 0) * chi ℝ ({4, 5} : Finset (Fin 6)) x := by
    rw [chi_eq_prod_signVal, prod_insert (by decide), ← chi_eq_prod_signVal]
  have hf_fourier : toRealSign f = fun x ↦
      (1 / 2 : ℝ) * chi ℝ ({1, 2, 3} : Finset (Fin 6)) x +
      (1 / 2 : ℝ) * chi ℝ ({0, 1, 2, 3} : Finset (Fin 6)) x +
      (1 / 2 : ℝ) * chi ℝ ({4, 5} : Finset (Fin 6)) x -
      (1 / 2 : ℝ) * chi ℝ ({0, 4, 5} : Finset (Fin 6)) x := by
    ext x
    rw [hc0123, hc045, hc123, hc45]
    change signVal (if x 0 then xor (x 4) (x 5) else xor (x 1) (xor (x 2) (x 3))) = _
    cases x 0
    · have hcancel (a b : ℝ) :
          (1 / 2) * a + (1 / 2) * (1 * a) + (1 / 2) * b - (1 / 2) * (1 * b) = a := by ring
      rw [show signVal false = 1 from rfl, hcancel]
      cases x 1 <;> cases x 2 <;> cases x 3 <;> norm_num [signVal]
    · have hcancel (a b : ℝ) :
          (1 / 2) * a + (1 / 2) * (-1 * a) + (1 / 2) * b - (1 / 2) * (-1 * b) = b := by ring
      rw [show signVal true = -1 from rfl, hcancel]
      cases x 4 <;> cases x 5 <;> norm_num [signVal]
  have hproj_chi (U A : Finset (Fin 6)) (x : Fin 6 → Bool) :
      (∑ S with S ⊆ U, fourierCoeff (chi ℝ A) S * chi ℝ S x) =
        if A ⊆ U then chi ℝ A x else 0 := by
    simp_rw [fourierCoeff_chi, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq (univ.filter (· ⊆ U)) A (fun S ↦ chi ℝ S x)]
    simp
  have hproj_any (U : Finset (Fin 6)) (x : Fin 6 → Bool) :
      projAvg U (toRealSign f) x =
        (if ({1, 2, 3} : Finset (Fin 6)) ⊆ U then (1 / 2) * chi ℝ {1, 2, 3} x else 0) +
        (if ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ U then (1 / 2) * chi ℝ {0, 1, 2, 3} x else 0) +
        (if ({4, 5} : Finset (Fin 6)) ⊆ U then (1 / 2) * chi ℝ {4, 5} x else 0) -
        (if ({0, 4, 5} : Finset (Fin 6)) ⊆ U then (1 / 2) * chi ℝ {0, 4, 5} x else 0) := by
    rw [projAvg_eq_sum_fourierCoeff, hf_fourier]
    have hfc_lin (S : Finset (Fin 6)) :
        fourierCoeff (fun y ↦
          (1 / 2 : ℝ) * chi ℝ ({1, 2, 3} : Finset (Fin 6)) y +
          (1 / 2 : ℝ) * chi ℝ ({0, 1, 2, 3} : Finset (Fin 6)) y +
          (1 / 2 : ℝ) * chi ℝ ({4, 5} : Finset (Fin 6)) y -
          (1 / 2 : ℝ) * chi ℝ ({0, 4, 5} : Finset (Fin 6)) y) S =
        (1 / 2) * fourierCoeff (chi ℝ {1, 2, 3}) S +
        (1 / 2) * fourierCoeff (chi ℝ {0, 1, 2, 3}) S +
        (1 / 2) * fourierCoeff (chi ℝ {4, 5}) S -
        (1 / 2) * fourierCoeff (chi ℝ {0, 4, 5}) S := by
      simp only [fourierCoeff, sub_mul, add_mul, mul_assoc, expect_sub_distrib,
        expect_add_distrib, ← mul_expect]
    simp_rw [hfc_lin, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      hproj_chi]
    simp only [mul_ite, mul_zero]
  have hexp_ind (b : Bool) :
      (𝔼 x : Fin 6 → Bool, if x 0 = b then (1 : ℝ) else 0) = 1 / 2 := by
    have hrw : (fun x : Fin 6 → Bool ↦ if x 0 = b then (1 : ℝ) else 0) =
        fun x ↦ (1 : ℝ) / 2 + (signVal b / 2) * chi ℝ ({0} : Finset (Fin 6)) x := by
      ext x; rw [chi_singleton]; cases x 0 <;> cases b <;> norm_num [signVal]
    rw [hrw, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_chi]
    simp
  have habs_chi (A : Finset (Fin 6)) (x : Fin 6 → Bool) : |chi ℝ A x| = 1 := by
    rw [chi, Finset.abs_prod]; simp
  have hcorrT : corrWithClass (toRealSign f) (juntasSub T) = 1 / 2 := by
    rw [(claim_maximum_correlation_junta (toRealSign f) T).2.2]
    have hpt (x : Fin 6 → Bool) :
        |projAvg T (toRealSign f) x| = if x 0 = false then 1 else 0 := by
      rw [hproj_any T x, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), add_zero, sub_zero, hc0123]
      have hfac : (1 / 2 : ℝ) * chi ℝ ({1, 2, 3} : Finset (Fin 6)) x +
          (1 / 2) * (signVal (x 0) * chi ℝ {1, 2, 3} x) =
          ((1 + signVal (x 0)) / 2) * chi ℝ ({1, 2, 3} : Finset (Fin 6)) x := by ring
      rw [hfac, abs_mul, habs_chi, mul_one]
      cases x 0 <;> norm_num [signVal]
    simp_rw [hpt]
    exact hexp_ind false
  have hcorr_all : corrWithClass (toRealSign f) (juntas (Fin 6) 4) = 1 / 2 := by
    apply le_antisymm
    · refine csSup_le ((juntas_nonempty 4).image _) ?_
      rintro _ ⟨g, ⟨U, hU4, hgU⟩, rfl⟩
      refine (expect_mul_signVal_le_expect_abs_subsetProjection (toRealSign f) hgU).trans ?_
      have hnot_both : ¬(({1, 2, 3} : Finset (Fin 6)) ⊆ U ∧ ({4, 5} : Finset (Fin 6)) ⊆ U) := by
        rintro ⟨h1, h2⟩
        have h5 : ({1, 2, 3, 4, 5} : Finset (Fin 6)) ⊆ U := by
          intro i hi
          fin_cases hi <;> [exact h1 (by decide); exact h1 (by decide); exact h1 (by decide);
            exact h2 (by decide); exact h2 (by decide)]
        exact absurd ((card_le_card h5).trans hU4) (by decide)
      by_cases h45 : ({4, 5} : Finset (Fin 6)) ⊆ U
      · have hnot123 : ¬(({1, 2, 3} : Finset (Fin 6)) ⊆ U) := fun h ↦ hnot_both ⟨h, h45⟩
        have hnot0123 : ¬(({0, 1, 2, 3} : Finset (Fin 6)) ⊆ U) :=
          fun h ↦ hnot123 ((by decide : ({1, 2, 3} : Finset (Fin 6)) ⊆ {0, 1, 2, 3}).trans h)
        by_cases h045 : ({0, 4, 5} : Finset (Fin 6)) ⊆ U
        · have hpt (x : Fin 6 → Bool) :
              |projAvg U (toRealSign f) x| = if x 0 = true then 1 else 0 := by
            rw [hproj_any U x, ite_eq_right hnot123, ite_eq_right hnot0123, ite_eq_left h45,
              ite_eq_left h045, hc045]
            have hfac : (0 : ℝ) + 0 + (1 / 2) * chi ℝ {4, 5} x -
                (1 / 2) * (signVal (x 0) * chi ℝ {4, 5} x) =
                ((1 - signVal (x 0)) / 2) * chi ℝ {4, 5} x := by ring
            rw [hfac, abs_mul, habs_chi, mul_one]
            cases x 0 <;> norm_num [signVal]
          simp_rw [hpt]; exact (hexp_ind true).le
        · refine (expect_le_expect (g := fun _ ↦ (1 / 2 : ℝ)) fun x _ ↦ ?_).trans
            (expect_const univ_nonempty _).le
          change |projAvg U (toRealSign f) x| ≤ 1 / 2
          rw [hproj_any U x, ite_eq_right hnot123, ite_eq_right hnot0123, ite_eq_left h45,
            ite_eq_right h045]
          simp [abs_mul, habs_chi]
      · have hnot045 : ¬(({0, 4, 5} : Finset (Fin 6)) ⊆ U) :=
          fun h ↦ h45 ((by decide : ({4, 5} : Finset (Fin 6)) ⊆ {0, 4, 5}).trans h)
        by_cases h0123 : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ U
        · have h123 : ({1, 2, 3} : Finset (Fin 6)) ⊆ U :=
            (by decide : ({1, 2, 3} : Finset (Fin 6)) ⊆ {0, 1, 2, 3}).trans h0123
          have hpt (x : Fin 6 → Bool) :
              |projAvg U (toRealSign f) x| = if x 0 = false then 1 else 0 := by
            rw [hproj_any U x, ite_eq_left h123, ite_eq_left h0123, ite_eq_right h45,
              ite_eq_right hnot045, hc0123]
            have hfac : (1 / 2 : ℝ) * chi ℝ {1, 2, 3} x +
                (1 / 2) * (signVal (x 0) * chi ℝ {1, 2, 3} x) + 0 - 0 =
                ((1 + signVal (x 0)) / 2) * chi ℝ {1, 2, 3} x := by ring
            rw [hfac, abs_mul, habs_chi, mul_one]
            cases x 0 <;> norm_num [signVal]
          simp_rw [hpt]; exact (hexp_ind false).le
        · refine (expect_le_expect (g := fun _ ↦ (1 / 2 : ℝ)) fun x _ ↦ ?_).trans
            (expect_const univ_nonempty _).le
          change |projAvg U (toRealSign f) x| ≤ 1 / 2
          rw [hproj_any U x, ite_eq_right h0123, ite_eq_right h45, ite_eq_right hnot045]
          split_ifs <;> simp [abs_mul, habs_chi]
    · rw [← hcorrT]
      have hsub : juntasSub T ⊆ juntas (Fin 6) 4 := fun g hg ↦ ⟨T, hcardT.le, hg⟩
      exact csSup_le_csSup (Set.Finite.bddAbove ((Set.toFinite _).image _))
        ((juntasSub_nonempty T).image _) (Set.image_mono hsub)
  have hmass_gt :
      (1 / 2 : ℝ) ^ 2 / 4 <
        𝔼 z : Fin 6 → Bool,
          ∑ S with S ⊆ T \ B ∧ 2 < #S,
            fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2 := by
    have hlb : (1 / 2 : ℝ) ≤
        𝔼 z : Fin 6 → Bool,
          ∑ S with S ⊆ T \ B ∧ 2 < #S,
            fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2 := by
      rw [← hexp_ind false]
      refine expect_le_expect fun z _ ↦ ?_
      by_cases hz0 : z 0 = false
      · rw [ite_eq_left hz0]
        have hrestr : restrictOn B z (toRealSign f) = chi ℝ ({1, 2, 3} : Finset (Fin 6)) := by
          ext x
          rw [hc123]
          have hp0 : B.piecewise z x 0 = false := by simp [B, hz0]
          have hp1 : B.piecewise z x 1 = x 1 := B.piecewise_eq_of_notMem z x (by decide)
          have hp2 : B.piecewise z x 2 = x 2 := B.piecewise_eq_of_notMem z x (by decide)
          have hp3 : B.piecewise z x 3 = x 3 := B.piecewise_eq_of_notMem z x (by decide)
          change signVal (if B.piecewise z x 0 then xor (B.piecewise z x 4) (B.piecewise z x 5)
            else xor (B.piecewise z x 1) (xor (B.piecewise z x 2) (B.piecewise z x 3))) = _
          rw [hp0, hp1, hp2, hp3]
          simp [signVal_xor]
        rw [hrestr]
        have hmem123 : ({1, 2, 3} : Finset (Fin 6)) ∈
            univ.filter (fun S : Finset (Fin 6) ↦ S ⊆ T \ B ∧ 2 < #S) := by decide
        have h1 : fourierCoeff (chi ℝ ({1, 2, 3} : Finset (Fin 6))) {1, 2, 3} ^ 2 ≤ _ :=
          single_le_sum (fun _ _ ↦ sq_nonneg _) hmem123
        simpa [fourierCoeff_chi] using h1
      · rw [ite_eq_right hz0]
        exact sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hhit_le :
      ((((PMF.uniformOfFintype (Fin 6 → Bool)).bind fun zFull ↦
          Cslib.Probability.PMF.pi fun _ : Fin r ↦
            evalWithCoord
              (@sampleProportional _ _ (KappaSubset #rem 2) _ hne
                (fun u ↦ lambdaSet 4 u.1
                  (fun x ↦ implicitJunta f id (embedCoord e x zFull))) Q_grid)
              f id).toOuterMeasure
        {Ms : Fin r → KappaSubset #rem 2 |
          ∃ j : Fin r, (Ms j).1.image e ⊆ T \ B}).toReal ≤ 1 / 2) := by
    let ZTrue : Set (Fin 6 → Bool) := {zFull | zFull 0 = true}
    have hZFalse_prob :
        ((PMF.uniformOfFintype (Fin 6 → Bool)).toOuterMeasure ZTrueᶜ).toReal ≤ 1 / 2 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
        Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
      have hrw : (fun zFull : Fin 6 → Bool ↦ if zFull ∈ ZTrueᶜ then (1 : ℝ) else 0) =
          fun zFull ↦ if zFull 0 = false then 1 else 0 := by
        ext zFull; simp [ZTrue]
      rw [hrw, hexp_ind false]
    rw [show (1 / 2 : ℝ) = 1 / 2 + 0 by ring]
    refine toOuterMeasure_bind_le_add _ _ ZTrue _ hZFalse_prob le_rfl fun zFull hz0 ↦ ?_
    have hrem_img : univ.image e = rem := by
      refine eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
      · obtain ⟨idx, _, rfl⟩ := mem_image.mp hi
        exact Finset.orderEmbOfFin_mem rem rfl idx
      · rw [card_image_of_injective univ e.injective, card_univ, Fintype.card_fin]
    have h4_mem : (4 : Fin 6) ∈ univ.image e := by rw [hrem_img]; decide
    have h5_mem : (5 : Fin 6) ∈ univ.image e := by rw [hrem_img]; decide
    obtain ⟨r₄, _, hr₄⟩ := mem_image.mp h4_mem
    obtain ⟨r₅, _, hr₅⟩ := mem_image.mp h5_mem
    have hr₄₅ : r₄ ≠ r₅ := fun heq ↦ by
      have : (4 : Fin 6) = 5 := hr₄.symm.trans ((congrArg e heq).trans hr₅)
      exact absurd this (by decide)
    set g_z : (Fin #rem → Bool) → ℝ := fun x ↦ implicitJunta f id (embedCoord e x zFull)
    have hgz_eq : g_z = chi ℝ ({r₄, r₅} : Finset (Fin #rem)) := by
      ext x
      dsimp [g_z]
      rw [himp_id, chi_eq_prod_signVal, prod_pair hr₄₅]
      have he0 : embedCoord e x zFull 0 = true := by
        have h0_out : (0 : Fin 6) ∉ univ.image e := by rw [hrem_img]; decide
        rw [embedCoord_apply_not_mem e x zFull h0_out]
        exact hz0
      have he4 : embedCoord e x zFull 4 = x r₄ := by
        rw [← hr₄, embedCoord_apply_jFn e.injective]
      have he5 : embedCoord e x zFull 5 = x r₅ := by
        rw [← hr₅, embedCoord_apply_jFn e.injective]
      change signVal (if embedCoord e x zFull 0 then
          xor (embedCoord e x zFull 4) (embedCoord e x zFull 5)
        else xor (embedCoord e x zFull 1)
          (xor (embedCoord e x zFull 2) (embedCoord e x zFull 3))) = _
      rw [he0, he4, he5]
      cases x r₄ <;> cases x r₅ <;> norm_num [signVal]
    let u₄₅ : KappaSubset #rem 2 := ⟨{r₄, r₅}, card_pair hr₄₅⟩
    have hlam_pos : 0 < lambdaSet 4 u₄₅.1 g_z := by
      have hlb := (theorem_ninf_ub_lb_set (U := u₄₅.1) (k := 4)
        ⟨r₄, by simp [u₄₅]⟩ (by rw [u₄₅.2]; decide) g_z).1
      have hni_pos : 0 < lowDegSetNormInf 4 {r₄, r₅} g_z := by
        have hsum := sum_fourierCoeff_sq_le_sum_lowDegreeSetNormalizedInfluence
          (k := 4) (κ := 2) (V := ({r₄, r₅} : Finset (Fin #rem)))
          (by rw [card_pair hr₄₅]; decide) g_z
        have hlhs : (1 : ℝ) ≤ ∑ S with S ⊆ {r₄, r₅} ∧ 2 ≤ #S, fourierCoeff g_z S ^ 2 := by
          have hmem : ({r₄, r₅} : Finset (Fin #rem)) ∈
              univ.filter (fun S ↦ S ⊆ {r₄, r₅} ∧ 2 ≤ #S) := by simp [card_pair hr₄₅]
          have h1 := single_le_sum (f := fun S ↦ fourierCoeff g_z S ^ 2)
            (fun _ _ ↦ sq_nonneg _) hmem
          simpa [hgz_eq, fourierCoeff_chi] using h1
        have hfilt : (univ.filter fun U : Finset (Fin #rem) ↦ U ⊆ {r₄, r₅} ∧ #U = 2) =
            {{r₄, r₅}} := by
          ext U; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun ⟨hsub, h2⟩ ↦ eq_of_subset_of_card_le hsub (by rw [card_pair hr₄₅, h2]),
            fun h ↦ by subst h; exact ⟨Subset.rfl, card_pair hr₄₅⟩⟩
        rw [hfilt, sum_singleton] at hsum
        exact lt_of_lt_of_le zero_lt_one (hlhs.trans hsum)
      dsimp [u₄₅]
      linarith
    have hlam_zero (U : Finset (Fin #rem)) (hU2 : #U = 2) (hneU : U ≠ {r₄, r₅}) :
        lambdaSet 4 U g_z = 0 := by
      rw [hgz_eq]
      refine lambdaSet_eq_zero_of_forall_fourierCoeff_zero fun J z ↦ ?_
      have hnot_sub : ¬(U ⊆ {r₄, r₅}) := fun hsub ↦
        hneU (eq_of_subset_of_card_le hsub (by rw [card_pair hr₄₅, hU2]))
      have hdep_chi : DependsOn (chi ℝ ({r₄, r₅} : Finset (Fin #rem)))
          (({r₄, r₅} : Finset (Fin #rem)) : Set (Fin #rem)) := fun x₁ x₂ hxy ↦ by
        rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
        exact prod_congr rfl fun idx hidx ↦ congrArg signVal (hxy idx (mem_coe.mpr hidx))
      exact fourierCoeff_eq_zero_of_dependsOn
        (DependsOn.restrictCompl hdep_chi (maskFinset J) z) hnot_sub
    set pDraw := evalWithCoord
      (@sampleProportional _ _ (KappaSubset #rem 2) _ hne
        (fun u ↦ lambdaSet 4 u.1 g_z) Q_grid) f id
    have hpDraw_zero :
        (pDraw.toOuterMeasure {u : KappaSubset #rem 2 | u.1.image e ⊆ T \ B}).toReal = 0 := by
      let w (u : KappaSubset #rem 2) : ℕ := Nat.ceil (max 0 (lambdaSet 4 u.1 g_z) * (Q_grid : ℝ))
      have hwu₄₅ : 0 < w u₄₅ :=
        Nat.ceil_pos.mpr (mul_pos (lt_max_of_lt_right hlam_pos) (by positivity))
      have hne_sig : Nonempty (Σ u : KappaSubset #rem 2, Fin (w u)) := ⟨⟨u₄₅, ⟨0, hwu₄₅⟩⟩⟩
      have hev : pDraw =
          (@PMF.uniformOfFintype (Σ u : KappaSubset #rem 2,
            Fin (w u)) _ hne_sig).map Sigma.fst :=
        @evalWith_sampleProportional_of_nonempty _ _ (exactCoordHandler f id)
          (KappaSubset #rem 2) _ hne (fun u ↦ lambdaSet 4 u.1 g_z) Q_grid hne_sig
      rw [hev, PMF.toOuterMeasure_map_apply]
      have hempty : Sigma.fst ⁻¹' {u : KappaSubset #rem 2 | u.1.image e ⊆ T \ B} =
          (∅ : Set (Σ u : KappaSubset #rem 2, Fin (w u))) := by
        ext ⟨u, idx⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hsub
        have hne_u : u.1 ≠ {r₄, r₅} := by
          intro heq
          have h4_in : (4 : Fin 6) ∈ T \ B := by
            apply hsub
            rw [heq]
            exact mem_image.mpr ⟨r₄, by simp, hr₄⟩
          exact absurd h4_in (by decide)
        have hw0 : w u = 0 := by simp [w, hlam_zero u.1 u.2 hne_u]
        exact Nat.not_lt_zero idx.val (hw0 ▸ idx.isLt)
      rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    have hmul := pi_exists_toOuterMeasure_le_mul pDraw
      {u : KappaSubset #rem 2 | u.1.image e ⊆ T \ B} le_rfl hpDraw_zero.le r
    change ((Cslib.Probability.PMF.pi fun _ : Fin r ↦ pDraw).toOuterMeasure
      {Ms : Fin r → KappaSubset #rem 2 | ∃ j : Fin r, (Ms j).1.image e ⊆ T \ B}).toReal ≤
      (r : ℝ) * 0 at hmul
    have hnn := ENNReal.toReal_nonneg
      (a := (Cslib.Probability.PMF.pi fun _ : Fin r ↦ pDraw).toOuterMeasure
        {Ms : Fin r → KappaSubset #rem 2 | ∃ j : Fin r, (Ms j).1.image e ⊆ T \ B})
    linarith
  exact ⟨hcardT, hBT, hcorrT.trans hcorr_all.symm, hmass_gt, hhit_le⟩

end SingleZCounterexample

/-! ### Explicit Sub-Exponential Query Bounds: Claims 5.5a & A.1 -/

section PhaseOneComplexity

/-- Upper bound `m.choose κ ≤ m ^ κ` for all `m, κ : ℕ`. -/
public theorem nat_choose_le_pow : ∀ (m κ : ℕ), m.choose κ ≤ m ^ κ
  | m, 0 => by simp
  | 0, κ + 1 => by simp
  | m + 1, κ + 1 => by
    calc (m + 1).choose (κ + 1)
        = m.choose κ + m.choose (κ + 1) := Nat.choose_succ_succ m κ
      _ ≤ m ^ κ + m ^ (κ + 1) :=
          Nat.add_le_add (nat_choose_le_pow m κ) (nat_choose_le_pow m (κ + 1))
      _ = m ^ κ * (m + 1) := by rw [pow_succ]; ring
      _ ≤ (m + 1) ^ κ * (m + 1) :=
          Nat.mul_le_mul_right (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) κ)
      _ = (m + 1) ^ (κ + 1) := (pow_succ (m + 1) κ).symm

/-- Elementary upper bound `Real.exp 1 ≤ 3` via `(5 / 6) ^ 6 ≥ 1 / 3`. -/
public theorem exp_one_le_three : Real.exp 1 ≤ 3 := by
  have hhalf : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have := Real.add_one_le_exp (-1 / 6 : ℝ)
    have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1 / 6) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 6
    have hexp6 : Real.exp (-1 / 6 : ℝ) ^ 6 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hnum : (1 / 3 : ℝ) ≤ (5 / 6) ^ 6 := by norm_num
    linarith
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at hhalf
  linarith

/-- Algebraic upper bound `(fourierSampleCount α β : ℝ) ≤ 5 * (1 / β) * (1 / α) ^ 2` for
`0 < α ≤ 1` and `0 < β ≤ 1`. -/
public theorem fourierSampleCount_le_inv {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (fourierSampleCount α β : ℝ) ≤ 5 * (1 / β) * (1 / α) ^ 2 := by
  have h1_α : 1 ≤ 1 / α := one_le_one_div hα0 hα1
  have h1_α2 : 1 ≤ (1 / α) ^ 2 := one_le_pow₀ h1_α
  have h1_β : 1 ≤ 1 / β := one_le_one_div hβ0 hβ1
  have h2_β : 1 ≤ 2 / β := by rw [div_eq_mul_one_div]; linarith
  have hlog_nn : 0 ≤ Real.log (2 / β) := Real.log_nonneg h2_β
  have hlog_le : Real.log (2 / β) ≤ 2 * (1 / β) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans
      (by rw [div_eq_mul_one_div]; linarith)
  have hfsc := fourierSampleCount_cast_le_add_one (ε := α) (δ := β) (by positivity)
  have hdiv_eq : 2 * Real.log (2 / β) / α ^ 2 = 2 * Real.log (2 / β) * (1 / α) ^ 2 := by
    rw [one_div_pow, div_eq_mul_inv, one_div]
  have h1_prod : 1 ≤ (1 / β) * (1 / α) ^ 2 := one_le_mul_of_one_le_of_one_le h1_β h1_α2
  rw [hdiv_eq] at hfsc
  have hmul_log : 2 * Real.log (2 / β) * (1 / α) ^ 2 ≤ 4 * (1 / β) * (1 / α) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hlog_le (by positivity : 0 ≤ (1 / α) ^ 2)
    linarith
  linarith

private theorem lambdaSetEvalCount_le_exp_aux
    {k k'₀ κ : ℕ} {ε_acc δ_sample B L : ℝ}
    (hBL4 : 4 ≤ B * L)
    (h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1)
    (hexp_c : ∀ c : ℕ, (c : ℝ) ≤ 4 * (B * L) → (2 : ℝ) ^ c ≤ Real.exp (4 * B * L))
    (hH1_le : ((2 * κ * Nat.clog 2 (10 * k) : ℕ) : ℝ) + 1 ≤ Real.exp (6 * B * L))
    (hNsub0_le : max 1 (k'₀.choose κ : ℝ) ≤ Real.exp (B * L))
    (hε_acc_pos : 0 < ε_acc) (hε_acc_le1 : ε_acc ≤ 1 / 96)
    (hinv_εacc : 1 / ε_acc ≤ Real.exp (8 * B * L))
    (hδ_sample_pos : 0 < δ_sample) (hδ_sample_le1 : δ_sample ≤ 1)
    (hinv_δsample : 1 / δ_sample ≤ Real.exp (12 * B * L)) :
    (lambdaSetEvalCount k k'₀ κ (ε_acc / 2) δ_sample : ℝ) ≤ Real.exp (108 * B * L) := by
  change ((((2 * κ * Nat.clog 2 (10 * k) + 1) *
    (fourierSampleCount ((ε_acc / 2) / (((2 * κ * Nat.clog 2 (10 * k) : ℕ) : ℝ) + 1) / 2)
      (δ_sample / (max 1 (k'₀.choose κ : ℝ) *
        (((2 * κ * Nat.clog 2 (10 * k) : ℕ) : ℝ) + 1))) *
      (k'₀.choose κ * fourierSampleCount
        (min (1 / 2) ((ε_acc / 2) / (((2 * κ * Nat.clog 2 (10 * k) : ℕ) : ℝ) + 1) / 12))
        (((ε_acc / 2) / (((2 * κ * Nat.clog 2 (10 * k) : ℕ) : ℝ) + 1)) / 4)))) : ℕ) : ℝ) ≤ _
  generalize (2 * κ * Nat.clog 2 (10 * k)) = H at hH1_le ⊢
  generalize (k'₀.choose κ) = N_sub at hNsub0_le ⊢
  push_cast
  set ε_d := (ε_acc / 2) / ((H : ℝ) + 1)
  have hεd_pos : 0 < ε_d := by positivity
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  have hεd_le1 : ε_d ≤ 1 / 192 := by
    dsimp [ε_d]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith only [hε_acc_le1, hH_ge1])
  have hinv_εd : 1 / ε_d ≤ Real.exp (15 * B * L) := by
    have heq : 1 / ε_d = 2 * ((H : ℝ) + 1) * (1 / ε_acc) := by dsimp [ε_d]; field_simp
    rw [heq]
    have h2_exp : (2 : ℝ) ≤ Real.exp (B * L) :=
      h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith only [hBL4]))
    calc 2 * ((H : ℝ) + 1) * (1 / ε_acc)
        ≤ Real.exp (B * L) * Real.exp (6 * B * L) * Real.exp (8 * B * L) :=
          mul_le_mul (mul_le_mul h2_exp hH1_le (by positivity) (by positivity))
            hinv_εacc (by positivity) (by positivity)
      _ = Real.exp (15 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set η := min (1 / 2) (ε_d / 12)
  have hη_eq : η = ε_d / 12 := min_eq_right (by linarith only [hεd_le1])
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_le1 : η ≤ 1 := by rw [hη_eq]; linarith only [hεd_le1]
  have hmIn_le : (fourierSampleCount η (ε_d / 4) : ℝ) ≤ Real.exp (50 * B * L) := by
    have hub := fourierSampleCount_le_inv (α := η) (β := ε_d / 4) hη_pos hη_le1
      (by positivity) (by linarith only [hεd_le1])
    have h1 : 5 * (1 / (ε_d / 4)) * (1 / η) ^ 2 = 2880 * (1 / ε_d) ^ 3 := by
      rw [hη_eq]; field_simp; ring
    rw [h1] at hub
    have h2880 : (2880 : ℝ) ≤ Real.exp (5 * B * L) :=
      (by norm_num : (2880 : ℝ) ≤ 2 ^ 12).trans
        ((hexp_c 12 (by norm_num; linarith only [hBL4])).trans
          (Real.exp_le_exp.mpr (by linarith only [hBL4])))
    have hpow3 : (1 / ε_d) ^ 3 ≤ Real.exp (45 * B * L) := by
      calc (1 / ε_d) ^ 3 ≤ (Real.exp (15 * B * L)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hinv_εd 3
        _ = Real.exp (45 * B * L) := by rw [← Real.exp_nat_mul]; ring_nf
    exact hub.trans ((mul_le_mul h2880 hpow3 (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf))
  set δ_pair := δ_sample / (max 1 (N_sub : ℝ) * ((H : ℝ) + 1))
  have hδp_pos : 0 < δ_pair := by positivity
  have hδp_le1 : δ_pair ≤ 1 := by
    dsimp [δ_pair]
    have hden1 : 1 ≤ max 1 (N_sub : ℝ) * ((H : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hH_ge1
    exact (div_le_one (by positivity)).mpr (hδ_sample_le1.trans hden1)
  have hmOut_le : (fourierSampleCount (ε_d / 2) δ_pair : ℝ) ≤ Real.exp (51 * B * L) := by
    have hub := fourierSampleCount_le_inv (α := ε_d / 2) (β := δ_pair)
      (by positivity) (by linarith only [hεd_le1]) hδp_pos hδp_le1
    have h1 : 5 * (1 / δ_pair) * (1 / (ε_d / 2)) ^ 2 =
        20 * (max 1 (N_sub : ℝ) * ((H : ℝ) + 1) * (1 / δ_sample)) * (1 / ε_d) ^ 2 := by
      dsimp [δ_pair]; field_simp; ring
    rw [h1] at hub
    have h20 : (20 : ℝ) ≤ Real.exp (2 * B * L) := by
      calc (20 : ℝ) ≤ 2 ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (2 * B * L) := Real.exp_le_exp.mpr (by linarith only [hBL4])
    have hpow2 : (1 / ε_d) ^ 2 ≤ Real.exp (30 * B * L) := by
      calc (1 / ε_d) ^ 2 ≤ (Real.exp (15 * B * L)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hinv_εd 2
        _ = Real.exp (30 * B * L) := by rw [← Real.exp_nat_mul]; ring_nf
    have hmid : max 1 (N_sub : ℝ) * ((H : ℝ) + 1) * (1 / δ_sample) ≤ Real.exp (19 * B * L) := by
      calc max 1 (N_sub : ℝ) * ((H : ℝ) + 1) * (1 / δ_sample)
          ≤ Real.exp (B * L) * Real.exp (6 * B * L) * Real.exp (12 * B * L) :=
            mul_le_mul (mul_le_mul hNsub0_le hH1_le (by positivity) (by positivity))
              hinv_δsample (by positivity) (by positivity)
        _ = Real.exp (19 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    exact hub.trans ((mul_le_mul (mul_le_mul h20 hmid (by positivity) (by positivity)) hpow2
      (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add, ← Real.exp_add]; ring_nf))
  have hNs : (N_sub : ℝ) ≤ Real.exp (B * L) := (le_max_right 1 _).trans hNsub0_le
  calc ((H : ℝ) + 1) * ((fourierSampleCount (ε_d / 2) δ_pair : ℝ) *
          ((N_sub : ℝ) * (fourierSampleCount η (ε_d / 4) : ℝ)))
      ≤ Real.exp (6 * B * L) * (Real.exp (51 * B * L) *
          (Real.exp (B * L) * Real.exp (50 * B * L))) :=
        mul_le_mul hH1_le (mul_le_mul hmOut_le (mul_le_mul hNs hmIn_le
          (by positivity) (by positivity)) (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = Real.exp (108 * B * L) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

private theorem phaseOneSingleQueryBound_le_exp_aux
    {m k κ : ℕ} (hm : 1 ≤ m) (_hκ : 1 ≤ κ) (_hκk : κ ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {B L : ℝ}
    (hB_def : B = ((k / κ : ℕ) : ℝ) + (κ : ℝ) + Real.log (2 / δ) + 1)
    (hB2 : 2 ≤ B) (hL2 : 2 ≤ L) (hBL4 : 4 ≤ B * L)
    (h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1)
    (hexp_c : ∀ c : ℕ, (c : ℝ) ≤ 4 * (B * L) → (2 : ℝ) ^ c ≤ Real.exp (4 * B * L))
    (hm_le : (m : ℝ) ≤ Real.exp L) (hk_le : (k : ℝ) ≤ Real.exp L)
    (hinvε_le : 1 / ε ≤ Real.exp L) (hinvδ_le : 1 / δ ≤ Real.exp L)
    (hr1_le : ((branchFactor ε + 1 : ℕ) : ℝ) ≤ Real.exp (6 * L))
    (hN_le : (branchDepth k κ δ : ℝ) ≤ 3 * B) :
    (phaseOneSingleQueryBound m k κ ε δ : ℝ) ≤ Real.exp (132 * B * L) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmin_ε : min 2 ε = ε := min_eq_right (by linarith only [hε1])
  have h2δ : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith only [hδ1])
  have hlog2δ_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h2δ
  set r_br := branchFactor ε
  set N_depth := branchDepth k κ δ
  set N_sub_max := m.choose κ
  have hNsub_le : max 1 (N_sub_max : ℝ) ≤ Real.exp (B * L) := by
    refine max_le (Real.one_le_exp (by positivity)) ?_
    have hpow : (N_sub_max : ℝ) ≤ (m : ℝ) ^ κ := by exact_mod_cast nat_choose_le_pow m κ
    calc (N_sub_max : ℝ) ≤ (m : ℝ) ^ κ := hpow
      _ ≤ (Real.exp L) ^ κ := pow_le_pow_left₀ (by positivity) hm_le κ
      _ = Real.exp ((κ : ℝ) * L) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (B * L) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right
            (by rw [hB_def]; linarith [show (0 : ℝ) ≤ (k / κ : ℕ) from Nat.cast_nonneg _,
              hlog2δ_nn])
            (by positivity))
  set H := 2 * κ * Nat.clog 2 (10 * k)
  have hclog_le : Nat.clog 2 (10 * k) ≤ 10 * k := by
    simpa [Nat.clog_pow 2 (10 * k) (by norm_num)] using
      Nat.clog_mono_right 2 (Nat.lt_two_pow_self (n := 10 * k)).le
  have hH1_le : ((H : ℕ) : ℝ) + 1 ≤ Real.exp (6 * B * L) := by
    have hclogR : (Nat.clog 2 (10 * k) : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hclog_le
    have hκ_exp : (κ : ℝ) ≤ Real.exp B :=
      (by rw [hB_def]; linarith [show (0 : ℝ) ≤ (k / κ : ℕ) from Nat.cast_nonneg _,
        hlog2δ_nn] : (κ : ℝ) ≤ B).trans
        ((le_add_of_nonneg_left zero_le_one).trans
          (by simpa [add_comm] using Real.add_one_le_exp B))
    have h32 : (32 : ℝ) ≤ Real.exp (4 * B * L) :=
      (by norm_num : (32 : ℝ) = 2 ^ 5).trans_le (hexp_c 5 (by norm_num; linarith only [hBL4]))
    have hBL_sum : B + L ≤ 2 * B * L := by nlinarith only [hB2, hL2]
    calc (H : ℝ) + 1 = 2 * (κ : ℝ) * (Nat.clog 2 (10 * k) : ℝ) + 1 := by dsimp [H]; push_cast; rfl
      _ ≤ 2 * Real.exp B * (10 * Real.exp L) + 1 := by
          have := mul_le_mul hκ_exp (hclogR.trans (mul_le_mul_of_nonneg_left hk_le (by norm_num)))
            (by positivity) (by positivity)
          linarith only [this]
      _ ≤ 32 * (Real.exp B * Real.exp L) := by
          have : 1 ≤ Real.exp B * Real.exp L :=
            one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
              (Real.one_le_exp (by positivity))
          linarith only [this]
      _ ≤ Real.exp (4 * B * L) * Real.exp (2 * B * L) := by
          rw [← Real.exp_add]
          exact mul_le_mul h32 (Real.exp_le_exp.mpr hBL_sum) (by positivity) (by positivity)
      _ = Real.exp (6 * B * L) := by rw [← Real.exp_add]; ring_nf
  set ε_eff := min 2 ε
  set ε_acc := ε_eff ^ 2 / (96 * max 1 (N_sub_max : ℝ))
  have hε_acc_pos : 0 < ε_acc := by dsimp [ε_acc]; rw [hmin_ε]; positivity
  have hε_acc_le1 : ε_acc ≤ 1 / 96 := by
    dsimp [ε_acc]; rw [hmin_ε]
    have h1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    have h2 : (96 : ℝ) ≤ 96 * max 1 (N_sub_max : ℝ) :=
      le_mul_of_one_le_right (by norm_num) (le_max_left 1 _)
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith only [h1, h2])
  have hinv_εacc : 1 / ε_acc ≤ Real.exp (8 * B * L) := by
    have heq : 1 / ε_acc = 96 * max 1 (N_sub_max : ℝ) * (1 / ε) ^ 2 := by
      dsimp [ε_acc]; rw [hmin_ε]; field_simp
    rw [heq]
    have h128 : (96 : ℝ) ≤ Real.exp (5 * B * L) :=
      (by norm_num : (96 : ℝ) ≤ 2 ^ 7).trans
        ((hexp_c 7 (by norm_num; linarith only [hBL4])).trans
          (Real.exp_le_exp.mpr (by linarith only [hBL4])))
    have hexp2L : (1 / ε) ^ 2 ≤ Real.exp (2 * B * L) := by
      calc (1 / ε) ^ 2 ≤ (Real.exp L) ^ 2 := pow_le_pow_left₀ (by positivity) hinvε_le 2
        _ = Real.exp (2 * L) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (2 * B * L) := Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2])
    calc 96 * max 1 (N_sub_max : ℝ) * (1 / ε) ^ 2
        ≤ Real.exp (5 * B * L) * Real.exp (B * L) * Real.exp (2 * B * L) :=
          mul_le_mul (mul_le_mul h128 hNsub_le (by positivity) (by positivity))
            hexp2L (by positivity) (by positivity)
      _ = Real.exp (8 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set δ_sample := δ / (2 * (N_depth : ℝ) * (r_br : ℝ))
  have hN_pos : 0 < (N_depth : ℝ) := by have := branchDepth_pos k κ δ; positivity
  have hr_pos : 0 < (r_br : ℝ) := by have := branchFactor_pos ε; positivity
  have hδ_sample_pos : 0 < δ_sample := by positivity
  have hδ_sample_le1 : δ_sample ≤ 1 := by
    dsimp [δ_sample]
    have hN1 : (1 : ℝ) ≤ N_depth := by exact_mod_cast branchDepth_pos k κ δ
    have hr1 : (1 : ℝ) ≤ r_br := by exact_mod_cast branchFactor_pos ε
    exact (div_le_one (by positivity)).mpr (by nlinarith only [hδ1, hN1, hr1])
  have hinv_δsample : 1 / δ_sample ≤ Real.exp (12 * B * L) := by
    have heq : 1 / δ_sample = 2 * (N_depth : ℝ) * (r_br : ℝ) * (1 / δ) := by
      dsimp [δ_sample]; field_simp
    rw [heq]
    have h6B : 2 * (N_depth : ℝ) ≤ Real.exp (5 * B * L) := by
      have h6 : (6 : ℝ) ≤ Real.exp (4 * B * L) :=
        (by norm_num : (6 : ℝ) ≤ 2 ^ 3).trans (hexp_c 3 (by norm_num; linarith only [hBL4]))
      have hB_exp : B ≤ Real.exp (B * L) :=
        (by nlinarith only [hB2, hL2] : B ≤ B * L).trans
          ((le_add_of_nonneg_left zero_le_one).trans
            (by simpa [add_comm] using Real.add_one_le_exp (B * L)))
      calc 2 * (N_depth : ℝ) ≤ 6 * B := by linarith only [hN_le]
        _ ≤ Real.exp (4 * B * L) * Real.exp (B * L) :=
            mul_le_mul h6 hB_exp (by positivity) (by positivity)
        _ = Real.exp (5 * B * L) := by rw [← Real.exp_add]; ring_nf
    have hr_le : (r_br : ℝ) ≤ Real.exp (6 * B * L) :=
      (by exact_mod_cast Nat.le_succ r_br : (r_br : ℝ) ≤ (r_br + 1 : ℕ)).trans
        (hr1_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2])))
    have hδ_le : 1 / δ ≤ Real.exp (B * L) :=
      hinvδ_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2]))
    calc 2 * (N_depth : ℝ) * (r_br : ℝ) * (1 / δ)
        ≤ Real.exp (5 * B * L) * Real.exp (6 * B * L) * Real.exp (B * L) :=
          mul_le_mul (mul_le_mul h6B hr_le (by positivity) (by positivity))
            hδ_le (by positivity) (by positivity)
      _ = Real.exp (12 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set δ_imp := ε_acc / (8 * ((H : ℝ) + 1))
  have hδ_imp_pos : 0 < δ_imp := by positivity
  have hinv_δimp : 1 / δ_imp ≤ Real.exp (15 * B * L) := by
    have heq : 1 / δ_imp = 8 * ((H : ℝ) + 1) * (1 / ε_acc) := by dsimp [δ_imp]; field_simp
    rw [heq]
    have h8 : (8 : ℝ) ≤ Real.exp (B * L) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (B * L) := Real.exp_le_exp.mpr (by linarith only [hBL4])
    calc 8 * ((H : ℝ) + 1) * (1 / ε_acc)
        ≤ Real.exp (B * L) * Real.exp (6 * B * L) * Real.exp (8 * B * L) :=
          mul_le_mul (mul_le_mul h8 hH1_le (by positivity) (by positivity))
            hinv_εacc (by positivity) (by positivity)
      _ = Real.exp (15 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set R_imp := samplingInnerReps m δ_imp
  have hqA_le : ((m + m ^ 2 * R_imp + 1 : ℕ) : ℝ) ≤ Real.exp (24 * B * L) := by
    have hmax_m : max 1 (m : ℝ) = m := max_eq_right hmR
    have hδ_imp_le1 : δ_imp ≤ 1 := by
      dsimp [δ_imp]
      exact (div_le_one (by positivity)).mpr
        (by linarith only [hε_acc_le1, (Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
    have hmδ_ge1 : 1 ≤ (m : ℝ) / δ_imp :=
      (one_le_div hδ_imp_pos).mpr (hδ_imp_le1.trans hmR)
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / δ_imp) := Real.log_nonneg hmδ_ge1
    have hlog_le : Real.log ((m : ℝ) / δ_imp) ≤ (m : ℝ) * (1 / δ_imp) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans
        (by rw [div_eq_mul_one_div]; linarith only)
    have hm1 : (m : ℝ) ≤ Real.exp (B * L) :=
      hm_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2]))
    have hR_le : (R_imp : ℝ) ≤ 6 * Real.exp (17 * B * L) := by
      have hR_ub := samplingInnerReps_cast_le_add_two (m := m) (δ := δ_imp)
        (by rw [hmax_m]; positivity)
      rw [hmax_m] at hR_ub
      have hprod : (m : ℝ) * ((m : ℝ) * (1 / δ_imp)) ≤ Real.exp (17 * B * L) := by
        calc (m : ℝ) * ((m : ℝ) * (1 / δ_imp))
            ≤ Real.exp (B * L) * (Real.exp (B * L) * Real.exp (15 * B * L)) :=
              mul_le_mul hm1 (mul_le_mul hm1 hinv_δimp (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = Real.exp (17 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h1_exp : (1 : ℝ) ≤ Real.exp (17 * B * L) := Real.one_le_exp (by positivity)
      have hm_mul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 4 * (m : ℝ))
      linarith only [hR_ub, hm_mul, hprod, h1_exp]
    have hm2 : (m : ℝ) ^ 2 ≤ Real.exp (2 * B * L) := by
      calc (m : ℝ) ^ 2 ≤ (Real.exp (B * L)) ^ 2 := pow_le_pow_left₀ (by positivity) hm1 2
        _ = Real.exp (2 * B * L) := by rw [← Real.exp_nat_mul]; ring_nf
    have h8_exp : (8 : ℝ) ≤ Real.exp (5 * B * L) :=
      (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
        ((hexp_c 3 (by norm_num; linarith only [hBL4])).trans
          (Real.exp_le_exp.mpr (by linarith only [hBL4])))
    push_cast
    have hmain : (m : ℝ) + (m : ℝ) ^ 2 * (R_imp : ℝ) + 1 ≤
        8 * (Real.exp (2 * B * L) * Real.exp (17 * B * L)) := by
      have h1 : (m : ℝ) ≤ Real.exp (2 * B * L) * Real.exp (17 * B * L) := by
        calc (m : ℝ) ≤ Real.exp (2 * B * L) * 1 := by
              rw [mul_one]; exact hm_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2]))
          _ ≤ Real.exp (2 * B * L) * Real.exp (17 * B * L) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
      have h2 : (1 : ℝ) ≤ Real.exp (2 * B * L) * Real.exp (17 * B * L) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (Real.one_le_exp (by positivity))
      have h3 := mul_le_mul_of_nonneg_left hR_le (sq_nonneg (m : ℝ))
      have h4 := mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ 6 * Real.exp (17 * B * L))
      linarith only [h1, h2, h3, h4]
    calc (m : ℝ) + (m : ℝ) ^ 2 * (R_imp : ℝ) + 1
        ≤ 8 * (Real.exp (2 * B * L) * Real.exp (17 * B * L)) := hmain
      _ ≤ Real.exp (5 * B * L) * (Real.exp (2 * B * L) * Real.exp (17 * B * L)) :=
          mul_le_mul_of_nonneg_right h8_exp (by positivity)
      _ = Real.exp (24 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  let g_fn (k' : ℕ) : ℕ :=
    lambdaSetEvalCount k k' κ (ε_acc / 2) δ_sample * (m + m ^ 2 * R_imp + 1)
  obtain ⟨k'₀, hk'₀_mem, hsup_eq⟩ :=
    exists_mem_eq_sup (range (m + 1)) ⟨0, mem_range.mpr (Nat.zero_lt_succ m)⟩ g_fn
  have hk'₀_le : k'₀ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk'₀_mem)
  change (((range (m + 1)).sup g_fn : ℕ) : ℝ) ≤ Real.exp (132 * B * L)
  rw [hsup_eq]
  dsimp [g_fn]
  rw [Nat.cast_mul]
  have hNsub0_le : max 1 (k'₀.choose κ : ℝ) ≤ Real.exp (B * L) := by
    refine (max_le_max_left 1 ?_).trans hNsub_le
    exact_mod_cast Nat.choose_le_choose κ hk'₀_le
  have hlam_cnt := lambdaSetEvalCount_le_exp_aux hBL4 h2_le_exp1 hexp_c hH1_le hNsub0_le
    hε_acc_pos hε_acc_le1 hinv_εacc hδ_sample_pos hδ_sample_le1 hinv_δsample
  calc (lambdaSetEvalCount k k'₀ κ (ε_acc / 2) δ_sample : ℝ) *
          ((m + m ^ 2 * R_imp + 1 : ℕ) : ℝ)
      ≤ Real.exp (108 * B * L) * Real.exp (24 * B * L) :=
        mul_le_mul hlam_cnt hqA_le (by positivity) (by positivity)
    _ = Real.exp (132 * B * L) := by rw [← Real.exp_add]; ring_nf

/-- Master sub-exponential upper bound on `phaseOneTreeQueryBound m k κ ε δ` for any `1 ≤ m`,
`1 ≤ κ ≤ k`, `0 < ε ≤ 1`, and `0 < δ ≤ 1`. -/
public theorem phaseOneTreeQueryBound_le_exp
    {m k κ : ℕ} (hm : 1 ≤ m) (hκ : 1 ≤ κ) (hκk : κ ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let B := ((k / κ : ℕ) : ℝ) + (κ : ℝ) + Real.log (2 / δ) + 1
    let L := Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10)
    (phaseOneTreeQueryBound m k κ ε δ : ℝ) ≤ Real.exp (150 * B * L) := by
  intro B L
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hκ.trans hκk
  have hκR : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h2ε : 2 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have h2δ : 2 ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  set S_arg := (m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10
  have hexp1_lt3 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hL2 : 2 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hsq : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt3 2
    have heq : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2δ_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith)
  have hB2 : 2 ≤ B := by dsimp [B]; linarith [show (0 : ℝ) ≤ (k / κ : ℕ) from Nat.cast_nonneg _]
  have hBL4 : 4 ≤ B * L := by nlinarith only [hB2, hL2]
  have hexp_c (c : ℕ) (hc : (c : ℝ) ≤ 4 * (B * L)) : (2 : ℝ) ^ c ≤ Real.exp (4 * B * L) := by
    calc (2 : ℝ) ^ c ≤ (Real.exp 1) ^ c := pow_le_pow_left₀ (by norm_num) h2_le_exp1 c
      _ = Real.exp c := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp (4 * B * L) := Real.exp_le_exp.mpr (by linarith only [hc])
  have hexpL_eq : Real.exp L = S_arg := Real.exp_log (by linarith)
  have hm_le : (m : ℝ) ≤ Real.exp L := by rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hk_le : (k : ℝ) ≤ Real.exp L := by rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hinvε_le : 1 / ε ≤ Real.exp L := by
    have : 1 / ε ≤ 2 / ε := by
      rw [show 2 / ε = 2 * (1 / ε) by ring]
      linarith [show (0 : ℝ) < 1 / ε by positivity]
    rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hinvδ_le : 1 / δ ≤ Real.exp L := by
    have : 1 / δ ≤ 2 / δ := by
      rw [show 2 / δ = 2 * (1 / δ) by ring]
      linarith [show (0 : ℝ) < 1 / δ by positivity]
    rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hmin_ε : min 2 ε = ε := min_eq_right (by linarith)
  set r_br := branchFactor ε
  set N_depth := branchDepth k κ δ
  have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hlog10_le4 : Real.log 10 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc (10 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hr1_le : ((r_br + 1 : ℕ) : ℝ) ≤ Real.exp (6 * L) := by
    have h160 : 40 * Real.log 10 / ε ^ 2 ≤ 160 * (1 / ε) ^ 2 := by
      rw [one_div_pow, div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hexp2L : (1 / ε) ^ 2 ≤ Real.exp (2 * L) := by
      calc (1 / ε) ^ 2 ≤ (Real.exp L) ^ 2 := pow_le_pow_left₀ (by positivity) hinvε_le 2
        _ = Real.exp (2 * L) := by rw [← Real.exp_nat_mul]; ring_nf
    have h256 : (256 : ℝ) ≤ Real.exp (4 * L) := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 8
        _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (4 * L) := Real.exp_le_exp.mpr (by linarith)
    have hr_ub : ((r_br + 1 : ℕ) : ℝ) ≤ 256 * Real.exp (2 * L) := by
      have hbr_ub := branchFactor_cast_add_one_le hε0
      rw [hmin_ε] at hbr_ub
      have : (1 : ℝ) ≤ Real.exp (2 * L) := Real.one_le_exp (by positivity)
      linarith
    calc ((r_br + 1 : ℕ) : ℝ) ≤ 256 * Real.exp (2 * L) := hr_ub
      _ ≤ Real.exp (4 * L) * Real.exp (2 * L) :=
          mul_le_mul_of_nonneg_right h256 (Real.exp_pos _).le
      _ = Real.exp (6 * L) := by rw [← Real.exp_add]; ring_nf
  have hN_le : (N_depth : ℝ) ≤ 3 * B := by
    have hbd := branchDepth_cast_le k κ hδ0 hδ1
    dsimp [B]; linarith [hκR]
  have htree_factor : (((r_br + 1) ^ N_depth : ℕ) : ℝ) ≤ Real.exp (18 * B * L) := by
    rw [Nat.cast_pow]
    calc (((r_br + 1 : ℕ) : ℝ) ^ N_depth)
        ≤ (Real.exp (6 * L)) ^ N_depth := pow_le_pow_left₀ (by positivity) hr1_le N_depth
      _ = Real.exp ((N_depth : ℝ) * (6 * L)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((3 * B) * (6 * L)) :=
           Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_le (by positivity))
      _ = Real.exp (18 * B * L) := by ring_nf
  have hsingle_le : (phaseOneSingleQueryBound m k κ ε δ : ℝ) ≤ Real.exp (132 * B * L) :=
    phaseOneSingleQueryBound_le_exp_aux hm hκ hκk hε0 hε1 hδ0 hδ1 rfl hB2 hL2 hBL4 h2_le_exp1
      hexp_c hm_le hk_le hinvε_le hinvδ_le hr1_le hN_le
  change ((((r_br + 1) ^ N_depth * phaseOneSingleQueryBound m k κ ε δ : ℕ) : ℝ) ≤ _)
  rw [Nat.cast_mul]
  calc (((r_br + 1) ^ N_depth : ℕ) : ℝ) * (phaseOneSingleQueryBound m k κ ε δ : ℝ)
      ≤ Real.exp (18 * B * L) * Real.exp (132 * B * L) :=
        mul_le_mul htree_factor hsingle_le (by positivity) (by positivity)
    _ = Real.exp (150 * B * L) := by rw [← Real.exp_add]; ring_nf

/-- Claim 5.5a (`claim:phase-one-query-complexity`, `main-no-comments.tex:1193-1201`): for
`κ = max 1 ⌈√(ε k)⌉`, Phase 1 uses at most
`exp (450 * (√(k / ε) + ln(2 / δ) + 1) * ln(m + k + 2 / ε + 2 / δ + 10))` queries
($2^{\tilde{O}(\sqrt{k/\varepsilon})}$ when `m = O(k / ε²)` and `δ` is constant). -/
public theorem claim_phase_one_query_complexity
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let κ := max 1 (Nat.ceil (Real.sqrt (ε * (k : ℝ))))
    (phaseOneTreeQueryBound m k κ ε δ : ℝ) ≤
      Real.exp (450 * (Real.sqrt ((k : ℝ) / ε) + Real.log (2 / δ) + 1) *
        Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10)) := by
  intro κ
  have hκ1 : 1 ≤ κ := le_max_left 1 _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκk : κ ≤ k := by
    refine max_le hk (Nat.ceil_le.mpr ?_)
    have h1 : ε * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hexp := phaseOneTreeQueryBound_le_exp hm hκ1 hκk hε0 hε1 hδ0 hδ1
  refine hexp.trans (Real.exp_le_exp.mpr ?_)
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10) :=
    Real.log_nonneg (by
      linarith [show (0 : ℝ) ≤ 2 / ε by positivity, show (0 : ℝ) ≤ 2 / δ by positivity])
  have hdiv_le : ((k / κ : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) / ε) := by
    have hκ_ge : Real.sqrt (ε * (k : ℝ)) ≤ κ :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hsq_pos : 0 < Real.sqrt (ε * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1 : ((k / κ : ℕ) : ℝ) ≤ (k : ℝ) / (κ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self k κ
    have h2 : (k : ℝ) / (κ : ℝ) ≤ (k : ℝ) / Real.sqrt (ε * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hsq_pos hκ_ge
    have h3 : (k : ℝ) / Real.sqrt (ε * (k : ℝ)) = Real.sqrt ((k : ℝ) / ε) := by
      have hsq_eq : ((k : ℝ) / Real.sqrt (ε * (k : ℝ))) ^ 2 = (Real.sqrt ((k : ℝ) / ε)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp
      nlinarith [sq_nonneg ((k : ℝ) / Real.sqrt (ε * (k : ℝ)) - Real.sqrt ((k : ℝ) / ε)),
        show 0 ≤ (k : ℝ) / Real.sqrt (ε * (k : ℝ)) by positivity,
        Real.sqrt_nonneg ((k : ℝ) / ε)]
    exact h1.trans (h2.trans_eq h3)
  have hκ_le : (κ : ℝ) ≤ Real.sqrt ((k : ℝ) / ε) + 1 := by
    have hceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (ε * (k : ℝ)))).le
    have hsub : Real.sqrt (ε * (k : ℝ)) ≤ Real.sqrt ((k : ℝ) / ε) := by
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ hε0]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hmaxR : (κ : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (ε * (k : ℝ))) : ℝ) := by
      dsimp [κ]; exact_mod_cast rfl
    rw [hmaxR]
    exact max_le (by linarith [Real.sqrt_nonneg ((k : ℝ) / ε)]) (by linarith)
  have hlog2δ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hB_le : ((k / κ : ℕ) : ℝ) + (κ : ℝ) + Real.log (2 / δ) + 1 ≤
      3 * (Real.sqrt ((k : ℝ) / ε) + Real.log (2 / δ) + 1) := by
    linarith [Real.sqrt_nonneg ((k : ℝ) / ε)]
  nlinarith

/-- Claim A.1 (`claim:phase-one-mass-query-complexity`, `main-no-comments.tex:1523-1529`): for
`κ = max 1 ⌈√k⌉`, Phase 1 uses at most
`exp (450 * (√k + ln(2 / δ) + 1) * ln(m + k + 2 / ε + 2 / δ + 10))` queries
($2^{\tilde{O}(\sqrt{k}\log(1/\varepsilon))}$ when `m = O(k / ε²)` and `δ` is constant). -/
public theorem claim_phase_one_mass_query_complexity
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let κ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    (phaseOneTreeQueryBound m k κ ε δ : ℝ) ≤
      Real.exp (450 * (Real.sqrt (k : ℝ) + Real.log (2 / δ) + 1) *
        Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10)) := by
  intro κ
  have hκ1 : 1 ≤ κ := le_max_left 1 _
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hκk : κ ≤ k := by
    refine max_le hk (Nat.ceil_le.mpr ?_)
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hexp := phaseOneTreeQueryBound_le_exp hm hκ1 hκk hε0 hε1 hδ0 hδ1
  refine hexp.trans (Real.exp_le_exp.mpr ?_)
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10) :=
    Real.log_nonneg (by
      linarith [show (0 : ℝ) ≤ 2 / ε by positivity, show (0 : ℝ) ≤ 2 / δ by positivity])
  have hdiv_le : ((k / κ : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hκ_ge : Real.sqrt (k : ℝ) ≤ κ :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have h1 : ((k / κ : ℕ) : ℝ) ≤ (k : ℝ) / (κ : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self k κ
    have h2 : (k : ℝ) / (κ : ℝ) ≤ (k : ℝ) / Real.sqrt (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hκ_ge
    exact h1.trans (h2.trans_eq (Real.div_sqrt))
  have hκ_le : (κ : ℝ) ≤ Real.sqrt (k : ℝ) + 1 := by
    have hceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (k : ℝ))).le
    have hmaxR : (κ : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (k : ℝ)) : ℝ) := by
      dsimp [κ]; exact_mod_cast rfl
    rw [hmaxR]
    exact max_le (by linarith [Real.sqrt_nonneg (k : ℝ)]) (by linarith)
  have hlog2δ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

end PhaseOneComplexity

/-! ### Section 5.2: Noise Attenuation & Low-Degree Truncation (Claims 5.5 & 5.6) -/

section PhaseTwoClaims

/-- Phase-Two noise parameter `ρ = 1 - √(ε / k)` (`main-no-comments.tex:1248`). -/
@[expose] public noncomputable def phaseTwoNoise (k : ℕ) (ε : ℝ) : ℝ :=
  1 - Real.sqrt (ε / (k : ℝ))

public theorem abs_phaseTwoNoise_le_one {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε1 : ε ≤ 1) :
    |phaseTwoNoise k ε| ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv1 : ε / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (hε1.trans hkR)
  have hsq1 : Real.sqrt (ε / (k : ℝ)) ≤ 1 := (Real.sqrt_le_sqrt hdiv1).trans_eq Real.sqrt_one
  dsimp [phaseTwoNoise]
  exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (ε / (k : ℝ))],
    by linarith [Real.sqrt_nonneg (ε / (k : ℝ))]⟩

/-- Phase-Two low-degree Fourier truncation level `⌊√(k / ε) · ln(1 / ε)⌋₊`
(`main-no-comments.tex:1248`). -/
@[expose] public noncomputable def phaseTwoDegree (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (Real.sqrt ((k : ℝ) / ε) * Real.log (1 / ε))

public theorem expect_abs_le_sqrt_expect_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    (𝔼 x, |g x|) ≤ Real.sqrt (𝔼 x, g x ^ 2) := by
  set μ := 𝔼 y, |g y|
  have hμ_nn : 0 ≤ μ := expect_nonneg fun _ _ ↦ abs_nonneg _
  have hvar_nn : 0 ≤ 𝔼 x, (|g x| - μ) ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  have hexp_var : (𝔼 x, (|g x| - μ) ^ 2) = (𝔼 x, g x ^ 2) - μ ^ 2 := by
    have hpt (x : ι → Bool) : (|g x| - μ) ^ 2 = g x ^ 2 - 2 * μ * |g x| + μ ^ 2 := by
      have : |g x| ^ 2 = g x ^ 2 := sq_abs (g x)
      nlinarith
    simp_rw [hpt, expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty,
      ← mul_expect]
    change (𝔼 x, g x ^ 2) - 2 * μ * μ + μ ^ 2 = _
    ring
  rw [← Real.sqrt_sq hμ_nn]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Fourier coefficient of `noiseOp ρ h` equals `ρ ^ #S * fourierCoeff h S`. -/
public theorem fourierCoeff_noiseOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (h : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (noiseOp ρ h) S = ρ ^ #S * fourierCoeff h S := by
  have hexp : h = ∑ T : Finset ι, fourierCoeff h T • chi ℝ T := by
    ext x
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (sum_fourierCoeff_mul_chi h x).symm
  have hno : noiseOp ρ h = fun x ↦ ∑ T : Finset ι, (fourierCoeff h T * ρ ^ #T) * chi ℝ T x := by
    change (noiseOpₗ ρ) h = _
    conv_lhs => rw [hexp]
    rw [map_sum]
    ext x
    rw [Finset.sum_apply]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change fourierCoeff h T * noiseOp ρ (chi ℝ T) x = _
    rw [noiseOp_chi]; ring
  rw [hno]
  simp only [fourierCoeff, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
  have hchi (T : Finset ι) : (𝔼 x, chi ℝ T x * chi ℝ S x) = if T = S then 1 else 0 :=
    fourierCoeff_chi T S
  simp_rw [hchi, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ S]
  simp [mul_comm]

/-- Post-restriction junta correlation decomposition (Eq. (5), `main-no-comments.tex:1228-1231`):
for `B ⊆ U`, `corrWithClass F (juntasSub U)` equals
`𝔼 z, corrWithClass (restrictOn B z F) (juntasSub U)`. -/
public theorem corrWithClass_eq_expect_restrictOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) {B U : Finset ι} (hBU : B ⊆ U) :
    corrWithClass F (juntasSub U) =
      𝔼 z : ι → Bool, corrWithClass (restrictOn B z F) (juntasSub U) := by
  rw [(claim_maximum_correlation_junta F U).2.2]
  simp_rw [(claim_maximum_correlation_junta _ U).2.2, projAvg_restrictOn_apply hBU F]
  -- Product uniformity of `B.piecewise z x`:
  have hpw_exp (Φ : (ι → Bool) → ℝ) :
      (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, Φ (B.piecewise z x)) = 𝔼 y : ι → Bool, Φ y := by
    have hchi (S : Finset ι) :
        (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, chi ℝ S (B.piecewise z x)) = 𝔼 y : ι →
          Bool, chi ℝ S y := by
      have hpt (z x : ι → Bool) :
          chi ℝ S (B.piecewise z x) = chi ℝ (S ∩ B) z * chi ℝ (S \ B) x := by
        conv_lhs => rw [← inter_union_sdiff S B]
        rw [chi_union disjoint_inf_sdiff]
        congr 1
        · rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
          exact prod_congr rfl fun i hi ↦ by simp [(mem_inter.mp hi).2]
        · rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
          exact prod_congr rfl fun i hi ↦ by simp [(mem_sdiff.mp hi).2]
      simp_rw [hpt, ← mul_expect, ← expect_mul, expect_chi]
      by_cases hS : S = ∅
      · subst hS; simp
      · rw [ite_eq_right hS]
        by_cases hSB : S ∩ B = ∅
        · rw [ite_eq_left hSB, one_mul, ite_eq_right]
          intro hsdiff
          exact hS (by rw [← inter_union_sdiff S B, hSB, hsdiff, empty_union])
        · simp [hSB]
    have hexp (y : ι → Bool) : Φ y = ∑ S, fourierCoeff Φ S * chi ℝ S y :=
      (sum_fourierCoeff_mul_chi Φ y).symm
    conv_lhs => arg 2; ext z; arg 2; ext x; rw [hexp (B.piecewise z x)]
    conv_rhs => arg 2; ext y; rw [hexp y]
    simp_rw [expect_sum_comm, ← mul_expect, hchi]
  exact (hpw_exp (fun y ↦ |projAvg U F y|)).symm

/-- Claim 5.5 (`claim:cor noise to cor noise low deg`, `main-no-comments.tex:1247-1274`):
for `1 ≤ k`, `0 < ε ≤ 1`, `ρ = 1 - √(ε / k)`, `ζ = ⌊√(k / ε) ln(1 / ε)⌋₊`, any `[-1, 1]`-valued
function `h : (ι → Bool) → ℝ` (in particular `h = restrictOn B z (toRealSign f)`), and any
`U : Finset ι`,
`|corrWithClass (noiseOp ρ h) (juntasSub U) -
  corrWithClass (noiseOp ρ (lowDegreePart ζ h)) (juntasSub U)| ≤ ε`. -/
public theorem claim_cor_noise_to_cor_noise_low_deg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, |h x| ≤ 1) (U : Finset ι) :
    |corrWithClass (noiseOp (phaseTwoNoise k ε) h) (juntasSub U) -
      corrWithClass (noiseOp (phaseTwoNoise k ε) (lowDegreePart (phaseTwoDegree k ε) h))
        (juntasSub U)| ≤ ε := by
  set ρ := phaseTwoNoise k ε
  set ζ := phaseTwoDegree k ε
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv_le1 : ε / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (hε1.trans hkR)
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ, phaseTwoNoise]
    have : Real.sqrt (ε / (k : ℝ)) ≤ 1 := (Real.sqrt_le_sqrt hdiv_le1).trans_eq Real.sqrt_one
    linarith
  have hρ_exp : ρ ≤ Real.exp (-Real.sqrt (ε / (k : ℝ))) := by
    dsimp [ρ, phaseTwoNoise]
    linarith [Real.add_one_le_exp (-Real.sqrt (ε / (k : ℝ)))]
  rw [(claim_maximum_correlation_junta (noiseOp ρ h) U).2.2,
    (claim_maximum_correlation_junta (noiseOp ρ (lowDegreePart ζ h)) U).2.2,
    ← expect_sub_distrib]
  set D : (ι → Bool) → ℝ :=
    fun x ↦ projAvg U (noiseOp ρ h) x - projAvg U (noiseOp ρ (lowDegreePart ζ h)) x
  have htri : |𝔼 x, (|projAvg U (noiseOp ρ h) x| -
      |projAvg U (noiseOp ρ (lowDegreePart ζ h)) x|)| ≤ 𝔼 x, |D x| :=
    (abs_expect_le _ _).trans (expect_le_expect fun x _ ↦ abs_abs_sub_abs_le _ _)
  refine htri.trans ((expect_abs_le_sqrt_expect_sq D).trans ?_)
  have hD_fc (S : Finset ι) :
      fourierCoeff D S = if S ⊆ U ∧ ζ < #S then ρ ^ #S * fourierCoeff h S else 0 := by
    have hproj_fc (g : (ι → Bool) → ℝ) :
        fourierCoeff (projAvg U g) S = if S ⊆ U then fourierCoeff g S else 0 :=
      fourierCoeff_subsetProjection U g S
    have hlin : fourierCoeff D S =
        fourierCoeff (projAvg U (noiseOp ρ h)) S -
          fourierCoeff (projAvg U (noiseOp ρ (lowDegreePart ζ h))) S := by
      simp [D, fourierCoeff, sub_mul, expect_sub_distrib]
    rw [hlin, hproj_fc, hproj_fc, fourierCoeff_noiseOp_eq, fourierCoeff_noiseOp_eq,
      fourierCoeff_lowDegreePart]
    by_cases hSU : S ⊆ U
    · by_cases hle : #S ≤ ζ
      · have hnot : ¬(ζ < #S) := not_lt.mpr hle
        simp [hSU, hle, hnot]
      · have hgt : ζ < #S := not_le.mp hle
        simp [hSU, hle, hgt]
    · simp [hSU]
  have hpow_le (S : Finset ι) (hgt : ζ < #S) : (ρ ^ #S) ^ 2 ≤ ε ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε0 hε1)
    have hS_gt : Real.sqrt ((k : ℝ) / ε) * Real.log (1 / ε) < (#S : ℝ) :=
      Nat.lt_of_floor_lt hgt
    have hprod_eq : Real.sqrt ((k : ℝ) / ε) * Real.sqrt (ε / (k : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : ((k : ℝ) / ε) * (ε / (k : ℝ)) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    have hρS : ρ ^ #S ≤ ε := by
      calc ρ ^ #S ≤ Real.exp (-Real.sqrt (ε / (k : ℝ))) ^ #S :=
            pow_le_pow_left₀ hρ_nn hρ_exp #S
        _ = Real.exp (-(#S : ℝ) * Real.sqrt (ε / (k : ℝ))) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-Real.log (1 / ε)) := by
            refine Real.exp_le_exp.mpr ?_
            have hm := mul_le_mul_of_nonneg_right hS_gt.le (Real.sqrt_nonneg (ε / (k : ℝ)))
            rw [mul_right_comm, hprod_eq, one_mul] at hm
            linarith
        _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
    exact pow_le_pow_left₀ (pow_nonneg hρ_nn #S) hρS 2
  have hsq_le : 𝔼 x, D x ^ 2 ≤ ε ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    simp_rw [hD_fc]
    calc (∑ S : Finset ι, (if S ⊆ U ∧ ζ < #S then ρ ^ #S * fourierCoeff h S else 0) ^ 2)
        ≤ ∑ S : Finset ι, ε ^ 2 * fourierCoeff h S ^ 2 := by
          refine sum_le_sum fun S _ ↦ ?_
          split_ifs with hcond
          · rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (hpow_le S hcond.2) (sq_nonneg _)
          · rw [zero_pow two_ne_zero]; positivity
      _ = ε ^ 2 * 𝔼 x, h x ^ 2 := by rw [← mul_sum, ← expect_sq_eq_sum_fourierCoeff_sq]
      _ ≤ ε ^ 2 * 1 := by
          gcongr
          refine (expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
            (expect_const univ_nonempty 1).le
          have := pow_le_pow_left₀ (abs_nonneg (h x)) (hh x) 2
          simpa [sq_abs] using this
      _ = ε ^ 2 := mul_one _
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hε0.le)

/-- Claim 5.6 (`claim:cor to cor noise`, `main-no-comments.tex:1278-1306`, with `ρ = 1 - √(ε / k)`):
given `1 ≤ k`, `0 < ε ≤ 1`, `κ = max 1 ⌈√(ε k)⌉`, and `B ⊆ U` whose expected post-restriction
Fourier mass at and above level `κ` inside `U \ B` is at most `ε² / 4`, applying `T_ρ` to
`f_{B → z}` changes the expected correlation with `juntasSub U` by at most `(6 / 5) * ε =
  1.2 * ε`. -/
public theorem claim_cor_to_cor_noise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (f : (ι → Bool) → Bool) {B U : Finset ι} (_hBU : B ⊆ U)
    (hmass :
      (𝔼 z : ι → Bool,
        ∑ S with S ⊆ U \ B ∧ max 1 (Nat.ceil (Real.sqrt (ε * (k : ℝ)))) ≤ #S,
          fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2) ≤ ε ^ 2 / 4) :
    |(𝔼 z : ι → Bool,
        corrWithClass (noiseOp (phaseTwoNoise k ε) (restrictOn B z (toRealSign f)))
          (juntasSub U)) -
      (𝔼 z : ι → Bool,
        corrWithClass (restrictOn B z (toRealSign f)) (juntasSub U))| ≤ (6 / 5) * ε := by
  set F := toRealSign f
  set ρ := phaseTwoNoise k ε
  set κ := max 1 (Nat.ceil (Real.sqrt (ε * (k : ℝ))))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv_le1 : ε / (k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (hε1.trans hkR)
  have hρ_nn : 0 ≤ ρ := by
    dsimp [ρ, phaseTwoNoise]
    have : Real.sqrt (ε / (k : ℝ)) ≤ 1 := (Real.sqrt_le_sqrt hdiv_le1).trans_eq Real.sqrt_one
    linarith
  have hρ_le1 : ρ ≤ 1 := by dsimp [ρ, phaseTwoNoise]; linarith [Real.sqrt_nonneg (ε / (k : ℝ))]
  simp_rw [(claim_maximum_correlation_junta _ U).2.2]
  rw [← expect_sub_distrib]
  let D (z x : ι → Bool) : ℝ :=
    projAvg U (noiseOp ρ (restrictOn B z F)) x - projAvg U (restrictOn B z F) x
  have h1 : |𝔼 z : ι → Bool,
      ((𝔼 x, |projAvg U (noiseOp ρ (restrictOn B z F)) x|) -
        𝔼 x, |projAvg U (restrictOn B z F) x|)| ≤
      𝔼 z : ι → Bool, 𝔼 x : ι → Bool, |D z x| := by
    refine (abs_expect_le _ _).trans (expect_le_expect fun z _ ↦ ?_)
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le_expect fun x _ ↦ abs_abs_sub_abs_le _ _)
  -- Cauchy–Schwarz on `(ι → Bool) × (ι → Bool)` via iterated expectations:
  have hcs : (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, |D z x|) ≤
      Real.sqrt (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, (D z x) ^ 2) := by
    calc (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, |D z x|)
        ≤ 𝔼 z : ι → Bool, Real.sqrt (𝔼 x : ι → Bool, (D z x) ^ 2) :=
          expect_le_expect fun z _ ↦ expect_abs_le_sqrt_expect_sq (D z)
      _ ≤ Real.sqrt (𝔼 z : ι → Bool, (Real.sqrt (𝔼 x : ι → Bool, (D z x) ^ 2)) ^ 2) := by
          have := expect_abs_le_sqrt_expect_sq
            (fun z : ι → Bool ↦ Real.sqrt (𝔼 x : ι → Bool, (D z x) ^ 2))
          simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this
      _ = Real.sqrt (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, (D z x) ^ 2) := by
          congr 1
          refine expect_congr rfl fun z _ ↦ Real.sq_sqrt ?_
          exact expect_nonneg fun _ _ ↦ sq_nonneg _
  refine h1.trans (hcs.trans ?_)
  have hdep_compl (z : ι → Bool) : DependsOn (restrictOn B z F) ((Bᶜ : Finset ι) : Set ι) :=
    dependsOn_restrictOn_compl B z F
  have hbern_all : ∀ m : ℕ, 1 - ρ ^ m ≤ (m : ℝ) * (1 - ρ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hstep : 1 - ρ ^ (m + 1) = (1 - ρ) + ρ * (1 - ρ ^ m) := by rw [pow_succ']; ring
      rw [hstep, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hm1 : ρ * (1 - ρ ^ m) ≤ 1 * ((m : ℝ) * (1 - ρ)) :=
        mul_le_mul hρ_le1 ih (sub_nonneg.mpr (pow_le_one₀ hρ_nn hρ_le1)) zero_le_one
      linarith
  have hlow_factor (n : ℕ) (hn : n < κ) : (1 - ρ ^ n) ^ 2 ≤ ε ^ 2 := by
    have hn_le : (n : ℝ) ≤ Real.sqrt (ε * (k : ℝ)) := by
      by_cases hc1 : Nat.ceil (Real.sqrt (ε * (k : ℝ))) ≤ 1
      · have hκ_eq1 : κ = 1 := max_eq_left hc1
        have hn0 : n = 0 := by omega
        subst hn0; simp only [Nat.cast_zero]; exact Real.sqrt_nonneg _
      · push Not at hc1
        have hκ_eq : κ = Nat.ceil (Real.sqrt (ε * (k : ℝ))) := max_eq_right hc1.le
        have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (ε * (k : ℝ)))
        have hn_le_pred : n ≤ κ - 1 := by omega
        have hcast : (n : ℝ) ≤ (κ : ℝ) - 1 := by
          have : (n : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by exact_mod_cast hn_le_pred
          rw [Nat.cast_sub (by omega : 1 ≤ κ), Nat.cast_one] at this
          exact this
        rw [← hκ_eq] at hlt
        linarith
    have hbern := hbern_all n
    have hub : 1 - ρ ^ n ≤ ε := by
      have h1mρ : 1 - ρ = Real.sqrt (ε / (k : ℝ)) := by dsimp [ρ, phaseTwoNoise]; ring
      rw [h1mρ] at hbern
      calc 1 - ρ ^ n ≤ (n : ℝ) * Real.sqrt (ε / (k : ℝ)) := hbern
        _ ≤ Real.sqrt (ε * (k : ℝ)) * Real.sqrt (ε / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hn_le (Real.sqrt_nonneg _)
        _ = ε := by
            rw [← Real.sqrt_mul (by positivity)]
            have : (ε * (k : ℝ)) * (ε / (k : ℝ)) = ε ^ 2 := by field_simp
            rw [this, Real.sqrt_sq hε0.le]
    have hnn : 0 ≤ 1 - ρ ^ n := sub_nonneg.mpr (pow_le_one₀ hρ_nn hρ_le1)
    exact pow_le_pow_left₀ hnn hub 2
  have hD_sq (z : ι → Bool) :
      (𝔼 x : ι → Bool, (D z x) ^ 2) ≤
        ε ^ 2 * (∑ S with S ⊆ U \ B ∧ #S < κ, fourierCoeff (restrictOn B z F) S ^ 2) +
          ∑ S with S ⊆ U \ B ∧ κ ≤ #S, fourierCoeff (restrictOn B z F) S ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    have hproj_fc (g : (ι → Bool) → ℝ) (S : Finset ι) :
        fourierCoeff (projAvg U g) S = if S ⊆ U then fourierCoeff g S else 0 :=
      fourierCoeff_subsetProjection U g S
    have hfcD (S : Finset ι) :
        fourierCoeff (D z) S ^ 2 =
          if S ⊆ U \ B then (1 - ρ ^ #S) ^ 2 * fourierCoeff (restrictOn B z F) S ^ 2 else 0 := by
      have hlin : fourierCoeff (D z) S =
          fourierCoeff (projAvg U (noiseOp ρ (restrictOn B z F))) S -
            fourierCoeff (projAvg U (restrictOn B z F)) S := by
        simp [D, fourierCoeff, sub_mul, expect_sub_distrib]
      rw [hlin, hproj_fc, hproj_fc, fourierCoeff_noiseOp_eq]
      by_cases hSUB : S ⊆ U \ B
      · have hSU : S ⊆ U := hSUB.trans sdiff_subset
        simp only [hSUB, hSU, ↓reduceIte]
        ring
      · rw [ite_eq_right hSUB]
        by_cases hSU : S ⊆ U
        · have hnot_c : ¬(S ⊆ Bᶜ) := fun hSc ↦ hSUB fun i hi ↦
            mem_sdiff.mpr ⟨hSU hi, mem_compl.mp (hSc hi)⟩
          rw [ite_eq_left hSU, fourierCoeff_eq_zero_of_dependsOn (hdep_compl z) hnot_c]
          simp
        · simp [hSU]
    simp_rw [hfcD]
    rw [← sum_filter, ← sum_filter_add_sum_filter_not (univ.filter (· ⊆ U \ B)) (fun S ↦ #S < κ)]
    have hf1 : (univ.filter (· ⊆ U \ B)).filter (fun S ↦ #S < κ) =
        univ.filter (fun S : Finset ι ↦ S ⊆ U \ B ∧ #S < κ) := by ext S; simp
    have hf2 : (univ.filter (· ⊆ U \ B)).filter (fun S ↦ ¬(#S < κ)) =
        univ.filter (fun S : Finset ι ↦ S ⊆ U \ B ∧ κ ≤ #S) := by ext S; simp [not_lt]
    rw [hf1, hf2, mul_sum]
    refine add_le_add (sum_le_sum fun S hS ↦
      mul_le_mul_of_nonneg_right (hlow_factor #S (mem_filter.mp hS).2.2) (sq_nonneg _))
      (sum_le_sum fun S _ ↦ ?_)
    have hnn : 0 ≤ 1 - ρ ^ #S := sub_nonneg.mpr (pow_le_one₀ hρ_nn hρ_le1)
    have hle1 : 1 - ρ ^ #S ≤ 1 := sub_le_self 1 (pow_nonneg hρ_nn #S)
    have hsq1 : (1 - ρ ^ #S) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hnn hle1 2
    exact (mul_le_of_le_one_left (sq_nonneg _) hsq1)
  have hexp_le : (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, (D z x) ^ 2) ≤ ((6 / 5 : ℝ) * ε) ^ 2 := by
    have hparseval_z (z : ι → Bool) :
        (∑ S with S ⊆ U \ B ∧ #S < κ, fourierCoeff (restrictOn B z F) S ^ 2) ≤ 1 := by
      calc (∑ S with S ⊆ U \ B ∧ #S < κ, fourierCoeff (restrictOn B z F) S ^ 2)
          ≤ ∑ S : Finset ι, fourierCoeff (restrictOn B z F) S ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = 𝔼 x, restrictOn B z F x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
        _ = 1 := by simp [sq_restrictOn_toRealSign, F]
    calc (𝔼 z : ι → Bool, 𝔼 x : ι → Bool, (D z x) ^ 2)
        ≤ 𝔼 z : ι → Bool,
            (ε ^ 2 * (∑ S with S ⊆ U \ B ∧ #S < κ, fourierCoeff (restrictOn B z F) S ^ 2) +
              ∑ S with S ⊆ U \ B ∧ κ ≤ #S, fourierCoeff (restrictOn B z F) S ^ 2) :=
          expect_le_expect fun z _ ↦ hD_sq z
      _ = ε ^ 2 * (𝔼 z, ∑ S with S ⊆ U \ B ∧ #S < κ, fourierCoeff (restrictOn B z F) S ^ 2) +
            𝔼 z, ∑ S with S ⊆ U \ B ∧ κ ≤ #S, fourierCoeff (restrictOn B z F) S ^ 2 := by
          rw [expect_add_distrib, ← mul_expect]
      _ ≤ ε ^ 2 * 1 + ε ^ 2 / 4 := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)) hmass
          exact (expect_le_expect fun z _ ↦ hparseval_z z).trans (expect_const univ_nonempty 1).le
      _ ≤ ((6 / 5 : ℝ) * ε) ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt hexp_le).trans_eq (Real.sqrt_sq (by positivity))

/-- Counterexample for the literal reciprocal formula `ρ_lit = 1 - √(k / ε)` on line 1279 of
Claim 5.6 (`main-no-comments.tex:1278-1285`): for `ι = Fin 16`, `k = 16`, `ε = 1 / 4`, `B = ∅`,
`U = {0}`, and `f = dictator 0`, all hypotheses of Claim 5.6 hold, yet `ρ_lit = -7` gives
`|𝔼_z corr(T_{ρ_lit}(f_{B → z}), J_U) - 𝔼_z corr(f_{B → z}, J_U)| = 6 > (6 / 5) * ε = 3 / 10`. -/
public theorem claim_cor_to_cor_noise_literal_rho_counterexample :
    let k : ℕ := 16
    let ε : ℝ := 1 / 4
    let κ : ℕ := max 1 (Nat.ceil (Real.sqrt (ε * (k : ℝ))))
    let B : Finset (Fin 16) := ∅
    let U : Finset (Fin 16) := {0}
    let f : (Fin 16 → Bool) → Bool := dictator 0
    let ρ_lit : ℝ := 1 - Real.sqrt ((k : ℝ) / ε)
    B ⊆ U ∧ #U ≤ k ∧
      (𝔼 z : Fin 16 → Bool,
        ∑ S with S ⊆ U \ B ∧ κ ≤ #S,
          fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2) ≤ ε ^ 2 / 4 ∧
      (6 / 5) * ε <
        |(𝔼 z : Fin 16 → Bool,
            corrWithClass (noiseOp ρ_lit (restrictOn B z (toRealSign f))) (juntasSub U)) -
          (𝔼 z : Fin 16 → Bool,
            corrWithClass (restrictOn B z (toRealSign f)) (juntasSub U))| := by
  intro k ε κ B U f ρ_lit
  have hκ_eq : κ = 2 := by
    have hsqrt : Real.sqrt (ε * (k : ℝ)) = 2 := by
      dsimp [ε, k]
      rw [show (1 / 4 : ℝ) * 16 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [κ]; rw [hsqrt]; norm_num
  have hρ_eq : ρ_lit = -7 := by
    have hsqrt : Real.sqrt ((k : ℝ) / ε) = 8 := by
      dsimp [ε, k]
      rw [show (16 : ℝ) / (1 / 4) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [ρ_lit]; rw [hsqrt]; norm_num
  have hmass0 :
      (𝔼 z : Fin 16 → Bool,
        ∑ S with S ⊆ U \ B ∧ κ ≤ #S,
          fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2) ≤ ε ^ 2 / 4 := by
    have h0 (z : Fin 16 → Bool) :
        (∑ S with S ⊆ U \ B ∧ κ ≤ #S,
          fourierCoeff (restrictOn B z (toRealSign f)) S ^ 2) = 0 := by
      refine sum_eq_zero fun S hS ↦ ?_
      obtain ⟨_, hSU, hκS⟩ := mem_filter.mp hS
      rw [hκ_eq] at hκS
      have hc : #S ≤ 1 := (card_le_card hSU).trans (by decide : #({0} \ ∅ : Finset (Fin 16)) ≤ 1)
      omega
    simp_rw [h0]; rw [expect_const univ_nonempty]; dsimp [ε]; norm_num
  have hrestr (z : Fin 16 → Bool) :
      restrictOn B z (toRealSign f) = chi ℝ ({0} : Finset (Fin 16)) := by
    ext x
    rw [show B = ∅ from rfl, restrictOn_empty, show f = dictator 0 from rfl,
      toRealSign_dictator, chi_singleton]
  have hproj_chi (c : ℝ) (x : Fin 16 → Bool) :
      projAvg U (fun y ↦ c * chi ℝ ({0} : Finset (Fin 16)) y) x =
        c * chi ℝ ({0} : Finset (Fin 16)) x := by
    have hdep : DependsOn (fun y : Fin 16 → Bool ↦ c * chi ℝ ({0} : Finset (Fin 16)) y)
        (U : Set (Fin 16)) :=
      fun x₁ x₂ hxy ↦ by simp [chi_singleton, hxy 0 (by simp [U])]
    rw [projAvg_eq_self_of_dependsOn hdep]
  have hcorr1 (z : Fin 16 → Bool) :
      corrWithClass (restrictOn B z (toRealSign f)) (juntasSub U) = 1 := by
    rw [hrestr z, (claim_maximum_correlation_junta _ U).2.2]
    have hpt (x : Fin 16 → Bool) : |projAvg U (chi ℝ ({0} : Finset (Fin 16))) x| = 1 := by
      have := hproj_chi 1 x
      simp only [one_mul] at this
      rw [this, chi_singleton, abs_signVal]
    simp_rw [hpt]; exact expect_const univ_nonempty 1
  have hcorr7 (z : Fin 16 → Bool) :
      corrWithClass (noiseOp ρ_lit (restrictOn B z (toRealSign f))) (juntasSub U) = 7 := by
    rw [hrestr z, hρ_eq, (claim_maximum_correlation_junta _ U).2.2]
    have hno : noiseOp (-7) (chi ℝ ({0} : Finset (Fin 16))) =
        fun y ↦ (-7 : ℝ) * chi ℝ ({0} : Finset (Fin 16)) y := by
      ext y; simpa using noiseOp_chi (-7) ({0} : Finset (Fin 16)) y
    rw [hno]
    have hpt (x : Fin 16 → Bool) :
        |projAvg U (fun y ↦ (-7 : ℝ) * chi ℝ ({0} : Finset (Fin 16)) y) x| = 7 := by
      rw [hproj_chi (-7) x, abs_mul, chi_singleton, abs_signVal]
      norm_num
    simp_rw [hpt]; exact expect_const univ_nonempty 7
  refine ⟨empty_subset U, by decide, hmass0, ?_⟩
  simp_rw [hcorr7, hcorr1, expect_const univ_nonempty]
  dsimp [ε]; norm_num

end PhaseTwoClaims

end Papers.arxiv_2106_00287
