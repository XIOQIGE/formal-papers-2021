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

public import Papers.arxiv_2106_00287.SubexpJuntaTester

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
# Maximum $k$-Subset Fourier Mass and Phase-Two Mass Estimator (Appendix A)

Formalizes `maxSubsetFourierMass`, the post-restriction Parseval identity
`subsetFourierMass_eq_expect_restrictOn`, the subset-intersection loss bound
`subsetFourierMass_inter_loss_le`, and the noise-free Phase-Two mass estimator `algPhaseTwoMass`
(`phaseTwoMassQueryBound_le_exp`, `lemma_phase_two_mass_correctness`,
`main-no-comments.tex:1520-1545`) of Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

section MaxSubsetFourierMass

/-! ### Maximum $k$-Subset Fourier Mass and Post-Restriction Parseval Decomposition -/

/-- Maximum Fourier mass $\max_{U \subseteq \iota, |U| \le k} \sum_{S \subseteq U} \hat{F}(S)^2$
captured by any subset of at most `k` coordinates (`main-no-comments.tex:1399-1403,1535`). -/
public noncomputable def maxSubsetFourierMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) (k : ℕ) : ℝ :=
  ((univ : Finset ι).powerset.filter fun U ↦ #U ≤ k).sup'
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), Nat.zero_le k⟩⟩
    (fun U ↦ ∑ S ∈ U.powerset, fourierCoeff F S ^ 2)

public theorem subsetFourierMass_le_maxSubsetFourierMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) {k : ℕ} {U : Finset ι} (hUk : #U ≤ k) :
    (∑ S ∈ U.powerset, fourierCoeff F S ^ 2) ≤ maxSubsetFourierMass F k :=
  Finset.le_sup' (f := fun W : Finset ι ↦ ∑ S ∈ W.powerset, fourierCoeff F S ^ 2)
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ U), hUk⟩)

public theorem exists_eq_maxSubsetFourierMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) (k : ℕ) :
    ∃ T : Finset ι, #T ≤ k ∧
      (∑ S ∈ T.powerset, fourierCoeff F S ^ 2) = maxSubsetFourierMass F k := by
  obtain ⟨T, hT_mem, hT_eq⟩ := Finset.exists_mem_eq_sup'
    (s := (univ : Finset ι).powerset.filter fun U ↦ #U ≤ k)
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), Nat.zero_le k⟩⟩
    (fun U ↦ ∑ S ∈ U.powerset, fourierCoeff F S ^ 2)
  exact ⟨T, (mem_filter.mp hT_mem).2, hT_eq.symm⟩

public theorem maxSubsetFourierMass_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) :
    maxSubsetFourierMass F 0 = fourierCoeff F ∅ ^ 2 := by
  obtain ⟨T, hT0, hT_eq⟩ := exists_eq_maxSubsetFourierMass F 0
  have hTe : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hT0)
  subst hTe
  simpa using hT_eq.symm

public theorem maxSubsetFourierMass_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (k : ℕ) :
    0 ≤ maxSubsetFourierMass (toRealSign f) k ∧ maxSubsetFourierMass (toRealSign f) k ≤ 1 := by
  refine ⟨(sq_nonneg (fourierCoeff (toRealSign f) ∅)).trans ?_, ?_⟩
  · simpa using subsetFourierMass_le_maxSubsetFourierMass (toRealSign f) (Nat.zero_le k) (U := ∅)
  · obtain ⟨T, _, hT_eq⟩ := exists_eq_maxSubsetFourierMass (toRealSign f) k
    rw [← hT_eq]
    calc (∑ S ∈ T.powerset, fourierCoeff (toRealSign f) S ^ 2)
        ≤ ∑ S : Finset ι, fourierCoeff (toRealSign f) S ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = 𝔼 x, toRealSign f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
      _ = 1 := by simp

/-- Fourier mass lost when intersecting `T` (`#T ≤ k`) with `S` is bounded by the sum of low-degree
influences over `T \ S`. -/
public theorem subsetFourierMass_inter_loss_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) {k : ℕ} {T S : Finset ι} (hTk : #T ≤ k) :
    (∑ R ∈ T.powerset, fourierCoeff F R ^ 2) -
      (∑ R ∈ (T ∩ S).powerset, fourierCoeff F R ^ 2) ≤
      ∑ i ∈ T \ S, lowDegInf k i F := by
  have hsplit := sum_filter_add_sum_filter_not T.powerset (fun R ↦ R ⊆ T ∩ S)
    (fun R ↦ fourierCoeff F R ^ 2)
  have hf_in : T.powerset.filter (fun R ↦ R ⊆ T ∩ S) = (T ∩ S).powerset := by
    ext R; simp only [mem_filter, mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans inter_subset_left, h⟩⟩
  rw [hf_in] at hsplit
  have hrem_eq : (∑ R ∈ T.powerset, fourierCoeff F R ^ 2) -
      (∑ R ∈ (T ∩ S).powerset, fourierCoeff F R ^ 2) =
      ∑ R ∈ T.powerset.filter (fun R ↦ ¬(R ⊆ T ∩ S)), fourierCoeff F R ^ 2 := by linarith
  rw [hrem_eq]
  set P_rem := T.powerset.filter (fun R ↦ ¬(R ⊆ T ∩ S))
  have hle_dbl : ∑ R ∈ P_rem, fourierCoeff F R ^ 2 ≤
      ∑ R ∈ P_rem, ∑ _i ∈ R ∩ (T \ S), fourierCoeff F R ^ 2 := by
    refine sum_le_sum fun R hR ↦ ?_
    obtain ⟨hRT, hnot⟩ := mem_filter.mp hR
    rw [mem_powerset] at hRT
    have hex : ∃ i ∈ R, i ∉ S := by
      by_contra hall; push Not at hall
      exact hnot fun i hi ↦ mem_inter.mpr ⟨hRT hi, hall i hi⟩
    obtain ⟨i, hiR, hiS⟩ := hex
    have h1 : (1 : ℝ) ≤ #(R ∩ (T \ S)) :=
      Nat.one_le_cast.mpr (card_pos.mpr ⟨i, mem_inter.mpr ⟨hiR, mem_sdiff.mpr ⟨hRT hiR, hiS⟩⟩⟩)
    rw [sum_const, nsmul_eq_mul]
    exact le_mul_of_one_le_left (sq_nonneg _) h1
  have hswap : (∑ R ∈ P_rem, ∑ _i ∈ R ∩ (T \ S), fourierCoeff F R ^ 2) =
      ∑ i ∈ T \ S, ∑ R ∈ P_rem.filter (i ∈ ·), fourierCoeff F R ^ 2 :=
    sum_comm' (s := P_rem) (t := fun R ↦ R ∩ (T \ S))
      (t' := T \ S) (s' := fun i ↦ P_rem.filter (i ∈ ·))
      (f := fun R _ ↦ fourierCoeff F R ^ 2)
      (fun R i ↦ by simp only [mem_filter, mem_inter, and_assoc])
  refine hle_dbl.trans (hswap.trans_le (sum_le_sum fun i _ ↦ ?_))
  exact sum_fourierCoeff_sq_le_lowDegreeInfluence
    (fun R hR ↦ by
      obtain ⟨hRP, hiR⟩ := mem_filter.mp hR
      exact ⟨hiR, (card_le_card (mem_powerset.mp (mem_filter.mp hRP).1)).trans hTk⟩) F

/-- Exact post-restriction Parseval decomposition (`main-no-comments.tex:1536-1538`): for any
`B ⊆ U`, `∑ R ∈ U.powerset, fourierCoeff F R ^ 2` equals
`𝔼 z : ι → Bool, ∑ S with S ⊆ U \ B, fourierCoeff (restrictOn B z F) S ^ 2`. -/
public theorem subsetFourierMass_eq_expect_restrictOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Bool) → ℝ) {B U : Finset ι} (hBU : B ⊆ U) :
    (∑ R ∈ U.powerset, fourierCoeff F R ^ 2) =
      𝔼 z : ι → Bool, ∑ S with S ⊆ U \ B, fourierCoeff (restrictOn B z F) S ^ 2 := by
  have hproj_fc (g : (ι → Bool) → ℝ) (S : Finset ι) :
      fourierCoeff (projAvg U g) S = if S ⊆ U then fourierCoeff g S else 0 :=
    fourierCoeff_subsetProjection U g S
  have hlhs_sq : (∑ R ∈ U.powerset, fourierCoeff F R ^ 2) = 𝔼 y : ι →
    Bool, (projAvg U F y) ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    simp_rw [hproj_fc]
    symm
    have h1 : (∑ S : Finset ι, (if S ⊆ U then fourierCoeff F S else 0) ^ 2) =
        ∑ S : Finset ι, if S ∈ U.powerset then fourierCoeff F S ^ 2 else 0 :=
      sum_congr rfl fun S _ ↦ by simp only [mem_powerset]; split_ifs <;> ring
    rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hdep_compl (z : ι → Bool) : DependsOn (restrictOn B z F) ((Bᶜ : Finset ι) : Set ι) :=
    dependsOn_restrictOn_compl B z F
  have hproj_restr (z x : ι → Bool) :
      projAvg U (restrictOn B z F) x = projAvg U F (B.piecewise z x) :=
    projAvg_restrictOn_apply hBU F z x
  have hrhs_sq (z : ι → Bool) :
      (∑ S with S ⊆ U \ B, fourierCoeff (restrictOn B z F) S ^ 2) =
        𝔼 x : ι → Bool, (projAvg U (restrictOn B z F) x) ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    simp_rw [hproj_fc]
    symm
    have hcongr : (∑ S : Finset ι, (if S ⊆ U then fourierCoeff (restrictOn B z F) S else 0) ^ 2) =
        ∑ S : Finset ι, if S ⊆ U \ B then fourierCoeff (restrictOn B z F) S ^ 2 else 0 := by
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hSUB : S ⊆ U \ B
      · simp [hSUB, hSUB.trans sdiff_subset]
      · rw [ite_eq_right hSUB]
        by_cases hSU : S ⊆ U
        · have hnot_c : ¬(S ⊆ Bᶜ) := fun hSc ↦ hSUB fun i hi ↦
            mem_sdiff.mpr ⟨hSU hi, mem_compl.mp (hSc hi)⟩
          rw [ite_eq_left hSU, fourierCoeff_eq_zero_of_dependsOn (hdep_compl z) hnot_c]; ring
        · simp [hSU]
    rw [hcongr, ← sum_filter]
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
  rw [hlhs_sq]
  simp_rw [hrhs_sq, hproj_restr]
  exact (hpw_exp (fun y ↦ (projAvg U F y) ^ 2)).symm

/-! ### Noise-Free Phase-Two Mass Estimator (`algPhaseTwoMass`, Appendix A) -/

/-- Clamp a real number into `[-1, 1]`. -/
@[expose] public noncomputable def clampUnit (r : ℝ) : ℝ :=
  max (-1) (min 1 r)

public theorem clampUnit_eq_self {r : ℝ} (hr : |r| ≤ 1) : clampUnit r = r := by
  dsimp [clampUnit]
  rw [min_eq_right (abs_le.mp hr).2, max_eq_right (abs_le.mp hr).1]

public theorem clampUnit_props (a b : ℝ) :
    |clampUnit a| ≤ 1 ∧ |clampUnit a - clampUnit b| ≤ |a - b| ∧
      |(clampUnit a) ^ 2 - (clampUnit b) ^ 2| ≤ 2 * |a - b| := by
  have habs (r : ℝ) : |clampUnit r| ≤ 1 := by
    dsimp [clampUnit]
    exact abs_le.mpr ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 r)⟩
  have hmin_lip (x y : ℝ) : |min 1 x - min 1 y| ≤ |x - y| := by
    simp only [min_def]
    split_ifs <;> exact abs_le.mpr
      ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
        by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩
  have hmax_lip (x y : ℝ) : |max (-1) x - max (-1) y| ≤ |x - y| := by
    simp only [max_def]
    split_ifs <;> exact abs_le.mpr
      ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
        by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩
  have hlip : |clampUnit a - clampUnit b| ≤ |a - b| :=
    (hmax_lip (min 1 a) (min 1 b)).trans (hmin_lip a b)
  refine ⟨habs a, hlip, ?_⟩
  rw [show (clampUnit a) ^ 2 - (clampUnit b) ^ 2 =
    (clampUnit a - clampUnit b) * (clampUnit a + clampUnit b) by ring, abs_mul]
  have hsum : |clampUnit a + clampUnit b| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [habs a, habs b])
  calc |clampUnit a - clampUnit b| * |clampUnit a + clampUnit b|
      ≤ |a - b| * 2 := mul_le_mul hlip hsum (abs_nonneg _) (abs_nonneg _)
    _ = 2 * |a - b| := mul_comm _ _

/-- Clamped low-degree post-restriction Fourier mass score in `[0, 1]` on candidate `U_idx`
(`main-no-comments.tex:1543`). -/
public noncomputable def phaseTwoMassScore {m k' : ℕ}
    (e : Fin k' ↪o Fin m) (ζ : ℕ)
    (fc : Finset (Fin k') → ℝ) (U_idx : Finset (Fin m)) : ℝ :=
  let U_rem := univ.filter fun a : Fin k' ↦ e a ∈ U_idx
  min 1 (∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ ζ), (clampUnit (fc S)) ^ 2)

/-- Worst-case `WithCoordAlg` query budget of `algPhaseTwoMass`. -/
@[expose] public noncomputable def phaseTwoMassQueryBound (m k : ℕ) (ε δ : ℝ) : ℕ :=
  if k = 0 then
    fourierSampleCount (min 1 (ε / 2)) δ + 1
  else if 1 ≤ ε then
    0
  else
    let κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    phaseTwoCoreQueryBound m k κ₂ (ε / 2) ((1 / 2 : ℝ) * ε) δ

/-- Appendix A Phase-Two mass estimator (`main-no-comments.tex:1542-1545`): estimates
`m_U = 𝔼_z [∑_{S ⊆ U \ B, #S ≤ κ₂} fourierCoeff (restrictOn B z F) S ^ 2]` across all supersets
`B_idx ⊆ U_idx` of size `≤ k` without applying a noise operator. -/
@[expose] public noncomputable def algPhaseTwoMass {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (B_idx : Finset (Fin m)) (ε δ : ℝ) :
    WithCoordAlg ι m (Finset (Fin m) × ℝ) :=
  if _hk0 : k = 0 then
    let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
      fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
    (fun est ↦ (∅, (clampUnit est) ^ 2)) <$>
      estimateFourierBounded U0 ∅ (fourierSampleCount (min 1 (ε / 2)) δ)
  else if _hε1 : 1 ≤ ε then
    pure (B_idx, 0)
  else
    let rem := (univ : Finset (Fin m)) \ B_idx
    let k' := #rem
    let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
    let κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    let M_κ := ∑ j ∈ range (min k κ₂ + 1), k.choose j
    let N_cand_max := (k + 1) * max 1 (m ^ k)
    let N_low_max := (κ₂ + 1) * max 1 (m ^ κ₂)
    let t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
    let η_fc := ((1 / 2 : ℝ) * ε) / (2 * (M_κ : ℝ))
    let δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
    (fun rounds ↦
      let mEst (U_idx : Finset (Fin m)) : ℝ :=
        (∑ t : Fin t_z, phaseTwoMassScore e κ₂ (roundFourierTable (rounds t)) U_idx) / (t_z : ℝ)
      argmaxWithDefault mEst B_idx (candSubsetsList B_idx k)) <$>
      replicateFin t_z (algLowDegRound m B_idx κ₂ η_fc δ_fc)

/-- Standalone worst-case query bound for `algPhaseTwoMass`. -/
public theorem isQueryBounded_algPhaseTwoMass {ι : Type} [Fintype ι] [DecidableEq ι]
    (m k : ℕ) (B_idx : Finset (Fin m)) (ε δ : ℝ) :
    ProbOracleComp.IsQueryBounded (algPhaseTwoMass (ι := ι) m k B_idx ε δ)
      (phaseTwoMassQueryBound m k ε δ) := by
  by_cases hk0 : k = 0
  · simp only [algPhaseTwoMass, phaseTwoMassQueryBound, hk0, ↓reduceDIte, ↓reduceIte]
    have hU0 (x : Fin 0 → Bool) :
        ProbOracleComp.IsQueryBounded
          ((fun _ : Fin 0 → Bool ↦ sampleUniform (ι → Bool) >>= queryFnCoord (m := m)) x) 1 := by
      simpa using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
        isQueryBounded_queryFnCoord y
    exact (isQueryBounded_map _ (isQueryBounded_estimateFourierBounded hU0 ∅ _)).mono (by omega)
  · by_cases hε1 : 1 ≤ ε
    · simp only [algPhaseTwoMass, phaseTwoMassQueryBound, hk0, hε1, ↓reduceDIte, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ 0
    · simp only [algPhaseTwoMass, phaseTwoMassQueryBound, hk0, hε1, ↓reduceDIte, ↓reduceIte]
      set rem := (univ : Finset (Fin m)) \ B_idx
      set κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
      have hlow_le : (lowDegList #rem κ₂).length ≤ (κ₂ + 1) * max 1 (m ^ κ₂) :=
        (length_lowDegList_le #rem κ₂).trans
          (Nat.mul_le_mul_left (κ₂ + 1)
            (max_le_max_left 1 (Nat.pow_le_pow_left (by simpa using card_le_univ rem) κ₂)))
      exact isQueryBounded_map _ (isQueryBounded_replicateFin _
        ((isQueryBounded_algLowDegRound m B_idx κ₂ _ _).mono (Nat.mul_le_mul_right _ hlow_le)))

/-- Explicit $\log(1/\delta) \cdot 2^{O(\sqrt{k}\log(m + k + 1/\varepsilon))}$ complexity bound on
`phaseTwoMassQueryBound` (Appendix A, `main-no-comments.tex:1544`). -/
public theorem phaseTwoMassQueryBound_le_exp
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 10)
    (phaseTwoMassQueryBound m k ε δ : ℝ) ≤
      Real.exp (2 * Real.log (2 / δ) + 150 * (Real.sqrt (k : ℝ) + 1) * L) := by
  intro L
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  by_cases hε_ge1 : 1 ≤ ε
  · simp only [phaseTwoMassQueryBound, hk0, hε_ge1, ↓reduceIte, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · simp only [phaseTwoMassQueryBound, hk0, hε_ge1, ↓reduceIte]
    set κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    have hexp := phaseTwoCoreQueryBound_le_exp hm hk κ₂
      le_rfl (by norm_num) hε0 hε1 hδ0 hδ1
    dsimp only at hexp
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    have hL_nn : 0 ≤ L :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m),
        (Nat.cast_nonneg k : (0 : ℝ) ≤ k), show (0 : ℝ) ≤ 2 / ε by positivity])
    have hκ_le : (κ₂ : ℝ) ≤ Real.sqrt (k : ℝ) + 1 := by
      have hceil := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (k : ℝ))).le
      have hmaxR : (κ₂ : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (k : ℝ)) : ℝ) := by
        dsimp [κ₂]; exact_mod_cast rfl
      rw [hmaxR]
      exact max_le (by linarith [Real.sqrt_nonneg (k : ℝ)]) (by linarith)
    nlinarith only [hL_nn, hκ_le, Real.sqrt_nonneg (k : ℝ)]

/-- Appendix A analogue of Lemma 5.7 (`main-no-comments.tex:1535-1545`): for `#B_idx ≤ k`, `0 < ε`,
`0 < δ`, and injective `jFn`, `algPhaseTwoMass m k B_idx ε δ` makes at most
`phaseTwoMassQueryBound m k ε δ` queries, outputs `(U_idx, m_est)` with `B_idx ⊆ U_idx` and
`#U_idx ≤ k`, and with probability at least `1 - δ`:
(1) `m_est ≤ (∑ R ∈ (U_idx.image jFn).powerset, fourierCoeff (toRealSign f) R ^ 2) + ε`; and
(2) for every `T ⊆ univ.image jFn` of size `#T ≤ k` with `B_idx.image jFn ⊆ T`,
`(∑ R ∈ T.powerset, fourierCoeff (toRealSign f) R ^ 2) - highMass - ε ≤ m_est` where `highMass` is
the post-restriction Fourier mass at `#S > κ₂` inside `T \ B_idx.image jFn`. -/
public theorem lemma_phase_two_mass_correctness {ι : Type} [Fintype ι] [DecidableEq ι]
    {m k : ℕ} (f : (ι → Bool) → Bool) {jFn : Fin m → ι} (hinj : Function.Injective jFn)
    {B_idx : Finset (Fin m)} (hBk : #B_idx ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    let κ₂ := max 1 (Nat.ceil (Real.sqrt (k : ℝ)))
    ProbOracleComp.IsQueryBounded (algPhaseTwoMass (ι := ι) m k B_idx ε δ)
        (phaseTwoMassQueryBound m k ε δ) ∧
      ((evalWithCoord (algPhaseTwoMass m k B_idx ε δ) f jFn).toOuterMeasure
        {um : Finset (Fin m) × ℝ |
          ¬(B_idx ⊆ um.1 ∧ #um.1 ≤ k ∧
            um.2 ≤ (∑ R ∈ (um.1.image jFn).powerset, fourierCoeff (toRealSign f) R ^ 2) + ε ∧
            ∀ T : Finset ι, B_idx.image jFn ⊆ T → T ⊆ univ.image jFn → #T ≤ k →
              (∑ R ∈ T.powerset, fourierCoeff (toRealSign f) R ^ 2) -
                (𝔼 z : ι → Bool,
                  ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ₂ ≤ #S,
                    fourierCoeff (restrictOn (B_idx.image jFn) z (toRealSign f)) S ^ 2) - ε ≤
                um.2)}).toReal ≤ δ := by
  intro κ₂
  set F := toRealSign f
  by_cases hk0 : k = 0
  · subst hk0
    have hB_emp : B_idx = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hBk)
    subst hB_emp
    let U0 : (Fin 0 → Bool) → WithCoordAlg ι m Bool :=
      fun _ ↦ sampleUniform (ι → Bool) >>= queryFnCoord
    have hU0_q (x : Fin 0 → Bool) : ProbOracleComp.IsQueryBounded (U0 x) 1 := by
      simpa [U0] using (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
        isQueryBounded_queryFnCoord y
    have hU0_alg : IsRandomizedBoundedAlg (exactCoordHandler f jFn)
        (fun _ : Fin 0 → Bool ↦ 𝔼 y : ι → Bool, F y) U0 := by
      refine ⟨fun _ ↦ (abs_expect_le _ _).trans
        ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp)), fun _ ↦ ?_⟩
      dsimp [U0]
      change pmfSignExpect (evalWithCoord (sampleUniform (ι → Bool) >>= queryFnCoord) f jFn) = _
      rw [evalWithCoord_bind, evalWithCoord_sampleUniform]
      simp_rw [evalWithCoord_queryFnCoord]
      exact pmfSignExpect_uniform_bind_pure f
    have hest := claim_estimate_fourier_bounded hU0_alg hU0_q ∅
      (by positivity : 0 < min 1 (ε / 2)) hδ0 le_rfl
    have hq_tot : ProbOracleComp.IsQueryBounded (algPhaseTwoMass (ι := ι) m 0 ∅ ε δ)
        (phaseTwoMassQueryBound m 0 ε δ) := isQueryBounded_algPhaseTwoMass m 0 ∅ ε δ
    refine ⟨hq_tot, ?_⟩
    simp only [algPhaseTwoMass, ↓reduceDIte, evalWithCoord_map, PMF.toOuterMeasure_map_apply]
    refine le_trans ?_ hest.2
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun est hbad ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hbad ⊢
    by_contra hlt_e; push Not at hlt_e
    apply hbad
    have hfc0 : fourierCoeff (fun _ : Fin 0 → Bool ↦ 𝔼 y : ι → Bool, F y) ∅ = fourierCoeff F ∅ := by
      simp [fourierCoeff]
    rw [hfc0] at hlt_e
    have hfc_le1 : |fourierCoeff F ∅| ≤ 1 := by
      rw [fourierCoeff_empty]
      exact (abs_expect_le _ _).trans
        ((expect_le_expect fun _ _ ↦ (abs_toRealSign f _).le).trans (by simp))
    have hcl_eq : clampUnit (fourierCoeff F ∅) = fourierCoeff F ∅ := by
      dsimp [clampUnit]
      rw [min_eq_right (abs_le.mp hfc_le1).2, max_eq_right (abs_le.mp hfc_le1).1]
    have hsq_diff : |(clampUnit est) ^ 2 - fourierCoeff F ∅ ^ 2| ≤ ε := by
      rw [← hcl_eq]
      calc |(clampUnit est) ^ 2 - (clampUnit (fourierCoeff F ∅)) ^ 2|
          ≤ 2 * |est - fourierCoeff F ∅| := (clampUnit_props est _).2.2
        _ ≤ 2 * min 1 (ε / 2) := by linarith
        _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left (min_le_right 1 _) (by norm_num)
        _ = ε := by ring
    refine ⟨Subset.rfl, le_rfl, ?_, fun T _ _ hT0 ↦ ?_⟩
    · simp only [image_empty, powerset_empty, sum_singleton]
      linarith [(abs_le.mp hsq_diff).2]
    · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hT0)]
      simp only [powerset_empty, sum_singleton]
      exact (sub_le_sub_right
        (sub_le_self _ (expect_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) ε).trans
        (by linarith [(abs_le.mp hsq_diff).1])
  · by_cases hε1 : 1 ≤ ε
    · have hq0 : ProbOracleComp.IsQueryBounded (algPhaseTwoMass (ι := ι) m k B_idx ε δ)
          (phaseTwoMassQueryBound m k ε δ) := isQueryBounded_algPhaseTwoMass m k B_idx ε δ
      refine ⟨hq0, ?_⟩
      simp only [algPhaseTwoMass, hk0, hε1, ↓reduceDIte, evalWithCoord_pure,
        PMF.toOuterMeasure_pure_apply]
      rw [ite_eq_right (by
        simp only [Set.mem_ofPred_eq, not_not]
        refine ⟨Subset.rfl, hBk, ?_, fun T _ _ hTk ↦ ?_⟩
        · have : 0 ≤ ∑ R ∈ (B_idx.image jFn).powerset, fourierCoeff F R ^ 2 :=
            sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
        · have hle1 : (∑ R ∈ T.powerset, fourierCoeff F R ^ 2) ≤ 1 :=
            (subsetFourierMass_le_maxSubsetFourierMass F hTk).trans
              (maxSubsetFourierMass_mem_Icc f k).2
          exact (sub_le_sub_right
            (sub_le_self _ (expect_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)) ε).trans
            (by linarith)), ENNReal.toReal_zero]
      exact hδ0.le
    · push Not at hε1
      set rem := (univ : Finset (Fin m)) \ B_idx
      set k' := #rem
      let e : Fin k' ↪o Fin m := rem.orderEmbOfFin rfl
      set M_κ := ∑ j ∈ range (min k κ₂ + 1), k.choose j
      have hMκ_pos : 1 ≤ M_κ := by
        have h0 : 0 ∈ range (min k κ₂ + 1) := mem_range.mpr (Nat.zero_lt_succ _)
        simpa using single_le_sum (f := fun j ↦ k.choose j) (fun _ _ ↦ Nat.zero_le _) h0
      set N_cand_max := (k + 1) * max 1 (m ^ k)
      set N_low_max := (κ₂ + 1) * max 1 (m ^ κ₂)
      have hNcand_pos : 1 ≤ N_cand_max := Nat.mul_pos (by omega) (by positivity)
      have hNlow_pos : 1 ≤ N_low_max := Nat.mul_pos (by omega) (by positivity)
      set t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
      set η_fc := ((1 / 2 : ℝ) * ε) / (2 * (M_κ : ℝ))
      have hη_pos : 0 < η_fc := by positivity
      set δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
      have hδfc_pos : 0 < δ_fc := by positivity
      set m_in := fourierSampleCount (η_fc / 2) δ_fc
      have hround_sp := algLowDegRound_spec f hinj B_idx κ₂ hη_pos hδfc_pos
      have hlow_le : (lowDegList k' κ₂).length ≤ N_low_max :=
        (length_lowDegList_le k' κ₂).trans
          (Nat.mul_le_mul_left (κ₂ + 1)
            (max_le_max_left 1 (Nat.pow_le_pow_left (by simpa using card_le_univ rem) κ₂)))
      have hnot1 : ¬(1 ≤ ε) := not_le.mpr hε1
      have hq_tot : ProbOracleComp.IsQueryBounded (algPhaseTwoMass (ι := ι) m k B_idx ε δ)
          (phaseTwoMassQueryBound m k ε δ) := isQueryBounded_algPhaseTwoMass m k B_idx ε δ
      refine ⟨hq_tot, ?_⟩
      let f_z (zFull : Fin m → Bool) (x : Fin k' → Bool) : ℝ :=
        implicitJunta f jFn (embedCoord e x zFull)
      -- Lipschitz bound on `phaseTwoMassScore`:
      have hscore_lip (fc₁ fc₂ : Finset (Fin k') → ℝ)
          (hacc : ∀ S : Finset (Fin k'), #S ≤ κ₂ → |fc₁ S - fc₂ S| ≤ η_fc)
          (U_idx : Finset (Fin m)) (hUk : #U_idx ≤ k) :
          |phaseTwoMassScore e κ₂ fc₁ U_idx - phaseTwoMassScore e κ₂ fc₂ U_idx| ≤ ε / 2 := by
        set U_rem := univ.filter fun a : Fin k' ↦ e a ∈ U_idx
        have hUrem_k : #U_rem ≤ k := by
          have hsub : U_rem.image e ⊆ U_idx := fun r hr ↦ by
            obtain ⟨a, ha, rfl⟩ := mem_image.mp hr; exact (mem_filter.mp ha).2
          rw [← card_image_of_injective U_rem e.injective]
          exact (card_le_card hsub).trans hUk
        set P_filt := U_rem.powerset.filter fun S ↦ #S ≤ κ₂
        have hP_card : #P_filt ≤ M_κ := by
          have hbiU : P_filt = (range (min k κ₂ + 1)).biUnion fun j ↦ U_rem.powersetCard j := by
            ext S
            simp only [P_filt, mem_filter, mem_powerset, mem_biUnion, mem_range,
              mem_powersetCard, Nat.lt_succ_iff, le_min_iff]
            exact ⟨fun ⟨hSU, hSκ⟩ ↦ ⟨#S, ⟨(card_le_card hSU).trans hUrem_k, hSκ⟩, hSU, rfl⟩,
              by rintro ⟨j, ⟨_, hjκ⟩, hSU, rfl⟩; exact ⟨hSU, hjκ⟩⟩
          rw [hbiU]
          exact card_biUnion_le.trans (sum_le_sum fun j _ ↦ by
            rw [card_powersetCard]; exact Nat.choose_le_choose j hUrem_k)
        have hmin_lip (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
          simp only [min_def]
          split_ifs <;> exact abs_le.mpr
            ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
              by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
        dsimp [phaseTwoMassScore]
        refine (hmin_lip _ _).trans ?_
        rw [← sum_sub_distrib]
        calc |∑ S ∈ P_filt, ((clampUnit (fc₁ S)) ^ 2 - (clampUnit (fc₂ S)) ^ 2)|
            ≤ ∑ S ∈ P_filt, |(clampUnit (fc₁ S)) ^ 2 - (clampUnit (fc₂ S)) ^ 2| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S ∈ P_filt, (2 * η_fc) := sum_le_sum fun S hS ↦
              (clampUnit_props _ _).2.2.trans
                (mul_le_mul_of_nonneg_left (hacc S (mem_filter.mp hS).2) (by norm_num))
          _ = (#P_filt : ℝ) * (2 * η_fc) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (M_κ : ℝ) * (2 * η_fc) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) (by positivity)
          _ = ε / 2 := by dsimp [η_fc]; field_simp
      -- Exact expected value of `phaseTwoMassScore` on `fourierCoeff (f_z zFull)`:
      have htrue_mass_eq (U_idx : Finset (Fin m)) :
          (𝔼 zFull : Fin m → Bool, phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) U_idx) =
            𝔼 z : ι → Bool,
              ∑ S with S ⊆ U_idx.image jFn \ B_idx.image jFn ∧ #S ≤ κ₂,
                fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2 := by
        set B := B_idx.image jFn
        set U := U_idx.image jFn
        set U_rem := univ.filter fun a : Fin k' ↦ e a ∈ U_idx
        have hrem_img : univ.image e = rem := by
          refine eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
          · obtain ⟨a, _, rfl⟩ := mem_image.mp hr; exact Finset.orderEmbOfFin_mem rem rfl a
          · rw [card_image_of_injective univ e.injective, card_univ, Fintype.card_fin]
        have hUrem_img : (U_rem.image e).image jFn = U \ B := by
          ext i
          simp only [U_rem, U, B, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
          constructor
          · rintro ⟨r, ⟨a, haU, rfl⟩, rfl⟩
            refine ⟨⟨e a, haU, rfl⟩, ?_⟩
            rintro ⟨r', hr'B, heq⟩
            exact (mem_sdiff.mp (Finset.orderEmbOfFin_mem rem rfl a)).2 (hinj heq ▸ hr'B)
          · rintro ⟨⟨r, hrU, rfl⟩, hj_notB⟩
            have hr_rem : r ∈ univ.image e := by
              rw [hrem_img]; exact mem_sdiff.mpr ⟨mem_univ r, fun hrB ↦ hj_notB ⟨r, hrB, rfl⟩⟩
            obtain ⟨a, _, rfl⟩ := mem_image.mp hr_rem
            exact ⟨e a, ⟨a, hrU, rfl⟩, rfl⟩
        have hexp_z_eq :
            (𝔼 zFull : Fin m → Bool, phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) U_idx) =
              𝔼 z : ι → Bool,
                phaseTwoMassScore e κ₂ (fourierCoeff (f_z (fun r ↦ z (jFn r)))) U_idx := by
          have h1 := expect_expect_embedCoord hinj
            (fun z ↦ phaseTwoMassScore e κ₂ (fourierCoeff (f_z (fun r ↦ z (jFn r)))) U_idx)
          have hpt (zFull : Fin m → Bool) (z₀ : ι → Bool) :
              (fun r ↦ embedCoord jFn zFull z₀ (jFn r)) = zFull :=
            funext fun r ↦ embedCoord_apply_jFn hinj zFull z₀ r
          simp_rw [hpt, expect_const univ_nonempty] at h1
          exact h1
        rw [hexp_z_eq]
        refine expect_congr rfl fun z _ ↦ ?_
        have hfc_abs (S : Finset (Fin k')) :
            |fourierCoeff (f_z (fun r ↦ z (jFn r))) S| ≤ 1 := by
          refine (abs_expect_le _ _).trans
            ((expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun x _ ↦ ?_).trans
              (expect_const univ_nonempty 1).le)
          rw [abs_mul, chi, Finset.abs_prod]
          simpa [f_z] using abs_implicitJunta_le_one f jFn _
        have hcl_eq (S : Finset (Fin k')) :
            clampUnit (fourierCoeff (f_z (fun r ↦ z (jFn r))) S) =
              fourierCoeff (f_z (fun r ↦ z (jFn r))) S := by
          dsimp [clampUnit]
          rw [min_eq_right (abs_le.mp (hfc_abs S)).2, max_eq_right (abs_le.mp (hfc_abs S)).1]
        dsimp [phaseTwoMassScore]
        simp_rw [hcl_eq]
        have hsum_le1 :
            (∑ S ∈ U_rem.powerset.filter (fun S ↦ #S ≤ κ₂),
              fourierCoeff (f_z (fun r ↦ z (jFn r))) S ^ 2) ≤ 1 := by
          calc _ ≤ ∑ S : Finset (Fin k'), fourierCoeff (f_z (fun r ↦ z (jFn r))) S ^ 2 :=
                sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            _ = 𝔼 x, f_z (fun r ↦ z (jFn r)) x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq _).symm
            _ ≤ 𝔼 _x : Fin k' → Bool, (1 : ℝ) := expect_le_expect fun x _ ↦ by
                have hb := abs_implicitJunta_le_one f jFn (embedCoord e x (fun r ↦ z (jFn r)))
                nlinarith only [(abs_le.mp hb).1, (abs_le.mp hb).2]
            _ = 1 := expect_const univ_nonempty 1
        rw [min_eq_right hsum_le1]
        have hinj_comp : Function.Injective (jFn ∘ e) := hinj.comp e.injective
        have himg_filt :
            (U_rem.powerset.filter fun S ↦ #S ≤ κ₂).image (fun S ↦ (S.image e).image jFn) =
              univ.filter fun T₀ : Finset ι ↦ T₀ ⊆ U \ B ∧ #T₀ ≤ κ₂ := by
          ext T₀
          simp only [mem_image, mem_filter, mem_powerset, mem_univ, true_and]
          constructor
          · rintro ⟨S, ⟨hSU, hSκ⟩, rfl⟩
            refine ⟨by rw [← hUrem_img]; exact image_subset_image (image_subset_image hSU), ?_⟩
            rwa [card_image_of_injective _ hinj, card_image_of_injective _ e.injective]
          · rintro ⟨hTUB, hTκ⟩
            rw [← hUrem_img, ← image_comp] at hTUB
            let S : Finset (Fin k') := univ.filter fun a ↦ (jFn ∘ e) a ∈ T₀
            have hS_sub : S ⊆ U_rem := fun a ha ↦ by
              obtain ⟨a', ha'U, heq⟩ := mem_image.mp (hTUB (mem_filter.mp ha).2)
              exact hinj_comp heq ▸ ha'U
            have hS_img : (S.image e).image jFn = T₀ := by
              rw [← image_comp]; ext i
              simp only [S, mem_image, mem_filter, mem_univ, true_and]
              exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha,
                fun hiT ↦ by obtain ⟨a, _, rfl⟩ := mem_image.mp (hTUB hiT); exact ⟨a, hiT, rfl⟩⟩
            have hS_card : #S ≤ κ₂ := by
              rwa [← hS_img, card_image_of_injective _ hinj,
                card_image_of_injective _ e.injective] at hTκ
            exact ⟨S, ⟨hS_sub, hS_card⟩, hS_img⟩
        rw [← himg_filt, sum_image (by
          intro S₁ _ S₂ _ heq
          dsimp only at heq
          rw [← image_comp, ← image_comp] at heq
          ext a; have hmem := Finset.ext_iff.mp heq ((jFn ∘ e) a)
          simp only [mem_image, hinj_comp.eq_iff, exists_eq_right] at hmem
          exact hmem)]
        exact sum_congr rfl fun S _ ↦ by rw [fourierCoeff_fz_eq_restrictOn f hinj B_idx z S]
      -- Concentration over `replicateFin t_z`:
      set pRound := evalWithCoord (algLowDegRound m B_idx κ₂ η_fc δ_fc) f jFn
      set pPi := Cslib.Probability.PMF.pi fun _ : Fin t_z ↦ pRound
      set cands := candSubsetsList B_idx k
      simp only [algPhaseTwoMass, hk0, hnot1, ↓reduceDIte]
      rw [evalWithCoord_map, evalWithCoord_replicateFin, PMF.toOuterMeasure_map_apply]
      change (pPi.toOuterMeasure _).toReal ≤ δ
      let AllFcGood : Set (Fin t_z → LowDegRoundSample m k' κ₂ m_in) :=
        {rounds | ∀ r : Fin t_z, ∀ S : Finset (Fin k'), #S ≤ κ₂ →
          |roundFourierTable (rounds r) S - fourierCoeff (f_z (rounds r).1) S| ≤ η_fc}
      have hFcBad : (pPi.toOuterMeasure AllFcGoodᶜ).toReal ≤ δ / 2 := by
        have hcompl : AllFcGoodᶜ =
            {rounds | ∃ r : Fin t_z, rounds r ∈
              {ω : LowDegRoundSample m k' κ₂ m_in |
                ¬∀ S : Finset (Fin k'), #S ≤ κ₂ →
                  |roundFourierTable ω S - fourierCoeff (f_z ω.1) S| ≤ η_fc}} := by
          ext rounds; simp only [AllFcGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
        rw [hcompl]
        have hmul := pi_exists_toOuterMeasure_le_mul pRound _ (by positivity) hround_sp.2.2 t_z
        refine hmul.trans ?_
        have hlow_R : ((lowDegList k' κ₂).length : ℝ) ≤ N_low_max := by exact_mod_cast hlow_le
        calc (t_z : ℝ) * (((lowDegList k' κ₂).length : ℝ) * δ_fc)
            ≤ (t_z : ℝ) * ((N_low_max : ℝ) * δ_fc) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow_R hδfc_pos.le)
                (by positivity)
          _ = δ / 2 := by
              have htz_ne : (t_z : ℝ) ≠ 0 := by dsimp [t_z]; positivity
              dsimp [δ_fc]; field_simp
      let AllZGood : Set (Fin t_z → LowDegRoundSample m k' κ₂ m_in) :=
        {rounds | ∀ idx : Fin cands.length,
          |(∑ r : Fin t_z, phaseTwoMassScore e κ₂ (fourierCoeff (f_z (rounds r).1))
              (cands.get idx)) / (t_z : ℝ) -
            𝔼 zFull : Fin m → Bool,
              phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) (cands.get idx)| ≤ ε / 2}
      have hZBad : (pPi.toOuterMeasure AllZGoodᶜ).toReal ≤ δ / 2 := by
        have hsingle (idx : Fin cands.length) :
            (pPi.toOuterMeasure
              {rounds | ε / 2 ≤
                |(∑ r : Fin t_z, phaseTwoMassScore e κ₂ (fourierCoeff (f_z (rounds r).1))
                    (cands.get idx)) / (t_z : ℝ) -
                  𝔼 zFull : Fin m → Bool,
                    phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) (cands.get idx)|}).toReal ≤
              (δ / 2) / (N_cand_max : ℝ) := by
          let sc (ω : LowDegRoundSample m k' κ₂ m_in) : ℝ :=
            phaseTwoMassScore e κ₂ (fourierCoeff (f_z ω.1)) (cands.get idx)
          have hsc_abs (ω : LowDegRoundSample m k' κ₂ m_in) : |sc ω| ≤ 1 := by
            have hnn : 0 ≤ sc ω := le_min zero_le_one (sum_nonneg fun _ _ ↦ sq_nonneg _)
            have hle1_sc : sc ω ≤ 1 := min_le_left 1 _
            exact abs_le.mpr ⟨by linarith, hle1_sc⟩
          have hmean_eq :
              (∑ ω : LowDegRoundSample m k' κ₂ m_in, (pRound ω).toReal * sc ω) =
                𝔼 zFull : Fin m → Bool,
                  phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) (cands.get idx) := by
            have h1 := Cslib.Probability.PMF.sum_map_mul pRound Prod.fst
              (fun zFull ↦ phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) (cands.get idx))
            rw [hround_sp.2.1, Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul] at h1
            exact h1.symm
          have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
            (m := t_z) pRound sc hsc_abs (by positivity : 0 ≤ ε / 2)
          rw [hmean_eq] at hhoeff
          have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
          rw [ENNReal.toReal_ofReal (by positivity)] at htoR
          exact htoR.trans (two_mul_exp_neg_le_of_fourierSampleCount
            (by positivity : 0 < ε / 2) (by positivity) (le_max_right 1 _))
        have hcov : AllZGoodᶜ ⊆ ⋃ idx ∈ (univ : Finset (Fin cands.length)),
            {rounds : Fin t_z → LowDegRoundSample m k' κ₂ m_in |
              ε / 2 ≤
                |(∑ r : Fin t_z, phaseTwoMassScore e κ₂ (fourierCoeff (f_z (rounds r).1))
                    (cands.get idx)) / (t_z : ℝ) -
                  𝔼 zFull : Fin m → Bool,
                    phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) (cands.get idx)|} := by
          intro rounds hbad
          simp only [AllZGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hbad
          obtain ⟨idx, hgt⟩ := hbad
          exact Set.mem_biUnion (mem_univ idx) hgt.le
        have hbu := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hcov).trans
          (MeasureTheory.measure_biUnion_finset_le univ _)
        have htoR := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hbu
        rw [ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at htoR
        have hcand_R : (cands.length : ℝ) ≤ N_cand_max := by
          exact_mod_cast length_candSubsetsList_le B_idx k
        calc (pPi.toOuterMeasure AllZGoodᶜ).toReal
            ≤ ∑ idx : Fin cands.length, (pPi.toOuterMeasure _).toReal := htoR
          _ ≤ ∑ _idx : Fin cands.length, ((δ / 2) / (N_cand_max : ℝ)) :=
              sum_le_sum fun idx _ ↦ hsingle idx
          _ = (cands.length : ℝ) * ((δ / 2) / (N_cand_max : ℝ)) := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (N_cand_max : ℝ) * ((δ / 2) / (N_cand_max : ℝ)) :=
              mul_le_mul_of_nonneg_right hcand_R (by positivity)
          _ = δ / 2 := mul_div_cancel₀ (δ / 2) (by positivity)
      have hsub_union :
          ((fun rounds : Fin t_z → LowDegRoundSample m k' κ₂ m_in ↦
              let mEst (U_idx : Finset (Fin m)) : ℝ :=
                (∑ t : Fin t_z, phaseTwoMassScore e κ₂ (roundFourierTable (rounds t)) U_idx) /
                  (t_z : ℝ)
              argmaxWithDefault mEst B_idx cands) ⁻¹'
            {um : Finset (Fin m) × ℝ |
              ¬(B_idx ⊆ um.1 ∧ #um.1 ≤ k ∧
                um.2 ≤ (∑ R ∈ (um.1.image jFn).powerset, fourierCoeff F R ^ 2) + ε ∧
                ∀ T : Finset ι, B_idx.image jFn ⊆ T → T ⊆ univ.image jFn → #T ≤ k →
                  (∑ R ∈ T.powerset, fourierCoeff F R ^ 2) -
                    (𝔼 z : ι → Bool,
                      ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ₂ ≤ #S,
                        fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) - ε ≤
                    um.2)}) ⊆
          AllFcGoodᶜ ∪ AllZGoodᶜ := by
        intro rounds hbad
        by_contra hboth
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hboth
        obtain ⟨hfc_g, hz_g⟩ := hboth
        apply hbad
        dsimp only
        let mEst (U_idx : Finset (Fin m)) : ℝ :=
          (∑ r : Fin t_z, phaseTwoMassScore e κ₂ (roundFourierTable (rounds r)) U_idx) / (t_z : ℝ)
        let mTrue (U_idx : Finset (Fin m)) : ℝ :=
          𝔼 zFull : Fin m → Bool, phaseTwoMassScore e κ₂ (fourierCoeff (f_z zFull)) U_idx
        have hacc_all (U_idx : Finset (Fin m)) (hBU : B_idx ⊆ U_idx) (hUk : #U_idx ≤ k) :
            |mEst U_idx - mTrue U_idx| ≤ ε := by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (mem_candSubsetsList.mpr ⟨hBU, hUk⟩)
          have h1 : |mEst U_idx -
              (∑ r : Fin t_z, phaseTwoMassScore e κ₂ (fourierCoeff (f_z (rounds r).1)) U_idx) /
                (t_z : ℝ)| ≤ ε / 2 := by
            dsimp [mEst]
            rw [← sub_div, abs_div, abs_of_pos (by dsimp [t_z]; positivity : (0 : ℝ) < t_z),
              div_le_iff₀ (by dsimp [t_z]; positivity), ← sum_sub_distrib]
            calc |∑ r : Fin t_z, _|
                ≤ ∑ r : Fin t_z, |phaseTwoMassScore e κ₂ (roundFourierTable (rounds r)) U_idx -
                    phaseTwoMassScore e κ₂ (fourierCoeff (f_z (rounds r).1)) U_idx| :=
                  abs_sum_le_sum_abs _ _
              _ ≤ ∑ _r : Fin t_z, (ε / 2) := sum_le_sum fun r _ ↦ hscore_lip _ _ (hfc_g r) U_idx hUk
              _ = (ε / 2) * (t_z : ℝ) := by
                  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          have h2 : |(∑ r : Fin t_z, phaseTwoMassScore e κ₂ (fourierCoeff (f_z (rounds r).1))
              U_idx) / (t_z : ℝ) - mTrue U_idx| ≤ ε / 2 := by
            dsimp only [mTrue]
            rw [← hidx]
            exact hz_g idx
          have htri := abs_add_le
            (mEst U_idx - (∑ r : Fin t_z, phaseTwoMassScore e κ₂
              (fourierCoeff (f_z (rounds r).1)) U_idx) / (t_z : ℝ))
            ((∑ r : Fin t_z, phaseTwoMassScore e κ₂
              (fourierCoeff (f_z (rounds r).1)) U_idx) / (t_z : ℝ) - mTrue U_idx)
          rw [sub_add_sub_cancel] at htri
          linarith
        obtain ⟨hbest_val, hbest_mem, hbest_max⟩ := argmaxWithDefault_spec mEst B_idx cands
        set U_out := (argmaxWithDefault mEst B_idx cands).1
        have hU_props : B_idx ⊆ U_out ∧ #U_out ≤ k := by
          rcases hbest_mem with hU_eq | hmem
          · rw [hU_eq]; exact ⟨Subset.rfl, hBk⟩
          · exact mem_candSubsetsList.mp hmem
        -- (1) Upper bound via Parseval decomposition (`main-no-comments.tex:1539`):
        have hub_out :
            mEst U_out ≤ (∑ R ∈ (U_out.image jFn).powerset, fourierCoeff F R ^ 2) + ε := by
          have herr := (abs_le.mp (hacc_all U_out hU_props.1 hU_props.2)).2
          dsimp only [mTrue] at herr
          rw [htrue_mass_eq U_out] at herr
          have hm_le :
              (𝔼 z : ι → Bool,
                ∑ S with S ⊆ U_out.image jFn \ B_idx.image jFn ∧ #S ≤ κ₂,
                  fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
                ∑ R ∈ (U_out.image jFn).powerset, fourierCoeff F R ^ 2 := by
            rw [subsetFourierMass_eq_expect_restrictOn F (image_subset_image hU_props.1)]
            exact expect_le_expect fun z _ ↦ sum_le_sum_of_subset_of_nonneg
              (fun S hS ↦ mem_filter.mpr ⟨(mem_filter.mp hS).1, (mem_filter.mp hS).2.1⟩)
              (fun _ _ _ ↦ sq_nonneg _)
          linarith
        refine ⟨hU_props.1, hU_props.2, hbest_val.trans_le hub_out, fun T hBT hTS hTk ↦ ?_⟩
        -- (2) Lower bound for `T`:
        let T_idx : Finset (Fin m) := univ.filter fun r ↦ jFn r ∈ T
        have hT_img : T_idx.image jFn = T := by
          ext i; simp only [T_idx, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
            fun hiT ↦ by obtain ⟨r, _, rfl⟩ := mem_image.mp (hTS hiT); exact ⟨r, hiT, rfl⟩⟩
        have hBT_idx : B_idx ⊆ T_idx := fun r hr ↦
          mem_filter.mpr ⟨mem_univ r, hBT (mem_image_of_mem jFn hr)⟩
        have hTk_idx : #T_idx ≤ k := by rwa [← hT_img, card_image_of_injective T_idx hinj] at hTk
        have hmax_T : mEst T_idx ≤ (argmaxWithDefault mEst B_idx cands).2 :=
          hbest_max T_idx (mem_candSubsetsList.mpr ⟨hBT_idx, hTk_idx⟩)
        have herr_T := (abs_le.mp (hacc_all T_idx hBT_idx hTk_idx)).1
        dsimp only [mTrue] at herr_T
        rw [htrue_mass_eq T_idx, hT_img] at herr_T
        have hm_ge :
            (∑ R ∈ T.powerset, fourierCoeff F R ^ 2) -
              (𝔼 z : ι → Bool,
                ∑ S with S ⊆ T \ B_idx.image jFn ∧ κ₂ ≤ #S,
                  fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
            𝔼 z : ι → Bool,
              ∑ S with S ⊆ T \ B_idx.image jFn ∧ #S ≤ κ₂,
                fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2 := by
          rw [subsetFourierMass_eq_expect_restrictOn F hBT, ← expect_sub_distrib]
          refine expect_le_expect fun z _ ↦ ?_
          have hsp := sum_filter_add_sum_filter_not
            (univ.filter fun S : Finset ι ↦ S ⊆ T \ B_idx.image jFn) (fun S ↦ #S < κ₂)
            (fun S ↦ fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2)
          have hf1 : (univ.filter fun S : Finset ι ↦ S ⊆ T \ B_idx.image jFn).filter
              (fun S ↦ #S < κ₂) ⊆
              univ.filter (fun S : Finset ι ↦ S ⊆ T \ B_idx.image jFn ∧ #S ≤ κ₂) :=
            fun S hS ↦ by
              obtain ⟨h1, hlt⟩ := mem_filter.mp hS
              exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h1).2, hlt.le⟩
          have hf2 : (univ.filter fun S : Finset ι ↦ S ⊆ T \ B_idx.image jFn).filter
              (fun S ↦ ¬(#S < κ₂)) =
              univ.filter (fun S : Finset ι ↦ S ⊆ T \ B_idx.image jFn ∧ κ₂ ≤ #S) := by
            ext S; simp [not_lt]
          rw [hf2] at hsp
          have hle_κ :
              (∑ S ∈ (univ.filter fun S : Finset ι ↦ S ⊆ T \ B_idx.image jFn).filter
                (fun S ↦ #S < κ₂), fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2) ≤
              ∑ S with S ⊆ T \ B_idx.image jFn ∧ #S ≤ κ₂,
                fourierCoeff (restrictOn (B_idx.image jFn) z F) S ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hf1 fun _ _ _ ↦ sq_nonneg _
          linarith
        linarith
      have hunion := (MeasureTheory.measure_mono (μ := pPi.toOuterMeasure) hsub_union).trans
        (MeasureTheory.measure_union_le AllFcGoodᶜ AllZGoodᶜ)
      have htoR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hunion
      rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at htoR
      linarith

end MaxSubsetFourierMass

end Papers.arxiv_2106_00287
