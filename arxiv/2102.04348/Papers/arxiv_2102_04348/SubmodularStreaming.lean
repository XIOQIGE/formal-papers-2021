module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348,
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SubmodularSampling
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2102_04348.SubmodularAlg

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semi-Streaming Submodular Approximation Theorems (`\ref{submodular_lem2}`, `\ref{submodular_th1}`)

Formalizes the probabilistic analysis and semi-streaming approximation guarantees of Algorithm
`\ref{submodular_alg}` (`submodular_extension.tex`) for non-monotone and monotone nonnegative
submodular matroid intersection:

## Main declarations

- **BFNS union-shift (`\ref{buchbinder14}`)**:
  `Papers.arxiv_2102_04348.submodular_expect_union_accepted_ge`, embedding any finite
  `I ∪ L.toFinset` into a subtype domain to invoke
  `TauCeti.IsSubmodular.one_sub_mul_le_pmf_expect_union`.
- **Expected marginal vs. accepted-gain lemma (`\ref{submodular_lem2}`)**: deterministic
  `q = 1` bound `Papers.arxiv_2102_04348.submodular_lem2_det` and unified expectation bound
  `Papers.arxiv_2102_04348.submodular_lem2` for `q ∈ {1 / (2 * α_thr + 1), 1}`.
- **Main approximation & semi-streaming theorems (`\ref{submodular_th1}`)**:
  - Non-monotone (`q = 1 / (2 * α_thr + 1)`):
    `Papers.arxiv_2102_04348.submodular_th1_nonmonotone`,
    `Papers.arxiv_2102_04348.submodular_th1_nonmonotone_opt` (`4 + 2√3`),
    `Papers.arxiv_2102_04348.submodular_th1_nonmonotone_eps` (`4 + 2√3 + ε'`), and
    `Papers.arxiv_2102_04348.submodular_th1_nonmonotone_rank`.
  - Monotone (`q = 1` deterministic and in expectation):
    `Papers.arxiv_2102_04348.submodular_th1_monotone_det`,
    `Papers.arxiv_2102_04348.submodular_th1_monotone`,
    `Papers.arxiv_2102_04348.submodular_th1_monotone_opt` (`3 + 2√2`),
    `Papers.arxiv_2102_04348.submodular_th1_monotone_eps` (`3 + 2√2 + ε'`), and
    `Papers.arxiv_2102_04348.submodular_th1_monotone_det_rank`.
  - Deletion-free `y = ⊤` bounds (`submodular_extension.tex:184–186`, Remark) and non-vacuity
    witness: `Papers.arxiv_2102_04348.submodular_th1_no_deletion`,
    `Papers.arxiv_2102_04348.exists_submodular_th1_nontrivial_witness`.

## Source correspondence

- `submodular_extension.tex`: Lemma `\ref{buchbinder14}`
  (lines 20–24), Lemma `\ref{submodular_lem2}` (lines 80–99), Theorem `\ref{submodular_th1}`
  (lines 142–167), and Remark (lines 184–186).

## Formalization notes

- **Notes 3 & 4 (`submodular_extension.tex:103–119`)**: Although Lemmas `\ref{submodular_lem3}`
  and `\ref{submodular_lem4}` require repairing `f ∅` and `(1 + (α/(α-1)) δ²) ≤ (1 + α δ)` /
  `1 + log_α(y₀/(α-1))`, the main approximation ratios `(4α² - 1)/(2α - 2) + O(δ)` (non-monotone)
  and `(2α + α/(α - 1)) + O(δ)` (monotone) in Theorem `\ref{submodular_th1}` hold even without
  assuming `f ∅ = 0` (`0 ≤ f ∅`), because the `(C - 1) * f ∅ ≥ 0` offset in
  `Papers.arxiv_2102_04348.submodular_lem5` (`f ∅ + g(S_f) ≤ f T`) compensates for
  `(1 - 1/α) * f ∅`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators ENNReal
open Set Matroid

/-! ### 1. BFNS Union-Shift Bound (`\ref{buchbinder14}`) -/

section BFNSUnionShift

variable {α : Type*}

private lemma sum_toReal_pmf_map_mul {Ω E : Type*} [Fintype Ω] [Fintype E]
    (p : PMF Ω) (φ : Ω → E) (G : E → ℝ) :
    ∑ S : E, ((p.map φ) S).toReal * G S = ∑ ω : Ω, (p ω).toReal * G (φ ω) := by
  classical
  have hmap : ∀ S : E, ((p.map φ) S).toReal =
      ∑ ω : Ω, if S = φ ω then (p ω).toReal else 0 := fun S ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> simp [p.apply_ne_top ω]]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  calc
    ∑ S : E, (if S = φ ω then (p ω).toReal else 0) * G S
      = ∑ S : E, if S = φ ω then (p ω).toReal * G S else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    _ = (p ω).toReal * G (φ ω) := by simp

private lemma submodularState_accepted_subset_toFinset [DecidableEq α] (M₁ M₂ : Matroid α)
    (f : Finset α → ℝ) (α_thr : ℝ) (y : WithTop ℝ) (L : List α) (ω : Fin L.length → Bool) :
    (submodularState M₁ M₂ f α_thr y L ω).accepted ⊆ L.toFinset := by
  rw [submodularState_def]
  have h := runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω L.length
  rwa [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω L.length le_rfl, List.take_length] at h

/-- **Marginal-bounded union-shift inequality on accepted elements**: for nonnegative submodular
`f : Finset α → ℝ`, `0 ≤ α_thr`, `0 ≤ q ≤ 1`, nodup stream `L`, and finite target `I : Finset α`,
`(1 - q) * f I ≤ E[f (I ∪ (submodularState ... ω).accepted)]` under `submodularCoinPMF L hq0 hq1`.
-/
theorem submodular_expect_union_accepted_ge [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (hf_nn : ∀ S : Finset α, 0 ≤ f S)
    {α_thr : ℝ} (hα0 : 0 ≤ α_thr) (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (I : Finset α) :
    (1 - q) * f I ≤
      ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L hq0 hq1 ω).toReal *
          f (I ∪ (submodularState M₁ M₂ f α_thr y L ω).accepted) := by
  let U : Finset α := I ∪ L.toFinset
  let fU : Finset ↥U → ℝ := fun S ↦ f (S.image Subtype.val)
  have hfU : TauCeti.IsSubmodular fU := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    change f ((A ∪ B).image Subtype.val) + f ((A ∩ B).image Subtype.val) ≤
      f (A.image Subtype.val) + f (B.image Subtype.val)
    rw [Finset.image_union, Finset.image_inter A B Subtype.val_injective]
    exact hf.apply (A.image Subtype.val) (B.image Subtype.val)
  have hfU_nn : ∀ S : Finset ↥U, 0 ≤ fU S := fun S ↦ hf_nn (S.image Subtype.val)
  let A : Finset ↥U := I.subtype (· ∈ U)
  let pCoin := submodularCoinPMF L hq0 hq1
  let φ : (Fin L.length → Bool) → Finset ↥U :=
    fun ω ↦ (submodularState M₁ M₂ f α_thr y L ω).accepted.subtype (· ∈ U)
  let P : PMF (Finset ↥U) := pCoin.map φ
  have hmarg : ∀ u : ↥U, P.setMarginal u ≤ q := fun u ↦ by
    rw [PMF.setMarginal_apply]
    have hsum_eq : ∑ S : Finset ↥U, (if u ∈ S then (P S).toReal else 0) =
        ∑ ω : Fin L.length → Bool, if u ∈ φ ω then (pCoin ω).toReal else 0 := by
      simpa only [P, mul_ite, mul_one, mul_zero] using
        sum_toReal_pmf_map_mul pCoin φ (fun S ↦ if u ∈ S then (1 : ℝ) else 0)
    rw [hsum_eq]
    by_cases huL : u.1 ∈ L
    · obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem.mp huL
      let kIdx : Fin L.length := ⟨k, hk_eq.1⟩
      have hk_val : L[kIdx.1] = u.1 := hk_eq.2
      have hle_coin : ∑ ω : Fin L.length → Bool, (if u ∈ φ ω then (pCoin ω).toReal else 0) ≤
          ∑ ω : Fin L.length → Bool, if ω kIdx = true then (pCoin ω).toReal else 0 := by
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases huφ : u ∈ φ ω
        · have hu_acc : L[kIdx.1] ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted := by
            rw [hk_val]; exact (Finset.mem_subtype.mp huφ)
          have hkt := mem_submodularState_accepted_imp_coin_true M₁ M₂ f hα0 y hNodup ω hu_acc
          simp only [huφ, ↓reduceIte, hkt]; exact le_rfl
        · simp only [huφ, ↓reduceIte]
          split_ifs
          · exact toReal_submodularCoinPMF_nonneg L hq0 hq1 ω
          · exact le_rfl
      have hprob_k : ∑ ω : Fin L.length → Bool,
          (if ω kIdx = true then (pCoin ω).toReal else 0) = q := by
        rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes kIdx]
        simp only [pCoin, ProbabilityTheory.extendProfile_self, Bool.false_eq_true, ↓reduceIte,
          Finset.sum_const_zero, add_zero, Fintype.sum_bool,
          toReal_submodularCoinPMF_extendProfile, coinDist_true, ← Finset.mul_sum,
          ProbabilityTheory.sum_otherTypeDist
            (fun _ ↦ (coinPMF hq0 hq1).isProbDist_toProbDist) kIdx, mul_one]
      exact hle_coin.trans_eq hprob_k
    · have hzero : ∑ ω : Fin L.length → Bool, (if u ∈ φ ω then (pCoin ω).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ ↦ by
          have hu_not : u ∉ φ ω := fun hmem ↦ huL <| List.mem_toFinset.mp <|
            submodularState_accepted_subset_toFinset M₁ M₂ f α_thr y L ω
              (Finset.mem_subtype.mp hmem)
          simp only [hu_not, ↓reduceIte]
      rw [hzero]; exact hq0
  have hbfns := hfU.one_sub_mul_le_pmf_expect_union hfU_nn A P hq0 hmarg
  have hA_eq : A.image Subtype.val = I := by
    ext x
    simp only [A, Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨Finset.mem_union_left _ hx, hx⟩⟩
  have hfA : fU A = f I := by dsimp only [fU]; rw [hA_eq]
  have hφ_eq : ∀ ω, (A ∪ φ ω).image Subtype.val =
      I ∪ (submodularState M₁ M₂ f α_thr y L ω).accepted := fun ω ↦ by
    ext x
    simp only [Finset.mem_image, Finset.mem_union, A, φ, Finset.mem_subtype, Subtype.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨hx, hI | hacc⟩
      · exact Or.inl hI
      · exact Or.inr hacc
    · rintro (hI | hacc)
      · exact ⟨Finset.mem_union_left _ hI, Or.inl hI⟩
      · exact ⟨Finset.mem_union_right _
          (submodularState_accepted_subset_toFinset M₁ M₂ f α_thr y L ω hacc), Or.inr hacc⟩
  rw [hfA, sum_toReal_pmf_map_mul pCoin φ (fun S ↦ fU (A ∪ S))] at hbfns
  refine hbfns.trans_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)
  dsimp only [fU]; rw [hφ_eq ω]

end BFNSUnionShift

/-! ### 2. Expected Marginal vs. Accepted Gain (`\ref{submodular_lem2}`) -/

section SubmodularLem2

variable {α : Type*}

private lemma getElem_notMem_take {L : List α} (hNodup : L.Nodup) {k : ℕ} (hk : k < L.length) :
    L[k] ∉ L.take k := by
  intro hmem
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmem
  have hj_min : j < min k L.length := by simpa [List.length_take] using hj_lt
  have hjL : j < L.length := lt_of_lt_of_le hj_min (min_le_right _ _)
  have hj_get : L[j] = L[k] := by simpa [List.getElem_take] using hj_eq
  have hjk : j = k := (hNodup.getElem_inj_iff).mp hj_get
  omega

private lemma notMem_closure_empty_of_indep {M : Matroid α} {e : α}
    (he : M.Indep ({e} : Set α)) :
    e ∉ M.closure ∅ :=
  (M.empty_indep.notMem_closure_iff_of_notMem (Set.notMem_empty e)
    (he.subset_ground (Set.mem_singleton e))).mpr (by simpa using he)

private lemma submodularState_step_outcome [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) {α_thr : ℝ} (hα : 1 ≤ α_thr)
    (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup) (k : Fin L.length)
    (hnl₁ : L[k.1] ∉ M₁.closure ∅) (hnl₂ : L[k.1] ∉ M₂.closure ∅) (ω : Fin L.length → Bool) :
    let st_k := (runSubmodularPrefix M₁ M₂ f α_thr y L ω k.1).1
    let st := submodularState M₁ M₂ f α_thr y L ω
    let w_e := submodularWeight M₁ M₂ f α_thr y L ω L[k.1]
    let thr₀ := realThreshold M₁ st_k.mem (st_k.wMat 0) L[k.1]
    let thr₁ := realThreshold M₂ st_k.mem (st_k.wMat 1) L[k.1]
    w_e = f (insert L[k.1] st_k.mem) - f st_k.mem ∧
      st_k.mem ⊆ st.accepted ∧
      (L[k.1] ∈ st.accepted ↔ ω k = true ∧ α_thr * (thr₀ + thr₁) < w_e) ∧
      (L[k.1] ∈ st.accepted →
        f (insert L[k.1] st.accepted) - f st.accepted = 0 ∧
        st.wMat 0 L[k.1] + st.wMat 1 L[k.1] = 2 * w_e - (thr₀ + thr₁)) ∧
      (L[k.1] ∉ st.accepted →
        f (insert L[k.1] st.accepted) - f st.accepted ≤ w_e ∧
        st.wMat 0 L[k.1] + st.wMat 1 L[k.1] = thr₀ + thr₁) := by
  intro st_k st w_e thr₀ thr₁
  have hα0 : 0 ≤ α_thr := zero_le_one.trans hα
  have hw_eq : w_e = f (insert L[k.1] st_k.mem) - f st_k.mem :=
    submodularWeight_getElem M₁ M₂ f α_thr y hNodup ω k.2
  have hmem_sub : st_k.mem ⊆ st.accepted :=
    (runSubmodularPrefix_mem_subset_accepted M₁ M₂ f α_thr y L ω k.1).trans <| by
      dsimp only [st]
      rw [submodularState_def]
      exact runSubmodularPrefix_accepted_mono M₁ M₂ f α_thr y L ω k.2.le
  have he_not_acc_k : L[k.1] ∉ st_k.accepted := fun h ↦ by
    have hs := runSubmodularPrefix_accepted_subset_seen M₁ M₂ f α_thr y L ω k.1 h
    rw [runSubmodularPrefix_seen M₁ M₂ f α_thr y L ω k.1 k.2.le, List.mem_toFinset] at hs
    exact getElem_notMem_take hNodup k.2 hs
  have hfut := runSubmodularPrefix_step_future_stable M₁ M₂ f α_thr y hNodup ω
    (Nat.succ_le_of_lt k.2) le_rfl
  set w_eff : α → ℝ := fun _ ↦ if ω k then w_e else 0
  have hnl : ∀ i : Fin 2, L[k.1] ∉ (twoMatroids M₁ M₂ i).closure ∅ := fun i ↦ by
    fin_cases i
    · exact hnl₁
    · exact hnl₂
  have hthr_sum :
      ∑ i : Fin 2, realThreshold (twoMatroids M₁ M₂ i) st_k.mem (st_k.wMat i) L[k.1] =
        thr₀ + thr₁ := by
    rw [Fin.sum_univ_two, twoMatroids_zero, twoMatroids_one]
  have hacc_step_iff : LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_k L[k.1] ↔
      ω k = true ∧ α_thr * (thr₀ + thr₁) < w_e := by
    rw [localRatioAccepts_iff, hthr_sum]
    constructor
    · rintro ⟨_, hlt⟩
      have hbk : ω k = true := by
        by_contra hfalse
        have hbf : ω k = false := Bool.eq_false_iff.mpr hfalse
        have hsum_nn : 0 ≤ α_thr * (thr₀ + thr₁) :=
          mul_nonneg hα0 (add_nonneg (realThreshold_nonneg _ _ _ _) (realThreshold_nonneg _ _ _ _))
        dsimp only [w_eff] at hlt
        rw [hbf] at hlt
        simp only [Bool.false_eq_true, ↓reduceIte] at hlt
        linarith
      refine ⟨hbk, ?_⟩
      dsimp only [w_eff] at hlt
      simpa only [hbk, ↓reduceIte] using hlt
    · rintro ⟨hbk, hlt⟩
      refine ⟨hnl, ?_⟩
      dsimp only [w_eff]
      simpa only [hbk, ↓reduceIte] using hlt
  have hacc_st_iff : L[k.1] ∈ st.accepted ↔
      LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_k L[k.1] := by
    dsimp only [st]
    rw [submodularState_def, hfut.1, runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ k.2,
      submodularStep_def, ← hw_eq]
    change L[k.1] ∈ (localRatioStep (twoMatroids M₁ M₂) w_eff α_thr y st_k L[k.1]).accepted ↔
      LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_k L[k.1]
    by_cases hacc : LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_k L[k.1]
    · refine iff_of_true ?_ hacc
      rw [localRatioStep_accepted_of_accept hacc]
      exact Finset.mem_insert_self _ _
    · refine iff_of_false ?_ hacc
      rw [localRatioStep_accepted_of_not_accept hacc]
      exact he_not_acc_k
  have hwMat_step : ∀ i : Fin 2,
      st.wMat i L[k.1] =
        (localRatioStep (twoMatroids M₁ M₂) w_eff α_thr y st_k L[k.1]).wMat i L[k.1] := fun i ↦ by
    dsimp only [st]
    rw [submodularState_def, hfut.2.1 i, runSubmodularPrefix_succ_of_lt _ _ _ _ _ _ _ k.2,
      submodularStep_def, ← hw_eq]
  refine ⟨hw_eq, hmem_sub, hacc_st_iff.trans hacc_step_iff, fun h_in ↦ ?_, fun h_out ↦ ?_⟩
  · have hacc := hacc_st_iff.mp h_in
    have hbk := (hacc_step_iff.mp hacc).1
    refine ⟨by rw [Finset.insert_eq_of_mem h_in, sub_self], ?_⟩
    rw [hwMat_step 0, hwMat_step 1,
      localRatioStep_wMat_self_of_accept hacc 0, localRatioStep_wMat_self_of_accept hacc 1,
      hthr_sum]
    have hw_eff_eq : w_eff L[k.1] = w_e := by dsimp only [w_eff]; simp [hbk]
    rw [hw_eff_eq, twoMatroids_zero, twoMatroids_one]
    dsimp only [thr₀, thr₁]
    ring
  · have hnot : ¬ LocalRatioAccepts (twoMatroids M₁ M₂) w_eff α_thr st_k L[k.1] :=
      mt hacc_st_iff.mpr h_out
    have hmarg : f (insert L[k.1] st.accepted) - f st.accepted ≤ w_e := by
      rw [hw_eq]
      exact isSubmodular_marginal_le_of_subset hf hmem_sub h_out
    refine ⟨hmarg, ?_⟩
    rw [hwMat_step 0, hwMat_step 1,
      localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hnot (hnl 0),
      localRatioStep_wMat_self_of_not_accept_of_notMem_closure_empty hnot (hnl 1),
      twoMatroids_zero, twoMatroids_one]

/-- **Deterministic `q = 1` expected marginal gain bound**: when `ω ≡ true` and `1 ≤ α_thr`, for
every common-independent `I ⊆ L`,
`f (I ∪ st.accepted) - f st.accepted ≤ 2 * α_thr * ∑ x ∈ st.accepted, st.gain x`. -/
theorem submodular_lem2_det [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    let st := submodularState M₁ M₂ f α_thr y L (fun _ ↦ true)
    f (I ∪ st.accepted) - f st.accepted ≤ 2 * α_thr * ∑ x ∈ st.accepted, st.gain x := by
  intro st
  let ω : Fin L.length → Bool := fun _ ↦ true
  have hpoint : ∀ e ∈ I,
      f (insert e st.accepted) - f st.accepted ≤ α_thr * (st.wMat 0 e + st.wMat 1 e) := by
    intro e heI
    obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem.mp (hIL e heI)
    let kIdx : Fin L.length := ⟨k, hk_eq.1⟩
    have he1 : M₁.Indep ({e} : Set α) := hI₁.subset (Set.singleton_subset_iff.mpr heI)
    have he2 : M₂.Indep ({e} : Set α) := hI₂.subset (Set.singleton_subset_iff.mpr heI)
    have hnl₁ : L[kIdx.1] ∉ M₁.closure ∅ := hk_eq.2 ▸ notMem_closure_empty_of_indep he1
    have hnl₂ : L[kIdx.1] ∉ M₂.closure ∅ := hk_eq.2 ▸ notMem_closure_empty_of_indep he2
    obtain ⟨_, _, hacc_iff, h_in, h_out⟩ :=
      submodularState_step_outcome M₁ M₂ hf hα y hNodup kIdx hnl₁ hnl₂ ω
    rw [hk_eq.2] at hacc_iff h_in h_out
    set st_k := (runSubmodularPrefix M₁ M₂ f α_thr y L ω kIdx.1).1
    set thr₀ := realThreshold M₁ st_k.mem (st_k.wMat 0) e
    set thr₁ := realThreshold M₂ st_k.mem (st_k.wMat 1) e
    have hthr₀_nn : 0 ≤ thr₀ := realThreshold_nonneg _ _ _ _
    have hthr₁_nn : 0 ≤ thr₁ := realThreshold_nonneg _ _ _ _
    by_cases he_acc : e ∈ st.accepted
    · obtain ⟨hmarg0, hwsum⟩ := h_in he_acc
      have hlt : α_thr * (thr₀ + thr₁) < submodularWeight M₁ M₂ f α_thr y L ω e := by
        simpa only [st_k, thr₀, thr₁, hk_eq.2] using (hacc_iff.mp he_acc).2
      have h1 : thr₀ + thr₁ ≤ α_thr * (thr₀ + thr₁) :=
        le_mul_of_one_le_left (add_nonneg hthr₀_nn hthr₁_nn) hα
      have hw_nn : 0 ≤ st.wMat 0 e + st.wMat 1 e := by
        rw [hwsum]; simp only [thr₀, thr₁] at hlt ⊢; linarith
      rw [hmarg0]
      exact mul_nonneg (zero_le_one.trans hα) hw_nn
    · obtain ⟨hmarg, hwsum⟩ := h_out he_acc
      have hnot : ¬ α_thr * (thr₀ + thr₁) < submodularWeight M₁ M₂ f α_thr y L ω e := fun hlt ↦
        he_acc (hacc_iff.mpr ⟨rfl, by simpa only [st_k, thr₀, thr₁, hk_eq.2] using hlt⟩)
      have hle : submodularWeight M₁ M₂ f α_thr y L ω e ≤ α_thr * (thr₀ + thr₁) := not_lt.mp hnot
      rw [hwsum]
      exact hmarg.trans (by simpa only [thr₀, thr₁, hk_eq.2] using hle)
  have hsum_I : f (I ∪ st.accepted) - f st.accepted ≤
      α_thr * (∑ e ∈ I, st.wMat 0 e + ∑ e ∈ I, st.wMat 1 e) := calc
    f (I ∪ st.accepted) - f st.accepted
      ≤ ∑ e ∈ I, (f (insert e st.accepted) - f st.accepted) := isSubmodular_union_sub_le_sum hf I _
    _ ≤ ∑ e ∈ I, α_thr * (st.wMat 0 e + st.wMat 1 e) := Finset.sum_le_sum hpoint
    _ = α_thr * ∑ e ∈ I, (st.wMat 0 e + st.wMat 1 e) := (Finset.mul_sum _ _ _).symm
    _ = α_thr * (∑ e ∈ I, st.wMat 0 e + ∑ e ∈ I, st.wMat 1 e) := by rw [Finset.sum_add_distrib]
  have hlem1_0 := submodular_lem1 M₁ M₂ f hα y hNodup hLE ω 0
  have hlem1_1 := submodular_lem1 M₁ M₂ f hα y hNodup hLE ω 1
  dsimp only at hlem1_0 hlem1_1
  have h0 : ∑ e ∈ I, st.wMat 0 e ≤ ∑ x ∈ st.accepted, st.gain x := by
    rw [← hlem1_0.2.2.1]; exact hlem1_0.2.2.2 I hIL hI₁
  have h1 : ∑ e ∈ I, st.wMat 1 e ≤ ∑ x ∈ st.accepted, st.gain x := by
    rw [← hlem1_1.2.2.1]; exact hlem1_1.2.2.2 I hIL hI₂
  have hcomb := hsum_I.trans (mul_le_mul_of_nonneg_left (add_le_add h0 h1) (zero_le_one.trans hα))
  linarith

private lemma submodular_lem2_rand_element_expect [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) {α_thr : ℝ} (hα : 1 ≤ α_thr)
    (y : WithTop ℝ) {L : List α} (hNodup : L.Nodup) (k : Fin L.length)
    (hnl₁ : L[k.1] ∉ M₁.closure ∅) (hnl₂ : L[k.1] ∉ M₂.closure ∅) :
    let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L hq0 hq1 ω).toReal *
          (f (insert L[k.1] (submodularState M₁ M₂ f α_thr y L ω).accepted) -
            f (submodularState M₁ M₂ f α_thr y L ω).accepted) ≤
      α_thr *
        ∑ ω : Fin L.length → Bool,
          (submodularCoinPMF L hq0 hq1 ω).toReal *
            ((submodularState M₁ M₂ f α_thr y L ω).wMat 0 L[k.1] +
              (submodularState M₁ M₂ f α_thr y L ω).wMat 1 L[k.1]) := by
  intro q hq0 hq1
  have hq2 : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [div_le_div_iff₀ (by linarith) zero_lt_two]
    linarith
  have h2αq : 1 - q = α_thr * (2 * q) := by
    dsimp only [q]
    have hden : 2 * α_thr + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes k,
    ProbabilityTheory.sum_typeProfile_eq_sum_otherTypes k,
    Fintype.sum_bool, Fintype.sum_bool]
  simp_rw [toReal_submodularCoinPMF_extendProfile, coinDist_true, coinDist_false,
    ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω₀ _ ↦ ?_
  set ωT : Fin L.length → Bool := ProbabilityTheory.extendProfile k true ω₀
  set ωF : Fin L.length → Bool := ProbabilityTheory.extendProfile k false ω₀
  set d := ProbabilityTheory.otherTypeDist (fun _ ↦ (coinPMF hq0 hq1).toProbDist) k ω₀
  have hd_nn : 0 ≤ d := otherTypeDist_coinPMF_nonneg L hq0 hq1 k ω₀
  have hcongr : runSubmodularPrefix M₁ M₂ f α_thr y L ωF k.1 =
      runSubmodularPrefix M₁ M₂ f α_thr y L ωT k.1 :=
    runSubmodularPrefix_congr M₁ M₂ f α_thr y L fun j hj ↦ by
      have hne : j ≠ k := fun h ↦ (h ▸ hj).false
      simp [ωT, ωF, hne]
  obtain ⟨hwT, _, haccT_iff, hT_in, hT_out⟩ :=
    submodularState_step_outcome M₁ M₂ hf hα y hNodup k hnl₁ hnl₂ ωT
  obtain ⟨hwF, _, haccF_iff, _, hF_out⟩ :=
    submodularState_step_outcome M₁ M₂ hf hα y hNodup k hnl₁ hnl₂ ωF
  set st_k := (runSubmodularPrefix M₁ M₂ f α_thr y L ωT k.1).1
  set w_e := f (insert L[k.1] st_k.mem) - f st_k.mem
  set thr₀ := realThreshold M₁ st_k.mem (st_k.wMat 0) L[k.1]
  set thr₁ := realThreshold M₂ st_k.mem (st_k.wMat 1) L[k.1]
  have hthr_nn : 0 ≤ thr₀ + thr₁ :=
    add_nonneg (realThreshold_nonneg _ _ _ _) (realThreshold_nonneg _ _ _ _)
  have hwF_eq : submodularWeight M₁ M₂ f α_thr y L ωF L[k.1] = w_e := by
    rw [hwF, hcongr]
  have hthrF₀ : realThreshold M₁ (runSubmodularPrefix M₁ M₂ f α_thr y L ωF k.1).1.mem
      ((runSubmodularPrefix M₁ M₂ f α_thr y L ωF k.1).1.wMat 0) L[k.1] = thr₀ := by
    rw [hcongr]
  have hthrF₁ : realThreshold M₂ (runSubmodularPrefix M₁ M₂ f α_thr y L ωF k.1).1.mem
      ((runSubmodularPrefix M₁ M₂ f α_thr y L ωF k.1).1.wMat 1) L[k.1] = thr₁ := by
    rw [hcongr]
  have hF_not_acc : L[k.1] ∉ (submodularState M₁ M₂ f α_thr y L ωF).accepted := by
    rw [haccF_iff]
    intro ⟨hbad, _⟩
    have : ωF k = false := ProbabilityTheory.extendProfile_self k false ω₀
    exact Bool.false_ne_true (this.symm.trans hbad)
  obtain ⟨hF_marg, hF_w⟩ := hF_out hF_not_acc
  rw [hwF_eq] at hF_marg
  rw [hthrF₀, hthrF₁] at hF_w
  have hωT_k : ωT k = true := ProbabilityTheory.extendProfile_self k true ω₀
  have hinner : q * (f (insert L[k.1] (submodularState M₁ M₂ f α_thr y L ωT).accepted) -
        f (submodularState M₁ M₂ f α_thr y L ωT).accepted) +
      (1 - q) * (f (insert L[k.1] (submodularState M₁ M₂ f α_thr y L ωF).accepted) -
        f (submodularState M₁ M₂ f α_thr y L ωF).accepted) ≤
      α_thr * (q * ((submodularState M₁ M₂ f α_thr y L ωT).wMat 0 L[k.1] +
          (submodularState M₁ M₂ f α_thr y L ωT).wMat 1 L[k.1]) +
        (1 - q) * ((submodularState M₁ M₂ f α_thr y L ωF).wMat 0 L[k.1] +
          (submodularState M₁ M₂ f α_thr y L ωF).wMat 1 L[k.1])) := by
    by_cases hgood : α_thr * (thr₀ + thr₁) < w_e
    · have hT_acc : L[k.1] ∈ (submodularState M₁ M₂ f α_thr y L ωT).accepted :=
        haccT_iff.mpr ⟨hωT_k, by rwa [hwT]⟩
      obtain ⟨hT_marg, hT_w⟩ := hT_in hT_acc
      rw [hT_marg, hT_w, hwT, hF_w, mul_zero, zero_add]
      have hF_le : (1 - q) * (f (insert L[k.1] (submodularState M₁ M₂ f α_thr y L ωF).accepted) -
          f (submodularState M₁ M₂ f α_thr y L ωF).accepted) ≤ (1 - q) * w_e :=
        mul_le_mul_of_nonneg_left hF_marg (sub_nonneg.mpr hq1)
      have hterm : 0 ≤ (1 - 2 * q) * (thr₀ + thr₁) := mul_nonneg (by linarith) hthr_nn
      have hlin : (1 - q) * w_e = α_thr * (2 * q * w_e) := by rw [h2αq]; ring
      have hrhs : α_thr * (q * (2 * w_e - (thr₀ + thr₁)) + (1 - q) * (thr₀ + thr₁)) =
          α_thr * (2 * q * w_e + (1 - 2 * q) * (thr₀ + thr₁)) := by ring
      rw [hrhs]
      exact hF_le.trans (hlin ▸ mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hα))
    · have hT_not_acc : L[k.1] ∉ (submodularState M₁ M₂ f α_thr y L ωT).accepted := by
        rw [haccT_iff, hwT]; intro ⟨_, hlt⟩; exact hgood hlt
      obtain ⟨hT_marg, hT_w⟩ := hT_out hT_not_acc
      rw [hwT] at hT_marg
      have hw_le : w_e ≤ α_thr * (thr₀ + thr₁) := not_lt.mp hgood
      rw [hT_w, hF_w]
      have hcomb : q * (f (insert L[k.1] (submodularState M₁ M₂ f α_thr y L ωT).accepted) -
            f (submodularState M₁ M₂ f α_thr y L ωT).accepted) +
          (1 - q) * (f (insert L[k.1] (submodularState M₁ M₂ f α_thr y L ωF).accepted) -
            f (submodularState M₁ M₂ f α_thr y L ωF).accepted) ≤ w_e := calc
        _ ≤ q * w_e + (1 - q) * w_e :=
          add_le_add (mul_le_mul_of_nonneg_left hT_marg hq0)
            (mul_le_mul_of_nonneg_left hF_marg (sub_nonneg.mpr hq1))
        _ = w_e := by ring
      calc
        _ ≤ w_e := hcomb
        _ ≤ α_thr * (thr₀ + thr₁) := hw_le
        _ = α_thr * (q * (thr₀ + thr₁) + (1 - q) * (thr₀ + thr₁)) := by ring
  let stT := submodularState M₁ M₂ f α_thr y L ωT
  let stF := submodularState M₁ M₂ f α_thr y L ωF
  calc
    q * d * (f (insert L[k.1] stT.accepted) - f stT.accepted) +
        (1 - q) * d * (f (insert L[k.1] stF.accepted) - f stF.accepted)
      = d * (q * (f (insert L[k.1] stT.accepted) - f stT.accepted) +
          (1 - q) * (f (insert L[k.1] stF.accepted) - f stF.accepted)) := by ring
    _ ≤ d * (α_thr * (q * (stT.wMat 0 L[k.1] + stT.wMat 1 L[k.1]) +
          (1 - q) * (stF.wMat 0 L[k.1] + stF.wMat 1 L[k.1]))) :=
        mul_le_mul_of_nonneg_left hinner hd_nn
    _ = α_thr * (q * d * (stT.wMat 0 L[k.1] + stT.wMat 1 L[k.1]) +
          (1 - q) * d * (stF.wMat 0 L[k.1] + stF.wMat 1 L[k.1])) := by ring

private lemma sum_submodularCoinPMF_one {α : Type*} (L : List α) {F : (Fin L.length → Bool) → ℝ} :
    ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L zero_le_one le_rfl ω).toReal * F ω =
      F (fun _ ↦ true) := by
  rw [Finset.sum_eq_single (fun _ ↦ true)]
  · have hone : (submodularCoinPMF L zero_le_one le_rfl (fun _ ↦ true)).toReal = 1 := by
      simp only [submodularCoinPMF_def, ProbabilityTheory.toReal_prodPMF_apply,
        toReal_coinPMF_true, Finset.prod_const_one]
    rw [hone, one_mul]
  · intro ω _ hne
    have hex : ∃ j : Fin L.length, ω j ≠ true := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hbf : ω j = false := Bool.eq_false_iff.mpr hj
    have hzero : (submodularCoinPMF L zero_le_one le_rfl ω).toReal = 0 := by
      simp only [submodularCoinPMF_def, ProbabilityTheory.toReal_prodPMF_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hbf])
    rw [hzero, zero_mul]
  · simp

/-- **Expected marginal gain vs. accepted-gain bound**: for `1 ≤ α_thr` and
`q ∈ {1 / (2 * α_thr + 1), 1}`, every common-independent `I ⊆ L` satisfies
`E[f (I ∪ S'_f) - f S'_f] ≤ 2 * α_thr * E[g(S'_f)]` under `submodularCoinPMF L hq0 hq1`. -/
theorem submodular_lem2 [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_eq : q = 1 / (2 * α_thr + 1) ∨ q = 1)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L hq0 hq1 ω).toReal *
          (f (I ∪ (submodularState M₁ M₂ f α_thr y L ω).accepted) -
            f (submodularState M₁ M₂ f α_thr y L ω).accepted) ≤
      2 * α_thr *
        ∑ ω : Fin L.length → Bool,
          (submodularCoinPMF L hq0 hq1 ω).toReal *
            ∑ x ∈ (submodularState M₁ M₂ f α_thr y L ω).accepted,
              (submodularState M₁ M₂ f α_thr y L ω).gain x := by
  rcases hq_eq with rfl | rfl
  · let p : (Fin L.length → Bool) → ℝ := fun ω ↦ (submodularCoinPMF L hq0 hq1 ω).toReal
    let st : (Fin L.length → Bool) → LocalRatioState 2 α :=
      fun ω ↦ submodularState M₁ M₂ f α_thr y L ω
    have hstep1 : ∑ ω, p ω * (f (I ∪ (st ω).accepted) - f (st ω).accepted) ≤
        ∑ e ∈ I, ∑ ω, p ω * (f (insert e (st ω).accepted) - f (st ω).accepted) := by
      have hsum_ω := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦
        mul_le_mul_of_nonneg_left (isSubmodular_union_sub_le_sum hf I (st ω).accepted)
          (toReal_submodularCoinPMF_nonneg L hq0 hq1 ω)
      refine hsum_ω.trans_eq ?_
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hstep2 : ∑ e ∈ I, ∑ ω, p ω * (f (insert e (st ω).accepted) - f (st ω).accepted) ≤
        ∑ e ∈ I, α_thr * ∑ ω, p ω * ((st ω).wMat 0 e + (st ω).wMat 1 e) := by
      refine Finset.sum_le_sum fun e heI ↦ ?_
      obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem.mp (hIL e heI)
      let kIdx : Fin L.length := ⟨k, hk_eq.1⟩
      have he1 : M₁.Indep ({e} : Set α) := hI₁.subset (Set.singleton_subset_iff.mpr heI)
      have he2 : M₂.Indep ({e} : Set α) := hI₂.subset (Set.singleton_subset_iff.mpr heI)
      have hnl₁ : L[kIdx.1] ∉ M₁.closure ∅ := hk_eq.2 ▸ notMem_closure_empty_of_indep he1
      have hnl₂ : L[kIdx.1] ∉ M₂.closure ∅ := hk_eq.2 ▸ notMem_closure_empty_of_indep he2
      simpa only [kIdx, hk_eq.2] using
        submodular_lem2_rand_element_expect M₁ M₂ hf hα y hNodup kIdx hnl₁ hnl₂
    have hstep3 : ∑ e ∈ I, α_thr * ∑ ω, p ω * ((st ω).wMat 0 e + (st ω).wMat 1 e) =
        α_thr * ∑ ω, p ω * (∑ e ∈ I, (st ω).wMat 0 e + ∑ e ∈ I, (st ω).wMat 1 e) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hstep4 : α_thr * ∑ ω, p ω * (∑ e ∈ I, (st ω).wMat 0 e + ∑ e ∈ I, (st ω).wMat 1 e) ≤
        2 * α_thr * ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x := by
      have hsum_ω : ∑ ω, p ω * (∑ e ∈ I, (st ω).wMat 0 e + ∑ e ∈ I, (st ω).wMat 1 e) ≤
          ∑ ω, p ω * (2 * ∑ x ∈ (st ω).accepted, (st ω).gain x) := by
        refine Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left ?_ (toReal_submodularCoinPMF_nonneg L hq0 hq1 ω)
        have hlem0 := submodular_lem1 M₁ M₂ f hα y hNodup hLE ω 0
        have hlem1 := submodular_lem1 M₁ M₂ f hα y hNodup hLE ω 1
        dsimp only at hlem0 hlem1
        have h0 : ∑ e ∈ I, (st ω).wMat 0 e ≤ ∑ x ∈ (st ω).accepted, (st ω).gain x := by
          dsimp only [st]; rw [← hlem0.2.2.1]; exact hlem0.2.2.2 I hIL hI₁
        have h1 : ∑ e ∈ I, (st ω).wMat 1 e ≤ ∑ x ∈ (st ω).accepted, (st ω).gain x := by
          dsimp only [st]; rw [← hlem1.2.2.1]; exact hlem1.2.2.2 I hIL hI₂
        linarith
      calc
        _ ≤ α_thr * ∑ ω, p ω * (2 * ∑ x ∈ (st ω).accepted, (st ω).gain x) :=
            mul_le_mul_of_nonneg_left hsum_ω (zero_le_one.trans hα)
        _ = α_thr * (2 * ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x) := by
            congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
        _ = 2 * α_thr * ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x := by ring
    exact (hstep1.trans hstep2).trans (hstep3 ▸ hstep4)
  · simp_rw [sum_submodularCoinPMF_one]
    exact submodular_lem2_det M₁ M₂ hf hα y hNodup hLE hIL hI₁ hI₂

end SubmodularLem2

/-! ### 3. Main Approximation Theorems (`\ref{submodular_th1}`) -/

section MainSubmodularTheorems

variable {α : Type*}

private lemma submodular_det_union_accepted_le_of_del [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (hf0 : 0 ≤ f ∅)
    {α_thr C_del : ℝ} (hα : 1 < α_thr) (hC_ge : 1 ≤ C_del) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (hdel :
      let st := submodularState M₁ M₂ f α_thr y L (fun _ ↦ true)
      ∑ x ∈ st.accepted, st.gain x ≤ C_del * ∑ x ∈ st.mem, st.gain x)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    let st := submodularState M₁ M₂ f α_thr y L (fun _ ↦ true)
    let T := bestCommonIndep M₁ M₂ f st.mem
    f (I ∪ st.accepted) ≤ (2 * α_thr + α_thr / (α_thr - 1)) * C_del * f T := by
  intro st T
  have hα_le : 1 ≤ α_thr := hα.le
  have hα_pos : 0 < α_thr := zero_lt_one.trans hα
  have hα1_pos : 0 < α_thr - 1 := sub_pos.mpr hα
  have hlem2 := submodular_lem2_det M₁ M₂ hf hα_le y hNodup hLE hIL hI₁ hI₂
  have hlem3 := submodular_lem3 M₁ M₂ hf hα_le y hNodup (fun _ ↦ true)
  have hlem5 := submodular_lem5 M₁ M₂ hf hα_le y hNodup hLE (fun _ ↦ true)
  dsimp only at hlem2 hlem3 hlem5 hdel
  obtain ⟨_, _, _, _, _, _, hgain_T⟩ := hlem5
  have hdiv : α_thr / (α_thr - 1) * (1 - 1 / α_thr) = 1 := by field_simp
  have hf_acc : f st.accepted - f ∅ ≤
      (α_thr / (α_thr - 1)) * ∑ x ∈ st.accepted, st.gain x := by
    have hmul := mul_le_mul_of_nonneg_left hlem3 (div_pos hα_pos hα1_pos).le
    rwa [← mul_assoc, hdiv, one_mul] at hmul
  have hA_gt1 : 1 ≤ 2 * α_thr + α_thr / (α_thr - 1) := by
    have h0 : 0 ≤ α_thr / (α_thr - 1) := (div_pos hα_pos hα1_pos).le
    linarith
  have hC_ge1 : 1 ≤ (2 * α_thr + α_thr / (α_thr - 1)) * C_del :=
    one_le_mul_of_one_le_of_one_le hA_gt1 hC_ge
  have hunion : f (I ∪ st.accepted) - f ∅ ≤
      (2 * α_thr + α_thr / (α_thr - 1)) * C_del * ∑ x ∈ st.mem, st.gain x := calc
    f (I ∪ st.accepted) - f ∅
      = (f (I ∪ st.accepted) - f st.accepted) + (f st.accepted - f ∅) := by ring
    _ ≤ 2 * α_thr * ∑ x ∈ st.accepted, st.gain x +
          (α_thr / (α_thr - 1)) * ∑ x ∈ st.accepted, st.gain x := add_le_add hlem2 hf_acc
    _ = (2 * α_thr + α_thr / (α_thr - 1)) * ∑ x ∈ st.accepted, st.gain x := by ring
    _ ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (C_del * ∑ x ∈ st.mem, st.gain x) :=
        mul_le_mul_of_nonneg_left hdel (by positivity)
    _ = (2 * α_thr + α_thr / (α_thr - 1)) * C_del * ∑ x ∈ st.mem, st.gain x := by ring
  have hmem_T : ∑ x ∈ st.mem, st.gain x ≤ f T - f ∅ := by
    change ∑ x ∈ st.mem, st.gain x ≤ f (bestCommonIndep M₁ M₂ f st.mem) - f ∅
    linarith
  have hmul_T := hunion.trans (mul_le_mul_of_nonneg_left hmem_T (by positivity))
  nlinarith

private lemma submodular_expect_union_accepted_le_of_del [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (hf0 : 0 ≤ f ∅)
    {α_thr C_del : ℝ} (hα : 1 < α_thr) (hC_ge : 1 ≤ C_del) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_eq : q = 1 / (2 * α_thr + 1) ∨ q = 1)
    (hdel : ∀ ω : Fin L.length → Bool,
      let st := submodularState M₁ M₂ f α_thr y L ω
      ∑ x ∈ st.accepted, st.gain x ≤ C_del * ∑ x ∈ st.mem, st.gain x)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L hq0 hq1 ω).toReal *
          f (I ∪ (submodularState M₁ M₂ f α_thr y L ω).accepted) ≤
      (2 * α_thr + α_thr / (α_thr - 1)) * C_del *
        ∑ ω : Fin L.length → Bool,
          (submodularCoinPMF L hq0 hq1 ω).toReal *
            f (bestCommonIndep M₁ M₂ f (submodularState M₁ M₂ f α_thr y L ω).mem) := by
  have hα_le : 1 ≤ α_thr := hα.le
  have hα_pos : 0 < α_thr := zero_lt_one.trans hα
  have hα1_pos : 0 < α_thr - 1 := sub_pos.mpr hα
  let p : (Fin L.length → Bool) → ℝ := fun ω ↦ (submodularCoinPMF L hq0 hq1 ω).toReal
  let st : (Fin L.length → Bool) → LocalRatioState 2 α :=
    fun ω ↦ submodularState M₁ M₂ f α_thr y L ω
  have hprob_sum : ∑ ω, p ω = 1 := sum_toReal_submodularCoinPMF L hq0 hq1
  have hlem2 := submodular_lem2 M₁ M₂ hf hα_le y hNodup hLE hq0 hq1 hq_eq hIL hI₁ hI₂
  change ∑ ω, p ω * (f (I ∪ (st ω).accepted) - f (st ω).accepted) ≤
    2 * α_thr * ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x at hlem2
  have hdiv : α_thr / (α_thr - 1) * (1 - 1 / α_thr) = 1 := by field_simp
  have hf_acc_pt : ∀ ω, f (st ω).accepted - f ∅ ≤
      (α_thr / (α_thr - 1)) * ∑ x ∈ (st ω).accepted, (st ω).gain x := fun ω ↦ by
    have h3 := submodular_lem3 M₁ M₂ hf hα_le y hNodup ω
    dsimp only at h3
    have hmul := mul_le_mul_of_nonneg_left h3 (div_pos hα_pos hα1_pos).le
    rwa [← mul_assoc, hdiv, one_mul] at hmul
  have hacc_sum : (∑ ω, p ω * f (st ω).accepted) - f ∅ ≤
      (α_thr / (α_thr - 1)) * ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x := by
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦
      mul_le_mul_of_nonneg_left (hf_acc_pt ω) (toReal_submodularCoinPMF_nonneg L hq0 hq1 ω)
    have hlhs : ∑ ω, p ω * (f (st ω).accepted - f ∅) =
        (∑ ω, p ω * f (st ω).accepted) - f ∅ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
    have hrhs : ∑ ω, p ω * ((α_thr / (α_thr - 1)) * ∑ x ∈ (st ω).accepted, (st ω).gain x) =
        (α_thr / (α_thr - 1)) * ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
    rwa [hlhs, hrhs] at hsum1
  have hdel_sum : ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x ≤
      C_del * ∑ ω, p ω * ∑ x ∈ (st ω).mem, (st ω).gain x := by
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦
      mul_le_mul_of_nonneg_left (hdel ω) (toReal_submodularCoinPMF_nonneg L hq0 hq1 ω)
    refine hsum1.trans_eq ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
  have hmem_sum : ∑ ω, p ω * ∑ x ∈ (st ω).mem, (st ω).gain x ≤
      (∑ ω, p ω * f (bestCommonIndep M₁ M₂ f (st ω).mem)) - f ∅ := by
    have hpt : ∀ ω, ∑ x ∈ (st ω).mem, (st ω).gain x ≤
        f (bestCommonIndep M₁ M₂ f (st ω).mem) - f ∅ := fun ω ↦ by
      obtain ⟨_, _, _, _, _, _, hgT⟩ := submodular_lem5 M₁ M₂ hf hα_le y hNodup hLE ω
      dsimp only [st]; linarith
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun ω _ ↦
      mul_le_mul_of_nonneg_left (hpt ω) (toReal_submodularCoinPMF_nonneg L hq0 hq1 ω)
    refine hsum1.trans_eq ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_toReal_submodularCoinPMF L hq0 hq1, one_mul]
    rfl
  have hcomb_eq : ∑ ω, p ω * (f (I ∪ (st ω).accepted) - f (st ω).accepted) +
        ((∑ ω, p ω * f (st ω).accepted) - f ∅) =
      (∑ ω, p ω * f (I ∪ (st ω).accepted)) - f ∅ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  have hA_gt1 : 1 ≤ 2 * α_thr + α_thr / (α_thr - 1) := by
    have h0 : 0 ≤ α_thr / (α_thr - 1) := (div_pos hα_pos hα1_pos).le
    linarith
  have hC_ge1 : 1 ≤ (2 * α_thr + α_thr / (α_thr - 1)) * C_del :=
    one_le_mul_of_one_le_of_one_le hA_gt1 hC_ge
  have hmain : (∑ ω, p ω * f (I ∪ (st ω).accepted)) - f ∅ ≤
      (2 * α_thr + α_thr / (α_thr - 1)) * C_del *
        ((∑ ω, p ω * f (bestCommonIndep M₁ M₂ f (st ω).mem)) - f ∅) := by
    calc
      (∑ ω, p ω * f (I ∪ (st ω).accepted)) - f ∅
        = ∑ ω, p ω * (f (I ∪ (st ω).accepted) - f (st ω).accepted) +
            ((∑ ω, p ω * f (st ω).accepted) - f ∅) := hcomb_eq.symm
      _ ≤ (2 * α_thr + α_thr / (α_thr - 1)) *
            ∑ ω, p ω * ∑ x ∈ (st ω).accepted, (st ω).gain x := by linarith
      _ ≤ (2 * α_thr + α_thr / (α_thr - 1)) *
            (C_del * ∑ ω, p ω * ∑ x ∈ (st ω).mem, (st ω).gain x) :=
          mul_le_mul_of_nonneg_left hdel_sum (by positivity)
      _ ≤ (2 * α_thr + α_thr / (α_thr - 1)) *
            (C_del * ((∑ ω, p ω * f (bestCommonIndep M₁ M₂ f (st ω).mem)) - f ∅)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmem_sum (by linarith))
            (by positivity)
      _ = _ := by ring
  change ∑ ω, p ω * f (I ∪ (st ω).accepted) ≤
    (2 * α_thr + α_thr / (α_thr - 1)) * C_del *
      ∑ ω, p ω * f (bestCommonIndep M₁ M₂ f (st ω).mem)
  nlinarith

private lemma submodular_nonmonotone_ratio_algebra {α_thr : ℝ} (hα : 1 < α_thr) :
    (2 * α_thr + α_thr / (α_thr - 1)) / (1 - 1 / (2 * α_thr + 1)) =
      (4 * α_thr ^ 2 - 1) / (2 * α_thr - 2) := by
  have h1 : α_thr - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have h2 : 2 * α_thr + 1 ≠ 0 := by linarith
  have h3 : 2 * α_thr - 2 ≠ 0 := by linarith
  have h4 : α_thr ≠ 0 := by linarith
  field_simp
  ring

private lemma submodular_lem4_of_rank_le [DecidableEq α] (M₁ M₂ : Matroid α) (f : Finset α → ℝ)
    {α_thr δ y₀ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (hr_le : (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / δ ^ 2 ≤ y₀)
    (ω : Fin L.length → Bool) :
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    (∑ x ∈ st.accepted, st.gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * ∑ x ∈ st.mem, st.gain x) ∧
      (∑ x ∈ st.accepted, st.gain x ≤ (1 + α_thr * δ) * ∑ x ∈ st.mem, st.gain x) := by
  let r₁ := M₁.rk {e | e ∈ L}; let r₂ := M₂.rk {e | e ∈ L}; let rmin := min r₁ r₂
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  set w' := submodularZeroWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
  have hsim := runLocalRatioTwo_submodularZeroWeight_eq M₁ M₂ f hα.le (y₀ : WithTop ℝ) hNodup ω
  by_cases hr0 : rmin = 0
  · have hor : r₁ = 0 ∨ r₂ = 0 := by omega
    have hzero : (runLocalRatio M w' α_thr (y₀ : WithTop ℝ) L).accepted = ∅ ∧
        (runLocalRatio M w' α_thr (y₀ : WithTop ℝ) L).mem = ∅ := hor.elim
      (fun h1 ↦ runLocalRatio_eq_empty_of_rk_eq_zero M w' α_thr (y₀ : WithTop ℝ) 0
        (by simpa [M, twoMatroids_zero] using h1) (hLE' 0))
      (fun h2 ↦ runLocalRatio_eq_empty_of_rk_eq_zero M w' α_thr (y₀ : WithTop ℝ) 1
        (by simpa [M, twoMatroids_one] using h2) (hLE' 1))
    rw [← runLocalRatioTwo_def, hsim] at hzero
    dsimp only
    rw [hzero.1, hzero.2]
    simp
  · have hpos : 0 < rmin := Nat.pos_of_ne_zero hr0
    have hr_le' : (rmin : ℝ) / δ ^ 2 ≤ y₀ := by
      simpa only [rmin, r₁, r₂, Nat.cast_min] using hr_le
    have hy₀_pos : 0 < y₀ :=
      (div_pos (Nat.cast_pos.mpr hpos) (sq_pos_of_pos hδ0)).trans_le hr_le'
    have hy_alt : 1 ≤ y₀ ∨ 2 ≤ α_thr := by
      by_cases h2 : 2 ≤ α_thr
      · exact Or.inr h2
      · left
        have hδ1 : δ < 1 := by linarith
        have hδsq : δ ^ 2 < 1 := by nlinarith
        have hr1 : (1 : ℝ) ≤ rmin := by exact_mod_cast hpos
        exact ((one_lt_div (sq_pos_of_pos hδ0)).mpr (hδsq.trans_le hr1)).le.trans hr_le'
    let i : Fin 2 := if r₁ ≤ r₂ then 0 else 1
    have hmin : (M i).rk {e | e ∈ L} = rmin := by
      by_cases hle : r₁ ≤ r₂
      · simp [i, M, twoMatroids_zero, hle, rmin, r₁]
      · have hlt : r₂ ≤ r₁ := le_of_not_ge hle
        simp [i, hle, M, twoMatroids_one, hlt, rmin, r₂]
    have hdel := semiStreaming_deletion_bound M w' hα hy₀_pos hy_alt hNodup hLE' i
    have hinv := runLocalRatio_invariant M w' hα.le (y₀ : WithTop ℝ) hNodup hLE'
    dsimp only at hdel
    rw [← runLocalRatioTwo_def, hsim, hmin] at hdel
    rw [← runLocalRatioTwo_def, hsim] at hinv
    set st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    have hmem_nn : 0 ≤ ∑ x ∈ st.mem, st.gain x :=
      Finset.sum_nonneg fun x hx ↦ (hinv.gain_pos x (hinv.mem_subset_accepted hx)).le
    have hdiv_le : (rmin : ℝ) / y₀ ≤ δ ^ 2 := by
      rw [div_le_iff₀ hy₀_pos]
      calc
        (rmin : ℝ) = ((rmin : ℝ) / δ ^ 2) * δ ^ 2 := by field_simp
        _ ≤ y₀ * δ ^ 2 := mul_le_mul_of_nonneg_right hr_le' (sq_nonneg δ)
        _ = δ ^ 2 * y₀ := mul_comm _ _
    have hα1_pos : 0 < α_thr - 1 := sub_pos.mpr hα
    have hcoef_le : (rmin : ℝ) * (α_thr / ((α_thr - 1) * y₀)) ≤ (α_thr / (α_thr - 1)) * δ ^ 2 := by
      rw [show (rmin : ℝ) * (α_thr / ((α_thr - 1) * y₀)) =
          (α_thr / (α_thr - 1)) * ((rmin : ℝ) / y₀) by field_simp]
      exact mul_le_mul_of_nonneg_left hdiv_le (div_pos (by linarith) hα1_pos).le
    have hsdiff' := hdel.trans (mul_le_mul_of_nonneg_right hcoef_le hmem_nn)
    have hsum_acc : ∑ x ∈ st.accepted, st.gain x =
        ∑ x ∈ st.accepted \ st.mem, st.gain x + ∑ x ∈ st.mem, st.gain x := by
      rw [← Finset.sum_sdiff hinv.mem_subset_accepted]
    have h1 : ∑ x ∈ st.accepted, st.gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * ∑ x ∈ st.mem, st.gain x := by
      rw [hsum_acc]; linarith
    have hfac : (α_thr / (α_thr - 1)) * δ ^ 2 ≤ α_thr * δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hα1_pos]
      have hmul := mul_le_mul_of_nonneg_left hδα (mul_pos (by linarith : 0 < α_thr) hδ0).le
      linarith [show α_thr * δ * δ = α_thr * δ ^ 2 by ring]
    exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right (by linarith) hmem_nn)⟩

private lemma submodular_nonmonotone_expect_of_del [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (hf_nn : ∀ S : Finset α, 0 ≤ f S)
    {α_thr δ y₀ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 ≤ δ)
    {q : ℝ} (hq_eq : q = 1 / (2 * α_thr + 1)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (hdel : ∀ ω : Fin L.length → Bool,
      (∑ x ∈ (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).accepted,
          (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).gain x ≤
        (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
          ∑ x ∈ (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).mem,
            (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).gain x) ∧
      (∑ x ∈ (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).accepted,
          (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).gain x ≤
        (1 + α_thr * δ) *
          ∑ x ∈ (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).mem,
            (submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω).gain x))
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    (let st := fun ω : Fin L.length → Bool ↦ submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    let T := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st ω).mem
    f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
        ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω) ∧
      f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + α_thr * δ) *
        ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω)) := by
  intro st T
  have h1mq_pos : 0 < 1 - q := by
    rw [hq_eq, sub_pos, div_lt_one (by linarith)]
    linarith
  have hC1 : 1 ≤ 1 + (α_thr / (α_thr - 1)) * δ ^ 2 := by
    have h0 : 0 ≤ (α_thr / (α_thr - 1)) * δ ^ 2 :=
      mul_nonneg (div_pos (by linarith) (sub_pos.mpr hα)).le (sq_nonneg δ)
    linarith
  have hC2 : 1 ≤ 1 + α_thr * δ := by
    have h0 : 0 ≤ α_thr * δ := mul_nonneg (by linarith) hδ0
    linarith
  have hbfns := submodular_expect_union_accepted_ge M₁ M₂ hf hf_nn (α_thr := α_thr) (by linarith)
    (y₀ : WithTop ℝ) hNodup hq0 hq1 I
  have hbd1 := submodular_expect_union_accepted_le_of_del M₁ M₂ hf (hf_nn ∅) hα hC1
    (y₀ : WithTop ℝ) hNodup hLE hq0 hq1 (Or.inl hq_eq) (fun ω ↦ (hdel ω).1) hIL hI₁ hI₂
  have hbd2 := submodular_expect_union_accepted_le_of_del M₁ M₂ hf (hf_nn ∅) hα hC2
    (y₀ : WithTop ℝ) hNodup hLE hq0 hq1 (Or.inl hq_eq) (fun ω ↦ (hdel ω).2) hIL hI₁ hI₂
  have halg : (2 * α_thr + α_thr / (α_thr - 1)) / (1 - q) =
      (4 * α_thr ^ 2 - 1) / (2 * α_thr - 2) := by
    rw [hq_eq]
    exact submodular_nonmonotone_ratio_algebra hα
  have hfin1 : f I ≤ ((2 * α_thr + α_thr / (α_thr - 1)) / (1 - q)) *
      (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
      ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω) := by
    have h1 := (le_div_iff₀' h1mq_pos).mpr (hbfns.trans hbd1)
    exact h1.trans_eq (by simp only [div_eq_mul_inv]; ring)
  have hfin2 : f I ≤ ((2 * α_thr + α_thr / (α_thr - 1)) / (1 - q)) * (1 + α_thr * δ) *
      ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω) := by
    have h1 := (le_div_iff₀' h1mq_pos).mpr (hbfns.trans hbd2)
    exact h1.trans_eq (by simp only [div_eq_mul_inv]; ring)
  rw [halg] at hfin1 hfin2
  exact ⟨hfin1, hfin2⟩

private lemma submodular_monotone_det_of_del [DecidableEq α] (M₁ M₂ : Matroid α)
    {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f) (hf_mono : Monotone f) (hf0 : 0 ≤ f ∅)
    {α_thr δ y₀ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 ≤ δ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    (hdel :
      let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true)
      (∑ x ∈ st.accepted, st.gain x ≤
          (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * ∑ x ∈ st.mem, st.gain x) ∧
        (∑ x ∈ st.accepted, st.gain x ≤ (1 + α_thr * δ) * ∑ x ∈ st.mem, st.gain x)) :
    (let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true)
    let T := bestCommonIndep M₁ M₂ f st.mem
    T ⊆ st.mem ∧ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * f T ∧
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + α_thr * δ) * f T)) := by
  intro st T
  have hC1 : 1 ≤ 1 + (α_thr / (α_thr - 1)) * δ ^ 2 := by
    have h0 : 0 ≤ (α_thr / (α_thr - 1)) * δ ^ 2 :=
      mul_nonneg (div_pos (by linarith) (sub_pos.mpr hα)).le (sq_nonneg δ)
    linarith
  have hC2 : 1 ≤ 1 + α_thr * δ := by
    have h0 : 0 ≤ α_thr * δ := mul_nonneg (by linarith) hδ0
    linarith
  refine ⟨bestCommonIndep_subset _ _ _ _, bestCommonIndep_indep_left _ _ _ _,
    bestCommonIndep_indep_right _ _ _ _, fun I hIL hI₁ hI₂ ↦ ?_⟩
  have hmono_I : f I ≤ f (I ∪ st.accepted) := hf_mono Finset.subset_union_left
  have hbd1 := submodular_det_union_accepted_le_of_del M₁ M₂ hf hf0 hα hC1 (y₀ : WithTop ℝ)
    hNodup hLE hdel.1 hIL hI₁ hI₂
  have hbd2 := submodular_det_union_accepted_le_of_del M₁ M₂ hf hf0 hα hC2 (y₀ : WithTop ℝ)
    hNodup hLE hdel.2 hIL hI₁ hI₂
  exact ⟨hmono_I.trans hbd1, hmono_I.trans hbd2⟩

private lemma rk_min_div_le_rank_min_div (M₁ M₂ : Matroid α) [RankFinite M₁] [RankFinite M₂]
    (L : List α) (δ : ℝ) :
    (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / δ ^ 2 ≤
      (min M₁.rank M₂.rank : ℝ) / δ ^ 2 := by
  have hrmin_le : min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) ≤ min M₁.rank M₂.rank :=
    le_min ((min_le_left _ _).trans (M₁.rk_le_rank _)) ((min_le_right _ _).trans (M₂.rk_le_rank _))
  rw [← Nat.cast_min, ← Nat.cast_min]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hrmin_le) (sq_nonneg δ)

/-- **Parametric non-monotone submodular semi-streaming guarantee (`rk` form)**: for `1 < α_thr`,
`0 < δ ≤ α_thr - 1`, `q := 1 / (2 * α_thr + 1)`, and `y₀ := min r₁ r₂ / δ²`,
`T ω := bestCommonIndep M₁ M₂ f (submodularState ... ω).mem` is common-independent inside `st.mem`,
achieves expected approximation ratios `((4α² - 1) / (2α - 2)) * (1 + (α / (α - 1)) * δ²)` and
`((4α² - 1) / (2α - 2)) * (1 + α * δ)`, and preserves the prefix memory bound on every prefix
`0 ≤ m ≤ L.length`. -/
theorem submodular_th1_nonmonotone [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf_nn : ∀ S : Finset α, 0 ≤ f S)
    {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st := fun ω : Fin L.length → Bool ↦ submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    let T := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st ω).mem
    (∀ ω, T ω ⊆ (st ω).mem ∧ M₁.Indep (T ω : Set α) ∧ M₂.Indep (T ω : Set α)) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
          ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω) ∧
        f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + α_thr * δ) *
          ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω)) ∧
      (∀ ω : Fin L.length → Bool, ∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω m).1.mem.card : ℝ) ≤
          (r₁ : ℝ) + r₂ +
            if min r₁ r₂ = 0 then 0 else
              (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro q hq0 hq1 r₁ r₂ y₀ st T
  have hlem4 := fun ω ↦ submodular_lem4 M₁ M₂ f hα hδ0 hδα hNodup hLE ω
  refine ⟨fun ω ↦ ⟨bestCommonIndep_subset _ _ _ _, bestCommonIndep_indep_left _ _ _ _,
      bestCommonIndep_indep_right _ _ _ _⟩, fun I hIL hI₁ hI₂ ↦
      submodular_nonmonotone_expect_of_del M₁ M₂ hf hf_nn hα hδ0.le rfl hq0 hq1 hNodup hLE
        (fun ω ↦ ⟨(hlem4 ω).1, (hlem4 ω).2.1⟩) hIL hI₁ hI₂,
    fun ω m hm ↦ (hlem4 ω).2.2 m hm⟩

/-- **Optimal non-monotone parameter choice `α_thr = 1 + √3 / 2`**: achieves both the tight
`(4 + 2 * √3) * (1 + (α_thr / (α_thr - 1)) * δ²)` and `(4 + 2 * √3) * (1 + α_thr * δ)` expected
approximation ratios together with the prefix memory bound. -/
theorem submodular_th1_nonmonotone_opt [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf_nn : ∀ S : Finset α, 0 ≤ f S)
    {δ : ℝ} (hδ0 : 0 < δ) (hδα : δ ≤ Real.sqrt 3 / 2)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let α_thr : ℝ := 1 + Real.sqrt 3 / 2
    let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := div_le_one_of_le₀
      (by dsimp only [α_thr]; linarith [Real.sqrt_nonneg 3]) (by positivity)
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st := fun ω : Fin L.length → Bool ↦ submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    let T := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st ω).mem
    (∀ ω, T ω ⊆ (st ω).mem ∧ M₁.Indep (T ω : Set α) ∧ M₂.Indep (T ω : Set α)) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (4 + 2 * Real.sqrt 3) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
          ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω) ∧
        f I ≤ (4 + 2 * Real.sqrt 3) * (1 + α_thr * δ) *
          ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω)) ∧
      (∀ ω : Fin L.length → Bool, ∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω m).1.mem.card : ℝ) ≤
          (r₁ : ℝ) + r₂ +
            if min r₁ r₂ = 0 then 0 else
              (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro α_thr q hq0 hq1 r₁ r₂ y₀ st T
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hα : 1 < α_thr := by dsimp only [α_thr]; linarith
  have hδα' : δ ≤ α_thr - 1 := by dsimp only [α_thr]; linarith
  obtain ⟨hT, happrox, hmem⟩ := submodular_th1_nonmonotone M₁ M₂ hf hf_nn hα hδ0 hδα' hNodup hLE
  have hopt_eq : (4 * α_thr ^ 2 - 1) / (2 * α_thr - 2) = 4 + 2 * Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hden : 2 * α_thr - 2 = Real.sqrt 3 := by dsimp only [α_thr]; ring
    have hnum : 4 * α_thr ^ 2 - 1 = (4 + 2 * Real.sqrt 3) * Real.sqrt 3 := by
      dsimp only [α_thr]
      nlinarith [hsq]
    rw [hnum, hden, mul_div_cancel_right₀ _ hsqrt.ne']
  refine ⟨hT, fun I hIL hI₁ hI₂ ↦ ?_, hmem⟩
  have hbd := happrox I hIL hI₁ hI₂
  rwa [hopt_eq] at hbd

/-- **`4 + 2√3 + ε'` non-monotone semi-streaming guarantee**: for every `ε' > 0`, fixing
`α_thr = 1 + √3 / 2`, `q = 1 / (2 * α_thr + 1)`, and sufficiently small `δ > 0` yields an expected
`(4 + 2√3 + ε')`-approximation on all streams `L` together with the prefix memory bound. -/
theorem submodular_th1_nonmonotone_eps {ε' : ℝ} (hε' : 0 < ε') :
    (let α_thr : ℝ := 1 + Real.sqrt 3 / 2
    let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := div_le_one_of_le₀
      (by dsimp only [α_thr]; linarith [Real.sqrt_nonneg 3]) (by positivity)
    ∃ δ > 0, δ ≤ α_thr - 1 ∧
      ∀ [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ},
        TauCeti.IsSubmodular f → (∀ S : Finset α, 0 ≤ f S) →
        ∀ {L : List α}, L.Nodup → (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) →
        let r₁ := M₁.rk {e | e ∈ L}
        let r₂ := M₂.rk {e | e ∈ L}
        let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
        let st := fun ω : Fin L.length → Bool ↦ submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
        let T := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st ω).mem
        (∀ ω, T ω ⊆ (st ω).mem ∧ M₁.Indep (T ω : Set α) ∧ M₂.Indep (T ω : Set α)) ∧
        (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
          f I ≤ (4 + 2 * Real.sqrt 3 + ε') *
            ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω)) ∧
        (∀ ω : Fin L.length → Bool, ∀ m ≤ L.length,
          ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω m).1.mem.card : ℝ) ≤
            (r₁ : ℝ) + r₂ +
              if min r₁ r₂ = 0 then 0 else
                (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro α_thr q hq0 hq1
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hα_pos : 0 < α_thr := by dsimp only [α_thr]; linarith
  have hαm1 : α_thr - 1 = Real.sqrt 3 / 2 := by dsimp only [α_thr]; ring
  let c : ℝ := (4 + 2 * Real.sqrt 3) * α_thr
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := min (Real.sqrt 3 / 2) (ε' / c)
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos hε' hc_pos)
  have hδα : δ ≤ Real.sqrt 3 / 2 := min_le_left _ _
  have hratio : (4 + 2 * Real.sqrt 3) * (1 + α_thr * δ) ≤ 4 + 2 * Real.sqrt 3 + ε' := by
    have hle : δ ≤ ε' / c := min_le_right _ _
    have hmul : c * δ ≤ ε' := (le_div_iff₀' hc_pos).mp hle
    calc
      (4 + 2 * Real.sqrt 3) * (1 + α_thr * δ) = 4 + 2 * Real.sqrt 3 + c * δ := by
        dsimp only [c]; ring
      _ ≤ 4 + 2 * Real.sqrt 3 + ε' := by linarith
  refine ⟨δ, hδ0, hαm1 ▸ hδα, ?_⟩
  intro _ M₁ M₂ f hf hf_nn L hNodup hLE
  obtain ⟨hT, happrox, hmem⟩ := submodular_th1_nonmonotone_opt M₁ M₂ hf hf_nn hδ0 hδα hNodup hLE
  refine ⟨hT, fun I hIL hI₁ hI₂ ↦ ?_, hmem⟩
  have hE_nn : 0 ≤ ∑ ω : Fin L.length → Bool,
      (submodularCoinPMF L hq0 hq1 ω).toReal *
        f (bestCommonIndep M₁ M₂ f
          (submodularState M₁ M₂ f α_thr (((min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) /
            δ ^ 2 : ℝ) : WithTop ℝ) L ω).mem) :=
    Finset.sum_nonneg fun ω _ ↦
      mul_nonneg (toReal_submodularCoinPMF_nonneg L hq0 hq1 ω) (hf_nn _)
  exact (happrox I hIL hI₁ hI₂).2.trans (mul_le_mul_of_nonneg_right hratio hE_nn)

/-- **Deterministic monotone semi-streaming guarantee (`rk` form)**: for any monotone submodular
`f` with `0 ≤ f ∅`, `1 < α_thr`, `0 < δ ≤ α_thr - 1`, `y₀ := min r₁ r₂ / δ²`, and `q = 1`
(`ω ≡ true`), `T := bestCommonIndep M₁ M₂ f st.mem` achieves deterministic approximation ratio
`(2α + α/(α - 1)) * (1 + (α/(α - 1)) * δ²) ≤ (2α + α/(α - 1)) * (1 + α * δ)` and satisfies
the prefix memory bound. -/
theorem submodular_th1_monotone_det [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf_mono : Monotone f) (hf0 : 0 ≤ f ∅)
    {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true)
    let T := bestCommonIndep M₁ M₂ f st.mem
    T ⊆ st.mem ∧ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * f T ∧
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + α_thr * δ) * f T) ∧
      (∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true) m).1.mem.card : ℝ) ≤
          (r₁ : ℝ) + r₂ +
            if min r₁ r₂ = 0 then 0 else
              (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro r₁ r₂ y₀ st T
  obtain ⟨hdel1, hdel2, hmem⟩ := submodular_lem4 M₁ M₂ f hα hδ0 hδα hNodup hLE (fun _ ↦ true)
  obtain ⟨hT1, hT2, hT3, happrox⟩ :=
    submodular_monotone_det_of_del M₁ M₂ hf hf_mono hf0 hα hδ0.le hNodup hLE ⟨hdel1, hdel2⟩
  exact ⟨hT1, hT2, hT3, happrox, hmem⟩

/-- **Monotone `q = 1` semi-streaming guarantee in expectation**: expectation and prefix memory
formulation under `submodularCoinPMF L zero_le_one le_rfl`. -/
theorem submodular_th1_monotone [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf_mono : Monotone f) (hf0 : 0 ≤ f ∅)
    {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ) (hδα : δ ≤ α_thr - 1)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st := fun ω : Fin L.length → Bool ↦ submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    let T := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st ω).mem
    (∀ ω, T ω ⊆ (st ω).mem ∧ M₁.Indep (T ω : Set α) ∧ M₂.Indep (T ω : Set α)) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
          ∑ ω : Fin L.length → Bool,
            (submodularCoinPMF L zero_le_one le_rfl ω).toReal * f (T ω) ∧
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + α_thr * δ) *
          ∑ ω : Fin L.length → Bool,
            (submodularCoinPMF L zero_le_one le_rfl ω).toReal * f (T ω)) ∧
      (∀ ω : Fin L.length → Bool, ∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω m).1.mem.card : ℝ) ≤
          (r₁ : ℝ) + r₂ +
            if min r₁ r₂ = 0 then 0 else
              (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro r₁ r₂ y₀ st T
  refine ⟨fun ω ↦ ⟨bestCommonIndep_subset _ _ _ _, bestCommonIndep_indep_left _ _ _ _,
      bestCommonIndep_indep_right _ _ _ _⟩, fun I hIL hI₁ hI₂ ↦ ?_,
    fun ω m hm ↦ (submodular_lem4 M₁ M₂ f hα hδ0 hδα hNodup hLE ω).2.2 m hm⟩
  simp_rw [sum_submodularCoinPMF_one]
  exact (submodular_th1_monotone_det M₁ M₂ hf hf_mono hf0 hα hδ0 hδα hNodup hLE).2.2.2.1
    I hIL hI₁ hI₂

/-- **Optimal monotone parameter choice `α_thr = 1 + 1 / √2`**: achieves deterministic
`(3 + 2 * √2) * (1 + (α_thr / (α_thr - 1)) * δ²)` and `(3 + 2 * √2) * (1 + α_thr * δ)`
approximation ratios with `q = 1` together with the prefix memory bound. -/
theorem submodular_th1_monotone_opt [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf_mono : Monotone f) (hf0 : 0 ≤ f ∅)
    {δ : ℝ} (hδ0 : 0 < δ) (hδα : δ ≤ 1 / Real.sqrt 2)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let α_thr : ℝ := 1 + 1 / Real.sqrt 2
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true)
    let T := bestCommonIndep M₁ M₂ f st.mem
    T ⊆ st.mem ∧ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (3 + 2 * Real.sqrt 2) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * f T ∧
        f I ≤ (3 + 2 * Real.sqrt 2) * (1 + α_thr * δ) * f T) ∧
      (∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true) m).1.mem.card : ℝ) ≤
          (r₁ : ℝ) + r₂ +
            if min r₁ r₂ = 0 then 0 else
              (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro α_thr r₁ r₂ y₀ st T
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hα : 1 < α_thr := by dsimp only [α_thr]; exact lt_add_of_pos_right 1 (by positivity)
  have hδα' : δ ≤ α_thr - 1 := by dsimp only [α_thr]; linarith
  obtain ⟨hT1, hT2, hT3, happrox, hmem⟩ :=
    submodular_th1_monotone_det M₁ M₂ hf hf_mono hf0 hα hδ0 hδα' hNodup hLE
  have hopt_eq : 2 * α_thr + α_thr / (α_thr - 1) = 3 + 2 * Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hden : α_thr - 1 = 1 / Real.sqrt 2 := by dsimp only [α_thr]; ring
    rw [hden]
    dsimp only [α_thr]
    field_simp [hsqrt.ne']
    nlinarith [hsq]
  refine ⟨hT1, hT2, hT3, fun I hIL hI₁ hI₂ ↦ ?_, hmem⟩
  have hbd := happrox I hIL hI₁ hI₂
  rwa [hopt_eq] at hbd

/-- **`3 + 2√2 + ε'` monotone deterministic semi-streaming guarantee**: for every `ε' > 0`, fixing
`α_thr = 1 + 1 / √2` and sufficiently small `δ > 0` yields a deterministic `(3 + 2√2 + ε')`
approximation on all streams `L` together with the prefix memory bound. -/
theorem submodular_th1_monotone_eps {ε' : ℝ} (hε' : 0 < ε') :
    (let α_thr : ℝ := 1 + 1 / Real.sqrt 2
    ∃ δ > 0, δ ≤ α_thr - 1 ∧
      ∀ [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ},
        TauCeti.IsSubmodular f → Monotone f → 0 ≤ f ∅ →
        ∀ {L : List α}, L.Nodup → (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) →
        let r₁ := M₁.rk {e | e ∈ L}
        let r₂ := M₂.rk {e | e ∈ L}
        let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
        let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true)
        let T := bestCommonIndep M₁ M₂ f st.mem
        T ⊆ st.mem ∧ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
        (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
          f I ≤ (3 + 2 * Real.sqrt 2 + ε') * f T) ∧
        (∀ m ≤ L.length,
          ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true) m).1.mem.card :
              ℝ) ≤
            (r₁ : ℝ) + r₂ +
              if min r₁ r₂ = 0 then 0 else
                (min r₁ r₂ : ℝ) * max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro α_thr
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hα_pos : 0 < α_thr := by dsimp only [α_thr]; positivity
  have hαm1 : α_thr - 1 = 1 / Real.sqrt 2 := by dsimp only [α_thr]; ring
  let c : ℝ := (3 + 2 * Real.sqrt 2) * α_thr
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := min (1 / Real.sqrt 2) (ε' / c)
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos hε' hc_pos)
  have hδα : δ ≤ 1 / Real.sqrt 2 := min_le_left _ _
  have hratio : (3 + 2 * Real.sqrt 2) * (1 + α_thr * δ) ≤ 3 + 2 * Real.sqrt 2 + ε' := by
    have hle : δ ≤ ε' / c := min_le_right _ _
    have hmul : c * δ ≤ ε' := (le_div_iff₀' hc_pos).mp hle
    calc
      (3 + 2 * Real.sqrt 2) * (1 + α_thr * δ) = 3 + 2 * Real.sqrt 2 + c * δ := by
        dsimp only [c]; ring
      _ ≤ 3 + 2 * Real.sqrt 2 + ε' := by linarith
  refine ⟨δ, hδ0, hαm1 ▸ hδα, ?_⟩
  intro _ M₁ M₂ f hf hf_mono hf0 L hNodup hLE
  obtain ⟨hT1, hT2, hT3, happrox, hmem⟩ :=
    submodular_th1_monotone_opt M₁ M₂ hf hf_mono hf0 hδ0 hδα hNodup hLE
  refine ⟨hT1, hT2, hT3, fun I hIL hI₁ hI₂ ↦ ?_, hmem⟩
  have hfT_nn : 0 ≤ f (bestCommonIndep M₁ M₂ f
      (submodularState M₁ M₂ f α_thr
        (((min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) / δ ^ 2 : ℝ) : WithTop ℝ)
        L (fun _ ↦ true)).mem) :=
    hf0.trans (hf_mono (Finset.empty_subset _))
  exact (happrox I hIL hI₁ hI₂).2.trans (mul_le_mul_of_nonneg_right hratio hfT_nn)

/-- **`[RankFinite]` non-monotone submodular semi-streaming guarantee**: runs with
`y₀ := min M₁.rank M₂.rank / δ²` and obtains the expected approximation ratios and global rank
memory bound. -/
theorem submodular_th1_nonmonotone_rank [DecidableEq α] (M₁ M₂ : Matroid α)
    [RankFinite M₁] [RankFinite M₂] {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf_nn : ∀ S : Finset α, 0 ≤ f S) {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ)
    (hδα : δ ≤ α_thr - 1) {L : List α} (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let y₀ : ℝ := (min M₁.rank M₂.rank : ℝ) / δ ^ 2
    let st := fun ω : Fin L.length → Bool ↦ submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    let T := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st ω).mem
    (∀ ω, T ω ⊆ (st ω).mem ∧ M₁.Indep (T ω : Set α) ∧ M₂.Indep (T ω : Set α)) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) *
          ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω) ∧
        f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + α_thr * δ) *
          ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T ω)) ∧
      (∀ ω : Fin L.length → Bool, ∀ m ≤ L.length,
        ((runSubmodularPrefix M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω m).1.mem.card : ℝ) ≤
          (M₁.rank : ℝ) + M₂.rank +
            if min M₁.rank M₂.rank = 0 then 0 else
              (min M₁.rank M₂.rank : ℝ) *
                max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr))) := by
  intro q hq0 hq1 y₀ st T
  have hr1 : M₁.rk {e | e ∈ L} ≤ M₁.rank := M₁.rk_le_rank _
  have hr2 : M₂.rk {e | e ∈ L} ≤ M₂.rank := M₂.rk_le_rank _
  have hr_div := rk_min_div_le_rank_min_div M₁ M₂ L δ
  have hdel := fun ω ↦ submodular_lem4_of_rank_le M₁ M₂ f hα hδ0 hδα hNodup hLE hr_div ω
  refine ⟨fun ω ↦ ⟨bestCommonIndep_subset _ _ _ _, bestCommonIndep_indep_left _ _ _ _,
      bestCommonIndep_indep_right _ _ _ _⟩, fun I hIL hI₁ hI₂ ↦
      submodular_nonmonotone_expect_of_del M₁ M₂ hf hf_nn hα hδ0.le rfl hq0 hq1 hNodup hLE
        hdel hIL hI₁ hI₂, fun ω m hm ↦ ?_⟩
  rw [← runLocalRatioTwo_submodularZeroWeight_prefix_eq M₁ M₂ f hα.le (y₀ : WithTop ℝ) hNodup ω
    m hm]
  by_cases hr0 : min M₁.rank M₂.rank = 0
  · simp only [hr0, ↓reduceIte, add_zero]
    have hy_le : y₀ ≤ α_thr - 1 := by
      dsimp only [y₀]; rw [← Nat.cast_min, hr0, Nat.cast_zero, zero_div]; linarith
    have hcard := semiStreaming_two_mem_card_le_prefix_of_le M₁ M₂
      (submodularZeroWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω) hα hy_le
      (List.take_prefix m L) hNodup hLE
    exact_mod_cast hcard.trans (add_le_add hr1 hr2)
  · simp only [hr0, ↓reduceIte]
    have hy_pos : 0 < y₀ := by
      have hpos : 0 < min M₁.rank M₂.rank := Nat.pos_of_ne_zero hr0
      dsimp only [y₀]; rw [← Nat.cast_min]
      exact div_pos (by exact_mod_cast hpos) (sq_pos_of_pos hδ0)
    have hmem := semiStreaming_two_mem_card_le_prefix M₁ M₂
      (submodularZeroWeight M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω) hα hy_pos
      (List.take_prefix m L) hNodup hLE
    have hB_nn : 0 ≤ max (0 : ℝ) (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) :=
      le_max_left 0 _
    have hadd : (M₁.rk {e | e ∈ L} : ℝ) + M₂.rk {e | e ∈ L} +
          (min (M₁.rk {e | e ∈ L}) (M₂.rk {e | e ∈ L}) : ℝ) *
            max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) ≤
        (M₁.rank : ℝ) + M₂.rank +
          (min M₁.rank M₂.rank : ℝ) *
            max 0 (1 + Real.log (y₀ / (α_thr - 1)) / Real.log α_thr) :=
      add_le_add (add_le_add (Nat.cast_le.mpr hr1) (Nat.cast_le.mpr hr2))
        (mul_le_mul_of_nonneg_right
          (le_min ((min_le_left _ _).trans (Nat.cast_le.mpr hr1))
            ((min_le_right _ _).trans (Nat.cast_le.mpr hr2))) hB_nn)
    exact hmem.trans hadd

/-- **`[RankFinite]` deterministic monotone submodular semi-streaming guarantee**: runs with
`y₀ := min M₁.rank M₂.rank / δ²` and `q = 1`. -/
theorem submodular_th1_monotone_det_rank [DecidableEq α] (M₁ M₂ : Matroid α)
    [RankFinite M₁] [RankFinite M₂] {f : Finset α → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf_mono : Monotone f) (hf0 : 0 ≤ f ∅) {α_thr δ : ℝ} (hα : 1 < α_thr) (hδ0 : 0 < δ)
    (hδα : δ ≤ α_thr - 1) {L : List α} (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let y₀ : ℝ := (min M₁.rank M₂.rank : ℝ) / δ ^ 2
    let st := submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L (fun _ ↦ true)
    let T := bestCommonIndep M₁ M₂ f st.mem
    T ⊆ st.mem ∧ M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + (α_thr / (α_thr - 1)) * δ ^ 2) * f T ∧
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + α_thr * δ) * f T)) := by
  have hr_div := rk_min_div_le_rank_min_div M₁ M₂ L δ
  have hdel := submodular_lem4_of_rank_le M₁ M₂ f hα hδ0 hδα hNodup hLE hr_div (fun _ ↦ true)
  exact submodular_monotone_det_of_del M₁ M₂ hf hf_mono hf0 hα hδ0.le hNodup hLE hdel

/-- **Deletion-free `y = ⊤` approximation ratios**: without element deletion (`y = ⊤`, so
`st.mem = st.accepted`), the randomized submodular local-ratio procedure achieves expected
approximation factor `(4α² - 1) / (2α - 2)` in the non-monotone case (`4 + 2√3` at
`α_thr = 1 + √3 / 2`) and deterministic factor `2α + α / (α - 1)` in the monotone case (`3 + 2√2`
at `α_thr = 1 + 1 / √2`). -/
theorem submodular_th1_no_deletion [DecidableEq α] (M₁ M₂ : Matroid α) {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (hf_nn : ∀ S : Finset α, 0 ≤ f S)
    {α_thr : ℝ} (hα : 1 < α_thr) {L : List α} (hNodup : L.Nodup)
    (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    (let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    (∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
      f I ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) *
        ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal *
          f (bestCommonIndep M₁ M₂ f (submodularState M₁ M₂ f α_thr ⊤ L ω).mem)) ∧
    (Monotone f →
      ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        f I ≤ (2 * α_thr + α_thr / (α_thr - 1)) *
          f (bestCommonIndep M₁ M₂ f (submodularState M₁ M₂ f α_thr ⊤ L (fun _ ↦ true)).mem))) := by
  intro q hq0 hq1
  have hmem_top : ∀ ω : Fin L.length → Bool,
      (submodularState M₁ M₂ f α_thr ⊤ L ω).mem =
        (submodularState M₁ M₂ f α_thr ⊤ L ω).accepted := fun ω ↦ by
    let M := twoMatroids M₁ M₂
    have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
      fin_cases i
      · exact (hLE e he).1
      · exact (hLE e he).2
    have hsim := runLocalRatioTwo_submodularZeroWeight_eq M₁ M₂ f hα.le ⊤ hNodup ω
    have htop := (runLocalRatio_eq_y_top M
      (submodularZeroWeight M₁ M₂ f α_thr ⊤ L ω) hα.le ⊤ hNodup hLE').2.2.1
    rw [← runLocalRatioTwo_def, hsim] at htop
    exact htop
  have hdel : ∀ ω : Fin L.length → Bool,
      ∑ x ∈ (submodularState M₁ M₂ f α_thr ⊤ L ω).accepted,
          (submodularState M₁ M₂ f α_thr ⊤ L ω).gain x ≤
        1 * ∑ x ∈ (submodularState M₁ M₂ f α_thr ⊤ L ω).mem,
          (submodularState M₁ M₂ f α_thr ⊤ L ω).gain x := fun ω ↦ by
    rw [hmem_top ω, one_mul]
  refine ⟨fun I hIL hI₁ hI₂ ↦ ?_, fun hf_mono I hIL hI₁ hI₂ ↦ ?_⟩
  · have h1mq_pos : 0 < 1 - q := by
      dsimp only [q]
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hbfns := submodular_expect_union_accepted_ge M₁ M₂ hf hf_nn (α_thr := α_thr) (by linarith)
      ⊤ hNodup hq0 hq1 I
    have hbd := submodular_expect_union_accepted_le_of_del M₁ M₂ hf (hf_nn ∅) hα le_rfl ⊤
      hNodup hLE hq0 hq1 (Or.inl rfl) hdel hIL hI₁ hI₂
    rw [mul_one] at hbd
    have h1 := (le_div_iff₀' h1mq_pos).mpr (hbfns.trans hbd)
    rwa [← div_mul_eq_mul_div, submodular_nonmonotone_ratio_algebra hα] at h1
  · have hmono_I : f I ≤
        f (I ∪ (submodularState M₁ M₂ f α_thr ⊤ L (fun _ ↦ true)).accepted) :=
      hf_mono Finset.subset_union_left
    have hbd := submodular_det_union_accepted_le_of_del M₁ M₂ hf (hf_nn ∅) hα le_rfl ⊤
      hNodup hLE (hdel (fun _ ↦ true)) hIL hI₁ hI₂
    rw [mul_one] at hbd
    exact hmono_I.trans hbd

end MainSubmodularTheorems

section Witness

/-- Unconditional non-degenerate non-vacuity witness on `Fin 2` (`M₁ = M₂ = freeOn Set.univ`,
`L = [0, 1]`, `α_thr = 2`, `δ = 1`, non-monotone cut function
`f S = if S = {0} ∨ S = {1} then 1 else 0`, and monotone function `g S = (S.card : ℝ)`) witnessing
both `Papers.arxiv_2102_04348.submodular_th1_nonmonotone` and
`Papers.arxiv_2102_04348.submodular_th1_monotone` with strictly positive expected objectives. -/
theorem exists_submodular_th1_nontrivial_witness :
    let M₁ : Matroid (Fin 2) := freeOn Set.univ
    let M₂ : Matroid (Fin 2) := freeOn Set.univ
    let L : List (Fin 2) := [0, 1]
    let α_thr : ℝ := 2
    let δ : ℝ := 1
    let f : Finset (Fin 2) → ℝ := fun S ↦ if S = {0} ∨ S = {1} then 1 else 0
    let g : Finset (Fin 2) → ℝ := fun S ↦ (S.card : ℝ)
    let q : ℝ := 1 / (2 * α_thr + 1)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by norm_num [q, α_thr]
    let r₁ := M₁.rk {e | e ∈ L}
    let r₂ := M₂.rk {e | e ∈ L}
    let y₀ : ℝ := (min r₁ r₂ : ℝ) / δ ^ 2
    let st_f := fun ω : Fin L.length → Bool ↦
      submodularState M₁ M₂ f α_thr (y₀ : WithTop ℝ) L ω
    let T_f := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ f (st_f ω).mem
    let st_g := fun ω : Fin L.length → Bool ↦
      submodularState M₁ M₂ g α_thr (y₀ : WithTop ℝ) L ω
    let T_g := fun ω : Fin L.length → Bool ↦ bestCommonIndep M₁ M₂ g (st_g ω).mem
    TauCeti.IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ ¬ Monotone f ∧
      TauCeti.IsSubmodular g ∧ Monotone g ∧ 0 ≤ g ∅ ∧
      1 < α_thr ∧ 0 < δ ∧ δ ≤ α_thr - 1 ∧
      L.Nodup ∧ (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) ∧
      (∀ ω, T_f ω ⊆ (st_f ω).mem ∧ M₁.Indep (T_f ω : Set (Fin 2)) ∧
        M₂.Indep (T_f ω : Set (Fin 2))) ∧
      (∀ ω, T_g ω ⊆ (st_g ω).mem ∧ M₁.Indep (T_g ω : Set (Fin 2)) ∧
        M₂.Indep (T_g ω : Set (Fin 2))) ∧
      0 < ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L hq0 hq1 ω).toReal * f (T_f ω) ∧
      0 < ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L zero_le_one le_rfl ω).toReal * g (T_g ω) := by
  intro M₁ M₂ L α_thr δ f g q hq0 hq1 r₁ r₂ y₀ st_f T_f st_g T_g
  let f0 : Finset (Fin 2) → ℕ := fun S ↦ if S = {0} ∨ S = {1} then 1 else 0
  have hf_eq : f = fun S ↦ (f0 S : ℝ) := funext fun S ↦ by
    dsimp only [f, f0]; split_ifs <;> norm_num
  have hf0_sub : ∀ A B : Finset (Fin 2), f0 (A ⊔ B) + f0 (A ⊓ B) ≤ f0 A + f0 B := by
    dsimp only [f0]; decide
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro A B; rw [hf_eq]; dsimp only; exact_mod_cast hf0_sub A B
  have hf_nn : ∀ S, 0 ≤ f S := fun S ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hf_0 : f {0} = 1 := by
    dsimp only [f]; split_ifs with hc; exacts [rfl, absurd (Or.inl rfl) hc]
  have hf_nonmono : ¬ Monotone f := fun h ↦ by
    have hf01 : f {0, 1} = 0 := by
      dsimp only [f]; split_ifs with hc; exacts [absurd hc (by decide), rfl]
    have hle := h (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})
    linarith
  have hg_sub : TauCeti.IsSubmodular g := by
    have hsum : g = fun S : Finset (Fin 2) ↦ ∑ _i ∈ S, (1 : ℝ) := by funext S; simp [g]
    rw [hsum]; exact TauCeti.isSubmodular_finsetSum fun _ ↦ (1 : ℝ)
  have hg_mono : Monotone g := fun _ _ hAB ↦ Nat.cast_le.mpr (Finset.card_le_card hAB)
  have hg0 : 0 ≤ g ∅ := by simp [g]
  have hα : 1 < α_thr := by norm_num [α_thr]
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδα : δ ≤ α_thr - 1 := by norm_num [α_thr, δ]
  have hNodup : L.Nodup := by dsimp only [L]; decide
  have hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E := fun e _ ↦
    ⟨by dsimp only [M₁]; rw [freeOn_ground]; exact mem_univ e,
      by dsimp only [M₂]; rw [freeOn_ground]; exact mem_univ e⟩
  have hnm := submodular_th1_nonmonotone M₁ M₂ hf_sub hf_nn hα hδ0 hδα hNodup hLE
  have hm := submodular_th1_monotone M₁ M₂ hg_sub hg_mono hg0 hα hδ0 hδα hNodup hLE
  have hbd_f := (hnm.2.1 {0} (by dsimp only [L]; decide)
    (by dsimp only [M₁]; rw [freeOn_indep_iff]; exact subset_univ _)
    (by dsimp only [M₂]; rw [freeOn_indep_iff]; exact subset_univ _)).2
  have hc_f : ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + α_thr * δ) = 45 / 2 := by
    norm_num [α_thr, δ]
  have hpos_f : 0 < ∑ ω : Fin L.length → Bool,
      (submodularCoinPMF L hq0 hq1 ω).toReal * f (T_f ω) := by
    change f {0} ≤ ((4 * α_thr ^ 2 - 1) / (2 * α_thr - 2)) * (1 + α_thr * δ) *
      ∑ ω : Fin L.length → Bool, (submodularCoinPMF L hq0 hq1 ω).toReal * f (T_f ω) at hbd_f
    rw [hf_0, hc_f] at hbd_f
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 45 / 2)).mp
      (lt_of_lt_of_le zero_lt_one hbd_f)
  have hbd_g := (hm.2.1 {0, 1} (by dsimp only [L]; decide)
    (by dsimp only [M₁]; rw [freeOn_indep_iff]; exact subset_univ _)
    (by dsimp only [M₂]; rw [freeOn_indep_iff]; exact subset_univ _)).2
  have hg01 : g {0, 1} = 2 := by simp [g]
  have hc_g : (2 * α_thr + α_thr / (α_thr - 1)) * (1 + α_thr * δ) = 18 := by
    norm_num [α_thr, δ]
  have hpos_g : 0 < ∑ ω : Fin L.length → Bool,
      (submodularCoinPMF L zero_le_one le_rfl ω).toReal * g (T_g ω) := by
    change g {0, 1} ≤ (2 * α_thr + α_thr / (α_thr - 1)) * (1 + α_thr * δ) *
      ∑ ω : Fin L.length → Bool,
        (submodularCoinPMF L zero_le_one le_rfl ω).toReal * g (T_g ω) at hbd_g
    rw [hg01, hc_g] at hbd_g
    exact (mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 18)).mp
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hbd_g)
  exact ⟨hf_sub, hf_nn, hf_nonmono, hg_sub, hg_mono, hg0, hα, hδ0, hδα, hNodup, hLE,
    hnm.1, hm.1, hpos_f, hpos_g⟩

end Witness

end Papers.arxiv_2102_04348
