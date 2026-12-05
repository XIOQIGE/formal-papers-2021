module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08785.SafeRoundingII

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Termination of Clamped `SR-SII`/`SR-III` and Discrepancy Counterexamples

Formalizes guaranteed finite termination of unit-clamped safely-rounded interval iteration
(`alg:SII`, `main.tex:567-598`) together with two formal counterexamples witnessing the literal
algorithm discrepancies in `alg:SII` (`main.tex:567-598`): the degenerate return `[l(s_I), l(s_I)]`
at `alg:SII:Return` (`main.tex:597`) and nontermination of literal unclamped `SR-SII` via a
period-2 oscillation in IEEE 754 `binary64`.

## Main definitions

* `NonTermState`, `nonTermMDP`: 7-state DTMC witnessing nontermination of unclamped `SR-SII` in
  IEEE 754 `binary64`.

## Main results

* `MDP.srSII_clamped_terminates`, `MDP.srIII_clamped_terminates`: unit-clamping upper updates to
  `[0, 1]` restores antitonicity and guarantees finite termination (`chg = false`) on every finite
  MDP and every `FloatFormat`.
* `alg_sii_literal_return_counterexample`: refutes the literal `[l(s_I), l(s_I)]` return in
  `alg:SII:Return` (`main.tex:597`).
* `nonTermMDP_optReachProb`: exact reachability probability `1/3` on all transient states of
  `nonTermMDP`.
* `srSII_unclamped_binary64_nontermination`: proves literal unclamped `SR-SII` enters a period-2
  oscillation (`chg = true`, upward-rounded relative error `≥ 2 > ε`) on `nonTermMDP` in
  `binary64` (`main.tex:567-598`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_08785

namespace MDP

variable {S : Type*} [Fintype S]

/-! ### Guaranteed Finite Termination of Clamped `SR-SII` / `SR-III` -/

private theorem srLowerOp_rep_unit (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir)
    {v : S → ExtVal} (hv : ∀ s, ∃ q, v s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1)
    (s : S) :
    ∃ r : ℚ, M.srLowerOp fmt mode suppOrder G opt v s = .fin r ∧
      fmt.IsRepresentable r ∧ 0 ≤ r ∧ r ≤ 1 := by
  have hv₀ : ∀ u, .fin 0 ≤ v u := fun u => by
    obtain ⟨q, hq, _, hq₀, _⟩ := hv u; rw [hq]; exact (ExtVal.fin_le_fin_iff _ _).mpr hq₀
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.srLowerOp_of_mem_zero fmt mode suppOrder G opt v h0]; exact hv s
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.srLowerOp_of_mem_one fmt mode suppOrder G opt v h1]; exact hv s
    · rw [M.srLowerOp_of_notMem fmt mode suppOrder G opt v h0 h1]
      obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtn suppOrder opt v s
      have hnn := M.fpTransBellman_nonneg_rtn fmt mode suppOrder opt hv₀ s
      have hle1_er : (M.fpTransBellman fmt mode .rtn suppOrder opt v s).toEReal ≤ (1 : EReal) := by
        rw [← hμ]
        have h1 := fpExpect_rtn_le_expect fmt mode (hnodup μ) μ hv₀ (fun _ => zero_le_one)
          (w := fun _ => (1 : ℝ)) (fun u => by
            obtain ⟨q, hq, _, _, hq1⟩ := hv u
            rw [hq, ExtVal.toEReal_fin]
            exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hq1))
        rwa [μ.expect_const 1] at h1
      obtain ⟨r, hr, hr₀, hr1⟩ := extVal_fin_of_le_real hnn hle1_er
      have hrep : fmt.IsRepresentable r :=
        fpExpect_rtn_isRepresentable fmt mode (suppOrder μ) μ (hμ.trans hr)
      exact ⟨r, hr, hrep, hr₀, by exact_mod_cast hr1⟩

private theorem srUpperOp_clamped_rep_unit (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    {v : S → ExtVal} (hv : ∀ s, ∃ q, v s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1)
    (s : S) :
    ∃ r : ℚ, M.srUpperOp fmt mode true suppOrder G opt v s = .fin r ∧
      fmt.IsRepresentable r ∧ 0 ≤ r ∧ r ≤ 1 := by
  have hv₀ : ∀ u, .fin 0 ≤ v u := fun u => by
    obtain ⟨q, hq, _, hq₀, _⟩ := hv u; rw [hq]; exact (ExtVal.fin_le_fin_iff _ _).mpr hq₀
  by_cases h0 : s ∈ M.probZeroStates G opt
  · rw [M.srUpperOp_of_mem_zero fmt mode true suppOrder G opt v h0]; exact hv s
  · by_cases h1 : s ∈ M.probOneStates G opt
    · rw [M.srUpperOp_of_mem_one fmt mode true suppOrder G opt v h1]; exact hv s
    · rw [M.srUpperOp_of_notMem_true fmt mode suppOrder G opt v h0 h1]
      have hnn := M.fpTransBellman_nonneg_rtp fmt mode suppOrder opt hv₀ s
      obtain ⟨μ, _, hμ⟩ := M.exists_trans_eq_fpTransBellman fmt mode .rtp suppOrder opt v s
      cases hraw : M.fpTransBellman fmt mode .rtp suppOrder opt v s with
      | negInf => rw [hraw] at hnn; exact (ExtVal.not_fin_le_negInf 0 hnn).elim
      | posInf =>
        rw [min_eq_left (ExtVal.le_posInf _)]
        exact ⟨1, rfl, fmt.one_isRepresentable, by norm_num, le_rfl⟩
      | fin r =>
        rw [hraw] at hnn hμ
        rw [ExtVal.fin_le_fin_iff] at hnn
        by_cases hr1 : 1 ≤ r
        · rw [min_eq_left ((ExtVal.fin_le_fin_iff 1 r).mpr hr1)]
          exact ⟨1, rfl, fmt.one_isRepresentable, by norm_num, le_rfl⟩
        · push Not at hr1
          rw [min_eq_right ((ExtVal.fin_le_fin_iff r 1).mpr hr1.le)]
          exact ⟨r, rfl, fpExpect_rtp_isRepresentable fmt mode (suppOrder μ) μ hμ, hnn, hr1.le⟩

private theorem foldl_srLower_mono_step (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v : S → ExtVal}
    (hv : ∀ s, ∃ q, v s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1)
    (hpost : ∀ s, v s ≤ M.srLowerOp fmt mode suppOrder G opt v s) :
    let res := order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) (v, false)
    (∀ s, ∃ q, res.1 s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1) ∧
    (∀ s, res.1 s ≤ M.srLowerOp fmt mode suppOrder G opt res.1 s) ∧
    (∀ s, v s ≤ res.1 s) ∧
    (res.2 = true → ∃ s, v s < res.1 s) := by
  induction order generalizing v with
  | nil => exact ⟨hv, hpost, fun _ => le_rfl, by simp⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have hv₀ : ∀ u, .fin 0 ≤ v u := fun u => by
      obtain ⟨q, hq, _, hq₀, _⟩ := hv u; rw [hq]; exact (ExtVal.fin_le_fin_iff _ _).mpr hq₀
    set opL := M.srLowerOp fmt mode suppOrder G opt
    let v₁ := (srUpdateVec opL (v, false) a).1
    let b₁ := (srUpdateVec opL (v, false) a).2
    have hv₁_ge : ∀ s, v s ≤ v₁ s := by
      intro s
      by_cases hsa : s = a
      · subst hsa
        rw [show v₁ s = opL v s from srUpdateVec_fst_self opL (v, false) s]
        exact hpost s
      · rw [show v₁ s = v s from srUpdateVec_fst_of_ne opL (v, false) hsa]
        exact le_rfl
    have hv₁_rep : ∀ s, ∃ q, v₁ s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1 := by
      intro s
      by_cases hsa : s = a
      · subst hsa
        rw [show v₁ s = opL v s from srUpdateVec_fst_self opL (v, false) s]
        exact M.srLowerOp_rep_unit fmt mode hnodup G opt hv s
      · rw [show v₁ s = v s from srUpdateVec_fst_of_ne opL (v, false) hsa]
        exact hv s
    have hv₁_post : ∀ s, v₁ s ≤ opL v₁ s := by
      intro s
      by_cases hsa : s = a
      · subst hsa
        rw [show v₁ s = opL v s from srUpdateVec_fst_self opL (v, false) s]
        exact M.srLowerOp_mono fmt mode suppOrder G opt hv₀ hv₁_ge s
      · rw [show v₁ s = v s from srUpdateVec_fst_of_ne opL (v, false) hsa]
        exact le_trans (hpost s) (M.srLowerOp_mono fmt mode suppOrder G opt hv₀ hv₁_ge s)
    obtain ⟨hrep2, hpost2, hge2, hstrict2⟩ := ih hv₁_rep hv₁_post
    have hfold := foldl_srUpdateVec_or opL rest v₁ b₁
    have hfst : (rest.foldl (srUpdateVec opL) (v₁, b₁)).1 =
        (rest.foldl (srUpdateVec opL) (v₁, false)).1 := by
      simpa using congrArg Prod.fst hfold
    have hsnd : (rest.foldl (srUpdateVec opL) (v₁, b₁)).2 =
        (b₁ || (rest.foldl (srUpdateVec opL) (v₁, false)).2) := by
      simpa using congrArg Prod.snd hfold
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s; change ∃ q, (rest.foldl _ (v₁, b₁)).1 s = .fin q ∧ _; rw [hfst]; exact hrep2 s
    · intro s; change (rest.foldl _ (v₁, b₁)).1 s ≤ _; rw [hfst]; exact hpost2 s
    · intro s; change v s ≤ (rest.foldl _ (v₁, b₁)).1 s; rw [hfst]
      exact le_trans (hv₁_ge s) (hge2 s)
    · intro hchg
      change (rest.foldl _ (v₁, b₁)).2 = true at hchg
      rw [hsnd, Bool.or_eq_true] at hchg
      rcases hchg with hb1 | hrest
      · refine ⟨a, ?_⟩
        change v a < (rest.foldl _ (v₁, b₁)).1 a
        rw [hfst]
        have hne : opL v a ≠ v a := by
          have hb1' : b₁ = decide (opL v a ≠ v a) := by
            simpa [b₁] using srUpdateVec_snd opL (v, false) a
          rw [hb1', decide_eq_true_iff] at hb1
          exact hb1
        have hv1a : v₁ a = opL v a := srUpdateVec_fst_self opL (v, false) a
        have hlt : v a < v₁ a := by
          rw [hv1a]
          exact lt_of_le_of_ne (hpost a) hne.symm
        exact lt_of_lt_of_le hlt (hge2 a)
      · obtain ⟨s, hs⟩ := hstrict2 hrest
        refine ⟨s, ?_⟩
        change v s < (rest.foldl _ (v₁, b₁)).1 s
        rw [hfst]
        exact lt_of_le_of_lt (hv₁_ge s) hs

private theorem foldl_srUpper_clamped_mono_step (fmt : FloatFormat) (mode : MulAddMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S)
    {v : S → ExtVal}
    (hv : ∀ s, ∃ q, v s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1)
    (hpre : ∀ s, M.srUpperOp fmt mode true suppOrder G opt v s ≤ v s) :
    let res := order.foldl (srUpdateVec (M.srUpperOp fmt mode true suppOrder G opt)) (v, false)
    (∀ s, ∃ q, res.1 s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1) ∧
    (∀ s, M.srUpperOp fmt mode true suppOrder G opt res.1 s ≤ res.1 s) ∧
    (∀ s, res.1 s ≤ v s) ∧
    (res.2 = true → ∃ s, res.1 s < v s) := by
  induction order generalizing v with
  | nil => exact ⟨hv, hpre, fun _ => le_rfl, by simp⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    set opU := M.srUpperOp fmt mode true suppOrder G opt
    let v₁ := (srUpdateVec opU (v, false) a).1
    let b₁ := (srUpdateVec opU (v, false) a).2
    have hv₁_le : ∀ s, v₁ s ≤ v s := by
      intro s
      by_cases hsa : s = a
      · subst hsa; rw [show v₁ s = opU v s from srUpdateVec_fst_self opU (v, false) s]; exact hpre s
      · rw [show v₁ s = v s from srUpdateVec_fst_of_ne opU (v, false) hsa]
        exact le_rfl
    have hv₁_rep : ∀ s, ∃ q, v₁ s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1 := by
      intro s
      by_cases hsa : s = a
      · subst hsa
        rw [show v₁ s = opU v s from srUpdateVec_fst_self opU (v, false) s]
        exact M.srUpperOp_clamped_rep_unit fmt mode suppOrder G opt hv s
      · rw [show v₁ s = v s from srUpdateVec_fst_of_ne opU (v, false) hsa]
        exact hv s
    have hv₁₀ : ∀ u, .fin 0 ≤ v₁ u := fun u => by
      obtain ⟨q, hq, _, hq₀, _⟩ := hv₁_rep u; rw [hq]; exact (ExtVal.fin_le_fin_iff _ _).mpr hq₀
    have hv₁_pre : ∀ s, opU v₁ s ≤ v₁ s := by
      intro s
      by_cases hsa : s = a
      · subst hsa
        rw [show v₁ s = opU v s from srUpdateVec_fst_self opU (v, false) s]
        exact M.srUpperOp_mono fmt mode true suppOrder G opt hv₁₀ hv₁_le s
      · rw [show v₁ s = v s from srUpdateVec_fst_of_ne opU (v, false) hsa]
        exact le_trans (M.srUpperOp_mono fmt mode true suppOrder G opt hv₁₀ hv₁_le s) (hpre s)
    obtain ⟨hrep2, hpre2, hle2, hstrict2⟩ := ih hv₁_rep hv₁_pre
    have hfold := foldl_srUpdateVec_or opU rest v₁ b₁
    have hfst : (rest.foldl (srUpdateVec opU) (v₁, b₁)).1 =
        (rest.foldl (srUpdateVec opU) (v₁, false)).1 := by
      simpa using congrArg Prod.fst hfold
    have hsnd : (rest.foldl (srUpdateVec opU) (v₁, b₁)).2 =
        (b₁ || (rest.foldl (srUpdateVec opU) (v₁, false)).2) := by
      simpa using congrArg Prod.snd hfold
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s; change ∃ q, (rest.foldl _ (v₁, b₁)).1 s = .fin q ∧ _; rw [hfst]; exact hrep2 s
    · intro s; change opU (rest.foldl _ (v₁, b₁)).1 s ≤ _; rw [hfst]; exact hpre2 s
    · intro s; change (rest.foldl _ (v₁, b₁)).1 s ≤ v s; rw [hfst]
      exact le_trans (hle2 s) (hv₁_le s)
    · intro hchg
      change (rest.foldl _ (v₁, b₁)).2 = true at hchg
      rw [hsnd, Bool.or_eq_true] at hchg
      rcases hchg with hb1 | hrest
      · refine ⟨a, ?_⟩
        change (rest.foldl _ (v₁, b₁)).1 a < v a
        rw [hfst]
        have hne : opU v a ≠ v a := by
          have hb1' : b₁ = decide (opU v a ≠ v a) := by
            simpa [b₁] using srUpdateVec_snd opU (v, false) a
          rw [hb1', decide_eq_true_iff] at hb1
          exact hb1
        have hv1a : v₁ a = opU v a := srUpdateVec_fst_self opU (v, false) a
        have hlt : v₁ a < v a := by
          rw [hv1a]
          exact lt_of_le_of_ne (hpre a) hne
        exact lt_of_le_of_lt (hle2 a) hlt
      · obtain ⟨s, hs⟩ := hstrict2 hrest
        refine ⟨s, ?_⟩
        change (rest.foldl _ (v₁, b₁)).1 s < v s
        rw [hfst]
        exact lt_of_lt_of_le hs (hv₁_le s)

private theorem srSII_clamped_inv (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) (k : ℕ) :
    let st := M.srSII fmt mode true suppOrder G opt order k
    (∀ s, ∃ q, st.lower s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1) ∧
    (∀ s, st.lower s ≤ M.srLowerOp fmt mode suppOrder G opt st.lower s) ∧
    (∀ s, ∃ q, st.upper s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1) ∧
    (∀ s, M.srUpperOp fmt mode true suppOrder G opt st.upper s ≤ st.upper s) := by
  let st : ℕ → SRState S := M.srSII fmt mode true suppOrder G opt order
  change (∀ s, ∃ q, (st k).lower s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1) ∧
    (∀ s, (st k).lower s ≤ M.srLowerOp fmt mode suppOrder G opt (st k).lower s) ∧
    (∀ s, ∃ q, (st k).upper s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1) ∧
    (∀ s, M.srUpperOp fmt mode true suppOrder G opt (st k).upper s ≤ (st k).upper s)
  induction k with
  | zero =>
    have hl_rep : ∀ s, ∃ q, (st 0).lower s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1 := by
      intro s
      by_cases hs : s ∈ M.probOneStates G opt
      · exact ⟨1, by rw [show (st 0).lower s = .fin (M.iiInitLower G opt s) from
            M.srSII_zero_lower fmt mode true suppOrder G opt order s,
            M.iiInitLower_of_mem G opt hs],
          fmt.one_isRepresentable, by norm_num, le_rfl⟩
      · exact ⟨0, by rw [show (st 0).lower s = .fin (M.iiInitLower G opt s) from
            M.srSII_zero_lower fmt mode true suppOrder G opt order s,
            M.iiInitLower_of_notMem G opt hs],
          fmt.zero_isRepresentable, le_rfl, by norm_num⟩
    have hu_rep : ∀ s, ∃ q, (st 0).upper s = .fin q ∧ fmt.IsRepresentable q ∧ 0 ≤ q ∧ q ≤ 1 := by
      intro s
      by_cases hs : s ∈ M.probZeroStates G opt
      · exact ⟨0, by rw [show (st 0).upper s = .fin (M.iiInitUpper G opt s) from
            M.srSII_zero_upper fmt mode true suppOrder G opt order s,
            M.iiInitUpper_of_mem G opt hs],
          fmt.zero_isRepresentable, le_rfl, by norm_num⟩
      · exact ⟨1, by rw [show (st 0).upper s = .fin (M.iiInitUpper G opt s) from
            M.srSII_zero_upper fmt mode true suppOrder G opt order s,
            M.iiInitUpper_of_notMem G opt hs],
          fmt.one_isRepresentable, by norm_num, le_rfl⟩
    refine ⟨hl_rep, fun s => ?_, hu_rep, fun s => ?_⟩
    · by_cases h0 : s ∈ M.probZeroStates G opt
      · rw [M.srLowerOp_of_mem_zero fmt mode suppOrder G opt _ h0]; exact le_rfl
      · by_cases h1 : s ∈ M.probOneStates G opt
        · rw [M.srLowerOp_of_mem_one fmt mode suppOrder G opt _ h1]; exact le_rfl
        · rw [M.srLowerOp_of_notMem fmt mode suppOrder G opt _ h0 h1]
          have hz : (st 0).lower s = .fin 0 := by
            rw [show (st 0).lower s = .fin (M.iiInitLower G opt s) from
              M.srSII_zero_lower fmt mode true suppOrder G opt order s,
              M.iiInitLower_of_notMem G opt h1]
          rw [hz]
          refine M.fpTransBellman_nonneg_rtn fmt mode suppOrder opt (fun u => ?_) s
          obtain ⟨q, hq, _, hq₀, _⟩ := hl_rep u
          rw [hq]
          exact (ExtVal.fin_le_fin_iff _ _).mpr hq₀
    · by_cases h0 : s ∈ M.probZeroStates G opt
      · rw [M.srUpperOp_of_mem_zero fmt mode true suppOrder G opt _ h0]; exact le_rfl
      · by_cases h1 : s ∈ M.probOneStates G opt
        · rw [M.srUpperOp_of_mem_one fmt mode true suppOrder G opt _ h1]; exact le_rfl
        · rw [M.srUpperOp_of_notMem_true fmt mode suppOrder G opt _ h0 h1]
          have hone : (st 0).upper s = .fin 1 := by
            rw [show (st 0).upper s = .fin (M.iiInitUpper G opt s) from
              M.srSII_zero_upper fmt mode true suppOrder G opt order s,
              M.iiInitUpper_of_notMem G opt h0]
          rw [hone]
          exact min_le_left _ _
  | succ k ih =>
    obtain ⟨hlr, hlp, hur, hup⟩ := ih
    have hL := M.foldl_srLower_mono_step fmt mode hnodup G opt order hlr hlp
    have hU := M.foldl_srUpper_clamped_mono_step fmt mode suppOrder G opt order hur hup
    have hfoldU := foldl_srUpdateVec_or (M.srUpperOp fmt mode true suppOrder G opt) order
      (st k).upper
      (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) ((st k).lower, false)).2
    have hL_eq : (st (k + 1)).lower =
        (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
          ((st k).lower, false)).1 := M.srSII_succ_lower fmt mode true suppOrder G opt order k
    have hU_eq : (st (k + 1)).upper =
        (order.foldl (srUpdateVec (M.srUpperOp fmt mode true suppOrder G opt))
          ((st k).upper, false)).1 := by
      rw [show (st (k + 1)).upper = _ from
        M.srSII_succ_upper fmt mode true suppOrder G opt order k]
      simpa using congrArg Prod.fst hfoldU
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hL_eq]; exact hL.1
    · rw [hL_eq]; exact hL.2.1
    · rw [hU_eq]; exact hU.1
    · rw [hU_eq]; exact hU.2.1

/-- Every iterate of unit-clamped `SR-SII` stores finite representable rationals in `[0, 1]`. -/
theorem srSII_clamped_rep (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) (k : ℕ) (s : S) :
    (∃ lq, (M.srSII fmt mode true suppOrder G opt order k).lower s = .fin lq ∧
      fmt.IsRepresentable lq ∧ 0 ≤ lq ∧ lq ≤ 1) ∧
    (∃ uq, (M.srSII fmt mode true suppOrder G opt order k).upper s = .fin uq ∧
      fmt.IsRepresentable uq ∧ 0 ≤ uq ∧ uq ≤ 1) := by
  obtain ⟨hlr, _, hur, _⟩ := M.srSII_clamped_inv fmt mode hnodup G opt order k
  exact ⟨hlr s, hur s⟩

/-- Guaranteed finite termination of unit-clamped `SR-SII` (`alg:SII`, `main.tex:567-598`):
clamping upper updates to `[0, 1]` makes `l` monotonically increasing and `u` monotonically
decreasing inside the finite representable grid `fmt.representableFinset`, so an effective
fixpoint (`chg = false`) is reached in finitely many sweeps on every finite MDP and every
`FloatFormat`. -/
theorem srSII_clamped_terminates (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) :
    ∃ k : ℕ, (M.srSII fmt mode true suppOrder G opt order (k + 1)).chg = false := by
  let st : ℕ → SRState S := M.srSII fmt mode true suppOrder G opt order
  have hinv := fun k => M.srSII_clamped_inv fmt mode hnodup G opt order k
  let pot (x : SRState S) : ℕ :=
    (∑ s : S, (fmt.representableFinset.filter (fun r => x.lower s < .fin r)).card) +
    (∑ s : S, (fmt.representableFinset.filter (fun r => .fin r < x.upper s)).card)
  have hdec : ∀ k, (st (k + 1)).chg = true → pot (st (k + 1)) < pot (st k) := by
    intro k hchg
    obtain ⟨hlr, hlp, hur, hup⟩ := hinv k
    have hL := M.foldl_srLower_mono_step fmt mode hnodup G opt order hlr hlp
    have hU := M.foldl_srUpper_clamped_mono_step fmt mode suppOrder G opt order hur hup
    have hfoldU := foldl_srUpdateVec_or (M.srUpperOp fmt mode true suppOrder G opt) order
      (st k).upper
      (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) ((st k).lower, false)).2
    have hL_eq : (st (k + 1)).lower =
        (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
          ((st k).lower, false)).1 := M.srSII_succ_lower fmt mode true suppOrder G opt order k
    have hU_eq : (st (k + 1)).upper =
        (order.foldl (srUpdateVec (M.srUpperOp fmt mode true suppOrder G opt))
          ((st k).upper, false)).1 := by
      rw [show (st (k + 1)).upper = _ from M.srSII_succ_upper fmt mode true suppOrder G opt order k]
      simpa using congrArg Prod.fst hfoldU
    have hL_le : ∀ s, (st k).lower s ≤ (st (k + 1)).lower s := by rw [hL_eq]; exact hL.2.2.1
    have hU_le : ∀ s, (st (k + 1)).upper s ≤ (st k).upper s := by rw [hU_eq]; exact hU.2.2.1
    have hsumL_le : ∀ s,
        (fmt.representableFinset.filter (fun r => (st (k + 1)).lower s < .fin r)).card ≤
        (fmt.representableFinset.filter (fun r => (st k).lower s < .fin r)).card := fun s =>
      Finset.card_le_card fun r hr => by
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, lt_of_le_of_lt (hL_le s) hr.2⟩
    have hsumU_le : ∀ s,
        (fmt.representableFinset.filter (fun r => .fin r < (st (k + 1)).upper s)).card ≤
        (fmt.representableFinset.filter (fun r => .fin r < (st k).upper s)).card := fun s =>
      Finset.card_le_card fun r hr => by
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, lt_of_lt_of_le hr.2 (hU_le s)⟩
    have hchg_or :
        (order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt)) ((st k).lower, false)).2 =
          true ∨
        (order.foldl (srUpdateVec (M.srUpperOp fmt mode true suppOrder G opt))
          ((st k).upper, false)).2 = true := by
      have hc : (st (k + 1)).chg =
          ((order.foldl (srUpdateVec (M.srLowerOp fmt mode suppOrder G opt))
            ((st k).lower, false)).2 ||
           (order.foldl (srUpdateVec (M.srUpperOp fmt mode true suppOrder G opt))
            ((st k).upper, false)).2) := by
        rw [show (st (k + 1)).chg = _ from M.srSII_succ_chg fmt mode true suppOrder G opt order k]
        simpa using congrArg Prod.snd hfoldU
      rw [hc, Bool.or_eq_true] at hchg
      exact hchg
    rcases hchg_or with hLchg | hUchg
    · obtain ⟨s₀, hs₀⟩ := hL.2.2.2 hLchg
      obtain ⟨q, hq, hqrep, _, _⟩ := hL.1 s₀
      rw [← hL_eq] at hs₀ hq
      have hssub :
          fmt.representableFinset.filter (fun r => (st (k + 1)).lower s₀ < .fin r) ⊂
          fmt.representableFinset.filter (fun r => (st k).lower s₀ < .fin r) := by
        rw [Finset.ssubset_iff_of_subset fun r hr => by
          rw [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, lt_of_le_of_lt (hL_le s₀) hr.2⟩]
        refine ⟨q, Finset.mem_filter.mpr ⟨(fmt.mem_representableFinset_iff q).mpr hqrep, ?_⟩, ?_⟩
        · exact hq ▸ hs₀
        · intro hmem
          have hlt := (Finset.mem_filter.mp hmem).2
          rw [hq] at hlt
          exact lt_irrefl _ hlt
      have hsumL_lt :
          ∑ s : S, (fmt.representableFinset.filter (fun r => (st (k + 1)).lower s < .fin r)).card <
          ∑ s : S, (fmt.representableFinset.filter (fun r => (st k).lower s < .fin r)).card :=
        Finset.sum_lt_sum (fun s _ => hsumL_le s)
          ⟨s₀, Finset.mem_univ s₀, Finset.card_lt_card hssub⟩
      have hsumU_le_all :
          ∑ s : S, (fmt.representableFinset.filter (fun r => .fin r < (st (k + 1)).upper s)).card ≤
          ∑ s : S, (fmt.representableFinset.filter (fun r => .fin r < (st k).upper s)).card :=
        Finset.sum_le_sum fun s _ => hsumU_le s
      dsimp only [pot]
      omega
    · obtain ⟨s₀, hs₀⟩ := hU.2.2.2 hUchg
      obtain ⟨q, hq, hqrep, _, _⟩ := hU.1 s₀
      rw [← hU_eq] at hs₀ hq
      have hssub :
          fmt.representableFinset.filter (fun r => .fin r < (st (k + 1)).upper s₀) ⊂
          fmt.representableFinset.filter (fun r => .fin r < (st k).upper s₀) := by
        rw [Finset.ssubset_iff_of_subset fun r hr => by
          rw [Finset.mem_filter] at hr ⊢; exact ⟨hr.1, lt_of_lt_of_le hr.2 (hU_le s₀)⟩]
        refine ⟨q, Finset.mem_filter.mpr ⟨(fmt.mem_representableFinset_iff q).mpr hqrep, ?_⟩, ?_⟩
        · exact hq ▸ hs₀
        · intro hmem
          have hlt := (Finset.mem_filter.mp hmem).2
          rw [hq] at hlt
          exact lt_irrefl _ hlt
      have hsumU_lt :
          ∑ s : S, (fmt.representableFinset.filter (fun r => .fin r < (st (k + 1)).upper s)).card <
          ∑ s : S, (fmt.representableFinset.filter (fun r => .fin r < (st k).upper s)).card :=
        Finset.sum_lt_sum (fun s _ => hsumU_le s)
          ⟨s₀, Finset.mem_univ s₀, Finset.card_lt_card hssub⟩
      have hsumL_le_all :
          ∑ s : S, (fmt.representableFinset.filter (fun r => (st (k + 1)).lower s < .fin r)).card ≤
          ∑ s : S, (fmt.representableFinset.filter (fun r => (st k).lower s < .fin r)).card :=
        Finset.sum_le_sum fun s _ => hsumL_le s
      dsimp only [pot]
      omega
  suffices h : ∀ m k, pot (st k) ≤ m → ∃ j, (st (j + 1)).chg = false by
    exact h (pot (st 0)) 0 le_rfl
  intro m
  induction m with
  | zero =>
    intro k hk
    refine ⟨k, ?_⟩
    cases hc : (st (k + 1)).chg with
    | false => rfl
    | true => have := hdec k hc; omega
  | succ m ih =>
    intro k hk
    cases hc : (st (k + 1)).chg with
    | false => exact ⟨k, hc⟩
    | true =>
      have hlt := hdec k hc
      exact ih (k + 1) (by omega)

/-- Guaranteed finite termination of unit-clamped `SR-III`, immediate from `srSII_eq_srIII`. -/
theorem srIII_clamped_terminates (fmt : FloatFormat) (mode : MulAddMode)
    {suppOrder : RatDist S → List S} (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (M : MDP S) (G : Finset S) (opt : OptDir) (order : List S) :
    ∃ k : ℕ, (M.srIII fmt mode true suppOrder G opt order (k + 1)).chg = false := by
  obtain ⟨k, hk⟩ := M.srSII_clamped_terminates fmt mode hnodup G opt order
  exact ⟨k, by rw [← M.srSII_eq_srIII fmt mode true suppOrder G opt order (k + 1)]; exact hk⟩

end MDP

/-! ### Counterexample 1: Literal `alg:SII:Return` `[l(s_I), l(s_I)]` (`main.tex:597`) -/

/-- Counterexample refuting the literal printed return `[l(s_I), l(s_I)]` in `alg:SII:Return`
(`main.tex:597`): for `l = 1/2`, `u = 1/2 + 2^(-53)` (`binary64` bounds on `M_1^{10^{-6}}`), and
true probability `p = 1/2 + 10^(-18)`, the true probability lies in the repaired interval `[l, u]`
(`main.tex:558, 560`) but NOT in the literal degenerate interval `[l, l]`. -/
theorem alg_sii_literal_return_counterexample :
    let l : ℚ := 1 / 2
    let u : ℚ := 1 / 2 + (2 : ℚ) ^ (-53 : ℤ)
    let p : ℝ := (1 / 2 : ℝ) + (10 : ℝ) ^ (-18 : ℤ)
    ((l : ℝ) ≤ p ∧ p ≤ (u : ℝ)) ∧ ¬((l : ℝ) ≤ p ∧ p ≤ (l : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · norm_num
  · have h1 : ((1 / 2 + (2 : ℚ) ^ (-53 : ℤ) : ℚ) : ℝ) = (1 / 2 : ℝ) + (2 : ℝ) ^ (-53 : ℤ) := by
      push_cast; rfl
    rw [h1]
    have hpow : (2 : ℝ) ^ (53 : ℕ) < (10 : ℝ) ^ (18 : ℕ) := by norm_num
    have hinv : (10 : ℝ) ^ (-18 : ℤ) < (2 : ℝ) ^ (-53 : ℤ) := by
      have h10 : (10 : ℝ) ^ (-18 : ℤ) = ((10 : ℝ) ^ (18 : ℕ))⁻¹ := by norm_num
      have h2 : (2 : ℝ) ^ (-53 : ℤ) = ((2 : ℝ) ^ (53 : ℕ))⁻¹ := by norm_num
      rw [h10, h2]
      exact inv_strictAnti₀ (by positivity) hpow
    linarith
  · intro h
    norm_num at h

/-! ### Counterexample 2: Nontermination of Unclamped `SR-SII` in `binary64` (`main.tex:567-598`) -/

/-- State space of the 7-state DTMC witnessing nontermination of unclamped `SR-SII` in IEEE 754
`binary64`. -/
inductive NonTermState : Type
  /-- Initial state branching uniformly to `b1, b2, b3` with probability `1/3` each. -/
  | a
  /-- First intermediate state. -/
  | b1
  /-- Second intermediate state. -/
  | b2
  /-- Third intermediate state. -/
  | b3
  /-- Return state transitioning deterministically to `a`. -/
  | c
  /-- Absorbing goal state `s_+`. -/
  | sPlus
  /-- Absorbing sink state `s_-`. -/
  | sMinus
  deriving DecidableEq, Repr

instance : Fintype NonTermState where
  elems := {.a, .b1, .b2, .b3, .c, .sPlus, .sMinus}
  complete x := by cases x <;> decide

private def nonTermDistA : RatDist NonTermState where
  toFun
    | .b1 | .b2 | .b3 => 1 / 3
    | _ => 0
  nonneg x := by cases x <;> norm_num
  sum_eq_one := by
    rw [show (Finset.univ : Finset NonTermState) =
      {.a, .b1, .b2, .b3, .c, .sPlus, .sMinus} from rfl]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num

private def nonTermDistB : RatDist NonTermState where
  toFun
    | .c => 1 - 3 * (2 : ℚ) ^ (-53 : ℤ)
    | .sPlus => (2 : ℚ) ^ (-53 : ℤ)
    | .sMinus => (2 : ℚ) ^ (-52 : ℤ)
    | _ => 0
  nonneg x := by cases x <;> norm_num
  sum_eq_one := by
    rw [show (Finset.univ : Finset NonTermState) =
      {.a, .b1, .b2, .b3, .c, .sPlus, .sMinus} from rfl]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num

/-- 7-state DTMC in which every rational numerator and denominator is exact in `binary64`
(`main.tex:555`), every transient state has reachability probability `1/3`, and literal unclamped
`SR-SII` (`alg:SII`, `main.tex:575-598`) enters an infinite period-2 oscillation in `binary64`. -/
def nonTermMDP : MDP NonTermState where
  init := .a
  trans
    | .a => {nonTermDistA}
    | .b1 | .b2 | .b3 => {nonTermDistB}
    | .c => {RatDist.dirac .a}
    | .sPlus => {RatDist.dirac .sPlus}
    | .sMinus => {RatDist.dirac .sMinus}
  trans_nonempty s := by cases s <;> exact Finset.singleton_nonempty _

private theorem nonTermMDP_isDTMC : nonTermMDP.IsDTMC := by
  rw [MDP.isDTMC_iff]
  intro s; cases s <;> rfl

/-- Exact reachability probability of every state in `nonTermMDP` to `{sPlus}` is `1/3` on
`{a, b1, b2, b3, c}`, `1` on `sPlus`, and `0` on `sMinus`. -/
theorem nonTermMDP_optReachProb (opt : OptDir) (s : NonTermState) :
    nonTermMDP.optReachProb {.sPlus} opt s =
      match s with
      | .sPlus => 1
      | .sMinus => 0
      | _ => 1 / 3 := by
  let v : NonTermState → ℝ := fun x =>
    match x with
    | .sPlus => 1
    | .sMinus => 0
    | _ => 1 / 3
  -- Since `nonTermMDP` is a DTMC, `optReachProb` is the unique solution of the Bellman equations.
  have hsched : ∀ σ : nonTermMDP.Scheduler, ∀ x, nonTermMDP.schedReachProb σ {.sPlus} x = v x := by
    intro σ
    have hσ_a : σ .a = nonTermDistA := Finset.mem_singleton.mp (σ.choose_mem .a)
    have hσ_b1 : σ .b1 = nonTermDistB := Finset.mem_singleton.mp (σ.choose_mem .b1)
    have hσ_b2 : σ .b2 = nonTermDistB := Finset.mem_singleton.mp (σ.choose_mem .b2)
    have hσ_b3 : σ .b3 = nonTermDistB := Finset.mem_singleton.mp (σ.choose_mem .b3)
    have hσ_c : σ .c = RatDist.dirac .a := Finset.mem_singleton.mp (σ.choose_mem .c)
    have hσ_sm : σ .sMinus = RatDist.dirac .sMinus := Finset.mem_singleton.mp (σ.choose_mem .sMinus)
    have hp_sp : nonTermMDP.schedReachProb σ {.sPlus} .sPlus = 1 :=
      nonTermMDP.schedReachProb_eq_one_of_mem σ {.sPlus} (Finset.mem_singleton_self _)
    have hp_sm : nonTermMDP.schedReachProb σ {.sPlus} .sMinus = 0 := by
      apply le_antisymm _ (nonTermMDP.schedReachProb_nonneg σ {.sPlus} .sMinus)
      let w : NonTermState → ℝ := fun x => if x = .sMinus then 0 else 1
      have hle := nonTermMDP.schedReachProb_le_of_postfixed σ {.sPlus} (v := w)
        (fun x => by dsimp only [w]; split_ifs <;> norm_num)
        (fun x hx => by
          have : x = .sPlus := Finset.mem_singleton.mp hx
          subst this; norm_num [w])
        (fun x _ => by
          dsimp only [w]
          split_ifs with hxm
          · subst hxm; rw [hσ_sm, RatDist.expect_dirac]; simp
          · exact (σ x).expect_le_const fun y => by split_ifs <;> norm_num)
        .sMinus
      simpa [w] using hle
    have hbell_c := nonTermMDP.schedReachProb_bellman σ {.sPlus} .c
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, hσ_c,
      RatDist.expect_dirac] at hbell_c
    have hbell_b : ∀ x, σ x = nonTermDistB → x ≠ .sPlus →
        nonTermMDP.schedReachProb σ {.sPlus} x =
          (1 - 3 * (2 : ℝ) ^ (-53 : ℤ)) * nonTermMDP.schedReachProb σ {.sPlus} .c +
            (2 : ℝ) ^ (-53 : ℤ) := by
      intro x hx hne
      have hb := nonTermMDP.schedReachProb_bellman σ {.sPlus} x
      simp only [Finset.mem_singleton, hne, ↓reduceIte, hx, RatDist.expect_eq_sum] at hb
      have hsum : ∑ y : NonTermState, ((nonTermDistB y : ℚ) : ℝ) *
          nonTermMDP.schedReachProb σ {.sPlus} y =
          (1 - 3 * (2 : ℝ) ^ (-53 : ℤ)) * nonTermMDP.schedReachProb σ {.sPlus} .c +
            (2 : ℝ) ^ (-53 : ℤ) := by
        rw [show (Finset.univ : Finset NonTermState) =
            {.a, .b1, .b2, .b3, .c, .sPlus, .sMinus} from rfl]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          or_self, not_false_eq_true, Finset.sum_singleton]
        simp only [nonTermDistB, RatDist.coe_mk, hp_sp, hp_sm]
        push_cast
        ring
      rw [hb, hsum]
    have hb1 := hbell_b .b1 hσ_b1 (by decide)
    have hb2 := hbell_b .b2 hσ_b2 (by decide)
    have hb3 := hbell_b .b3 hσ_b3 (by decide)
    have hbell_a := nonTermMDP.schedReachProb_bellman σ {.sPlus} .a
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, hσ_a,
      RatDist.expect_eq_sum] at hbell_a
    have hsum_a : ∑ y : NonTermState, ((nonTermDistA y : ℚ) : ℝ) *
        nonTermMDP.schedReachProb σ {.sPlus} y =
        (1 / 3 : ℝ) * (nonTermMDP.schedReachProb σ {.sPlus} .b1 +
          nonTermMDP.schedReachProb σ {.sPlus} .b2 +
          nonTermMDP.schedReachProb σ {.sPlus} .b3) := by
      rw [show (Finset.univ : Finset NonTermState) =
          {.a, .b1, .b2, .b3, .c, .sPlus, .sMinus} from rfl]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_self, not_false_eq_true, Finset.sum_singleton]
      simp only [nonTermDistA, RatDist.coe_mk]
      push_cast
      ring
    rw [hsum_a] at hbell_a
    have hpa : nonTermMDP.schedReachProb σ {.sPlus} .a = 1 / 3 := by
      have hpow : (2 : ℝ) ^ (-53 : ℤ) ≠ 0 := by positivity
      have hpa1 : nonTermMDP.schedReachProb σ {.sPlus} .a =
          (1 - 3 * (2 : ℝ) ^ (-53 : ℤ)) * nonTermMDP.schedReachProb σ {.sPlus} .a +
            (2 : ℝ) ^ (-53 : ℤ) := by
        rw [hb1, hb2, hb3, hbell_c] at hbell_a
        exact hbell_a.trans (by ring)
      have heq : 3 * (2 : ℝ) ^ (-53 : ℤ) * nonTermMDP.schedReachProb σ {.sPlus} .a =
          (2 : ℝ) ^ (-53 : ℤ) := by
        have hlin : (1 - 3 * (2 : ℝ) ^ (-53 : ℤ)) * nonTermMDP.schedReachProb σ {.sPlus} .a =
            nonTermMDP.schedReachProb σ {.sPlus} .a -
              3 * (2 : ℝ) ^ (-53 : ℤ) * nonTermMDP.schedReachProb σ {.sPlus} .a := by ring
        linarith
      have hmul : 3 * nonTermMDP.schedReachProb σ {.sPlus} .a = 1 := by
        apply mul_right_cancel₀ hpow
        linarith
      linarith
    intro x
    cases x <;> dsimp only [v] <;> linarith
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty nonTermMDP.Scheduler)
  cases opt with
  | max =>
    rw [MDP.optReachProb_max,
      nonTermMDP.maxReachProb_eq_schedReachProb_of_isDTMC nonTermMDP_isDTMC σ₀]
    exact hsched σ₀ s
  | min =>
    rw [MDP.optReachProb_min,
      nonTermMDP.minReachProb_eq_schedReachProb_of_isDTMC nonTermMDP_isDTMC σ₀]
    exact hsched σ₀ s

private theorem nonTermMDP_probZero (opt : OptDir) :
    nonTermMDP.probZeroStates {.sPlus} opt = {.sMinus} := by
  ext s
  rw [nonTermMDP.mem_probZeroStates_iff, nonTermMDP_optReachProb, Finset.mem_singleton]
  cases s <;> norm_num

private theorem nonTermMDP_probOne (opt : OptDir) :
    nonTermMDP.probOneStates {.sPlus} opt = {.sPlus} := by
  ext s
  rw [nonTermMDP.mem_probOneStates_iff, nonTermMDP_optReachProb, Finset.mem_singleton]
  cases s <;> norm_num

/-- Support summation order used on `nonTermMDP` for the unclamped `SR-SII` oscillation witness. -/
def nonTermSuppOrder (μ : RatDist NonTermState) : List NonTermState :=
  if μ = nonTermDistA then [.b1, .b2, .b3]
  else if μ = nonTermDistB then [.c, .sPlus, .sMinus]
  else if μ = RatDist.dirac .a then [.a]
  else if μ = RatDist.dirac .sPlus then [.sPlus]
  else [.sMinus]

/-- Gauss–Seidel sweep order on the non-trivial states of `nonTermMDP`. -/
def nonTermOrder : List NonTermState := [.a, .b1, .b2, .b3, .c]

-- Exact binary64 upward-rounding identities for the 7-state 2-cycle.
private def q3Up : ℚ := ((6004799503160662 : ℕ) : ℚ) * (2 : ℚ) ^ (-54 : ℤ)
private def q3Dn : ℚ := ((6004799503160661 : ℕ) : ℚ) * (2 : ℚ) ^ (-54 : ℤ)
private def onePlusUlp : ℚ := 1 + (2 : ℚ) ^ (-52 : ℤ)
private def oneMinus2Ulp : ℚ := 1 - (2 : ℚ) ^ (-52 : ℤ)
private def oneMinusUlp : ℚ := 1 - (2 : ℚ) ^ (-53 : ℤ)
private def oneMinus3Ulp : ℚ := 1 - 3 * (2 : ℚ) ^ (-53 : ℤ)

private theorem q3Up_rep : FloatFormat.binary64.IsRepresentable q3Up :=
  FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem q3Dn_rep : FloatFormat.binary64.IsRepresentable q3Dn :=
  FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem two_q3Up_rep : FloatFormat.binary64.IsRepresentable (2 * q3Up) := by
  have h : 2 * q3Up = ((6004799503160662 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) := by
    unfold q3Up; norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem two_q3Dn_rep : FloatFormat.binary64.IsRepresentable (2 * q3Dn) := by
  have h : 2 * q3Dn = ((6004799503160661 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) := by
    unfold q3Dn; norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem onePlusUlp_rep : FloatFormat.binary64.IsRepresentable onePlusUlp := by
  have h : onePlusUlp = ((4503599627370497 : ℕ) : ℚ) * (2 : ℚ) ^ (-52 : ℤ) := by
    unfold onePlusUlp; norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem oneMinusUlp_rep : FloatFormat.binary64.IsRepresentable oneMinusUlp := by
  have h : oneMinusUlp = ((9007199254740991 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) := by
    unfold oneMinusUlp; norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem oneMinus2Ulp_rep : FloatFormat.binary64.IsRepresentable oneMinus2Ulp := by
  have h : oneMinus2Ulp = ((9007199254740990 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) := by
    unfold oneMinus2Ulp; norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem oneMinus3Ulp_rep : FloatFormat.binary64.IsRepresentable oneMinus3Ulp := by
  have h : oneMinus3Ulp = ((9007199254740989 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) := by
    unfold oneMinus3Ulp; norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem two_neg53_rep : FloatFormat.binary64.IsRepresentable ((2 : ℚ) ^ (-53 : ℤ)) := by
  have h : (2 : ℚ) ^ (-53 : ℤ) = ((1 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) := by norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem two_neg52_rep : FloatFormat.binary64.IsRepresentable ((2 : ℚ) ^ (-52 : ℤ)) := by
  have h : (2 : ℚ) ^ (-52 : ℤ) = ((1 : ℕ) : ℚ) * (2 : ℚ) ^ (-52 : ℤ) := by norm_num
  rw [h]
  exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)

private theorem roundUp_one_third :
    FloatFormat.binary64.roundUp (1 / 3 : ℚ) = .fin q3Up := by
  have h := FloatFormat.binary64.roundUp_of_grid (m := 6004799503160661) (e := -54) (x := 1 / 3)
    (by simp) (by simp) (by simp) (Or.inl (by simp)) (by norm_num) (by norm_num)
  simpa [q3Up] using h

private theorem roundUp_three_q3Up :
    FloatFormat.binary64.roundUp (2 * q3Up + q3Up) = .fin onePlusUlp := by
  have h := FloatFormat.binary64.roundUp_of_grid (m := 4503599627370496) (e := -52)
    (x := 2 * q3Up + q3Up) (by simp) (by simp) (by simp) (Or.inl (by simp))
    (by unfold q3Up; norm_num) (by unfold q3Up; norm_num)
  have heq : (((4503599627370496 + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (-52 : ℤ)) = onePlusUlp := by
    unfold onePlusUlp; norm_num
  rwa [heq] at h

private theorem roundUp_q3Up_mul_oneMinus2Ulp :
    FloatFormat.binary64.roundUp (q3Up * oneMinus2Ulp) = .fin q3Dn := by
  have h := FloatFormat.binary64.roundUp_of_grid (m := 6004799503160660) (e := -54)
    (x := q3Up * oneMinus2Ulp) (by simp) (by simp) (by simp) (Or.inl (by simp))
    (by unfold q3Up oneMinus2Ulp; norm_num) (by unfold q3Up oneMinus2Ulp; norm_num)
  simpa [q3Dn] using h

private theorem roundUp_three_q3Dn :
    FloatFormat.binary64.roundUp (2 * q3Dn + q3Dn) = .fin 1 := by
  rw [FloatFormat.roundUp_eq_fin_iff]
  refine ⟨FloatFormat.binary64.one_isRepresentable, by unfold q3Dn; norm_num, fun y hy hxy => ?_⟩
  have hgt : ((9007199254740991 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ) < y :=
    lt_of_lt_of_le (by unfold q3Dn; norm_num) hxy
  have hge := FloatFormat.binary64.no_representable_between (m := 9007199254740991) (e := -53)
    (Or.inl (by simp)) hy hgt
  have h1 : (((9007199254740991 + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ)) = 1 := by norm_num
  rwa [h1] at hge

private theorem roundUp_oneMinus3Ulp_mul_onePlusUlp :
    FloatFormat.binary64.roundUp (oneMinus3Ulp * onePlusUlp) = .fin oneMinusUlp := by
  have h := FloatFormat.binary64.roundUp_of_grid (m := 9007199254740990) (e := -53)
    (x := oneMinus3Ulp * onePlusUlp) (by simp) (by simp) (by simp) (Or.inl (by simp))
    (by unfold oneMinus3Ulp onePlusUlp; norm_num) (by unfold oneMinus3Ulp onePlusUlp; norm_num)
  have heq : (((9007199254740990 + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (-53 : ℤ)) = oneMinusUlp := by
    unfold oneMinusUlp; norm_num
  rwa [heq] at h

private def nonTermU0 : NonTermState → ExtVal
  | .sMinus => .fin 0
  | _ => .fin 1

private def nonTermU1 : NonTermState → ExtVal
  | .a | .c => .fin onePlusUlp
  | .b1 | .b2 | .b3 => .fin oneMinus2Ulp
  | .sPlus => .fin 1
  | .sMinus => .fin 0

private theorem nonTerm_sweep_u0 (opt : OptDir) :
    (nonTermOrder.foldl
      (MDP.srUpdateVec (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder
        {.sPlus} opt)) (nonTermU0, false)) = (nonTermU1, true) := by
  have hloadA : FloatFormat.binary64.loadProb .rtp (1 / 3 : ℚ) = .fin q3Up := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp, roundUp_one_third]
  have hloadB1 : FloatFormat.binary64.loadProb .rtp oneMinus3Ulp = .fin oneMinus3Ulp := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self oneMinus3Ulp_rep]
  have hloadB2 : FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-53 : ℤ)) =
      .fin ((2 : ℚ) ^ (-53 : ℤ)) := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self two_neg53_rep]
  have hloadB3 : FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-52 : ℤ)) =
      .fin ((2 : ℚ) ^ (-52 : ℤ)) := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self two_neg52_rep]
  have hload1 : FloatFormat.binary64.loadProb .rtp 1 = .fin 1 := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.one_isRepresentable]
  have hop_a : nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt
      nonTermU0 .a = .fin onePlusUlp := by
    have ha0 : NonTermState.a ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
      rw [nonTermMDP_probZero]; decide
    have ha1 : NonTermState.a ∉ nonTermMDP.probOneStates {.sPlus} opt := by
      rw [nonTermMDP_probOne]; decide
    rw [nonTermMDP.srUpperOp_of_notMem_false .binary64 .separate nonTermSuppOrder {.sPlus} opt _
      ha0 ha1]
    rw [nonTermMDP.fpTransBellman_of_singleton .binary64 .separate .rtp nonTermSuppOrder opt _
      (μ := nonTermDistA) rfl]
    rw [show nonTermSuppOrder nonTermDistA = [.b1, .b2, .b3] by simp [nonTermSuppOrder]]
    rw [fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, FloatFormat.fpMulAdd_separate, nonTermDistA,
      RatDist.coe_mk, nonTermU0, hloadA]
    simp only [FloatFormat.fpMul_fin, FloatFormat.fpAdd_fin, FloatFormat.round_rtp, mul_one,
      zero_add, FloatFormat.binary64.roundUp_eq_self q3Up_rep]
    have h2 : q3Up + q3Up = 2 * q3Up := by ring
    rw [h2, FloatFormat.binary64.roundUp_eq_self two_q3Up_rep,
      FloatFormat.fpAdd_fin, FloatFormat.round_rtp, roundUp_three_q3Up]
  have hop_b : ∀ (v : NonTermState → ExtVal) (s : NonTermState),
      (s = .b1 ∨ s = .b2 ∨ s = .b3) → v .c = .fin 1 → v .sPlus = .fin 1 → v .sMinus = .fin 0 →
      nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt v s =
        .fin oneMinus2Ulp := by
    intro v s hs hvc hvsp hvsm
    have hs0 : s ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
      rw [nonTermMDP_probZero]; rcases hs with rfl | rfl | rfl <;> decide
    have hs1 : s ∉ nonTermMDP.probOneStates {.sPlus} opt := by
      rw [nonTermMDP_probOne]; rcases hs with rfl | rfl | rfl <;> decide
    rw [nonTermMDP.srUpperOp_of_notMem_false .binary64 .separate nonTermSuppOrder {.sPlus} opt _
      hs0 hs1]
    have htr : nonTermMDP.trans s = {nonTermDistB} := by
      rcases hs with rfl | rfl | rfl <;> rfl
    rw [nonTermMDP.fpTransBellman_of_singleton .binary64 .separate .rtp nonTermSuppOrder opt _ htr]
    have hsuppB : nonTermSuppOrder nonTermDistB = [.c, .sPlus, .sMinus] := by
      unfold nonTermSuppOrder
      have hne : nonTermDistB ≠ nonTermDistA := by
        intro h; have := congrArg (fun μ : RatDist NonTermState => μ .c) h
        simp [nonTermDistB, nonTermDistA] at this
        norm_num at this
      simp [hne]
    rw [hsuppB, fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, FloatFormat.fpMulAdd_separate, nonTermDistB,
      RatDist.coe_mk, hvc, hvsp, hvsm]
    change FloatFormat.binary64.fpAdd .rtp
      (FloatFormat.binary64.fpAdd .rtp
        (FloatFormat.binary64.fpAdd .rtp (.fin 0)
          (FloatFormat.binary64.fpMul .rtp
            (FloatFormat.binary64.loadProb .rtp oneMinus3Ulp) (.fin 1)))
        (FloatFormat.binary64.fpMul .rtp
          (FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-53 : ℤ))) (.fin 1)))
      (FloatFormat.binary64.fpMul .rtp
        (FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-52 : ℤ))) (.fin 0)) = .fin oneMinus2Ulp
    rw [hloadB1, hloadB2, hloadB3]
    simp only [FloatFormat.fpMul_fin, FloatFormat.fpAdd_fin, FloatFormat.round_rtp, mul_one,
      mul_zero, zero_add, FloatFormat.binary64.roundUp_eq_self oneMinus3Ulp_rep,
      FloatFormat.binary64.roundUp_eq_self two_neg53_rep,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.zero_isRepresentable]
    have hadd1 : oneMinus3Ulp + (2 : ℚ) ^ (-53 : ℤ) = oneMinus2Ulp := by
      unfold oneMinus3Ulp oneMinus2Ulp; norm_num
    rw [hadd1, FloatFormat.binary64.roundUp_eq_self oneMinus2Ulp_rep,
      FloatFormat.fpAdd_fin, FloatFormat.round_rtp, add_zero,
      FloatFormat.binary64.roundUp_eq_self oneMinus2Ulp_rep]
  have hop_c : ∀ v : NonTermState → ExtVal, v .a = .fin onePlusUlp →
      nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt v .c =
        .fin onePlusUlp := by
    intro v hva
    have hc0 : NonTermState.c ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
      rw [nonTermMDP_probZero]; decide
    have hc1 : NonTermState.c ∉ nonTermMDP.probOneStates {.sPlus} opt := by
      rw [nonTermMDP_probOne]; decide
    rw [nonTermMDP.srUpperOp_of_notMem_false .binary64 .separate nonTermSuppOrder {.sPlus} opt _
      hc0 hc1]
    rw [nonTermMDP.fpTransBellman_of_singleton .binary64 .separate .rtp nonTermSuppOrder opt _
      (μ := RatDist.dirac .a) rfl]
    have hsuppC : nonTermSuppOrder (RatDist.dirac .a) = [.a] := by
      unfold nonTermSuppOrder
      have h1 : RatDist.dirac NonTermState.a ≠ nonTermDistA := by
        intro h; have := congrArg (fun μ : RatDist NonTermState => μ .a) h
        simp [nonTermDistA] at this
      have h2 : RatDist.dirac NonTermState.a ≠ nonTermDistB := by
        intro h; have := congrArg (fun μ : RatDist NonTermState => μ .a) h
        simp [nonTermDistB] at this
      simp [h1, h2]
    rw [hsuppC, fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, FloatFormat.fpMulAdd_separate, RatDist.dirac_apply,
      ↓reduceIte, hload1, hva]
    simp only [FloatFormat.fpMul_fin, FloatFormat.fpAdd_fin, FloatFormat.round_rtp, one_mul,
      zero_add, FloatFormat.binary64.roundUp_eq_self onePlusUlp_rep]
  set op := nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt
  let s1 := MDP.srUpdateVec op (nonTermU0, false) .a
  let s2 := MDP.srUpdateVec op s1 .b1
  let s3 := MDP.srUpdateVec op s2 .b2
  let s4 := MDP.srUpdateVec op s3 .b3
  let s5 := MDP.srUpdateVec op s4 .c
  change s5 = (nonTermU1, true)
  have hs1_eq : ∀ t, s1.1 t = if t = .a then .fin onePlusUlp else nonTermU0 t := fun t => by
    by_cases ht : t = .a
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]; exact hop_a
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs1_chg : s1.2 = true := by
    rw [MDP.srUpdateVec_snd, hop_a]
    have hne : ExtVal.fin onePlusUlp ≠ nonTermU0 .a := by
      intro h; injection h with h; unfold onePlusUlp at h; norm_num at h
    simp [hne]
  have hs2_eq : ∀ t, s2.1 t = if t = .b1 then .fin oneMinus2Ulp else s1.1 t := fun t => by
    by_cases ht : t = .b1
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_b s1.1 .b1 (Or.inl rfl) (by simp [hs1_eq, nonTermU0])
        (by simp [hs1_eq, nonTermU0]) (by simp [hs1_eq, nonTermU0])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs3_eq : ∀ t, s3.1 t = if t = .b2 then .fin oneMinus2Ulp else s2.1 t := fun t => by
    by_cases ht : t = .b2
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_b s2.1 .b2 (Or.inr (Or.inl rfl)) (by simp [hs2_eq, hs1_eq, nonTermU0])
        (by simp [hs2_eq, hs1_eq, nonTermU0]) (by simp [hs2_eq, hs1_eq, nonTermU0])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs4_eq : ∀ t, s4.1 t = if t = .b3 then .fin oneMinus2Ulp else s3.1 t := fun t => by
    by_cases ht : t = .b3
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_b s3.1 .b3 (Or.inr (Or.inr rfl)) (by simp [hs3_eq, hs2_eq, hs1_eq, nonTermU0])
        (by simp [hs3_eq, hs2_eq, hs1_eq, nonTermU0]) (by simp [hs3_eq, hs2_eq, hs1_eq, nonTermU0])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs5_eq : ∀ t, s5.1 t = if t = .c then .fin onePlusUlp else s4.1 t := fun t => by
    by_cases ht : t = .c
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_c s4.1 (by simp [hs4_eq, hs3_eq, hs2_eq, hs1_eq])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  ext t
  · cases t <;> simp [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq, nonTermU0, nonTermU1]
  · simp [s5, s4, s3, s2, MDP.srUpdateVec_snd, hs1_chg]

private theorem nonTerm_sweep_u1 (opt : OptDir) :
    (nonTermOrder.foldl
      (MDP.srUpdateVec (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder
        {.sPlus} opt)) (nonTermU1, false)) = (nonTermU0, true) := by
  have hloadA : FloatFormat.binary64.loadProb .rtp (1 / 3 : ℚ) = .fin q3Up := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp, roundUp_one_third]
  have hloadB1 : FloatFormat.binary64.loadProb .rtp oneMinus3Ulp = .fin oneMinus3Ulp := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self oneMinus3Ulp_rep]
  have hloadB2 : FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-53 : ℤ)) =
      .fin ((2 : ℚ) ^ (-53 : ℤ)) := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self two_neg53_rep]
  have hloadB3 : FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-52 : ℤ)) =
      .fin ((2 : ℚ) ^ (-52 : ℤ)) := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self two_neg52_rep]
  have hload1 : FloatFormat.binary64.loadProb .rtp 1 = .fin 1 := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rtp,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.one_isRepresentable]
  have hop_a : nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt
      nonTermU1 .a = .fin 1 := by
    have ha0 : NonTermState.a ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
      rw [nonTermMDP_probZero]; decide
    have ha1 : NonTermState.a ∉ nonTermMDP.probOneStates {.sPlus} opt := by
      rw [nonTermMDP_probOne]; decide
    rw [nonTermMDP.srUpperOp_of_notMem_false .binary64 .separate nonTermSuppOrder {.sPlus} opt _
      ha0 ha1]
    rw [nonTermMDP.fpTransBellman_of_singleton .binary64 .separate .rtp nonTermSuppOrder opt _
      (μ := nonTermDistA) rfl]
    rw [show nonTermSuppOrder nonTermDistA = [.b1, .b2, .b3] by simp [nonTermSuppOrder]]
    rw [fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, FloatFormat.fpMulAdd_separate, nonTermDistA,
      RatDist.coe_mk, nonTermU1, hloadA]
    simp only [FloatFormat.fpMul_fin, FloatFormat.fpAdd_fin, FloatFormat.round_rtp,
      roundUp_q3Up_mul_oneMinus2Ulp, zero_add, FloatFormat.binary64.roundUp_eq_self q3Dn_rep]
    have h2 : q3Dn + q3Dn = 2 * q3Dn := by ring
    rw [h2, FloatFormat.binary64.roundUp_eq_self two_q3Dn_rep,
      FloatFormat.fpAdd_fin, FloatFormat.round_rtp, roundUp_three_q3Dn]
  have hop_b : ∀ (v : NonTermState → ExtVal) (s : NonTermState),
      (s = .b1 ∨ s = .b2 ∨ s = .b3) → v .c = .fin onePlusUlp → v .sPlus = .fin 1 →
      v .sMinus = .fin 0 →
      nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt v s =
        .fin 1 := by
    intro v s hs hvc hvsp hvsm
    have hs0 : s ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
      rw [nonTermMDP_probZero]; rcases hs with rfl | rfl | rfl <;> decide
    have hs1 : s ∉ nonTermMDP.probOneStates {.sPlus} opt := by
      rw [nonTermMDP_probOne]; rcases hs with rfl | rfl | rfl <;> decide
    rw [nonTermMDP.srUpperOp_of_notMem_false .binary64 .separate nonTermSuppOrder {.sPlus} opt _
      hs0 hs1]
    have htr : nonTermMDP.trans s = {nonTermDistB} := by
      rcases hs with rfl | rfl | rfl <;> rfl
    rw [nonTermMDP.fpTransBellman_of_singleton .binary64 .separate .rtp nonTermSuppOrder opt _ htr]
    have hsuppB : nonTermSuppOrder nonTermDistB = [.c, .sPlus, .sMinus] := by
      unfold nonTermSuppOrder
      have hne : nonTermDistB ≠ nonTermDistA := by
        intro h; have := congrArg (fun μ : RatDist NonTermState => μ .c) h
        simp [nonTermDistB, nonTermDistA] at this
        norm_num at this
      simp [hne]
    rw [hsuppB, fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, FloatFormat.fpMulAdd_separate, nonTermDistB,
      RatDist.coe_mk, hvc, hvsp, hvsm]
    change FloatFormat.binary64.fpAdd .rtp
      (FloatFormat.binary64.fpAdd .rtp
        (FloatFormat.binary64.fpAdd .rtp (.fin 0)
          (FloatFormat.binary64.fpMul .rtp
            (FloatFormat.binary64.loadProb .rtp oneMinus3Ulp) (.fin onePlusUlp)))
        (FloatFormat.binary64.fpMul .rtp
          (FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-53 : ℤ))) (.fin 1)))
      (FloatFormat.binary64.fpMul .rtp
        (FloatFormat.binary64.loadProb .rtp ((2 : ℚ) ^ (-52 : ℤ))) (.fin 0)) = .fin 1
    rw [hloadB1, hloadB2, hloadB3]
    simp only [FloatFormat.fpMul_fin, FloatFormat.fpAdd_fin, FloatFormat.round_rtp,
      roundUp_oneMinus3Ulp_mul_onePlusUlp, mul_one, mul_zero, zero_add,
      FloatFormat.binary64.roundUp_eq_self oneMinusUlp_rep,
      FloatFormat.binary64.roundUp_eq_self two_neg53_rep,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.zero_isRepresentable]
    have hadd1 : oneMinusUlp + (2 : ℚ) ^ (-53 : ℤ) = 1 := by
      unfold oneMinusUlp; norm_num
    rw [hadd1, FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.one_isRepresentable,
      FloatFormat.fpAdd_fin, FloatFormat.round_rtp, add_zero,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.one_isRepresentable]
  have hop_c : ∀ v : NonTermState → ExtVal, v .a = .fin 1 →
      nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt v .c =
        .fin 1 := by
    intro v hva
    have hc0 : NonTermState.c ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
      rw [nonTermMDP_probZero]; decide
    have hc1 : NonTermState.c ∉ nonTermMDP.probOneStates {.sPlus} opt := by
      rw [nonTermMDP_probOne]; decide
    rw [nonTermMDP.srUpperOp_of_notMem_false .binary64 .separate nonTermSuppOrder {.sPlus} opt _
      hc0 hc1]
    rw [nonTermMDP.fpTransBellman_of_singleton .binary64 .separate .rtp nonTermSuppOrder opt _
      (μ := RatDist.dirac .a) rfl]
    have hsuppC : nonTermSuppOrder (RatDist.dirac .a) = [.a] := by
      unfold nonTermSuppOrder
      have h1 : RatDist.dirac NonTermState.a ≠ nonTermDistA := by
        intro h; have := congrArg (fun μ : RatDist NonTermState => μ .a) h
        simp [nonTermDistA] at this
      have h2 : RatDist.dirac NonTermState.a ≠ nonTermDistB := by
        intro h; have := congrArg (fun μ : RatDist NonTermState => μ .a) h
        simp [nonTermDistB] at this
      simp [h1, h2]
    rw [hsuppC, fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, FloatFormat.fpMulAdd_separate, RatDist.dirac_apply,
      ↓reduceIte, hload1, hva]
    simp only [FloatFormat.fpMul_fin, FloatFormat.fpAdd_fin, FloatFormat.round_rtp, one_mul,
      zero_add, FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.one_isRepresentable]
  set op := nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt
  let s1 := MDP.srUpdateVec op (nonTermU1, false) .a
  let s2 := MDP.srUpdateVec op s1 .b1
  let s3 := MDP.srUpdateVec op s2 .b2
  let s4 := MDP.srUpdateVec op s3 .b3
  let s5 := MDP.srUpdateVec op s4 .c
  change s5 = (nonTermU0, true)
  have hs1_eq : ∀ t, s1.1 t = if t = .a then .fin 1 else nonTermU1 t := fun t => by
    by_cases ht : t = .a
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]; exact hop_a
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs1_chg : s1.2 = true := by
    rw [MDP.srUpdateVec_snd, hop_a]
    have hne : ExtVal.fin 1 ≠ nonTermU1 .a := by
      intro h; injection h with h; unfold onePlusUlp at h; norm_num at h
    simp [hne]
  have hs2_eq : ∀ t, s2.1 t = if t = .b1 then .fin 1 else s1.1 t := fun t => by
    by_cases ht : t = .b1
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_b s1.1 .b1 (Or.inl rfl) (by simp [hs1_eq, nonTermU1])
        (by simp [hs1_eq, nonTermU1]) (by simp [hs1_eq, nonTermU1])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs3_eq : ∀ t, s3.1 t = if t = .b2 then .fin 1 else s2.1 t := fun t => by
    by_cases ht : t = .b2
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_b s2.1 .b2 (Or.inr (Or.inl rfl)) (by simp [hs2_eq, hs1_eq, nonTermU1])
        (by simp [hs2_eq, hs1_eq, nonTermU1]) (by simp [hs2_eq, hs1_eq, nonTermU1])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs4_eq : ∀ t, s4.1 t = if t = .b3 then .fin 1 else s3.1 t := fun t => by
    by_cases ht : t = .b3
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_b s3.1 .b3 (Or.inr (Or.inr rfl)) (by simp [hs3_eq, hs2_eq, hs1_eq, nonTermU1])
        (by simp [hs3_eq, hs2_eq, hs1_eq, nonTermU1]) (by simp [hs3_eq, hs2_eq, hs1_eq, nonTermU1])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  have hs5_eq : ∀ t, s5.1 t = if t = .c then .fin 1 else s4.1 t := fun t => by
    by_cases ht : t = .c
    · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
      exact hop_c s4.1 (by simp [hs4_eq, hs3_eq, hs2_eq, hs1_eq])
    · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
  ext t
  · cases t <;> simp [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq, nonTermU0, nonTermU1]
  · simp [s5, s4, s3, s2, MDP.srUpdateVec_snd, hs1_chg]

/-- Counterexample refuting unconditional termination of literal unclamped `SR-SII` (`alg:SII`,
`main.tex:567-598`): on the 7-state DTMC `nonTermMDP` (whose transition probability numerators and
denominators are all exact in IEEE 754 `binary64`), unclamped `SR-SII` enters an infinite period-2
oscillation in `binary64`, with `chg = true` and upward-rounded relative error `≥ 2 > ε` at every
iteration `k ≥ 1` for every tolerance `ε < 2`. -/
theorem srSII_unclamped_binary64_nontermination (opt : OptDir) {ε : ℚ} (hε : ε < 2) (k : ℕ) :
    let st := nonTermMDP.srSII .binary64 .separate false nonTermSuppOrder {.sPlus} opt
      nonTermOrder (k + 1)
    st.chg = true ∧
      ¬MDP.srEpsStop .binary64 (st.lower nonTermMDP.init) (st.upper nonTermMDP.init) ε := by
  let st : ℕ → MDP.SRState NonTermState :=
    nonTermMDP.srSII .binary64 .separate false nonTermSuppOrder {.sPlus} opt nonTermOrder
  have hcycle : ∀ n,
      (st (2 * n)).upper = nonTermU0 ∧
      (st (2 * n + 1)).upper = nonTermU1 ∧
      (st (2 * n + 1)).chg = true ∧
      (st (2 * n + 2)).chg = true := by
    intro n
    induction n with
    | zero =>
      have hu0 : (st 0).upper = nonTermU0 := by
        funext s
        rw [show (st 0).upper s = ExtVal.fin (nonTermMDP.iiInitUpper {.sPlus} opt s) from
          nonTermMDP.srSII_zero_upper .binary64 .separate false nonTermSuppOrder {.sPlus} opt
            nonTermOrder s]
        by_cases hs : s = .sMinus
        · subst hs
          have hmem : NonTermState.sMinus ∈ nonTermMDP.probZeroStates {.sPlus} opt := by
            rw [nonTermMDP_probZero]; exact Finset.mem_singleton_self _
          rw [nonTermMDP.iiInitUpper_of_mem {.sPlus} opt hmem]; rfl
        · have hnot : s ∉ nonTermMDP.probZeroStates {.sPlus} opt := by
            rw [nonTermMDP_probZero, Finset.mem_singleton]; exact hs
          rw [nonTermMDP.iiInitUpper_of_notMem {.sPlus} opt hnot]
          cases s <;> first | (exact (hs rfl).elim) | rfl
      have h1 : (st 1).upper = nonTermU1 ∧ (st 1).chg = true := by
        have hfold := MDP.foldl_srUpdateVec_or
          (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt)
          nonTermOrder (st 0).upper
          (nonTermOrder.foldl (MDP.srUpdateVec
            (nonTermMDP.srLowerOp .binary64 .separate nonTermSuppOrder {.sPlus} opt))
            ((st 0).lower, false)).2
        rw [hu0, nonTerm_sweep_u0 opt] at hfold
        refine ⟨?_, ?_⟩
        · rw [show (st 1).upper = _ from nonTermMDP.srSII_succ_upper .binary64 .separate false
            nonTermSuppOrder {.sPlus} opt nonTermOrder 0, hu0]
          simpa using congrArg Prod.fst hfold
        · rw [show (st 1).chg = _ from nonTermMDP.srSII_succ_chg .binary64 .separate false
            nonTermSuppOrder {.sPlus} opt nonTermOrder 0, hu0]
          simpa using congrArg Prod.snd hfold
      have h2 : (st 2).chg = true := by
        have hfold := MDP.foldl_srUpdateVec_or
          (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt)
          nonTermOrder (st 1).upper
          (nonTermOrder.foldl (MDP.srUpdateVec
            (nonTermMDP.srLowerOp .binary64 .separate nonTermSuppOrder {.sPlus} opt))
            ((st 1).lower, false)).2
        rw [h1.1, nonTerm_sweep_u1 opt] at hfold
        rw [show (st 2).chg = _ from nonTermMDP.srSII_succ_chg .binary64 .separate false
          nonTermSuppOrder {.sPlus} opt nonTermOrder 1, h1.1]
        simpa using congrArg Prod.snd hfold
      exact ⟨hu0, h1.1, h1.2, h2⟩
    | succ n ih =>
      obtain ⟨_, hu1, _, _⟩ := ih
      have hu2 : (st (2 * n + 2)).upper = nonTermU0 := by
        have hfold := MDP.foldl_srUpdateVec_or
          (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt)
          nonTermOrder (st (2 * n + 1)).upper
          (nonTermOrder.foldl (MDP.srUpdateVec
            (nonTermMDP.srLowerOp .binary64 .separate nonTermSuppOrder {.sPlus} opt))
            ((st (2 * n + 1)).lower, false)).2
        rw [hu1, nonTerm_sweep_u1 opt] at hfold
        rw [show (st (2 * n + 2)).upper = _ from nonTermMDP.srSII_succ_upper .binary64 .separate
          false nonTermSuppOrder {.sPlus} opt nonTermOrder (2 * n + 1), hu1]
        simpa using congrArg Prod.fst hfold
      have h3 : (st (2 * n + 3)).upper = nonTermU1 ∧ (st (2 * n + 3)).chg = true := by
        have hfold := MDP.foldl_srUpdateVec_or
          (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt)
          nonTermOrder (st (2 * n + 2)).upper
          (nonTermOrder.foldl (MDP.srUpdateVec
            (nonTermMDP.srLowerOp .binary64 .separate nonTermSuppOrder {.sPlus} opt))
            ((st (2 * n + 2)).lower, false)).2
        rw [hu2, nonTerm_sweep_u0 opt] at hfold
        refine ⟨?_, ?_⟩
        · rw [show (st (2 * n + 3)).upper = _ from nonTermMDP.srSII_succ_upper .binary64 .separate
            false nonTermSuppOrder {.sPlus} opt nonTermOrder (2 * n + 2), hu2]
          simpa using congrArg Prod.fst hfold
        · rw [show (st (2 * n + 3)).chg = _ from nonTermMDP.srSII_succ_chg .binary64 .separate
            false nonTermSuppOrder {.sPlus} opt nonTermOrder (2 * n + 2), hu2]
          simpa using congrArg Prod.snd hfold
      have h4 : (st (2 * n + 4)).chg = true := by
        have hfold := MDP.foldl_srUpdateVec_or
          (nonTermMDP.srUpperOp .binary64 .separate false nonTermSuppOrder {.sPlus} opt)
          nonTermOrder (st (2 * n + 3)).upper
          (nonTermOrder.foldl (MDP.srUpdateVec
            (nonTermMDP.srLowerOp .binary64 .separate nonTermSuppOrder {.sPlus} opt))
            ((st (2 * n + 3)).lower, false)).2
        rw [h3.1, nonTerm_sweep_u1 opt] at hfold
        rw [show (st (2 * n + 4)).chg = _ from nonTermMDP.srSII_succ_chg .binary64 .separate
          false nonTermSuppOrder {.sPlus} opt nonTermOrder (2 * n + 3), h3.1]
        simpa using congrArg Prod.snd hfold
      exact ⟨hu2, h3.1, h3.2, h4⟩
  have hchg : (st (k + 1)).chg = true := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk : k + 1 = 2 * m + 1 := by omega
      rw [hk]; exact (hcycle m).2.2.1
    · have hk : k + 1 = 2 * m + 2 := by omega
      rw [hk]; exact (hcycle m).2.2.2
  have hu_ge1 : ∃ uq : ℚ, (st (k + 1)).upper .a = .fin uq ∧ 1 ≤ uq := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk : k + 1 = 2 * m + 1 := by omega
      rw [hk, (hcycle m).2.1]
      exact ⟨onePlusUlp, rfl, by unfold onePlusUlp; norm_num⟩
    · have hk : k + 1 = 2 * (m + 1) := by omega
      rw [hk, (hcycle (m + 1)).1]
      exact ⟨1, rfl, le_rfl⟩
  have hnd : ∀ μ, (nonTermSuppOrder μ).Nodup := by
    intro μ
    unfold nonTermSuppOrder
    split_ifs <;> decide
  have hl_sound : ∀ n, (∀ s, .fin 0 ≤ (st n).lower s) ∧
      (∀ s, ((st n).lower s).toEReal ≤ (nonTermMDP.optReachProb {.sPlus} opt s : EReal)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun s => ?_, fun s => ?_⟩
      · rw [show (st 0).lower s = ExtVal.fin (nonTermMDP.iiInitLower {.sPlus} opt s) from
          nonTermMDP.srSII_zero_lower .binary64 .separate false nonTermSuppOrder {.sPlus} opt
            nonTermOrder s, ExtVal.fin_le_fin_iff]
        by_cases hs : s ∈ nonTermMDP.probOneStates {.sPlus} opt
        · rw [nonTermMDP.iiInitLower_of_mem {.sPlus} opt hs]; norm_num
        · rw [nonTermMDP.iiInitLower_of_notMem {.sPlus} opt hs]
      · rw [show (st 0).lower s = ExtVal.fin (nonTermMDP.iiInitLower {.sPlus} opt s) from
          nonTermMDP.srSII_zero_lower .binary64 .separate false nonTermSuppOrder {.sPlus} opt
            nonTermOrder s, ExtVal.toEReal_fin, EReal.coe_le_coe_iff]
        by_cases hs : s ∈ nonTermMDP.probOneStates {.sPlus} opt
        · rw [nonTermMDP.iiInitLower_of_mem {.sPlus} opt hs,
            (nonTermMDP.mem_probOneStates_iff {.sPlus} opt s).mp hs]; norm_num
        · rw [nonTermMDP.iiInitLower_of_notMem {.sPlus} opt hs]
          simpa using nonTermMDP.optReachProb_nonneg {.sPlus} opt s
    | succ n ih =>
      have hstep := nonTermMDP.foldl_srLower_sound .binary64 .separate hnd {.sPlus} opt
        nonTermOrder (b := false) ih.1 ih.2
      rw [show (st (n + 1)).lower = _ from nonTermMDP.srSII_succ_lower .binary64 .separate false
        nonTermSuppOrder {.sPlus} opt nonTermOrder n]
      exact hstep
  obtain ⟨hl₀, hlp⟩ := hl_sound (k + 1)
  have hpa : nonTermMDP.optReachProb {.sPlus} opt .a = 1 / 3 := nonTermMDP_optReachProb opt .a
  obtain ⟨lq, hlq, hlq₀, hlq_le⟩ := extVal_fin_of_le_real (hl₀ .a) (hpa ▸ hlp .a)
  have hlq_le_third : lq ≤ 1 / 3 := by
    exact_mod_cast (show (lq : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) by simpa using hlq_le)
  obtain ⟨uq, huq, huq_ge1⟩ := hu_ge1
  refine ⟨hchg, fun hstop => ?_⟩
  change MDP.srEpsStop .binary64 ((st (k + 1)).lower .a) ((st (k + 1)).upper .a) ε at hstop
  rw [hlq, huq] at hstop
  by_cases hε₀ : 0 ≤ ε
  · have hcond := MDP.srEpsStop_sound .binary64 hlq₀ hε₀ hstop
    rw [iiStopCond_iff hlq₀ hε₀] at hcond
    rcases hcond with hul | ⟨hlpos, hrel⟩
    · linarith
    · have h1 : (uq - lq) ≤ ε * lq := (div_le_iff₀ hlpos).mp hrel
      nlinarith
  · push Not at hε₀
    have hlt_lu : lq < uq := by linarith
    have hsub_ge : ExtVal.fin (uq - lq) ≤ FloatFormat.binary64.fpSub .rtp (.fin uq) (.fin lq) := by
      rw [FloatFormat.fpSub_fin, FloatFormat.round_rtp]
      exact FloatFormat.binary64.le_roundUp (uq - lq)
    rw [MDP.srEpsStop_iff] at hstop
    cases hs : FloatFormat.binary64.fpSub .rtp (.fin uq) (.fin lq) with
    | negInf => rw [hs] at hsub_ge; exact (ExtVal.not_fin_le_negInf _ hsub_ge).elim
    | posInf =>
      rw [hs, FloatFormat.binary64.fpDiv_posInf_fin_of_nonneg .rtp hlq₀] at hstop
      exact ExtVal.not_posInf_le_fin ε hstop
    | fin d =>
      rw [hs, ExtVal.fin_le_fin_iff] at hsub_ge
      have hdpos : 0 < d := by linarith
      rw [hs] at hstop
      by_cases hl0 : lq = 0
      · rw [hl0, FloatFormat.binary64.fpDiv_fin_zero_of_pos .rtp hdpos] at hstop
        exact ExtVal.not_posInf_le_fin ε hstop
      · rw [FloatFormat.binary64.fpDiv_fin_of_ne_zero .rtp hl0, FloatFormat.round_rtp] at hstop
        have h0le : ExtVal.fin 0 ≤ FloatFormat.binary64.roundUp (d / lq) :=
          le_trans ((ExtVal.fin_le_fin_iff 0 _).mpr (div_nonneg hdpos.le hlq₀))
            (FloatFormat.binary64.le_roundUp _)
        have h0ε : (0 : ℚ) ≤ ε := (ExtVal.fin_le_fin_iff 0 ε).mp (le_trans h0le hstop)
        linarith

end Papers.arxiv_2110_08785
