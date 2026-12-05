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

public import Papers.arxiv_2106_00287.PhaseTwoLowLevels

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
# Sequential List Traversal and Sub-Exponential Complexity Bounds (§5.2)

Formalizes sequential `ProbOracleComp` list traversal (`listMapM`, `isQueryBounded_listMapM`,
`toOuterMeasure_listMapM_compl_le`) without finiteness restrictions on the output carrier, together
with reusable explicit exponential upper bounds (`phaseTwoCoreQueryBound_le_exp`,
`phaseTwoQueryBound_le_exp`, `pruneQueryBound_le_exp`, `branchCount_le_exp`,
`simBoostProduct_le_exp`) used in Theorems 1.2 and 5.8 of Iyer, Tal, and Whitmeyer
(`arXiv:2106.00287`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

/-! ### Sequential List Evaluation Without Finiteness Constraints on Output Carrier -/

section ListTraversal

/-- Sequentially execute `P : β → ProbOracleComp spec α` across a list `bs : List β`. -/
public def listMapM {Query : Type*} {spec : Query → Type} {α β : Type}
    (P : β → ProbOracleComp spec α) : List β → ProbOracleComp spec (List α)
  | [] => pure []
  | b :: bs =>
    P b >>= fun x ↦
      (fun xs ↦ x :: xs) <$> listMapM P bs

/-- Worst-case query bound for `listMapM`. -/
public theorem isQueryBounded_listMapM {Query : Type*} {spec : Query → Type} {α β : Type}
    {P : β → ProbOracleComp spec α} {q : ℕ} :
    ∀ {bs : List β}, (∀ b ∈ bs, ProbOracleComp.IsQueryBounded (P b) q) →
      ProbOracleComp.IsQueryBounded (listMapM P bs) (bs.length * q)
  | [], _ => by
    simp only [listMapM, List.length_nil, Nat.zero_mul]
    exact OracleComp.IsCostBounded.pure [] 0
  | b :: bs, hP => by
    simp only [listMapM, List.length_cons]
    rw [Nat.succ_mul, Nat.add_comm]
    exact (hP b List.mem_cons_self).bind fun _ ↦
      isQueryBounded_map _ (isQueryBounded_listMapM fun b' hb' ↦ hP b' (List.mem_cons_of_mem b hb'))

/-- Union bound on the complement of `List.Forall₂` across `listMapM` (valid for arbitrary output
type `α`, including `ℝ` and `Finset (Fin m) × ℝ`). -/
public theorem toOuterMeasure_listMapM_compl_le {Query : Type*} {spec : Query → Type} {α β : Type}
    (H : (q : ℕ ⊕ Query) → PMF ((probOracleSpec spec) q))
    (P : β → ProbOracleComp spec α) (Good : β → Set α) {δ_b : ℝ} (hδ0 : 0 ≤ δ_b) :
    ∀ (bs : List β),
      (∀ b ∈ bs, ((OracleComp.evalWith H (P b)).toOuterMeasure (Good b)ᶜ).toReal ≤ δ_b) →
      ((OracleComp.evalWith H (listMapM P bs)).toOuterMeasure
        {xs : List α | ¬List.Forall₂ (fun b x ↦ x ∈ Good b) bs xs}).toReal ≤
        (bs.length : ℝ) * δ_b
  | [], _ => by
    have hnot : ([] : List α) ∉
        {xs : List α | ¬List.Forall₂ (fun b x ↦ x ∈ Good b) [] xs} :=
      fun h ↦ h List.Forall₂.nil
    rw [listMapM, OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply, ite_eq_right hnot,
      ENNReal.toReal_zero, List.length_nil, Nat.cast_zero, zero_mul]
  | b :: bs, hG => by
    simp only [listMapM, OracleComp.evalWith_bind, OracleComp.evalWith_map, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm ((bs.length : ℝ) * δ_b) δ_b]
    refine toOuterMeasure_bind_le_add _ _ (Good b) _
      (hG b List.mem_cons_self) (mul_nonneg (Nat.cast_nonneg _) hδ0) fun x hx ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans ?_ (toOuterMeasure_listMapM_compl_le H P Good hδ0 bs
      fun b' hb' ↦ hG b' (List.mem_cons_of_mem b hb'))
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun xs hbad hgood ↦ hbad ?_)
    exact List.Forall₂.cons hx hgood

public theorem forall₂_mem_right {α β : Type*} {R : β → α → Prop} {bs : List β} {xs : List α}
    (h : List.Forall₂ R bs xs) : ∀ x ∈ xs, ∃ b ∈ bs, R b x := by
  induction h with
  | nil => intro _ hx; exact absurd hx List.not_mem_nil
  | @cons b x bs' xs' hbx _ ih =>
    intro x' hx'
    rcases List.mem_cons.mp hx' with rfl | hmem
    · exact ⟨b, List.mem_cons_self, hbx⟩
    · obtain ⟨b', hb', hR⟩ := ih x' hmem
      exact ⟨b', List.mem_cons_of_mem b hb', hR⟩

public theorem forall₂_mem_left {α β : Type*} {R : β → α → Prop} {bs : List β} {xs : List α}
    (h : List.Forall₂ R bs xs) : ∀ b ∈ bs, ∃ x ∈ xs, R b x := by
  induction h with
  | nil => intro _ hb; exact absurd hb List.not_mem_nil
  | @cons b x bs' xs' hbx _ ih =>
    intro b' hb'
    rcases List.mem_cons.mp hb' with rfl | hmem
    · exact ⟨x, List.mem_cons_self, hbx⟩
    · obtain ⟨x', hx', hR⟩ := ih b' hmem
      exact ⟨x', List.mem_cons_of_mem x hx', hR⟩

end ListTraversal

/-! ### Explicit Sub-Exponential Complexity Bounds for Phase 2 and Oracle Pruning -/

section SubexpComplexity

/-- Core Phase-Two `WithCoordAlg` query bound parameterized by truncation degree `ζ`, outer
concentration accuracy `ε_z`, and low-degree Fourier sum accuracy `ε_fc` (shared between Lemma 5.7
and Appendix A). -/
@[expose] public noncomputable def phaseTwoCoreQueryBound
    (m k ζ : ℕ) (ε_z ε_fc δ : ℝ) : ℕ :=
  let M_ζ := ∑ j ∈ range (min k ζ + 1), k.choose j
  let N_cand_max := (k + 1) * max 1 (m ^ k)
  let N_low_max := (ζ + 1) * max 1 (m ^ ζ)
  let t_z := max 1 (fourierSampleCount ε_z ((δ / 2) / (N_cand_max : ℝ)))
  let η_fc := ε_fc / (2 * (M_ζ : ℝ))
  let δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
  let R_imp := samplingInnerReps m (η_fc / 4)
  let m_in := fourierSampleCount (η_fc / 2) δ_fc
  t_z * (N_low_max * (m_in * (m + m ^ 2 * R_imp + 1)))

/-- Fundamental sub-exponential dominance `(k : ℝ) ≤ 4 * Real.exp (Real.sqrt k)`. -/
public theorem nat_cast_le_four_mul_exp_sqrt (k : ℕ) :
    (k : ℝ) ≤ 4 * Real.exp (Real.sqrt (k : ℝ)) := by
  have h1 := Real.add_one_le_exp (Real.sqrt (k : ℝ) / 2)
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  have hexp_sq : Real.exp (Real.sqrt (k : ℝ) / 2) ^ 2 = Real.exp (Real.sqrt (k : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hksq : (Real.sqrt (k : ℝ) / 2 + 1) ^ 2 =
      (k : ℝ) / 4 + Real.sqrt (k : ℝ) + 1 := by
    have : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

/-- Master upper bound on `phaseTwoCoreQueryBound m k ζ (ε / 2) (c_fc * ε) δ` for `1 ≤ m`, `1 ≤ k`,
`1 / 2 ≤ c_fc ≤ 1`, `0 < ε ≤ 1`, and `0 < δ ≤ 1`, keeping `Real.log (2 / δ)` additive in the
exponent (`L` is independent of `δ`!). -/
public theorem phaseTwoCoreQueryBound_le_exp
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (ζ : ℕ)
    {c_fc ε δ : ℝ} (hc0 : 1 / 2 ≤ c_fc) (hc1 : c_fc ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let B := (ζ : ℝ) + Real.sqrt (k : ℝ) + 1
    let L := Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 10)
    (phaseTwoCoreQueryBound m k ζ (ε / 2) (c_fc * ε) δ : ℝ) ≤
      Real.exp (2 * Real.log (2 / δ) + 50 * B * L) := by
  intro B L
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2ε : 2 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have h2δ : 2 ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  set S_arg := (m : ℝ) + (k : ℝ) + 2 / ε + 10
  have hexp1_lt3 : Real.exp 1 ≤ 3 := exp_one_le_three
  have hL2 : 2 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hsq : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt3 2
    have heq : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt_k_ge1 : 1 ≤ Real.sqrt (k : ℝ) := by
    simpa using Real.sqrt_le_sqrt hkR
  have hB2 : 2 ≤ B := by dsimp [B]; linarith [(Nat.cast_nonneg ζ : (0 : ℝ) ≤ ζ)]
  have hBL4 : 4 ≤ B * L := by nlinarith only [hB2, hL2]
  have hexp_c (c : ℕ) (hc : (c : ℝ) ≤ 4 * (B * L)) : (2 : ℝ) ^ c ≤ Real.exp (4 * B * L) := by
    calc (2 : ℝ) ^ c ≤ (Real.exp 1) ^ c := pow_le_pow_left₀ (by norm_num) h2_le_exp1 c
      _ = Real.exp c := by rw [← Real.exp_nat_mul]; simp
      _ ≤ Real.exp (4 * B * L) := Real.exp_le_exp.mpr (by linarith)
  set D := Real.log (2 / δ)
  have hD_nn : 0 ≤ D := Real.log_nonneg (by linarith)
  have hexpD : 2 / δ = Real.exp D := (Real.exp_log (by positivity)).symm
  have hexpL_eq : Real.exp L = S_arg := Real.exp_log (by linarith)
  have hm_le : (m : ℝ) ≤ Real.exp L := by rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hk_le : (k : ℝ) ≤ Real.exp L := by rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hinvε_le : 1 / ε ≤ Real.exp L := by
    have : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
    rw [hexpL_eq]; dsimp [S_arg]; linarith
  -- 1. Bound `M_ζ` and `N_low_max`:
  set M_ζ := ∑ j ∈ range (min k ζ + 1), k.choose j
  have hMζ_pos : 1 ≤ M_ζ := by
    have h0 : 0 ∈ range (min k ζ + 1) := mem_range.mpr (Nat.zero_lt_succ _)
    simpa using single_le_sum (f := fun j ↦ k.choose j) (fun _ _ ↦ Nat.zero_le _) h0
  have hMζ_le : (M_ζ : ℝ) ≤ Real.exp (2 * B * L) := by
    have hnat : M_ζ ≤ (ζ + 1) * k ^ ζ := by
      calc M_ζ ≤ ∑ _j ∈ range (min k ζ + 1), k ^ ζ := sum_le_sum fun j hj ↦ by
            have hj_le : j ≤ ζ := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (min_le_right k ζ)
            exact (nat_choose_le_pow k j).trans (Nat.pow_le_pow_right hk hj_le)
        _ = (min k ζ + 1) * k ^ ζ := by simp
        _ ≤ (ζ + 1) * k ^ ζ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_right k ζ))
    have hζ1 : ((ζ + 1 : ℕ) : ℝ) ≤ Real.exp (B * L) := by
      have h1 : ((ζ + 1 : ℕ) : ℝ) ≤ B * L := by
        push_cast; dsimp [B]
        nlinarith only [hL2, hsqrt_k_ge1, (Nat.cast_nonneg ζ : (0 : ℝ) ≤ ζ)]
      exact h1.trans ((le_add_of_nonneg_left zero_le_one).trans
        (by simpa [add_comm] using Real.add_one_le_exp (B * L)))
    have hkζ : ((k ^ ζ : ℕ) : ℝ) ≤ Real.exp (B * L) := by
      rw [Nat.cast_pow]
      calc (k : ℝ) ^ ζ ≤ (Real.exp L) ^ ζ := pow_le_pow_left₀ (by positivity) hk_le ζ
        _ = Real.exp ((ζ : ℝ) * L) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (B * L) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
    calc (M_ζ : ℝ) ≤ ((ζ + 1 : ℕ) : ℝ) * ((k ^ ζ : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ Real.exp (B * L) * Real.exp (B * L) :=
          mul_le_mul hζ1 hkζ (by positivity) (by positivity)
      _ = Real.exp (2 * B * L) := by rw [← Real.exp_add]; ring_nf
  set N_low_max := (ζ + 1) * max 1 (m ^ ζ)
  have hNlow_pos : 1 ≤ N_low_max := Nat.mul_pos (by omega) (by positivity)
  have hNlow_le : (N_low_max : ℝ) ≤ Real.exp (2 * B * L) := by
    have hmax_m : max 1 (m ^ ζ) = m ^ ζ := max_eq_right (Nat.one_le_pow ζ m hm)
    have hζ1 : ((ζ + 1 : ℕ) : ℝ) ≤ Real.exp (B * L) := by
      have h1 : ((ζ + 1 : ℕ) : ℝ) ≤ B * L := by
        push_cast; dsimp [B]
        nlinarith only [hL2, hsqrt_k_ge1, (Nat.cast_nonneg ζ : (0 : ℝ) ≤ ζ)]
      exact h1.trans ((le_add_of_nonneg_left zero_le_one).trans
        (by simpa [add_comm] using Real.add_one_le_exp (B * L)))
    have hmζ : ((m ^ ζ : ℕ) : ℝ) ≤ Real.exp (B * L) := by
      rw [Nat.cast_pow]
      calc (m : ℝ) ^ ζ ≤ (Real.exp L) ^ ζ := pow_le_pow_left₀ (by positivity) hm_le ζ
        _ = Real.exp ((ζ : ℝ) * L) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (B * L) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))
    dsimp [N_low_max]; rw [hmax_m, Nat.cast_mul]
    exact (mul_le_mul hζ1 hmζ (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  -- 2. Bound `t_z` via `(k : ℝ) ≤ 4 * exp (√k)`:
  set N_cand_max := (k + 1) * max 1 (m ^ k)
  have hNcand_pos : 1 ≤ N_cand_max := Nat.mul_pos (by omega) (by positivity)
  set t_z := max 1 (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)))
  have htz_pos : 1 ≤ t_z := le_max_left 1 _
  have hfsc_log {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
      (fourierSampleCount α β : ℝ) ≤ (2 * Real.log (2 / β) + 1) * max 1 ((1 / α) ^ 2) := by
    have h2β : 1 ≤ 2 / β := (one_le_div hβ0).mpr (by linarith only [hβ1])
    have hlog_nn : 0 ≤ Real.log (2 / β) := Real.log_nonneg h2β
    have hceil := fourierSampleCount_cast_le_add_one (ε := α) (δ := β) (by positivity)
    have hdiv : 2 * Real.log (2 / β) / α ^ 2 = 2 * Real.log (2 / β) * (1 / α) ^ 2 := by
      rw [one_div_pow, div_eq_mul_inv, one_div]
    rw [hdiv] at hceil
    have h1 : 2 * Real.log (2 / β) * (1 / α) ^ 2 ≤
        2 * Real.log (2 / β) * max 1 ((1 / α) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
    have h2 : (1 : ℝ) ≤ 1 * max 1 ((1 / α) ^ 2) := by simp
    linarith only [hceil, h1, h2]
  have htz_le : (t_z : ℝ) ≤ Real.exp (D + 10 * B * L) := by
    have hβ0 : 0 < (δ / 2) / (N_cand_max : ℝ) := by positivity
    have hβ1 : (δ / 2) / (N_cand_max : ℝ) ≤ 1 := by
      refine (div_le_one (by positivity)).mpr ?_
      have : (1 : ℝ) ≤ N_cand_max := by exact_mod_cast hNcand_pos
      linarith
    have harg : 2 / ((δ / 2) / (N_cand_max : ℝ)) ≤
        Real.exp (D + ((k : ℝ) + 3) * L) := by
      have heq : 2 / ((δ / 2) / (N_cand_max : ℝ)) = 2 * (N_cand_max : ℝ) * (2 / δ) := by
        field_simp
      rw [heq, hexpD]
      have hmax_mk : max 1 (m ^ k) = m ^ k := max_eq_right (Nat.one_le_pow k m hm)
      have h2k1 : 2 * ((k + 1 : ℕ) : ℝ) ≤ Real.exp (3 * L) := by
        have h4k : 2 * ((k + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by push_cast; linarith
        have h4 : (4 : ℝ) ≤ Real.exp (2 * L) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2_le_exp1 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (2 * L) := Real.exp_le_exp.mpr (by linarith)
        calc 2 * ((k + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := h4k
          _ ≤ Real.exp (2 * L) * Real.exp L :=
              mul_le_mul h4 hk_le (by positivity) (by positivity)
          _ = Real.exp (3 * L) := by rw [← Real.exp_add]; ring_nf
      have hmk : ((m ^ k : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * L) := by
        rw [Nat.cast_pow]
        exact (pow_le_pow_left₀ (by positivity) hm_le k).trans_eq (by rw [← Real.exp_nat_mul])
      have hNc : 2 * (N_cand_max : ℝ) ≤ Real.exp (((k : ℝ) + 3) * L) := by
        dsimp [N_cand_max]; rw [hmax_mk, Nat.cast_mul, ← mul_assoc]
        exact (mul_le_mul h2k1 hmk (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
      exact (mul_le_mul_of_nonneg_right hNc (Real.exp_pos D).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    have hlog_β : Real.log (2 / ((δ / 2) / (N_cand_max : ℝ))) ≤ D + ((k : ℝ) + 3) * L :=
      (Real.log_le_iff_le_exp (by positivity)).mpr harg
    have hk_exp : (k : ℝ) + 3 ≤ Real.exp (4 * B * L) := by
      have hk4 := nat_cast_le_four_mul_exp_sqrt k
      have hsqrt_le : Real.sqrt (k : ℝ) ≤ B * L := by
        dsimp [B]; nlinarith only [hL2, hsqrt_k_ge1, (Nat.cast_nonneg ζ : (0 : ℝ) ≤ ζ)]
      have hexp_s : Real.exp (Real.sqrt (k : ℝ)) ≤ Real.exp (B * L) := Real.exp_le_exp.mpr hsqrt_le
      have h8 : (8 : ℝ) ≤ Real.exp (3 * B * L) :=
        (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
      have h1 : 1 ≤ Real.exp (B * L) := Real.one_le_exp (by positivity)
      calc (k : ℝ) + 3 ≤ 8 * Real.exp (B * L) := by linarith only [hk4, hexp_s, h1]
        _ ≤ Real.exp (3 * B * L) * Real.exp (B * L) :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = Real.exp (4 * B * L) := by rw [← Real.exp_add]; ring_nf
    have h2log1 : 2 * Real.log (2 / ((δ / 2) / (N_cand_max : ℝ))) + 1 ≤
        Real.exp (D + 6 * B * L) := by
      have hD_exp : 2 * D + 1 ≤ 3 * Real.exp D := by
        have := Real.add_one_le_exp D
        have h1 : 1 ≤ Real.exp D := Real.one_le_exp hD_nn
        linarith only [this, h1]
      have hL_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      have hprod : 2 * (((k : ℝ) + 3) * L) ≤ 2 * Real.exp (5 * B * L) := by
        have hm1 := mul_le_mul hk_exp hL_exp (by positivity) (by positivity)
        rw [← Real.exp_add] at hm1
        have hle5 : 4 * B * L + L ≤ 5 * B * L := by nlinarith only [hB2, hL2]
        linarith only [hm1, Real.exp_le_exp.mpr hle5]
      have hsum : 2 * (D + ((k : ℝ) + 3) * L) + 1 ≤
          5 * (Real.exp D * Real.exp (5 * B * L)) := by
        have h1D : 1 ≤ Real.exp D := Real.one_le_exp hD_nn
        have h1B : 1 ≤ Real.exp (5 * B * L) := Real.one_le_exp (by positivity)
        nlinarith only [hD_exp, hprod, h1D, h1B]
      have h5 : (5 : ℝ) ≤ Real.exp (B * L) :=
        (by norm_num : (5 : ℝ) ≤ 2 ^ 3).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
      calc 2 * Real.log (2 / ((δ / 2) / (N_cand_max : ℝ))) + 1
          ≤ 2 * (D + ((k : ℝ) + 3) * L) + 1 := by linarith only [hlog_β]
        _ ≤ 5 * (Real.exp D * Real.exp (5 * B * L)) := hsum
        _ ≤ Real.exp (B * L) * (Real.exp D * Real.exp (5 * B * L)) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = Real.exp (D + 6 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hinv_α : max 1 ((1 / (ε / 2)) ^ 2) ≤ Real.exp (4 * B * L) := by
      refine max_le (Real.one_le_exp (by positivity)) ?_
      rw [show 1 / (ε / 2) = 2 * (1 / ε) by field_simp, mul_pow]
      have h4 : (2 : ℝ) ^ 2 ≤ Real.exp (2 * B * L) :=
        (by norm_num : (2 : ℝ) ^ 2 ≤ 2 ^ 2).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 2).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
      have he2 : (1 / ε) ^ 2 ≤ Real.exp (2 * B * L) :=
        (pow_le_pow_left₀ (by positivity) hinvε_le 2).trans
          (by rw [← Real.exp_nat_mul]; push_cast; exact Real.exp_le_exp.mpr (by nlinarith only [hB2,
            hL2]))
      exact (mul_le_mul h4 he2 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    have hfsc := hfsc_log (by positivity : 0 < ε / 2) hβ0 hβ1
    have hmaxR : (t_z : ℝ) =
        max (1 : ℝ) (fourierSampleCount (ε / 2) ((δ / 2) / (N_cand_max : ℝ)) : ℝ) := by
      dsimp [t_z]; exact_mod_cast rfl
    rw [hmaxR]
    refine max_le (Real.one_le_exp (by positivity)) ?_
    exact hfsc.trans ((mul_le_mul h2log1 hinv_α (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf))
  -- 3. Bound `η_fc`, `m_in`, and `m + m^2 * R_imp + 1`:
  set η_fc := (c_fc * ε) / (2 * (M_ζ : ℝ))
  have hη_pos : 0 < η_fc := by positivity
  have hη_le_half : η_fc ≤ 1 / 2 := by
    dsimp [η_fc]
    have hM1 : (1 : ℝ) ≤ M_ζ := by exact_mod_cast hMζ_pos
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith only [hc0, hc1, hε0, hε1, hM1])
  have hinv_η : 1 / η_fc ≤ Real.exp (5 * B * L) := by
    have heq : 1 / η_fc = (2 / c_fc) * (M_ζ : ℝ) * (1 / ε) := by dsimp [η_fc]; field_simp
    rw [heq]
    have h2c : 2 / c_fc ≤ 4 := (div_le_iff₀ (by linarith only [hc0])).mpr (by linarith only [hc0])
    have h4 : (4 : ℝ) ≤ Real.exp (2 * B * L) :=
      (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 2).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have he1 : 1 / ε ≤ Real.exp (B * L) :=
      hinvε_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2]))
    calc (2 / c_fc) * (M_ζ : ℝ) * (1 / ε)
        ≤ Real.exp (2 * B * L) * Real.exp (2 * B * L) * Real.exp (B * L) :=
          mul_le_mul (mul_le_mul (h2c.trans h4) hMζ_le (by positivity) (by positivity))
            he1 (by positivity) (by positivity)
      _ = Real.exp (5 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set δ_fc := (δ / 2) / ((t_z : ℝ) * (N_low_max : ℝ))
  have hδfc_pos : 0 < δ_fc := by positivity
  have hδfc_le1 : δ_fc ≤ 1 := by
    dsimp [δ_fc]
    have ht1 : (1 : ℝ) ≤ t_z := by exact_mod_cast htz_pos
    have hn1 : (1 : ℝ) ≤ N_low_max := by exact_mod_cast hNlow_pos
    exact (div_le_one (by positivity)).mpr (by nlinarith only [hδ1, ht1, hn1])
  have hm_in_le : (fourierSampleCount (η_fc / 2) δ_fc : ℝ) ≤ Real.exp (D + 22 * B * L) := by
    have h2_δfc : 2 / δ_fc ≤ Real.exp (2 * D + 13 * B * L) := by
      have heq : 2 / δ_fc = 2 * (t_z : ℝ) * (N_low_max : ℝ) * (2 / δ) := by
        dsimp [δ_fc]; field_simp
      rw [heq, hexpD]
      have h2e : (2 : ℝ) ≤ Real.exp (B * L) :=
        h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith only [hBL4]))
      calc 2 * (t_z : ℝ) * (N_low_max : ℝ) * Real.exp D
          ≤ Real.exp (B * L) * Real.exp (D + 10 * B * L) * Real.exp (2 * B * L) * Real.exp D :=
            mul_le_mul (mul_le_mul (mul_le_mul h2e htz_le (by positivity) (by positivity))
              hNlow_le (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
        _ = Real.exp (2 * D + 13 * B * L) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
    have hlog_δfc : Real.log (2 / δ_fc) ≤ 2 * D + 13 * B * L :=
      (Real.log_le_iff_le_exp (by positivity)).mpr h2_δfc
    have h2log1 : 2 * Real.log (2 / δ_fc) + 1 ≤ Real.exp (D + 10 * B * L) := by
      have h4D : 4 * D + 1 ≤ 5 * Real.exp D := by
        have := Real.add_one_le_exp D
        have h1 : 1 ≤ Real.exp D := Real.one_le_exp hD_nn
        linarith only [this, h1]
      have h26 : 26 * (B * L) ≤ 26 * Real.exp (B * L) := by
        linarith [Real.add_one_le_exp (B * L)]
      have h31 : (31 : ℝ) ≤ Real.exp (9 * B * L) :=
        (by norm_num : (31 : ℝ) ≤ 2 ^ 5).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 5).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
      have h1D : 1 ≤ Real.exp D := Real.one_le_exp hD_nn
      have h1B : 1 ≤ Real.exp (B * L) := Real.one_le_exp (by positivity)
      calc 2 * Real.log (2 / δ_fc) + 1
          ≤ 4 * D + 1 + 26 * (B * L) := by linarith only [hlog_δfc]
        _ ≤ 31 * (Real.exp D * Real.exp (B * L)) := by nlinarith only [h4D, h26, h1D, h1B]
        _ ≤ Real.exp (9 * B * L) * (Real.exp D * Real.exp (B * L)) :=
            mul_le_mul_of_nonneg_right h31 (by positivity)
        _ = Real.exp (D + 10 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hinv_η2 : max 1 ((1 / (η_fc / 2)) ^ 2) ≤ Real.exp (12 * B * L) := by
      refine max_le (Real.one_le_exp (by positivity)) ?_
      rw [show 1 / (η_fc / 2) = 2 * (1 / η_fc) by field_simp, mul_pow]
      have h4 : (2 : ℝ) ^ 2 ≤ Real.exp (2 * B * L) :=
        (by norm_num : (2 : ℝ) ^ 2 ≤ 2 ^ 2).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 2).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
      have he10 : (1 / η_fc) ^ 2 ≤ Real.exp (10 * B * L) :=
        (pow_le_pow_left₀ (by positivity) hinv_η 2).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      exact (mul_le_mul h4 he10 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    exact (hfsc_log (α := η_fc / 2) (by positivity) hδfc_pos hδfc_le1).trans
      ((mul_le_mul h2log1 hinv_η2 (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf))
  set R_imp := samplingInnerReps m (η_fc / 4)
  have hqA_le : ((m + m ^ 2 * R_imp + 1 : ℕ) : ℝ) ≤ Real.exp (16 * B * L) := by
    have hmax_m : max 1 (m : ℝ) = m := max_eq_right hmR
    have hm1 : (m : ℝ) ≤ Real.exp (B * L) :=
      hm_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2]))
    have hlog_le : Real.log (max 1 (m : ℝ) / (η_fc / 4)) ≤ 7 * B * L := by
      rw [hmax_m, show (m : ℝ) / (η_fc / 4) = 4 * (m : ℝ) * (1 / η_fc) by field_simp]
      refine (Real.log_le_iff_le_exp (by positivity)).mpr ?_
      have h4m : 4 * (m : ℝ) ≤ Real.exp (2 * B * L) := by
        have h4 : (4 : ℝ) ≤ Real.exp (B * L) :=
          (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
            ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 2).trans
              (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
        exact (mul_le_mul h4 hm1 (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
      exact (mul_le_mul h4m hinv_η (by positivity) (by positivity)).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    have h1_mη : 1 ≤ (m : ℝ) / (η_fc / 4) :=
      (one_le_div (by positivity)).mpr (by linarith only [hmR, hη_le_half])
    have hlog_η_nn : 0 ≤ Real.log ((m : ℝ) / (η_fc / 4)) := Real.log_nonneg h1_mη
    have hR_le : (R_imp : ℝ) ≤ 6 * Real.exp (9 * B * L) := by
      have hprod : 4 * (m : ℝ) * (7 * B * L) + 2 ≤ 6 * Real.exp (9 * B * L) := by
        have hm_mul : (m : ℝ) * (B * L) ≤ Real.exp (2 * B * L) := by
          have hb1 : B * L ≤ Real.exp (B * L) := by linarith [Real.add_one_le_exp (B * L)]
          exact (mul_le_mul hm1 hb1 (by positivity) (by positivity)).trans_eq
            (by rw [← Real.exp_add]; ring_nf)
        have h1_9 : 1 ≤ Real.exp (9 * B * L) := Real.one_le_exp (by positivity)
        have h30 : (30 : ℝ) ≤ 6 * Real.exp (7 * B * L) := by
          have : (5 : ℝ) ≤ Real.exp (7 * B * L) :=
            (by norm_num : (5 : ℝ) ≤ 2 ^ 3).trans
              ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans
                (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
          linarith only [this]
        have hexp9 : Real.exp (7 * B * L) * Real.exp (2 * B * L) = Real.exp (9 * B * L) := by
          rw [← Real.exp_add]; ring_nf
        have hmul_30 := mul_le_mul h30 hm_mul (by positivity) (by positivity)
        rw [mul_assoc, hexp9] at hmul_30
        have hmBL_ge1 : 1 ≤ (m : ℝ) * (B * L) := by nlinarith only [hmR, hBL4]
        have h28 : 4 * (m : ℝ) * (7 * B * L) = 28 * ((m : ℝ) * (B * L)) := by ring
        linarith only [hmul_30, hmBL_ge1, h28]
      have hR_ub := samplingInnerReps_cast_le_add_two (m := m) (δ := η_fc / 4)
        (by rw [hmax_m]; positivity)
      have hm_log := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 4 * (m : ℝ))
      linarith only [hR_ub, hm_log, hprod]
    have hm2 : (m : ℝ) ^ 2 ≤ Real.exp (2 * B * L) :=
      (pow_le_pow_left₀ (by positivity) hm1 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h8 : (8 : ℝ) ≤ Real.exp (5 * B * L) :=
      (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    push_cast
    have h1_2 : (m : ℝ) ≤ Real.exp (2 * B * L) * Real.exp (9 * B * L) := by
      calc (m : ℝ) ≤ Real.exp (2 * B * L) * 1 := by
            rw [mul_one]; exact hm_le.trans (Real.exp_le_exp.mpr (by nlinarith only [hB2, hL2]))
        _ ≤ Real.exp (2 * B * L) * Real.exp (9 * B * L) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
    have h1_prod : (1 : ℝ) ≤ Real.exp (2 * B * L) * Real.exp (9 * B * L) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
        (Real.one_le_exp (by positivity))
    have hmain : (m : ℝ) + (m : ℝ) ^ 2 * (R_imp : ℝ) + 1 ≤
        8 * (Real.exp (2 * B * L) * Real.exp (9 * B * L)) := by
      have hr1 := mul_le_mul_of_nonneg_left hR_le (sq_nonneg (m : ℝ))
      have hr2 := mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ 6 * Real.exp (9 * B * L))
      linarith only [h1_2, h1_prod, hr1, hr2]
    calc (m : ℝ) + (m : ℝ) ^ 2 * (R_imp : ℝ) + 1
        ≤ 8 * (Real.exp (2 * B * L) * Real.exp (9 * B * L)) := hmain
      _ ≤ Real.exp (5 * B * L) * (Real.exp (2 * B * L) * Real.exp (9 * B * L)) :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = Real.exp (16 * B * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  -- 4. Multiply all 4 factors:
  change ((t_z * (N_low_max * (fourierSampleCount (η_fc / 2) δ_fc *
      (m + m ^ 2 * R_imp + 1))) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul t_z, Nat.cast_mul N_low_max,
    Nat.cast_mul (fourierSampleCount (η_fc / 2) δ_fc)]
  calc (t_z : ℝ) * ((N_low_max : ℝ) *
          ((fourierSampleCount (η_fc / 2) δ_fc : ℝ) *
            ((m + m ^ 2 * R_imp + 1 : ℕ) : ℝ)))
      ≤ Real.exp (D + 10 * B * L) * (Real.exp (2 * B * L) *
          (Real.exp (D + 22 * B * L) * Real.exp (16 * B * L))) :=
        mul_le_mul htz_le (mul_le_mul hNlow_le
          (mul_le_mul hm_in_le hqA_le (by positivity) (by positivity))
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * D + 50 * B * L) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Explicit $\log(1/\delta) \cdot 2^{\tilde{O}(\sqrt{k/\varepsilon})}$ complexity bound for
`phaseTwoQueryBound` (Lemma 5.7, `main-no-comments.tex:1311-1315`). -/
public theorem phaseTwoQueryBound_le_exp
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 10)
    (phaseTwoQueryBound m k ε δ : ℝ) ≤
      Real.exp (2 * Real.log (2 / δ) + 150 * (Real.sqrt ((k : ℝ) / ε) + 1) * L ^ 2) := by
  intro L
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hL1 : 1 ≤ L := by
    dsimp [L]
    refine (Real.le_log_iff_exp_le (by positivity)).mpr ?_
    have : Real.exp 1 ≤ 3 := exp_one_le_three
    linarith [show (0 : ℝ) ≤ m by positivity, show (0 : ℝ) ≤ k by positivity,
      show (0 : ℝ) ≤ 2 / ε by positivity]
  by_cases hε_eq1 : 1 ≤ ε
  · rw [phaseTwoQueryBound_of_one_le hk0 hε_eq1, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hcore : phaseTwoQueryBound m k ε δ =
        phaseTwoCoreQueryBound m k (phaseTwoDegree k ε) (ε / 2) (1 * ε) δ := by
      rw [phaseTwoQueryBound_of_lt_one hk0 hε_eq1]; simp [phaseTwoCoreQueryBound]
    rw [hcore]
    have hexp := phaseTwoCoreQueryBound_le_exp hm hk (phaseTwoDegree k ε)
      (by norm_num) le_rfl hε0 hε1 hδ0 hδ1
    dsimp only at hexp
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    have hlog_le : Real.log (1 / ε) ≤ L := by
      dsimp [L]
      have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      exact Real.log_le_log (by positivity)
        (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε0 hε1)
    have hζ_le : (phaseTwoDegree k ε : ℝ) ≤ Real.sqrt ((k : ℝ) / ε) * L := by
      have hfl : (phaseTwoDegree k ε : ℝ) ≤ Real.sqrt ((k : ℝ) / ε) * Real.log (1 / ε) :=
        Nat.floor_le (by positivity)
      exact hfl.trans (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _))
    have hsqrt_k : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) / ε) :=
      Real.sqrt_le_sqrt
        ((le_div_iff₀ hε0).mpr (by nlinarith only [hε1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
    have hB_le : ((phaseTwoDegree k ε : ℝ) + Real.sqrt (k : ℝ) + 1) * L ≤
        3 * (Real.sqrt ((k : ℝ) / ε) + 1) * L ^ 2 := by
      nlinarith only [hL1, hζ_le, hsqrt_k, Real.sqrt_nonneg ((k : ℝ) / ε)]
    linarith only [hB_le]

/-- Polynomial (`exp(150 * L)`) upper bound on the `WithCoordAlg` query cost of
`algReduceOracles`. -/
public theorem pruneQueryBound_le_exp
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := Real.log ((m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10)
    ((pruneRoundCount k (min 2 ε) δ * pruneRoundQueryBound m k ε δ : ℕ) : ℝ) ≤
      Real.exp (150 * L) := by
  intro L
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2ε : 2 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have h2δ : 2 ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  set S_arg := (m : ℝ) + (k : ℝ) + 2 / ε + 2 / δ + 10
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL2 : 2 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h : Real.exp 1 ≤ 3 := exp_one_le_three
    have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le h 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq; linarith
  have hexpL_eq : Real.exp L = S_arg := Real.exp_log (by linarith)
  have hm_le : (m : ℝ) ≤ Real.exp L := by rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hk_le : (k : ℝ) ≤ Real.exp L := by rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hinvε_le : 1 / ε ≤ Real.exp L := by
    have : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
    rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hinvδ_le : 1 / δ ≤ Real.exp L := by
    have : 1 / δ ≤ 2 / δ := div_le_div_of_nonneg_right (by norm_num) hδ0.le
    rw [hexpL_eq]; dsimp [S_arg]; linarith
  have hmin_ε : min 2 ε = ε := min_eq_right (by linarith)
  set m_rounds := pruneRoundCount k (min 2 ε) δ
  have hm_rounds_le : (m_rounds : ℝ) ≤ Real.exp (10 * L) := by
    have hlog2δ : Real.log (2 / δ) ≤ 2 * (1 / δ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by rw [div_eq_mul_one_div]; linarith)
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by linarith)
    have hnum : 60 * ((k : ℝ) + Real.log (2 / δ)) ≤ 180 * Real.exp L := by
      linarith [hk_le, hinvδ_le]
    have he2 : (1 / ε) ^ 2 ≤ Real.exp (2 * L) :=
      (pow_le_pow_left₀ (by positivity) hinvε_le 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have hfrac : 60 * ((k : ℝ) + Real.log (2 / δ)) / ε ^ 2 ≤ 180 * Real.exp (3 * L) := by
      rw [div_eq_mul_inv, ← inv_pow, ← one_div]
      exact (mul_le_mul hnum he2 (by positivity) (by positivity)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; ring_nf)
    have h256 : (182 : ℝ) ≤ Real.exp (7 * L) :=
      (by norm_num : (182 : ℝ) ≤ 2 ^ 8).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 8).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have h1_3 : (1 : ℝ) ≤ Real.exp (3 * L) := Real.one_le_exp (by positivity)
    have hpr : (m_rounds : ℝ) ≤
        max 0 (60 * ((k : ℝ) + Real.log (2 / δ)) / (min 2 ε) ^ 2) + 2 :=
      pruneRoundCount_cast_le_max_add_two k (min 2 ε) δ
    rw [hmin_ε, max_eq_right (by positivity)] at hpr
    calc (m_rounds : ℝ)
        ≤ 182 * Real.exp (3 * L) := by linarith
      _ ≤ Real.exp (7 * L) * Real.exp (3 * L) :=
          mul_le_mul_of_nonneg_right h256 (by positivity)
      _ = Real.exp (10 * L) := by rw [← Real.exp_add]; ring_nf
  -- Notice `pruneRoundQueryBound m k ε δ` has the exact same structure as
  -- `phaseOneSingleQueryBound`
  -- at `κ = 1`:
  set H := lambdaCoordHorizon k
  have hclog_le : Nat.clog 2 (10 * k) ≤ 10 * k := by
    simpa [Nat.clog_pow 2 (10 * k) (by norm_num)] using
      Nat.clog_mono_right 2 (Nat.lt_two_pow_self (n := 10 * k)).le
  have hH1_le : (H : ℝ) + 1 ≤ Real.exp (5 * L) := by
    have hcR : (H : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast lambdaCoordHorizon_le_ten_mul k
    have h16 : (11 : ℝ) ≤ Real.exp (4 * L) :=
      (by norm_num : (11 : ℝ) ≤ 2 ^ 4).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 4).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have h1L : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp (by positivity)
    calc (H : ℝ) + 1 ≤ 11 * Real.exp L := by linarith
      _ ≤ Real.exp (4 * L) * Real.exp L := mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = Real.exp (5 * L) := by rw [← Real.exp_add]; ring_nf
  set ε_acc := (min 2 ε) ^ 2 / (96 * max 1 (m : ℝ))
  have hε_acc_pos : 0 < ε_acc := by dsimp [ε_acc]; rw [hmin_ε]; positivity
  have hε_acc_le1 : ε_acc ≤ 1 / 96 := by
    dsimp [ε_acc]; rw [hmin_ε]
    have h1 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
    have h2 : (96 : ℝ) ≤ 96 * max 1 (m : ℝ) :=
      le_mul_of_one_le_right (by norm_num) (le_max_left 1 _)
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith only [h1, h2])
  have hinv_εacc : 1 / ε_acc ≤ Real.exp (8 * L) := by
    have hmax_m : max 1 (m : ℝ) = m := max_eq_right hmR
    have heq : 1 / ε_acc = 96 * (m : ℝ) * (1 / ε) ^ 2 := by
      dsimp [ε_acc]; rw [hmin_ε, hmax_m]; field_simp
    rw [heq]
    have h96 : (96 : ℝ) ≤ Real.exp (5 * L) :=
      (by norm_num : (96 : ℝ) ≤ 2 ^ 7).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 7).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have he2 : (1 / ε) ^ 2 ≤ Real.exp (2 * L) :=
      (pow_le_pow_left₀ (by positivity) hinvε_le 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    calc 96 * (m : ℝ) * (1 / ε) ^ 2
        ≤ Real.exp (5 * L) * Real.exp L * Real.exp (2 * L) :=
          mul_le_mul (mul_le_mul h96 hm_le (by positivity) (by positivity))
            he2 (by positivity) (by positivity)
      _ = Real.exp (8 * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set δ_round := δ / (2 * (m_rounds : ℝ))
  have hm_rounds_pos : 1 ≤ m_rounds := pruneRoundCount_pos k (min 2 ε) δ
  have hδr_pos : 0 < δ_round := by positivity
  have hδr_le1 : δ_round ≤ 1 := by
    dsimp [δ_round]
    have : (1 : ℝ) ≤ m_rounds := by exact_mod_cast hm_rounds_pos
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hinv_δr : 1 / δ_round ≤ Real.exp (12 * L) := by
    have heq : 1 / δ_round = 2 * (m_rounds : ℝ) * (1 / δ) := by dsimp [δ_round]; field_simp
    rw [heq]
    have h2 : (2 : ℝ) ≤ Real.exp L := h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith))
    calc 2 * (m_rounds : ℝ) * (1 / δ)
        ≤ Real.exp L * Real.exp (10 * L) * Real.exp L :=
          mul_le_mul (mul_le_mul h2 hm_rounds_le (by positivity) (by positivity))
            hinvδ_le (by positivity) (by positivity)
      _ = Real.exp (12 * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set ε_d := (ε_acc / 2) / ((H : ℝ) + 1)
  have hεd_pos : 0 < ε_d := by positivity
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) + 1 := by linarith [(Nat.cast_nonneg H : (0 : ℝ) ≤ H)]
  have hεd_le1 : ε_d ≤ 1 / 192 := by
    dsimp [ε_d]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      (by nlinarith only [hε_acc_le1, hH_ge1])
  have hinv_εd : 1 / ε_d ≤ Real.exp (14 * L) := by
    have heq : 1 / ε_d = 2 * ((H : ℝ) + 1) * (1 / ε_acc) := by dsimp [ε_d]; field_simp
    rw [heq]
    have h2 : (2 : ℝ) ≤ Real.exp L :=
      h2_le_exp1.trans (Real.exp_le_exp.mpr (by linarith only [hL2]))
    calc 2 * ((H : ℝ) + 1) * (1 / ε_acc)
        ≤ Real.exp L * Real.exp (5 * L) * Real.exp (8 * L) :=
          mul_le_mul (mul_le_mul h2 hH1_le (by positivity) (by positivity))
            hinv_εacc (by positivity) (by positivity)
      _ = Real.exp (14 * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set η := min (1 / 2) (ε_d / 12)
  have hη_eq : η = ε_d / 12 := min_eq_right (by linarith only [hεd_le1])
  have hmIn_le : (fourierSampleCount η (ε_d / 4) : ℝ) ≤ Real.exp (48 * L) := by
    rw [hη_eq]
    have hub := fourierSampleCount_le_inv (α := ε_d / 12) (β := ε_d / 4)
      (by positivity) (by linarith only [hεd_le1]) (by positivity) (by linarith only [hεd_le1])
    have h1 : 5 * (1 / (ε_d / 4)) * (1 / (ε_d / 12)) ^ 2 = 2880 * (1 / ε_d) ^ 3 := by
      field_simp; ring
    rw [h1] at hub
    have h2880 : (2880 : ℝ) ≤ Real.exp (6 * L) :=
      (by norm_num : (2880 : ℝ) ≤ 2 ^ 12).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 12).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have he3 : (1 / ε_d) ^ 3 ≤ Real.exp (42 * L) :=
      (pow_le_pow_left₀ (by positivity) hinv_εd 3).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    exact hub.trans ((mul_le_mul h2880 he3 (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf))
  set δ_pair := δ_round / (max 1 (m : ℝ) * ((H : ℝ) + 1))
  have hδp_pos : 0 < δ_pair := by positivity
  have hδp_le1 : δ_pair ≤ 1 := by
    dsimp [δ_pair]
    have hd1 : 1 ≤ max 1 (m : ℝ) * ((H : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hH_ge1
    exact (div_le_one (by positivity)).mpr (hδr_le1.trans hd1)
  have hmOut_le : (fourierSampleCount (ε_d / 2) δ_pair : ℝ) ≤ Real.exp (50 * L) := by
    have hub := fourierSampleCount_le_inv (α := ε_d / 2) (β := δ_pair)
      (by positivity) (by linarith only [hεd_le1]) hδp_pos hδp_le1
    have hmax_m : max 1 (m : ℝ) = m := max_eq_right hmR
    have h1 : 5 * (1 / δ_pair) * (1 / (ε_d / 2)) ^ 2 =
        20 * ((m : ℝ) * ((H : ℝ) + 1) * (1 / δ_round)) * (1 / ε_d) ^ 2 := by
      dsimp [δ_pair]; rw [hmax_m]; field_simp; ring
    rw [h1] at hub
    have h20 : (20 : ℝ) ≤ Real.exp (4 * L) :=
      (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 5).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have he2 : (1 / ε_d) ^ 2 ≤ Real.exp (28 * L) :=
      (pow_le_pow_left₀ (by positivity) hinv_εd 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have hmid : (m : ℝ) * ((H : ℝ) + 1) * (1 / δ_round) ≤ Real.exp (18 * L) :=
      (mul_le_mul (mul_le_mul hm_le hH1_le (by positivity) (by positivity)) hinv_δr
        (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add, ← Real.exp_add]; ring_nf)
    exact hub.trans ((mul_le_mul (mul_le_mul h20 hmid (by positivity) (by positivity)) he2
      (by positivity) (by positivity)).trans_eq (by rw [← Real.exp_add, ← Real.exp_add]; ring_nf))
  set δ_imp := ε_acc / (8 * ((H : ℝ) + 1))
  have hinv_δimp : 1 / δ_imp ≤ Real.exp (15 * L) := by
    have heq : 1 / δ_imp = 8 * ((H : ℝ) + 1) * (1 / ε_acc) := by dsimp [δ_imp]; field_simp
    rw [heq]
    have h8 : (8 : ℝ) ≤ Real.exp (2 * L) :=
      (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 3).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    calc 8 * ((H : ℝ) + 1) * (1 / ε_acc)
        ≤ Real.exp (2 * L) * Real.exp (5 * L) * Real.exp (8 * L) :=
          mul_le_mul (mul_le_mul h8 hH1_le (by positivity) (by positivity))
            hinv_εacc (by positivity) (by positivity)
      _ = Real.exp (15 * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  set R_imp := samplingInnerReps m δ_imp
  have hqA_le : ((m + m ^ 2 * R_imp + 1 : ℕ) : ℝ) ≤ Real.exp (25 * L) := by
    have hmax_m : max 1 (m : ℝ) = m := max_eq_right hmR
    have hlog_le : Real.log (max 1 (m : ℝ) / δ_imp) ≤ 16 * L := by
      rw [hmax_m, div_eq_mul_one_div]
      exact (Real.log_le_iff_le_exp (by positivity)).mpr
        ((mul_le_mul hm_le hinv_δimp (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf))
    have hδ_imp_le1 : δ_imp ≤ 1 := by
      dsimp [δ_imp]
      exact (div_le_one (by positivity)).mpr (by linarith only [hε_acc_le1, hH_ge1])
    have hmδ_ge1 : 1 ≤ (m : ℝ) / δ_imp := (one_le_div (by positivity)).mpr (hδ_imp_le1.trans hmR)
    have hlog_imp_nn : 0 ≤ Real.log ((m : ℝ) / δ_imp) := Real.log_nonneg hmδ_ge1
    have hR_le : (R_imp : ℝ) ≤ Real.exp (20 * L) := by
      have h66 : (66 : ℝ) ≤ Real.exp (18 * L) :=
        (by norm_num : (66 : ℝ) ≤ 2 ^ 7).trans
          ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 7).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
      have hmL : (m : ℝ) * L ≤ Real.exp (2 * L) := by
        have hL_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        exact (mul_le_mul hm_le hL_exp (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
      have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L) := Real.one_le_exp (by positivity)
      have hR_ub := samplingInnerReps_cast_le_add_two (m := m) (δ := δ_imp)
        (by rw [hmax_m]; positivity)
      have hm_mul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 4 * (m : ℝ))
      have hlin : 4 * (m : ℝ) * (16 * L) + 2 ≤ 66 * Real.exp (2 * L) := by
        linarith only [hmL, h1_2]
      calc (R_imp : ℝ)
          ≤ 66 * Real.exp (2 * L) := by linarith only [hR_ub, hm_mul, hlin]
        _ ≤ Real.exp (18 * L) * Real.exp (2 * L) := mul_le_mul_of_nonneg_right h66 (by positivity)
        _ = Real.exp (20 * L) := by rw [← Real.exp_add]; ring_nf
    have hm2 : (m : ℝ) ^ 2 ≤ Real.exp (2 * L) :=
      (pow_le_pow_left₀ (by positivity) hm_le 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h3 : (3 : ℝ) ≤ Real.exp (3 * L) :=
      (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 2).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    push_cast
    have h1 : (m : ℝ) ≤ Real.exp (2 * L) * Real.exp (20 * L) := by
      calc (m : ℝ) ≤ Real.exp (2 * L) * 1 := by
            rw [mul_one]; exact hm_le.trans (Real.exp_le_exp.mpr (by linarith only [hL2]))
        _ ≤ Real.exp (2 * L) * Real.exp (20 * L) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
    have h2 : (1 : ℝ) ≤ Real.exp (2 * L) * Real.exp (20 * L) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
        (Real.one_le_exp (by positivity))
    calc (m : ℝ) + (m : ℝ) ^ 2 * (R_imp : ℝ) + 1
        ≤ 3 * (Real.exp (2 * L) * Real.exp (20 * L)) := by
          have hmR_mul := mul_le_mul hm2 hR_le (by positivity) (by positivity)
          linarith only [h1, h2, hmR_mul]
      _ ≤ Real.exp (3 * L) * (Real.exp (2 * L) * Real.exp (20 * L)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = Real.exp (25 * L) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  change ((m_rounds * (((H + 1) * (fourierSampleCount (ε_d / 2) δ_pair *
      (m * fourierSampleCount η (ε_d / 4)))) * (m + m ^ 2 * R_imp + 1)) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul m_rounds,
    Nat.cast_mul ((H + 1) * (fourierSampleCount (ε_d / 2) δ_pair *
      (m * fourierSampleCount η (ε_d / 4)))),
    Nat.cast_mul (H + 1), Nat.cast_mul (fourierSampleCount (ε_d / 2) δ_pair),
    Nat.cast_mul m, Nat.cast_add H 1, Nat.cast_one]
  calc (m_rounds : ℝ) * ((((H : ℝ) + 1) * ((fourierSampleCount (ε_d / 2) δ_pair : ℝ) *
          ((m : ℝ) * (fourierSampleCount η (ε_d / 4) : ℝ)))) *
          ((m + m ^ 2 * R_imp + 1 : ℕ) : ℝ))
      ≤ Real.exp (10 * L) * (((Real.exp (5 * L) * (Real.exp (50 * L) *
          (Real.exp L * Real.exp (48 * L))))) * Real.exp (25 * L)) :=
        mul_le_mul hm_rounds_le (mul_le_mul (mul_le_mul hH1_le
          (mul_le_mul hmOut_le (mul_le_mul hm_le hmIn_le (by positivity) (by positivity))
            (by positivity) (by positivity)) (by positivity) (by positivity)) hqA_le
          (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (139 * L) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (150 * L) := Real.exp_le_exp.mpr (by linarith)


/-- Reusable bound on `(branchFactor ε + 1) ^ branchDepth k κ (1 / 20)` for `0 < ε ≤ 1`. -/
public theorem branchCount_le_exp (k κ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let L := Real.log ((k : ℝ) + 2 / ε + 10)
    (((branchFactor ε + 1) ^ branchDepth k κ (1 / 20) : ℕ) : ℝ) ≤
      Real.exp (30 * (((k / κ : ℕ) : ℝ) + 5) * L) := by
  intro L
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL2 : 2 ≤ L := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h : Real.exp 1 ≤ 3 := exp_one_le_three
    have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le h 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    have h2e : 2 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hexpL : Real.exp L = (k : ℝ) + 2 / ε + 10 := Real.exp_log (by positivity)
  have hmin_ε : min 2 ε = ε := min_eq_right (by linarith)
  have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hlog10 : Real.log 10 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact (by norm_num : (10 : ℝ) ≤ 2 ^ 4).trans
      ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 4).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num))
  have hr1_le : ((branchFactor ε + 1 : ℕ) : ℝ) ≤ Real.exp (6 * L) := by
    have hinvε : 1 / ε ≤ Real.exp L := by
      have : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      rw [hexpL]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have he2 : (1 / ε) ^ 2 ≤ Real.exp (2 * L) :=
      (pow_le_pow_left₀ (by positivity) hinvε 2).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
    have h160 : 40 * Real.log 10 / ε ^ 2 ≤ 160 * (1 / ε) ^ 2 := by
      rw [one_div_pow, div_eq_mul_inv, one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h256 : (256 : ℝ) ≤ Real.exp (4 * L) :=
      (by norm_num : (256 : ℝ) ≤ 2 ^ 8).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 8).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have h1_2 : (1 : ℝ) ≤ Real.exp (2 * L) := Real.one_le_exp (by positivity)
    have hbr_ub := branchFactor_cast_add_one_le hε0
    rw [hmin_ε] at hbr_ub
    calc ((branchFactor ε + 1 : ℕ) : ℝ)
        ≤ 256 * Real.exp (2 * L) := by linarith only [hbr_ub, h160, he2, h1_2]
      _ ≤ Real.exp (4 * L) * Real.exp (2 * L) := mul_le_mul_of_nonneg_right h256 (by positivity)
      _ = Real.exp (6 * L) := by rw [← Real.exp_add]; ring_nf
  have hlog40 : Real.log (2 / (1 / 20 : ℝ)) ≤ 6 := by
    rw [show (2 : ℝ) / (1 / 20) = 40 by norm_num, Real.log_le_iff_le_exp (by norm_num)]
    exact (by norm_num : (40 : ℝ) ≤ 2 ^ 6).trans
      ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 6).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num))
  have hN_le : (branchDepth k κ (1 / 20) : ℝ) ≤ 5 * (((k / κ : ℕ) : ℝ) + 5) := by
    have hbd := branchDepth_cast_le k κ (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num)
    linarith [(Nat.cast_nonneg (k / κ) : (0 : ℝ) ≤ (k / κ : ℕ))]
  rw [Nat.cast_pow]
  calc (((branchFactor ε + 1 : ℕ) : ℝ) ^ branchDepth k κ (1 / 20))
      ≤ (Real.exp (6 * L)) ^ branchDepth k κ (1 / 20) :=
        pow_le_pow_left₀ (by positivity) hr1_le _
    _ = Real.exp ((branchDepth k κ (1 / 20) : ℝ) * (6 * L)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp ((5 * (((k / κ : ℕ) : ℝ) + 5)) * (6 * L)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_le (by positivity))
    _ = Real.exp (30 * (((k / κ : ℕ) : ℝ) + 5) * L) := by ring_nf

/-- Reusable bound on `q_c * (4 * M_pairs * boostReps (3 / 10) ((1 / 20) / max 1 q_c))`. -/
public theorem simBoostProduct_le_exp {q_c M_pairs : ℕ} {E : ℝ}
    (hE2 : 2 ≤ E) (hqc : (q_c : ℝ) ≤ Real.exp E) (hM : (M_pairs : ℝ) ≤ Real.exp E) :
    ((q_c * (4 * M_pairs * boostReps (3 / 10) ((1 / 20 : ℝ) / max 1 (q_c : ℝ))) : ℕ) : ℝ) ≤
      Real.exp (12 * E) := by
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmax_qc : max 1 (q_c : ℝ) ≤ Real.exp E := max_le (Real.one_le_exp (by positivity)) hqc
  have harg : 1 / ((1 / 20 : ℝ) / max 1 (q_c : ℝ)) ≤ Real.exp (4 * E) := by
    rw [show 1 / ((1 / 20 : ℝ) / max 1 (q_c : ℝ)) = 20 * max 1 (q_c : ℝ) by field_simp]
    have h20 : (20 : ℝ) ≤ Real.exp (3 * E) :=
      (by norm_num : (20 : ℝ) ≤ 2 ^ 5).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 5).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    exact (mul_le_mul h20 hmax_qc (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hlog : Real.log (1 / ((1 / 20 : ℝ) / max 1 (q_c : ℝ))) ≤ 4 * E :=
    (Real.log_le_iff_le_exp (by positivity)).mpr harg
  have h1_arg : 1 ≤ 1 / ((1 / 20 : ℝ) / max 1 (q_c : ℝ)) := by
    have hle1 : (1 / 20 : ℝ) / max 1 (q_c : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [le_max_left 1 (q_c : ℝ)])
    exact (one_le_div (by positivity)).mpr hle1
  have hlog_nn : 0 ≤ Real.log (1 / ((1 / 20 : ℝ) / max 1 (q_c : ℝ))) :=
    Real.log_nonneg h1_arg
  have hboost : (boostReps (3 / 10) ((1 / 20 : ℝ) / max 1 (q_c : ℝ)) : ℝ) ≤ Real.exp (8 * E) := by
    have hE_exp : E ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
    have h1_E : 1 ≤ Real.exp E := Real.one_le_exp (by positivity)
    have h25 : (25 : ℝ) ≤ Real.exp (7 * E) :=
      (by norm_num : (25 : ℝ) ≤ 2 ^ 5).trans
        ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 5).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
    have hbr_ub := boostReps_cast_le_add_two (γ := 3 / 10)
      (δ := (1 / 20 : ℝ) / max 1 (q_c : ℝ)) (by positivity)
    have hdiv : Real.log (1 / ((1 / 20 : ℝ) / max 1 (q_c : ℝ))) / (2 * (3 / 10 : ℝ) ^ 2) ≤
        23 * E := by
      have : 2 * (3 / 10 : ℝ) ^ 2 = 9 / 50 := by norm_num
      rw [this, div_le_iff₀ (by norm_num)]; linarith
    calc (boostReps (3 / 10) ((1 / 20 : ℝ) / max 1 (q_c : ℝ)) : ℝ)
        ≤ 23 * E + 2 := by linarith
      _ ≤ 25 * Real.exp E := by linarith
      _ ≤ Real.exp (7 * E) * Real.exp E := mul_le_mul_of_nonneg_right h25 (by positivity)
      _ = Real.exp (8 * E) := by rw [← Real.exp_add]; ring_nf
  have h4 : (4 : ℝ) ≤ Real.exp (2 * E) :=
    (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
      ((pow_le_pow_left₀ (by norm_num) h2_le_exp1 2).trans
        (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num; linarith)))
  push_cast
  calc (q_c : ℝ) * (4 * (M_pairs : ℝ) * (boostReps (3 / 10) _ : ℝ))
      ≤ Real.exp E * (Real.exp (2 * E) * Real.exp E * Real.exp (8 * E)) :=
        mul_le_mul hqc (mul_le_mul (mul_le_mul h4 hM (by positivity) (by positivity))
          hboost (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (12 * E) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf

end SubexpComplexity

end Papers.arxiv_2106_00287
