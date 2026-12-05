module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.AbsorbingAlgorithm
public import Papers.arxiv_2105_11431.BinomialSafeAbsorber
public import Papers.arxiv_2105_11431.RGAConcentration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration Bounds and Asymptotic Estimates

Deterministic counting bounds and asymptotic factorial and root estimates used in the proof of the
lower bound for the $n$-queens problem (`arXiv:2105.11431v2`, Section 5):

* Ordering fiber bound (`card_valid_nonAbort_trajs_with_rgaBoard_eq_le`): at most $T!$ valid
  non-aborting trajectories of Algorithm 1 terminate at any given size-$T$ partial configuration.
* Total overcounting bound (`card_good_trajs_le_mul_queenCount`): a family of valid, non-aborting,
  $10(n - T)$-absorbing trajectories has cardinality at most $\mathcal{Q}(n) n^{2(n - T)} T!$.
* Exact availability product lower bound (`prod_rgaProbFrac_eq`,
  `prod_rgaAvail_ge_of_isConcentrated`) and elementary Stirling lower bound
  (`div_exp_pow_le_factorial`).
* Combined lower bound on `queenCount n` (`queenCount_ge_of_good_trajs`) and asymptotic
  convergence of the $n$-th root correction factor to $1$ (`tendsto_enumCorrectionFactor_one`).

## Source correspondence

* `torus.tex`:
  - Section 5 (`torus.tex:608-642`): lower bound on the number of outcomes of Algorithm 1, upper
    bound on the overcounting multiplicity $Y$, Stirling lower bound, and asymptotic $n$-th root
    limit.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory Filter
open scoped BigOperators Nat Topology

/-- Decidable instance for `IsValidRGATraj`. -/
instance instDecidablePredIsValidRGATraj {n T : ℕ} : DecidablePred (@IsValidRGATraj n T) :=
  fun ω => decidable_of_iff _ (isValidRGATraj_def ω).symm

/-! ### Ordering and Overcounting Bounds -/

/-- Along a valid non-aborting trajectory, queens placed at distinct steps are distinct. -/
private theorem get_ne_of_lt_of_isValid {n T : ℕ} {ω : RGATraj n T} (hval : IsValidRGATraj ω)
    (hno : ∀ s : Fin T, (ω s).isSome) {s₁ s₂ : Fin T} (hlt : s₁.val < s₂.val) :
    (ω s₁).get (hno s₁) ≠ (ω s₂).get (hno s₂) := by
  intro heq
  set q := (ω s₂).get (hno s₂)
  have hmem_board : q ∈ rgaBoard ω s₂.val :=
    mem_rgaBoard_iff.mpr ⟨s₁, hlt, by rw [← heq, Option.some_get]⟩
  have hmem_avail : q ∈ rgaAvail ω s₂.val := by
    rcases (isValidRGATraj_def ω).mp hval s₂ with ⟨_, q', hq', hEq⟩ | ⟨_, hEq⟩
    · have hqq' : q = q' := Option.some.inj (by rw [Option.some_get, hEq])
      exact hqq' ▸ hq'
    · exact absurd hEq (Option.ne_none_iff_isSome.mpr (hno s₂))
  rw [rgaAvail_def] at hmem_avail
  exact Finset.disjoint_left.mp (disjoint_availablePositions (rgaBoard ω s₂.val))
    hmem_avail hmem_board

/-- At most `T !` valid non-aborting trajectories of Algorithm 1 produce a given partial
configuration `Q` of size `T`. -/
theorem card_valid_nonAbort_trajs_with_rgaBoard_eq_le {n T : ℕ}
    (Q : Finset (Board n)) (hQ : Q.card = T) :
    (Finset.univ.filter fun ω : RGATraj n T =>
      IsValidRGATraj ω ∧ (∀ s : Fin T, (ω s).isSome) ∧ rgaBoard ω T = Q).card ≤ T ! := by
  set S := Finset.univ.filter fun ω : RGATraj n T =>
    IsValidRGATraj ω ∧ (∀ s : Fin T, (ω s).isSome) ∧ rgaBoard ω T = Q
  let eQ : Q ≃ Fin T := Q.equivFinOfCardEq hQ
  let mkFun : {ω : RGATraj n T // ω ∈ S} → (Fin T → Q) := fun ⟨ω, hω⟩ s =>
    have hno : ∀ s : Fin T, (ω s).isSome := (Finset.mem_filter.mp hω).2.2.1
    have hboard : rgaBoard ω T = Q := (Finset.mem_filter.mp hω).2.2.2
    ⟨(ω s).get (hno s), by
      rw [← hboard]
      exact mem_rgaBoard_iff.mpr ⟨s, s.isLt, (Option.some_get (hno s)).symm⟩⟩
  have hmk_inj : ∀ x : {ω : RGATraj n T // ω ∈ S}, Function.Injective (mkFun x) := by
    rintro ⟨ω, hω⟩ s₁ s₂ hEq
    have hprop := (Finset.mem_filter.mp hω).2
    by_contra hne
    have hval_ne : s₁.val ≠ s₂.val := Fin.val_ne_of_ne hne
    have hget : (ω s₁).get (hprop.2.1 s₁) = (ω s₂).get (hprop.2.1 s₂) := congrArg Subtype.val hEq
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact get_ne_of_lt_of_isValid hprop.1 hprop.2.1 hlt hget
    · exact get_ne_of_lt_of_isValid hprop.1 hprop.2.1 hgt hget.symm
  let toPerm : {ω : RGATraj n T // ω ∈ S} → Equiv.Perm (Fin T) := fun x =>
    (Equiv.ofBijective (mkFun x)
      ((Fintype.bijective_iff_injective_and_card (mkFun x)).mpr
        ⟨hmk_inj x, by simp [hQ]⟩)).trans eQ
  have htoPerm_inj : Function.Injective toPerm := by
    rintro ⟨ω₁, h₁⟩ ⟨ω₂, h₂⟩ hEq
    have hp₁ := (Finset.mem_filter.mp h₁).2
    have hp₂ := (Finset.mem_filter.mp h₂).2
    apply Subtype.ext
    funext s
    have hs : eQ (mkFun ⟨ω₁, h₁⟩ s) = eQ (mkFun ⟨ω₂, h₂⟩ s) := Equiv.congr_fun hEq s
    have hget : (ω₁ s).get (hp₁.2.1 s) = (ω₂ s).get (hp₂.2.1 s) :=
      congrArg Subtype.val (eQ.injective hs)
    dsimp only
    rw [← Option.some_get (hp₁.2.1 s), ← Option.some_get (hp₂.2.1 s), hget]
  have hcard : Fintype.card {ω : RGATraj n T // ω ∈ S} ≤ Fintype.card (Equiv.Perm (Fin T)) :=
    Fintype.card_le_of_injective toPerm htoPerm_inj
  simpa [Fintype.card_coe, Fintype.card_perm] using hcard

/-- Any family of valid, non-aborting, $10(n - T)$-absorbing trajectories of Algorithm 1 has
cardinality at most $\mathcal{Q}(n) \cdot n^{2(n - T)} \cdot T!$. -/
theorem card_good_trajs_le_mul_queenCount {n T : ℕ} (G : Finset (RGATraj n T))
    (hG : ∀ ω ∈ G, IsValidRGATraj ω ∧ (∀ s : Fin T, (ω s).isSome) ∧
      IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) (rgaBoard ω T)) :
    G.card ≤ queenCount n * (n ^ (2 * (n - T)) * T !) := by
  let configs : Finset (Finset (Board n)) := Finset.univ.filter (IsNQueensConfig n)
  let comp : RGATraj n T → Finset (Board n) :=
    fun ω => (completeByAbsorption (rgaBoard ω T)).getD ∅
  have hcomp_eq : ∀ ω ∈ G,
      completeByAbsorption (rgaBoard ω T) = some (comp ω) ∧ IsNQueensConfig n (comp ω) := by
    intro ω hω
    obtain ⟨hval, hno, habs⟩ := hG ω hω
    have hpart : IsPartialNQueens n (rgaBoard ω T) :=
      (isPartialToroidalNQueens_rgaBoard hval T).isPartialNQueens
    have hcard : (rgaBoard ω T).card = T :=
      card_rgaBoard_of_nonAbort hval le_rfl (fun s _ => hno s)
    obtain ⟨Qstar, hQstar, hcfg⟩ := completeByAbsorption_eq_some hpart hcard habs
    have hcomp : comp ω = Qstar := by simp [comp, hQstar]
    rw [hcomp]
    exact ⟨hQstar, hcfg⟩
  have hmaps : ∀ ω ∈ G, comp ω ∈ configs := fun ω hω =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp_eq ω hω).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ Qstar ∈ configs,
      (G.filter fun ω => comp ω = Qstar).card ≤ n ^ (2 * (n - T)) * T ! := by
    intro Qstar _
    set Gq := G.filter fun ω => comp ω = Qstar
    set Pq := Finset.univ.filter fun Q : Finset (Board n) =>
      IsPartialNQueens n Q ∧ Q.card = T ∧
        IsAbsorbing n (10 * ((n - T : ℕ) : ℝ)) Q ∧
        completeByAbsorption Q = some Qstar
    have hmaps_q : ∀ ω ∈ Gq, rgaBoard ω T ∈ Pq := by
      intro ω hω
      obtain ⟨hωG, hωQ⟩ := Finset.mem_filter.mp hω
      obtain ⟨hval, hno, habs⟩ := hG ω hωG
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isPartialToroidalNQueens_rgaBoard hval T).isPartialNQueens,
        card_rgaBoard_of_nonAbort hval le_rfl (fun s _ => hno s), habs, ?_⟩
      simpa [hωQ] using (hcomp_eq ω hωG).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps_q]
    calc
      ∑ Q ∈ Pq, (Gq.filter fun ω => rgaBoard ω T = Q).card
        ≤ ∑ _ ∈ Pq, T ! := by
          refine Finset.sum_le_sum fun Q hQ => ?_
          have hQcard : Q.card = T := (Finset.mem_filter.mp hQ).2.2.1
          have hsub : (Gq.filter fun ω => rgaBoard ω T = Q) ⊆
              Finset.univ.filter fun ω : RGATraj n T =>
                IsValidRGATraj ω ∧ (∀ s : Fin T, (ω s).isSome) ∧ rgaBoard ω T = Q := by
            intro ω hω
            obtain ⟨hωGq, hboard⟩ := Finset.mem_filter.mp hω
            obtain ⟨hval, hno, _⟩ := hG ω (Finset.mem_filter.mp hωGq).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval, hno, hboard⟩
          exact le_trans (Finset.card_le_card hsub)
            (card_valid_nonAbort_trajs_with_rgaBoard_eq_le Q hQcard)
      _ = Pq.card * T ! := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n ^ (2 * (n - T)) * T ! :=
          Nat.mul_le_mul_right _ (card_preimage_runAbsorption_le Qstar T)
  calc
    ∑ Qstar ∈ configs, (G.filter fun ω => comp ω = Qstar).card
      ≤ ∑ _ ∈ configs, (n ^ (2 * (n - T)) * T !) := Finset.sum_le_sum hfiber
    _ = configs.card * (n ^ (2 * (n - T)) * T !) := by rw [Finset.sum_const, smul_eq_mul]
    _ = queenCount n * (n ^ (2 * (n - T)) * T !) := by
        congr 1
        rw [queenCount_def, ← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨Q, hQ⟩ => ⟨Q, (Finset.mem_filter.mp hQ).2⟩
            invFun := fun ⟨Q, hQ⟩ => ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }

/-! ### Exact Product Identity, Availability Lower Bound, and Stirling Bound -/

/-- Exact natural-number falling-factorial product identity. -/
private theorem prod_sub_mul_factorial {n : ℕ} :
    ∀ {T : ℕ}, T ≤ n → (∏ s : Fin T, (n - s.val)) * (n - T) ! = n !
  | 0, _ => by simp
  | T + 1, hT => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hsub : n - T = (n - (T + 1)) + 1 := by omega
    rw [mul_assoc, hsub, ← Nat.factorial_succ, ← hsub]
    exact prod_sub_mul_factorial (Nat.le_of_succ_le hT)

/-- Exact product formula $\prod_{t = 0}^{T - 1} (1 - t / n) = \frac{n! / (n - T)!}{n^T}$. -/
theorem prod_rgaProbFrac_eq {n T : ℕ} (hn : 1 ≤ n) (hT : T ≤ n) :
    (∏ s : Fin T, rgaProbFrac n s.val) =
      ((n ! : ℝ) / ((n - T) ! : ℝ)) / (n : ℝ) ^ T := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((n - T) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ s : Fin T, rgaProbFrac n s.val = ((n - s.val : ℕ) : ℝ) / (n : ℝ) := by
    intro s
    have hs : s.val ≤ n := le_trans (le_of_lt s.isLt) hT
    rw [rgaProbFrac_def, Nat.cast_sub hs]
    field_simp [hn_ne]
  calc
    (∏ s : Fin T, rgaProbFrac n s.val)
      = ∏ s : Fin T, (((n - s.val : ℕ) : ℝ) / (n : ℝ)) :=
          Finset.prod_congr rfl fun s _ => hterm s
    _ = (∏ s : Fin T, ((n - s.val : ℕ) : ℝ)) / (n : ℝ) ^ T := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    _ = ((n ! : ℝ) / ((n - T) ! : ℝ)) / (n : ℝ) ^ T := by
          congr 1
          rw [eq_div_iff hfac_ne, ← Nat.cast_prod, ← Nat.cast_mul, prod_sub_mul_factorial hT]

/-- For `2 ≤ n`, `1 - n ^ (-2 / 5)` is strictly positive. -/
private theorem one_sub_rpow_neg_two_fifths_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlt : (n : ℝ) ^ (-(2 : ℝ) / 5) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hn1 (by norm_num)
  linarith

/-- Along any concentrated trajectory of length `T ≤ rgaHorizon n`, the product of the number of
available positions admits a deterministic lower bound in terms of factorials. -/
theorem prod_rgaAvail_ge_of_isConcentrated {n T : ℕ} (hn : 2 ≤ n) (hT : T ≤ rgaHorizon n)
    {ω : RGATraj n T} (hω : IsConcentratedRGATraj ω) :
    (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
        ((n ! : ℝ) ^ 4 / ((((n - T) ! : ℝ) ^ 4) * (n : ℝ) ^ (2 * T))) ≤
      ∏ s : Fin T, ((rgaAvail ω s.val).card : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hTn : T ≤ n := le_trans hT (rgaHorizon_le n)
  have hcoef_pos : 0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := one_sub_rpow_neg_two_fifths_pos hn
  have hterm : ∀ s : Fin T,
      (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) * ((n : ℝ) ^ 2 * (rgaProbFrac n s.val) ^ 4) ≤
        ((rgaAvail ω s.val).card : ℝ) := by
    intro s
    have hbd := card_rgaAvail_sub_le_rpow_neg_two_fifths hn1 hT hω (le_of_lt s.isLt)
    have hlo := (abs_sub_le_iff.mp hbd).2
    linarith
  have hprod_le :
      ∏ s : Fin T,
          ((1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) * ((n : ℝ) ^ 2 * (rgaProbFrac n s.val) ^ 4)) ≤
        ∏ s : Fin T, ((rgaAvail ω s.val).card : ℝ) := by
    refine Finset.prod_le_prod₀ (fun s _ => ?_) (fun s _ => hterm s)
    have hp_pos : 0 < rgaProbFrac n s.val :=
      rgaProbFrac_pos_of_le_horizon hn1 (le_trans (le_of_lt s.isLt) hT)
    positivity
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((n - T) ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have heq :
      ∏ s : Fin T,
          ((1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) * ((n : ℝ) ^ 2 * (rgaProbFrac n s.val) ^ 4)) =
        (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
          ((n ! : ℝ) ^ 4 / ((((n - T) ! : ℝ) ^ 4) * (n : ℝ) ^ (2 * T))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_fin, Finset.prod_pow, prod_rgaProbFrac_eq hn1 hTn]
    have hpow2 : ((n : ℝ) ^ 2) ^ T = (n : ℝ) ^ (2 * T) := by rw [← pow_mul]
    have hpow4 : ((n : ℝ) ^ T) ^ 4 = (n : ℝ) ^ (2 * T) * (n : ℝ) ^ (2 * T) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow2, div_pow, div_pow, hpow4]
    field_simp [hn_ne, hfac_ne]
  exact heq ▸ hprod_le

/-- Elementary Stirling lower bound $(n / e)^n \le n!$. -/
theorem div_exp_pow_le_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
  have hst := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hexp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, hexp, div_le_iff₀ (Real.exp_pos _)]
  have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hst
  linarith

/-! ### Combined Lower Bound on `queenCount n` -/

/-- Any set of concentrated, $10(n - T)$-absorbing trajectories with RGA probability at least
$1 / 2$ yields an explicit lower bound on `queenCount n`. -/
theorem queenCount_ge_of_good_trajs {n : ℕ} (hn : 2 ≤ n)
    (G : Finset (RGATraj n (rgaHorizon n)))
    (hG : ∀ ω ∈ G, IsConcentratedRGATraj ω ∧
      IsAbsorbing n (10 * ((n - rgaHorizon n : ℕ) : ℝ)) (rgaBoard ω (rgaHorizon n)))
    (hprob : (1 / 2 : ℝ) ≤ (rgaMeasure n (rgaHorizon n)).real (G : Set _)) :
    (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ (rgaHorizon n) *
        (((n : ℝ) ^ (4 * (n - rgaHorizon n)))⁻¹) * ((n : ℝ) / Real.exp 3) ^ n ≤
      (queenCount n : ℝ) := by
  let T := rgaHorizon n
  have hTn : T ≤ n := rgaHorizon_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcoef_pos : 0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := one_sub_rpow_neg_two_fifths_pos hn
  set X : ℝ :=
    (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
      ((n ! : ℝ) ^ 4 / ((((n - T) ! : ℝ) ^ 4) * (n : ℝ) ^ (2 * T)))
  have hX_pos : 0 < X := by positivity
  have hmeas_eq :
      (rgaMeasure n T).real (G : Set _) = ∑ ω ∈ G, (rgaMeasure n T).real {ω} := by
    have _ := discreteMeasurableSpace_rgaTraj n T
    have hset : (G : Set (RGATraj n T)) = ⋃ ω ∈ G, ({ω} : Set (RGATraj n T)) := by
      ext ω; simp
    rw [hset, measureReal_biUnion_finset]
    · intro ω₁ _ ω₂ _ hne
      exact Set.disjoint_singleton.mpr hne
    · intro _ _
      exact MeasurableSet.singleton _
  have hsing_le : ∀ ω ∈ G, (rgaMeasure n T).real {ω} ≤ X⁻¹ := by
    intro ω hω
    have hconc := (hG ω hω).1
    have hval := ((isConcentratedRGATraj_def ω).mp hconc).1
    have hno := ((isConcentratedRGATraj_def ω).mp hconc).2.2.2.1
    rw [rgaMeasure_singleton_of_nonAbort hval hno, Finset.prod_inv_distrib]
    exact inv_anti₀ hX_pos (prod_rgaAvail_ge_of_isConcentrated hn le_rfl hconc)
  have hGcard_lo : (1 / 2 : ℝ) * X ≤ (G.card : ℝ) := by
    have hsum : (1 / 2 : ℝ) ≤ (G.card : ℝ) * X⁻¹ := calc
      (1 / 2 : ℝ) ≤ (rgaMeasure n T).real (G : Set _) := hprob
      _ = ∑ ω ∈ G, (rgaMeasure n T).real {ω} := hmeas_eq
      _ ≤ ∑ _ ∈ G, X⁻¹ := Finset.sum_le_sum hsing_le
      _ = (G.card : ℝ) * X⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hX_pos)
    rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hX_pos), mul_one] at hmul
  have hGcard_hi : (G.card : ℝ) ≤ (queenCount n : ℝ) * ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ)) := by
    have hnat := card_good_trajs_le_mul_queenCount G (fun ω hω => by
      have hconc := ((isConcentratedRGATraj_def ω).mp (hG ω hω).1)
      exact ⟨hconc.1, hconc.2.2.2.1, (hG ω hω).2⟩)
    exact_mod_cast hnat
  have hTfac_le : (T ! : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.factorial_le hTn
  have hsubfac_le : ((n - T) ! : ℝ) ≤ (n : ℝ) ^ (n - T) := by
    have h1 : (n - T) ! ≤ (n - T) ^ (n - T) := Nat.factorial_le_pow (n - T)
    have h2 : (n - T) ^ (n - T) ≤ n ^ (n - T) := Nat.pow_le_pow_left (Nat.sub_le n T) _
    exact_mod_cast le_trans h1 h2
  have hsubfac4_le : ((n - T) ! : ℝ) ^ 4 ≤ (n : ℝ) ^ (4 * (n - T)) := by
    calc
      ((n - T) ! : ℝ) ^ 4 ≤ ((n : ℝ) ^ (n - T)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsubfac_le 4
      _ = (n : ℝ) ^ (4 * (n - T)) := by rw [← pow_mul, mul_comm]
  have hst3 : ((n : ℝ) / Real.exp 3) ^ n * (n : ℝ) ^ (2 * n) ≤ (n ! : ℝ) ^ 3 := by
    have hst := div_exp_pow_le_factorial n
    have hpow : (((n : ℝ) / Real.exp 1) ^ n) ^ 3 ≤ (n ! : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hst 3
    have hlhs : (((n : ℝ) / Real.exp 1) ^ n) ^ 3 =
        ((n : ℝ) / Real.exp 3) ^ n * (n : ℝ) ^ (2 * n) := by
      rw [div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
      have hexp3 : (Real.exp 1) ^ (n * 3) = (Real.exp 3) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hnpow : (n : ℝ) ^ (n * 3) = (n : ℝ) ^ n * (n : ℝ) ^ (2 * n) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp3, hnpow, div_mul_eq_mul_div]
    rwa [hlhs] at hpow
  have hdenom_pos : 0 < (n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ) := by positivity
  have hcore :
      (((n : ℝ) ^ (4 * (n - T)))⁻¹) * ((n : ℝ) / Real.exp 3) ^ n *
          ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ)) ≤
        (n ! : ℝ) ^ 4 / ((((n - T) ! : ℝ) ^ 4) * (n : ℝ) ^ (2 * T)) := by
    rw [le_div_iff₀ (by positivity)]
    have h2n : (n : ℝ) ^ (2 * (n - T)) * (n : ℝ) ^ (2 * T) = (n : ℝ) ^ (2 * n) := by
      rw [← pow_add]
      congr 1
      omega
    have hmul_le :
        ((n : ℝ) ^ (4 * (n - T)))⁻¹ * ((n - T) ! : ℝ) ^ 4 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact hsubfac4_le
    calc
      ((n : ℝ) ^ (4 * (n - T)))⁻¹ * ((n : ℝ) / Real.exp 3) ^ n *
          ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ)) *
          ((((n - T) ! : ℝ) ^ 4) * (n : ℝ) ^ (2 * T))
        = (((n : ℝ) ^ (4 * (n - T)))⁻¹ * ((n - T) ! : ℝ) ^ 4) *
            (((n : ℝ) / Real.exp 3) ^ n * (n : ℝ) ^ (2 * n)) * (T ! : ℝ) := by
          rw [← h2n]
          ring
      _ ≤ 1 * ((n ! : ℝ) ^ 3) * (n ! : ℝ) := by
          have h1 : (((n : ℝ) ^ (4 * (n - T)))⁻¹ * ((n - T) ! : ℝ) ^ 4) *
              (((n : ℝ) / Real.exp 3) ^ n * (n : ℝ) ^ (2 * n)) ≤ 1 * (n ! : ℝ) ^ 3 :=
            mul_le_mul hmul_le hst3 (by positivity) (by positivity)
          exact mul_le_mul h1 hTfac_le (by positivity) (by positivity)
      _ = (n ! : ℝ) ^ 4 := by ring
  have hfinal_mul :
      (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
          (((n : ℝ) ^ (4 * (n - T)))⁻¹) * ((n : ℝ) / Real.exp 3) ^ n *
          ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ)) ≤
        (queenCount n : ℝ) * ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ)) := by
    calc
      (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
          (((n : ℝ) ^ (4 * (n - T)))⁻¹) * ((n : ℝ) / Real.exp 3) ^ n *
          ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ))
        = (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
            ((((n : ℝ) ^ (4 * (n - T)))⁻¹) * ((n : ℝ) / Real.exp 3) ^ n *
              ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ T *
            ((n ! : ℝ) ^ 4 / ((((n - T) ! : ℝ) ^ 4) * (n : ℝ) ^ (2 * T))) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (1 / 2 : ℝ) * X := by ring
      _ ≤ (G.card : ℝ) := hGcard_lo
      _ ≤ (queenCount n : ℝ) * ((n : ℝ) ^ (2 * (n - T)) * (T ! : ℝ)) := hGcard_hi
  exact le_of_mul_le_mul_right hfinal_mul hdenom_pos

/-! ### Asymptotic Limit Lemmas -/

/-- For all sufficiently large $n$, the absorption threshold $10(n - T)$ is at most
$\beta n$, where $\beta$ is `safeAbsorberBeta`. -/
theorem eventually_ten_mul_sub_rgaHorizon_le_beta :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 10 * ((n - rgaHorizon n : ℕ) : ℝ) ≤ safeAbsorberBeta * (n : ℝ) := by
  have hα_pos : 0 < rgaAlpha := by rw [rgaAlpha_def]; norm_num
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-rgaAlpha)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 10 * ((n : ℝ) ^ (-rgaAlpha) + (n : ℝ)⁻¹)) atTop (nhds 0) := by
    simpa using (h1.add h2).const_mul 10
  have hev : ∀ᶠ n : ℕ in atTop,
      10 * ((n : ℝ) ^ (-rgaAlpha) + (n : ℝ)⁻¹) ≤ safeAbsorberBeta :=
    hlim.eventually (Iic_mem_nhds safeAbsorberBeta_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hbd, hn1⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpow : (n : ℝ) ^ (1 - rgaAlpha) = (n : ℝ) ^ (-rgaAlpha) * (n : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
  calc
    10 * ((n - rgaHorizon n : ℕ) : ℝ)
      ≤ 10 * ((n : ℝ) ^ (1 - rgaAlpha) + 1) :=
        mul_le_mul_of_nonneg_left (sub_rgaHorizon_le hn1) (by norm_num)
    _ = 10 * ((n : ℝ) ^ (-rgaAlpha) + (n : ℝ)⁻¹) * (n : ℝ) := by
        rw [hpow]
        field_simp [ne_of_gt hn_pos]
    _ ≤ safeAbsorberBeta * (n : ℝ) := mul_le_mul_of_nonneg_right hbd (le_of_lt hn_pos)

/-- The $n$-th root of the subexponential prefactor in `queenCount_ge_of_good_trajs`. -/
noncomputable def enumCorrectionFactor (n : ℕ) : ℝ :=
  ((1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ (rgaHorizon n) *
    (((n : ℝ) ^ (4 * (n - rgaHorizon n)))⁻¹)) ^ ((1 : ℝ) / n)

/-- Definitional unfolding of `enumCorrectionFactor`. -/
theorem enumCorrectionFactor_def (n : ℕ) :
    enumCorrectionFactor n =
      ((1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ (rgaHorizon n) *
        (((n : ℝ) ^ (4 * (n - rgaHorizon n)))⁻¹)) ^ ((1 : ℝ) / n) := by
  rw [enumCorrectionFactor]

/-- Raising `enumCorrectionFactor n` to the $n$-th power recovers the subexponential prefactor
for all $n \ge 2$. -/
theorem enumCorrectionFactor_pow_eq {n : ℕ} (hn : 2 ≤ n) :
    (enumCorrectionFactor n) ^ n =
      (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ (rgaHorizon n) *
        (((n : ℝ) ^ (4 * (n - rgaHorizon n)))⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcoef_pos : 0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := one_sub_rpow_neg_two_fifths_pos hn
  have hbase_nonneg :
      0 ≤ (1 / 2 : ℝ) * (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ (rgaHorizon n) *
        (((n : ℝ) ^ (4 * (n - rgaHorizon n)))⁻¹) := by
    positivity
  rw [enumCorrectionFactor_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nonneg,
    one_div_mul_cancel (ne_of_gt hn_pos), Real.rpow_one]

/-- The exponent $4 (n - T) \log(n) / n$ tends to $0$ as $n \to \infty$. -/
private theorem tendsto_four_mul_sub_rgaHorizon_div_mul_log :
    Tendsto (fun n : ℕ => 4 * ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) * Real.log (n : ℝ))
      atTop (nhds 0) := by
  have hα_pos : 0 < rgaAlpha := by rw [rgaAlpha_def]; norm_num
  have hlog1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ rgaAlpha) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hupper :
      Tendsto (fun n : ℕ =>
          4 * (Real.log (n : ℝ) / (n : ℝ) ^ rgaAlpha + Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)))
        atTop (nhds 0) := by
    simpa using (hlog1.add hlog2).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hsub := sub_rgaHorizon_le hn
    have hpow : (n : ℝ) ^ (1 - rgaAlpha) = (n : ℝ) / (n : ℝ) ^ rgaAlpha := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
    have hdiv :
        ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) ^ rgaAlpha)⁻¹ + (n : ℝ)⁻¹ := by
      calc
        ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) ^ (1 - rgaAlpha) + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right hsub (le_of_lt hn_pos)
        _ = ((n : ℝ) ^ rgaAlpha)⁻¹ + (n : ℝ)⁻¹ := by
            rw [hpow]
            have hrp_ne : (n : ℝ) ^ rgaAlpha ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
            field_simp [ne_of_gt hn_pos, hrp_ne]
    calc
      4 * ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) * Real.log (n : ℝ)
        = 4 * (((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ 4 * ((((n : ℝ) ^ rgaAlpha)⁻¹ + (n : ℝ)⁻¹) * Real.log (n : ℝ)) := by
          gcongr
      _ = 4 * (Real.log (n : ℝ) / (n : ℝ) ^ rgaAlpha + Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]
          ring

/-- The $n$-th root correction factor converges to $1$ as $n \to \infty$. -/
theorem tendsto_enumCorrectionFactor_one :
    Tendsto enumCorrectionFactor atTop (nhds 1) := by
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    simpa [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).rpow hinv_zero (Or.inl (by norm_num))
    simpa using h
  have hf2 :
      Tendsto (fun n : ℕ => (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ ((rgaHorizon n : ℝ) / (n : ℝ)))
        atTop (nhds 1) := by
    have hbase : Tendsto (fun n : ℕ => 1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ) / 5)) atTop (nhds 0) := by
        simpa [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
            tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbase tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hc_pos : 0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := one_sub_rpow_neg_two_fifths_pos hn
      have hc_le : 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) ≤ 1 := by
        linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(2 : ℝ) / 5)]
      have hexp_le : (rgaHorizon n : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]
        exact_mod_cast rgaHorizon_le n
      simpa using Real.rpow_le_rpow_of_exponent_ge hc_pos hc_le hexp_le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hc_pos : 0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := one_sub_rpow_neg_two_fifths_pos hn
      have hc_le : 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) ≤ 1 := by
        linarith [Real.rpow_nonneg (Nat.cast_nonneg n) (-(2 : ℝ) / 5)]
      exact Real.rpow_le_one (le_of_lt hc_pos) hc_le (by positivity)
  have hf3 :
      Tendsto (fun n : ℕ =>
          Real.exp (-(4 * ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) * Real.log (n : ℝ))))
        atTop (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      tendsto_four_mul_sub_rgaHorizon_div_mul_log.neg
  have hprod :
      Tendsto (fun n : ℕ =>
          (1 / 2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) *
            (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ ((rgaHorizon n : ℝ) / (n : ℝ)) *
            Real.exp (-(4 * ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) * Real.log (n : ℝ))))
        atTop (nhds 1) := by
    simpa using (hf1.mul hf2).mul hf3
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc_pos : 0 < 1 - (n : ℝ) ^ (-(2 : ℝ) / 5) := one_sub_rpow_neg_two_fifths_pos hn
  have hpart2 :
      ((1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ (rgaHorizon n)) ^ ((1 : ℝ) / (n : ℝ)) =
        (1 - (n : ℝ) ^ (-(2 : ℝ) / 5)) ^ ((rgaHorizon n : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc_pos), mul_one_div]
  have hpart3 :
      (((n : ℝ) ^ (4 * (n - rgaHorizon n)))⁻¹) ^ ((1 : ℝ) / (n : ℝ)) =
        Real.exp (-(4 * ((n - rgaHorizon n : ℕ) : ℝ) / (n : ℝ) * Real.log (n : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hn_pos),
      ← Real.rpow_mul (le_of_lt hn_pos), Real.rpow_def_of_pos hn_pos]
    congr 1
    push_cast
    ring
  rw [enumCorrectionFactor_def, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hpart2, hpart3]

end Papers.arxiv_2105_11431
