module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2107_04253.Analysis
public import Papers.arxiv_2107_04253.Defs

/-!
# Wasteful Colouring Step Kernel and Product Probability Space (`arXiv:2107.04253v1`)

Formalizes step 1 list truncation (`truncSize`, `truncLists`, `truncState`), slot enumeration
(`slotColor`), the keep-probability comparison (``), the pointwise step ratio
bound `TSeq / LSeq < log Δ`, and the bundled finite product probability space (`TrialIdx`,
`TrialCoord`, `stepCoordMeasure`, `stepMeasure`) with dummy colour choices and dummy equalizing
coin flips for Aliaj and Molloy (`arXiv:2107.04253v1`).

## Main declarations

- **Keep-probability lower bound & step ratio**: `keepProbVC`, `keepSeq_le_keepProbVC`,
  `TSeq_div_LSeq_lt_log_of_thresh_le`.
- **Step-1 list truncation & slot enumeration**: `truncSize`, `truncLists`, `truncState`,
  `slotColor`, `card_truncLists`, `truncLists_subset`, `slotColor_mem_truncLists`,
  `slotColor_injective`.
- **Independent trial space & product measure**: `TrialIdx`, `TrialCoord`, `pAct`, `survProb`,
  `eqKeepProb`, `keepProbVC_le_survProb`, `keepSeq_le_survProb`, `survProb_mul_eqKeepProb`,
  `stepCoordMeasure`, `stepMeasure`, `isProbabilityMeasure_stepCoordMeasure`,
  `isProbabilityMeasure_stepMeasure`, `stepMeasure_eq_pi`, `stepMeasure_real_pi_finset`.

## Source correspondence

- `arXiv:2107.04253v1`, ``, ``, ``,
  ``: `keepProbVC`, `keepSeq_le_keepProbVC`, `survProb`,
  `eqKeepProb`, `keepProbVC_le_survProb`, `keepSeq_le_survProb`, `survProb_mul_eqKeepProb`.
- `arXiv:2107.04253v1`, Wasteful Colouring Procedure & dummy-trial product space
  (``, ``): `truncSize`, `truncLists`, `truncState`,
  `slotColor`, `TrialIdx`, `TrialCoord`, `stepCoordMeasure`, `stepMeasure`.

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

open Set Finset Graph MeasureTheory
open scoped Graph ENNReal

/-! ### 1. Pre-Equalization Keep Probability and Pointwise Ratio Bound -/

section KeepClaim

variable {α β : Type*} {G : Graph α β}

private lemma log_nat_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))

/-- Pre-equalization survival expression $\mathrm{Keep}_i(v, c)$ before list truncation. -/
@[expose] def keepProbVC [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) : ℝ :=
  ∏ u ∈ neighborFinset G v,
    (1 - constK ε / Real.log (Δ : ℝ) * (tParam S o τ v u c : ℝ) / LSeq ε Δ i)

lemma keepProbVC_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    keepProbVC ε Δ i S o τ v c =
      ∏ u ∈ neighborFinset G v,
        (1 - constK ε / Real.log (Δ : ℝ) * (tParam S o τ v u c : ℝ) / LSeq ε Δ i) := rfl

/-- `keepProbVC` restricts to the product over uncolored neighbors of `v`. -/
theorem keepProbVC_eq_prod_uncolNeighbors [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v : V(G)) (c : ℕ) :
    keepProbVC ε Δ i S o τ v c =
      ∏ u ∈ uncolNeighbors G S v,
        (1 - constK ε / Real.log (Δ : ℝ) * (tParam S o τ v u c : ℝ) / LSeq ε Δ i) := by
  rw [keepProbVC_def, ← Finset.prod_subset (uncolNeighbors_subset_neighborFinset S v)]
  intro u hu hn
  have hcol : S.color u ≠ none := fun h ↦
    hn (mem_uncolNeighbors.mpr ⟨mem_neighborFinset.mp hu, h⟩)
  simp [tParam_eq_zero_of_color_ne_none hcol]

/-- Lower bound `keepSeq ε Δ i ≤ keepProbVC ε Δ i S o τ v c` and upper bound `≤ 1` under
Property `P(i)` and `thresh ε Δ ≤ LSeq ε Δ i`. -/
theorem keepSeq_le_keepProbVC [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    keepSeq ε Δ i ≤ keepProbVC ε Δ i S o τ v c ∧ keepProbVC ε Δ i S o τ v c ≤ 1 := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hlog := log_nat_pos h2
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hvld := keepStep_valid_of_thresh_le hε hΔ hL
  set uε := ε * Real.exp (-ε)
  have huε : 0 < uε := mul_pos hε (Real.exp_pos _)
  set a := constK ε * (1 + uε / 30) / (LSeq ε Δ i * Real.log (Δ : ℝ))
  have ha0 : 0 ≤ a := by dsimp [a]; have := (constK_pos hε).le; positivity
  have ha10 : a ≤ 1 / 10 := hvld.2
  have hterm : ∀ u ∈ neighborFinset G v,
      (1 - a) ^ (tParam S o τ v u c : ℝ) ≤
        1 - constK ε / Real.log (Δ : ℝ) * (tParam S o τ v u c : ℝ) / LSeq ε Δ i ∧
      1 - constK ε / Real.log (Δ : ℝ) * (tParam S o τ v u c : ℝ) / LSeq ε Δ i ≤ 1 := by
    intro u _
    set t : ℝ := (tParam S o τ v u c : ℝ)
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    have htL : t ≤ LSeq ε Δ i ^ (1 / 2 - beta ε) :=
      tParam_le_rpow_half_sub_beta hε h2 hD S v u c hL
    have hkc := (keepClaim_and_inv_bounds hε hΔ hL ht0 htL).1
    set x := constK ε * (1 + uε / 30) * t / (LSeq ε Δ i * Real.log (Δ : ℝ))
    have hx_eq : a * t = x := by dsimp [a, x]; ring
    have hx0 : 0 ≤ x := hx_eq ▸ mul_nonneg ha0 ht0
    have h1 : (1 - a) ^ t ≤ Real.exp (-x) :=
      (Real.rpow_le_rpow (by linarith) (one_sub_le_exp_neg a) ht0).trans_eq
        (by rw [← Real.exp_mul, ← hx_eq]; ring_nf)
    have h2' : Real.exp (-x) ≤ 1 - x / (1 + uε / 30) :=
      (exp_neg_le_one_sub_add_sq_div_two hx0).trans hkc
    have hid : x / (1 + uε / 30) = constK ε / Real.log (Δ : ℝ) * t / LSeq ε Δ i := by
      have : 1 + uε / 30 ≠ 0 := by positivity
      dsimp [x]; field_simp
    have hnn : 0 ≤ constK ε / Real.log (Δ : ℝ) * t / LSeq ε Δ i := by
      have := (constK_pos hε).le; positivity
    exact ⟨h1.trans (hid ▸ h2'), by linarith⟩
  have hprod_le1 : keepProbVC ε Δ i S o τ v c ≤ 1 := by
    rw [keepProbVC_def]
    exact Finset.prod_le_one₀
      (fun u hu ↦ (Real.rpow_nonneg (by linarith) _).trans (hterm u hu).1)
      (fun u hu ↦ (hterm u hu).2)
  have hprod_ge : (1 - a) ^ (tTotal S o τ v c : ℝ) ≤ keepProbVC ε Δ i S o τ v c := by
    rw [keepProbVC_def, tTotal_def, Nat.cast_sum]
    have hsum : (1 - a) ^ (∑ u ∈ neighborFinset G v, (tParam S o τ v u c : ℝ)) =
        ∏ u ∈ neighborFinset G v, (1 - a) ^ (tParam S o τ v u c : ℝ) := by
      induction (neighborFinset G v) using Finset.cons_induction with
      | empty => simp
      | cons x s hxs ih =>
        rw [Finset.sum_cons, Real.rpow_add (by linarith), Finset.prod_cons, ih]
    rw [hsum]
    exact Finset.prod_le_prod₀ (fun u _ ↦ Real.rpow_nonneg (by linarith) _)
      (fun u hu ↦ (hterm u hu).1)
  have ht_le : (tTotal S o τ v c : ℝ) ≤ TSeq ε Δ i := hP.tTotal_le hv hc
  have hkeep_le : keepSeq ε Δ i ≤ (1 - a) ^ (tTotal S o τ v c : ℝ) := by
    rw [keepSeq_eq_of_nonneg ε Δ i (by dsimp [a, uε] at ha10; linarith)]
    exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) ht_le
  exact ⟨hkeep_le.trans hprod_ge, hprod_le1⟩

/-- Pointwise step-ratio bound `TSeq ε Δ i / LSeq ε Δ i < Real.log Δ` whenever
`thresh ε Δ ≤ LSeq ε Δ i` above `deltaThreshold ε`. -/
theorem TSeq_div_LSeq_lt_log_of_thresh_le {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hL : thresh ε Δ ≤ LSeq ε Δ i) :
    TSeq ε Δ i / LSeq ε Δ i < Real.log (Δ : ℝ) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hlog10 := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hlog : 0 < Real.log (Δ : ℝ) := by linarith
  have hth1000 := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  have hL_nonpos : ∀ j k : ℕ, LSeq ε Δ j ≤ 0 → LSeq ε Δ (j + k) ≤ 0 := by
    intro j k h0; induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.add_succ, LSeq_succ_eq]
      have hmul : LSeq ε Δ (j + k) * keepSeq ε Δ (j + k) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ih (keepSeq_nonneg ε Δ _)
      have hrp : 0 ≤ (max 0 (LSeq ε Δ (j + k))) ^ (1 - beta ε / 2) :=
        Real.rpow_nonneg (le_max_left _ _) _
      linarith
  have hLj_pos : ∀ j ≤ i, 0 < LSeq ε Δ j := by
    intro j hj; by_contra hle; push Not at hle
    have := hL_nonpos j (i - j) hle
    rw [Nat.add_sub_of_le hj] at this; linarith
  have hTk_pos : ∀ j ≤ i, 0 < TSeq ε Δ j ∧ keepSeq ε Δ j ≤ 1 := by
    intro j hj; induction j with
    | zero =>
      have hT0 := T₀_pos hε h2
      have hL0 := L₀_pos hε h2
      have hpos_div : 0 ≤ constK ε * (1 + ε * Real.exp (-ε) / 30) /
          (L₀ ε Δ * Real.log (Δ : ℝ)) := by
        have := (constK_pos hε).le; have := mul_nonneg hε.le (Real.exp_pos (-ε)).le; positivity
      refine ⟨hT0, ?_⟩
      rw [keepSeq_def, LSeq_zero, TSeq_zero, keepStep_def]
      exact Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one (by linarith)) hT0.le
    | succ m ih =>
      obtain ⟨hTm, hkm⟩ := ih (Nat.le_of_succ_le hj)
      have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ
      have hk0 := keepSeq_nonneg ε Δ m
      have hfac : 0 < 1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ m := by nlinarith
      have hTsucc : 0 < TSeq ε Δ (m + 1) := by
        rw [TSeq_succ_eq_of_nonneg hTm.le]
        have h1 : 0 ≤ TSeq ε Δ m * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ m) *
            keepSeq ε Δ m := by positivity
        linarith [Real.rpow_pos_of_pos hTm (1 - beta ε / 2)]
      have hLsucc := hLj_pos (m + 1) hj
      have hpos_div : 0 ≤ constK ε * (1 + ε * Real.exp (-ε) / 30) /
          (LSeq ε Δ (m + 1) * Real.log (Δ : ℝ)) := by
        have := (constK_pos hε).le; have := mul_nonneg hε.le (Real.exp_pos (-ε)).le; positivity
      refine ⟨hTsucc, ?_⟩
      rw [keepSeq_def, keepStep_def]
      exact Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one (by linarith)) hTsucc.le
  have hLj_ge : ∀ j ≤ i, thresh ε Δ ≤ LSeq ε Δ j := by
    intro j hj
    have hstep_dec : ∀ d m : ℕ, m + d = i → LSeq ε Δ i ≤ LSeq ε Δ m := by
      intro d; induction d with
      | zero => intro m hm; rw [add_zero] at hm; rw [hm]
      | succ d ihd =>
        intro m hm
        have hlt : m < i := by omega
        have hpos := hLj_pos m hlt.le
        have hk1 := (hTk_pos m hlt.le).2
        have hdec : LSeq ε Δ (m + 1) ≤ LSeq ε Δ m := by
          rw [LSeq_succ_eq_of_nonneg hpos.le]
          linarith [mul_le_of_le_one_right hpos.le hk1,
            Real.rpow_nonneg hpos.le (1 - beta ε / 2)]
        exact (ihd (m + 1) (by omega)).trans hdec
    exact hL.trans (hstep_dec (i - j) j (Nat.add_sub_of_le hj))
  set B := max 2 (T₀ ε Δ / L₀ ε Δ)
  have hB_lt : B < Real.log (Δ : ℝ) := max_lt (by linarith) (T₀_div_L₀_lt_log hε h2)
  suffices hrat : ∀ j ≤ i, TSeq ε Δ j / LSeq ε Δ j ≤ B from (hrat i le_rfl).trans_lt hB_lt
  intro j hj; induction j with
  | zero => simp [LSeq_zero, TSeq_zero, B]
  | succ m ih =>
    have hm_le := Nat.le_of_succ_le hj
    have hrm := ih hm_le
    have hLm_th := hLj_ge m hm_le
    have hLm1_th := hLj_ge (m + 1) hj
    have hLm_pos := hLj_pos m hm_le
    have hLm1_pos := hLj_pos (m + 1) hj
    obtain ⟨hTm_pos, hkm_le1⟩ := hTk_pos m hm_le
    have hkm0 := keepSeq_nonneg ε Δ m
    have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ
    have hβ0 := beta_pos hε; have hβ2 := beta_lt_half hε; have hcK := constK_pos hε
    rcases lt_or_ge (TSeq ε Δ m) (thresh ε Δ) with hTm_lt | hTm_th
    · have hrp_le : TSeq ε Δ m ^ (1 - beta ε / 2) ≤ thresh ε Δ := by
        rcases le_or_gt (TSeq ε Δ m) 1 with hle1 | hgt1
        · exact (Real.rpow_le_one hTm_pos.le hle1 (by linarith)).trans (by linarith)
        · exact (Real.rpow_le_self_of_one_le hgt1.le (by linarith)).trans hTm_lt.le
      have hfac_le1 : (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ m) * keepSeq ε Δ m ≤ 1 := by
        have : 0 ≤ constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ m := by positivity
        nlinarith
      have hT1_lt : TSeq ε Δ (m + 1) < 2 * LSeq ε Δ (m + 1) := by
        rw [TSeq_succ_eq_of_nonneg hTm_pos.le, mul_assoc]
        linarith [mul_le_of_le_one_right hTm_pos.le hfac_le1]
      exact ((div_lt_iff₀ hLm1_pos).2 hT1_lt).le.trans (le_max_left _ _)
    · have hkeep_lb : (1 / 2 : ℝ) ≤ keepSeq ε Δ m := by
        have hexp := keepStep_ge_exp_of_thresh_le hε hΔ hLm_th hTm_pos.le
        rw [← keepSeq_def] at hexp
        rcases le_max_iff.mp hrm with hr2 | hr0
        · have hu_le : ε * Real.exp (-ε) ≤ 1 := by
            have := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ε] :
              ε ≤ Real.exp ε) (Real.exp_pos (-ε)).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          have harg : constK ε * (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ m /
              (LSeq ε Δ m * Real.log (Δ : ℝ)) ≤ 1 / 2 := by
            have h0 : 0 ≤ ε * Real.exp (-ε) := mul_nonneg hε.le (Real.exp_pos _).le
            calc _ = (constK ε / Real.log (Δ : ℝ)) * (1 + ε * Real.exp (-ε) / 20) *
                  (TSeq ε Δ m / LSeq ε Δ m) := by ring
              _ ≤ (1 / 10) * (1 + 1 / 20) * 2 := by gcongr
              _ ≤ 1 / 2 := by norm_num
          have harg' : -(1 / 2 : ℝ) ≤ -constK ε * (1 + ε * Real.exp (-ε) / 20) *
              TSeq ε Δ m / (LSeq ε Δ m * Real.log (Δ : ℝ)) := by
            calc -(1 / 2 : ℝ) ≤ -(constK ε * (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ m /
                  (LSeq ε Δ m * Real.log (Δ : ℝ))) := neg_le_neg harg
              _ = _ := by ring
          have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            linarith [one_sub_le_exp_neg (1 / 2 : ℝ)]
          exact (hexp_half.trans (Real.exp_le_exp.2 harg')).trans hexp
        · have harg : constK ε * (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ m /
              (LSeq ε Δ m * Real.log (Δ : ℝ)) ≤
              constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2 := by
            have h0 : 0 ≤ constK ε * (1 + ε * Real.exp (-ε) / 20) := by
              have := mul_nonneg hε.le (Real.exp_pos (-ε)).le; positivity
            calc _ = (constK ε * (1 + ε * Real.exp (-ε) / 20) / Real.log (Δ : ℝ)) *
                  (TSeq ε Δ m / LSeq ε Δ m) := by ring
              _ ≤ (constK ε * (1 + ε * Real.exp (-ε) / 20) / Real.log (Δ : ℝ)) *
                  (T₀ ε Δ / L₀ ε Δ) := mul_le_mul_of_nonneg_left hr0 (div_nonneg h0 hlog.le)
              _ = _ := by rw [T₀_div_L₀ hε h2]; field_simp [hlog.ne']
          have harg' : -(constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) ≤
              -constK ε * (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ m /
                (LSeq ε Δ m * Real.log (Δ : ℝ)) := by
            calc -(constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2)
                ≤ -(constK ε * (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ m /
                  (LSeq ε Δ m * Real.log (Δ : ℝ))) := neg_le_neg harg
              _ = _ := by ring
          have hexp_eq : Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) /
              (Real.sqrt 2 + ε / 2) ^ 2) =
              Real.exp (-(constK ε * (1 + ε * Real.exp (-ε) / 20) /
                (Real.sqrt 2 + ε / 2) ^ 2)) := by
            congr 1; ring
          exact ((half_le_exp_constK_bound hε).trans
            (hexp_eq ▸ Real.exp_le_exp.2 harg')).trans hexp
      have hL_eq : LSeq ε Δ (m + 1) =
          LSeq ε Δ m * (keepSeq ε Δ m - LSeq ε Δ m ^ (-beta ε / 2)) := by
        rw [LSeq_succ_eq_of_nonneg hLm_pos.le,
          show (1 - beta ε / 2 : ℝ) = 1 + (-beta ε / 2) by ring,
          Real.rpow_add hLm_pos, Real.rpow_one, mul_sub]
      have hfac_pos : 0 < keepSeq ε Δ m - LSeq ε Δ m ^ (-beta ε / 2) :=
        pos_of_mul_pos_right (hL_eq ▸ hLm1_pos) hLm_pos.le
      have hstep_a : keepSeq ε Δ m ^ 2 * TSeq ε Δ m ^ (1 - beta ε / 8) ≤
          TSeq ε Δ m * (constK ε / Real.log (Δ : ℝ)) * keepSeq ε Δ m ^ 2 := by
        have hTm8 : Real.log (Δ : ℝ) / constK ε ≤ TSeq ε Δ m ^ (beta ε / 8) := (div_le_iff₀ hcK).2
          ((deltaThreshold_aux_bounds hε hΔ).1.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (thresh_pos ε h2).le hTm_th (by positivity)) hcK.le).trans_eq (mul_comm _ _)))
        have hmul : TSeq ε Δ m ^ (1 - beta ε / 8) ≤
            TSeq ε Δ m * (constK ε / Real.log (Δ : ℝ)) := by
          rw [show (1 - beta ε / 8 : ℝ) = 1 + (-(beta ε / 8)) by ring, Real.rpow_add hTm_pos,
            Real.rpow_one]
          refine mul_le_mul_of_nonneg_left ?_ hTm_pos.le
          rw [Real.rpow_neg hTm_pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hTm_pos _)]
          have : 1 ≤ TSeq ε Δ m ^ (beta ε / 8) * (constK ε / Real.log (Δ : ℝ)) := by
            rwa [← div_le_iff₀ (div_pos hcK hlog), one_div, inv_div]
          linarith
        exact (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)).trans_eq (by ring)
      have hstep_b : TSeq ε Δ m ^ (1 - beta ε / 4) ≤
          keepSeq ε Δ m ^ 2 * TSeq ε Δ m ^ (1 - beta ε / 8) - TSeq ε Δ m ^ (1 - beta ε / 2) := by
        have hTm8 := (deltaThreshold_aux_bounds hε hΔ).2.1.trans
          (Real.rpow_le_rpow (thresh_pos ε h2).le hTm_th (by positivity))
        have hTneg := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ TSeq ε Δ m)
          (by linarith : -beta ε / 4 ≤ 0)
        have hk2 : 1 / 4 ≤ keepSeq ε Δ m ^ 2 := by nlinarith
        have hmul2 : 2 ≤ keepSeq ε Δ m ^ 2 * TSeq ε Δ m ^ (beta ε / 8) := by
          nlinarith [Real.rpow_nonneg hTm_pos.le (beta ε / 8)]
        have hres := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ keepSeq ε Δ m ^ 2 *
          TSeq ε Δ m ^ (beta ε / 8) - TSeq ε Δ m ^ (-beta ε / 4))
          (Real.rpow_nonneg hTm_pos.le (1 - beta ε / 4))
        rw [one_mul, sub_mul, mul_assoc] at hres
        rwa [show 1 - beta ε / 8 = beta ε / 8 + (1 - beta ε / 4) by ring, Real.rpow_add hTm_pos,
          show 1 - beta ε / 2 = -beta ε / 4 + (1 - beta ε / 4) by ring, Real.rpow_add hTm_pos]
      have hstep_c : (TSeq ε Δ m / LSeq ε Δ m) ^ (beta ε / 2) < TSeq ε Δ m ^ (beta ε / 4) := by
        have hlt1 := Real.rpow_lt_rpow (div_nonneg hTm_pos.le hLm_pos.le)
          (hrm.trans_lt hB_lt) (by linarith : 0 < beta ε / 2)
        have hlog1 : 1 ≤ Real.log (Δ : ℝ) := by linarith
        have hlog2 : Real.log (Δ : ℝ) ^ 2 ≤ TSeq ε Δ m :=
          (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hlog1 (n := 2))).trans
            ((show _ = Real.log (Δ : ℝ) ^ 4 by ring).trans_le
              ((log_pow_four_le_thresh_of_deltaThreshold_lt hε hΔ).trans hTm_th))
        have hpow_eq : Real.log (Δ : ℝ) ^ (beta ε / 2) =
            (Real.log (Δ : ℝ) ^ 2) ^ (beta ε / 4) := by
          rw [← Real.rpow_natCast (Real.log (Δ : ℝ)) 2, ← Real.rpow_mul (by linarith)]
          congr 1; ring
        exact lt_of_lt_of_le hlt1 (hpow_eq ▸ Real.rpow_le_rpow (by positivity) hlog2 (by linarith))
      have hstep_d : TSeq ε Δ m * LSeq ε Δ m ^ (-beta ε / 2) < TSeq ε Δ m ^ (1 - beta ε / 4) := by
        have hmul := mul_lt_mul_of_pos_left hstep_c (Real.rpow_pos_of_pos hTm_pos (1 - beta ε / 2))
        rwa [Real.div_rpow hTm_pos.le hLm_pos.le, mul_div_assoc', ← Real.rpow_add hTm_pos,
          show 1 - beta ε / 2 + beta ε / 2 = 1 by ring, Real.rpow_one, div_eq_mul_inv,
          ← Real.rpow_neg hLm_pos.le, show -(beta ε / 2) = -beta ε / 2 by ring,
          ← Real.rpow_add hTm_pos, show 1 - beta ε / 2 + beta ε / 4 = 1 - beta ε / 4 by ring]
          at hmul
      have hT_lt : TSeq ε Δ (m + 1) <
          TSeq ε Δ m * (keepSeq ε Δ m - LSeq ε Δ m ^ (-beta ε / 2)) := by
        rw [TSeq_succ_eq_of_nonneg hTm_pos.le]; linarith
      have hratio_lt : TSeq ε Δ (m + 1) / LSeq ε Δ (m + 1) < TSeq ε Δ m / LSeq ε Δ m :=
        (div_lt_iff₀ hLm1_pos).2 (hT_lt.trans_eq (by rw [hL_eq]; field_simp [hLm_pos.ne']))
      exact hratio_lt.le.trans hrm

end KeepClaim

/-! ### 2. Step-1 Truncation and Bundled Product Probability Space -/

section ProductSpace

/-- Discrete truncated list size $\max(1, \lceil L_i \rceil)$ for step 1 of iteration $i + 1$. -/
@[expose] def truncSize (ε : ℝ) (Δ i : ℕ) : ℕ := max 1 (Nat.ceil (LSeq ε Δ i))

lemma truncSize_def (ε : ℝ) (Δ i : ℕ) : truncSize ε Δ i = max 1 (Nat.ceil (LSeq ε Δ i)) := rfl

/-- Positivity of `truncSize ε Δ i`. -/
theorem truncSize_pos (ε : ℝ) (Δ i : ℕ) : 0 < truncSize ε Δ i := by
  rw [truncSize_def]; positivity

/-- Lower bound `1 ≤ truncSize ε Δ i`. -/
theorem one_le_truncSize (ε : ℝ) (Δ i : ℕ) : 1 ≤ truncSize ε Δ i := le_max_left _ _

/-- `NeZero` instance for `truncSize ε Δ i`. -/
instance instNeZeroTruncSize (ε : ℝ) (Δ i : ℕ) : NeZero (truncSize ε Δ i) :=
  ⟨(truncSize_pos ε Δ i).ne'⟩

/-- When `0 < LSeq ε Δ i`, `truncSize ε Δ i` equals `Nat.ceil (LSeq ε Δ i)`. -/
theorem truncSize_eq_ceil_of_pos {ε : ℝ} {Δ i : ℕ} (hL : 0 < LSeq ε Δ i) :
    truncSize ε Δ i = Nat.ceil (LSeq ε Δ i) :=
  max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hL).ne')

/-- Real upper bound `LSeq ε Δ i ≤ truncSize ε Δ i`. -/
theorem LSeq_le_truncSize (ε : ℝ) (Δ i : ℕ) : LSeq ε Δ i ≤ (truncSize ε Δ i : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (LSeq ε Δ i)))

/-- Truncated color list at `v` of exact size `truncSize ε Δ i` when `v` is uncolored and
`truncSize ε Δ i ≤ (S.lists v).card`. -/
@[expose] def truncLists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    (v : V) : Finset ℕ :=
  if h : S.color v = none ∧ truncSize ε Δ i ≤ (S.lists v).card then
    (Finset.univ : Finset (Fin (truncSize ε Δ i))).image
      (fun k ↦ (S.lists v).orderEmbOfFin rfl (Fin.castLE h.2 k))
  else S.lists v

lemma truncLists_def {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V) :
    truncLists ε Δ i S v =
      if h : S.color v = none ∧ truncSize ε Δ i ≤ (S.lists v).card then
        (Finset.univ : Finset (Fin (truncSize ε Δ i))).image
          (fun k ↦ (S.lists v).orderEmbOfFin rfl (Fin.castLE h.2 k))
      else S.lists v := rfl

/-- `truncLists ε Δ i S v` is always a subset of `S.lists v`. -/
theorem truncLists_subset {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V) :
    truncLists ε Δ i S v ⊆ S.lists v := by
  rw [truncLists_def]; split_ifs with h
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
    exact Finset.orderEmbOfFin_mem (S.lists v) rfl _
  · exact Finset.Subset.rfl

@[simp, grind =]
theorem truncLists_of_color_ne_none {V : Type*} (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V) {v : V} (hv : S.color v ≠ none) :
    truncLists ε Δ i S v = S.lists v := by
  rw [truncLists_def, dite_eq_right_of_eq_false (eq_false (fun h ↦ hv h.1))]

/-- For an uncolored vertex with `truncSize ε Δ i ≤ (S.lists v).card`, `truncLists` has exact
cardinality `truncSize ε Δ i`. -/
theorem card_truncLists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) {v : V}
    (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card) :
    (truncLists ε Δ i S v).card = truncSize ε Δ i := by
  rw [truncLists_def, dite_eq_left_of_eq_true (eq_true ⟨hv, hcard⟩),
    Finset.card_image_of_injective]
  · exact Finset.card_fin _
  · intro k₁ k₂ heq
    exact Fin.castLE_injective hcard (((S.lists v).orderEmbOfFin rfl).injective heq)

/-- Cardinality of `truncLists ε Δ i S v` never exceeds `(S.lists v).card`. -/
theorem card_truncLists_le {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V) :
    (truncLists ε Δ i S v).card ≤ (S.lists v).card :=
  Finset.card_le_card (truncLists_subset ε Δ i S v)

/-- For uncolored `u`, `(truncLists ε Δ i S u).card ≤ truncSize ε Δ i`. -/
theorem card_truncLists_le_truncSize {V : Type*} (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V) {u : V} (hu : S.color u = none) :
    (truncLists ε Δ i S u).card ≤ truncSize ε Δ i := by
  by_cases h : truncSize ε Δ i ≤ (S.lists u).card
  · exact (card_truncLists ε Δ i S hu h).le
  · rw [truncLists_def, dite_eq_right_of_eq_false (eq_false (fun hc ↦ h hc.2))]; omega

/-- Truncated coloring state after step 1 of iteration `i + 1`. -/
@[expose] def truncState {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) :
    PartialListColoring V where
  color := S.color
  lists := truncLists ε Δ i S

lemma truncState_def {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) :
    truncState ε Δ i S = ⟨S.color, truncLists ε Δ i S⟩ := rfl

@[simp, grind =]
theorem truncState_color {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V) :
    (truncState ε Δ i S).color v = S.color v := rfl

@[simp, grind =]
theorem truncState_lists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V) :
    (truncState ε Δ i S).lists v = truncLists ε Δ i S v := rfl

/-- Ordered slot enumeration of `truncLists ε Δ i S v` indexed by `Fin (truncSize ε Δ i)`. -/
@[expose] def slotColor {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V)
    (k : Fin (truncSize ε Δ i)) : ℕ :=
  if h : (truncLists ε Δ i S v).card = truncSize ε Δ i then
    (truncLists ε Δ i S v).orderEmbOfFin h k
  else k.1

lemma slotColor_def {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V) (v : V)
    (k : Fin (truncSize ε Δ i)) :
    slotColor ε Δ i S v k =
      if h : (truncLists ε Δ i S v).card = truncSize ε Δ i then
        (truncLists ε Δ i S v).orderEmbOfFin h k
      else k.1 := rfl

/-- Each slot color belongs to `truncLists ε Δ i S v` when `v` is uncolored with sufficient list
size. -/
theorem slotColor_mem_truncLists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    {v : V} (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card)
    (k : Fin (truncSize ε Δ i)) :
    slotColor ε Δ i S v k ∈ truncLists ε Δ i S v := by
  have hc := card_truncLists ε Δ i S hv hcard
  rw [slotColor_def, dite_eq_left_of_eq_true (eq_true hc)]
  exact Finset.orderEmbOfFin_mem _ hc k

/-- Each slot color belongs to `S.lists v` when `v` is uncolored with sufficient list size. -/
theorem slotColor_mem_lists {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    {v : V} (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card)
    (k : Fin (truncSize ε Δ i)) :
    slotColor ε Δ i S v k ∈ S.lists v :=
  truncLists_subset ε Δ i S v (slotColor_mem_truncLists ε Δ i S hv hcard k)

/-- `slotColor ε Δ i S v` is injective when `v` is uncolored with sufficient list size. -/
theorem slotColor_injective {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    {v : V} (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card) :
    Function.Injective (slotColor ε Δ i S v) := by
  have hc := card_truncLists ε Δ i S hv hcard
  intro k₁ k₂ heq
  rw [slotColor_def, slotColor_def, dite_eq_left_of_eq_true (eq_true hc),
    dite_eq_left_of_eq_true (eq_true hc)] at heq
  exact ((truncLists ε Δ i S v).orderEmbOfFin hc).injective heq

/-- Surjective image identity `univ.image (slotColor ε Δ i S v) = truncLists ε Δ i S v` when `v`
is uncolored with sufficient list size. -/
theorem image_univ_slotColor {V : Type*} (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V)
    {v : V} (hv : S.color v = none) (hcard : truncSize ε Δ i ≤ (S.lists v).card) :
    (Finset.univ : Finset (Fin (truncSize ε Δ i))).image (slotColor ε Δ i S v) =
      truncLists ε Δ i S v := by
  refine Finset.eq_of_subset_of_card_le (fun c hc ↦ ?_) ?_
  · rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
    exact slotColor_mem_truncLists ε Δ i S hv hcard k
  · rw [Finset.card_image_of_injective _ (slotColor_injective ε Δ i S hv hcard),
      Finset.card_fin, card_truncLists ε Δ i S hv hcard]

section GraphTruncation

variable {α β : Type*} {G : Graph α β}

/-- Under Property `P(i)` and `0 < LSeq ε Δ i`, every uncolored vertex satisfies
`truncSize ε Δ i ≤ (S.lists v).card`. -/
theorem truncSize_le_card_lists_of_propertyP [Finite V(G)] {ε : ℝ} {Δ i : ℕ} {o : G.Orientation}
    {τ : E(G) → ℕ × ℕ} {S : PartialListColoring V(G)} (hP : SatisfiesPropertyP ε Δ i o τ S)
    (hL : 0 < LSeq ε Δ i) {v : V(G)} (hv : S.color v = none) :
    truncSize ε Δ i ≤ (S.lists v).card := by
  rw [truncSize_eq_ceil_of_pos hL]
  exact Nat.ceil_le.mpr (hP.le_card_lists hv)

/-- Truncating lists can only decrease `tParam`. -/
theorem tParam_truncState_le (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ) :
    tParam (truncState ε Δ i S) o τ v u c ≤ tParam S o τ v u c :=
  tParam_le_of_lists_subset o τ v u c id fun _ ↦ truncLists_subset ε Δ i S u

/-- Truncating lists can only decrease `tTotal`. -/
theorem tTotal_truncState_le [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    tTotal (truncState ε Δ i S) o τ v c ≤ tTotal S o τ v c :=
  tTotal_le_of_lists_subset o τ v c (fun _ ↦ id) (fun u _ ↦ truncLists_subset ε Δ i S u)

/-- For an uncolored neighbor `u` with `truncSize ε Δ i ≤ (S.lists u).card`,
`tParam (truncState ε Δ i S)` counts conflicting slots `k : Fin (truncSize ε Δ i)`. -/
theorem tParam_truncState_eq_card_filter (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v u : V(G)) (c : ℕ)
    [DecidablePred fun c' ↦ hasConstraint o τ v u c c']
    (hadj : G.Adj v.1 u.1) (hu : S.color u = none)
    (hcard : truncSize ε Δ i ≤ (S.lists u).card) :
    tParam (truncState ε Δ i S) o τ v u c =
      ((Finset.univ : Finset (Fin (truncSize ε Δ i))).filter fun k ↦
        hasConstraint o τ v u c (slotColor ε Δ i S u k)).card := by
  rw [tParam_eq_card_filter (truncState ε Δ i S) o τ v u c hadj hu, truncState_lists,
    ← image_univ_slotColor ε Δ i S hu hcard, Finset.filter_image,
    Finset.card_image_of_injective _ (slotColor_injective ε Δ i S hu hcard)]

end GraphTruncation

/-- Flat independent trial index type `V ⊕ (V × Fin m)` for one iteration of the procedure. -/
abbrev TrialIdx (V : Type*) (m : ℕ) := V ⊕ (V × Fin m)

/-- Coordinate outcome space at each trial index: `(activated, slot)` for vertex trials `.inl u`,
and `Bool` for equalizing coin trials `.inr (v, k)`. -/
abbrev TrialCoord {V : Type*} (m : ℕ) : TrialIdx V m → Type
  | .inl _ => Bool × Fin m
  | .inr _ => Bool

/-- Finiteness of each coordinate space `TrialCoord m idx`. -/
instance instFiniteTrialCoord {V : Type*} (m : ℕ) (idx : TrialIdx V m) :
    Finite (TrialCoord m idx) :=
  match idx with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

/-- `Fintype` structure on each coordinate space `TrialCoord m idx`. -/
instance instFintypeTrialCoord {V : Type*} (m : ℕ) (idx : TrialIdx V m) :
    Fintype (TrialCoord m idx) :=
  match idx with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

/-- Discrete measurable space on each coordinate `TrialCoord m idx`. -/
instance instMeasurableSpaceTrialCoord {V : Type*} (m : ℕ) (idx : TrialIdx V m) :
    MeasurableSpace (TrialCoord m idx) :=
  match idx with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

/-- `DiscreteMeasurableSpace` instance on each coordinate `TrialCoord m idx`. -/
instance instDiscreteMeasurableSpaceTrialCoord {V : Type*} (m : ℕ) (idx : TrialIdx V m) :
    DiscreteMeasurableSpace (TrialCoord m idx) :=
  match idx with
  | .inl _ => inferInstance
  | .inr _ => inferInstance

/-- Clamped vertex activation probability $\min(1, \max(0, K / \ln \Delta))$. -/
@[expose] def pAct (ε : ℝ) (Δ : ℕ) : ℝ := min 1 (max 0 (constK ε / Real.log (Δ : ℝ)))

lemma pAct_def (ε : ℝ) (Δ : ℕ) : pAct ε Δ = min 1 (max 0 (constK ε / Real.log (Δ : ℝ))) := rfl

/-- Nonnegativity of `pAct ε Δ`. -/
theorem pAct_nonneg (ε : ℝ) (Δ : ℕ) : 0 ≤ pAct ε Δ := by
  rw [pAct_def]; exact le_min zero_le_one (le_max_left _ _)

/-- Upper bound `pAct ε Δ ≤ 1`. -/
theorem pAct_le_one (ε : ℝ) (Δ : ℕ) : pAct ε Δ ≤ 1 := min_le_left _ _

/-- Above `deltaThreshold ε`, `pAct ε Δ = constK ε / Real.log Δ`. -/
theorem pAct_eq_of_deltaThreshold_lt {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ) :
    pAct ε Δ = constK ε / Real.log (Δ : ℝ) := by
  have hlog := log_nat_pos (two_le_of_deltaThreshold_lt hε hΔ)
  have hnn : 0 ≤ constK ε / Real.log (Δ : ℝ) := div_nonneg (constK_pos hε).le hlog.le
  have hle1 : constK ε / Real.log (Δ : ℝ) ≤ 1 :=
    (constK_div_log_le_of_deltaThreshold_lt hε hΔ).trans (by norm_num)
  rw [pAct_def, max_eq_right hnn, min_eq_right hle1]

section StepMeasures

variable {α β : Type*} {G : Graph α β}

/-- Exact pre-equalization survival probability of `c` at `v` on the truncated state. -/
@[expose] def survProb [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) : ℝ :=
  ∏ u ∈ uncolNeighbors G S v,
    (1 - pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) / (truncSize ε Δ i : ℝ))

lemma survProb_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    survProb ε Δ i S o τ v c =
      ∏ u ∈ uncolNeighbors G S v,
        (1 - pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) /
          (truncSize ε Δ i : ℝ)) := rfl

private lemma tParam_truncState_le_truncSize (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) {v u : V(G)} (hu : S.color u = none) (c : ℕ) :
    tParam (truncState ε Δ i S) o τ v u c ≤ truncSize ε Δ i := by
  classical
  by_cases hadj : G.Adj v.1 u.1
  · rw [tParam_eq_card_filter (truncState ε Δ i S) o τ v u c hadj hu, truncState_lists]
    exact (Finset.card_filter_le _ _).trans (card_truncLists_le_truncSize ε Δ i S hu)
  · simp [tParam_eq_zero_of_not_adj hadj]

/-- Nonnegativity of `survProb` and upper bound `survProb ≤ 1`. -/
theorem survProb_bounds [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    0 ≤ survProb ε Δ i S o τ v c ∧ survProb ε Δ i S o τ v c ≤ 1 := by
  have hm : (0 : ℝ) < (truncSize ε Δ i : ℝ) := by exact_mod_cast truncSize_pos ε Δ i
  have hfac : ∀ u ∈ uncolNeighbors G S v,
      0 ≤ 1 - pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) / (truncSize ε Δ i : ℝ) ∧
        1 - pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) /
          (truncSize ε Δ i : ℝ) ≤ 1 := by
    intro u hu
    have ht : (tParam (truncState ε Δ i S) o τ v u c : ℝ) ≤ (truncSize ε Δ i : ℝ) := by
      exact_mod_cast tParam_truncState_le_truncSize ε Δ i S o τ (mem_uncolNeighbors.mp hu).2 c
    have hp0 := pAct_nonneg ε Δ; have hp1 := pAct_le_one ε Δ
    have hdiv_nn : 0 ≤ pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) /
        (truncSize ε Δ i : ℝ) := by positivity
    have hdiv_le1 : pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) /
        (truncSize ε Δ i : ℝ) ≤ 1 := by
      rw [div_le_one hm]; nlinarith
    exact ⟨by linarith, by linarith⟩
  rw [survProb_def]
  exact ⟨Finset.prod_nonneg fun u hu ↦ (hfac u hu).1,
    Finset.prod_le_one₀ (fun u hu ↦ (hfac u hu).1) (fun u hu ↦ (hfac u hu).2)⟩

/-- Strict positivity of `survProb` above `deltaThreshold ε`. -/
theorem survProb_pos_of_deltaThreshold_lt [Finite V(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (S : PartialListColoring V(G)) (o : G.Orientation)
    (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    0 < survProb ε Δ i S o τ v c := by
  rw [survProb_def]
  refine Finset.prod_pos fun u hu ↦ ?_
  have hm : (0 : ℝ) < (truncSize ε Δ i : ℝ) := by exact_mod_cast truncSize_pos ε Δ i
  have ht : (tParam (truncState ε Δ i S) o τ v u c : ℝ) ≤ (truncSize ε Δ i : ℝ) := by
    exact_mod_cast tParam_truncState_le_truncSize ε Δ i S o τ (mem_uncolNeighbors.mp hu).2 c
  have hp : pAct ε Δ ≤ 1 / 10 := by
    rw [pAct_eq_of_deltaThreshold_lt hε hΔ]
    exact constK_div_log_le_of_deltaThreshold_lt hε hΔ
  have hdiv : pAct ε Δ * (tParam (truncState ε Δ i S) o τ v u c : ℝ) /
      (truncSize ε Δ i : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ hm]; nlinarith [pAct_nonneg ε Δ]
  linarith

/-- Comparison `keepProbVC ε Δ i S o τ v c ≤ survProb ε Δ i S o τ v c` when
`thresh ε Δ ≤ LSeq ε Δ i` and `(o.conflictDegree τ : ℝ) ≤ dBound ε Δ`. -/
theorem keepProbVC_le_survProb [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) (S : PartialListColoring V(G))
    (hL : thresh ε Δ ≤ LSeq ε Δ i) (v : V(G)) (c : ℕ) :
    keepProbVC ε Δ i S o τ v c ≤ survProb ε Δ i S o τ v c := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hth1 := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := by linarith
  have hm_ge := LSeq_le_truncSize ε Δ i
  rw [keepProbVC_eq_prod_uncolNeighbors, survProb_def]
  refine Finset.prod_le_prod₀ (fun u _ ↦ ?_) (fun u _ ↦ ?_)
  · have ht0 : 0 ≤ (tParam S o τ v u c : ℝ) := Nat.cast_nonneg _
    have htL := tParam_le_rpow_half_sub_beta hε h2 hD S v u c hL
    have hy := (keepClaim_and_inv_bounds hε hΔ hL ht0 htL).2.1
    have hrp1 : LSeq ε Δ i ^ (-1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [mul_div_assoc]; linarith
  · rw [pAct_eq_of_deltaThreshold_lt hε hΔ]
    have hK0 : 0 ≤ constK ε / Real.log (Δ : ℝ) :=
      div_nonneg (constK_pos hε).le (log_nat_pos h2).le
    have ht_le : (tParam (truncState ε Δ i S) o τ v u c : ℝ) ≤ (tParam S o τ v u c : ℝ) := by
      exact_mod_cast tParam_truncState_le ε Δ i S o τ v u c
    have hdiv : (tParam (truncState ε Δ i S) o τ v u c : ℝ) / (truncSize ε Δ i : ℝ) ≤
        (tParam S o τ v u c : ℝ) / LSeq ε Δ i :=
      div_le_div₀ (Nat.cast_nonneg _) ht_le hLpos hm_ge
    rw [mul_div_assoc, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hdiv hK0]

/-- Combined lower bound `keepSeq ε Δ i ≤ survProb ε Δ i S o τ v c` under Property `P(i)`. -/
theorem keepSeq_le_survProb [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    keepSeq ε Δ i ≤ survProb ε Δ i S o τ v c :=
  (keepSeq_le_keepProbVC hε hΔ hD hP hL hv hc).1.trans (keepProbVC_le_survProb hε hΔ hD S hL v c)

/-- Clamped equalizing coin retention probability $1 - \mathrm{Eq}_i(v, c)$ scaled by
$L_i / \lceil L_i \rceil$ so post-equalization expected list size equals
$L_i \cdot \mathrm{Keep}_i$. -/
@[expose] def eqKeepProb [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) : ℝ :=
  min 1 (max 0 ((LSeq ε Δ i / (truncSize ε Δ i : ℝ)) *
    (keepSeq ε Δ i / survProb ε Δ i S o τ v c)))

lemma eqKeepProb_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    eqKeepProb ε Δ i S o τ v c =
      min 1 (max 0 ((LSeq ε Δ i / (truncSize ε Δ i : ℝ)) *
        (keepSeq ε Δ i / survProb ε Δ i S o τ v c))) := rfl

/-- Nonnegativity of `eqKeepProb`. -/
theorem eqKeepProb_nonneg [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    0 ≤ eqKeepProb ε Δ i S o τ v c :=
  le_min zero_le_one (le_max_left _ _)

/-- Upper bound `eqKeepProb ≤ 1`. -/
theorem eqKeepProb_le_one [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (v : V(G)) (c : ℕ) :
    eqKeepProb ε Δ i S o τ v c ≤ 1 :=
  min_le_left _ _

/-- Under Property `P(i)` and `thresh ε Δ ≤ LSeq ε Δ i`, `eqKeepProb` equals its unclamped ratio
and satisfies `survProb * eqKeepProb = (LSeq / truncSize) * keepSeq`. -/
theorem survProb_mul_eqKeepProb [Finite V(G)] [Finite E(G)] {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) {o : G.Orientation} {τ : E(G) → ℕ × ℕ}
    (hD : (o.conflictDegree τ : ℝ) ≤ dBound ε Δ) {S : PartialListColoring V(G)}
    (hP : SatisfiesPropertyP ε Δ i o τ S) (hL : thresh ε Δ ≤ LSeq ε Δ i)
    {v : V(G)} (hv : S.color v = none) {c : ℕ} (hc : c ∈ S.lists v) :
    survProb ε Δ i S o τ v c * eqKeepProb ε Δ i S o τ v c =
      (LSeq ε Δ i / (truncSize ε Δ i : ℝ)) * keepSeq ε Δ i := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have hLpos : 0 < LSeq ε Δ i := lt_of_lt_of_le (thresh_pos ε h2) hL
  have hm_pos : (0 : ℝ) < (truncSize ε Δ i : ℝ) := by exact_mod_cast truncSize_pos ε Δ i
  have hs_pos := survProb_pos_of_deltaThreshold_lt hε hΔ (i := i) S o τ v c
  have hks := keepSeq_le_survProb hε hΔ hD hP hL hv hc
  have hr1_nn : 0 ≤ LSeq ε Δ i / (truncSize ε Δ i : ℝ) := div_nonneg hLpos.le hm_pos.le
  have hr1_le1 : LSeq ε Δ i / (truncSize ε Δ i : ℝ) ≤ 1 :=
    (div_le_one hm_pos).2 (LSeq_le_truncSize ε Δ i)
  have hr2_nn : 0 ≤ keepSeq ε Δ i / survProb ε Δ i S o τ v c :=
    div_nonneg (keepSeq_nonneg ε Δ i) hs_pos.le
  have hr2_le1 : keepSeq ε Δ i / survProb ε Δ i S o τ v c ≤ 1 :=
    (div_le_one hs_pos).2 hks
  have hprod_le1 : (LSeq ε Δ i / (truncSize ε Δ i : ℝ)) *
      (keepSeq ε Δ i / survProb ε Δ i S o τ v c) ≤ 1 :=
    (mul_le_mul hr1_le1 hr2_le1 hr2_nn zero_le_one).trans_eq (one_mul 1)
  have heq : eqKeepProb ε Δ i S o τ v c =
      (LSeq ε Δ i / (truncSize ε Δ i : ℝ)) * (keepSeq ε Δ i / survProb ε Δ i S o τ v c) := by
    rw [eqKeepProb_def, max_eq_right (mul_nonneg hr1_nn hr2_nn), min_eq_right hprod_le1]
  rw [heq]; field_simp [hs_pos.ne']

private def boolCoinMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_boolCoinMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (boolCoinMeasure p) := by
  refine ⟨?_⟩
  simp [boolCoinMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)]

private lemma boolCoinMeasure_singleton_true {p : ℝ} :
    boolCoinMeasure p {true} = ENNReal.ofReal p := by
  simp [boolCoinMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma boolCoinMeasure_singleton_false {p : ℝ} :
    boolCoinMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [boolCoinMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]

private def unifFinMeasure (m : ℕ) : Measure (Fin m) :=
  ((m : ℝ≥0∞)⁻¹) • ∑ k : Fin m, Measure.dirac k

private lemma isProbabilityMeasure_unifFinMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (unifFinMeasure m) := by
  refine ⟨?_⟩
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp [unifFinMeasure, ENNReal.inv_mul_cancel hm0 (ENNReal.natCast_ne_top m)]

private lemma finset_sum_measure_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (μ : ι → Measure Ω) (A : Set Ω) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

private lemma unifFinMeasure_apply (m : ℕ) (A : Set (Fin m)) [DecidablePred (· ∈ A)] :
    unifFinMeasure m A = ((m : ℝ≥0∞)⁻¹) * (((Finset.univ.filter (· ∈ A)).card : ℕ) : ℝ≥0∞) := by
  simp only [unifFinMeasure, smul_apply, finset_sum_measure_apply,
    smul_eq_mul, Measure.dirac_apply' _ .of_discrete, Set.indicator_apply, Pi.one_apply]
  congr 1
  simp [Finset.sum_boole]

/-- Coordinate marginal probability measure at trial `idx : TrialIdx V(G) (truncSize ε Δ i)`. -/
@[expose] def stepCoordMeasure [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    ∀ idx : TrialIdx V(G) (truncSize ε Δ i), Measure (TrialCoord (truncSize ε Δ i) idx)
  | .inl _ =>
      (ENNReal.ofReal (pAct ε Δ) • Measure.dirac true +
        ENNReal.ofReal (1 - pAct ε Δ) • Measure.dirac false).prod
        (((truncSize ε Δ i : ℝ≥0∞)⁻¹) • ∑ k : Fin (truncSize ε Δ i), Measure.dirac k)
  | .inr (v, k) =>
      ENNReal.ofReal (eqKeepProb ε Δ i S o τ v (slotColor ε Δ i S v k)) • Measure.dirac true +
        ENNReal.ofReal (1 - eqKeepProb ε Δ i S o τ v (slotColor ε Δ i S v k)) •
          Measure.dirac false

private lemma stepCoordMeasure_inl_eq [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (u : V(G)) :
    stepCoordMeasure ε Δ i S o τ (.inl u) =
      (boolCoinMeasure (pAct ε Δ)).prod (unifFinMeasure (truncSize ε Δ i)) := rfl

private lemma stepCoordMeasure_inr_eq [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v : V(G)) (k : Fin (truncSize ε Δ i)) :
    stepCoordMeasure ε Δ i S o τ (.inr (v, k)) =
      boolCoinMeasure (eqKeepProb ε Δ i S o τ v (slotColor ε Δ i S v k)) := rfl

/-- Each coordinate measure `stepCoordMeasure ε Δ i S o τ idx` is a probability measure. -/
instance isProbabilityMeasure_stepCoordMeasure [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (idx : TrialIdx V(G) (truncSize ε Δ i)) :
    IsProbabilityMeasure (stepCoordMeasure ε Δ i S o τ idx) := by
  cases idx with
  | inl u =>
    rw [stepCoordMeasure_inl_eq]
    have _ := isProbabilityMeasure_boolCoinMeasure (pAct_nonneg ε Δ) (pAct_le_one ε Δ)
    have _ := isProbabilityMeasure_unifFinMeasure (truncSize ε Δ i)
    infer_instance
  | inr vk =>
    rcases vk with ⟨v, k⟩
    rw [stepCoordMeasure_inr_eq]
    exact isProbabilityMeasure_boolCoinMeasure
      (eqKeepProb_nonneg ε Δ i S o τ v _) (eqKeepProb_le_one ε Δ i S o τ v _)

/-- Product probability measure on the bundled independent trial space for iteration `i + 1`. -/
@[expose] def stepMeasure [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    Measure (∀ idx : TrialIdx V(G) (truncSize ε Δ i), TrialCoord (truncSize ε Δ i) idx) :=
  let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
  Measure.pi (stepCoordMeasure ε Δ i S o τ)

lemma stepMeasure_def [Finite V(G)] (ε : ℝ) (Δ i : ℕ) (S : PartialListColoring V(G))
    (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    stepMeasure ε Δ i S o τ =
      let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
      Measure.pi (stepCoordMeasure ε Δ i S o τ) := rfl

/-- Identification of `stepMeasure` with `Measure.pi (stepCoordMeasure ...)` for any `Fintype`
instance on `TrialIdx V(G) (truncSize ε Δ i)`. -/
theorem stepMeasure_eq_pi [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    [inst : Fintype (TrialIdx V(G) (truncSize ε Δ i))]
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    stepMeasure ε Δ i S o τ = Measure.pi (stepCoordMeasure ε Δ i S o τ) := by
  change @Measure.pi _ _ (Fintype.ofFinite _) _ (stepCoordMeasure ε Δ i S o τ) =
    @Measure.pi _ _ inst _ (stepCoordMeasure ε Δ i S o τ)
  congr 1
  exact Subsingleton.elim _ inst

/-- `stepMeasure ε Δ i S o τ` is a probability measure. -/
instance isProbabilityMeasure_stepMeasure [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) :
    IsProbabilityMeasure (stepMeasure ε Δ i S o τ) := by
  let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
  rw [stepMeasure_eq_pi]
  infer_instance

/-- Real probability of a finite-coordinate cylinder set under `stepMeasure`. -/
theorem stepMeasure_real_pi_finset [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (J : Finset (TrialIdx V(G) (truncSize ε Δ i)))
    (A : ∀ idx : TrialIdx V(G) (truncSize ε Δ i), Set (TrialCoord (truncSize ε Δ i) idx)) :
    (stepMeasure ε Δ i S o τ).real ((J : Set _).pi A) =
      ∏ idx ∈ J, (stepCoordMeasure ε Δ i S o τ idx).real (A idx) := by
  let _ : Fintype (TrialIdx V(G) (truncSize ε Δ i)) := Fintype.ofFinite _
  rw [stepMeasure_eq_pi, Measure.real_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  rfl

/-- Probability that vertex trial `.inl u` selects `(true, k)`. -/
theorem stepCoordMeasure_inl_real_singleton_true [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (u : V(G)) (k : Fin (truncSize ε Δ i)) :
    (stepCoordMeasure ε Δ i S o τ (.inl u)).real {(true, k)} =
      pAct ε Δ / (truncSize ε Δ i : ℝ) := by
  have _ := isProbabilityMeasure_unifFinMeasure (truncSize ε Δ i)
  have hset : ({(true, k)} : Set (Bool × Fin (truncSize ε Δ i))) = {true} ×ˢ {k} := by
    ext ⟨b, s⟩; simp
  rw [Measure.real_def, hset, stepCoordMeasure_inl_eq, Measure.prod_prod,
    boolCoinMeasure_singleton_true, unifFinMeasure_apply]
  have hcard : (Finset.univ.filter (· ∈ ({k} : Set (Fin (truncSize ε Δ i))))).card = 1 := by
    have : Finset.univ.filter (· ∈ ({k} : Set (Fin (truncSize ε Δ i)))) = {k} := by ext x; simp
    rw [this, Finset.card_singleton]
  rw [hcard]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pAct_nonneg ε Δ), div_eq_mul_inv]

/-- Probability that vertex trial `.inl u` is unactivated (`x.1 = false`). -/
theorem stepCoordMeasure_inl_real_fst_false [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (u : V(G)) :
    (stepCoordMeasure ε Δ i S o τ (.inl u)).real {x | x.1 = false} = 1 - pAct ε Δ := by
  have _ := isProbabilityMeasure_unifFinMeasure (truncSize ε Δ i)
  have hset : ({x : Bool × Fin (truncSize ε Δ i) | x.1 = false}) = {false} ×ˢ Set.univ := by
    ext ⟨b, s⟩; simp
  rw [Measure.real_def, hset, stepCoordMeasure_inl_eq, Measure.prod_prod,
    boolCoinMeasure_singleton_false, measure_univ, mul_one,
    ENNReal.toReal_ofReal (sub_nonneg.2 (pAct_le_one ε Δ))]

/-- Probability that vertex trial `.inl u` activates and selects a slot satisfying `P`. -/
theorem stepCoordMeasure_inl_real_fst_true_and [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (u : V(G))
    (P : Fin (truncSize ε Δ i) → Prop) [DecidablePred P] :
    (stepCoordMeasure ε Δ i S o τ (.inl u)).real {x | x.1 = true ∧ P x.2} =
      pAct ε Δ * ((Finset.univ.filter P).card : ℝ) / (truncSize ε Δ i : ℝ) := by
  have _ := isProbabilityMeasure_unifFinMeasure (truncSize ε Δ i)
  have hset : ({x : Bool × Fin (truncSize ε Δ i) | x.1 = true ∧ P x.2}) =
      {true} ×ˢ {k | P k} := by ext ⟨b, s⟩; simp
  rw [Measure.real_def, hset, stepCoordMeasure_inl_eq, Measure.prod_prod,
    boolCoinMeasure_singleton_true, unifFinMeasure_apply]
  have hf : Finset.univ.filter (· ∈ {k : Fin (truncSize ε Δ i) | P k}) = Finset.univ.filter P := by
    ext k; simp
  rw [hf, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pAct_nonneg ε Δ),
    ENNReal.toReal_inv]
  simp [div_eq_mul_inv]; ring

/-- Probability that vertex trial `.inl u` does NOT both activate and satisfy `P`. -/
theorem stepCoordMeasure_inl_real_not_fst_true_and [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ) (u : V(G))
    (P : Fin (truncSize ε Δ i) → Prop) [DecidablePred P] :
    (stepCoordMeasure ε Δ i S o τ (.inl u)).real {x | ¬ (x.1 = true ∧ P x.2)} =
      1 - pAct ε Δ * ((Finset.univ.filter P).card : ℝ) / (truncSize ε Δ i : ℝ) := by
  have hcompl : ({x : Bool × Fin (truncSize ε Δ i) | ¬ (x.1 = true ∧ P x.2)}) =
      ({x : Bool × Fin (truncSize ε Δ i) | x.1 = true ∧ P x.2})ᶜ := by ext x; simp
  have hsum := @probReal_add_probReal_compl _ _
    (stepCoordMeasure ε Δ i S o τ (.inl u))
    {x : Bool × Fin (truncSize ε Δ i) | x.1 = true ∧ P x.2}
    (isProbabilityMeasure_stepCoordMeasure ε Δ i S o τ (.inl u)) .of_discrete
  rw [hcompl]
  linarith [stepCoordMeasure_inl_real_fst_true_and ε Δ i S o τ u P]

/-- Probability that equalizing coin `.inr (v, k)` lands `true`. -/
theorem stepCoordMeasure_inr_real_singleton_true [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v : V(G)) (k : Fin (truncSize ε Δ i)) :
    (stepCoordMeasure ε Δ i S o τ (.inr (v, k))).real {true} =
      eqKeepProb ε Δ i S o τ v (slotColor ε Δ i S v k) := by
  rw [Measure.real_def, stepCoordMeasure_inr_eq, boolCoinMeasure_singleton_true,
    ENNReal.toReal_ofReal (eqKeepProb_nonneg ε Δ i S o τ v _)]

/-- Probability that equalizing coin `.inr (v, k)` lands `false`. -/
theorem stepCoordMeasure_inr_real_singleton_false [Finite V(G)] (ε : ℝ) (Δ i : ℕ)
    (S : PartialListColoring V(G)) (o : G.Orientation) (τ : E(G) → ℕ × ℕ)
    (v : V(G)) (k : Fin (truncSize ε Δ i)) :
    (stepCoordMeasure ε Δ i S o τ (.inr (v, k))).real {false} =
      1 - eqKeepProb ε Δ i S o τ v (slotColor ε Δ i S v k) := by
  rw [Measure.real_def, stepCoordMeasure_inr_eq, boolCoinMeasure_singleton_false,
    ENNReal.toReal_ofReal (sub_nonneg.2 (eqKeepProb_le_one ε Δ i S o τ v _))]

end StepMeasures

end ProductSpace

end Papers.arxiv_2107_04253
