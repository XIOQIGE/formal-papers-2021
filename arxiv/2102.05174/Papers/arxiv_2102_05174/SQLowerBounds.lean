module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.MachineLearning.StatisticalQuery.Parity
public import Papers.arxiv_2102_05174.Defs
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Query Lower Bounds for p-Concepts and Parities

This module formalizes Section 2.2 and Section 2.3 of arXiv:2102.05174:

* `sda_ge_of_pairwise_corr` (Lemma 2.5 / `lemma:sda`, Goel et al. Lemma 2.6): lower bound on
  `SDA_D(C, γ + γ')` from pairwise correlation bound `γ` and squared-norm bound `κ`.
* `sq_lower_bound` (repaired Theorem 2.4 / `thm:sq_lower_bound`, Goel et al. Cor. 4.6): any
  `q`-query stateless SQ learner for a nonempty p-concept class `C` with squared norms `‖c‖_D^2 ≥ β`
  up to squared loss `ε` and tolerance `τ ≥ 0` satisfying `ε + τ^2 < β` must satisfy
  `SDA_D(C, τ^2) ≤ q`.
* `sqLowerBound_literal_counterexample`: concrete disproof showing that the literal statement in
  arXiv:2102.05174 (`main.tex:170-172`, requiring only `‖c‖_D ≥ β`, `τ ≤ ε`, `ε^2 ≤ β/3`) admits a
  `0`-query constant-zero learner on scaled 6-bit parities with `SDA_D(C, τ^2) ≥ 4`.
* `kearns_parity_sq_lower_bound` (Theorem 2.6 / `thm:kearns_parity`, Kearns 1998): directly recalls
  `Cslib.MachineLearning.StatisticalQuery.LearnsStateless.two_pow_card_le_of_parityOn_mem`.
-/

public section

namespace Papers.arxiv_2102_05174

open Finset
open Cslib Cslib.MachineLearning.StatisticalQuery Cslib.Probability Cslib.BitString
open scoped RealInnerProductSpace BigOperators

/-! ### Lemma 2.5 (`lemma:sda`, Goel et al. Lemma 2.6) -/

/-- **Lemma 2.5 (`lemma:sda`, Goel et al. Lemma 2.6, integer-bound form)**:
if every distinct pair `c ≠ c'` in `C` satisfies `|⟨c, c'⟩_D| ≤ γ`, every `c ∈ C` satisfies
`‖c‖_D^2 ≤ κ`, `γ < κ`, `0 < γ'`, and `d : ℕ` satisfies `d ≤ |C|` and
`d ≤ |C| · γ' / (κ - γ)`, then `d ≤ SDA_D(C, γ + γ')`. -/
theorem sda_ge_nat_of_pairwise_corr {X : Type*} [Fintype X] {D : PMF X} {C : Finset (X → ℝ)}
    {γ κ γ' : ℝ}
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → |pconceptInner D c c'| ≤ γ)
    (hdiag : ∀ c ∈ C, pconceptNormSq D c ≤ κ)
    (hγκ : γ < κ) (hγ' : 0 < γ') {d : ℕ} (hd_le : d ≤ C.card)
    (hd : (d : ℝ) ≤ (C.card : ℝ) * γ' / (κ - γ)) :
    d ≤ sda D C (γ + γ') := by
  classical
  refine le_sda hd_le fun C' hsub hcard hne => ?_
  have hm_pos : (0 : ℝ) < C'.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hκγ_pos : 0 < κ - γ := sub_pos.mpr hγκ
  have hdiag_abs : ∀ c ∈ C', |pconceptInner D c c| ≤ κ := fun c hc => by
    rw [← pconceptNormSq_eq_inner, abs_of_nonneg (pconceptNormSq_nonneg D c)]
    exact hdiag c (hsub hc)
  have hsum : ∑ c ∈ C', ∑ c' ∈ C', |pconceptInner D c c'| ≤
      (C'.card : ℝ) * κ + (C'.card : ℝ) * ((C'.card : ℝ) - 1) * γ := by
    have hinner (c : X → ℝ) (hc : c ∈ C') :
        ∑ c' ∈ C', |pconceptInner D c c'| ≤ κ + ((C'.card : ℝ) - 1) * γ := by
      rw [← Finset.add_sum_erase _ _ hc]
      have hrest : ∑ c' ∈ C'.erase c, |pconceptInner D c c'| ≤
          ∑ _c' ∈ C'.erase c, γ :=
        Finset.sum_le_sum fun c' hc' =>
          hpair c (hsub hc) c' (hsub (Finset.mem_of_mem_erase hc'))
            (Finset.ne_of_mem_erase hc').symm
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hc,
        Nat.cast_sub (Finset.one_le_card.mpr ⟨c, hc⟩), Nat.cast_one] at hrest
      linarith [hdiag_abs c hc]
    calc ∑ c ∈ C', ∑ c' ∈ C', |pconceptInner D c c'|
        ≤ ∑ _c ∈ C', (κ + ((C'.card : ℝ) - 1) * γ) := Finset.sum_le_sum hinner
      _ = (C'.card : ℝ) * (κ + ((C'.card : ℝ) - 1) * γ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (C'.card : ℝ) * κ + (C'.card : ℝ) * ((C'.card : ℝ) - 1) * γ := by ring
  have havg : avgCorr D C' ≤ γ + (κ - γ) / (C'.card : ℝ) := by
    rw [avgCorr_eq_sum_div, div_le_iff₀ (sq_pos_of_pos hm_pos)]
    calc ∑ c ∈ C', ∑ c' ∈ C', |pconceptInner D c c'|
        ≤ (C'.card : ℝ) * κ + (C'.card : ℝ) * ((C'.card : ℝ) - 1) * γ := hsum
      _ = (γ + (κ - γ) / (C'.card : ℝ)) * (C'.card : ℝ) ^ 2 := by
          field_simp [hm_pos.ne']
          ring
  have hfrac : (κ - γ) / (C'.card : ℝ) ≤ γ' := by
    rw [div_le_iff₀ hm_pos]
    have hC_pos : (0 : ℝ) < C.card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.mono hsub))
    have hd_pos : (0 : ℝ) < d := by
      by_contra hle
      push Not at hle
      have hd0 : (d : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg d)
      rw [hd0, zero_mul] at hcard
      linarith
    have h1 : (d : ℝ) * (κ - γ) ≤ (C.card : ℝ) * γ' := (le_div_iff₀ hκγ_pos).mp hd
    have h2 : (C.card : ℝ) * γ' ≤ (d : ℝ) * (C'.card : ℝ) * γ' :=
      mul_le_mul_of_nonneg_right hcard hγ'.le
    have h3 : (d : ℝ) * (κ - γ) ≤ (d : ℝ) * (γ' * (C'.card : ℝ)) := by linarith
    exact le_of_mul_le_mul_left h3 hd_pos
  linarith

/-- **Lemma 2.5 (`lemma:sda`, Goel et al. Lemma 2.6, floor form)**:
under the hypotheses of `sda_ge_nat_of_pairwise_corr` with `γ' ≤ κ - γ`,
`⌊|C| · γ' / (κ - γ)⌋₊ ≤ SDA_D(C, γ + γ')`. -/
theorem sda_ge_of_pairwise_corr {X : Type*} [Fintype X] {D : PMF X} {C : Finset (X → ℝ)}
    {γ κ γ' : ℝ}
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → |pconceptInner D c c'| ≤ γ)
    (hdiag : ∀ c ∈ C, pconceptNormSq D c ≤ κ)
    (hγκ : γ < κ) (hγ' : 0 < γ') (hγ'_le : γ' ≤ κ - γ) :
    Nat.floor ((C.card : ℝ) * γ' / (κ - γ)) ≤ sda D C (γ + γ') := by
  have hκγ_pos : 0 < κ - γ := sub_pos.mpr hγκ
  have hratio_le : (C.card : ℝ) * γ' / (κ - γ) ≤ C.card := by
    rw [div_le_iff₀ hκγ_pos]
    exact mul_le_mul_of_nonneg_left hγ'_le (Nat.cast_nonneg _)
  have hnonneg : 0 ≤ (C.card : ℝ) * γ' / (κ - γ) := by positivity
  refine sda_ge_nat_of_pairwise_corr hpair hdiag hγκ hγ' ?_ (Nat.floor_le hnonneg)
  exact_mod_cast (Nat.floor_le hnonneg).trans hratio_le

/-! ### `L^2(D)` embedding and adversary bound -/

private noncomputable def embD {X : Type*} (D : PMF X) (f : X → ℝ) :
    EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x => Real.sqrt (D x).toReal * f x

private theorem inner_embD {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    ⟪embD D f, embD D g⟫ = pconceptInner D f g := by
  simp only [embD, pconceptInner_eq_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (f x * g x) * Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := D x))

private theorem norm_sq_embD {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) :
    ‖embD D f‖ ^ 2 = pconceptNormSq D f := by
  rw [← real_inner_self_eq_norm_sq, inner_embD, pconceptNormSq_eq_inner]

private theorem norm_embD_le_one {X : Type*} [Fintype X] (D : PMF X) {f : X → ℝ}
    (hf : pconceptNormSq D f ≤ 1) :
    ‖embD D f‖ ≤ 1 := by
  have hsq : ‖embD D f‖ ^ 2 ≤ 1 := by rw [norm_sq_embD]; exact hf
  nlinarith [norm_nonneg (embD D f)]

/-- Core Cauchy–Schwarz inequality for `avgCorr`: for any unit-or-smaller `h` in `L^2(D)`,
signs `s : (X → ℝ) → ℝ` with `|s c| ≤ 1`, and finite family `B`,
`(∑ c ∈ B, s c · ⟨h, c⟩_D)^2 ≤ |B|^2 · ρ_D(B)`. -/
private theorem sq_sum_signed_inner_le_avgCorr {X : Type*} [Fintype X] (D : PMF X)
    (B : Finset (X → ℝ)) {h : X → ℝ} (hh : pconceptNormSq D h ≤ 1)
    (s : (X → ℝ) → ℝ) (hs : ∀ c ∈ B, |s c| ≤ 1) :
    (∑ c ∈ B, s c * pconceptInner D h c) ^ 2 ≤ (B.card : ℝ) ^ 2 * avgCorr D B := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  have hB_pos : (0 : ℝ) < (B.card : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))
  rw [avgCorr_eq_sum_div, mul_div_cancel₀ _ hB_pos.ne']
  set v : EuclideanSpace ℝ X := ∑ c ∈ B, s c • embD D c
  have hinner : ∑ c ∈ B, s c * pconceptInner D h c = ⟪embD D h, v⟫ := by
    simp only [v, inner_sum, real_inner_smul_right, inner_embD]
  have hcs : ⟪embD D h, v⟫ ^ 2 ≤ ‖embD D h‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (embD D h) v
    have h2 : |⟪embD D h, v⟫| ^ 2 ≤ (‖embD D h‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs, mul_pow] using h2
  have hv_sq : ‖v‖ ^ 2 ≤ ∑ c ∈ B, ∑ c' ∈ B, |pconceptInner D c c'| := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_embD]
    refine Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun c' hc' => ?_
    calc s c * (s c' * pconceptInner D c' c)
        = s c * (s c' * pconceptInner D c c') := by rw [pconceptInner_comm]
      _ ≤ |s c * (s c' * pconceptInner D c c')| := le_abs_self _
      _ = |s c| * (|s c'| * |pconceptInner D c c'|) := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (1 * |pconceptInner D c c'|) := by
          gcongr
          · exact hs c hc
          · exact hs c' hc'
      _ = |pconceptInner D c c'| := by ring
  rw [hinner]
  calc ⟪embD D h, v⟫ ^ 2 ≤ ‖embD D h‖ ^ 2 * ‖v‖ ^ 2 := hcs
    _ ≤ 1 * ‖v‖ ^ 2 := by
        rw [norm_sq_embD]
        exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = ‖v‖ ^ 2 := one_mul _
    _ ≤ ∑ c ∈ B, ∑ c' ∈ B, |pconceptInner D c c'| := hv_sq

/-- Null answer `E_{x ∼ D}[(φ(x, false) + φ(x, true)) / 2]` corresponding to the zero p-concept. -/
private noncomputable def pconceptNullAnswer {X : Type} [Fintype X] (D : PMF X) (φ : Query X) :
    ℝ :=
  ∑ x, (D x).toReal * ((φ x false + φ x true) / 2)

/-- Label-dependent slope `(φ(x, false) - φ(x, true)) / 2` of a query `φ`. -/
private noncomputable def querySlope {X : Type} (φ : Query X) (x : X) : ℝ :=
  (φ x false - φ x true) / 2

private theorem abs_querySlope_le_one {X : Type} (φ : Query X) (x : X) :
    |querySlope φ x| ≤ 1 := by
  rw [querySlope, abs_div, abs_two, div_le_one two_pos]
  linarith [abs_sub (φ x false) (φ x true), φ.abs_le_one x false, φ.abs_le_one x true]

private theorem normSq_querySlope_le_one {X : Type} [Fintype X] (D : PMF X) (φ : Query X) :
    pconceptNormSq D (querySlope φ) ≤ 1 := by
  calc pconceptNormSq D (querySlope φ)
      = ∑ x, (D x).toReal * (querySlope φ x * querySlope φ x) := pconceptNormSq_eq_sum D _
    _ ≤ ∑ x, (D x).toReal * 1 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have h := abs_querySlope_le_one φ x
        nlinarith [sq_abs (querySlope φ x), abs_nonneg (querySlope φ x)]
    _ = 1 := by simp only [mul_one, Cslib.Probability.PMF.sum_toReal]

private theorem pconceptExpect_eq_nullAnswer_add_inner {X : Type} [Fintype X] (D : PMF X)
    (c : X → ℝ) (φ : Query X) :
    pconceptExpect D c φ = pconceptNullAnswer D φ + pconceptInner D (querySlope φ) c := by
  simp only [pconceptExpect_eq_sum, pconceptNullAnswer, pconceptInner_eq_sum, queryCondExpect_eq,
    querySlope, ← Finset.sum_add_distrib, ← mul_add]

/-! ### Theorem 2.4 (`thm:sq_lower_bound`, Goel et al. Cor. 4.6 — repaired sharp theorem) -/

/-- **Theorem 2.4 (`thm:sq_lower_bound`, repaired sharp form)**:
let `C` be a nonempty finite class of p-concepts under `D` such that `‖c‖_D^2 ≥ β` for every
`c ∈ C`. If `0 ≤ τ`, `ε + τ^2 < β`, and a stateless SQ learner `A` using at most `q` queries of
tolerance `τ` learns `C` up to squared loss `ε`, then `SDA_D(C, τ^2) ≤ q`. -/
theorem sq_lower_bound {X H : Type} [Fintype X] {D : PMF X} {C : Finset (X → ℝ)}
    (hC_ne : C.Nonempty) {eval : H → X → ℝ} {A : SQAlgorithm X H} {q : ℕ}
    (hq : A.IsQueryBounded q) {τ ε β : ℝ}
    (hτ : 0 ≤ τ) (hβ : ∀ c ∈ C, β ≤ pconceptNormSq D c) (hgap : ε + τ ^ 2 < β)
    (hA : PConceptSQLearnsStateless A eval D (C : Set (X → ℝ)) τ ε) :
    sda D C (τ ^ 2) ≤ q := by
  classical
  set d := sda D C (τ ^ 2) with hd_def
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · exact hd0 ▸ Nat.zero_le q
  set null := pconceptNullAnswer D with hnull_def
  set h₀ := eval (runSQ A null) with hh₀_def
  set L := (OracleComp.queriesWith null A).toFinset with hL_def
  set bad : Query X → Finset (X → ℝ) :=
    fun φ => C.filter fun c => τ < |pconceptInner D (querySlope φ) c|
  set good : Finset (X → ℝ) := C.filter fun c => pconceptSqLoss D h₀ c ≤ ε
  -- Step 1: every concept outside all bad sets sees valid null answers, hence lies in `good`.
  have hcover : C ⊆ L.biUnion bad ∪ good := by
    intro c hc
    rw [Finset.mem_union]
    refine or_iff_not_imp_left.mpr fun hnotbad => Finset.mem_filter.mpr ⟨hc, ?_⟩
    set ans : Query X → ℝ := fun φ => if φ ∈ L then null φ else pconceptExpect D c φ
    have hvalid : ∀ φ, |ans φ - pconceptExpect D c φ| ≤ τ := fun φ => by
      by_cases hφ : φ ∈ L
      · simp only [ans, hφ, ite_true, hnull_def, pconceptExpect_eq_nullAnswer_add_inner,
          sub_add_cancel_left, abs_neg]
        exact le_of_not_gt fun hlt =>
          hnotbad (Finset.mem_biUnion.mpr ⟨φ, hφ, Finset.mem_filter.mpr ⟨hc, hlt⟩⟩)
      · simpa only [ans, hφ, ite_false, sub_self, abs_zero] using hτ
    have hrun : runSQ A ans = runSQ A null :=
      (OracleComp.interpret_id_congr null ans A fun φ hφ => by
        simp only [ans, List.mem_toFinset.mpr hφ, ite_true, hL_def]).1
    have hloss := hA c hc ans hvalid
    rw [hrun] at hloss
    exact hloss
  -- Step 2: each query's bad set satisfies `d · |bad φ| < |C|`.
  have hbad_lt (φ : Query X) : (d : ℝ) * (bad φ).card < C.card := by
    rcases (bad φ).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hC_ne)
    · by_contra hle
      push Not at hle
      have havg_le : avgCorr D (bad φ) ≤ τ ^ 2 :=
        sda_spec D C (τ ^ 2) (bad φ) (Finset.filter_subset _ C) hle hne
      let s : (X → ℝ) → ℝ := fun c => if 0 ≤ pconceptInner D (querySlope φ) c then 1 else -1
      have hs : ∀ c ∈ bad φ, |s c| ≤ 1 := fun c _ => by
        dsimp only [s]; split_ifs <;> norm_num
      have hsum_gt : (bad φ).card * τ < ∑ c ∈ bad φ, s c * pconceptInner D (querySlope φ) c := by
        calc ((bad φ).card : ℝ) * τ
            = ∑ _c ∈ bad φ, τ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ c ∈ bad φ, |pconceptInner D (querySlope φ) c| :=
              Finset.sum_lt_sum_of_nonempty hne fun c hc => (Finset.mem_filter.mp hc).2
          _ = ∑ c ∈ bad φ, s c * pconceptInner D (querySlope φ) c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              dsimp only [s]
              split_ifs with hnn
              · rw [one_mul, abs_of_nonneg hnn]
              · push Not at hnn; rw [neg_one_mul, abs_of_neg hnn]
      have hsq_lt : ((bad φ).card : ℝ) ^ 2 * τ ^ 2 <
          (∑ c ∈ bad φ, s c * pconceptInner D (querySlope φ) c) ^ 2 := by
        rw [← mul_pow]
        exact pow_lt_pow_left₀ hsum_gt (mul_nonneg (Nat.cast_nonneg _) hτ) (by norm_num)
      have hcs := sq_sum_signed_inner_le_avgCorr D (bad φ) (normSq_querySlope_le_one D φ) s hs
      have hB_sq_pos : (0 : ℝ) < ((bad φ).card : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))
      have : ((bad φ).card : ℝ) ^ 2 * τ ^ 2 < ((bad φ).card : ℝ) ^ 2 * avgCorr D (bad φ) :=
        hsq_lt.trans_le hcs
      have hlt : τ ^ 2 < avgCorr D (bad φ) := lt_of_mul_lt_mul_left this hB_sq_pos.le
      linarith
  -- Step 3: the final hypothesis's good set satisfies `d · |good| < |C|`.
  have hgood_lt : (d : ℝ) * good.card < C.card := by
    rcases good.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hC_ne)
    · by_contra hle
      push Not at hle
      have havg_le : avgCorr D good ≤ τ ^ 2 :=
        sda_spec D C (τ ^ 2) good (Finset.filter_subset _ C) hle hne
      have hβε_pos : 0 < β - ε := by nlinarith [sq_nonneg τ]
      -- First verify `‖h₀‖_D^2 > 0`.
      have hh₀_pos : 0 < pconceptNormSq D h₀ := by
        rcases lt_or_eq_of_le (pconceptNormSq_nonneg D h₀) with hpos | hzero
        · exact hpos
        · exfalso
          obtain ⟨c₀, hc₀⟩ := hne
          have hc₀C := (Finset.mem_filter.mp hc₀).1
          have hloss := (Finset.mem_filter.mp hc₀).2
          have hinner0 : pconceptInner D h₀ c₀ = 0 := by
            have hcs := abs_real_inner_le_norm (embD D h₀) (embD D c₀)
            have hnorm0 : ‖embD D h₀‖ = 0 := by
              have : ‖embD D h₀‖ ^ 2 = 0 := by rw [norm_sq_embD, ← hzero]
              exact sq_eq_zero_iff.mp this
            rw [hnorm0, zero_mul, abs_nonpos_iff, inner_embD] at hcs
            exact hcs
          rw [pconceptSqLoss_expand, ← hzero, hinner0] at hloss
          linarith [hβ c₀ hc₀C]
      set r := Real.sqrt (pconceptNormSq D h₀)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hh₀_pos
      set u : X → ℝ := fun x => r⁻¹ * h₀ x
      have hu_norm : pconceptNormSq D u ≤ 1 := by
        have hu_eq : pconceptNormSq D u = r⁻¹ ^ 2 * pconceptNormSq D h₀ :=
          pconceptNormSq_smul D r⁻¹ h₀
        rw [hu_eq, inv_pow, Real.sq_sqrt hh₀_pos.le, inv_mul_cancel₀ hh₀_pos.ne']
      have hinner_ge (c : X → ℝ) (hc : c ∈ good) :
          Real.sqrt (β - ε) ≤ pconceptInner D u c := by
        have hcC := (Finset.mem_filter.mp hc).1
        have hloss := (Finset.mem_filter.mp hc).2
        rw [pconceptSqLoss_expand] at hloss
        have h2 : 2 * pconceptInner D h₀ c ≥ (β - ε) + pconceptNormSq D h₀ := by
          linarith [hβ c hcC]
        have hamgm : 2 * (Real.sqrt (β - ε) * r) ≤ (β - ε) + pconceptNormSq D h₀ := by
          have hsq : 0 ≤ (Real.sqrt (β - ε) - r) ^ 2 := sq_nonneg _
          have hr2 : r ^ 2 = pconceptNormSq D h₀ := Real.sq_sqrt hh₀_pos.le
          have hb2 : Real.sqrt (β - ε) ^ 2 = β - ε := Real.sq_sqrt hβε_pos.le
          nlinarith
        have hinner_u : pconceptInner D u c = r⁻¹ * pconceptInner D h₀ c :=
          pconceptInner_smul_left D r⁻¹ h₀ c
        rw [hinner_u, ← div_eq_inv_mul, le_div_iff₀ hr_pos]
        linarith
      have hsum_ge : (good.card : ℝ) * Real.sqrt (β - ε) ≤
          ∑ c ∈ good, (1 : ℝ) * pconceptInner D u c := by
        calc (good.card : ℝ) * Real.sqrt (β - ε)
            = ∑ _c ∈ good, Real.sqrt (β - ε) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ c ∈ good, (1 : ℝ) * pconceptInner D u c :=
              Finset.sum_le_sum fun c hc => by rw [one_mul]; exact hinner_ge c hc
      have hsq_ge : ((good.card : ℝ) ^ 2) * (β - ε) ≤
          (∑ c ∈ good, (1 : ℝ) * pconceptInner D u c) ^ 2 := by
        have h1 : ((good.card : ℝ) * Real.sqrt (β - ε)) ^ 2 ≤
            (∑ c ∈ good, (1 : ℝ) * pconceptInner D u c) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hsum_ge 2
        rwa [mul_pow, Real.sq_sqrt hβε_pos.le] at h1
      have hcs := sq_sum_signed_inner_le_avgCorr D good hu_norm (fun _ => 1)
        (fun _ _ => by norm_num)
      have hG_sq_pos : (0 : ℝ) < (good.card : ℝ) ^ 2 :=
        sq_pos_of_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne))
      have hle_avg : β - ε ≤ avgCorr D good :=
        le_of_mul_le_mul_left (hsq_ge.trans hcs) hG_sq_pos
      linarith
  -- Step 4: combine counts to obtain `d < q + 1`, hence `d ≤ q`.
  have hL_le : L.card ≤ q :=
    (List.toFinset_card_le _).trans (hq.length_queriesWith_le null)
  have hcard_bound : (C.card : ℝ) ≤ (∑ φ ∈ L, ((bad φ).card : ℝ)) + good.card := by
    have hnat : C.card ≤ (∑ φ ∈ L, (bad φ).card) + good.card :=
      calc C.card ≤ (L.biUnion bad ∪ good).card := Finset.card_le_card hcover
        _ ≤ (L.biUnion bad).card + good.card := Finset.card_union_le _ _
        _ ≤ (∑ φ ∈ L, (bad φ).card) + good.card := Nat.add_le_add_right Finset.card_biUnion_le _
    exact_mod_cast hnat
  have hstrict : (d : ℝ) * C.card < ((L.card : ℝ) + 1) * C.card := by
    have hsum_le : ∑ φ ∈ L, (d : ℝ) * (bad φ).card ≤ (L.card : ℝ) * C.card := by
      calc ∑ φ ∈ L, (d : ℝ) * (bad φ).card
          ≤ ∑ _φ ∈ L, (C.card : ℝ) := Finset.sum_le_sum fun φ _ => (hbad_lt φ).le
        _ = (L.card : ℝ) * C.card := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (d : ℝ) * C.card
        ≤ (d : ℝ) * ((∑ φ ∈ L, ((bad φ).card : ℝ)) + good.card) :=
          mul_le_mul_of_nonneg_left hcard_bound (Nat.cast_nonneg d)
      _ = (∑ φ ∈ L, (d : ℝ) * (bad φ).card) + (d : ℝ) * good.card := by
          rw [mul_add, Finset.mul_sum]
      _ < (L.card : ℝ) * C.card + C.card := add_lt_add_of_le_of_lt hsum_le hgood_lt
      _ = ((L.card : ℝ) + 1) * C.card := by ring
  have hC_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hC_ne)
  have hd_lt : (d : ℝ) < (q : ℝ) + 1 := by
    have hlt1 : (d : ℝ) < (L.card : ℝ) + 1 := lt_of_mul_lt_mul_right hstrict hC_pos.le
    have hL_cast : (L.card : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hL_le
    linarith
  have hd_lt_nat : d < q + 1 := by exact_mod_cast hd_lt
  exact Nat.lt_succ_iff.mp hd_lt_nat

/-- Repaired corollary of Theorem 2.4 under the paper's `τ ≤ ε` and `ε ≤ β / 3` regime (for
`0 < β ≤ 1`), matching the intended squared-norm / squared-loss normalization. -/
theorem sq_lower_bound_of_le_div_three {X H : Type} [Fintype X] {D : PMF X} {C : Finset (X → ℝ)}
    (hC_ne : C.Nonempty) {eval : H → X → ℝ} {A : SQAlgorithm X H} {q : ℕ}
    (hq : A.IsQueryBounded q) {τ ε β : ℝ}
    (hτ : 0 ≤ τ) (hβ_pos : 0 < β) (hβ_le : β ≤ 1)
    (hβ : ∀ c ∈ C, β ≤ pconceptNormSq D c) (hτε : τ ≤ ε) (hε : ε ≤ β / 3)
    (hA : PConceptSQLearnsStateless A eval D (C : Set (X → ℝ)) τ ε) :
    sda D C (τ ^ 2) ≤ q := by
  have hε_nonneg : 0 ≤ ε := hτ.trans hτε
  have hε_le_one : ε ≤ 1 := by linarith
  have hτ2 : τ ^ 2 ≤ ε := by nlinarith
  exact sq_lower_bound hC_ne hq hτ hβ (by linarith) hA

/-! ### Counterexample to the literal statement of Theorem 2.4 (`main.tex:170-172`) -/

/-- **Counterexample to the literal hypotheses of Theorem 2.4 (`main.tex:170-172`)**:
on `X = Fin 6 → Bool` under the uniform distribution `D`, the class `C` of `64` scaled parities
`(1/4) · χ_S` satisfies `‖c‖_D = 1/4 ≥ β` (for `β = 1/4`), `τ ≤ ε`, and `ε^2 ≤ β / 3` (for
`ε = τ = 1/16`), with `SDA_D(C, τ^2) ≥ 4`, yet the `0`-query constant-zero learner achieves
squared loss `ε` on every `c ∈ C`. -/
theorem sqLowerBound_literal_counterexample :
    let X := Fin 6 → Bool
    let D : PMF X := PMF.uniformOfFintype X
    let scaledParity : Finset (Fin 6) → (X → ℝ) :=
      fun S x => (1 / 4 : ℝ) * signVal (parityOn S x)
    let C : Finset (X → ℝ) := Finset.univ.image scaledParity
    let β : ℝ := 1 / 4
    let ε : ℝ := 1 / 16
    let τ : ℝ := 1 / 16
    let A : SQAlgorithm X (X → ℝ) := pure (fun _ => (0 : ℝ))
    C.Nonempty ∧
    (∀ c ∈ C, IsPConcept c) ∧
    (∀ c ∈ C, β ≤ Real.sqrt (pconceptNormSq D c)) ∧
    τ ≤ ε ∧ ε ^ 2 ≤ β / 3 ∧
    4 ≤ sda D C (τ ^ 2) ∧
    A.IsQueryBounded 0 ∧
    PConceptSQLearns A id D (C : Set (X → ℝ)) τ ε := by
  classical
  dsimp only
  set X := Fin 6 → Bool
  set D : PMF X := PMF.uniformOfFintype X
  set scaledParity : Finset (Fin 6) → (X → ℝ) :=
    fun S x => (1 / 4 : ℝ) * signVal (parityOn S x)
  set C : Finset (X → ℝ) := Finset.univ.image scaledParity
  have hinner (S T : Finset (Fin 6)) :
      pconceptInner D (scaledParity S) (scaledParity T) =
        if S = T then (1 / 16 : ℝ) else 0 := by
    have hcorr := corr_uniformOfFintype_parityOn (ι := Fin 6) S T
    have hrel : pconceptInner D (scaledParity S) (scaledParity T) =
        (1 / 16 : ℝ) * corr D (parityOn S) (parityOn T) := by
      simp only [pconceptInner_eq_sum, corr, scaledParity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hrel, hcorr]
    split_ifs <;> norm_num
  have hinj : Function.Injective scaledParity := by
    intro S T hST
    by_contra hne
    have h1 := hinner S T
    have h2 := hinner T T
    rw [hST, ite_eq_right hne] at h1
    rw [ite_eq_left rfl] at h2
    linarith
  have hcardC : C.card = 64 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
    norm_num
  have hsda : 4 ≤ sda D C ((1 / 16 : ℝ) ^ 2) := by
    have h0 := sda_ge_nat_of_pairwise_corr (D := D) (C := C) (γ := 0) (κ := 1 / 16)
      (γ' := (1 / 16 : ℝ) ^ 2) (d := 4)
      (fun c hc c' hc' hne => by
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hc'
        have hST : S ≠ T := fun h => hne (congrArg scaledParity h)
        rw [hinner S T, ite_eq_right hST, abs_zero])
      (fun c hc => by
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
        rw [pconceptNormSq_eq_inner, hinner S S, ite_eq_left rfl])
      (by norm_num) (by norm_num)
      (by omega)
      (by rw [hcardC]; norm_num)
    simpa only [zero_add] using h0
  refine ⟨⟨scaledParity ∅, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_, ?_,
    le_rfl, by norm_num, hsda, OracleComp.IsCostBounded.pure _ 0, ?_⟩
  · intro c hc x
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
    simp only [scaledParity, abs_mul, abs_signVal, mul_one]
    norm_num
  · intro c hc
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
    rw [pconceptNormSq_eq_inner, hinner S S, ite_eq_left rfl]
    have : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    linarith
  · intro c hc h hh
    rw [OracleComp.eq_of_mem_supportWith_pure hh]
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hc
    rw [id_eq, pconceptSqLoss_zero_left, pconceptNormSq_eq_inner, hinner S S, ite_eq_left rfl]

/-! ### Theorem 2.6 (`thm:kearns_parity`, Kearns 1998) -/

/-- **Theorem 2.6 (`thm:kearns_parity`, Kearns 1998)**:
direct recall of `Cslib.MachineLearning.StatisticalQuery.LearnsStateless`
(`two_pow_card_le_of_parityOn_mem`).
Any `q`-query stateless SQ learner for parities on `Fin n → Bool` under the uniform distribution
with tolerance `τ > 0` and error `ε ∈ [0, 1/2)` satisfies `2^n ≤ q / τ^2 + 1 / (1 - 2 ε)^2`. -/
theorem kearns_parity_sq_lower_bound {n : ℕ}
    {C : Cslib.MachineLearning.PACLearning.ConceptClass (Fin n → Bool) Bool}
    {A : Algorithm (Fin n → Bool)} {τ ε : ℝ}
    (hA : LearnsStateless A (PMF.uniformOfFintype (Fin n → Bool)) C τ ε)
    {q : ℕ} (hq : A.IsQueryBounded q) (hC : ∀ S : Finset (Fin n), parityOn S ∈ C)
    (hτ : 0 < τ) (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (2 : ℝ) ^ n ≤ (q : ℝ) / τ ^ 2 + 1 / (1 - 2 * ε) ^ 2 := by
  simpa only [Fintype.card_fin] using hA.two_pow_card_le_of_parityOn_mem hq hC hτ hε0 hε

/-- Concrete constant-error (`ε = 1/3`) specialization of Theorem 2.6:
`(2^n - 9) · τ^2 ≤ q`. -/
theorem kearns_parity_sq_lower_bound_one_third {n : ℕ}
    {C : Cslib.MachineLearning.PACLearning.ConceptClass (Fin n → Bool) Bool}
    {A : Algorithm (Fin n → Bool)} {τ : ℝ}
    (hA : LearnsStateless A (PMF.uniformOfFintype (Fin n → Bool)) C τ (1 / 3))
    {q : ℕ} (hq : A.IsQueryBounded q) (hC : ∀ S : Finset (Fin n), parityOn S ∈ C)
    (hτ : 0 < τ) :
    ((2 : ℝ) ^ n - 9) * τ ^ 2 ≤ q := by
  have h := kearns_parity_sq_lower_bound hA hq hC hτ (by norm_num) (by norm_num)
  have h9 : (1 : ℝ) / (1 - 2 * (1 / 3 : ℝ)) ^ 2 = 9 := by norm_num
  rw [h9] at h
  have hsub : (2 : ℝ) ^ n - 9 ≤ (q : ℝ) / τ ^ 2 := by linarith
  exact (le_div_iff₀ (sq_pos_of_pos hτ)).mp hsub

end Papers.arxiv_2102_05174
