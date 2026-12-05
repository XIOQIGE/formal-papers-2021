module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.Subclasses
public import PaperLib.Computability.AlgorithmicRandomness.Supermartingale

import TauCeti.Computability.RE

/-!
# Counterexamples and Repairs for Claim 4.4 and Claim 4.7

Formalizes refutations, non-vacuity witnesses, and sharp repairs for the two claims in Section 4
of `generalizebetting3combine.tex`:

1. **Refutation and non-vacuity for Claim 4.4 (`claim4_4_literal_false`,
   `claim4_4_standing_nonvacuous`)**: `𝓜 := muchgaleApproxClass` satisfies every closure,
   uniform $\Pi^0_1$, nesting, variance, and `k`-coordinate catching hypothesis of Claim 4.4, yet
   the truncated diagonal computable rational approximation `diagTrunc t σ` keeps each
   finite prefix inside `muchgalePeriodClass (t + 2) ⊆ muchgaleApproxClass (t + 1)` while
   forming a computable `(⋃ l, 𝓜 l)`-gale converging to `optimalCESupermartingale`, which
   succeeds on every non-Martin-Löf-random sequence (repaired under a computable level bound
   in `exists_nonRandom_not_succeedsOn_stabilized`).
2. **Counterexample and sharp repair for Claim 4.7 (`claim4_7_literal_false`,
   `claim4_7_standing_nonvacuous`, `claim4_7_repaired`)**: omitting `IsScaleClosedClass` allows
   `halfOrUnitClass`, a uniformly $\Pi^0_1$ supermartingale class satisfying
   `IsSupermartingaleClass`, `IsNondecreasingClass`, `IsHomogeneousClass`, and
   `IsSubsequenceClosedClass` that wins `ClassVarianceWins ![halfOrUnitClass] a 1 1` for every
   `a > 0`, while Baby's `halfMartingale` defeats
   `ClassCatchWins (fun _ : Fin 2 ↦ halfOrUnitClass) (1 / 2) 1 n (1 / 4)` for every `n`.
   Restoring `IsScaleClosedClass` yields the full multi-coordinate reduction in
   `claim4_7_repaired`.

## Main declarations

- `Papers.arxiv_2112_14416.claim4_4_literal_false`
- `Papers.arxiv_2112_14416.claim4_4_standing_nonvacuous`
- `Papers.arxiv_2112_14416.halfOrUnitClass`
- `Papers.arxiv_2112_14416.claim4_7_literal_false`
- `Papers.arxiv_2112_14416.claim4_7_standing_nonvacuous`
- `Papers.arxiv_2112_14416.claim4_7_repaired`

## Source correspondence

Corresponds to `generalizebetting3combine.tex`:
- Claim 4.4 (`\label{singeqgen1}`, `lines 122–131` with standing context `lines 117–121`):
  `claim4_4_literal_false`, `claim4_4_standing_nonvacuous`.
- Claim 4.7 (`\label{singgenclaim0}`, `lines 168–183`): `claim4_7_literal_false`,
  `claim4_7_standing_nonvacuous`, `claim4_7_repaired`.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory
open scoped Topology

/-! ### 1. Refutation and Non-Vacuity of Claim 4.4 -/

private def diagStageSum (t : ℕ) (σ : List Bool) : ℕ → ℚ
  | 0 => 0
  | e + 1 => diagStageSum t σ e + (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ

private lemma diagStageSum_eq_sum (t : ℕ) (σ : List Bool) (k : ℕ) :
    diagStageSum t σ k =
      ∑ e ∈ Finset.range k, (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ := by
  induction k with
  | zero => simp [diagStageSum]
  | succ k ih => rw [diagStageSum, ih, Finset.sum_range_succ]

private def diagTrunc (t : ℕ) (σ : List Bool) : ℚ :=
  if σ.length ≤ t then diagStageSum t σ (t + 1) else 0

private lemma computable₂_diagTrunc : Computable₂ diagTrunc := by
  have hpow : Computable fun e : ℕ ↦ (2 : ℚ)⁻¹ ^ (e + 1) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) (Primrec.succ.to_comp.comp Computable.id)
  have hstep : Computable₂ fun (p : ℕ × List Bool) (eq : ℕ × ℚ) ↦
      eq.2 + (2 : ℚ)⁻¹ ^ (eq.1 + 1) * superEnvelope (trimmedBetList eq.1 p.1) p.2 :=
    Computable₂.mk <| (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (computable_rat_mul.comp (hpow.comp (Computable.fst.comp Computable.snd))
        (computable_superEnvelope_trimmedBetList.comp
          (((Computable.fst.comp Computable.snd).pair
            (Computable.fst.comp Computable.fst)).pair
            (Computable.snd.comp Computable.fst))))).of_eq fun _ ↦ rfl
  have hrec := Computable.nat_rec (α := ℕ × List Bool)
    (Primrec.succ.to_comp.comp Computable.fst) (Computable.const (0 : ℚ)) hstep
  have hsum : Computable fun p : ℕ × List Bool ↦ diagStageSum p.1 p.2 (p.1 + 1) := by
    refine hrec.of_eq fun ⟨t, σ⟩ ↦ ?_
    suffices ∀ k : ℕ, Nat.rec (0 : ℚ)
        (fun e acc ↦ acc + (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ) k =
      diagStageSum t σ k from this (t + 1)
    intro k
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [diagStageSum]; rw [ih]
  have hcond : Computable fun p : ℕ × List Bool ↦ decide (p.2.length ≤ p.1) :=
    (Primrec.nat_le.decide.to_comp.comp
      (Primrec.list_length.to_comp.comp Computable.snd) Computable.fst).of_eq fun _ ↦ rfl
  refine Computable₂.mk <| (Computable.cond hcond hsum (Computable.const (0 : ℚ))).of_eq
    fun ⟨t, σ⟩ ↦ ?_
  by_cases h : σ.length ≤ t <;> simp [diagTrunc, h]

private lemma diagTrunc_nonneg (t : ℕ) (σ : List Bool) : 0 ≤ diagTrunc t σ := by
  dsimp only [diagTrunc]
  split_ifs
  · rw [diagStageSum_eq_sum]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (by positivity) (superEnvelope_nonneg _ σ)
  · exact le_rfl

private lemma diagTrunc_mono (σ : List Bool) : Monotone fun t ↦ diagTrunc t σ := by
  intro t₁ t₂ hle
  by_cases h₁ : σ.length ≤ t₁
  · have h₂ : σ.length ≤ t₂ := h₁.trans hle
    simp only [diagTrunc, h₁, h₂, ↓reduceIte, diagStageSum_eq_sum]
    exact (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
      (monotone_superEnvelope_trimmedBetList e σ hle) (by positivity)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hle))
        fun e _ _ ↦ mul_nonneg (by positivity) (superEnvelope_nonneg _ σ))
  · simp only [diagTrunc, h₁, ↓reduceIte]
    exact diagTrunc_nonneg t₂ σ

private lemma sum_two_inv_pow_succ_rat (k : ℕ) :
    ∑ e ∈ Finset.range k, (2 : ℚ)⁻¹ ^ (e + 1) = 1 - (2 : ℚ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma diagTrunc_nil_le_one (t : ℕ) : diagTrunc t [] ≤ 1 := by
  simp only [diagTrunc, List.length_nil, Nat.zero_le, ↓reduceIte, diagStageSum_eq_sum]
  calc ∑ e ∈ Finset.range (t + 1), (2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) []
      ≤ ∑ e ∈ Finset.range (t + 1), (2 : ℚ)⁻¹ ^ (e + 1) :=
        Finset.sum_le_sum fun e _ ↦
          mul_le_of_le_one_right (by positivity) (superEnvelope_trimmedBetList_nil_le_one e t)
    _ = 1 - (2 : ℚ)⁻¹ ^ (t + 1) := sum_two_inv_pow_succ_rat (t + 1)
    _ ≤ 1 := sub_le_self _ (by positivity)

private lemma isSupermartingale_diagStageSum (t k : ℕ) :
    IsSupermartingale (fun σ ↦ (diagStageSum t σ k : ℝ)) := by
  induction k with
  | zero =>
    simp [diagStageSum]
  | succ k ih =>
    have heq : (fun σ ↦ (diagStageSum t σ (k + 1) : ℝ)) =
        fun σ ↦ (diagStageSum t σ k : ℝ) +
          (2 : ℝ)⁻¹ ^ (k + 1) * (superEnvelope (trimmedBetList k t) σ : ℝ) := by
      ext σ
      simp [diagStageSum]
    rw [heq]
    exact ih.add ((isSupermartingale_superEnvelope (trimmedBetList k t)).smul_of_nonneg
      (by positivity))

private lemma isSupermartingale_diagTrunc (t : ℕ) :
    IsSupermartingale (fun σ ↦ (diagTrunc t σ : ℝ)) := by
  have heq : (fun σ ↦ (diagTrunc t σ : ℝ)) =
      truncTree t (fun σ ↦ (diagStageSum t σ (t + 1) : ℝ)) := by
    ext σ
    by_cases h : σ.length ≤ t <;> simp [diagTrunc, truncTree_def, h]
  rw [heq]
  exact isSupermartingale_truncTree (isSupermartingale_diagStageSum t (t + 1))

private lemma isLIBetting_diagTrunc {s t : ℕ} (hst : s ≤ t) :
    IsLIBetting (t + 2) (t + 1) (fun σ ↦ (diagTrunc s σ : ℝ)) := by
  rw [isLIBetting_iff]
  intro σ hmod
  have hmod_eq : σ.length % (t + 2) = t + 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : t + 1 < t + 2)] using hmod
  have hlen : t + 1 ≤ σ.length := (Nat.mod_le σ.length (t + 2)).trans' hmod_eq.symm.le
  have h0f : diagTrunc s (σ ++ [false]) = 0 := by
    dsimp only [diagTrunc]
    split_ifs with h
    · exfalso; simp at h; omega
    · rfl
  have h0t : diagTrunc s (σ ++ [true]) = 0 := by
    dsimp only [diagTrunc]
    split_ifs with h
    · exfalso; simp at h; omega
    · rfl
  rw [h0f, h0t, Rat.cast_zero, max_self]
  exact_mod_cast diagTrunc_nonneg s σ

private lemma list_ofFn_diagTrunc_mem (t : ℕ) :
    List.ofFn (fun i : Fin (t + 1) ↦ fun σ ↦ (diagTrunc i.1 σ : ℝ)) ∈
      ⋃ l : ℕ, muchgaleApproxClass l := by
  refine Set.mem_iUnion.mpr ⟨t + 1, mem_muchgaleApproxClass_iff.mpr
    ⟨t + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, mem_muchgalePeriodClass_iff.mpr
      ⟨by simp, fun M hM ↦ ?_, isNondecreasingList_ofFn_rat diagTrunc_mono t, t + 1, by omega,
        fun M hM ↦ ?_⟩⟩⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact isSupermartingale_diagTrunc i.1
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
    exact isLIBetting_diagTrunc (Nat.le_of_lt_succ i.2)

private lemma tendsto_diagTrunc (σ : List Bool) :
    Filter.Tendsto (fun t ↦ (diagTrunc t σ : ℝ)) Filter.atTop
      (nhds (optimalCESupermartingale σ)) := by
  have hsum_range : ∀ k : ℕ, Filter.Tendsto (fun t : ℕ ↦ ∑ e ∈ Finset.range k,
      (((2 : ℚ)⁻¹ ^ (e + 1) * superEnvelope (trimmedBetList e t) σ : ℚ) : ℝ)) Filter.atTop
      (nhds (∑ e ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (e + 1) * enumCESupermartingale e σ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (((tendsto_superEnvelope_trimmedBetList k σ).const_mul
        ((2 : ℝ)⁻¹ ^ (k + 1))).congr fun t ↦ by push_cast; rfl)
  have hnn : ∀ (e t : ℕ), 0 ≤ (2 : ℝ)⁻¹ ^ (e + 1) * (superEnvelope (trimmedBetList e t) σ : ℝ) :=
    fun e t ↦ mul_nonneg (by positivity) (Rat.cast_nonneg.mpr (superEnvelope_nonneg _ σ))
  have hstage : Filter.Tendsto (fun t ↦ (diagStageSum t σ (t + 1) : ℝ)) Filter.atTop
      (nhds (optimalCESupermartingale σ)) := by
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · rw [optimalCESupermartingale_def] at hl
      obtain ⟨N, hN⟩ :=
        (((summable_optimalCESupermartingale σ).hasSum.tendsto_sum_nat).eventually
          (Ioi_mem_nhds hl)).exists
      filter_upwards [(hsum_range N).eventually (Ioi_mem_nhds hN),
        Filter.eventually_ge_atTop N] with t ht hNt
      rw [diagStageSum_eq_sum, Rat.cast_sum]
      refine ht.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun e _ _ ↦ ?_)
      push_cast
      exact hnn e t
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [diagStageSum_eq_sum, Rat.cast_sum]
      refine ((Finset.sum_le_sum fun e _ ↦ ?_).trans
        (optimalCESupermartingale_def σ ▸ (summable_optimalCESupermartingale σ).sum_le_tsum
          (Finset.range (t + 1)) fun e _ ↦ mul_nonneg (by positivity)
            (enumCESupermartingale_nonneg e σ))).trans_lt hu
      push_cast
      exact mul_le_mul_of_nonneg_left (le_enumCESupermartingale e t σ) (by positivity)
  refine hstage.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop σ.length] with t ht
  simp [diagTrunc, ht]

private lemma isComputableMGale_diagTrunc :
    IsComputableMGale (⋃ l : ℕ, muchgaleApproxClass l)
      (fun t σ ↦ (diagTrunc t σ : ℝ)) optimalCESupermartingale := by
  refine isComputableMGale_iff.mpr
    ⟨isMGale_iff.mpr ⟨list_ofFn_diagTrunc_mem, tendsto_diagTrunc⟩, ?_⟩
  refine isComputableMap_nat_cauchyRepReal_iff.mpr
    ⟨fun n _ ↦ diagTrunc n.unpair.1 (binaryWordEquiv n.unpair.2), ?_, fun n ℓ ↦ ?_⟩
  · refine Computable₂.mk <| (computable₂_diagTrunc.comp
      (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst))
      (computable_binaryWordEquiv.comp
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.fst)))).of_eq
      fun _ ↦ rfl
  · simp only [sub_self, abs_zero]
    positivity

/-- **Refutation of Claim 4.4**: there exist uniformly $\Pi^0_1$,
closure-complete, nested approximation classes `𝓜 l` (witnessed by `muchgaleApproxClass`) winning
every `1`-coordinate variance game and every `k`-coordinate catching game, together with a
computable `(⋃ l, 𝓜 l)`-gale `seq` of root `≤ 1` converging to a supermartingale `M`
(`optimalCESupermartingale`) that succeeds on every non-Martin-Löf-random sequence `X`. -/
theorem claim4_4_literal_false :
    ∃ (𝓜 : ℕ → Set (List (List Bool → ℝ)))
      (R : ℕ × ℕ × RatBox (ℕ × List Bool) → Prop)
      (seq : ℕ → List Bool → ℝ) (M : List Bool → ℝ),
      (REPred R ∧ ∀ (l t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
        (L ∉ 𝓜 l ↔ ∃ B : RatBox (ℕ × List Bool), R (l, t, B) ∧ evalRatBox (approxAt L) B)) ∧
      (∀ l, IsSupermartingaleClass (𝓜 l) ∧ IsNondecreasingClass (𝓜 l) ∧
        IsHomogeneousClass (𝓜 l) ∧ IsScaleClosedClass (𝓜 l) ∧
        IsSubsequenceClosedClass (𝓜 l)) ∧
      (∀ l₁ l₂ : ℕ, l₁ ≤ l₂ → 𝓜 l₁ ⊆ 𝓜 l₂) ∧
      (∀ (l k : ℕ) (c ε : ℝ), c < 1 → 0 < ε →
        ∃ n : ℕ, ClassCatchWins (fun _ : Fin k ↦ 𝓜 l) c 1 n ε) ∧
      IsComputableMGale (⋃ l : ℕ, 𝓜 l) seq M ∧
      (∀ t : ℕ, seq t [] ≤ 1) ∧
      (∀ X : ℕ → Bool, ¬ IsMartinLofRandom X → SucceedsOn M X) ∧
      ¬ (∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧
        ∀ (seq' : ℕ → List Bool → ℝ) (M' : List Bool → ℝ),
          IsComputableMGale (⋃ l : ℕ, 𝓜 l) seq' M' → ¬ SucceedsOn M' X) := by
  obtain ⟨R, hR, hR_spec⟩ := exists_rePred_muchgaleApproxClass
  refine ⟨muchgaleApproxClass, R, fun t σ ↦ (diagTrunc t σ : ℝ), optimalCESupermartingale,
    ⟨hR, hR_spec⟩,
    fun l ↦ ⟨isSupermartingaleClass_muchgaleApproxClass l,
      isNondecreasingClass_muchgaleApproxClass l,
      isHomogeneousClass_muchgaleApproxClass l,
      isScaleClosedClass_muchgaleApproxClass l,
      isSubsequenceClosedClass_muchgaleApproxClass l⟩,
    fun _ _ hle ↦ muchgaleApproxClass_mono hle,
    fun l _ c ε hc hε ↦ classCatchWins_of_fin_one
      (fun _ ↦ isSupermartingaleClass_muchgaleApproxClass l)
      (fun _ ↦ isNondecreasingClass_muchgaleApproxClass l)
      (fun _ ↦ isHomogeneousClass_muchgaleApproxClass l)
      (fun _ ↦ isScaleClosedClass_muchgaleApproxClass l)
      (fun _ ↦ isSubsequenceClosedClass_muchgaleApproxClass l)
      (fun _ _ ha ↦ muchgaleApproxClass_varianceWins_one l ha) c ε hc hε,
    isComputableMGale_diagTrunc,
    fun t ↦ ?_,
    fun _ hX ↦ succeedsOn_optimalCESupermartingale_of_not_isMartinLofRandom hX,
    fun ⟨X, hX, hno⟩ ↦ hno _ optimalCESupermartingale isComputableMGale_diagTrunc
      (succeedsOn_optimalCESupermartingale_of_not_isMartinLofRandom hX)⟩
  have h := Rat.cast_le (K := ℝ).mpr (diagTrunc_nil_le_one t)
  rw [Rat.cast_one] at h
  exact h

/-- Standing non-vacuity and non-tautology witness for Claim 4.4 on
`muchgaleApproxClass`: the standing hypotheses hold jointly, `muchgaleApproxClass 0` separates `[1]`
from `[-1]`, the computable sequence `fun _ ↦ false` is non-random and succeeded on by
`optimalCESupermartingale`, and the constant stabilized family `fun _ _ _ ↦ (1 : ℚ)` enters
`muchgaleApproxClass 0`. -/
theorem claim4_4_standing_nonvacuous :
    (∃ R : ℕ × ℕ × RatBox (ℕ × List Bool) → Prop, REPred R ∧
      ∀ (l t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
        (L ∉ muchgaleApproxClass l ↔
          ∃ B : RatBox (ℕ × List Bool), R (l, t, B) ∧ evalRatBox (approxAt L) B)) ∧
    (∀ l, IsSupermartingaleClass (muchgaleApproxClass l) ∧
      IsNondecreasingClass (muchgaleApproxClass l) ∧
      IsHomogeneousClass (muchgaleApproxClass l) ∧
      IsScaleClosedClass (muchgaleApproxClass l) ∧
      IsSubsequenceClosedClass (muchgaleApproxClass l)) ∧
    (∀ l₁ l₂ : ℕ, l₁ ≤ l₂ → muchgaleApproxClass l₁ ⊆ muchgaleApproxClass l₂) ∧
    (∀ (l : ℕ) (a : ℝ), 0 < a →
      ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![muchgaleApproxClass l] a Δ m) ∧
    (∀ (l k : ℕ) (c ε : ℝ), c < 1 → 0 < ε →
      ∃ n : ℕ, ClassCatchWins (fun _ : Fin k ↦ muchgaleApproxClass l) c 1 n ε) ∧
    ([fun _ : List Bool ↦ (1 : ℝ)] ∈ muchgaleApproxClass 0 ∧
      [fun _ : List Bool ↦ (-1 : ℝ)] ∉ muchgaleApproxClass 0) ∧
    (¬ IsMartinLofRandom (fun _ : ℕ ↦ false) ∧
      SucceedsOn optimalCESupermartingale (fun _ : ℕ ↦ false)) ∧
    (∀ t : ℕ, List.ofFn (fun _ : Fin (t + 1) ↦ fun _ : List Bool ↦ ((1 : ℚ) : ℝ)) ∈
      muchgaleApproxClass 0) := by
  have h1 := exists_mem_and_not_mem_approxClasses false
  refine ⟨exists_rePred_muchgaleApproxClass,
    fun l ↦ ⟨isSupermartingaleClass_muchgaleApproxClass l,
      isNondecreasingClass_muchgaleApproxClass l,
      isHomogeneousClass_muchgaleApproxClass l,
      isScaleClosedClass_muchgaleApproxClass l,
      isSubsequenceClosedClass_muchgaleApproxClass l⟩,
    fun _ _ hle ↦ muchgaleApproxClass_mono hle,
    fun l _ ha ↦ muchgaleApproxClass_varianceWins_one l ha,
    fun l _ c ε hc hε ↦ classCatchWins_of_fin_one
      (fun _ ↦ isSupermartingaleClass_muchgaleApproxClass l)
      (fun _ ↦ isNondecreasingClass_muchgaleApproxClass l)
      (fun _ ↦ isHomogeneousClass_muchgaleApproxClass l)
      (fun _ ↦ isScaleClosedClass_muchgaleApproxClass l)
      (fun _ ↦ isSubsequenceClosedClass_muchgaleApproxClass l)
      (fun _ _ ha ↦ muchgaleApproxClass_varianceWins_one l ha) c ε hc hε,
    ⟨h1.1.2.2.2, h1.2.2.2.2⟩,
    ⟨not_isMartinLofRandom_of_computable (Computable.const false),
      succeedsOn_optimalCESupermartingale_const_false⟩,
    fun t ↦ ?_⟩
  refine mem_muchgaleApproxClass_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
    mem_muchgalePeriodClass_iff.mpr ⟨by simp, fun M hM ↦ ?_,
      isNondecreasingList_ofFn_rat (f := fun _ _ ↦ (1 : ℚ)) (fun _ _ _ _ ↦ le_rfl) t,
      0, Nat.zero_lt_one, fun M hM ↦ ?_⟩⟩
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hM
    simpa using (isMartingale_const zero_le_one).isSupermartingale
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hM
    exact isLIBetting_iff.mpr fun _ _ ↦ by simp

/-! ### 2. Counterexample and Sharp Repair for Claim 4.7 -/

/-- Counterexample supermartingale class for Claim 4.7 without `IsScaleClosedClass`: nonempty
nondecreasing lists of supermartingales whose coordinates are either everywhere `≤ 1 / 2` or
everywhere `≥ 1`. -/
def halfOrUnitClass : Set (List (List Bool → ℝ)) :=
  {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
    ∀ M ∈ L, (∀ σ : List Bool, M σ ≤ 1 / 2) ∨ (∀ σ : List Bool, 1 ≤ M σ)}

private lemma isUniformPi01ApproxClass_halfOrUnitClass :
    IsUniformPi01ApproxClass halfOrUnitClass := by
  let S₁ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × ℕ) × List Bool × ℚ × ℚ,
      (w.1.1 ≤ w.1.2 ∧ w.1.2 ≤ p.1 ∧ w.2.2.2 < w.2.2.1) ∧
        p.2 = [((w.1.1, w.2.1), some w.2.2.1, none), ((w.1.2, w.2.1), none, some w.2.2.2)]
  let S₂ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : ℕ × List Bool × List Bool,
      w.1 ≤ p.1 ∧
        p.2 = [((w.1, w.2.1), some (1 / 2 : ℚ), none), ((w.1, w.2.2), none, some (1 : ℚ))]
  have hS₂ : REPred S₂ := by
    let W := ℕ × List Bool × List Bool
    let Z := (ℕ × RatBox (ℕ × List Bool)) × W
    have hi : Computable (fun z : Z ↦ z.2.1) :=
      Computable.fst.comp Computable.snd
    have hσ₁ : Computable (fun z : Z ↦ z.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hσ₂ : Computable (fun z : Z ↦ z.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hit : ComputablePred (fun z : Z ↦ z.2.1 ≤ z.1.1) :=
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).computablePred
    have hb₀ : Computable (fun z : Z ↦
        (((z.2.1, z.2.2.1), some (1 / 2 : ℚ), none) : RatBound (ℕ × List Bool))) :=
      (hi.pair hσ₁).pair (Computable.const (some (1 / 2 : ℚ), (none : Option ℚ)))
    have hb₁ : Computable (fun z : Z ↦
        (((z.2.1, z.2.2.2), none, some (1 : ℚ)) : RatBound (ℕ × List Bool))) :=
      (hi.pair hσ₂).pair (Computable.const ((none : Option ℚ), some (1 : ℚ)))
    have hbox : Computable (fun z : Z ↦
        [((z.2.1, z.2.2.1), some (1 / 2 : ℚ), none),
         ((z.2.1, z.2.2.2), none, some (1 : ℚ))]) :=
      Primrec.list_cons.to_comp.comp hb₀
        (Primrec.list_cons.to_comp.comp hb₁ (Computable.const []))
    exact rePred_exists
      ((ComputablePred.and hit (computablePred_eq (Computable.snd.comp Computable.fst) hbox)).to_re)
  have hcls := isUniformPi01ApproxClass_supermartingaleApproxSet.inter_compl_ratBox
    (rePred_or rePred_nondecreasingBox hS₂)
  have heq : {L ∈ supermartingaleApproxSet | ∀ t : ℕ, L.length = t + 1 →
      ∀ B : RatBox (ℕ × List Bool), S₁ (t, B) ∨ S₂ (t, B) → ¬ evalRatBox (approxAt L) B} =
      halfOrUnitClass := by
    ext L
    simp only [mem_supermartingaleApproxSet_iff]
    refine ⟨fun ⟨⟨hne, hsm⟩, hforb⟩ ↦ ?_, fun ⟨hne, hsm, hnd, hgap⟩ ↦ ⟨⟨hne, hsm⟩,
        fun t hlen B hB heval ↦ ?_⟩⟩
    · obtain ⟨t, ht⟩ : ∃ t, L.length = t + 1 :=
        Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
      have hnd : IsNondecreasingList L := by
        by_contra hnot
        obtain ⟨B, hSB, heB⟩ := (not_isNondecreasingList_iff_ratBox ht).mp hnot
        exact hforb t ht B (Or.inl hSB) heB
      refine ⟨hne, hsm, hnd, fun M hM ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
      by_contra! hboth
      obtain ⟨⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩⟩ := hboth
      have hit : i ≤ t := by omega
      refine hforb t ht _ (Or.inr ⟨(i, σ₁, σ₂), hit, rfl⟩) ?_
      simp only [evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
        Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
        approxAt_of_lt hi]
      exact ⟨fun _ h ↦ by subst h; norm_num at hσ₁ ⊢; exact hσ₁,
        fun _ h ↦ by subst h; norm_num at hσ₂ ⊢; exact hσ₂⟩
    · rcases hB with hS₁ | ⟨⟨i, σ₁, σ₂⟩, hit, hB⟩
      · exact (not_isNondecreasingList_iff_ratBox hlen).mpr ⟨B, hS₁, heval⟩ hnd
      · subst hB
        dsimp only at hit
        have hi : i < L.length := by omega
        simp only [evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
          Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
          approxAt_of_lt hi] at heval
        have h1 : (1 / 2 : ℝ) < L[i] σ₁ := by
          have h := heval.1 (1 / 2) rfl; norm_num at h ⊢; exact h
        have h2 : L[i] σ₂ < 1 := by
          have h := heval.2 1 rfl; norm_num at h ⊢; exact h
        rcases hgap L[i] (List.getElem_mem hi) with hle | hge
        · linarith [hle σ₁]
        · linarith [hge σ₂]
  rwa [← heq]

private lemma halfOrUnitClass_closures :
    IsSupermartingaleClass halfOrUnitClass ∧ IsNondecreasingClass halfOrUnitClass ∧
      IsHomogeneousClass halfOrUnitClass ∧ IsSubsequenceClosedClass halfOrUnitClass := by
  refine ⟨isSupermartingaleClass_iff.mpr fun _ hL ↦ ⟨hL.1, hL.2.1⟩,
    isNondecreasingClass_iff.mpr fun _ hL ↦ hL.2.2.1,
    isHomogeneousClass_iff.mpr fun L hL ρ ↦ ⟨mt List.map_eq_nil_iff.mp hL.1,
      fun _ hM ↦ ?_, hL.2.2.1.shift ρ, fun _ hM ↦ ?_⟩,
    isSubsequenceClosedClass_iff.mpr fun L₁ L₂ hne hsub h₂ ↦
      ⟨hne, fun M hM ↦ h₂.2.1 M (hsub.subset hM), h₂.2.2.1.sublist hsub,
        fun M hM ↦ h₂.2.2.2 M (hsub.subset hM)⟩⟩
  · obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
    exact isSupermartingale_shift (hL.2.1 M hM') ρ
  · obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
    exact (hL.2.2.2 M hM').elim (fun h ↦ Or.inl fun σ ↦ h (ρ ++ σ))
      (fun h ↦ Or.inr fun σ ↦ h (ρ ++ σ))

private lemma halfOrUnitClass_varianceWins (a : ℝ) (ha : 0 < a) :
    ClassVarianceWins ![halfOrUnitClass] a 1 1 := by
  rw [classVarianceWins_iff]
  refine CanWinFrom.step [false] ⟨rfl, by simp⟩ (by simp [wordListMeasure_def]; norm_num)
    fun M ⟨h𝓜, hcatch⟩ ↦ ?_
  have hL : histCoord [] M 0 ∈ halfOrUnitClass := by simpa using h𝓜 0
  have hM0_mem : M 0 ∈ histCoord [] M 0 := by simp [histCoord_def]
  have hsm : IsSupermartingale (M 0) := hL.2.1 (M 0) hM0_mem
  rcases hL.2.2.2 (M 0) hM0_mem with hle | hge
  · have h1 := hcatch [false] List.mem_cons_self
    rw [vecL1Norm_def, Fin.sum_univ_one, abs_of_nonneg (hsm.nonneg [false])] at h1
    linarith [hle [false]]
  · let h₁ : GameHistory 1 := [([false], M)]
    have hne₁ : h₁ ≠ [] := by simp [h₁]
    have hcost_end : wordListMeasure 1 (playedStrings h₁) < 1 := by
      simp [h₁, wordListMeasure_def]; norm_num
    change CanWinFrom _ _ _ _ h₁
    refine CanWinFrom.win ⟨hne₁, Or.inl ?_⟩ hcost_end
    have hnorm : vecL1Norm (fun j ↦ (h₁.getLast hne₁).2 j []) = M 0 [] := by
      rw [vecL1Norm_def, Fin.sum_univ_one]
      exact abs_of_nonneg (hsm.nonneg [])
    rw [hnorm]
    have hrhs : 0 ≤ (1 / a) * (1 - wordListMeasure 1 (playedStrings h₁)) :=
      mul_nonneg (div_nonneg zero_le_one ha.le) (sub_nonneg.mpr hcost_end.le)
    linarith [hge []]

private noncomputable def halfMartingale (n : ℕ) (A : List (List Bool)) : List Bool → ℝ :=
  truncTree n (martingaleOfLevel n (fun u ↦ if u ∈ A then (1 / 2 : ℝ) else 0))

private lemma martingaleOfLevel_mono {n : ℕ} {f₁ f₂ : List Bool → ℝ} (h : ∀ u, f₁ u ≤ f₂ u)
    (σ : List Bool) : martingaleOfLevel n f₁ σ ≤ martingaleOfLevel n f₂ σ := by
  simp only [martingaleOfLevel_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (h τ) (by positivity))
    (by positivity)

private lemma isSupermartingale_halfMartingale (n : ℕ) (A : List (List Bool)) :
    IsSupermartingale (halfMartingale n A) :=
  isSupermartingale_truncTree
    ((isMartingale_martingaleOfLevel n fun _ _ ↦ by split_ifs <;> norm_num).isSupermartingale)

private lemma halfMartingale_le_half (n : ℕ) (A : List (List Bool)) (σ : List Bool) :
    halfMartingale n A σ ≤ 1 / 2 := by
  by_cases hσ : σ.length ≤ n
  · rw [halfMartingale, truncTree_of_le hσ]
    calc martingaleOfLevel n (fun u ↦ if u ∈ A then (1 / 2 : ℝ) else 0) σ
        ≤ martingaleOfLevel n (fun _ ↦ (1 / 2 : ℝ)) σ :=
          martingaleOfLevel_mono (fun u ↦ by split_ifs <;> norm_num) σ
      _ ≤ 1 / 2 :=
          martingaleOfLevel_le_of_isSupermartingale
            (isMartingale_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).isSupermartingale hσ
  · rw [halfMartingale, truncTree_of_gt (not_le.mp hσ)]
    norm_num

private lemma halfMartingale_mono {n : ℕ} {A₁ A₂ : List (List Bool)} (hsub : A₁ ⊆ A₂)
    (σ : List Bool) : halfMartingale n A₁ σ ≤ halfMartingale n A₂ σ := by
  by_cases hσ : σ.length ≤ n
  · simp only [halfMartingale, truncTree_of_le hσ]
    refine martingaleOfLevel_mono (fun u ↦ ?_) σ
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact False.elim (h₂ (hsub h₁))
    · norm_num
    · exact le_rfl
  · simp only [halfMartingale, truncTree_of_gt (not_le.mp hσ), le_rfl]

private lemma halfMartingale_eq_half {n : ℕ} {A : List (List Bool)} {τ : List Bool}
    (hτ : τ ∈ A) (hlen : τ.length = n) : halfMartingale n A τ = 1 / 2 := by
  rw [halfMartingale, truncTree_of_le hlen.le, martingaleOfLevel_of_length_eq n _ hlen]
  simp [hτ]

private lemma halfMartingale_nil_le (n : ℕ) (A : List (List Bool)) :
    halfMartingale n A [] ≤ (1 / 2) * wordListMeasure n A := by
  rw [halfMartingale, truncTree_of_le (Nat.zero_le n), martingaleOfLevel_nil, strIntegral_def]
  have hite : ∀ u : List Bool,
      (if u ∈ A then (1 / 2 : ℝ) else 0) * (2 : ℝ)⁻¹ ^ u.length =
        if u ∈ A then (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ u.length else 0 := fun u ↦ by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun u _ ↦ hite u, ← Finset.sum_filter]
  have hcongr : ∀ u ∈ (stringsOfLength n).filter (· ∈ A),
      (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ u.length = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n := fun u hu ↦ by
    rw [mem_stringsOfLength.mp (Finset.mem_filter.mp hu).1]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, wordListMeasure_def]
  have hcard : ((stringsOfLength n).filter (· ∈ A)).card ≤ A.dedup.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]
    exact Finset.card_le_card fun u hu ↦
      List.mem_toFinset.mpr (List.mem_dedup.mpr (Finset.mem_filter.mp hu).2)
  have hcast : (((stringsOfLength n).filter (· ∈ A)).card : ℝ) ≤ (A.dedup.length : ℝ) := by
    exact_mod_cast hcard
  calc (((stringsOfLength n).filter (· ∈ A)).card : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n)
      ≤ (A.dedup.length : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = (1 / 2 : ℝ) * ((A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n) := by ring

private lemma halfOrUnitClass_not_catchWins (n : ℕ) :
    ¬ ClassCatchWins (fun _ : Fin 2 ↦ halfOrUnitClass) (1 / 2) 1 n (1 / 4) := by
  rw [classCatchWins_iff]
  intro hwin
  let Inv (h : GameHistory 2) : Prop :=
    (∀ p ∈ h, p.1.length = n) ∧
      (∀ p ∈ h, ∃ A : List (List Bool), A ⊆ playedStrings h ∧ p.2 = fun _ ↦ halfMartingale n A) ∧
      (∀ j : Fin 2, IsNondecreasingList (h.map fun p ↦ p.2 j))
  suffices ∀ h : GameHistory 2,
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j : Fin 2, histCoord h M j ∈ halfOrUnitClass) ∧
          ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
        (fun h ↦ ∃ hne : h ≠ [], 1 / 2 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
        (fun A ↦ wordListMeasure n A ≤ 1 / 4) h →
      Inv h → False from
    this [] hwin ⟨fun _ hm ↦ False.elim (List.not_mem_nil hm),
      fun _ hm ↦ False.elim (List.not_mem_nil hm), fun _ ↦ isNondecreasingList_nil⟩
  intro h hw
  induction hw with
  | @win h hw hc =>
    intro ⟨_, hsub, _⟩
    obtain ⟨hne, hnorm⟩ := hw
    obtain ⟨A, hA_sub, hlast_eq⟩ := hsub (h.getLast hne) (List.getLast_mem hne)
    have hnn : 0 ≤ halfMartingale n A [] := (isSupermartingale_halfMartingale n A).nonneg []
    have hnil_le : halfMartingale n A [] ≤ 1 / 8 := by
      have h1 := (halfMartingale_mono hA_sub []).trans (halfMartingale_nil_le n (playedStrings h))
      linarith
    rw [hlast_eq, vecL1Norm_def, Fin.sum_univ_two] at hnorm
    dsimp only at hnorm
    rw [abs_of_nonneg hnn] at hnorm
    linarith
  | @step h σ ha _ _ ih =>
    intro ⟨hlen, hsub, hnd⟩
    let M : Fin 2 → List Bool → ℝ := fun _ ↦ halfMartingale n (σ :: playedStrings h)
    have hnd_next : ∀ j : Fin 2, IsNondecreasingList (histCoord h M j) := fun j ↦ by
      rw [histCoord_def]
      refine (hnd j).concat fun hne_map τ ↦ ?_
      have hne : h ≠ [] := mt List.map_eq_nil_iff.mpr hne_map
      have hget : (h.map fun p ↦ p.2 j).getLast hne_map = (h.getLast hne).2 j := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_map]
        simp
      obtain ⟨A, hA_sub, hlast_eq⟩ := hsub (h.getLast hne) (List.getLast_mem hne)
      rw [hget, hlast_eq]
      exact halfMartingale_mono (fun x hx ↦ List.mem_cons_of_mem σ (hA_sub hx)) τ
    have hM_mem : ∀ j : Fin 2, histCoord h M j ∈ halfOrUnitClass := fun j ↦ by
      refine ⟨histCoord_ne_nil h M j, fun f hf ↦ ?_, hnd_next j, fun f hf ↦ ?_⟩
      · rw [histCoord_def, List.mem_append, List.mem_map, List.mem_singleton] at hf
        rcases hf with ⟨p, hp, rfl⟩ | rfl
        · obtain ⟨A, _, hp_eq⟩ := hsub p hp
          rw [hp_eq]
          exact isSupermartingale_halfMartingale n A
        · exact isSupermartingale_halfMartingale n (σ :: playedStrings h)
      · rw [histCoord_def, List.mem_append, List.mem_map, List.mem_singleton] at hf
        rcases hf with ⟨p, hp, rfl⟩ | rfl
        · obtain ⟨A, _, hp_eq⟩ := hsub p hp
          rw [hp_eq]
          exact Or.inl (halfMartingale_le_half n A)
        · exact Or.inl (halfMartingale_le_half n (σ :: playedStrings h))
    have hcatch : ∀ τ ∈ σ :: playedStrings h,
        ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ') := fun τ hτ ↦ by
      have hτ_len : τ.length = n := by
        rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact ha.1
        · obtain ⟨M', hM'⟩ := mem_playedStrings.mp hτ'
          exact hlen (τ, M') hM'
      refine ⟨τ, List.prefix_refl τ, ?_⟩
      rw [vecL1Norm_def, Fin.sum_univ_two]
      dsimp only [M]
      rw [halfMartingale_eq_half hτ hτ_len]
      norm_num
    refine ih M ⟨hM_mem, hcatch⟩ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun j ↦ ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · exact hlen p hp
      · rw [List.mem_singleton] at hp; subst hp; exact ha.1
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨A, hA_sub, hp_eq⟩ := hsub p hp
        refine ⟨A, fun x hx ↦ ?_, hp_eq⟩
        rw [playedStrings_append, List.mem_append]
        exact Or.inl (hA_sub hx)
      · rw [List.mem_singleton] at hp; subst hp
        refine ⟨σ :: playedStrings h, fun x hx ↦ ?_, rfl⟩
        rw [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
          List.mem_singleton]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr rfl
        · exact Or.inl hx
    · simpa [histCoord_def] using hnd_next j

/-- **Counterexample to Claim 4.7 without `IsScaleClosedClass`**: there
exists a uniformly $\Pi^0_1$ class `𝓜` (`halfOrUnitClass`) satisfying `IsSupermartingaleClass`,
`IsNondecreasingClass`, `IsHomogeneousClass`, and `IsSubsequenceClosedClass` such that Alice wins
the `1`-coordinate variance game `ClassVarianceWins ![𝓜] a Δ m` for every `a > 0`, yet for
`k = 2`, `c = 1 / 2`, `ε = 1 / 4`, Alice fails to win `ClassCatchWins (fun _ : Fin k ↦ 𝓜) c 1 n ε`
for every `n`. -/
theorem claim4_7_literal_false :
    ∃ 𝓜 : Set (List (List Bool → ℝ)),
      IsUniformPi01ApproxClass 𝓜 ∧
      IsSupermartingaleClass 𝓜 ∧ IsNondecreasingClass 𝓜 ∧
      IsHomogeneousClass 𝓜 ∧ IsSubsequenceClosedClass 𝓜 ∧
      (∀ a : ℝ, 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![𝓜] a Δ m) ∧
      (∃ k : ℕ, ∃ c ε : ℝ, c < 1 ∧ 0 < ε ∧
        ∀ n : ℕ, ¬ ClassCatchWins (fun _ : Fin k ↦ 𝓜) c 1 n ε) :=
  ⟨halfOrUnitClass, isUniformPi01ApproxClass_halfOrUnitClass, halfOrUnitClass_closures.1,
    halfOrUnitClass_closures.2.1, halfOrUnitClass_closures.2.2.1, halfOrUnitClass_closures.2.2.2,
    fun a ha ↦ ⟨1, 1, one_pos, halfOrUnitClass_varianceWins a ha⟩,
    ⟨2, 1 / 2, 1 / 4, by norm_num, by norm_num, halfOrUnitClass_not_catchWins⟩⟩

/-- **Standing non-vacuity and non-tautology witness for Claim 4.7**:
`halfOrUnitClass` satisfies all hypotheses of Claim 4.7 except `IsScaleClosedClass`, separates
constants `1` and `1 / 2` from `3 / 4`, and admits a valid Baby move catching `[false]`. -/
theorem claim4_7_standing_nonvacuous :
    IsUniformPi01ApproxClass halfOrUnitClass ∧
    IsSupermartingaleClass halfOrUnitClass ∧ IsNondecreasingClass halfOrUnitClass ∧
    IsHomogeneousClass halfOrUnitClass ∧ IsSubsequenceClosedClass halfOrUnitClass ∧
    (∀ a : ℝ, 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![halfOrUnitClass] a Δ m) ∧
    ([fun _ : List Bool ↦ (1 : ℝ)] ∈ halfOrUnitClass ∧
      [fun _ : List Bool ↦ (1 / 2 : ℝ)] ∈ halfOrUnitClass ∧
      [fun _ : List Bool ↦ (3 / 4 : ℝ)] ∉ halfOrUnitClass) ∧
    (∃ M : Fin 1 → List Bool → ℝ,
      histCoord ([] : GameHistory 1) M 0 ∈ halfOrUnitClass ∧
      1 ≤ vecL1Norm (fun j ↦ M j [false])) := by
  have h1_mem : [fun _ : List Bool ↦ (1 : ℝ)] ∈ halfOrUnitClass :=
    ⟨by simp, fun M hM ↦ by
        rw [List.mem_singleton.mp hM]
        exact (isMartingale_const zero_le_one).isSupermartingale,
      IsNondecreasingList.singleton _, fun M hM ↦ by
        rw [List.mem_singleton.mp hM]; exact Or.inr fun _ ↦ le_rfl⟩
  have hhalf_mem : [fun _ : List Bool ↦ (1 / 2 : ℝ)] ∈ halfOrUnitClass :=
    ⟨by simp, fun M hM ↦ by
        rw [List.mem_singleton.mp hM]
        exact (isMartingale_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).isSupermartingale,
      IsNondecreasingList.singleton _, fun M hM ↦ by
        rw [List.mem_singleton.mp hM]; exact Or.inl fun _ ↦ le_rfl⟩
  have h34_not_mem : [fun _ : List Bool ↦ (3 / 4 : ℝ)] ∉ halfOrUnitClass := by
    intro h
    rcases h.2.2.2 (fun _ ↦ 3 / 4) List.mem_cons_self with hle | hge
    · linarith [hle []]
    · linarith [hge []]
  refine ⟨isUniformPi01ApproxClass_halfOrUnitClass, halfOrUnitClass_closures.1,
    halfOrUnitClass_closures.2.1, halfOrUnitClass_closures.2.2.1, halfOrUnitClass_closures.2.2.2,
    fun a ha ↦ ⟨1, 1, one_pos, halfOrUnitClass_varianceWins a ha⟩,
    ⟨h1_mem, hhalf_mem, h34_not_mem⟩,
    ⟨fun _ _ ↦ (1 : ℝ), ?_, ?_⟩⟩
  · rw [histCoord_nil]; exact h1_mem
  · rw [vecL1Norm_def, Fin.sum_univ_one]; norm_num

/-- **Sharp Repair of Claim 4.7**: restoring `IsScaleClosedClass`
(together with `IsSupermartingaleClass`, `IsNondecreasingClass`, `IsHomogeneousClass`, and
`IsSubsequenceClosedClass`) yields both the full `k`-coordinate catching reduction
`ClassCatchWins 𝓜 c 1 n ε` and the full `k`-coordinate variance reduction
`ClassVarianceWins 𝓜 a Δ m`. -/
theorem claim4_7_repaired {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j))
    (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (hsingle : ∀ (j : Fin k) (a : ℝ), 0 < a →
      ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![𝓜 j] a Δ m) :
    (∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins 𝓜 c 1 n ε) ∧
    (∀ a : ℝ, 0 < a → ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins 𝓜 a Δ m) :=
  ⟨classCatchWins_of_fin_one hsm hnd hHom hScale hSub hsingle,
   classVarianceWins_of_fin_one hsm hnd hHom hScale hSub hsingle⟩

end Papers.arxiv_2112_14416
