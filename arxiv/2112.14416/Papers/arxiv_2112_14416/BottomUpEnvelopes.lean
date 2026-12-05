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

public import PaperLib.Computability.AlgorithmicRandomness.Supermartingale
public import Papers.arxiv_2112_14416.Defs

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.RE

/-!
# Bottom-Up Option-Sided and Single-Sided Supermartingale Envelopes

This module develops generic bottom-up rational tree-supermartingale dynamic-programming
envelopes, Kleene-trimmed universal enumerations, and their option-sided and single-sided
specializations:

1. **Shared computability and word-list combinators**: `computable_ratLeDecide`,
   `computable_ratMax`, `wordsUpTo`, `genEnvelopeAux`, `computable_genEnvelopeAux_prod`.
2. **Option-sided bottom-up envelopes (`optEnvelopeAux`, `optEnvelope`)**: least `p`-sided
   supermartingale envelope above `t`, `IsOptSided.of_optExtends`, strict DAG equality
   propagation (`optEnvelope_eq_d_imp_base_eq`), subtree stability
   (`optEnvelope_eq_of_isOptSided_subtree`), and uniform computability
   (`computable_optEnvelope_param`).
3. **Kleene-trimmed universal enumeration (`trimmedListWith`, `exists_enum_trimmedListWith_eq`)
   and single-sided specialization (`sidedEnvelope`, `sidedSuperEnvelope`, `trimmedSidedList`,
   `sidedStageRat`, `enumCESided`, `exists_enumCESided_eq_of_nil_le_one`)**.

## Main declarations

- `Papers.arxiv_2112_14416.wordsUpTo`, `Papers.arxiv_2112_14416.genEnvelopeAux`,
  `Papers.arxiv_2112_14416.optEnvelopeAux`, `Papers.arxiv_2112_14416.optEnvelope`,
  `Papers.arxiv_2112_14416.optEnvelope_le_of_isOptSided`,
  `Papers.arxiv_2112_14416.optEnvelope_eq_d_imp_base_eq`,
  `Papers.arxiv_2112_14416.optEnvelope_eq_of_isOptSided_subtree`,
  `Papers.arxiv_2112_14416.computable_optEnvelope_param`.
- `Papers.arxiv_2112_14416.trimmedListWith`, `Papers.arxiv_2112_14416.sidedEnvelope`,
  `Papers.arxiv_2112_14416.sidedSuperEnvelope`, `Papers.arxiv_2112_14416.trimmedSidedList`,
  `Papers.arxiv_2112_14416.sidedStageRat`, `Papers.arxiv_2112_14416.enumCESided`,
  `Papers.arxiv_2112_14416.exists_enumCESided_eq_of_nil_le_one`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `sidedcombine-main2.tex`: Definition `\label{VPTxEMxdFT}` (footnote lines 334–343, `p[t]`-sided
  monotone rational supermartingale approximations).
- `partialsided5.tex`: Section 3 (`\label{singsecpartial}`, lines 21–26, `OptExtends` and
  `p`-sidedness).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 0. Shared computability and word-list combinators -/

/-- Boolean decision `(p.1 ≤ p.2)` on `ℚ × ℚ` is computable. -/
lemma computable_ratLeDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact hfle.of_eq fun p ↦ Bool.eq_iff_iff.mpr
    ((Eq.to_iff (congr_fun heq p)).symm.trans decide_eq_true_iff.symm)

/-- Binary maximum `(max : ℚ → ℚ → ℚ)` is computable. -/
lemma computable_ratMax : Computable₂ (max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computable_ratLeDecide Computable.snd Computable.fst).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only; rw [max_def]; by_cases h : a ≤ b <;> simp [h]

private lemma map_range_eq_natRec {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.range n).map f = Nat.rec [] (fun i acc ↦ acc ++ [f i]) n := by
  induction n with | zero => rfl | succ n ih => simp [List.range_succ, ih]

private lemma computable_map_listRange {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {g : α → ℕ → β} (hn : Computable n) (hg : Computable₂ g) :
    Computable (fun a ↦ (List.range (n a)).map (g a)) :=
  (Computable.nat_rec hn (Computable.const []) (Computable.list_concat.comp
    (Computable.snd.comp Computable.snd)
    (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a ↦ (map_range_eq_natRec (g a) (n a)).symm

private lemma symm_binaryWordEquiv_succ_lt (w : List Bool) :
    binaryWordEquiv.symm w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp
  | cons b _ _ => cases b <;> simp [Nat.pow_succ'] <;> omega

/-- All binary words of length at most `n`. -/
def wordsUpTo (n : ℕ) : List (List Bool) :=
  (List.range (n + 1)).flatMap allBinaryWords

/-- Definitional unfolding of `wordsUpTo`. -/
lemma wordsUpTo_def (n : ℕ) : wordsUpTo n = (List.range (n + 1)).flatMap allBinaryWords := by
  rfl

@[simp, grind =]
lemma mem_wordsUpTo_iff {n : ℕ} {σ : List Bool} : σ ∈ wordsUpTo n ↔ σ.length ≤ n := by
  simp only [wordsUpTo_def, List.mem_flatMap, List.mem_range, mem_allBinaryWords_iff]
  exact ⟨fun ⟨k, hk, hlen⟩ ↦ by omega, fun h ↦ ⟨σ.length, by omega, rfl⟩⟩

/-- `wordsUpTo` is primitive recursive. -/
theorem primrec_wordsUpTo : Primrec wordsUpTo := by
  have h : Primrec (fun n ↦ (List.range (n + 1)).map allBinaryWords) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ)
      (primrec_allBinaryWords.comp Primrec.snd).to₂
  exact (Primrec.list_flatten.comp h).of_eq fun n ↦ by simp [wordsUpTo_def, List.flatMap]

/-- Every list of booleans is either empty or of the form `ρ ++ [c]`. -/
lemma list_eq_nil_or_append_singleton (σ : List Bool) :
    σ = [] ∨ ∃ ρ c, σ = ρ ++ [c] := by
  cases h : σ.reverse with
  | nil => left; exact List.reverse_eq_nil_iff.mp h
  | cons c revρ =>
    right; refine ⟨revρ.reverse, c, ?_⟩
    simpa [List.reverse_cons] using congrArg List.reverse h

/-! ### 1. Generic bottom-up operator and option-sided envelopes -/

/-- Generic `r`-step bottom-up rational dynamic-programming operator parameterized by `step`. -/
def genEnvelopeAux (step : List Bool → ℚ → ℚ → ℚ → ℚ) (t : List Bool → ℚ) :
    ℕ → List Bool → ℚ
  | 0, σ => max (t σ) 0
  | r + 1, σ => step σ (t σ)
      (genEnvelopeAux step t r (σ ++ [false]))
      (genEnvelopeAux step t r (σ ++ [true]))

/-- Base case of `genEnvelopeAux` at depth `0`. -/
@[simp, grind =]
lemma genEnvelopeAux_zero (step : List Bool → ℚ → ℚ → ℚ → ℚ) (t : List Bool → ℚ)
    (σ : List Bool) : genEnvelopeAux step t 0 σ = max (t σ) 0 := by rfl

/-- Recursive step of `genEnvelopeAux` at depth `r + 1`. -/
@[simp, grind =]
lemma genEnvelopeAux_succ (step : List Bool → ℚ → ℚ → ℚ → ℚ) (t : List Bool → ℚ)
    (r : ℕ) (σ : List Bool) :
    genEnvelopeAux step t (r + 1) σ =
      step σ (t σ) (genEnvelopeAux step t r (σ ++ [false]))
        (genEnvelopeAux step t r (σ ++ [true])) := by rfl

private def genTable (step : List Bool → ℚ → ℚ → ℚ → ℚ) (t : List Bool → ℚ) (B : ℕ) :
    ℕ → List ℚ
  | 0 => (List.range B).map fun i ↦ max (t (binaryWordEquiv i)) 0
  | r + 1 =>
    let prev := genTable step t B r
    (List.range B).map fun i ↦
      let τ := binaryWordEquiv i
      step τ (t τ)
        (prev.getD (binaryWordEquiv.symm (τ ++ [false])) 0)
        (prev.getD (binaryWordEquiv.symm (τ ++ [true])) 0)

private lemma getD_genTable (step : List Bool → ℚ → ℚ → ℚ → ℚ) (t : List Bool → ℚ) (B : ℕ) :
    ∀ (r : ℕ) {τ : List Bool}, 2 ^ (τ.length + r + 1) ≤ B →
      (genTable step t B r).getD (binaryWordEquiv.symm τ) 0 = genEnvelopeAux step t r τ
  | 0, τ, hB => by
    have hi := lt_of_lt_of_le
      (Nat.lt_of_succ_lt (by simpa using symm_binaryWordEquiv_succ_lt τ)) hB
    simp [genTable, genEnvelopeAux_zero, List.getD_eq_getElem?_getD, hi]
  | r + 1, τ, hB => by
    have hi := lt_of_lt_of_le (Nat.lt_of_succ_lt (symm_binaryWordEquiv_succ_lt τ))
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans hB)
    have hb (b : Bool) : 2 ^ ((τ ++ [b]).length + r + 1) ≤ B := by
      have heq : (τ ++ [b]).length + r + 1 = τ.length + (r + 1) + 1 := by
        rw [List.length_append, List.length_singleton]; omega
      exact heq ▸ hB
    dsimp only [genTable]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, binaryWordEquiv.apply_symm_apply,
      getD_genTable step t B r (hb false), getD_genTable step t B r (hb true),
      genEnvelopeAux_succ]

/-- Uniform computability of `genEnvelopeAux` in `(a, r, σ)` when `step` and `t` are computable.
-/
lemma computable_genEnvelopeAux_prod {α : Type*} [Primcodable α]
    {step : α → List Bool → ℚ → ℚ → ℚ → ℚ}
    (hstep : Computable fun q : α × List Bool × ℚ × ℚ × ℚ ↦
      step q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    {t : α → List Bool → ℚ} (ht : Computable₂ t) :
    Computable (fun p : (α × ℕ) × List Bool ↦
      genEnvelopeAux (step p.1.1) (t p.1.1) p.1.2 p.2) := by
  have hinit : Computable (fun p : (α × ℕ) × ℕ ↦
      (List.range p.1.2).map fun i ↦ max (t p.1.1 (binaryWordEquiv i)) 0) :=
    computable_map_listRange (Computable.snd.comp Computable.fst) (Computable₂.mk <|
      (computable_ratMax.comp (ht.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (computable_binaryWordEquiv.comp Computable.snd))
        (Computable.const (0 : ℚ))).of_eq fun _ ↦ rfl)
  let Q := ((α × ℕ) × ℕ) × (ℕ × List ℚ)
  have hprev : Computable (fun r : Q × ℕ ↦ r.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hτ : Computable (fun r : Q × ℕ ↦ binaryWordEquiv r.2) :=
    computable_binaryWordEquiv.comp Computable.snd
  have hget (b : Bool) : Computable (fun r : Q × ℕ ↦
      r.1.2.2.getD (binaryWordEquiv.symm (binaryWordEquiv r.2 ++ [b])) 0) :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp hprev
      (computable_binaryWordEquiv_symm.comp (Computable.list_concat.comp hτ (Computable.const b)))
  have ha : Computable (fun r : Q × ℕ ↦ r.1.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have htτ : Computable (fun r : Q × ℕ ↦ t r.1.1.1.1 (binaryWordEquiv r.2)) :=
    (ht.comp ha hτ).of_eq fun _ ↦ rfl
  have hstepVal : Computable₂ (fun (q : Q) (i : ℕ) ↦
      let τ := binaryWordEquiv i
      step q.1.1.1 τ (t q.1.1.1 τ)
        (q.2.2.getD (binaryWordEquiv.symm (τ ++ [false])) 0)
        (q.2.2.getD (binaryWordEquiv.symm (τ ++ [true])) 0)) :=
    Computable₂.mk <| (hstep.comp (ha.pair (hτ.pair (htτ.pair
      ((hget false).pair (hget true)))))).of_eq fun _ ↦ rfl
  have hrecStep : Computable₂ (fun (a : (α × ℕ) × ℕ) (b : ℕ × List ℚ) ↦
      (List.range a.1.2).map fun i ↦
        let τ := binaryWordEquiv i
        step a.1.1 τ (t a.1.1 τ)
          (b.2.getD (binaryWordEquiv.symm (τ ++ [false])) 0)
          (b.2.getD (binaryWordEquiv.symm (τ ++ [true])) 0)) :=
    Computable₂.mk <| (computable_map_listRange
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) hstepVal).of_eq fun _ ↦ rfl
  have htab : Computable (fun p : (α × ℕ) × ℕ ↦ genTable (step p.1.1) (t p.1.1) p.1.2 p.2) := by
    refine (Computable.nat_rec Computable.snd hinit hrecStep).of_eq fun p ↦ ?_
    induction p.2 with
    | zero => rfl
    | succ _ ih => dsimp only [genTable]; rw [ih]
  have hB : Primrec (fun p : (α × ℕ) × List Bool ↦ 2 ^ (p.2.length + p.1.2 + 1)) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
  exact ((Primrec.list_getD (0 : ℚ)).to_comp.comp
    (htab.comp (((Computable.fst.comp Computable.fst).pair hB.to_comp).pair
      (Computable.snd.comp Computable.fst)))
    (computable_binaryWordEquiv_symm.comp Computable.snd)).of_eq fun p ↦
    getD_genTable (step p.1.1) (t p.1.1) _ p.1.2 le_rfl

/-- `r`-step bottom-up rational dynamic-programming operator for partial Boolean strategy `p`. -/
def optEnvelopeAux (p : List Bool → Option Bool) (t : List Bool → ℚ) :
    ℕ → List Bool → ℚ
  | 0, σ => max (t σ) 0
  | r + 1, σ =>
    match p σ with
    | some b =>
      let c0 := optEnvelopeAux p t r (σ ++ [!b])
      let c1 := optEnvelopeAux p t r (σ ++ [b])
      max (t σ) ((c0 + max c1 c0) / 2)
    | none =>
      max (t σ)
        (max (optEnvelopeAux p t r (σ ++ [false])) (optEnvelopeAux p t r (σ ++ [true])))

/-- Base case of `optEnvelopeAux` at depth `0`. -/
@[simp, grind =]
lemma optEnvelopeAux_zero (p : List Bool → Option Bool) (t : List Bool → ℚ) (σ : List Bool) :
    optEnvelopeAux p t 0 σ = max (t σ) 0 := by rfl

/-- Recursive step of `optEnvelopeAux` at depth `r + 1`. -/
@[simp, grind =]
lemma optEnvelopeAux_succ (p : List Bool → Option Bool) (t : List Bool → ℚ)
    (r : ℕ) (σ : List Bool) :
    optEnvelopeAux p t (r + 1) σ =
      match p σ with
      | some b =>
        let c0 := optEnvelopeAux p t r (σ ++ [!b])
        let c1 := optEnvelopeAux p t r (σ ++ [b])
        max (t σ) ((c0 + max c1 c0) / 2)
      | none =>
        max (t σ)
          (max (optEnvelopeAux p t r (σ ++ [false])) (optEnvelopeAux p t r (σ ++ [true]))) := by
  rfl

/-- Every value `optEnvelopeAux p t r σ` is nonnegative. -/
theorem optEnvelopeAux_nonneg (p : List Bool → Option Bool) (t : List Bool → ℚ)
    (r : ℕ) (σ : List Bool) : 0 ≤ optEnvelopeAux p t r σ := by
  induction r generalizing σ with
  | zero => exact le_max_right (t σ) 0
  | succ r ih =>
    rw [optEnvelopeAux_succ]
    cases p σ with
    | some b =>
      exact (div_nonneg (add_nonneg (ih _) ((ih _).trans (le_max_right _ _))) zero_le_two).trans
        (le_max_right _ _)
    | none =>
      exact ((ih _).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- Every iterate `optEnvelopeAux p t r σ` dominates `t σ`. -/
theorem le_optEnvelopeAux (p : List Bool → Option Bool) (t : List Bool → ℚ)
    (r : ℕ) (σ : List Bool) : t σ ≤ optEnvelopeAux p t r σ := by
  cases r with
  | zero => exact le_max_left _ _
  | succ r => rw [optEnvelopeAux_succ]; cases p σ <;> exact le_max_left _ _

/-- `optEnvelopeAux` agrees with `t₂` whenever `t₁ = t₂` on the depth-`r` subtree below `σ`. -/
lemma optEnvelopeAux_congr_subtree (p : List Bool → Option Bool) {t₁ t₂ : List Bool → ℚ} :
    ∀ (r : ℕ) (σ : List Bool),
      (∀ ρ : List Bool, σ <+: ρ → ρ.length ≤ σ.length + r → t₁ ρ = t₂ ρ) →
      optEnvelopeAux p t₁ r σ = optEnvelopeAux p t₂ r σ
  | 0, σ, h => by
    rw [optEnvelopeAux_zero, optEnvelopeAux_zero, h σ (List.prefix_refl σ) (by omega)]
  | r + 1, σ, h => by
    have hσ := h σ (List.prefix_refl σ) (by omega)
    have hc (b : Bool) : optEnvelopeAux p t₁ r (σ ++ [b]) = optEnvelopeAux p t₂ r (σ ++ [b]) :=
      optEnvelopeAux_congr_subtree p r (σ ++ [b]) fun ρ hpre hlen ↦
        h ρ ((List.prefix_append _ _).trans hpre) (by
          simp only [List.length_append, List.length_singleton] at hlen; omega)
    rw [optEnvelopeAux_succ, optEnvelopeAux_succ, hσ]
    cases p σ with
    | some b => dsimp only; rw [hc (!b), hc b]
    | none => dsimp only; rw [hc false, hc true]

/-- A nonnegative `p`-sided supermartingale is a fixed point of `optEnvelopeAux p`. -/
lemma optEnvelopeAux_eq_of_isOptSided {p : List Bool → Option Bool} {M : List Bool → ℚ}
    (hsm : IsSupermartingale (fun σ ↦ (M σ : ℝ)))
    (hsided : IsOptSided p (fun σ ↦ (M σ : ℝ))) :
    ∀ (r : ℕ) (σ : List Bool), optEnvelopeAux p M r σ = M σ
  | 0, σ => by
    rw [optEnvelopeAux_zero]
    exact max_eq_left ((Rat.cast_nonneg (K := ℝ)).mp (hsm.nonneg σ))
  | r + 1, σ => by
    rw [optEnvelopeAux_succ]
    have ihf := optEnvelopeAux_eq_of_isOptSided hsm hsided r (σ ++ [false])
    have iht := optEnvelopeAux_eq_of_isOptSided hsm hsided r (σ ++ [true])
    have hs := isOptSided_iff.mp hsided σ
    have hstep : (M (σ ++ [false]) : ℝ) + (M (σ ++ [true]) : ℝ) ≤ 2 * (M σ : ℝ) :=
      hsm.step_le σ
    cases hp : p σ with
    | some b =>
      dsimp only; rw [hp] at hs
      have h0 : optEnvelopeAux p M r (σ ++ [!b]) = M (σ ++ [!b]) := by
        cases b <;> [exact iht; exact ihf]
      have h1 : optEnvelopeAux p M r (σ ++ [b]) = M (σ ++ [b]) := by
        cases b <;> [exact ihf; exact iht]
      rw [h0, h1]
      have hle_b : M (σ ++ [!b]) ≤ M (σ ++ [b]) := Rat.cast_le.mp hs
      rw [max_eq_left hle_b]
      have havg : ((M (σ ++ [!b]) + M (σ ++ [b])) / 2 : ℚ) ≤ M σ := by
        refine (Rat.cast_le (K := ℝ)).mp ?_
        push_cast
        cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
      exact max_eq_left havg
    | none =>
      dsimp only; rw [hp] at hs
      rw [ihf, iht]
      have heq_ft : M (σ ++ [false]) = M (σ ++ [true]) := Rat.cast_inj.mp hs
      have hle_ft : M (σ ++ [false]) ≤ M σ := by
        refine (Rat.cast_le (K := ℝ)).mp ?_; linarith
      rw [heq_ft, max_self]; exact max_eq_left (heq_ft ▸ hle_ft)

/-- Horizon-`N` bottom-up `p`-sided rational supermartingale envelope above `t`. -/
def optEnvelope (p : List Bool → Option Bool) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) : ℚ :=
  if N < σ.length then 0
  else
    match σ.reverse with
    | [] => optEnvelopeAux p t N []
    | c :: revρ =>
      let ρ := revρ.reverse
      let r := optEnvelopeAux p t (N - (ρ.length + 1))
      match p ρ with
      | some b => if c = b then max (r (ρ ++ [b])) (r (ρ ++ [!b])) else r (ρ ++ [!b])
      | none => max (r (ρ ++ [false])) (r (ρ ++ [true]))

/-- Definitional unfolding of `optEnvelope`. -/
lemma optEnvelope_def (p : List Bool → Option Bool) (t : List Bool → ℚ)
    (N : ℕ) (σ : List Bool) :
    optEnvelope p t N σ =
      if N < σ.length then 0
      else
        match σ.reverse with
        | [] => optEnvelopeAux p t N []
        | c :: revρ =>
          let ρ := revρ.reverse
          let r := optEnvelopeAux p t (N - (ρ.length + 1))
          match p ρ with
          | some b => if c = b then max (r (ρ ++ [b])) (r (ρ ++ [!b])) else r (ρ ++ [!b])
          | none => max (r (ρ ++ [false])) (r (ρ ++ [true])) := by rfl

@[simp, grind =]
theorem optEnvelope_of_lt (p : List Bool → Option Bool) (t : List Bool → ℚ) {N : ℕ}
    {σ : List Bool} (h : N < σ.length) : optEnvelope p t N σ = 0 := by
  simp [optEnvelope_def, h]

@[simp, grind =]
theorem optEnvelope_nil (p : List Bool → Option Bool) (t : List Bool → ℚ) (N : ℕ) :
    optEnvelope p t N [] = optEnvelopeAux p t N [] := by
  simp [optEnvelope_def]

theorem optEnvelope_append_singleton (p : List Bool → Option Bool) (t : List Bool → ℚ)
    {N : ℕ} {ρ : List Bool} (h : ρ.length < N) (c : Bool) :
    optEnvelope p t N (ρ ++ [c]) =
      let r := optEnvelopeAux p t (N - (ρ.length + 1))
      match p ρ with
      | some b => if c = b then max (r (ρ ++ [b])) (r (ρ ++ [!b])) else r (ρ ++ [!b])
      | none => max (r (ρ ++ [false])) (r (ρ ++ [true])) := by
  have hle : ¬ N < ρ.length + 1 := by omega
  simp [optEnvelope_def, hle]

private lemma optEnvelopeAux_le_optEnvelope (p : List Bool → Option Bool) (t : List Bool → ℚ)
    {N : ℕ} {σ : List Bool} (h : σ.length ≤ N) :
    optEnvelopeAux p t (N - σ.length) σ ≤ optEnvelope p t N σ := by
  rcases list_eq_nil_or_append_singleton σ with rfl | ⟨ρ, c, rfl⟩
  · simp [optEnvelope_nil]
  · have hρ : ρ.length < N := by rw [List.length_append, List.length_singleton] at h; omega
    rw [optEnvelope_append_singleton p t hρ c]
    have hlen : (ρ ++ [c]).length = ρ.length + 1 := by simp
    rw [hlen]
    cases p ρ with
    | some b =>
      by_cases hcb : c = b
      · subst hcb; simp
      · have hne : c = !b := by cases c <;> cases b <;> simp_all
        subst hne; simp [hcb]
    | none =>
      cases c <;> simp

/-- Every value `optEnvelope p t N σ` is nonnegative. -/
theorem optEnvelope_nonneg (p : List Bool → Option Bool) (t : List Bool → ℚ)
    (N : ℕ) (σ : List Bool) : 0 ≤ optEnvelope p t N σ := by
  by_cases h : σ.length ≤ N
  · exact (optEnvelopeAux_nonneg p t (N - σ.length) σ).trans
      (optEnvelopeAux_le_optEnvelope p t h)
  · rw [optEnvelope_of_lt p t (not_le.mp h)]

/-- Whenever `t σ ≤ 0` beyond horizon `N`, `optEnvelope p t N` dominates `t`. -/
theorem le_optEnvelope {p : List Bool → Option Bool} {t : List Bool → ℚ} {N : ℕ}
    (ht : ∀ σ : List Bool, N < σ.length → t σ ≤ 0) (σ : List Bool) :
    t σ ≤ optEnvelope p t N σ := by
  by_cases h : σ.length ≤ N
  · exact (le_optEnvelopeAux p t (N - σ.length) σ).trans
      (optEnvelopeAux_le_optEnvelope p t h)
  · rw [optEnvelope_of_lt p t (not_le.mp h)]; exact ht σ (not_le.mp h)

/-- Coercing `optEnvelope p t N` to `ℝ` yields a tree supermartingale. -/
theorem isSupermartingale_optEnvelope (p : List Bool → Option Bool) (t : List Bool → ℚ) (N : ℕ) :
    IsSupermartingale (fun σ ↦ (optEnvelope p t N σ : ℝ)) := by
  refine isSupermartingale_iff.mpr
    ⟨fun σ ↦ Rat.cast_nonneg.mpr (optEnvelope_nonneg p t N σ), fun ρ ↦ ?_⟩
  by_cases hlt : ρ.length < N
  · have hsum_le :
        (optEnvelope p t N (ρ ++ [false]) + optEnvelope p t N (ρ ++ [true])) / 2 ≤
          optEnvelopeAux p t (N - ρ.length) ρ := by
      rw [optEnvelope_append_singleton p t hlt false, optEnvelope_append_singleton p t hlt true,
        show N - ρ.length = (N - (ρ.length + 1)) + 1 by omega, optEnvelopeAux_succ]
      cases p ρ with
      | some b =>
        cases b
        · simp only [Bool.not_false, ↓reduceIte, Bool.true_eq_false]
          rw [add_comm, max_comm]
          exact le_max_right _ _
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact le_max_right _ _
      | none =>
        set m := max (optEnvelopeAux p t (N - (ρ.length + 1)) (ρ ++ [false]))
          (optEnvelopeAux p t (N - (ρ.length + 1)) (ρ ++ [true]))
        have havg : (m + m) / 2 = m := by ring
        rw [havg]
        exact le_max_right (t ρ) m
    have hfin : (optEnvelope p t N (ρ ++ [false]) + optEnvelope p t N (ρ ++ [true])) / 2 ≤
        optEnvelope p t N ρ :=
      hsum_le.trans (optEnvelopeAux_le_optEnvelope p t hlt.le)
    have hreal : ((optEnvelope p t N (ρ ++ [false]) : ℝ) +
        (optEnvelope p t N (ρ ++ [true]) : ℝ)) / 2 ≤ (optEnvelope p t N ρ : ℝ) := by
      exact_mod_cast hfin
    linarith
  · have hgt (c : Bool) : N < (ρ ++ [c]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [optEnvelope_of_lt p t (hgt false), optEnvelope_of_lt p t (hgt true)]
    have hnn : (0 : ℝ) ≤ (optEnvelope p t N ρ : ℝ) :=
      Rat.cast_nonneg.mpr (optEnvelope_nonneg p t N ρ)
    push_cast; linarith

/-- Coercing `optEnvelope p t N` to `ℝ` yields an `IsOptSided p` function. -/
theorem isOptSided_optEnvelope (p : List Bool → Option Bool) (t : List Bool → ℚ) (N : ℕ) :
    IsOptSided p (fun σ ↦ (optEnvelope p t N σ : ℝ)) := by
  rw [isOptSided_iff]
  intro ρ
  by_cases hlt : ρ.length < N
  · cases hp : p ρ with
    | some b =>
      dsimp only
      rw [optEnvelope_append_singleton p t hlt (!b), optEnvelope_append_singleton p t hlt b, hp]
      have hne : (!b) ≠ b := by cases b <;> decide
      simp only [hne, ↓reduceIte, Rat.cast_le]
      exact le_max_right _ _
    | none =>
      dsimp only
      rw [optEnvelope_append_singleton p t hlt false,
        optEnvelope_append_singleton p t hlt true, hp]
  · have hgt (c : Bool) : N < (ρ ++ [c]).length := by
      rw [List.length_append, List.length_singleton]; omega
    cases hp : p ρ with
    | some b =>
      dsimp only
      rw [optEnvelope_of_lt p t (hgt (!b)), optEnvelope_of_lt p t (hgt b)]
    | none =>
      dsimp only
      rw [optEnvelope_of_lt p t (hgt false), optEnvelope_of_lt p t (hgt true)]

/-- If `p₀` is extended by `p₁` (`OptExtends p₀ p₁`), every `p₀`-sided function is `p₁`-sided. -/
theorem IsOptSided.of_optExtends {p₀ p₁ : List Bool → Option Bool} {M : List Bool → ℝ}
    (hext : OptExtends p₀ p₁) (hM : IsOptSided p₀ M) : IsOptSided p₁ M := by
  rw [isOptSided_iff] at hM ⊢
  intro σ
  have hσ := hM σ
  cases h₀ : p₀ σ with
  | some b =>
    have h₁ : p₁ σ = some b := (optExtends_iff.mp hext) σ b h₀
    simpa [h₀, h₁] using hσ
  | none =>
    simp only [h₀] at hσ
    cases p₁ σ with
    | some b => cases b <;> simp [hσ]
    | none => exact hσ

private lemma optEnvelopeAux_le_of_isOptSided_lt {p : List Bool → Option Bool}
    {t : List Bool → ℚ} {N : ℕ} {d : List Bool → ℝ}
    (hd : IsSupermartingale d)
    (hsided : ∀ σ : List Bool, σ.length < N →
      match p σ with
      | some b => d (σ ++ [!b]) ≤ d (σ ++ [b])
      | none => d (σ ++ [false]) = d (σ ++ [true]))
    (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ) :
    ∀ (r : ℕ) (σ : List Bool), σ.length + r ≤ N → (optEnvelopeAux p t r σ : ℝ) ≤ d σ
  | 0, σ, _ => by
    rw [optEnvelopeAux_zero, Rat.cast_max, Rat.cast_zero]
    exact max_le (hdom σ) (hd.nonneg σ)
  | r + 1, σ, hlen => by
    have hσN : σ.length < N := by omega
    have hch (c : Bool) : (σ ++ [c]).length + r ≤ N := by
      rw [List.length_append, List.length_singleton]; omega
    have ihf := optEnvelopeAux_le_of_isOptSided_lt hd hsided hdom r (σ ++ [false]) (hch false)
    have iht := optEnvelopeAux_le_of_isOptSided_lt hd hsided hdom r (σ ++ [true]) (hch true)
    have hstep := hd.step_le σ
    have hs := hsided σ hσN
    rw [optEnvelopeAux_succ]
    cases hp : p σ with
    | some b =>
      dsimp only
      rw [hp] at hs
      have h0 : (optEnvelopeAux p t r (σ ++ [!b]) : ℝ) ≤ d (σ ++ [!b]) := by
        cases b <;> [simpa using iht; simpa using ihf]
      have h1 : (optEnvelopeAux p t r (σ ++ [b]) : ℝ) ≤ d (σ ++ [b]) := by
        cases b <;> [simpa using ihf; simpa using iht]
      have hmax : max (optEnvelopeAux p t r (σ ++ [b]) : ℝ)
          (optEnvelopeAux p t r (σ ++ [!b]) : ℝ) ≤ d (σ ++ [b]) :=
        max_le h1 (h0.trans hs)
      have hsum : d (σ ++ [!b]) + d (σ ++ [b]) ≤ 2 * d σ := by
        cases b <;> simpa [add_comm] using hstep
      rw [Rat.cast_max]; refine max_le (hdom σ) ?_
      push_cast; linarith
    | none =>
      dsimp only
      rw [hp] at hs
      rw [Rat.cast_max, Rat.cast_max]
      refine max_le (hdom σ) (max_le ?_ ?_)
      · exact ihf.trans (by linarith)
      · exact iht.trans (by linarith)

/-- Horizon-bounded leastness: `(optEnvelope p t N σ : ℝ) ≤ d σ` whenever `d` is a
supermartingale dominating `t` that is `p`-sided at all strings of length `< N`. -/
theorem optEnvelope_le_of_isOptSided_lt {p : List Bool → Option Bool}
    {t : List Bool → ℚ} {N : ℕ} {d : List Bool → ℝ}
    (hd : IsSupermartingale d)
    (hsided : ∀ σ : List Bool, σ.length < N →
      match p σ with
      | some b => d (σ ++ [!b]) ≤ d (σ ++ [b])
      | none => d (σ ++ [false]) = d (σ ++ [true]))
    (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ) (σ : List Bool) :
    (optEnvelope p t N σ : ℝ) ≤ d σ := by
  by_cases h : σ.length ≤ N
  · rcases list_eq_nil_or_append_singleton σ with rfl | ⟨ρ, c, rfl⟩
    · rw [optEnvelope_nil]
      exact optEnvelopeAux_le_of_isOptSided_lt hd hsided hdom N [] (by simp)
    · have hρ : ρ.length < N := by rw [List.length_append, List.length_singleton] at h; omega
      have hle (x : Bool) : (optEnvelopeAux p t (N - (ρ.length + 1)) (ρ ++ [x]) : ℝ) ≤
          d (ρ ++ [x]) :=
        optEnvelopeAux_le_of_isOptSided_lt hd hsided hdom (N - (ρ.length + 1)) (ρ ++ [x])
          (by rw [List.length_append, List.length_singleton]; omega)
      have hs := hsided ρ hρ
      rw [optEnvelope_append_singleton p t hρ c]
      cases hp : p ρ with
      | some b =>
        rw [hp] at hs; dsimp only
        by_cases hcb : c = b
        · rw [hcb]; simp only [↓reduceIte, Rat.cast_max]
          exact max_le (hle b) ((hle (!b)).trans hs)
        · have hne : c = !b := by cases c <;> cases b <;> simp_all
          simp only [hcb, ↓reduceIte]; rw [hne]; exact hle (!b)
      | none =>
        rw [hp] at hs; dsimp only; rw [Rat.cast_max]
        cases c <;>
          exact max_le ((hle false).trans (by linarith)) ((hle true).trans (by linarith))
  · rw [optEnvelope_of_lt p t (not_le.mp h), Rat.cast_zero]; exact hd.nonneg σ

/-- Pointwise leastness of `optEnvelope p t N` below any `IsOptSided p` supermartingale
dominating `t`. -/
theorem optEnvelope_le_of_isOptSided {p : List Bool → Option Bool}
    {t : List Bool → ℚ} {N : ℕ} {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (hsided : IsOptSided p d)
    (hdom : ∀ σ : List Bool, (t σ : ℝ) ≤ d σ) (σ : List Bool) :
    (optEnvelope p t N σ : ℝ) ≤ d σ :=
  optEnvelope_le_of_isOptSided_lt hd (fun σ _ ↦ isOptSided_iff.mp hsided σ) hdom σ

/-- If `M` is already a `p`-sided supermartingale vanishing beyond `N`,
`optEnvelope p M N = M`. -/
theorem optEnvelope_eq_of_isOptSided {p : List Bool → Option Bool} {M : List Bool → ℚ}
    {N : ℕ} (hsm : IsSupermartingale (fun σ ↦ (M σ : ℝ)))
    (hsided : IsOptSided p (fun σ ↦ (M σ : ℝ)))
    (hvan : ∀ σ : List Bool, N < σ.length → M σ = 0) (σ : List Bool) :
    optEnvelope p M N σ = M σ := by
  have hle : (optEnvelope p M N σ : ℝ) ≤ (M σ : ℝ) :=
    optEnvelope_le_of_isOptSided hsm hsided (fun _ ↦ le_rfl) σ
  have hge : M σ ≤ optEnvelope p M N σ :=
    le_optEnvelope (fun τ hτ ↦ (hvan τ hτ).le) σ
  exact le_antisymm (Rat.cast_le.mp hle) hge

/-- Subtree stability of `optEnvelope`: if `M` is a `p`-sided supermartingale vanishing beyond `N`
and `t` agrees with `M` at all lengths strictly above `k`, then `optEnvelope p t N σ = M σ` for
all `k < σ.length`. -/
theorem optEnvelope_eq_of_isOptSided_subtree {p : List Bool → Option Bool} {M t : List Bool → ℚ}
    {N k : ℕ} (hsm : IsSupermartingale (fun σ ↦ (M σ : ℝ)))
    (hsided : IsOptSided p (fun σ ↦ (M σ : ℝ)))
    (hvan : ∀ σ : List Bool, N < σ.length → M σ = 0)
    (ht : ∀ ρ : List Bool, k < ρ.length → t ρ = M ρ)
    {σ : List Bool} (hk : k < σ.length) : optEnvelope p t N σ = M σ := by
  by_cases hN : σ.length ≤ N
  · rcases list_eq_nil_or_append_singleton σ with rfl | ⟨ρ, c, rfl⟩
    · simp at hk
    · have hρN : ρ.length < N := by rw [List.length_append, List.length_singleton] at hN; omega
      have hρk : k ≤ ρ.length := by rw [List.length_append, List.length_singleton] at hk; omega
      have haux (b : Bool) :
          optEnvelopeAux p t (N - (ρ.length + 1)) (ρ ++ [b]) = M (ρ ++ [b]) := by
        rw [optEnvelopeAux_congr_subtree p (N - (ρ.length + 1)) (ρ ++ [b])
            fun τ hpre _ ↦ ht τ (lt_of_le_of_lt hρk (by
              have hle := hpre.length_le
              simp only [List.length_append, List.length_singleton] at hle; omega)),
          optEnvelopeAux_eq_of_isOptSided hsm hsided]
      rw [optEnvelope_append_singleton p t hρN c]
      have hs := isOptSided_iff.mp hsided ρ
      cases hp : p ρ with
      | some b =>
        dsimp only; rw [hp] at hs
        have hle_b : M (ρ ++ [!b]) ≤ M (ρ ++ [b]) := Rat.cast_le.mp hs
        rw [haux (!b), haux b]
        by_cases hcb : c = b
        · rw [hcb]; simp [hle_b]
        · have hne : c = !b := by cases c <;> cases b <;> simp_all
          simp [hne]
      | none =>
        dsimp only; rw [hp] at hs
        have heq_ft : M (ρ ++ [false]) = M (ρ ++ [true]) := Rat.cast_inj.mp hs
        rw [haux false, haux true, heq_ft, max_self]
        cases c <;> simp [heq_ft]
  · rw [optEnvelope_of_lt p t (not_le.mp hN), hvan σ (not_le.mp hN)]

private lemma optEnvelopeAux_eq_d_imp_base_eq {p : List Bool → Option Bool}
    {M : List Bool → ℚ} {d : List Bool → ℝ} {τ₀ : List Bool} {q₀ : ℚ}
    (hd : IsSupermartingale d) (hsided : IsOptSided p d)
    (hM_sm : IsSupermartingale (fun σ ↦ (M σ : ℝ)))
    (hM_sided : IsOptSided p (fun σ ↦ (M σ : ℝ)))
    (hM_le : ∀ σ : List Bool, (M σ : ℝ) ≤ d σ) (hq₀ : (q₀ : ℝ) < d τ₀) :
    ∀ (r : ℕ) (σ : List Bool),
      (optEnvelopeAux p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0)) r σ : ℝ) ≤ d σ ∧
      ((optEnvelopeAux p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0)) r σ : ℝ) = d σ →
        (M σ : ℝ) = d σ)
  | 0, σ => by
    have hMσ := hM_le σ
    have htσ : ((max (M σ) (if σ = τ₀ then q₀ else 0) : ℚ) : ℝ) ≤ d σ := by
      rw [Rat.cast_max]; split_ifs with h
      · subst h; exact max_le hMσ hq₀.le
      · simpa using max_le hMσ (hd.nonneg σ)
    refine ⟨by rw [optEnvelopeAux_zero, Rat.cast_max, Rat.cast_zero]
               exact max_le htσ (hd.nonneg σ), fun heq ↦ ?_⟩
    rw [optEnvelopeAux_zero, Rat.cast_max, Rat.cast_zero] at heq
    rcases max_eq_iff.mp heq with ⟨ht, _⟩ | ⟨hz, _⟩
    · rw [Rat.cast_max] at ht
      rcases max_eq_iff.mp ht with ⟨hMeq, _⟩ | ⟨hif, _⟩
      · exact hMeq
      · split_ifs at hif with h
        · subst h; exact absurd hif hq₀.ne
        · rw [Rat.cast_zero] at hif; exact le_antisymm hMσ (by linarith [hM_sm.nonneg σ])
    · exact le_antisymm hMσ (by linarith [hM_sm.nonneg σ])
  | r + 1, σ => by
    let t' := fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0)
    have htσ : (t' σ : ℝ) ≤ d σ := by
      dsimp only [t']; rw [Rat.cast_max]; split_ifs with h
      · subst h; exact max_le (hM_le σ) hq₀.le
      · simpa using max_le (hM_le σ) (hd.nonneg σ)
    have ht_eq : (t' σ : ℝ) = d σ → (M σ : ℝ) = d σ := fun ht ↦ by
      dsimp only [t'] at ht; rw [Rat.cast_max] at ht
      rcases max_eq_iff.mp ht with ⟨hMeq, _⟩ | ⟨hif, _⟩
      · exact hMeq
      · split_ifs at hif with h
        · subst h; exact absurd hif hq₀.ne
        · rw [Rat.cast_zero] at hif; exact le_antisymm (hM_le σ) (by linarith [hM_sm.nonneg σ])
    have ihf :=
      optEnvelopeAux_eq_d_imp_base_eq hd hsided hM_sm hM_sided hM_le hq₀ r (σ ++ [false])
    have iht :=
      optEnvelopeAux_eq_d_imp_base_eq hd hsided hM_sm hM_sided hM_le hq₀ r (σ ++ [true])
    have hstep_d := hd.step_le σ
    have hstep_M := hM_sm.step_le σ
    have hs_d := isOptSided_iff.mp hsided σ
    have hs_M := isOptSided_iff.mp hM_sided σ
    rw [optEnvelopeAux_succ]
    cases hp : p σ with
    | some b =>
      dsimp only; rw [hp] at hs_d hs_M
      have h0 : (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) ≤ d (σ ++ [!b]) := by
        cases b <;> [simpa using iht.1; simpa using ihf.1]
      have h1 : (optEnvelopeAux p t' r (σ ++ [b]) : ℝ) ≤ d (σ ++ [b]) := by
        cases b <;> [simpa using ihf.1; simpa using iht.1]
      have h0_imp : (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) = d (σ ++ [!b]) →
          (M (σ ++ [!b]) : ℝ) = d (σ ++ [!b]) := by
        cases b <;> [simpa using iht.2; simpa using ihf.2]
      have h1_imp : (optEnvelopeAux p t' r (σ ++ [b]) : ℝ) = d (σ ++ [b]) →
          (M (σ ++ [b]) : ℝ) = d (σ ++ [b]) := by
        cases b <;> [simpa using ihf.2; simpa using iht.2]
      have hsum_d : d (σ ++ [!b]) + d (σ ++ [b]) ≤ 2 * d σ := by
        cases b <;> simpa [add_comm] using hstep_d
      have hsum_M : (M (σ ++ [!b]) : ℝ) + (M (σ ++ [b]) : ℝ) ≤ 2 * (M σ : ℝ) := by
        cases b <;> simpa [add_comm] using hstep_M
      have hmax_d : max (optEnvelopeAux p t' r (σ ++ [b]) : ℝ)
          (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) ≤ d (σ ++ [b]) := max_le h1 (h0.trans hs_d)
      have havg_le :
          ((optEnvelopeAux p t' r (σ ++ [!b]) +
            max (optEnvelopeAux p t' r (σ ++ [b])) (optEnvelopeAux p t' r (σ ++ [!b]))) / 2 : ℝ) ≤
            d σ := by
        have hmax : ((max (optEnvelopeAux p t' r (σ ++ [b]))
            (optEnvelopeAux p t' r (σ ++ [!b])) : ℚ) : ℝ) ≤ d (σ ++ [b]) := by
          rw [Rat.cast_max]; exact hmax_d
        push_cast at hmax ⊢; linarith
      refine ⟨by rw [Rat.cast_max]; exact max_le htσ (by simpa using havg_le), fun heq ↦ ?_⟩
      rw [Rat.cast_max] at heq
      rcases max_eq_iff.mp heq with ⟨ht, _⟩ | ⟨havg, _⟩
      · exact ht_eq ht
      · push_cast at havg
        have hc0_le_b : (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) ≤ d (σ ++ [b]) :=
          h0.trans hs_d
        have hc0_eq : (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) = d (σ ++ [!b]) := by
          have : max (optEnvelopeAux p t' r (σ ++ [b]) : ℝ)
              (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) ≤ d (σ ++ [b]) := hmax_d
          linarith
        have hmax_eq : max (optEnvelopeAux p t' r (σ ++ [b]) : ℝ)
            (optEnvelopeAux p t' r (σ ++ [!b]) : ℝ) = d (σ ++ [b]) := by linarith
        have hM0 : (M (σ ++ [!b]) : ℝ) = d (σ ++ [!b]) := h0_imp hc0_eq
        have hM1 : (M (σ ++ [b]) : ℝ) = d (σ ++ [b]) := by
          rcases max_eq_iff.mp hmax_eq with ⟨hc1_eq, _⟩ | ⟨hc0b, _⟩
          · exact h1_imp hc1_eq
          · have hdb : d (σ ++ [!b]) = d (σ ++ [b]) := le_antisymm hs_d (by linarith)
            exact le_antisymm (hM_le (σ ++ [b])) (by linarith [hs_M, hM0, hdb])
        exact le_antisymm (hM_le σ) (by linarith)
    | none =>
      dsimp only; rw [hp] at hs_d hs_M
      have hmax_le : max (optEnvelopeAux p t' r (σ ++ [false]) : ℝ)
          (optEnvelopeAux p t' r (σ ++ [true]) : ℝ) ≤ d σ :=
        max_le (ihf.1.trans (by linarith)) (iht.1.trans (by linarith))
      refine ⟨by rw [Rat.cast_max]; exact max_le htσ (by simpa using hmax_le), fun heq ↦ ?_⟩
      rw [Rat.cast_max] at heq
      rcases max_eq_iff.mp heq with ⟨ht, _⟩ | ⟨hmax_eq, _⟩
      · exact ht_eq ht
      · push_cast at hmax_eq
        have hboth : (M (σ ++ [false]) : ℝ) = d (σ ++ [false]) ∧
            d (σ ++ [false]) = d σ := by
          rcases max_eq_iff.mp hmax_eq with ⟨hf_eq, _⟩ | ⟨ht_eq', _⟩
          · have hfd : d (σ ++ [false]) = d σ := by linarith [ihf.1]
            exact ⟨ihf.2 (by linarith), hfd⟩
          · have htd : d (σ ++ [true]) = d σ := by linarith [iht.1]
            have hMt : (M (σ ++ [true]) : ℝ) = d (σ ++ [true]) := iht.2 (by linarith)
            exact ⟨by linarith, by linarith⟩
        have hMt : (M (σ ++ [true]) : ℝ) = d (σ ++ [true]) := by linarith
        exact le_antisymm (hM_le σ) (by linarith)

/-- **Sharp DAG strict-gap propagation**: if `M ≤ d` are `p`-sided supermartingales and
`(q₀ : ℝ) < d τ₀`, then wherever `optEnvelope p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0)) N`
attains `d σ`, `M σ` already equals `d σ`. -/
theorem optEnvelope_eq_d_imp_base_eq {p : List Bool → Option Bool} {M : List Bool → ℚ}
    {d : List Bool → ℝ} {τ₀ : List Bool} {q₀ : ℚ} {N : ℕ}
    (hd : IsSupermartingale d) (hsided : IsOptSided p d)
    (hM_sm : IsSupermartingale (fun σ ↦ (M σ : ℝ)))
    (hM_sided : IsOptSided p (fun σ ↦ (M σ : ℝ)))
    (hM_le : ∀ σ : List Bool, (M σ : ℝ) ≤ d σ) (hq₀ : (q₀ : ℝ) < d τ₀) (σ : List Bool)
    (heq : (optEnvelope p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0)) N σ : ℝ) = d σ) :
    (M σ : ℝ) = d σ := by
  by_cases h : σ.length ≤ N
  · rcases list_eq_nil_or_append_singleton σ with rfl | ⟨ρ, c, rfl⟩
    · rw [optEnvelope_nil] at heq
      exact (optEnvelopeAux_eq_d_imp_base_eq hd hsided hM_sm hM_sided hM_le hq₀ N []).2 heq
    · have hρ : ρ.length < N := by rw [List.length_append, List.length_singleton] at h; omega
      have hrf := optEnvelopeAux_eq_d_imp_base_eq hd hsided hM_sm hM_sided hM_le hq₀
        (N - (ρ.length + 1)) (ρ ++ [false])
      have hrt := optEnvelopeAux_eq_d_imp_base_eq hd hsided hM_sm hM_sided hM_le hq₀
        (N - (ρ.length + 1)) (ρ ++ [true])
      have hs_d := isOptSided_iff.mp hsided ρ
      have hs_M := isOptSided_iff.mp hM_sided ρ
      rw [optEnvelope_append_singleton _ _ hρ c] at heq
      cases hp : p ρ with
      | some b =>
        rw [hp] at hs_d hs_M; simp only [hp] at heq
        have hb' : (optEnvelopeAux p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0))
            (N - (ρ.length + 1)) (ρ ++ [b]) : ℝ) ≤ d (ρ ++ [b]) := by
          cases b <;> [simpa using hrf.1; simpa using hrt.1]
        have hnb' : (optEnvelopeAux p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0))
            (N - (ρ.length + 1)) (ρ ++ [!b]) : ℝ) ≤ d (ρ ++ [!b]) := by
          cases b <;> [simpa using hrt.1; simpa using hrf.1]
        have hb_imp : (optEnvelopeAux p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0))
            (N - (ρ.length + 1)) (ρ ++ [b]) : ℝ) = d (ρ ++ [b]) →
            (M (ρ ++ [b]) : ℝ) = d (ρ ++ [b]) := by
          cases b <;> [simpa using hrf.2; simpa using hrt.2]
        have hnb_imp : (optEnvelopeAux p (fun ρ ↦ max (M ρ) (if ρ = τ₀ then q₀ else 0))
            (N - (ρ.length + 1)) (ρ ++ [!b]) : ℝ) = d (ρ ++ [!b]) →
            (M (ρ ++ [!b]) : ℝ) = d (ρ ++ [!b]) := by
          cases b <;> [simpa using hrt.2; simpa using hrf.2]
        by_cases hcb : c = b
        · rw [hcb] at heq ⊢; simp only [↓reduceIte, Rat.cast_max] at heq
          rcases max_eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hb_imp h1
          · have hdb : d (ρ ++ [!b]) = d (ρ ++ [b]) := le_antisymm hs_d (by linarith)
            have hMnb : (M (ρ ++ [!b]) : ℝ) = d (ρ ++ [!b]) := hnb_imp (by linarith)
            exact le_antisymm (hM_le (ρ ++ [b])) (by linarith [hs_M, hMnb, hdb])
        · have hne : c = !b := by cases c <;> cases b <;> simp_all
          simp only [hcb, ↓reduceIte] at heq; rw [hne] at heq ⊢; exact hnb_imp heq
      | none =>
        rw [hp] at hs_d hs_M; simp only [hp] at heq; rw [Rat.cast_max] at heq
        have hMf : (M (ρ ++ [false]) : ℝ) = d (ρ ++ [false]) := by
          rcases max_eq_iff.mp heq with ⟨hf_eq, _⟩ | ⟨ht_eq, _⟩
          · exact hrf.2 (by cases c <;> linarith)
          · have : (M (ρ ++ [true]) : ℝ) = d (ρ ++ [true]) := hrt.2 (by cases c <;> linarith)
            linarith
        cases c
        · exact hMf
        · linarith
  · rw [optEnvelope_of_lt _ _ (not_le.mp h), Rat.cast_zero] at heq
    exact le_antisymm (hM_le σ) (by linarith [hM_sm.nonneg σ])

/-- Uniform computability of `optEnvelopeAux` in parameter `a : α`, depth `r : ℕ`, and `σ`. -/
theorem computable_optEnvelopeAux_param {α : Type*} [Primcodable α]
    {p : α → List Bool → Option Bool} (hp : Computable₂ p)
    {t : α → List Bool → ℚ} (ht : Computable₂ t) :
    Computable (fun q : (α × ℕ) × List Bool ↦ optEnvelopeAux (p q.1.1) (t q.1.1) q.1.2 q.2) := by
  let S := α × List Bool × ℚ × ℚ × ℚ
  let stepFn (a : α) (τ : List Bool) (tv c0 c1 : ℚ) : ℚ :=
    match p a τ with
    | some false => max tv ((c1 + max c0 c1) / 2)
    | some true => max tv ((c0 + max c1 c0) / 2)
    | none => max tv (max c0 c1)
  have hpv : Computable (fun q : S ↦ p q.1 q.2.1) :=
    (hp.comp Computable.fst (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have htv : Computable (fun q : S ↦ q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hcf : Computable (fun q : S ↦ q.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hct : Computable (fun q : S ↦ q.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hs0 : Computable₂ (fun (q : S) (b : Bool) ↦
      if b then max q.2.2.1 ((q.2.2.2.1 + max q.2.2.2.2 q.2.2.2.1) / 2)
      else max q.2.2.1 ((q.2.2.2.2 + max q.2.2.2.1 q.2.2.2.2) / 2)) := by
    have h1 := computable_ratMax.comp htv
      (computable_rat_div.comp (computable_rat_add.comp hcf (computable_ratMax.comp hct hcf))
        (Computable.const (2 : ℚ)))
    have h0 := computable_ratMax.comp htv
      (computable_rat_div.comp (computable_rat_add.comp hct (computable_ratMax.comp hcf hct))
        (Computable.const (2 : ℚ)))
    exact Computable₂.mk <| (Computable.cond Computable.snd (h1.comp Computable.fst)
      (h0.comp Computable.fst)).of_eq fun ⟨q, b⟩ ↦ by cases b <;> rfl
  have hnone : Computable (fun q : S ↦ max q.2.2.1 (max q.2.2.2.1 q.2.2.2.2)) :=
    computable_ratMax.comp htv (computable_ratMax.comp hcf hct)
  have hstep : Computable (fun q : S ↦ stepFn q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
    (Computable.option_casesOn hpv hnone hs0).of_eq fun q ↦ by
      dsimp only [stepFn]; cases p q.1 q.2.1 with
      | none => rfl
      | some b => cases b <;> rfl
  refine (computable_genEnvelopeAux_prod hstep ht).of_eq fun q ↦ ?_
  rcases q with ⟨⟨a, r⟩, σ⟩
  dsimp only
  induction r generalizing σ with
  | zero => rfl
  | succ r ih =>
    rw [genEnvelopeAux_succ, optEnvelopeAux_succ]
    dsimp only [stepFn]
    rw [ih (σ ++ [false]), ih (σ ++ [true])]
    cases p a σ with
    | none => rfl
    | some b => cases b <;> rfl

private def optEnvelopeBody (p0 : Option Bool) (c : Bool) (r0 r1 : ℚ) : ℚ :=
  match p0, c with
  | some false, false => max r0 r1
  | some false, true => r1
  | some true, false => r0
  | some true, true => max r1 r0
  | none, _ => max r0 r1

private lemma computable_optEnvelopeBody :
    Computable (fun z : (Option Bool × Bool) × (ℚ × ℚ) ↦
      optEnvelopeBody z.1.1 z.1.2 z.2.1 z.2.2) := by
  let Z := (Option Bool × Bool) × (ℚ × ℚ)
  have hp0 : Computable (fun z : Z ↦ z.1.1) := Computable.fst.comp Computable.fst
  have hc : Computable (fun z : Z ↦ z.1.2) := Computable.snd.comp Computable.fst
  have hr0 : Computable (fun z : Z ↦ z.2.1) := Computable.fst.comp Computable.snd
  have hr1 : Computable (fun z : Z ↦ z.2.2) := Computable.snd.comp Computable.snd
  have hmax01 : Computable (fun z : Z ↦ max z.2.1 z.2.2) := computable_ratMax.comp hr0 hr1
  have hmax10 : Computable (fun z : Z ↦ max z.2.2 z.2.1) := computable_ratMax.comp hr1 hr0
  have hsome : Computable₂ (fun (z : Z) (b : Bool) ↦
      cond b (cond z.1.2 (max z.2.2 z.2.1) z.2.1) (cond z.1.2 z.2.2 (max z.2.1 z.2.2))) :=
    Computable₂.mk <| Computable.cond Computable.snd
      (Computable.cond (hc.comp Computable.fst)
        (hmax10.comp Computable.fst) (hr0.comp Computable.fst))
      (Computable.cond (hc.comp Computable.fst)
        (hr1.comp Computable.fst) (hmax01.comp Computable.fst))
  exact (Computable.option_casesOn hp0 hmax01 hsome).of_eq fun z ↦ by
    rcases z with ⟨⟨p0, c⟩, ⟨r0, r1⟩⟩
    cases p0 with
    | none => rfl
    | some b => cases b <;> cases c <;> rfl

/-- Uniform computability of `optEnvelope` in `(a, N, σ)`. -/
theorem computable_optEnvelope_param {α : Type*} [Primcodable α]
    {p : α → List Bool → Option Bool} (hp : Computable₂ p)
    {t : α → List Bool → ℚ} (ht : Computable₂ t) :
    Computable (fun q : (α × ℕ) × List Bool ↦ optEnvelope (p q.1.1) (t q.1.1) q.1.2 q.2) := by
  let Q := (α × ℕ) × List Bool
  have ha : Computable (fun q : Q ↦ q.1.1) := Computable.fst.comp Computable.fst
  have hN : Computable (fun q : Q ↦ q.1.2) := Computable.snd.comp Computable.fst
  have hσ : Computable (fun q : Q ↦ q.2) := Computable.snd
  have hlen : Computable (fun q : Q ↦ q.2.length) := Computable.list_length.comp hσ
  have hlt : Computable (fun q : Q ↦ decide (q.1.2 < q.2.length)) :=
    Primrec.nat_lt.decide.to_comp.comp hN hlen
  have hρ : Computable (fun q : Q ↦ q.2.take (q.2.length - 1)) :=
    (Primrec.list_take.to_comp.comp (Primrec.pred.to_comp.comp hlen) hσ).of_eq fun _ ↦ rfl
  have hlast : Computable (fun q : Q ↦ q.2.reverse[0]?) :=
    (Computable.list_getElem?.comp (Computable.list_reverse.comp hσ)
      (Computable.const 0)).of_eq fun _ ↦ rfl
  have haux := computable_optEnvelopeAux_param hp ht
  have hnil : Computable (fun q : Q ↦ optEnvelopeAux (p q.1.1) (t q.1.1) q.1.2 []) :=
    (haux.comp ((ha.pair hN).pair (Computable.const []))).of_eq fun _ ↦ rfl
  have hrDepth : Computable (fun q : Q ↦ q.1.2 - ((q.2.take (q.2.length - 1)).length + 1)) :=
    (Primrec.nat_sub.to_comp.comp hN
      (Primrec.succ.to_comp.comp (Computable.list_length.comp hρ))).of_eq fun _ ↦ rfl
  have hchild (b : Bool) : Computable (fun q : Q ↦ q.2.take (q.2.length - 1) ++ [b]) :=
    (Primrec.list_append.to_comp.comp hρ (Computable.const [b])).of_eq fun _ ↦ rfl
  have hr (b : Bool) : Computable (fun q : Q ↦
      optEnvelopeAux (p q.1.1) (t q.1.1) (q.1.2 - ((q.2.take (q.2.length - 1)).length + 1))
        (q.2.take (q.2.length - 1) ++ [b])) :=
    (haux.comp ((ha.pair hrDepth).pair (hchild b))).of_eq fun _ ↦ rfl
  have hpρ : Computable (fun q : Q ↦ p q.1.1 (q.2.take (q.2.length - 1))) :=
    (hp.comp ha hρ).of_eq fun _ ↦ rfl
  have harg : Computable (fun w : Q × Bool ↦
      ((p w.1.1.1 (w.1.2.take (w.1.2.length - 1)), w.2),
       (optEnvelopeAux (p w.1.1.1) (t w.1.1.1)
          (w.1.1.2 - ((w.1.2.take (w.1.2.length - 1)).length + 1))
          (w.1.2.take (w.1.2.length - 1) ++ [false]),
        optEnvelopeAux (p w.1.1.1) (t w.1.1.1)
          (w.1.1.2 - ((w.1.2.take (w.1.2.length - 1)).length + 1))
          (w.1.2.take (w.1.2.length - 1) ++ [true])))) :=
    ((hpρ.comp Computable.fst).pair Computable.snd).pair
      (((hr false).comp Computable.fst).pair ((hr true).comp Computable.fst))
  have hsome : Computable₂ (fun (q : Q) (c : Bool) ↦
      optEnvelopeBody (p q.1.1 (q.2.take (q.2.length - 1))) c
        (optEnvelopeAux (p q.1.1) (t q.1.1)
          (q.1.2 - ((q.2.take (q.2.length - 1)).length + 1))
          (q.2.take (q.2.length - 1) ++ [false]))
        (optEnvelopeAux (p q.1.1) (t q.1.1)
          (q.1.2 - ((q.2.take (q.2.length - 1)).length + 1))
          (q.2.take (q.2.length - 1) ++ [true]))) :=
    Computable₂.mk <| (computable_optEnvelopeBody.comp harg).of_eq fun _ ↦ rfl
  have hbody := Computable.option_casesOn hlast hnil hsome
  refine (Computable.cond hlt (Computable.const (0 : ℚ)) hbody).of_eq fun q ↦ ?_
  dsimp only [optEnvelope]
  by_cases hNσ : q.1.2 < q.2.length
  · simp [hNσ]
  · simp only [hNσ, ↓reduceIte]
    rcases list_eq_nil_or_append_singleton q.2 with hnil' | ⟨ρ, c, hrc⟩
    · rw [hnil']; rfl
    · have htake : q.2.take (q.2.length - 1) = ρ := by simp [hrc]
      have hrev : q.2.reverse = c :: ρ.reverse := by simp [hrc]
      rw [hrev, List.getElem?_cons_zero, htake]
      dsimp only [optEnvelopeBody]
      rw [List.reverse_reverse]
      cases p q.1.1 ρ with
      | none => rfl
      | some b => cases b <;> cases c <;> rfl

/-! ### 2. Generic Kleene-trimmed enumerations and single-sided envelopes -/

/-- Stage-`s` trimmed bet table accepted from Kleene code `e` under predicate `bound`. -/
def trimmedListWith (bound : List (List Bool × ℚ) → Bool) (e : ℕ) :
    ℕ → List (List Bool × ℚ)
  | 0 => []
  | s + 1 =>
    let acc := trimmedListWith bound e s
    let p := stageBetPair s.unpair.2
    if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
        bound (acc ++ [p]) = true then acc ++ [p] else acc

/-- Base case of `trimmedListWith` at stage `0`. -/
@[simp, grind =]
lemma trimmedListWith_zero (bound : List (List Bool × ℚ) → Bool) (e : ℕ) :
    trimmedListWith bound e 0 = [] := by rfl

/-- Recursive update of `trimmedListWith` at stage `s + 1`. -/
lemma trimmedListWith_succ (bound : List (List Bool × ℚ) → Bool) (e s : ℕ) :
    trimmedListWith bound e (s + 1) =
      if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
          bound (trimmedListWith bound e s ++ [stageBetPair s.unpair.2]) = true then
        trimmedListWith bound e s ++ [stageBetPair s.unpair.2]
      else trimmedListWith bound e s := by rfl

/-- Uniform computability of `trimmedListWith` in `((a, e), s)` when `bound` is computable. -/
lemma computable_trimmedListWith_param {α : Type*} [Primcodable α]
    {bound : α → List (List Bool × ℚ) → Bool} (hbound : Computable₂ bound) :
    Computable (fun p : (α × ℕ) × ℕ ↦ trimmedListWith (bound p.1.1) p.1.2 p.2) := by
  let β := α × ℕ
  let Q := (β × ℕ) × (ℕ × List (List Bool × ℚ))
  have he : Primrec (fun q : Q ↦ Denumerable.ofNat Nat.Partrec.Code q.1.1.2) :=
    (Primrec.ofNat Nat.Partrec.Code).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hs : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Computable (fun q : Q ↦ q.2.2) := Computable.snd.comp Computable.snd
  have hcand : Computable (fun q : Q ↦ q.2.2 ++ [stageBetPair q.2.1.unpair.2]) :=
    Computable.list_concat.comp hacc
      (computable_stageBetPair.comp (Computable.snd.comp (Computable.unpair.comp hs.to_comp)))
  have heval : Computable (fun q : Q ↦
      ((Denumerable.ofNat Nat.Partrec.Code q.1.1.2).evaln
        q.2.1.unpair.1 q.2.1.unpair.2).isSome) :=
    (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair he).pair
        (Primrec.snd.comp (Primrec.unpair.comp hs))))).to_comp
  have ha : Computable (fun q : Q ↦ q.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hcond := Primrec.and.to_comp.comp heval (hbound.comp ha hcand)
  have hstep : Computable₂ (fun (a : β × ℕ) (b : ℕ × List (List Bool × ℚ)) ↦
      cond (((Denumerable.ofNat Nat.Partrec.Code a.1.2).evaln b.1.unpair.1 b.1.unpair.2).isSome &&
        bound a.1.1 (b.2 ++ [stageBetPair b.1.unpair.2]))
        (b.2 ++ [stageBetPair b.1.unpair.2]) b.2) :=
    Computable₂.mk <| (Computable.cond hcond hcand hacc).of_eq fun _ ↦ rfl
  refine (Computable.nat_rec (α := β × ℕ) Computable.snd
    (Computable.const ([] : List (List Bool × ℚ))) hstep).of_eq fun p ↦ ?_
  rcases p with ⟨⟨a, e⟩, s⟩
  dsimp only
  induction s with
  | zero => rfl
  | succ s ih =>
    dsimp only; rw [ih, trimmedListWith_succ]
    by_cases hc : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome =
        true ∧ bound a (trimmedListWith (bound a) e s ++ [stageBetPair s.unpair.2]) = true
    · rcases hc with ⟨hb, hr⟩; simp [hb, hr]
    · simp only [hc, ↓reduceIte]
      cases hb : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome
      · rfl
      · have hne : bound a (trimmedListWith (bound a) e s ++ [stageBetPair s.unpair.2]) ≠ true :=
          fun hr ↦ hc ⟨hb, hr⟩
        simp [hne]

/-- `trimmedListWith bound e` grows by list prefix along stage indices. -/
lemma isPrefix_trimmedListWith_of_le (bound : List (List Bool × ℚ) → Bool)
    {e s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    trimmedListWith bound e s₁ <+: trimmedListWith bound e s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step _ _ ih =>
    rw [trimmedListWith_succ]; split_ifs; exacts [ih.trans (List.prefix_append _ _), ih]

/-- Every pair appearing in `trimmedListWith bound e s` corresponds to a halting input of
code `e`. -/
lemma exists_dom_of_mem_trimmedListWith (bound : List (List Bool × ℚ) → Bool)
    {e s : ℕ} {p : List Bool × ℚ} (hp : p ∈ trimmedListWith bound e s) :
    ∃ m : ℕ, stageBetPair m = p ∧ ((Denumerable.ofNat Nat.Partrec.Code e).eval m).Dom := by
  induction s with
  | zero => simp [trimmedListWith_zero] at hp
  | succ s ih =>
    rw [trimmedListWith_succ] at hp; split_ifs at hp with hc
    · rcases List.mem_append.mp hp with hm | hm
      · exact ih hm
      · rw [List.mem_singleton] at hm; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc.1
        exact ⟨s.unpair.2, hm.symm, Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩⟩
    · exact ih hp

/-- Generic completeness theorem for `trimmedListWith`-based universal enumerations of
left-c.e. functions `d` with `d [] ≤ 1`. -/
lemma exists_enum_trimmedListWith_eq {env : List (List Bool × ℚ) → List Bool → ℚ}
    {d : List Bool → ℝ} (hce : IsLeftCE d) (hnil : d [] ≤ 1)
    (hmem : ∀ (xs : List (List Bool × ℚ)) (σ : List Bool) (q : ℚ), (σ, q) ∈ xs → q ≤ env xs σ)
    (hleast : ∀ xs : List (List Bool × ℚ), (∀ p ∈ xs, (p.2 : ℝ) ≤ d p.1) →
      ∀ σ : List Bool, (env xs σ : ℝ) ≤ d σ) :
    ∃ e : ℕ, ∀ σ : List Bool,
      (⨆ s : ℕ, (env (trimmedListWith (fun xs ↦ decide (env xs [] ≤ 1)) e s) σ : ℝ)) = d σ := by
  let bound : List (List Bool × ℚ) → Bool := fun xs ↦ decide (env xs [] ≤ 1)
  let P : ℕ → Prop := fun m ↦ ((stageBetPair m).2 : ℝ) < d (stageBetPair m).1
  have hP : REPred P := Partrec.comp (isLeftCE_iff.mp hce) computable_stageBetPair
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hP
  let e := Encodable.encode c
  have hceCode : Denumerable.ofNat Nat.Partrec.Code e = c := Denumerable.ofNat_encode c
  have hsound : ∀ (s : ℕ), ∀ p ∈ trimmedListWith bound e s, (p.2 : ℝ) ≤ d p.1 := fun s p hp ↦ by
    obtain ⟨m, rfl, hdom⟩ := exists_dom_of_mem_trimmedListWith bound hp
    rw [hceCode, ← hc m] at hdom; exact hdom.le
  have hle_d : ∀ s σ, (env (trimmedListWith bound e s) σ : ℝ) ≤ d σ :=
    fun s σ ↦ hleast (trimmedListWith bound e s) (hsound s) σ
  refine ⟨e, fun σ ↦ le_antisymm ?_ ?_⟩
  · exact ciSup_le fun s ↦ hle_d s σ
  · by_contra! hlt
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt; obtain ⟨m, hm⟩ := stageBetPair_surjective (σ, q)
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc m).mp (by simp only [P, hm]; exact hq₂))
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    let s := Nat.pair k m
    have heval : ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome =
        true := by rw [hceCode, Nat.unpair_pair, Option.isSome_iff_exists]; exact ⟨y, hk⟩
    have hcand_dom :
        ∀ p ∈ trimmedListWith bound e s ++ [stageBetPair s.unpair.2], (p.2 : ℝ) ≤ d p.1 :=
      fun p hp ↦ by
      rcases List.mem_append.mp hp with hm' | hm'
      · exact hsound s p hm'
      · rw [List.mem_singleton, Nat.unpair_pair, hm] at hm'; subst hm'; exact hq₂.le
    have htrim : bound (trimmedListWith bound e s ++ [stageBetPair s.unpair.2]) = true := by
      dsimp only [bound]; rw [decide_eq_true_eq]
      exact (Rat.cast_le (K := ℝ)).mp ((hleast _ hcand_dom []).trans (by simpa using hnil))
    have hmem_succ : (σ, q) ∈ trimmedListWith bound e (s + 1) := by
      rw [trimmedListWith_succ]; split_ifs with hcond
      · rw [Nat.unpair_pair, hm]; exact List.mem_append_right _ (List.mem_singleton_self (σ, q))
      · exact False.elim (hcond ⟨heval, htrim⟩)
    have hbdd : BddAbove (Set.range fun r : ℕ ↦ (env (trimmedListWith bound e r) σ : ℝ)) :=
      ⟨d σ, by rintro _ ⟨r, rfl⟩; exact hle_d r σ⟩
    exact hq₁.not_ge ((Rat.cast_le.mpr (hmem _ _ _ hmem_succ)).trans (le_ciSup hbdd (s + 1)))

/-- Horizon-`N` `b`-sided bottom-up rational supermartingale envelope above `t`. -/
def sidedEnvelope (b : Bool) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) : ℚ :=
  optEnvelope (fun _ ↦ some b) t N σ

/-- Definitional unfolding of `sidedEnvelope`. -/
lemma sidedEnvelope_def (b : Bool) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) :
    sidedEnvelope b t N σ = optEnvelope (fun _ ↦ some b) t N σ := by rfl

@[simp, grind =]
lemma sidedEnvelope_apply (b : Bool) (t : List Bool → ℚ) (N : ℕ) (σ : List Bool) :
    sidedEnvelope b t N σ = optEnvelope (fun _ ↦ some b) t N σ := by rfl

/-- Least rational `b`-sided supermartingale envelope of finite bet table `xs`. -/
def sidedSuperEnvelope (b : Bool) (xs : List (List Bool × ℚ)) (σ : List Bool) : ℚ :=
  sidedEnvelope b (baseLower xs) (maxLenList (xs.map Prod.fst)) σ

/-- Definitional unfolding of `sidedSuperEnvelope`. -/
lemma sidedSuperEnvelope_def (b : Bool) (xs : List (List Bool × ℚ)) (σ : List Bool) :
    sidedSuperEnvelope b xs σ =
      sidedEnvelope b (baseLower xs) (maxLenList (xs.map Prod.fst)) σ := by rfl

/-- Every value `sidedSuperEnvelope b xs σ` is nonnegative. -/
theorem sidedSuperEnvelope_nonneg (b : Bool) (xs : List (List Bool × ℚ)) (σ : List Bool) :
    0 ≤ sidedSuperEnvelope b xs σ :=
  optEnvelope_nonneg _ _ _ _

@[simp, grind =]
lemma sidedSuperEnvelope_nil (b : Bool) (σ : List Bool) : sidedSuperEnvelope b [] σ = 0 := by
  rw [sidedSuperEnvelope_def, sidedEnvelope_apply, List.map_nil, maxLenList_nil]
  cases σ with
  | nil => simp [optEnvelope_nil]
  | cons _ _ => exact optEnvelope_of_lt _ _ (Nat.zero_lt_succ _)

/-- `sidedSuperEnvelope b xs` dominates `baseLower xs`. -/
theorem baseLower_le_sidedSuperEnvelope (b : Bool) (xs : List (List Bool × ℚ)) (σ : List Bool) :
    baseLower xs σ ≤ sidedSuperEnvelope b xs σ :=
  le_optEnvelope (fun _ h ↦ (baseLower_eq_zero_of_lt_length h).le) σ

/-- Every bet `(σ, q) ∈ xs` is dominated by `sidedSuperEnvelope b xs σ`. -/
theorem le_sidedSuperEnvelope_of_mem {b : Bool} {xs : List (List Bool × ℚ)}
    {σ : List Bool} {q : ℚ} (h : (σ, q) ∈ xs) : q ≤ sidedSuperEnvelope b xs σ :=
  (le_baseLower_of_mem h).trans (baseLower_le_sidedSuperEnvelope b xs σ)

/-- Coercing `sidedSuperEnvelope b xs` to `ℝ` yields a tree supermartingale. -/
theorem isSupermartingale_sidedSuperEnvelope (b : Bool) (xs : List (List Bool × ℚ)) :
    IsSupermartingale (fun σ ↦ (sidedSuperEnvelope b xs σ : ℝ)) :=
  isSupermartingale_optEnvelope _ _ _

/-- Coercing `sidedSuperEnvelope b xs` to `ℝ` yields an `IsISided b` function. -/
theorem isISided_sidedSuperEnvelope (b : Bool) (xs : List (List Bool × ℚ)) :
    IsISided b (fun σ ↦ (sidedSuperEnvelope b xs σ : ℝ)) :=
  isOptSided_const_some_iff.mp (isOptSided_optEnvelope _ _ _)

/-- Least `b`-sided supermartingale property over finite bet tables `xs`. -/
theorem sidedSuperEnvelope_le_of_isISided {b : Bool} {xs : List (List Bool × ℚ)}
    {d : List Bool → ℝ} (hd : IsSupermartingale d) (hs : IsISided b d)
    (hdom : ∀ p ∈ xs, (p.2 : ℝ) ≤ d p.1) (σ : List Bool) :
    (sidedSuperEnvelope b xs σ : ℝ) ≤ d σ := by
  refine optEnvelope_le_of_isOptSided hd (isOptSided_const_some_iff.mpr hs) (fun τ ↦ ?_) σ
  induction xs with
  | nil => simpa using hd.nonneg τ
  | cons p xs ih =>
    rcases p with ⟨ρ, r⟩; rw [baseLower_cons]; split_ifs with hp
    · subst hp; rw [Rat.cast_max]
      exact max_le (hdom (ρ, r) List.mem_cons_self)
        (ih fun q hq ↦ hdom q (List.mem_cons_of_mem _ hq))
    · exact ih fun q hq ↦ hdom q (List.mem_cons_of_mem _ hq)

/-- Monotonicity of `sidedSuperEnvelope b` under list inclusion `xs ⊆ ys`. -/
theorem sidedSuperEnvelope_mono {b : Bool} {xs ys : List (List Bool × ℚ)} (hsub : xs ⊆ ys)
    (σ : List Bool) : sidedSuperEnvelope b xs σ ≤ sidedSuperEnvelope b ys σ :=
  (Rat.cast_le (K := ℝ)).mp <| sidedSuperEnvelope_le_of_isISided
    (isSupermartingale_sidedSuperEnvelope b ys) (isISided_sidedSuperEnvelope b ys)
    (fun _ hp ↦ Rat.cast_le.mpr (le_sidedSuperEnvelope_of_mem (hsub hp))) σ

/-- Uniform computability of `sidedSuperEnvelope` in `(b, xs, σ)`. -/
theorem computable_sidedSuperEnvelope_param :
    Computable (fun p : (Bool × List (List Bool × ℚ)) × List Bool ↦
      sidedSuperEnvelope p.1.1 p.1.2 p.2) := by
  let α := Bool × List (List Bool × ℚ)
  have hp : Computable₂ (fun (a : α) (_ : List Bool) ↦ some a.1) :=
    Computable₂.mk <| Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.fst)
  have ht : Computable₂ (fun (a : α) (σ : List Bool) ↦ baseLower a.2 σ) :=
    Computable₂.mk <| computable_baseLower.comp
      (Computable.snd.comp Computable.fst) Computable.snd
  have hN : Computable (fun a : α ↦ maxLenList (a.2.map Prod.fst)) :=
    (primrec_maxLenList.comp (Primrec.list_map Primrec.id
      (Primrec.fst.comp Primrec.snd).to₂)).to_comp.comp Computable.snd
  exact ((computable_optEnvelope_param hp ht).comp
    ((Computable.fst.pair (hN.comp Computable.fst)).pair Computable.snd)).of_eq fun _ ↦ rfl

/-- Stage-`s` trimmed bet table for `b`-sided code `e` with root capital at most `1`. -/
def trimmedSidedList (b : Bool) (e : ℕ) : ℕ → List (List Bool × ℚ)
  | 0 => []
  | s + 1 =>
    let acc := trimmedSidedList b e s
    let p := stageBetPair s.unpair.2
    if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
        sidedSuperEnvelope b (acc ++ [p]) [] ≤ 1 then acc ++ [p] else acc

/-- Base case of `trimmedSidedList` at stage `0`. -/
@[simp, grind =]
lemma trimmedSidedList_zero (b : Bool) (e : ℕ) : trimmedSidedList b e 0 = [] := by rfl

/-- Recursive stage update of `trimmedSidedList`. -/
lemma trimmedSidedList_succ (b : Bool) (e s : ℕ) :
    trimmedSidedList b e (s + 1) =
      if ((Denumerable.ofNat Nat.Partrec.Code e).evaln s.unpair.1 s.unpair.2).isSome = true ∧
          sidedSuperEnvelope b (trimmedSidedList b e s ++ [stageBetPair s.unpair.2]) [] ≤ 1 then
        trimmedSidedList b e s ++ [stageBetPair s.unpair.2]
      else trimmedSidedList b e s := by rfl

private lemma trimmedSidedList_eq_trimmedListWith (b : Bool) (e s : ℕ) :
    trimmedSidedList b e s =
      trimmedListWith (fun xs ↦ decide (sidedSuperEnvelope b xs [] ≤ 1)) e s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [trimmedSidedList_succ, trimmedListWith_succ, ih, decide_eq_true_eq]

/-- Uniform computability of `trimmedSidedList` in `((b, e), s)`. -/
theorem computable_trimmedSidedList :
    Computable (fun p : (Bool × ℕ) × ℕ ↦ trimmedSidedList p.1.1 p.1.2 p.2) := by
  have hnil : Computable (fun p : Bool × List (List Bool × ℚ) ↦
      sidedSuperEnvelope p.1 p.2 []) :=
    (computable_sidedSuperEnvelope_param.comp
      ((Computable.id (α := Bool × List (List Bool × ℚ))).pair
        (Computable.const ([] : List Bool)))).of_eq fun _ ↦ rfl
  have hbound : Computable₂ (fun (b : Bool) (xs : List (List Bool × ℚ)) ↦
      decide (sidedSuperEnvelope b xs [] ≤ 1)) :=
    Computable₂.mk <| (computable_ratLeDecide.comp
      (hnil.pair (Computable.const (1 : ℚ)))).of_eq fun _ ↦ rfl
  exact (computable_trimmedListWith_param hbound).of_eq fun p ↦
    (trimmedSidedList_eq_trimmedListWith p.1.1 p.1.2 p.2).symm

/-- Computable rational stage-`s` approximation of the `b`-sided enumeration at index `e`. -/
def sidedStageRat (b : Bool) (e s : ℕ) (σ : List Bool) : ℚ :=
  sidedSuperEnvelope b (trimmedSidedList b e s) σ

/-- Definitional unfolding of `sidedStageRat`. -/
lemma sidedStageRat_def (b : Bool) (e s : ℕ) (σ : List Bool) :
    sidedStageRat b e s σ = sidedSuperEnvelope b (trimmedSidedList b e s) σ := by rfl

@[simp, grind =]
lemma sidedStageRat_apply (b : Bool) (e s : ℕ) (σ : List Bool) :
    sidedStageRat b e s σ = sidedSuperEnvelope b (trimmedSidedList b e s) σ := by rfl

/-- Uniform computability of `sidedStageRat` in `((b, e), s, σ)`. -/
theorem computable_sidedStageRat :
    Computable (fun p : (Bool × ℕ) × ℕ × List Bool ↦ sidedStageRat p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hb : Computable (fun p : (Bool × ℕ) × ℕ × List Bool ↦ p.1.1) :=
    Computable.fst.comp Computable.fst
  have hxs : Computable (fun p : (Bool × ℕ) × ℕ × List Bool ↦
      trimmedSidedList p.1.1 p.1.2 p.2.1) :=
    computable_trimmedSidedList.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
  have hσ : Computable (fun p : (Bool × ℕ) × ℕ × List Bool ↦ p.2.2) :=
    Computable.snd.comp Computable.snd
  exact (computable_sidedSuperEnvelope_param.comp ((hb.pair hxs).pair hσ)).of_eq fun _ ↦ rfl

/-- For every `b`, `e`, and `σ`, `s ↦ sidedSuperEnvelope b (trimmedSidedList b e s) σ` is
monotone nondecreasing. -/
theorem monotone_sidedSuperEnvelope_trimmedSidedList (b : Bool) (e : ℕ) (σ : List Bool) :
    Monotone (fun s : ℕ ↦ sidedSuperEnvelope b (trimmedSidedList b e s) σ) := by
  intro s₁ s₂ hle
  have hpre : trimmedSidedList b e s₁ <+: trimmedSidedList b e s₂ := by
    rw [trimmedSidedList_eq_trimmedListWith, trimmedSidedList_eq_trimmedListWith]
    exact isPrefix_trimmedListWith_of_le _ hle
  exact sidedSuperEnvelope_mono hpre.subset σ

/-- Monotonicity of `sidedStageRat` in stage `s`. -/
theorem monotone_sidedStageRat (b : Bool) (e : ℕ) (σ : List Bool) :
    Monotone (fun s : ℕ ↦ sidedStageRat b e s σ) :=
  monotone_sidedSuperEnvelope_trimmedSidedList b e σ

/-- At every stage `s`, `sidedSuperEnvelope b (trimmedSidedList b e s) [] ≤ 1`. -/
theorem sidedSuperEnvelope_trimmedSidedList_nil_le_one (b : Bool) (e s : ℕ) :
    sidedSuperEnvelope b (trimmedSidedList b e s) [] ≤ 1 := by
  induction s with
  | zero => simp
  | succ s ih => rw [trimmedSidedList_succ]; split_ifs with hc; exacts [hc.2, ih]

/-- Pathwise exponential upper bound `(sidedStageRat b e s σ : ℝ) ≤ 2 ^ σ.length`. -/
theorem sidedStageRat_le_two_pow (b : Bool) (e s : ℕ) (σ : List Bool) :
    (sidedStageRat b e s σ : ℝ) ≤ (2 : ℝ) ^ σ.length := by
  rw [sidedStageRat_apply]
  refine ((isSupermartingale_sidedSuperEnvelope b _).le_two_pow_mul_nil σ).trans ?_
  have hnil : (sidedSuperEnvelope b (trimmedSidedList b e s) [] : ℝ) ≤ 1 := by
    exact_mod_cast sidedSuperEnvelope_trimmedSidedList_nil_le_one b e s
  simpa using mul_le_mul_of_nonneg_left hnil (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ σ.length)

private lemma bddAbove_range_sidedStageRat (b : Bool) (e : ℕ) (σ : List Bool) :
    BddAbove (Set.range fun s : ℕ ↦ (sidedStageRat b e s σ : ℝ)) :=
  ⟨(2 : ℝ) ^ σ.length, by rintro _ ⟨s, rfl⟩; exact sidedStageRat_le_two_pow b e s σ⟩

/-- Universal enumeration of `b`-sided left-c.e. supermartingales with root at most `1`. -/
noncomputable def enumCESided (b : Bool) (e : ℕ) (σ : List Bool) : ℝ :=
  ⨆ s : ℕ, (sidedSuperEnvelope b (trimmedSidedList b e s) σ : ℝ)

/-- Definitional unfolding of `enumCESided`. -/
lemma enumCESided_def (b : Bool) (e : ℕ) (σ : List Bool) :
    enumCESided b e σ =
      ⨆ s : ℕ, (sidedSuperEnvelope b (trimmedSidedList b e s) σ : ℝ) := by rfl

/-- Stage bound `(sidedStageRat b e s σ : ℝ) ≤ enumCESided b e σ`. -/
lemma le_enumCESided (b : Bool) (e s : ℕ) (σ : List Bool) :
    (sidedStageRat b e s σ : ℝ) ≤ enumCESided b e σ :=
  le_ciSup (bddAbove_range_sidedStageRat b e σ) s

/-- Every value `enumCESided b e σ` is nonnegative. -/
theorem enumCESided_nonneg (b : Bool) (e : ℕ) (σ : List Bool) : 0 ≤ enumCESided b e σ := by
  simpa [sidedStageRat_apply] using le_enumCESided b e 0 σ

/-- Root bound `enumCESided b e [] ≤ 1`. -/
theorem enumCESided_nil_le_one (b : Bool) (e : ℕ) : enumCESided b e [] ≤ 1 :=
  ciSup_le fun s ↦ by exact_mod_cast sidedSuperEnvelope_trimmedSidedList_nil_le_one b e s

/-- `(sidedStageRat b e s σ : ℝ)` converges to `enumCESided b e σ`. -/
theorem tendsto_sidedStageRat (b : Bool) (e : ℕ) (σ : List Bool) :
    Filter.Tendsto (fun s : ℕ ↦ (sidedStageRat b e s σ : ℝ))
      Filter.atTop (nhds (enumCESided b e σ)) :=
  tendsto_atTop_ciSup
    (fun _ _ hle ↦ Rat.cast_le.mpr (monotone_sidedSuperEnvelope_trimmedSidedList b e σ hle))
    (bddAbove_range_sidedStageRat b e σ)

/-- Every `enumCESided b e` is a tree supermartingale. -/
theorem isSupermartingale_enumCESided (b : Bool) (e : ℕ) :
    IsSupermartingale (enumCESided b e) :=
  isSupermartingale_iff.mpr ⟨enumCESided_nonneg b e, fun σ ↦
    le_of_tendsto_of_tendsto
      ((tendsto_sidedStageRat b e (σ ++ [false])).add (tendsto_sidedStageRat b e (σ ++ [true])))
      ((tendsto_sidedStageRat b e σ).const_mul 2)
      (Filter.Eventually.of_forall fun s ↦
        (isSupermartingale_sidedSuperEnvelope b (trimmedSidedList b e s)).step_le σ)⟩

/-- Every `enumCESided b e` is everywhere `b`-sided. -/
theorem isISided_enumCESided (b : Bool) (e : ℕ) : IsISided b (enumCESided b e) := by
  rw [isISided_iff]
  intro σ
  exact le_of_tendsto_of_tendsto
    (tendsto_sidedStageRat b e (σ ++ [!b]))
    (tendsto_sidedStageRat b e (σ ++ [b]))
    (Filter.Eventually.of_forall fun s ↦
      isISided_iff.mp (isISided_sidedSuperEnvelope b (trimmedSidedList b e s)) σ)

/-- Every `enumCESided b e` is left-c.e. -/
theorem isLeftCE_enumCESided (b : Bool) (e : ℕ) : IsLeftCE (enumCESided b e) := by
  let g : ℕ → List Bool → ℚ := sidedStageRat b e
  have hg : Computable₂ g := Computable₂.mk <| (computable_sidedStageRat.comp
    ((Computable.const (b, e)).pair Computable.id)).of_eq fun _ ↦ rfl
  exact isLeftCE_of_tendsto_computable_rat g hg
    (monotone_sidedSuperEnvelope_trimmedSidedList b e) (tendsto_sidedStageRat b e)

/-- Every `enumCESided b e` is a `b`-sided left-c.e. supermartingale. -/
theorem isCESupermartingale_enumCESided (b : Bool) (e : ℕ) :
    IsCESupermartingale (enumCESided b e) :=
  isCESupermartingale_iff.mpr ⟨isSupermartingale_enumCESided b e, isLeftCE_enumCESided b e⟩

/-- **Universal enumeration of single-sided left-c.e. supermartingales**: every `b`-sided
left-c.e. supermartingale `d` with `d [] ≤ 1` equals `enumCESided b e` for some `e : ℕ`. -/
theorem exists_enumCESided_eq_of_nil_le_one {b : Bool} {d : List Bool → ℝ}
    (hd : IsCESupermartingale d) (hs : IsISided b d) (hnil : d [] ≤ 1) :
    ∃ e : ℕ, ∀ σ : List Bool, enumCESided b e σ = d σ := by
  obtain ⟨e, he⟩ := exists_enum_trimmedListWith_eq (env := sidedSuperEnvelope b) hd.isLeftCE hnil
    (fun _ _ _ hm ↦ le_sidedSuperEnvelope_of_mem hm)
    (fun _ hdom σ ↦ sidedSuperEnvelope_le_of_isISided hd.isSupermartingale hs hdom σ)
  refine ⟨e, fun σ ↦ ?_⟩
  rw [enumCESided_def]
  simpa only [trimmedSidedList_eq_trimmedListWith] using he σ

end Papers.arxiv_2112_14416
