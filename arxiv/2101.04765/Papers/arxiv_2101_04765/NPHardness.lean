module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, Erick Moreno-Centeno,
   "Joint aggregation of cardinal and ordinal evaluations with an application to a student paper
   competition", arXiv:2101.04765 (v1), https://arxiv.org/abs/2101.04765. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KemenyConsensus
public import Papers.arxiv_2101_04765.Defs

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# $\mathrm{NP}$-Hardness of the Combined Aggregate Rating (CAT) Model

Formalizes the decision formulation of the Combined Aggregate Rating `(CAT)` model, its exact
link to `catObjective` and bounded integer/real score optimizations, the prefix-free unary list
encoding `encodeCAT`, concrete yes/no non-vacuity witnesses, and the unconditional strong
$\mathrm{NP}$-hardness proof via a polynomial-time Karp reduction from `kemenyConsensusLanguage`
under standard Lean axioms.

## Main declarations

- **Carrier, objective, & language**: `CATInstance`, `CATInstance.ext`, `catOptNatToReal`,
  `catDecisionObj`, `catDecisionObj_def`, `catDecisionObj_apply`, `catDecisionObj_nonneg`,
  `catDecisionObj_eq_catObjective`, `catDecisionObj_add_const`, `catLanguage`, `catLanguage_def`,
  `mem_catLanguage_iff`, `catLanguage_mem_iff_exists_real`.
- **Encoding & injectivity**: `CATInstance.toNatList`, `CATInstance.toNatList_def`,
  `CATInstance.length_toNatList`, `CATInstance.toNatList_injective`, `encodeCAT`,
  `encodeCAT_def`, `length_encodeCAT`, `encodeCAT_injective`.
- **Non-vacuity witnesses**: `yesWitnessCAT`, `yesWitnessCAT_mem`, `noWitnessCAT`,
  `noWitnessCAT_not_mem`, `exists_mem_and_not_mem_catLanguage`.
- **Karp reduction & $\mathrm{NP}$-hardness**: `singleObjectRating`,
  `npckDist_singleObjectRating_eq_zero`, `kemenyConsensusToCAT`, `kemenyConsensusToCAT_def`,
  `catDecisionObj_kemenyConsensusToCAT`, `kemenyConsensusToCAT_mem_iff`,
  `computableInPolyTime_kemenyConsensusToCAT`, `polyTimeManyOneReducible_kemenyConsensus_cat`,
  `polyTimeManyOneReducible_threeSAT_cat`, `catLanguage_isStronglyNPHard`,
  `catLanguage_isNPHard`.

## Source correspondence

Corresponds to `2013-07-02.SPC.tex` (`arXiv:2101.04765v1`),
Section 5:
- `(CAT)` optimization problem (L965–967) and nonlinear integer programming formulation
  (`\eqref{eqn:simultnonlinear}`, L990–998): `CATInstance`, `catDecisionObj`, `catLanguage`,
  `catDecisionObj_eq_catObjective`, `catLanguage_mem_iff_exists_real`.
- Section 5 Lemma (L973–987): `singleObjectRating`, `kemenyConsensusToCAT`,
  `kemenyConsensusToCAT_mem_iff`, `computableInPolyTime_kemenyConsensusToCAT`,
  `polyTimeManyOneReducible_kemenyConsensus_cat`, `polyTimeManyOneReducible_threeSAT_cat`,
  `catLanguage_isStronglyNPHard`, `catLanguage_isNPHard`.

## Formalization Notes

None for Section 5 Lemma (L973–987) and `\eqref{eqn:simultnonlinear}` (L990–998).
-/

public section

namespace Papers.arxiv_2101_04765

open PaperLib

/-! ### Section 1: Canonical Carrier, Decision Objective, and Language for `(CAT)` -/

section CarrierAndLanguage

/-- Canonical decision instance of the Combined Aggregate Rating `(CAT)` model: object count
`numObjects`, integer rating range `ratingRange`, cardinal rating profile `ratings`, ordinal
ranking profile `rankings`, and rational threshold `thresholdNum / thresholdDen`. -/
structure CATInstance where
  /-- Number of evaluated objects $n$. -/
  numObjects : ℕ
  /-- Upper bound / range $R = u - \ell$ of the rating scale. -/
  ratingRange : ℕ
  /-- Profile of incomplete integer-valued cardinal ratings over `Fin numObjects`. -/
  ratings : List (Fin numObjects → Option ℕ)
  /-- Profile of incomplete ordinal rankings over `Fin numObjects`. -/
  rankings : List (Fin numObjects → Option ℕ)
  /-- Rational decision threshold numerator. -/
  thresholdNum : ℕ
  /-- Rational decision threshold denominator. -/
  thresholdDen : ℕ
  deriving DecidableEq

/-- Extensionality for `CATInstance`. -/
@[ext] theorem CATInstance.ext {I₁ I₂ : CATInstance}
    (hn : I₁.numObjects = I₂.numObjects) (hR : I₁.ratingRange = I₂.ratingRange)
    (ha : HEq I₁.ratings I₂.ratings) (hb : HEq I₁.rankings I₂.rankings)
    (hp : I₁.thresholdNum = I₂.thresholdNum) (hq : I₁.thresholdDen = I₂.thresholdDen) :
    I₁ = I₂ := by
  cases I₁; cases I₂
  simp only at hn hR ha hb hp hq
  subst hn hR hp hq
  cases ha; cases hb
  rfl

/-- Casts an incomplete integer-valued cardinal rating `a : Fin n → Option ℕ` to
`Fin n → Option ℝ`. -/
def catOptNatToReal {n : ℕ} (a : Fin n → Option ℕ) : Fin n → Option ℝ :=
  fun i ↦ (a i).map Nat.cast

/-- Unapplied definitional equality for `catOptNatToReal`. -/
lemma catOptNatToReal_def {n : ℕ} (a : Fin n → Option ℕ) :
    catOptNatToReal a = fun i ↦ (a i).map Nat.cast := by
  funext i; rw [catOptNatToReal]

/-- Evaluation formula for `catOptNatToReal`. -/
@[simp, grind =]
lemma catOptNatToReal_apply {n : ℕ} (a : Fin n → Option ℕ) (i : Fin n) :
    catOptNatToReal a i = (a i).map Nat.cast := by
  rw [catOptNatToReal_def]

/-- Total `(CAT)` objective for `I : CATInstance` evaluated at a complete real score vector
`x : Fin I.numObjects → ℝ`. -/
noncomputable def catDecisionObj (I : CATInstance) (x : Fin I.numObjects → ℝ) : ℝ :=
  (I.ratings.map fun a ↦
    SocialChoice.npckDist (I.ratingRange : ℝ) (catOptNatToReal a) (fun i ↦ some (x i))).sum +
  (I.rankings.map fun b ↦
    SocialChoice.npksDist b (fun i ↦ some (scoreRank x i))).sum

/-- Unapplied definitional equality for `catDecisionObj`. -/
lemma catDecisionObj_def (I : CATInstance) :
    catDecisionObj I = fun x ↦
      (I.ratings.map fun a ↦
        SocialChoice.npckDist (I.ratingRange : ℝ) (catOptNatToReal a) (fun i ↦ some (x i))).sum +
      (I.rankings.map fun b ↦
        SocialChoice.npksDist b (fun i ↦ some (scoreRank x i))).sum := by
  funext x; rw [catDecisionObj]

/-- Evaluation formula for `catDecisionObj`. -/
@[simp]
lemma catDecisionObj_apply (I : CATInstance) (x : Fin I.numObjects → ℝ) :
    catDecisionObj I x =
      (I.ratings.map fun a ↦
        SocialChoice.npckDist (I.ratingRange : ℝ) (catOptNatToReal a) (fun i ↦ some (x i))).sum +
      (I.rankings.map fun b ↦
        SocialChoice.npksDist b (fun i ↦ some (scoreRank x i))).sum := by
  rw [catDecisionObj_def]

/-- Nonnegativity of `catDecisionObj`. -/
theorem catDecisionObj_nonneg (I : CATInstance) (x : Fin I.numObjects → ℝ) :
    0 ≤ catDecisionObj I x := by
  rw [catDecisionObj_apply]
  refine add_nonneg (List.sum_nonneg fun y hy ↦ ?_) (List.sum_nonneg fun y hy ↦ ?_)
  · rcases List.mem_map.mp hy with ⟨a, _, rfl⟩
    exact SocialChoice.npckDist_nonneg _ _ _
  · rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
    exact SocialChoice.npksDist_nonneg _ _

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ k : Fin L.length, f L[k] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ (fun k : Fin (xs.length + 1) ↦ f (x :: xs)[k])

/-- Exact equality between `catDecisionObj` and `catObjective` whenever `I.ratings` and
`I.rankings` have equal length. -/
theorem catDecisionObj_eq_catObjective (I : CATInstance)
    (h : I.ratings.length = I.rankings.length) (x : Fin I.numObjects → ℝ) :
    catDecisionObj I x =
      catObjective (I.ratingRange : ℝ)
        (fun k : Fin I.ratings.length ↦ catOptNatToReal I.ratings[k])
        (fun k : Fin I.ratings.length ↦ I.rankings[Fin.cast h k]) x := by
  rw [catDecisionObj_apply, catObjective_apply, list_map_sum_eq_fin_sum,
    list_map_sum_eq_fin_sum]
  congr 1
  exact (Equiv.sum_comp (finCongr h)
    fun k : Fin I.rankings.length ↦
      SocialChoice.npksDist I.rankings[k] (fun i ↦ some (scoreRank x i))).symm

/-- Shift invariance of `catDecisionObj`: adding any constant `c : ℝ` to every coordinate of
`x` leaves both all NPCK separation-gap distances and the induced complete ranking `scoreRank x`
unchanged, justifying fixing `[ℓ, u]` to `[0, R]` (`R = u - ℓ`). -/
theorem catDecisionObj_add_const (I : CATInstance) (x : Fin I.numObjects → ℝ) (c : ℝ) :
    catDecisionObj I (fun i ↦ x i + c) = catDecisionObj I x := by
  rw [catDecisionObj_apply, catDecisionObj_apply]
  congr 1
  · congr 1
    refine List.map_congr_left fun a _ ↦ ?_
    rw [SocialChoice.npckDist_def, SocialChoice.npckDist_def,
      SocialChoice.commonDomain_some_right, SocialChoice.commonDomain_some_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SocialChoice.separationGap_some, SocialChoice.separationGap_some]
    ring_nf
  · simp [scoreRank_apply]

/-- The canonical `(CAT)` decision language: well-formed instances (`0 < thresholdDen`,
`0 < ratingRange`, equal cardinal and ordinal profile counts) admitting a bounded integer score
vector `x : Fin I.numObjects → ℤ` with `0 ≤ x i ≤ I.ratingRange` achieving `(CAT)` objective at
most `thresholdNum / thresholdDen`. -/
def catLanguage : Set CATInstance :=
  {I | 0 < I.thresholdDen ∧ 0 < I.ratingRange ∧ I.ratings.length = I.rankings.length ∧
    ∃ x : Fin I.numObjects → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ I.ratingRange) ∧
      catDecisionObj I (fun i ↦ (x i : ℝ)) ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)}

/-- Definitional unfolding of `catLanguage`. -/
lemma catLanguage_def :
    catLanguage =
      {I : CATInstance | 0 < I.thresholdDen ∧ 0 < I.ratingRange ∧
        I.ratings.length = I.rankings.length ∧
        ∃ x : Fin I.numObjects → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ I.ratingRange) ∧
          catDecisionObj I (fun i ↦ (x i : ℝ)) ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)} := by
  rw [catLanguage]

/-- Membership characterization for `catLanguage`. -/
@[simp, grind =]
lemma mem_catLanguage_iff {I : CATInstance} :
    I ∈ catLanguage ↔ 0 < I.thresholdDen ∧ 0 < I.ratingRange ∧
      I.ratings.length = I.rankings.length ∧
      ∃ x : Fin I.numObjects → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ I.ratingRange) ∧
        catDecisionObj I (fun i ↦ (x i : ℝ)) ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ) := by
  rw [catLanguage_def]; exact Iff.rfl

/-- Whenever every cardinal rating in `I.ratings` evaluates at most one object and `I.ratingRange`
provides at least `I.numObjects` integer levels (`I.numObjects ≤ I.ratingRange + 1`), bounded
integer feasibility in `catLanguage` coincides with unconstrained real-score feasibility. -/
theorem catLanguage_mem_iff_exists_real {I : CATInstance}
    (hsingle : ∀ a ∈ I.ratings, (SocialChoice.evalDomain a).card ≤ 1)
    (hR : I.numObjects ≤ I.ratingRange + 1) :
    I ∈ catLanguage ↔
      0 < I.thresholdDen ∧ 0 < I.ratingRange ∧ I.ratings.length = I.rankings.length ∧
        ∃ x : Fin I.numObjects → ℝ,
          catDecisionObj I x ≤ (I.thresholdNum : ℝ) / (I.thresholdDen : ℝ) := by
  have hratings_zero : ∀ x : Fin I.numObjects → ℝ,
      (I.ratings.map fun a ↦
        SocialChoice.npckDist (I.ratingRange : ℝ) (catOptNatToReal a)
          (fun i ↦ some (x i))).sum = 0 := by
    intro x
    refine List.sum_eq_zero fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    refine SocialChoice.npckDist_eq_zero_of_card_le_one _ ?_
    rw [SocialChoice.commonDomain_some_right]
    have hdom : SocialChoice.evalDomain (catOptNatToReal a) = SocialChoice.evalDomain a := by
      ext i
      simp [SocialChoice.mem_evalDomain_iff]
    rw [hdom]
    exact hsingle a ha
  let J : Computability.KemenyConsensusInstance :=
    ⟨I.numObjects, I.rankings, I.thresholdNum, I.thresholdDen⟩
  have hobj : ∀ x : Fin I.numObjects → ℝ,
      catDecisionObj I x = Computability.kemenyConsensusObj J (scoreRank x) := by
    intro x
    rw [catDecisionObj_apply, hratings_zero x, zero_add, Computability.kemenyConsensusObj_def]
  rw [mem_catLanguage_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hd, hpos, hlen, x, _, hx⟩
    exact ⟨hd, hpos, hlen, fun i ↦ (x i : ℝ), hx⟩
  · rintro ⟨hd, hpos, hlen, x, hx⟩
    refine ⟨hd, hpos, hlen, ?_⟩
    rw [hobj x] at hx
    obtain ⟨y, hy⟩ := Computability.exists_fin_rank_le_of_linearOrder J
      ((I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)) ⟨scoreRank x, hx⟩
    let z : Fin I.numObjects → ℤ := fun i ↦ ((I.numObjects - 1 : ℕ) : ℤ) - (y i).1
    refine ⟨z, fun i ↦ ?_, ?_⟩
    · have hi_pos : 0 < I.numObjects := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hy_lt : (y i).1 < I.numObjects := (y i).isLt
      dsimp only [z]
      constructor <;> omega
    · rw [hobj (fun i ↦ (z i : ℝ))]
      have hlt : ∀ i j : Fin I.numObjects,
          scoreRank (fun k ↦ (z k : ℝ)) i < scoreRank (fun k ↦ (z k : ℝ)) j ↔ y i < y j := by
        intro i j
        rw [scoreRank_lt_iff_gt]
        dsimp only [z]
        rw [Fin.lt_def]
        constructor <;> intro h
        · have h' : ((I.numObjects - 1 : ℕ) : ℝ) - ((y j).1 : ℝ) <
              ((I.numObjects - 1 : ℕ) : ℝ) - ((y i).1 : ℝ) := by
            simpa [Int.cast_sub, Int.cast_natCast] using h
          have hij : ((y i).1 : ℝ) < ((y j).1 : ℝ) := by linarith
          exact_mod_cast hij
        · have hij : ((y i).1 : ℝ) < ((y j).1 : ℝ) := by exact_mod_cast h
          have h' : ((I.numObjects - 1 : ℕ) : ℝ) - ((y j).1 : ℝ) <
              ((I.numObjects - 1 : ℕ) : ℝ) - ((y i).1 : ℝ) := by linarith
          simpa [Int.cast_sub, Int.cast_natCast] using h'
      rwa [Computability.kemenyConsensusObj_eq_of_lt_iff J (scoreRank (fun k ↦ (z k : ℝ))) y hlt]

end CarrierAndLanguage

/-! ### Section 2: Unary List Encoding and Injectivity -/

section Encoding

namespace CATInstance

/-- Flattened natural-number list representation of `I : CATInstance`:
`numObjects :: ratingRange :: ratings.length :: rankings.length :: thresholdNum :: thresholdDen ::
  (encodedRatings ++ encodedRankings)`, where each optional entry is encoded as `0` (`none`) or
`k + 1` (`some k`). -/
def toNatList (I : CATInstance) : List ℕ :=
  I.numObjects :: I.ratingRange :: I.ratings.length :: I.rankings.length ::
    I.thresholdNum :: I.thresholdDen ::
    ((I.ratings.flatMap fun a ↦
        (List.finRange I.numObjects).map fun i ↦ Option.elim (a i) 0 Nat.succ) ++
      (I.rankings.flatMap fun b ↦
        (List.finRange I.numObjects).map fun i ↦ Option.elim (b i) 0 Nat.succ))

/-- Unapplied definitional equality for `CATInstance.toNatList`. -/
lemma toNatList_def (I : CATInstance) :
    I.toNatList =
      I.numObjects :: I.ratingRange :: I.ratings.length :: I.rankings.length ::
        I.thresholdNum :: I.thresholdDen ::
        ((I.ratings.flatMap fun a ↦
            (List.finRange I.numObjects).map fun i ↦ Option.elim (a i) 0 Nat.succ) ++
          (I.rankings.flatMap fun b ↦
            (List.finRange I.numObjects).map fun i ↦ Option.elim (b i) 0 Nat.succ)) := by
  rw [toNatList]

/-- Exact entry count of `I.toNatList`. -/
@[simp, grind =]
lemma length_toNatList (I : CATInstance) :
    I.toNatList.length =
      6 + I.ratings.length * I.numObjects + I.rankings.length * I.numObjects := by
  rw [toNatList_def]
  simp only [List.length_cons, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private lemma getElem?_flatMap_const_cat {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_cat hf as k j hj

private lemma option_elim_succ_inj :
    Function.Injective (fun o : Option ℕ ↦ Option.elim o 0 Nat.succ)
  | none, none, _ => rfl
  | none, some _, h => by simp only [Option.elim_none, Option.elim_some] at h; omega
  | some _, none, h => by simp only [Option.elim_some, Option.elim_none] at h; omega
  | some a, some b, h => by
    simp only [Option.elim_some] at h
    exact congrArg some (Nat.succ.inj h)

private lemma list_fun_eq_of_flatMap_eq {n : ℕ} {L₁ L₂ : List (Fin n → Option ℕ)}
    (hlen : L₁.length = L₂.length)
    (hflat :
      (L₁.flatMap fun a ↦ (List.finRange n).map fun i ↦ Option.elim (a i) 0 Nat.succ) =
      (L₂.flatMap fun a ↦ (List.finRange n).map fun i ↦ Option.elim (a i) 0 Nat.succ)) :
    L₁ = L₂ := by
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  funext i
  let row : (Fin n → Option ℕ) → List ℕ :=
    fun a ↦ (List.finRange n).map fun k ↦ Option.elim (a k) 0 Nat.succ
  have hrow_len : ∀ a, (row a).length = n := fun _ ↦ by simp [row]
  have hget₁ := getElem?_flatMap_const_cat hrow_len L₁ j i.1 i.2
  have hget₂ := getElem?_flatMap_const_cat hrow_len L₂ j i.1 i.2
  change (L₁.flatMap row)[j * n + i.1]? = _ at hget₁
  change (L₂.flatMap row)[j * n + i.1]? = _ at hget₂
  have hsome : some (Option.elim ((L₁[j]'hj₁) i) 0 Nat.succ) =
      some (Option.elim ((L₂[j]'hj₂) i) 0 Nat.succ) := by
    calc some (Option.elim ((L₁[j]'hj₁) i) 0 Nat.succ)
        = (L₁.flatMap row)[j * n + i.1]? := by
          rw [hget₁, List.getElem?_eq_getElem hj₁, Option.bind_some]
          simp [row, i.2]
      _ = (L₂.flatMap row)[j * n + i.1]? := by rw [hflat]
      _ = some (Option.elim ((L₂[j]'hj₂) i) 0 Nat.succ) := by
          rw [hget₂, List.getElem?_eq_getElem hj₂, Option.bind_some]
          simp [row, i.2]
  exact option_elim_succ_inj (Option.some.inj hsome)

/-- `CATInstance.toNatList` is injective on `CATInstance` (including when `numObjects = 0`). -/
theorem toNatList_injective : Function.Injective toNatList := by
  intro ⟨n₁, R₁, as₁, bs₁, p₁, q₁⟩ ⟨n₂, R₂, as₂, bs₂, p₂, q₂⟩ h
  simp only [toNatList_def, List.cons.injEq] at h
  obtain ⟨hn, hR, hlenA, hlenB, hp, hq, happ⟩ := h
  subst hn hR hp hq
  let row : (Fin n₁ → Option ℕ) → List ℕ :=
    fun a ↦ (List.finRange n₁).map fun i ↦ Option.elim (a i) 0 Nat.succ
  have hflatLen : (as₁.flatMap row).length = (as₂.flatMap row).length := by
    simp only [row, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul, hlenA]
  obtain ⟨hflatA, hflatB⟩ := List.append_inj happ hflatLen
  exact CATInstance.ext rfl rfl
    (heq_of_eq (list_fun_eq_of_flatMap_eq hlenA hflatA))
    (heq_of_eq (list_fun_eq_of_flatMap_eq hlenB hflatB))
    rfl rfl

end CATInstance

/-- Canonical prefix-free unary bit-string encoding of `I : CATInstance` via
`Computability.encodeUnaryNatList I.toNatList`. -/
def encodeCAT (I : CATInstance) : List Bool :=
  Computability.encodeUnaryNatList I.toNatList

/-- Unapplied definitional equality for `encodeCAT`. -/
lemma encodeCAT_def (I : CATInstance) :
    encodeCAT I = Computability.encodeUnaryNatList I.toNatList := by
  rw [encodeCAT]

/-- Exact bit-length of `encodeCAT I`. -/
@[simp, grind =]
lemma length_encodeCAT (I : CATInstance) :
    (encodeCAT I).length =
      6 + I.ratings.length * I.numObjects + I.rankings.length * I.numObjects +
        I.toNatList.sum := by
  rw [encodeCAT_def, Computability.length_encodeUnaryNatList, CATInstance.length_toNatList]

/-- `encodeCAT` is injective on `CATInstance`. -/
theorem encodeCAT_injective : Function.Injective encodeCAT :=
  Computability.encodeUnaryNatList_injective.comp CATInstance.toNatList_injective

end Encoding

/-! ### Section 3: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positive `(CAT)` witness: two objects, rating range `2`, agreeing cardinal rating
`[some 2, some 0]` and ordinal preference `0 ≺ 1`, and threshold `0 / 1`. -/
def yesWitnessCAT : CATInstance :=
  ⟨2, 2, [fun i ↦ if i.1 = 0 then some 2 else some 0],
    [Computability.pairPartialRanking 2 0 1], 0, 1⟩

/-- Definitional unfolding of `yesWitnessCAT`. -/
lemma yesWitnessCAT_def :
    yesWitnessCAT =
      ⟨2, 2, [fun i ↦ if i.1 = 0 then some 2 else some 0],
        [Computability.pairPartialRanking 2 0 1], 0, 1⟩ := by
  rw [yesWitnessCAT]

/-- Concrete negative `(CAT)` witness: two objects, rating range `2`, opposite ratings and
contradictory pairwise rankings `0 ≺ 1` and `1 ≺ 0`, with threshold `1 / 2`. -/
def noWitnessCAT : CATInstance :=
  ⟨2, 2,
    [fun i ↦ if i.1 = 0 then some 2 else some 0,
      fun i ↦ if i.1 = 0 then some 0 else some 2],
    [Computability.pairPartialRanking 2 0 1, Computability.pairPartialRanking 2 1 0], 1, 2⟩

/-- Definitional unfolding of `noWitnessCAT`. -/
lemma noWitnessCAT_def :
    noWitnessCAT =
      ⟨2, 2,
        [fun i ↦ if i.1 = 0 then some 2 else some 0,
          fun i ↦ if i.1 = 0 then some 0 else some 2],
        [Computability.pairPartialRanking 2 0 1,
          Computability.pairPartialRanking 2 1 0], 1, 2⟩ := by
  rw [noWitnessCAT]

/-- `yesWitnessCAT` belongs to `catLanguage`. -/
theorem yesWitnessCAT_mem : yesWitnessCAT ∈ catLanguage := by
  rw [mem_catLanguage_iff, yesWitnessCAT_def]
  refine ⟨by decide, by decide, rfl, fun i ↦ if i.1 = 0 then 2 else 0, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> decide
  · rw [catDecisionObj_apply]
    dsimp only
    have hrat :
        catOptNatToReal (fun i : Fin 2 ↦ if i.1 = 0 then some 2 else some 0) =
          fun i : Fin 2 ↦ some ((if i.1 = 0 then (2 : ℤ) else 0 : ℤ) : ℝ) := by
      funext i
      fin_cases i <;> simp
    have hlt :
        scoreRank (fun i : Fin 2 ↦ ((if i.1 = 0 then (2 : ℤ) else 0 : ℤ) : ℝ)) ⟨0, by decide⟩ <
          scoreRank (fun i : Fin 2 ↦ ((if i.1 = 0 then (2 : ℤ) else 0 : ℤ) : ℝ))
            ⟨1, by decide⟩ :=
      scoreRank_lt_of_gt (by norm_num : ((0 : ℤ) : ℝ) < ((2 : ℤ) : ℝ))
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hrat,
      SocialChoice.npckDist_self, zero_add]
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Computability.npksDist_pairPartialRanking_eq (by decide : 0 < 2) (by decide : 1 < 2)
        (by decide : 0 ≠ 1)]
    simp only [hlt, ↓reduceIte]
    norm_num

/-- `noWitnessCAT` does not belong to `catLanguage`. -/
theorem noWitnessCAT_not_mem : noWitnessCAT ∉ catLanguage := by
  rw [mem_catLanguage_iff, noWitnessCAT_def]
  rintro ⟨_, _, _, x, _, hx⟩
  rw [catDecisionObj_apply] at hx
  dsimp only at hx
  have hrat_nonneg : 0 ≤
      ([fun i : Fin 2 ↦ if i.1 = 0 then some 2 else some 0,
        fun i : Fin 2 ↦ if i.1 = 0 then some 0 else some 2].map fun a ↦
          SocialChoice.npckDist (2 : ℝ) (catOptNatToReal a)
            (fun i ↦ some ((x i : ℤ) : ℝ))).sum := by
    refine List.sum_nonneg fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    exact SocialChoice.npckDist_nonneg _ _ _
  have hrank_le :
      ([Computability.pairPartialRanking 2 0 1,
        Computability.pairPartialRanking 2 1 0].map fun b ↦
          SocialChoice.npksDist b (fun i ↦ some (scoreRank (fun k ↦ (x k : ℝ)) i))).sum ≤
        ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) :=
    le_trans (le_add_of_nonneg_left hrat_nonneg) hx
  rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil,
    add_zero,
    Computability.npksDist_pairPartialRanking_eq (by decide : 0 < 2) (by decide : 1 < 2)
      (by decide : 0 ≠ 1),
    Computability.npksDist_pairPartialRanking_eq (by decide : 1 < 2) (by decide : 0 < 2)
      (by decide : 1 ≠ 0)] at hrank_le
  split_ifs at hrank_le <;> first | (norm_num at hrank_le; done) | omega

/-- Non-vacuity: `catLanguage` contains concrete yes- and no-instances. -/
theorem exists_mem_and_not_mem_catLanguage :
    ∃ I₁ I₂ : CATInstance, I₁ ∈ catLanguage ∧ I₂ ∉ catLanguage :=
  ⟨yesWitnessCAT, noWitnessCAT, yesWitnessCAT_mem, noWitnessCAT_not_mem⟩

end Witnesses

/-! ### Section 4: Karp Reduction from Kemeny Consensus and Strong $\mathrm{NP}$-Hardness -/

section Reduction

/-- Incomplete rating over `Fin n` evaluating only object `0` with score `0` (when `0 < n`) and
leaving all other objects unevaluated (`none`). -/
def singleObjectRating (n : ℕ) : Fin n → Option ℕ :=
  fun i ↦ if i.1 = 0 then some 0 else none

/-- Unapplied definitional equality for `singleObjectRating`. -/
lemma singleObjectRating_def (n : ℕ) :
    singleObjectRating n = fun i ↦ if i.1 = 0 then some 0 else none := by
  funext i; rw [singleObjectRating]

/-- Evaluation formula for `singleObjectRating`. -/
@[simp, grind =]
lemma singleObjectRating_apply (n : ℕ) (i : Fin n) :
    singleObjectRating n i = if i.1 = 0 then some 0 else none := by
  rw [singleObjectRating_def]

/-- Since `singleObjectRating n` evaluates at most one object, its Normalized Projected
Cook–Kress distance to any complete rating `x` vanishes identically. -/
theorem npckDist_singleObjectRating_eq_zero (n : ℕ) (R : ℝ) (x : Fin n → ℝ) :
    SocialChoice.npckDist R (catOptNatToReal (singleObjectRating n)) (fun i ↦ some (x i)) = 0 := by
  refine SocialChoice.npckDist_eq_zero_of_card_le_one R ?_
  rw [SocialChoice.commonDomain_some_right]
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  simp only [SocialChoice.mem_evalDomain_iff, catOptNatToReal_apply, Option.isSome_map,
    singleObjectRating_apply] at hi hj
  have hi0 : i.1 = 0 := by by_contra h; simp [h] at hi
  have hj0 : j.1 = 0 := by by_contra h; simp [h] at hj
  exact Fin.ext (hi0.trans hj0.symm)

/-- Polynomial-time Karp reduction from `kemenyConsensusLanguage` to `catLanguage`: keeps
`numObjects`, `rankings`, `thresholdNum`, and `thresholdDen` unchanged, sets `ratingRange` to
`max 1 I.numObjects`, and attaches `I.rankings.length` copies of `singleObjectRating I.numObjects`.
-/
@[expose] def kemenyConsensusToCAT (I : Computability.KemenyConsensusInstance) : CATInstance where
  numObjects := I.numObjects
  ratingRange := max 1 I.numObjects
  ratings := List.replicate I.rankings.length (singleObjectRating I.numObjects)
  rankings := I.rankings
  thresholdNum := I.thresholdNum
  thresholdDen := I.thresholdDen

/-- Definitional unfolding of `kemenyConsensusToCAT`. -/
lemma kemenyConsensusToCAT_def (I : Computability.KemenyConsensusInstance) :
    kemenyConsensusToCAT I =
      ⟨I.numObjects, max 1 I.numObjects,
        List.replicate I.rankings.length (singleObjectRating I.numObjects),
        I.rankings, I.thresholdNum, I.thresholdDen⟩ := by
  rfl

private lemma catDecisionObj_mk_singleObjectRating (I : Computability.KemenyConsensusInstance)
    (R : ℕ) (x : Fin I.numObjects → ℝ) :
    catDecisionObj
        ⟨I.numObjects, R,
          List.replicate I.rankings.length (singleObjectRating I.numObjects),
          I.rankings, I.thresholdNum, I.thresholdDen⟩ x =
      Computability.kemenyConsensusObj I (scoreRank x) := by
  rw [catDecisionObj_apply, Computability.kemenyConsensusObj_def]
  dsimp only
  have hzero :
      ((List.replicate I.rankings.length (singleObjectRating I.numObjects)).map fun a ↦
        SocialChoice.npckDist (R : ℝ) (catOptNatToReal a)
          (fun i ↦ some (x i))).sum = 0 := by
    refine List.sum_eq_zero fun y hy ↦ ?_
    rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
    rw [(List.mem_replicate.mp ha).2]
    exact npckDist_singleObjectRating_eq_zero _ _ _
  rw [hzero, zero_add]

/-- Exact equality between the `(CAT)` decision objective on `kemenyConsensusToCAT I` at `x` and
the Kemeny Consensus objective on `I` at `scoreRank x`. -/
theorem catDecisionObj_kemenyConsensusToCAT (I : Computability.KemenyConsensusInstance)
    (x : Fin I.numObjects → ℝ) :
    catDecisionObj (kemenyConsensusToCAT I) x =
      Computability.kemenyConsensusObj I (scoreRank x) :=
  catDecisionObj_mk_singleObjectRating I (max 1 I.numObjects) x

/-- Exact soundness and completeness of `kemenyConsensusToCAT`:
`kemenyConsensusToCAT I ∈ catLanguage` if and only if
`I ∈ Computability.kemenyConsensusLanguage`. -/
theorem kemenyConsensusToCAT_mem_iff (I : Computability.KemenyConsensusInstance) :
    kemenyConsensusToCAT I ∈ catLanguage ↔ I ∈ Computability.kemenyConsensusLanguage := by
  have hcat_eq :
      (kemenyConsensusToCAT I ∈ catLanguage) ↔
        ((⟨I.numObjects, max 1 I.numObjects,
          List.replicate I.rankings.length (singleObjectRating I.numObjects),
          I.rankings, I.thresholdNum, I.thresholdDen⟩ : CATInstance) ∈ catLanguage) := by
    rw [kemenyConsensusToCAT_def]
  rw [hcat_eq, mem_catLanguage_iff, Computability.mem_kemenyConsensusLanguage_iff]
  dsimp only
  constructor
  · rintro ⟨hd, _, _, x, _, hx⟩
    refine ⟨hd, ?_⟩
    rw [catDecisionObj_mk_singleObjectRating] at hx
    exact Computability.exists_fin_rank_le_of_linearOrder I
      ((I.thresholdNum : ℝ) / (I.thresholdDen : ℝ)) ⟨scoreRank (fun i ↦ (x i : ℝ)), hx⟩
  · rintro ⟨hd, y, hy⟩
    refine ⟨hd, by omega, by simp, ?_⟩
    let x : Fin I.numObjects → ℤ := fun i ↦ (I.numObjects : ℤ) - (y i).1
    refine ⟨x, fun i ↦ ?_, ?_⟩
    · have hy_lt : (y i).1 < I.numObjects := (y i).isLt
      dsimp only [x]
      constructor <;> omega
    · rw [catDecisionObj_mk_singleObjectRating]
      have hlt : ∀ i j : Fin I.numObjects,
          scoreRank (fun k ↦ (x k : ℝ)) i < scoreRank (fun k ↦ (x k : ℝ)) j ↔ y i < y j := by
        intro i j
        rw [scoreRank_lt_iff_gt]
        dsimp only [x]
        rw [Fin.lt_def]
        constructor <;> intro h
        · have h' : (I.numObjects : ℝ) - ((y j).1 : ℝ) <
              (I.numObjects : ℝ) - ((y i).1 : ℝ) := by
            simpa [Int.cast_sub, Int.cast_natCast] using h
          have hij : ((y i).1 : ℝ) < ((y j).1 : ℝ) := by linarith
          exact_mod_cast hij
        · have hij : ((y i).1 : ℝ) < ((y j).1 : ℝ) := by exact_mod_cast h
          have h' : (I.numObjects : ℝ) - ((y j).1 : ℝ) <
              (I.numObjects : ℝ) - ((y i).1 : ℝ) := by linarith
          simpa [Int.cast_sub, Int.cast_natCast] using h'
      rwa [Computability.kemenyConsensusObj_eq_of_lt_iff I (scoreRank (fun k ↦ (x k : ℝ))) y hlt]

section PolyTimeReduction

open Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma flatMap_finRange_eq_range_cat {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma flatMap_replicate_eq_range_cat {α : Type*} (m : ℕ) (a : α) (f : α → List Bool) :
    (List.replicate m a).flatMap f = (List.range m).flatMap (fun _ ↦ f a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', List.flatMap_append, List.flatMap_singleton, ih,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]

private lemma flatMap_eq_range_getD_cat (L : List ℕ) (g : ℕ → List Bool) :
    L.flatMap g = (List.range L.length).flatMap fun idx ↦ g (L.getD idx 0) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map, List.getD_cons_zero]
    have htail : xs.flatMap g =
        (List.range xs.length).flatMap fun idx ↦ g ((x :: xs).getD (idx + 1) 0) := by
      rw [ih]
      refine List.flatMap_congr fun idx _ ↦ ?_
      simp [List.getD_eq_getElem?_getD]
    exact congrArg (g x ++ ·) htail

/-- `kemenyConsensusToCAT` is computable in polynomial time from
`Computability.encodeKemenyConsensus` to `encodeCAT`. -/
theorem computableInPolyTime_kemenyConsensusToCAT :
    ComputableInPolyTime Computability.encodeKemenyConsensus encodeCAT kemenyConsensusToCAT := by
  let enc := Computability.encodeKemenyConsensus
  let enc1 := Computability.encodeProdList enc Computability.unaryUnit
  let enc2 := Computability.encodeProdList enc1 Computability.unaryUnit
  have hn : ComputableInPolyTime enc Computability.unaryUnit
      Computability.KemenyConsensusInstance.numObjects :=
    Computability.computableInPolyTime_numObjects_kemenyConsensus
  have hm : ComputableInPolyTime enc Computability.unaryUnit
      (fun I : Computability.KemenyConsensusInstance ↦ I.rankings.length) :=
    Computability.computableInPolyTime_numRankings_kemenyConsensus
  have hp : ComputableInPolyTime enc Computability.unaryUnit
      Computability.KemenyConsensusInstance.thresholdNum :=
    Computability.computableInPolyTime_thresholdNum_kemenyConsensus
  have hq : ComputableInPolyTime enc Computability.unaryUnit
      Computability.KemenyConsensusInstance.thresholdDen :=
    Computability.computableInPolyTime_thresholdDen_kemenyConsensus
  have hR : ComputableInPolyTime enc Computability.unaryUnit
      (fun I : Computability.KemenyConsensusInstance ↦
        if decide (I.numObjects = 0) then 1 else I.numObjects) :=
    ComputableInPolyTime.ite (peq hn (pconst 0)) (pconst 1) hn
  have hHdr : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : Computability.KemenyConsensusInstance ↦
        Computability.encodeUnaryNat I.numObjects ++
          Computability.encodeUnaryNat (if decide (I.numObjects = 0) then 1 else I.numObjects) ++
          Computability.encodeUnaryNat I.rankings.length ++
          Computability.encodeUnaryNat I.rankings.length ++
          Computability.encodeUnaryNat I.thresholdNum ++
          Computability.encodeUnaryNat I.thresholdDen) :=
    papp (papp (papp (papp (papp
      (hn.comp Computability.computableInPolyTime_encodeUnaryNat)
      (hR.comp Computability.computableInPolyTime_encodeUnaryNat))
      (hm.comp Computability.computableInPolyTime_encodeUnaryNat))
      (hm.comp Computability.computableInPolyTime_encodeUnaryNat))
      (hp.comp Computability.computableInPolyTime_encodeUnaryNat))
      (hq.comp Computability.computableInPolyTime_encodeUnaryNat)
  have hRatCell : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (Computability.KemenyConsensusInstance × ℕ) × ℕ ↦
        if decide (q.2 = 0) then Computability.encodeUnaryNat 1
        else Computability.encodeUnaryNat 0) :=
    ComputableInPolyTime.ite (peq psnd (pconst 0))
      (pconst (Computability.encodeUnaryNat 1))
      (pconst (Computability.encodeUnaryNat 0))
  have hRatRow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : Computability.KemenyConsensusInstance × ℕ ↦
        (List.range p.1.numObjects).flatMap fun i ↦
          if decide (i = 0) then Computability.encodeUnaryNat 1
          else Computability.encodeUnaryNat 0) :=
    (pfst.comp hn).build_flatMap_bool hRatCell
  have hRatings : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : Computability.KemenyConsensusInstance ↦
        (List.range I.rankings.length).flatMap fun _ ↦
          (List.range I.numObjects).flatMap fun i ↦
            if decide (i = 0) then Computability.encodeUnaryNat 1
            else Computability.encodeUnaryNat 0) :=
    hm.build_flatMap_bool hRatRow
  have hRankCell : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : Computability.KemenyConsensusInstance × ℕ ↦
        Computability.encodeUnaryNat (p.1.toNatList.getD (4 + p.2) 0)) :=
    ((pfst.prodMk (padd (pconst 4) psnd)).comp
      Computability.computableInPolyTime_toNatList_getD_kemenyConsensus).comp
      Computability.computableInPolyTime_encodeUnaryNat
  have hRankings : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun I : Computability.KemenyConsensusInstance ↦
        (List.range (I.rankings.length * I.numObjects)).flatMap fun idx ↦
          Computability.encodeUnaryNat (I.toNatList.getD (4 + idx) 0)) :=
    (pmul hm hn).build_flatMap_bool hRankCell
  refine (papp hHdr (papp hRatings hRankings)).of_encode_eq fun I ↦ ?_
  rw [encodeCAT_def, Computability.encodeUnaryNatList_def, CATInstance.toNatList_def,
    kemenyConsensusToCAT_def]
  dsimp only
  have hmax : max 1 I.numObjects = if decide (I.numObjects = 0) then 1 else I.numObjects := by
    by_cases h0 : I.numObjects = 0 <;> simp [h0]; omega
  simp only [List.flatMap_cons, List.flatMap_append, List.length_replicate, ← hmax,
    List.append_assoc]
  congr 7
  · rw [List.flatMap_assoc, flatMap_replicate_eq_range_cat]
    refine List.flatMap_congr fun _ _ ↦ ?_
    rw [List.flatMap_map]
    refine flatMap_finRange_eq_range_cat I.numObjects _ _ fun i ↦ ?_
    by_cases hi : i.1 = 0 <;> simp [singleObjectRating_apply, hi]
  · let flatR : List ℕ := I.rankings.flatMap fun b ↦
      (List.finRange I.numObjects).map fun i ↦ Option.elim (b i) 0 Nat.succ
    have hflatR_len : flatR.length = I.rankings.length * I.numObjects := by
      simp [flatR, List.length_flatMap, List.length_map, List.length_finRange,
        List.map_const', List.sum_replicate, smul_eq_mul]
    calc flatR.flatMap Computability.encodeUnaryNat
        = (List.range flatR.length).flatMap fun idx ↦
            Computability.encodeUnaryNat (flatR.getD idx 0) :=
          flatMap_eq_range_getD_cat flatR Computability.encodeUnaryNat
      _ = (List.range (I.rankings.length * I.numObjects)).flatMap fun idx ↦
            Computability.encodeUnaryNat (I.toNatList.getD (4 + idx) 0) := by
          rw [hflatR_len]
          refine List.flatMap_congr fun idx _ ↦ ?_
          congr 1
          rw [Computability.KemenyConsensusInstance.toNatList_def, Nat.add_comm 4 idx]
          change flatR.getD idx 0 =
            (I.numObjects :: I.rankings.length :: I.thresholdNum :: I.thresholdDen ::
              flatR).getD (idx + 4) 0
          simp [List.getD_eq_getElem?_getD]

end PolyTimeReduction

/-- Polynomial-time many-one (Karp) reduction from `Computability.kemenyConsensusLanguage` to
`catLanguage`. -/
theorem polyTimeManyOneReducible_kemenyConsensus_cat :
    Computability.PolyTimeManyOneReducible Computability.encodeKemenyConsensus encodeCAT
      Computability.kemenyConsensusLanguage catLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨kemenyConsensusToCAT, computableInPolyTime_kemenyConsensusToCAT,
      fun I ↦ (kemenyConsensusToCAT_mem_iff I).symm⟩

/-- Polynomial-time many-one (Karp) reduction from `Computability.threeSATLanguage` to
`catLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_cat :
    Computability.PolyTimeManyOneReducible Computability.encodeThreeSAT encodeCAT
      Computability.threeSATLanguage catLanguage :=
  Computability.polyTimeManyOneReducible_threeSAT_kemenyConsensus.trans
    polyTimeManyOneReducible_kemenyConsensus_cat

/-- `(CAT)` under the unary list encoding `encodeCAT` is unconditionally strongly
$\mathrm{NP}$-hard. -/
theorem catLanguage_isStronglyNPHard :
    Computability.IsStronglyNPHard encodeCAT catLanguage :=
  Computability.IsStronglyNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_cat

/-- `(CAT)` under `encodeCAT` is unconditionally $\mathrm{NP}$-hard. -/
theorem catLanguage_isNPHard :
    Computability.IsNPHard encodeCAT catLanguage :=
  Computability.isStronglyNPHard_iff.mp catLanguage_isStronglyNPHard

end Reduction

end Papers.arxiv_2101_04765

end
