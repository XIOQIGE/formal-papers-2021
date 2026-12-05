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

public import Papers.arxiv_2112_14416.BottomUpEnvelopes
public import Papers.arxiv_2112_14416.Pi01ApproxClass
public import Papers.arxiv_2112_14416.GameCore

import TauCeti.Computability.RE

/-!
# Single-Sided and Kastergale Approximation Classes

Formalization of the uniformly $\Pi^0_1$ approximation classes for single-sided supermartingales
and kastergales, built directly on `Papers.arxiv_2112_14416.IsNondecreasingList` from
`GameCore.lean`:

1. **Rational box characterization of `IsNondecreasingList`**: `isNondecreasingList_ofFn_rat`,
   `exists_rat_pair_btwn`, `rePred_nondecreasingBox`, and `not_isNondecreasingList_iff_ratBox`.
2. **Single-sided approximation class (`singleSidedApproxClass`)**: uniformly $\Pi^0_1$
   characterization `isUniformPi01ApproxClass_singleSidedApproxClass`, closure under
   subsequences, positive scaling, and prefix shifting, stage-list membership
   `list_ofFn_sidedStageRat_mem_singleSidedApproxClass`, and the five `GameCore` class-predicate
   theorems.
3. **Kastergale approximation class (`kastergaleApproxClass`)**: equivalence with extending
   `OptExtends` chains (`mem_kastergaleApproxClass_of_optExtends`,
   `mem_kastergaleApproxClass_iff_exists_optExtends`), uniformly $\Pi^0_1$ characterization
   `isUniformPi01ApproxClass_kastergaleApproxClass`, closure properties, and the five `GameCore`
   class-predicate theorems.

## Main declarations

- `Papers.arxiv_2112_14416.isNondecreasingList_ofFn_rat`,
  `Papers.arxiv_2112_14416.rePred_nondecreasingBox`,
  `Papers.arxiv_2112_14416.not_isNondecreasingList_iff_ratBox`.
- `Papers.arxiv_2112_14416.singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.singleSidedApproxClass_of_sublist`,
  `Papers.arxiv_2112_14416.singleSidedApproxClass_const_mul`,
  `Papers.arxiv_2112_14416.singleSidedApproxClass_shift`,
  `Papers.arxiv_2112_14416.list_ofFn_sidedStageRat_mem_singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.isSupermartingaleClass_singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.isNondecreasingClass_singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.isHomogeneousClass_singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.isScaleClosedClass_singleSidedApproxClass`,
  `Papers.arxiv_2112_14416.isSubsequenceClosedClass_singleSidedApproxClass`.
- `Papers.arxiv_2112_14416.kastergaleApproxClass`,
  `Papers.arxiv_2112_14416.mem_kastergaleApproxClass_of_optExtends`,
  `Papers.arxiv_2112_14416.mem_kastergaleApproxClass_iff_exists_optExtends`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_kastergaleApproxClass`,
  `Papers.arxiv_2112_14416.kastergaleApproxClass_of_sublist`,
  `Papers.arxiv_2112_14416.kastergaleApproxClass_const_mul`,
  `Papers.arxiv_2112_14416.kastergaleApproxClass_shift`,
  `Papers.arxiv_2112_14416.isSupermartingaleClass_kastergaleApproxClass`,
  `Papers.arxiv_2112_14416.isNondecreasingClass_kastergaleApproxClass`,
  `Papers.arxiv_2112_14416.isHomogeneousClass_kastergaleApproxClass`,
  `Papers.arxiv_2112_14416.isScaleClosedClass_kastergaleApproxClass`,
  `Papers.arxiv_2112_14416.isSubsequenceClosedClass_kastergaleApproxClass`.

## Source correspondence

Corresponds to `generalizebetting3combine.tex`:
- Example 4.1 (`lines 31–37`, kastergale approximation class): `kastergaleApproxClass`,
  `mem_kastergaleApproxClass_iff_exists_optExtends`.
- Section `\label{singsecgen}` (`lines 59–98`, uniformly $\Pi^0_1$, nondecreasing,
  subsequence-closed, scale-closed, homogeneous classes):
  `isUniformPi01ApproxClass_singleSidedApproxClass`,
  `isUniformPi01ApproxClass_kastergaleApproxClass`, and the `GameCore` closure predicates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Rational box characterization of `IsNondecreasingList` -/

/-- Finite-stage `IsNondecreasingList` for any monotone sequence `f : ℕ → List Bool → ℚ`. -/
lemma isNondecreasingList_ofFn_rat {f : ℕ → List Bool → ℚ}
    (hmono : ∀ σ : List Bool, Monotone (fun r : ℕ ↦ f r σ)) (s : ℕ) :
    IsNondecreasingList (List.ofFn fun r : Fin (s + 1) ↦ fun σ ↦ (f r.1 σ : ℝ)) := by
  rw [isNondecreasingList_iff]
  intro i j hij hi hj σ
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn, Rat.cast_le]
  exact hmono σ hij

/-- Strict inequality `x < y` in `ℝ` admits strictly separated intermediate rationals `q₁ < q₀`.
-/
lemma exists_rat_pair_btwn {x y : ℝ} (h : x < y) :
    ∃ q₀ q₁ : ℚ, q₁ < q₀ ∧ (q₀ : ℝ) < y ∧ x < (q₁ : ℝ) := by
  obtain ⟨q₁, h₁, h₂⟩ := exists_rat_btwn h
  obtain ⟨q₀, h₃, h₄⟩ := exists_rat_btwn h₂
  exact ⟨q₀, q₁, Rat.cast_lt.mp h₃, h₄, h₁⟩

/-- Recursively enumerable family of rational open boxes witnessing violations of
`IsNondecreasingList`. -/
theorem rePred_nondecreasingBox :
    REPred (fun p : ℕ × RatBox (ℕ × List Bool) ↦
      ∃ w : (ℕ × ℕ) × List Bool × ℚ × ℚ,
        (w.1.1 ≤ w.1.2 ∧ w.1.2 ≤ p.1 ∧ w.2.2.2 < w.2.2.1) ∧
          p.2 = [((w.1.1, w.2.1), some w.2.2.1, none),
                 ((w.1.2, w.2.1), none, some w.2.2.2)]) := by
  let W := (ℕ × ℕ) × List Bool × ℚ × ℚ
  let Z := (ℕ × RatBox (ℕ × List Bool)) × W
  have hi : Computable (fun z : Z ↦ z.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hj : Computable (fun z : Z ↦ z.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hσ : Computable (fun z : Z ↦ z.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hq₀ : Computable (fun z : Z ↦ z.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hq₁ : Computable (fun z : Z ↦ z.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hij : ComputablePred (fun z : Z ↦ z.2.1.1 ≤ z.2.1.2) :=
    (Primrec.nat_le.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).computablePred
  have hjt : ComputablePred (fun z : Z ↦ z.2.1.2 ≤ z.1.1) :=
    (Primrec.nat_le.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.fst)).computablePred
  have hq : ComputablePred (fun z : Z ↦ z.2.2.2.2 < z.2.2.2.1) :=
    computablePred_rat_lt_of hq₁ hq₀
  have hb₀ : Computable (fun z : Z ↦
      (((z.2.1.1, z.2.2.1), some z.2.2.2.1, none) : RatBound (ℕ × List Bool))) :=
    (hi.pair hσ).pair ((Primrec.option_some.to_comp.comp hq₀).pair (Computable.const none))
  have hb₁ : Computable (fun z : Z ↦
      (((z.2.1.2, z.2.2.1), none, some z.2.2.2.2) : RatBound (ℕ × List Bool))) :=
    (hj.pair hσ).pair ((Computable.const none).pair (Primrec.option_some.to_comp.comp hq₁))
  have hbox : Computable (fun z : Z ↦
      [((z.2.1.1, z.2.2.1), some z.2.2.2.1, none),
       ((z.2.1.2, z.2.2.1), none, some z.2.2.2.2)]) :=
    Primrec.list_cons.to_comp.comp hb₀
      (Primrec.list_cons.to_comp.comp hb₁ (Computable.const []))
  exact rePred_exists
    (((hij.and (hjt.and hq)).and
      (computablePred_eq (Computable.snd.comp Computable.fst) hbox)).to_re)

/-- Exact characterization of `¬ IsNondecreasingList L` at horizon `t + 1` via rational open
boxes in `rePred_nondecreasingBox`. -/
theorem not_isNondecreasingList_iff_ratBox {t : ℕ} {L : List (List Bool → ℝ)}
    (hlen : L.length = t + 1) :
    ¬ IsNondecreasingList L ↔
      ∃ B : RatBox (ℕ × List Bool),
        (∃ w : (ℕ × ℕ) × List Bool × ℚ × ℚ,
          (w.1.1 ≤ w.1.2 ∧ w.1.2 ≤ t ∧ w.2.2.2 < w.2.2.1) ∧
            B = [((w.1.1, w.2.1), some w.2.2.1, none),
                 ((w.1.2, w.2.1), none, some w.2.2.2)]) ∧
          evalRatBox (approxAt L) B := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · rw [isNondecreasingList_iff] at hnot
    push Not at hnot
    obtain ⟨i, j, hij, hi, hj, σ, hlt⟩ := hnot
    obtain ⟨q₀, q₁, hq, hq₀, hq₁⟩ := exists_rat_pair_btwn hlt
    have hjt : j ≤ t := by omega
    refine ⟨_, ⟨((i, j), σ, q₀, q₁), ⟨hij, hjt, hq⟩, rfl⟩, ?_⟩
    simp [approxAt_of_lt hi, approxAt_of_lt hj, hq₀, hq₁]
  · rintro ⟨B, ⟨⟨⟨i, j⟩, σ, q₀, q₁⟩, ⟨hij, hjt, hq⟩, hB⟩, heval⟩ hnd
    subst hB
    dsimp only at hij hjt hq
    have hj : j < L.length := by omega
    have hi : i < L.length := by omega
    simp only [evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
      Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
      approxAt_of_lt hi, approxAt_of_lt hj] at heval
    have h1 : (q₀ : ℝ) < L[i] σ := heval.1 q₀ rfl
    have h2 : L[j] σ < (q₁ : ℝ) := heval.2 q₁ rfl
    have hqreal : (q₁ : ℝ) < (q₀ : ℝ) := Rat.cast_lt.mpr hq
    linarith [(isNondecreasingList_iff.mp hnd) i j hij hi hj σ]

/-! ### 2. Single-sided approximation class -/

/-- Uniformly $\Pi^0_1$ approximation class for `b`-single-sided supermartingales. -/
def singleSidedApproxClass (b : Bool) : Set (List (List Bool → ℝ)) :=
  {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M ∧ IsISided b M) ∧ IsNondecreasingList L}

/-- Definitional unfolding of `singleSidedApproxClass`. -/
lemma singleSidedApproxClass_def (b : Bool) :
    singleSidedApproxClass b =
      {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M ∧ IsISided b M) ∧
        IsNondecreasingList L} := by rfl

@[simp, grind =]
lemma mem_singleSidedApproxClass_iff {b : Bool} {L : List (List Bool → ℝ)} :
    L ∈ singleSidedApproxClass b ↔
      L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M ∧ IsISided b M) ∧ IsNondecreasingList L := by
  rfl

/-- `singleSidedApproxClass b` is a uniformly $\Pi^0_1$ approximation class. -/
theorem isUniformPi01ApproxClass_singleSidedApproxClass (b : Bool) :
    IsUniformPi01ApproxClass (singleSidedApproxClass b) := by
  let S₁ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × ℕ) × List Bool × ℚ × ℚ,
      (w.1.1 ≤ w.1.2 ∧ w.1.2 ≤ p.1 ∧ w.2.2.2 < w.2.2.1) ∧
        p.2 = [((w.1.1, w.2.1), some w.2.2.1, none), ((w.1.2, w.2.1), none, some w.2.2.2)]
  let S₂ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × List Bool) × ℚ × ℚ,
      (w.1.1 ≤ p.1 ∧ w.2.2 < w.2.1) ∧
        p.2 = [((w.1.1, w.1.2 ++ [!b]), some w.2.1, none),
               ((w.1.1, w.1.2 ++ [b]), none, some w.2.2)]
  have hS₂ : REPred S₂ := by
    let W := (ℕ × List Bool) × ℚ × ℚ
    let Z := (ℕ × RatBox (ℕ × List Bool)) × W
    have hi : Computable (fun z : Z ↦ z.2.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hσ : Computable (fun z : Z ↦ z.2.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.snd)
    have hq₀ : Computable (fun z : Z ↦ z.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hq₁ : Computable (fun z : Z ↦ z.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hit : ComputablePred (fun z : Z ↦ z.2.1.1 ≤ z.1.1) :=
      (Primrec.nat_le.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).computablePred
    have hq : ComputablePred (fun z : Z ↦ z.2.2.2 < z.2.2.1) :=
      computablePred_rat_lt_of hq₁ hq₀
    have hb₀ : Computable (fun z : Z ↦
        (((z.2.1.1, z.2.1.2 ++ [!b]), some z.2.2.1, none) : RatBound (ℕ × List Bool))) :=
      (hi.pair (Primrec.list_append.to_comp.comp hσ (Computable.const [!b]))).pair
        ((Primrec.option_some.to_comp.comp hq₀).pair (Computable.const none))
    have hb₁ : Computable (fun z : Z ↦
        (((z.2.1.1, z.2.1.2 ++ [b]), none, some z.2.2.2) : RatBound (ℕ × List Bool))) :=
      (hi.pair (Primrec.list_append.to_comp.comp hσ (Computable.const [b]))).pair
        ((Computable.const none).pair (Primrec.option_some.to_comp.comp hq₁))
    have hbox : Computable (fun z : Z ↦
        [((z.2.1.1, z.2.1.2 ++ [!b]), some z.2.2.1, none),
         ((z.2.1.1, z.2.1.2 ++ [b]), none, some z.2.2.2)]) :=
      Primrec.list_cons.to_comp.comp hb₀
        (Primrec.list_cons.to_comp.comp hb₁ (Computable.const []))
    exact rePred_exists
      (((hit.and hq).and (computablePred_eq (Computable.snd.comp Computable.fst) hbox)).to_re)
  have hcls := isUniformPi01ApproxClass_supermartingaleApproxSet.inter_compl_ratBox
    (rePred_or rePred_nondecreasingBox hS₂)
  have heq : {L ∈ supermartingaleApproxSet | ∀ t : ℕ, L.length = t + 1 →
      ∀ B : RatBox (ℕ × List Bool), S₁ (t, B) ∨ S₂ (t, B) → ¬ evalRatBox (approxAt L) B} =
      singleSidedApproxClass b := by
    ext L
    simp only [mem_supermartingaleApproxSet_iff, mem_singleSidedApproxClass_iff]
    refine ⟨fun ⟨⟨hne, hsm⟩, hforb⟩ ↦ ?_, fun ⟨hne, hsms, hnd⟩ ↦ ⟨⟨hne, fun M hM ↦ (hsms M hM).1⟩,
        fun t hlen B hB heval ↦ ?_⟩⟩
    · obtain ⟨t, ht⟩ : ∃ t, L.length = t + 1 :=
        Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
      have hnd : IsNondecreasingList L := by
        by_contra hnot
        obtain ⟨B, hSB, heB⟩ := (not_isNondecreasingList_iff_ratBox ht).mp hnot
        exact hforb t ht B (Or.inl hSB) heB
      have hs : ∀ M ∈ L, IsISided b M := fun M hM ↦ isISided_iff.mpr fun σ ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
        by_contra! hlt
        obtain ⟨q₀, q₁, hq, hq₀, hq₁⟩ := exists_rat_pair_btwn hlt
        have hit : i ≤ t := by omega
        refine hforb t ht _ (Or.inr ⟨((i, σ), q₀, q₁), ⟨hit, hq⟩, rfl⟩) ?_
        simp [approxAt_of_lt hi, hq₀, hq₁]
      exact ⟨hne, fun M hM ↦ ⟨hsm M hM, hs M hM⟩, hnd⟩
    · rcases hB with hS₁ | ⟨⟨⟨i, σ⟩, q₀, q₁⟩, ⟨hit, hq⟩, hB⟩
      · exact (not_isNondecreasingList_iff_ratBox hlen).mpr ⟨B, hS₁, heval⟩ hnd
      · subst hB
        dsimp only at hit hq
        have hi : i < L.length := by omega
        simp only [evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
          Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
          approxAt_of_lt hi] at heval
        have hs := isISided_iff.mp (hsms L[i] (List.getElem_mem hi)).2 σ
        have h1 : (q₀ : ℝ) < L[i] (σ ++ [!b]) := heval.1 _ rfl
        have h2 : L[i] (σ ++ [b]) < (q₁ : ℝ) := heval.2 _ rfl
        have hqreal : (q₁ : ℝ) < (q₀ : ℝ) := Rat.cast_lt.mpr hq
        linarith
  rwa [← heq]

/-- Subsequence closure of `singleSidedApproxClass b`. -/
theorem singleSidedApproxClass_of_sublist {b : Bool} {L₁ L₂ : List (List Bool → ℝ)}
    (hne : L₁ ≠ []) (hsub : List.Sublist L₁ L₂) (h₂ : L₂ ∈ singleSidedApproxClass b) :
    L₁ ∈ singleSidedApproxClass b :=
  ⟨hne, fun M hM ↦ h₂.2.1 M (hsub.subset hM), h₂.2.2.sublist hsub⟩

/-- Positive scale closure of `singleSidedApproxClass b`. -/
theorem singleSidedApproxClass_const_mul {b : Bool} {L : List (List Bool → ℝ)}
    (hL : L ∈ singleSidedApproxClass b) {c : ℝ} (hc : 0 < c) :
    L.map (fun M σ ↦ c * M σ) ∈ singleSidedApproxClass b :=
  ⟨mt List.map_eq_nil_iff.mp hL.1, fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact ⟨(hL.2.1 M hM').1.smul_of_nonneg hc.le, (hL.2.1 M hM').2.const_mul hc.le⟩,
    hL.2.2.const_mul hc.le⟩

/-- Prefix-shift homogeneity of `singleSidedApproxClass b`. -/
theorem singleSidedApproxClass_shift {b : Bool} {L : List (List Bool → ℝ)}
    (hL : L ∈ singleSidedApproxClass b) (ρ : List Bool) :
    L.map (fun M σ ↦ M (ρ ++ σ)) ∈ singleSidedApproxClass b :=
  ⟨mt List.map_eq_nil_iff.mp hL.1, fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact ⟨isSupermartingale_shift (hL.2.1 M hM').1 ρ, (hL.2.1 M hM').2.shift ρ⟩,
    hL.2.2.shift ρ⟩

/-- Every finite prefix of rational `sidedStageRat b e` approximations lies in
`singleSidedApproxClass b`. -/
theorem list_ofFn_sidedStageRat_mem_singleSidedApproxClass (b : Bool) (e s : ℕ) :
    (List.ofFn fun r : Fin (s + 1) ↦ fun σ ↦ (sidedStageRat b e r.1 σ : ℝ)) ∈
      singleSidedApproxClass b := by
  refine ⟨by simp, fun M hM ↦ ?_,
    isNondecreasingList_ofFn_rat (fun σ ↦ monotone_sidedStageRat b e σ) s⟩
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hM
  simp only [sidedStageRat_apply]
  exact ⟨isSupermartingale_sidedSuperEnvelope b _, isISided_sidedSuperEnvelope b _⟩

/-- `singleSidedApproxClass b` is a supermartingale approximation class. -/
theorem isSupermartingaleClass_singleSidedApproxClass (b : Bool) :
    IsSupermartingaleClass (singleSidedApproxClass b) :=
  isSupermartingaleClass_iff.mpr fun _ hL ↦ ⟨hL.1, fun M hM ↦ (hL.2.1 M hM).1⟩

/-- `singleSidedApproxClass b` is a nondecreasing approximation class. -/
theorem isNondecreasingClass_singleSidedApproxClass (b : Bool) :
    IsNondecreasingClass (singleSidedApproxClass b) :=
  isNondecreasingClass_iff.mpr fun _ hL ↦ hL.2.2

/-- `singleSidedApproxClass b` is a homogeneous approximation class. -/
theorem isHomogeneousClass_singleSidedApproxClass (b : Bool) :
    IsHomogeneousClass (singleSidedApproxClass b) :=
  isHomogeneousClass_iff.mpr fun _ hL ρ ↦ singleSidedApproxClass_shift hL ρ

/-- `singleSidedApproxClass b` is a scale-closed approximation class. -/
theorem isScaleClosedClass_singleSidedApproxClass (b : Bool) :
    IsScaleClosedClass (singleSidedApproxClass b) :=
  isScaleClosedClass_iff.mpr fun _ hL _ hc ↦ singleSidedApproxClass_const_mul hL hc

/-- `singleSidedApproxClass b` is a subsequence-closed approximation class. -/
theorem isSubsequenceClosedClass_singleSidedApproxClass (b : Bool) :
    IsSubsequenceClosedClass (singleSidedApproxClass b) :=
  isSubsequenceClosedClass_iff.mpr fun _ _ hne hsub h₂ ↦
    singleSidedApproxClass_of_sublist hne hsub h₂

/-! ### 3. Kastergale approximation class -/

/-- Uniformly $\Pi^0_1$ approximation class for kastergales. -/
def kastergaleApproxClass : Set (List (List Bool → ℝ)) :=
  {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
    ∀ σ : List Bool, (∃ M ∈ L, M (σ ++ [true]) < M (σ ++ [false])) →
      ∀ M ∈ L, M (σ ++ [true]) ≤ M (σ ++ [false])}

/-- Definitional unfolding of `kastergaleApproxClass`. -/
lemma kastergaleApproxClass_def :
    kastergaleApproxClass =
      {L | L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
        ∀ σ : List Bool, (∃ M ∈ L, M (σ ++ [true]) < M (σ ++ [false])) →
          ∀ M ∈ L, M (σ ++ [true]) ≤ M (σ ++ [false])} := by rfl

@[simp, grind =]
lemma mem_kastergaleApproxClass_iff {L : List (List Bool → ℝ)} :
    L ∈ kastergaleApproxClass ↔
      L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
        ∀ σ : List Bool, (∃ M ∈ L, M (σ ++ [true]) < M (σ ++ [false])) →
          ∀ M ∈ L, M (σ ++ [true]) ≤ M (σ ++ [false]) := by rfl

/-- Sufficient `OptExtends` chain criterion for membership in `kastergaleApproxClass`. -/
theorem mem_kastergaleApproxClass_of_optExtends {L : List (List Bool → ℝ)}
    (hne : L ≠ []) (hsm : ∀ M ∈ L, IsSupermartingale M) (hnd : IsNondecreasingList L)
    (ps : ℕ → List Bool → Option Bool) (hext : ∀ r : ℕ, OptExtends (ps r) (ps (r + 1)))
    (hsided : ∀ (r : ℕ) (hr : r < L.length), IsOptSided (ps r) L[r]) :
    L ∈ kastergaleApproxClass := by
  have hext_le : ∀ ⦃r₁ r₂ : ℕ⦄, r₁ ≤ r₂ → OptExtends (ps r₁) (ps r₂) := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact OptExtends.refl _
    | @step _ _ ih => exact ih.trans (hext _)
  refine ⟨hne, hsm, hnd, fun σ ⟨M, hM, hlt⟩ M' hM' ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hM'
  have hpi : ps i σ = some false := by
    have hs := isOptSided_iff.mp (hsided i hi) σ
    cases h : ps i σ with
    | none => rw [h] at hs; linarith
    | some b =>
      cases b
      · rfl
      · simp only [h, Bool.not_true] at hs; linarith
  rcases le_total i j with hij | hji
  · have hpj : ps j σ = some false := (optExtends_iff.mp (hext_le hij)) σ false hpi
    have hs := isOptSided_iff.mp (hsided j hj) σ
    simpa [hpj] using hs
  · by_contra! hgt
    have hpj : ps j σ = some true := by
      have hs := isOptSided_iff.mp (hsided j hj) σ
      cases h : ps j σ with
      | none => rw [h] at hs; linarith
      | some b =>
        cases b
        · simp only [h, Bool.not_false] at hs; linarith
        · rfl
    have hcontra := (optExtends_iff.mp (hext_le hji)) σ true hpj
    rw [hpi] at hcontra; cases hcontra

/-- Exact equivalence between `kastergaleApproxClass` and existence of an extending sequence
of partial Boolean side functions `ps`. -/
theorem mem_kastergaleApproxClass_iff_exists_optExtends {L : List (List Bool → ℝ)} :
    L ∈ kastergaleApproxClass ↔
      L ≠ [] ∧ (∀ M ∈ L, IsSupermartingale M) ∧ IsNondecreasingList L ∧
        ∃ ps : ℕ → List Bool → Option Bool,
          (∀ r : ℕ, OptExtends (ps r) (ps (r + 1))) ∧
          ∀ (r : ℕ) (hr : r < L.length), IsOptSided (ps r) L[r] := by
  classical
  refine ⟨fun ⟨hne, hsm, hnd, hk⟩ ↦ ?_,
    fun ⟨hne, hsm, hnd, ps, hext, hs⟩ ↦
      mem_kastergaleApproxClass_of_optExtends hne hsm hnd ps hext hs⟩
  let ps (r : ℕ) (σ : List Bool) : Option Bool :=
    if ∃ j : ℕ, j < r + 1 ∧ ∃ hj : j < L.length,
        L[j] (σ ++ [true]) < L[j] (σ ++ [false]) then some false
    else if ∃ j : ℕ, j < r + 1 ∧ ∃ hj : j < L.length,
        L[j] (σ ++ [false]) < L[j] (σ ++ [true]) then some true
    else none
  refine ⟨hne, hsm, hnd, ps, ?_, fun r hr ↦ ?_⟩
  · intro r
    rw [optExtends_iff]
    intro σ b hb
    dsimp only [ps] at hb ⊢
    split_ifs at hb with h₁ h₂
    · cases hb
      obtain ⟨j, hjr, hjL, hjlt⟩ := h₁
      have h₁' : ∃ j : ℕ, j < r + 1 + 1 ∧ ∃ _ : j < L.length,
          L[j] (σ ++ [true]) < L[j] (σ ++ [false]) := ⟨j, by omega, hjL, hjlt⟩
      simp only [h₁', ↓reduceIte]
    · cases hb
      obtain ⟨j, hjr, hjL, hjlt⟩ := h₂
      have hno : ¬ ∃ k : ℕ, k < r + 1 + 1 ∧ ∃ _ : k < L.length,
          L[k] (σ ++ [true]) < L[k] (σ ++ [false]) := by
        rintro ⟨k, _, hkL, hklt⟩
        have hle := hk σ ⟨L[k], List.getElem_mem hkL, hklt⟩ L[j] (List.getElem_mem hjL)
        exact hjlt.not_ge hle
      have h₂' : ∃ j : ℕ, j < r + 1 + 1 ∧ ∃ _ : j < L.length,
          L[j] (σ ++ [false]) < L[j] (σ ++ [true]) := ⟨j, by omega, hjL, hjlt⟩
      simp only [hno, h₂', ↓reduceIte]
  · rw [isOptSided_iff]
    intro σ
    dsimp only [ps]
    split_ifs with h₁ h₂
    · obtain ⟨j, _, hjL, hjlt⟩ := h₁
      exact hk σ ⟨L[j], List.getElem_mem hjL, hjlt⟩ L[r] (List.getElem_mem hr)
    · have hnot : ¬ L[r] (σ ++ [true]) < L[r] (σ ++ [false]) :=
        fun hlt ↦ h₁ ⟨r, Nat.lt_succ_self r, hr, hlt⟩
      exact not_lt.mp hnot
    · have h1 : ¬ L[r] (σ ++ [true]) < L[r] (σ ++ [false]) :=
        fun hlt ↦ h₁ ⟨r, Nat.lt_succ_self r, hr, hlt⟩
      have h2 : ¬ L[r] (σ ++ [false]) < L[r] (σ ++ [true]) :=
        fun hlt ↦ h₂ ⟨r, Nat.lt_succ_self r, hr, hlt⟩
      exact le_antisymm (not_lt.mp h1) (not_lt.mp h2)

/-- `kastergaleApproxClass` is a uniformly $\Pi^0_1$ approximation class. -/
theorem isUniformPi01ApproxClass_kastergaleApproxClass :
    IsUniformPi01ApproxClass kastergaleApproxClass := by
  let S₁ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × ℕ) × List Bool × ℚ × ℚ,
      (w.1.1 ≤ w.1.2 ∧ w.1.2 ≤ p.1 ∧ w.2.2.2 < w.2.2.1) ∧
        p.2 = [((w.1.1, w.2.1), some w.2.2.1, none), ((w.1.2, w.2.1), none, some w.2.2.2)]
  let S₂ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × ℕ) × List Bool × (ℚ × ℚ) × (ℚ × ℚ),
      (w.1.1 ≤ p.1 ∧ w.1.2 ≤ p.1 ∧ w.2.2.1.2 < w.2.2.1.1 ∧ w.2.2.2.2 < w.2.2.2.1) ∧
        p.2 = [((w.1.1, w.2.1 ++ [false]), some w.2.2.1.1, none),
               ((w.1.1, w.2.1 ++ [true]), none, some w.2.2.1.2),
               ((w.1.2, w.2.1 ++ [true]), some w.2.2.2.1, none),
               ((w.1.2, w.2.1 ++ [false]), none, some w.2.2.2.2)]
  have hS₂ : REPred S₂ := by
    let W := (ℕ × ℕ) × List Bool × (ℚ × ℚ) × (ℚ × ℚ)
    let Z := (ℕ × RatBox (ℕ × List Bool)) × W
    have hi : Computable (fun z : Z ↦ z.2.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hj : Computable (fun z : Z ↦ z.2.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.snd)
    have hσ : Computable (fun z : Z ↦ z.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hqr : Computable (fun z : Z ↦ z.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hq₀ : Computable (fun z : Z ↦ z.2.2.2.1.1) :=
      Computable.fst.comp (Computable.fst.comp hqr)
    have hq₁ : Computable (fun z : Z ↦ z.2.2.2.1.2) :=
      Computable.snd.comp (Computable.fst.comp hqr)
    have hr₀ : Computable (fun z : Z ↦ z.2.2.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp hqr)
    have hr₁ : Computable (fun z : Z ↦ z.2.2.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp hqr)
    have hit : ComputablePred (fun z : Z ↦ z.2.1.1 ≤ z.1.1) :=
      (Primrec.nat_le.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).computablePred
    have hjt : ComputablePred (fun z : Z ↦ z.2.1.2 ≤ z.1.1) :=
      (Primrec.nat_le.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).computablePred
    have hq : ComputablePred (fun z : Z ↦ z.2.2.2.1.2 < z.2.2.2.1.1) :=
      computablePred_rat_lt_of hq₁ hq₀
    have hr : ComputablePred (fun z : Z ↦ z.2.2.2.2.2 < z.2.2.2.2.1) :=
      computablePred_rat_lt_of hr₁ hr₀
    have hf : Computable (fun z : Z ↦ z.2.2.1 ++ [false]) :=
      Primrec.list_append.to_comp.comp hσ (Computable.const [false])
    have ht : Computable (fun z : Z ↦ z.2.2.1 ++ [true]) :=
      Primrec.list_append.to_comp.comp hσ (Computable.const [true])
    have hb₀ : Computable (fun z : Z ↦
        (((z.2.1.1, z.2.2.1 ++ [false]), some z.2.2.2.1.1, none) : RatBound (ℕ × List Bool))) :=
      (hi.pair hf).pair ((Primrec.option_some.to_comp.comp hq₀).pair (Computable.const none))
    have hb₁ : Computable (fun z : Z ↦
        (((z.2.1.1, z.2.2.1 ++ [true]), none, some z.2.2.2.1.2) : RatBound (ℕ × List Bool))) :=
      (hi.pair ht).pair ((Computable.const none).pair (Primrec.option_some.to_comp.comp hq₁))
    have hb₂ : Computable (fun z : Z ↦
        (((z.2.1.2, z.2.2.1 ++ [true]), some z.2.2.2.2.1, none) : RatBound (ℕ × List Bool))) :=
      (hj.pair ht).pair ((Primrec.option_some.to_comp.comp hr₀).pair (Computable.const none))
    have hb₃ : Computable (fun z : Z ↦
        (((z.2.1.2, z.2.2.1 ++ [false]), none, some z.2.2.2.2.2) : RatBound (ℕ × List Bool))) :=
      (hj.pair hf).pair ((Computable.const none).pair (Primrec.option_some.to_comp.comp hr₁))
    have hbox : Computable (fun z : Z ↦
        [((z.2.1.1, z.2.2.1 ++ [false]), some z.2.2.2.1.1, none),
         ((z.2.1.1, z.2.2.1 ++ [true]), none, some z.2.2.2.1.2),
         ((z.2.1.2, z.2.2.1 ++ [true]), some z.2.2.2.2.1, none),
         ((z.2.1.2, z.2.2.1 ++ [false]), none, some z.2.2.2.2.2)]) :=
      Primrec.list_cons.to_comp.comp hb₀ (Primrec.list_cons.to_comp.comp hb₁
        (Primrec.list_cons.to_comp.comp hb₂ (Primrec.list_cons.to_comp.comp hb₃
          (Computable.const []))))
    exact rePred_exists
      (((hit.and (hjt.and (hq.and hr))).and
        (computablePred_eq (Computable.snd.comp Computable.fst) hbox)).to_re)
  have hcls := isUniformPi01ApproxClass_supermartingaleApproxSet.inter_compl_ratBox
    (rePred_or rePred_nondecreasingBox hS₂)
  have heq : {L ∈ supermartingaleApproxSet | ∀ t : ℕ, L.length = t + 1 →
      ∀ B : RatBox (ℕ × List Bool), S₁ (t, B) ∨ S₂ (t, B) → ¬ evalRatBox (approxAt L) B} =
      kastergaleApproxClass := by
    ext L
    simp only [mem_supermartingaleApproxSet_iff, mem_kastergaleApproxClass_iff]
    refine ⟨fun ⟨⟨hne, hsm⟩, hforb⟩ ↦ ?_, fun ⟨hne, hsm, hnd, hk⟩ ↦ ⟨⟨hne, hsm⟩,
        fun t hlen B hB heval ↦ ?_⟩⟩
    · obtain ⟨t, ht⟩ : ∃ t, L.length = t + 1 :=
        Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
      have hnd : IsNondecreasingList L := by
        by_contra hnot
        obtain ⟨B, hSB, heB⟩ := (not_isNondecreasingList_iff_ratBox ht).mp hnot
        exact hforb t ht B (Or.inl hSB) heB
      refine ⟨hne, hsm, hnd, fun σ ⟨M₁, hM₁, hlt₁⟩ M₂ hM₂ ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM₁
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hM₂
      by_contra! hlt₂
      obtain ⟨q₀, q₁, hq, hq₀, hq₁⟩ := exists_rat_pair_btwn hlt₁
      obtain ⟨r₀, r₁, hr, hr₀, hr₁⟩ := exists_rat_pair_btwn hlt₂
      have hit : i ≤ t := by omega
      have hjt : j ≤ t := by omega
      refine hforb t ht _ (Or.inr ⟨((i, j), σ, (q₀, q₁), (r₀, r₁)),
        ⟨hit, hjt, hq, hr⟩, rfl⟩) ?_
      simp [approxAt_of_lt hi, approxAt_of_lt hj, hq₀, hq₁, hr₀, hr₁]
    · rcases hB with hS₁ | ⟨⟨⟨i, j⟩, σ, ⟨q₀, q₁⟩, ⟨r₀, r₁⟩⟩, ⟨hit, hjt, hq, hr⟩, hB⟩
      · exact (not_isNondecreasingList_iff_ratBox hlen).mpr ⟨B, hS₁, heval⟩ hnd
      · subst hB
        dsimp only at hit hjt hq hr
        have hi : i < L.length := by omega
        have hj : j < L.length := by omega
        simp only [evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
          Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
          approxAt_of_lt hi, approxAt_of_lt hj] at heval
        have hlt₁ : L[i] (σ ++ [true]) < L[i] (σ ++ [false]) := by
          have := heval.1 _ rfl; have := heval.2.1 _ rfl
          have : (q₁ : ℝ) < (q₀ : ℝ) := Rat.cast_lt.mpr hq; linarith
        have hle₂ := hk σ ⟨L[i], List.getElem_mem hi, hlt₁⟩ L[j] (List.getElem_mem hj)
        have := heval.2.2.1 _ rfl; have := heval.2.2.2 _ rfl
        have : (r₁ : ℝ) < (r₀ : ℝ) := Rat.cast_lt.mpr hr; linarith
  rwa [← heq]

/-- Subsequence closure of `kastergaleApproxClass`. -/
theorem kastergaleApproxClass_of_sublist {L₁ L₂ : List (List Bool → ℝ)}
    (hne : L₁ ≠ []) (hsub : List.Sublist L₁ L₂) (h₂ : L₂ ∈ kastergaleApproxClass) :
    L₁ ∈ kastergaleApproxClass :=
  ⟨hne, fun M hM ↦ h₂.2.1 M (hsub.subset hM), h₂.2.2.1.sublist hsub,
    fun σ ⟨M, hM, hlt⟩ M' hM' ↦ h₂.2.2.2 σ ⟨M, hsub.subset hM, hlt⟩ M' (hsub.subset hM')⟩

/-- Positive scale closure of `kastergaleApproxClass`. -/
theorem kastergaleApproxClass_const_mul {L : List (List Bool → ℝ)}
    (hL : L ∈ kastergaleApproxClass) {c : ℝ} (hc : 0 < c) :
    L.map (fun M σ ↦ c * M σ) ∈ kastergaleApproxClass :=
  ⟨mt List.map_eq_nil_iff.mp hL.1,
    fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact (hL.2.1 M hM').smul_of_nonneg hc.le,
    hL.2.2.1.const_mul hc.le, fun σ ⟨_, hM, hlt⟩ _ hM' ↦ by
      obtain ⟨M, hM₁, rfl⟩ := List.mem_map.mp hM
      obtain ⟨M', hM₂, rfl⟩ := List.mem_map.mp hM'
      exact mul_le_mul_of_nonneg_left
        (hL.2.2.2 σ ⟨M, hM₁, lt_of_mul_lt_mul_left hlt hc.le⟩ M' hM₂) hc.le⟩

/-- Prefix-shift homogeneity of `kastergaleApproxClass`. -/
theorem kastergaleApproxClass_shift {L : List (List Bool → ℝ)}
    (hL : L ∈ kastergaleApproxClass) (ρ : List Bool) :
    L.map (fun M σ ↦ M (ρ ++ σ)) ∈ kastergaleApproxClass :=
  ⟨mt List.map_eq_nil_iff.mp hL.1,
    fun _ hM ↦ by
      obtain ⟨M, hM', rfl⟩ := List.mem_map.mp hM
      exact isSupermartingale_shift (hL.2.1 M hM') ρ,
    hL.2.2.1.shift ρ, fun σ ⟨_, hM, hlt⟩ _ hM' ↦ by
      obtain ⟨M, hM₁, rfl⟩ := List.mem_map.mp hM
      obtain ⟨M', hM₂, rfl⟩ := List.mem_map.mp hM'
      simpa only [List.append_assoc] using
        hL.2.2.2 (ρ ++ σ) ⟨M, hM₁, by simpa only [List.append_assoc] using hlt⟩ M' hM₂⟩

/-- `kastergaleApproxClass` is a supermartingale approximation class. -/
theorem isSupermartingaleClass_kastergaleApproxClass :
    IsSupermartingaleClass kastergaleApproxClass :=
  isSupermartingaleClass_iff.mpr fun _ hL ↦ ⟨hL.1, hL.2.1⟩

/-- `kastergaleApproxClass` is a nondecreasing approximation class. -/
theorem isNondecreasingClass_kastergaleApproxClass :
    IsNondecreasingClass kastergaleApproxClass :=
  isNondecreasingClass_iff.mpr fun _ hL ↦ hL.2.2.1

/-- `kastergaleApproxClass` is a homogeneous approximation class. -/
theorem isHomogeneousClass_kastergaleApproxClass :
    IsHomogeneousClass kastergaleApproxClass :=
  isHomogeneousClass_iff.mpr fun _ hL ρ ↦ kastergaleApproxClass_shift hL ρ

/-- `kastergaleApproxClass` is a scale-closed approximation class. -/
theorem isScaleClosedClass_kastergaleApproxClass :
    IsScaleClosedClass kastergaleApproxClass :=
  isScaleClosedClass_iff.mpr fun _ hL _ hc ↦ kastergaleApproxClass_const_mul hL hc

/-- `kastergaleApproxClass` is a subsequence-closed approximation class. -/
theorem isSubsequenceClosedClass_kastergaleApproxClass :
    IsSubsequenceClosedClass kastergaleApproxClass :=
  isSubsequenceClosedClass_iff.mpr fun _ _ hne hsub h₂ ↦
    kastergaleApproxClass_of_sublist hne hsub h₂

end Papers.arxiv_2112_14416
