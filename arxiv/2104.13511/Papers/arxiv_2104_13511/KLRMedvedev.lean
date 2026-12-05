module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Kjos-Hanssen, David J. Webb,
   "KL-randomness and effective dimension under strong reducibility", arXiv:2104.13511,
   https://arxiv.org/abs/2104.13511. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.KolmogorovLoveland
public import PaperLib.Computability.TuringDegree.Medvedev

import PaperLib.Computability.AlgorithmicRandomness.KolmogorovLovelandSplitting
import PaperLib.Computability.AlgorithmicRandomness.Schnorr
import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
import PaperLib.Computability.AlgorithmicRandomness.WeakGenericity

/-!
# Medvedev Equivalence of Martin-Löf and Kolmogorov–Loveland Randomness

This module formalizes Section 1 of Bjørn Kjos-Hanssen and David J. Webb, *KL-randomness and
effective dimension under strong reducibility* (`arXiv:2104.13511`), proving that the mass
problem `MLR` of Martin-Löf random sequences and the mass problem `KLR` of Kolmogorov–Loveland
random sequences are equivalent under truth-table Medvedev reducibility (and hence Medvedev
reducibility), with explicit truth-table oracle use bound `φ(n) = 2 * n`:

- `Papers.arxiv_2104_13511.MLR`, `Papers.arxiv_2104_13511.KLR`: canonical Cantor-space mass
  problems of Martin-Löf and Kolmogorov–Loveland random sequences, with `MLR ⊆ KLR` and
  nonemptiness.
- `Papers.arxiv_2104_13511.merkle_klr_split`,
  `Papers.arxiv_2104_13511.merkle_klr_split_even_odd`: the Merkle–Miller–Nies–Reimann–Stephan
  splitting theorem (`\ref{Merkle}`) and its consequence
  `Papers.arxiv_2104_13511.muchnikReducible_MLR_KLR` (`MLR ≤_w KLR`).
- `Papers.arxiv_2104_13511.exists_truthTableReduction_MLR_KLR`,
  `Papers.arxiv_2104_13511.truthTableMedvedevReducible_MLR_KLR`,
  `Papers.arxiv_2104_13511.medvedevReducible_MLR_KLR`,
  `Papers.arxiv_2104_13511.medvedevEquivalent_MLR_KLR`,
  `Papers.arxiv_2104_13511.truthTableMedvedevEquivalent_MLR_KLR`: Theorem `\ref{bjoern}`
  (`MLR ≤_s KLR`) and the sharpened uniform truth-table Medvedev equivalence via the finite-stage
  prefix-complexity deficiency switching reduction.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2104.13511`):
- ``: `Papers.arxiv_2104_13511.merkle_klr_split`,
  `Papers.arxiv_2104_13511.merkle_klr_split_even_odd`,
  `Papers.arxiv_2104_13511.muchnikReducible_MLR_KLR`.
- `` and the truth-table remark (line 147):
  `Papers.arxiv_2104_13511.exists_truthTableReduction_MLR_KLR`,
  `Papers.arxiv_2104_13511.truthTableMedvedevReducible_MLR_KLR`,
  `Papers.arxiv_2104_13511.medvedevReducible_MLR_KLR`,
  `Papers.arxiv_2104_13511.medvedevEquivalent_MLR_KLR`,
  `Papers.arxiv_2104_13511.truthTableMedvedevEquivalent_MLR_KLR`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section MassProblems

/-- The mass problem of all Martin-Löf random binary sequences `A : ℕ → Bool`. -/
def MLR : Set (ℕ → Bool) := {A | Computability.IsMartinLofRandom A}

/-- The mass problem of all Kolmogorov–Loveland random binary sequences `A : ℕ → Bool`. -/
def KLR : Set (ℕ → Bool) := {A | Computability.IsKolmogorovLovelandRandom A}

/-- Definitional unfolding of `Papers.arxiv_2104_13511.MLR`. -/
lemma MLR_def : MLR = {A | Computability.IsMartinLofRandom A} := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.KLR`. -/
lemma KLR_def : KLR = {A | Computability.IsKolmogorovLovelandRandom A} := rfl

/-- Membership characterization for `Papers.arxiv_2104_13511.MLR`. -/
@[simp, grind =] lemma mem_MLR {A : ℕ → Bool} : A ∈ MLR ↔ Computability.IsMartinLofRandom A :=
  Iff.rfl

/-- Membership characterization for `Papers.arxiv_2104_13511.KLR`. -/
@[simp, grind =] lemma mem_KLR {A : ℕ → Bool} :
    A ∈ KLR ↔ Computability.IsKolmogorovLovelandRandom A := Iff.rfl

/-- Inclusion of mass problems: every Martin-Löf random sequence is Kolmogorov–Loveland random. -/
lemma MLR_subset_KLR : MLR ⊆ KLR := fun _ hA ↦ hA.isKolmogorovLovelandRandom

/-- Nonemptiness of `Papers.arxiv_2104_13511.MLR`. -/
lemma MLR_nonempty : MLR.Nonempty :=
  let ⟨A, hA⟩ := Computability.exists_isMartinLofRandom; ⟨A, hA⟩

/-- Nonemptiness of `Papers.arxiv_2104_13511.KLR`. -/
lemma KLR_nonempty : KLR.Nonempty :=
  let ⟨A, hA⟩ := MLR_nonempty; ⟨A, MLR_subset_KLR hA⟩

/-- Splitting theorem for Kolmogorov–Loveland randomness: if `seqJoin A₀ A₁` is
Kolmogorov–Loveland random, then at least one of `A₀` or `A₁` is Martin-Löf random. -/
theorem merkle_klr_split {A₀ A₁ : ℕ → Bool}
    (h : Computability.seqJoin A₀ A₁ ∈ KLR) : A₀ ∈ MLR ∨ A₁ ∈ MLR :=
  Computability.isMartinLofRandom_or_of_isKolmogorovLovelandRandom_seqJoin h

/-- Splitting corollary for even and odd coordinates: if `A ∈ KLR`, then either `seqEven A ∈ MLR`
or `seqOdd A ∈ MLR`. -/
theorem merkle_klr_split_even_odd {A : ℕ → Bool} (h : A ∈ KLR) :
    Computability.seqEven A ∈ MLR ∨ Computability.seqOdd A ∈ MLR :=
  Computability.isMartinLofRandom_seqEven_or_seqOdd_of_isKolmogorovLovelandRandom h

/-- **Muchnik reduction (`MLR ≤_w KLR`)**: every Kolmogorov–Loveland random sequence computes a
Martin-Löf random sequence via its even or odd half. -/
theorem muchnikReducible_MLR_KLR : Computability.MuchnikReducible MLR KLR := by
  intro A hA
  rcases merkle_klr_split_even_odd hA with h0 | h1
  · refine ⟨Computability.seqEven A, h0, ?_⟩
    exact ManyOneReducible.turingReducible_oracle
      ⟨fun n ↦ 2 * n, (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp,
        fun n ↦ by simp⟩
  · refine ⟨Computability.seqOdd A, h1, ?_⟩
    exact ManyOneReducible.turingReducible_oracle
      ⟨fun n ↦ 2 * n + 1,
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1)).to_comp,
        fun n ↦ by simp⟩

end MassProblems

section SwitchingReduction

private def wordEven (σ : List Bool) : List Bool :=
  (List.range (σ.length / 2)).map fun i ↦ σ.getD (2 * i) false

private def wordOdd (σ : List Bool) : List Bool :=
  (List.range (σ.length / 2)).map fun i ↦ σ.getD (2 * i + 1) false

private lemma wordEven_prefixWord (A : ℕ → Bool) (m : ℕ) :
    wordEven (Computability.prefixWord A (2 * m)) =
      Computability.prefixWord (Computability.seqEven A) m := by
  refine List.ext_getElem (by simp [wordEven, Computability.length_prefixWord]) fun i hi₁ hi₂ ↦ ?_
  have him : i < m := by simpa [wordEven, Computability.length_prefixWord] using hi₁
  have h2im : 2 * i < 2 * m := by omega
  simp only [wordEven, List.getElem_map, List.getElem_range, Computability.getElem_prefixWord,
    Computability.seqEven_apply]
  exact Computability.getD_prefixWord A h2im false

private lemma wordOdd_prefixWord (A : ℕ → Bool) (m : ℕ) :
    wordOdd (Computability.prefixWord A (2 * m)) =
      Computability.prefixWord (Computability.seqOdd A) m := by
  refine List.ext_getElem (by simp [wordOdd, Computability.length_prefixWord]) fun i hi₁ hi₂ ↦ ?_
  have him : i < m := by simpa [wordOdd, Computability.length_prefixWord] using hi₁
  have h2im : 2 * i + 1 < 2 * m := by omega
  simp only [wordOdd, List.getElem_map, List.getElem_range, Computability.getElem_prefixWord,
    Computability.seqOdd_apply]
  exact Computability.getD_prefixWord A h2im false

private lemma primrec_wordEven : Primrec wordEven := by
  have hlen : Primrec fun σ : List Bool ↦ σ.length / 2 :=
    Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)
  exact (Primrec.list_map (Primrec.list_range.comp hlen)
    (((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂)).of_eq fun _ ↦ rfl

private lemma primrec_wordOdd : Primrec wordOdd := by
  have hlen : Primrec fun σ : List Bool ↦ σ.length / 2 :=
    Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)
  exact (Primrec.list_map (Primrec.list_range.comp hlen)
    (((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const 1))).to₂)).of_eq fun _ ↦ rfl

private noncomputable def sideWordWitness (side : Bool) (c t : ℕ) (w0 w1 : List Bool) : Bool :=
  let w := if side then w1 else w0
  (List.range (t + 2)).any fun n ↦
    decide (Computability.prefixComplexityStage (t + 1) (w.take n) + c < n)

private lemma primrec_sideWordWitness :
    Primrec fun p : ((Bool × ℕ) × ℕ) × (List Bool × List Bool) ↦
      sideWordWitness p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2 := by
  let P := ((Bool × ℕ) × ℕ) × (List Bool × List Bool)
  have hw : Primrec fun p : P ↦ if p.1.1.1 then p.2.2 else p.2.1 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const true))
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).of_eq fun p ↦ by
      cases p.1.1.1 <;> rfl
  have hR : PrimrecRel fun (n : ℕ) (p : P) ↦
      Computability.prefixComplexityStage (p.1.2 + 1)
        ((if p.1.1.1 then p.2.2 else p.2.1).take n) + p.1.1.2 < n := by
    refine Primrec.nat_lt.comp (Primrec.nat_add.comp ?_
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))) Primrec.fst
    exact (Computability.primrec₂_prefixComplexityStage.comp
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.list_take.comp Primrec.fst (hw.comp Primrec.snd)))
  have hex : PrimrecPred fun p : P ↦ ∃ n ∈ List.range (p.1.2 + 2),
      Computability.prefixComplexityStage (p.1.2 + 1)
        ((if p.1.1.1 then p.2.2 else p.2.1).take n) + p.1.1.2 < n :=
    (PrimrecRel.exists_mem_list hR).comp
      (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.const 2)))
      Primrec.id
  refine hex.decide.of_eq fun p ↦ ?_
  dsimp only [sideWordWitness]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true, decide_eq_true_eq]

private lemma sideWordWitness_eq_true_iff (side : Bool) (c t : ℕ) (w0 w1 : List Bool) :
    sideWordWitness side c t w0 w1 = true ↔
      ∃ n ≤ t + 1,
        Computability.prefixComplexityStage (t + 1) ((if side then w1 else w0).take n) + c < n := by
  simp only [sideWordWitness, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨n, hn, hlt⟩ ↦ ⟨n, by omega, hlt⟩, fun ⟨n, hn, hlt⟩ ↦ ⟨n, by omega, hlt⟩⟩

private noncomputable def switchStepWord (w0 w1 : List Bool) (t : ℕ) (sc : Bool × ℕ) :
    Bool × ℕ :=
  if sideWordWitness sc.1 sc.2 t w0 w1 then (!sc.1, sc.2 + 1) else sc

private noncomputable def switchStateWord (w0 w1 : List Bool) (s : ℕ) : Bool × ℕ :=
  Nat.rec (false, 0) (fun t sc ↦ switchStepWord w0 w1 t sc) s

private lemma primrec_switchStepWord :
    Primrec fun q : (List Bool × List Bool) × (ℕ × (Bool × ℕ)) ↦
      switchStepWord q.1.1 q.1.2 q.2.1 q.2.2 := by
  let Q := (List Bool × List Bool) × (ℕ × (Bool × ℕ))
  have hw : Primrec fun q : Q ↦ q.1 := Primrec.fst
  have hq : Primrec fun q : Q ↦ q.2 := Primrec.snd
  have ht : Primrec fun q : Q ↦ q.2.1 := Primrec.fst.comp hq
  have hsc : Primrec fun q : Q ↦ q.2.2 := Primrec.snd.comp hq
  have hside : Primrec fun q : Q ↦ q.2.2.1 := Primrec.fst.comp hsc
  have hc : Primrec fun q : Q ↦ q.2.2.2 := Primrec.snd.comp hsc
  have hcond : PrimrecPred fun q : Q ↦
      sideWordWitness q.2.2.1 q.2.2.2 q.2.1 q.1.1 q.1.2 = true :=
    Primrec.eq.comp (primrec_sideWordWitness.comp ((hsc.pair ht).pair hw)) (Primrec.const true)
  have hyes : Primrec fun q : Q ↦ (!q.2.2.1, q.2.2.2 + 1) :=
    (Primrec.not.comp hside).pair (Primrec.succ.comp hc)
  exact (Primrec.ite hcond hyes hsc).of_eq fun _ ↦ rfl

private lemma primrec_switchStateWord :
    Primrec fun p : (List Bool × List Bool) × ℕ ↦ switchStateWord p.1.1 p.1.2 p.2 :=
  (Primrec.nat_rec' Primrec.snd (Primrec.const (false, 0))
    (primrec_switchStepWord.comp
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq fun _ ↦ rfl

private noncomputable def switchEval (σ : List Bool) (s : ℕ) : Bool :=
  let w0 := wordEven σ
  let w1 := wordOdd σ
  let st := switchStateWord w0 w1 s
  if st.1 then w1.getD s false else w0.getD s false

private noncomputable def switchStatePair (p : List Bool × ℕ) : Bool × ℕ :=
  switchStateWord (wordEven p.1) (wordOdd p.1) p.2

private lemma primrec_switchStatePair : Primrec switchStatePair := by
  have h1 : Primrec fun p : List Bool × ℕ ↦ (wordEven p.1, wordOdd p.1) :=
    (primrec_wordEven.comp Primrec.fst).pair (primrec_wordOdd.comp Primrec.fst)
  have h2 : Primrec fun p : List Bool × ℕ ↦ ((wordEven p.1, wordOdd p.1), p.2) :=
    h1.pair Primrec.snd
  exact (primrec_switchStateWord.comp h2).of_eq fun _ ↦ rfl

private lemma primrec_switchEval : Primrec fun p : List Bool × ℕ ↦ switchEval p.1 p.2 := by
  have hside : Primrec fun p : List Bool × ℕ ↦ (switchStatePair p).1 :=
    Primrec.fst.comp primrec_switchStatePair
  have hb1 : Primrec fun p : List Bool × ℕ ↦ (wordOdd p.1).getD p.2 false :=
    (Primrec.list_getD false).comp (primrec_wordOdd.comp Primrec.fst) Primrec.snd
  have hb0 : Primrec fun p : List Bool × ℕ ↦ (wordEven p.1).getD p.2 false :=
    (Primrec.list_getD false).comp (primrec_wordEven.comp Primrec.fst) Primrec.snd
  exact (Primrec.cond hside hb1 hb0).of_eq fun p ↦ by
    dsimp only [switchEval, switchStatePair]
    cases (switchStateWord (wordEven p.1) (wordOdd p.1) p.2).1 <;> rfl

private noncomputable def switchEvalShift (σ : List Bool) : ℕ → Bool
  | 0 => false
  | s + 1 => switchEval σ s

private lemma primrec_switchEvalShift :
    Primrec fun p : List Bool × ℕ ↦ switchEvalShift p.1 p.2 :=
  (Primrec.nat_casesOn' (Primrec.const false) primrec_switchEval.to₂).of_eq fun _ n ↦ by
    cases n <;> rfl

private lemma computable₂_switchEvalShift : Computable₂ switchEvalShift :=
  primrec_switchEvalShift.to_comp.to₂

private noncomputable def switchState (A : ℕ → Bool) : ℕ → Bool × ℕ
  | 0 => (false, 0)
  | t + 1 =>
    let sc := switchState A t
    let sideSeq := if sc.1 then Computability.seqOdd A else Computability.seqEven A
    if ∃ n ≤ t + 1,
        Computability.prefixComplexityStage (t + 1) (Computability.prefixWord sideSeq n) +
          sc.2 < n then
      (!sc.1, sc.2 + 1)
    else sc

private lemma switchStateWord_eq_switchState (A : ℕ → Bool) (s m : ℕ) (hsm : s ≤ m) :
    switchStateWord (Computability.prefixWord (Computability.seqEven A) (m + 1))
      (Computability.prefixWord (Computability.seqOdd A) (m + 1)) s = switchState A s := by
  induction s with
  | zero => rfl
  | succ t ih =>
    have htm : t ≤ m := Nat.le_of_succ_le hsm
    rw [switchStateWord]
    change switchStepWord _ _ t
      (switchStateWord (Computability.prefixWord (Computability.seqEven A) (m + 1))
        (Computability.prefixWord (Computability.seqOdd A) (m + 1)) t) = switchState A (t + 1)
    rw [ih htm]
    dsimp only [switchStepWord, switchState]
    classical
    have hiff : sideWordWitness (switchState A t).1 (switchState A t).2 t
        (Computability.prefixWord (Computability.seqEven A) (m + 1))
        (Computability.prefixWord (Computability.seqOdd A) (m + 1)) = true ↔
        ∃ n ≤ t + 1, Computability.prefixComplexityStage (t + 1)
          (Computability.prefixWord
            (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n) +
            (switchState A t).2 < n := by
      rw [sideWordWitness_eq_true_iff]
      refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
      have hnm : n ≤ m + 1 := Nat.le_trans hn (Nat.le_succ_of_le hsm)
      cases (switchState A t).1
      · simp [Computability.take_prefixWord _ hnm]
      · simp [Computability.take_prefixWord _ hnm]
    by_cases h : sideWordWitness (switchState A t).1 (switchState A t).2 t
        (Computability.prefixWord (Computability.seqEven A) (m + 1))
        (Computability.prefixWord (Computability.seqOdd A) (m + 1)) = true
    · have h' := hiff.mp h
      simp [h, h']
    · have hnot : ¬ ∃ n ≤ t + 1, Computability.prefixComplexityStage (t + 1)
          (Computability.prefixWord
            (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n) +
            (switchState A t).2 < n := fun hc ↦ h (hiff.mpr hc)
      have hf : sideWordWitness (switchState A t).1 (switchState A t).2 t
          (Computability.prefixWord (Computability.seqEven A) (m + 1))
          (Computability.prefixWord (Computability.seqOdd A) (m + 1)) = false :=
        Bool.eq_false_iff.mpr h
      simp [hf, hnot]

private lemma switchEval_prefixWord (A : ℕ → Bool) (s : ℕ) :
    switchEval (Computability.prefixWord A (2 * (s + 1))) s =
      if (switchState A s).1 then Computability.seqOdd A s else Computability.seqEven A s := by
  dsimp only [switchEval]
  rw [wordEven_prefixWord A (s + 1), wordOdd_prefixWord A (s + 1),
    switchStateWord_eq_switchState A s s le_rfl]
  have hs : s < s + 1 := Nat.lt_succ_self s
  cases (switchState A s).1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Computability.getD_prefixWord (Computability.seqEven A) hs false
  · simp only [↓reduceIte]
    exact Computability.getD_prefixWord (Computability.seqOdd A) hs false

private lemma switchState_snd_mono (A : ℕ → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (switchState A t₁).2 ≤ (switchState A t₂).2 := by
  induction t₂, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [switchState]
    by_cases hs : ∃ n ≤ t + 1,
        Computability.prefixComplexityStage (t + 1)
          (Computability.prefixWord
            (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n) +
            (switchState A t).2 < n
    · rw [ite_eq_left hs]
      exact ih.trans (Nat.le_succ _)
    · rw [ite_eq_right hs]
      exact ih

private lemma switchState_no_switch_of_le (A : ℕ → Bool) {t : ℕ} {c₀ : ℕ}
    (hc : c₀ ≤ (switchState A t).2)
    (hdef : ∀ n : ℕ, n ≤ Computability.prefixComplexity
      (Computability.prefixWord
        (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n) +
      c₀) : switchState A (t + 1) = switchState A t := by
  dsimp only [switchState]
  have hnot : ¬ ∃ n ≤ t + 1,
      Computability.prefixComplexityStage (t + 1)
        (Computability.prefixWord
          (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n) +
          (switchState A t).2 < n := by
    rintro ⟨n, -, hlt⟩
    have hK := Computability.prefixComplexity_le_prefixComplexityStage (t + 1)
      (Computability.prefixWord
        (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n)
    have hdefn := hdef n
    omega
  simp [hnot]

private lemma switchState_const_until {A : ℕ → Bool} {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂)
    (hmin : ∀ u, t₁ ≤ u → u < t₂ → switchState A (u + 1) = switchState A u) :
    switchState A t₂ = switchState A t₁ := by
  induction t₂, ht₁₂ using Nat.le_induction with
  | base => rfl
  | succ u hu ih => exact (hmin u hu (Nat.lt_succ_self u)).trans (ih fun v hv1 hv2 ↦
      hmin v hv1 (Nat.lt_succ_of_lt hv2))

private lemma switchState_stabilizes {A : ℕ → Bool}
    (hsplit : Computability.seqEven A ∈ MLR ∨ Computability.seqOdd A ∈ MLR) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, switchState A t = switchState A t₀ := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ t₀ : ℕ, ∃ t ≥ t₀, switchState A (t + 1) ≠ switchState A t := by
    intro t₀
    by_contra hall
    push Not at hall
    have hconst : ∀ t ≥ t₀, switchState A t = switchState A t₀ := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => exact (hall t ht).trans ih
    obtain ⟨t, ht, hne⟩ := hnot t₀
    exact hne (hconst t ht)
  have hsucc : ∀ t : ℕ, switchState A (t + 1) ≠ switchState A t →
      (switchState A (t + 1)).1 = !(switchState A t).1 ∧
        (switchState A (t + 1)).2 = (switchState A t).2 + 1 := by
    intro t hne
    rw [switchState] at hne ⊢
    by_cases hs : ∃ n ≤ t + 1,
        Computability.prefixComplexityStage (t + 1)
          (Computability.prefixWord
            (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) n) +
            (switchState A t).2 < n
    · rw [ite_eq_left hs]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hs] at hne; exact False.elim (hne rfl)
  have hunbounded : ∀ c₀ : ℕ, ∃ t : ℕ, c₀ ≤ (switchState A t).2 := by
    intro c₀
    induction c₀ with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ c ih =>
      obtain ⟨t₁, ht₁⟩ := ih
      obtain ⟨t₂, ht₂, hne₂⟩ := hstep t₁
      obtain ⟨-, h2⟩ := hsucc t₂ hne₂
      have hle := switchState_snd_mono A ht₂
      exact ⟨t₂ + 1, by omega⟩
  have hexists_both : ∀ (b : Bool) (c₀ : ℕ),
      ∃ t : ℕ, (switchState A t).1 = b ∧ c₀ ≤ (switchState A t).2 := by
    intro b c₀
    obtain ⟨t₁, ht₁⟩ := hunbounded c₀
    by_cases hb : (switchState A t₁).1 = b
    · exact ⟨t₁, hb, ht₁⟩
    · obtain ⟨t₂, ht₂, hne₂⟩ := hstep t₁
      let P : ℕ → Prop := fun t ↦ t₁ ≤ t ∧ switchState A (t + 1) ≠ switchState A t
      let t_min := Nat.find (⟨t₂, ht₂, hne₂⟩ : ∃ t, P t)
      have ht_min_spec : P t_min := Nat.find_spec (⟨t₂, ht₂, hne₂⟩ : ∃ t, P t)
      have hmin_eq : switchState A t_min = switchState A t₁ :=
        switchState_const_until ht_min_spec.1 fun u hu1 hu2 ↦ by
          by_contra hne_u
          exact Nat.find_min (⟨t₂, ht₂, hne₂⟩ : ∃ t, P t) hu2 ⟨hu1, hne_u⟩
      obtain ⟨h1, h2⟩ := hsucc t_min ht_min_spec.2
      have hside : (switchState A (t_min + 1)).1 = b := by
        rw [h1, hmin_eq]
        cases b <;> cases hside1 : (switchState A t₁).1 <;> simp_all
      refine ⟨t_min + 1, hside, ?_⟩
      rw [h2, hmin_eq]
      omega
  rcases hsplit with h0 | h1
  · obtain ⟨c₀, hc₀⟩ := Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp h0
    obtain ⟨t, ht_side, ht_c⟩ := hexists_both false c₀
    obtain ⟨t', ht', hne'⟩ := hstep t
    let P : ℕ → Prop := fun s ↦ t ≤ s ∧ switchState A (s + 1) ≠ switchState A s
    let t_min := Nat.find (⟨t', ht', hne'⟩ : ∃ s, P s)
    have ht_min_spec : P t_min := Nat.find_spec (⟨t', ht', hne'⟩ : ∃ s, P s)
    have hmin_eq : switchState A t_min = switchState A t :=
      switchState_const_until ht_min_spec.1 fun u hu1 hu2 ↦ by
        by_contra hne_u
        exact Nat.find_min (⟨t', ht', hne'⟩ : ∃ s, P s) hu2 ⟨hu1, hne_u⟩
    have hno : switchState A (t_min + 1) = switchState A t_min := by
      refine switchState_no_switch_of_le A (c₀ := c₀) (hmin_eq ▸ ht_c) ?_
      rw [hmin_eq, ht_side]
      simpa using hc₀
    exact ht_min_spec.2 hno
  · obtain ⟨c₁, hc₁⟩ := Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp h1
    obtain ⟨t, ht_side, ht_c⟩ := hexists_both true c₁
    obtain ⟨t', ht', hne'⟩ := hstep t
    let P : ℕ → Prop := fun s ↦ t ≤ s ∧ switchState A (s + 1) ≠ switchState A s
    let t_min := Nat.find (⟨t', ht', hne'⟩ : ∃ s, P s)
    have ht_min_spec : P t_min := Nat.find_spec (⟨t', ht', hne'⟩ : ∃ s, P s)
    have hmin_eq : switchState A t_min = switchState A t :=
      switchState_const_until ht_min_spec.1 fun u hu1 hu2 ↦ by
        by_contra hne_u
        exact Nat.find_min (⟨t', ht', hne'⟩ : ∃ s, P s) hu2 ⟨hu1, hne_u⟩
    have hno : switchState A (t_min + 1) = switchState A t_min := by
      refine switchState_no_switch_of_le A (c₀ := c₁) (hmin_eq ▸ ht_c) ?_
      rw [hmin_eq, ht_side]
      simpa using hc₁
    exact ht_min_spec.2 hno

private lemma switchState_final_random {A : ℕ → Bool} {t₀ : ℕ}
    (ht₀ : ∀ t ≥ t₀, switchState A t = switchState A t₀) :
    (if (switchState A t₀).1 then Computability.seqOdd A else Computability.seqEven A) ∈ MLR := by
  let S := if (switchState A t₀).1 then Computability.seqOdd A else Computability.seqEven A
  change S ∈ MLR
  rw [mem_MLR, Computability.isMartinLofRandom_iff_isPrefixComplexRandom,
    Computability.isPrefixComplexRandom_iff]
  refine ⟨(switchState A t₀).2, fun n ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s₀, hs₀⟩ := Computability.exists_forall_prefixComplexityStage_eq
    (Computability.prefixWord S n)
  let t := max t₀ (max n s₀)
  have ht_ge : t₀ ≤ t := le_max_left t₀ _
  have hnt : n ≤ t + 1 := Nat.le_succ_of_le ((le_max_left n s₀).trans (le_max_right t₀ _))
  have hst : s₀ ≤ t + 1 := Nat.le_succ_of_le ((le_max_right n s₀).trans (le_max_right t₀ _))
  have hstate_t : switchState A t = switchState A t₀ := ht₀ t ht_ge
  have hstate_succ : switchState A (t + 1) = switchState A t₀ :=
    ht₀ (t + 1) (ht_ge.trans (Nat.le_succ t))
  have hex : ∃ m ≤ t + 1,
      Computability.prefixComplexityStage (t + 1)
        (Computability.prefixWord
          (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) m) +
        (switchState A t).2 < m := by
    refine ⟨n, hnt, ?_⟩
    have hKeq : Computability.prefixComplexityStage (t + 1) (Computability.prefixWord S n) =
        Computability.prefixComplexity (Computability.prefixWord S n) := hs₀ (t + 1) hst
    have hSeq : (if (switchState A t).1 then Computability.seqOdd A else Computability.seqEven A) =
        S := by
      simp [S, hstate_t]
    rw [hSeq, hKeq, hstate_t]
    exact hlt
  have hsw : switchState A (t + 1) = (!(switchState A t).1, (switchState A t).2 + 1) := by
    dsimp only [switchState]
    simp [hex]
  have h1 : (switchState A (t + 1)).1 = (switchState A t₀).1 := congrArg Prod.fst hstate_succ
  rw [hsw, hstate_t] at h1
  cases hside : (switchState A t₀).1 <;> simp_all

end SwitchingReduction

section MainResults

/-- Explicit truth-table Medvedev reduction with linear use bound: there exists a single-oracle
code `c` with truth-table use bound `φ(n) = 2 * n` uniformly mapping every Kolmogorov–Loveland
random sequence `A ∈ KLR` to a Martin-Löf random sequence `evalTotalSeq c A _ ∈ MLR`. -/
theorem exists_truthTableReduction_MLR_KLR :
    ∃ (c : TauCeti.Oracle.Single.Code)
      (h : Computability.IsTruthTableReduction c (fun n ↦ 2 * n)),
      ∀ A ∈ KLR, Computability.evalTotalSeq c A (h.isTotalOn A) ∈ MLR := by
  let φ : ℕ → ℕ := fun n ↦ 2 * n
  have hφ : Computable φ :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  obtain ⟨c, hc_tt, hc_eq⟩ :=
    Computability.exists_truthTableReduction_of_computable_prefix computable₂_switchEvalShift hφ
  refine ⟨c, hc_tt, fun A hA ↦ ?_⟩
  have hsplit : Computability.seqEven A ∈ MLR ∨ Computability.seqOdd A ∈ MLR :=
    merkle_klr_split_even_odd hA
  obtain ⟨t₀, ht₀⟩ := switchState_stabilizes hsplit
  have hfinal := switchState_final_random ht₀
  let S := if (switchState A t₀).1 then Computability.seqOdd A else Computability.seqEven A
  let Y := Computability.evalTotalSeq c A (hc_tt.isTotalOn A)
  have hev : (fun s ↦ Y (s + 1)) =ᶠ[Filter.atTop] S := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici t₀, Filter.mem_atTop t₀, fun s hs ↦ ?_⟩
    change Computability.evalTotalSeq c A (hc_tt.isTotalOn A) (s + 1) = S s
    rw [hc_eq A (s + 1) (hc_tt.isTotalOn A)]
    change switchEval (Computability.prefixWord A (2 * (s + 1))) s = S s
    rw [switchEval_prefixWord A s]
    simp only [S, ht₀ s hs]
    cases (switchState A t₀).1 <;> rfl
  have hshift : Computability.IsMartinLofRandom (fun s ↦ Y (s + 1)) :=
    (Computability.isMartinLofRandom_congr_atTop hev).mpr hfinal
  rw [mem_MLR, Computability.isMartinLofRandom_iff_isPrefixComplexRandom]
  exact (Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp hshift).of_shift

/-- **Truth-table Medvedev reduction (`MLR ≤_tt,s KLR`)**: `MLR` is truth-table Medvedev reducible
to `KLR`. -/
theorem truthTableMedvedevReducible_MLR_KLR :
    Computability.TruthTableMedvedevReducible MLR KLR := by
  obtain ⟨c, h, hc⟩ := exists_truthTableReduction_MLR_KLR
  exact ⟨c, fun n ↦ 2 * n, h, fun A hA ↦ ⟨h.isTotalOn A, hc A hA⟩⟩

/-- Medvedev reduction of Martin-Löf randomness to Kolmogorov–Loveland randomness
(`MLR ≤_s KLR`). -/
theorem medvedevReducible_MLR_KLR : Computability.MedvedevReducible MLR KLR :=
  truthTableMedvedevReducible_MLR_KLR.medvedevReducible

/-- **Truth-table Medvedev equivalence (`MLR ≡_tt,s KLR`)**: `MLR` and `KLR` are truth-table
Medvedev equivalent. -/
theorem truthTableMedvedevEquivalent_MLR_KLR :
    Computability.TruthTableMedvedevReducible MLR KLR ∧
      Computability.TruthTableMedvedevReducible KLR MLR := by
  refine ⟨truthTableMedvedevReducible_MLR_KLR, ?_⟩
  let φ : ℕ → ℕ := fun n ↦ n + 1
  have hφ : Computable φ := Primrec.succ.to_comp
  let f : List Bool → ℕ → Bool := fun σ n ↦ σ.getD n false
  have hf : Computable₂ f :=
    Computable₂.mk ((Primrec.list_getD false).to_comp.comp Computable.fst Computable.snd)
  obtain ⟨c, hc_tt, hc_eq⟩ := Computability.exists_truthTableReduction_of_computable_prefix hf hφ
  refine ⟨c, φ, hc_tt, fun A hA ↦ ⟨hc_tt.isTotalOn A, ?_⟩⟩
  have heq : Computability.evalTotalSeq c A (hc_tt.isTotalOn A) = A := by
    funext n
    rw [hc_eq A n (hc_tt.isTotalOn A)]
    exact Computability.getD_prefixWord A (Nat.lt_succ_self n) false
  rw [heq]
  exact MLR_subset_KLR hA

/-- **Medvedev equivalence (`MLR ≡_s KLR`)**: `MLR` and `KLR` lie in the same Medvedev degree. -/
theorem medvedevEquivalent_MLR_KLR :
    Computability.MedvedevReducible MLR KLR ∧ Computability.MedvedevReducible KLR MLR :=
  ⟨medvedevReducible_MLR_KLR, Computability.MedvedevReducible.of_subset MLR_subset_KLR⟩

end MainResults

end Papers.arxiv_2104_13511

end
