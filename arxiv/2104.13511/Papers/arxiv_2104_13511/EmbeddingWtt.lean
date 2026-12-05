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

public import Mathlib.Data.Nat.Nth
public import PaperLib.Computability.AlgorithmicRandomness.KolmogorovLoveland
public import PaperLib.Computability.TuringDegree.Medvedev
public import Papers.arxiv_2104_13511.Defs
public import Papers.arxiv_2104_13511.DoubleSegment
public import Papers.arxiv_2104_13511.KLRMedvedev

import Mathlib.Computability.Primrec.List
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import PaperLib.Computability.Simple.Cohesive
import PaperLib.Computability.TuringDegree.Basic
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.TuringDegree.PostHierarchy
import TauCeti.Computability.Primrec.Bitwise

/-!
# Turing-Degree Embeddings, Weak Truth-Table Non-Reduction, Figure 1, and Final Remark

This module formalizes the Turing-degree embedding theorems, weak truth-table reducibility and
weak truth-table Medvedev degrees, Theorem `\ref{tt}`, the complete diagram of truth-table
Medvedev reductions and non-reduction in Figure 1 (``), and the final remark
on squaring-repetition wtt-equivalence collapsing all effective dimensions to `0` from Bjørn
Kjos-Hanssen and David J. Webb, *KL-randomness and effective dimension under strong reducibility*
(`arXiv:2104.13511`).

## Main declarations

- `Papers.arxiv_2104_13511.immunity_lemma`: Lemma `\ref{immlem}`.
- `Papers.arxiv_2104_13511.si_delta_one_embedding`,
  `Papers.arxiv_2104_13511.is_delta_one_embedding`: the `si-Δ⁰₁` (`\ref{delembedding}`) and
  `is-Δ⁰₁` (`main.tex:456-458`) Turing-degree embedding theorems.
- `Papers.arxiv_2104_13511.wttReducible_iff`: WTT reducibility (`main.tex:462-463`) on
  `Computability.WttReducible`.
- `Papers.arxiv_2104_13511.tripleJoin`, `Papers.arxiv_2104_13511.wttScale`,
  `Papers.arxiv_2104_13511.wttCumSum`, `Papers.arxiv_2104_13511.wtt_nonreduction`,
  `Papers.arxiv_2104_13511.not_truthTableMedvedevReducible_dimSI_one_of_not_turingReducible`:
  Theorem `\ref{tt}` (`main.tex:464-516`, including Claims 1 and 2) and its dotted-arrow
  truth-table Medvedev non-reduction corollary.
- `Papers.arxiv_2104_13511.dimHOneProblem`, `Papers.arxiv_2104_13511.dimPOneProblem`,
  `Papers.arxiv_2104_13511.dimIOneProblem`, `Papers.arxiv_2104_13511.dimCPOneProblem`,
  `Papers.arxiv_2104_13511.dimSIDeltaOneProblem`, `Papers.arxiv_2104_13511.figure1_diagram`:
  all 10 solid truth-table Medvedev reduction arrows and the dotted non-reduction arrow in
  Figure 1 (`main.tex:99-113`).
- `Papers.arxiv_2104_13511.WttMedvedevReducible`,
  `Papers.arxiv_2104_13511.not_wttMedvedevReducible_dimSI_one_of_not_turingReducible`,
  `Papers.arxiv_2104_13511.wttMedvedevReducible_dimSIDeltaOneProblem_iff`,
  `Papers.arxiv_2104_13511.truthTableMedvedevReducible_dimSIDeltaOneProblem_iff`,
  `Papers.arxiv_2104_13511.exists_not_turingReducible`: weak truth-table Medvedev reducibility,
  order-embedding of the Turing degrees into the wtt- and tt-Medvedev degrees (Abstract,
  `main.tex:79-80`), and non-vacuity witness `A ≰_T B`.
- `Papers.arxiv_2104_13511.sqRepeat`, `Papers.arxiv_2104_13511.exists_wttEquiv_dimP_eq_zero`:
  Final Remark (`main.tex:517-524`) showing that the squaring-repetition truth-table reduction is
  wtt-equivalent to the input while forcing `dimP = dimH = dimCP = dimI = 0`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.13511`):
- Abstract (lines 79–80) and Figure 1 (``, lines 99–113).
- `` (line 440), `` (line 446), `main.tex:456-458`,
  `main.tex:462-463`, `` (lines 464–516), and Final Remark (lines 517–524).

## Formalization Notes

Theorem `\ref{tt}` is proved unconditionally in its exact published statement; see
`README.md#formalization-notes` for minor proof-construction adjustments (`g(n)` dominating
`n + 1` and selector `{3 * j | j ∈ S₀}` with `segIndex ℓ`).
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section ImmunityAndEmbeddings

/-- Immunity Lemma: if `A` is not Turing reducible to `B` on Cantor space `ℕ → Bool`, then there
exists an infinite set `S : Set ℕ` Turing reducible to `A` that is `Δ⁰₁(B)`-immune. -/
theorem immunity_lemma {A B : ℕ → Bool}
    (hAB : ¬ TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle) :
    ∃ S : Set ℕ, S.Infinite ∧ TuringReducible S.oracle (Computability.toSet A).oracle ∧
      Set.ClassImmune (Set.infiniteDeltaClass (Computability.toSet B) 1) S :=
  Set.exists_turingReducible_and_classImmune_of_not_turingReducible hAB

private lemma infiniteDeltaClass_one_subset_of_turingReducible {A B : Set ℕ}
    (hAB : TuringReducible A.oracle B.oracle) :
    Set.infiniteDeltaClass A 1 ⊆ Set.infiniteDeltaClass B 1 :=
  fun _ hN ↦ ⟨hN.1, hN.2.mono_oracle hAB⟩

/-- Order embedding of Turing reducibility into `dimSI Δ⁰₁(·)`: for any `A, B : ℕ → Bool`,
`A ≤_T B` if and only if `∀ X : ℕ → Bool, dimSI Δ⁰₁(A) X ≤ dimSI Δ⁰₁(B) X`. -/
theorem si_delta_one_embedding (A B : ℕ → Bool) :
    TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle ↔
      ∀ X : ℕ → Bool,
        dimSI (Set.infiniteDeltaClass (Computability.toSet A) 1) X ≤
          dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1) X := by
  constructor
  · intro hAB X
    exact dimSI_mono (infiniteDeltaClass_one_subset_of_turingReducible hAB)
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet A) 1⟩
      (fun _ hN ↦ hN.1) X
  · intro hle
    by_contra hAB
    obtain ⟨S₀, hS₀_inf, hS₀_red, hS₀_imm⟩ := immunity_lemma hAB
    have hS₀_delta : S₀ ∈ Set.infiniteDeltaClass (Computability.toSet A) 1 :=
      ⟨hS₀_inf, PaperLib.ArithmeticalHierarchy.isDelta_one_mem_iff_turingReducible.mpr hS₀_red⟩
    obtain ⟨X, hX₁, hX₀⟩ := exists_dimSI_eq_one_and_dimSI_eq_zero
      (𝒞 := Set.infiniteDeltaClass (Computability.toSet A) 1)
      (ℬ := Set.infiniteDeltaClass (Computability.toSet B) 1)
      (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass (Computability.toSet A) 1)
      (isComputableBoundImageClosed_infiniteDeltaClass (Computability.toSet A) 1)
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
      (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass (Computability.toSet B) 1)
      (isComputableBoundImageClosed_infiniteDeltaClass (Computability.toSet B) 1)
      hS₀_delta hS₀_imm
    have h := hle X
    rw [hX₁, hX₀] at h
    linarith

/-- Dual order embedding of Turing reducibility into `dimIS Δ⁰₁(·)`: for any `A, B : ℕ → Bool`,
`A ≤_T B` if and only if `∀ X : ℕ → Bool, dimIS Δ⁰₁(B) X ≤ dimIS Δ⁰₁(A) X`. -/
theorem is_delta_one_embedding (A B : ℕ → Bool) :
    TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle ↔
      ∀ X : ℕ → Bool,
        dimIS (Set.infiniteDeltaClass (Computability.toSet B) 1) X ≤
          dimIS (Set.infiniteDeltaClass (Computability.toSet A) 1) X := by
  constructor
  · intro hAB X
    exact dimIS_anti (infiniteDeltaClass_one_subset_of_turingReducible hAB)
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet A) 1⟩
      (fun _ hN ↦ hN.1) X
  · intro hle
    by_contra hAB
    obtain ⟨S₀, hS₀_inf, hS₀_red, hS₀_imm⟩ := immunity_lemma hAB
    have hS₀_delta : S₀ ∈ Set.infiniteDeltaClass (Computability.toSet A) 1 :=
      ⟨hS₀_inf, PaperLib.ArithmeticalHierarchy.isDelta_one_mem_iff_turingReducible.mpr hS₀_red⟩
    obtain ⟨X, hX₁, hX₀⟩ := exists_dimIS_eq_one_and_dimIS_eq_zero
      (𝒞 := Set.infiniteDeltaClass (Computability.toSet A) 1)
      (ℬ := Set.infiniteDeltaClass (Computability.toSet B) 1)
      (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass (Computability.toSet A) 1)
      (isComputableBoundImageClosed_infiniteDeltaClass (Computability.toSet A) 1)
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
      (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass (Computability.toSet B) 1)
      (isComputableBoundImageClosed_infiniteDeltaClass (Computability.toSet B) 1)
      hS₀_delta hS₀_imm
    have h := hle X
    rw [hX₁, hX₀] at h
    linarith

/-- Characterization of weak truth-table reducibility `A ≤_wtt B` on Cantor space `ℕ → Bool` via a
single-oracle code `c` with computable use bound `f`. -/
theorem wttReducible_iff (A B : ℕ → Bool) :
    Computability.WttReducible A B ↔
      ∃ (c : TauCeti.Oracle.Single.Code) (f : ℕ → ℕ),
        Computability.IsWttReduction c f ∧
          ∃ h : Computability.IsTotalOn c B, Computability.evalTotalSeq c B h = A :=
  Computability.wttReducible_iff

end ImmunityAndEmbeddings

section WttScaleAndTheorem

/-- Triple recursive join $\bigoplus_{i=0}^2 A_i = \{3k + j \mid k \in A_j,\, 0 \le j \le 2\}$. -/
def tripleJoin (A₀ A₁ A₂ : Set ℕ) : Set ℕ :=
  {3 * k | k ∈ A₀} ∪ {3 * k + 1 | k ∈ A₁} ∪ {3 * k + 2 | k ∈ A₂}

/-- Definitional unfolding of `Papers.arxiv_2104_13511.tripleJoin`. -/
lemma tripleJoin_def (A₀ A₁ A₂ : Set ℕ) :
    tripleJoin A₀ A₁ A₂ = {3 * k | k ∈ A₀} ∪ {3 * k + 1 | k ∈ A₁} ∪ {3 * k + 2 | k ∈ A₂} := rfl

@[simp, grind =] lemma three_mul_mem_tripleJoin (A₀ A₁ A₂ : Set ℕ) (k : ℕ) :
    3 * k ∈ tripleJoin A₀ A₁ A₂ ↔ k ∈ A₀ := by
  simp only [tripleJoin_def, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨j, hj, heq⟩ | ⟨j, -, heq⟩) | ⟨j, -, heq⟩)
    · obtain rfl : j = k := by omega
      exact hj
    · omega
    · omega
  · exact fun hk ↦ Or.inl (Or.inl ⟨k, hk, rfl⟩)

@[simp, grind =] lemma three_mul_add_one_mem_tripleJoin (A₀ A₁ A₂ : Set ℕ) (k : ℕ) :
    3 * k + 1 ∈ tripleJoin A₀ A₁ A₂ ↔ k ∈ A₁ := by
  simp only [tripleJoin_def, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨j, -, heq⟩ | ⟨j, hj, heq⟩) | ⟨j, -, heq⟩)
    · omega
    · obtain rfl : j = k := by omega
      exact hj
    · omega
  · exact fun hk ↦ Or.inl (Or.inr ⟨k, hk, rfl⟩)

@[simp, grind =] lemma three_mul_add_two_mem_tripleJoin (A₀ A₁ A₂ : Set ℕ) (k : ℕ) :
    3 * k + 2 ∈ tripleJoin A₀ A₁ A₂ ↔ k ∈ A₂ := by
  simp only [tripleJoin_def, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨j, -, heq⟩ | ⟨j, -, heq⟩) | ⟨j, hj, heq⟩)
    · omega
    · omega
    · obtain rfl : j = k := by omega
      exact hj
  · exact fun hk ↦ Or.inr ⟨k, hk, rfl⟩

/-- Monotone dominating use bound `g(n) = max (n + 1) ((Finset.range (n + 1)).sup f)`. -/
def wttDomBound (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (n + 1) ((Finset.range (n + 1)).sup f)

private lemma computable_wttDomBound {f : ℕ → ℕ} (hf : Computable f) :
    Computable (wttDomBound f) := by
  let supRec : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun k acc ↦ max acc (f k)) m
  have hsup_eq : ∀ m, supRec m = (Finset.range m).sup f := fun m ↦ by
    induction m with
    | zero => simp [supRec]
    | succ m ih => simp [supRec, Finset.range_add_one, ih, max_comm]
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ max p.2 (f p.1)) :=
    Computable₂.mk (Primrec.nat_max.to_comp.comp
      (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd)))
  have hsup_comp : Computable fun n ↦ supRec (n + 1) :=
    Computable.nat_rec Primrec.succ.to_comp (Computable.const 0) hstep
  exact (Primrec.nat_max.to_comp.comp Primrec.succ.to_comp hsup_comp).of_eq fun n ↦ by
    simp [wttDomBound, hsup_eq]

private lemma monotone_wttDomBound (f : ℕ → ℕ) : Monotone (wttDomBound f) := by
  intro a b hab
  exact max_le_max (Nat.add_le_add_right hab 1)
    (Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1)))

private lemma lt_wttDomBound (f : ℕ → ℕ) (n : ℕ) : n < wttDomBound f n :=
  (Nat.lt_add_one n).trans_le (le_max_left _ _)

private lemma sup_range_le_wttDomBound (f : ℕ → ℕ) (n : ℕ) :
    (Finset.range n).sup f ≤ wttDomBound f n :=
  (Finset.sup_mono (Finset.range_mono (Nat.le_add_right n 1))).trans (le_max_right _ _)

lemma exists_blockScale_gt (m : ℕ) : ∃ r : ℕ, m < blockScale r :=
  ⟨m + 1, by
    have h1 : m < 2 ^ (m + 1) := (Nat.lt_add_one m).trans Nat.lt_two_pow_self
    have h2 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
    exact h1.trans_le (by simpa [blockScale_def] using Nat.pow_le_pow_right (by decide) h2)⟩

/-- Least index `r` such that `m < blockScale r` (`min {r | m < 2^{r^2}}`). -/
def nextQuadIdx (m : ℕ) : ℕ :=
  Nat.findGreatest (fun r ↦ blockScale (r - 1) ≤ m) (m + 1)

private lemma computable_nextQuadIdx : Computable nextQuadIdx := by
  have hcomp_s : Computable blockScale :=
    (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id
      Primrec.id)).to_comp.of_eq fun _ ↦ rfl
  let step : ℕ → ℕ × ℕ → ℕ := fun m q ↦
    if blockScale q.1 ≤ m then q.1 + 1 else q.2
  let recFn : ℕ → ℕ → ℕ := fun m b ↦
    Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ step m (k, acc)) b
  have hcond : Computable fun q : ℕ × (ℕ × ℕ) ↦ decide (blockScale q.2.1 ≤ q.1) :=
    Primrec.nat_le.decide.to_comp.comp
      (hcomp_s.comp (Computable.fst.comp Computable.snd)) Computable.fst
  have hstep : Computable₂ step :=
    Computable₂.mk ((Computable.cond hcond
      (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).of_eq fun q ↦ by
        dsimp [step]; by_cases h : blockScale q.2.1 ≤ q.1 <;> simp [h])
  have hrec_comp : Computable fun m ↦ recFn m (m + 1) :=
    Computable.nat_rec Primrec.succ.to_comp (Computable.const 0) hstep
  refine hrec_comp.of_eq fun m ↦ ?_
  have heq : ∀ b : ℕ, recFn m b = Nat.findGreatest (fun r ↦ blockScale (r - 1) ≤ m) b := by
    intro b
    induction b with
    | zero => simp [recFn]
    | succ k ih =>
      rw [Nat.findGreatest_succ]
      change (if blockScale k ≤ m then k + 1 else recFn m k) = _
      simp [ih]
  exact heq (m + 1)

private lemma lt_blockScale_nextQuadIdx (m : ℕ) : m < blockScale (nextQuadIdx m) := by
  by_cases hm0 : m = 0
  · subst hm0
    exact blockScale_pos _
  · have hm1 : blockScale 0 ≤ m := by rw [blockScale_def]; omega
    have hle : nextQuadIdx m ≤ m + 1 := Nat.findGreatest_le (m + 1)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
      have h1 : m < 2 ^ (m + 1) := (Nat.lt_add_one m).trans Nat.lt_two_pow_self
      have h2 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
      exact h1.trans_le (by simpa [blockScale_def] using Nat.pow_le_pow_right (by decide) h2)
    · have hnot := Nat.findGreatest_is_greatest (Nat.lt_add_one (nextQuadIdx m)) hlt
      simpa using not_le.mp hnot

/-- Helper recursion for `(ℓ_k, λ_k)` parameterized by the step function `nextFn`. -/
def wttPairAux (nextFn : ℕ → ℕ) (k : ℕ) : ℕ × ℕ :=
  Nat.rec (1, 1) (fun _ p ↦ (nextFn (p.2 + p.1), p.2 + p.1)) k

/-- Coupled recursive state `(ℓ_k, λ_k)` with `(ℓ_0, λ_0) = (1, 1)`, `λ_{k+1} = λ_k + ℓ_k`, and
`ℓ_{k+1} = min {2^{n^2} | g(λ_{k+1}) < 2^{n^2}}`. -/
def wttPair (f : ℕ → ℕ) (k : ℕ) : ℕ × ℕ :=
  wttPairAux (fun m ↦ blockScale (nextQuadIdx (wttDomBound f m))) k

/-- Fast-growing scale sequence `ℓ_k` dominating the wtt use bound `f`. -/
def wttScale (f : ℕ → ℕ) (k : ℕ) : ℕ := (wttPair f k).1

/-- Cumulative threshold sequence `λ_k = 1 + ∑_{i < k} ℓ_i` paired with `wttScale f`. -/
def wttCumSum (f : ℕ → ℕ) (k : ℕ) : ℕ := (wttPair f k).2

lemma wttScale_zero (f : ℕ → ℕ) : wttScale f 0 = 1 := rfl
lemma wttCumSum_zero (f : ℕ → ℕ) : wttCumSum f 0 = 1 := rfl

lemma wttCumSum_succ (f : ℕ → ℕ) (k : ℕ) :
    wttCumSum f (k + 1) = wttCumSum f k + wttScale f k := rfl

lemma wttScale_succ (f : ℕ → ℕ) (k : ℕ) :
    wttScale f (k + 1) = blockScale (nextQuadIdx (wttDomBound f (wttCumSum f (k + 1)))) := rfl

private lemma computable_wttPairAux {nextFn : ℕ → ℕ} (hnext : Computable nextFn) :
    Computable (wttPairAux nextFn) := by
  let encRec : ℕ → ℕ := fun k ↦
    Nat.rec (motive := fun _ ↦ ℕ) (Nat.pair 1 1)
      (fun _ z ↦ Nat.pair (nextFn (z.unpair.2 + z.unpair.1)) (z.unpair.2 + z.unpair.1)) k
  have hsum : Computable fun q : ℕ × (ℕ × ℕ) ↦ q.2.2.unpair.2 + q.2.2.unpair.1 :=
    Primrec.nat_add.to_comp.comp
      ((Primrec.snd.comp Primrec.unpair).to_comp.comp (Computable.snd.comp Computable.snd))
      ((Primrec.fst.comp Primrec.unpair).to_comp.comp (Computable.snd.comp Computable.snd))
  have hnatPair : Computable₂ Nat.pair :=
    Computable₂.mk (Primrec.encode.to_comp.of_eq fun p : ℕ × ℕ ↦ rfl)
  have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × ℕ) ↦
      Nat.pair (nextFn (q.2.unpair.2 + q.2.unpair.1)) (q.2.unpair.2 + q.2.unpair.1)) :=
    Computable₂.mk (hnatPair.comp (hnext.comp hsum) hsum)
  have henc : Computable encRec :=
    Computable.nat_rec Computable.id (Computable.const (Nat.pair 1 1)) hstep
  have hpair_eq : ∀ k, (encRec k).unpair = wttPairAux nextFn k := fun k ↦ by
    induction k with
    | zero => simp [encRec, wttPairAux]
    | succ k ih =>
      change (Nat.pair (nextFn ((encRec k).unpair.2 + (encRec k).unpair.1))
        ((encRec k).unpair.2 + (encRec k).unpair.1)).unpair = _
      rw [Nat.unpair_pair, ih]
      rfl
  exact (Primrec.unpair.to_comp.comp henc).of_eq hpair_eq

private lemma computable_wttScale {f : ℕ → ℕ} (hf : Computable f) : Computable (wttScale f) := by
  have hcomp_s : Computable blockScale :=
    (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id
      Primrec.id)).to_comp.of_eq fun _ ↦ rfl
  have hnext : Computable (fun m ↦ blockScale (nextQuadIdx (wttDomBound f m))) :=
    hcomp_s.comp (computable_nextQuadIdx.comp (computable_wttDomBound hf))
  exact (Computable.fst.comp (computable_wttPairAux hnext)).of_eq fun _ ↦ rfl

private lemma wttScale_pos (f : ℕ → ℕ) : ∀ k : ℕ, 0 < wttScale f k
  | 0 => Nat.zero_lt_one
  | k + 1 => by rw [wttScale_succ]; exact blockScale_pos _

private lemma wttDomBound_lt_wttScale_succ (f : ℕ → ℕ) (k : ℕ) :
    wttDomBound f (wttCumSum f (k + 1)) < wttScale f (k + 1) := by
  rw [wttScale_succ]
  exact lt_blockScale_nextQuadIdx _

private lemma wttScale_le_wttCumSum_succ (f : ℕ → ℕ) (k : ℕ) :
    wttScale f k ≤ wttCumSum f (k + 1) := by
  rw [wttCumSum_succ]
  exact Nat.le_add_left _ _

private lemma wttScale_lt_succ (f : ℕ → ℕ) (k : ℕ) : wttScale f k < wttScale f (k + 1) := by
  have h1 : wttScale f k ≤ wttCumSum f (k + 1) := wttScale_le_wttCumSum_succ f k
  have h2 : wttCumSum f (k + 1) < wttDomBound f (wttCumSum f (k + 1)) := lt_wttDomBound f _
  exact (h1.trans_lt h2).trans (wttDomBound_lt_wttScale_succ f k)

private lemma strictMono_wttScale (f : ℕ → ℕ) : StrictMono (wttScale f) :=
  strictMono_nat_of_lt_succ (wttScale_lt_succ f)

private lemma wttScale_exists_idx (f : ℕ → ℕ) :
    ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ wttScale f k = blockScale r
  | 0 => ⟨0, le_rfl, rfl⟩
  | k + 1 => by
    obtain ⟨rk, hrk_ge, hrk_eq⟩ := wttScale_exists_idx f k
    let r' := nextQuadIdx (wttDomBound f (wttCumSum f (k + 1)))
    have hlt : blockScale rk < blockScale r' := by
      rw [← hrk_eq, ← wttScale_succ]
      exact wttScale_lt_succ f k
    have hrk_lt : rk < r' := by
      by_contra! hle
      exact hlt.not_ge (strictMono_blockScale.monotone hle)
    exact ⟨r', Nat.succ_le_of_lt (hrk_ge.trans_lt hrk_lt), wttScale_succ f k⟩

private lemma two_pow_mul_wttScale_le (f : ℕ → ℕ) (k : ℕ) :
    2 ^ (2 * k + 1) * wttScale f k ≤ wttScale f (k + 1) := by
  obtain ⟨rk, hrk_ge, hrk_eq⟩ := wttScale_exists_idx f k
  let r' := nextQuadIdx (wttDomBound f (wttCumSum f (k + 1)))
  have hlt : blockScale rk < blockScale r' := by
    rw [← hrk_eq, ← wttScale_succ]
    exact wttScale_lt_succ f k
  have hrk1 : rk + 1 ≤ r' := by
    by_contra! hlt'
    exact hlt.not_ge (strictMono_blockScale.monotone (Nat.lt_succ_iff.mp hlt'))
  calc 2 ^ (2 * k + 1) * wttScale f k
      ≤ 2 ^ (2 * rk + 1) * blockScale rk := by
        rw [hrk_eq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = blockScale (rk + 1) := two_pow_mul_blockScale rk
    _ ≤ blockScale r' := strictMono_blockScale.monotone hrk1
    _ = wttScale f (k + 1) := (wttScale_succ f k).symm

private lemma sq_le_two_pow_of_four {e : ℕ} (he : 4 ≤ e) : e * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hquad : 2 * k + 1 ≤ k * k := by nlinarith
    calc (k + 1) * (k + 1)
        = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := Nat.add_le_add_left hquad _
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

private lemma exists_log2_bound (A B : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, A * Nat.log2 n + B ≤ n := by
  let E := max 4 (max (A + 1) (B + 1))
  refine ⟨2 ^ E, fun n hn ↦ ?_⟩
  have h16 : 16 ≤ 2 ^ E :=
    (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide) (le_max_left 4 _)
  have hn0 : n ≠ 0 := by omega
  have hEn : E ≤ Nat.log2 n := (Nat.le_log2 hn0).mpr hn
  have h4 : 4 ≤ Nat.log2 n := (le_max_left 4 _).trans hEn
  have hA : A + 1 ≤ Nat.log2 n := ((le_max_left _ _).trans (le_max_right 4 _)).trans hEn
  have hB : B + 1 ≤ Nat.log2 n := ((le_max_right _ _).trans (le_max_right 4 _)).trans hEn
  have hsq : Nat.log2 n * Nat.log2 n ≤ 2 ^ Nat.log2 n := sq_le_two_pow_of_four h4
  have hlog : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
  have hmul : A * Nat.log2 n ≤ (Nat.log2 n - 1) * Nat.log2 n :=
    Nat.mul_le_mul_right _ (by omega)
  have hprod : (Nat.log2 n - 1) * Nat.log2 n + Nat.log2 n = Nat.log2 n * Nat.log2 n := by
    calc (Nat.log2 n - 1) * Nat.log2 n + Nat.log2 n
        = (Nat.log2 n - 1 + 1) * Nat.log2 n := by ring
      _ = Nat.log2 n * Nat.log2 n := by rw [Nat.sub_add_cancel (by omega)]
  exact (by omega : A * Nat.log2 n + B ≤ Nat.log2 n * Nat.log2 n).trans (hsq.trans hlog)

/-- Weak truth-table non-reduction for relativized `si`-dimension: if `A` is not Turing reducible
to `B`, then for every weak truth-table reduction `(c, f)` (`Computability.IsWttReduction c f`)
there exists `X : ℕ → Bool` such that `dimSI Δ⁰₁(A) X = 1` and either `¬ IsTotalOn c X` or
`dimSI Δ⁰₁(B) (evalTotalSeq c X h) = 0`. -/
theorem wtt_nonreduction {A B : ℕ → Bool}
    (hAB : ¬ TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle)
    {c : TauCeti.Oracle.Single.Code} {f : ℕ → ℕ} (hcf : Computability.IsWttReduction c f) :
    ∃ X : ℕ → Bool,
      dimSI (Set.infiniteDeltaClass (Computability.toSet A) 1) X = 1 ∧
        (¬ Computability.IsTotalOn c X ∨
          ∃ h : Computability.IsTotalOn c X,
            dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1)
              (Computability.evalTotalSeq c X h) = 0) := by
  obtain ⟨S₀, hS₀_inf, hS₀_red, hS₀_imm⟩ := immunity_lemma hAB
  obtain ⟨R, hR⟩ := Computability.exists_isMartinLofRandom
  have hf_comp : Computable f := hcf.computable
  set ℓ := wttScale f
  let P : Set ℕ := {3 * j | j ∈ S₀}
  set X : ℕ → Bool := segSeq ℓ (fun k ↦ k ∈ P) R
  refine ⟨X, ?_, ?_⟩
  · -- Claim 1: `dimSI Δ⁰₁(A) X = 1`
    have hS₀_delta : S₀ ∈ Set.infiniteDeltaClass (Computability.toSet A) 1 :=
      ⟨hS₀_inf, PaperLib.ArithmeticalHierarchy.isDelta_one_mem_iff_turingReducible.mpr hS₀_red⟩
    let h_map : ℕ → ℕ := fun j ↦ ℓ (3 * j + 1)
    have hh_comp : Computable h_map :=
      (computable_wttScale hf_comp).comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 3) Computable.id) (Computable.const 1))
    have hh_mono : StrictMono h_map :=
      (strictMono_wttScale f).comp (strictMono_nat_of_lt_succ fun _ ↦ by omega)
    have hh_img_mem : h_map '' S₀ ∈ Set.infiniteDeltaClass (Computability.toSet A) 1 :=
      isComputableBoundImageClosed_infiniteDeltaClass (Computability.toSet A) 1 hS₀_delta hh_comp
        Primrec.succ.to_comp fun j ↦ Nat.lt_succ_of_le (hh_mono.id_le j)
    have hh_range : Set.range (fun k ↦ ℓ (3 * Nat.nth (· ∈ S₀) k + 0 + 1)) = h_map '' S₀ := by
      change Set.range (h_map ∘ Nat.nth (· ∈ S₀)) = h_map '' S₀
      rw [Set.range_comp, Nat.range_nth_of_infinite (p := (· ∈ S₀)) hS₀_inf]
      rfl
    obtain ⟨hf_mono, hf_lim⟩ := tendsto_segSeq_random_right_endpoints (strictMono_wttScale f)
      (wttScale_pos f) (two_pow_mul_wttScale_le f) (by decide : 1 ≤ 3) 0 hS₀_inf hR
      (fun k ↦ k ∈ P) (fun j hj ↦ ⟨j, hj, rfl⟩)
    exact sequence_lemma_si_of_seq (ℬ := Set.infiniteDeltaClass (Computability.toSet A) 1)
      (fun _ hN ↦ hN.1) (isFiniteRemovalClosed_infiniteDeltaClass (Computability.toSet A) 1)
      hf_mono (hh_range ▸ hh_img_mem) hf_lim
  · -- Claim 2: either not total, or `dimSI Δ⁰₁(B) (evalTotalSeq c X h) = 0`
    by_cases htot : Computability.IsTotalOn c X
    · refine Or.inr ⟨htot, ?_⟩
      set Y := Computability.evalTotalSeq c X htot
      have hge : 0 ≤ dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1) Y :=
        zero_le_dimSI ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
          (fun _ hN ↦ hN.1) Y
      refine le_antisymm ?_ hge
      rw [dimSI_def]
      refine csSup_le
        ⟨_, Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1, rfl⟩ ?_
      rintro _ ⟨N, hN, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      obtain ⟨C_wtt, hC_wtt⟩ :=
        Computability.prefixComplexity_prefixWord_evalTotalSeq_le_two_log_of_zero_pad hcf
      let c_tot := C_wtt + Computability.prefixComplexityBoundConst
      obtain ⟨N_log, hN_log⟩ := exists_log2_bound (2 * 2 * (q + 1)) (2 * c_tot * (q + 1))
      have hinf_bad := exists_infinitely_many_not_mem_of_classImmune
        (ℬ := Set.infiniteDeltaClass (Computability.toSet B) 1)
        (fun _ hM ↦ hM.1)
        (isFiniteRemovalClosed_infiniteDeltaClass (Computability.toSet B) 1)
        (isComputableBoundImageClosed_infiniteDeltaClass (Computability.toSet B) 1)
        (strictMono_wttScale f) (computable_wttScale hf_comp) 3 (by decide)
        (computable_wttDomBound hf_comp) (fun n ↦ (lt_wttDomBound f n).le) hS₀_imm hN
      let M_idx : ℕ := 2 * (q + 1) + 4
      obtain ⟨n, ⟨hnN, hℓ3_le, ha_notS₀⟩, hngt⟩ :=
        hinf_bad.exists_gt (max N_log (ℓ M_idx))
      have hn_ge_log : N_log ≤ n := (le_max_left _ _).trans hngt.le
      have hn_gt_scale : ℓ M_idx < wttDomBound f n :=
        ((le_max_right N_log _).trans_lt hngt).trans (lt_wttDomBound f n)
      have hℓ0_le : ℓ 0 ≤ wttDomBound f n :=
        ((strictMono_wttScale f).monotone (Nat.zero_le 3)).trans hℓ3_le
      set a : ℕ := segIndex ℓ (wttDomBound f n)
      have hspec : ℓ a ≤ wttDomBound f n ∧ wttDomBound f n < ℓ (a + 1) :=
        segIndex_spec (strictMono_wttScale f) hℓ0_le
      have ha_ge_M : M_idx ≤ a := by
        by_contra! hlt
        have h1 : wttDomBound f n < ℓ (a + 1) := hspec.2
        have h2 : ℓ (a + 1) ≤ ℓ M_idx := (strictMono_wttScale f).monotone hlt
        omega
      have ha2 : 2 ≤ a := by omega
      have ha1 : 1 ≤ a := by omega
      have ha_notP : a ∉ P := by
        rintro ⟨j, hjS₀, hjeq⟩
        have hjdiv : a / 3 = j := by omega
        exact ha_notS₀ (hjdiv ▸ hjS₀)
      have ha1_notP : a - 1 ∉ P := by
        rintro ⟨j, hjS₀, hjeq⟩
        have hjdiv : a / 3 = j := by omega
        exact ha_notS₀ (hjdiv ▸ hjS₀)
      have ha2_notP : a - 2 ∉ P := by
        rintro ⟨j, hjS₀, hjeq⟩
        have hjdiv : a / 3 = j := by omega
        exact ha_notS₀ (hjdiv ▸ hjS₀)
      have hzero_pad : ∀ j, ℓ (a - 2) ≤ j → j < (Finset.range n).sup f → X j = false := by
        intro j hj_lo hj_hi
        have hj_lt_a1 : j < ℓ (a + 1) :=
          (hj_hi.trans_le (sup_range_le_wttDomBound f n)).trans hspec.2
        by_cases hj1 : j < ℓ (a - 1)
        · have heq : a - 2 + 1 = a - 1 := by omega
          exact segSeq_eq_false_of_not_mem (strictMono_wttScale f) R hj_lo (heq ▸ hj1) ha2_notP
        · by_cases hj2 : j < ℓ a
          · have heq : a - 1 + 1 = a := by omega
            exact segSeq_eq_false_of_not_mem (strictMono_wttScale f) R (not_lt.mp hj1)
              (heq ▸ hj2) ha1_notP
          · exact segSeq_eq_false_of_not_mem (strictMono_wttScale f) R (not_lt.mp hj2) hj_lt_a1
              ha_notP
      have hKwtt := hC_wtt X htot n (ℓ (a - 2)) hzero_pad
      have hKpref := Computability.prefixComplexityBoundConst_spec
        (Computability.prefixWord X (ℓ (a - 2)))
      rw [Computability.length_prefixWord] at hKpref
      have hKY : Computability.prefixComplexity (Computability.prefixWord Y n) ≤
          2 * ℓ (a - 2) + 2 * Nat.log2 n + c_tot := by
        dsimp only [Y, c_tot]
        omega
      -- Show `wttCumSum f a < n`, hence `ℓ (a - 1) ≤ n`
      have hlam_lt_n : wttCumSum f a < n := by
        by_contra! hn_le_lam
        have hg_le : wttDomBound f n ≤ wttDomBound f (wttCumSum f a) :=
          monotone_wttDomBound f hn_le_lam
        have ha_succ : a - 1 + 1 = a := Nat.sub_add_cancel ha1
        have hdom_lt : wttDomBound f (wttCumSum f a) < ℓ a := by
          simpa [ℓ, ha_succ] using wttDomBound_lt_wttScale_succ f (a - 1)
        exact (hg_le.trans_lt hdom_lt).not_ge hspec.1
      have hℓa1_le_n : ℓ (a - 1) ≤ n := by
        have ha_succ : a - 1 + 1 = a := Nat.sub_add_cancel ha1
        have h1 : ℓ (a - 1) ≤ wttCumSum f a := by
          simpa [ℓ, ha_succ] using wttScale_le_wttCumSum_succ f (a - 1)
        exact h1.trans hlam_lt_n.le
      have hpow_step : 4 * (q + 1) ≤ 2 ^ (2 * (a - 2) + 1) := by
        have h1 : 4 * (q + 1) ≤ 2 * (2 * (a - 2) + 1) := by omega
        have h2 : 2 * (2 * (a - 2) + 1) ≤ 2 ^ (2 * (a - 2) + 1) := by
          have he : 4 ≤ 2 * (a - 2) + 1 := by omega
          have hsq := sq_le_two_pow_of_four he
          nlinarith
        exact h1.trans h2
      have hfirst_half : 2 * (q + 1) * (2 * ℓ (a - 2)) ≤ n := by
        calc 2 * (q + 1) * (2 * ℓ (a - 2))
            = 4 * (q + 1) * ℓ (a - 2) := by ring
          _ ≤ 2 ^ (2 * (a - 2) + 1) * ℓ (a - 2) := Nat.mul_le_mul_right _ hpow_step
          _ ≤ ℓ (a - 2 + 1) := two_pow_mul_wttScale_le f (a - 2)
          _ = ℓ (a - 1) := by congr 1; omega
          _ ≤ n := hℓa1_le_n
      have hsecond_half : 2 * (q + 1) * (2 * Nat.log2 n + c_tot) ≤ n := by
        calc 2 * (q + 1) * (2 * Nat.log2 n + c_tot)
            = 2 * 2 * (q + 1) * Nat.log2 n + 2 * c_tot * (q + 1) := by ring
          _ ≤ n := hN_log n hn_ge_log
      have hmulNat : (q + 1) * Computability.prefixComplexity (Computability.prefixWord Y n) ≤
          n := by
        have h2mul : 2 * ((q + 1) *
            Computability.prefixComplexity (Computability.prefixWord Y n)) ≤ 2 * n := by
          calc 2 * ((q + 1) * Computability.prefixComplexity (Computability.prefixWord Y n))
              ≤ 2 * ((q + 1) * (2 * ℓ (a - 2) + (2 * Nat.log2 n + c_tot))) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (q + 1) (by omega))
            _ = 2 * (q + 1) * (2 * ℓ (a - 2)) + 2 * (q + 1) * (2 * Nat.log2 n + c_tot) := by ring
            _ ≤ n + n := Nat.add_le_add hfirst_half hsecond_half
            _ = 2 * n := by ring
        omega
      have hn_pos : 0 < n := lt_of_lt_of_le (wttScale_pos f (a - 1)) hℓa1_le_n
      have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hcast : ((q : ℝ) + 1) *
          (Computability.prefixComplexity (Computability.prefixWord Y n) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hmulNat
      have hratio : prefixComplexityRatio Y n ≤ 1 / ((q : ℝ) + 1) := by
        rw [prefixComplexityRatio_def, div_le_iff₀ hnR]
        calc (Computability.prefixComplexity (Computability.prefixWord Y n) : ℝ)
            ≤ (n : ℝ) / ((q : ℝ) + 1) := by rw [le_div_iff₀' hq_pos]; exact hcast
          _ = (1 / ((q : ℝ) + 1)) * (n : ℝ) := by ring
      have hn_mem : n ∈ N \ {0} := ⟨hnN, Set.notMem_singleton_iff.mpr hn_pos.ne'⟩
      exact (csInf_le (bddBelow_prefixComplexityRatio_image Y (N \ {0})) ⟨n, hn_mem, rfl⟩).trans
        (hratio.trans (by linarith))
    · exact Or.inl htot

end WttScaleAndTheorem

section Figure1Diagram

/-- Mass problem $\{X \in 2^\omega \mid \dim_H(X) = 1\}$. -/
def dimHOneProblem : Set (ℕ → Bool) := {X | dimH X = 1}

/-- Mass problem $\{X \in 2^\omega \mid \dim_p(X) = 1\}$. -/
def dimPOneProblem : Set (ℕ → Bool) := {X | dimP X = 1}

/-- Mass problem $\{X \in 2^\omega \mid \dim_{is\Delta^0_1}(X) = 1\}$. -/
def dimIOneProblem : Set (ℕ → Bool) := {X | dimI X = 1}

/-- Mass problem $\{X \in 2^\omega \mid \dim_{si\Delta^0_1}(X) = 1\}$. -/
def dimCPOneProblem : Set (ℕ → Bool) := {X | dimCP X = 1}

/-- Relativized mass problem $\{X \in 2^\omega \mid \dim_{si\Delta^0_1(A)}(X) = 1\}$. -/
def dimSIDeltaOneProblem (A : ℕ → Bool) : Set (ℕ → Bool) :=
  {X | dimSI (Set.infiniteDeltaClass (Computability.toSet A) 1) X = 1}

lemma dimHOneProblem_def : dimHOneProblem = {X | dimH X = 1} := rfl
lemma dimPOneProblem_def : dimPOneProblem = {X | dimP X = 1} := rfl
lemma dimIOneProblem_def : dimIOneProblem = {X | dimI X = 1} := rfl
lemma dimCPOneProblem_def : dimCPOneProblem = {X | dimCP X = 1} := rfl
lemma dimSIDeltaOneProblem_def (A : ℕ → Bool) :
    dimSIDeltaOneProblem A =
      {X | dimSI (Set.infiniteDeltaClass (Computability.toSet A) 1) X = 1} := rfl

/-- Truth-table Medvedev non-reduction between relativized `si`-dimension mass problems: if `A` is
not Turing reducible to `B`, then `{X | dimSI Δ⁰₁(B) X = 1}` is not truth-table Medvedev reducible
to `{X | dimSI Δ⁰₁(A) X = 1}`. -/
theorem not_truthTableMedvedevReducible_dimSI_one_of_not_turingReducible {A B : ℕ → Bool}
    (hAB : ¬ TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle) :
    ¬ Computability.TruthTableMedvedevReducible
        (dimSIDeltaOneProblem B) (dimSIDeltaOneProblem A) := by
  rintro ⟨c, φ, hc_tt, hmap⟩
  obtain ⟨X, hXA, htot_or⟩ := wtt_nonreduction hAB hc_tt.isWttReduction
  obtain ⟨htot, hXB⟩ := hmap X hXA
  rcases htot_or with hntot | ⟨htot', hzero⟩
  · exact hntot htot
  · have heq : Computability.evalTotalSeq c X htot = Computability.evalTotalSeq c X htot' := rfl
    change dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1)
      (Computability.evalTotalSeq c X htot) = 1 at hXB
    rw [heq, hzero] at hXB
    norm_num at hXB

private lemma empty_turingReducible (A : Set ℕ) : TuringReducible (∅ : Set ℕ).oracle A.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  exact (ComputableIn.const 0).of_eq fun _ ↦ by simp

/-- Complete diagram of truth-table Medvedev reductions and non-reduction among the randomness and
effective-dimension mass problems `MLR`, `KLR`, `dimHOneProblem`, `dimIOneProblem`,
`dimCPOneProblem`, `dimSIDeltaOneProblem`, and `dimPOneProblem` when `A ≰_T B`. -/
theorem figure1_diagram {A B : ℕ → Bool}
    (hAB : ¬ TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle) :
    Computability.TruthTableMedvedevReducible KLR MLR ∧
    Computability.TruthTableMedvedevReducible MLR KLR ∧
    Computability.TruthTableMedvedevReducible dimHOneProblem KLR ∧
    Computability.TruthTableMedvedevReducible dimIOneProblem dimHOneProblem ∧
    Computability.TruthTableMedvedevReducible dimCPOneProblem dimHOneProblem ∧
    Computability.TruthTableMedvedevReducible (dimSIDeltaOneProblem A) dimCPOneProblem ∧
    Computability.TruthTableMedvedevReducible (dimSIDeltaOneProblem B) dimCPOneProblem ∧
    Computability.TruthTableMedvedevReducible dimPOneProblem dimIOneProblem ∧
    Computability.TruthTableMedvedevReducible dimPOneProblem (dimSIDeltaOneProblem A) ∧
    Computability.TruthTableMedvedevReducible dimPOneProblem (dimSIDeltaOneProblem B) ∧
    ¬ Computability.TruthTableMedvedevReducible
        (dimSIDeltaOneProblem B) (dimSIDeltaOneProblem A) := by
  have hMLR_dimH : MLR ⊆ dimHOneProblem := fun _ hX ↦ dimH_eq_one_of_isMartinLofRandom hX
  refine ⟨truthTableMedvedevEquivalent_MLR_KLR.2,
    truthTableMedvedevReducible_MLR_KLR,
    (Computability.TruthTableMedvedevReducible.of_subset hMLR_dimH).trans
      truthTableMedvedevReducible_MLR_KLR,
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimH X = 1) ↦ by
      have h := dimH_le_dimI_le_dimP X
      change dimI X = 1; linarith),
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimH X = 1) ↦ by
      have h := dimH_le_dimCP_le_dimP X
      change dimCP X = 1; linarith),
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimCP X = 1) ↦ by
      have hle1 := dimSI_le_one
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet A) 1⟩
        (fun _ hN ↦ hN.1) X
      have hmono := dimSI_mono
        (infiniteDeltaClass_one_subset_of_turingReducible
          (empty_turingReducible (Computability.toSet A)))
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass ∅ 1⟩ (fun _ hN ↦ hN.1) X
      rw [dimCP_def, infiniteComputableSets_def] at hX
      change dimSI (Set.infiniteDeltaClass (Computability.toSet A) 1) X = 1
      linarith),
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimCP X = 1) ↦ by
      have hle1 := dimSI_le_one
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
        (fun _ hN ↦ hN.1) X
      have hmono := dimSI_mono
        (infiniteDeltaClass_one_subset_of_turingReducible
          (empty_turingReducible (Computability.toSet B)))
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass ∅ 1⟩ (fun _ hN ↦ hN.1) X
      rw [dimCP_def, infiniteComputableSets_def] at hX
      change dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1) X = 1
      linarith),
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimI X = 1) ↦ by
      have h := dimH_le_dimI_le_dimP X
      change dimP X = 1; linarith),
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimSI _ X = 1) ↦ by
      have hle := dimSI_le_dimP_of_forall_infinite
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet A) 1⟩
        (fun _ hN ↦ hN.1) X
      have hp1 := dimP_le_one X
      change dimP X = 1; linarith),
    Computability.TruthTableMedvedevReducible.of_subset (fun X (hX : dimSI _ X = 1) ↦ by
      have hle := dimSI_le_dimP_of_forall_infinite
        ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
        (fun _ hN ↦ hN.1) X
      have hp1 := dimP_le_one X
      change dimP X = 1; linarith),
    not_truthTableMedvedevReducible_dimSI_one_of_not_turingReducible hAB⟩

end Figure1Diagram

section WttMedvedevEmbedding

/-- Weak truth-table Medvedev reducibility `P ≤_{wtt-s} Q` between mass problems on Cantor space
`ℕ → Bool`: there exists a single-oracle code `c` with computable use bound `f` that maps every
`X ∈ Q` totally to some `Y ∈ P`. -/
def WttMedvedevReducible (P Q : Set (ℕ → Bool)) : Prop :=
  ∃ (c : TauCeti.Oracle.Single.Code) (f : ℕ → ℕ),
    Computability.IsWttReduction c f ∧
      ∀ X ∈ Q, ∃ h : Computability.IsTotalOn c X, Computability.evalTotalSeq c X h ∈ P

/-- Definitional unfolding of `Papers.arxiv_2104_13511.WttMedvedevReducible`. -/
lemma wttMedvedevReducible_def (P Q : Set (ℕ → Bool)) :
    WttMedvedevReducible P Q =
      ∃ (c : TauCeti.Oracle.Single.Code) (f : ℕ → ℕ),
        Computability.IsWttReduction c f ∧
          ∀ X ∈ Q, ∃ h : Computability.IsTotalOn c X,
            Computability.evalTotalSeq c X h ∈ P := rfl

/-- Characterization of `Papers.arxiv_2104_13511.WttMedvedevReducible`. -/
@[simp, grind =] lemma wttMedvedevReducible_iff {P Q : Set (ℕ → Bool)} :
    WttMedvedevReducible P Q ↔
      ∃ (c : TauCeti.Oracle.Single.Code) (f : ℕ → ℕ),
        Computability.IsWttReduction c f ∧
          ∀ X ∈ Q, ∃ h : Computability.IsTotalOn c X,
            Computability.evalTotalSeq c X h ∈ P := Iff.rfl

/-- Every truth-table Medvedev reduction is a weak truth-table Medvedev reduction. -/
theorem WttMedvedevReducible.of_truthTableMedvedevReducible {P Q : Set (ℕ → Bool)}
    (h : Computability.TruthTableMedvedevReducible P Q) : WttMedvedevReducible P Q := by
  obtain ⟨c, φ, hφ, hmap⟩ := Computability.truthTableMedvedevReducible_iff.mp h
  exact ⟨c, φ, hφ.isWttReduction, hmap⟩

/-- If `Q ⊆ P`, then `P` is weak truth-table Medvedev reducible to `Q`. -/
theorem WttMedvedevReducible.of_subset {P Q : Set (ℕ → Bool)} (h : Q ⊆ P) :
    WttMedvedevReducible P Q :=
  WttMedvedevReducible.of_truthTableMedvedevReducible
    (Computability.TruthTableMedvedevReducible.of_subset h)

/-- Weak truth-table Medvedev non-reduction between relativized `si`-dimension mass problems: if `A`
is not Turing reducible to `B`, then `{X | dimSI Δ⁰₁(B) X = 1}` is not weak truth-table Medvedev
reducible to `{X | dimSI Δ⁰₁(A) X = 1}`. -/
theorem not_wttMedvedevReducible_dimSI_one_of_not_turingReducible {A B : ℕ → Bool}
    (hAB : ¬ TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle) :
    ¬ WttMedvedevReducible (dimSIDeltaOneProblem B) (dimSIDeltaOneProblem A) := by
  rintro ⟨c, f, hcf, hmap⟩
  obtain ⟨X, hXA, htot_or⟩ := wtt_nonreduction hAB hcf
  obtain ⟨htot, hXB⟩ := hmap X hXA
  rcases htot_or with hntot | ⟨htot', hzero⟩
  · exact hntot htot
  · have heq : Computability.evalTotalSeq c X htot = Computability.evalTotalSeq c X htot' := rfl
    change dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1)
      (Computability.evalTotalSeq c X htot) = 1 at hXB
    rw [heq, hzero] at hXB
    norm_num at hXB

/-- Order-embedding of Turing reducibility into weak truth-table Medvedev reducibility on the
relativized `si`-dimension mass problems `{X | dimSI Δ⁰₁(·) X = 1}`. -/
theorem wttMedvedevReducible_dimSIDeltaOneProblem_iff (A B : ℕ → Bool) :
    TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle ↔
      WttMedvedevReducible (dimSIDeltaOneProblem B) (dimSIDeltaOneProblem A) := by
  constructor
  · intro hAB
    refine WttMedvedevReducible.of_subset fun X (hX : dimSI _ X = 1) ↦ ?_
    have hmono := (si_delta_one_embedding A B).mp hAB X
    have hle1 := dimSI_le_one
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
      (fun _ hN ↦ hN.1) X
    change dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1) X = 1
    linarith
  · intro hwtt
    by_contra hAB
    exact not_wttMedvedevReducible_dimSI_one_of_not_turingReducible hAB hwtt

/-- Order-embedding of Turing reducibility into truth-table Medvedev reducibility on the
relativized `si`-dimension mass problems `{X | dimSI Δ⁰₁(·) X = 1}`. -/
theorem truthTableMedvedevReducible_dimSIDeltaOneProblem_iff (A B : ℕ → Bool) :
    TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle ↔
      Computability.TruthTableMedvedevReducible
        (dimSIDeltaOneProblem B) (dimSIDeltaOneProblem A) := by
  constructor
  · intro hAB
    refine Computability.TruthTableMedvedevReducible.of_subset fun X (hX : dimSI _ X = 1) ↦ ?_
    have hmono := (si_delta_one_embedding A B).mp hAB X
    have hle1 := dimSI_le_one
      ⟨Set.univ, Set.univ_mem_infiniteDeltaClass (Computability.toSet B) 1⟩
      (fun _ hN ↦ hN.1) X
    change dimSI (Set.infiniteDeltaClass (Computability.toSet B) 1) X = 1
    linarith
  · intro htt
    by_contra hAB
    exact not_truthTableMedvedevReducible_dimSI_one_of_not_turingReducible hAB htt

/-- Non-vacuity witness: there exist binary sequences `A, B : ℕ → Bool` such that `A` is not
Turing reducible to `B`. -/
theorem exists_not_turingReducible :
    ∃ A B : ℕ → Bool,
      ¬ TuringReducible (Computability.toSet A).oracle (Computability.toSet B).oracle := by
  refine ⟨Computability.ofSet (∅ : Set ℕ).jump, Computability.ofSet ∅, fun h ↦ ?_⟩
  rw [Computability.toSet_ofSet, Computability.toSet_ofSet] at h
  have hle : TuringDegree.ofSet (∅ : Set ℕ).jump ≤ TuringDegree.ofSet ∅ :=
    TuringDegree.ofSet_le_ofSet_iff.mpr h
  exact (TuringDegree.ofSet_lt_ofSet_jump (∅ : Set ℕ)).not_ge hle

end WttMedvedevEmbedding

section FinalRemark

/-- Squaring-repetition transformation on Cantor space: repeats the `k`-th bit `X k` across the
block `[k^2, (k + 1)^2)` of length `2 * k + 1`, so `m ↦ X (Nat.sqrt m)`. -/
def sqRepeat (X : ℕ → Bool) (m : ℕ) : Bool := X (Nat.sqrt m)

/-- Definitional unfolding of `Papers.arxiv_2104_13511.sqRepeat`. -/
lemma sqRepeat_def (X : ℕ → Bool) (m : ℕ) : sqRepeat X m = X (Nat.sqrt m) := rfl

private def expandSq (p : List Bool × List Bool) : List Bool :=
  (List.range p.2.length).map fun m ↦ p.1.getD (Nat.sqrt m) false

private lemma primrec_expandSq : Primrec expandSq := by
  have hlen : Primrec fun p : List Bool × List Bool ↦ List.range p.2.length :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)
  have hbit : Primrec₂ fun (p : List Bool × List Bool) (m : ℕ) ↦ p.1.getD (Nat.sqrt m) false :=
    (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_sqrt.comp Primrec.snd)
  exact Primrec.list_map hlen hbit

private lemma expandSq_prefixWord_replicate (X : ℕ → Bool) (n : ℕ) :
    expandSq (Computability.prefixWord X (Nat.sqrt n + 1), List.replicate n false) =
      Computability.prefixWord (sqRepeat X) n := by
  refine List.ext_getElem (by simp [expandSq, Computability.length_prefixWord]) fun i hi₁ hi₂ ↦ ?_
  have hin : i < n := by simpa [Computability.length_prefixWord] using hi₂
  have hsq : Nat.sqrt i < (Computability.prefixWord X (Nat.sqrt n + 1)).length := by
    rw [Computability.length_prefixWord]
    exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hin.le)
  simp only [expandSq, List.length_replicate, List.getElem_map, List.getElem_range,
    Computability.getElem_prefixWord, sqRepeat_def]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsq, Option.getD_some,
    Computability.getElem_prefixWord]

private lemma prefixComplexity_prefixWord_sqRepeat_le :
    ∃ C : ℕ, ∀ (X : ℕ → Bool) (n : ℕ),
      Computability.prefixComplexity (Computability.prefixWord (sqRepeat X) n) ≤
        2 * Nat.sqrt n + 2 * Nat.log2 n + C := by
  obtain ⟨c₁, hc₁⟩ := Computability.prefixComplexity_map₂_le primrec_expandSq
  obtain ⟨c₂, hc₂⟩ := Computability.prefixComplexity_replicate_false_le
  refine ⟨Computability.prefixComplexityBoundConst + c₂ + c₁ + 2, fun X n ↦ ?_⟩
  have h1 := hc₁ (Computability.prefixWord X (Nat.sqrt n + 1)) (List.replicate n false)
  rw [expandSq_prefixWord_replicate] at h1
  have h2 := Computability.prefixComplexityBoundConst_spec
    (Computability.prefixWord X (Nat.sqrt n + 1))
  rw [Computability.length_prefixWord] at h2
  have h3 := hc₂ n
  omega

private lemma dimP_sqRepeat_eq_zero (X : ℕ → Bool) : dimP (sqRepeat X) = 0 := by
  have hge : 0 ≤ dimP (sqRepeat X) := (zero_le_dimH _).trans (dimH_le_dimP _)
  refine le_antisymm ?_ hge
  obtain ⟨C, hC⟩ := prefixComplexity_prefixWord_sqRepeat_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N_log, hN_log⟩ := exists_log2_bound (4 * (k + 1)) (2 * C * (k + 1))
  let m : ℕ := max 1 (max N_log ((4 * (k + 1)) * (4 * (k + 1))))
  have hbdd : BddBelow
      ((fun r : ℕ ↦ sSup (prefixComplexityRatio (sqRepeat X) '' (Set.Ici r \ {0}))) '' Set.univ) :=
    ⟨0, by rintro _ ⟨r, -, rfl⟩; exact zero_le_sSup_prefixComplexityRatio (Set.Ici_infinite r)⟩
  rw [dimP_def]
  refine (csInf_le hbdd ⟨m, Set.mem_univ m, rfl⟩).trans ?_
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  refine csSup_le ⟨prefixComplexityRatio (sqRepeat X) m, m,
    ⟨Set.mem_Ici.mpr le_rfl, Set.notMem_singleton_iff.mpr hm_pos.ne'⟩, rfl⟩ ?_
  rintro _ ⟨n, ⟨hn, -⟩, rfl⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hn
  have hn_log : N_log ≤ n := ((le_max_left _ _).trans (le_max_right 1 _)).trans hn
  have hn_sq : (4 * (k + 1)) * (4 * (k + 1)) ≤ n :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans hn
  have hfirst : 4 * (k + 1) * Nat.sqrt n ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_sqrt.mpr hn_sq)).trans (Nat.sqrt_le n)
  have hsecond : 4 * (k + 1) * Nat.log2 n + 2 * C * (k + 1) ≤ n := hN_log n hn_log
  have hmul : (k + 1) *
      Computability.prefixComplexity (Computability.prefixWord (sqRepeat X) n) ≤ n := by
    have h2mul : 2 * ((k + 1) *
        Computability.prefixComplexity (Computability.prefixWord (sqRepeat X) n)) ≤ 2 * n := by
      calc 2 * ((k + 1) *
              Computability.prefixComplexity (Computability.prefixWord (sqRepeat X) n))
          ≤ 2 * ((k + 1) * (2 * Nat.sqrt n + 2 * Nat.log2 n + C)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k + 1) (hC X n))
        _ = 4 * (k + 1) * Nat.sqrt n + (4 * (k + 1) * Nat.log2 n + 2 * C * (k + 1)) := by ring
        _ ≤ n + n := Nat.add_le_add hfirst hsecond
        _ = 2 * n := by ring
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcast : ((k : ℝ) + 1) *
      (Computability.prefixComplexity (Computability.prefixWord (sqRepeat X) n) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmul
  have hdiv : prefixComplexityRatio (sqRepeat X) n ≤ 1 / ((k : ℝ) + 1) := by
    rw [prefixComplexityRatio_def, div_le_iff₀ hnR]
    calc (Computability.prefixComplexity (Computability.prefixWord (sqRepeat X) n) : ℝ)
        ≤ (n : ℝ) / ((k : ℝ) + 1) := by rw [le_div_iff₀' hk_pos]; exact hcast
      _ = (1 / ((k : ℝ) + 1)) * (n : ℝ) := by ring
  linarith

/-- There exists a uniform truth-table reduction `(c, φ)` computing `sqRepeat X` such that for
every binary sequence `X : ℕ → Bool`, the output `Y = sqRepeat X` is weak truth-table equivalent
to `X` yet has effective packing, Hausdorff, complex packing, and inescapable dimension `0`. -/
theorem exists_wttEquiv_dimP_eq_zero :
    ∃ (c : TauCeti.Oracle.Single.Code) (φ : ℕ → ℕ)
      (h : Computability.IsTruthTableReduction c φ),
      ∀ X : ℕ → Bool,
        let Y := Computability.evalTotalSeq c X (h.isTotalOn X)
        Y = sqRepeat X ∧
        Computability.WttReducible Y X ∧
        Computability.WttReducible X Y ∧
        dimP Y = 0 ∧ dimH Y = 0 ∧ dimCP Y = 0 ∧ dimI Y = 0 := by
  let φ : ℕ → ℕ := fun m ↦ Nat.sqrt m + 1
  have hφ : Computable φ := (Primrec.succ.comp Primrec.nat_sqrt).to_comp
  have hf : Computable₂ (fun (σ : List Bool) (m : ℕ) ↦ σ.getD (Nat.sqrt m) false) :=
    ((Primrec.list_getD false).comp Primrec.fst (Primrec.nat_sqrt.comp Primrec.snd)).to_comp
  obtain ⟨c, hc, heval⟩ := Computability.exists_truthTableReduction_of_computable_prefix hf hφ
  let φ' : ℕ → ℕ := fun k ↦ k * k + 1
  have hφ' : Computable φ' :=
    (Primrec.succ.comp (Primrec.nat_mul.comp Primrec.id Primrec.id)).to_comp
  have hf' : Computable₂ (fun (σ : List Bool) (k : ℕ) ↦ σ.getD (k * k) false) :=
    ((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_mul.comp Primrec.snd Primrec.snd)).to_comp
  obtain ⟨c', hc', heval'⟩ := Computability.exists_truthTableReduction_of_computable_prefix hf' hφ'
  refine ⟨c, φ, hc, fun X ↦ ?_⟩
  dsimp only
  have hY_eq : Computability.evalTotalSeq c X (hc.isTotalOn X) = sqRepeat X := by
    funext m
    rw [heval X m (hc.isTotalOn X)]
    have hlt : Nat.sqrt m < (Computability.prefixWord X (φ m)).length := by
      rw [Computability.length_prefixWord]
      exact Nat.lt_succ_self (Nat.sqrt m)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      Computability.getElem_prefixWord, sqRepeat_def]
  have hYX : Computability.WttReducible (Computability.evalTotalSeq c X (hc.isTotalOn X)) X :=
    Computability.wttReducible_iff.mpr ⟨c, φ, hc.isWttReduction, hc.isTotalOn X, rfl⟩
  have hXY : Computability.WttReducible X (Computability.evalTotalSeq c X (hc.isTotalOn X)) := by
    rw [hY_eq]
    refine Computability.wttReducible_iff.mpr
      ⟨c', φ', hc'.isWttReduction, hc'.isTotalOn (sqRepeat X), ?_⟩
    funext k
    rw [heval' (sqRepeat X) k (hc'.isTotalOn (sqRepeat X))]
    have hlt : k * k < (Computability.prefixWord (sqRepeat X) (φ' k)).length := by
      rw [Computability.length_prefixWord]
      exact Nat.lt_succ_self (k * k)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      Computability.getElem_prefixWord, sqRepeat_def, Nat.sqrt_eq]
  have hdimP : dimP (Computability.evalTotalSeq c X (hc.isTotalOn X)) = 0 := by
    rw [hY_eq]
    exact dimP_sqRepeat_eq_zero X
  have hCP := dimH_le_dimCP_le_dimP (Computability.evalTotalSeq c X (hc.isTotalOn X))
  have hI := dimH_le_dimI_le_dimP (Computability.evalTotalSeq c X (hc.isTotalOn X))
  exact ⟨hY_eq, hYX, hXY, hdimP, by linarith, by linarith, by linarith⟩

end FinalRemark

end Papers.arxiv_2104_13511

end
