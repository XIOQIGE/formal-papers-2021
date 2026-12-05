module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06667.Defs
public import Papers.arxiv_2107_06667.GameModelNPlayerUniqueness

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetric $(N + 1)$-Player Aggregate HJB Reduction and Sufficient-Statistics Dynamics

This module formalizes the finite-population symmetric Markovian reduction of `arXiv:2107.06667v1`
under standard Lean axioms: opponent summary counts $(n^+, n^-, n^\epsilon)$, range bounds,
opponent-view reindexing, coordinate spin-flip laws, aggregate transition rates
$\gamma^\pm, \delta^\pm$, optimal feedback $\alpha^*$, exact lumpability lifting from the reduced
HJB system to `IsNPlayerHJBSolution`, global existence and uniqueness on $[0, T]$ with
$|V| \le 1 + \epsilon$, generator lumpability onto `(totPlus, totMinus)`, and $(N + 1)$-player
Nash equilibrium verification and almost-everywhere uniqueness for
`symmNPlayerControl (reducedOptFeedback V)`.

## Main declarations

- `Papers.arxiv_2107_06667.oppCountPlus`, `Papers.arxiv_2107_06667.oppCountMinus`,
  `Papers.arxiv_2107_06667.oppCountEps`, `Papers.arxiv_2107_06667.ValidReducedCounts`,
  `Papers.arxiv_2107_06667.exists_oppCount_eq_of_validReducedCounts`.
- `Papers.arxiv_2107_06667.reducedOptFeedback`, `Papers.arxiv_2107_06667.rateGammaPlus`,
  `Papers.arxiv_2107_06667.rateDeltaPlus`, `Papers.arxiv_2107_06667.rateGammaMinus`,
  `Papers.arxiv_2107_06667.rateDeltaMinus`, `Papers.arxiv_2107_06667.reducedHJBDrift`,
  `Papers.arxiv_2107_06667.IsReducedHJBSolution`.
- `Papers.arxiv_2107_06667.liftReducedValue`,
  `Papers.arxiv_2107_06667.isNPlayerHJBSolution_liftReducedValue`,
  `Papers.arxiv_2107_06667.exists_isReducedHJBSolution`,
  `Papers.arxiv_2107_06667.isReducedHJBSolution_unique`,
  `Papers.arxiv_2107_06667.existsUnique_isReducedHJBSolution`.
- `Papers.arxiv_2107_06667.totPlus`, `Papers.arxiv_2107_06667.totMinus`,
  `Papers.arxiv_2107_06667.totEps`, `Papers.arxiv_2107_06667.symmNPlayerControl`,
  `Papers.arxiv_2107_06667.suffStatGenerator`,
  `Papers.arxiv_2107_06667.nPlayerGenerator_symmNPlayerControl_totCounts`.
- `Papers.arxiv_2107_06667.isNPlayerNash_symmNPlayerControl_reducedOptFeedback`,
  `Papers.arxiv_2107_06667.symmNPlayerControl_reducedOptFeedback_unique_nash`,
  `Papers.arxiv_2107_06667.existsUnique_ae_symmNPlayerNash`.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 4 (``,
  lines 565–622, equations `` and ``) and Section 4.1 (lines 624–639).

## Formalization Notes

- In lines 587–590, the shorthand for $\gamma^\pm, \delta^\pm$ evaluates lines 587–588 at
  $y_i = +\epsilon$ and lines 589–590 at $y_i = -\epsilon$ (and omits $n^\epsilon$ in $\delta^-$
  on line 590); `rateGammaPlus`, `rateDeltaPlus`, `rateGammaMinus`, and `rateDeltaMinus` retain
  the exact opponent-view indicator shifts from line 575.
- On line 606, the terminal condition omits $+ y$ from $-x(m_{N+1}(T) + y)$ of line 596;
  `IsReducedHJBSolution` includes `+ localField ε ySign` matching `IsNPlayerHJBSolution`.
- In `` (lines 615–618), the value differences replace $y$ by $+\epsilon$ in lines
  615–616 and $-\epsilon$ in lines 617–618 (suppressing $n^\epsilon$); `reducedHJBDrift` keeps
  `ySign` and `nEps` fixed so lifting holds identically.
- In lines 633–634, passing total count $n^\epsilon$ rather than opponent count $n^\epsilon - 1$
  to $\alpha^*$ in the $y_i = +\epsilon$ transitions conflates `totEps y` with `oppCountEps i y`;
  `suffStatGenerator` uses `nEps - 1` so generator lumpability holds identically.
-/

public section

namespace Papers.arxiv_2107_06667

open MeasureTheory ProbabilityTheory Set

/-! ### Opponent summary statistics and reindexing / spin-flip laws -/

/-- Number $n^+_N$ of opponents $j \ne i$ with spin $x_j = +1$ and local field $y_j = +\epsilon$. -/
def oppCountPlus {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) : ℕ :=
  ((Finset.univ.erase i).filter (fun j ↦ x j && y j)).card
/-- Definitional equality for `oppCountPlus`. -/
theorem oppCountPlus_def {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountPlus i x y = ((Finset.univ.erase i).filter (fun j ↦ x j && y j)).card := by rfl
/-- Simp unfolding of `oppCountPlus`. -/
@[simp] theorem oppCountPlus_apply {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountPlus i x y = ((Finset.univ.erase i).filter (fun j ↦ x j && y j)).card := by rfl

/-- Number $n^-_N$ of opponents $j \ne i$ with spin $x_j = +1$ and local field $y_j = -\epsilon$. -/
def oppCountMinus {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) : ℕ :=
  ((Finset.univ.erase i).filter (fun j ↦ x j && !y j)).card
/-- Definitional equality for `oppCountMinus`. -/
theorem oppCountMinus_def {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountMinus i x y = ((Finset.univ.erase i).filter (fun j ↦ x j && !y j)).card := by rfl
/-- Simp unfolding of `oppCountMinus`. -/
@[simp] theorem oppCountMinus_apply {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountMinus i x y = ((Finset.univ.erase i).filter (fun j ↦ x j && !y j)).card := by rfl

/-- Static number $n^\epsilon_N$ of opponents $j \ne i$ with local field $y_j = +\epsilon$. -/
def oppCountEps {N : ℕ} (i : Fin (N + 1)) (y : Fin (N + 1) → Bool) : ℕ :=
  ((Finset.univ.erase i).filter (fun j ↦ y j)).card
/-- Definitional equality for `oppCountEps`. -/
theorem oppCountEps_def {N : ℕ} (i : Fin (N + 1)) (y : Fin (N + 1) → Bool) :
    oppCountEps i y = ((Finset.univ.erase i).filter (fun j ↦ y j)).card := by rfl
/-- Simp unfolding of `oppCountEps`. -/
@[simp] theorem oppCountEps_apply {N : ℕ} (i : Fin (N + 1)) (y : Fin (N + 1) → Bool) :
    oppCountEps i y = ((Finset.univ.erase i).filter (fun j ↦ y j)).card := by rfl

/-- Admissible range constraints $n^\epsilon \le N$, $n^+ \le n^\epsilon$,
and $n^- \le N - n^\epsilon$. -/
def ValidReducedCounts (N nPlus nMinus nEps : ℕ) : Prop :=
  nEps ≤ N ∧ nPlus ≤ nEps ∧ nMinus ≤ N - nEps
/-- Definitional equality for `ValidReducedCounts`. -/
theorem validReducedCounts_def (N nPlus nMinus nEps : ℕ) :
    ValidReducedCounts N nPlus nMinus nEps = (nEps ≤ N ∧ nPlus ≤ nEps ∧ nMinus ≤ N - nEps) := by rfl
/-- Logical characterization of `ValidReducedCounts`. -/
@[simp] theorem validReducedCounts_iff {N nPlus nMinus nEps : ℕ} :
    ValidReducedCounts N nPlus nMinus nEps ↔ nEps ≤ N ∧ nPlus ≤ nEps ∧ nMinus ≤ N - nEps := by rfl

private lemma card_univ_erase_fin {N : ℕ} (i : Fin (N + 1)) :
    (Finset.univ.erase i).card = N := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- Upper bound $n^+ \le n^\epsilon$ on positive-field plus-spin opponents. -/
theorem oppCountPlus_le_oppCountEps {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountPlus i x y ≤ oppCountEps i y :=
  Finset.card_le_card fun _ hj ↦ by simp only [Finset.mem_filter, Bool.and_eq_true] at hj ⊢; tauto

/-- Upper bound $n^\epsilon \le N$ on positive-field opponents. -/
theorem oppCountEps_le {N : ℕ} (i : Fin (N + 1)) (y : Fin (N + 1) → Bool) :
    oppCountEps i y ≤ N := (Finset.card_filter_le _ _).trans_eq (card_univ_erase_fin i)

/-- Upper bound $n^- \le N - n^\epsilon$ on negative-field plus-spin opponents. -/
theorem oppCountMinus_le_sub_oppCountEps {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountMinus i x y ≤ N - oppCountEps i y := by
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i) (fun j ↦ y j = true)
  rw [card_univ_erase_fin, ← oppCountEps_apply] at hp
  have hle : oppCountMinus i x y ≤ ((Finset.univ.erase i).filter (fun j ↦ ¬ y j = true)).card :=
    Finset.card_le_card fun _ hj ↦ by
      simp only [Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_true'] at hj ⊢
      tauto
  omega

/-- Every empirical opponent count triple satisfies `ValidReducedCounts`. -/
theorem validReducedCounts_oppCount {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    ValidReducedCounts N (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) :=
  ⟨oppCountEps_le i y, oppCountPlus_le_oppCountEps i x y, oppCountMinus_le_sub_oppCountEps i x y⟩

private lemma card_univ_filter_eq_erase {M : ℕ} (i : Fin M) (p : Fin M → Bool) :
    (Finset.univ.filter (fun k ↦ p k)).card =
      ((Finset.univ.erase i).filter (fun k ↦ p k)).card + (if p i then 1 else 0) := by
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i), Finset.filter_insert]
  split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp)]; omega]

private lemma erase_filter_cast_int {M : ℕ} (i j : Fin M) (p : Fin M → Bool) :
    (((Finset.univ.erase j).filter (fun k ↦ p k)).card : ℤ) =
      (((Finset.univ.erase i).filter (fun k ↦ p k)).card : ℤ) -
        (if p j then 1 else 0) + (if p i then 1 else 0) := by
  have h : ((Finset.univ.erase j).filter (fun k ↦ p k)).card + (if p j then 1 else 0) =
      ((Finset.univ.erase i).filter (fun k ↦ p k)).card + (if p i then 1 else 0) := by
    rw [← card_univ_filter_eq_erase j p, ← card_univ_filter_eq_erase i p]
  split_ifs at h ⊢ <;> omega

private lemma erase_filter_of_ne {M : ℕ} {i j : Fin M} (hij : j ≠ i) (p : Fin M → Bool) :
    ((Finset.univ.erase j).filter (fun k ↦ p k)).card =
      if p j then (if p i then ((Finset.univ.erase i).filter (fun k ↦ p k)).card
        else ((Finset.univ.erase i).filter (fun k ↦ p k)).card - 1)
      else ((Finset.univ.erase i).filter (fun k ↦ p k)).card + if p i then 1 else 0 := by
  have h : ((Finset.univ.erase j).filter (fun k ↦ p k)).card + (if p j then 1 else 0) =
      ((Finset.univ.erase i).filter (fun k ↦ p k)).card + (if p i then 1 else 0) := by
    rw [← card_univ_filter_eq_erase j p, ← card_univ_filter_eq_erase i p]
  split_ifs at h ⊢ with h1
  · omega
  · have hp : 1 ≤ ((Finset.univ.erase i).filter (fun k ↦ p k)).card := Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩, h1⟩⟩
    omega
  · omega
  · omega

/-- Integer opponent-view reindexing identity for `oppCountPlus`. -/
theorem oppCountPlus_cast_int_of_ne {N : ℕ} {i j : Fin (N + 1)} (_ : j ≠ i)
    (x y : Fin (N + 1) → Bool) :
    (oppCountPlus j x y : ℤ) = (oppCountPlus i x y : ℤ) -
      (if x j && y j then 1 else 0) + (if x i && y i then 1 else 0) :=
  erase_filter_cast_int i j (fun k ↦ x k && y k)

/-- Integer opponent-view reindexing identity for `oppCountMinus`. -/
theorem oppCountMinus_cast_int_of_ne {N : ℕ} {i j : Fin (N + 1)} (_ : j ≠ i)
    (x y : Fin (N + 1) → Bool) :
    (oppCountMinus j x y : ℤ) = (oppCountMinus i x y : ℤ) -
      (if x j && !y j then 1 else 0) + (if x i && !y i then 1 else 0) :=
  erase_filter_cast_int i j (fun k ↦ x k && !y k)

/-- Integer opponent-view reindexing identity for `oppCountEps`. -/
theorem oppCountEps_cast_int_of_ne {N : ℕ} {i j : Fin (N + 1)} (_ : j ≠ i)
    (y : Fin (N + 1) → Bool) :
    (oppCountEps j y : ℤ) =
      (oppCountEps i y : ℤ) - (if y j then 1 else 0) + (if y i then 1 else 0) :=
  erase_filter_cast_int i j y

/-- Exact `ℕ` opponent-view reindexing formula for `oppCountPlus` when $j \ne i$. -/
theorem oppCountPlus_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : j ≠ i) (x y : Fin (N + 1) → Bool) :
    oppCountPlus j x y =
      if x j && y j then (if x i && y i then oppCountPlus i x y else oppCountPlus i x y - 1)
      else oppCountPlus i x y + if x i && y i then 1 else 0 :=
  erase_filter_of_ne hij (fun k ↦ x k && y k)

/-- Exact `ℕ` opponent-view reindexing formula for `oppCountMinus` when $j \ne i$. -/
theorem oppCountMinus_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : j ≠ i) (x y : Fin (N + 1) → Bool) :
    oppCountMinus j x y =
      if x j && !y j then (if x i && !y i then oppCountMinus i x y else oppCountMinus i x y - 1)
      else oppCountMinus i x y + if x i && !y i then 1 else 0 :=
  erase_filter_of_ne hij (fun k ↦ x k && !y k)

/-- Exact `ℕ` opponent-view reindexing formula for `oppCountEps` when $j \ne i$. -/
theorem oppCountEps_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : j ≠ i) (y : Fin (N + 1) → Bool) :
    oppCountEps j y =
      if y j then (if y i then oppCountEps i y else oppCountEps i y - 1)
      else oppCountEps i y + if y i then 1 else 0 :=
  erase_filter_of_ne hij y

private lemma card_filter_flipState_eq {M : ℕ} (s : Finset (Fin M)) {j : Fin M} (hj : j ∈ s)
    (x y : Fin M → Bool) (q : Bool → Bool → Bool) :
    (s.filter (fun k ↦ q (flipState x j k) (y k))).card + (if q (x j) (y j) then 1 else 0) =
      (s.filter (fun k ↦ q (x k) (y k))).card + (if q (!x j) (y j) then 1 else 0) := by
  have hc : (s.erase j).filter (fun k ↦ q (flipState x j k) (y k)) =
      (s.erase j).filter (fun k ↦ q (x k) (y k)) :=
    Finset.filter_congr fun k hk ↦ by simp [flipState_apply, (Finset.mem_erase.mp hk).1]
  have hnm : j ∉ (s.erase j).filter (fun k ↦ q (x k) (y k)) := by simp
  conv_lhs => rw [← Finset.insert_erase hj, Finset.filter_insert]
  conv_rhs => rw [← Finset.insert_erase hj, Finset.filter_insert]
  rw [show flipState x j j = !x j by simp [flipState_apply], hc]
  split_ifs <;> simp only [Finset.card_insert_of_notMem hnm]

/-- Flipping player $i$'s own spin leaves `oppCountPlus` invariant. -/
theorem oppCountPlus_flipState_self {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountPlus i (flipState x i) y = oppCountPlus i x y :=
  congrArg Finset.card
    (Finset.filter_congr fun k hk ↦ by simp [flipState_apply, (Finset.mem_erase.mp hk).1])

/-- Flipping player $i$'s own spin leaves `oppCountMinus` invariant. -/
theorem oppCountMinus_flipState_self {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    oppCountMinus i (flipState x i) y = oppCountMinus i x y :=
  congrArg Finset.card
    (Finset.filter_congr fun k hk ↦ by simp [flipState_apply, (Finset.mem_erase.mp hk).1])

/-- Joint transition of `(x i, oppCountPlus i x y, oppCountMinus i x y)` under self-flip `j = i`. -/
theorem flipState_oppCounts_self {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    (flipState x i i, oppCountPlus i (flipState x i) y, oppCountMinus i (flipState x i) y) =
      (!x i, oppCountPlus i x y, oppCountMinus i x y) := by
  simp only [flipState_apply, ↓reduceIte, oppCountPlus_flipState_self, oppCountMinus_flipState_self]

private lemma erase_filter_flipState_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : j ≠ i)
    (x p : Fin (N + 1) → Bool) :
    ((Finset.univ.erase i).filter (fun k ↦ flipState x j k && p k)).card =
      if p j then (if x j then ((Finset.univ.erase i).filter (fun k ↦ x k && p k)).card - 1
        else ((Finset.univ.erase i).filter (fun k ↦ x k && p k)).card + 1)
      else ((Finset.univ.erase i).filter (fun k ↦ x k && p k)).card := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have h := card_filter_flipState_eq (Finset.univ.erase i) hj x p (· && ·)
  cases hpj : p j <;> cases hxj : x j
  · simp only [hxj, hpj, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    omega
  · simp only [hxj, hpj, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
    omega
  · simp only [hxj, hpj, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte] at h ⊢; omega
  · have hp : 1 ≤ ((Finset.univ.erase i).filter (fun k ↦ x k && p k)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by simp [hxj, hpj]⟩⟩
    simp only [hxj, hpj, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte] at h ⊢; omega

/-- Update of `oppCountPlus` under opponent spin flip `flipState x j` for $j \ne i$. -/
theorem oppCountPlus_flipState_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : j ≠ i)
    (x y : Fin (N + 1) → Bool) :
    oppCountPlus i (flipState x j) y =
      if y j then (if x j then oppCountPlus i x y - 1 else oppCountPlus i x y + 1)
      else oppCountPlus i x y :=
  erase_filter_flipState_of_ne hij x y

/-- Update of `oppCountMinus` under opponent spin flip `flipState x j` for $j \ne i$. -/
theorem oppCountMinus_flipState_of_ne {N : ℕ} {i j : Fin (N + 1)} (hij : j ≠ i)
    (x y : Fin (N + 1) → Bool) :
    oppCountMinus i (flipState x j) y =
      if y j then oppCountMinus i x y
      else if x j then oppCountMinus i x y - 1 else oppCountMinus i x y + 1 :=
  (erase_filter_flipState_of_ne hij x (fun k ↦ !y k)).trans
    (by cases y j <;> simp [oppCountMinus_apply])

private lemma card_filter_not_and {M : ℕ} (s : Finset (Fin M)) (x p : Fin M → Bool) :
    (s.filter (fun j ↦ !x j && p j)).card =
      (s.filter (fun j ↦ p j)).card - (s.filter (fun j ↦ x j && p j)).card := by
  have h1 : (s.filter (fun j ↦ p j)).filter (fun j ↦ x j = true) = s.filter (fun j ↦ x j && p j) :=
    by ext j; simp only [Finset.mem_filter, Bool.and_eq_true]; tauto
  have h2 : (s.filter (fun j ↦ p j)).filter (fun j ↦ ¬ x j = true) =
      s.filter (fun j ↦ !x j && p j) := by
    ext j; simp only [Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_true']
    tauto
  have hadd := Finset.card_filter_add_card_filter_not
    (s := s.filter (fun j ↦ p j)) (fun j ↦ x j = true)
  rw [h1, h2] at hadd; omega

/-- Multiplicity $n^\epsilon - n^+$ of opponents $j \ne i$ with $x_j = \mathrm{false}$,
$y_j = \mathrm{true}$. -/
theorem card_opp_false_true {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    ((Finset.univ.erase i).filter (fun j ↦ !x j && y j)).card =
      oppCountEps i y - oppCountPlus i x y :=
  card_filter_not_and (Finset.univ.erase i) x y

/-- Multiplicity $N - n^\epsilon - n^-$ of opponents $j \ne i$ with $x_j = \mathrm{false}$,
$y_j = \mathrm{false}$. -/
theorem card_opp_false_false {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    ((Finset.univ.erase i).filter (fun j ↦ !x j && !y j)).card =
      N - oppCountEps i y - oppCountMinus i x y := by
  rw [card_filter_not_and]
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase i) (fun j ↦ y j = true)
  have hn : ((Finset.univ.erase i).filter (fun j ↦ ¬ y j = true)).card =
      ((Finset.univ.erase i).filter (fun j ↦ !y j)).card :=
    congrArg Finset.card (Finset.filter_congr fun j _ ↦ by simp)
  rw [card_univ_erase_fin, ← oppCountEps_apply, hn] at hp; rw [← oppCountMinus_apply]; omega

private lemma sum_boolSpin_eq_card {M : ℕ} (x : Fin M → Bool) :
    (∑ j : Fin M, boolSpin (x j)) =
      2 * ((Finset.univ.filter (fun j ↦ x j)).card : ℝ) - (M : ℝ) := by
  have hspin (b : Bool) : boolSpin b = 2 * (if b then (1 : ℝ) else 0) - 1 := by
    cases b <;> [simp [boolSpin_false]; (simp [boolSpin_true]; norm_num)]
  simp_rw [hspin, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma card_filter_and_add_not {M : ℕ} (s : Finset (Fin M)) (x y : Fin M → Bool) :
    (s.filter (fun j ↦ x j && y j)).card + (s.filter (fun j ↦ x j && !y j)).card =
      (s.filter (fun j ↦ x j)).card := by
  have h1 : (s.filter (fun j ↦ x j)).filter (fun j ↦ y j = true) = s.filter (fun j ↦ x j && y j) :=
    by ext j; simp only [Finset.mem_filter, Bool.and_eq_true]; tauto
  have h2 : (s.filter (fun j ↦ x j)).filter (fun j ↦ ¬ y j = true) =
      s.filter (fun j ↦ x j && !y j) := by
    ext j; simp only [Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true, Bool.not_eq_true']
    tauto
  have hadd := Finset.card_filter_add_card_filter_not
    (s := s.filter (fun j ↦ x j)) (fun j ↦ y j = true)
  rwa [h1, h2] at hadd

/-- Empirical magnetization $m_{N+1}({\bf x})$ in terms of $x_i$ and $n^+_N + n^-_N$. -/
theorem empMean_eq_of_oppCount {N : ℕ} (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    empMean x = 2 * (((oppCountPlus i x y + oppCountMinus i x y + if x i then 1 else 0 : ℕ) : ℝ) /
      (N + 1 : ℝ)) - 1 := by
  rw [empMean_apply, sum_boolSpin_eq_card]
  have htot : (Finset.univ.filter (fun j ↦ x j)).card =
      oppCountPlus i x y + oppCountMinus i x y + if x i then 1 else 0 := by
    rw [card_univ_filter_eq_erase i x, ← card_filter_and_add_not (Finset.univ.erase i) x y]; rfl
  rw [htot]; push_cast; field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]

/-! ### Aggregate transition rates, optimal symmetric feedback, and reduced HJB system -/

/-- Optimal symmetric feedback control $\alpha^*(t, x, y, n^+, n^-, n^\epsilon)$. -/
def reducedOptFeedback (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ) (b ySign : Bool)
    (nPlus nMinus nEps : ℕ) : ℝ :=
  negPart (V t (!b) ySign nPlus nMinus nEps - V t b ySign nPlus nMinus nEps)
/-- Definitional equality for `reducedOptFeedback`. -/
theorem reducedOptFeedback_def (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    reducedOptFeedback V = fun t b yS nP nM nE ↦
      negPart (V t (!b) yS nP nM nE - V t b yS nP nM nE) := by rfl
/-- Simp unfolding of `reducedOptFeedback`. -/
@[simp] theorem reducedOptFeedback_apply (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) :
    reducedOptFeedback V t b ySign nPlus nMinus nEps =
      negPart (V t (!b) ySign nPlus nMinus nEps - V t b ySign nPlus nMinus nEps) := by rfl

/-- Nonnegativity of `reducedOptFeedback`. -/
theorem reducedOptFeedback_nonneg (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ) (b ySign : Bool)
    (nPlus nMinus nEps : ℕ) : 0 ≤ reducedOptFeedback V t b ySign nPlus nMinus nEps := by
  simp [reducedOptFeedback_apply, negPart_apply]

/-- Aggregate upward jump rate $\gamma^+$ for $n^+ \mapsto n^+ + 1$ under feedback $\beta$. -/
def rateGammaPlus (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ) (b ySign : Bool)
    (nPlus nMinus nEps : ℕ) : ℝ :=
  ((nEps - nPlus : ℕ) : ℝ) * β t false true (nPlus + if b && ySign then 1 else 0)
    (nMinus + if b && !ySign then 1 else 0) (if ySign then nEps else nEps - 1)
/-- Definitional equality for `rateGammaPlus`. -/
theorem rateGammaPlus_def (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    rateGammaPlus β = fun t b yS (nP nM nE : ℕ) ↦ ((nE - nP : ℕ) : ℝ) *
      β t false true (nP + if b && yS then 1 else 0) (nM + if b && !yS then 1 else 0)
        (if yS then nE else nE - 1) := by rfl
/-- Simp unfolding of `rateGammaPlus`. -/
@[simp] theorem rateGammaPlus_apply (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) :
    rateGammaPlus β t b ySign nPlus nMinus nEps =
      ((nEps - nPlus : ℕ) : ℝ) * β t false true (nPlus + if b && ySign then 1 else 0)
        (nMinus + if b && !ySign then 1 else 0) (if ySign then nEps else nEps - 1) := by rfl

/-- Aggregate downward jump rate $\delta^+$ for $n^+ \mapsto n^+ - 1$ under feedback $\beta$. -/
def rateDeltaPlus (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ) (b ySign : Bool)
    (nPlus nMinus nEps : ℕ) : ℝ :=
  (nPlus : ℝ) * β t true true (if b && ySign then nPlus else nPlus - 1)
    (nMinus + if b && !ySign then 1 else 0) (if ySign then nEps else nEps - 1)
/-- Definitional equality for `rateDeltaPlus`. -/
theorem rateDeltaPlus_def (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    rateDeltaPlus β = fun t b yS (nP nM nE : ℕ) ↦ (nP : ℝ) *
      β t true true (if b && yS then nP else nP - 1) (nM + if b && !yS then 1 else 0)
        (if yS then nE else nE - 1) := by rfl
/-- Simp unfolding of `rateDeltaPlus`. -/
@[simp] theorem rateDeltaPlus_apply (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) :
    rateDeltaPlus β t b ySign nPlus nMinus nEps =
      (nPlus : ℝ) * β t true true (if b && ySign then nPlus else nPlus - 1)
        (nMinus + if b && !ySign then 1 else 0) (if ySign then nEps else nEps - 1) := by rfl

/-- Aggregate upward jump rate $\gamma^-$ for $n^- \mapsto n^- + 1$ among $N$ opponents. -/
def rateGammaMinus (N : ℕ) (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ) (b ySign : Bool)
    (nPlus nMinus nEps : ℕ) : ℝ :=
  ((N - nEps - nMinus : ℕ) : ℝ) * β t false false (nPlus + if b && ySign then 1 else 0)
    (nMinus + if b && !ySign then 1 else 0) (nEps + if ySign then 1 else 0)
/-- Definitional equality for `rateGammaMinus`. -/
theorem rateGammaMinus_def (N : ℕ) (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    rateGammaMinus N β = fun t b yS (nP nM nE : ℕ) ↦ ((N - nE - nM : ℕ) : ℝ) *
      β t false false (nP + if b && yS then 1 else 0) (nM + if b && !yS then 1 else 0)
        (nE + if yS then 1 else 0) := by rfl
/-- Simp unfolding of `rateGammaMinus`. -/
@[simp] theorem rateGammaMinus_apply (N : ℕ) (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) :
    rateGammaMinus N β t b ySign nPlus nMinus nEps =
      ((N - nEps - nMinus : ℕ) : ℝ) * β t false false (nPlus + if b && ySign then 1 else 0)
        (nMinus + if b && !ySign then 1 else 0) (nEps + if ySign then 1 else 0) := by rfl

/-- Aggregate downward jump rate $\delta^-$ for $n^- \mapsto n^- - 1$ under feedback $\beta$. -/
def rateDeltaMinus (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ) (b ySign : Bool)
    (nPlus nMinus nEps : ℕ) : ℝ :=
  (nMinus : ℝ) * β t true false (nPlus + if b && ySign then 1 else 0)
    (if b && !ySign then nMinus else nMinus - 1) (nEps + if ySign then 1 else 0)
/-- Definitional equality for `rateDeltaMinus`. -/
theorem rateDeltaMinus_def (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    rateDeltaMinus β = fun t b yS (nP nM nE : ℕ) ↦ (nM : ℝ) *
      β t true false (nP + if b && yS then 1 else 0) (if b && !yS then nM else nM - 1)
        (nE + if yS then 1 else 0) := by rfl
/-- Simp unfolding of `rateDeltaMinus`. -/
@[simp] theorem rateDeltaMinus_apply (β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) :
    rateDeltaMinus β t b ySign nPlus nMinus nEps =
      (nMinus : ℝ) * β t true false (nPlus + if b && ySign then 1 else 0)
        (if b && !ySign then nMinus else nMinus - 1) (nEps + if ySign then 1 else 0) := by rfl

/-- Right-hand side of the symmetric $(N + 1)$-player reduced HJB ODE system under $\alpha^*$. -/
noncomputable def reducedHJBDrift (N : ℕ) (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (reducedOptFeedback V t b ySign nPlus nMinus nEps) ^ 2 -
    rateGammaPlus (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
      (V t b ySign (nPlus + 1) nMinus nEps - V t b ySign nPlus nMinus nEps) -
    rateDeltaPlus (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
      (V t b ySign (nPlus - 1) nMinus nEps - V t b ySign nPlus nMinus nEps) -
    rateGammaMinus N (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
      (V t b ySign nPlus (nMinus + 1) nEps - V t b ySign nPlus nMinus nEps) -
    rateDeltaMinus (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
      (V t b ySign nPlus (nMinus - 1) nEps - V t b ySign nPlus nMinus nEps)
/-- Definitional equality for `reducedHJBDrift`. -/
theorem reducedHJBDrift_def (N : ℕ) (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    reducedHJBDrift N V = fun t b yS nP nM nE ↦
      (1 / 2 : ℝ) * (reducedOptFeedback V t b yS nP nM nE) ^ 2 -
        rateGammaPlus (reducedOptFeedback V) t b yS nP nM nE *
          (V t b yS (nP + 1) nM nE - V t b yS nP nM nE) -
        rateDeltaPlus (reducedOptFeedback V) t b yS nP nM nE *
          (V t b yS (nP - 1) nM nE - V t b yS nP nM nE) -
        rateGammaMinus N (reducedOptFeedback V) t b yS nP nM nE *
          (V t b yS nP (nM + 1) nE - V t b yS nP nM nE) -
        rateDeltaMinus (reducedOptFeedback V) t b yS nP nM nE *
          (V t b yS nP (nM - 1) nE - V t b yS nP nM nE) := by rfl
/-- Simp unfolding of `reducedHJBDrift`. -/
@[simp] theorem reducedHJBDrift_apply (N : ℕ) (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (b ySign : Bool) (nPlus nMinus nEps : ℕ) :
    reducedHJBDrift N V t b ySign nPlus nMinus nEps =
      (1 / 2 : ℝ) * (reducedOptFeedback V t b ySign nPlus nMinus nEps) ^ 2 -
        rateGammaPlus (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
          (V t b ySign (nPlus + 1) nMinus nEps - V t b ySign nPlus nMinus nEps) -
        rateDeltaPlus (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
          (V t b ySign (nPlus - 1) nMinus nEps - V t b ySign nPlus nMinus nEps) -
        rateGammaMinus N (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
          (V t b ySign nPlus (nMinus + 1) nEps - V t b ySign nPlus nMinus nEps) -
        rateDeltaMinus (reducedOptFeedback V) t b ySign nPlus nMinus nEps *
          (V t b ySign nPlus (nMinus - 1) nEps - V t b ySign nPlus nMinus nEps) := by rfl

/-- Classical solution predicate on $[0, T]$ for the reduced symmetric $(N + 1)$-player HJB
backward ODE system across all `ValidReducedCounts N nPlus nMinus nEps`. -/
def IsReducedHJBSolution (N : ℕ) (T ε : ℝ) (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ b ySign nPlus nMinus nEps, ValidReducedCounts N nPlus nMinus nEps →
    ContinuousOn (fun t ↦ V t b ySign nPlus nMinus nEps) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, ∀ b ySign nPlus nMinus nEps, ValidReducedCounts N nPlus nMinus nEps →
    HasDerivWithinAt (fun s ↦ V s b ySign nPlus nMinus nEps)
      (reducedHJBDrift N V t b ySign nPlus nMinus nEps) (Icc 0 T) t) ∧
  (∀ b ySign nPlus nMinus nEps, ValidReducedCounts N nPlus nMinus nEps →
    V T b ySign nPlus nMinus nEps = -boolSpin b *
      (2 * (((nPlus + nMinus + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ)) - 1 +
        localField ε ySign))
/-- Definitional equality for `IsReducedHJBSolution`. -/
theorem isReducedHJBSolution_def (N : ℕ) (T ε : ℝ) (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    IsReducedHJBSolution N T ε V =
      ((∀ b yS nP nM nE, ValidReducedCounts N nP nM nE →
        ContinuousOn (fun t ↦ V t b yS nP nM nE) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ b yS nP nM nE, ValidReducedCounts N nP nM nE →
        HasDerivWithinAt (fun s ↦ V s b yS nP nM nE) (reducedHJBDrift N V t b yS nP nM nE)
          (Icc 0 T) t) ∧
      (∀ b yS nP nM nE, ValidReducedCounts N nP nM nE → V T b yS nP nM nE = -boolSpin b *
        (2 * (((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ)) - 1 + localField ε yS))) :=
  by rfl
/-- Logical characterization of `IsReducedHJBSolution`. -/
@[simp] theorem isReducedHJBSolution_iff {N : ℕ} {T ε : ℝ}
    {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} :
    IsReducedHJBSolution N T ε V ↔
      (∀ b yS nP nM nE, ValidReducedCounts N nP nM nE →
        ContinuousOn (fun t ↦ V t b yS nP nM nE) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ b yS nP nM nE, ValidReducedCounts N nP nM nE →
        HasDerivWithinAt (fun s ↦ V s b yS nP nM nE) (reducedHJBDrift N V t b yS nP nM nE)
          (Icc 0 T) t) ∧
      (∀ b yS nP nM nE, ValidReducedCounts N nP nM nE → V T b yS nP nM nE = -boolSpin b *
        (2 * (((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ)) - 1 + localField ε yS)) :=
  by rfl

/-! ### Exact lumpability lifting to the full $(N + 1)$-player HJB system -/

/-- Lifting of an aggregate value function $V$ to a full $(N + 1)$-player value profile. -/
def liftReducedValue {N : ℕ} (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    Fin (N + 1) → NPlayerControl (N + 1) :=
  fun i t x y ↦ V t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y)
/-- Definitional equality for `liftReducedValue`. -/
theorem liftReducedValue_def {N : ℕ} (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    liftReducedValue (N := N) V =
      fun i t x y ↦ V t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) :=
  by rfl
/-- Simp unfolding of `liftReducedValue`. -/
@[simp] theorem liftReducedValue_apply {N : ℕ} (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ)
    (i : Fin (N + 1)) (t : ℝ) (x y : Fin (N + 1) → Bool) :
    liftReducedValue V i t x y =
      V t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) := by rfl

private lemma flipDiff_liftReducedValue_self {N : ℕ} (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ)
    (i : Fin (N + 1)) (t : ℝ) (x y : Fin (N + 1) → Bool) :
    flipDiff (fun x' ↦ liftReducedValue V i t x' y) i x =
      V t (!x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) -
        V t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) := by
  rw [flipDiff_apply, liftReducedValue_apply, liftReducedValue_apply,
    oppCountPlus_flipState_self, oppCountMinus_flipState_self, flipState_apply]; simp

/-- Agreement of `nPlayerFeedbackOfValue (liftReducedValue V)` with `reducedOptFeedback`. -/
theorem nPlayerFeedbackOfValue_liftReducedValue {N : ℕ}
    (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (i : Fin (N + 1)) (t : ℝ) (x y : Fin (N + 1) → Bool) :
    nPlayerFeedbackOfValue (liftReducedValue V) i t x y =
      reducedOptFeedback V t (x i) (y i)
        (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) := by
  rw [nPlayerFeedbackOfValue_apply, flipDiff_liftReducedValue_self, reducedOptFeedback_apply]

private lemma sum_four_bool_const {M : ℕ} (s : Finset (Fin M)) (x y : Fin M → Bool)
    (f : Fin M → ℝ) (cFT cTT cFF cTF : ℝ)
    (hFT : ∀ j ∈ s, x j = false → y j = true → f j = cFT)
    (hTT : ∀ j ∈ s, x j = true → y j = true → f j = cTT)
    (hFF : ∀ j ∈ s, x j = false → y j = false → f j = cFF)
    (hTF : ∀ j ∈ s, x j = true → y j = false → f j = cTF) :
    (∑ j ∈ s, f j) = ((s.filter (fun j ↦ !x j && y j)).card : ℝ) * cFT +
      ((s.filter (fun j ↦ x j && y j)).card : ℝ) * cTT +
      ((s.filter (fun j ↦ !x j && !y j)).card : ℝ) * cFF +
      ((s.filter (fun j ↦ x j && !y j)).card : ℝ) * cTF := by
  have hpt : ∀ j ∈ s, f j =
      (if (!x j && y j) = true then cFT else 0) + (if (x j && y j) = true then cTT else 0) +
      (if (!x j && !y j) = true then cFF else 0) + (if (x j && !y j) = true then cTF else 0) := by
    intro j hj; cases hxj : x j <;> cases hyj : y j <;> simp only [Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero,
      zero_add]
    · exact hFF j hj hxj hyj
    · exact hFT j hj hxj hyj
    · exact hTF j hj hxj hyj
    · exact hTT j hj hxj hyj
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

private lemma neg_negPart_mul_sub_half_sq (p : ℝ) :
    -(negPart p * p) - (1 / 2 : ℝ) * (negPart p) ^ 2 = (1 / 2 : ℝ) * (negPart p) ^ 2 := by
  rw [negPart_apply]
  rcases le_or_gt 0 p with hp | hp <;> [rw [max_eq_right (by linarith)];
    rw [max_eq_left (by linarith)]] <;> ring

private lemma hjb_split {d s h t₁ t₂ t₃ t₄ : ℝ} (hd : -d - h = h) (hs : s = t₁ + t₂ + t₃ + t₄) :
    -(d + s) - h = h - t₁ - t₂ - t₃ - t₄ := by linarith

/-- Exact lumpability of `nPlayerHJBDrift` on lifted symmetric value functions. -/
theorem nPlayerHJBDrift_liftReducedValue {N : ℕ} (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    nPlayerHJBDrift (fun j x' y' ↦ liftReducedValue V j t x' y') i x y =
      reducedHJBDrift N V t (x i) (y i)
        (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) := by
  rw [nPlayerHJBDrift_apply, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_insert (Finset.notMem_erase i _)]
  have hj_opt (j : Fin (N + 1)) : negPart (flipDiff (fun x' ↦ liftReducedValue V j t x' y) j x) =
      reducedOptFeedback V t (x j) (y j) (oppCountPlus j x y) (oppCountMinus j x y)
        (oppCountEps j y) := by rw [flipDiff_liftReducedValue_self, reducedOptFeedback_apply]
  simp_rw [hj_opt]
  have hflip_i {j : Fin (N + 1)} (hij : j ≠ i) :
      flipDiff (fun x' ↦ liftReducedValue V i t x' y) j x =
        V t (x i) (y i) (oppCountPlus i (flipState x j) y)
          (oppCountMinus i (flipState x j) y) (oppCountEps i y) -
        V t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) := by
    rw [flipDiff_apply, liftReducedValue_apply, liftReducedValue_apply, flipState_apply]
    simp [hij.symm]
  have hdiag := neg_negPart_mul_sub_half_sq (flipDiff (fun x' ↦ liftReducedValue V i t x' y) i x)
  rw [hj_opt i] at hdiag; rw [reducedHJBDrift_apply]; refine hjb_split hdiag ?_
  rw [rateGammaPlus_apply, rateDeltaPlus_apply, rateGammaMinus_apply, rateDeltaMinus_apply,
    ← card_opp_false_true i x y, ← card_opp_false_false i x y]
  simp only [mul_assoc]
  refine sum_four_bool_const (Finset.univ.erase i) x y _ _ _ _ _ ?_ ?_ ?_ ?_
  · intro j hj hxj hyj; have hij := (Finset.mem_erase.mp hj).1
    rw [hflip_i hij, oppCountPlus_of_ne hij, oppCountMinus_of_ne hij, oppCountEps_of_ne hij,
      oppCountPlus_flipState_of_ne hij, oppCountMinus_flipState_of_ne hij, hxj, hyj]; simp
  · intro j hj hxj hyj; have hij := (Finset.mem_erase.mp hj).1
    rw [hflip_i hij, oppCountPlus_of_ne hij, oppCountMinus_of_ne hij, oppCountEps_of_ne hij,
      oppCountPlus_flipState_of_ne hij, oppCountMinus_flipState_of_ne hij, hxj, hyj]; simp
  · intro j hj hxj hyj; have hij := (Finset.mem_erase.mp hj).1
    rw [hflip_i hij, oppCountPlus_of_ne hij, oppCountMinus_of_ne hij, oppCountEps_of_ne hij,
      oppCountPlus_flipState_of_ne hij, oppCountMinus_flipState_of_ne hij, hxj, hyj]; simp
  · intro j hj hxj hyj; have hij := (Finset.mem_erase.mp hj).1
    rw [hflip_i hij, oppCountPlus_of_ne hij, oppCountMinus_of_ne hij, oppCountEps_of_ne hij,
      oppCountPlus_flipState_of_ne hij, oppCountMinus_flipState_of_ne hij, hxj, hyj]; simp

/-- Any solution $V$ of `IsReducedHJBSolution N T ε V` lifts via `liftReducedValue V` to a
classical solution of the full $(N + 1)$-player HJB system. -/
theorem isNPlayerHJBSolution_liftReducedValue {N : ℕ} {T ε : ℝ}
    {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} (hV : IsReducedHJBSolution N T ε V) :
    IsNPlayerHJBSolution T ε (liftReducedValue (N := N) V) := by
  rcases isReducedHJBSolution_iff.mp hV with ⟨hcont, hderiv, hterm⟩
  refine isNPlayerHJBSolution_iff.mpr
    ⟨fun i x y ↦ hcont _ _ _ _ _ (validReducedCounts_oppCount i x y),
     fun t ht i x y ↦ nPlayerHJBDrift_liftReducedValue V t i x y ▸
       hderiv t ht _ _ _ _ _ (validReducedCounts_oppCount i x y), fun i x y ↦ ?_⟩
  rw [liftReducedValue_apply, hterm _ _ _ _ _ (validReducedCounts_oppCount i x y),
    empMean_eq_of_oppCount i x y]

/-! ### Global existence and *a priori* bounds for the reduced HJB system -/

private instance instDecidableValidReducedCounts (N nP nM nE : ℕ) :
    Decidable (ValidReducedCounts N nP nM nE) := by rw [validReducedCounts_iff]; infer_instance

private abbrev FullIdx (N : ℕ) : Type :=
  Bool × Bool × Fin (N + 1) × Fin (N + 1) × Fin (N + 1)

private abbrev ReducedIdx (N : ℕ) : Type :=
  { q : FullIdx N // ValidReducedCounts N q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.val }

private instance instNonemptyReducedIdx (N : ℕ) : Nonempty (ReducedIdx N) :=
  ⟨⟨(false, false, ⟨0, Nat.zero_lt_succ N⟩, ⟨0, Nat.zero_lt_succ N⟩, ⟨0, Nat.zero_lt_succ N⟩),
    by simp⟩⟩

private def mkFullIdx {N : ℕ} (b ySign : Bool) {nP nM nE : ℕ}
    (h : ValidReducedCounts N nP nM nE) : FullIdx N :=
  (b, ySign, ⟨nP, Nat.lt_succ_of_le (h.2.1.trans h.1)⟩,
    ⟨nM, Nat.lt_succ_of_le (h.2.2.trans (Nat.sub_le N nE))⟩, ⟨nE, Nat.lt_succ_of_le h.1⟩)

private def extendFullIdx {N : ℕ} (w : FullIdx N → ℝ) (b ySign : Bool) (nP nM nE : ℕ) : ℝ :=
  if h : ValidReducedCounts N nP nM nE then w (mkFullIdx b ySign h) else 0

private lemma extendFullIdx_of_valid {N : ℕ} (w : FullIdx N → ℝ) (b ySign : Bool)
    {nP nM nE : ℕ} (h : ValidReducedCounts N nP nM nE) :
    extendFullIdx w b ySign nP nM nE = w (mkFullIdx b ySign h) := by
  simp only [extendFullIdx, h, ↓reduceDIte]

private def clampVal (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma abs_clampVal_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampVal M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampVal_eq_self {M x : ℝ} (hx : |x| ≤ M) : clampVal M x = x := by
  rw [abs_le] at hx; rw [clampVal, min_eq_right hx.2, max_eq_right hx.1]

private lemma clampVal_mono (M : ℝ) : Monotone (clampVal M) :=
  fun _ _ hxy ↦ max_le_max_left (-M) (min_le_min_left M hxy)

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  cases le_total a x <;> cases le_total a y <;> simp only [max_eq_left, max_eq_right, *] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma abs_clampVal_sub_le (M x y : ℝ) : |clampVal M x - clampVal M y| ≤ |x - y| := by
  refine (abs_max_sub_max_le (-M) (min M x) (min M y)).trans ?_
  cases le_total M x <;> cases le_total M y <;> simp only [min_eq_left, min_eq_right, *] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma abs_negPart_sub_le (x y : ℝ) : |negPart x - negPart y| ≤ |x - y| := by
  rw [negPart_apply, negPart_apply, max_comm (-x) 0, max_comm (-y) 0]
  exact (abs_max_sub_max_le 0 (-x) (-y)).trans_eq (by rw [show -x - -y = -(x - y) by ring, abs_neg])

private lemma abs_mul_sub_mul_le (a₁ : ℝ) {a₂ b₁ : ℝ} (b₂ : ℝ) {Ba Bb : ℝ}
    (ha : |a₂| ≤ Ba) (hb : |b₁| ≤ Bb) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| * Bb + Ba * |b₁ - b₂| :=
  calc |a₁ * b₁ - a₂ * b₂| = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
    _ ≤ |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by
      simpa only [abs_mul] using abs_add_le ((a₁ - a₂) * b₁) (a₂ * (b₁ - b₂))
    _ ≤ |a₁ - a₂| * Bb + Ba * |b₁ - b₂| := by gcongr

private noncomputable def clampedDriftVec (N : ℕ) (M : ℝ) (w : FullIdx N → ℝ) : FullIdx N → ℝ :=
  fun q ↦ if ValidReducedCounts N q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.val then
    reducedHJBDrift N (fun _ b yS nP nM nE ↦ clampVal M (extendFullIdx w b yS nP nM nE))
      0 q.1 q.2.1 q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.val else 0

private lemma lipschitz_clampedDriftVec (N : ℕ) {M : ℝ} (hM : 0 ≤ M) (w₁ w₂ : FullIdx N → ℝ) :
    ‖clampedDriftVec N M w₁ - clampedDriftVec N M w₂‖ ≤ ((4 + 32 * (N : ℝ)) * M) * ‖w₁ - w₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (x := clampedDriftVec N M w₁ - clampedDriftVec N M w₂)
    (by positivity)).mpr fun q ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]; simp only [clampedDriftVec]
  split_ifs with hq; swap
  · rw [sub_self, abs_zero]; positivity
  let u (w : FullIdx N → ℝ) (b yS : Bool) (nP nM nE : ℕ) :=
    clampVal M (extendFullIdx w b yS nP nM nE)
  have hu_lip (b yS : Bool) (nP nM nE : ℕ) :
      |u w₁ b yS nP nM nE - u w₂ b yS nP nM nE| ≤ ‖w₁ - w₂‖ := by
    refine (abs_clampVal_sub_le M _ _).trans ?_; simp only [extendFullIdx]; split_ifs with h
    · simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (w₁ - w₂) (mkFullIdx b yS h)
    · simp [norm_nonneg]
  have hd_bdd (w : FullIdx N → ℝ) (b₁ b₂ yS : Bool) (p₁ m₁ e₁ p₂ m₂ e₂ : ℕ) :
      |u w b₁ yS p₁ m₁ e₁ - u w b₂ yS p₂ m₂ e₂| ≤ 2 * M := by
    have h₁ := abs_clampVal_le hM (extendFullIdx w b₁ yS p₁ m₁ e₁)
    have h₂ := abs_clampVal_le hM (extendFullIdx w b₂ yS p₂ m₂ e₂)
    exact (abs_sub _ _).trans (by linarith)
  have hd_lip (b₁ b₂ yS : Bool) (p₁ m₁ e₁ p₂ m₂ e₂ : ℕ) :
      |(u w₁ b₁ yS p₁ m₁ e₁ - u w₁ b₂ yS p₂ m₂ e₂) -
        (u w₂ b₁ yS p₁ m₁ e₁ - u w₂ b₂ yS p₂ m₂ e₂)| ≤ 2 * ‖w₁ - w₂‖ := by
    have h₁ := hu_lip b₁ yS p₁ m₁ e₁; have h₂ := hu_lip b₂ yS p₂ m₂ e₂
    rw [sub_sub_sub_comm]; exact (abs_sub _ _).trans (by linarith)
  have hfb_bdd (w : FullIdx N → ℝ) (b yS : Bool) (nP nM nE : ℕ) :
      |reducedOptFeedback (fun _ ↦ u w) 0 b yS nP nM nE| ≤ 2 * M := by
    rw [reducedOptFeedback_apply, negPart_apply, abs_of_nonneg (le_max_right _ _)]
    exact max_le
      (by linarith [(abs_le.mp (hd_bdd w (!b) b yS nP nM nE nP nM nE)).1]) (by positivity)
  have hfb_lip (b yS : Bool) (nP nM nE : ℕ) :
      |reducedOptFeedback (fun _ ↦ u w₁) 0 b yS nP nM nE -
        reducedOptFeedback (fun _ ↦ u w₂) 0 b yS nP nM nE| ≤ 2 * ‖w₁ - w₂‖ :=
    (abs_negPart_sub_le _ _).trans (hd_lip (!b) b yS nP nM nE nP nM nE)
  have hterm {c : ℕ} (hc : c ≤ N) (bo yo bi yi : Bool) (po mo eo p' m' p₀ m₀ e₀ : ℕ) :
      |(c : ℝ) * reducedOptFeedback (fun _ ↦ u w₁) 0 bo yo po mo eo *
          (u w₁ bi yi p' m' e₀ - u w₁ bi yi p₀ m₀ e₀) -
        (c : ℝ) * reducedOptFeedback (fun _ ↦ u w₂) 0 bo yo po mo eo *
          (u w₂ bi yi p' m' e₀ - u w₂ bi yi p₀ m₀ e₀)| ≤ 8 * (N : ℝ) * M * ‖w₁ - w₂‖ := by
    have hm := abs_mul_sub_mul_le (reducedOptFeedback (fun _ ↦ u w₁) 0 bo yo po mo eo)
      (u w₂ bi yi p' m' e₀ - u w₂ bi yi p₀ m₀ e₀)
      (hfb_bdd w₂ bo yo po mo eo) (hd_bdd w₁ bi bi yi p' m' e₀ p₀ m₀ e₀)
    have hfl := hfb_lip bo yo po mo eo; have hdl := hd_lip bi bi yi p' m' e₀ p₀ m₀ e₀
    have hm' : |reducedOptFeedback (fun _ ↦ u w₁) 0 bo yo po mo eo *
          (u w₁ bi yi p' m' e₀ - u w₁ bi yi p₀ m₀ e₀) -
        reducedOptFeedback (fun _ ↦ u w₂) 0 bo yo po mo eo *
          (u w₂ bi yi p' m' e₀ - u w₂ bi yi p₀ m₀ e₀)| ≤ 8 * M * ‖w₁ - w₂‖ := by nlinarith
    rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
    exact (mul_le_mul (Nat.cast_le.mpr hc) hm' (abs_nonneg _) (Nat.cast_nonneg N)).trans_eq
      (by ring)
  rcases q with ⟨b, yS, ⟨nP, _⟩, ⟨nM, _⟩, ⟨nE, _⟩⟩; dsimp only at hq ⊢
  rw [validReducedCounts_iff] at hq
  have hsq : |(1 / 2 : ℝ) * (reducedOptFeedback (fun _ ↦ u w₁) 0 b yS nP nM nE) ^ 2 -
      (1 / 2 : ℝ) * (reducedOptFeedback (fun _ ↦ u w₂) 0 b yS nP nM nE) ^ 2| ≤
      4 * M * ‖w₁ - w₂‖ := by
    have hm := abs_mul_sub_mul_le (reducedOptFeedback (fun _ ↦ u w₁) 0 b yS nP nM nE)
      (reducedOptFeedback (fun _ ↦ u w₂) 0 b yS nP nM nE)
      (hfb_bdd w₂ b yS nP nM nE) (hfb_bdd w₁ b yS nP nM nE)
    have hfl := hfb_lip b yS nP nM nE
    rw [sq, sq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]; nlinarith
  have h1 := hterm ((Nat.sub_le nE nP).trans hq.1) false true b yS
    (nP + if b && yS then 1 else 0) (nM + if b && !yS then 1 else 0)
    (if yS then nE else nE - 1) (nP + 1) nM nP nM nE
  have h2 := hterm (hq.2.1.trans hq.1) true true b yS (if b && yS then nP else nP - 1)
    (nM + if b && !yS then 1 else 0) (if yS then nE else nE - 1) (nP - 1) nM nP nM nE
  have h3 := hterm ((Nat.sub_le (N - nE) nM).trans (Nat.sub_le N nE)) false false b yS
    (nP + if b && yS then 1 else 0) (nM + if b && !yS then 1 else 0)
    (nE + if yS then 1 else 0) nP (nM + 1) nP nM nE
  have h4 := hterm (hq.2.2.trans (Nat.sub_le N nE)) true false b yS
    (nP + if b && yS then 1 else 0) (if b && !yS then nM else nM - 1)
    (nE + if yS then 1 else 0) nP (nM - 1) nP nM nE
  have htri (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ) :
      |(a₀ - a₁ - a₂ - a₃ - a₄) - (b₀ - b₁ - b₂ - b₃ - b₄)| ≤
        |a₀ - b₀| + |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| + |a₄ - b₄| := by
    rw [show (a₀ - a₁ - a₂ - a₃ - a₄) - (b₀ - b₁ - b₂ - b₃ - b₄) =
      (a₀ - b₀) - (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃) - (a₄ - b₄) by ring]
    linarith [abs_sub ((a₀ - b₀) - (a₁ - b₁) - (a₂ - b₂) - (a₃ - b₃)) (a₄ - b₄),
      abs_sub ((a₀ - b₀) - (a₁ - b₁) - (a₂ - b₂)) (a₃ - b₃),
      abs_sub ((a₀ - b₀) - (a₁ - b₁)) (a₂ - b₂), abs_sub (a₀ - b₀) (a₁ - b₁)]
  simp only [reducedHJBDrift_apply, rateGammaPlus_apply, rateDeltaPlus_apply,
    rateGammaMinus_apply, rateDeltaMinus_apply, u] at hsq h1 h2 h3 h4 ⊢
  exact (htri _ _ _ _ _ _ _ _ _ _).trans (by linarith)

private lemma finite_max_principle_backward {α : Type*} [Finite α] [Nonempty α]
    {T M : ℝ} (hT : 0 ≤ T) {V G : ℝ → α → ℝ}
    (hcont : ∀ i, ContinuousOn (fun t ↦ V t i) (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun s ↦ V s i) (G t i) (Icc 0 T) t)
    (hterm : ∀ i, V T i ≤ M) (hmax : ∀ t ∈ Ico 0 T, ∀ i, (∀ j, V t j ≤ V t i) → 0 ≤ G t i) :
    ∀ t ∈ Icc 0 T, ∀ i, V t i ≤ M := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  intro t₁ ht₁ i₁; by_contra hlt; push Not at hlt
  let δ : ℝ := (V t₁ i₁ - M) / (T + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by linarith)
  let ψ (s : ℝ) (i : α) : ℝ := V s i + δ * (s - T)
  have hex (i : α) : ∃ t ∈ Icc 0 T, IsMaxOn (fun s ↦ ψ s i) (Icc 0 T) t :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT⟩
      ((hcont i).add ((continuousOn_id.sub continuousOn_const).const_mul δ))
  choose tMax htMax_mem htMax using hex
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ψ (tMax i) i)
    Finset.univ_nonempty
  set t₀ := tMax i₀
  have ht₀ : t₀ ∈ Icc 0 T := htMax_mem i₀
  have hglobal (s : ℝ) (hs : s ∈ Icc 0 T) (j : α) : ψ s j ≤ ψ t₀ i₀ :=
    (htMax j hs).trans (hi₀ j (Finset.mem_univ j))
  have hgtM : M < ψ t₀ i₀ := by
    refine (?_ : M < ψ t₁ i₁).trans_le (hglobal t₁ ht₁ i₁); dsimp [ψ, δ]
    have : V t₁ i₁ - M + (V t₁ i₁ - M) / (T + 1) * (t₁ - T) =
        (V t₁ i₁ - M) * ((t₁ + 1) / (T + 1)) := by field_simp [show T + 1 ≠ 0 by linarith]; ring
    nlinarith [div_pos (show (0 : ℝ) < t₁ + 1 by linarith [ht₁.1]) (show 0 < T + 1 by linarith)]
  have ht₀_lt : t₀ < T := ht₀.2.eq_or_lt.resolve_left fun h ↦ by
    linarith [show ψ t₀ i₀ ≤ M by rw [h]; simpa [ψ] using hterm i₀]
  have hG_nonneg : 0 ≤ G t₀ i₀ := hmax t₀ ⟨ht₀.1, ht₀_lt⟩ i₀ fun j ↦ by
    have := hglobal t₀ ht₀ j; dsimp [ψ] at this; linarith
  have hψ_deriv : HasDerivWithinAt (fun s ↦ ψ s i₀) (G t₀ i₀ + δ) (Ioi t₀) t₀ := by
    have hd := (hderiv t₀ ht₀ i₀).add
      (((hasDerivWithinAt_id t₀ (Icc 0 T)).sub_const T).const_mul δ)
    rw [mul_one] at hd
    exact hd.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀_lt) fun s hs ↦ ⟨ht₀.1.trans hs.1.le, hs.2.le⟩)
  have hd_nonpos : G t₀ i₀ + δ ≤ 0 := by
    have hts := hasDerivWithinAt_iff_tendsto_slope.mp hψ_deriv
    rw [show Ioi t₀ \ {t₀} = Ioi t₀ by ext x; simp] at hts
    refine le_of_tendsto hts ?_; filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hglobal s ⟨ht₀.1.trans hs.1.le, hs.2.le⟩ i₀)) (sub_nonneg.mpr hs.1.le)
  linarith

private lemma fb_term_nonpos {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} {c : ℕ}
    {bo yo : Bool} {po mo eo : ℕ} {d : ℝ} (hd : 0 < c → d ≤ 0) :
    (c : ℝ) * reducedOptFeedback V 0 bo yo po mo eo * d ≤ 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Nat.cast_nonneg c) (reducedOptFeedback_nonneg V 0 bo yo po mo eo)) (hd hc)

private lemma fb_term_nonneg {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} {c : ℕ}
    {bo yo : Bool} {po mo eo : ℕ} {d : ℝ} (hd : 0 < c → 0 ≤ d) :
    0 ≤ (c : ℝ) * reducedOptFeedback V 0 bo yo po mo eo * d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg c) (reducedOptFeedback_nonneg V 0 bo yo po mo eo)) (hd hc)

private lemma sub4_nonneg {a t₁ t₂ t₃ t₄ : ℝ} (h0 : 0 ≤ a)
    (h1 : t₁ ≤ 0) (h2 : t₂ ≤ 0) (h3 : t₃ ≤ 0) (h4 : t₄ ≤ 0) : 0 ≤ a - t₁ - t₂ - t₃ - t₄ := by
  linarith

private lemma sub4_nonpos {a t₁ t₂ t₃ t₄ : ℝ} (h0 : a = 0)
    (h1 : 0 ≤ t₁) (h2 : 0 ≤ t₂) (h3 : 0 ≤ t₃) (h4 : 0 ≤ t₄) : a - t₁ - t₂ - t₃ - t₄ ≤ 0 := by
  linarith

private lemma drift_nonneg_at_max {N : ℕ} {f : Bool → Bool → ℕ → ℕ → ℕ → ℝ}
    {b yS : Bool} {nP nM nE : ℕ} (hq : ValidReducedCounts N nP nM nE)
    (hmax : ∀ b' yS' p' m' e', ValidReducedCounts N p' m' e' →
      f b' yS' p' m' e' ≤ f b yS nP nM nE) :
    0 ≤ reducedHJBDrift N (fun _ ↦ f) 0 b yS nP nM nE := by
  rw [validReducedCounts_iff] at hq
  rw [reducedHJBDrift_apply, rateGammaPlus_apply, rateDeltaPlus_apply,
    rateGammaMinus_apply, rateDeltaMinus_apply]
  refine sub4_nonneg (by positivity) (fb_term_nonpos fun _ ↦ ?_) (fb_term_nonpos fun _ ↦ ?_)
    (fb_term_nonpos fun _ ↦ ?_) (fb_term_nonpos fun _ ↦ ?_)
  · exact sub_nonpos.mpr (hmax b yS (nP + 1) nM nE ⟨hq.1, by omega, hq.2.2⟩)
  · exact sub_nonpos.mpr (hmax b yS (nP - 1) nM nE ⟨hq.1, by omega, hq.2.2⟩)
  · exact sub_nonpos.mpr (hmax b yS nP (nM + 1) nE ⟨hq.1, hq.2.1, by omega⟩)
  · exact sub_nonpos.mpr (hmax b yS nP (nM - 1) nE ⟨hq.1, hq.2.1, by omega⟩)

private lemma drift_nonpos_at_min {N : ℕ} {f : Bool → Bool → ℕ → ℕ → ℕ → ℝ}
    {b yS : Bool} {nP nM nE : ℕ} (hq : ValidReducedCounts N nP nM nE)
    (hmin : ∀ b' yS' p' m' e', ValidReducedCounts N p' m' e' →
      f b yS nP nM nE ≤ f b' yS' p' m' e') :
    reducedHJBDrift N (fun _ ↦ f) 0 b yS nP nM nE ≤ 0 := by
  have hflip := hmin (!b) yS nP nM nE hq
  rw [validReducedCounts_iff] at hq
  rw [reducedHJBDrift_apply, rateGammaPlus_apply, rateDeltaPlus_apply,
    rateGammaMinus_apply, rateDeltaMinus_apply]
  refine sub4_nonpos ?_ (fb_term_nonneg fun _ ↦ ?_) (fb_term_nonneg fun _ ↦ ?_)
    (fb_term_nonneg fun _ ↦ ?_) (fb_term_nonneg fun _ ↦ ?_)
  · rw [reducedOptFeedback_apply, negPart_apply, max_eq_right (by linarith), zero_pow two_ne_zero,
      mul_zero]
  · exact sub_nonneg.mpr (hmin b yS (nP + 1) nM nE ⟨hq.1, by omega, hq.2.2⟩)
  · exact sub_nonneg.mpr (hmin b yS (nP - 1) nM nE ⟨hq.1, by omega, hq.2.2⟩)
  · exact sub_nonneg.mpr (hmin b yS nP (nM + 1) nE ⟨hq.1, hq.2.1, by omega⟩)
  · exact sub_nonneg.mpr (hmin b yS nP (nM - 1) nE ⟨hq.1, hq.2.1, by omega⟩)

private lemma abs_terminal_le {N nP nM nE : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hq : ValidReducedCounts N nP nM nE) (b yS : Bool) :
    |-boolSpin b * (2 * (((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ)) - 1 +
      localField ε yS)| ≤ 1 + ε := by
  rw [validReducedCounts_iff] at hq; rw [abs_mul, abs_neg, abs_boolSpin, one_mul]
  have hle_nat : nP + nM + (if b then 1 else 0) ≤ N + 1 := by cases b <;> simp <;> omega
  have hdiv0 : 0 ≤ ((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ) := by positivity
  have hdiv1 : ((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hle_nat
  have hlf : |localField ε yS| = ε := by
    rw [localField_apply, abs_mul, abs_boolSpin, mul_one, abs_of_nonneg hε]
  have hmid : |2 * (((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ)) - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [abs_add_le (2 * (((nP + nM + if b then 1 else 0 : ℕ) : ℝ) / (N + 1 : ℝ)) - 1)
    (localField ε yS)]

private lemma hasDerivWithinAt_of_eq_sub_integral {T c : ℝ} {u g : ℝ → ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn g (Icc 0 T)) (hsol : ∀ t ∈ Icc 0 T, u t = c - ∫ s in t..T, g s) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt u (g t) (Icc 0 T) t := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 (min T s))
  have hgExt : Continuous gExt := hg.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hExt_eq {s : ℝ} (hs : s ∈ Icc 0 T) : gExt s = g s := by
    dsimp [gExt]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hcongr : EqOn u (fun r ↦ (c - ∫ s in (0 : ℝ)..T, gExt s) + ∫ s in (0 : ℝ)..r, gExt s)
      (Icc 0 T) := fun r hr ↦ by
    have heq_int : (∫ s in r..T, g s) = ∫ s in r..T, gExt s :=
      intervalIntegral.integral_congr fun s hs ↦
        (hExt_eq (by rw [uIcc_of_le hr.2] at hs; exact ⟨hr.1.trans hs.1, hs.2⟩)).symm
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hgExt.intervalIntegrable (μ := volume) 0 r) (hgExt.intervalIntegrable (μ := volume) r T)
    rw [hsol r hr, heq_int]; dsimp only; linarith
  intro t ht
  have hftc := (intervalIntegral.integral_hasStrictDerivAt_right
    (hgExt.intervalIntegrable (μ := volume) 0 t)
    (hgExt.stronglyMeasurableAtFilter volume (nhds t)) hgExt.continuousAt).hasDerivAt
  rw [hExt_eq ht] at hftc
  exact ((hftc.hasDerivWithinAt (s := Icc 0 T)).const_add
    (c - ∫ s in (0 : ℝ)..T, gExt s)).congr hcongr (hcongr ht)

/-- Uniform *a priori* bound $|V| \le 1 + \epsilon$ on $[0, T]$ for every classical solution of
the reduced symmetric HJB system. -/
theorem abs_le_of_isReducedHJBSolution {N : ℕ} {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} (hV : IsReducedHJBSolution N T ε V)
    {t : ℝ} (ht : t ∈ Icc 0 T) {b ySign : Bool} {nPlus nMinus nEps : ℕ}
    (hq : ValidReducedCounts N nPlus nMinus nEps) :
    |V t b ySign nPlus nMinus nEps| ≤ 1 + ε := by
  rcases isReducedHJBSolution_iff.mp hV with ⟨hcont, hderiv, hterm⟩
  let u : ℝ → ReducedIdx N → ℝ :=
    fun s q ↦ V s q.1.1 q.1.2.1 q.1.2.2.1.val q.1.2.2.2.1.val q.1.2.2.2.2.val
  let g : ℝ → ReducedIdx N → ℝ :=
    fun s q ↦ reducedHJBDrift N V s q.1.1 q.1.2.1 q.1.2.2.1.val q.1.2.2.2.1.val q.1.2.2.2.2.val
  have hu_term (q : ReducedIdx N) : |u T q| ≤ 1 + ε := by
    dsimp [u]; rw [hterm _ _ _ _ _ q.2]; exact abs_terminal_le hε q.2 _ _
  have hup := finite_max_principle_backward hT (fun q ↦ hcont _ _ _ _ _ q.2)
    (fun s hs q ↦ hderiv s hs _ _ _ _ _ q.2) (fun q ↦ (le_abs_self _).trans (hu_term q))
    fun s _ q hmax ↦ drift_nonneg_at_max q.2 fun b' yS' _ _ _ hv ↦ hmax ⟨mkFullIdx b' yS' hv, hv⟩
  have hlo := finite_max_principle_backward (V := fun s q ↦ -u s q) (G := fun s q ↦ -g s q) hT
    (fun q ↦ (hcont _ _ _ _ _ q.2).neg) (fun s hs q ↦ (hderiv s hs _ _ _ _ _ q.2).neg)
    (fun q ↦ (neg_le_abs _).trans (hu_term q)) fun s _ q hmax ↦ neg_nonneg.mpr
      (drift_nonpos_at_min q.2 fun b' yS' _ _ _ hv ↦
        neg_le_neg_iff.mp (hmax ⟨mkFullIdx b' yS' hv, hv⟩))
  exact abs_le.mpr
    ⟨neg_le.mp (hlo t ht ⟨mkFullIdx b ySign hq, hq⟩), hup t ht ⟨mkFullIdx b ySign hq, hq⟩⟩

/-- Global existence of a classical solution $V$ to the symmetric $(N + 1)$-player reduced HJB
backward ODE system on $[0, T]$ for every $N \in \mathbb{N}$, $T \ge 0$, and $\epsilon \ge 0$. -/
theorem exists_isReducedHJBSolution (N : ℕ) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    ∃ V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ, IsReducedHJBSolution N T ε V := by
  let M : ℝ := 1 + ε; have hM : 0 ≤ M := by positivity
  let K : ℝ := (4 + 32 * (N : ℝ)) * M
  have hF_lip : LipschitzWith (Real.toNNReal K) (clampedDriftVec N M) :=
    LipschitzWith.of_dist_le_mul (f := clampedDriftVec N M) fun w₁ w₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact lipschitz_clampedDriftVec N hM w₁ w₂
  have hf : ODE.IsCaratheodoryLipschitzOn
      (fun (_ : ℝ) (w : FullIdx N → ℝ) ↦ clampedDriftVec N M w) 0 T (fun _ ↦ K) :=
    (ODE.isCaratheodoryLipschitzOn_iff _ 0 T _).mpr
      ⟨hT, integrableOn_const (by simp), Filter.Eventually.of_forall fun _ ↦ by positivity,
       fun _ ↦ aestronglyMeasurable_const, integrableOn_const (by simp),
       Filter.Eventually.of_forall fun _ w₁ w₂ ↦ lipschitz_clampedDriftVec N hM w₁ w₂⟩
  let pT : FullIdx N → ℝ := fun q ↦
    if ValidReducedCounts N q.2.2.1.val q.2.2.2.1.val q.2.2.2.2.val then
      -boolSpin q.1 * (2 * (((q.2.2.1.val + q.2.2.2.1.val + if q.1 then 1 else 0 : ℕ) : ℝ) /
        (N + 1 : ℝ)) - 1 + localField ε q.2.1) else 0
  let p : ℝ → FullIdx N → ℝ := hf.backwardSol pT
  have hp_cont : ContinuousOn p (Icc 0 T) := hf.continuousOn_backwardSol pT
  have hp_term : p T = pT := hf.backwardSol_terminal pT
  have hp_int := hf.backwardSol_eq_sub_intervalIntegral pT
  have hcoord_cont (q : FullIdx N) : ContinuousOn (fun t ↦ p t q) (Icc 0 T) :=
    (continuous_apply q).comp_continuousOn hp_cont
  have hg_cont : ContinuousOn (fun s ↦ clampedDriftVec N M (p s)) (Icc 0 T) :=
    hF_lip.continuous.comp_continuousOn hp_cont
  have hcoord_deriv (t : ℝ) (ht : t ∈ Icc 0 T) (q : FullIdx N) :
      HasDerivWithinAt (fun s ↦ p s q) (clampedDriftVec N M (p t) q) (Icc 0 T) t := by
    refine hasDerivWithinAt_of_eq_sub_integral (c := pT q) hT
      ((continuous_apply q).comp_continuousOn hg_cont) (fun r hr ↦ ?_) t ht
    have hproj : (∫ s in r..T, clampedDriftVec N M (p s)) q =
        ∫ s in r..T, clampedDriftVec N M (p s) q :=
      ((ContinuousLinearMap.proj (R := ℝ) q).intervalIntegral_comp_comm
        (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hr.2
          (hg_cont.mono (Icc_subset_Icc_left hr.1)))).symm
    exact (congr_fun (hp_int r hr) q).trans (by rw [Pi.sub_apply]; exact congrArg (pT q - ·) hproj)
  have hpT_abs (q : ReducedIdx N) : |p T q.1| ≤ M := by
    rw [hp_term]; simp only [pT, q.2, ↓reduceIte]; exact abs_terminal_le hε q.2 q.1.1 q.1.2.1
  have hq_self (q : ReducedIdx N) :
      mkFullIdx q.1.1 q.1.2.1 q.2 = q.1 := by rcases q with ⟨⟨_, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl
  have hp_up := finite_max_principle_backward (α := ReducedIdx N) hT
    (fun q ↦ hcoord_cont q.1) (fun s hs q ↦ hcoord_deriv s hs q.1)
    (fun q ↦ (le_abs_self _).trans (hpT_abs q)) fun s _ q hmax ↦ by
      simp only [clampedDriftVec, q.2, ↓reduceIte]
      exact drift_nonneg_at_max q.2 fun b' yS' _ _ _ hv ↦ by
        rw [extendFullIdx_of_valid _ _ _ hv, extendFullIdx_of_valid _ _ _ q.2, hq_self]
        exact clampVal_mono M (hmax ⟨mkFullIdx b' yS' hv, hv⟩)
  have hp_lo := finite_max_principle_backward (α := ReducedIdx N)
    (V := fun s q ↦ -p s q.1) (G := fun s q ↦ -clampedDriftVec N M (p s) q.1) hT
    (fun q ↦ (hcoord_cont q.1).neg) (fun s hs q ↦ (hcoord_deriv s hs q.1).neg)
    (fun q ↦ (neg_le_abs _).trans (hpT_abs q)) fun s _ q hmax ↦ by
      simp only [clampedDriftVec, q.2, ↓reduceIte, neg_nonneg]
      exact drift_nonpos_at_min q.2 fun b' yS' _ _ _ hv ↦ by
        rw [extendFullIdx_of_valid _ _ _ q.2, extendFullIdx_of_valid _ _ _ hv, hq_self]
        exact clampVal_mono M (neg_le_neg_iff.mp (hmax ⟨mkFullIdx b' yS' hv, hv⟩))
  let V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ := fun t ↦ extendFullIdx (p t)
  have hV_abs (t : ℝ) (ht : t ∈ Icc 0 T) (b yS : Bool) (nP nM nE : ℕ) :
      |V t b yS nP nM nE| ≤ M := by
    simp only [V, extendFullIdx]; split_ifs with hv
    · exact abs_le.mpr ⟨neg_le.mp (hp_lo t ht ⟨mkFullIdx b yS hv, hv⟩),
        hp_up t ht ⟨mkFullIdx b yS hv, hv⟩⟩
    · simpa using hM
  refine ⟨V, isReducedHJBSolution_iff.mpr ⟨fun b yS _ _ _ hv ↦ ?_, fun t ht b yS nP nM nE hv ↦ ?_,
    fun b yS nP nM nE hv ↦ ?_⟩⟩
  · simpa only [V, extendFullIdx_of_valid _ _ _ hv] using hcoord_cont (mkFullIdx b yS hv)
  · have hunclamp : (fun (_ : ℝ) b' yS' p' m' e' ↦
        clampVal M (extendFullIdx (p t) b' yS' p' m' e')) = fun _ ↦ V t := by
      ext _ b' yS' p' m' e'; exact clampVal_eq_self (hV_abs t ht b' yS' p' m' e')
    have hdr : clampedDriftVec N M (p t) (mkFullIdx b yS hv) =
        reducedHJBDrift N V t b yS nP nM nE := by
      simp only [clampedDriftVec, mkFullIdx, hv, ↓reduceIte, hunclamp]; rfl
    simpa only [V, extendFullIdx_of_valid _ _ _ hv, ← hdr] using
      hcoord_deriv t ht (mkFullIdx b yS hv)
  · rw [show V T b yS nP nM nE = p T (mkFullIdx b yS hv) from extendFullIdx_of_valid (p T) b yS hv,
      hp_term]; simp only [pT, mkFullIdx, hv, ↓reduceIte]

/-- Global existence of a classical solution to the full $(N + 1)$-player HJB system. -/
theorem exists_isNPlayerHJBSolution_succ (N : ℕ) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    ∃ v : Fin (N + 1) → NPlayerControl (N + 1), IsNPlayerHJBSolution T ε v :=
  let ⟨V, hV⟩ := exists_isReducedHJBSolution N hT hε
  ⟨liftReducedValue (N := N) V, isNPlayerHJBSolution_liftReducedValue hV⟩

private lemma card_fin_erase_last_filter {N : ℕ} (p : Fin (N + 1) → Bool) :
    ((Finset.univ.erase (Fin.last N)).filter (fun j ↦ p j)).card =
      (Finset.univ.filter (fun k : Fin N ↦ p k.castSucc)).card := by
  refine Finset.card_bij (fun j hj ↦ ⟨j.val, ?_⟩) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun k hk ↦ ?_)
  · have hne : j ≠ Fin.last N := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hne (Fin.ext h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    convert hj.2 using 2; exact Fin.ext rfl
  · exact Fin.ext (Fin.mk.inj h)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h ↦ absurd (congrArg Fin.val h) k.isLt.ne, Finset.mem_univ _⟩, hk⟩, Fin.ext rfl⟩

private lemma card_fin_filter_Ico {N a b : ℕ} (hab : a + b ≤ N) :
    (Finset.univ.filter (fun k : Fin N ↦ decide (a ≤ k.val ∧ k.val < a + b))).card = b := by
  refine (Finset.card_bij (t := Finset.Ico a (a + b)) (fun k _ ↦ k.val)
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)).trans (by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk
    exact Finset.mem_Ico.mpr hk
  · rw [Finset.mem_Ico] at hm
    refine ⟨⟨m, lt_of_lt_of_le hm.2 hab⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact hm

/-- Canonical realization of any admissible opponent count triple `(nPlus, nMinus, nEps)`
satisfying `ValidReducedCounts N nPlus nMinus nEps` by an $(N + 1)$-player configuration `(x, y)`
from the viewpoint of player `i = Fin.last N` with prescribed `x i = b` and `y i = ySign`. -/
theorem exists_oppCount_eq_of_validReducedCounts {N nPlus nMinus nEps : ℕ}
    (hq : ValidReducedCounts N nPlus nMinus nEps) (b ySign : Bool) :
    ∃ (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool),
      x i = b ∧ y i = ySign ∧
        oppCountPlus i x y = nPlus ∧
        oppCountMinus i x y = nMinus ∧
        oppCountEps i y = nEps := by
  rcases validReducedCounts_iff.mp hq with ⟨hnE, hnP, hnM⟩
  let i : Fin (N + 1) := Fin.last N
  let y : Fin (N + 1) → Bool := fun j ↦ if j = i then ySign else decide (j.val < nEps)
  let x : Fin (N + 1) → Bool := fun j ↦
    if j = i then b
    else if j.val < nEps then decide (j.val < nPlus) else decide (j.val - nEps < nMinus)
  have hne (k : Fin N) : k.castSucc ≠ i := fun h ↦ absurd (congrArg Fin.val h) k.isLt.ne
  refine ⟨i, x, y, by simp [x], by simp [y], ?_, ?_, ?_⟩
  · rw [oppCountPlus_apply, card_fin_erase_last_filter]
    have hcongr : Finset.univ.filter (fun k : Fin N ↦ x k.castSucc && y k.castSucc) =
        Finset.univ.filter (fun k : Fin N ↦ decide (0 ≤ k.val ∧ k.val < 0 + nPlus)) := by
      refine Finset.filter_congr fun k _ ↦ ?_
      simp only [x, y, hne k, ↓reduceIte, Fin.val_castSucc, Nat.zero_le, Nat.zero_add, true_and]
      by_cases hk : k.val < nEps
      · simp [hk]
      · have hnp : ¬ (k.val < nPlus) := by omega
        simp [hk, hnp]
    rw [hcongr]; exact card_fin_filter_Ico (by omega)
  · rw [oppCountMinus_apply, card_fin_erase_last_filter]
    have hcongr : Finset.univ.filter (fun k : Fin N ↦ x k.castSucc && !y k.castSucc) =
        Finset.univ.filter (fun k : Fin N ↦ decide (nEps ≤ k.val ∧ k.val < nEps + nMinus)) := by
      refine Finset.filter_congr fun k _ ↦ ?_
      simp only [x, y, hne k, ↓reduceIte, Fin.val_castSucc]
      by_cases hk : k.val < nEps
      · have hle : ¬ (nEps ≤ k.val) := by omega
        simp [hk, hle]
      · have hle : nEps ≤ k.val := Nat.le_of_not_lt hk
        have hiff : k.val - nEps < nMinus ↔ k.val < nEps + nMinus := by omega
        simp [hk, hle, hiff]
    rw [hcongr]; exact card_fin_filter_Ico (by omega)
  · rw [oppCountEps_apply, card_fin_erase_last_filter]
    have hcongr : Finset.univ.filter (fun k : Fin N ↦ y k.castSucc) =
        Finset.univ.filter (fun k : Fin N ↦ decide (0 ≤ k.val ∧ k.val < 0 + nEps)) := by
      refine Finset.filter_congr fun k _ ↦ ?_
      simp [y, hne k]
    rw [hcongr]; exact card_fin_filter_Ico (by omega)

/-- Pointwise uniqueness on $[0, T]$ across all admissible counts `ValidReducedCounts` for
classical solutions of the reduced symmetric $(N + 1)$-player HJB system. -/
theorem isReducedHJBSolution_unique {N : ℕ} {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {V₁ V₂ : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ}
    (hV₁ : IsReducedHJBSolution N T ε V₁) (hV₂ : IsReducedHJBSolution N T ε V₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) {b ySign : Bool} {nPlus nMinus nEps : ℕ}
    (hq : ValidReducedCounts N nPlus nMinus nEps) :
    V₁ t b ySign nPlus nMinus nEps = V₂ t b ySign nPlus nMinus nEps := by
  obtain ⟨i, x, y, hxi, hyi, hp, hm, he⟩ := exists_oppCount_eq_of_validReducedCounts hq b ySign
  have huniq := (existsUnique_isNPlayerHJBSolution (N := N + 1) (Nat.succ_pos N) hT hε).2
    (liftReducedValue V₁) (liftReducedValue V₂)
    (isNPlayerHJBSolution_liftReducedValue hV₁) (isNPlayerHJBSolution_liftReducedValue hV₂)
    t ht i x y
  simpa only [liftReducedValue_apply, hxi, hyi, hp, hm, he] using huniq

/-- Global existence and uniqueness on admissible counts `ValidReducedCounts` for the reduced
symmetric $(N + 1)$-player HJB ODE system (``). -/
theorem existsUnique_isReducedHJBSolution (N : ℕ) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    (∃ V, IsReducedHJBSolution N T ε V) ∧
      ∀ V₁ V₂, IsReducedHJBSolution N T ε V₁ → IsReducedHJBSolution N T ε V₂ →
        ∀ t ∈ Icc 0 T, ∀ b ySign nPlus nMinus nEps,
          ValidReducedCounts N nPlus nMinus nEps →
            V₁ t b ySign nPlus nMinus nEps = V₂ t b ySign nPlus nMinus nEps :=
  ⟨exists_isReducedHJBSolution N hT hε, fun _ _ hV₁ hV₂ _ ht _ _ _ _ _ hq ↦
    isReducedHJBSolution_unique hT hε hV₁ hV₂ ht hq⟩

/-! ### Total sufficient statistics and birth-death generator reduction -/

/-- Total population count of players with spin $+1$ and positive local field. -/
def totPlus {M : ℕ} (x y : Fin M → Bool) : ℕ := (Finset.univ.filter (fun i ↦ x i && y i)).card
/-- Definitional equality for `totPlus`. -/
theorem totPlus_def {M : ℕ} (x y : Fin M → Bool) :
    totPlus x y = (Finset.univ.filter (fun i ↦ x i && y i)).card := by rfl
/-- Simp unfolding of `totPlus`. -/
@[simp] theorem totPlus_apply {M : ℕ} (x y : Fin M → Bool) :
    totPlus x y = (Finset.univ.filter (fun i ↦ x i && y i)).card := by rfl

/-- Total population count of players with spin $+1$ and negative local field. -/
def totMinus {M : ℕ} (x y : Fin M → Bool) : ℕ := (Finset.univ.filter (fun i ↦ x i && !y i)).card
/-- Definitional equality for `totMinus`. -/
theorem totMinus_def {M : ℕ} (x y : Fin M → Bool) :
    totMinus x y = (Finset.univ.filter (fun i ↦ x i && !y i)).card := by rfl
/-- Simp unfolding of `totMinus`. -/
@[simp] theorem totMinus_apply {M : ℕ} (x y : Fin M → Bool) :
    totMinus x y = (Finset.univ.filter (fun i ↦ x i && !y i)).card := by rfl

/-- Total static population count of players with positive local field. -/
def totEps {M : ℕ} (y : Fin M → Bool) : ℕ := (Finset.univ.filter (fun i ↦ y i)).card
/-- Definitional equality for `totEps`. -/
theorem totEps_def {M : ℕ} (y : Fin M → Bool) :
    totEps y = (Finset.univ.filter (fun i ↦ y i)).card := by rfl
/-- Simp unfolding of `totEps`. -/
@[simp] theorem totEps_apply {M : ℕ} (y : Fin M → Bool) :
    totEps y = (Finset.univ.filter (fun i ↦ y i)).card := by rfl

/-- Empirical magnetization $m_M({\bf x}) = 2 \frac{n^+ + n^-}{M} - 1$ for $M \ne 0$. -/
theorem empMean_eq_of_totCounts {M : ℕ} (hM : M ≠ 0) (x y : Fin M → Bool) :
    empMean x = 2 * (((totPlus x y + totMinus x y : ℕ) : ℝ) / (M : ℝ)) - 1 := by
  rw [empMean_apply, sum_boolSpin_eq_card, ← card_filter_and_add_not Finset.univ x y,
    ← totPlus_apply, ← totMinus_apply]
  push_cast; field_simp [show (M : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hM]

/-- Symmetric $(N + 1)$-player control profile induced by an aggregate feedback law $\alpha$. -/
def symmNPlayerControl {N : ℕ} (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    Fin (N + 1) → NPlayerControl (N + 1) :=
  fun i t x y ↦ α t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y)
/-- Definitional equality for `symmNPlayerControl`. -/
theorem symmNPlayerControl_def {N : ℕ} (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    symmNPlayerControl (N := N) α =
      fun i t x y ↦ α t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) :=
  by rfl
/-- Simp unfolding of `symmNPlayerControl`. -/
@[simp] theorem symmNPlayerControl_apply {N : ℕ} (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ)
    (i : Fin (N + 1)) (t : ℝ) (x y : Fin (N + 1) → Bool) :
    symmNPlayerControl α i t x y =
      α t (x i) (y i) (oppCountPlus i x y) (oppCountMinus i x y) (oppCountEps i y) := by rfl

/-- Four-transition birth-death Markov generator for `(totPlus, totMinus)` in a population of size
$M$ with $n^\epsilon$ positive-field players under symmetric feedback $\alpha$. -/
def suffStatGenerator (M : ℕ) (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (nEps : ℕ) (g : ℕ → ℕ → ℝ) (nPlus nMinus : ℕ) : ℝ :=
  ((nEps - nPlus : ℕ) : ℝ) * α t false true nPlus nMinus (nEps - 1) *
      (g (nPlus + 1) nMinus - g nPlus nMinus) +
    (nPlus : ℝ) * α t true true (nPlus - 1) nMinus (nEps - 1) *
      (g (nPlus - 1) nMinus - g nPlus nMinus) +
    ((M - nEps - nMinus : ℕ) : ℝ) * α t false false nPlus nMinus nEps *
      (g nPlus (nMinus + 1) - g nPlus nMinus) +
    (nMinus : ℝ) * α t true false nPlus (nMinus - 1) nEps *
      (g nPlus (nMinus - 1) - g nPlus nMinus)
/-- Definitional equality for `suffStatGenerator`. -/
theorem suffStatGenerator_def (M : ℕ) (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) :
    suffStatGenerator M α = fun t nE g nP nM ↦
      ((nE - nP : ℕ) : ℝ) * α t false true nP nM (nE - 1) * (g (nP + 1) nM - g nP nM) +
        (nP : ℝ) * α t true true (nP - 1) nM (nE - 1) * (g (nP - 1) nM - g nP nM) +
        ((M - nE - nM : ℕ) : ℝ) * α t false false nP nM nE * (g nP (nM + 1) - g nP nM) +
        (nM : ℝ) * α t true false nP (nM - 1) nE * (g nP (nM - 1) - g nP nM) := by rfl
/-- Simp unfolding of `suffStatGenerator`. -/
@[simp] theorem suffStatGenerator_apply (M : ℕ) (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (nEps : ℕ) (g : ℕ → ℕ → ℝ) (nPlus nMinus : ℕ) :
    suffStatGenerator M α t nEps g nPlus nMinus =
      ((nEps - nPlus : ℕ) : ℝ) * α t false true nPlus nMinus (nEps - 1) *
          (g (nPlus + 1) nMinus - g nPlus nMinus) +
        (nPlus : ℝ) * α t true true (nPlus - 1) nMinus (nEps - 1) *
          (g (nPlus - 1) nMinus - g nPlus nMinus) +
        ((M - nEps - nMinus : ℕ) : ℝ) * α t false false nPlus nMinus nEps *
          (g nPlus (nMinus + 1) - g nPlus nMinus) +
        (nMinus : ℝ) * α t true false nPlus (nMinus - 1) nEps *
          (g nPlus (nMinus - 1) - g nPlus nMinus) := by rfl

/-- Exact lumpability of `nPlayerGenerator` under `symmNPlayerControl α` onto
`suffStatGenerator (N + 1)` for `(totPlus, totMinus)`. -/
theorem nPlayerGenerator_symmNPlayerControl_totCounts {N : ℕ}
    (α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (x y : Fin (N + 1) → Bool) (g : ℕ → ℕ → ℝ) :
    nPlayerGenerator (symmNPlayerControl α) t y (fun x' ↦ g (totPlus x' y) (totMinus x' y)) x =
      suffStatGenerator (N + 1) α t (totEps y) g (totPlus x y) (totMinus x y) := by
  have hoppP (i : Fin (N + 1)) : totPlus x y = oppCountPlus i x y + (if x i && y i then 1 else 0) :=
    card_univ_filter_eq_erase i (fun k ↦ x k && y k)
  have hoppM (i : Fin (N + 1)) :
      totMinus x y = oppCountMinus i x y + (if x i && !y i then 1 else 0) :=
    card_univ_filter_eq_erase i (fun k ↦ x k && !y k)
  have hoppE (i : Fin (N + 1)) : totEps y = oppCountEps i y + (if y i then 1 else 0) :=
    card_univ_filter_eq_erase i y
  have hflP (i : Fin (N + 1)) : totPlus (flipState x i) y + (if x i && y i then 1 else 0) =
      totPlus x y + (if !x i && y i then 1 else 0) :=
    card_filter_flipState_eq Finset.univ (Finset.mem_univ i) x y (· && ·)
  have hflM (i : Fin (N + 1)) : totMinus (flipState x i) y + (if x i && !y i then 1 else 0) =
      totMinus x y + (if !x i && !y i then 1 else 0) :=
    card_filter_flipState_eq Finset.univ (Finset.mem_univ i) x y (fun a b ↦ a && !b)
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (N + 1)))) (fun i ↦ y i = true)
  have hneg : (Finset.univ.filter (fun i : Fin (N + 1) ↦ ¬ y i = true)).card =
      (Finset.univ.filter (fun i : Fin (N + 1) ↦ !y i)).card :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦ by simp)
  rw [Finset.card_univ, Fintype.card_fin, ← totEps_apply, hneg] at hpart
  have hcardA : totEps y - totPlus x y = (Finset.univ.filter (fun i ↦ !x i && y i)).card :=
    (card_filter_not_and Finset.univ x y).symm
  have hcardC : (N + 1) - totEps y - totMinus x y =
      (Finset.univ.filter (fun i ↦ !x i && !y i)).card := by
    rw [card_filter_not_and, ← totMinus_apply]; omega
  rw [nPlayerGenerator_apply, suffStatGenerator_apply, hcardA, hcardC]
  simp only [mul_assoc]
  refine sum_four_bool_const Finset.univ x y _ _ _ _ _ ?_ ?_ ?_ ?_
  · intro i _ hxi hyi; have hp := hoppP i; have hm := hoppM i; have he := hoppE i
    have fp := hflP i; have fm := hflM i
    simp only [hxi, hyi, Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] at hp hm he fp fm
    rw [symmNPlayerControl_apply, flipDiff_apply, hxi, hyi,
      show oppCountPlus i x y = totPlus x y by omega,
      show oppCountMinus i x y = totMinus x y by omega,
      show oppCountEps i y = totEps y - 1 by omega,
      show totPlus (flipState x i) y = totPlus x y + 1 by omega,
      show totMinus (flipState x i) y = totMinus x y by omega]
  · intro i _ hxi hyi; have hp := hoppP i; have hm := hoppM i; have he := hoppE i
    have fp := hflP i; have fm := hflM i
    simp only [hxi, hyi, Bool.false_and, Bool.true_and, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hp hm he fp fm
    rw [symmNPlayerControl_apply, flipDiff_apply, hxi, hyi,
      show oppCountPlus i x y = totPlus x y - 1 by omega,
      show oppCountMinus i x y = totMinus x y by omega,
      show oppCountEps i y = totEps y - 1 by omega,
      show totPlus (flipState x i) y = totPlus x y - 1 by omega,
      show totMinus (flipState x i) y = totMinus x y by omega]
  · intro i _ hxi hyi; have hp := hoppP i; have hm := hoppM i; have he := hoppE i
    have fp := hflP i; have fm := hflM i
    simp only [hxi, hyi, Bool.false_and, Bool.true_and, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] at hp hm he fp fm
    rw [symmNPlayerControl_apply, flipDiff_apply, hxi, hyi,
      show oppCountPlus i x y = totPlus x y by omega,
      show oppCountMinus i x y = totMinus x y by omega,
      show oppCountEps i y = totEps y by omega,
      show totPlus (flipState x i) y = totPlus x y by omega,
      show totMinus (flipState x i) y = totMinus x y + 1 by omega]
  · intro i _ hxi hyi; have hp := hoppP i; have hm := hoppM i; have he := hoppE i
    have fp := hflP i; have fm := hflM i
    simp only [hxi, hyi, Bool.and_false, Bool.false_and, Bool.true_and, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hp hm he fp fm
    rw [symmNPlayerControl_apply, flipDiff_apply, hxi, hyi,
      show oppCountPlus i x y = totPlus x y by omega,
      show oppCountMinus i x y = totMinus x y - 1 by omega,
      show oppCountEps i y = totEps y by omega,
      show totPlus (flipState x i) y = totPlus x y by omega,
      show totMinus (flipState x i) y = totMinus x y - 1 by omega]

/-- Lumpability of `nPlayerGenerator` under the feedback control induced by `liftReducedValue V`. -/
theorem nPlayerGenerator_feedback_liftReducedValue_totCounts {N : ℕ}
    (V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ) (t : ℝ)
    (x y : Fin (N + 1) → Bool) (g : ℕ → ℕ → ℝ) :
    nPlayerGenerator (nPlayerFeedbackOfValue (liftReducedValue V)) t y
        (fun x' ↦ g (totPlus x' y) (totMinus x' y)) x =
      suffStatGenerator (N + 1) (reducedOptFeedback V) t (totEps y) g (totPlus x y)
        (totMinus x y) := by
  have heq : nPlayerFeedbackOfValue (N := N + 1) (liftReducedValue (N := N) V) =
      symmNPlayerControl (N := N) (reducedOptFeedback V) := by
    ext i s x' y'; exact nPlayerFeedbackOfValue_liftReducedValue V i s x' y'
  rw [heq]; exact nPlayerGenerator_symmNPlayerControl_totCounts (reducedOptFeedback V) t x y g

/-! ### Symmetric $(N + 1)$-player Nash equilibrium verification and uniqueness -/

/-- Verification theorem: if `V` solves the reduced symmetric HJB system `IsReducedHJBSolution`,
then `symmNPlayerControl (reducedOptFeedback V)` is a pure Markov feedback Nash equilibrium for
the $(N + 1)$-player game for every $m_0 \in [-1, 1]$. -/
theorem isNPlayerNash_symmNPlayerControl_reducedOptFeedback {N : ℕ} {T ε m₀ : ℝ}
    (hT : 0 ≤ T) (hm₀ : m₀ ∈ Icc (-1 : ℝ) 1)
    {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} (hV : IsReducedHJBSolution N T ε V) :
    IsNPlayerNash (N := N + 1) T ε m₀ (symmNPlayerControl (reducedOptFeedback V)) := by
  have heq : nPlayerFeedbackOfValue (N := N + 1) (liftReducedValue (N := N) V) =
      symmNPlayerControl (N := N) (reducedOptFeedback V) := by
    ext i t x y; exact nPlayerFeedbackOfValue_liftReducedValue V i t x y
  rw [← heq]
  exact isNPlayerNash_nPlayerFeedbackOfValue hT hm₀ (isNPlayerHJBSolution_liftReducedValue hV)

/-- Almost-everywhere uniqueness of the symmetric $(N + 1)$-player Nash equilibrium: for
$T \ge 0$, $\epsilon \ge 0$, and $m_0 \in (-1, 1)$, every $(N + 1)$-player Nash equilibrium `u`
agrees a.e. on $[0, T]$ with `symmNPlayerControl (reducedOptFeedback V)`. -/
theorem symmNPlayerControl_reducedOptFeedback_unique_nash {N : ℕ} {T ε m₀ : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1)
    {V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ} (hV : IsReducedHJBSolution N T ε V)
    {u : Fin (N + 1) → NPlayerControl (N + 1)}
    (hu : IsNPlayerNash (N := N + 1) T ε m₀ u)
    (i : Fin (N + 1)) (x y : Fin (N + 1) → Bool) :
    (fun t ↦ u i t x y) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t ↦ symmNPlayerControl (reducedOptFeedback V) i t x y) := by
  have hae := isNPlayerNash_eq_ae_nPlayerFeedbackOfValue (N := N + 1) (Nat.succ_pos N)
    hT hε hm₀ (isNPlayerHJBSolution_liftReducedValue hV) hu i x y
  have heq : (fun t ↦ nPlayerFeedbackOfValue (liftReducedValue (N := N) V) i t x y) =
      (fun t ↦ symmNPlayerControl (reducedOptFeedback V) i t x y) := by
    ext t; exact nPlayerFeedbackOfValue_liftReducedValue V i t x y
  rwa [← heq]

/-- Existence and almost-everywhere uniqueness on $[0, T]$ of the symmetric $(N + 1)$-player
pure Markov feedback Nash equilibrium `symmNPlayerControl (reducedOptFeedback V)`. -/
theorem existsUnique_ae_symmNPlayerNash (N : ℕ) {T ε m₀ : ℝ}
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hm₀ : m₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ,
      IsReducedHJBSolution N T ε V ∧
      IsNPlayerNash (N := N + 1) T ε m₀ (symmNPlayerControl (reducedOptFeedback V)) ∧
      ∀ u, IsNPlayerNash (N := N + 1) T ε m₀ u → ∀ i x y,
        (fun t ↦ u i t x y) =ᵐ[volume.restrict (Icc 0 T)]
          (fun t ↦ symmNPlayerControl (reducedOptFeedback V) i t x y) := by
  obtain ⟨V, hV⟩ := exists_isReducedHJBSolution N hT hε
  exact ⟨V, hV,
    isNPlayerNash_symmNPlayerControl_reducedOptFeedback hT (Ioo_subset_Icc_self hm₀) hV,
    fun _ hu i x y ↦ symmNPlayerControl_reducedOptFeedback_unique_nash hT hε hm₀ hV hu i x y⟩

end Papers.arxiv_2107_06667
