module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Ovenhouse, "$q$-Rationals and
   Finite Schubert Varieties", arXiv:2111.07912, https://arxiv.org/abs/2111.07912, DOI:
   https://doi.org/10.5802/crmath.446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-!
# Weight Generating Functions for $q$-Factorials and $q$-Binomial Coefficients

This module formalizes Section 1.2 of Nicholas Ovenhouse, *"$q$-Rationals and Finite Schubert
Varieties"* (`arXiv:2111.07912`, `qrats.tex`), establishing the
combinatorial weight-generating interpretations of $q$-factorials $[n]_q!$ and Gaussian
$q$-binomial coefficients $\binom{n}{k}_q$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.Step`, `Papers.arxiv_2111_07912.Step.dual`,
  `Papers.arxiv_2111_07912.Step.dx`, `Papers.arxiv_2111_07912.Step.dy`.
- `Papers.arxiv_2111_07912.permInv`, `Papers.arxiv_2111_07912.qFactorial_eq_sum_permInv`,
  `Papers.arxiv_2111_07912.polyQFactorial_eq_sum_permInv`.
- `Papers.arxiv_2111_07912.GridPath`, `Papers.arxiv_2111_07912.powersetCardEquivGridPath`,
  `Papers.arxiv_2111_07912.GridPath.pos`, `Papers.arxiv_2111_07912.GridPath.area`,
  `Papers.arxiv_2111_07912.GridPath.boxesAbove`,
  `Papers.arxiv_2111_07912.sum_gridPath_area_eq_qBinom`,
  `Papers.arxiv_2111_07912.polyQBinom_eq_sum_gridPath_area`.
- `Papers.arxiv_2111_07912.boxDiagramOrderIsoIic`,
  `Papers.arxiv_2111_07912.boxDiagramEquivGridPath`,
  `Papers.arxiv_2111_07912.steps_boxDiagramEquivGridPath_rev_iff`,
  `Papers.arxiv_2111_07912.area_boxDiagramEquivGridPath`,
  `Papers.arxiv_2111_07912.sum_boxDiagram_card_eq_qBinom`,
  `Papers.arxiv_2111_07912.sum_boxDiagram_card_eq_qBinom_add`,
  `Papers.arxiv_2111_07912.polyQBinom_eq_sum_boxDiagram_card`,
  `Papers.arxiv_2111_07912.coeff_polyQBinom_eq_card_boxDiagram_rank`,
  `Papers.arxiv_2111_07912.polyQBinom_four_two`,
  `Papers.arxiv_2111_07912.card_boxDiagram_two_two`.

## Source correspondence

- `qrats.tex` (`\label{sec:wt_fns}`, lines 53–65, 174–297, and
  894–900):
  - Classical $q$-integers, $q$-factorials, and $q$-binomials (lines 53–65): reused via
    `QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom`, `QAnalogue.polyQInt`,
    `QAnalogue.polyQFactorial`, and `QAnalogue.polyQBinom`.
  - Unlabelled theorem in Subsection 1.2 (`[n]_q! = \sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)}`,
    lines 183–192): `permInv`, `qFactorial_eq_sum_permInv`, `polyQFactorial_eq_sum_permInv`.
  - `\label{thm:q_binom_gen_fn}` (Theorem 1.2.2, lines 196–210): `GridPath`,
    `powersetCardEquivGridPath`, `GridPath.pos`, `GridPath.area`, `GridPath.boxesAbove`,
    `sum_gridPath_area_eq_qBinom`, `polyQBinom_eq_sum_gridPath_area`.
  - `\label{cor:q_binom_gen_fn}` (Corollary 1.2.1, lines 223–225, and reversed-path pivot set
    $I_\lambda$ in lines 894–900): `boxDiagramOrderIsoIic`, `boxDiagramEquivGridPath`,
    `steps_boxDiagramEquivGridPath_rev_iff`, `area_boxDiagramEquivGridPath`,
    `sum_boxDiagram_card_eq_qBinom`, `sum_boxDiagram_card_eq_qBinom_add`,
    `polyQBinom_eq_sum_boxDiagram_card`, `coeff_polyQBinom_eq_card_boxDiagram_rank`.
  - `\label{fig:young_poset}` (Example 1.2.1, Figure 1, lines 238–297): `card_boxDiagram_two_two`,
    `polyQBinom_four_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_07912

open scoped Polynomial

/-! ### Unit lattice steps -/

/-- Unit step directions on the planar integer lattice: right (`Step.R`) or up (`Step.U`). -/
inductive Step : Type
  /-- A horizontal unit step $(1, 0)$ to the right. -/
  | R
  /-- A vertical unit step $(0, 1)$ upwards. -/
  | U
  deriving DecidableEq, Repr

/-- Finite enumeration `{Step.R, Step.U}` of unit lattice step directions. -/
instance instFintypeStep : Fintype Step where
  elems := {Step.R, Step.U}
  complete s := by cases s <;> simp

/-- There are exactly two unit step directions (`Step.R` and `Step.U`). -/
@[simp] theorem card_step : Fintype.card Step = 2 := by rfl

/-- Involutive duality on `Step` exchanging horizontal (`Step.R`) and vertical (`Step.U`) steps. -/
def Step.dual : Step → Step
  | .R => .U
  | .U => .R

/-- Structural unfolding of `Step.dual`. -/
theorem Step.dual_def (s : Step) : s.dual = match s with | .R => .U | .U => .R := by rfl

@[simp] theorem Step.dual_R : Step.R.dual = Step.U := by rfl
@[simp] theorem Step.dual_U : Step.U.dual = Step.R := by rfl

/-- Step duality is an involution. -/
@[simp] theorem Step.dual_dual (s : Step) : s.dual.dual = s := by cases s <;> rfl

/-- Horizontal displacement of a unit step (`1` for `Step.R`, `0` for `Step.U`). -/
def Step.dx : Step → ℕ
  | .R => 1
  | .U => 0

/-- Structural unfolding of `Step.dx`. -/
theorem Step.dx_def (s : Step) : s.dx = match s with | .R => 1 | .U => 0 := by rfl

@[simp] theorem Step.dx_R : Step.R.dx = 1 := by rfl
@[simp] theorem Step.dx_U : Step.U.dx = 0 := by rfl

/-- Vertical displacement of a unit step (`0` for `Step.R`, `1` for `Step.U`). -/
def Step.dy : Step → ℕ
  | .R => 0
  | .U => 1

/-- Structural unfolding of `Step.dy`. -/
theorem Step.dy_def (s : Step) : s.dy = match s with | .R => 0 | .U => 1 := by rfl

@[simp] theorem Step.dy_R : Step.R.dy = 0 := by rfl
@[simp] theorem Step.dy_U : Step.U.dy = 1 := by rfl

/-- Every unit step advances total Manhattan coordinate by `1`. -/
@[simp] theorem Step.dx_add_dy (s : Step) : s.dx + s.dy = 1 := by cases s <;> rfl

@[simp] theorem Step.dx_dual (s : Step) : s.dual.dx = s.dy := by cases s <;> rfl
@[simp] theorem Step.dy_dual (s : Step) : s.dual.dy = s.dx := by cases s <;> rfl

/-! ### Permutation inversions and $q$-factorial generating function -/

/-- The inversion number $\mathrm{inv}(\sigma)$ of a permutation $\sigma \in S_n$, defined as the
cardinality of `Finset.univ.inversions σ`. -/
def permInv {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ := (Finset.univ.inversions σ).card

/-- Unfolds `permInv` as the cardinality of `Finset.univ.inversions σ`. -/
theorem permInv_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInv σ = (Finset.univ.inversions σ).card := by rfl

/-- Characterization of inversions of a permutation $\sigma$ on `Fin n`: pairs $(i, j)$ with
$i < j$ and $\sigma(j) < \sigma(i)$. -/
theorem mem_inversions_perm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ Finset.univ.inversions σ ↔ p.1 < p.2 ∧ σ p.2 < σ p.1 := by simp

/-- The identity permutation has zero inversions. -/
@[simp] theorem permInv_one (n : ℕ) : permInv (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [permInv_def, Equiv.Perm.coe_one]

private noncomputable def consPerm {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases p (p.succAbove ∘ τ)) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j k h ↦ ?_, rfl⟩
    induction j using Fin.cases <;> induction k using Fin.cases
    · rfl
    · simp only [Fin.cases_zero, Fin.cases_succ, Function.comp_apply] at h
      exact absurd h.symm (Fin.succAbove_ne p _)
    · simp only [Fin.cases_succ, Fin.cases_zero, Function.comp_apply] at h
      exact absurd h (Fin.succAbove_ne p _)
    · simp only [Fin.cases_succ, Function.comp_apply] at h
      rw [τ.injective ((Fin.strictMono_succAbove p).injective h)]

private lemma consPerm_zero {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    consPerm p τ 0 = p := rfl

private lemma consPerm_succ {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    consPerm p τ i.succ = p.succAbove (τ i) := rfl

private lemma consPerm_uncurry_bijective (n : ℕ) :
    Function.Bijective (Function.uncurry (consPerm (n := n))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨p, τ⟩ ⟨p', τ'⟩ h ↦ ?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  have hp : p = p' := by simpa [consPerm_zero] using DFunLike.congr_fun h 0
  subst hp
  refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
  have hj : p.succAbove (τ j) = p.succAbove (τ' j) := by
    simpa [consPerm_succ] using DFunLike.congr_fun h j.succ
  exact (Fin.strictMono_succAbove p).injective hj

private lemma permInv_consPerm {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    permInv (consPerm p τ) = permInv τ + p.val := by
  rw [permInv_def, Finset.card_univ_inversions_eq_comp_succAbove (consPerm p τ) 0]
  have hcomp : Finset.univ.inversions (⇑(consPerm p τ) ∘ (0 : Fin (n + 1)).succAbove) =
      Finset.univ.inversions τ := by
    ext ⟨a, b⟩; simp [Fin.succAbove_zero, consPerm_succ, (Fin.strictMono_succAbove p).lt_iff_lt]
  have hright : (Finset.univ.filter fun i : Fin (n + 1) ↦
      i < 0 ∧ consPerm p τ 0 < consPerm p τ i) = ∅ := by ext i; simp
  have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦
      0 < j ∧ consPerm p τ j < consPerm p τ 0) =
      (Finset.Iio p).map (consPerm p τ).symm.toEmbedding := by
    ext j
    rw [Finset.mem_filter_univ, consPerm_zero, Finset.mem_map_equiv]
    simp only [Equiv.symm_symm, Finset.mem_Iio]
    refine ⟨fun h ↦ h.2, fun hj ↦ ⟨?_, hj⟩⟩
    by_contra hj0
    have hj' : j = 0 := le_antisymm (not_lt.mp hj0) (Fin.zero_le j)
    exact hj.ne (hj' ▸ consPerm_zero p τ)
  rw [hcomp, hfilt, Finset.card_map, Fin.card_Iio, hright, Finset.card_empty, add_zero,
    ← permInv_def]

/-- Weight generating function for $q$-factorials: in any commutative semiring `R`,
$[n]_q! = \sum_{\sigma \in S_n} q^{\mathrm{inv}(\sigma)}$. -/
theorem qFactorial_eq_sum_permInv {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    QAnalogue.qFactorial q n = ∑ σ : Equiv.Perm (Fin n), q ^ permInv σ := by
  induction n with
  | zero =>
    rw [QAnalogue.qFactorial_zero, Fintype.sum_unique]
    rw [Subsingleton.elim (default : Equiv.Perm (Fin 0)) 1, permInv_one, pow_zero]
  | succ n ih =>
    let e := Equiv.ofBijective _ (consPerm_uncurry_bijective n)
    have hsum : ∑ σ : Equiv.Perm (Fin (n + 1)), q ^ permInv σ =
        ∑ x : Fin (n + 1) × Equiv.Perm (Fin n), q ^ (permInv x.2 + x.1.val) :=
      (Fintype.sum_equiv e (fun x ↦ q ^ (permInv x.2 + x.1.val)) (fun σ ↦ q ^ permInv σ)
        fun ⟨p, τ⟩ ↦ by change _ = q ^ permInv (consPerm p τ); rw [permInv_consPerm]).symm
    rw [QAnalogue.qFactorial_succ, ih, hsum, Fintype.sum_prod_type]
    simp_rw [pow_add, ← Finset.sum_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i) (n + 1), ← QAnalogue.qInt_def]

/-- Polynomial specialization $[n]_X! = \sum_{\sigma \in S_n} X^{\mathrm{inv}(\sigma)}$ in
$\mathbb{Z}[X]$. -/
theorem polyQFactorial_eq_sum_permInv (n : ℕ) :
    QAnalogue.polyQFactorial ℤ n = ∑ σ : Equiv.Perm (Fin n), (Polynomial.X : ℤ[X]) ^ permInv σ := by
  rw [QAnalogue.polyQFactorial_def, qFactorial_eq_sum_permInv]

/-! ### Rectangular lattice paths $P_{n, k}$ and Gaussian $q$-binomial generating function -/

/-- A rectangular lattice path in $P_{n, k}$: a sequence of `n` unit steps (`Step.R` or `Step.U`)
with `k` upward steps (`Step.U`), travelling from $(0, 0)$ to $(n - k, k)$ when $k \le n$. -/
@[ext]
structure GridPath (n k : ℕ) where
  /-- The sequence of `n` unit steps (`Step.R` or `Step.U`). -/
  steps : Fin n → Step
  /-- Exactly `k` of the `n` steps are upward (`Step.U`). -/
  card_up : (Finset.univ.filter fun i : Fin n ↦ steps i = Step.U).card = k

/-- Decidable equality on `GridPath n k` via extensionality of step sequences. -/
instance instDecidableEqGridPath (n k : ℕ) : DecidableEq (GridPath n k) :=
  fun p q ↦ decidable_of_iff (p.steps = q.steps) GridPath.ext_iff.symm

/-- The `k`-element finset of step indices at which `p : GridPath n k` takes an upward step. -/
def GridPath.upFinset {n k : ℕ} (p : GridPath n k) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ p.steps i = Step.U

/-- Unfolds `GridPath.upFinset`. -/
theorem GridPath.upFinset_def {n k : ℕ} (p : GridPath n k) :
    p.upFinset = Finset.univ.filter fun i : Fin n ↦ p.steps i = Step.U := by rfl

@[simp] theorem GridPath.mem_upFinset_iff {n k : ℕ} {p : GridPath n k} {i : Fin n} :
    i ∈ p.upFinset ↔ p.steps i = Step.U := by simp [GridPath.upFinset_def]

@[simp] theorem GridPath.card_upFinset {n k : ℕ} (p : GridPath n k) : p.upFinset.card = k :=
  p.card_up

/-- Any lattice path `p : GridPath n k` satisfies `k ≤ n`. -/
theorem GridPath.le_length {n k : ℕ} (p : GridPath n k) : k ≤ n := by
  rw [← p.card_upFinset]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Canonical bijection $\binom{[n]}{k} \to P_{n, k}$ sending a `k`-element subset of `Fin n` to
the lattice path whose upward steps occur at that subset. -/
def powersetCardEquivGridPath (n k : ℕ) : Set.powersetCard (Fin n) k ≃ GridPath n k where
  toFun S :=
    { steps := fun i ↦ if i ∈ S.1 then Step.U else Step.R
      card_up := by
        have h : (Finset.univ.filter fun i : Fin n ↦
            (if i ∈ S.1 then Step.U else Step.R) = Step.U) = S.1 := by ext i; simp
        rw [h, Set.powersetCard.card_eq] }
  invFun p := ⟨p.upFinset, Set.powersetCard.mem_iff.mpr p.card_upFinset⟩
  left_inv S := Subtype.ext <| Finset.ext fun i ↦ by simp [GridPath.mem_upFinset_iff]
  right_inv p := GridPath.ext <| funext fun i ↦ by
    cases h : p.steps i <;> simp [GridPath.mem_upFinset_iff, h]

@[simp] theorem steps_powersetCardEquivGridPath_apply (n k : ℕ) (S : Set.powersetCard (Fin n) k)
    (i : Fin n) :
    (powersetCardEquivGridPath n k S).steps i = if i ∈ S.1 then Step.U else Step.R := by rfl

@[simp] theorem upFinset_powersetCardEquivGridPath_apply (n k : ℕ)
    (S : Set.powersetCard (Fin n) k) :
    (powersetCardEquivGridPath n k S).upFinset = S.1 := by ext i; simp

@[simp] theorem coe_powersetCardEquivGridPath_symm_apply (n k : ℕ) (p : GridPath n k) :
    ((powersetCardEquivGridPath n k).symm p : Finset (Fin n)) = p.upFinset := by rfl

/-- Finite-type structure on `GridPath n k` transported along `powersetCardEquivGridPath`. -/
instance instFintypeGridPath (n k : ℕ) : Fintype (GridPath n k) :=
  Fintype.ofEquiv (Set.powersetCard (Fin n) k) (powersetCardEquivGridPath n k)

/-- The cardinality of `GridPath n k` is `n.choose k`. -/
@[simp] theorem card_gridPath (n k : ℕ) : Fintype.card (GridPath n k) = n.choose k := by
  rw [Fintype.card_congr (powersetCardEquivGridPath n k).symm, ← Nat.card_eq_fintype_card,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When `n < k`, there are no lattice paths in `GridPath n k`. -/
theorem isEmpty_gridPath_of_lt {n k : ℕ} (h : n < k) : IsEmpty (GridPath n k) :=
  ⟨fun p ↦ (not_le_of_gt h) p.le_length⟩

/-- Lattice coordinates `(x, y)` reached after the first `j` steps of `p : GridPath n k`. -/
def GridPath.pos {n k : ℕ} (p : GridPath n k) (j : Fin (n + 1)) : ℕ × ℕ :=
  ((Finset.univ.filter fun i : Fin n ↦ i.val < j.val ∧ p.steps i = Step.R).card,
   (Finset.univ.filter fun i : Fin n ↦ i.val < j.val ∧ p.steps i = Step.U).card)

/-- Unfolds `GridPath.pos`. -/
theorem GridPath.pos_def {n k : ℕ} (p : GridPath n k) (j : Fin (n + 1)) :
    p.pos j =
      ((Finset.univ.filter fun i : Fin n ↦ i.val < j.val ∧ p.steps i = Step.R).card,
       (Finset.univ.filter fun i : Fin n ↦ i.val < j.val ∧ p.steps i = Step.U).card) := by rfl

/-- Every path in `GridPath n k` starts at `(0, 0)`. -/
@[simp] theorem GridPath.pos_zero {n k : ℕ} (p : GridPath n k) : p.pos 0 = (0, 0) := by
  simp [GridPath.pos_def]

private lemma card_filter_lt_succ_step {n : ℕ} (f : Fin n → Step) (i : Fin n) (s : Step) :
    (Finset.univ.filter fun m : Fin n ↦ m.val < i.val + 1 ∧ f m = s).card =
      (Finset.univ.filter fun m : Fin n ↦ m.val < i.val ∧ f m = s).card +
        if f i = s then 1 else 0 := by
  have hpart : (Finset.univ.filter fun m : Fin n ↦ m.val < i.val + 1 ∧ f m = s) =
      (Finset.univ.filter fun m : Fin n ↦ m.val < i.val ∧ f m = s) ∪
        if f i = s then {i} else ∅ := by
    ext m; rw [Finset.mem_union, Finset.mem_filter_univ, Finset.mem_filter_univ]
    by_cases hm : m = i
    · subst hm; split_ifs with hs <;> simp [hs]
    · have hne : m.val ≠ i.val := fun h ↦ hm (Fin.ext h)
      split_ifs <;> simp [hm] <;> omega
  rw [hpart, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs <;> simp [Finset.disjoint_singleton_right]

/-- Advancing by step `i` increments `GridPath.pos` by `((p.steps i).dx, (p.steps i).dy)`. -/
theorem GridPath.pos_succ {n k : ℕ} (p : GridPath n k) (i : Fin n) :
    p.pos i.succ =
      ((p.pos i.castSucc).1 + (p.steps i).dx, (p.pos i.castSucc).2 + (p.steps i).dy) := by
  rw [GridPath.pos_def, GridPath.pos_def, Fin.val_succ, Fin.val_castSucc,
    card_filter_lt_succ_step, card_filter_lt_succ_step]
  cases p.steps i <;> simp

/-- After `j` steps, the sum of the lattice coordinates equals `j`. -/
theorem GridPath.fst_pos_add_snd_pos {n k : ℕ} (p : GridPath n k) (j : Fin (n + 1)) :
    (p.pos j).1 + (p.pos j).2 = j.val := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [p.pos_succ, Fin.val_succ]; rw [Fin.val_castSucc] at ih
    have hdx := (p.steps i).dx_add_dy; omega

/-- Every path in `GridPath n k` ends at `(n - k, k)`. -/
@[simp] theorem GridPath.pos_last {n k : ℕ} (p : GridPath n k) :
    p.pos (Fin.last n) = (n - k, k) := by
  have hy : (p.pos (Fin.last n)).2 = k := by
    rw [GridPath.pos_def]; dsimp only
    have hfilt : (Finset.univ.filter fun i : Fin n ↦
        i.val < (Fin.last n).val ∧ p.steps i = Step.U) = p.upFinset := by ext i; simp
    rw [hfilt, p.card_upFinset]
  have hsum := p.fst_pos_add_snd_pos (Fin.last n)
  have hle := p.le_length
  rw [Fin.val_last, hy] at hsum; ext <;> omega

/-- The area `|p|` above a lattice path `p : GridPath n k` and below the horizontal line `y = k`,
equal to the number of step pairs `(i, j)` with `i < j`, `p.steps i = Step.R`, and
`p.steps j = Step.U`. -/
def GridPath.area {n k : ℕ} (p : GridPath n k) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
    ij.1 < ij.2 ∧ p.steps ij.1 = Step.R ∧ p.steps ij.2 = Step.U).card

/-- Unfolds `GridPath.area`. -/
theorem GridPath.area_def {n k : ℕ} (p : GridPath n k) :
    p.area = ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
      ij.1 < ij.2 ∧ p.steps ij.1 = Step.R ∧ p.steps ij.2 = Step.U).card := by rfl

/-- The finset of unit squares `(x, y) ∈ [0, n - k) × [0, k)` lying geometrically above the
lattice path `p : GridPath n k` and below the line `y = k`. -/
def GridPath.boxesAbove {n k : ℕ} (p : GridPath n k) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
    ij.1 < ij.2 ∧ p.steps ij.1 = Step.R ∧ p.steps ij.2 = Step.U).image
    fun ij ↦ ((p.pos ij.1.castSucc).1, (p.pos ij.2.castSucc).2)

/-- Unfolds `GridPath.boxesAbove`. -/
theorem GridPath.boxesAbove_def {n k : ℕ} (p : GridPath n k) :
    p.boxesAbove = ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
      ij.1 < ij.2 ∧ p.steps ij.1 = Step.R ∧ p.steps ij.2 = Step.U).image
      fun ij ↦ ((p.pos ij.1.castSucc).1, (p.pos ij.2.castSucc).2) := by rfl

private lemma strictMono_coord_of_step {n : ℕ} (f : Fin n → Step) (s : Step) {a b : Fin n}
    (hab : a < b) (ha : f a = s) :
    (Finset.univ.filter fun m : Fin n ↦ m.val < a.val ∧ f m = s).card <
      (Finset.univ.filter fun m : Fin n ↦ m.val < b.val ∧ f m = s).card := by
  refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hab, hm.2⟩
  · have ha' : a ∈ Finset.univ.filter (fun m : Fin n ↦ m.val < b.val ∧ f m = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, ha⟩
    exact lt_irrefl a.val (Finset.mem_filter.mp (hsub ha')).2.1

/-- The number of unit boxes in `p.boxesAbove` equals `p.area`. -/
@[simp] theorem GridPath.card_boxesAbove {n k : ℕ} (p : GridPath n k) :
    p.boxesAbove.card = p.area := by
  rw [GridPath.boxesAbove_def, GridPath.area_def, Finset.card_image_of_injOn]
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_filter_univ] at h₁ h₂
  simp only [Prod.mk.injEq, GridPath.pos_def, Fin.val_castSucc] at heq
  obtain ⟨hx, hy⟩ := heq
  have hi : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd hx (strictMono_coord_of_step p.steps Step.R hlt h₁.2.1).ne
    · rfl
    · exact absurd hx.symm (strictMono_coord_of_step p.steps Step.R hgt h₂.2.1).ne
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd hy (strictMono_coord_of_step p.steps Step.U hlt h₁.2.2).ne
    · rfl
    · exact absurd hy.symm (strictMono_coord_of_step p.steps Step.U hgt h₂.2.2).ne
  exact Prod.ext hi hj

/-- Geometric characterization of `GridPath.boxesAbove`: a unit square `(x, y)` lies in
`p.boxesAbove` iff `y < k` and the horizontal step of `p` across column `x` occurs at height at
most `y`. -/
theorem GridPath.mem_boxesAbove_iff {n k : ℕ} (p : GridPath n k) (x y : ℕ) :
    (x, y) ∈ p.boxesAbove ↔
      y < k ∧ ∃ i : Fin n, p.steps i = Step.R ∧
        (p.pos i.castSucc).1 = x ∧ (p.pos i.castSucc).2 ≤ y := by
  rw [GridPath.boxesAbove_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, hxy⟩
    rw [Finset.mem_filter_univ] at hij
    obtain ⟨hlt, hiR, hjU⟩ := hij
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    have hj_lt : (p.pos j.castSucc).2 < k := by
      rw [GridPath.pos_def, Fin.val_castSucc]; dsimp only
      refine (Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩).trans_eq p.card_upFinset
      · exact GridPath.mem_upFinset_iff.mpr (Finset.mem_filter.mp hm).2.2
      · exact lt_irrefl j.val
          (Finset.mem_filter.mp (hsub (GridPath.mem_upFinset_iff.mpr hjU))).2.1
    have hij_le : (p.pos i.castSucc).2 ≤ (p.pos j.castSucc).2 := by
      rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]; dsimp only
      refine Finset.card_le_card fun m hm ↦ ?_
      rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨hm.1.trans hlt, hm.2⟩
    exact ⟨hj_lt, i, hiR, rfl, hij_le⟩
  · rintro ⟨hyk, i, hiR, rfl, hle⟩
    let e : Fin k ↪o Fin n := p.upFinset.orderEmbOfFin p.card_upFinset
    let j : Fin n := e ⟨y, hyk⟩
    have hjU : p.steps j = Step.U :=
      GridPath.mem_upFinset_iff.mp (Finset.orderEmbOfFin_mem p.upFinset p.card_upFinset ⟨y, hyk⟩)
    have hj_y : (p.pos j.castSucc).2 = y := by
      have hfilt : (Finset.univ.filter fun m : Fin n ↦ m.val < j.val ∧ p.steps m = Step.U) =
          (Finset.Iio (⟨y, hyk⟩ : Fin k)).image e := by
        ext m; rw [Finset.mem_filter_univ, Finset.mem_image]
        refine ⟨fun ⟨hmlt, hmU⟩ ↦ ?_, ?_⟩
        · have hm_in : m ∈ Finset.univ.image e := by
            rw [Finset.image_orderEmbOfFin_univ]; exact GridPath.mem_upFinset_iff.mpr hmU
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hm_in
          exact ⟨r, Finset.mem_Iio.mpr (e.lt_iff_lt.mp (Fin.lt_def.mpr hmlt)), rfl⟩
        · rintro ⟨r, hr, rfl⟩
          have hr_mem := Finset.orderEmbOfFin_mem p.upFinset p.card_upFinset r
          exact ⟨Fin.lt_def.mp (e.lt_iff_lt.mpr (Finset.mem_Iio.mp hr)),
            GridPath.mem_upFinset_iff.mp hr_mem⟩
      rw [GridPath.pos_def, Fin.val_castSucc]; dsimp only
      rw [hfilt, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]
    have hij : i < j := by
      by_contra hnot
      have hne : j ≠ i := fun h ↦ by simp [h, hiR] at hjU
      have hstrict := strictMono_coord_of_step p.steps Step.U
        (lt_of_le_of_ne (not_lt.mp hnot) hne) hjU
      rw [GridPath.pos_def, Fin.val_castSucc] at hj_y hle; omega
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hiR, hjU⟩, Prod.ext rfl hj_y⟩

/-- Every box in `p.boxesAbove` lies inside the `(n - k) × k` rectangle
`Finset.range (n - k) ×ˢ Finset.range k`. -/
theorem GridPath.boxesAbove_subset_product {n k : ℕ} (p : GridPath n k) :
    p.boxesAbove ⊆ Finset.range (n - k) ×ˢ Finset.range k := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨hyk, i, hiR, hx_eq, -⟩ := (p.mem_boxesAbove_iff x y).mp hxy
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, ← hx_eq]
  refine ⟨?_, hyk⟩
  have hlast : (p.pos (Fin.last n)).1 = n - k := congrArg Prod.fst p.pos_last
  rw [← hlast, GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_last]; dsimp only
  refine Finset.card_lt_card ⟨fun m hm ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter_univ] at hm ⊢; exact ⟨m.isLt, hm.2⟩
  · have hi' : i ∈ Finset.univ.filter (fun m : Fin n ↦ m.val < n ∧ p.steps m = Step.R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt, hiR⟩
    exact lt_irrefl i.val (Finset.mem_filter.mp (hsub hi')).2.1

private lemma area_eq_sum_upFinset {n k : ℕ} (p : GridPath n k) :
    p.area = ∑ j ∈ p.upFinset, (p.pos j.castSucc).1 := by
  rw [GridPath.area_def]
  have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij ↦
      ij.1 < ij.2 ∧ p.steps ij.1 = Step.R ∧ p.steps ij.2 = Step.U) =
      p.upFinset.biUnion fun j ↦
        (Finset.univ.filter fun i : Fin n ↦ i.val < j.val ∧ p.steps i = Step.R).map
          ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter_univ, Finset.mem_biUnion, GridPath.mem_upFinset_iff,
      Finset.mem_map, Fin.val_fin_lt]
    refine ⟨fun ⟨hlt, hiR, hjU⟩ ↦ ⟨j, hjU, i, ⟨hlt, hiR⟩, rfl⟩, ?_⟩
    rintro ⟨_, hjU, _, ⟨hlt, hiR⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hlt, hiR, hjU⟩
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_map, GridPath.pos_def, Fin.val_castSucc]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_map] at hx₁ hx₂
    obtain ⟨_, -, rfl⟩ := hx₁; obtain ⟨_, -, heq⟩ := hx₂
    exact hne (Prod.mk.inj heq).2.symm

private def snocStep {n : ℕ} (f : Fin n → Step) (s : Step) : Fin (n + 1) → Step :=
  Fin.lastCases s f

private lemma card_filter_snocStep_eq_U {n : ℕ} (f : Fin n → Step) (s : Step) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ snocStep f s i = Step.U).card =
      (Finset.univ.filter fun i : Fin n ↦ f i = Step.U).card +
        if s = Step.U then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc]; simp [snocStep]

private lemma snocStep_init_self {n : ℕ} (g : Fin (n + 1) → Step) :
    snocStep (fun i ↦ g i.castSucc) (g (Fin.last n)) = g :=
  funext fun i ↦ Fin.lastCases (by simp [snocStep]) (fun _ ↦ by simp [snocStep]) i

private def gridPathSuccEquiv (n k : ℕ) :
    GridPath n (k + 1) ⊕ GridPath n k ≃ GridPath (n + 1) (k + 1) where
  toFun
    | .inl p => ⟨snocStep p.steps Step.R, by rw [card_filter_snocStep_eq_U, p.card_up]; simp⟩
    | .inr p => ⟨snocStep p.steps Step.U, by rw [card_filter_snocStep_eq_U, p.card_up]; simp⟩
  invFun p :=
    if h : p.steps (Fin.last n) = Step.R then
      .inl ⟨fun i ↦ p.steps i.castSucc, by
        have hc := p.card_up
        rw [← snocStep_init_self p.steps, card_filter_snocStep_eq_U, h] at hc; simpa using hc⟩
    else
      .inr ⟨fun i ↦ p.steps i.castSucc, by
        have hU : p.steps (Fin.last n) = Step.U := by
          cases hs : p.steps (Fin.last n) <;> [exact absurd hs h; rfl]
        have hc := p.card_up
        rw [← snocStep_init_self p.steps, card_filter_snocStep_eq_U, hU] at hc
        simp only [↓reduceIte] at hc; omega⟩
  left_inv x := by
    rcases x with p | p
    · simp only [snocStep, Fin.lastCases_last, ↓reduceDIte, Sum.inl.injEq]; ext i; simp
    · have hne : (Step.U : Step) ≠ Step.R := by decide
      simp only [snocStep, Fin.lastCases_last, hne, ↓reduceDIte, Sum.inr.injEq]; ext i; simp
  right_inv p := by
    by_cases h : p.steps (Fin.last n) = Step.R
    · simp only [h, ↓reduceDIte]; ext i
      have hinit := congrFun (snocStep_init_self p.steps) i; rw [h] at hinit; exact hinit
    · have hU : p.steps (Fin.last n) = Step.U := by
        cases hs : p.steps (Fin.last n) <;> [exact absurd hs h; rfl]
      simp only [h, ↓reduceDIte]; ext i
      have hinit := congrFun (snocStep_init_self p.steps) i; rw [hU] at hinit; exact hinit

private lemma pos_castSucc_snocStep {n k₁ k₂ : ℕ} (p : GridPath n k₁) (s : Step)
    (hs : (Finset.univ.filter fun i : Fin (n + 1) ↦ snocStep p.steps s i = Step.U).card = k₂)
    (j : Fin n) :
    ((⟨snocStep p.steps s, hs⟩ : GridPath (n + 1) k₂).pos j.castSucc.castSucc).1 =
      (p.pos j.castSucc).1 := by
  rw [GridPath.pos_def, GridPath.pos_def, Fin.val_castSucc, Fin.val_castSucc]; dsimp only
  have hbij : (Finset.univ.filter fun i : Fin (n + 1) ↦
      i.val < j.val ∧ snocStep p.steps s i = Step.R) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < j.val ∧ p.steps i = Step.R).map
        Fin.castSuccEmb := by
    ext i; induction i using Fin.lastCases with
    | last => rw [Finset.mem_filter_univ]; simp [Nat.not_lt.mpr j.isLt.le]
    | cast m => rw [Finset.mem_filter_univ]; simp [snocStep]
  rw [hbij, Finset.card_map]

private lemma area_gridPathSuccEquiv_inl {n k : ℕ} (p : GridPath n (k + 1)) :
    (gridPathSuccEquiv n k (.inl p)).area = p.area := by
  rw [area_eq_sum_upFinset, area_eq_sum_upFinset]
  have hup : (gridPathSuccEquiv n k (.inl p)).upFinset = p.upFinset.map Fin.castSuccEmb := by
    ext i; induction i using Fin.lastCases <;> simp [gridPathSuccEquiv, snocStep]
  rw [hup, Finset.sum_map]
  exact Finset.sum_congr rfl fun j _ ↦ pos_castSucc_snocStep p Step.R _ j

private lemma area_gridPathSuccEquiv_inr {n k : ℕ} (p : GridPath n k) :
    (gridPathSuccEquiv n k (.inr p)).area = (n - k) + p.area := by
  rw [area_eq_sum_upFinset, area_eq_sum_upFinset]
  have hup : (gridPathSuccEquiv n k (.inr p)).upFinset =
      insert (Fin.last n) (p.upFinset.map Fin.castSuccEmb) := by
    ext i; induction i using Fin.lastCases <;> simp [gridPathSuccEquiv, snocStep]
  rw [hup, Finset.sum_insert (by simp), Finset.sum_map]
  congr 1
  · rw [GridPath.pos_def, Fin.val_castSucc, Fin.val_last]; dsimp only
    have hbij : (Finset.univ.filter fun i : Fin (n + 1) ↦
        i.val < n ∧ (gridPathSuccEquiv n k (.inr p)).steps i = Step.R) =
        (Finset.univ.filter fun i : Fin n ↦ i.val < n ∧ p.steps i = Step.R).map
          Fin.castSuccEmb := by
      ext i; induction i using Fin.lastCases with
      | last => rw [Finset.mem_filter_univ]; simp
      | cast m => rw [Finset.mem_filter_univ]; simp [gridPathSuccEquiv, snocStep]
    rw [hbij, Finset.card_map]
    simpa [GridPath.pos_def] using congrArg Prod.fst p.pos_last
  · exact Finset.sum_congr rfl fun j _ ↦ pos_castSucc_snocStep p Step.U _ j

private lemma univ_gridPath_zero (n : ℕ) :
    (Finset.univ : Finset (GridPath n 0)) = {⟨fun _ ↦ Step.R, by simp⟩} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  ext i
  have hi : i ∉ p.upFinset := by simp [Finset.card_eq_zero.mp p.card_upFinset]
  cases hs : p.steps i <;> [rfl; exact absurd (GridPath.mem_upFinset_iff.mpr hs) hi]

/-- Weight generating function for Gaussian $q$-binomial coefficients via lattice path area:
in any commutative semiring `R`, $\sum_{p \in P_{n, k}} q^{|p|} = \binom{n}{k}_q$. -/
theorem sum_gridPath_area_eq_qBinom {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    ∑ p : GridPath n k, q ^ p.area = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [univ_gridPath_zero 0, Finset.sum_singleton, QAnalogue.qBinom_zero_right]
      have hempty : (⟨fun _ ↦ Step.R, by simp⟩ : GridPath 0 0).upFinset = ∅ :=
        Finset.card_eq_zero.mp (⟨fun _ ↦ Step.R, by simp⟩ : GridPath 0 0).card_upFinset
      rw [area_eq_sum_upFinset, hempty, Finset.sum_empty, pow_zero]
    | succ k =>
      have := isEmpty_gridPath_of_lt (Nat.zero_lt_succ k)
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [univ_gridPath_zero (n + 1), Finset.sum_singleton, QAnalogue.qBinom_zero_right]
      have hempty : (⟨fun _ ↦ Step.R, by simp⟩ : GridPath (n + 1) 0).upFinset = ∅ :=
        Finset.card_eq_zero.mp (⟨fun _ ↦ Step.R, by simp⟩ : GridPath (n + 1) 0).card_upFinset
      rw [area_eq_sum_upFinset, hempty, Finset.sum_empty, pow_zero]
    | succ k =>
      rw [← Fintype.sum_equiv (gridPathSuccEquiv n k) _ (fun p ↦ q ^ p.area) (fun _ ↦ rfl),
        Fintype.sum_sum_type]
      simp_rw [area_gridPathSuccEquiv_inl, area_gridPathSuccEquiv_inr, pow_add, ← Finset.mul_sum]
      rw [ih (k + 1), ih k, ← QAnalogue.qBinom_succ_succ']

/-- Polynomial specialization $\binom{n}{k}_X = \sum_{p \in P_{n, k}} X^{|p|}$ in
$\mathbb{Z}[X]$. -/
theorem polyQBinom_eq_sum_gridPath_area (n k : ℕ) :
    QAnalogue.polyQBinom ℤ n k = ∑ p : GridPath n k, (Polynomial.X : ℤ[X]) ^ p.area := by
  rw [QAnalogue.polyQBinom_def, ← sum_gridPath_area_eq_qBinom]

/-! ### Young diagrams in a box, boundary paths, and Young's lattice interval -/

private lemma fitsInBox_of_le_boxTop {k m : ℕ} {μ : YoungDiagram}
    (h : μ ≤ (YoungDiagram.BoxDiagram.boxTop k m).1) : μ.FitsInBox k m := by
  rw [YoungDiagram.fitsInBox_iff]
  refine ⟨?_, ?_⟩
  · by_contra hcol
    exact lt_irrefl k
      (YoungDiagram.BoxDiagram.mem_boxTop_iff.mp
        (h (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hcol)))).1
  · by_contra hrow
    exact lt_irrefl m
      (YoungDiagram.BoxDiagram.mem_boxTop_iff.mp
        (h (YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hrow)))).2

/-- Order isomorphism identifying `YoungDiagram.BoxDiagram k m` with the lower interval
`Set.Iic (YoungDiagram.BoxDiagram.boxTop k m).1` in Young's lattice. -/
def boxDiagramOrderIsoIic (k m : ℕ) :
    YoungDiagram.BoxDiagram k m ≃o Set.Iic (YoungDiagram.BoxDiagram.boxTop k m).1 where
  toFun lam := ⟨lam.1, lam.le_boxTop⟩
  invFun μ := ⟨μ.1, fitsInBox_of_le_boxTop μ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem coe_boxDiagramOrderIsoIic_apply (k m : ℕ) (lam : YoungDiagram.BoxDiagram k m) :
    ((boxDiagramOrderIsoIic k m lam : Set.Iic (YoungDiagram.BoxDiagram.boxTop k m).1) :
      YoungDiagram) = lam.1 := by rfl

@[simp] theorem coe_boxDiagramOrderIsoIic_symm_apply (k m : ℕ)
    (μ : Set.Iic (YoungDiagram.BoxDiagram.boxTop k m).1) :
    ((boxDiagramOrderIsoIic k m).symm μ : YoungDiagram) = μ.1 := by rfl

private def powersetCardCongr {α β : Type*} (e : α ≃ β) (k : ℕ) :
    Set.powersetCard α k ≃ Set.powersetCard β k where
  toFun := Set.powersetCard.map k e.toEmbedding
  invFun := Set.powersetCard.map k e.symm.toEmbedding
  left_inv S := Subtype.ext <| by simp [Finset.map_map]
  right_inv T := Subtype.ext <| by simp [Finset.map_map]

/-- Explicit boundary-path bijection $Y_{n, k} \to P_{n, k}$ for $k \le n$, sending a Young diagram
`lam : YoungDiagram.BoxDiagram k (n - k)` to its bottom-right boundary path in `GridPath n k`
whose reversed step sequence has upward steps at `lam.pivotFinset`. -/
def boxDiagramEquivGridPath {n k : ℕ} (hk : k ≤ n) :
    YoungDiagram.BoxDiagram k (n - k) ≃ GridPath n k :=
  (YoungDiagram.BoxDiagram.equivPowersetCard k (n - k)).trans <|
    (powersetCardCongr ((finCongr (Nat.add_sub_of_le hk)).trans Fin.revPerm) k).trans
      (powersetCardEquivGridPath n k)

/-- Explicit step formula for `boxDiagramEquivGridPath`. -/
@[simp] theorem steps_boxDiagramEquivGridPath_apply {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (t : Fin n) :
    (boxDiagramEquivGridPath hk lam).steps t =
      if (Fin.rev t).cast (Nat.add_sub_of_le hk).symm ∈ lam.pivotFinset then Step.U
      else Step.R := by
  change (powersetCardEquivGridPath n k
    (Set.powersetCard.map k ((finCongr (Nat.add_sub_of_le hk)).trans Fin.revPerm).toEmbedding
      (YoungDiagram.BoxDiagram.equivPowersetCard k (n - k) lam))).steps t = _
  rw [steps_powersetCardEquivGridPath_apply, Set.powersetCard.val_map]
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_map_equiv]
  simp

/-- Traversing `boxDiagramEquivGridPath hk lam` backwards yields upward steps precisely at the
jump-pivot finset `lam.pivotFinset`. -/
theorem steps_boxDiagramEquivGridPath_rev_iff {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) (x : Fin (k + (n - k))) :
    (boxDiagramEquivGridPath hk lam).steps (Fin.rev (x.cast (Nat.add_sub_of_le hk))) =
      Step.U ↔ x ∈ lam.pivotFinset := by
  rw [steps_boxDiagramEquivGridPath_apply]; simp

/-- Under `(boxDiagramEquivGridPath hk).symm`, the jump pivots of a lattice path `p` are the
indices where the reversed path takes upward steps. -/
theorem mem_pivotFinset_boxDiagramEquivGridPath_symm_iff {n k : ℕ} (hk : k ≤ n)
    (p : GridPath n k) (x : Fin (k + (n - k))) :
    x ∈ ((boxDiagramEquivGridPath hk).symm p).pivotFinset ↔
      p.steps (Fin.rev (x.cast (Nat.add_sub_of_le hk))) = Step.U := by
  rw [← steps_boxDiagramEquivGridPath_rev_iff hk ((boxDiagramEquivGridPath hk).symm p) x,
    Equiv.apply_symm_apply]

private def revPivotStep {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (i : Fin k) : Fin n :=
  Fin.rev ((lam.pivotEmb i).cast (Nat.add_sub_of_le hk))

private lemma val_revPivotStep {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k))
    (i : Fin k) :
    (revPivotStep hk lam i).val = (k - 1 - i.val) + lam.1.rowLen i.val := by
  simp only [revPivotStep, Fin.val_rev, Fin.val_cast, YoungDiagram.BoxDiagram.coe_pivotEmb_apply]
  have hi := i.isLt; have hrow := lam.rowLen_le i.val; omega

private lemma revPivotStep_lt_iff {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) {i j : Fin k} :
    revPivotStep hk lam i < revPivotStep hk lam j ↔ j < i := by
  simp [revPivotStep, Fin.rev_lt_rev]

private lemma upFinset_boxDiagramEquivGridPath {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (boxDiagramEquivGridPath hk lam).upFinset = Finset.univ.image (revPivotStep hk lam) := by
  ext t
  rw [GridPath.mem_upFinset_iff, steps_boxDiagramEquivGridPath_apply, Finset.mem_image]
  simp only [YoungDiagram.BoxDiagram.mem_pivotFinset_iff, Finset.mem_univ, true_and, revPivotStep]
  split_ifs with hmem
  · obtain ⟨i, hi⟩ := hmem
    exact ⟨fun _ ↦ ⟨i, by rw [hi, Fin.cast_cast, Fin.cast_eq_self, Fin.rev_rev]⟩, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun ⟨i, hi⟩ ↦ absurd ⟨i, by simp [← hi]⟩ hmem⟩

/-- The area above `boxDiagramEquivGridPath hk lam` equals the number of boxes `lam.1.card` in the
Young diagram `lam`. -/
@[simp] theorem area_boxDiagramEquivGridPath {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (boxDiagramEquivGridPath hk lam).area = lam.1.card := by
  set p := boxDiagramEquivGridPath hk lam
  have hinj : Function.Injective (revPivotStep hk lam) := fun a b hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab ((revPivotStep_lt_iff hk lam).mpr hlt).ne'
    · rfl
    · exact absurd hab ((revPivotStep_lt_iff hk lam).mpr hgt).ne
  rw [area_eq_sum_upFinset, upFinset_boxDiagramEquivGridPath hk lam,
    Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  have hterm : ∀ i : Fin k, (p.pos (revPivotStep hk lam i).castSucc).1 = lam.1.rowLen i.val := by
    intro i
    have hfilt : (Finset.univ.filter fun m : Fin n ↦
        m.val < (revPivotStep hk lam i).val ∧ p.steps m = Step.U) =
        (Finset.Ioi i).image (revPivotStep hk lam) := by
      ext m
      rw [Finset.mem_filter_univ, ← GridPath.mem_upFinset_iff,
        upFinset_boxDiagramEquivGridPath hk lam, Finset.mem_image, Finset.mem_image]
      refine ⟨fun ⟨hlt, r, _, hm⟩ ↦ ⟨r, Finset.mem_Ioi.mpr ?_, hm⟩, fun ⟨r, hr, hm⟩ ↦ ?_⟩
      · subst hm; exact (revPivotStep_lt_iff hk lam).mp (Fin.lt_def.mpr hlt)
      · subst hm
        exact ⟨Fin.lt_def.mp ((revPivotStep_lt_iff hk lam).mpr (Finset.mem_Ioi.mp hr)),
          r, Finset.mem_univ r, rfl⟩
    have hy : (p.pos (revPivotStep hk lam i).castSucc).2 = k - 1 - i.val := by
      rw [GridPath.pos_def, Fin.val_castSucc]; dsimp only
      rw [hfilt, Finset.card_image_of_injective _ hinj, Fin.card_Ioi]
    have hsum := p.fst_pos_add_snd_pos (revPivotStep hk lam i).castSucc
    rw [Fin.val_castSucc, val_revPivotStep, hy] at hsum; omega
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ lam.1.rowLen i) k,
    ← YoungDiagram.card_eq_sum_range_rowLen lam.1 lam.colLen_zero_le]

/-- Partition generating function for Gaussian $q$-binomial coefficients: for $k \le n$ in any
commutative semiring `R`, $\sum_{\lambda \in Y_{n, k}} q^{|\lambda|} = \binom{n}{k}_q$. -/
theorem sum_boxDiagram_card_eq_qBinom {R : Type*} [CommSemiring R] (q : R) {n k : ℕ}
    (hk : k ≤ n) :
    ∑ lam : YoungDiagram.BoxDiagram k (n - k), q ^ lam.1.card = QAnalogue.qBinom q n k := by
  rw [← sum_gridPath_area_eq_qBinom q n k]
  exact Fintype.sum_equiv (boxDiagramEquivGridPath hk) _ _ fun lam ↦ by simp

/-- Additive-parameter form of the partition generating function: in any commutative semiring `R`,
$\sum_{\lambda \in \mathcal{B}(k, m)} q^{|\lambda|} = \binom{k + m}{k}_q$. -/
theorem sum_boxDiagram_card_eq_qBinom_add {R : Type*} [CommSemiring R] (q : R) (k m : ℕ) :
    ∑ lam : YoungDiagram.BoxDiagram k m, q ^ lam.1.card = QAnalogue.qBinom q (k + m) k := by
  let e : YoungDiagram.BoxDiagram k m ≃ YoungDiagram.BoxDiagram k (k + m - k) :=
    { toFun := fun lam ↦ ⟨lam.1, YoungDiagram.fitsInBox_iff.mpr <| by
        have h := YoungDiagram.fitsInBox_iff.mp lam.2
        exact ⟨h.1, h.2.trans_eq (Nat.add_sub_cancel_left k m).symm⟩⟩
      invFun := fun lam ↦ ⟨lam.1, YoungDiagram.fitsInBox_iff.mpr <| by
        have h := YoungDiagram.fitsInBox_iff.mp lam.2
        exact ⟨h.1, h.2.trans_eq (Nat.add_sub_cancel_left k m)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e (fun lam ↦ q ^ lam.1.card) (fun lam ↦ q ^ lam.1.card) (fun _ ↦ rfl),
    sum_boxDiagram_card_eq_qBinom q (Nat.le_add_right k m)]

/-- Polynomial specialization $\binom{n}{k}_X = \sum_{\lambda \in Y_{n, k}} X^{|\lambda|}$ in
$\mathbb{Z}[X]$ for $k \le n$. -/
theorem polyQBinom_eq_sum_boxDiagram_card {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.polyQBinom ℤ n k =
      ∑ lam : YoungDiagram.BoxDiagram k (n - k), (Polynomial.X : ℤ[X]) ^ lam.1.card := by
  rw [QAnalogue.polyQBinom_def, ← sum_boxDiagram_card_eq_qBinom _ hk]

/-- Rank-generating coefficient interpretation of $\binom{n}{k}_X$: for $k \le n$, the coefficient
of $X^r$ counts the partitions in $Y_{n, k}$ of size (rank) $r$. -/
theorem coeff_polyQBinom_eq_card_boxDiagram_rank {n k : ℕ} (hk : k ≤ n) (r : ℕ) :
    (QAnalogue.polyQBinom ℤ n k).coeff r =
      ((Finset.univ.filter fun lam : YoungDiagram.BoxDiagram k (n - k) ↦
        lam.1.card = r).card : ℤ) := by
  rw [polyQBinom_eq_sum_boxDiagram_card hk, ← Polynomial.lcoeff_apply (R := ℤ), map_sum]
  simp [Polynomial.coeff_X_pow, eq_comm]

/-! ### Rank generating polynomial for $Y_{4, 2}$ -/

/-- The poset $Y_{4, 2}$ (`YoungDiagram.BoxDiagram 2 2`) has `6` elements. -/
theorem card_boxDiagram_two_two : Fintype.card (YoungDiagram.BoxDiagram 2 2) = 6 := by
  rw [YoungDiagram.BoxDiagram.card_boxDiagram]; decide

/-- Explicit expansion $\binom{4}{2}_X = 1 + X + 2X^2 + X^3 + X^4$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_four_two :
    QAnalogue.polyQBinom ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  simp only [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self,
    QAnalogue.qBinom_one_right, QAnalogue.qBinom_zero_right, QAnalogue.qBinom_zero_left_succ,
    QAnalogue.qInt_zero]
  ring

end Papers.arxiv_2111_07912
