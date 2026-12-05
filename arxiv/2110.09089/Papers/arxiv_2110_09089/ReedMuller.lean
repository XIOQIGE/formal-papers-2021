module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Alahmadi, Krishna Gopal Benerjee,
   Sourav Deb, Manish K Gupta, "DNA Codes over the Ring $\mathbb{Z}_4 + w\mathbb{Z}_4$",
   arXiv:2110.09089 (v1), https://arxiv.org/abs/2110.09089. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09089.GauMap
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Reed–Muller-Type Codes over $\mathcal{R}_\theta$ and Reversible-Complement DNA Codes

Formalization of the recursive $r$-th order Reed–Muller-type generator matrices $G_{r, m}$, their
$\mathcal{R}_\theta$-linear codes $\mathcal{R}(r, m)$, and the DNA codes
$\mathscr{C}_{DNA} = \phi(\mathcal{R}(r, m)) \subseteq \Sigma_{DNA}^{2^{m+1}}$
(`arXiv:2110.09089v1`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2110_09089.rmRowCount`, `Papers.arxiv_2110_09089.rmZRowCount`: row counts
  $b = \sum_{i=0}^r \binom{m}{i}$ and $a = \sum_{i=0}^{r-1} \binom{m-1}{i}$.
* `Papers.arxiv_2110_09089.rmGenMatrix`, `Papers.arxiv_2110_09089.rmCode`,
  `Papers.arxiv_2110_09089.rmDnaCode`: generator matrix $G_{r, m}$, linear code
  $\mathcal{R}(r, m)$, and Generalized Gau Map image $\phi(\mathcal{R}(r, m))$.
* `Papers.arxiv_2110_09089.isReversibleDnaCode_rmDnaCode`,
  `Papers.arxiv_2110_09089.isComplementDnaCode_rmDnaCode`,
  `Papers.arxiv_2110_09089.isReversibleComplementDnaCode_rmDnaCode`: reverse, complement, and
  reverse-complement closure for all $\theta$, $z$, and $0 \le r \le m$.
* `Papers.arxiv_2110_09089.natCard_rmCode`, `Papers.arxiv_2110_09089.natCard_rmDnaCode`:
  exact codeword cardinality $16^{b - a} \cdot \lvert\langle z \rangle\rvert^a$.
* `Papers.arxiv_2110_09089.gauMinDist_rmCode`,
  `Papers.arxiv_2110_09089.hammingMinDist_rmDnaCode`: exact minimum Generalized Gau and Hamming
  distances, plus chain-ring specializations `rmDnaCode_params_chainFamilyB`,
  `rmDnaCode_params_chainFamilyA`, and `rmDnaCode_params_chainFamilyC`.

## Source correspondence

* `main.tex` (Section 3, Reed–Muller-type generator matrix construction, Theorems 3–5,
  lines 484–582).

## Formalization notes

* For $z \in \{2, 2w, 2+2w\}$ and $0 \le r < m$, scaling a $\{0, 1\}$-codeword of Hamming weight
  $2^{m - r}$ in $\mathcal{R}(r, m)$ by $1 + w$ yields Generalized Gau weight $2^{m - r}$, so the
  exact minimum Hamming distance of $\phi(\mathcal{R}(r, m))$ is $2^{m - r}$ for $0 \le r < m$ and
  equals $2^{m - r + 1} = 2$ only when $r = m \ge 1$ (counterexamples formalized in `Errata.lean`);
  also for $z = 0$ in `chainFamilyA`, $\lvert\langle 0 \rangle\rvert = 1$ gives cardinality
  $16^{b - a}$ rather than $4^{2b - a}$.
-/

public section

namespace Papers.arxiv_2110_09089

open Matrix TauCeti

/-! ### Row-Count Combinatorics -/

/-- Total row count $b = \sum_{i=0}^r \binom{m}{i}$ of the generator matrix $G_{r, m}$. -/
@[expose] def rmRowCount (r m : ℕ) : ℕ := ∑ i ∈ Finset.range (r + 1), m.choose i

/-- Number of $z$-rows $a = \sum_{i=0}^{r-1} \binom{m-1}{i}$ in $G_{r, m}$ (`0` when `r = 0`). -/
@[expose] def rmZRowCount (r m : ℕ) : ℕ := ∑ i ∈ Finset.range r, (m - 1).choose i

theorem rmRowCount_def (r m : ℕ) : rmRowCount r m = ∑ i ∈ Finset.range (r + 1), m.choose i := rfl
theorem rmZRowCount_def (r m : ℕ) :
    rmZRowCount r m = ∑ i ∈ Finset.range r, (m - 1).choose i := rfl
@[simp] theorem rmRowCount_zero (m : ℕ) : rmRowCount 0 m = 1 := by simp [rmRowCount_def]
@[simp] theorem rmRowCount_self (m : ℕ) : rmRowCount m m = 2 ^ m := Nat.sum_range_choose m
@[simp] theorem rmZRowCount_zero (m : ℕ) : rmZRowCount 0 m = 0 := by simp [rmZRowCount_def]
@[simp] theorem rmZRowCount_succ_succ (r m : ℕ) :
    rmZRowCount (r + 1) (m + 1) = rmRowCount r m := rfl
theorem rmRowCount_pos (r m : ℕ) : 0 < rmRowCount r m := by
  rw [rmRowCount_def, Finset.sum_range_succ']; simp

theorem rmRowCount_succ_succ (r m : ℕ) :
    rmRowCount (r + 1) (m + 1) = rmRowCount (r + 1) m + rmRowCount r m := by
  rw [rmRowCount_def, rmRowCount_def, rmRowCount_def,
    Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1)]
  simp only [Nat.succ_eq_add_one, Nat.choose_zero_right, Nat.choose_succ_succ,
    Finset.sum_add_distrib]; omega

theorem rmRowCount_pred_add_one {m : ℕ} (hm : 1 ≤ m) :
    rmRowCount (m - 1) m + 1 = rmRowCount m m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, rmRowCount_def (k + 1), Finset.sum_range_succ, Nat.choose_self]; rfl

theorem rmZRowCount_add_split (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rmZRowCount (r + 1) (m + 1) = rmZRowCount (r + 1) m + rmZRowCount r m := by
  cases m with | zero => omega | succ k => cases r <;> simp [rmRowCount_succ_succ]

theorem rmZRowCount_le_rmRowCount (r m : ℕ) : rmZRowCount r m ≤ rmRowCount r m := by
  rcases r with _ | r'
  · simp
  · rcases m with _ | k
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))
    · rw [rmZRowCount_succ_succ, rmRowCount_succ_succ]; omega

/-! ### Coordinate & Half-Vector Helpers -/

@[simp] private lemma constVec_apply_eq {R : Type*} {n : ℕ} (c : R) (j : Fin n) :
    constVec c j = c := rfl
@[simp] private lemma ringTheta_zero_re {θ : ZMod 4 × ZMod 4} : (0 : RingTheta θ).re = 0 := rfl
@[simp] private lemma ringTheta_zero_im {θ : ZMod 4 × ZMod 4} : (0 : RingTheta θ).im = 0 := rfl
@[simp] private lemma ringTheta_one_re {θ : ZMod 4 × ZMod 4} : (1 : RingTheta θ).re = 1 := rfl
@[simp] private lemma ringTheta_one_im {θ : ZMod 4 × ZMod 4} : (1 : RingTheta θ).im = 0 := rfl
@[simp] private lemma ringTheta_two_re {θ : ZMod 4 × ZMod 4} : (2 : RingTheta θ).re = 2 := rfl
@[simp] private lemma ringTheta_two_im {θ : ZMod 4 × ZMod 4} : (2 : RingTheta θ).im = 0 := rfl
@[simp] private lemma ringTheta_three_re {θ : ZMod 4 × ZMod 4} : (3 : RingTheta θ).re = 3 := rfl
@[simp] private lemma ringTheta_three_im {θ : ZMod 4 × ZMod 4} : (3 : RingTheta θ).im = 0 := rfl
private lemma gauDist_apply_eq (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) :
    gauDist θ x y = let px := gauCoordToIdx (x.re, x.im); let py := gauCoordToIdx (y.re, y.im)
      min 1 ((px.1 + 3 * py.1 : Fin 4).1) + min 1 ((px.2 + 3 * py.2 : Fin 4).1) := rfl
private lemma gauVecDist_apply_eq (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) :
    gauVecDist θ x y = ∑ i : Fin n, gauDist θ (x i) (y i) := rfl

/-- Last coordinate index `2^m - 1` in `Fin (2^m)`. -/
@[expose] def rmLastCoord (m : ℕ) : Fin (2 ^ m) :=
  ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos⟩

private def rmLastVec {R : Type*} [Zero R] (m : ℕ) (z : R) : Fin (2 ^ m) → R :=
  fun j ↦ if j = rmLastCoord m then z else 0

private def rmEquivHalf (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun | .inl j => ⟨j.1, by have := j.isLt; have := Nat.pow_succ 2 m; omega⟩
        | .inr j => ⟨j.1 + 2 ^ m, by have := j.isLt; have := Nat.pow_succ 2 m; omega⟩
  invFun k := if h : k.1 < 2 ^ m then .inl ⟨k.1, h⟩
    else .inr ⟨k.1 - 2 ^ m, by have := k.isLt; have := Nat.pow_succ 2 m; omega⟩
  left_inv x := by rcases x with j | j <;> simp [j.isLt, show ¬ j.1 + 2 ^ m < 2 ^ m by omega]
  right_inv k := by
    by_cases h : k.1 < 2 ^ m
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

private def rmAppendHalf {α : Type*} {m : ℕ} (u v : Fin (2 ^ m) → α) : Fin (2 ^ (m + 1)) → α :=
  fun k ↦ Sum.elim u v ((rmEquivHalf m).symm k)
private def rmLeftHalf {α : Type*} {m : ℕ} (x : Fin (2 ^ (m + 1)) → α) : Fin (2 ^ m) → α :=
  fun j ↦ x (rmEquivHalf m (.inl j))
private def rmRightHalf {α : Type*} {m : ℕ} (x : Fin (2 ^ (m + 1)) → α) : Fin (2 ^ m) → α :=
  fun j ↦ x (rmEquivHalf m (.inr j))

@[simp] private lemma rmLeftHalf_appendHalf {α : Type*} {m : ℕ} (u v : Fin (2 ^ m) → α) :
    rmLeftHalf (rmAppendHalf u v) = u := by funext j; simp [rmLeftHalf, rmAppendHalf]
@[simp] private lemma rmRightHalf_appendHalf {α : Type*} {m : ℕ} (u v : Fin (2 ^ m) → α) :
    rmRightHalf (rmAppendHalf u v) = v := by funext j; simp [rmRightHalf, rmAppendHalf]
@[simp] private lemma rmAppendHalf_left_right {α : Type*} {m : ℕ} (x : Fin (2 ^ (m + 1)) → α) :
    rmAppendHalf (rmLeftHalf x) (rmRightHalf x) = x := by
  funext k; obtain ⟨j | j, rfl⟩ := (rmEquivHalf m).surjective k <;>
    simp [rmAppendHalf, rmLeftHalf, rmRightHalf]
@[simp] private lemma rmLeftHalf_add {R : Type*} [Add R] {m : ℕ} (x y : Fin (2 ^ (m + 1)) → R) :
    rmLeftHalf (x + y) = rmLeftHalf x + rmLeftHalf y := rfl
@[simp] private lemma rmRightHalf_add {R : Type*} [Add R] {m : ℕ} (x y : Fin (2 ^ (m + 1)) → R) :
    rmRightHalf (x + y) = rmRightHalf x + rmRightHalf y := rfl
private lemma rmAppendHalf_add {R : Type*} [Add R] {m : ℕ} (u₁ u₂ v₁ v₂ : Fin (2 ^ m) → R) :
    rmAppendHalf (u₁ + u₂) (v₁ + v₂) = rmAppendHalf u₁ v₁ + rmAppendHalf u₂ v₂ := by
  funext k; dsimp [rmAppendHalf]; rcases (rmEquivHalf m).symm k <;> rfl
private lemma rmAppendHalf_smul {R : Type*} [Mul R] {m : ℕ} (c : R) (u v : Fin (2 ^ m) → R) :
    rmAppendHalf (c • u) (c • v) = c • rmAppendHalf u v := by
  funext k; dsimp [rmAppendHalf]; rcases (rmEquivHalf m).symm k <;> rfl
private lemma rmAppendHalf_zero {R : Type*} [Zero R] {m : ℕ} :
    rmAppendHalf (0 : Fin (2 ^ m) → R) 0 = 0 := by
  funext k; dsimp [rmAppendHalf]; rcases (rmEquivHalf m).symm k <;> rfl

private def rmPlotkinEquiv (θ : ZMod 4 × ZMod 4) (m : ℕ) :
    ((Fin (2 ^ m) → RingTheta θ) × (Fin (2 ^ m) → RingTheta θ)) ≃ₗ[RingTheta θ]
      (Fin (2 ^ (m + 1)) → RingTheta θ) where
  toFun p := rmAppendHalf p.1 (p.1 + p.2)
  invFun x := (rmLeftHalf x, rmRightHalf x - rmLeftHalf x)
  map_add' _ _ := by dsimp; rw [← rmAppendHalf_add]; congr 1; abel
  map_smul' _ _ := by simp [← rmAppendHalf_smul, smul_add]
  left_inv _ := by simp
  right_inv _ := by simp [add_sub_cancel]

private lemma revWord_rmAppendHalf {α : Type*} {m : ℕ} (u v : Fin (2 ^ m) → α) :
    revWord (rmAppendHalf u v) = rmAppendHalf (revWord v) (revWord u) := by
  funext k; obtain ⟨j | j, rfl⟩ := (rmEquivHalf m).surjective k
  · have h : Fin.rev (rmEquivHalf m (.inl j)) = rmEquivHalf m (.inr (Fin.rev j)) := by
      ext; simp [rmEquivHalf, Fin.val_rev]; have := j.isLt; have := Nat.pow_succ 2 m; omega
    simp [revWord_apply, rmAppendHalf, h]
  · have h : Fin.rev (rmEquivHalf m (.inr j)) = rmEquivHalf m (.inl (Fin.rev j)) := by
      ext; simp [rmEquivHalf, Fin.val_rev]; have := j.isLt; have := Nat.pow_succ 2 m; omega
    simp [revWord_apply, rmAppendHalf, h]

private lemma rmAppendHalf_zero_lastVec {R : Type*} [Zero R] {m : ℕ} (z : R) :
    rmAppendHalf (0 : Fin (2 ^ m) → R) (rmLastVec m z) = rmLastVec (m + 1) z := by
  funext k; obtain ⟨j | j, rfl⟩ := (rmEquivHalf m).surjective k
  · have hne : rmEquivHalf m (.inl j) ≠ rmLastCoord (m + 1) := fun h ↦ by
      have := congrArg Fin.val h; simp [rmEquivHalf, rmLastCoord] at this
      have := j.isLt; have := Nat.pow_succ 2 m; omega
    simp [rmAppendHalf, rmLastVec, hne]
  · have heq : (rmEquivHalf m (.inr j) = rmLastCoord (m + 1)) ↔ j = rmLastCoord m := by
      simp only [Fin.ext_iff, rmEquivHalf, rmLastCoord]; dsimp
      have := j.isLt; have := Nat.two_pow_pos m; have := Nat.pow_succ 2 m; omega
    simp [rmAppendHalf, rmLastVec, heq]

private lemma sum_fin_two_pow_succ {m : ℕ} (f : Fin (2 ^ (m + 1)) → ℕ) :
    (∑ k, f k) = (∑ j, f (rmEquivHalf m (.inl j))) + ∑ j, f (rmEquivHalf m (.inr j)) := by
  rw [← Fintype.sum_equiv (rmEquivHalf m) (f ∘ rmEquivHalf m) f (fun _ ↦ rfl),
    Fintype.sum_sum_type]; rfl
private lemma hammingDist_rmSplit {α : Type*} [DecidableEq α] {m : ℕ}
    (x y : Fin (2 ^ (m + 1)) → α) : hammingDist x y =
    hammingDist (rmLeftHalf x) (rmLeftHalf y) + hammingDist (rmRightHalf x) (rmRightHalf y) := by
  simp only [hammingDist, Finset.card_filter]
  exact sum_fin_two_pow_succ (fun k ↦ if x k ≠ y k then 1 else 0)
private lemma gauVecDist_rmSplit (θ : ZMod 4 × ZMod 4) {m : ℕ}
    (x y : Fin (2 ^ (m + 1)) → RingTheta θ) : gauVecDist θ x y =
    gauVecDist θ (rmLeftHalf x) (rmLeftHalf y) + gauVecDist θ (rmRightHalf x) (rmRightHalf y) :=
  sum_fin_two_pow_succ (fun k ↦ gauDist θ (x k) (y k))

/-! ### Recursive Generator Matrix $G_{r, m}$ and Reed–Muller-Type Codes -/

/-- Auxiliary recursive generator matrix $G_{r, m}$ for $0 \le r \le m$. -/
def rmGenMatrixAux (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) :
    (m r : ℕ) → r ≤ m → Matrix (Fin (rmRowCount r m)) (Fin (2 ^ m)) (RingTheta θ)
  | _, 0, _ => Matrix.of fun _ _ ↦ 1
  | m' + 1, r' + 1, h =>
      if hrm : r' = m' then Matrix.of fun i j ↦
        if hi : i.1 < rmRowCount m' (m' + 1) then
          rmGenMatrixAux θ z (m' + 1) m' (Nat.le_succ m') ⟨i.1, hi⟩ j
        else if j = rmLastCoord (m' + 1) then z else 0
      else Matrix.of fun i ↦
        if hi : i.1 < rmRowCount (r' + 1) m' then
          rmAppendHalf ((rmGenMatrixAux θ z m' (r' + 1) (by omega)).row ⟨i.1, hi⟩)
            ((rmGenMatrixAux θ z m' (r' + 1) (by omega)).row ⟨i.1, hi⟩)
        else rmAppendHalf 0 ((rmGenMatrixAux θ z m' r' (by omega)).row
          ⟨i.1 - rmRowCount (r' + 1) m', by
            have _ := i.isLt; have _ := rmRowCount_succ_succ r' m'; omega⟩)
termination_by m r _ => (m, r)

/-- Generator matrix $G_{r, m}$ of the $r$-th order Reed–Muller-type code over `RingTheta θ`
with parameter $z \in \mathcal{R}_\theta$ (`0` when `m < r`). -/
@[expose] def rmGenMatrix (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (r m : ℕ) :
    Matrix (Fin (rmRowCount r m)) (Fin (2 ^ m)) (RingTheta θ) :=
  if h : r ≤ m then rmGenMatrixAux θ z m r h else 0

/-- The $r$-th order Reed–Muller-type linear code $\mathcal{R}(r, m)$ of length $2^m$ over
`RingTheta θ` generated by the rows of `rmGenMatrix θ z r m`. -/
@[expose] def rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (r m : ℕ) :
    LinearCode (RingTheta θ) (Fin (2 ^ m)) := rowSpanCode (rmGenMatrix θ z r m)

/-- The DNA code $\mathscr{C}_{DNA} = \phi(\mathcal{R}(r, m))$ in $\Sigma_{DNA}^{2 \cdot 2^m}$
obtained as the Generalized Gau Map image of `rmCode θ z r m`. -/
@[expose] def rmDnaCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (r m : ℕ) :
    Set (Fin (2 * 2 ^ m) → DnaBase) :=
  gauVec θ '' (rmCode θ z r m : Set (Fin (2 ^ m) → RingTheta θ))

theorem rmGenMatrix_def (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (r m : ℕ) :
    rmGenMatrix θ z r m = if h : r ≤ m then rmGenMatrixAux θ z m r h else 0 := rfl
theorem rmCode_def (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (r m : ℕ) :
    rmCode θ z r m = rowSpanCode (rmGenMatrix θ z r m) := rfl
theorem rmDnaCode_def (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (r m : ℕ) :
    rmDnaCode θ z r m = gauVec θ '' (rmCode θ z r m : Set (Fin (2 ^ m) → RingTheta θ)) := rfl
@[simp] theorem rmGenMatrix_zero_left (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (m : ℕ) :
    rmGenMatrix θ z 0 m = Matrix.of fun _ _ ↦ 1 := by simp [rmGenMatrix_def, rmGenMatrixAux]
theorem rmGenMatrix_self_succ (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (m : ℕ) :
    rmGenMatrix θ z (m + 1) (m + 1) = Matrix.of fun i j ↦
      if hi : i.1 < rmRowCount m (m + 1) then rmGenMatrix θ z m (m + 1) ⟨i.1, hi⟩ j
      else if j = rmLastCoord (m + 1) then z else 0 := by simp [rmGenMatrix_def, rmGenMatrixAux]

private lemma row_rmGenMatrix_succ_succ_of_lt (θ : ZMod 4 × ZMod 4) (z : RingTheta θ)
    {r m : ℕ} (h : r < m) (i : Fin (rmRowCount (r + 1) (m + 1))) :
    (rmGenMatrix θ z (r + 1) (m + 1)).row i =
      if hi : i.1 < rmRowCount (r + 1) m then
        (rmPlotkinEquiv θ m) (((rmGenMatrix θ z (r + 1) m).row ⟨i.1, hi⟩), 0)
      else (rmPlotkinEquiv θ m) (0, (rmGenMatrix θ z r m).row ⟨i.1 - rmRowCount (r + 1) m, by
        have _ := i.isLt; have _ := rmRowCount_succ_succ r m; omega⟩) := by
  funext j; simp only [rmGenMatrix_def, show r + 1 ≤ m + 1 by omega, show r + 1 ≤ m by omega,
    show r ≤ m by omega, ↓reduceDIte]
  rw [rmGenMatrixAux]; simp only [show r ≠ m by omega, ↓reduceDIte, Matrix.row_apply, of_apply]
  split_ifs with hi <;> simp [rmPlotkinEquiv]

/-! ### Submodule Decomposition of `rmCode` -/

theorem mem_rmCode_zero_iff (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (m : ℕ)
    (x : Fin (2 ^ m) → RingTheta θ) :
    x ∈ rmCode θ z 0 m ↔ ∃ c : RingTheta θ, c • constVec 1 = x := by
  rw [rmCode_def, rowSpanCode_eq_span_rows, rmGenMatrix_zero_left]
  have hrange : Set.range (Matrix.of fun (_ : Fin (rmRowCount 0 m)) (_ : Fin (2 ^ m)) ↦
      (1 : RingTheta θ)).row = {constVec 1} := by
    ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, rmRowCount_pos 0 m⟩, h.symm⟩⟩
  rw [hrange, Submodule.mem_span_singleton]

private lemma rmCode_succ_succ_eq_map (θ : ZMod 4 × ZMod 4) (z : RingTheta θ)
    {r m : ℕ} (h : r < m) : rmCode θ z (r + 1) (m + 1) =
      ((rmCode θ z (r + 1) m).prod (rmCode θ z r m)).map (rmPlotkinEquiv θ m).toLinearMap := by
  apply le_antisymm
  · rw [rmCode_def, rowSpanCode_eq_span_rows, Submodule.span_le]; rintro w ⟨i, rfl⟩
    rw [row_rmGenMatrix_succ_succ_of_lt θ z h i]; split_ifs with hi
    · exact Submodule.mem_map_of_mem ⟨row_mem_rowSpanCode _ _, (rmCode θ z r m).zero_mem⟩
    · exact Submodule.mem_map_of_mem ⟨(rmCode θ z (r + 1) m).zero_mem, row_mem_rowSpanCode _ _⟩
  · rw [Submodule.map_le_iff_le_comap]; rintro ⟨u, v⟩ ⟨hu, hv⟩
    change (rmPlotkinEquiv θ m) (u, v) ∈ rmCode θ z (r + 1) (m + 1)
    rw [show (rmPlotkinEquiv θ m) (u, v) =
      (rmPlotkinEquiv θ m) (u, 0) + (rmPlotkinEquiv θ m) (0, v) by rw [← map_add]; simp]
    refine (rmCode θ z (r + 1) (m + 1)).add_mem ?_ ?_
    · refine (?_ : rmCode θ z (r + 1) m ≤ (rmCode θ z (r + 1) (m + 1)).comap
        ((rmPlotkinEquiv θ m).toLinearMap.comp (LinearMap.inl _ _ _))) hu
      rw [rmCode_def, rowSpanCode_eq_span_rows, Submodule.span_le]; rintro w ⟨i₀, rfl⟩
      have hrow := row_rmGenMatrix_succ_succ_of_lt θ z h
        ⟨i₀.1, by rw [rmRowCount_succ_succ]; have := i₀.isLt; omega⟩
      simp only [i₀.isLt, ↓reduceDIte] at hrow
      rw [SetLike.mem_coe, Submodule.mem_comap]; dsimp; exact hrow ▸ row_mem_rowSpanCode _ _
    · refine (?_ : rmCode θ z r m ≤ (rmCode θ z (r + 1) (m + 1)).comap
        ((rmPlotkinEquiv θ m).toLinearMap.comp (LinearMap.inr _ _ _))) hv
      rw [rmCode_def, rowSpanCode_eq_span_rows, Submodule.span_le]; rintro w ⟨i₁, rfl⟩
      have hrow := row_rmGenMatrix_succ_succ_of_lt θ z h
        ⟨rmRowCount (r + 1) m + i₁.1, by rw [rmRowCount_succ_succ]; have := i₁.isLt; omega⟩
      simp only [show ¬ rmRowCount (r + 1) m + i₁.1 < rmRowCount (r + 1) m by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left] at hrow
      rw [SetLike.mem_coe, Submodule.mem_comap]; dsimp; exact hrow ▸ row_mem_rowSpanCode _ _

private lemma mem_rmCode_succ_succ_of_lt (θ : ZMod 4 × ZMod 4) (z : RingTheta θ)
    {r m : ℕ} (h : r < m) (x : Fin (2 ^ (m + 1)) → RingTheta θ) :
    x ∈ rmCode θ z (r + 1) (m + 1) ↔
      rmLeftHalf x ∈ rmCode θ z (r + 1) m ∧ rmRightHalf x - rmLeftHalf x ∈ rmCode θ z r m := by
  rw [rmCode_succ_succ_eq_map θ z h, Submodule.mem_map]
  exact ⟨fun ⟨⟨_, _⟩, hp, heq⟩ ↦ by subst heq; simpa [rmPlotkinEquiv] using hp,
    fun hmem ↦ ⟨(rmPlotkinEquiv θ m).symm x, hmem, (rmPlotkinEquiv θ m).apply_symm_apply x⟩⟩

private lemma lastVec_mem_rmCode_self_succ (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (m : ℕ) :
    rmLastVec (m + 1) z ∈ rmCode θ z (m + 1) (m + 1) := by
  have hp := rmRowCount_pred_add_one (Nat.succ_pos m)
  let idx : Fin (rmRowCount (m + 1) (m + 1)) :=
    ⟨rmRowCount m (m + 1), by simpa using Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hp⟩
  have hrow : (rmGenMatrix θ z (m + 1) (m + 1)).row idx = rmLastVec (m + 1) z := by
    funext j; rw [rmGenMatrix_self_succ]; simp [Matrix.row_apply, rmLastVec, idx]
  exact hrow ▸ row_mem_rowSpanCode (rmGenMatrix θ z (m + 1) (m + 1)) idx

private lemma rmCode_self_succ_eq_sup (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (m : ℕ) :
    rmCode θ z (m + 1) (m + 1) =
      rmCode θ z m (m + 1) ⊔ Submodule.span (RingTheta θ) {rmLastVec (m + 1) z} := by
  apply le_antisymm
  · rw [rmCode_def, rowSpanCode_eq_span_rows, Submodule.span_le]; rintro w ⟨i, rfl⟩
    have hrow : (rmGenMatrix θ z (m + 1) (m + 1)).row i =
        if hi : i.1 < rmRowCount m (m + 1) then (rmGenMatrix θ z m (m + 1)).row ⟨i.1, hi⟩
        else rmLastVec (m + 1) z := by
      funext j; rw [rmGenMatrix_self_succ]
      by_cases hi : i.1 < rmRowCount m (m + 1) <;> simp [Matrix.row_apply, rmLastVec, hi]
    rw [hrow]; split_ifs with hi
    · exact Submodule.mem_sup_left (row_mem_rowSpanCode (rmGenMatrix θ z m (m + 1)) ⟨i.1, hi⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  · refine sup_le ?_ (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (lastVec_mem_rmCode_self_succ θ z m)))
    rw [rmCode_def, rowSpanCode_eq_span_rows, Submodule.span_le]; rintro w ⟨i₀, rfl⟩
    have hi : i₀.1 < rmRowCount (m + 1) (m + 1) := by
      have hp := rmRowCount_pred_add_one (Nat.succ_pos m); have := i₀.isLt; dsimp at hp; omega
    have hrow : (rmGenMatrix θ z (m + 1) (m + 1)).row ⟨i₀.1, hi⟩ =
        (rmGenMatrix θ z m (m + 1)).row i₀ := by
      funext j; rw [rmGenMatrix_self_succ]; simp [Matrix.row_apply, i₀.isLt]
    exact hrow ▸ row_mem_rowSpanCode (rmGenMatrix θ z (m + 1) (m + 1)) ⟨i₀.1, hi⟩

private lemma mem_rmCode_one_one_iff (θ : ZMod 4 × ZMod 4) (z : RingTheta θ)
    (x : Fin (2 ^ 1) → RingTheta θ) : x ∈ rmCode θ z 1 1 ↔
      x ⟨1, by decide⟩ - x ⟨0, by decide⟩ ∈ Ideal.span ({z} : Set (RingTheta θ)) := by
  rw [rmCode_self_succ_eq_sup, Submodule.mem_sup]; constructor
  · rintro ⟨y, hy, w, hw, rfl⟩; obtain ⟨c, rfl⟩ := (mem_rmCode_zero_iff θ z 1 y).mp hy
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [rmLastVec, rmLastCoord, Ideal.mem_span_singleton, mul_comm]
  · intro hx; obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hx
    refine ⟨x ⟨0, by decide⟩ • constVec 1,
      (mem_rmCode_zero_iff θ z 1 _).mpr ⟨x ⟨0, by decide⟩, rfl⟩,
      d • rmLastVec 1 z, Submodule.mem_span_singleton.mpr ⟨d, rfl⟩, ?_⟩
    funext ⟨j, hj⟩; interval_cases j
    · simp [rmLastVec, rmLastCoord]
    · simp only [Pi.add_apply, Pi.smul_apply, constVec_apply_eq, smul_eq_mul, mul_one, rmLastVec,
        show (⟨1, hj⟩ : Fin (2 ^ 1)) = rmLastCoord 1 from rfl, ↓reduceIte]
      rw [mul_comm d z, ← hd]; abel

theorem rmCode_le_succ (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) :
    ∀ {m r : ℕ}, r + 1 ≤ m → rmCode θ z r m ≤ rmCode θ z (r + 1) m
  | 0, _, h => by omega
  | m' + 1, r, h => by
      by_cases hrm : r = m'
      · subst hrm; rw [rmCode_self_succ_eq_sup]; exact le_sup_left
      · have hlt : r < m' := by omega
        cases r with
        | zero =>
          intro x hx; obtain ⟨c, rfl⟩ := (mem_rmCode_zero_iff θ z (m' + 1) x).mp hx
          rw [mem_rmCode_succ_succ_of_lt θ z hlt]
          have hl : rmLeftHalf (c • (constVec 1 : Fin (2 ^ (m' + 1)) → RingTheta θ)) =
              c • constVec 1 := rfl
          have hr : rmRightHalf (c • (constVec 1 : Fin (2 ^ (m' + 1)) → RingTheta θ)) =
              c • constVec 1 := rfl
          rw [hl, hr, sub_self]
          exact ⟨rmCode_le_succ θ z (by omega) ((mem_rmCode_zero_iff θ z m' _).mpr ⟨c, rfl⟩),
            (rmCode θ z 0 m').zero_mem⟩
        | succ r' =>
          intro x hx; rw [mem_rmCode_succ_succ_of_lt θ z (by omega)] at hx
          exact (mem_rmCode_succ_succ_of_lt θ z hlt _).mpr
            ⟨rmCode_le_succ θ z (by omega) hx.1, rmCode_le_succ θ z (by omega) hx.2⟩

theorem rmCode_mono (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r₁ r₂ m : ℕ}
    (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ m) : rmCode θ z r₁ m ≤ rmCode θ z r₂ m := by
  induction h₁₂ with
  | refl => exact le_rfl
  | @step k _ ih => exact (ih (Nat.le_of_succ_le h₂)).trans (rmCode_le_succ θ z h₂)

private lemma mem_rmCode_self_succ_succ_iff (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) (m : ℕ)
    (x : Fin (2 ^ (m + 2)) → RingTheta θ) : x ∈ rmCode θ z (m + 2) (m + 2) ↔
      rmLeftHalf x ∈ rmCode θ z (m + 1) (m + 1) ∧ rmRightHalf x ∈ rmCode θ z (m + 1) (m + 1) := by
  have hlt : m < m + 1 := Nat.lt_succ_self m
  rw [rmCode_self_succ_eq_sup, Submodule.mem_sup]; constructor
  · rintro ⟨y, hy, w, hw, rfl⟩; rw [mem_rmCode_succ_succ_of_lt θ z hlt] at hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [← rmAppendHalf_zero_lastVec (m := m + 1) z, ← rmAppendHalf_smul, smul_zero]
    simp only [rmLeftHalf_add, rmRightHalf_add, rmLeftHalf_appendHalf, rmRightHalf_appendHalf,
      add_zero]
    rw [show rmRightHalf y = rmLeftHalf y + (rmRightHalf y - rmLeftHalf y) by abel]
    exact ⟨hy.1, (rmCode θ z (m + 1) (m + 1)).add_mem
      ((rmCode θ z (m + 1) (m + 1)).add_mem hy.1 (rmCode_le_succ θ z le_rfl hy.2))
      ((rmCode θ z (m + 1) (m + 1)).smul_mem c (lastVec_mem_rmCode_self_succ θ z m))⟩
  · rintro ⟨hu, hv⟩
    obtain ⟨d₀, hd₀, w₀, hw₀, hd_eq⟩ := Submodule.mem_sup.mp
      ((rmCode_self_succ_eq_sup θ z m) ▸ (rmCode θ z (m + 1) (m + 1)).sub_mem hv hu)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw₀
    refine ⟨rmAppendHalf (rmLeftHalf x) (rmLeftHalf x + d₀),
      (mem_rmCode_succ_succ_of_lt θ z hlt _).mpr ⟨by simpa using hu, by simpa using hd₀⟩,
      c • rmLastVec (m + 2) z, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, ?_⟩
    rw [← rmAppendHalf_zero_lastVec (m := m + 1) z, ← rmAppendHalf_smul, smul_zero,
      ← rmAppendHalf_add, add_zero, add_assoc, hd_eq, add_sub_cancel, rmAppendHalf_left_right]

/-! ### Reverse, Complement, and Reverse-Complement Closure -/

theorem constVec_one_mem_rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hrm : r ≤ m) : constVec 1 ∈ rmCode θ z r m :=
  rmCode_mono θ z (Nat.zero_le r) hrm ((mem_rmCode_zero_iff θ z m _).mpr ⟨1, one_smul _ _⟩)

theorem constVec_two_add_two_w_mem_rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hrm : r ≤ m) : constVec (2 + 2 * wElem θ) ∈ rmCode θ z r m :=
  (show (constVec (2 + 2 * wElem θ) : Fin (2 ^ m) → RingTheta θ) =
      (2 + 2 * wElem θ) • constVec 1 by funext j; simp) ▸
    (rmCode θ z r m).smul_mem _ (constVec_one_mem_rmCode θ z hrm)

theorem revWord_mem_rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) :
    ∀ {m r : ℕ}, r ≤ m → ∀ {x : Fin (2 ^ m) → RingTheta θ},
      x ∈ rmCode θ z r m → revWord x ∈ rmCode θ z r m
  | m, 0, _, x, hx => by
      obtain ⟨c, rfl⟩ := (mem_rmCode_zero_iff θ z m x).mp hx
      exact (show revWord (c • (constVec 1 : Fin (2 ^ m) → RingTheta θ)) = c • constVec 1 by
        funext j; simp) ▸ (mem_rmCode_zero_iff θ z m _).mpr ⟨c, rfl⟩
  | 1, 1, _, x, hx => by
      rw [mem_rmCode_one_one_iff] at hx ⊢
      simp only [revWord_apply, show Fin.rev (⟨0, by decide⟩ : Fin (2 ^ 1)) = ⟨1, by decide⟩ by
        decide, show Fin.rev (⟨1, by decide⟩ : Fin (2 ^ 1)) = ⟨0, by decide⟩ by decide]
      exact (show x ⟨0, by decide⟩ - x ⟨1, by decide⟩ = -(x ⟨1, by decide⟩ - x ⟨0, by decide⟩) by
        abel) ▸ (Ideal.span ({z} : Set (RingTheta θ))).neg_mem hx
  | 1, _ + 2, h, _, _ => by omega
  | m' + 2, r' + 1, h, x, hx => by
      by_cases hrm : r' = m' + 1
      · subst hrm; rw [mem_rmCode_self_succ_succ_iff] at hx
        rw [← rmAppendHalf_left_right x, revWord_rmAppendHalf, mem_rmCode_self_succ_succ_iff]
        simpa using ⟨revWord_mem_rmCode θ z le_rfl hx.2, revWord_mem_rmCode θ z le_rfl hx.1⟩
      · have hlt : r' < m' + 1 := by omega
        rw [mem_rmCode_succ_succ_of_lt θ z hlt] at hx
        set u := rmLeftHalf x; set v := rmRightHalf x - rmLeftHalf x
        rw [show x = rmAppendHalf u (u + v) by dsimp [u, v]; simp [add_sub_cancel],
          revWord_rmAppendHalf, mem_rmCode_succ_succ_of_lt θ z hlt]
        simp only [rmLeftHalf_appendHalf, rmRightHalf_appendHalf]
        have hu' := revWord_mem_rmCode θ z (by omega) hx.1
        have hv' := revWord_mem_rmCode θ z (by omega) hx.2
        change revWord u + revWord v ∈ _ ∧ revWord u - (revWord u + revWord v) ∈ _
        rw [show revWord u - (revWord u + revWord v) = -revWord v by abel]
        exact ⟨(rmCode θ z (r' + 1) (m' + 1)).add_mem hu' (rmCode_le_succ θ z (by omega) hv'),
          (rmCode θ z r' (m' + 1)).neg_mem hv'⟩

theorem gauVecInv_revWord_gauVec_row_rmGenMatrix_mem (θ : ZMod 4 × ZMod 4) (z : RingTheta θ)
    {r m : ℕ} (hrm : r ≤ m) (i : Fin (rmRowCount r m)) :
    gauVecInv θ (revWord (gauVec θ ((rmGenMatrix θ z r m).row i))) ∈ rmCode θ z r m := by
  rw [revWord_gauVec, gauVecInv_gauVec]
  exact (rmCode θ z r m).smul_mem 3
    (revWord_mem_rmCode θ z hrm (row_mem_rowSpanCode (rmGenMatrix θ z r m) i))

private lemma rmDnaCode_props (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m) :
    Nat.card (rmDnaCode θ z r m) = Nat.card (rmCode θ z r m) ∧
    IsReversibleDnaCode (rmDnaCode θ z r m) ∧ IsComplementDnaCode (rmDnaCode θ z r m) ∧
    IsReversibleComplementDnaCode (rmDnaCode θ z r m) ∧
    ∀ x ∈ rmCode θ z r m, ∀ y ∈ rmCode θ z r m,
      hammingDist (gauVec θ x) (gauVec θ y) = gauVecDist θ x y :=
  dnaCode_properties_of_rowSpanCode (rmGenMatrix θ z r m)
    (gauVecInv_revWord_gauVec_row_rmGenMatrix_mem θ z hrm)
    (constVec_two_add_two_w_mem_rmCode θ z hrm)

/-- `rmDnaCode θ z r m` satisfies the reverse constraint for all `θ`, `z`, and `r ≤ m`. -/
theorem isReversibleDnaCode_rmDnaCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hrm : r ≤ m) : IsReversibleDnaCode (rmDnaCode θ z r m) := (rmDnaCode_props θ z hrm).2.1

/-- `rmDnaCode θ z r m` satisfies the complement constraint for all `θ`, `z`, and `r ≤ m`. -/
theorem isComplementDnaCode_rmDnaCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hrm : r ≤ m) : IsComplementDnaCode (rmDnaCode θ z r m) := (rmDnaCode_props θ z hrm).2.2.1

/-- `rmDnaCode θ z r m` satisfies the reverse-complement constraint for all `θ`, `z`, `r ≤ m`. -/
theorem isReversibleComplementDnaCode_rmDnaCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ)
    {r m : ℕ} (hrm : r ≤ m) : IsReversibleComplementDnaCode (rmDnaCode θ z r m) :=
  (rmDnaCode_props θ z hrm).2.2.2.1

/-! ### Exact Codeword Cardinality -/

/-- Exact cardinality `16 ^ (b - a) * |⟨z⟩| ^ a` of `rmCode θ z r m` for all `θ`, `z`, `r ≤ m`. -/
theorem natCard_rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) :
    ∀ {m r : ℕ}, r ≤ m → Nat.card (rmCode θ z r m) =
      16 ^ (rmRowCount r m - rmZRowCount r m) *
        Nat.card (Ideal.span ({z} : Set (RingTheta θ))) ^ rmZRowCount r m
  | m, 0, _ => by
      simp only [rmRowCount_zero, rmZRowCount_zero, Nat.sub_zero, pow_one, pow_zero, mul_one]
      let e : RingTheta θ ≃ rmCode θ z 0 m :=
        { toFun := fun c ↦ ⟨c • constVec 1, (mem_rmCode_zero_iff θ z m _).mpr ⟨c, rfl⟩⟩
          invFun := fun x ↦ x.1 ⟨0, Nat.two_pow_pos m⟩, left_inv := fun c ↦ by simp
          right_inv := fun ⟨x, hx⟩ ↦ by
            obtain ⟨c, rfl⟩ := (mem_rmCode_zero_iff θ z m x).mp hx
            apply Subtype.ext; funext j; simp }
      rw [Nat.card_congr e.symm, natCard_ringTheta]
  | 1, 1, _ => by
      rw [show rmRowCount 1 1 = 2 by decide, show rmZRowCount 1 1 = 1 by decide]
      simp only [Nat.reduceSub, pow_one]
      let e : RingTheta θ × Ideal.span ({z} : Set (RingTheta θ)) ≃ rmCode θ z 1 1 :=
        { toFun := fun ⟨c, d⟩ ↦ ⟨fun j ↦ if j.1 = 0 then c else c + d.1, by
            rw [mem_rmCode_one_one_iff]; simp [d.2]⟩
          invFun := fun x ↦ (x.1 ⟨0, by decide⟩,
            ⟨x.1 ⟨1, by decide⟩ - x.1 ⟨0, by decide⟩, (mem_rmCode_one_one_iff θ z x.1).mp x.2⟩)
          left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
          right_inv := fun ⟨_, _⟩ ↦ by
            apply Subtype.ext; funext ⟨j, hj⟩; interval_cases j <;> simp }
      rw [Nat.card_congr e.symm, Nat.card_prod, natCard_ringTheta]
  | 1, _ + 2, h => by omega
  | m' + 2, r' + 1, h => by
      by_cases hrm : r' = m' + 1
      · subst hrm
        let e : rmCode θ z (m' + 1) (m' + 1) × rmCode θ z (m' + 1) (m' + 1) ≃
            rmCode θ z (m' + 2) (m' + 2) :=
          { toFun := fun p ↦ ⟨rmAppendHalf p.1.1 p.2.1,
              (mem_rmCode_self_succ_succ_iff θ z m' _).mpr ⟨by simp [p.1.2], by simp [p.2.2]⟩⟩
            invFun := fun x ↦
              (⟨rmLeftHalf x.1, ((mem_rmCode_self_succ_succ_iff θ z m' x.1).mp x.2).1⟩,
               ⟨rmRightHalf x.1, ((mem_rmCode_self_succ_succ_iff θ z m' x.1).mp x.2).2⟩)
            left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
            right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (rmAppendHalf_left_right _) }
        rw [Nat.card_congr e.symm, Nat.card_prod, natCard_rmCode θ z (le_rfl : m' + 1 ≤ m' + 1)]
        simp only [rmRowCount_self, rmZRowCount_succ_succ, mul_mul_mul_comm, ← pow_add]
        have := Nat.pow_succ 2 m'; have := Nat.pow_succ 2 (m' + 1); congr 2 <;> omega
      · have hlt : r' < m' + 1 := by omega
        have hb : rmRowCount (r' + 1) (m' + 2) =
            rmRowCount (r' + 1) (m' + 1) + rmRowCount r' (m' + 1) :=
          rmRowCount_succ_succ r' (m' + 1)
        have ha : rmZRowCount (r' + 1) (m' + 2) =
            rmZRowCount (r' + 1) (m' + 1) + rmZRowCount r' (m' + 1) :=
          rmZRowCount_add_split r' (Nat.succ_pos m')
        have := rmZRowCount_le_rmRowCount (r' + 1) (m' + 1)
        have := rmZRowCount_le_rmRowCount r' (m' + 1)
        rw [rmCode_succ_succ_eq_map θ z hlt,
          Nat.card_congr ((rmPlotkinEquiv θ (m' + 1)).submoduleMap _).toEquiv.symm,
          Nat.card_congr (Submodule.prodEquiv _ _).toEquiv, Nat.card_prod,
          natCard_rmCode θ z (by omega), natCard_rmCode θ z (by omega),
          mul_mul_mul_comm, ← pow_add, ← pow_add, hb, ha]; congr 2; omega

/-- Exact cardinality `16 ^ (b - a) * |⟨z⟩| ^ a` of `rmDnaCode θ z r m` for `r ≤ m`. -/
theorem natCard_rmDnaCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m) :
    Nat.card (rmDnaCode θ z r m) = 16 ^ (rmRowCount r m - rmZRowCount r m) *
      Nat.card (Ideal.span ({z} : Set (RingTheta θ))) ^ rmZRowCount r m :=
  (rmDnaCode_props θ z hrm).1.trans (natCard_rmCode θ z hrm)

/-! ### Exact Minimum Generalized Gau and Hamming Distance -/

private lemma hammingDist_zero_rmCode_ge (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) :
    ∀ {m r : ℕ}, r ≤ m → ∀ {x : Fin (2 ^ m) → RingTheta θ},
      x ∈ rmCode θ z r m → x ≠ 0 → 2 ^ (m - r) ≤ hammingDist x 0
  | m, 0, _, x, hx, hne => by
      obtain ⟨c, rfl⟩ := (mem_rmCode_zero_iff θ z m x).mp hx
      simp [hammingDist, show c ≠ 0 from fun h0 ↦ hne (by simp [h0])]
  | m' + 1, r' + 1, h, x, hx, hne => by
      by_cases hrm : r' = m'
      · subst hrm; simpa using Nat.succ_le_of_lt (hammingDist_pos.mpr hne)
      · have hlt : r' < m' := by omega
        rw [mem_rmCode_succ_succ_of_lt θ z hlt] at hx
        set u := rmLeftHalf x; set v := rmRightHalf x - rmLeftHalf x
        have hr : rmRightHalf x = u + v := by dsimp [u, v]; abel
        rw [show hammingDist x 0 = hammingDist u 0 + hammingDist (u + v) 0 by
          rw [hammingDist_rmSplit x 0, hr]; rfl]
        by_cases hv0 : v = 0
        · have hu0 : u ≠ 0 := fun hu0 ↦ hne (by
            rw [← rmAppendHalf_left_right x, hr, show rmLeftHalf x = 0 from hu0,
              hu0, hv0, add_zero, rmAppendHalf_zero])
          have := hammingDist_zero_rmCode_ge θ z (by omega) hx.1 hu0
          have : 2 ^ ((m' + 1) - (r' + 1)) = 2 * 2 ^ (m' - (r' + 1)) := by
            rw [show (m' + 1) - (r' + 1) = (m' - (r' + 1)) + 1 by omega, Nat.pow_succ, mul_comm]
          rw [hv0, add_zero]; omega
        · have := hammingDist_zero_rmCode_ge θ z (by omega) hx.2 hv0
          have : hammingDist v 0 = hammingDist u (u + v) := by
            simp only [hammingDist]; congr 1; ext j; simp
          have htri := hammingDist_triangle u 0 (u + v)
          rw [hammingDist_comm 0 (u + v)] at htri
          rw [show (m' + 1) - (r' + 1) = m' - r' by omega]; omega

theorem hammingDist_rmCode_ge (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m)
    {x y : Fin (2 ^ m) → RingTheta θ} (hx : x ∈ rmCode θ z r m) (hy : y ∈ rmCode θ z r m)
    (hxy : x ≠ y) : 2 ^ (m - r) ≤ hammingDist x y :=
  (show hammingDist (x - y) 0 = hammingDist x y by
    simp only [hammingDist]; congr 1; ext j; simp [sub_eq_zero]) ▸
    hammingDist_zero_rmCode_ge θ z hrm ((rmCode θ z r m).sub_mem hx hy) (sub_ne_zero.mpr hxy)

theorem hammingDist_le_gauVecDist (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (x y : Fin n → RingTheta θ) : hammingDist x y ≤ gauVecDist θ x y := by
  classical
  rw [hammingDist, Finset.card_filter, gauVecDist_apply_eq]; refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hne
  · exact Nat.pos_of_ne_zero (mt (gauDist_eq_zero_iff θ (x j) (y j)).mp hne)
  · exact Nat.zero_le _

theorem two_pow_le_gauVecDist_rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hrm : r ≤ m) {x y : Fin (2 ^ m) → RingTheta θ}
    (hx : x ∈ rmCode θ z r m) (hy : y ∈ rmCode θ z r m) (hxy : x ≠ y) :
    2 ^ (m - r) ≤ gauVecDist θ x y :=
  (hammingDist_rmCode_ge θ z hrm hx hy hxy).trans (hammingDist_le_gauVecDist θ x y)

private lemma two_mul_coord {θ : ZMod 4 × ZMod 4} (z : RingTheta θ) :
    ((2 * z).re, (2 * z).im) = (2 * z.re, 2 * z.im) := by ext <;> simp [mul_comm]
private lemma gauDist_one_add_w_zero (θ : ZMod 4 × ZMod 4) : gauDist θ (1 + wElem θ) 0 = 1 := by
  rw [gauDist_apply_eq, show (1 + wElem θ).re = 1 by simp [wElem_def],
    show (1 + wElem θ).im = 1 by simp [wElem_def], ringTheta_zero_re, ringTheta_zero_im]; decide
private lemma two_mul_eq_zero_iff_mem {θ : ZMod 4 × ZMod 4} (z : RingTheta θ) :
    2 * z = 0 ↔ z ∈ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ)) := by
  have h : ∀ a b : ZMod 4, (2 * a, 2 * b) = (0, 0) ↔
      (a, b) ∈ ({(0, 0), (2, 0), (0, 2), (2, 2)} : Set (ZMod 4 × ZMod 4)) := by decide
  rw [QuadraticAlgebra.ext_iff, ringTheta_zero_re, ringTheta_zero_im, ← Prod.mk.injEq,
    two_mul_coord, h z.re z.im]
  simp [QuadraticAlgebra.ext_iff, Prod.ext_iff, wElem_def]
private lemma gauDist_eq_two_of_two_mul_sub_eq_zero (θ : ZMod 4 × ZMod 4)
    {a b : RingTheta θ} (hab : a ≠ b) (h2 : 2 * (a - b) = 0) : gauDist θ a b = 2 := by
  have hdec : ∀ p q : ZMod 4 × ZMod 4, p ≠ q → (2 * (p.1 - q.1), 2 * (p.2 - q.2)) = (0, 0) →
      (let px := gauCoordToIdx p; let py := gauCoordToIdx q
       min 1 ((px.1 + 3 * py.1 : Fin 4).1) + min 1 ((px.2 + 3 * py.2 : Fin 4).1)) = 2 := by decide
  have hc := two_mul_coord (a - b); rw [h2] at hc
  exact hdec (a.re, a.im) (b.re, b.im)
    (fun h ↦ hab (QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))) hc.symm
private lemma exists_gauDist_eq_one_of_two_mul_ne_zero (θ : ZMod 4 × ZMod 4)
    {z : RingTheta θ} (hz : 2 * z ≠ 0) : ∃ c : RingTheta θ, gauDist θ c (c + z) = 1 := by
  have hdec : ∀ d : ZMod 4 × ZMod 4, (2 * d.1, 2 * d.2) ≠ (0, 0) → ∃ p : ZMod 4 × ZMod 4,
      (let px := gauCoordToIdx p; let py := gauCoordToIdx (p + d)
       min 1 ((px.1 + 3 * py.1 : Fin 4).1) + min 1 ((px.2 + 3 * py.2 : Fin 4).1)) = 1 := by decide
  obtain ⟨p, hp⟩ := hdec (z.re, z.im) (fun h0 ↦ hz <| by
    have hc := two_mul_coord z; rw [h0] at hc
    exact QuadraticAlgebra.ext (congrArg Prod.fst hc) (congrArg Prod.snd hc))
  exact ⟨⟨p.1, p.2⟩, by rw [gauDist_apply_eq]; exact hp⟩
private def rmUnitVec {θ : ZMod 4 × ZMod 4} : (m r : ℕ) → Fin (2 ^ m) → RingTheta θ
  | _, 0 => constVec 1
  | 0, _ + 1 => constVec 1
  | m' + 1, r' + 1 => rmAppendHalf 0 (rmUnitVec m' r')
private lemma rmUnitVec_mem_and_gauDist (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) :
    ∀ {m r : ℕ}, (r < m ∨ r = 0) → rmUnitVec (θ := θ) m r ∈ rmCode θ z r m ∧
      gauVecDist θ ((1 + wElem θ) • rmUnitVec (θ := θ) m r) 0 = 2 ^ (m - r)
  | m, 0, _ => ⟨by simpa [rmUnitVec] using constVec_one_mem_rmCode θ z (Nat.zero_le m), by
      rw [gauVecDist_apply_eq]; simp [rmUnitVec, gauDist_one_add_w_zero]⟩
  | 0, _ + 1, h => by omega
  | m' + 1, r' + 1, h => by
      have hlt : r' < m' := by omega
      obtain ⟨hmem, hdist⟩ := rmUnitVec_mem_and_gauDist θ z (.inl hlt)
      refine ⟨(mem_rmCode_succ_succ_of_lt θ z hlt _).mpr
        ⟨by simp [rmUnitVec], by simpa [rmUnitVec] using hmem⟩, ?_⟩
      have hz0 : rmLeftHalf (0 : Fin (2 ^ (m' + 1)) → RingTheta θ) = 0 := rfl
      have hz1 : rmRightHalf (0 : Fin (2 ^ (m' + 1)) → RingTheta θ) = 0 := rfl
      rw [show (1 + wElem θ) • rmUnitVec (θ := θ) (m' + 1) (r' + 1) =
          rmAppendHalf 0 ((1 + wElem θ) • rmUnitVec (θ := θ) m' r') by
        simp [rmUnitVec, ← rmAppendHalf_smul], gauVecDist_rmSplit, rmLeftHalf_appendHalf,
        rmRightHalf_appendHalf, hz0, hz1, gauVecDist_self, zero_add, hdist]; congr 1; omega
private lemma two_le_gauVecDist_rmCode_self (θ : ZMod 4 × ZMod 4) {z : RingTheta θ}
    (hz : 2 * z = 0) : ∀ {m : ℕ}, 1 ≤ m → ∀ {x y : Fin (2 ^ m) → RingTheta θ},
      x ∈ rmCode θ z m m → y ∈ rmCode θ z m m → x ≠ y → 2 ≤ gauVecDist θ x y
  | 0, hm, _, _, _, _, _ => by omega
  | 1, _, x, y, hx, hy, hxy => by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
        ((mem_rmCode_one_one_iff θ z (x - y)).mp ((rmCode θ z 1 1).sub_mem hx hy))
      let i0 : Fin (2 ^ 1) := ⟨0, by decide⟩; let i1 : Fin (2 ^ 1) := ⟨1, by decide⟩
      have h2d : 2 * ((x i1 - y i1) - (x i0 - y i0)) = 0 := by
        change 2 * ((x - y) i1 - (x - y) i0) = 0; rw [hc, ← mul_assoc, hz, zero_mul]
      have hsum : gauVecDist θ x y = gauDist θ (x i0) (y i0) + gauDist θ (x i1) (y i1) := by
        rw [gauVecDist_apply_eq]; exact Fin.sum_univ_two (fun i ↦ gauDist θ (x i) (y i))
      rw [hsum]; by_cases h0 : x i0 = y i0
      · have h1 : x i1 ≠ y i1 := fun h1 ↦ hxy
          (by funext ⟨j, hj⟩; interval_cases j <;> [exact h0; exact h1])
        rw [h0, sub_self, sub_zero] at h2d
        rw [gauDist_eq_two_of_two_mul_sub_eq_zero θ h1 h2d]; omega
      · by_cases h1 : x i1 = y i1
        · rw [h1, sub_self, zero_sub, mul_neg, neg_eq_zero] at h2d
          rw [gauDist_eq_two_of_two_mul_sub_eq_zero θ h0 h2d]; omega
        · have := Nat.pos_of_ne_zero (mt (gauDist_eq_zero_iff θ _ _).mp h0)
          have := Nat.pos_of_ne_zero (mt (gauDist_eq_zero_iff θ _ _).mp h1); omega
  | m' + 2, _, x, y, hx, hy, hxy => by
      rw [mem_rmCode_self_succ_succ_iff] at hx hy; rw [gauVecDist_rmSplit]
      by_cases hl : rmLeftHalf x = rmLeftHalf y
      · have hr : rmRightHalf x ≠ rmRightHalf y := fun hr ↦ hxy
          (by rw [← rmAppendHalf_left_right x, ← rmAppendHalf_left_right y, hl, hr])
        have := two_le_gauVecDist_rmCode_self θ hz (Nat.succ_pos m') hx.2 hy.2 hr; omega
      · have := two_le_gauVecDist_rmCode_self θ hz (Nat.succ_pos m') hx.1 hy.1 hl; omega

theorem rmDnaCode_nontrivial (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m) :
    (rmDnaCode θ z r m).Nontrivial :=
  ⟨gauVec θ 0, ⟨0, (rmCode θ z r m).zero_mem, rfl⟩,
    gauVec θ (constVec 1), ⟨constVec 1, constVec_one_mem_rmCode θ z hrm, rfl⟩, fun h ↦ by
      have h01 := congrArg QuadraticAlgebra.re (congrFun ((gauVec_injective θ _) h)
        ⟨0, Nat.two_pow_pos m⟩)
      simp only [Pi.zero_apply, ringTheta_zero_re, constVec_apply_eq, ringTheta_one_re] at h01
      exact absurd h01 (by decide)⟩

theorem hammingMinDist_gauVec_image (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) : (gauVec θ '' C).hammingMinDist =
      sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ gauVecDist θ x y = d} := by
  rw [Set.hammingMinDist_def]; congr 1; ext d
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hdist⟩ ↦
      ⟨x, hx, y, hy, fun h ↦ hne (congrArg (gauVec θ) h), (hammingDist_gauVec θ x y) ▸ hdist⟩,
    fun ⟨x, hx, y, hy, hne, hdist⟩ ↦
      ⟨gauVec θ x, ⟨x, hx, rfl⟩, gauVec θ y, ⟨y, hy, rfl⟩,
        fun h ↦ hne ((gauVec_injective θ n) h), (hammingDist_gauVec θ x y).trans hdist⟩⟩
private lemma rmDnaCode_minDist_le {θ : ZMod 4 × ZMod 4} {z : RingTheta θ} {r m : ℕ}
    {x y : Fin (2 ^ m) → RingTheta θ} (hx : x ∈ rmCode θ z r m) (hy : y ∈ rmCode θ z r m)
    (hxy : x ≠ y) : (rmDnaCode θ z r m).hammingMinDist ≤ gauVecDist θ x y := by
  rw [← hammingDist_gauVec]
  exact Set.hammingMinDist_le ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (fun h ↦ hxy ((gauVec_injective θ _) h))

/-- Exact minimum Hamming distance of `rmDnaCode θ z r m` for all `θ`, `z`, and `0 ≤ r ≤ m`. -/
theorem hammingMinDist_rmDnaCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hrm : r ≤ m) : (rmDnaCode θ z r m).hammingMinDist =
      if r = m ∧ 1 ≤ m ∧ z ∈ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ))
        then 2 else 2 ^ (m - r) := by
  have hnt := rmDnaCode_nontrivial θ z hrm
  by_cases hlt : r < m ∨ r = 0
  · simp only [show ¬ (r = m ∧ 1 ≤ m ∧
      z ∈ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ))) by omega, ↓reduceIte]
    apply le_antisymm
    · obtain ⟨hmem, hdist⟩ := rmUnitVec_mem_and_gauDist θ z hlt
      have hx_ne : (1 + wElem θ) • rmUnitVec (θ := θ) m r ≠ 0 := fun h0 ↦ by
        have := Nat.two_pow_pos (m - r); rw [h0, gauVecDist_self] at hdist; omega
      exact (rmDnaCode_minDist_le ((rmCode θ z r m).smul_mem _ hmem)
        (rmCode θ z r m).zero_mem hx_ne).trans hdist.le
    · rw [Set.le_hammingMinDist_iff hnt]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact (hammingDist_gauVec θ x y) ▸
        two_pow_le_gauVecDist_rmCode θ z hrm hx hy (fun h ↦ hne (congrArg _ h))
  · have hrm_eq : r = m := by omega
    have hm1 : 1 ≤ m := by omega
    subst hrm_eq
    by_cases hz : z ∈ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ))
    · simp only [hm1, hz, and_self, ↓reduceIte]; apply le_antisymm
      · obtain ⟨hmem, hdist⟩ := rmUnitVec_mem_and_gauDist θ z (.inl (Nat.sub_lt hm1 Nat.one_pos))
        rw [show r - (r - 1) = 1 by omega, pow_one] at hdist
        have hx_ne : (1 + wElem θ) • rmUnitVec (θ := θ) r (r - 1) ≠ 0 := fun h0 ↦ by
          rw [h0, gauVecDist_self] at hdist; omega
        have hxC := rmCode_mono θ z (Nat.sub_le r 1) le_rfl
          ((rmCode θ z (r - 1) r).smul_mem (1 + wElem θ) hmem)
        exact (rmDnaCode_minDist_le hxC (rmCode θ z r r).zero_mem hx_ne).trans hdist.le
      · rw [Set.le_hammingMinDist_iff hnt]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact (hammingDist_gauVec θ x y) ▸ two_le_gauVecDist_rmCode_self θ
          ((two_mul_eq_zero_iff_mem z).mpr hz) hm1 hx hy (fun h ↦ hne (congrArg _ h))
    · simp only [hm1, hz, and_false, ↓reduceIte, Nat.sub_self, pow_zero]
      have h2z : 2 * z ≠ 0 := mt (two_mul_eq_zero_iff_mem z).mp hz
      refine le_antisymm ?_ (Nat.succ_le_of_lt (Set.hammingMinDist_pos_iff.mpr hnt))
      obtain ⟨c, hc⟩ := exists_gauDist_eq_one_of_two_mul_ne_zero θ h2z
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      let x : Fin (2 ^ (k + 1)) → RingTheta θ := constVec c
      let y : Fin (2 ^ (k + 1)) → RingTheta θ := constVec c + rmLastVec (k + 1) z
      have hxC : x ∈ rmCode θ z (k + 1) (k + 1) :=
        (show x = c • constVec 1 by funext j; simp [x]) ▸
          (rmCode θ z (k + 1) (k + 1)).smul_mem c (constVec_one_mem_rmCode θ z le_rfl)
      have hyC := (rmCode θ z (k + 1) (k + 1)).add_mem hxC (lastVec_mem_rmCode_self_succ θ z k)
      have hxy : x ≠ y := fun heq ↦ by
        have hz_ne : z ≠ 0 := fun h0 ↦ h2z (by simp [h0])
        have := congrFun heq (rmLastCoord (k + 1)); simp [x, y, rmLastVec, hz_ne] at this
      have hdist : gauVecDist θ x y = 1 := by
        rw [gauVecDist_apply_eq, Finset.sum_eq_single (rmLastCoord (k + 1))]
        · simpa [x, y, rmLastVec] using hc
        · intro j _ hj; simp [x, y, rmLastVec, hj, gauDist_self]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      exact (rmDnaCode_minDist_le hxC hyC hxy).trans hdist.le

/-- Exact minimum Generalized Gau distance of `rmCode θ z r m` for all `θ`, `z`, and `r ≤ m`. -/
theorem gauMinDist_rmCode (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m) :
    sInf {d : ℕ | ∃ x ∈ rmCode θ z r m, ∃ y ∈ rmCode θ z r m, x ≠ y ∧ gauVecDist θ x y = d} =
      if r = m ∧ 1 ≤ m ∧ z ∈ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ))
        then 2 else 2 ^ (m - r) := by
  have hcoe := hammingMinDist_gauVec_image θ (rmCode θ z r m : Set (Fin (2 ^ m) → RingTheta θ))
  simp only [SetLike.mem_coe] at hcoe
  rw [← hcoe, ← rmDnaCode_def, hammingMinDist_rmDnaCode θ z hrm]

theorem hammingMinDist_rmDnaCode_of_lt (θ : ZMod 4 × ZMod 4) (z : RingTheta θ) {r m : ℕ}
    (hr : r < m) : (rmDnaCode θ z r m).hammingMinDist = 2 ^ (m - r) := by
  rw [hammingMinDist_rmDnaCode θ z (Nat.le_of_lt hr)]; simp [show r ≠ m by omega]
theorem hammingMinDist_rmDnaCode_self (θ : ZMod 4 × ZMod 4) {z : RingTheta θ} (hz0 : z ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) : (rmDnaCode θ z m m).hammingMinDist =
      if z ∈ ({2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ)) then 2 else 1 := by
  rw [hammingMinDist_rmDnaCode θ z le_rfl]; simp [hm, hz0]

/-! ### Chain-Ring Family Specializations -/

private lemma pow_card_simplify {a b : ℕ} (hab : a ≤ b) :
    (16 ^ (b - a) * 2 ^ a = 2 ^ (4 * b - 3 * a)) ∧
    (16 ^ (b - a) * 4 ^ a = 2 ^ (4 * b - 2 * a)) ∧
    (16 ^ (b - a) * 4 ^ a = 4 ^ (2 * b - a)) ∧
    (16 ^ (b - a) * 8 ^ a = 2 ^ (4 * b - a)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add]; congr 1; omega
  · rw [show (16 : ℕ) = 2 ^ 4 by decide, show (4 : ℕ) = 2 ^ 2 by decide,
      ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  · rw [show (16 : ℕ) = 4 ^ 2 by decide, ← pow_mul, ← pow_add]; congr 1; omega
  · rw [show (16 : ℕ) = 2 ^ 4 by decide, show (8 : ℕ) = 2 ^ 3 by decide,
      ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
private lemma hammingMinDist_of_mem_two_torsion {θ : ZMod 4 × ZMod 4} {z : RingTheta θ}
    (hz : z ∈ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ)))
    {r m : ℕ} (hrm : r ≤ m) : (rmDnaCode θ z r m).hammingMinDist =
      if r = m ∧ 1 ≤ m then 2 ^ (m - r + 1) else 2 ^ (m - r) := by
  rw [hammingMinDist_rmDnaCode θ z hrm]
  by_cases hc : r = m ∧ 1 ≤ m
  · rcases hc with ⟨rfl, hm1⟩; simp [hm1, hz]
  · simp [hc, hz]
private lemma hammingMinDist_of_im_odd {θ : ZMod 4 × ZMod 4} {z : RingTheta θ}
    (him : z.im = 1 ∨ z.im = 3) {r m : ℕ} (hrm : r ≤ m) :
    (rmDnaCode θ z r m).hammingMinDist = 2 ^ (m - r) := by
  have hnot : z ∉ ({0, 2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ)) := fun hmem ↦ by
    have h2 : (2 * z).im = 2 * z.im := congrArg Prod.snd (two_mul_coord z)
    rw [(two_mul_eq_zero_iff_mem z).mpr hmem, ringTheta_zero_im] at h2
    rcases him with h | h <;> { rw [h] at h2; exact absurd h2 (by decide) }
  rw [hammingMinDist_rmDnaCode θ z hrm]; simp [hnot]

/-- Parameters of $\mathscr{C}_{DNA} = \phi(\mathcal{R}(r, m))$ over $\mathcal{R}_\theta$ for
$\theta \in \{2, 2+2w\}$ (`chainFamilyB`). -/
theorem rmDnaCode_params_chainFamilyB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB)
    (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m) :
    IsReversibleDnaCode (rmDnaCode θ z r m) ∧ IsComplementDnaCode (rmDnaCode θ z r m) ∧
    IsReversibleComplementDnaCode (rmDnaCode θ z r m) ∧
    (z = 2 * wElem θ →
      Nat.card (rmDnaCode θ z r m) = 2 ^ (4 * rmRowCount r m - 3 * rmZRowCount r m)) ∧
    (z ∈ ({2, 2 + 2 * wElem θ} : Set (RingTheta θ)) →
      Nat.card (rmDnaCode θ z r m) = 2 ^ (4 * rmRowCount r m - 2 * rmZRowCount r m)) ∧
    (z ∈ ({wElem θ, 2 + wElem θ, 3 * wElem θ, 2 + 3 * wElem θ} : Set (RingTheta θ)) →
      Nat.card (rmDnaCode θ z r m) = 2 ^ (4 * rmRowCount r m - rmZRowCount r m)) ∧
    (z ∈ ({2 * wElem θ, 2, 2 + 2 * wElem θ} : Set (RingTheta θ)) →
      (rmDnaCode θ z r m).hammingMinDist =
        if r = m ∧ 1 ≤ m then 2 ^ (m - r + 1) else 2 ^ (m - r)) ∧
    (z ∈ ({wElem θ, 2 + wElem θ, 3 * wElem θ, 2 + 3 * wElem θ} : Set (RingTheta θ)) →
      (rmDnaCode θ z r m).hammingMinDist = 2 ^ (m - r)) := by
  obtain ⟨heq2_22w, heqw_3w, heqw_2w, heqw_23w, _, _, hc2w, hc2, hcw⟩ :=
    idealChain_chainFamilyB hθ
  obtain ⟨hp2, hp42, _, hp8⟩ := pow_card_simplify (rmZRowCount_le_rmRowCount r m)
  refine ⟨isReversibleDnaCode_rmDnaCode θ z hrm, isComplementDnaCode_rmDnaCode θ z hrm,
    isReversibleComplementDnaCode_rmDnaCode θ z hrm, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [natCard_rmDnaCode θ _ hrm, hc2w, hp2]
  · rintro (rfl | rfl) <;> simp only [natCard_rmDnaCode θ _ hrm, ← heq2_22w, hc2, hp42]
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp only [natCard_rmDnaCode θ _ hrm, ← heqw_2w, ← heqw_3w, ← heqw_23w, hcw, hp8]
  · rintro (rfl | rfl | rfl) <;> exact hammingMinDist_of_mem_two_torsion (by simp) hrm
  · rintro (rfl | rfl | rfl | rfl) <;> exact hammingMinDist_of_im_odd (by simp [wElem_def]) hrm

/-- Parameters of $\mathscr{C}_{DNA} = \phi(\mathcal{R}(r, m))$ over $\mathcal{R}_\theta$ for
$\theta \in \{1+w, 3+w, 1+3w, 3+3w\}$ and any zero divisor $z \in \mathcal{Z}_\theta$. -/
theorem rmDnaCode_params_chainFamilyA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA)
    {z : RingTheta θ} (hz : z ∈ zeroDivisorSet θ) {r m : ℕ} (hrm : r ≤ m) :
    IsReversibleDnaCode (rmDnaCode θ z r m) ∧ IsComplementDnaCode (rmDnaCode θ z r m) ∧
    IsReversibleComplementDnaCode (rmDnaCode θ z r m) ∧
    (z ≠ 0 → Nat.card (rmDnaCode θ z r m) = 4 ^ (2 * rmRowCount r m - rmZRowCount r m)) ∧
    (rmDnaCode θ z r m).hammingMinDist =
      if r = m ∧ 1 ≤ m then 2 ^ (m - r + 1) else 2 ^ (m - r) := by
  obtain ⟨heq2_2w, heq2_22w, _, hc2⟩ := idealChain_chainFamilyA hθ
  obtain ⟨_, _, hp44, _⟩ := pow_card_simplify (rmZRowCount_le_rmRowCount r m)
  have h2z : 2 * z = 0 := by
    rcases (zeroDivisorSet_chainFamilyA hθ z).mp hz with ⟨hre, him⟩
    have hr0 : 2 * z.re = 0 := by rcases hre with h | h <;> { rw [h]; decide }
    have hi0 : 2 * z.im = 0 := by rcases him with h | h <;> { rw [h]; decide }
    exact QuadraticAlgebra.ext ((congrArg Prod.fst (two_mul_coord z)).trans hr0)
      ((congrArg Prod.snd (two_mul_coord z)).trans hi0)
  have hmem := (two_mul_eq_zero_iff_mem z).mp h2z
  refine ⟨isReversibleDnaCode_rmDnaCode θ z hrm, isComplementDnaCode_rmDnaCode θ z hrm,
    isReversibleComplementDnaCode_rmDnaCode θ z hrm, fun hz0 ↦ ?_,
    hammingMinDist_of_mem_two_torsion hmem hrm⟩
  have hcard_z : Nat.card (Ideal.span ({z} : Set (RingTheta θ))) = 4 := by
    rcases hmem with rfl | rfl | rfl | rfl
    · exact absurd rfl hz0
    · exact hc2
    · rwa [← heq2_2w]
    · rwa [← heq2_22w]
  rw [natCard_rmDnaCode θ z hrm, hcard_z, hp44]

/-- Parameters of $\mathscr{C}_{DNA} = \phi(\mathcal{R}(r, m))$ over $\mathcal{R}_\theta$ for
$\theta \in \{3, 1+2w\}$ (`chainFamilyC`). -/
theorem rmDnaCode_params_chainFamilyC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC)
    (z : RingTheta θ) {r m : ℕ} (hrm : r ≤ m) :
    IsReversibleDnaCode (rmDnaCode θ z r m) ∧ IsComplementDnaCode (rmDnaCode θ z r m) ∧
    IsReversibleComplementDnaCode (rmDnaCode θ z r m) ∧
    (z = 2 + 2 * wElem θ →
      Nat.card (rmDnaCode θ z r m) = 2 ^ (4 * rmRowCount r m - 3 * rmZRowCount r m)) ∧
    (z ∈ ({2, 2 * wElem θ} : Set (RingTheta θ)) →
      Nat.card (rmDnaCode θ z r m) = 2 ^ (4 * rmRowCount r m - 2 * rmZRowCount r m)) ∧
    (z ∈ ({1 + wElem θ, 3 + wElem θ, 1 + 3 * wElem θ, 3 + 3 * wElem θ} : Set (RingTheta θ)) →
      Nat.card (rmDnaCode θ z r m) = 2 ^ (4 * rmRowCount r m - rmZRowCount r m)) ∧
    (z ∈ ({2, 2 * wElem θ, 2 + 2 * wElem θ} : Set (RingTheta θ)) →
      (rmDnaCode θ z r m).hammingMinDist =
        if r = m ∧ 1 ≤ m then 2 ^ (m - r + 1) else 2 ^ (m - r)) ∧
    (z ∈ ({1 + wElem θ, 3 + wElem θ, 1 + 3 * wElem θ, 3 + 3 * wElem θ} : Set (RingTheta θ)) →
      (rmDnaCode θ z r m).hammingMinDist = 2 ^ (m - r)) := by
  obtain ⟨heq2_2w, heq1w_3w, heq1w_13w, heq1w_33w, _, _, hc22w, hc2, hc1w⟩ :=
    idealChain_chainFamilyC hθ
  obtain ⟨hp2, hp42, _, hp8⟩ := pow_card_simplify (rmZRowCount_le_rmRowCount r m)
  refine ⟨isReversibleDnaCode_rmDnaCode θ z hrm, isComplementDnaCode_rmDnaCode θ z hrm,
    isReversibleComplementDnaCode_rmDnaCode θ z hrm, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rw [natCard_rmDnaCode θ _ hrm, hc22w, hp2]
  · rintro (rfl | rfl) <;> simp only [natCard_rmDnaCode θ _ hrm, ← heq2_2w, hc2, hp42]
  · rintro (rfl | rfl | rfl | rfl) <;>
      simp only [natCard_rmDnaCode θ _ hrm, ← heq1w_3w, ← heq1w_13w, ← heq1w_33w, hc1w, hp8]
  · rintro (rfl | rfl | rfl) <;> exact hammingMinDist_of_mem_two_torsion (by simp) hrm
  · rintro (rfl | rfl | rfl | rfl) <;> exact hammingMinDist_of_im_odd (by simp [wElem_def]) hrm

end Papers.arxiv_2110_09089
