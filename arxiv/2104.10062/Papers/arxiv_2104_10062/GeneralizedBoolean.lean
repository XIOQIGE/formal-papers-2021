module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Sarkar, Sudhan Majhi, Zilong Liu,
   "Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths",
   arXiv:2104.10062 (v1), https://arxiv.org/abs/2104.10062. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Boolean Functions, Pseudo-Boolean Functions, and Associated Graphs

Formalizes the algebraic normal form (monomial expansion), generalized Boolean functions (GBFs),
pseudo-Boolean functions (PBFs), binary vector representations, bit complement/reversal operations,
and associated quadratic graphs $G(f)$ from Section II-A and Section II-B of Palash Sarkar,
Sudhan Majhi, and Zilong Liu, *"Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets
with Flexible Lengths"* (`arXiv:2104.10062v1`).

## Main declarations

- `Papers.arxiv_2104_10062.binaryVec`, `Papers.arxiv_2104_10062.vecToNat`,
  `Papers.arxiv_2104_10062.binaryVecEquiv`: bijection between integers $0 \le r < 2^m$ and binary
  vectors $(r_0, \dots, r_{m-1}) \in \mathbb{Z}_2^m$ with
  $r = \sum_{\alpha=0}^{m-1} r_\alpha 2^\alpha$.
- `Papers.arxiv_2104_10062.bitCompl`, `Papers.arxiv_2104_10062.vecCompl`,
  `Papers.arxiv_2104_10062.gbfReversal`: binary complement $\bar{x} = 1 - x$ and function reversal
  $\tilde{f}(x_0, \dots, x_{m-1}) = f(1 - x_0, \dots, 1 - x_{m-1})$.
- `Papers.arxiv_2104_10062.monomial`, `Papers.arxiv_2104_10062.monomialExp`,
  `Papers.arxiv_2104_10062.monomialSet`: monomials $x_0^{r_0} \cdots x_{m-1}^{r_{m-1}}$ and the
  set $\mathcal{A}_i$ of degree-$i$ monomials (Equation (5)).
- `Papers.arxiv_2104_10062.anfCoeff`, `Papers.arxiv_2104_10062.sum_anfCoeff_mul_monomial`,
  `Papers.arxiv_2104_10062.existsUnique_monomial_expansion`: unique representation of any GBF
  $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ or PBF $F : \mathbb{Z}_2^m \to \mathbb{R}$ as a linear
  combination of the $2^m$ monomials.
- `Papers.arxiv_2104_10062.gbfOrder`, `Papers.arxiv_2104_10062.IsSecondOrderGBF`: order of a
  GBF/PBF and second-order condition.
- `Papers.arxiv_2104_10062.gbfExampleZMod3`, `Papers.arxiv_2104_10062.pbfExampleReal`: concrete
  paper examples $2x_0x_1 + x_1 + 1$ over $\mathbb{Z}_3$ (Section II-A) and
  $\frac{2}{3}x_0x_1 + x_0 + 1$ over $\mathbb{R}$ (Section II-B).
- `Papers.arxiv_2104_10062.gbfGraph`: simple graph $G(f)$ on $\mathrm{Fin} m$ associated to
  a second-order GBF $f$.
- `Papers.arxiv_2104_10062.IsSecondOrderGBF.flipBit_sub_flipBit`: second-order difference formula
  under flipping a shared variable $x_v = y_v$.
-/

public section

namespace Papers.arxiv_2104_10062

open scoped BigOperators

/-! ### Binary Representation, Complement, and Bit-Flip Arithmetic -/

/-- For $b \in \mathbb{Z}_2$, its natural value $b.\mathrm{val}$ is either $0$ or $1$. -/
lemma zmod2_val_eq_zero_or_one (b : ZMod 2) : b.val = 0 ∨ b.val = 1 := by
  have h := b.val_lt
  omega

@[simp]
lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

@[simp]
lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  rcases zmod2_val_eq_zero_or_one b with h | h
  · left; exact ZMod.val_injective 2 h
  · right; exact ZMod.val_injective 2 h

lemma zmod2_val_ne_zero_iff (b : ZMod 2) : b.val ≠ 0 ↔ b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma zmod2_val_eq_one_iff (b : ZMod 2) : b.val = 1 ↔ b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma zmod2_val_eq_zero_iff (b : ZMod 2) : b.val = 0 ↔ b = 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-- Binary complement $\bar{x} = 1 - x$ on $\mathbb{Z}_2$. -/
def bitCompl (b : ZMod 2) : ZMod 2 := 1 - b

@[simp]
lemma bitCompl_bitCompl (b : ZMod 2) : bitCompl (bitCompl b) = b := by
  unfold bitCompl
  ring

@[simp]
lemma bitCompl_val (b : ZMod 2) : (bitCompl b).val = 1 - b.val := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> rfl

/-- Componentwise binary complement $\bar{\mathbf{x}} = (1 - x_0, \dots, 1 - x_{m-1})$ on
$\mathbb{Z}_2^m$. -/
def vecCompl {m : ℕ} (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun α ↦ 1 - x α

@[simp]
lemma vecCompl_apply {m : ℕ} (x : Fin m → ZMod 2) (α : Fin m) :
    vecCompl x α = 1 - x α := by
  rw [vecCompl]

@[simp]
lemma vecCompl_vecCompl {m : ℕ} (x : Fin m → ZMod 2) :
    vecCompl (vecCompl x) = x := by
  ext α
  simp [vecCompl]

lemma vecCompl_val {m : ℕ} (x : Fin m → ZMod 2) (α : Fin m) :
    (vecCompl x α).val = 1 - (x α).val :=
  bitCompl_val (x α)

/-- Reversal $\tilde{f}(x_0, \dots, x_{m-1}) = f(1 - x_0, \dots, 1 - x_{m-1})$ of a function on
$\mathbb{Z}_2^m$ (Section II-A, line 340). -/
def gbfReversal {m : ℕ} {R : Type*} (f : (Fin m → ZMod 2) → R) : (Fin m → ZMod 2) → R :=
  fun x ↦ f (vecCompl x)

@[simp]
lemma gbfReversal_apply {m : ℕ} {R : Type*} (f : (Fin m → ZMod 2) → R) (x : Fin m → ZMod 2) :
    gbfReversal f x = f (vecCompl x) := by
  rw [gbfReversal]

@[simp]
lemma gbfReversal_gbfReversal {m : ℕ} {R : Type*} (f : (Fin m → ZMod 2) → R) :
    gbfReversal (gbfReversal f) = f := by
  ext x
  simp [gbfReversal]

/-- Integer $r = \sum_{\alpha=0}^{m-1} r_\alpha 2^\alpha$ associated to a binary vector
$(r_0, \dots, r_{m-1}) \in \mathbb{Z}_2^m$ (Section II-A, line 337). -/
def vecToNat {m : ℕ} (x : Fin m → ZMod 2) : ℕ :=
  ∑ α : Fin m, (x α).val * 2 ^ α.val

lemma vecToNat_def {m : ℕ} (x : Fin m → ZMod 2) :
    vecToNat x = ∑ α : Fin m, (x α).val * 2 ^ α.val := by
  rw [vecToNat]

/-- Binary vector representation $(r_0, \dots, r_{m-1}) \in \mathbb{Z}_2^m$ of an integer $r$
(Section II-A, line 337). -/
def binaryVec {m : ℕ} (r : Fin (2 ^ m)) : Fin m → ZMod 2 :=
  fun α ↦ ((r.val / 2 ^ α.val : ℕ) : ZMod 2)

@[simp]
lemma binaryVec_val {m : ℕ} (r : Fin (2 ^ m)) (α : Fin m) :
    (binaryVec r α).val = (r.val / 2 ^ α.val) % 2 := by
  unfold binaryVec
  exact ZMod.val_natCast (n := 2) _

lemma sum_two_pow_fin_add_one : ∀ m : ℕ, (∑ α : Fin m, 2 ^ α.val) + 1 = 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    have ih := sum_two_pow_fin_add_one m
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

lemma sum_two_pow_fin (m : ℕ) : (∑ α : Fin m, 2 ^ α.val) = 2 ^ m - 1 := by
  have := sum_two_pow_fin_add_one m
  omega

lemma vecToNat_lt {m : ℕ} (x : Fin m → ZMod 2) : vecToNat x < 2 ^ m := by
  have hle : vecToNat x ≤ ∑ α : Fin m, 2 ^ α.val := by
    unfold vecToNat
    refine Finset.sum_le_sum (fun α _ ↦ ?_)
    have hval : (x α).val ≤ 1 := by have := (x α).val_lt; omega
    calc (x α).val * 2 ^ α.val ≤ 1 * 2 ^ α.val := Nat.mul_le_mul_right _ hval
      _ = 2 ^ α.val := one_mul _
  rw [sum_two_pow_fin] at hle
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

/-- Element of $\mathrm{Fin} (2^m)$ represented by a binary vector $x \in \mathbb{Z}_2^m$. -/
def vecToFin {m : ℕ} (x : Fin m → ZMod 2) : Fin (2 ^ m) :=
  ⟨vecToNat x, vecToNat_lt x⟩

@[simp]
lemma vecToFin_val {m : ℕ} (x : Fin m → ZMod 2) : (vecToFin x).val = vecToNat x := by
  rw [vecToFin]

lemma sum_bit_two_pow_eq_mod :
    ∀ (m r : ℕ), (∑ α : Fin m, ((r / 2 ^ α.val) % 2) * 2 ^ α.val) = r % 2 ^ m
  | 0, r => by simp [Nat.mod_one]
  | m + 1, r => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_bit_two_pow_eq_mod m r]
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
    have hdiv : (r / 2 ^ m) % 2 = (r % 2 ^ (m + 1)) / 2 ^ m := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [hdiv]
    have hmod : (r % 2 ^ (m + 1)) % 2 ^ m = r % 2 ^ m :=
      Nat.mod_mod_of_dvd r (⟨2, hpow⟩)
    rw [← hmod]
    have := Nat.div_add_mod (r % 2 ^ (m + 1)) (2 ^ m)
    linarith

@[simp]
theorem vecToNat_binaryVec {m : ℕ} (r : Fin (2 ^ m)) :
    vecToNat (binaryVec r) = r.val := by
  unfold vecToNat
  simp only [binaryVec_val]
  rw [sum_bit_two_pow_eq_mod, Nat.mod_eq_of_lt r.isLt]

lemma vecToNat_div_two_pow_mod_two :
    ∀ {m : ℕ} (x : Fin m → ZMod 2) (α : Fin m),
      (vecToNat x / 2 ^ α.val) % 2 = (x α).val
  | 0, _, α => Fin.elim0 α
  | m + 1, x, α => by
    have hsplit :
        vecToNat x = vecToNat (fun i : Fin m ↦ x i.castSucc) +
          (x (Fin.last m)).val * 2 ^ m := by
      unfold vecToNat
      exact Fin.sum_univ_castSucc _
    have hlow_lt : vecToNat (fun i : Fin m ↦ x i.castSucc) < 2 ^ m :=
      vecToNat_lt (fun i : Fin m ↦ x i.castSucc)
    refine Fin.lastCases (n := m)
      (motive := fun α ↦ (vecToNat x / 2 ^ α.val) % 2 = (x α).val) ?_ (fun i ↦ ?_) α
    · simp only [Fin.val_last]
      rw [hsplit, mul_comm (x (Fin.last m)).val (2 ^ m),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
        Nat.div_eq_of_lt hlow_lt, zero_add]
      exact Nat.mod_eq_of_lt (x (Fin.last m)).val_lt
    · simp only [Fin.val_castSucc]
      have hdvd : 2 ^ i.val ∣ 2 ^ m := Nat.pow_dvd_pow 2 (le_of_lt i.isLt)
      rcases hdvd with ⟨k, hk⟩
      have hk_even : 2 ∣ k := by
        have hpos : 0 < m - i.val := Nat.sub_pos_of_lt i.isLt
        have hpow : 2 ^ m = 2 ^ i.val * 2 ^ (m - i.val) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt i.isLt)]
        have hk_eq : k = 2 ^ (m - i.val) :=
          Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i.val) (hk.symm.trans hpow)
        rw [hk_eq]
        exact dvd_pow_self 2 (by omega)
      rcases hk_even with ⟨c, hc⟩
      have hterm :
          (x (Fin.last m)).val * 2 ^ m = 2 ^ i.val * (2 * ((x (Fin.last m)).val * c)) := by
        rw [hk, hc]; ring
      rw [hsplit, hterm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val),
        Nat.add_mul_mod_self_left]
      exact vecToNat_div_two_pow_mod_two (fun j : Fin m ↦ x j.castSucc) i

@[simp]
theorem binaryVec_vecToFin {m : ℕ} (x : Fin m → ZMod 2) :
    binaryVec (vecToFin x) = x := by
  ext α
  apply ZMod.val_injective
  rw [binaryVec_val, vecToFin_val, vecToNat_div_two_pow_mod_two]

/-- Bijection between $\mathrm{Fin} (2^m)$ and binary vectors $\mathbb{Z}_2^m$. -/
def binaryVecEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun := binaryVec
  invFun := vecToFin
  left_inv r := Fin.ext (vecToNat_binaryVec r)
  right_inv x := binaryVec_vecToFin x

@[simp]
lemma binaryVecEquiv_apply {m : ℕ} (r : Fin (2 ^ m)) :
    binaryVecEquiv m r = binaryVec r := by
  rw [binaryVecEquiv]; rfl

@[simp]
lemma binaryVecEquiv_symm_apply {m : ℕ} (x : Fin m → ZMod 2) :
    (binaryVecEquiv m).symm x = vecToFin x := by
  rw [binaryVecEquiv]; rfl

/-- Complementing all $m$ bits reverses the integer index:
$\mathrm{vecToNat}(\bar{\mathbf{x}}) + \mathrm{vecToNat}(\mathbf{x}) = 2^m - 1$. -/
theorem vecToNat_vecCompl_add {m : ℕ} (x : Fin m → ZMod 2) :
    vecToNat (vecCompl x) + vecToNat x = 2 ^ m - 1 := by
  unfold vecToNat
  rw [← Finset.sum_add_distrib, ← sum_two_pow_fin m]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rw [vecCompl_val]
  have hlt := (x α).val_lt
  rcases (by omega : (x α).val = 0 ∨ (x α).val = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem vecToNat_vecCompl {m : ℕ} (x : Fin m → ZMod 2) :
    vecToNat (vecCompl x) = 2 ^ m - 1 - vecToNat x := by
  have := vecToNat_vecCompl_add x
  omega

/-- Reversed index $\bar{r} = 2^m - 1 - r$ in $\mathrm{Fin} (2^m)$. -/
def revFin {m : ℕ} (r : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨2 ^ m - 1 - r.val, by have := r.isLt; omega⟩

@[simp]
lemma revFin_val {m : ℕ} (r : Fin (2 ^ m)) : (revFin r).val = 2 ^ m - 1 - r.val := by
  rw [revFin]

@[simp]
lemma revFin_revFin {m : ℕ} (r : Fin (2 ^ m)) : revFin (revFin r) = r := by
  ext
  simp only [revFin_val]
  have := r.isLt
  omega

@[simp]
theorem binaryVec_revFin {m : ℕ} (r : Fin (2 ^ m)) :
    binaryVec (revFin r) = vecCompl (binaryVec r) := by
  apply (binaryVecEquiv m).symm.injective
  ext
  simp [vecToNat_vecCompl]

/-- Flipping a single variable $v \in \mathrm{Fin} m$ in a binary vector
$x \in \mathbb{Z}_2^m$. -/
def flipBit {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  Function.update x v (1 - x v)

@[simp]
lemma flipBit_self {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) :
    flipBit v x v = 1 - x v :=
  Function.update_self ..

@[simp]
lemma flipBit_of_ne {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) {u : Fin m} (h : u ≠ v) :
    flipBit v x u = x u :=
  Function.update_of_ne h ..

@[simp]
lemma flipBit_flipBit {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) :
    flipBit v (flipBit v x) = x := by
  ext u
  by_cases h : u = v
  · subst h
    simp [flipBit]
  · simp [flipBit, h]

/-- Effect of flipping bit $v$ on the integer representation $\mathrm{vecToNat}(x)$. -/
theorem vecToNat_flipBit_int {m : ℕ} (v : Fin m) (x : Fin m → ZMod 2) :
    (vecToNat (flipBit v x) : ℤ) =
      (vecToNat x : ℤ) + (1 - 2 * ((x v).val : ℤ)) * (2 : ℤ) ^ v.val := by
  unfold vecToNat
  push_cast
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ v)]
  have hsum :
      ∑ α ∈ Finset.univ.erase v, ((flipBit v x α).val : ℤ) * (2 : ℤ) ^ α.val =
        ∑ α ∈ Finset.univ.erase v, ((x α).val : ℤ) * (2 : ℤ) ^ α.val := by
    refine Finset.sum_congr rfl (fun α hα ↦ ?_)
    rw [flipBit_of_ne v x (Finset.ne_of_mem_erase hα)]
  rw [hsum, flipBit_self]
  have hval : ((1 - x v).val : ℤ) = 1 - ((x v).val : ℤ) := by
    have := bitCompl_val (x v)
    unfold bitCompl at this
    have hlt := (x v).val_lt
    omega
  rw [hval]
  ring

/-- If two binary vectors $x, y \in \mathbb{Z}_2^m$ agree at variable $v$, then flipping bit $v$ in
both $x$ and $y$ preserves their integer difference $\mathrm{vecToNat}(x) -
\mathrm{vecToNat}(y)$. -/
theorem vecToNat_flipBit_sub_eq {m : ℕ} (v : Fin m) {x y : Fin m → ZMod 2} (hxy : x v = y v) :
    (vecToNat (flipBit v x) : ℤ) - (vecToNat (flipBit v y) : ℤ) =
      (vecToNat x : ℤ) - (vecToNat y : ℤ) := by
  rw [vecToNat_flipBit_int, vecToNat_flipBit_int, hxy]
  ring

/-! ### Section II-A & II-B: Monomials, ANF Expansion, GBFs, PBFs, and Order -/

/-- Monomial $\prod_{\alpha \in S} x_\alpha$ of degree $|S|$ evaluated at $x \in \mathbb{Z}_2^m$ in
a commutative ring $R$. -/
def monomial {m : ℕ} {R : Type*} [CommRing R] (S : Finset (Fin m)) (x : Fin m → ZMod 2) : R :=
  ∏ α ∈ S, ((x α).val : R)

/-- Monomial $x_0^{r_0} x_1^{r_1} \cdots x_{m-1}^{r_{m-1}}$ indexed by an exponent vector
$(r_0, \dots, r_{m-1}) \in \mathbb{Z}_2^m$ (Equation (5)). -/
def monomialExp {m : ℕ} {R : Type*} [CommRing R] (r : Fin m → ZMod 2) (x : Fin m → ZMod 2) : R :=
  ∏ α : Fin m, ((x α).val : R) ^ (r α).val

/-- Support set $\{\alpha \in \mathrm{Fin} m : x_\alpha = 1\}$ of a binary vector
$x \in \mathbb{Z}_2^m$. -/
def supportSet {m : ℕ} (x : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun α ↦ x α = 1)

/-- Indicator binary vector $\mathbf{1}_S \in \mathbb{Z}_2^m$ of a subset
$S \subseteq \mathrm{Fin} m$. -/
@[expose] def indicatorVec {m : ℕ} (S : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun α ↦ if α ∈ S then 1 else 0

@[simp]
lemma mem_supportSet {m : ℕ} (x : Fin m → ZMod 2) (α : Fin m) :
    α ∈ supportSet x ↔ x α = 1 := by
  simp [supportSet]

@[simp]
lemma supportSet_indicatorVec {m : ℕ} (S : Finset (Fin m)) :
    supportSet (indicatorVec S) = S := by
  ext α
  simp [indicatorVec]

@[simp]
lemma indicatorVec_supportSet {m : ℕ} (x : Fin m → ZMod 2) :
    indicatorVec (supportSet x) = x := by
  ext α
  unfold indicatorVec
  split_ifs with h
  · rw [mem_supportSet] at h
    exact h.symm
  · rw [mem_supportSet] at h
    rcases zmod2_eq_zero_or_one (x α) with h0 | h1
    · exact h0.symm
    · exact False.elim (h h1)

/-- Equivalence between `Finset (Fin m)` and exponent vectors `Fin m → ZMod 2`. -/
def supportSetEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ Finset (Fin m) where
  toFun := supportSet
  invFun := indicatorVec
  left_inv := indicatorVec_supportSet
  right_inv := supportSet_indicatorVec

/-- The exponent-vector monomial $x_0^{r_0} \cdots x_{m-1}^{r_{m-1}}$ of Equation (5) coincides with
the subset monomial $\prod_{\alpha \in \mathrm{supportSet}(r)} x_\alpha$. -/
theorem monomialExp_eq_monomial {m : ℕ} {R : Type*} [CommRing R]
    (r x : Fin m → ZMod 2) :
    (monomialExp r x : R) = monomial (supportSet r) x := by
  unfold monomialExp monomial
  rw [← Finset.prod_subset (Finset.subset_univ (supportSet r))]
  · refine Finset.prod_congr rfl (fun α hα ↦ ?_)
    rw [mem_supportSet] at hα
    simp [hα]
  · intro α _ hα
    rw [mem_supportSet] at hα
    rcases zmod2_eq_zero_or_one (r α) with h0 | h1
    · simp [h0]
    · exact False.elim (hα h1)

/-- The set $\mathcal{A}_i$ of all monomials of degree $i$ in $m$ variables (Equation (5),
Section II-A, line 315), represented by their degree-$i$ variable subsets
$S \subseteq \mathrm{Fin} m$ with $|S| = i$. -/
def monomialSet (m i : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = i)

@[simp]
lemma mem_monomialSet {m i : ℕ} (S : Finset (Fin m)) :
    S ∈ monomialSet m i ↔ S.card = i := by
  simp [monomialSet]

/-- Equivalence between $\mathcal{A}_i$ as degree-$i$ subsets and the Equation (5) set of exponent
vectors $(r_0, \dots, r_{m-1}) \in \mathbb{Z}_2^m$ with $\sum_{\alpha=0}^{m-1} r_\alpha = i$. -/
theorem card_supportSet_eq_sum_val {m : ℕ} (r : Fin m → ZMod 2) :
    (supportSet r).card = ∑ α : Fin m, (r α).val := by
  unfold supportSet
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rcases zmod2_eq_zero_or_one (r α) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A monomial $\prod_{\alpha \in S} x_\alpha$ evaluates to $1$ if $S \subseteq
\mathrm{supportSet}(x)$ and $0$ otherwise. -/
theorem monomial_eq_ite {m : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin m)) (x : Fin m → ZMod 2) :
    (monomial S x : R) = if S ⊆ supportSet x then (1 : R) else 0 := by
  unfold monomial
  split_ifs with h
  · refine Finset.prod_eq_one (fun α hα ↦ ?_)
    have h1 := (mem_supportSet x α).mp (h hα)
    simp [h1]
  · rcases Finset.not_subset.mp h with ⟨α, hαS, hαx⟩
    rw [mem_supportSet] at hαx
    refine Finset.prod_eq_zero hαS ?_
    rcases zmod2_eq_zero_or_one (x α) with h0 | h1
    · simp [h0]
    · exact False.elim (hαx h1)

@[simp]
lemma monomial_empty {m : ℕ} {R : Type*} [CommRing R] (x : Fin m → ZMod 2) :
    (monomial ∅ x : R) = (1 : R) := by
  rw [monomial]
  rfl

@[simp]
lemma monomial_singleton {m : ℕ} {R : Type*} [CommRing R] (α : Fin m) (x : Fin m → ZMod 2) :
    (monomial {α} x : R) = ((x α).val : R) := by simp [monomial]

lemma monomial_pair {m : ℕ} {R : Type*} [CommRing R] {α β : Fin m} (h : α ≠ β)
    (x : Fin m → ZMod 2) :
    (monomial {α, β} x : R) = ((x α).val : R) * ((x β).val : R) := by
  simp [monomial, Finset.prod_pair h]

/-- Algebraic normal form (ANF) / Möbius coefficient $c_S \in R$ of the monomial
$\prod_{\alpha \in S} x_\alpha$ in the unique monomial expansion of $f : \mathbb{Z}_2^m \to R$. -/
@[expose] def anfCoeff {m : ℕ} {R : Type*} [CommRing R]
    (f : (Fin m → ZMod 2) → R) (S : Finset (Fin m)) : R :=
  ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (indicatorVec T)

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    (A : Finset α) :
    (∑ U ∈ A.powerset, (-1 : R) ^ U.card) = if A = ∅ then 1 else 0 := by
  split_ifs with hA
  · subst hA; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨a, ha⟩
    rw [← Finset.sum_filter_add_sum_filter_not A.powerset (fun U ↦ a ∈ U)]
    have hbij : (∑ U ∈ A.powerset.filter (fun U ↦ a ∈ U), (-1 : R) ^ U.card) =
        -(∑ U ∈ A.powerset.filter (fun U ↦ a ∉ U), (-1 : R) ^ U.card) := by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun U _ ↦ insert a U)
        (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ h ↦ ?_) (fun V hV ↦ ?_) (fun U hU ↦ ?_)).symm
      · rw [Finset.mem_filter, Finset.mem_powerset] at hU ⊢
        exact ⟨Finset.insert_subset ha hU.1, Finset.mem_insert_self a U⟩
      · rw [Finset.mem_filter] at hU₁ hU₂
        have := congrArg (fun S ↦ S.erase a) h
        rwa [Finset.erase_insert hU₁.2, Finset.erase_insert hU₂.2] at this
      · rw [Finset.mem_filter, Finset.mem_powerset] at hV
        refine ⟨V.erase a, ?_, Finset.insert_erase hV.2⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨(Finset.erase_subset a V).trans hV.1, Finset.notMem_erase a V⟩
      · rw [Finset.mem_filter] at hU
        rw [Finset.card_insert_of_notMem hU.2, pow_succ]; ring
    rw [hbij, neg_add_cancel]

private lemma sum_Icc_neg_one_pow {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
    {T X : Finset α} (hTX : T ⊆ X) :
    (∑ S ∈ X.powerset.filter (fun S ↦ T ⊆ S), (-1 : R) ^ (S.card - T.card)) =
      if T = X then 1 else 0 := by
  have hbij : (∑ S ∈ X.powerset.filter (fun S ↦ T ⊆ S), (-1 : R) ^ (S.card - T.card)) =
      ∑ U ∈ (X \ T).powerset, (-1 : R) ^ U.card := by
    refine Finset.sum_bij (fun S _ ↦ S \ T)
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun U hU ↦ ?_) (fun S hS ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 (Finset.Subset.refl T))
    · rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, h]
    · rw [Finset.mem_powerset] at hU
      refine ⟨U ∪ T, ?_, Finset.union_sdiff_cancel_right
        (Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint)⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) hTX, Finset.subset_union_right⟩
    · rw [Finset.mem_filter] at hS; rw [Finset.card_sdiff_of_subset hS.2]
  rw [hbij, sum_powerset_neg_one_pow]
  have hiff : X \ T = ∅ ↔ T = X := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm hTX h, fun h ↦ h ▸ Finset.Subset.refl X⟩
  by_cases h : T = X <;> simp [hiff, h]

/-- Every function $f : \mathbb{Z}_2^m \to R$ into a commutative ring $R$ (in particular
$\mathbb{Z}_q$ for GBFs and $\mathbb{R}$ for PBFs) equals its monomial expansion
$\sum_{S \subseteq \mathrm{Fin} m} \mathrm{anfCoeff}(f, S)
\prod_{\alpha \in S} x_\alpha$. -/
theorem sum_anfCoeff_mul_monomial {m : ℕ} {R : Type*} [CommRing R]
    (f : (Fin m → ZMod 2) → R) (x : Fin m → ZMod 2) :
    (∑ S : Finset (Fin m), anfCoeff f S * monomial S x) = f x := by
  let X := supportSet x
  have hsub : (∑ S : Finset (Fin m), anfCoeff f S * monomial S x) =
      ∑ S ∈ X.powerset, anfCoeff f S := by
    rw [← Finset.sum_subset (Finset.subset_univ X.powerset)]
    · refine Finset.sum_congr rfl (fun S hS ↦ ?_)
      rw [Finset.mem_powerset] at hS; simp [monomial_eq_ite, X, hS]
    · intro S _ hS; rw [Finset.mem_powerset] at hS; simp [monomial_eq_ite, X, hS]
  rw [hsub]; unfold anfCoeff
  have hswap :
      (∑ S ∈ X.powerset, ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (indicatorVec T)) =
        ∑ T ∈ X.powerset,
          (∑ S ∈ X.powerset.filter (fun S ↦ T ⊆ S), (-1 : R) ^ (S.card - T.card)) *
            f (indicatorVec T) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.1, hp.2⟩
    · rcases p₁ with ⟨S₁, T₁⟩; rcases p₂ with ⟨S₂, T₂⟩
      have h1 : T₁ = T₂ := congrArg Sigma.fst h
      have h2 : S₁ = S₂ := congrArg Sigma.snd h
      subst h1 h2; rfl
    · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hq
      exact ⟨⟨q.2, q.1⟩, by simp [hq.2.1, hq.2.2], rfl⟩
  rw [hswap, Finset.sum_eq_single X]
  · rw [sum_Icc_neg_one_pow (Finset.Subset.refl X)]; simp [X]
  · intro T hT hTX
    rw [Finset.mem_powerset] at hT; rw [sum_Icc_neg_one_pow hT]; simp [hTX]
  · intro hX
    exact False.elim (hX (Finset.mem_powerset.mpr (Finset.Subset.refl X)))

/-- If $f(x) = \sum_{S} c(S) \prod_{\alpha \in S} x_\alpha$ for all $x \in \mathbb{Z}_2^m$, then
$c = \mathrm{anfCoeff} f$. -/
theorem anfCoeff_unique {m : ℕ} {R : Type*} [CommRing R]
    {f : (Fin m → ZMod 2) → R} {c : Finset (Fin m) → R}
    (hc : ∀ x : Fin m → ZMod 2, f x = ∑ S : Finset (Fin m), c S * monomial S x) :
    c = anfCoeff f := by
  ext S; unfold anfCoeff
  have hind : ∀ T : Finset (Fin m), f (indicatorVec T) = ∑ U ∈ T.powerset, c U := by
    intro T; rw [hc (indicatorVec T), ← Finset.sum_subset (Finset.subset_univ T.powerset)]
    · refine Finset.sum_congr rfl (fun U hU ↦ ?_)
      rw [Finset.mem_powerset] at hU; simp [monomial_eq_ite, hU]
    · intro U _ hU; rw [Finset.mem_powerset] at hU; simp [monomial_eq_ite, hU]
  simp_rw [hind, Finset.mul_sum]
  have hswap : (∑ T ∈ S.powerset, ∑ U ∈ T.powerset, (-1 : R) ^ (S.card - T.card) * c U) =
      ∑ U ∈ S.powerset,
        (∑ T ∈ S.powerset.filter (fun T ↦ U ⊆ T), (-1 : R) ^ (S.card - T.card)) * c U := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hp ⊢
      exact ⟨hp.2.trans hp.1, hp.1, hp.2⟩
    · rcases p₁ with ⟨T₁, U₁⟩; rcases p₂ with ⟨T₂, U₂⟩
      have h1 : U₁ = U₂ := congrArg Sigma.fst h
      have h2 : T₁ = T₂ := congrArg Sigma.snd h
      subst h1 h2; rfl
    · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hq
      exact ⟨⟨q.2, q.1⟩, by simp [hq.2.1, hq.2.2], rfl⟩
  rw [hswap, Finset.sum_eq_single S]
  · have hsingle : S.powerset.filter (fun T ↦ S ⊆ T) = {S} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
        fun h ↦ by subst h; exact ⟨Finset.Subset.refl T, Finset.Subset.refl T⟩⟩
    rw [hsingle, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · intro U hU hUS; rw [Finset.mem_powerset] at hU
    have hfactor : (∑ T ∈ S.powerset.filter (fun T ↦ U ⊆ T), (-1 : R) ^ (S.card - T.card)) =
        (-1 : R) ^ (S.card - U.card) *
          ∑ T ∈ S.powerset.filter (fun T ↦ U ⊆ T), (-1 : R) ^ (T.card - U.card) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun T hT ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hle1 : U.card ≤ T.card := Finset.card_le_card hT.2
      have hle2 : T.card ≤ S.card := Finset.card_le_card hT.1
      rw [← pow_add, show S.card - U.card + (T.card - U.card) =
        (S.card - T.card) + 2 * (T.card - U.card) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hfactor, sum_Icc_neg_one_pow hU]; simp [hUS]
  · intro hS; exact False.elim (hS (Finset.mem_powerset.mpr (Finset.Subset.refl S)))

/-- Unique monomial representation theorem for Generalized Boolean Functions ($R = \mathbb{Z}_q$,
Section II-A, line 326) and Pseudo-Boolean Functions ($R = \mathbb{R}$, Section II-B, line 377). -/
theorem existsUnique_monomial_expansion {m : ℕ} {R : Type*} [CommRing R]
    (f : (Fin m → ZMod 2) → R) :
    ∃! c : Finset (Fin m) → R,
      ∀ x : Fin m → ZMod 2, f x = ∑ S : Finset (Fin m), c S * monomial S x :=
  ⟨anfCoeff f, fun x ↦ (sum_anfCoeff_mul_monomial f x).symm, fun _ hc ↦ anfCoeff_unique hc⟩

/-- Generalized Boolean Function (GBF) in $m$ variables over $\mathbb{Z}_q$ (Section II-A,
line 326). -/
abbrev GeneralizedBooleanFunction (m q : ℕ) : Type :=
  (Fin m → ZMod 2) → ZMod q

/-- Pseudo-Boolean Function (PBF) in $m$ variables over $\mathbb{R}$ (Section II-B, line 377). -/
abbrev PseudoBooleanFunction (m : ℕ) : Type :=
  (Fin m → ZMod 2) → ℝ

/-- Order of a GBF or PBF: the highest degree $|S|$ of a monomial with non-zero coefficient
$\mathrm{anfCoeff}(f, S) \neq 0$ (Section II-A, line 327). -/
def gbfOrder {m : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (f : (Fin m → ZMod 2) → R) : ℕ :=
  (Finset.univ.filter (fun S : Finset (Fin m) ↦ anfCoeff f S ≠ 0)).sup Finset.card

/-- A GBF or PBF is second-order (at most degree 2) if all monomials of degree $> 2$ have zero
ANF coefficient (Section II-A, line 328; Lemma 1, line 345). -/
@[expose] def IsSecondOrderGBF {m : ℕ} {R : Type*} [CommRing R] (f : (Fin m → ZMod 2) → R) : Prop :=
  ∀ S : Finset (Fin m), 2 < S.card → anfCoeff f S = 0

lemma isSecondOrderGBF_iff_gbfOrder_le_two {m : ℕ} {R : Type*} [CommRing R] [DecidableEq R]
    (f : (Fin m → ZMod 2) → R) :
    IsSecondOrderGBF f ↔ gbfOrder f ≤ 2 := by
  unfold IsSecondOrderGBF gbfOrder; rw [Finset.sup_le_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S hcard ↦ ?_⟩
  · rw [Finset.mem_filter] at hS; by_contra hlt; exact hS.2 (h S (by omega))
  · by_contra hne; have := h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩); omega

/-! ### Paper Examples in Section II-A and Section II-B -/

/-- Section II-A example (line 328): $2 x_0 x_1 + x_1 + 1$ as a second-order GBF of two variables
$x_0, x_1$ over $\mathbb{Z}_3$. -/
def gbfExampleZMod3 : GeneralizedBooleanFunction 2 3 :=
  fun x ↦ 2 * ((x 0).val : ZMod 3) * ((x 1).val : ZMod 3) + ((x 1).val : ZMod 3) + 1

theorem gbfExampleZMod3_order : gbfOrder gbfExampleZMod3 = 2 := by decide

theorem gbfExampleZMod3_isSecondOrder : IsSecondOrderGBF gbfExampleZMod3 := by
  rw [isSecondOrderGBF_iff_gbfOrder_le_two, gbfExampleZMod3_order]

/-- Section II-B example (line 380): $\frac{2}{3} x_0 x_1 + x_0 + 1$ as a second-order PBF of two
variables $x_0, x_1$ over $\mathbb{R}$ with non-integer quadratic coefficient $\frac{2}{3}$. -/
noncomputable def pbfExampleReal : PseudoBooleanFunction 2 :=
  fun x ↦ (2 / 3 : ℝ) * ((x 0).val : ℝ) * ((x 1).val : ℝ) + ((x 0).val : ℝ) + 1

theorem pbfExampleReal_anfCoeff_top :
    anfCoeff pbfExampleReal {0, 1} = (2 / 3 : ℝ) := by
  unfold anfCoeff
  rw [show ({0, 1} : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    show ({0, 1} : Finset (Fin 2)).card = 2 by decide,
    show ({0} : Finset (Fin 2)).card = 1 by decide,
    show ({1} : Finset (Fin 2)).card = 1 by decide,
    show (∅ : Finset (Fin 2)).card = 0 by decide]
  unfold pbfExampleReal indicatorVec
  simp only [show ((0 : Fin 2) ∈ (∅ : Finset (Fin 2))) ↔ False by decide,
    show ((1 : Fin 2) ∈ (∅ : Finset (Fin 2))) ↔ False by decide,
    show ((0 : Fin 2) ∈ ({0} : Finset (Fin 2))) ↔ True by decide,
    show ((1 : Fin 2) ∈ ({0} : Finset (Fin 2))) ↔ False by decide,
    show ((0 : Fin 2) ∈ ({1} : Finset (Fin 2))) ↔ False by decide,
    show ((1 : Fin 2) ∈ ({1} : Finset (Fin 2))) ↔ True by decide,
    show ((0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) ↔ True by decide,
    show ((1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) ↔ True by decide,
    ite_true, ite_false, zmod2_val_zero, zmod2_val_one, Nat.cast_zero, Nat.cast_one]
  ring

theorem pbfExampleReal_not_int_coeff :
    ¬ ∃ z : ℤ, (z : ℝ) = anfCoeff pbfExampleReal {0, 1} := by
  rw [pbfExampleReal_anfCoeff_top]
  rintro ⟨z, hz⟩
  have h3 : (3 * z : ℤ) = (2 : ℤ) := by exact_mod_cast (by linarith : (3 : ℝ) * (z : ℝ) = 2)
  omega

/-! ### Associated Graph $G(f)$ and Second-Order Bit-Flip Difference Identity -/

/-- Simple graph $G(f)$ on $\mathrm{Fin} m$ of a second-order GBF $f$ (Section II-A,
lines 329–332): vertices $\alpha \neq \beta$ are adjacent iff the quadratic monomial
$x_\alpha x_\beta$ has non-zero coefficient
$\mathrm{anfCoeff}(f, \{\alpha, \beta\}) \neq 0$. -/
def gbfGraph {m : ℕ} {R : Type*} [CommRing R] (f : (Fin m → ZMod 2) → R) :
    SimpleGraph (Fin m) where
  Adj α β := α ≠ β ∧ anfCoeff f {α, β} ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma gbfGraph_adj {m : ℕ} {R : Type*} [CommRing R] (f : (Fin m → ZMod 2) → R) (α β : Fin m) :
    (gbfGraph f).Adj α β ↔ α ≠ β ∧ anfCoeff f {α, β} ≠ 0 := Iff.rfl

/-- Edge weight $w = \mathrm{anfCoeff}(f, \{\alpha, \beta\})$ between vertices $x_\alpha$ and
$x_\beta$ in $G(f)$ (Section II-A, line 331). -/
def gbfEdgeWeight {m : ℕ} {R : Type*} [CommRing R] (f : (Fin m → ZMod 2) → R)
    (α β : Fin m) : R :=
  if α = β then 0 else anfCoeff f {α, β}

lemma monomial_flipBit_of_notMem {m : ℕ} {R : Type*} [CommRing R]
    {S : Finset (Fin m)} {v : Fin m} (hv : v ∉ S) (x : Fin m → ZMod 2) :
    (monomial S (flipBit v x) : R) = monomial S x := by
  unfold monomial
  refine Finset.prod_congr rfl (fun α hα ↦ ?_)
  rw [flipBit_of_ne v x (fun h ↦ hv (h ▸ hα))]

lemma monomial_flipBit_of_mem {m : ℕ} {R : Type*} [CommRing R]
    {S : Finset (Fin m)} {v : Fin m} (hv : v ∈ S) (x : Fin m → ZMod 2) :
    (monomial S (flipBit v x) : R) - monomial S x =
      (1 - 2 * ((x v).val : R)) * monomial (S.erase v) x := by
  unfold monomial
  rw [← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase S _ hv]
  have hprod : (∏ α ∈ S.erase v, ((flipBit v x α).val : R)) =
      ∏ α ∈ S.erase v, ((x α).val : R) :=
    Finset.prod_congr rfl (fun α hα ↦ by rw [flipBit_of_ne v x (Finset.ne_of_mem_erase hα)])
  rw [hprod, flipBit_self]
  have hval : (((1 - x v).val : ℕ) : R) = 1 - ((x v).val : R) := by
    have h1 := bitCompl_val (x v); unfold bitCompl at h1
    rw [h1, Nat.cast_sub (by have := (x v).val_lt; omega), Nat.cast_one]
  rw [hval]; ring

/-- Second-order difference formula when flipping a variable $v$ at which $x_v = y_v$:
all terms not containing $x_v$, the linear term in $x_v$, and all terms of degree $> 2$ cancel,
leaving only the quadratic terms $\{u, v\}$ with $u \neq v$. -/
theorem IsSecondOrderGBF.flipBit_sub_flipBit {m : ℕ} {R : Type*} [CommRing R]
    {f : (Fin m → ZMod 2) → R} (hf : IsSecondOrderGBF f) (v : Fin m)
    {x y : Fin m → ZMod 2} (hxy : x v = y v) :
    (f (flipBit v x) - f (flipBit v y)) - (f x - f y) =
      (1 - 2 * ((x v).val : R)) *
        ∑ u ∈ Finset.univ.erase v,
          anfCoeff f {u, v} * (((x u).val : R) - ((y u).val : R)) := by
  let diffS : Finset (Fin m) → R := fun S ↦
    (monomial S (flipBit v x) - monomial S x) - (monomial S (flipBit v y) - monomial S y)
  have expand : (f (flipBit v x) - f (flipBit v y)) - (f x - f y) =
      ∑ S : Finset (Fin m), anfCoeff f S * diffS S := by
    rw [← sum_anfCoeff_mul_monomial f (flipBit v x), ← sum_anfCoeff_mul_monomial f (flipBit v y),
      ← sum_anfCoeff_mul_monomial f x, ← sum_anfCoeff_mul_monomial f y]
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun S _ ↦ by dsimp [diffS]; ring)
  rw [expand, Finset.mul_sum]
  let pairSet := (Finset.univ.erase v).image (fun u ↦ ({u, v} : Finset (Fin m)))
  have hpair : (∑ S : Finset (Fin m), anfCoeff f S * diffS S) =
      ∑ S ∈ pairSet, anfCoeff f S * diffS S := by
    rw [← Finset.sum_subset (Finset.subset_univ pairSet)]
    intro S _ hS; dsimp only [diffS]; by_cases hv : v ∈ S
    · by_cases hcard : 2 < S.card
      · rw [hf S hcard, zero_mul]
      · rw [monomial_flipBit_of_mem hv x, monomial_flipBit_of_mem hv y, hxy]
        have hScard : (S.erase v).card ≤ 1 := by rw [Finset.card_erase_of_mem hv]; omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
        · rw [Finset.card_eq_zero.mp h0, monomial_empty, monomial_empty, sub_self, mul_zero]
        · rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
          have huv : u ≠ v := Finset.ne_of_mem_erase (hu ▸ Finset.mem_singleton_self u)
          have hSeq : S = {u, v} := by rw [← Finset.insert_erase hv, hu, Finset.pair_comm]
          exact False.elim (hS (Finset.mem_image.mpr
            ⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩, hSeq.symm⟩))
    · rw [monomial_flipBit_of_notMem hv x, monomial_flipBit_of_notMem hv y]; ring
  rw [hpair, Finset.sum_image]
  · refine Finset.sum_congr rfl (fun u hu ↦ ?_)
    dsimp only [diffS]
    have huv : u ≠ v := Finset.ne_of_mem_erase hu
    have hv : v ∈ ({u, v} : Finset (Fin m)) := by simp
    have herase : ({u, v} : Finset (Fin m)).erase v = {u} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hwv, h⟩ ↦ h.resolve_right hwv, fun h ↦ ⟨h ▸ huv, Or.inl h⟩⟩
    rw [monomial_flipBit_of_mem hv x, monomial_flipBit_of_mem hv y,
      herase, monomial_singleton, monomial_singleton, hxy]; ring
  · intro u₁ hu₁ u₂ _ h
    have huv₁ : u₁ ≠ v := Finset.ne_of_mem_erase hu₁
    have h' : ({u₁, v} : Finset (Fin m)) = {u₂, v} := h
    have hmem : u₁ ∈ ({u₂, v} : Finset (Fin m)) := by rw [← h']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_right huv₁

end Papers.arxiv_2104_10062
