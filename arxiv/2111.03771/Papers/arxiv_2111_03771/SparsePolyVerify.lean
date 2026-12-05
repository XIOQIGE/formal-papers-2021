module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.IdealMembership

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Computable Base-64 Sparse Polynomial Checker for Three-Variable Jacobian Ideals

This module provides a reflection engine for exact polynomial arithmetic in `ParamRing 3`
(`ℚ[a_{i,j} : 0 ≤ i, j < 3]`) and `MvPolynomial (Fin 3) (ParamRing 3)`, enabling sub-second
kernel-verified certificates (`rfl`) for Section 5 of Mario DeFranco, *"On the Jacobian
Conjecture and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`):

1. **Base-64 packed monomials**: `monDigit`, `varMon`, `monMaxDigit`, and
   `evalMon : ℕ → ParamRing 3` with carry-free exponent addition when coordinate digits `< 64`.
2. **Canonical sparse polynomials over `ℤ`**: `SparsePoly`, `addPoly`, `scalePoly`, `negPoly`,
   `subPoly`, `mulMonPoly`, `sumPolys`, `mulPoly`, `powPoly`, and soundness lemmas for `evalPoly`.
3. **Three-variable Jacobian generator extraction**: `Poly3`, `degLinearJacPoly3`, and
   `jacGenList` proved equal to `degLinearJacobian (genericMatrix 3) d` and its nonzero-multi-degree
   coefficients `jacobianCoeff d 3 α ∈ jacobianIdeal d 3`.
4. **Certificate verification**: `checkIdealCert` and `checkIdealBatch`, proving ideal membership
   `evalPoly target ∈ I` in `ParamRing 3` from a single kernel-reducible boolean check.

## Main declarations

- `SparsePoly`, `varMon`, `evalMon`, `evalPoly`, `addPoly`, `scalePoly`, `mulMonPoly`, `sumPolys`,
  `mulPoly`, `powPoly`: base-64 sparse polynomial arithmetic and `ParamRing 3` evaluation.
- `Poly3`, `evalPoly3`, `degLinearJacPoly3`, `jacGenList`,
  `mem_jacobianIdeal_of_mem_jacGenList`: computable extraction of `J_{d, 3}` generators.
- `checkIdealCert`, `checkIdealBatch`, `evalPoly_mem_of_checkIdealCert`,
  `evalPoly_mem_of_checkIdealBatch`: certified ideal membership reflection theorems.

## Source correspondence

- Supporting computable polynomial reflection for Section 5 (``,
  `main.tex:427-488`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Base-64 Packed Monomials in Nine Parameters -/

section Monomial9

/-- Extract the `k`-th base-64 digit of a packed 9-variable monomial `m`. -/
@[expose] def monDigit (m k : ℕ) : ℕ :=
  (m / 64 ^ k) % 64

/-- Packed monomial representing the single parameter $a_{i,j}$ (`3 * i + j`). -/
@[expose] def varMon (i j : Fin 3) : ℕ :=
  64 ^ (3 * i.1 + j.1)

/-- Check that `m < 64 ^ 9` and every coordinate digit of `m` is at most `b`. -/
@[expose] def monMaxDigit (m b : ℕ) : Bool :=
  (m < 64 ^ 9) && (List.finRange 9).all fun k ↦ monDigit m k.1 ≤ b

/-- Evaluate a base-64 packed monomial `m` into `ParamRing 3`. -/
noncomputable def evalMon (m : ℕ) : ParamRing 3 :=
  ∏ k : Fin 9,
    paramVar ⟨k.1 / 3, Nat.div_lt_of_lt_mul k.2⟩ ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩ ^
      monDigit m k.1

theorem evalMon_zero : evalMon 0 = 1 := by
  simp [evalMon, monDigit]

private theorem div_pow64_add (m₁ m₂ k : ℕ)
    (h : ∀ j < k, monDigit m₁ j + monDigit m₂ j < 64) :
    (m₁ + m₂) / 64 ^ k = m₁ / 64 ^ k + m₂ / 64 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hrem := h k (Nat.lt_succ_self k)
    dsimp only [monDigit] at hrem
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, hk]
    omega

theorem monDigit_add_of_lt {m₁ m₂ k : ℕ}
    (h : ∀ j ≤ k, monDigit m₁ j + monDigit m₂ j < 64) :
    monDigit (m₁ + m₂) k = monDigit m₁ k + monDigit m₂ k := by
  have hdiv := div_pow64_add m₁ m₂ k fun j hj ↦ h j hj.le
  have hk := h k (le_refl k)
  dsimp only [monDigit] at hk ⊢
  rw [hdiv]
  omega

private theorem monMaxDigit_lt_64_pow {m b : ℕ} (hm : monMaxDigit m b = true) :
    m < 64 ^ 9 := by
  rw [monMaxDigit, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1

private theorem monMaxDigit_digit_le {m b : ℕ} (hm : monMaxDigit m b = true) (k : Fin 9) :
    monDigit m k.1 ≤ b := by
  rw [monMaxDigit, Bool.and_eq_true, List.all_eq_true] at hm
  exact decide_eq_true_eq.mp (hm.2 k (List.mem_finRange k))

theorem monMaxDigit_add {m₁ m₂ b₁ b₂ : ℕ}
    (h₁ : monMaxDigit m₁ b₁ = true) (h₂ : monMaxDigit m₂ b₂ = true) (hb : b₁ + b₂ < 64) :
    monMaxDigit (m₁ + m₂) (b₁ + b₂) = true := by
  have hlt₁ := monMaxDigit_lt_64_pow h₁
  have hlt₂ := monMaxDigit_lt_64_pow h₂
  have hsum : ∀ j < 9, monDigit m₁ j + monDigit m₂ j < 64 := by
    intro j hj
    have hd₁ : monDigit m₁ j ≤ b₁ := monMaxDigit_digit_le h₁ ⟨j, hj⟩
    have hd₂ : monDigit m₂ j ≤ b₂ := monMaxDigit_digit_le h₂ ⟨j, hj⟩
    omega
  have hdiv9 : (m₁ + m₂) / 64 ^ 9 = 0 := by
    rw [div_pow64_add m₁ m₂ 9 hsum, Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂]
  have hlt_sum : m₁ + m₂ < 64 ^ 9 := by
    by_contra! hge
    have h1 : 1 ≤ (m₁ + m₂) / 64 ^ 9 := Nat.div_pos hge (by positivity)
    omega
  rw [monMaxDigit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hlt_sum, fun k _ ↦ ?_⟩
  rw [decide_eq_true_eq, monDigit_add_of_lt fun j hj ↦ hsum j (lt_of_le_of_lt hj k.2)]
  have hd₁ : monDigit m₁ k.1 ≤ b₁ := monMaxDigit_digit_le h₁ k
  have hd₂ : monDigit m₂ k.1 ≤ b₂ := monMaxDigit_digit_le h₂ k
  omega

theorem evalMon_add {m₁ m₂ b₁ b₂ : ℕ}
    (h₁ : monMaxDigit m₁ b₁ = true) (h₂ : monMaxDigit m₂ b₂ = true) (hb : b₁ + b₂ < 64) :
    evalMon (m₁ + m₂) = evalMon m₁ * evalMon m₂ := by
  have hsum : ∀ j < 9, monDigit m₁ j + monDigit m₂ j < 64 := by
    intro j hj
    have hd₁ : monDigit m₁ j ≤ b₁ := monMaxDigit_digit_le h₁ ⟨j, hj⟩
    have hd₂ : monDigit m₂ j ≤ b₂ := monMaxDigit_digit_le h₂ ⟨j, hj⟩
    omega
  rw [evalMon, evalMon, evalMon, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [monDigit_add_of_lt fun j hj ↦ hsum j (lt_of_le_of_lt hj k.2), pow_add]

theorem monMaxDigit_zero : monMaxDigit 0 0 = true := by decide

theorem monMaxDigit_varMon (i j : Fin 3) : monMaxDigit (varMon i j) 1 = true := by
  fin_cases i <;> fin_cases j <;> decide

theorem evalMon_varMon (i j : Fin 3) : evalMon (varMon i j) = paramVar i j := by
  let k₀ : Fin 9 := ⟨3 * i.1 + j.1, by omega⟩
  have hdigit_self : monDigit (varMon i j) k₀.1 = 1 := by
    dsimp [monDigit, varMon, k₀]
    rw [Nat.div_self (by positivity)]
  have hdigit_ne : ∀ k : Fin 9, k ≠ k₀ → monDigit (varMon i j) k.1 = 0 := by
    intro k hk
    have hne : k.1 ≠ k₀.1 := Fin.val_ne_of_ne hk
    dsimp [monDigit, varMon, k₀]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k₀.1 - k.1 ≠ 0)
      have hexp : k₀.1 = (t + 1) + k.1 := by omega
      have hpow : 64 ^ k₀.1 = 64 ^ (t + 1) * 64 ^ k.1 := by
        rw [hexp, pow_add]
      rw [hpow, Nat.mul_div_cancel _ (by positivity), pow_succ, Nat.mul_mod_left]
    · have hpow_lt : 64 ^ k₀.1 < 64 ^ k.1 := Nat.pow_lt_pow_right (by omega) hgt
      rw [Nat.div_eq_of_lt hpow_lt]
  rw [evalMon, Finset.prod_eq_single k₀]
  · rw [hdigit_self, pow_one]
    congr 1 <;> apply Fin.ext <;> dsimp [k₀] <;> omega
  · intro k _ hk
    rw [hdigit_ne k hk, pow_zero]
  · intro h
    exact absurd (Finset.mem_univ k₀) h

theorem monMaxDigit_mono {m b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (hm : monMaxDigit m b₁ = true) :
    monMaxDigit m b₂ = true := by
  rw [monMaxDigit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm ⊢
  refine ⟨hm.1, fun k hk ↦ ?_⟩
  have hk' := decide_eq_true_eq.mp (hm.2 k hk)
  exact decide_eq_true_eq.mpr (hk'.trans hb)

end Monomial9

/-! ### 2. Sparse Polynomials over `ℤ` in Packed Nine-Variable Monomials -/

section SparsePolySection

/-- Sparse polynomial in 9 parameters represented as `(packed_monomial, coeff)` pairs. -/
abbrev SparsePoly : Type := List (ℕ × ℤ)

/-- Evaluate a `SparsePoly` into `ParamRing 3`. -/
noncomputable def evalPoly (p : SparsePoly) : ParamRing 3 :=
  (p.map fun mc ↦ MvPolynomial.C (mc.2 : ℚ) * evalMon mc.1).sum

@[simp]
theorem evalPoly_nil : evalPoly [] = 0 := by simp [evalPoly]

@[simp]
theorem evalPoly_cons (m : ℕ) (c : ℤ) (t : SparsePoly) :
    evalPoly ((m, c) :: t) = MvPolynomial.C (c : ℚ) * evalMon m + evalPoly t := by
  simp [evalPoly]

/-- Check that every monomial in `p` has all coordinate digits at most `b`. -/
@[expose] def polyMaxDigit (b : ℕ) (p : SparsePoly) : Bool :=
  p.all fun mc ↦ monMaxDigit mc.1 b

theorem polyMaxDigit_nil (b : ℕ) : polyMaxDigit b [] = true := rfl

theorem polyMaxDigit_cons {b m : ℕ} {c : ℤ} {t : SparsePoly} :
    polyMaxDigit b ((m, c) :: t) = true ↔
      monMaxDigit m b = true ∧ polyMaxDigit b t = true := by
  simp [polyMaxDigit]

theorem polyMaxDigit_mono {p : SparsePoly} {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    (hp : polyMaxDigit b₁ p = true) : polyMaxDigit b₂ p = true := by
  rw [polyMaxDigit, List.all_eq_true] at hp ⊢
  intro mc hmc
  exact monMaxDigit_mono hb (hp mc hmc)

/-- Sorted-merge cons insertion into a `SparsePoly` given tail adder `rec_t₁`. -/
@[expose] def addPolyCons (m₁ : ℕ) (c₁ : ℤ) (t₁ : SparsePoly)
    (rec_t₁ : SparsePoly → SparsePoly) : SparsePoly → SparsePoly
  | [] => (m₁, c₁) :: t₁
  | (m₂, c₂) :: t₂ =>
    if m₁ < m₂ then (m₁, c₁) :: rec_t₁ ((m₂, c₂) :: t₂)
    else if m₂ < m₁ then (m₂, c₂) :: addPolyCons m₁ c₁ t₁ rec_t₁ t₂
    else
      let c := c₁ + c₂
      if c == 0 then rec_t₁ t₂ else (m₁, c) :: rec_t₁ t₂

/-- Sorted-merge addition of two `SparsePoly`s (canceling zero terms). -/
@[expose] def addPoly : SparsePoly → SparsePoly → SparsePoly
  | [], q => q
  | (m₁, c₁) :: t₁, q => addPolyCons m₁ c₁ t₁ (addPoly t₁) q

private theorem evalPoly_addPolyCons (m₁ : ℕ) (c₁ : ℤ) (t₁ : SparsePoly)
    (rec_t₁ : SparsePoly → SparsePoly)
    (hrec : ∀ q, evalPoly (rec_t₁ q) = evalPoly t₁ + evalPoly q) (q : SparsePoly) :
    evalPoly (addPolyCons m₁ c₁ t₁ rec_t₁ q) = evalPoly ((m₁, c₁) :: t₁) + evalPoly q := by
  induction q with
  | nil => simp [addPolyCons]
  | cons mc₂ t₂ ih =>
    rcases mc₂ with ⟨m₂, c₂⟩
    rw [addPolyCons]
    split_ifs with h1 h2
    · rw [evalPoly_cons, hrec, evalPoly_cons, evalPoly_cons]; ring
    · rw [evalPoly_cons, ih]
      conv_rhs => rw [add_comm, evalPoly_cons]
      ring
    · dsimp only
      have heq : m₁ = m₂ := by omega
      subst heq
      split_ifs with h3
      · have hcz : c₁ + c₂ = 0 := by simpa using h3
        rw [hrec, evalPoly_cons, evalPoly_cons]
        have hrat : (c₁ : ℚ) + (c₂ : ℚ) = 0 := by exact_mod_cast hcz
        calc
          evalPoly t₁ + evalPoly t₂ =
              (MvPolynomial.C ((c₁ : ℚ) + (c₂ : ℚ)) * evalMon m₁) +
                (evalPoly t₁ + evalPoly t₂) := by
            rw [hrat, map_zero, zero_mul, zero_add]
          _ = (MvPolynomial.C (c₁ : ℚ) * evalMon m₁ + evalPoly t₁) +
              (MvPolynomial.C (c₂ : ℚ) * evalMon m₁ + evalPoly t₂) := by
            rw [map_add]; ring
      · rw [evalPoly_cons, hrec, evalPoly_cons, evalPoly_cons, Int.cast_add, map_add]
        ring

theorem evalPoly_addPoly (p q : SparsePoly) :
    evalPoly (addPoly p q) = evalPoly p + evalPoly q := by
  induction p generalizing q with
  | nil => simp [addPoly]
  | cons mc₁ t₁ ih =>
    rcases mc₁ with ⟨m₁, c₁⟩
    exact evalPoly_addPolyCons m₁ c₁ t₁ (addPoly t₁) ih q

private theorem polyMaxDigit_addPolyCons {b m₁ : ℕ} (c₁ : ℤ) {t₁ : SparsePoly}
    (hm₁ : monMaxDigit m₁ b = true) (ht₁ : polyMaxDigit b t₁ = true)
    (rec_t₁ : SparsePoly → SparsePoly)
    (hrec : ∀ q, polyMaxDigit b q = true → polyMaxDigit b (rec_t₁ q) = true)
    {q : SparsePoly} (hq : polyMaxDigit b q = true) :
    polyMaxDigit b (addPolyCons m₁ c₁ t₁ rec_t₁ q) = true := by
  induction q with
  | nil =>
    rw [addPolyCons, polyMaxDigit_cons]
    exact ⟨hm₁, ht₁⟩
  | cons mc₂ t₂ ih =>
    rcases mc₂ with ⟨m₂, c₂⟩
    rw [polyMaxDigit_cons] at hq
    rw [addPolyCons]
    split_ifs
    · rw [polyMaxDigit_cons]
      exact ⟨hm₁, hrec ((m₂, c₂) :: t₂) (polyMaxDigit_cons.mpr hq)⟩
    · rw [polyMaxDigit_cons]
      exact ⟨hq.1, ih hq.2⟩
    · dsimp only
      split_ifs
      · exact hrec t₂ hq.2
      · rw [polyMaxDigit_cons]
        exact ⟨hm₁, hrec t₂ hq.2⟩

theorem polyMaxDigit_addPoly {b : ℕ} (p q : SparsePoly)
    (hp : polyMaxDigit b p = true) (hq : polyMaxDigit b q = true) :
    polyMaxDigit b (addPoly p q) = true := by
  induction p generalizing q with
  | nil => simpa [addPoly] using hq
  | cons mc₁ t₁ ih =>
    rcases mc₁ with ⟨m₁, c₁⟩
    rw [polyMaxDigit_cons] at hp
    exact polyMaxDigit_addPolyCons c₁ hp.1 hp.2 (addPoly t₁) (fun r hr ↦ ih r hp.2 hr) hq

/-- Scale a `SparsePoly` by an integer `s`. -/
@[expose] def scalePoly (s : ℤ) (p : SparsePoly) : SparsePoly :=
  if s == 0 then [] else p.map fun mc ↦ (mc.1, s * mc.2)

theorem evalPoly_scalePoly (s : ℤ) (p : SparsePoly) :
    evalPoly (scalePoly s p) = MvPolynomial.C (s : ℚ) * evalPoly p := by
  rw [scalePoly]
  by_cases hs : s = 0
  · subst hs; simp
  · have hbeq : (s == 0) = false := beq_false_of_ne hs
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp
    | cons mc t ih =>
      rcases mc with ⟨m, c⟩
      simp only [List.map_cons, evalPoly_cons, ih, Int.cast_mul, map_mul]
      ring

theorem polyMaxDigit_scalePoly {b : ℕ} (s : ℤ) (p : SparsePoly)
    (hp : polyMaxDigit b p = true) : polyMaxDigit b (scalePoly s p) = true := by
  rw [scalePoly]
  split_ifs
  · rfl
  · rw [polyMaxDigit, List.all_eq_true] at hp ⊢
    intro mc hmc
    rcases List.mem_map.mp hmc with ⟨mc', hmc', rfl⟩
    exact hp mc' hmc'

/-- Negate a `SparsePoly`. -/
@[expose] def negPoly (p : SparsePoly) : SparsePoly :=
  scalePoly (-1) p

theorem evalPoly_negPoly (p : SparsePoly) : evalPoly (negPoly p) = -evalPoly p := by
  rw [negPoly, evalPoly_scalePoly]
  simp

theorem polyMaxDigit_negPoly {b : ℕ} (p : SparsePoly) (hp : polyMaxDigit b p = true) :
    polyMaxDigit b (negPoly p) = true :=
  polyMaxDigit_scalePoly (-1) p hp

/-- Subtract two `SparsePoly`s. -/
@[expose] def subPoly (p q : SparsePoly) : SparsePoly :=
  addPoly p (negPoly q)

theorem evalPoly_subPoly (p q : SparsePoly) :
    evalPoly (subPoly p q) = evalPoly p - evalPoly q := by
  rw [subPoly, evalPoly_addPoly, evalPoly_negPoly, sub_eq_add_neg]

theorem polyMaxDigit_subPoly {b : ℕ} (p q : SparsePoly)
    (hp : polyMaxDigit b p = true) (hq : polyMaxDigit b q = true) :
    polyMaxDigit b (subPoly p q) = true :=
  polyMaxDigit_addPoly p (negPoly q) hp (polyMaxDigit_negPoly q hq)

/-- Multiply a `SparsePoly` by a single term `c * mon(m)`. -/
@[expose] def mulMonPoly (c : ℤ) (m : ℕ) (p : SparsePoly) : SparsePoly :=
  if c == 0 then [] else p.map fun mc ↦ (m + mc.1, c * mc.2)

theorem evalPoly_mulMonPoly {c : ℤ} {m b₁ b₂ : ℕ} {p : SparsePoly}
    (hm : monMaxDigit m b₁ = true) (hp : polyMaxDigit b₂ p = true) (hb : b₁ + b₂ < 64) :
    evalPoly (mulMonPoly c m p) = MvPolynomial.C (c : ℚ) * evalMon m * evalPoly p := by
  rw [mulMonPoly]
  by_cases hc : c = 0
  · subst hc; simp
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp
    | cons mc t ih =>
      rcases mc with ⟨pm, pc⟩
      rw [polyMaxDigit_cons] at hp
      simp only [List.map_cons, evalPoly_cons, ih hp.2, Int.cast_mul, map_mul]
      rw [evalMon_add hm hp.1 hb]
      ring

theorem polyMaxDigit_mulMonPoly {c : ℤ} {m b₁ b₂ : ℕ} {p : SparsePoly}
    (hm : monMaxDigit m b₁ = true) (hp : polyMaxDigit b₂ p = true) (hb : b₁ + b₂ < 64) :
    polyMaxDigit (b₁ + b₂) (mulMonPoly c m p) = true := by
  rw [mulMonPoly]
  split_ifs
  · rfl
  · rw [polyMaxDigit, List.all_eq_true] at hp ⊢
    intro mc hmc
    rcases List.mem_map.mp hmc with ⟨mc', hmc', rfl⟩
    exact monMaxDigit_add hm (hp mc' hmc') hb

/-- Pairwise adjacent merge pass for balanced list summation. -/
@[expose] def pairMerge : List SparsePoly → List SparsePoly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => addPoly p q :: pairMerge rest

/-- Bounded iterative pairwise merge summation of a list of `SparsePoly`s. -/
@[expose] def sumPolysGo : ℕ → List SparsePoly → SparsePoly
  | 0, ps => ps.foldl addPoly []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, ps => sumPolysGo n (pairMerge ps)

/-- Balanced tree sum of a list of `SparsePoly`s. -/
@[expose] def sumPolys (ps : List SparsePoly) : SparsePoly :=
  sumPolysGo ps.length ps

private theorem evalPoly_pairMerge (ps : List SparsePoly) :
    ((pairMerge ps).map evalPoly).sum = (ps.map evalPoly).sum := by
  match ps with
  | [] => rfl
  | [p] => rfl
  | p :: q :: rest =>
    simp only [pairMerge, List.map_cons, List.sum_cons, evalPoly_addPoly]
    rw [evalPoly_pairMerge rest, add_assoc]

private theorem polyMaxDigit_pairMerge {b : ℕ} {ps : List SparsePoly}
    (hps : ∀ p ∈ ps, polyMaxDigit b p = true) :
    ∀ p ∈ pairMerge ps, polyMaxDigit b p = true := by
  match ps with
  | [] => intro p hp; simp [pairMerge] at hp
  | [q] =>
    intro p hp
    simp only [pairMerge, List.mem_singleton] at hp
    subst hp
    exact hps p (by simp)
  | p :: q :: rest =>
    intro r hr
    simp only [pairMerge, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact polyMaxDigit_addPoly p q (hps p (by simp)) (hps q (by simp))
    · exact polyMaxDigit_pairMerge (fun x hx ↦ hps x (by simp [hx])) r hr'

private theorem evalPoly_foldl_addPoly (acc : SparsePoly) (ps : List SparsePoly) :
    evalPoly (ps.foldl addPoly acc) = evalPoly acc + (ps.map evalPoly).sum := by
  induction ps generalizing acc with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalPoly_addPoly, add_assoc]

private theorem polyMaxDigit_foldl_addPoly {b : ℕ} (acc : SparsePoly) (ps : List SparsePoly)
    (hacc : polyMaxDigit b acc = true) (hps : ∀ p ∈ ps, polyMaxDigit b p = true) :
    polyMaxDigit b (ps.foldl addPoly acc) = true := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    exact ih _ (polyMaxDigit_addPoly acc p hacc (hps p (by simp))) fun x hx ↦ hps x (by simp [hx])

private theorem evalPoly_sumPolysGo (n : ℕ) (ps : List SparsePoly) :
    evalPoly (sumPolysGo n ps) = (ps.map evalPoly).sum := by
  induction n generalizing ps with
  | zero =>
    rw [sumPolysGo, evalPoly_foldl_addPoly, evalPoly_nil, zero_add]
  | succ n ih =>
    cases ps with
    | nil => simp [sumPolysGo]
    | cons p rest =>
      cases rest with
      | nil => simp [sumPolysGo]
      | cons q rest' =>
        change evalPoly (sumPolysGo n (pairMerge (p :: q :: rest'))) = _
        rw [ih, evalPoly_pairMerge]

private theorem polyMaxDigit_sumPolysGo {b : ℕ} (n : ℕ) (ps : List SparsePoly)
    (hps : ∀ p ∈ ps, polyMaxDigit b p = true) :
    polyMaxDigit b (sumPolysGo n ps) = true := by
  induction n generalizing ps with
  | zero =>
    exact polyMaxDigit_foldl_addPoly [] ps (polyMaxDigit_nil b) hps
  | succ n ih =>
    cases ps with
    | nil => exact polyMaxDigit_nil b
    | cons p rest =>
      cases rest with
      | nil => exact hps p (by simp)
      | cons q rest' =>
        change polyMaxDigit b (sumPolysGo n (pairMerge (p :: q :: rest'))) = true
        exact ih _ (polyMaxDigit_pairMerge hps)

theorem evalPoly_sumPolys (ps : List SparsePoly) :
    evalPoly (sumPolys ps) = (ps.map evalPoly).sum :=
  evalPoly_sumPolysGo ps.length ps

theorem polyMaxDigit_sumPolys {b : ℕ} (ps : List SparsePoly)
    (hps : ∀ p ∈ ps, polyMaxDigit b p = true) :
    polyMaxDigit b (sumPolys ps) = true :=
  polyMaxDigit_sumPolysGo ps.length ps hps

/-- Multiply two `SparsePoly`s via balanced term-list summation. -/
@[expose] def mulPoly (p q : SparsePoly) : SparsePoly :=
  sumPolys (p.map fun mc ↦ mulMonPoly mc.2 mc.1 q)

theorem evalPoly_mulPoly {p q : SparsePoly} {b₁ b₂ : ℕ}
    (hp : polyMaxDigit b₁ p = true) (hq : polyMaxDigit b₂ q = true) (hb : b₁ + b₂ < 64) :
    evalPoly (mulPoly p q) = evalPoly p * evalPoly q := by
  rw [mulPoly, evalPoly_sumPolys, List.map_map]
  induction p with
  | nil => simp
  | cons mc t ih =>
    rcases mc with ⟨m, c⟩
    rw [polyMaxDigit_cons] at hp
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, evalPoly_cons]
    rw [evalPoly_mulMonPoly hp.1 hq hb, ih hp.2, add_mul]

theorem polyMaxDigit_mulPoly {p q : SparsePoly} {b₁ b₂ : ℕ}
    (hp : polyMaxDigit b₁ p = true) (hq : polyMaxDigit b₂ q = true) (hb : b₁ + b₂ < 64) :
    polyMaxDigit (b₁ + b₂) (mulPoly p q) = true := by
  rw [mulPoly]
  refine polyMaxDigit_sumPolys _ fun r hr ↦ ?_
  rcases List.mem_map.mp hr with ⟨⟨m, c⟩, hmc, rfl⟩
  rw [polyMaxDigit, List.all_eq_true] at hp
  exact polyMaxDigit_mulMonPoly (hp (m, c) hmc) hq hb

/-- Power of a `SparsePoly`. -/
@[expose] def powPoly (p : SparsePoly) : ℕ → SparsePoly
  | 0 => [(0, 1)]
  | n + 1 => mulPoly (powPoly p n) p

theorem evalPoly_powPoly {p : SparsePoly} {b n : ℕ}
    (hp : polyMaxDigit b p = true) (hbn : n * b < 64) :
    evalPoly (powPoly p n) = evalPoly p ^ n ∧ polyMaxDigit (n * b) (powPoly p n) = true := by
  induction n with
  | zero =>
    refine ⟨by simp [powPoly, evalMon_zero], ?_⟩
    simp [powPoly, polyMaxDigit_cons, monMaxDigit_zero, polyMaxDigit_nil]
  | succ n ih =>
    obtain ⟨heval, hbd⟩ := ih (by nlinarith)
    have hadd : n * b + b = (n + 1) * b := by ring
    have hmul_lt : n * b + b < 64 := by omega
    refine ⟨?_, ?_⟩
    · rw [powPoly, evalPoly_mulPoly hbd hp hmul_lt, heval, pow_succ]
    · rw [powPoly, ← hadd]
      exact polyMaxDigit_mulPoly hbd hp hmul_lt

end SparsePolySection

/-! ### 3. Three-Variable Polynomials and Computable `J_{d, 3}` Generators -/

section PolyThreeSection

/-- Three-variable polynomial in `x₀, x₁, x₂` with `SparsePoly` coefficients, keys base-64. -/
abbrev Poly3 : Type := List (ℕ × SparsePoly)

/-- Pack a triple `(a₀, a₁, a₂)` into base-64 `ℕ`. -/
@[expose] def pack3 (a₀ a₁ a₂ : ℕ) : ℕ :=
  a₀ + 64 * a₁ + 4096 * a₂

/-- Extract the `k`-th base-64 coordinate (`0, 1, 2`) of a `Poly3` monomial key. -/
@[expose] def digit3 (a k : ℕ) : ℕ :=
  (a / 64 ^ k) % 64

/-- Unpack a `Poly3` monomial key to `Fin 3 →₀ ℕ`. -/
noncomputable def unpack3 (a : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (digit3 a 0) + Finsupp.single 1 (digit3 a 1) + Finsupp.single 2 (digit3 a 2)

/-- Evaluate a `Poly3` monomial key into `MvPolynomial (Fin 3) (ParamRing 3)`. -/
noncomputable def evalMon3 (a : ℕ) : MvPolynomial (Fin 3) (ParamRing 3) :=
  MvPolynomial.monomial (unpack3 a) 1

theorem evalMon3_zero : evalMon3 0 = 1 := by
  simp [evalMon3, unpack3, digit3]

private theorem unpack3_pack3 {a₀ a₁ a₂ : ℕ} (h₀ : a₀ < 64) (h₁ : a₁ < 64) (h₂ : a₂ < 64) :
    unpack3 (pack3 a₀ a₁ a₂) =
      Finsupp.single 0 a₀ + Finsupp.single 1 a₁ + Finsupp.single 2 a₂ := by
  have hd0 : digit3 (pack3 a₀ a₁ a₂) 0 = a₀ := by
    dsimp [digit3, pack3]; omega
  have hd1 : digit3 (pack3 a₀ a₁ a₂) 1 = a₁ := by
    dsimp [digit3, pack3]; omega
  have hd2 : digit3 (pack3 a₀ a₁ a₂) 2 = a₂ := by
    dsimp [digit3, pack3]; omega
  rw [unpack3, hd0, hd1, hd2]

theorem unpack3_single (j : Fin 3) :
    unpack3 (64 ^ j.1) = Finsupp.single j 1 := by
  fin_cases j
  · have h : (64 ^ 0 : ℕ) = pack3 1 0 0 := rfl
    rw [h, unpack3_pack3 (by omega) (by omega) (by omega)]
    simp
  · have h : (64 ^ 1 : ℕ) = pack3 0 1 0 := rfl
    rw [h, unpack3_pack3 (by omega) (by omega) (by omega)]
    simp
  · have h : (64 ^ 2 : ℕ) = pack3 0 0 1 := rfl
    rw [h, unpack3_pack3 (by omega) (by omega) (by omega)]
    simp

theorem evalMon3_single (j : Fin 3) :
    evalMon3 (64 ^ j.1) = MvPolynomial.X j := by
  rw [evalMon3, unpack3_single]
  rfl

/-- Check that `a < 64 ^ 3` and every coordinate of `a` is at most `b`. -/
@[expose] def mon3MaxDigit (a b : ℕ) : Bool :=
  (a < 64 ^ 3) && (digit3 a 0 ≤ b) && (digit3 a 1 ≤ b) && (digit3 a 2 ≤ b)

private theorem mon3MaxDigit_lt {a b : ℕ} (ha : mon3MaxDigit a b = true) : a < 64 ^ 3 := by
  rw [mon3MaxDigit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ha
  exact decide_eq_true_eq.mp ha.1.1.1

private theorem mon3MaxDigit_d0 {a b : ℕ} (ha : mon3MaxDigit a b = true) : digit3 a 0 ≤ b := by
  rw [mon3MaxDigit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ha
  exact decide_eq_true_eq.mp ha.1.1.2

private theorem mon3MaxDigit_d1 {a b : ℕ} (ha : mon3MaxDigit a b = true) : digit3 a 1 ≤ b := by
  rw [mon3MaxDigit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ha
  exact decide_eq_true_eq.mp ha.1.2

private theorem mon3MaxDigit_d2 {a b : ℕ} (ha : mon3MaxDigit a b = true) : digit3 a 2 ≤ b := by
  rw [mon3MaxDigit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ha
  exact decide_eq_true_eq.mp ha.2

theorem mon3MaxDigit_mono {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (ha : mon3MaxDigit a b₁ = true) :
    mon3MaxDigit a b₂ = true := by
  have hlt := mon3MaxDigit_lt ha
  have d0 := mon3MaxDigit_d0 ha
  have d1 := mon3MaxDigit_d1 ha
  have d2 := mon3MaxDigit_d2 ha
  rw [mon3MaxDigit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true_eq.mpr hlt, decide_eq_true_eq.mpr (d0.trans hb)⟩,
    decide_eq_true_eq.mpr (d1.trans hb)⟩, decide_eq_true_eq.mpr (d2.trans hb)⟩

theorem mon3MaxDigit_add {a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : mon3MaxDigit a₁ b₁ = true) (h₂ : mon3MaxDigit a₂ b₂ = true) (hb : b₁ + b₂ < 64) :
    mon3MaxDigit (a₁ + a₂) (b₁ + b₂) = true := by
  have hlt₁ := mon3MaxDigit_lt h₁
  have hlt₂ := mon3MaxDigit_lt h₂
  have d0₁ := mon3MaxDigit_d0 h₁; have d0₂ := mon3MaxDigit_d0 h₂
  have d1₁ := mon3MaxDigit_d1 h₁; have d1₂ := mon3MaxDigit_d1 h₂
  have d2₁ := mon3MaxDigit_d2 h₁; have d2₂ := mon3MaxDigit_d2 h₂
  have hsum : ∀ j < 3, monDigit a₁ j + monDigit a₂ j < 64 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      dsimp only [monDigit] <;> change digit3 a₁ _ + digit3 a₂ _ < 64 <;> omega
  have hdiv3 : (a₁ + a₂) / 64 ^ 3 = 0 := by
    rw [div_pow64_add a₁ a₂ 3 hsum, Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂]
  have hlt_sum : a₁ + a₂ < 64 ^ 3 := by
    by_contra! hge
    have h1 : 1 ≤ (a₁ + a₂) / 64 ^ 3 := Nat.div_pos hge (by positivity)
    omega
  rw [mon3MaxDigit, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨decide_eq_true_eq.mpr hlt_sum, decide_eq_true_eq.mpr ?_⟩,
    decide_eq_true_eq.mpr ?_⟩, decide_eq_true_eq.mpr ?_⟩
  · change monDigit (a₁ + a₂) 0 ≤ b₁ + b₂
    rw [monDigit_add_of_lt fun j hj ↦ hsum j (by omega)]
    exact Nat.add_le_add d0₁ d0₂
  · change monDigit (a₁ + a₂) 1 ≤ b₁ + b₂
    rw [monDigit_add_of_lt fun j hj ↦ hsum j (by omega)]
    exact Nat.add_le_add d1₁ d1₂
  · change monDigit (a₁ + a₂) 2 ≤ b₁ + b₂
    rw [monDigit_add_of_lt fun j hj ↦ hsum j (by omega)]
    exact Nat.add_le_add d2₁ d2₂

theorem unpack3_add {a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : mon3MaxDigit a₁ b₁ = true) (h₂ : mon3MaxDigit a₂ b₂ = true) (hb : b₁ + b₂ < 64) :
    unpack3 (a₁ + a₂) = unpack3 a₁ + unpack3 a₂ := by
  have d0₁ := mon3MaxDigit_d0 h₁; have d0₂ := mon3MaxDigit_d0 h₂
  have d1₁ := mon3MaxDigit_d1 h₁; have d1₂ := mon3MaxDigit_d1 h₂
  have d2₁ := mon3MaxDigit_d2 h₁; have d2₂ := mon3MaxDigit_d2 h₂
  have hsum : ∀ j < 3, monDigit a₁ j + monDigit a₂ j < 64 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      dsimp only [monDigit] <;> change digit3 a₁ _ + digit3 a₂ _ < 64 <;> omega
  rw [unpack3, unpack3, unpack3]
  have hd0 : digit3 (a₁ + a₂) 0 = digit3 a₁ 0 + digit3 a₂ 0 :=
    monDigit_add_of_lt fun j hj ↦ hsum j (by omega)
  have hd1 : digit3 (a₁ + a₂) 1 = digit3 a₁ 1 + digit3 a₂ 1 :=
    monDigit_add_of_lt fun j hj ↦ hsum j (by omega)
  have hd2 : digit3 (a₁ + a₂) 2 = digit3 a₁ 2 + digit3 a₂ 2 :=
    monDigit_add_of_lt fun j hj ↦ hsum j (by omega)
  rw [hd0, hd1, hd2, Finsupp.single_add, Finsupp.single_add, Finsupp.single_add]
  abel

theorem evalMon3_add {a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : mon3MaxDigit a₁ b₁ = true) (h₂ : mon3MaxDigit a₂ b₂ = true) (hb : b₁ + b₂ < 64) :
    evalMon3 (a₁ + a₂) = evalMon3 a₁ * evalMon3 a₂ := by
  rw [evalMon3, evalMon3, evalMon3, unpack3_add h₁ h₂ hb,
    MvPolynomial.monomial_mul_monomial, mul_one]

/-- Evaluate a `Poly3` into `MvPolynomial (Fin 3) (ParamRing 3)`. -/
noncomputable def evalPoly3 (P : Poly3) : MvPolynomial (Fin 3) (ParamRing 3) :=
  (P.map fun ap ↦ MvPolynomial.C (evalPoly ap.2) * evalMon3 ap.1).sum

@[simp]
theorem evalPoly3_nil : evalPoly3 [] = 0 := by simp [evalPoly3]

@[simp]
theorem evalPoly3_cons (a : ℕ) (p : SparsePoly) (t : Poly3) :
    evalPoly3 ((a, p) :: t) = MvPolynomial.C (evalPoly p) * evalMon3 a + evalPoly3 t := by
  simp [evalPoly3]

/-- Bound predicate `(deg_x ≤ bx, deg_a ≤ ba)` for `Poly3`. -/
@[expose] def poly3Bound (bx ba : ℕ) (P : Poly3) : Bool :=
  P.all fun ap ↦ mon3MaxDigit ap.1 bx && polyMaxDigit ba ap.2

theorem poly3Bound_nil (bx ba : ℕ) : poly3Bound bx ba [] = true := rfl

theorem poly3Bound_cons {bx ba a : ℕ} {p : SparsePoly} {t : Poly3} :
    poly3Bound bx ba ((a, p) :: t) = true ↔
      mon3MaxDigit a bx = true ∧ polyMaxDigit ba p = true ∧ poly3Bound bx ba t = true := by
  simp [poly3Bound, Bool.and_eq_true, and_assoc]

/-- Sorted-merge cons insertion into a `Poly3` given tail adder `rec_t₁`. -/
@[expose] def addPoly3Cons (a₁ : ℕ) (p₁ : SparsePoly) (t₁ : Poly3)
    (rec_t₁ : Poly3 → Poly3) : Poly3 → Poly3
  | [] => (a₁, p₁) :: t₁
  | (a₂, p₂) :: t₂ =>
    if a₁ < a₂ then (a₁, p₁) :: rec_t₁ ((a₂, p₂) :: t₂)
    else if a₂ < a₁ then (a₂, p₂) :: addPoly3Cons a₁ p₁ t₁ rec_t₁ t₂
    else
      let p := addPoly p₁ p₂
      if p.isEmpty then rec_t₁ t₂ else (a₁, p) :: rec_t₁ t₂

/-- Sorted-merge addition of two `Poly3`s. -/
@[expose] def addPoly3 : Poly3 → Poly3 → Poly3
  | [], q => q
  | (a₁, p₁) :: t₁, q => addPoly3Cons a₁ p₁ t₁ (addPoly3 t₁) q

private theorem evalPoly3_addPoly3Cons (a₁ : ℕ) (p₁ : SparsePoly) (t₁ : Poly3)
    (rec_t₁ : Poly3 → Poly3)
    (hrec : ∀ Q, evalPoly3 (rec_t₁ Q) = evalPoly3 t₁ + evalPoly3 Q) (Q : Poly3) :
    evalPoly3 (addPoly3Cons a₁ p₁ t₁ rec_t₁ Q) = evalPoly3 ((a₁, p₁) :: t₁) + evalPoly3 Q := by
  induction Q with
  | nil => simp [addPoly3Cons]
  | cons ap₂ t₂ ih =>
    rcases ap₂ with ⟨a₂, p₂⟩
    rw [addPoly3Cons]
    split_ifs with h1 h2
    · rw [evalPoly3_cons, hrec, evalPoly3_cons, evalPoly3_cons]; ring
    · rw [evalPoly3_cons, ih]
      conv_rhs => rw [add_comm, evalPoly3_cons]
      ring
    · dsimp only
      have heq : a₁ = a₂ := by omega
      subst heq
      split_ifs with h3
      · rw [hrec, evalPoly3_cons, evalPoly3_cons]
        have hsum0 : evalPoly p₁ + evalPoly p₂ = 0 := by
          rw [← evalPoly_addPoly, List.isEmpty_iff.mp h3, evalPoly_nil]
        calc
          evalPoly3 t₁ + evalPoly3 t₂ =
              MvPolynomial.C (evalPoly p₁ + evalPoly p₂) * evalMon3 a₁ +
                (evalPoly3 t₁ + evalPoly3 t₂) := by
            rw [hsum0, map_zero, zero_mul, zero_add]
          _ = (MvPolynomial.C (evalPoly p₁) * evalMon3 a₁ + evalPoly3 t₁) +
              (MvPolynomial.C (evalPoly p₂) * evalMon3 a₁ + evalPoly3 t₂) := by
            rw [map_add]; ring
      · rw [evalPoly3_cons, hrec, evalPoly3_cons, evalPoly3_cons, evalPoly_addPoly, map_add]
        ring

theorem evalPoly3_addPoly3 (P Q : Poly3) :
    evalPoly3 (addPoly3 P Q) = evalPoly3 P + evalPoly3 Q := by
  induction P generalizing Q with
  | nil => simp [addPoly3]
  | cons ap₁ t₁ ih =>
    rcases ap₁ with ⟨a₁, p₁⟩
    exact evalPoly3_addPoly3Cons a₁ p₁ t₁ (addPoly3 t₁) ih Q

private theorem poly3Bound_addPoly3Cons {bx ba a₁ : ℕ} (p₁ : SparsePoly) {t₁ : Poly3}
    (ha₁ : mon3MaxDigit a₁ bx = true) (hp₁ : polyMaxDigit ba p₁ = true)
    (ht₁ : poly3Bound bx ba t₁ = true) (rec_t₁ : Poly3 → Poly3)
    (hrec : ∀ Q, poly3Bound bx ba Q = true → poly3Bound bx ba (rec_t₁ Q) = true)
    {Q : Poly3} (hQ : poly3Bound bx ba Q = true) :
    poly3Bound bx ba (addPoly3Cons a₁ p₁ t₁ rec_t₁ Q) = true := by
  induction Q with
  | nil =>
    rw [addPoly3Cons, poly3Bound_cons]
    exact ⟨ha₁, hp₁, ht₁⟩
  | cons ap₂ t₂ ih =>
    rcases ap₂ with ⟨a₂, p₂⟩
    rw [poly3Bound_cons] at hQ
    rw [addPoly3Cons]
    split_ifs
    · rw [poly3Bound_cons]
      exact ⟨ha₁, hp₁, hrec ((a₂, p₂) :: t₂) (poly3Bound_cons.mpr hQ)⟩
    · rw [poly3Bound_cons]
      exact ⟨hQ.1, hQ.2.1, ih hQ.2.2⟩
    · dsimp only
      split_ifs
      · exact hrec t₂ hQ.2.2
      · rw [poly3Bound_cons]
        exact ⟨ha₁, polyMaxDigit_addPoly p₁ p₂ hp₁ hQ.2.1, hrec t₂ hQ.2.2⟩

theorem poly3Bound_addPoly3 {bx ba : ℕ} (P Q : Poly3)
    (hP : poly3Bound bx ba P = true) (hQ : poly3Bound bx ba Q = true) :
    poly3Bound bx ba (addPoly3 P Q) = true := by
  induction P generalizing Q with
  | nil => simpa [addPoly3] using hQ
  | cons ap₁ t₁ ih =>
    rcases ap₁ with ⟨a₁, p₁⟩
    rw [poly3Bound_cons] at hP
    exact poly3Bound_addPoly3Cons p₁ hP.1 hP.2.1 hP.2.2 (addPoly3 t₁)
      (fun R hR ↦ ih R hP.2.2 hR) hQ

/-- Negate a `Poly3`. -/
@[expose] def negPoly3 (P : Poly3) : Poly3 :=
  P.map fun ap ↦ (ap.1, negPoly ap.2)

theorem evalPoly3_negPoly3 (P : Poly3) : evalPoly3 (negPoly3 P) = -evalPoly3 P := by
  induction P with
  | nil => simp [negPoly3]
  | cons ap t ih =>
    rcases ap with ⟨a, p⟩
    simp only [negPoly3, List.map_cons, evalPoly3_cons] at ih ⊢
    rw [ih, evalPoly_negPoly, map_neg]
    ring

theorem poly3Bound_negPoly3 {bx ba : ℕ} (P : Poly3) (hP : poly3Bound bx ba P = true) :
    poly3Bound bx ba (negPoly3 P) = true := by
  induction P with
  | nil => exact rfl
  | cons ap t ih =>
    rcases ap with ⟨a, p⟩
    rw [negPoly3, List.map_cons, poly3Bound_cons]
    rw [poly3Bound_cons] at hP
    exact ⟨hP.1, polyMaxDigit_negPoly p hP.2.1, ih hP.2.2⟩

/-- Subtract two `Poly3`s. -/
@[expose] def subPoly3 (P Q : Poly3) : Poly3 :=
  addPoly3 P (negPoly3 Q)

theorem evalPoly3_subPoly3 (P Q : Poly3) :
    evalPoly3 (subPoly3 P Q) = evalPoly3 P - evalPoly3 Q := by
  rw [subPoly3, evalPoly3_addPoly3, evalPoly3_negPoly3, sub_eq_add_neg]

theorem poly3Bound_subPoly3 {bx ba : ℕ} (P Q : Poly3)
    (hP : poly3Bound bx ba P = true) (hQ : poly3Bound bx ba Q = true) :
    poly3Bound bx ba (subPoly3 P Q) = true :=
  poly3Bound_addPoly3 P (negPoly3 Q) hP (poly3Bound_negPoly3 Q hQ)

/-- Multiply a `Poly3` by a single `(a, p)` term. -/
@[expose] def mulTermPoly3 (a : ℕ) (p : SparsePoly) (Q : Poly3) : Poly3 :=
  if p.isEmpty then [] else
    Q.filterMap fun aq ↦
      let prod := mulPoly p aq.2
      if prod.isEmpty then none else some (a + aq.1, prod)

theorem evalPoly3_mulTermPoly3 {a bx₁ ba₁ bx₂ ba₂ : ℕ} {p : SparsePoly} {Q : Poly3}
    (ha : mon3MaxDigit a bx₁ = true) (hp : polyMaxDigit ba₁ p = true)
    (hQ : poly3Bound bx₂ ba₂ Q = true) (hbx : bx₁ + bx₂ < 64) (hba : ba₁ + ba₂ < 64) :
    evalPoly3 (mulTermPoly3 a p Q) = MvPolynomial.C (evalPoly p) * evalMon3 a * evalPoly3 Q := by
  rw [mulTermPoly3]
  by_cases hemp : p.isEmpty
  · have hpnil := List.isEmpty_iff.mp hemp
    subst hpnil
    simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    induction Q with
    | nil => simp
    | cons aq t ih =>
      rcases aq with ⟨a₂, q⟩
      rw [poly3Bound_cons] at hQ
      dsimp only [List.filterMap_cons]
      by_cases hprod : (mulPoly p q).isEmpty
      · simp only [hprod, ↓reduceIte, evalPoly3_cons]
        have hz : evalPoly p * evalPoly q = 0 := by
          rw [← evalPoly_mulPoly hp hQ.2.1 hba, List.isEmpty_iff.mp hprod, evalPoly_nil]
        have hterm :
            MvPolynomial.C (evalPoly p) * evalMon3 a * (MvPolynomial.C (evalPoly q) * evalMon3 a₂) =
              MvPolynomial.C (evalPoly p * evalPoly q) * (evalMon3 a * evalMon3 a₂) := by
          rw [map_mul]; ring
        rw [ih hQ.2.2, mul_add, hterm, hz, map_zero, zero_mul, zero_add]
      · simp only [hprod, Bool.false_eq_true, ↓reduceIte, evalPoly3_cons]
        rw [ih hQ.2.2, evalPoly_mulPoly hp hQ.2.1 hba, evalMon3_add ha hQ.1 hbx, map_mul]
        ring

theorem poly3Bound_mulTermPoly3 {a bx₁ ba₁ bx₂ ba₂ : ℕ} {p : SparsePoly} {Q : Poly3}
    (ha : mon3MaxDigit a bx₁ = true) (hp : polyMaxDigit ba₁ p = true)
    (hQ : poly3Bound bx₂ ba₂ Q = true) (hbx : bx₁ + bx₂ < 64) (hba : ba₁ + ba₂ < 64) :
    poly3Bound (bx₁ + bx₂) (ba₁ + ba₂) (mulTermPoly3 a p Q) = true := by
  rw [mulTermPoly3]
  split_ifs
  · exact poly3Bound_nil _ _
  · induction Q with
    | nil => exact poly3Bound_nil _ _
    | cons aq t ih =>
      rcases aq with ⟨a₂, q⟩
      rw [poly3Bound_cons] at hQ
      dsimp only [List.filterMap_cons]
      split_ifs
      · exact ih hQ.2.2
      · rw [poly3Bound_cons]
        exact ⟨mon3MaxDigit_add ha hQ.1 hbx, polyMaxDigit_mulPoly hp hQ.2.1 hba, ih hQ.2.2⟩

/-- Pairwise adjacent merge for `Poly3`. -/
@[expose] def pairMerge3 : List Poly3 → List Poly3
  | [] => []
  | [P] => [P]
  | P :: Q :: rest => addPoly3 P Q :: pairMerge3 rest

/-- Iterative pairwise merge summation for `Poly3`. -/
@[expose] def sumPolys3Go : ℕ → List Poly3 → Poly3
  | 0, Ps => Ps.foldl addPoly3 []
  | _ + 1, [] => []
  | _ + 1, [P] => P
  | n + 1, Ps => sumPolys3Go n (pairMerge3 Ps)

/-- Balanced tree sum of a list of `Poly3`s. -/
@[expose] def sumPolys3 (Ps : List Poly3) : Poly3 :=
  sumPolys3Go Ps.length Ps

private theorem evalPoly3_pairMerge3 (Ps : List Poly3) :
    ((pairMerge3 Ps).map evalPoly3).sum = (Ps.map evalPoly3).sum := by
  match Ps with
  | [] => rfl
  | [P] => rfl
  | P :: Q :: rest =>
    simp only [pairMerge3, List.map_cons, List.sum_cons, evalPoly3_addPoly3]
    rw [evalPoly3_pairMerge3 rest, add_assoc]

private theorem poly3Bound_pairMerge3 {bx ba : ℕ} {Ps : List Poly3}
    (hPs : ∀ P ∈ Ps, poly3Bound bx ba P = true) :
    ∀ P ∈ pairMerge3 Ps, poly3Bound bx ba P = true := by
  match Ps with
  | [] => intro P hP; simp [pairMerge3] at hP
  | [Q] =>
    intro P hP
    simp only [pairMerge3, List.mem_singleton] at hP
    subst hP
    exact hPs P (by simp)
  | P :: Q :: rest =>
    intro R hR
    simp only [pairMerge3, List.mem_cons] at hR
    rcases hR with rfl | hR'
    · exact poly3Bound_addPoly3 P Q (hPs P (by simp)) (hPs Q (by simp))
    · exact poly3Bound_pairMerge3 (fun X hX ↦ hPs X (by simp [hX])) R hR'

private theorem evalPoly3_foldl_addPoly3 (acc : Poly3) (Ps : List Poly3) :
    evalPoly3 (Ps.foldl addPoly3 acc) = evalPoly3 acc + (Ps.map evalPoly3).sum := by
  induction Ps generalizing acc with
  | nil => simp
  | cons P rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalPoly3_addPoly3, add_assoc]

private theorem poly3Bound_foldl_addPoly3 {bx ba : ℕ} (acc : Poly3) (Ps : List Poly3)
    (hacc : poly3Bound bx ba acc = true) (hPs : ∀ P ∈ Ps, poly3Bound bx ba P = true) :
    poly3Bound bx ba (Ps.foldl addPoly3 acc) = true := by
  induction Ps generalizing acc with
  | nil => exact hacc
  | cons P rest ih =>
    exact ih _ (poly3Bound_addPoly3 acc P hacc (hPs P (by simp))) fun X hX ↦ hPs X (by simp [hX])

private theorem evalPoly3_sumPolys3Go (n : ℕ) (Ps : List Poly3) :
    evalPoly3 (sumPolys3Go n Ps) = (Ps.map evalPoly3).sum := by
  induction n generalizing Ps with
  | zero => rw [sumPolys3Go, evalPoly3_foldl_addPoly3, evalPoly3_nil, zero_add]
  | succ n ih =>
    cases Ps with
    | nil => simp [sumPolys3Go]
    | cons P rest =>
      cases rest with
      | nil => simp [sumPolys3Go]
      | cons Q rest' =>
        change evalPoly3 (sumPolys3Go n (pairMerge3 (P :: Q :: rest'))) = _
        rw [ih, evalPoly3_pairMerge3]

private theorem poly3Bound_sumPolys3Go {bx ba : ℕ} (n : ℕ) (Ps : List Poly3)
    (hPs : ∀ P ∈ Ps, poly3Bound bx ba P = true) :
    poly3Bound bx ba (sumPolys3Go n Ps) = true := by
  induction n generalizing Ps with
  | zero => exact poly3Bound_foldl_addPoly3 [] Ps (poly3Bound_nil bx ba) hPs
  | succ n ih =>
    cases Ps with
    | nil => exact poly3Bound_nil bx ba
    | cons P rest =>
      cases rest with
      | nil => exact hPs P (by simp)
      | cons Q rest' =>
        change poly3Bound bx ba (sumPolys3Go n (pairMerge3 (P :: Q :: rest'))) = true
        exact ih _ (poly3Bound_pairMerge3 hPs)

theorem evalPoly3_sumPolys3 (Ps : List Poly3) :
    evalPoly3 (sumPolys3 Ps) = (Ps.map evalPoly3).sum :=
  evalPoly3_sumPolys3Go Ps.length Ps

theorem poly3Bound_sumPolys3 {bx ba : ℕ} (Ps : List Poly3)
    (hPs : ∀ P ∈ Ps, poly3Bound bx ba P = true) :
    poly3Bound bx ba (sumPolys3 Ps) = true :=
  poly3Bound_sumPolys3Go Ps.length Ps hPs

/-- Multiply two `Poly3`s. -/
@[expose] def mulPoly3 (P Q : Poly3) : Poly3 :=
  sumPolys3 (P.map fun ap ↦ mulTermPoly3 ap.1 ap.2 Q)

theorem evalPoly3_mulPoly3 {P Q : Poly3} {bx₁ ba₁ bx₂ ba₂ : ℕ}
    (hP : poly3Bound bx₁ ba₁ P = true) (hQ : poly3Bound bx₂ ba₂ Q = true)
    (hbx : bx₁ + bx₂ < 64) (hba : ba₁ + ba₂ < 64) :
    evalPoly3 (mulPoly3 P Q) = evalPoly3 P * evalPoly3 Q := by
  rw [mulPoly3, evalPoly3_sumPolys3, List.map_map]
  induction P with
  | nil => simp
  | cons ap t ih =>
    rcases ap with ⟨a, p⟩
    rw [poly3Bound_cons] at hP
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, evalPoly3_cons]
    rw [evalPoly3_mulTermPoly3 hP.1 hP.2.1 hQ hbx hba, ih hP.2.2, add_mul]

theorem poly3Bound_mulPoly3 {P Q : Poly3} {bx₁ ba₁ bx₂ ba₂ : ℕ}
    (hP : poly3Bound bx₁ ba₁ P = true) (hQ : poly3Bound bx₂ ba₂ Q = true)
    (hbx : bx₁ + bx₂ < 64) (hba : ba₁ + ba₂ < 64) :
    poly3Bound (bx₁ + bx₂) (ba₁ + ba₂) (mulPoly3 P Q) = true := by
  rw [mulPoly3]
  refine poly3Bound_sumPolys3 _ fun R hR ↦ ?_
  rcases List.mem_map.mp hR with ⟨⟨a, p⟩, hap, rfl⟩
  rw [poly3Bound, List.all_eq_true] at hP
  have hmem := hP (a, p) hap
  rw [Bool.and_eq_true] at hmem
  exact poly3Bound_mulTermPoly3 hmem.1 hmem.2 hQ hbx hba

/-- Power of a `Poly3`. -/
@[expose] def powPoly3 (P : Poly3) : ℕ → Poly3
  | 0 => [(0, [(0, 1)])]
  | n + 1 => mulPoly3 (powPoly3 P n) P

theorem evalPoly3_powPoly3 {P : Poly3} {bx ba n : ℕ}
    (hP : poly3Bound bx ba P = true) (hbx : n * bx < 64) (hba : n * ba < 64) :
    evalPoly3 (powPoly3 P n) = evalPoly3 P ^ n ∧
      poly3Bound (n * bx) (n * ba) (powPoly3 P n) = true := by
  induction n with
  | zero =>
    refine ⟨by simp [powPoly3, evalMon3_zero, evalMon_zero], ?_⟩
    rw [powPoly3, zero_mul, zero_mul]
    decide
  | succ n ih =>
    obtain ⟨heval, hbd⟩ := ih (by nlinarith) (by nlinarith)
    have hx : n * bx + bx = (n + 1) * bx := by ring
    have ha : n * ba + ba = (n + 1) * ba := by ring
    refine ⟨?_, ?_⟩
    · rw [powPoly3, evalPoly3_mulPoly3 hbd hP (by omega) (by omega), heval, pow_succ]
    · rw [powPoly3, ← hx, ← ha]
      exact poly3Bound_mulPoly3 hbd hP (by omega) (by omega)

/-- Linear form $L_i(x) = \sum_{j=0}^2 a_{i,j} x_j$ in `Poly3`. -/
@[expose] def linPoly3 (i : Fin 3) : Poly3 :=
  [(1, [(varMon i 0, 1)]), (64, [(varMon i 1, 1)]), (4096, [(varMon i 2, 1)])]

theorem evalPoly3_linPoly3 (i : Fin 3) :
    evalPoly3 (linPoly3 i) = ∑ j : Fin 3, MvPolynomial.C (paramVar i j) * MvPolynomial.X j := by
  rw [linPoly3, Fin.sum_univ_three]
  simp only [evalPoly3_cons, evalPoly3_nil, add_zero, evalPoly_cons, evalPoly_nil,
    Int.cast_one, map_one, one_mul, evalMon_varMon]
  rw [show (1 : ℕ) = 64 ^ (0 : Fin 3).1 from rfl, evalMon3_single 0,
    show (64 : ℕ) = 64 ^ (1 : Fin 3).1 from rfl, evalMon3_single 1,
    show (4096 : ℕ) = 64 ^ (2 : Fin 3).1 from rfl, evalMon3_single 2]
  ring

theorem poly3Bound_linPoly3 (i : Fin 3) : poly3Bound 1 1 (linPoly3 i) = true := by
  rw [linPoly3, poly3Bound_cons, poly3Bound_cons, poly3Bound_cons]
  refine ⟨by decide, by simp [polyMaxDigit_cons, monMaxDigit_varMon, polyMaxDigit_nil],
    by decide, by simp [polyMaxDigit_cons, monMaxDigit_varMon, polyMaxDigit_nil],
    by decide, by simp [polyMaxDigit_cons, monMaxDigit_varMon, polyMaxDigit_nil], rfl⟩

/-- Entry `(i, j)` of the Jacobian matrix of `degLinearPolyMap (genericMatrix 3) d` in `Poly3`. -/
@[expose] def dfEntryPoly3 (d : ℕ) (i j : Fin 3) : Poly3 :=
  let negTerm := mulPoly3 [(0, [(varMon i j, -(d : ℤ))])] (powPoly3 (linPoly3 i) (d - 1))
  if i == j then addPoly3 [(0, [(0, 1)])] negTerm else negTerm

theorem evalPoly3_dfEntryPoly3 {d : ℕ} (hd : 1 ≤ d) (hd20 : d ≤ 20) (i j : Fin 3) :
    evalPoly3 (dfEntryPoly3 d i j) =
      MvPolynomial.jacobianMatrix (degLinearPolyMap (genericMatrix 3) d) i j ∧
      poly3Bound (d - 1) d (dfEntryPoly3 d i j) = true := by
  have hlin_bd := poly3Bound_linPoly3 i
  have hlin_ev := evalPoly3_linPoly3 i
  have hpow := evalPoly3_powPoly3 hlin_bd (n := d - 1) (by omega) (by omega)
  simp only [mul_one] at hpow
  let cP : Poly3 := [(0, [(varMon i j, -(d : ℤ))])]
  have hcP_bd : poly3Bound 0 1 cP = true := by
    simp [cP, poly3Bound_cons, mon3MaxDigit, digit3, polyMaxDigit_cons, monMaxDigit_varMon,
      polyMaxDigit_nil, poly3Bound_nil]
  have hcP_ev : evalPoly3 cP = -MvPolynomial.C ((d : ParamRing 3) * paramVar i j) := by
    simp [cP, evalMon3_zero, evalMon_varMon]
  have hneg_ev := evalPoly3_mulPoly3 hcP_bd hpow.2 (by omega) (by omega)
  have hneg_bd := poly3Bound_mulPoly3 hcP_bd hpow.2 (by omega) (by omega)
  simp only [zero_add, show 1 + (d - 1) = d by omega] at hneg_bd
  rw [hcP_ev, hpow.1, hlin_ev] at hneg_ev
  rw [jacobianMatrix_degLinearPolyMap_apply]
  simp_rw [genericMatrix_apply]
  rw [dfEntryPoly3]
  by_cases hij : i = j
  · subst hij
    have h1_bd : poly3Bound (d - 1) d [(0, [(0, 1)])] = true := by
      rw [poly3Bound_cons]
      refine ⟨by simp [mon3MaxDigit, digit3], ?_, rfl⟩
      simp [polyMaxDigit_cons, monMaxDigit_mono (by omega : 0 ≤ d) monMaxDigit_zero,
        polyMaxDigit_nil]
    have h1_ev : evalPoly3 [(0, [(0, 1)])] = 1 := by simp [evalMon3_zero, evalMon_zero]
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, poly3Bound_addPoly3 _ _ h1_bd hneg_bd⟩
    rw [evalPoly3_addPoly3, h1_ev, hneg_ev]
    simp only [map_mul, map_natCast, sub_eq_add_neg, neg_mul]
  · have hbeq : (i == j) = false := beq_false_of_ne hij
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hij]
    refine ⟨?_, hneg_bd⟩
    rw [hneg_ev]
    simp only [map_mul, map_natCast, zero_sub, neg_mul]

/-- Determinant of a `3 × 3` matrix of `Poly3` entries. -/
@[expose] def det3Poly3 (M : Fin 3 → Fin 3 → Poly3) : Poly3 :=
  let m0 := mulPoly3 (M 0 0) (subPoly3 (mulPoly3 (M 1 1) (M 2 2)) (mulPoly3 (M 1 2) (M 2 1)))
  let m1 := mulPoly3 (M 0 1) (subPoly3 (mulPoly3 (M 1 0) (M 2 2)) (mulPoly3 (M 1 2) (M 2 0)))
  let m2 := mulPoly3 (M 0 2) (subPoly3 (mulPoly3 (M 1 0) (M 2 1)) (mulPoly3 (M 1 1) (M 2 0)))
  addPoly3 (subPoly3 m0 m1) m2

/-- Computable Jacobian determinant `degLinearJacPoly3 d` for `3` variables. -/
@[expose] def degLinearJacPoly3 (d : ℕ) : Poly3 :=
  det3Poly3 (dfEntryPoly3 d)

theorem evalPoly3_degLinearJacPoly3 {d : ℕ} (hd : 1 ≤ d) (hd20 : d ≤ 20) :
    evalPoly3 (degLinearJacPoly3 d) = degLinearJacobian (genericMatrix 3) d ∧
      poly3Bound (3 * (d - 1)) (3 * d) (degLinearJacPoly3 d) = true := by
  let E := fun i j ↦ evalPoly3 (dfEntryPoly3 d i j)
  have hev : ∀ i j, E i j =
      MvPolynomial.jacobianMatrix (degLinearPolyMap (genericMatrix 3) d) i j :=
    fun i j ↦ (evalPoly3_dfEntryPoly3 hd hd20 i j).1
  have hbd : ∀ i j, poly3Bound (d - 1) d (dfEntryPoly3 d i j) = true :=
    fun i j ↦ (evalPoly3_dfEntryPoly3 hd hd20 i j).2
  have hminor : ∀ i₁ i₂ j₁ j₂,
      evalPoly3 (subPoly3 (mulPoly3 (dfEntryPoly3 d i₁ j₁) (dfEntryPoly3 d i₂ j₂))
        (mulPoly3 (dfEntryPoly3 d i₁ j₂) (dfEntryPoly3 d i₂ j₁))) =
        E i₁ j₁ * E i₂ j₂ - E i₁ j₂ * E i₂ j₁ ∧
      poly3Bound (2 * (d - 1)) (2 * d)
        (subPoly3 (mulPoly3 (dfEntryPoly3 d i₁ j₁) (dfEntryPoly3 d i₂ j₂))
          (mulPoly3 (dfEntryPoly3 d i₁ j₂) (dfEntryPoly3 d i₂ j₁))) = true := by
    intro i₁ i₂ j₁ j₂
    have h1 := evalPoly3_mulPoly3 (hbd i₁ j₁) (hbd i₂ j₂) (by omega) (by omega)
    have h2 := evalPoly3_mulPoly3 (hbd i₁ j₂) (hbd i₂ j₁) (by omega) (by omega)
    have hb1 := poly3Bound_mulPoly3 (hbd i₁ j₁) (hbd i₂ j₂) (by omega) (by omega)
    have hb2 := poly3Bound_mulPoly3 (hbd i₁ j₂) (hbd i₂ j₁) (by omega) (by omega)
    rw [show d - 1 + (d - 1) = 2 * (d - 1) by omega, show d + d = 2 * d by omega] at hb1 hb2
    exact ⟨by rw [evalPoly3_subPoly3, h1, h2], poly3Bound_subPoly3 _ _ hb1 hb2⟩
  obtain ⟨hm0_ev, hm0_bd⟩ := hminor 1 2 1 2
  obtain ⟨hm1_ev, hm1_bd⟩ := hminor 1 2 0 2
  obtain ⟨hm2_ev, hm2_bd⟩ := hminor 1 2 0 1
  have ht0_ev := evalPoly3_mulPoly3 (hbd 0 0) hm0_bd (by omega) (by omega)
  have ht0_bd := poly3Bound_mulPoly3 (hbd 0 0) hm0_bd (by omega) (by omega)
  have ht1_ev := evalPoly3_mulPoly3 (hbd 0 1) hm1_bd (by omega) (by omega)
  have ht1_bd := poly3Bound_mulPoly3 (hbd 0 1) hm1_bd (by omega) (by omega)
  have ht2_ev := evalPoly3_mulPoly3 (hbd 0 2) hm2_bd (by omega) (by omega)
  have ht2_bd := poly3Bound_mulPoly3 (hbd 0 2) hm2_bd (by omega) (by omega)
  rw [show d - 1 + 2 * (d - 1) = 3 * (d - 1) by omega,
    show d + 2 * d = 3 * d by omega] at ht0_bd ht1_bd ht2_bd
  refine ⟨?_, ?_⟩
  · rw [degLinearJacPoly3, det3Poly3, evalPoly3_addPoly3, evalPoly3_subPoly3,
      ht0_ev, ht1_ev, ht2_ev, hm0_ev, hm1_ev, hm2_ev, degLinearJacobian_def, Matrix.det_fin_three]
    simp only [← hev, E]
    ring
  · rw [degLinearJacPoly3, det3Poly3]
    exact poly3Bound_addPoly3 _ _ (poly3Bound_subPoly3 _ _ ht0_bd ht1_bd) ht2_bd

/-- Extract the strictly-nonzero-multi-degree generator array of `J_{d, 3}`. -/
@[expose] def jacGenList (d : ℕ) : List (ℕ × SparsePoly) :=
  (degLinearJacPoly3 d).filter fun ap ↦ decide (ap.1 ≠ 0) && !ap.2.isEmpty

/-- Check that `P : Poly3` has strictly increasing keys in `ℕ`. -/
@[expose] def isStrictlySorted3 : Poly3 → Bool
  | [] => true
  | [_] => true
  | (a₁, _) :: (a₂, p₂) :: rest => decide (a₁ < a₂) && isStrictlySorted3 ((a₂, p₂) :: rest)

private theorem unpack3_eq_iff {a₁ a₂ : ℕ}
    (h₁ : mon3MaxDigit a₁ 63 = true) (h₂ : mon3MaxDigit a₂ 63 = true) :
    unpack3 a₁ = unpack3 a₂ ↔ a₁ = a₂ := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hlt₁ := mon3MaxDigit_lt h₁
  have hlt₂ := mon3MaxDigit_lt h₂
  have h0 : digit3 a₁ 0 = digit3 a₂ 0 := by
    simpa [unpack3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
  have h1 : digit3 a₁ 1 = digit3 a₂ 1 := by
    simpa [unpack3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) heq
  have h2 : digit3 a₁ 2 = digit3 a₂ 2 := by
    simpa [unpack3] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) heq
  dsimp only [digit3] at h0 h1 h2
  omega

private theorem poly3_coeff_add (P Q : MvPolynomial (Fin 3) (ParamRing 3)) (α : Fin 3 →₀ ℕ) :
    (P + Q).coeff α = P.coeff α + Q.coeff α :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) α

private theorem evalPoly3_coeff_of_notMem {P : Poly3} {a bx ba : ℕ}
    (hP : poly3Bound bx ba P = true) (hbx : bx ≤ 63) (ha : mon3MaxDigit a 63 = true)
    (hnot : ∀ p, (a, p) ∉ P) :
    (evalPoly3 P).coeff (unpack3 a) = 0 := by
  induction P with
  | nil => simp
  | cons ap t ih =>
    rcases ap with ⟨a', p'⟩
    rw [poly3Bound_cons] at hP
    rw [evalPoly3_cons, poly3_coeff_add,
      ih hP.2.2 fun q hq ↦ hnot q (List.mem_cons_of_mem _ hq), add_zero]
    rw [evalMon3, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
    have hne : a' ≠ a := fun h ↦ hnot p' (by subst h; simp)
    have hu : unpack3 a' ≠ unpack3 a := fun hu ↦
      hne ((unpack3_eq_iff (mon3MaxDigit_mono hbx hP.1) ha).mp hu)
    simp [hu]

private theorem coeff_evalPoly3_of_sorted {P : Poly3} {bx ba a : ℕ} {p : SparsePoly}
    (hP : poly3Bound bx ba P = true) (hbx : bx ≤ 63)
    (hs : isStrictlySorted3 P = true) (hmem : (a, p) ∈ P) :
    (evalPoly3 P).coeff (unpack3 a) = evalPoly p := by
  induction P with
  | nil => simp at hmem
  | cons ap t ih =>
    rcases ap with ⟨a', p'⟩
    rw [poly3Bound_cons] at hP
    have ha'_lt : ∀ a'' p'', (a'', p'') ∈ t → a' < a'' := by
      clear ih hmem hP
      induction t generalizing a' p' with
      | nil => intro _ _ h; simp at h
      | cons aq t' iht =>
        rcases aq with ⟨a'', p''⟩
        rw [isStrictlySorted3, Bool.and_eq_true, decide_eq_true_eq] at hs
        intro a''' p''' hmem'''
        rcases List.mem_cons.mp hmem''' with h1 | h2
        · cases h1; exact hs.1
        · exact hs.1.trans (iht a'' p'' hs.2 a''' p''' h2)
    have hts : isStrictlySorted3 t = true := by
      cases t with
      | nil => rfl
      | cons aq t' =>
        rw [isStrictlySorted3, Bool.and_eq_true] at hs
        exact hs.2
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases h1
      have hnot : ∀ q, (a, q) ∉ t := fun q hq ↦ (ha'_lt a q hq).ne rfl
      rw [evalPoly3_cons, poly3_coeff_add,
        evalPoly3_coeff_of_notMem hP.2.2 hbx (mon3MaxDigit_mono hbx hP.1) hnot, add_zero,
        evalMon3, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
      simp
    · have hlt : a' < a := ha'_lt a p h2
      have hne : a' ≠ a := hlt.ne
      have ha_bd : mon3MaxDigit a 63 = true := by
        rw [poly3Bound, List.all_eq_true] at hP
        have hap := hP.2.2 (a, p) h2
        rw [Bool.and_eq_true] at hap
        exact mon3MaxDigit_mono hbx hap.1
      have hu : unpack3 a' ≠ unpack3 a := fun hu ↦
        hne ((unpack3_eq_iff (mon3MaxDigit_mono hbx hP.1) ha_bd).mp hu)
      rw [evalPoly3_cons, poly3_coeff_add, evalMon3, MvPolynomial.C_mul_monomial,
        MvPolynomial.coeff_monomial]
      simp only [hu, ↓reduceIte, zero_add]
      exact ih hP.2.2 hts h2

theorem mem_jacobianIdeal_of_mem_jacGenList {d : ℕ} (hd : 2 ≤ d) (hd20 : d ≤ 20)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true) {a : ℕ} {p : SparsePoly}
    (hmem : (a, p) ∈ jacGenList d) :
    evalPoly p ∈ jacobianIdeal d 3 := by
  obtain ⟨hev, hbd⟩ := evalPoly3_degLinearJacPoly3 (by omega) hd20
  rw [jacGenList, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
  have hmem_deg : (a, p) ∈ degLinearJacPoly3 d := hmem.1
  have ha0 : a ≠ 0 := hmem.2.1
  have hcoeff := coeff_evalPoly3_of_sorted hbd (by omega) hs hmem_deg
  rw [hev] at hcoeff
  have ha_bd : mon3MaxDigit a 63 = true := by
    rw [poly3Bound, List.all_eq_true] at hbd
    have hap := hbd (a, p) hmem_deg
    rw [Bool.and_eq_true] at hap
    exact mon3MaxDigit_mono (b₁ := 3 * (d - 1)) (by omega) hap.1
  have hu0 : unpack3 a ≠ 0 := by
    intro hu
    have h0 : unpack3 0 = 0 := by simp [unpack3, digit3]
    have h0_bd : mon3MaxDigit 0 63 = true := by decide
    exact ha0 ((unpack3_eq_iff ha_bd h0_bd).mp (hu.trans h0.symm))
  rw [← hcoeff, ← jacobianCoeff_def]
  exact jacobianCoeff_mem_jacobianIdeal hd hu0

theorem jacGenList_spec {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true) :
    (∀ g ∈ (jacGenList d).map Prod.snd, evalPoly g ∈ jacobianIdeal d 3) ∧
      (∀ g ∈ (jacGenList d).map Prod.snd, polyMaxDigit 31 g = true) := by
  obtain ⟨_, hbd⟩ := evalPoly3_degLinearJacPoly3 (d := d) (by omega) (by omega)
  refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · rcases List.mem_map.mp hg with ⟨⟨a, p⟩, hap, rfl⟩
    exact mem_jacobianIdeal_of_mem_jacGenList hd (by omega) hs hap
  · rcases List.mem_map.mp hg with ⟨⟨a, p⟩, hap, rfl⟩
    rw [jacGenList, List.mem_filter] at hap
    rw [poly3Bound, List.all_eq_true] at hbd
    have hmem := hbd (a, p) hap.1
    rw [Bool.and_eq_true] at hmem
    exact polyMaxDigit_mono (b₁ := 3 * d) (by omega) hmem.2

end PolyThreeSection

/-! ### 4. Ideal Membership Certificate Reflection -/

section CertificateVerification

/-- Verify `scale * target = ∑ (c, m, gIdx), c * m * gens[gIdx]` in `SparsePoly`. -/
@[expose] def checkIdealCert (gens : Array SparsePoly) (target : SparsePoly)
    (scale : ℤ) (terms : List (ℤ × ℕ × ℕ)) : Bool :=
  (scale != 0) &&
  (terms.all fun cmg ↦ monMaxDigit cmg.2.1 31 && (cmg.2.2 < gens.size)) &&
  (scalePoly scale target ==
    sumPolys (terms.map fun cmg ↦ mulMonPoly cmg.1 cmg.2.1 gens[cmg.2.2]!))

/-- Verify a batch of ideal-membership certificates against a shared generator array. -/
@[expose] def checkIdealBatch (gens : Array SparsePoly)
    (items : List (SparsePoly × ℤ × List (ℤ × ℕ × ℕ))) : Bool :=
  items.all fun it ↦ checkIdealCert gens it.1 it.2.1 it.2.2

private theorem ideal_list_sum_mem {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ xs : List R, (∀ x ∈ xs, x ∈ I) → xs.sum ∈ I
  | [], _ => I.zero_mem
  | x :: xs, hx =>
    I.add_mem (hx x (by simp)) (ideal_list_sum_mem I xs fun y hy ↦ hx y (by simp [hy]))

theorem evalPoly_mem_of_checkIdealCert {I : Ideal (ParamRing 3)}
    (gens : Array SparsePoly) (hgens_mem : ∀ g ∈ gens.toList, evalPoly g ∈ I)
    (hgens_bd : ∀ g ∈ gens.toList, polyMaxDigit 31 g = true)
    (target : SparsePoly) (scale : ℤ) (terms : List (ℤ × ℕ × ℕ))
    (hcheck : checkIdealCert gens target scale terms = true) :
    evalPoly target ∈ I := by
  rw [checkIdealCert, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  have hscale0 : scale ≠ 0 := by simpa using hcheck.1.1
  have hterms : ∀ cmg ∈ terms, monMaxDigit cmg.2.1 31 = true ∧ cmg.2.2 < gens.size := by
    intro cmg hcmg
    have h := (List.all_eq_true.mp hcheck.1.2) cmg hcmg
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have heq : scalePoly scale target =
      sumPolys (terms.map fun cmg ↦ mulMonPoly cmg.1 cmg.2.1 gens[cmg.2.2]!) :=
    beq_iff_eq.mp hcheck.2
  have heval_eq : MvPolynomial.C (scale : ℚ) * evalPoly target =
      (terms.map fun cmg ↦
        evalPoly (mulMonPoly cmg.1 cmg.2.1 gens[cmg.2.2]!)).sum := by
    rw [← evalPoly_scalePoly scale target, heq, evalPoly_sumPolys, List.map_map]
    rfl
  have hrhs_mem : (terms.map fun cmg ↦
      evalPoly (mulMonPoly cmg.1 cmg.2.1 gens[cmg.2.2]!)).sum ∈ I := by
    refine ideal_list_sum_mem I _ fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨⟨c, m, gIdx⟩, hcmg, rfl⟩
    obtain ⟨hm_bd, hidx⟩ := hterms (c, m, gIdx) hcmg
    have hget_mem : gens[gIdx]! ∈ gens.toList := by
      have hbang : gens[gIdx]! = gens[gIdx] := getElem!_pos gens gIdx hidx
      rw [hbang]
      exact Array.getElem_mem_toList hidx
    rw [evalPoly_mulMonPoly hm_bd (hgens_bd _ hget_mem) (by omega)]
    exact Ideal.mul_mem_left I _ (hgens_mem _ hget_mem)
  have hscaled_mem : MvPolynomial.C (scale : ℚ) * evalPoly target ∈ I := heval_eq ▸ hrhs_mem
  have hq0 : (scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hscale0
  have hmul : MvPolynomial.C ((scale : ℚ)⁻¹) * (MvPolynomial.C (scale : ℚ) * evalPoly target) =
      evalPoly target := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  rw [← hmul]
  exact Ideal.mul_mem_left I _ hscaled_mem

theorem evalPoly_mem_of_checkIdealBatch {I : Ideal (ParamRing 3)}
    (gens : Array SparsePoly) (hgens_mem : ∀ g ∈ gens.toList, evalPoly g ∈ I)
    (hgens_bd : ∀ g ∈ gens.toList, polyMaxDigit 31 g = true)
    (items : List (SparsePoly × ℤ × List (ℤ × ℕ × ℕ)))
    (hbatch : checkIdealBatch gens items = true) :
    ∀ it ∈ items, evalPoly it.1 ∈ I := by
  intro it hit
  rw [checkIdealBatch, List.all_eq_true] at hbatch
  exact evalPoly_mem_of_checkIdealCert gens hgens_mem hgens_bd it.1 it.2.1 it.2.2 (hbatch it hit)

/-- Computable matrix of `tupleScaledMatrix (genericMatrix 3) s` in `SparsePoly`. -/
@[expose] def tupleScaledSparse (s : List (Fin 3)) (u v : Fin 3) : SparsePoly :=
  [(varMon u v + (s.map fun q ↦ varMon u q).sum, 1)]

/-- Computable fern product `(M(t₀) * M(t₁) * M(t₂))_{r, vn}` in `SparsePoly`. -/
@[expose] def fernTripleProdSparse (r vn : Fin 3) (t₀ t₁ t₂ : List (Fin 3)) : SparsePoly :=
  let m0 (u v : Fin 3) := tupleScaledSparse t₀ u v
  let m1 (u v : Fin 3) := tupleScaledSparse t₁ u v
  let m2 (u v : Fin 3) := tupleScaledSparse t₂ u v
  sumPolys (List.finRange 3 |>.flatMap fun x ↦ List.finRange 3 |>.map fun y ↦
    mulPoly (m0 r x) (mulPoly (m1 x y) (m2 y vn)))

theorem evalPoly_tupleScaledSparse {d : ℕ} (hd1 : 1 ≤ d) (hd20 : d ≤ 20)
    (s : Fin (d - 1) → Fin 3) (u v : Fin 3) :
    evalPoly (tupleScaledSparse (List.ofFn s) u v) =
      tupleScaledMatrix (genericMatrix 3) s u v ∧
      polyMaxDigit d (tupleScaledSparse (List.ofFn s) u v) = true := by
  have hsum : ∀ (l : List (Fin 3)), l.length ≤ 20 →
      evalMon (l.map fun q ↦ varMon u q).sum = (l.map fun q ↦ paramVar u q).prod ∧
      monMaxDigit (l.map fun q ↦ varMon u q).sum l.length = true := by
    intro l hl
    induction l with
    | nil => simp [evalMon_zero, monMaxDigit_zero]
    | cons q rest ih =>
      simp only [List.length_cons] at hl
      obtain ⟨hev, hbd⟩ := ih (by omega)
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons]
      refine ⟨?_, ?_⟩
      · rw [evalMon_add (monMaxDigit_varMon u q) hbd (by omega), evalMon_varMon, hev]
      · rw [add_comm rest.length 1]
        exact monMaxDigit_add (monMaxDigit_varMon u q) hbd (by omega)
  have hlen : (List.ofFn s).length = d - 1 := List.length_ofFn
  obtain ⟨hs_ev, hs_bd⟩ := hsum (List.ofFn s) (by omega)
  rw [hlen] at hs_bd
  have hm_ev := evalMon_add (monMaxDigit_varMon u v) hs_bd (by omega)
  have hm_bd := monMaxDigit_add (monMaxDigit_varMon u v) hs_bd (by omega)
  rw [show 1 + (d - 1) = d by omega] at hm_bd
  refine ⟨?_, ?_⟩
  · rw [tupleScaledSparse, evalPoly_cons, evalPoly_nil, add_zero, Int.cast_one, map_one, one_mul,
      hm_ev, evalMon_varMon, hs_ev, tupleScaledMatrix_apply, genericMatrix_apply,
      ← List.prod_ofFn, List.map_ofFn]
    rfl
  · rw [tupleScaledSparse, polyMaxDigit_cons]
    exact ⟨hm_bd, polyMaxDigit_nil _⟩

theorem evalPoly_fernTripleProdSparse {d : ℕ} (hd1 : 1 ≤ d) (hd20 : d ≤ 20)
    (r vn : Fin 3) (t : Fin 3 → Fin (d - 1) → Fin 3) :
    evalPoly (fernTripleProdSparse r vn (List.ofFn (t 0)) (List.ofFn (t 1)) (List.ofFn (t 2))) =
      rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 r t vn) ∧
      polyMaxDigit (3 * d) (fernTripleProdSparse r vn
        (List.ofFn (t 0)) (List.ofFn (t 1)) (List.ofFn (t 2))) = true := by
  have hev : ∀ k u v, evalPoly (tupleScaledSparse (List.ofFn (t k)) u v) =
      tupleScaledMatrix (genericMatrix 3) (t k) u v :=
    fun k u v ↦ (evalPoly_tupleScaledSparse hd1 hd20 (t k) u v).1
  have hbd : ∀ k u v, polyMaxDigit d (tupleScaledSparse (List.ofFn (t k)) u v) = true :=
    fun k u v ↦ (evalPoly_tupleScaledSparse hd1 hd20 (t k) u v).2
  refine ⟨?_, ?_⟩
  · rw [fernTripleProdSparse, evalPoly_sumPolys]
    have hterm : ∀ x y : Fin 3,
        evalPoly (mulPoly (tupleScaledSparse (List.ofFn (t 0)) r x)
          (mulPoly (tupleScaledSparse (List.ofFn (t 1)) x y)
            (tupleScaledSparse (List.ofFn (t 2)) y vn))) =
          tupleScaledMatrix (genericMatrix 3) (t 0) r x *
            (tupleScaledMatrix (genericMatrix 3) (t 1) x y *
              tupleScaledMatrix (genericMatrix 3) (t 2) y vn) := by
      intro x y
      have h12 := evalPoly_mulPoly (hbd 1 x y) (hbd 2 y vn) (by omega)
      have hb12 := polyMaxDigit_mulPoly (hbd 1 x y) (hbd 2 y vn) (by omega)
      rw [evalPoly_mulPoly (hbd 0 r x) hb12 (by omega), h12, hev 0, hev 1, hev 2]
    have hmap :
        ((List.finRange 3 |>.flatMap fun x ↦ List.finRange 3 |>.map fun y ↦
          mulPoly (tupleScaledSparse (List.ofFn (t 0)) r x)
            (mulPoly (tupleScaledSparse (List.ofFn (t 1)) x y)
              (tupleScaledSparse (List.ofFn (t 2)) y vn))).map evalPoly).sum =
          ∑ x : Fin 3, ∑ y : Fin 3,
            tupleScaledMatrix (genericMatrix 3) (t 0) r x *
              (tupleScaledMatrix (genericMatrix 3) (t 1) x y *
                tupleScaledMatrix (genericMatrix 3) (t 2) y vn) := by
      rw [List.finRange_succ, List.finRange_succ, List.finRange_succ, List.finRange_zero]
      simp [hterm, Fin.sum_univ_three]
      ring
    rw [hmap, rootLeafSum_fernTupleRootLeaf hd1 (by omega) (genericMatrix 3) r t vn]
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  · rw [fernTripleProdSparse]
    refine polyMaxDigit_sumPolys _ fun p hp ↦ ?_
    rcases List.mem_flatMap.mp hp with ⟨x, _, hpx⟩
    rcases List.mem_map.mp hpx with ⟨y, _, rfl⟩
    have hb12 := polyMaxDigit_mulPoly (hbd 1 x y) (hbd 2 y vn) (by omega)
    rw [show 3 * d = d + (d + d) by ring]
    exact polyMaxDigit_mulPoly (hbd 0 r x) hb12 (by omega)

end CertificateVerification

end Papers.arxiv_2111_03771

end
