module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Ping Wang, WeiGuo Zhang, Zhengbang Zha,
   "Low differentially uniform permutations from Dobbertin APN function over
   $\mathbb{F}_{2^n}$", arXiv:2103.10687v1, https://arxiv.org/abs/2103.10687v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10687.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Papers.arxiv_2103_10687.DiffUniformity

/-!
# Lemma 3.5 and Proposition 3.6 (Algebraic Degree) for arXiv:2103.10687v1

This module formalizes the algebraic-degree characterization (Lemma 3.5, Calderini 2019),
affine invariance of the algebraic degree over `𝔽_{2^n}`, and Proposition 3.6 from Section 3 of
Yan-Ping Wang, WeiGuo Zhang, and Zhengbang Zha, *"Low differentially uniform permutations from
Dobbertin APN function over $\mathbb{F}_{2^n}$"* (`arXiv:2103.10687v1`).

## Main results

- `hasTermOfAlgDeg_iff`: Lemma 3.5 for all `t < n`.
- `hasTermOfAlgDeg_zero_iff_of_algDeg_lt`, `lemma_deg_boundary_counterexample`: sharp boundary
  behavior at `t = n` (showing `t < n` or `algDeg f < n` is necessary via `f(x) = 1 + x^(2^n - 1)`).
- `algDeg_affine_equiv_eq`: affine-equivalent functions over `𝔽_{2^n}` have equal algebraic degree.
- `prop_deg_k_sub_one`, `prop_deg_half_succ`, `prop_deg_two`: Proposition 3.6
  parts (i)–(iii), together with `exists_affineEquiv_deg_add_cube_eq_two` witnessing the existence
  of affine permutations `L₁, L₂` with `algDeg (L₁ ∘ (·^3) ∘ L₂ + (·^3)) = 2`.
-/

public section

namespace Papers.arxiv_2103_10687

open Polynomial

/-! ### Lemma 3.5 (Calderini 2019) -/

/-- **Lemma 3.5** (Calderini 2019): Over `F ≃ 𝔽_{2^n}` and for `t < n`,
`f : F → F` has a term of algebraic degree `n - t` in its reduced polynomial representation if
and only if there exists `s < 2^n` with `twoWeight s = t` and `∑ x : F, f x * x ^ s ≠ 0`. -/
theorem hasTermOfAlgDeg_iff {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n t : ℕ} (ht : t < n) (hcard : Fintype.card F = 2 ^ n) (f : F → F) :
    hasTermOfAlgDeg f (n - t) ↔
      ∃ s < 2 ^ n, twoWeight s = t ∧ ∑ x : F, f x * x ^ s ≠ 0 := by
  rw [hasTermOfAlgDeg_iff_exists]
  constructor
  · rintro ⟨i, hi, hcoeff, hwi⟩
    have hi_lt : i < 2 ^ n := hcard ▸ hi
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      rw [twoWeight_zero] at hwi
      omega
    set s := 2 ^ n - 1 - i
    have hs_lt_sub : s < Fintype.card F - 1 := by rw [hcard]; omega
    have hs_lt : s < 2 ^ n := by omega
    have hcomp := twoWeight_complement_add (s := i) (n := n) hi_lt
    have hws : twoWeight s = t := by dsimp only [s]; omega
    have hsum := sum_mul_pow_eq_coeff_polyRepr f hs_lt_sub
    have hidx : Fintype.card F - 1 - s = i := by rw [hcard]; omega
    rw [hidx] at hsum
    exact ⟨s, hs_lt, hws, hsum.symm ▸ hcoeff⟩
  · rintro ⟨s, hs_lt, hws, hsum⟩
    have hs_lt_sub : s < Fintype.card F - 1 := by
      rw [hcard]
      by_contra hge
      have hseq : s = 2 ^ n - 1 := by omega
      subst hseq
      rw [twoWeight_two_pow_sub_one] at hws
      omega
    have hcoeff_eq := sum_mul_pow_eq_coeff_polyRepr f hs_lt_sub
    set i := 2 ^ n - 1 - s
    have hi_lt : i < Fintype.card F := by rw [hcard]; omega
    have hcomp := twoWeight_complement_add (s := s) (n := n) hs_lt
    have hwi : twoWeight i = n - t := by dsimp only [i]; omega
    have hidx : Fintype.card F - 1 - s = i := by rw [hcard]
    rw [hidx] at hcoeff_eq
    exact ⟨i, hi_lt, hcoeff_eq ▸ hsum, hwi⟩

/-- Boundary case `t = n` of Lemma 3.5 under the hypothesis `algDeg f < n`: `f` has a nonzero
constant term (`algDeg = 0`) if and only if `∑ x : F, f x * x^(2^n - 1) ≠ 0`. -/
theorem hasTermOfAlgDeg_zero_iff_of_algDeg_lt {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    {f : F → F} (hdeg : algDeg f < n) :
    hasTermOfAlgDeg f 0 ↔ ∑ x : F, f x * x ^ (2 ^ n - 1) ≠ 0 := by
  have hq : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsum_top : ∑ x : F, f x = 0 := by
    have h0 := sum_mul_pow_eq_coeff_polyRepr f (s := 0) (by rw [hcard]; omega)
    simp only [pow_zero, mul_one, Nat.sub_zero, hcard] at h0
    rw [h0]
    by_contra hne
    have hle : twoWeight (2 ^ n - 1) ≤ algDeg f :=
      le_algDeg_of_hasTermOfAlgDeg
        ((hasTermOfAlgDeg_iff_exists _ _).mpr ⟨2 ^ n - 1, by rw [hcard]; omega, hne, rfl⟩)
    rw [twoWeight_two_pow_sub_one] at hle
    omega
  have hsum_eq : ∑ x : F, f x * x ^ (2 ^ n - 1) = (polyRepr f).coeff 0 := by
    classical
    have hsplit : ∑ x : F, f x * x ^ (2 ^ n - 1) =
        f 0 * (0 : F) ^ (2 ^ n - 1) + ∑ x ∈ Finset.univ.erase 0, f x * x ^ (2 ^ n - 1) :=
      (Finset.add_sum_erase Finset.univ (fun x : F ↦ f x * x ^ (2 ^ n - 1))
        (Finset.mem_univ 0)).symm
    have h0pow : (0 : F) ^ (2 ^ n - 1) = 0 := zero_pow (by omega)
    have herase : ∑ x ∈ Finset.univ.erase (0 : F), f x * x ^ (2 ^ n - 1) =
        ∑ x ∈ Finset.univ.erase (0 : F), f x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
      rw [← hcard, FiniteField.pow_card_sub_one_eq_one x hx0, mul_one]
    have htotal : f 0 + ∑ x ∈ Finset.univ.erase (0 : F), f x = ∑ x : F, f x :=
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)
    have hf0 : f 0 = (polyRepr f).coeff 0 := by
      rw [← eval_polyRepr f 0, Polynomial.coeff_zero_eq_eval_zero]
    rw [hsplit, h0pow, mul_zero, zero_add, herase]
    rw [hsum_top] at htotal
    rw [← hf0]
    exact (eq_of_add_eq_zero_charTwo htotal).symm
  rw [hsum_eq, hasTermOfAlgDeg_iff_exists]
  constructor
  · rintro ⟨i, _, hne, hwi⟩
    have hi0 : i = 0 := (twoWeight_eq_zero_iff i).mp hwi
    subst hi0; exact hne
  · intro hne
    exact ⟨0, Fintype.card_pos, hne, twoWeight_zero⟩

/-- Counterexample showing that Lemma 3.5 requires `t < n` (or `algDeg f < n` at `t = n`):
for any `n ≥ 1`, `f(x) = 1 + x^(2^n - 1)` over `F ≃ 𝔽_{2^n}` has a nonzero constant term
(`hasTermOfAlgDeg f (n - n)`), yet `∑ x : F, f x * x^s = 0` for every `s : ℕ` with
`twoWeight s = n`. -/
theorem lemma_deg_boundary_counterexample {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) :
    let f : F → F := fun x ↦ 1 + x ^ (2 ^ n - 1)
    hasTermOfAlgDeg f (n - n) ∧ ∀ s : ℕ, twoWeight s = n → ∑ x : F, f x * x ^ s = 0 := by
  intro f
  have hq : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hpr : polyRepr f = C (1 : F) + X ^ (2 ^ n - 1) := by
    have h1 : polyRepr (fun _ : F ↦ (1 : F)) = C (1 : F) := by
      simpa using polyRepr_monomial (F := F) (1 : F) (e := 0) Fintype.card_pos
    have h2 : polyRepr (fun x : F ↦ x ^ (2 ^ n - 1)) = X ^ (2 ^ n - 1) :=
      polyRepr_pow (by rw [hcard]; omega)
    rw [show f = fun x ↦ (1 : F) + x ^ (2 ^ n - 1) from rfl, polyRepr_add, h1, h2]
  constructor
  · rw [hasTermOfAlgDeg_iff_exists]
    refine ⟨0, Fintype.card_pos, ?_, by simp [twoWeight_zero]⟩
    rw [hpr, coeff_add, coeff_C_zero, coeff_X_pow]
    have hne : (0 : ℕ) ≠ 2 ^ n - 1 := by omega
    rw [ite_eq_right (fun h ↦ (hne h).elim), add_zero]
    exact one_ne_zero
  · intro s hws
    have hs_ne : s ≠ 0 := by
      intro h0; subst h0; rw [twoWeight_zero] at hws; omega
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx; rw [zero_pow hs_ne, mul_zero]
    · change (1 + x ^ (2 ^ n - 1)) * x ^ s = 0
      rw [← hcard, FiniteField.pow_card_sub_one_eq_one x hx, add_self_eq_zero_charTwo, zero_mul]

/-! ### Affine Invariance of Algebraic Degree -/

private lemma exists_reduced_pow_twoWeight_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) :
    ∀ e : ℕ, ∃ r < 2 ^ n, twoWeight r ≤ twoWeight e ∧ ∀ x : F, x ^ e = x ^ r := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hlt : e < 2 ^ n
    · exact ⟨e, hlt, le_rfl, fun _ ↦ rfl⟩
    · have hpow_ge : 2 ≤ 2 ^ n := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      set q := e / 2 ^ n
      set rem := e % 2 ^ n
      have hdiv : 2 ^ n * q + rem = e := Nat.div_add_mod e (2 ^ n)
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      have hlt' : q + rem < e := by nlinarith
      rcases ih (q + rem) hlt' with ⟨r, hr_lt, hr_wt, hr_eq⟩
      refine ⟨r, hr_lt, ?_, ?_⟩
      · have hwt_e : twoWeight e = twoWeight q + twoWeight rem := by
          rw [← hdiv, twoWeight_pow_two_mul_add (Nat.mod_lt e (by positivity))]
        exact hr_wt.trans ((twoWeight_add_le q rem).trans (le_of_eq hwt_e.symm))
      · intro x
        rw [← hr_eq x, ← hdiv, pow_add, pow_mul, ← hcard, FiniteField.pow_card, pow_add]

private lemma algDeg_const_mul_pow_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) (c : F) (e : ℕ) :
    algDeg (fun x : F ↦ c * x ^ e) ≤ twoWeight e := by
  rcases exists_reduced_pow_twoWeight_le (F := F) hn hcard e with ⟨r, hr_lt, hr_wt, hr_eq⟩
  have hfun : (fun x : F ↦ c * x ^ e) = (fun x : F ↦ c * x ^ r) := funext fun x ↦ by rw [hr_eq x]
  rw [hfun, algDeg_le_iff]
  intro i _ hne
  rw [polyRepr_monomial c (hcard.symm ▸ hr_lt), coeff_C_mul, coeff_X_pow] at hne
  have hir : i = r := by
    by_contra h
    simp [h] at hne
  subst hir
  exact hr_wt

private lemma algDeg_finset_sum_le {F ι : Type*} [Field F] [Fintype F]
    (s : Finset ι) (g : ι → F → F) (d : ℕ) (h : ∀ i ∈ s, algDeg (g i) ≤ d) :
    algDeg (fun x : F ↦ ∑ i ∈ s, g i x) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (algDeg_const (0 : F)).le.trans (Nat.zero_le d)
  | @insert a s ha ih =>
    have hfun : (fun x : F ↦ ∑ i ∈ insert a s, g i x) =
        (fun x : F ↦ g a x + ∑ i ∈ s, g i x) := funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (algDeg_add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Subadditivity of algebraic degree under pointwise multiplication over `𝔽_{2^n}`. -/
theorem algDeg_mul_le {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) (f g : F → F) :
    algDeg (fun x : F ↦ f x * g x) ≤ algDeg f + algDeg g := by
  have hrep : ∀ (h : F → F) (x : F),
      h x = ∑ i ∈ Finset.range (Fintype.card F), (polyRepr h).coeff i * x ^ i := by
    intro h x
    rw [← eval_polyRepr h x, eval_eq_sum_range' (natDegree_polyRepr_lt h)]
  have hmul : (fun x : F ↦ f x * g x) =
      fun x : F ↦ ∑ i ∈ Finset.range (Fintype.card F),
        ∑ j ∈ Finset.range (Fintype.card F),
          ((polyRepr f).coeff i * (polyRepr g).coeff j) * x ^ (i + j) := by
    funext x
    rw [hrep f x, hrep g x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]; ring
  rw [hmul]
  refine algDeg_finset_sum_le _ _ _ fun i hi ↦ ?_
  refine algDeg_finset_sum_le _ _ _ fun j hj ↦ ?_
  by_cases hci : (polyRepr f).coeff i = 0
  · simp only [hci, zero_mul]
    exact (algDeg_const (0 : F)).le.trans (Nat.zero_le _)
  · by_cases hcj : (polyRepr g).coeff j = 0
    · simp only [hcj, mul_zero, zero_mul]
      exact (algDeg_const (0 : F)).le.trans (Nat.zero_le _)
    · have hi_deg : twoWeight i ≤ algDeg f :=
        le_algDeg_of_hasTermOfAlgDeg
          ((hasTermOfAlgDeg_iff_exists _ _).mpr ⟨i, Finset.mem_range.mp hi, hci, rfl⟩)
      have hj_deg : twoWeight j ≤ algDeg g :=
        le_algDeg_of_hasTermOfAlgDeg
          ((hasTermOfAlgDeg_iff_exists _ _).mpr ⟨j, Finset.mem_range.mp hj, hcj, rfl⟩)
      exact (algDeg_const_mul_pow_le hn hcard _ (i + j)).trans
        ((twoWeight_add_le i j).trans (Nat.add_le_add hi_deg hj_deg))

/-- Squaring does not increase algebraic degree over `𝔽_{2^n}` in characteristic `2`. -/
theorem algDeg_sq_le {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) (f : F → F) :
    algDeg (fun x : F ↦ (f x) ^ 2) ≤ algDeg f := by
  have hrep : ∀ x : F, (f x) ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card F), ((polyRepr f).coeff i) ^ 2 * x ^ (2 * i) := by
    intro x
    rw [← eval_polyRepr f x, eval_eq_sum_range' (natDegree_polyRepr_lt f)]
    have hsq_sum : ∀ (s : Finset ℕ) (u : ℕ → F), (∑ i ∈ s, u i) ^ 2 = ∑ i ∈ s, (u i) ^ 2 := by
      intro s u
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        have h20 : (2 : F) = 0 := CharP.cast_eq_zero F 2
        calc
          (u a + ∑ i ∈ s, u i) ^ 2
              = (u a) ^ 2 + 2 * (u a * ∑ i ∈ s, u i) + (∑ i ∈ s, u i) ^ 2 := by ring
          _ = (u a) ^ 2 + (∑ i ∈ s, u i) ^ 2 := by rw [h20, zero_mul, add_zero]
    rw [hsq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← pow_mul, mul_comm i 2]
  rw [show (fun x : F ↦ (f x) ^ 2) = fun x : F ↦
      ∑ i ∈ Finset.range (Fintype.card F), ((polyRepr f).coeff i) ^ 2 * x ^ (2 * i) from
    funext hrep]
  refine algDeg_finset_sum_le _ _ _ fun i hi ↦ ?_
  by_cases hci : (polyRepr f).coeff i = 0
  · simp only [hci, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    exact (algDeg_const (0 : F)).le.trans (Nat.zero_le _)
  · have hi_deg : twoWeight i ≤ algDeg f :=
      le_algDeg_of_hasTermOfAlgDeg
        ((hasTermOfAlgDeg_iff_exists _ _).mpr ⟨i, Finset.mem_range.mp hi, hci, rfl⟩)
    exact (algDeg_const_mul_pow_le hn hcard _ (2 * i)).trans
      (by rw [twoWeight_two_mul]; exact hi_deg)

private lemma algDeg_pow_two_pow_le {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) (f : F → F) (j : ℕ) :
    algDeg (fun x : F ↦ (f x) ^ (2 ^ j)) ≤ algDeg f := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hfun : (fun x : F ↦ (f x) ^ (2 ^ (j + 1))) = fun x : F ↦ ((f x) ^ (2 ^ j)) ^ 2 :=
      funext fun x ↦ by rw [pow_succ, pow_mul]
    rw [hfun]
    exact (algDeg_sq_le hn hcard _).trans ih

/-- Every `𝔽₂`-linear endomorphism of `F ≃ 𝔽_{2^n}` is represented by a linearized polynomial
`∑_{j=0}^{n-1} c_j X^(2^j)`. -/
theorem exists_linearized_poly {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hcard : Fintype.card F = 2 ^ n) (L : F →ₗ[ZMod 2] F) :
    ∃ c : Fin n → F, ∀ x : F, L x = ∑ j : Fin n, c j * x ^ (2 ^ (j : ℕ)) := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  have hfin : Module.finrank (ZMod 2) F = n := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card, hcard] at hc
    exact Nat.pow_right_injective (by norm_num) hc.symm
  let Φ : (Fin n → F) → (F →ₗ[ZMod 2] F) := fun c ↦
    { toFun := fun x ↦ ∑ j : Fin n, c j * x ^ (2 ^ (j : ℕ))
      map_add' := fun x y ↦ by
        simp only [add_pow_two_pow, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        have ha : a = 0 ∨ a = 1 := by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases ha with rfl | rfl
        · simp [zero_pow (Nat.two_pow_pos _).ne']
        · simp }
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ hEq
    set P : F[X] := ∑ j : Fin n, C (c₁ j - c₂ j) * X ^ (2 ^ (j : ℕ))
    have hdegP : P.natDegree < Fintype.card F := by
      have hle : P.natDegree ≤ 2 ^ n - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
        dsimp only [Function.comp_apply]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        have hlt : 2 ^ (j : ℕ) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) j.isLt
        omega
      rw [hcard]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have heval : ∀ x : F, P.eval x = 0 := by
      intro x
      have hx := LinearMap.congr_fun hEq x
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hx
      rw [← coe_evalRingHom, map_sum]
      have hterm : ∑ j : Fin n, (evalRingHom x) (C (c₁ j - c₂ j) * X ^ (2 ^ (j : ℕ))) =
          (∑ j : Fin n, c₁ j * x ^ (2 ^ (j : ℕ))) - (∑ j : Fin n, c₂ j * x ^ (2 ^ (j : ℕ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [sub_mul]
      rw [hterm, hx, sub_self]
    have hP0 : P = 0 := by
      have hpr := polyRepr_eq_of_eval (fun _ : F ↦ (0 : F)) P
        (fun i hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdegP hi)) heval
      have hpr0 : polyRepr (fun _ : F ↦ (0 : F)) = 0 := by
        simpa using polyRepr_monomial (F := F) (0 : F) (e := 0) Fintype.card_pos
      exact hpr.symm.trans hpr0
    funext j
    have hcoeff := congrArg (fun Q : F[X] ↦ Q.coeff (2 ^ (j : ℕ))) hP0
    rw [coeff_zero, ← lcoeff_apply, map_sum] at hcoeff
    have hsum_single :
        ∑ i : Fin n, (lcoeff F (2 ^ (j : ℕ))) (C (c₁ i - c₂ i) * X ^ (2 ^ (i : ℕ))) =
          c₁ j - c₂ j := by
      rw [Finset.sum_eq_single j]
      · simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro i _ hij
        simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
        have hne : 2 ^ (j : ℕ) ≠ 2 ^ (i : ℕ) := fun h ↦
          hij (Fin.ext (Nat.pow_right_injective (by norm_num) h).symm)
        rw [ite_eq_right (fun h ↦ (hne h).elim), mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hsum_single] at hcoeff
    exact sub_eq_zero.mp hcoeff
  -- Count cardinalities via an 𝔽₂-basis of F to get bijectivity of Φ.
  classical
  let b := (Module.finBasis (ZMod 2) F).reindex (finCongr hfin)
  let e : (F →ₗ[ZMod 2] F) ≃ (Fin n → F) :=
    { toFun := fun f i ↦ f (b i)
      invFun := fun v ↦ b.constr (ZMod 2) v
      left_inv := fun f ↦ b.ext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp }
  let : Fintype (F →ₗ[ZMod 2] F) := Fintype.ofEquiv (Fin n → F) e.symm
  have hcard_eq : Fintype.card (Fin n → F) = Fintype.card (F →ₗ[ZMod 2] F) :=
    (Fintype.card_congr e).symm
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
  rcases hbij.surjective L with ⟨c, hc⟩
  exact ⟨c, fun x ↦ by rw [← hc]; rfl⟩

/-- Every `𝔽₂`-affine map `L : F →ᵃ[ZMod 2] F` has algebraic degree at most `1`. -/
theorem algDeg_affineMap_le_one {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n) (L : F →ᵃ[ZMod 2] F) :
    algDeg L ≤ 1 := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  rcases exists_linearized_poly hcard L.linear with ⟨c, hc⟩
  have hfun : (L : F → F) = fun x : F ↦ (∑ j : Fin n, c j * x ^ (2 ^ (j : ℕ))) + L 0 := by
    funext x
    have hsub := L.linear_apply_vsub x (0 : F)
    simp only [vsub_eq_sub, sub_zero] at hsub
    rw [← hc x, hsub, sub_add_cancel]
  rw [hfun]
  refine (algDeg_add_le _ _).trans (max_le ?_ ((algDeg_const (L 0)).le.trans (Nat.zero_le 1)))
  refine algDeg_finset_sum_le _ _ 1 fun j _ ↦ ?_
  have hwt : twoWeight (2 ^ (j : ℕ)) = 1 := by
    have h1 : twoWeight 1 = 1 := by simpa using twoWeight_two_pow_sub_one (m := 1)
    rw [← mul_one (2 ^ (j : ℕ)), twoWeight_pow_two_mul, h1]
  exact (algDeg_const_mul_pow_le hn hcard (c j) (2 ^ (j : ℕ))).trans (le_of_eq hwt)

/-- Left composition with an `𝔽₂`-affine map does not increase algebraic degree. -/
theorem algDeg_comp_affineMap_left_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    (L : F →ᵃ[ZMod 2] F) (f : F → F) :
    algDeg (fun x : F ↦ L (f x)) ≤ algDeg f := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  rcases exists_linearized_poly hcard L.linear with ⟨c, hc⟩
  have hfun : (fun x : F ↦ L (f x)) =
      fun x : F ↦ (∑ j : Fin n, c j * (f x) ^ (2 ^ (j : ℕ))) + L 0 := by
    funext x
    have hsub := L.linear_apply_vsub (f x) (0 : F)
    simp only [vsub_eq_sub, sub_zero] at hsub
    rw [← hc (f x), hsub, sub_add_cancel]
  rw [hfun]
  refine (algDeg_add_le _ _).trans (max_le ?_ ((algDeg_const (L 0)).le.trans (Nat.zero_le _)))
  refine algDeg_finset_sum_le _ _ (algDeg f) fun j _ ↦ ?_
  have hcmul : algDeg (fun x : F ↦ c j * (f x) ^ (2 ^ (j : ℕ))) ≤
      algDeg (fun _ : F ↦ c j) + algDeg (fun x : F ↦ (f x) ^ (2 ^ (j : ℕ))) :=
    algDeg_mul_le hn hcard _ _
  rw [algDeg_const, zero_add] at hcmul
  exact hcmul.trans (algDeg_pow_two_pow_le hn hcard f (j : ℕ))

/-- Right composition with an `𝔽₂`-affine map does not increase algebraic degree. -/
theorem algDeg_comp_affineMap_right_le {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    (f : F → F) (L : F →ᵃ[ZMod 2] F) :
    algDeg (fun x : F ↦ f (L x)) ≤ algDeg f := by
  have : CharP F 2 := charP_two_of_algebra_zmod
  have hpow : ∀ i : ℕ, algDeg (fun x : F ↦ (L x) ^ i) ≤ twoWeight i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i = 0
      · subst hi
        simp only [pow_zero, twoWeight_zero]
        exact (algDeg_const (1 : F)).le
      · have hlt : i / 2 < i := Nat.div_lt_self (Nat.pos_of_ne_zero hi) (by norm_num)
        have hwt := twoWeight_eq_mod_add_div i
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · have hi_eq : i = 2 * (i / 2) := by omega
          have hfun : (fun x : F ↦ (L x) ^ i) = fun x : F ↦ ((L x) ^ (i / 2)) ^ 2 :=
            funext fun x ↦ by conv_lhs => rw [hi_eq, mul_comm 2, pow_mul]
          rw [hfun, hwt, h0, zero_add]
          exact (algDeg_sq_le hn hcard _).trans (ih (i / 2) hlt)
        · have hi_eq : i = 2 * (i / 2) + 1 := by omega
          have hfun : (fun x : F ↦ (L x) ^ i) = fun x : F ↦ ((L x) ^ (i / 2)) ^ 2 * L x :=
            funext fun x ↦ by conv_lhs => rw [hi_eq, pow_succ, mul_comm 2, pow_mul]
          rw [hfun, hwt, h1]
          have h1' := algDeg_mul_le hn hcard (fun x : F ↦ ((L x) ^ (i / 2)) ^ 2) L
          have h2' := (algDeg_sq_le hn hcard (fun x : F ↦ (L x) ^ (i / 2))).trans (ih (i / 2) hlt)
          have h3' := algDeg_affineMap_le_one hn hcard L
          omega
  have hfun : (fun x : F ↦ f (L x)) =
      fun x : F ↦ ∑ i ∈ Finset.range (Fintype.card F), (polyRepr f).coeff i * (L x) ^ i := by
    funext x
    rw [← eval_polyRepr f (L x), eval_eq_sum_range' (natDegree_polyRepr_lt f)]
  rw [hfun]
  refine algDeg_finset_sum_le _ _ (algDeg f) fun i hi ↦ ?_
  by_cases hci : (polyRepr f).coeff i = 0
  · simp only [hci, zero_mul]
    exact (algDeg_const (0 : F)).le.trans (Nat.zero_le _)
  · have hi_deg : twoWeight i ≤ algDeg f :=
      le_algDeg_of_hasTermOfAlgDeg
        ((hasTermOfAlgDeg_iff_exists _ _).mpr ⟨i, Finset.mem_range.mp hi, hci, rfl⟩)
    have hcmul := algDeg_mul_le hn hcard (fun _ : F ↦ (polyRepr f).coeff i) (fun x : F ↦ (L x) ^ i)
    rw [algDeg_const, zero_add] at hcmul
    exact hcmul.trans ((hpow i).trans hi_deg)

/-- Affine-equivalent functions over `F ≃ 𝔽_{2^n}` have the same algebraic degree. -/
theorem algDeg_affine_equiv_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = 2 ^ n)
    {f g : F → F} (h : AffineEquivFn f g) :
    algDeg g = algDeg f := by
  rcases (affineEquivFn_iff _ _).mp h with ⟨L₁, L₂, hEq⟩
  have hle1 : algDeg g ≤ algDeg f := by
    rw [show g = fun x ↦ L₁ (f (L₂ x)) from funext hEq]
    exact (algDeg_comp_affineMap_left_le hn hcard L₁.toAffineMap _).trans
      (algDeg_comp_affineMap_right_le hn hcard f L₂.toAffineMap)
  have hle2 : algDeg f ≤ algDeg g := by
    have hinv : f = fun x ↦ L₁.symm (g (L₂.symm x)) := funext fun x ↦ by
      rw [hEq (L₂.symm x), L₂.apply_symm_apply, L₁.symm_apply_apply]
    rw [hinv]
    exact (algDeg_comp_affineMap_left_le hn hcard L₁.symm.toAffineMap _).trans
      (algDeg_comp_affineMap_right_le hn hcard g L₂.symm.toAffineMap)
  exact le_antisymm hle1 hle2

/-! ### Proposition 3.6 (Algebraic Degree of the Modified Dobbertin Functions) -/

/-- Core degree lower/upper bound in Proposition 3.6: if `k` is odd, `g : K → K` is a permutation,
and `algDeg (g + (·^3)) = m` with `1 ≤ m < k`, then
`4k + m ≤ algDeg (dobbertinModified K L k g) ≤ 5k - 1`. -/
theorem prop_deg_bounds_of_deg_add_cube {K L : Type*} [Field K] [Fintype K] [CharP K 2]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k m : ℕ}
    (hk : Odd k) (hm_pos : 1 ≤ m) (hm_lt : m < k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    {g : K → K} (hg_bij : Function.Bijective g)
    (hdeg : algDeg (fun x : K ↦ g x + x ^ 3) = m) :
    4 * k + m ≤ algDeg (dobbertinModified K L k g) ∧
      algDeg (dobbertinModified K L k g) ≤ 5 * k - 1 := by
  have hk_pos : 1 ≤ k := hk.pos
  have hf_bij : Function.Bijective (dobbertinModified K L k g) :=
    dobbertinModified_bijective hk hcardK hcardL hg_bij
  have hupper : algDeg (dobbertinModified K L k g) ≤ 5 * k - 1 :=
    algDeg_le_sub_one_of_bijective (by omega) hcardL hf_bij
  refine ⟨?_, hupper⟩
  -- Since algDeg (g + (·^3)) = m ≥ 1, g + (·^3) has a term of algebraic degree m = k - (k - m).
  have htermK : hasTermOfAlgDeg (fun x : K ↦ g x + x ^ 3) (k - (k - m)) := by
    rw [show k - (k - m) = m by omega, ← hdeg]
    exact hasTermOfAlgDeg_algDeg (by omega)
  rcases (hasTermOfAlgDeg_iff (t := k - m) (by omega) hcardK _).mp htermK with
    ⟨s, hs_lt, hws, hsumK⟩
  -- Evaluate ∑_{x ∈ L} f(x) x^s = algebraMap K L (∑_{y ∈ K} (g(y) + y^3) y^s) ≠ 0.
  have hsumL_ne : ∑ x : L, dobbertinModified K L k g x * x ^ s ≠ 0 := by
    classical
    set K_fin : Finset L := Finset.univ.image (algebraMap K L)
    have hmem_K : ∀ x : L, x ∈ K_fin ↔ x ∈ Set.range (algebraMap K L) := by
      intro x; simp [K_fin]
    have hsplit : ∑ x : L, dobbertinModified K L k g x * x ^ s =
        (∑ x ∈ K_fin, dobbertinModified K L k g x * x ^ s) +
        (∑ x ∈ K_finᶜ, dobbertinModified K L k g x * x ^ s) :=
      (Finset.sum_add_sum_compl K_fin _).symm
    have hsum_in : ∑ x ∈ K_fin, dobbertinModified K L k g x * x ^ s =
        algebraMap K L (∑ y : K, g y * y ^ s) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ (algebraMap K L).injective h), map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [dobbertinModified_algebraMap hk_pos hcardK, map_mul, map_pow]
    have hsum_out : ∑ x ∈ K_finᶜ, dobbertinModified K L k g x * x ^ s =
        (∑ x : L, x ^ dobbertinExp k * x ^ s) + algebraMap K L (∑ y : K, y ^ 3 * y ^ s) := by
      have h1 : ∑ x ∈ K_finᶜ, dobbertinModified K L k g x * x ^ s =
          ∑ x ∈ K_finᶜ, x ^ dobbertinExp k * x ^ s := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hnotK : x ∉ Set.range (algebraMap K L) := by
          rw [← hmem_K]; exact Finset.mem_compl.mp hx
        rw [dobbertinModified_of_notMem hcardK hcardL g hnotK]
      have h2 : ∑ x ∈ K_fin, x ^ dobbertinExp k * x ^ s =
          algebraMap K L (∑ y : K, y ^ 3 * y ^ s) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ (algebraMap K L).injective h), map_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pow_dobbertinExp_eq_cube_of_mem hk_pos hcardK y, map_mul, map_pow, map_pow]
      have htot := Finset.sum_add_sum_compl K_fin (fun x : L ↦ x ^ dobbertinExp k * x ^ s)
      rw [h1, ← h2]
      exact (add_eq_iff_eq_add_charTwo.mp (by rw [add_comm]; exact htot)).trans (add_comm _ _)
    have hsum_dob : ∑ x : L, x ^ dobbertinExp k * x ^ s = 0 := by
      have hpow_eq : ∑ x : L, x ^ dobbertinExp k * x ^ s =
          ∑ x : L, x ^ (dobbertinExp k + s) :=
        Finset.sum_congr rfl fun x _ ↦ (pow_add x _ _).symm
      rw [hpow_eq, sum_pow_eq_ite]
      have hlt := dobbertinExp_add_lt hk_pos hs_lt
      have hpos : 0 < dobbertinExp k + s := Nat.add_pos_left (dobbertinExp_pos hk_pos) s
      have hndvd : ¬ (Fintype.card L - 1 ∣ dobbertinExp k + s) := by
        rw [hcardL]
        exact Nat.not_dvd_of_pos_of_lt hpos hlt
      exact ite_eq_right (fun h ↦ (hndvd h.2).elim)
    rw [hsplit, hsum_in, hsum_out, hsum_dob, zero_add, ← map_add, ← Finset.sum_add_distrib]
    have hcomb : ∑ y : K, (g y * y ^ s + y ^ 3 * y ^ s) = ∑ y : K, (g y + y ^ 3) * y ^ s :=
      Finset.sum_congr rfl fun y _ ↦ (add_mul _ _ _).symm
    rw [hcomb]
    intro h0
    exact hsumK ((algebraMap K L).injective (h0.trans (map_zero _).symm))
  -- Apply Lemma 3.5 over L to conclude hasTermOfAlgDeg f (4k + m).
  have hs_lt_L : s < 2 ^ (5 * k) :=
    hs_lt.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have htermL : hasTermOfAlgDeg (dobbertinModified K L k g) (5 * k - (k - m)) :=
    (hasTermOfAlgDeg_iff (t := k - m) (by omega) hcardL _).mpr ⟨s, hs_lt_L, hws, hsumL_ne⟩
  rw [show 5 * k - (k - m) = 4 * k + m by omega] at htermL
  exact le_algDeg_of_hasTermOfAlgDeg htermL

/-- **Proposition 3.6(i)**: For odd `k > 3`, `m = k - 1`, and affine
permutations `L₁, L₂` over `K ≃ 𝔽_{2^k}`, the modified Dobbertin permutation has maximal
algebraic degree `algDeg f = 5k - 1`. -/
theorem prop_deg_k_sub_one {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ}
    (hk : Odd k) (hk3 : 3 < k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ (k - 1) - 1))
    algDeg (dobbertinModified K L k g) = 5 * k - 1 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  intro g
  have hcop : Nat.Coprime k (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have he_pos : 1 ≤ 2 ^ (k - 1) - 1 := by
    have : 2 ≤ 2 ^ (k - 1) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hg_bij : Function.Bijective g :=
    L₁.bijective.comp (((bijective_pow_iff_coprime he_pos).mpr
      (hcardK.symm ▸ coprime_two_pow_sub_one_of_coprime hcop)).comp L₂.bijective)
  have hdeg_g : algDeg g = k - 1 := by
    rw [algDeg_affine_equiv_eq (by omega) hcardK (f := fun x : K ↦ x ^ (2 ^ (k - 1) - 1))
        ((affineEquivFn_iff _ _).mpr ⟨L₁, L₂, fun _ ↦ rfl⟩)]
    have hlt : 2 ^ (k - 1) - 1 < Fintype.card K := by
      rw [hcardK]
      have : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    rw [algDeg_pow hlt, twoWeight_two_pow_sub_one]
  have hdeg_cube : algDeg (fun x : K ↦ x ^ 3) = 2 := by
    have hlt : 3 < Fintype.card K := by
      rw [hcardK]
      calc
        3 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [algDeg_pow hlt, show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, twoWeight_two_pow_sub_one]
  have hdeg_sum : algDeg (fun x : K ↦ g x + x ^ 3) = k - 1 := by
    rw [algDeg_add_eq_left_of_lt (by rw [hdeg_g, hdeg_cube]; omega), hdeg_g]
  have ⟨hlo, hhi⟩ := prop_deg_bounds_of_deg_add_cube hk (by omega) (by omega)
    hcardK hcardL hg_bij hdeg_sum
  omega

/-- **Proposition 3.6(ii)**: For odd `k > 3`, `m = (k + 1) / 2`, and affine
permutations `L₁, L₂` over `K ≃ 𝔽_{2^k}`, the modified Dobbertin permutation satisfies
`(9k + 1) / 2 ≤ algDeg f ≤ 5k - 1`. -/
theorem prop_deg_half_succ {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ}
    (hk : Odd k) (hk3 : 3 < k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ ((k + 1) / 2) - 1))
    (9 * k + 1) / 2 ≤ algDeg (dobbertinModified K L k g) ∧
      algDeg (dobbertinModified K L k g) ≤ 5 * k - 1 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  intro g
  set m := (k + 1) / 2
  have h2m : 2 * m = k + 1 := by rcases hk with ⟨t, rfl⟩; omega
  have hm3 : 3 ≤ m := by omega
  have hm_lt : m < k := by omega
  have hcop : Nat.Coprime k m := by
    rw [Nat.Coprime]
    have hd1 : Nat.gcd k m ∣ 2 * m := (Nat.gcd_dvd_right k m).mul_left 2
    have hd2 : Nat.gcd k m ∣ k := Nat.gcd_dvd_left k m
    have hd3 := Nat.dvd_sub hd1 hd2
    rw [h2m, Nat.add_sub_cancel_left] at hd3
    exact Nat.dvd_one.mp hd3
  have he_pos : 1 ≤ 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hg_bij : Function.Bijective g :=
    L₁.bijective.comp (((bijective_pow_iff_coprime he_pos).mpr
      (hcardK.symm ▸ coprime_two_pow_sub_one_of_coprime hcop)).comp L₂.bijective)
  have hdeg_g : algDeg g = m := by
    rw [algDeg_affine_equiv_eq (by omega) hcardK (f := fun x : K ↦ x ^ (2 ^ m - 1))
        ((affineEquivFn_iff _ _).mpr ⟨L₁, L₂, fun _ ↦ rfl⟩)]
    have hlt : 2 ^ m - 1 < Fintype.card K := by
      rw [hcardK]
      have : 2 ^ m < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hm_lt
      omega
    rw [algDeg_pow hlt, twoWeight_two_pow_sub_one]
  have hdeg_cube : algDeg (fun x : K ↦ x ^ 3) = 2 := by
    have hlt : 3 < Fintype.card K := by
      rw [hcardK]
      calc
        3 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [algDeg_pow hlt, show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, twoWeight_two_pow_sub_one]
  have hdeg_sum : algDeg (fun x : K ↦ g x + x ^ 3) = m := by
    rw [algDeg_add_eq_left_of_lt (by rw [hdeg_g, hdeg_cube]; omega), hdeg_g]
  have ⟨hlo, hhi⟩ := prop_deg_bounds_of_deg_add_cube hk (by omega) hm_lt
    hcardK hcardL hg_bij hdeg_sum
  have h9k : (9 * k + 1) / 2 = 4 * k + m := by omega
  rw [h9k]
  exact ⟨hlo, hhi⟩

/-- **Proposition 3.6(iii)**: For odd `k > 3`, `m = 2`, and affine
permutations `L₁, L₂` over `K ≃ 𝔽_{2^k}` satisfying `algDeg (g + (·^3)) = 2`, the modified
Dobbertin permutation satisfies `4k + 2 ≤ algDeg f ≤ 5k - 1`. -/
theorem prop_deg_two {K L : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    [Field L] [Fintype L] [Algebra K L] [CharP L 2] {k : ℕ}
    (hk : Odd k) (hk3 : 3 < k)
    (hcardK : Fintype.card K = 2 ^ k) (hcardL : Fintype.card L = 2 ^ (5 * k))
    (L₁ L₂ : K ≃ᵃ[ZMod 2] K)
    (hdeg : algDeg (fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ 2 - 1)) + x ^ 3) = 2) :
    let g := fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ 2 - 1))
    4 * k + 2 ≤ algDeg (dobbertinModified K L k g) ∧
      algDeg (dobbertinModified K L k g) ≤ 5 * k - 1 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  intro g
  have hcop : Nat.Coprime k 2 := by
    rcases hk with ⟨t, rfl⟩
    rw [Nat.Coprime, Nat.gcd_comm]
    have hmod : (2 * t + 1) % 2 = 1 := by omega
    rw [Nat.gcd_rec, hmod]
    norm_num
  have hg_bij : Function.Bijective g :=
    L₁.bijective.comp (((bijective_pow_iff_coprime (by norm_num : 1 ≤ 3)).mpr
      (hcardK.symm ▸ coprime_two_pow_sub_one_of_coprime hcop)).comp L₂.bijective)
  exact prop_deg_bounds_of_deg_add_cube hk (by norm_num) (by omega)
    hcardK hcardL hg_bij hdeg

/-- Existence witness for Proposition 3.6(iii): for every `k > 3` (`K ≃ 𝔽_{2^k}`), there exist
affine permutations `L₁, L₂ : K ≃ᵃ[ZMod 2] K` such that `algDeg (L₁ ∘ (·^3) ∘ L₂ + (·^3)) = 2`
(explicitly, `L₁(x) = α * x` with `α ∈ K \ {0, 1}` and `L₂ = id`). -/
theorem exists_affineEquiv_deg_add_cube_eq_two {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {k : ℕ} (hk3 : 3 < k) (hcardK : Fintype.card K = 2 ^ k) :
    ∃ L₁ L₂ : K ≃ᵃ[ZMod 2] K,
      algDeg (fun x : K ↦ L₁ ((L₂ x) ^ (2 ^ 2 - 1)) + x ^ 3) = 2 := by
  have : CharP K 2 := charP_two_of_algebra_zmod
  classical
  have hlt3 : 3 < Fintype.card K := by
    rw [hcardK]
    calc
      3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hex : ∃ α : K, α ≠ 0 ∧ α ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset K) ⊆ ({0, 1} : Finset K) := by
      intro x _
      by_cases hx0 : x = 0
      · simp [hx0]
      · simp [h x hx0]
    have hle : Fintype.card K ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  rcases hex with ⟨α, hα0, hα1⟩
  let mulα : K ≃ₗ[ZMod 2] K :=
    { toFun := fun x ↦ α * x
      invFun := fun x ↦ α⁻¹ * x
      left_inv := fun x ↦ inv_mul_cancel_left₀ hα0 x
      right_inv := fun x ↦ mul_inv_cancel_left₀ hα0 x
      map_add' := fun x y ↦ mul_add α x y
      map_smul' := fun c x ↦ by
        have hc : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc with rfl | rfl <;> simp }
  refine ⟨mulα.toAffineEquiv, AffineEquiv.refl (ZMod 2) K, ?_⟩
  have hfun : (fun x : K ↦ mulα.toAffineEquiv ((AffineEquiv.refl (ZMod 2) K x) ^ (2 ^ 2 - 1)) +
      x ^ 3) = fun x : K ↦ (α + 1) * x ^ 3 := funext fun x ↦ by
    change α * x ^ 3 + x ^ 3 = (α + 1) * x ^ 3
    ring
  rw [hfun]
  have hα1_ne : α + 1 ≠ 0 := fun h0 ↦ hα1 (eq_of_add_eq_zero_charTwo h0)
  have hpr : polyRepr (fun x : K ↦ (α + 1) * x ^ 3) = C (α + 1) * X ^ 3 :=
    polyRepr_monomial (α + 1) hlt3
  apply le_antisymm
  · rw [algDeg_le_iff]
    intro i _ hne
    rw [hpr, coeff_C_mul, coeff_X_pow] at hne
    have hi3 : i = 3 := by by_contra h; simp [h] at hne
    subst hi3
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, twoWeight_two_pow_sub_one]
  · refine le_algDeg_of_hasTermOfAlgDeg ((hasTermOfAlgDeg_iff_exists _ _).mpr ⟨3, hlt3, ?_, by
      rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, twoWeight_two_pow_sub_one]⟩)
    rw [hpr, coeff_C_mul, coeff_X_pow_self, mul_one]
    exact hα1_ne

end Papers.arxiv_2103_10687
