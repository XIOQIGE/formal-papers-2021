module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Complete Homogeneous Symmetric Polynomials and Partial-Fraction Closed Forms

Algebraic and generating-function identities under standard Lean axioms for evaluating product-form
stationary distributions in parallel-server redundancy systems (`arXiv:2111.05777v2`), grounded on
canonical `Mathlib` symmetric polynomials (`MvPolynomial.hsymm` and `MvPolynomial.esymm`):

1. **Complete homogeneous symmetric polynomials** (`completeHomogPoly`): evaluation of
   `MvPolynomial.hsymm (Fin m) ℝ q`, monomial expansion over `Finset.piAntidiag`, coordinate
   splitting recurrences, permutation invariance, homogeneity, nonnegativity, and monotonicity.
2. **Generating functions, 2- and 3-variable partial fractions, and Vieta multinomial inversion**:
   rational generating series `hasSum_completeHomogPoly`, explicit 2- and 3-variable evaluations
   (`completeHomogPoly_two_same`, `completeHomogPoly_two_ne`, `completeHomogPoly_three_distinct`,
   `completeHomogPoly_three_double`), elementary symmetric polynomial evaluations (`elemSymmPoly`
   via `MvPolynomial.esymm`), and multinomial inversion over `weightedPartFinset`.

## Main declarations

* `completeHomogPoly`, `completeHomogPoly_eq_sum_piAntidiag`, `hasSum_completeHomogPoly`:
  complete homogeneous symmetric polynomial evaluation on `Fin m → ℝ` and generating series.
* `completeHomogPoly_two_same`, `completeHomogPoly_two_ne`, `completeHomogPoly_three_distinct`,
  `completeHomogPoly_three_double`: explicit 2- and 3-variable partial-fraction evaluations.
* `elemSymmPoly`, `elemSymmPoly_eq_sum_powersetCard`, `weightedPartFinset`,
  `completeHomogPoly_eq_sum_elemSymmPoly`: elementary symmetric evaluations and Vieta multinomial
  inversion.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.1:
  stationary queue-length closed forms and normalization constants via `hasSum_completeHomogPoly`,
  `completeHomogPoly_two_same`, `completeHomogPoly_two_ne`, `completeHomogPoly_three_distinct`,
  and `completeHomogPoly_three_double`.
* Subsection 3.1 classical power-of-$d$ display equations (lines 265–278): `elemSymmPoly`,
  `weightedPartFinset`, and `completeHomogPoly_eq_sum_elemSymmPoly`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2111_05777

/-! ### 1. Complete homogeneous symmetric polynomials -/

/-- The complete homogeneous symmetric polynomial of degree `q` in `m` real variables,
defined as evaluation of the canonical `Mathlib` complete symmetric polynomial
`MvPolynomial.hsymm (Fin m) ℝ q` at `x`. -/
noncomputable def completeHomogPoly (m q : ℕ) (x : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) ℝ q)

/-- Definitional characterization of `completeHomogPoly` via `MvPolynomial.hsymm`. -/
theorem completeHomogPoly_def (m q : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly m q x = MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) ℝ q) := by
  rfl

/-- Monomial expansion of `completeHomogPoly` over `Finset.piAntidiag Finset.univ q`. -/
theorem completeHomogPoly_eq_sum_piAntidiag (m q : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly m q x =
      ∑ c ∈ Finset.piAntidiag Finset.univ q, ∏ i : Fin m, x i ^ c i := by
  rw [completeHomogPoly_def, TauCeti.hsymm_eq_sum_piAntidiag]
  simp [map_sum, map_prod]

@[simp, grind =]
theorem completeHomogPoly_zero_right (m : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly m 0 x = 1 := by
  simp [completeHomogPoly_def]

@[simp, grind =]
theorem completeHomogPoly_zero_left (q : ℕ) (x : Fin 0 → ℝ) :
    completeHomogPoly 0 (q + 1) x = 0 := by
  have hempty : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
  rw [completeHomogPoly_eq_sum_piAntidiag, hempty,
    Finset.piAntidiag_empty_of_ne_zero (Nat.succ_ne_zero q),
    Finset.sum_empty]

@[simp, grind =]
theorem completeHomogPoly_one_right (m : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly m 1 x = ∑ i : Fin m, x i := by
  rw [completeHomogPoly_eq_sum_piAntidiag]
  symm
  refine Finset.sum_bij (fun i _ ↦ Function.update (0 : Fin m → ℕ) i 1) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    change ∑ k : Fin m, Function.update (0 : Fin m → ℕ) i 1 k = 1
    rw [Finset.sum_eq_single i (fun j _ hj ↦ Function.update_of_ne hj 1 _)
      (fun h ↦ absurd (Finset.mem_univ i) h), Function.update_self]
  · intro i _ j _ hij
    by_contra hne
    have hval := congr_fun hij i
    simp [hne] at hval
  · intro c hc
    rw [Finset.mem_piAntidiag] at hc
    obtain ⟨hsum, _⟩ := hc
    change ∑ k : Fin m, c k = 1 at hsum
    have hex : ∃ i : Fin m, c i ≠ 0 := by
      by_contra! hall
      simp [hall] at hsum
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, Finset.mem_univ i, ?_⟩
    have hzero : ∀ j : Fin m, j ≠ i → c j = 0 := by
      intro j hji
      by_contra hj0
      have h1 : 1 ≤ c i := Nat.pos_of_ne_zero hi
      have h2 : 1 ≤ c j := Nat.pos_of_ne_zero hj0
      have hle : c i + c j ≤ ∑ k : Fin m, c k :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j)
          hji.symm
      omega
    have hci : c i = 1 := by
      rw [← hsum, Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj)
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    ext j
    by_cases hji : j = i
    · subst hji; simp [hci]
    · simp [Function.update_of_ne hji, hzero j hji]
  · intro i _
    symm
    refine Finset.prod_eq_single i (fun j _ hji ↦ by simp [Function.update_of_ne hji])
      (fun h ↦ absurd (Finset.mem_univ i) h) |> Eq.trans <| by simp

@[simp, grind =]
theorem completeHomogPoly_one_left (q : ℕ) (x : Fin 1 → ℝ) :
    completeHomogPoly 1 q x = x 0 ^ q := by
  rw [completeHomogPoly_eq_sum_piAntidiag]
  have hpi : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) q = {fun _ ↦ q} := by
    ext c
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_univ, implies_true,
      and_true, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, h], fun h ↦ congr_fun h 0⟩
  rw [hpi, Finset.sum_singleton, Fin.prod_univ_one]

/-- Coordinate-splitting recurrence for `completeHomogPoly` peeling off the first coordinate
along `Finset.antidiagonal`. -/
theorem completeHomogPoly_cons_antidiagonal (m q : ℕ) (a : ℝ) (x : Fin m → ℝ) :
    completeHomogPoly (m + 1) q (Fin.cons a x) =
      ∑ p ∈ Finset.antidiagonal q, a ^ p.1 * completeHomogPoly m p.2 x := by
  simp only [completeHomogPoly_eq_sum_piAntidiag, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_sigma' (Finset.antidiagonal q) (fun p ↦ Finset.piAntidiag Finset.univ p.2)]
  refine Finset.sum_bij (fun c _ ↦ ⟨(c 0, ∑ j : Fin m, c j.succ), Fin.tail c⟩) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_piAntidiag] at hc
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag]
    refine ⟨?_, rfl, fun _ _ ↦ Finset.mem_univ _⟩
    simpa [Fin.sum_univ_succ] using hc.1
  · intro c₁ _ c₂ _ h
    rw [Sigma.mk.inj_iff] at h
    rcases h with ⟨hp, htail⟩
    have h0 : c₁ 0 = c₂ 0 := (Prod.mk.inj hp).1
    have ht : Fin.tail c₁ = Fin.tail c₂ := eq_of_heq htail
    ext i
    refine Fin.cases h0 (fun j ↦ congr_fun ht j) i
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_piAntidiag] at hp
    refine ⟨Fin.cons p.1.1 p.2, ?_, ?_⟩
    · rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simpa [hp.2.1] using hp.1
    · exact Sigma.ext (Prod.ext rfl (by simp [hp.2.1])) (heq_of_eq (funext fun _ ↦ rfl))
  · intro c _
    rw [Fin.prod_univ_succ]
    rfl

/-- Coordinate-splitting recurrence for `completeHomogPoly` peeling off the first variable. -/
theorem completeHomogPoly_cons (m q : ℕ) (a : ℝ) (x : Fin m → ℝ) :
    completeHomogPoly (m + 1) q (Fin.cons a x) =
      ∑ k ∈ Finset.range (q + 1), a ^ k * completeHomogPoly m (q - k) x := by
  rw [completeHomogPoly_cons_antidiagonal, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ a ^ k * completeHomogPoly m l x)]

/-- Two-term Pascal-type recurrence for `completeHomogPoly` in `m + 1` variables and
degree `q + 1`. -/
theorem completeHomogPoly_cons_succ (m q : ℕ) (a : ℝ) (x : Fin m → ℝ) :
    completeHomogPoly (m + 1) (q + 1) (Fin.cons a x) =
      completeHomogPoly m (q + 1) x + a * completeHomogPoly (m + 1) q (Fin.cons a x) := by
  rw [completeHomogPoly_cons, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
    completeHomogPoly_cons, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc]

/-- Permutation invariance of `completeHomogPoly`: permuting the input coordinates leaves the
complete homogeneous symmetric polynomial unchanged. -/
theorem completeHomogPoly_comp_equiv {m : ℕ} (σ : Fin m ≃ Fin m) (q : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly m q (x ∘ σ) = completeHomogPoly m q x := by
  rw [completeHomogPoly_eq_sum_piAntidiag, completeHomogPoly_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun c _ ↦ c ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_piAntidiag] at hc ⊢
    exact ⟨(Equiv.sum_comp σ.symm c).trans hc.1, fun _ _ ↦ Finset.mem_univ _⟩
  · intro c₁ _ c₂ _ h
    ext i
    simpa using congr_fun h (σ i)
  · intro d hd
    rw [Finset.mem_piAntidiag] at hd
    refine ⟨d ∘ σ, Finset.mem_piAntidiag.mpr ⟨(Equiv.sum_comp σ d).trans hd.1,
      fun _ _ ↦ Finset.mem_univ _⟩, by ext i; simp⟩
  · intro c _
    exact (Finset.prod_congr rfl fun i _ ↦ by simp).trans
      (Equiv.prod_comp σ fun i ↦ x i ^ c (σ.symm i))

/-- Coordinate-splitting recurrence for `completeHomogPoly` peeling off the last coordinate. -/
theorem completeHomogPoly_snoc (m q : ℕ) (x : Fin m → ℝ) (a : ℝ) :
    completeHomogPoly (m + 1) q (Fin.snoc x a) =
      ∑ k ∈ Finset.range (q + 1), completeHomogPoly m (q - k) x * a ^ k := by
  have hrev : Fin.snoc x a ∘ Fin.revPerm = Fin.cons a (x ∘ Fin.revPerm) := by
    ext i
    exact Fin.cases (by simp [Fin.revPerm_apply, Fin.rev_zero])
      (fun j ↦ by simp [Fin.revPerm_apply, Fin.rev_succ]) i
  rw [← completeHomogPoly_comp_equiv Fin.revPerm q (Fin.snoc x a), hrev, completeHomogPoly_cons]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [completeHomogPoly_comp_equiv, mul_comm]

/-- Coordinate-splitting recurrence for `completeHomogPoly` on `Fin (m + 1)` separating the
final variable `x (Fin.last m)`. -/
theorem completeHomogPoly_succ (m q : ℕ) (x : Fin (m + 1) → ℝ) :
    completeHomogPoly (m + 1) q x =
      ∑ k ∈ Finset.range (q + 1),
        completeHomogPoly m (q - k) (fun i ↦ x i.castSucc) * x (Fin.last m) ^ k := by
  conv_lhs => rw [← Fin.snoc_init_self x]
  exact completeHomogPoly_snoc m q _ _

@[simp, grind =]
theorem completeHomogPoly_cons_zero (m q : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly (m + 1) q (Fin.cons 0 x) = completeHomogPoly m q x := by
  rw [completeHomogPoly_cons, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk])
    (by simp)]
  simp

@[simp, grind =]
theorem completeHomogPoly_snoc_zero (m q : ℕ) (x : Fin m → ℝ) :
    completeHomogPoly (m + 1) q (Fin.snoc x 0) = completeHomogPoly m q x := by
  rw [completeHomogPoly_snoc, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk])
    (by simp)]
  simp

/-- Homogeneity of degree `q` of `completeHomogPoly` under scalar multiplication. -/
@[simp, grind =]
theorem completeHomogPoly_smul (m q : ℕ) (c : ℝ) (x : Fin m → ℝ) :
    completeHomogPoly m q (c • x) = c ^ q * completeHomogPoly m q x := by
  rw [completeHomogPoly_eq_sum_piAntidiag, completeHomogPoly_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_piAntidiag] at hd
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd.1]

/-- Nonnegativity of `completeHomogPoly` on the nonnegative orthant. -/
theorem completeHomogPoly_nonneg {m : ℕ} (q : ℕ) {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ completeHomogPoly m q x := by
  rw [completeHomogPoly_eq_sum_piAntidiag]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- Coordinatewise monotonicity of `completeHomogPoly` on the nonnegative orthant. -/
theorem completeHomogPoly_mono {m : ℕ} (q : ℕ) {x y : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) :
    completeHomogPoly m q x ≤ completeHomogPoly m q y := by
  induction m generalizing q with
  | zero => cases q <;> simp
  | succ m ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y,
      completeHomogPoly_cons, completeHomogPoly_cons]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul (pow_le_pow_left₀ (hx 0) (hxy 0) k)
      (ih (q - k) (fun i ↦ hx i.succ) (fun i ↦ hxy i.succ))
      (completeHomogPoly_nonneg (q - k) fun i ↦ hx i.succ)
      (pow_nonneg ((hx 0).trans (hxy 0)) k)

private lemma norm_completeHomogPoly_le (m q : ℕ) (x : Fin m → ℝ) :
    ‖completeHomogPoly m q x‖ ≤ completeHomogPoly m q (fun i ↦ |x i|) := by
  rw [Real.norm_eq_abs, completeHomogPoly_eq_sum_piAntidiag, completeHomogPoly_eq_sum_piAntidiag]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [Finset.abs_prod]
  exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ abs_pow (x i) (c i))

/-! ### 2. Generating-function sum, 2- and 3-variable closed forms, and Vieta inversion -/

/-- Rational generating-function identity for complete homogeneous symmetric polynomials:
when `|x i| < 1` for every coordinate `i`, the degree series `∑' q, completeHomogPoly m q x`
converges to `∏ i, (1 - x i)⁻¹`. -/
theorem hasSum_completeHomogPoly {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, |x i| < 1) :
    HasSum (fun q ↦ completeHomogPoly m q x) (∏ i : Fin m, (1 - x i)⁻¹) := by
  induction m with
  | zero =>
    have hfun : (fun q ↦ completeHomogPoly 0 q x) = fun q ↦ if q = 0 then (1 : ℝ) else 0 := by
      ext q; cases q <;> simp
    rw [hfun, Fin.prod_univ_zero]
    exact hasSum_ite_eq 0 (1 : ℝ)
  | succ m ih =>
    let a : ℝ := x 0
    let x' : Fin m → ℝ := Fin.tail x
    have ha : |a| < 1 := hx 0
    have hx' : ∀ i : Fin m, |x' i| < 1 := fun i ↦ hx i.succ
    have hf : HasSum (fun k ↦ a ^ k) (1 - a)⁻¹ := hasSum_geometric_of_abs_lt_one ha
    have hg : HasSum (fun l ↦ completeHomogPoly m l x') (∏ i : Fin m, (1 - x' i)⁻¹) := ih hx'
    have hfnorm : Summable (fun k : ℕ ↦ ‖a ^ k‖) := by
      simpa only [Real.norm_eq_abs, abs_pow] using
        (hasSum_geometric_of_abs_lt_one (by simpa only [abs_abs] using ha)).summable
    have hgnorm : Summable (fun l : ℕ ↦ ‖completeHomogPoly m l x'‖) := by
      have hgabs :=
        (ih (x := fun i ↦ |x' i|) (fun i ↦ by simpa only [abs_abs] using hx' i)).summable
      exact hgabs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun l ↦ norm_completeHomogPoly_le m l x')
    have hcauchy : HasSum
        (fun q ↦ ∑ k ∈ Finset.range (q + 1), a ^ k * completeHomogPoly m (q - k) x')
        ((1 - a)⁻¹ * ∏ i : Fin m, (1 - x' i)⁻¹) := by
      simpa only [hf.tsum_eq, hg.tsum_eq] using
        hasSum_sum_range_mul_of_summable_norm (R := ℝ) hfnorm hgnorm
    have hterm : (fun q ↦ completeHomogPoly (m + 1) q x) =
        fun q ↦ ∑ k ∈ Finset.range (q + 1), a ^ k * completeHomogPoly m (q - k) x' := by
      ext q
      conv_lhs => rw [← Fin.cons_self_tail x]
      exact completeHomogPoly_cons m q a x'
    rw [hterm, Fin.prod_univ_succ]
    exact hcauchy

/-- Closed-form evaluation of `completeHomogPoly` on two equal arguments `![a, a]`. -/
theorem completeHomogPoly_two_same (a : ℝ) (q : ℕ) :
    completeHomogPoly 2 q ![a, a] = ((q : ℝ) + 1) * a ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hcons : (![a, a] : Fin 2 → ℝ) = Fin.cons a ![a] := rfl
    rw [hcons, completeHomogPoly_cons_succ, completeHomogPoly_one_left, ← hcons, ih]
    simp only [Matrix.cons_val_zero]
    push_cast; ring

/-- Partial-fraction evaluation of `completeHomogPoly` on two distinct arguments `![a, b]`. -/
theorem completeHomogPoly_two_ne {a b : ℝ} (hab : a ≠ b) (q : ℕ) :
    completeHomogPoly 2 q ![a, b] =
      a / (a - b) * a ^ q + b / (b - a) * b ^ q := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  induction q with
  | zero => rw [completeHomogPoly_zero_right]; field_simp; ring
  | succ q ih =>
    have hcons : (![a, b] : Fin 2 → ℝ) = Fin.cons a ![b] := rfl
    rw [hcons, completeHomogPoly_cons_succ, completeHomogPoly_one_left, ← hcons, ih]
    simp only [Matrix.cons_val_zero]; field_simp; ring

/-- Partial-fraction evaluation of `completeHomogPoly` on three pairwise distinct arguments
`![a, b, c]`. -/
theorem completeHomogPoly_three_distinct {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : ℕ) :
    completeHomogPoly 3 q ![a, b, c] =
      a ^ 2 / ((a - b) * (a - c)) * a ^ q +
        b ^ 2 / ((b - a) * (b - c)) * b ^ q +
        c ^ 2 / ((c - a) * (c - b)) * c ^ q := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hca' : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hcb' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  induction q with
  | zero => rw [completeHomogPoly_zero_right]; field_simp; ring
  | succ q ih =>
    have hcons : (![a, b, c] : Fin 3 → ℝ) = Fin.cons a ![b, c] := rfl
    rw [hcons, completeHomogPoly_cons_succ, completeHomogPoly_two_ne hbc, ← hcons, ih]
    field_simp; ring

/-- Partial-fraction evaluation of `completeHomogPoly` on three arguments `![a, a, b]` with a
repeated root `a ≠ b`. -/
theorem completeHomogPoly_three_double {a b : ℝ} (hab : a ≠ b) (q : ℕ) :
    completeHomogPoly 3 q ![a, a, b] =
      b ^ 2 / (b - a) ^ 2 * b ^ q +
        (((q : ℝ) + 1) * a / (a - b) - a * b / (a - b) ^ 2) * a ^ q := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  induction q with
  | zero => rw [completeHomogPoly_zero_right]; field_simp; ring
  | succ q ih =>
    have hcons : (![a, a, b] : Fin 3 → ℝ) = Fin.cons a ![a, b] := rfl
    rw [hcons, completeHomogPoly_cons_succ, completeHomogPoly_two_ne hab, ← hcons, ih]
    push_cast; field_simp; ring

/-- The `j`-th elementary symmetric polynomial in `m` real variables, defined as evaluation of
the canonical `Mathlib` elementary symmetric polynomial `MvPolynomial.esymm (Fin m) ℝ j` at `y`. -/
noncomputable def elemSymmPoly (m j : ℕ) (y : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval y (MvPolynomial.esymm (Fin m) ℝ j)

/-- Definitional characterization of `elemSymmPoly` via `MvPolynomial.esymm`. -/
theorem elemSymmPoly_def (m j : ℕ) (y : Fin m → ℝ) :
    elemSymmPoly m j y = MvPolynomial.eval y (MvPolynomial.esymm (Fin m) ℝ j) := by
  rfl

/-- Subset-product expansion of `elemSymmPoly` over `powersetCard j`. -/
theorem elemSymmPoly_eq_sum_powersetCard (m j : ℕ) (y : Fin m → ℝ) :
    elemSymmPoly m j y =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ s, y i := by
  rw [elemSymmPoly_def, MvPolynomial.esymm]
  simp [map_sum, map_prod]

@[simp, grind =]
theorem elemSymmPoly_zero_right (m : ℕ) (y : Fin m → ℝ) :
    elemSymmPoly m 0 y = 1 := by
  simp [elemSymmPoly_def]

/-- The finite set of weighted partition tuples `n : Fin q → ℕ` satisfying
`∑ j : Fin q, (j.val + 1) * n j = q`. -/
def weightedPartFinset (q : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q ↦ Finset.range (q + 1)).filter
    fun n ↦ ∑ j : Fin q, (j.val + 1) * n j = q

lemma weightedPartFinset_def (q : ℕ) :
    weightedPartFinset q =
      (Fintype.piFinset fun _ : Fin q ↦ Finset.range (q + 1)).filter
        fun n ↦ ∑ j : Fin q, (j.val + 1) * n j = q := by
  rfl

@[simp, grind =]
theorem mem_weightedPartFinset {q : ℕ} {n : Fin q → ℕ} :
    n ∈ weightedPartFinset q ↔ ∑ j : Fin q, (j.val + 1) * n j = q := by
  rw [weightedPartFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun hsum ↦ ⟨fun j ↦ ?_, hsum⟩⟩
  rw [Finset.mem_range]
  have hle : (j.val + 1) * n j ≤ ∑ i : Fin q, (i.val + 1) * n i :=
    Finset.single_le_sum (f := fun i : Fin q ↦ (i.val + 1) * n i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hle' : n j ≤ (j.val + 1) * n j := Nat.le_mul_of_pos_left (n j) (Nat.succ_pos j.val)
  omega

section VietaInversion

private noncomputable def polyE (m : ℕ) (y : Fin m → ℝ) : Polynomial ℝ :=
  ∏ i : Fin m, (1 - Polynomial.C (y i) * Polynomial.X)

private noncomputable def polyH (m q : ℕ) (y : Fin m → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (q + 1), Polynomial.C (completeHomogPoly m k y) * Polynomial.X ^ k

private noncomputable def polyA (m q : ℕ) (y : Fin m → ℝ) : Polynomial ℝ :=
  ∑ j : Fin q,
    Polynomial.C ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) *
      Polynomial.X ^ (j.val + 1)

private noncomputable def polyG (m q : ℕ) (y : Fin m → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (q + 1), polyA m q y ^ k

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simp_rw [← Polynomial.lcoeff_apply (R := ℝ), map_sum]

private lemma coeff_mul_eq_of_right {F P₁ P₂ : Polynomial ℝ} {q : ℕ}
    (h : ∀ r ≤ q, P₁.coeff r = P₂.coeff r) {r : ℕ} (hr : r ≤ q) :
    (F * P₁).coeff r = (F * P₂).coeff r := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [Finset.mem_antidiagonal] at hkl
  rw [h kl.2 (by omega)]

private lemma coeff_polyH_of_le {m q r : ℕ} (y : Fin m → ℝ) (hr : r ≤ q) :
    (polyH m q y).coeff r = completeHomogPoly m r y := by
  rw [polyH, coeff_finset_sum]
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r < q + 1 by omega]

private lemma coeff_polyE_mul_polyH (m q : ℕ) (y : Fin m → ℝ) {r : ℕ} (hr : r ≤ q) :
    (polyE m y * polyH m q y).coeff r = if r = 0 then 1 else 0 := by
  induction m with
  | zero =>
    have hE : polyE 0 y = 1 := by simp [polyE]
    rw [hE, one_mul, coeff_polyH_of_le y hr]
    cases r <;> simp
  | succ m ih =>
    have hE : polyE (m + 1) y = (1 - Polynomial.C (y 0) * Polynomial.X) * polyE m (Fin.tail y) := by
      rw [polyE, Fin.prod_univ_succ]; rfl
    have hassoc : polyE (m + 1) y * polyH (m + 1) q y =
        polyE m (Fin.tail y) * ((1 - Polynomial.C (y 0) * Polynomial.X) * polyH (m + 1) q y) := by
      rw [hE]; ring
    rw [hassoc, coeff_mul_eq_of_right ?_ hr, ih (Fin.tail y)]
    intro s hs
    have hstep : (1 - Polynomial.C (y 0) * Polynomial.X) * polyH (m + 1) q y =
        polyH (m + 1) q y - Polynomial.C (y 0) * (Polynomial.X * polyH (m + 1) q y) := by
      ring
    rw [hstep, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_polyH_of_le y hs,
      coeff_polyH_of_le (Fin.tail y) hs]
    cases s with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, coeff_polyH_of_le y (by omega)]
      conv_lhs => enter [1]; rw [← Fin.cons_self_tail y]
      conv_lhs => enter [2, 2]; rw [← Fin.cons_self_tail y]
      rw [completeHomogPoly_cons_succ]; ring

private lemma coeff_polyE (m j : ℕ) (y : Fin m → ℝ) :
    (polyE m y).coeff j = (-1 : ℝ) ^ j * elemSymmPoly m j y := by
  have hprod : polyE m y =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        Polynomial.C ((-1 : ℝ) ^ t.card * ∏ i ∈ t, y i) * Polynomial.X ^ t.card := by
    have h1 : polyE m y = ∏ i ∈ (Finset.univ : Finset (Fin m)),
        (1 + Polynomial.C (-y i) * Polynomial.X) := by
      simp [polyE, sub_eq_add_neg]
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
      show (∏ i ∈ t, -y i) = (-1 : ℝ) ^ t.card * ∏ i ∈ t, y i by
        conv_lhs => enter [2, i]; rw [neg_eq_neg_one_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const]]
  rw [hprod, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := j)]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, elemSymmPoly_eq_sum_powersetCard,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_powersetCard.mp ht).2]

private lemma coeff_one_sub_polyA_eq_polyE {m q r : ℕ} (y : Fin m → ℝ) (hr : r ≤ q) :
    (1 - polyA m q y).coeff r = (polyE m y).coeff r := by
  rw [Polynomial.coeff_sub, coeff_polyE]
  cases r with
  | zero =>
    rw [polyA, coeff_finset_sum]
    simp
  | succ k =>
    have hk : k < q := by omega
    have h1 : (1 : Polynomial ℝ).coeff (k + 1) = 0 := by simp [Polynomial.coeff_one]
    have hA : (polyA m q y).coeff (k + 1) =
        (-1 : ℝ) ^ k * elemSymmPoly m (k + 1) y := by
      rw [polyA, coeff_finset_sum, Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      · intro j _ hjk
        have hjval : k + 1 ≠ j.val + 1 := fun heq ↦ hjk (Fin.ext (Nat.succ.inj heq.symm))
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjval, ↓reduceIte, mul_zero]
      · simp
    rw [h1, hA, pow_succ]; ring

private lemma coeff_polyA_pow_succ_of_le (m q : ℕ) (y : Fin m → ℝ) {r : ℕ} (hr : r ≤ q) :
    (polyA m q y ^ (q + 1)).coeff r = 0 := by
  have hfact : polyA m q y =
      Polynomial.X * ∑ j : Fin q,
        Polynomial.C ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) * Polynomial.X ^ j.val := by
    rw [polyA, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
  rw [hfact, mul_pow, Polynomial.coeff_X_pow_mul']
  simp [show ¬ q + 1 ≤ r by omega]

private lemma completeHomogPoly_eq_coeff_polyG (m q : ℕ) (y : Fin m → ℝ) :
    completeHomogPoly m q y = (polyG m q y).coeff q := by
  have hGH1 : ∀ r ≤ q, ((1 - polyA m q y) * polyG m q y).coeff r = (1 : Polynomial ℝ).coeff r := by
    intro r hr
    have hgeom : (1 - polyA m q y) * polyG m q y = 1 - polyA m q y ^ (q + 1) := by
      rw [mul_comm, polyG, geom_sum_mul_neg]
    rw [hgeom, Polynomial.coeff_sub, coeff_polyA_pow_succ_of_le m q y hr, sub_zero]
  have hAH1 : ∀ r ≤ q, ((1 - polyA m q y) * polyH m q y).coeff r = (1 : Polynomial ℝ).coeff r := by
    intro r hr
    rw [mul_comm, coeff_mul_eq_of_right (fun s hs ↦ coeff_one_sub_polyA_eq_polyE y hs) hr,
      mul_comm, coeff_polyE_mul_polyH m q y hr, Polynomial.coeff_one]
  have hcomm : polyH m q y * ((1 - polyA m q y) * polyG m q y) =
      polyG m q y * ((1 - polyA m q y) * polyH m q y) := by ring
  calc
    completeHomogPoly m q y
        = (polyH m q y * 1).coeff q := by rw [mul_one, coeff_polyH_of_le y le_rfl]
    _ = (polyH m q y * ((1 - polyA m q y) * polyG m q y)).coeff q :=
          coeff_mul_eq_of_right (fun r hr ↦ (hGH1 r hr).symm) le_rfl
    _ = (polyG m q y * ((1 - polyA m q y) * polyH m q y)).coeff q := by rw [hcomm]
    _ = (polyG m q y * 1).coeff q := coeff_mul_eq_of_right hAH1 le_rfl
    _ = (polyG m q y).coeff q := by rw [mul_one]

end VietaInversion

/-- Vieta multinomial inversion expressing `completeHomogPoly m q y` in terms of the elementary
symmetric polynomials `elemSymmPoly m (j + 1) y` over `weightedPartFinset q`. -/
theorem completeHomogPoly_eq_sum_elemSymmPoly (m q : ℕ) (y : Fin m → ℝ) :
    completeHomogPoly m q y =
      ∑ n ∈ weightedPartFinset q,
        (-1 : ℝ) ^ ((∑ j : Fin q, n j) + q) * ((∑ j : Fin q, n j).factorial : ℝ) *
          ∏ j : Fin q, elemSymmPoly m (j.val + 1) y ^ n j / ((n j).factorial : ℝ) := by
  rw [completeHomogPoly_eq_coeff_polyG, polyG, coeff_finset_sum]
  have hpow : ∀ k : ℕ, (polyA m q y ^ k).coeff q =
      ∑ n ∈ (Finset.piAntidiag Finset.univ k).filter
          (fun n : Fin q → ℕ ↦ ∑ j : Fin q, (j.val + 1) * n j = q),
        (Nat.multinomial Finset.univ n : ℝ) *
          ∏ j : Fin q, ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) ^ n j := by
    intro k
    rw [polyA, Finset.sum_pow_eq_sum_piAntidiag, coeff_finset_sum]
    have hterm : ∀ n : Fin q → ℕ,
        ((Nat.multinomial Finset.univ n : Polynomial ℝ) *
          ∏ j : Fin q,
            (Polynomial.C ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) *
              Polynomial.X ^ (j.val + 1)) ^ n j).coeff q =
        if ∑ j : Fin q, (j.val + 1) * n j = q then
          (Nat.multinomial Finset.univ n : ℝ) *
            ∏ j : Fin q, ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) ^ n j
        else 0 := by
      intro n
      have hp : (Nat.multinomial Finset.univ n : Polynomial ℝ) *
          (∏ j : Fin q,
            (Polynomial.C ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) *
              Polynomial.X ^ (j.val + 1)) ^ n j) =
          Polynomial.C ((Nat.multinomial Finset.univ n : ℝ) *
            ∏ j : Fin q, ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) ^ n j) *
            Polynomial.X ^ (∑ j : Fin q, (j.val + 1) * n j) := by
        have h1 : (Nat.multinomial Finset.univ n : Polynomial ℝ) =
            Polynomial.C (Nat.multinomial Finset.univ n : ℝ) := by simp
        have h2 : (∏ j : Fin q,
            (Polynomial.C ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) *
              Polynomial.X ^ (j.val + 1)) ^ n j) =
            Polynomial.C (∏ j : Fin q,
              ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) ^ n j) *
              Polynomial.X ^ (∑ j : Fin q, (j.val + 1) * n j) := by
          simp only [mul_pow, ← map_pow, ← pow_mul, Finset.prod_mul_distrib,
            ← map_prod, Finset.prod_pow_eq_pow_sum]
        rw [h1, h2, ← mul_assoc, ← map_mul]
      rw [hp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases heq : ∑ j : Fin q, (j.val + 1) * n j = q
      · simp only [heq, ↓reduceIte, mul_one]
      · have heq' : q ≠ ∑ j : Fin q, (j.val + 1) * n j := Ne.symm heq
        simp only [heq, heq', ↓reduceIte, mul_zero]
    simp_rw [hterm, Finset.sum_filter]
  simp_rw [hpow]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter] at hp
    exact mem_weightedPartFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_piAntidiag] at hp₁ hp₂
    exact Sigma.ext (by rw [← hp₁.2.1.1, ← hp₂.2.1.1, heq]) (heq_of_eq heq)
  · intro n hn
    rw [mem_weightedPartFinset] at hn
    refine ⟨⟨∑ j : Fin q, n j, n⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag]
    dsimp only
    have hsum_le : ∑ j : Fin q, n j ≤ ∑ j : Fin q, (j.val + 1) * n j :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (n j) (Nat.succ_pos j.val)
    exact ⟨by omega, ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩, hn⟩
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_filter] at hp
    have hqn : ∑ j : Fin q, (j.val + 1) * p.2 j = q := hp.2.2
    have hsign_prod : ∏ j : Fin q, ((-1 : ℝ) ^ j.val * elemSymmPoly m (j.val + 1) y) ^ p.2 j =
        (-1 : ℝ) ^ (∑ j : Fin q, j.val * p.2 j) *
          ∏ j : Fin q, elemSymmPoly m (j.val + 1) y ^ p.2 j := by
      simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsign_eq : (-1 : ℝ) ^ (∑ j : Fin q, j.val * p.2 j) =
        (-1 : ℝ) ^ ((∑ j : Fin q, p.2 j) + q) := by
      have hab : (∑ j : Fin q, j.val * p.2 j) + ((∑ j : Fin q, p.2 j) + q) = 2 * q := by
        have hsplit : ∑ j : Fin q, (j.val + 1) * p.2 j =
            (∑ j : Fin q, j.val * p.2 j) + ∑ j : Fin q, p.2 j := by
          simp only [add_mul, one_mul, Finset.sum_add_distrib]
        omega
      refine mul_left_cancel₀
        (pow_ne_zero (∑ j : Fin q, j.val * p.2 j) (by norm_num : (-1 : ℝ) ≠ 0)) ?_
      rw [← pow_add, ← pow_add, hab, ← two_mul, pow_mul, pow_mul,
        show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_pow]
    have hfac_ne : (∏ j : Fin q, ((p.2 j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p.2 j))
    have hmulti : (Nat.multinomial Finset.univ p.2 : ℝ) =
        ((∑ j : Fin q, p.2 j).factorial : ℝ) / ∏ j : Fin q, ((p.2 j).factorial : ℝ) := by
      rw [eq_div_iff hfac_ne]
      exact_mod_cast (mul_comm _ _).trans (Nat.multinomial_spec Finset.univ p.2)
    rw [hsign_prod, hsign_eq, hmulti, Finset.prod_div_distrib]; ring


end Papers.arxiv_2111_05777
