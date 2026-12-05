module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Generalized Boolean Functions, Walsh–Hadamard Transform, and Self-Dual Bent Functions

This module defines the foundational objects for generalized Boolean functions
$f : \mathbb{F}_2^n \to \mathbb{Z}_q$ (with $q$ positive and even), including:

1. **Binary vectors and orthogonal group**: the canonical inner product $\langle x, y \rangle =
   \sum_i x_i y_i \in \mathbb{F}_2$ (`dotProduct`), Hamming weight `hammingNorm`, Hamming distance
   `hammingDist`, and the orthogonal group $\mathcal{O}_n = \mathrm{Matrix.orthogonalGroup}
   \,(\mathrm{Fin}\,n)\,(\mathrm{ZMod}\,2)$.
2. **Roots of unity and sign functions**: $\omega_q = e^{2\pi i / q}$, the complex sign function
   $x \mapsto \omega_q^{f(x)}$, and its arithmetic properties (periodicity modulo $q$, unit norm,
   halving identity $\omega_q^{q/2} = -1$, and injectivity on $\mathbb{Z}_q$).
3. **Lee weight and Lee distance**: $\mathrm{wt}_L(x) = \min(x, q - x)$ on $\mathbb{Z}_q$ and
   $\mathrm{dist}_L(f, g) = \sum_{x \in \mathbb{F}_2^n} \mathrm{wt}_L(f(x) - g(x))$, together with
   its basic metric properties and coincidence with Hamming distance for $q = 2$.
4. **Generalized Walsh–Hadamard transform and bentness**:
   $H_f(y) = \sum_{x \in \mathbb{F}_2^n} \omega_q^{f(x)} (-1)^{\langle x, y \rangle}$, the
   normalized transform $\mathcal{H}_n(F)(y) = 2^{-n/2} \sum_{x \in \mathbb{F}_2^n} F(x)
   (-1)^{\langle x, y \rangle}$, character orthogonality, involutivity $\mathcal{H}_n^2 = I$,
   Parseval and Plancherel identities, generalized bentness (`IsGbent`), regularity and duals
   (`IsRegularGbent`, `IsDualGbent`), self-duality (`IsSelfDualGbent`), and anti-self-duality
   (`IsAntiSelfDualGbent`), as well as the sets `selfDualGbentSet` ($\mathrm{SB}_q^+(n)$) and
   `antiSelfDualGbentSet` ($\mathrm{SB}_q^-(n)$).

## Main declarations

- `Papers.arxiv_2107_13538.dotProduct_self_eq_zero_iff_even`,
  `Papers.arxiv_2107_13538.dotProduct_self_eq_one_iff_odd`: binary self-inner-product parity
  characterizations via `hammingNorm`.
- `Papers.arxiv_2107_13538.GenBoolFun`: generalized Boolean functions $\mathbb{F}_2^n \to
  \mathbb{Z}_q$.
- `Papers.arxiv_2107_13538.omega`, `Papers.arxiv_2107_13538.signFun`: primitive $q$-th root of
  unity $\omega_q$ and complex sign function $x \mapsto \omega_q^{f(x)}$.
- `Papers.arxiv_2107_13538.leeWeight`, `Papers.arxiv_2107_13538.leeDist`: Lee weight on
  $\mathbb{Z}_q$ and Lee distance on $\mathcal{GF}_n^q$.
- `Papers.arxiv_2107_13538.walshChar`, `Papers.arxiv_2107_13538.genWalshHadamard`,
  `Papers.arxiv_2107_13538.normHadamard`: binary Walsh characters $(-1)^{\langle x, y \rangle}$,
  generalized Walsh–Hadamard transform $H_f$, and normalized Walsh–Hadamard operator $\mathcal{H}_n$
  on $(\mathbb{F}_2^n \to \mathbb{C})$.
- `Papers.arxiv_2107_13538.IsGbent`, `Papers.arxiv_2107_13538.IsDualGbent`,
  `Papers.arxiv_2107_13538.IsRegularGbent`, `Papers.arxiv_2107_13538.IsSelfDualGbent`,
  `Papers.arxiv_2107_13538.IsAntiSelfDualGbent`, `Papers.arxiv_2107_13538.selfDualGbentSet`,
  `Papers.arxiv_2107_13538.antiSelfDualGbentSet`: generalized bent, regular, self-dual, and
  anti-self-dual predicates and sets.

## Source correspondence

Section 2 (``) of Aleksandr Kutsenko, *On constructions and properties of
self-dual generalized bent functions* (`arXiv:2107.13538v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix ComplexConjugate

/-! ### Generalized Boolean Functions and Binary Vectors -/

/-- A generalized Boolean function in $n$ variables over $\mathbb{Z}_q$ is any map
$f : \mathbb{F}_2^n \to \mathbb{Z}_q$. -/
abbrev GenBoolFun (n q : ℕ) : Type := (Fin n → ZMod 2) → ZMod q

/-- Every element of $\mathbb{Z}_2$ is $0$ or $1$. -/
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  rcases hval with h0 | h1
  · left; exact (ZMod.val_eq_zero a).mp h0
  · right; exact ZMod.val_injective 2 (by rw [h1, ZMod.val_one])

/-- Every vector in $\mathbb{F}_2^n$ satisfies $x + x = 0$. -/
lemma add_self_zmod2_vec {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  rw [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

/-- The binary Walsh character $(-1)^{\langle x, y \rangle} \in \mathbb{C}$ for
$x, y \in \mathbb{F}_2^n$. -/
def walshChar {n : ℕ} (x y : Fin n → ZMod 2) : ℂ :=
  ((-1 : ℂ) ^ (x ⬝ᵥ y).val)

/-- Definitional unfolding of `walshChar`. -/
lemma walshChar_def {n : ℕ} (x y : Fin n → ZMod 2) :
    walshChar x y = (-1 : ℂ) ^ (x ⬝ᵥ y).val :=
  rfl

/-- Symmetry of the binary Walsh character:
$(-1)^{\langle x, y \rangle} = (-1)^{\langle y, x \rangle}$. -/
lemma walshChar_comm {n : ℕ} (x y : Fin n → ZMod 2) :
    walshChar x y = walshChar y x := by
  simp only [walshChar_def, dotProduct_comm]

/-- Evaluating `walshChar` at $0$ on the left gives $1$. -/
@[simp, grind =]
lemma walshChar_zero_left {n : ℕ} (y : Fin n → ZMod 2) :
    walshChar 0 y = 1 := by
  simp [walshChar_def]

/-- Evaluating `walshChar` at $0$ on the right gives $1$. -/
@[simp, grind =]
lemma walshChar_zero_right {n : ℕ} (x : Fin n → ZMod 2) :
    walshChar x 0 = 1 := by
  simp [walshChar_def]

/-- `(-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val` for `a b : ZMod 2`. -/
lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h11, ZMod.val_zero, ZMod.val_one]
    norm_num

/-- Additivity of `walshChar` in the first argument. -/
lemma walshChar_add_left {n : ℕ} (x₁ x₂ y : Fin n → ZMod 2) :
    walshChar (x₁ + x₂) y = walshChar x₁ y * walshChar x₂ y := by
  rw [walshChar_def, add_dotProduct, neg_one_pow_zmod2_add, walshChar_def, walshChar_def]

/-- Additivity of `walshChar` in the second argument. -/
lemma walshChar_add_right {n : ℕ} (x y₁ y₂ : Fin n → ZMod 2) :
    walshChar x (y₁ + y₂) = walshChar x y₁ * walshChar x y₂ := by
  rw [walshChar_comm, walshChar_add_left, walshChar_comm y₁ x, walshChar_comm y₂ x]

/-- Product factorization of `walshChar` over coordinates. -/
lemma walshChar_eq_prod {n : ℕ} (x y : Fin n → ZMod 2) :
    walshChar x y = ∏ i : Fin n, (-1 : ℂ) ^ (x i * y i).val := by
  rw [walshChar_def, dotProduct]
  have h : ∀ s : Finset (Fin n),
      (-1 : ℂ) ^ (∑ i ∈ s, x i * y i).val = ∏ i ∈ s, (-1 : ℂ) ^ (x i * y i).val := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, neg_one_pow_zmod2_add, Finset.prod_insert ha, ih]
  exact h Finset.univ

/-- `walshChar` is real-valued, hence invariant under complex conjugation. -/
@[simp, grind =]
lemma conj_walshChar {n : ℕ} (x y : Fin n → ZMod 2) :
    starRingEnd ℂ (walshChar x y) = walshChar x y := by
  rw [walshChar_def, map_pow, map_neg, map_one]

/-- The square of `walshChar` is $1$. -/
@[simp, grind =]
lemma walshChar_mul_self {n : ℕ} (x y : Fin n → ZMod 2) :
    walshChar x y * walshChar x y = 1 := by
  rw [← walshChar_add_left, add_self_zmod2_vec, walshChar_zero_left]

/-- The complex norm of `walshChar` is $1$. -/
@[simp, grind =]
lemma norm_walshChar {n : ℕ} (x y : Fin n → ZMod 2) :
    ‖walshChar x y‖ = 1 := by
  rw [walshChar_def, norm_pow, norm_neg, norm_one, one_pow]

/-- Over $\mathbb{F}_2^n$, $\langle b, b \rangle$ equals the parity of the Hamming weight of $b$. -/
lemma dotProduct_self_eq_hammingNorm_cast {n : ℕ} (b : Fin n → ZMod 2) :
    b ⬝ᵥ b = (hammingNorm b : ZMod 2) := by
  rw [dotProduct, hammingNorm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (b i) with h | h <;> rw [h] <;> simp

/-- For $b \in \mathbb{F}_2^n$, $\langle b, b \rangle = 0$ iff $\mathrm{wt}_H(b)$ is even. -/
lemma dotProduct_self_eq_zero_iff_even {n : ℕ} (b : Fin n → ZMod 2) :
    b ⬝ᵥ b = 0 ↔ Even (hammingNorm b) := by
  rw [dotProduct_self_eq_hammingNorm_cast, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- For $b \in \mathbb{F}_2^n$, $\langle b, b \rangle = 1$ iff $\mathrm{wt}_H(b)$ is odd. -/
lemma dotProduct_self_eq_one_iff_odd {n : ℕ} (b : Fin n → ZMod 2) :
    b ⬝ᵥ b = 1 ↔ Odd (hammingNorm b) := by
  rw [← Nat.not_even_iff_odd, ← dotProduct_self_eq_zero_iff_even]
  rcases zmod2_eq_zero_or_one (b ⬝ᵥ b) with h | h <;> simp [h]

/-- Orthogonality of binary Walsh characters:
$\sum_{x \in \mathbb{F}_2^n} (-1)^{\langle x, y \rangle} = 2^n \mathbf{1}_{y = 0}$. -/
theorem sum_walshChar {n : ℕ} (y : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, walshChar x y) = if y = 0 then (2 : ℂ) ^ n else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [walshChar_zero_right, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      ZMod.card, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat, ↓reduceIte]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ i : Fin n, y i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hyi : y i₀ = 1 := (zmod2_eq_zero_or_one (y i₀)).resolve_left hi₀
    let e : Fin n → ZMod 2 := Pi.single i₀ 1
    have he : walshChar e y = -1 := by
      rw [walshChar_def, dotProduct]
      have hdot : ∑ i : Fin n, e i * y i = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [e, hyi]
        · intro j _ hj
          simp [e, Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hdot, ZMod.val_one, pow_one]
    have hshift : (∑ x : Fin n → ZMod 2, walshChar x y) =
        ∑ x : Fin n → ZMod 2, walshChar (x + e) y := by
      exact (Equiv.sum_comp (Equiv.addRight e) (fun x ↦ walshChar x y)).symm
    have hneg : (∑ x : Fin n → ZMod 2, walshChar (x + e) y) =
        -(∑ x : Fin n → ZMod 2, walshChar x y) := by
      simp_rw [walshChar_add_left, he, mul_neg_one, Finset.sum_neg_distrib]
    have h2 : (∑ x : Fin n → ZMod 2, walshChar x y) =
        -(∑ x : Fin n → ZMod 2, walshChar x y) := hshift.trans hneg
    have : (2 : ℂ) * ∑ x : Fin n → ZMod 2, walshChar x y = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

/-- Orthogonality of binary Walsh characters for two frequencies:
$\sum_{x \in \mathbb{F}_2^n} (-1)^{\langle x, y \rangle} (-1)^{\langle x, z \rangle} =
2^n \mathbf{1}_{y = z}$. -/
theorem sum_walshChar_mul {n : ℕ} (y z : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, walshChar x y * walshChar x z) =
      if y = z then (2 : ℂ) ^ n else 0 := by
  simp_rw [← walshChar_add_right]
  rw [sum_walshChar]
  have hiff : y + z = 0 ↔ y = z := by
    constructor
    · intro h
      have h1 : y + z + z = 0 + z := congrArg (· + z) h
      rw [add_assoc, add_self_zmod2_vec, add_zero, zero_add] at h1
      exact h1
    · rintro rfl
      exact add_self_zmod2_vec y
  simp [hiff]

/-! ### Primitive $q$-th Root of Unity and Sign Functions -/

/-- The primitive $q$-th root of unity $\omega_q = e^{2\pi i / q} \in \mathbb{C}$. -/
noncomputable def omega (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- Definitional unfolding of `omega`. -/
lemma omega_def (q : ℕ) :
    omega q = Complex.exp (2 * Real.pi * Complex.I / (q : ℂ)) :=
  rfl

/-- `omega q` raised to a natural power $k$ equals $\exp(2\pi i k / q)$. -/
lemma omega_pow (q k : ℕ) :
    omega q ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) := by
  rw [omega_def, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- `omega q` has complex norm $1$. -/
@[simp, grind =]
lemma norm_omega (q : ℕ) : ‖omega q‖ = 1 := by
  rw [omega_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I / (q : ℂ) = ↑(2 * Real.pi / (q : ℝ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Any natural power of `omega q` has complex norm $1$. -/
lemma norm_omega_pow (q k : ℕ) : ‖omega q ^ k‖ = 1 := by
  rw [norm_pow, norm_omega, one_pow]

/-- `omega q` is nonzero. -/
lemma omega_ne_zero (q : ℕ) : omega q ≠ 0 :=
  Complex.exp_ne_zero _

/-- `(omega q) ^ q = 1` for every positive $q$. -/
@[simp, grind =]
lemma omega_pow_self {q : ℕ} (hq : 0 < q) : omega q ^ q = 1 := by
  rw [omega_pow]
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [mul_div_cancel_right₀ _ hq']
  exact Complex.exp_two_pi_mul_I

/-- `omega q` is a primitive $q$-th root of unity for every positive $q$. -/
lemma isPrimitiveRoot_omega {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (omega q) q := by
  have h := Complex.isPrimitiveRoot_exp q hq.ne'
  simpa [omega_def] using h

/-- For even $q > 0$, $\omega_q^{q/2} = -1$. -/
lemma omega_pow_half {q : ℕ} (hq : 0 < q) (heven : Even q) :
    omega q ^ (q / 2) = -1 := by
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, omega_pow]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((m + m : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hm']
    ring
  rw [harg, Complex.exp_pi_mul_I]

/-- For $q > 0$, $\omega_q^k = \omega_q^{k \bmod q}$. -/
lemma omega_pow_mod {q : ℕ} (hq : 0 < q) (k : ℕ) :
    omega q ^ (k % q) = omega q ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k q]
  rw [pow_add, pow_mul, omega_pow_self hq, one_pow, one_mul]

/-- The map $a \mapsto \omega_q^{a.\mathrm{val}}$ on $\mathbb{Z}_q$ is multiplicative (turns
addition in $\mathbb{Z}_q$ into multiplication in $\mathbb{C}$). -/
lemma omega_pow_zmod_add {q : ℕ} [NeZero q] (a b : ZMod q) :
    omega q ^ (a + b).val = omega q ^ a.val * omega q ^ b.val := by
  have hq : 0 < q := NeZero.pos q
  rw [ZMod.val_add, omega_pow_mod hq, pow_add]

/-- The complex conjugate of $\omega_q^{a.\mathrm{val}}$ is $\omega_q^{(-a).\mathrm{val}}$. -/
lemma conj_omega_pow_zmod {q : ℕ} [NeZero q] (a : ZMod q) :
    starRingEnd ℂ (omega q ^ a.val) = omega q ^ (-a).val := by
  have hmul : omega q ^ a.val * omega q ^ (-a).val = 1 := by
    rw [← omega_pow_zmod_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hmul_conj : omega q ^ a.val * starRingEnd ℂ (omega q ^ a.val) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega_pow]
    norm_num
  exact mul_left_cancel₀ (pow_ne_zero _ (omega_ne_zero q)) (hmul_conj.trans hmul.symm)

/-- For $q > 0$, $a \mapsto \omega_q^{a.\mathrm{val}}$ is injective on $\mathbb{Z}_q$. -/
lemma omega_pow_zmod_inj {q : ℕ} [NeZero q] {a b : ZMod q}
    (h : omega q ^ a.val = omega q ^ b.val) : a = b := by
  have hprim := isPrimitiveRoot_omega (NeZero.pos q)
  have hval : a.val = b.val :=
    hprim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.val_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.val_lt)) h
  exact ZMod.val_injective q hval

/-- Embedding $\mathbb{F}_2$ into $\mathbb{Z}_q$ via $c \mapsto (q/2) \cdot c$: for even $q > 0$,
$\omega_q^{(((q / 2 : \mathbb{N}) : \mathrm{ZMod}\,q) \cdot c.\mathrm{val}).\mathrm{val}} =
(-1)^{c.\mathrm{val}}$. -/
lemma omega_pow_half_mul_zmod2 {q : ℕ} [NeZero q] (heven : Even q) (c : ZMod 2) :
    omega q ^ (((q / 2 : ℕ) : ZMod q) * (c.val : ZMod q)).val = (-1 : ℂ) ^ c.val := by
  have hq : 0 < q := NeZero.pos q
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp
  · rw [ZMod.val_one, Nat.cast_one, mul_one, pow_one]
    have hlt : q / 2 < q := Nat.div_lt_self hq (by omega)
    rw [ZMod.val_natCast_of_lt hlt, omega_pow_half hq heven]

/-- Special case of `omega_pow_half_mul_zmod2` for a binary inner product:
$\omega_q^{((q/2 : \mathbb{Z}_q) \cdot \langle x, y \rangle.\mathrm{val}).\mathrm{val}} =
\mathrm{walshChar}\,x\,y$. -/
lemma omega_pow_half_mul_dotProduct {n q : ℕ} [NeZero q] (heven : Even q)
    (x y : Fin n → ZMod 2) :
    omega q ^ (((q / 2 : ℕ) : ZMod q) * ((x ⬝ᵥ y).val : ZMod q)).val = walshChar x y :=
  omega_pow_half_mul_zmod2 heven (x ⬝ᵥ y)

/-- For even $q > 0$, adding $q / 2$ to $a \in \mathbb{Z}_q$ negates $\omega_q^a$. -/
lemma omega_pow_add_half {q : ℕ} [NeZero q] (heven : Even q) (a : ZMod q) :
    omega q ^ (a + ((q / 2 : ℕ) : ZMod q)).val = -(omega q ^ a.val) := by
  have hq : 0 < q := NeZero.pos q
  rw [omega_pow_zmod_add, ZMod.val_natCast_of_lt (Nat.div_lt_self hq (by omega)),
    omega_pow_half hq heven, mul_neg_one]

/-- The half-modulus element $(q / 2 : \mathbb{Z}_q)$ is nonzero when $q \ge 2$ is even. -/
lemma half_zmod_ne_zero {q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q) :
    ((q / 2 : ℕ) : ZMod q) ≠ 0 := by
  intro h
  have hlt : q / 2 < q := Nat.div_lt_self (NeZero.pos q) (by omega)
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
  rcases heven with ⟨m, rfl⟩
  omega

/-- Twice $(q / 2 : \mathbb{Z}_q)$ equals $0$ when $q$ is even. -/
lemma half_zmod_add_self {q : ℕ} (heven : Even q) :
    ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
  rcases heven with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, ← Nat.cast_add, ZMod.natCast_self]

/-- The complex sign function $F(x) = \omega_q^{f(x)}$ of a generalized Boolean function
$f \in \mathcal{GF}_n^q$. -/
noncomputable def signFun {n q : ℕ} (f : GenBoolFun n q) : (Fin n → ZMod 2) → ℂ :=
  fun x ↦ omega q ^ (f x).val

/-- Definitional unfolding of `signFun`. -/
lemma signFun_def {n q : ℕ} (f : GenBoolFun n q) (x : Fin n → ZMod 2) :
    signFun f x = omega q ^ (f x).val :=
  rfl

/-- Every value of `signFun f` has complex norm $1$. -/
@[simp, grind =]
lemma norm_signFun {n q : ℕ} (f : GenBoolFun n q) (x : Fin n → ZMod 2) :
    ‖signFun f x‖ = 1 :=
  norm_omega_pow q (f x).val

/-- Sign function of a pointwise sum $f + g$ is the pointwise product of sign functions. -/
lemma signFun_add {n q : ℕ} [NeZero q] (f g : GenBoolFun n q) (x : Fin n → ZMod 2) :
    signFun (fun y ↦ f y + g y) x = signFun f x * signFun g x :=
  omega_pow_zmod_add (f x) (g x)

/-- Injectivity of `signFun` for positive $q$: two generalized Boolean functions have equal sign
functions if and only if they are equal. -/
lemma signFun_inj {n q : ℕ} [NeZero q] {f g : GenBoolFun n q}
    (h : signFun f = signFun g) : f = g := by
  funext x
  exact omega_pow_zmod_inj (congrFun h x)

/-- Two generalized Boolean functions have equal sign functions iff they are equal. -/
@[simp, grind =]
lemma signFun_eq_iff {n q : ℕ} [NeZero q] {f g : GenBoolFun n q} :
    signFun f = signFun g ↔ f = g :=
  ⟨signFun_inj, fun h ↦ h ▸ rfl⟩

/-! ### Lee Weight and Lee Distance -/

/-- The Lee weight $\mathrm{wt}_L(x) = \min(x.\mathrm{val},\; q - x.\mathrm{val})$ of an element
$x \in \mathbb{Z}_q$. -/
def leeWeight {q : ℕ} (x : ZMod q) : ℕ :=
  min x.val (q - x.val)

/-- Definitional unfolding of `leeWeight`. -/
lemma leeWeight_def {q : ℕ} (x : ZMod q) :
    leeWeight x = min x.val (q - x.val) :=
  rfl

/-- The Lee weight of $0$ is $0$. -/
@[simp, grind =]
lemma leeWeight_zero {q : ℕ} : leeWeight (0 : ZMod q) = 0 := by
  simp [leeWeight_def]

/-- For $q > 0$, $\mathrm{wt}_L(x) = 0$ if and only if $x = 0$. -/
@[simp, grind =]
lemma leeWeight_eq_zero_iff {q : ℕ} [NeZero q] (x : ZMod q) :
    leeWeight x = 0 ↔ x = 0 := by
  rw [leeWeight_def]
  constructor
  · intro h
    have hlt := x.val_lt
    have hv : x.val = 0 := by omega
    exact (ZMod.val_eq_zero x).mp hv
  · rintro rfl
    simp

/-- Symmetry of Lee weight: $\mathrm{wt}_L(-x) = \mathrm{wt}_L(x)$. -/
lemma leeWeight_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    leeWeight (-x) = leeWeight x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hv : x.val ≠ 0 := mt (ZMod.val_eq_zero x).mp hx
    have hlt : x.val < q := x.val_lt
    have hneg : (-x).val = q - x.val := by
      rw [ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
    rw [leeWeight_def, leeWeight_def, hneg]
    have hsub : q - (q - x.val) = x.val := by omega
    rw [hsub, min_comm]

/-- For every $x \in \mathbb{Z}_q$, $\mathrm{wt}_L(x) \le q / 2$. -/
lemma leeWeight_le_half {q : ℕ} (x : ZMod q) : leeWeight x ≤ q / 2 := by
  rw [leeWeight_def]
  omega

/-- For even $q > 0$, $\mathrm{wt}_L(q / 2) = q / 2$. -/
lemma leeWeight_half {q : ℕ} [NeZero q] (heven : Even q) :
    leeWeight ((q / 2 : ℕ) : ZMod q) = q / 2 := by
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by
    have := NeZero.pos (m + m)
    omega
  rw [leeWeight_def]
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- For even $q > 0$ and any $x \in \mathbb{Z}_q$,
$\mathrm{wt}_L(x + q / 2) = q / 2 - \mathrm{wt}_L(x)$. -/
lemma leeWeight_add_half {q : ℕ} [NeZero q] (heven : Even q) (x : ZMod q) :
    leeWeight (x + ((q / 2 : ℕ) : ZMod q)) = q / 2 - leeWeight x := by
  rcases heven with ⟨m, rfl⟩
  have hm : 0 < m := by
    have := NeZero.pos (m + m)
    omega
  have hdiv : (m + m) / 2 = m := by omega
  have hlt : x.val < m + m := x.val_lt
  rw [hdiv, leeWeight_def, leeWeight_def, ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
  by_cases hx : x.val < m
  · have hmod : (x.val + m) % (m + m) = x.val + m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  · have hmod : (x.val + m) % (m + m) = x.val - m := by
      have h1 : x.val + m = (m + m) + (x.val - m) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

/-- For $q = 2$, the Lee weight on $\mathbb{Z}_2$ equals the indicator of nonzeroness. -/
lemma leeWeight_zmod2 (x : ZMod 2) :
    leeWeight x = if x ≠ 0 then 1 else 0 := by
  fin_cases x <;> decide

/-- The Lee distance
$\mathrm{dist}_L(f, g) = \sum_{x \in \mathbb{F}_2^n} \mathrm{wt}_L(f(x) - g(x))$
between generalized Boolean functions $f, g \in \mathcal{GF}_n^q$. Note that in $\mathbb{Z}_q$,
$f(x) + (q - 1) g(x) = f(x) - g(x)$. -/
def leeDist {n q : ℕ} (f g : GenBoolFun n q) : ℕ :=
  ∑ x : Fin n → ZMod 2, leeWeight (f x - g x)

/-- Definitional unfolding of `leeDist`. -/
lemma leeDist_def {n q : ℕ} (f g : GenBoolFun n q) :
    leeDist f g = ∑ x : Fin n → ZMod 2, leeWeight (f x - g x) :=
  rfl

/-- Agreement with the paper's formula $f(x) + (q - 1) g(x)$ in $\mathbb{Z}_q$. -/
lemma leeDist_eq_sum_q_sub_one {n q : ℕ} [NeZero q] (f g : GenBoolFun n q) :
    leeDist f g = ∑ x : Fin n → ZMod 2, leeWeight (f x + ((q - 1 : ℕ) : ZMod q) * g x) := by
  rw [leeDist_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hq1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have hq : 1 ≤ q := NeZero.one_le
    have h1 : ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hq, ZMod.natCast_self]
    rw [Nat.cast_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [hq1, neg_one_mul, sub_eq_add_neg]

/-- Self Lee distance is $0$. -/
@[simp, grind =]
lemma leeDist_self {n q : ℕ} (f : GenBoolFun n q) :
    leeDist f f = 0 := by
  simp [leeWeight_zero, leeDist_def]

/-- Symmetry of Lee distance. -/
lemma leeDist_comm {n q : ℕ} [NeZero q] (f g : GenBoolFun n q) :
    leeDist f g = leeDist g f := by
  rw [leeDist_def, leeDist_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← neg_sub (g x) (f x), leeWeight_neg]

/-- For $q > 0$, $\mathrm{dist}_L(f, g) = 0$ if and only if $f = g$. -/
@[simp, grind =]
lemma leeDist_eq_zero_iff {n q : ℕ} [NeZero q] (f g : GenBoolFun n q) :
    leeDist f g = 0 ↔ f = g := by
  rw [leeDist_def, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, leeWeight_eq_zero_iff, sub_eq_zero, funext_iff]

/-- For $q = 2$, the Lee distance coincides with the Hamming distance. -/
lemma leeDist_eq_hammingDist_two {n : ℕ} (f g : GenBoolFun n 2) :
    leeDist f g = hammingDist f g := by
  rw [leeDist_def, hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [leeWeight_zmod2]
  simp only [sub_ne_zero]

/-! ### Generalized Walsh–Hadamard Transform and Normalized Operator $\mathcal{H}_n$ -/

/-- The (unnormalized) generalized Walsh–Hadamard transform of $f \in \mathcal{GF}_n^q$:
$H_f(y) = \sum_{x \in \mathbb{F}_2^n} \omega_q^{f(x)} (-1)^{\langle x, y \rangle}$. -/
noncomputable def genWalshHadamard {n q : ℕ} (f : GenBoolFun n q) (y : Fin n → ZMod 2) : ℂ :=
  ∑ x : Fin n → ZMod 2, signFun f x * walshChar x y

/-- Definitional unfolding of `genWalshHadamard`. -/
lemma genWalshHadamard_def {n q : ℕ} (f : GenBoolFun n q) (y : Fin n → ZMod 2) :
    genWalshHadamard f y = ∑ x : Fin n → ZMod 2, signFun f x * walshChar x y :=
  rfl

/-- The normalized Walsh–Hadamard operator $\mathcal{H}_n = 2^{-n/2} H_n$ acting on complex-valued
functions $F : \mathbb{F}_2^n \to \mathbb{C}$:
$(\mathcal{H}_n F)(y) = 2^{-n/2} \sum_{x \in \mathbb{F}_2^n} F(x) (-1)^{\langle x, y \rangle}$. -/
noncomputable def normHadamard {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) (y : Fin n → ZMod 2) : ℂ :=
  (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ∑ x : Fin n → ZMod 2, F x * walshChar x y

/-- Definitional unfolding of `normHadamard`. -/
lemma normHadamard_def {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) (y : Fin n → ZMod 2) :
    normHadamard F y =
      (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ∑ x : Fin n → ZMod 2, F x * walshChar x y :=
  rfl

/-- Relating `normHadamard` of `signFun f` to `genWalshHadamard f`. -/
lemma normHadamard_signFun {n q : ℕ} (f : GenBoolFun n q) (y : Fin n → ZMod 2) :
    normHadamard (signFun f) y =
      (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * genWalshHadamard f y :=
  rfl

/-- `normHadamard` is additive. -/
lemma normHadamard_add {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    normHadamard (F + G) = normHadamard F + normHadamard G := by
  funext y
  simp only [normHadamard_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- `normHadamard` is homogeneous under complex scalar multiplication. -/
lemma normHadamard_smul {n : ℕ} (c : ℂ) (F : (Fin n → ZMod 2) → ℂ) :
    normHadamard (c • F) = c • normHadamard F := by
  funext y
  simp only [normHadamard_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- `normHadamard` as a $\mathbb{C}$-linear map on $(\mathbb{F}_2^n \to \mathbb{C})$. -/
noncomputable def normHadamardLinear (n : ℕ) :
    ((Fin n → ZMod 2) → ℂ) →ₗ[ℂ] ((Fin n → ZMod 2) → ℂ) where
  toFun := normHadamard
  map_add' := normHadamard_add
  map_smul' := normHadamard_smul

/-- Application of `normHadamardLinear`. -/
@[simp, grind =]
lemma normHadamardLinear_apply {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) :
    normHadamardLinear n F = normHadamard F :=
  rfl

private lemma two_rpow_neg_half_mul_self_complex (n : ℕ) :
    (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
      (2 : ℂ) ^ n = 1 := by
  have hreal : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ n = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(n : ℝ) / 2 + -(n : ℝ) / 2 + (n : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  exact_mod_cast hreal

private lemma two_rpow_half_mul_neg_half_complex (n : ℕ) :
    (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) = 1 := by
  have hreal : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  exact_mod_cast hreal

/-- Involutivity of the normalized Walsh–Hadamard operator:
$\mathcal{H}_n (\mathcal{H}_n F) = F$. -/
@[simp, grind =]
theorem normHadamard_involutive {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) :
    normHadamard (normHadamard F) = F := by
  funext z
  simp only [normHadamard_def]
  have hpull :
      (∑ y : Fin n → ZMod 2,
          ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
              ∑ x : Fin n → ZMod 2, F x * walshChar x y) * walshChar y z) =
        (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          ∑ x : Fin n → ZMod 2, F x * ∑ y : Fin n → ZMod 2, walshChar y x * walshChar y z := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [walshChar_comm x y]
    ring
  rw [hpull]
  simp_rw [sum_walshChar_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc
    (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (F z * (2 : ℂ) ^ n)) =
      ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (2 : ℂ) ^ n) * F z := by ring
    _ = F z := by rw [two_rpow_neg_half_mul_self_complex, one_mul]

/-- Hermitian self-adjointness of `normHadamard`:
$\sum_y (\mathcal{H}_n F)(y) \overline{G(y)} = \sum_x F(x) \overline{(\mathcal{H}_n G)(x)}$. -/
theorem normHadamard_selfAdjoint {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    (∑ y : Fin n → ZMod 2, normHadamard F y * conj (G y)) =
      ∑ x : Fin n → ZMod 2, F x * conj (normHadamard G x) := by
  simp only [normHadamard_def, map_mul, Complex.conj_ofReal, map_sum, conj_walshChar]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [walshChar_comm x y]
  ring

/-- Plancherel identity for `normHadamard`:
$\sum_y (\mathcal{H}_n F)(y) \overline{(\mathcal{H}_n G)(y)} = \sum_x F(x) \overline{G(x)}$. -/
theorem normHadamard_plancherel {n : ℕ} (F G : (Fin n → ZMod 2) → ℂ) :
    (∑ y : Fin n → ZMod 2, normHadamard F y * conj (normHadamard G y)) =
      ∑ x : Fin n → ZMod 2, F x * conj (G x) := by
  rw [normHadamard_selfAdjoint, normHadamard_involutive]

/-- Parseval identity for `normHadamard`:
$\sum_y \|(\mathcal{H}_n F)(y)\|^2 = \sum_x \|F(x)\|^2$. -/
theorem normHadamard_parseval {n : ℕ} (F : (Fin n → ZMod 2) → ℂ) :
    (∑ y : Fin n → ZMod 2, ‖normHadamard F y‖ ^ 2) =
      ∑ x : Fin n → ZMod 2, ‖F x‖ ^ 2 := by
  have h := congrArg Complex.re (normHadamard_plancherel F F)
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum,
    Complex.ofReal_re] at h
  exact h

/-! ### Generalized Bent, Regular, Self-Dual, and Anti-Self-Dual Functions -/

/-- A generalized Boolean function $f \in \mathcal{GF}_n^q$ is *generalized bent* (gbent) if
$|H_f(y)| = 2^{n/2}$ for every $y \in \mathbb{F}_2^n$. -/
def IsGbent {n q : ℕ} (f : GenBoolFun n q) : Prop :=
  ∀ y : Fin n → ZMod 2, ‖genWalshHadamard f y‖ = (2 : ℝ) ^ ((n : ℝ) / 2)

/-- Definitional unfolding of `IsGbent`. -/
lemma isGbent_def {n q : ℕ} (f : GenBoolFun n q) :
    IsGbent f = ∀ y : Fin n → ZMod 2, ‖genWalshHadamard f y‖ = (2 : ℝ) ^ ((n : ℝ) / 2) :=
  rfl

/-- Logical characterization of `IsGbent`. -/
@[simp, grind =]
lemma isGbent_iff {n q : ℕ} {f : GenBoolFun n q} :
    IsGbent f ↔ ∀ y : Fin n → ZMod 2, ‖genWalshHadamard f y‖ = (2 : ℝ) ^ ((n : ℝ) / 2) :=
  Iff.rfl

/-- `g` is the dual gbent function of `f` if $H_f(y) = 2^{n/2} \omega_q^{g(y)}$ for all
$y \in \mathbb{F}_2^n$. -/
def IsDualGbent {n q : ℕ} (f g : GenBoolFun n q) : Prop :=
  ∀ y : Fin n → ZMod 2,
    genWalshHadamard f y = (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * signFun g y

/-- Definitional unfolding of `IsDualGbent`. -/
lemma isDualGbent_def {n q : ℕ} (f g : GenBoolFun n q) :
    IsDualGbent f g =
      ∀ y : Fin n → ZMod 2,
        genWalshHadamard f y = (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * signFun g y :=
  rfl

/-- Equivalence between `IsDualGbent f g` and the normalized operator equation
$\mathcal{H}_n (\omega^f) = \omega^g$. -/
lemma isDualGbent_iff_normHadamard {n q : ℕ} {f g : GenBoolFun n q} :
    IsDualGbent f g ↔ normHadamard (signFun f) = signFun g := by
  constructor
  · intro h
    funext y
    rw [normHadamard_signFun, h y, ← mul_assoc,
      mul_comm (((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ), two_rpow_half_mul_neg_half_complex, one_mul]
  · intro h y
    have hy := congrFun h y
    rw [normHadamard_signFun] at hy
    calc
      genWalshHadamard f y =
          (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
            ((((2 : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * genWalshHadamard f y) := by
        rw [← mul_assoc, two_rpow_half_mul_neg_half_complex, one_mul]
      _ = (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * signFun g y := by rw [hy]

/-- Every function possessing a dual gbent function is gbent. -/
lemma IsDualGbent.isGbent {n q : ℕ} {f g : GenBoolFun n q} (h : IsDualGbent f g) :
    IsGbent f := by
  intro y
  rw [h y, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_signFun, mul_one]

/-- Symmetry of duality: if $g$ is the dual of $f$, then $f$ is the dual of $g$. -/
lemma IsDualGbent.symm {n q : ℕ} {f g : GenBoolFun n q} (h : IsDualGbent f g) :
    IsDualGbent g f := by
  rw [isDualGbent_iff_normHadamard] at h ⊢
  rw [← h, normHadamard_involutive]

/-- The dual of a regular gbent function is itself gbent. -/
lemma IsDualGbent.isGbent_dual {n q : ℕ} {f g : GenBoolFun n q} (h : IsDualGbent f g) :
    IsGbent g :=
  h.symm.isGbent

/-- Uniqueness of the dual gbent function for positive $q$. -/
lemma IsDualGbent.unique {n q : ℕ} [NeZero q] {f g₁ g₂ : GenBoolFun n q}
    (h₁ : IsDualGbent f g₁) (h₂ : IsDualGbent f g₂) : g₁ = g₂ := by
  rw [isDualGbent_iff_normHadamard] at h₁ h₂
  exact signFun_inj (h₁.symm.trans h₂)

/-- A generalized Boolean function $f \in \mathcal{GF}_n^q$ is *regular gbent* if there exists a
dual generalized Boolean function $\widetilde{f} \in \mathcal{GF}_n^q$ with
$H_f(y) = 2^{n/2} \omega_q^{\widetilde{f}(y)}$ for all $y \in \mathbb{F}_2^n$. -/
def IsRegularGbent {n q : ℕ} (f : GenBoolFun n q) : Prop :=
  ∃ g : GenBoolFun n q, IsDualGbent f g

/-- Definitional unfolding of `IsRegularGbent`. -/
lemma isRegularGbent_def {n q : ℕ} (f : GenBoolFun n q) :
    IsRegularGbent f = ∃ g : GenBoolFun n q, IsDualGbent f g :=
  rfl

/-- Logical characterization of `IsRegularGbent`. -/
@[simp, grind =]
lemma isRegularGbent_iff {n q : ℕ} {f : GenBoolFun n q} :
    IsRegularGbent f ↔ ∃ g : GenBoolFun n q, IsDualGbent f g :=
  Iff.rfl

/-- A regular gbent function is gbent. -/
lemma IsRegularGbent.isGbent {n q : ℕ} {f : GenBoolFun n q} (h : IsRegularGbent f) :
    IsGbent f :=
  let ⟨_, hg⟩ := h; hg.isGbent

/-- A generalized Boolean function $f \in \mathcal{GF}_n^q$ is *self-dual gbent* if $f$ is its own
dual: $H_f(y) = 2^{n/2} \omega_q^{f(y)}$ for all $y \in \mathbb{F}_2^n$. -/
def IsSelfDualGbent {n q : ℕ} (f : GenBoolFun n q) : Prop :=
  IsDualGbent f f

/-- Definitional unfolding of `IsSelfDualGbent`. -/
lemma isSelfDualGbent_def {n q : ℕ} (f : GenBoolFun n q) :
    IsSelfDualGbent f = IsDualGbent f f :=
  rfl

/-- Characterization of `IsSelfDualGbent` as a $+1$-eigenvector of $\mathcal{H}_n$. -/
lemma isSelfDualGbent_iff_normHadamard {n q : ℕ} {f : GenBoolFun n q} :
    IsSelfDualGbent f ↔ normHadamard (signFun f) = signFun f :=
  isDualGbent_iff_normHadamard

/-- Every self-dual gbent function is regular gbent. -/
lemma IsSelfDualGbent.isRegularGbent {n q : ℕ} {f : GenBoolFun n q} (h : IsSelfDualGbent f) :
    IsRegularGbent f :=
  ⟨f, h⟩

/-- Every self-dual gbent function is gbent. -/
lemma IsSelfDualGbent.isGbent {n q : ℕ} {f : GenBoolFun n q} (h : IsSelfDualGbent f) :
    IsGbent f :=
  h.isRegularGbent.isGbent

/-- A generalized Boolean function $f \in \mathcal{GF}_n^q$ (for even $q$) is *anti-self-dual gbent*
if its dual is $f + q/2$: $H_f(y) = 2^{n/2} \omega_q^{f(y) + q/2}$ for all
$y \in \mathbb{F}_2^n$. -/
def IsAntiSelfDualGbent {n q : ℕ} (f : GenBoolFun n q) : Prop :=
  IsDualGbent f (fun y ↦ f y + ((q / 2 : ℕ) : ZMod q))

/-- Definitional unfolding of `IsAntiSelfDualGbent`. -/
lemma isAntiSelfDualGbent_def {n q : ℕ} (f : GenBoolFun n q) :
    IsAntiSelfDualGbent f = IsDualGbent f (fun y ↦ f y + ((q / 2 : ℕ) : ZMod q)) :=
  rfl

/-- Characterization of `IsAntiSelfDualGbent` (for even $q > 0$) as a $-1$-eigenvector of
$\mathcal{H}_n$: $\mathcal{H}_n(\omega^f) = -\omega^f$. -/
lemma isAntiSelfDualGbent_iff_normHadamard {n q : ℕ} [NeZero q] (heven : Even q)
    {f : GenBoolFun n q} :
    IsAntiSelfDualGbent f ↔ normHadamard (signFun f) = -signFun f := by
  rw [isAntiSelfDualGbent_def, isDualGbent_iff_normHadamard]
  have hneg : signFun (fun y ↦ f y + ((q / 2 : ℕ) : ZMod q)) = -signFun f := by
    funext y
    exact omega_pow_add_half heven (f y)
  rw [hneg]

/-- Every anti-self-dual gbent function is regular gbent. -/
lemma IsAntiSelfDualGbent.isRegularGbent {n q : ℕ} {f : GenBoolFun n q}
    (h : IsAntiSelfDualGbent f) : IsRegularGbent f :=
  ⟨_, h⟩

/-- Every anti-self-dual gbent function is gbent. -/
lemma IsAntiSelfDualGbent.isGbent {n q : ℕ} {f : GenBoolFun n q}
    (h : IsAntiSelfDualGbent f) : IsGbent f :=
  h.isRegularGbent.isGbent

/-- The set $\mathrm{SB}_q^+(n)$ of self-dual gbent functions in $n$ variables over
$\mathbb{Z}_q$. -/
def selfDualGbentSet (n q : ℕ) : Set (GenBoolFun n q) :=
  {f | IsSelfDualGbent f}

/-- Membership characterization for `selfDualGbentSet`. -/
@[simp, grind =]
lemma mem_selfDualGbentSet_iff {n q : ℕ} {f : GenBoolFun n q} :
    f ∈ selfDualGbentSet n q ↔ IsSelfDualGbent f :=
  Iff.rfl

/-- The set $\mathrm{SB}_q^-(n)$ of anti-self-dual gbent functions in $n$ variables over
$\mathbb{Z}_q$. -/
def antiSelfDualGbentSet (n q : ℕ) : Set (GenBoolFun n q) :=
  {f | IsAntiSelfDualGbent f}

/-- Membership characterization for `antiSelfDualGbentSet`. -/
@[simp, grind =]
lemma mem_antiSelfDualGbentSet_iff {n q : ℕ} {f : GenBoolFun n q} :
    f ∈ antiSelfDualGbentSet n q ↔ IsAntiSelfDualGbent f :=
  Iff.rfl

/-- Adding a constant $d \in \mathbb{Z}_q$ preserves self-duality. -/
lemma IsSelfDualGbent.add_const {n q : ℕ} [NeZero q] {f : GenBoolFun n q}
    (hf : IsSelfDualGbent f) (d : ZMod q) :
    IsSelfDualGbent (fun x ↦ f x + d) := by
  rw [isSelfDualGbent_iff_normHadamard] at hf ⊢
  have hsf : signFun (fun x ↦ f x + d) = (omega q ^ d.val) • signFun f := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, signFun_def, omega_pow_zmod_add, mul_comm, signFun_def]
  rw [hsf, normHadamard_smul, hf]

/-- Adding a constant $d \in \mathbb{Z}_q$ preserves anti-self-duality (for even $q > 0$). -/
lemma IsAntiSelfDualGbent.add_const {n q : ℕ} [NeZero q] (heven : Even q) {f : GenBoolFun n q}
    (hf : IsAntiSelfDualGbent f) (d : ZMod q) :
    IsAntiSelfDualGbent (fun x ↦ f x + d) := by
  rw [isAntiSelfDualGbent_iff_normHadamard heven] at hf ⊢
  have hsf : signFun (fun x ↦ f x + d) = (omega q ^ d.val) • signFun f := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, signFun_def, omega_pow_zmod_add, mul_comm, signFun_def]
  rw [hsf, normHadamard_smul, hf, smul_neg]

/-- Lifting a Boolean function $h : \mathbb{F}_2^n \to \mathbb{Z}_2$ into $\mathcal{GF}_n^q$ via
$x \mapsto (q/2) \cdot h(x)$ produces the exact same sign function as $h$ when $q > 0$ is even. -/
lemma signFun_half_mul_bool {n q : ℕ} [NeZero q] (heven : Even q) (h : GenBoolFun n 2) :
    signFun (fun x ↦ ((q / 2 : ℕ) : ZMod q) * ((h x).val : ZMod q)) = signFun h := by
  funext x
  rw [signFun_def, signFun_def, omega_pow_half_mul_zmod2 heven]
  have h2 : omega 2 = -1 := by
    have := omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    simpa using this
  rw [h2]

/-- Embedding a Boolean function $h \in \mathcal{F}_n$ into $\mathcal{GF}_n^q$ via
$x \mapsto (q/2) h(x)$ preserves self-duality when $q > 0$ is even. -/
lemma isSelfDualGbent_half_mul_bool_iff {n q : ℕ} [NeZero q] (heven : Even q)
    (h : GenBoolFun n 2) :
    IsSelfDualGbent (fun x ↦ ((q / 2 : ℕ) : ZMod q) * ((h x).val : ZMod q)) ↔
      IsSelfDualGbent h := by
  rw [isSelfDualGbent_iff_normHadamard, isSelfDualGbent_iff_normHadamard,
    signFun_half_mul_bool heven]

/-- Embedding a Boolean function $h \in \mathcal{F}_n$ into $\mathcal{GF}_n^q$ via
$x \mapsto (q/2) h(x)$ preserves anti-self-duality when $q > 0$ is even. -/
lemma isAntiSelfDualGbent_half_mul_bool_iff {n q : ℕ} [NeZero q] (heven : Even q)
    (h : GenBoolFun n 2) :
    IsAntiSelfDualGbent (fun x ↦ ((q / 2 : ℕ) : ZMod q) * ((h x).val : ZMod q)) ↔
      IsAntiSelfDualGbent h := by
  rw [isAntiSelfDualGbent_iff_normHadamard heven,
    isAntiSelfDualGbent_iff_normHadamard (by decide : Even 2),
    signFun_half_mul_bool heven]

/-- For $q > 0$ even, self-dual and anti-self-dual gbent functions are disjoint. -/
lemma disjoint_selfDualGbentSet_antiSelfDualGbentSet (n : ℕ) {q : ℕ} [NeZero q] (heven : Even q) :
    Disjoint (selfDualGbentSet n q) (antiSelfDualGbentSet n q) := by
  rw [Set.disjoint_left]
  intro f hpos hneg
  rw [mem_selfDualGbentSet_iff, isSelfDualGbent_iff_normHadamard] at hpos
  rw [mem_antiSelfDualGbentSet_iff, isAntiSelfDualGbent_iff_normHadamard heven] at hneg
  have heq : signFun f 0 = -(signFun f 0) := congrFun (hpos.symm.trans hneg) 0
  have hzero : signFun f 0 = 0 := by
    have : (2 : ℂ) * signFun f 0 = 0 := by linear_combination heq
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hnorm := norm_signFun f 0
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

end Papers.arxiv_2107_13538
