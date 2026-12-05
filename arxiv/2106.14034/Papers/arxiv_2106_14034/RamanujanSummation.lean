module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "An alternate circular
   summation formula of theta functions and its applications", arXiv:2106.14034,
   https://arxiv.org/abs/2106.14034. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2106_14034.ThetaFunctions

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Classical Circular Summation Formulas of Jacobi Theta Functions

This module formalizes the classical circular summation identities for $\theta_3(z|\tau)$ reviewed
in Section 1 of Jun-Ming Zhu, *An alternate circular summation formula of theta functions and its
applications* (`arXiv:2106.14034v1`, lines 176--255), under standard Lean axioms:

1. **Chan--Liu circular summation**: the explicit zero-sum lattice theta coefficient
   `circularCoeff`, absolute summability on the upper half-plane, the explicit identity
   `theta3_circular_sum_chan_liu_explicit`, and the existential form `theta3_circular_sum_chan_liu`.
2. **Chan--Liu--Ng identity**: both explicit (`theta3_pow_circular_sum_explicit`) and existential
   (`theta3_pow_circular_sum`) $n$-th power circular summation formulas.
3. **Boon et al. additive decomposition**: the repaired circular sum `theta3_circular_sum_boon` and
   counterexample `not_theta3_circular_sum_boon_literal` to the unscaled shift.
4. **Zeng's two-parameter circular summation**: the repaired identity `theta3_circular_sum_zeng` and
   counterexample `not_theta3_circular_sum_zeng_literal` to the unadjusted second shift.
5. **Ramanujan's circular summation**: the dual $A_{n-1}^*$ coset lattice predicate `IsDualRootVec`,
   theta series `ramanujanCircularF`, repaired circular sum `theta3_ramanujan_circular_sum`,
   leading asymptotic `tendsto_ramanujanCircularF_sub_one_div` for $n \ge 3$, and counterexamples
   `not_theta3_ramanujan_circular_sum_literal` and
   `not_tendsto_ramanujanCircularF_sub_one_div_literal`.

## Main declarations

- `Papers.«arxiv-2106.14034».circularCoeff`,
  `Papers.«arxiv-2106.14034».theta3_circular_sum_chan_liu_explicit`,
  `Papers.«arxiv-2106.14034».theta3_circular_sum_chan_liu`: Chan--Liu circular summation formula.
- `Papers.«arxiv-2106.14034».theta3_pow_circular_sum_explicit`,
  `Papers.«arxiv-2106.14034».theta3_pow_circular_sum`: Chan--Liu--Ng $n$-th power circular sum.
- `Papers.«arxiv-2106.14034».theta3_circular_sum_boon`,
  `Papers.«arxiv-2106.14034».not_theta3_circular_sum_boon_literal`: Boon et al. decomposition.
- `Papers.«arxiv-2106.14034».theta3_circular_sum_zeng`,
  `Papers.«arxiv-2106.14034».not_theta3_circular_sum_zeng_literal`: Zeng's circular summation.
- `Papers.«arxiv-2106.14034».IsDualRootVec`, `Papers.«arxiv-2106.14034».ramanujanCircularF`,
  `Papers.«arxiv-2106.14034».theta3_ramanujan_circular_sum`,
  `Papers.«arxiv-2106.14034».tendsto_ramanujanCircularF_sub_one_div`,
  `Papers.«arxiv-2106.14034».not_theta3_ramanujan_circular_sum_literal`,
  `Papers.«arxiv-2106.14034».not_tendsto_ramanujanCircularF_sub_one_div_literal`: Ramanujan's
  circular summation and asymptotic formula.

## Source correspondence

- `main.tex`, Section 1: lines 179--189 (`\label{ram}`,
  `\eqref{1eq5}`, `\eqref{1eq6}`), lines 199--205 (`\label{t2}`), lines 210--216 (`\label{boon}`),
  lines 220--229 (`\label{zeng}`), and lines 239--255 (`\label{chanliu}`).

## Formalization Notes

In `arXiv:2106.14034v1`, three reviewed introductory statements contain minor typographical slips:

1. **`main.tex` lines 179--189 (`\label{ram}`, `\eqref{1eq5}`, `\eqref{1eq6}`)**: Under the paper's
   standing nome convention $q = e^{2\pi i\tau}$ (`main.tex` line 62), translating from Ramanujan's
   classical nome $e^{\pi i\tau} = q^{1/2}$ halves the exponents of $q$: in `\eqref{1eq5}` the
   weight $q^{k^2}$ should read $q^{k^2/2}$ (`theta3_ramanujan_circular_sum`, contrasted with
   `not_theta3_ramanujan_circular_sum_literal` at $n = 2, \tau = i$), and in `\eqref{1eq6}` for
   $n \ge 3$ the leading term $2n q^{n-1}$ should read $2n q^{(n-1)/2}$
   (`tendsto_ramanujanCircularF_sub_one_div`, contrasted with
   `not_tendsto_ramanujanCircularF_sub_one_div_literal` at $n = 3$).
2. **`main.tex` lines 210--216 (`\label{boon}`)**: On line 213 the argument on the left-hand side
   is printed as $z + k\pi$ instead of $z + k\pi / n$ (`theta3_circular_sum_boon`, contrasted with
   `not_theta3_circular_sum_boon_literal` at $n = 2, \tau = i, z = 0$).
3. **`main.tex` lines 220--229 (`\label{zeng}`)**: On lines 224--225 the second shift is printed as
   $z - y / a + k\pi / (mn)$ instead of $z - y / b + k\pi / (mn)$, which is required for the $a + b$
   parameter shifts to sum to zero (`theta3_circular_sum_zeng`, contrasted with
   `not_theta3_circular_sum_zeng_literal` at $m = 1, n = 3, a = 1, b = 2, y = \pi / 4, \tau = i$).
-/

@[expose] public section

namespace Papers.arxiv_2106_14034

/-! ### 1. Multi-Index Series and Roots-of-Unity Orthogonality Helpers -/

private lemma summable_norm_prod_fin {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {n : ℕ} (f : Fin n → ℤ → R) (hf : ∀ j, Summable fun a ↦ ‖f j a‖) :
    (Summable fun s : Fin n → ℤ ↦ ‖∏ j : Fin n, f j (s j)‖) ∧
      (∏ j : Fin n, ∑' a : ℤ, f j a) = ∑' s : Fin n → ℤ, ∏ j : Fin n, f j (s j) := by
  induction n with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [Fin.prod_univ_zero, tsum_eq_single Fin.elim0]
    · simp
    · intro s hs; exact absurd (Subsingleton.elim s Fin.elim0) hs
  | succ n ih =>
    obtain ⟨hs, hprod⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    have hcons : ∀ p : ℤ × (Fin n → ℤ),
        (∏ j : Fin (n + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]; rfl
    have hsum_norm : Summable fun s : Fin (n + 1) → ℤ ↦ ‖∏ j : Fin (n + 1), f j (s j)‖ := by
      rw [← e.summable_iff]
      exact ((hf 0).mul_norm hs).congr fun p ↦ congrArg norm (hcons p).symm
    refine ⟨hsum_norm, ?_⟩
    rw [Fin.prod_univ_succ, hprod, tsum_mul_tsum_of_summable_norm (hf 0) hs, ← e.tsum_eq]
    exact tsum_congr fun p ↦ (hcons p).symm

private lemma prod_nomePow_fin {n : ℕ} (τ : ℂ) (g : Fin n → ℂ) :
    (∏ j : Fin n, nomePow τ (g j)) = nomePow τ (∑ j : Fin n, g j) := by
  simp_rw [nomePow_def, ← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_range_exp_two_pi_I_div {N : ℕ} (hN : 0 < N) (M : ℤ) :
    (∑ k ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (M : ℂ) / (N : ℂ)) ^ k) =
      if (N : ℤ) ∣ M then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (M : ℂ) / (N : ℂ))
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      rw [Int.cast_mul, Int.cast_natCast,
        show 2 * (Real.pi : ℂ) * Complex.I * ((N : ℂ) * (q : ℂ)) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNc]]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω1]
  · have hωN : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) / (N : ℂ)) =
          (M : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNc]]
      exact Complex.exp_int_mul_two_pi_mul_I M
    have hω_ne : ω - 1 ≠ 0 := by
      rw [sub_ne_zero]; intro hω1
      obtain ⟨d, hd⟩ := Complex.exp_eq_one_iff.mp hω1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hMd : (M : ℂ) = ((N : ℤ) * d : ℤ) := by
        push_cast
        apply mul_left_cancel₀ h2piI
        have hd' := (div_eq_iff hNc).mp hd
        linear_combination hd'
      exact hdvd ⟨d, Int.cast_injective hMd⟩
    have hmul : (∑ k ∈ Finset.range N, ω ^ k) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hωN, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right hω_ne

/-! ### 2. Chan--Liu Circular Summation Formula -/

/-- The lattice theta coefficient
$G_{m, n}(y_1, \dots, y_n \mid \tau) = mn \sum_{r_1 + \dots + r_n = 0}
q^{(r_1^2 + \dots + r_n^2)/2} e^{2i(r_1 y_1 + \dots + r_n y_n)}$
appearing in the Chan--Liu circular summation formula for $\theta_3$. -/
noncomputable def circularCoeff (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) : ℂ :=
  (m * n : ℂ) * ∑' r : {r : Fin n → ℤ // ∑ j, r j = 0},
    nomePow τ ((∑ j, (r.1 j : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ j, (r.1 j : ℂ) * y j)

/-- Defining zero-sum lattice series formula for `circularCoeff`. -/
theorem circularCoeff_def (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) :
    circularCoeff m n y τ =
      (m * n : ℂ) * ∑' r : {r : Fin n → ℤ // ∑ j, r j = 0},
        nomePow τ ((∑ j, (r.1 j : ℂ) ^ 2) / 2) *
          Complex.exp (2 * Complex.I * ∑ j, (r.1 j : ℂ) * y j) := rfl

private lemma prod_theta3_term_eq {n : ℕ} (s : Fin n → ℤ) (w : Fin n → ℂ) (τ : ℂ) :
    (∏ j : Fin n,
        (nomePow τ ((s j : ℂ) ^ 2 / 2) * Complex.exp (2 * (s j : ℂ) * Complex.I * w j))) =
      nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * w j) := by
  rw [Finset.prod_mul_distrib, prod_nomePow_fin, ← Complex.exp_sum, ← Finset.sum_div]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma summable_norm_ambient_theta3 {n : ℕ} (w : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun s : Fin n → ℤ ↦
      ‖nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * w j)‖ :=
  (summable_norm_prod_fin
    (fun j a ↦ nomePow τ ((a : ℂ) ^ 2 / 2) * Complex.exp (2 * (a : ℂ) * Complex.I * w j))
    (fun j ↦ summable_norm_theta3_series hτ (w j))).1.congr
      fun s ↦ congrArg norm (prod_theta3_term_eq s w τ)

/-- Norm summability of the lattice series defining `circularCoeff` when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_circularCoeff_series {n : ℕ} (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun r : {r : Fin n → ℤ // ∑ j, r j = 0} ↦
      ‖nomePow τ ((∑ j, (r.1 j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (r.1 j : ℂ) * y j)‖ :=
  (summable_norm_ambient_theta3 y hτ).comp_injective Subtype.val_injective

/-- Summability of the lattice series defining `circularCoeff` when $\mathrm{Im}\,\tau > 0$. -/
theorem summable_circularCoeff_series {n : ℕ} (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun r : {r : Fin n → ℤ // ∑ j, r j = 0} ↦
      nomePow τ ((∑ j, (r.1 j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (r.1 j : ℂ) * y j) :=
  (summable_norm_circularCoeff_series y hτ).of_norm

/-- Explicit Chan--Liu circular summation formula for $\theta_3$: for $m, n \ge 1$,
$\sum_{j=1}^n y_j = 0$, and $\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{mn-1} \prod_{j=1}^n \theta_3(z + y_j + \frac{k\pi}{mn} \mid \tau) =
G_{m, n}(y \mid \tau) \theta_3(mn z \mid m^2 n \tau)$ with $G_{m, n} = \mathrm{circularCoeff}$. -/
theorem theta3_circular_sum_chan_liu_explicit {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : Fin n → ℂ} (hy : ∑ j, y j = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range (m * n),
        ∏ j : Fin n, theta3 (z + y j + k * Real.pi / (m * n)) τ) =
      circularCoeff m n y τ * theta3 (m * n * z) ((m : ℂ) ^ 2 * n * τ) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  set A : (Fin n → ℤ) → ℂ := fun s ↦
    nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * (z + y j))
  set ω : (Fin n → ℤ) → ℂ := fun s ↦
    Complex.exp (2 * Real.pi * Complex.I * ((∑ j, s j : ℤ) : ℂ) / ((m * n : ℕ) : ℂ))
  have hslice_term : ∀ (k : ℕ) (s : Fin n → ℤ),
      nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * (z + y j + k * Real.pi / (m * n))) =
        A s * ω s ^ k := fun k s ↦ by
    have h_a : A s = nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * (z + y j)) := rfl
    have h_w : ω s =
        Complex.exp (2 * Real.pi * Complex.I * ((∑ j, s j : ℤ) : ℂ) / ((m * n : ℕ) : ℂ)) := rfl
    rw [h_a, h_w, mul_assoc (nomePow τ _), ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod_k : ∀ k : ℕ,
      (∏ j : Fin n, theta3 (z + y j + k * Real.pi / (m * n)) τ) =
        ∑' s : Fin n → ℤ, A s * ω s ^ k := fun k ↦ by
    simp_rw [theta3_def]
    rw [(summable_norm_prod_fin _
      (fun j ↦ summable_norm_theta3_series hτ (z + y j + k * Real.pi / (m * n)))).2]
    exact tsum_congr fun s ↦ (prod_theta3_term_eq s _ τ).trans (hslice_term k s)
  have hsk : ∀ k ∈ Finset.range (m * n), Summable fun s : Fin n → ℤ ↦ A s * ω s ^ k :=
    fun k _ ↦ (summable_norm_ambient_theta3 (fun j ↦ z + y j + k * Real.pi / (m * n)) hτ).of_norm
      |>.congr (hslice_term k)
  simp_rw [hprod_k]
  rw [← Summable.tsum_finsetSum hsk]
  have horth : ∀ s : Fin n → ℤ,
      (∑ k ∈ Finset.range (m * n), A s * ω s ^ k) =
        A s * if ((m * n : ℕ) : ℤ) ∣ ∑ j, s j then ((m * n : ℕ) : ℂ) else 0 := fun s ↦ by
    rw [← Finset.mul_sum, sum_range_exp_two_pi_I_div hmn (∑ j, s j)]
  simp_rw [horth]
  let φ : {r : Fin n → ℤ // ∑ j, r j = 0} × ℤ → (Fin n → ℤ) :=
    fun p j ↦ p.1.1 j + p.2 * (m : ℤ)
  have hφ_sum : ∀ p, ∑ j : Fin n, φ p j = ((m * n : ℕ) : ℤ) * p.2 := fun p ↦ by
    simp only [φ, Finset.sum_add_distrib, p.1.2, zero_add, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hp
    have hs := congrArg (fun s : Fin n → ℤ ↦ ∑ j, s j) hp
    rw [hφ_sum, hφ_sum] at hs
    have hl : p₁.2 = p₂.2 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hmn.ne') hs
    have hr : p₁.1 = p₂.1 := by
      ext j
      have hj := congrFun hp j
      dsimp only [φ] at hj
      rw [hl] at hj
      linarith
    exact Prod.ext hr hl
  have hsupp : Function.support
      (fun s : Fin n → ℤ ↦ A s * if ((m * n : ℕ) : ℤ) ∣ ∑ j, s j then ((m * n : ℕ) : ℂ) else 0) ⊆
      Set.range φ := by
    intro s hs
    rw [Function.mem_support] at hs
    by_cases hdvd : ((m * n : ℕ) : ℤ) ∣ ∑ j, s j
    · obtain ⟨l, hl⟩ := hdvd
      exact ⟨(⟨fun j ↦ s j - l * m, by
        simp only [Finset.sum_sub_distrib, hl, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Nat.cast_mul]; ring⟩, l), funext fun j ↦ sub_add_cancel (s j) (l * m)⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd, mul_zero] at hs
      exact absurd rfl hs
  rw [← hφ_inj.tsum_eq hsupp]
  have hτ' : 0 < (((m : ℂ) ^ 2 * n * τ)).im := by
    have h1 : ((m : ℂ) ^ 2 * (n : ℂ) * τ) = (((m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) * τ := by
      push_cast; ring
    rw [h1, Complex.im_ofReal_mul]
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  set g₁ : {r : Fin n → ℤ // ∑ j, r j = 0} → ℂ := fun r ↦
    (m * n : ℂ) * (nomePow τ ((∑ j, (r.1 j : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ j, (r.1 j : ℂ) * y j))
  set g₂ : ℤ → ℂ := fun l ↦
    nomePow ((m : ℂ) ^ 2 * n * τ) ((l : ℂ) ^ 2 / 2) *
      Complex.exp (2 * (l : ℂ) * Complex.I * (m * n * z))
  have hterm : ∀ p : {r : Fin n → ℤ // ∑ j, r j = 0} × ℤ,
      (A (φ p) * if ((m * n : ℕ) : ℤ) ∣ ∑ j, φ p j then ((m * n : ℕ) : ℂ) else 0) =
        g₁ p.1 * g₂ p.2 := fun ⟨⟨r, hr⟩, l⟩ ↦ by
    have hdvd : ((m * n : ℕ) : ℤ) ∣ ∑ j, φ (⟨r, hr⟩, l) j := ⟨l, hφ_sum (⟨r, hr⟩, l)⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
    dsimp only [A, φ, g₁, g₂]
    have hrC : ∑ j : Fin n, (r j : ℂ) = 0 := by exact_mod_cast hr
    have hsq : (∑ j : Fin n, ((r j + l * (m : ℤ) : ℤ) : ℂ) ^ 2) / 2 =
        (∑ j : Fin n, (r j : ℂ) ^ 2) / 2 + ((m : ℂ) ^ 2 * n) * ((l : ℂ) ^ 2 / 2) := by
      have hsum_sq : (∑ j : Fin n, ((r j + l * (m : ℤ) : ℤ) : ℂ) ^ 2) =
          (∑ j : Fin n, (r j : ℂ) ^ 2) + 2 * (l : ℂ) * (m : ℂ) * (∑ j : Fin n, (r j : ℂ)) +
            (n : ℂ) * ((l : ℂ) ^ 2 * (m : ℂ) ^ 2) := by
        push_cast
        calc ∑ j : Fin n, (r j + l * m : ℂ) ^ 2
            = ∑ j : Fin n, ((r j : ℂ) ^ 2 + 2 * l * m * r j + l ^ 2 * m ^ 2) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hsum_sq, hrC]; ring
    have hlin : (2 * Complex.I * ∑ j : Fin n, ((r j + l * (m : ℤ) : ℤ) : ℂ) * (z + y j)) =
        2 * Complex.I * (∑ j : Fin n, (r j : ℂ) * y j) +
          2 * (l : ℂ) * Complex.I * (m * n * z) := by
      have hexp_sum : (∑ j : Fin n, ((r j + l * (m : ℤ) : ℤ) : ℂ) * (z + y j)) =
          (∑ j : Fin n, (r j : ℂ) * y j) + z * (∑ j : Fin n, (r j : ℂ)) +
            (l : ℂ) * (m : ℂ) * (∑ j : Fin n, y j) + (n : ℂ) * ((l : ℂ) * (m : ℂ) * z) := by
        push_cast
        calc ∑ j : Fin n, (r j + l * m : ℂ) * (z + y j)
            = ∑ j : Fin n, ((r j : ℂ) * y j + z * r j + l * m * y j + l * m * z) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
      rw [hexp_sum, hrC, hy]; ring
    have hnp : nomePow τ (((m : ℂ) ^ 2 * n) * ((l : ℂ) ^ 2 / 2)) =
        nomePow ((m : ℂ) ^ 2 * n * τ) ((l : ℂ) ^ 2 / 2) := by
      rw [← nomePow_mul_left ((m : ℂ) ^ 2 * n) τ]
    rw [hsq, nomePow_add, hnp, hlin, Complex.exp_add, Nat.cast_mul]; ring
  simp_rw [hterm]
  have hg₁ : Summable fun r ↦ ‖g₁ r‖ :=
    ((summable_norm_circularCoeff_series y hτ).mul_left ‖(m * n : ℂ)‖).congr fun r ↦ by
      have hg₁_r : g₁ r = (m * n : ℂ) * (nomePow τ ((∑ j, (r.1 j : ℂ) ^ 2) / 2) *
          Complex.exp (2 * Complex.I * ∑ j, (r.1 j : ℂ) * y j)) := rfl
      rw [hg₁_r, norm_mul (m * n : ℂ)]
  have hg₂ : Summable fun l ↦ ‖g₂ l‖ := summable_norm_theta3_series hτ' (m * n * z)
  rw [← tsum_mul_tsum_of_summable_norm hg₁ hg₂]
  dsimp only [g₁, g₂]
  rw [tsum_mul_left, ← circularCoeff_def, ← theta3_def]

/-- Chan--Liu circular summation formula: for positive integers $m, n$, complex shifts
$y_1, \dots, y_n$ with $\sum_{j=1}^n y_j = 0$, and $\mathrm{Im}\,\tau > 0$, there exists a
quantity $G$ independent of $z$ such that
$\sum_{k=0}^{mn-1} \prod_{j=1}^n \theta_3(z + y_j + \frac{k\pi}{mn} \mid \tau) =
G\,\theta_3(mn z \mid m^2 n \tau)$. -/
theorem theta3_circular_sum_chan_liu {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : Fin n → ℂ} (hy : ∑ j, y j = 0) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ G : ℂ, ∀ z : ℂ,
      (∑ k ∈ Finset.range (m * n),
          ∏ j : Fin n, theta3 (z + y j + k * Real.pi / (m * n)) τ) =
        G * theta3 (m * n * z) ((m : ℂ) ^ 2 * n * τ) :=
  ⟨circularCoeff m n y τ, theta3_circular_sum_chan_liu_explicit hm hn hy hτ⟩

/-! ### 3. Chan--Liu--Ng Identity -/

/-- Explicit Chan--Liu--Ng $n$-th power circular summation formula for $\theta_3$:
for $n \ge 1$ and $\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{n-1} \theta_3(z + \frac{k\pi}{n} \mid \tau)^n =
G_{1, n}(0 \mid \tau)\,\theta_3(nz \mid n\tau)$. -/
theorem theta3_pow_circular_sum_explicit {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range n, theta3 (z + k * Real.pi / n) τ ^ n) =
      circularCoeff 1 n 0 τ * theta3 (n * z) (n * τ) := by
  have h := theta3_circular_sum_chan_liu_explicit one_pos hn
    (y := (0 : Fin n → ℂ)) (by simp) hτ z
  simpa [one_mul, Finset.prod_const, Finset.card_fin] using h

/-- Chan--Liu--Ng circular summation formula: for $n \ge 1$ and $\mathrm{Im}\,\tau > 0$, there
exists a quantity $G$ independent of $z$ such that
$\sum_{k=0}^{n-1} \theta_3(z + \frac{k\pi}{n} \mid \tau)^n = G\,\theta_3(nz \mid n\tau)$. -/
theorem theta3_pow_circular_sum {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ G : ℂ, ∀ z : ℂ,
      (∑ k ∈ Finset.range n, theta3 (z + k * Real.pi / n) τ ^ n) =
        G * theta3 (n * z) (n * τ) :=
  ⟨circularCoeff 1 n 0 τ, theta3_pow_circular_sum_explicit hn hτ⟩

/-! ### 4. Boon et al. Additive Decomposition and Literal Counterexample -/

/-- Repaired Boon et al. additive circular decomposition of $\theta_3$: for $n \ge 1$ and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{n-1} \theta_3(z + \frac{k\pi}{n} \mid \tau) = n\,\theta_3(nz \mid n^2\tau)$. -/
theorem theta3_circular_sum_boon {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range n, theta3 (z + k * Real.pi / n) τ) =
      (n : ℂ) * theta3 (n * z) ((n : ℂ) ^ 2 * τ) := by
  have h := theta3_circular_sum_chan_liu_explicit hn one_pos
    (y := (0 : Fin 1 → ℂ)) (by simp) hτ z
  have hcoeff : circularCoeff n 1 0 τ = (n : ℂ) := by
    rw [circularCoeff_def, tsum_eq_single ⟨0, by simp⟩]
    · simp
    · intro r hr
      refine absurd (Subtype.ext ?_) hr
      ext j
      fin_cases j
      simpa using r.2
  rw [hcoeff] at h
  simpa [mul_one] using h

private lemma theta3_zero_mul_I_eq_real_tsum (c : ℝ) :
    theta3 0 ((c : ℂ) * Complex.I) =
      ((∑' n : ℤ, Real.exp (-Real.pi * c * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [theta3_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [mul_zero, Complex.exp_zero, mul_one, nomePow_def, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination Real.pi * (c : ℂ) * (n : ℂ) ^ 2 * Complex.I_sq

/-- Counterexample to the unscaled shift $\sum_{k=0}^{n-1} \theta_3(z + k\pi \mid \tau) =
n\,\theta_3(nz \mid n^2\tau)$ at $n = 2$, $\tau = i$, and $z = 0$. -/
theorem not_theta3_circular_sum_boon_literal :
    0 < (2 : ℕ) ∧ 0 < Complex.I.im ∧
      (∑ k ∈ Finset.range 2, theta3 (0 + (k : ℂ) * Real.pi) Complex.I) ≠
        (2 : ℂ) * theta3 ((2 : ℕ) * (0 : ℂ)) (((2 : ℕ) : ℂ) ^ 2 * Complex.I) := by
  refine ⟨by decide, by simp, fun heq ↦ ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one,
    one_mul, theta3_add_pi, ← two_mul, mul_zero,
    show (((2 : ℕ) : ℂ) ^ 2 * Complex.I) = ((4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show theta3 0 Complex.I = theta3 0 (((1 : ℝ) : ℂ) * Complex.I) by simp,
    theta3_zero_mul_I_eq_real_tsum 1, theta3_zero_mul_I_eq_real_tsum 4] at heq
  have h_eq_re : (∑' n : ℤ, Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) =
      ∑' n : ℤ, Real.exp (-Real.pi * 4 * (n : ℝ) ^ 2) :=
    Complex.ofReal_injective (mul_left_cancel₀ two_ne_zero heq)
  have hs1 : Summable fun n : ℤ ↦ Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2) := by
    have h := summable_norm_theta3_series (τ := ((1 : ℝ) : ℂ) * Complex.I) (by simp) 0
    refine h.congr fun n ↦ ?_
    rw [mul_zero, Complex.exp_zero, mul_one, norm_nomePow]
    congr 1
    have him : ((n : ℂ) ^ 2 / 2 * (((1 : ℝ) : ℂ) * Complex.I)).im = (n : ℝ) ^ 2 / 2 := by
      rw [show (n : ℂ) ^ 2 / 2 * (((1 : ℝ) : ℂ) * Complex.I) =
          (((n : ℝ) ^ 2 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [him]; ring
  have hs4 : Summable fun n : ℤ ↦ Real.exp (-Real.pi * 4 * (n : ℝ) ^ 2) := by
    refine .of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) hs1
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)])
  have hlt : (∑' n : ℤ, Real.exp (-Real.pi * 4 * (n : ℝ) ^ 2)) <
      ∑' n : ℤ, Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2) :=
    hs4.tsum_lt_tsum (i := 1)
      (fun n ↦ Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)]))
      (Real.exp_lt_exp.mpr (by norm_num; linarith [Real.pi_pos])) hs1
  linarith

/-! ### 5. Zeng's Formula and Literal Counterexample -/

/-- Repaired Zeng circular summation formula: for positive integers $m, n, a, b$ with $a + b = n$,
$\mathrm{Im}\,\tau > 0$, and $y \in \mathbb{C}$, there exists $G$ independent of $z$ such that
$\sum_{k=0}^{mn-1} \theta_3(z + \frac{y}{a} + \frac{k\pi}{mn} \mid \tau)^a
\theta_3(z - \frac{y}{b} + \frac{k\pi}{mn} \mid \tau)^b = G\,\theta_3(mn z \mid m^2 n \tau)$. -/
theorem theta3_circular_sum_zeng {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = n) {τ : ℂ} (hτ : 0 < τ.im) (y : ℂ) :
    ∃ G : ℂ, ∀ z : ℂ,
      (∑ k ∈ Finset.range (m * n),
          theta3 (z + y / a + k * Real.pi / (m * n)) τ ^ a *
            theta3 (z - y / b + k * Real.pi / (m * n)) τ ^ b) =
        G * theta3 (m * n * z) ((m : ℂ) ^ 2 * n * τ) := by
  have haC : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let v_ab : Fin (a + b) → ℂ :=
    Fin.append (fun _ : Fin a ↦ y / (a : ℂ)) (fun _ : Fin b ↦ -(y / (b : ℂ)))
  let u : Fin n → ℂ := fun j ↦ v_ab (finCongr hab.symm j)
  have hu : ∑ j : Fin n, u j = 0 := by
    dsimp only [u]
    rw [(finCongr hab.symm).sum_comp, Fin.sum_univ_add]
    dsimp only [v_ab]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [haC, hbC]
    ring
  obtain ⟨G, hG⟩ := theta3_circular_sum_chan_liu hm hn hu hτ
  refine ⟨G, fun z ↦ ?_⟩
  rw [← hG z]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [u]
  rw [(finCongr hab.symm).prod_comp (fun j : Fin (a + b) ↦
    theta3 (z + v_ab j + k * Real.pi / (m * n)) τ),
    Fin.prod_univ_add]
  dsimp only [v_ab]
  simp [Fin.append_left, Fin.append_right, sub_eq_add_neg]

private lemma theta3_ofReal_I_im_zero_and_re_pos (x : ℝ) :
    (theta3 (x : ℂ) Complex.I).im = 0 ∧ 0 < (theta3 (x : ℂ) Complex.I).re := by
  have hconj : starRingEnd ℂ (theta3 (x : ℂ) Complex.I) = theta3 (x : ℂ) Complex.I := by
    simp_rw [theta3_def]
    rw [Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [map_mul, nomePow_def, nomePow_def, ← Complex.exp_conj, ← Complex.exp_conj,
      Equiv.neg_apply, Int.cast_neg, neg_sq]
    congr 1
    · congr 1
      simp only [map_mul, map_div₀, map_pow, map_ofNat, map_intCast, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    · congr 1
      simp only [map_mul, map_neg, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      ring
  have him : (theta3 (x : ℂ) Complex.I).im = 0 := Complex.conj_eq_iff_im.mp hconj
  have hnorm : ‖theta3 (x : ℂ) Complex.I - 1‖ < 1 := by
    rw [theta3_eq_jacobiTheta₂]
    have hz_im : ((x : ℂ) / Real.pi).im = 0 := by
      rw [← Complex.ofReal_div, Complex.ofReal_im]
    have h1 := TauCeti.norm_jacobiTheta₂_sub_one_le (τ := Complex.I) hz_im
    rw [Complex.I_im, Complex.ofReal_one, mul_one] at h1
    have h2 := norm_jacobiTheta_sub_one_le (τ := Complex.I) (by simp)
    rw [Complex.I_im, mul_one] at h2
    have hexp : Real.exp (-Real.pi) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      calc ((1 / 4 : ℝ)⁻¹) = 3 + 1 := by norm_num
        _ ≤ Real.exp 3 := Real.add_one_le_exp 3
        _ < Real.exp Real.pi := Real.exp_lt_exp.mpr Real.pi_gt_three
    have hbound : 2 / (1 - Real.exp (-Real.pi)) * Real.exp (-Real.pi) < 1 := by
      have hpos : 0 < 1 - Real.exp (-Real.pi) := by linarith
      rw [div_mul_eq_mul_div, div_lt_one hpos]
      linarith
    exact (h1.trans h2).trans_lt hbound
  have hre : 0 < (theta3 (x : ℂ) Complex.I).re := by
    have habs : |(theta3 (x : ℂ) Complex.I).re - 1| ≤ ‖theta3 (x : ℂ) Complex.I - 1‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (theta3 (x : ℂ) Complex.I - 1)
    have hlt : |(theta3 (x : ℂ) Complex.I).re - 1| < 1 := habs.trans_lt hnorm
    rw [abs_lt] at hlt
    linarith
  exact ⟨him, hre⟩

/-- Counterexample to the literal shift $z - y / a + \frac{k\pi}{mn}$ in the second factor of
Zeng's circular sum at $m = 1$, $n = 3$, $a = 1$, $b = 2$, $y = \pi / 4$, and $\tau = i$. -/
theorem not_theta3_circular_sum_zeng_literal :
    0 < (1 : ℕ) ∧ 0 < (3 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ 1 + 2 = 3 ∧
      0 < Complex.I.im ∧
      ¬ ∃ G : ℂ, ∀ z : ℂ,
        (∑ k ∈ Finset.range (1 * 3),
            theta3 (z + (Real.pi / 4) / (1 : ℕ) + k * Real.pi / (1 * 3)) Complex.I ^ 1 *
              theta3 (z - (Real.pi / 4) / (1 : ℕ) + k * Real.pi / (1 * 3)) Complex.I ^ 2) =
          G * theta3 ((1 * 3 : ℕ) * z) (((1 : ℕ) : ℂ) ^ 2 * (3 : ℕ) * Complex.I) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, by simp, ?_⟩
  rintro ⟨G, hG⟩
  set L : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range 3,
      theta3 (z + Real.pi / 4 + k * Real.pi / 3) Complex.I *
        theta3 (z - Real.pi / 4 + k * Real.pi / 3) Complex.I ^ 2
  have hG' : ∀ z : ℂ, L z = G * theta3 (3 * z) (3 * Complex.I) := fun z ↦ by
    simpa [L, one_mul, div_one, pow_one] using hG z
  have hL_shift : L (Real.pi * Complex.I) = Complex.I * nomePow Complex.I (-3 / 2) * L 0 := by
    dsimp only [L]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set w₁ : ℂ := Real.pi / 4 + k * Real.pi / 3
    set w₂ : ℂ := -(Real.pi / 4) + k * Real.pi / 3
    have hw₁ : Real.pi * Complex.I + Real.pi / 4 + k * Real.pi / 3 = w₁ + Real.pi * Complex.I := by
      dsimp only [w₁]; ring
    have hw₂ : Real.pi * Complex.I - Real.pi / 4 + k * Real.pi / 3 = w₂ + Real.pi * Complex.I := by
      dsimp only [w₂]; ring
    have h0₁ : 0 + Real.pi / 4 + k * Real.pi / 3 = w₁ := by dsimp only [w₁]; ring
    have h0₂ : 0 - Real.pi / 4 + k * Real.pi / 3 = w₂ := by dsimp only [w₂]; ring
    rw [hw₁, hw₂, h0₁, h0₂, theta3_add_pi_mul_tau, theta3_add_pi_mul_tau]
    have hpow : nomePow Complex.I (-1 / 2) *
        (nomePow Complex.I (-1 / 2) * nomePow Complex.I (-1 / 2)) =
          nomePow Complex.I (-3 / 2) := by
      rw [← nomePow_add, ← nomePow_add]; congr 1; norm_num
    have hexp : Complex.exp (-2 * Complex.I * w₁) *
        (Complex.exp (-2 * Complex.I * w₂) * Complex.exp (-2 * Complex.I * w₂)) = Complex.I := by
      rw [← Complex.exp_add, ← Complex.exp_add,
        show -2 * Complex.I * w₁ + (-2 * Complex.I * w₂ + -2 * Complex.I * w₂) =
          Real.pi / 2 * Complex.I + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            dsimp only [w₁, w₂]; push_cast; ring,
        Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    calc nomePow Complex.I (-1 / 2) * Complex.exp (-2 * Complex.I * w₁) * theta3 w₁ Complex.I *
          (nomePow Complex.I (-1 / 2) * Complex.exp (-2 * Complex.I * w₂) *
            theta3 w₂ Complex.I) ^ 2
        = (Complex.exp (-2 * Complex.I * w₁) *
            (Complex.exp (-2 * Complex.I * w₂) * Complex.exp (-2 * Complex.I * w₂))) *
          (nomePow Complex.I (-1 / 2) *
            (nomePow Complex.I (-1 / 2) * nomePow Complex.I (-1 / 2))) *
          (theta3 w₁ Complex.I * theta3 w₂ Complex.I ^ 2) := by ring
      _ = Complex.I * nomePow Complex.I (-3 / 2) *
            (theta3 w₁ Complex.I * theta3 w₂ Complex.I ^ 2) := by rw [hexp, hpow]
  have hR_shift : theta3 (3 * (Real.pi * Complex.I)) (3 * Complex.I) =
      nomePow Complex.I (-3 / 2) * theta3 0 (3 * Complex.I) := by
    rw [show 3 * (Real.pi * Complex.I) = 0 + Real.pi * (3 * Complex.I) by ring,
      theta3_add_pi_mul_tau, mul_zero, Complex.exp_zero, mul_one, nomePow_mul_left,
      show (3 : ℂ) * (-1 / 2) = -3 / 2 by norm_num]
  have hL0_zero : L 0 = 0 := by
    have h0 := hG' 0
    rw [mul_zero] at h0
    have h1 := hG' (Real.pi * Complex.I)
    rw [hL_shift, hR_shift, show G * (nomePow Complex.I (-3 / 2) * theta3 0 (3 * Complex.I)) =
      nomePow Complex.I (-3 / 2) * (G * theta3 0 (3 * Complex.I)) by ring, ← h0] at h1
    have h2 : (Complex.I - 1) * (nomePow Complex.I (-3 / 2) * L 0) = 0 := by
      linear_combination h1
    have hI1 : Complex.I - 1 ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hI1)).resolve_left
      (nomePow_ne_zero Complex.I (-3 / 2))
  have hL0_re_pos : 0 < (L 0).re := by
    dsimp only [L]
    rw [Complex.re_sum]
    refine Finset.sum_pos (fun k _ ↦ ?_) (by simp)
    set x₁ : ℝ := Real.pi / 4 + k * Real.pi / 3
    set x₂ : ℝ := -(Real.pi / 4) + k * Real.pi / 3
    have hx₁ : (0 : ℂ) + Real.pi / 4 + k * Real.pi / 3 = (x₁ : ℂ) := by
      dsimp only [x₁]; push_cast; ring
    have hx₂ : (0 : ℂ) - Real.pi / 4 + k * Real.pi / 3 = (x₂ : ℂ) := by
      dsimp only [x₂]; push_cast; ring
    rw [hx₁, hx₂]
    obtain ⟨him₁, hre₁⟩ := theta3_ofReal_I_im_zero_and_re_pos x₁
    obtain ⟨him₂, hre₂⟩ := theta3_ofReal_I_im_zero_and_re_pos x₂
    have heq₁ : theta3 (x₁ : ℂ) Complex.I = ((theta3 (x₁ : ℂ) Complex.I).re : ℂ) :=
      Complex.ext rfl him₁
    have heq₂ : theta3 (x₂ : ℂ) Complex.I = ((theta3 (x₂ : ℂ) Complex.I).re : ℂ) :=
      Complex.ext rfl him₂
    rw [heq₁, heq₂, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  rw [hL0_zero, Complex.zero_re] at hL0_re_pos
  exact lt_irrefl 0 hL0_re_pos

/-! ### 6. Ramanujan's Circular Summation, Asymptotic Formula, and Counterexamples -/

/-- Membership predicate for the scaled $A_{n-1}^*$ dual root lattice in $\mathbb{Z}^n$:
vectors $v = (v_0, \dots, v_{n-1}) \in \mathbb{Z}^n$ whose coordinates sum to $0$ and are pairwise
congruent modulo $n$. -/
def IsDualRootVec (n : ℕ) (v : Fin n → ℤ) : Prop :=
  (∑ j, v j = 0) ∧ ∀ i j, v i ≡ v j [ZMOD (n : ℤ)]

/-- Unfolding equivalence for `IsDualRootVec`. -/
@[simp, grind =]
theorem isDualRootVec_iff (n : ℕ) (v : Fin n → ℤ) :
    IsDualRootVec n v ↔ (∑ j, v j = 0) ∧ ∀ i j, v i ≡ v j [ZMOD (n : ℤ)] := Iff.rfl

/-- Ramanujan's circular summation companion function
$F_n(\tau) = \sum_{v \in L_n} q^{(v_0^2 + \dots + v_{n-1}^2)/(2n)}$, where $L_n$ is the lattice of
integer vectors satisfying `IsDualRootVec n`. -/
noncomputable def ramanujanCircularF (n : ℕ) (τ : ℂ) : ℂ :=
  ∑' v : {v : Fin n → ℤ // IsDualRootVec n v},
    nomePow τ ((∑ j, (v.1 j : ℂ) ^ 2) / (2 * n))

/-- Defining lattice theta series formula for `ramanujanCircularF`. -/
theorem ramanujanCircularF_def (n : ℕ) (τ : ℂ) :
    ramanujanCircularF n τ =
      ∑' v : {v : Fin n → ℤ // IsDualRootVec n v},
        nomePow τ ((∑ j, (v.1 j : ℂ) ^ 2) / (2 * n)) := rfl

private lemma summable_norm_ambient_ramanujan {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun s : Fin n → ℤ ↦ ‖nomePow τ ((∑ j, (s j : ℂ) ^ 2) / (2 * n))‖ := by
  have hτn : 0 < (τ / (n : ℂ)).im := by
    rw [show τ / (n : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) * τ by push_cast; ring, Complex.im_ofReal_mul]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  refine (summable_norm_ambient_theta3 (fun _ : Fin n ↦ 0) hτn).congr fun s ↦ ?_
  simp only [mul_zero, Finset.sum_const_zero, Complex.exp_zero, mul_one, nomePow_def]
  congr 2
  ring

/-- Norm summability of the lattice theta series defining `ramanujanCircularF` for $n \ge 1$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_ramanujanCircularF_series {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun v : {v : Fin n → ℤ // IsDualRootVec n v} ↦
      ‖nomePow τ ((∑ j, (v.1 j : ℂ) ^ 2) / (2 * n))‖ :=
  (summable_norm_ambient_ramanujan hn hτ).comp_injective Subtype.val_injective

/-- Summability of the lattice theta series defining `ramanujanCircularF` for $n \ge 1$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_ramanujanCircularF_series {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun v : {v : Fin n → ℤ // IsDualRootVec n v} ↦
      nomePow τ ((∑ j, (v.1 j : ℂ) ^ 2) / (2 * n)) :=
  (summable_norm_ramanujanCircularF_series hn hτ).of_norm

private def ramanujanEquiv {n : ℕ} (hn : 0 < n) :
    Fin n × (Fin n → ℤ) ≃ ℤ × {v : Fin n → ℤ // IsDualRootVec n v} where
  toFun p :=
    ((p.1.1 : ℤ) + ∑ i, p.2 i,
      ⟨fun j ↦ (n : ℤ) * p.2 j - ∑ i, p.2 i, by
        refine ⟨?_, fun i j ↦ ?_⟩
        · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul, sub_self]
        · rw [Int.modEq_iff_dvd]
          exact ⟨p.2 j - p.2 i, by ring⟩⟩)
  invFun q :=
    let j₀ : Fin n := ⟨0, hn⟩
    let kZ : ℤ := (q.2.1 j₀ + q.1) % (n : ℤ)
    have hk0 : 0 ≤ kZ := Int.emod_nonneg _ (by omega)
    have hkn : kZ < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    (⟨kZ.toNat, by omega⟩, fun j ↦ (q.2.1 j + q.1 - kZ) / (n : ℤ))
  left_inv := fun ⟨k, s⟩ ↦ by
    dsimp only
    set j₀ : Fin n := ⟨0, hn⟩
    have hmod : ((n : ℤ) * s j₀ - (∑ i, s i) + ((k.1 : ℤ) + ∑ i, s i)) % (n : ℤ) = (k.1 : ℤ) := by
      rw [show (n : ℤ) * s j₀ - (∑ i, s i) + ((k.1 : ℤ) + ∑ i, s i) =
          (k.1 : ℤ) + s j₀ * (n : ℤ) by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    ext1
    · ext; dsimp only; rw [hmod, Int.toNat_natCast]
    · ext j; dsimp only
      rw [hmod, show (n : ℤ) * s j - (∑ i, s i) + ((k.1 : ℤ) + ∑ i, s i) - (k.1 : ℤ) =
        (n : ℤ) * s j by ring, Int.mul_ediv_cancel_left _ (by omega)]
  right_inv := fun ⟨m, ⟨v, hv_sum, hv_mod⟩⟩ ↦ by
    dsimp only
    set j₀ : Fin n := ⟨0, hn⟩
    set kZ : ℤ := (v j₀ + m) % (n : ℤ)
    have hk0 : 0 ≤ kZ := Int.emod_nonneg _ (by omega)
    have hk_cast : ((kZ.toNat : ℕ) : ℤ) = kZ := Int.toNat_of_nonneg hk0
    have hdvd : ∀ j : Fin n, (n : ℤ) ∣ (v j + m - kZ) := fun j ↦ by
      obtain ⟨d₁, hd₁⟩ := Int.modEq_iff_dvd.mp (hv_mod j₀ j)
      have hd₂ : v j₀ + m - kZ = (n : ℤ) * ((v j₀ + m) / (n : ℤ)) := by
        have h := Int.mul_ediv_add_emod (v j₀ + m) (n : ℤ)
        dsimp only [kZ]; linarith
      exact ⟨d₁ + (v j₀ + m) / (n : ℤ), by linarith⟩
    have hmul : ∀ j : Fin n, (n : ℤ) * ((v j + m - kZ) / (n : ℤ)) = v j + m - kZ :=
      fun j ↦ Int.mul_ediv_cancel' (hdvd j)
    have hsum_s : (∑ i : Fin n, (v i + m - kZ) / (n : ℤ)) = m - kZ := by
      apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hmul i]
      calc ∑ i : Fin n, (v i + m - kZ)
          = (∑ i : Fin n, v i) + ∑ _ : Fin n, (m - kZ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (n : ℤ) * (m - kZ) := by
            rw [hv_sum, zero_add, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ext1
    · dsimp only; rw [hk_cast, hsum_s]; ring
    · ext j; dsimp only; rw [hmul j, hsum_s]; ring

/-- Repaired Ramanujan circular summation formula for $\theta_3$: for $n \ge 1$ (in particular for
all $n \ge 2$) and $\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{n-1} q^{k^2/2} e^{2kiz} \theta_3(z + k\pi\tau \mid n\tau)^n =
\theta_3(z|\tau)\,F_n(\tau)$ where $q = e^{2\pi i\tau}$ and $F_n = \mathrm{ramanujanCircularF}\,n$.
-/
theorem theta3_ramanujan_circular_sum {n : ℕ} (hn : 0 < n) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range n,
        nomePow τ ((k : ℂ) ^ 2 / 2) * Complex.exp (2 * k * Complex.I * z) *
          theta3 (z + k * Real.pi * τ) (n * τ) ^ n) =
      theta3 z τ * ramanujanCircularF n τ := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnτ : 0 < ((n : ℂ) * τ).im := by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    exact mul_pos (Nat.cast_pos.mpr hn) hτ
  set f₁ : ℤ → ℂ := fun m ↦ nomePow τ ((m : ℂ) ^ 2 / 2) * Complex.exp (2 * (m : ℂ) * Complex.I * z)
  set f₂ : {v : Fin n → ℤ // IsDualRootVec n v} → ℂ :=
    fun v ↦ nomePow τ ((∑ j, (v.1 j : ℂ) ^ 2) / (2 * n))
  set G : Fin n × (Fin n → ℤ) → ℂ := fun p ↦ f₁ (ramanujanEquiv hn p).1 * f₂ (ramanujanEquiv hn p).2
  have hG_eq : ∀ (k : Fin n) (s : Fin n → ℤ),
      nomePow τ ((k.1 : ℂ) ^ 2 / 2) * Complex.exp (2 * (k.1 : ℂ) * Complex.I * z) *
          (∏ j : Fin n,
            (nomePow ((n : ℂ) * τ) ((s j : ℂ) ^ 2 / 2) *
              Complex.exp (2 * (s j : ℂ) * Complex.I * (z + (k.1 : ℂ) * Real.pi * τ)))) =
        G (k, s) := fun k s ↦ by
    have hfactor : ∀ j : Fin n,
        nomePow ((n : ℂ) * τ) ((s j : ℂ) ^ 2 / 2) *
            Complex.exp (2 * (s j : ℂ) * Complex.I * (z + (k.1 : ℂ) * Real.pi * τ)) =
          nomePow τ ((n : ℂ) * (s j : ℂ) ^ 2 / 2 + (k.1 : ℂ) * (s j : ℂ)) *
            Complex.exp (2 * (s j : ℂ) * Complex.I * z) := fun j ↦ by
      rw [nomePow_def, nomePow_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, prod_nomePow_fin, ← Complex.exp_sum]
    have hG_unfold : G (k, s) =
        nomePow τ ((((k.1 : ℤ) + ∑ i, s i : ℤ) : ℂ) ^ 2 / 2) *
          Complex.exp (2 * (((k.1 : ℤ) + ∑ i, s i : ℤ) : ℂ) * Complex.I * z) *
          nomePow τ ((∑ j : Fin n, (((n : ℤ) * s j - ∑ i, s i : ℤ) : ℂ) ^ 2) / (2 * (n : ℂ))) :=
      rfl
    rw [hG_unfold]
    have hq_exp :
        (k.1 : ℂ) ^ 2 / 2 + (∑ j : Fin n, ((n : ℂ) * (s j : ℂ) ^ 2 / 2 + (k.1 : ℂ) * (s j : ℂ))) =
          (((k.1 : ℤ) + ∑ i, s i : ℤ) : ℂ) ^ 2 / 2 +
            (∑ j : Fin n, (((n : ℤ) * s j - ∑ i, s i : ℤ) : ℂ) ^ 2) / (2 * (n : ℂ)) := by
      push_cast
      have hsum_v : (∑ j : Fin n, ((n : ℂ) * s j - ∑ i : Fin n, (s i : ℂ)) ^ 2) =
          (n : ℂ) ^ 2 * (∑ j : Fin n, (s j : ℂ) ^ 2) - (n : ℂ) * (∑ i : Fin n, (s i : ℂ)) ^ 2 := by
        set S : ℂ := ∑ i : Fin n, (s i : ℂ)
        calc ∑ j : Fin n, ((n : ℂ) * s j - S) ^ 2
            = ∑ j : Fin n, ((n : ℂ) ^ 2 * (s j : ℂ) ^ 2 - 2 * (n : ℂ) * S * (s j : ℂ) + S ^ 2) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (n : ℂ) ^ 2 * (∑ j : Fin n, (s j : ℂ) ^ 2) -
                2 * (n : ℂ) * S * (∑ j : Fin n, (s j : ℂ)) + (n : ℂ) * S ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = _ := by dsimp only [S]; ring
      have hsum_lhs : (∑ j : Fin n, ((n : ℂ) * (s j : ℂ) ^ 2 / 2 + (k.1 : ℂ) * (s j : ℂ))) =
          (n : ℂ) / 2 * (∑ j : Fin n, (s j : ℂ) ^ 2) + (k.1 : ℂ) * (∑ i : Fin n, (s i : ℂ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_lhs, hsum_v]
      field_simp [hnC]
      ring
    have hz_exp :
        2 * (k.1 : ℂ) * Complex.I * z + (∑ j : Fin n, 2 * (s j : ℂ) * Complex.I * z) =
          2 * (((k.1 : ℤ) + ∑ i, s i : ℤ) : ℂ) * Complex.I * z := by
      push_cast
      rw [show (∑ j : Fin n, 2 * (s j : ℂ) * Complex.I * z) =
          2 * Complex.I * z * (∑ j : Fin n, (s j : ℂ)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      ring
    calc nomePow τ ((k.1 : ℂ) ^ 2 / 2) * Complex.exp (2 * (k.1 : ℂ) * Complex.I * z) *
          (nomePow τ (∑ j : Fin n, ((n : ℂ) * (s j : ℂ) ^ 2 / 2 + (k.1 : ℂ) * (s j : ℂ))) *
            Complex.exp (∑ j : Fin n, 2 * (s j : ℂ) * Complex.I * z))
        = (nomePow τ ((k.1 : ℂ) ^ 2 / 2) *
            nomePow τ (∑ j : Fin n, ((n : ℂ) * (s j : ℂ) ^ 2 / 2 + (k.1 : ℂ) * (s j : ℂ)))) *
          (Complex.exp (2 * (k.1 : ℂ) * Complex.I * z) *
            Complex.exp (∑ j : Fin n, 2 * (s j : ℂ) * Complex.I * z)) := by ring
      _ = nomePow τ ((((k.1 : ℤ) + ∑ i, s i : ℤ) : ℂ) ^ 2 / 2 +
            (∑ j : Fin n, (((n : ℤ) * s j - ∑ i, s i : ℤ) : ℂ) ^ 2) / (2 * (n : ℂ))) *
          Complex.exp (2 * (((k.1 : ℤ) + ∑ i, s i : ℤ) : ℂ) * Complex.I * z) := by
          rw [← nomePow_add, ← Complex.exp_add, hq_exp, hz_exp]
      _ = _ := by rw [nomePow_add]; ring
  have hG_sum : Summable G := by
    have hprod_sum : Summable fun q : ℤ × {v : Fin n → ℤ // IsDualRootVec n v} ↦
        f₁ q.1 * f₂ q.2 :=
      summable_mul_of_summable_norm (summable_norm_theta3_series hτ z)
        (summable_norm_ramanujanCircularF_series hn hτ)
    exact (ramanujanEquiv hn).summable_iff.mpr hprod_sum
  rw [← Fin.sum_univ_eq_sum_range]
  have hslice : ∀ k : Fin n,
      nomePow τ ((k.1 : ℂ) ^ 2 / 2) * Complex.exp (2 * (k.1 : ℂ) * Complex.I * z) *
          theta3 (z + (k.1 : ℂ) * Real.pi * τ) (n * τ) ^ n =
        ∑' s : Fin n → ℤ, G (k, s) := fun k ↦ by
    have hpow : theta3 (z + (k.1 : ℂ) * Real.pi * τ) (n * τ) ^ n =
        ∏ _ : Fin n, theta3 (z + (k.1 : ℂ) * Real.pi * τ) (n * τ) := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hpow, theta3_def,
      (summable_norm_prod_fin _
        (fun _ ↦ summable_norm_theta3_series hnτ (z + (k.1 : ℂ) * Real.pi * τ))).2,
      ← tsum_mul_left]
    exact tsum_congr fun s ↦ hG_eq k s
  simp_rw [hslice]
  rw [← tsum_fintype (L := .unconditional _), ← hG_sum.tsum_prod,
    show (∑' p : Fin n × (Fin n → ℤ), G p) =
      ∑' q : ℤ × {v : Fin n → ℤ // IsDualRootVec n v}, f₁ q.1 * f₂ q.2 from
      (ramanujanEquiv hn).tsum_eq (fun q ↦ f₁ q.1 * f₂ q.2),
    ← tsum_mul_tsum_of_summable_norm (summable_norm_theta3_series hτ z)
      (summable_norm_ramanujanCircularF_series hn hτ),
    ← theta3_def, ← ramanujanCircularF_def]

/-! ### 7. Minimal Vectors of the Dual Root Lattice and Leading Asymptotic -/

private def signMinVec (n : ℕ) (ε : ℤ) (i : Fin n) :
    {v : Fin n → ℤ // IsDualRootVec n v} :=
  ⟨fun j ↦ if j = i then ε * (1 - (n : ℤ)) else ε, by
    refine ⟨?_, fun j₁ j₂ ↦ ?_⟩
    · have h : (fun j : Fin n ↦ if j = i then ε * (1 - (n : ℤ)) else ε) =
          fun j : Fin n ↦ ε + if j = i then -ε * (n : ℤ) else 0 := by
        ext j; split_ifs <;> ring
      rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_univ i) hm]; ring
    · rw [Int.modEq_iff_dvd]; dsimp only
      split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-ε, by ring⟩; exact ⟨ε, by ring⟩;
        exact ⟨0, by ring⟩]⟩

private abbrev posMinVec (n : ℕ) (i : Fin n) : {v : Fin n → ℤ // IsDualRootVec n v} :=
  signMinVec n 1 i

private abbrev negMinVec (n : ℕ) (i : Fin n) : {v : Fin n → ℤ // IsDualRootVec n v} :=
  signMinVec n (-1) i

private lemma sum_sq_signMinVec (n : ℕ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin n) :
    (∑ j : Fin n, ((signMinVec n ε i).1 j) ^ 2) = (n : ℤ) * ((n : ℤ) - 1) := by
  dsimp only [signMinVec]
  have h : (fun j : Fin n ↦ (if j = i then ε * (1 - (n : ℤ)) else ε) ^ 2) =
      fun j : Fin n ↦ 1 + if j = i then (n : ℤ) ^ 2 - 2 * n else 0 := by
    ext j; rcases hε with rfl | rfl <;> (split_ifs <;> ring)
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_univ i) hm]; ring

private lemma sum_sq_eq_one_imp {n : ℕ} {x : Fin n → ℤ} {s : ℤ}
    (hsq : ∑ j, (x j) ^ 2 = 1) (hsum : ∑ j, x j = s) :
    ∃ i : Fin n, ∀ j : Fin n, x j = if j = i then s else 0 := by
  have hex : ∃ i : Fin n, x i ≠ 0 := by by_contra! hall; simp [hall] at hsq
  obtain ⟨i, hi⟩ := hex
  have hi_sq : 1 ≤ (x i) ^ 2 := by rcases lt_or_gt_of_ne hi with h | h <;> nlinarith
  have hzero : ∀ j : Fin n, j ≠ i → x j = 0 := fun j hji ↦ by
    have hpair : (x i) ^ 2 + (x j) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 := by
      rw [← Finset.sum_pair (f := fun k : Fin n ↦ (x k) ^ 2) hji.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [hsq] at hpair
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x j)])
  have hxi : x i = s := by rw [← hsum, Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj) (by simp)]
  exact ⟨i, fun j ↦ by split_ifs with hji <;> [exact hji ▸ hxi; exact hzero j hji]⟩

private lemma dualRootVec_norm_gap {n : ℕ} (hn : 3 ≤ n)
    (v : {v : Fin n → ℤ // IsDualRootVec n v}) (hv0 : v.1 ≠ 0)
    (hpos : ∀ i : Fin n, v ≠ posMinVec n i) (hneg : ∀ i : Fin n, v ≠ negMinVec n i) :
    (n : ℤ) ^ 2 ≤ ∑ j : Fin n, (v.1 j) ^ 2 := by
  set j₀ : Fin n := ⟨0, by omega⟩
  set r : ℤ := v.1 j₀ % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrn : r < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hdvd : ∀ j : Fin n, (n : ℤ) ∣ (v.1 j - r) := fun j ↦ by
    obtain ⟨d₁, hd₁⟩ := Int.modEq_iff_dvd.mp (v.2.2 j₀ j)
    have h := Int.mul_ediv_add_emod (v.1 j₀) (n : ℤ)
    exact ⟨d₁ + v.1 j₀ / (n : ℤ), by dsimp only [r]; linarith⟩
  let b : Fin n → ℤ := fun j ↦ (v.1 j - r) / (n : ℤ)
  have hv_eq : ∀ j : Fin n, v.1 j = r + (n : ℤ) * b j := fun j ↦ by
    have h := Int.mul_ediv_cancel' (hdvd j); dsimp only [b]; linarith
  have hb_sum : ∑ j : Fin n, b j = -r := by
    apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
    have h0 := v.2.1
    rw [Finset.sum_congr rfl fun j _ ↦ hv_eq j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h0
    linarith
  have hv_sq : (∑ j : Fin n, (v.1 j) ^ 2) =
      (n : ℤ) * ((n : ℤ) * (∑ j : Fin n, (b j) ^ 2) - r ^ 2) := by
    calc ∑ j : Fin n, (v.1 j) ^ 2
        = ∑ j : Fin n, (r ^ 2 + 2 * r * (n : ℤ) * b j + (n : ℤ) ^ 2 * (b j) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hv_eq j]; ring
      _ = (n : ℤ) * r ^ 2 + 2 * r * (n : ℤ) * (∑ j : Fin n, b j) +
            (n : ℤ) ^ 2 * (∑ j : Fin n, (b j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [hb_sum]; ring
  have hb_sq_ge_r : r ≤ ∑ j : Fin n, (b j) ^ 2 := by
    have hsum : 0 ≤ ∑ j : Fin n, ((b j) ^ 2 + b j) :=
      Finset.sum_nonneg fun j _ ↦ by rcases le_or_gt (b j) (-1) with hx | hx <;> nlinarith
    rw [Finset.sum_add_distrib, hb_sum] at hsum; linarith
  by_cases hr_zero : r = 0
  · have hex : ∃ i : Fin n, b i ≠ 0 := by
      by_contra! hall; apply hv0; ext j; rw [hv_eq j, hr_zero, hall j]; simp
    obtain ⟨i, hi⟩ := hex
    have hi_sq : 1 ≤ ∑ j : Fin n, (b j) ^ 2 :=
      (show 1 ≤ (b i) ^ 2 by rcases lt_or_gt_of_ne hi with h | h <;> nlinarith).trans
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    rw [hv_sq, hr_zero]; nlinarith
  · by_cases hr_one : r = 1
    · by_cases hbsq2 : 2 ≤ ∑ j : Fin n, (b j) ^ 2
      · rw [hv_sq, hr_one]; nlinarith
      · obtain ⟨i, hi⟩ := sum_sq_eq_one_imp (by omega : ∑ j, (b j) ^ 2 = 1) (by rw [hb_sum, hr_one])
        refine absurd (Subtype.ext ?_) (hpos i)
        ext j; rw [hv_eq j, hr_one, hi j]; dsimp only [posMinVec, signMinVec]; split_ifs <;> ring
    · by_cases hr_last : r = (n : ℤ) - 1
      · let c : Fin n → ℤ := fun j ↦ b j + 1
        have hc_sum : ∑ j : Fin n, c j = 1 := by
          dsimp only [c]
          rw [Finset.sum_add_distrib, hb_sum, hr_last, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one]; ring
        have hc_sq_pos : 1 ≤ ∑ j : Fin n, (c j) ^ 2 := by
          by_contra! hlt
          have h0 := le_antisymm (by omega) (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
            sq_nonneg (c j))
          have hall : ∀ j : Fin n, c j = 0 := fun j ↦ sq_eq_zero_iff.mp <| le_antisymm
            (h0 ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _)
          simp [hall] at hc_sum
        have hv_sq_c : (∑ j : Fin n, (v.1 j) ^ 2) =
            (n : ℤ) * ((n : ℤ) * (∑ j : Fin n, (c j) ^ 2) - 1) := by
          have hb_c : (∑ j : Fin n, (b j) ^ 2) = (∑ j : Fin n, (c j) ^ 2) + (n : ℤ) - 2 := by
            rw [Finset.sum_congr rfl fun j _ ↦ show (b j) ^ 2 = (c j) ^ 2 - 2 * c j + 1 by
              dsimp only [c]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, hc_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
            ring
          rw [hv_sq, hb_c, hr_last]; ring
        by_cases hcsq2 : 2 ≤ ∑ j : Fin n, (c j) ^ 2
        · rw [hv_sq_c]; nlinarith
        · obtain ⟨i, hi⟩ := sum_sq_eq_one_imp (by omega : ∑ j, (c j) ^ 2 = 1) hc_sum
          refine absurd (Subtype.ext ?_) (hneg i)
          ext j; rw [hv_eq j, hr_last, show b j = c j - 1 by dsimp only [c]; ring, hi j]
          dsimp only [negMinVec, signMinVec]; split_ifs <;> ring
      · have hr_prod : (n : ℤ) ≤ r * ((n : ℤ) - r) := by
          have h1 : 1 ≤ (r - 1) * ((n : ℤ) - r - 1) := by
            have : 2 ≤ r := by omega
            have : r ≤ (n : ℤ) - 2 := by omega
            nlinarith
          nlinarith
        rw [hv_sq]
        have hstep : (n : ℤ) ≤ (n : ℤ) * (∑ j : Fin n, (b j) ^ 2) - r ^ 2 := by nlinarith
        nlinarith

private theorem exists_dualRootVec_leading_finset {n : ℕ} (hn : 3 ≤ n) :
    ∃ F₀ : Finset {v : Fin n → ℤ // IsDualRootVec n v},
      (∀ τ : ℂ,
        (∑ v ∈ F₀, nomePow τ ((∑ j : Fin n, (v.1 j : ℂ) ^ 2) / (2 * (n : ℂ)))) =
          1 + 2 * (n : ℂ) * nomePow τ (((n : ℂ) - 1) / 2)) ∧
      (∀ v : {v : Fin n → ℤ // IsDualRootVec n v}, v ∉ F₀ →
        (n : ℤ) ^ 2 ≤ ∑ j : Fin n, (v.1 j) ^ 2) := by
  classical
  have hn0 : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  set V := {v : Fin n → ℤ // IsDualRootVec n v}
  let v₀ : V := ⟨0, by simp [Int.ModEq.refl]⟩
  have hsign_inj : ∀ (ε : ℤ), ε = 1 ∨ ε = -1 →
      Function.Injective (signMinVec n ε) := fun ε hε i₁ i₂ h ↦ by
    have hi := congrFun (congrArg Subtype.val h) i₁
    dsimp only [signMinVec] at hi
    rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hi
    rcases hε with rfl | rfl <;> (split_ifs at hi with heq <;> [exact heq; omega])
  have hdisj : Disjoint (Finset.univ.image (posMinVec n)) (Finset.univ.image (negMinVec n)) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨i₂, -, h_eq⟩ := Finset.mem_image.mp hv₂
    have hj := congrFun (congrArg Subtype.val h_eq) ⟨0, hn0⟩
    have hm₁ : (posMinVec n i₁).1 ⟨0, hn0⟩ ≡ 1 [ZMOD (n : ℤ)] := by
      dsimp only [posMinVec, signMinVec]; rw [Int.modEq_iff_dvd]
      split_ifs <;> [exact ⟨1, by ring⟩; exact ⟨0, by ring⟩]
    have hm₂ : (negMinVec n i₂).1 ⟨0, hn0⟩ ≡ -1 [ZMOD (n : ℤ)] := by
      dsimp only [negMinVec, signMinVec]; rw [Int.modEq_iff_dvd]
      split_ifs <;> [exact ⟨-1, by ring⟩; exact ⟨0, by ring⟩]
    rw [← hj] at hm₁
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp (hm₁.symm.trans hm₂)
    rcases le_or_gt d (-1) with hd_le | hd_gt
    · nlinarith
    · rcases le_or_gt d 0 with hd0 | hd_pos
      · have hd_zero : d = 0 := by omega
        subst hd_zero; omega
      · nlinarith
  set S_min : Finset V := Finset.univ.image (posMinVec n) ∪ Finset.univ.image (negMinVec n)
  have hcard_min : S_min.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (hsign_inj 1 (Or.inl rfl)),
      Finset.card_image_of_injective _ (hsign_inj (-1) (Or.inr rfl)), Finset.card_fin, two_mul]
  have hv₀_notMem : v₀ ∉ S_min := by
    intro hmem
    have hsq : ∑ j : Fin n, (v₀.1 j) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) := by
      rcases Finset.mem_union.mp hmem with h₁ | h₂
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h₁
        rw [← hi]; exact sum_sq_signMinVec n (Or.inl rfl) i
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h₂
        rw [← hi]; exact sum_sq_signMinVec n (Or.inr rfl) i
    have h0 : ∑ j : Fin n, (v₀.1 j) ^ 2 = 0 := by simp [v₀]
    rw [h0] at hsq; nlinarith
  refine ⟨insert v₀ S_min, fun τ ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Finset.sum_insert hv₀_notMem, show nomePow τ ((∑ j, (v₀.1 j : ℂ) ^ 2) / (2 * n)) = 1 by
      simp [v₀]]
    have hmin_val : ∀ w ∈ S_min,
        nomePow τ ((∑ j : Fin n, (w.1 j : ℂ) ^ 2) / (2 * (n : ℂ))) =
          nomePow τ (((n : ℂ) - 1) / 2) := fun w hw ↦ by
      have hsq : ∑ j : Fin n, (w.1 j) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) := by
        rcases Finset.mem_union.mp hw with h₁ | h₂
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h₁; exact sum_sq_signMinVec n (Or.inl rfl) i
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h₂; exact sum_sq_signMinVec n (Or.inr rfl) i
      have hsqC : (∑ j : Fin n, (w.1 j : ℂ) ^ 2) = (n : ℂ) * ((n : ℂ) - 1) := by exact_mod_cast hsq
      rw [hsqC]; congr 1; field_simp [hnC]
    rw [Finset.sum_congr rfl hmin_val, Finset.sum_const, hcard_min, nsmul_eq_mul]; push_cast; ring
  · have hv_not_v₀ : v.1 ≠ 0 := fun h0 ↦ hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext h0)))
    have hv_not_pos : ∀ i : Fin n, v ≠ posMinVec n i := fun i hi ↦
      hv (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
    have hv_not_neg : ∀ i : Fin n, v ≠ negMinVec n i := fun i hi ↦
      hv (Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
    exact dualRootVec_norm_gap hn v hv_not_v₀ hv_not_pos hv_not_neg

/-- Repaired leading asymptotic for Ramanujan's circular summation companion function $F_n(\tau)$:
for $n \ge 3$, $(F_n(\tau) - 1) / q^{(n-1)/2} \to 2n$ as $\mathrm{Im}\,\tau \to +\infty$, where
$q^{(n-1)/2} = e^{\pi i(n-1)\tau}$. -/
theorem tendsto_ramanujanCircularF_sub_one_div {n : ℕ} (hn : 3 ≤ n) :
    Filter.Tendsto
      (fun τ : ℂ ↦ (ramanujanCircularF n τ - 1) / nomePow τ (((n : ℂ) - 1) / 2))
      (Filter.comap Complex.im Filter.atTop) (nhds (2 * (n : ℂ))) := by
  classical
  let V := {v : Fin n → ℤ // IsDualRootVec n v}
  obtain ⟨F₀, hF₀_sum, hF₀_gap⟩ := exists_dualRootVec_leading_finset hn
  have hn0 : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  set dom : {w : V // w ∉ F₀} → ℝ :=
    fun w ↦ Real.exp (-Real.pi * ∑ j : Fin n, (w.1.1 j : ℝ) ^ 2)
  have hdom_sum : Summable dom := by
    have hamb := summable_norm_ambient_ramanujan hn0 (τ := (n : ℂ) * Complex.I)
      (by rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]; simp [hn0])
    refine (hamb.comp_injective (Subtype.val_injective.comp Subtype.val_injective)).congr fun w ↦ ?_
    dsimp only [Function.comp_def, dom]; rw [norm_nomePow]; congr 1
    have hreal : ((∑ j : Fin n, (w.1.1 j : ℂ) ^ 2) / (2 * (n : ℂ)) * ((n : ℂ) * Complex.I)) =
        (((∑ j : Fin n, (w.1.1 j : ℝ) ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hnC]
    rw [hreal, Complex.im_ofReal_mul, Complex.I_im, mul_one]; ring
  set C : ℝ := ∑' w : {w : V // w ∉ F₀}, dom w
  suffices hrem : Filter.Tendsto
      (fun τ : ℂ ↦
        ((ramanujanCircularF n τ - 1) / nomePow τ (((n : ℂ) - 1) / 2)) - 2 * (n : ℂ))
      (Filter.comap Complex.im Filter.atTop) (nhds 0) by
    simpa using hrem.add_const (2 * (n : ℂ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_upper : Filter.Tendsto
      (fun τ : ℂ ↦ Real.exp (-Real.pi * (τ.im - (n : ℝ) ^ 2)) * C)
      (Filter.comap Complex.im Filter.atTop) (nhds 0) := by
    rw [show (0 : ℝ) = 0 * C by ring]
    refine Filter.Tendsto.mul_const C (Real.tendsto_exp_atBot.comp ?_)
    exact (Filter.tendsto_atTop_add_const_right _ (-(n : ℝ) ^ 2)
      Filter.tendsto_comap).const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_upper
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨2 * (n : ℝ) ^ 2, fun y hy τ hτ_im ↦ ?_⟩
  subst hτ_im
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ_pos : 0 < τ.im := by nlinarith
  have hsplit := (summable_ramanujanCircularF_series hn0 hτ_pos).sum_add_tsum_subtype_compl F₀
  have hrem_eq :
      ((ramanujanCircularF n τ - 1) / nomePow τ (((n : ℂ) - 1) / 2)) - 2 * (n : ℂ) =
        ∑' w : {w : V // w ∉ F₀},
          nomePow τ (((∑ j : Fin n, (w.1.1 j : ℂ) ^ 2) - (n : ℂ) * ((n : ℂ) - 1)) /
            (2 * (n : ℂ))) := by
    have hnum : ramanujanCircularF n τ - 1 =
        2 * (n : ℂ) * nomePow τ (((n : ℂ) - 1) / 2) +
          ∑' x : {x : V // x ∉ F₀}, nomePow τ ((∑ j, (x.1.1 j : ℂ) ^ 2) / (2 * (n : ℂ))) := by
      rw [ramanujanCircularF_def, ← hsplit, hF₀_sum τ]; ring
    rw [hnum, add_div, mul_div_cancel_right₀ _ (nomePow_ne_zero _ _), add_sub_cancel_left,
      ← tsum_div_const]
    exact tsum_congr fun w ↦ by rw [← nomePow_sub]; congr 1; field_simp [hnC]
  rw [hrem_eq]
  have hterm_le : ∀ w : {w : V // w ∉ F₀},
      ‖nomePow τ (((∑ j : Fin n, (w.1.1 j : ℂ) ^ 2) - (n : ℂ) * ((n : ℂ) - 1)) /
        (2 * (n : ℂ)))‖ ≤
        Real.exp (-Real.pi * (τ.im - (n : ℝ) ^ 2)) * dom w := fun w ↦ by
    have hgapZ := hF₀_gap w.1 w.2
    set S : ℝ := ∑ j : Fin n, (w.1.1 j : ℝ) ^ 2
    have hgap : (n : ℝ) ^ 2 ≤ S := by
      have hR : (((n : ℤ) ^ 2 : ℤ) : ℝ) ≤ ((∑ j : Fin n, (w.1.1 j) ^ 2 : ℤ) : ℝ) :=
        Int.cast_le.mpr hgapZ
      push_cast at hR; exact hR
    set α : ℝ := (S - (n : ℝ) * ((n : ℝ) - 1)) / (2 * (n : ℝ))
    have hcast : (((∑ j : Fin n, (w.1.1 j : ℂ) ^ 2) - (n : ℂ) * ((n : ℂ) - 1)) /
        (2 * (n : ℂ))) = (α : ℂ) := by dsimp only [α, S]; push_cast; rfl
    rw [hcast, norm_nomePow, Complex.im_ofReal_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn_pos : (0 : ℝ) < n := by linarith
    have h2α_one : 1 ≤ 2 * α := by
      dsimp only [α]
      rw [show 2 * ((S - (n : ℝ) * ((n : ℝ) - 1)) / (2 * (n : ℝ))) =
          (S - (n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) by field_simp, le_div_iff₀ hn_pos]
      nlinarith
    have h2α_S : S / (n : ℝ) ^ 2 ≤ 2 * α := by
      dsimp only [α]
      rw [show 2 * ((S - (n : ℝ) * ((n : ℝ) - 1)) / (2 * (n : ℝ))) =
          (S - (n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) by field_simp,
        div_le_div_iff₀ (pow_pos hn_pos 2) hn_pos]
      have hdiff : ((n : ℝ) - 1) * (S - (n : ℝ) ^ 2) ≥ 0 := by nlinarith
      nlinarith
    have hsplit_im : 2 * Real.pi * (α * τ.im) =
        Real.pi * (2 * α) * (τ.im - (n : ℝ) ^ 2) + Real.pi * (2 * α) * (n : ℝ) ^ 2 := by ring
    have hpart1 : Real.pi * (τ.im - (n : ℝ) ^ 2) ≤ Real.pi * (2 * α) * (τ.im - (n : ℝ) ^ 2) := by
      calc Real.pi * (τ.im - (n : ℝ) ^ 2) = Real.pi * 1 * (τ.im - (n : ℝ) ^ 2) := by ring
        _ ≤ Real.pi * (2 * α) * (τ.im - (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2α_one Real.pi_pos.le) (by nlinarith)
    have hpart2 : Real.pi * S ≤ Real.pi * (2 * α) * (n : ℝ) ^ 2 := by
      have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
      calc Real.pi * S = Real.pi * (S / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by field_simp [hn2_ne]
        _ ≤ Real.pi * (2 * α) * (n : ℝ) ^ 2 := by gcongr
    dsimp only [dom, S] at hpart2 ⊢
    linarith [Real.pi_pos]
  have hrem_norm_sum : Summable fun w : {w : V // w ∉ F₀} ↦
      ‖nomePow τ (((∑ j : Fin n, (w.1.1 j : ℂ) ^ 2) - (n : ℂ) * ((n : ℂ) - 1)) /
        (2 * (n : ℂ)))‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hdom_sum.mul_left _)
  exact (norm_tsum_le_tsum_norm hrem_norm_sum).trans
    ((hrem_norm_sum.tsum_mono (hdom_sum.mul_left _) hterm_le).trans_eq (tsum_mul_left))

private theorem norm_theta2_zero_two_mul_I_lt_one :
    ‖theta2 0 (2 * Complex.I)‖ < 1 := by
  have hpsi := ramanujanPsi_nome_eq_half_theta2 (τ := 2 * Complex.I) (by simp)
  have hinv : nomePow (2 * Complex.I) (1 / 8) * nomePow (2 * Complex.I) (-1 / 8) = 1 := by
    rw [← nomePow_add, show (1 / 8 : ℂ) + (-1 / 8) = 0 by norm_num, nomePow_zero]
  have hth2_eq : theta2 0 (2 * Complex.I) =
      2 * nomePow (2 * Complex.I) (1 / 8) * ramanujanPsi (nome (2 * Complex.I)) := by
    linear_combination -2 * nomePow (2 * Complex.I) (1 / 8) * hpsi +
      theta2 0 (2 * Complex.I) * hinv.symm
  set q : ℂ := nome (2 * Complex.I)
  have hq_lt : ‖q‖ < 1 := norm_nome_lt_one (by simp)
  rw [hth2_eq, ramanujanPsi_eq_tsum_nat hq_lt, norm_mul, norm_mul, Complex.norm_two]
  have hgeom : Summable fun n : ℕ ↦ ‖q‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg q) hq_lt
  have hle_geom : ∀ n : ℕ, ‖q ^ (n * (n + 1) / 2)‖ ≤ ‖q‖ ^ n := fun n ↦ by
    rw [norm_pow]
    refine pow_le_pow_of_le_one (norm_nonneg q) hq_lt.le ?_
    rcases n with _ | m
    · simp
    · have h2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
      nlinarith
  have htsum_le : ‖∑' n : ℕ, q ^ (n * (n + 1) / 2)‖ ≤ (1 - ‖q‖)⁻¹ := by
    have hs : Summable fun n : ℕ ↦ ‖q ^ (n * (n + 1) / 2)‖ :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_geom hgeom
    exact (norm_tsum_le_tsum_norm hs).trans
      ((hs.tsum_mono hgeom hle_geom).trans_eq (tsum_geometric_of_lt_one (norm_nonneg q) hq_lt))
  have hexp_pi2 : Real.exp (-Real.pi / 2) < 1 / 3 := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have h4 : (7 / 4 : ℝ) < Real.exp (Real.pi / 4) := by
      calc (7 / 4 : ℝ) = 3 / 4 + 1 := by norm_num
        _ ≤ Real.exp (3 / 4) := Real.add_one_le_exp (3 / 4)
        _ < Real.exp (Real.pi / 4) := Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])
    have hsq : Real.exp (Real.pi / 2) = Real.exp (Real.pi / 4) * Real.exp (Real.pi / 4) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hu : ‖nomePow (2 * Complex.I) (1 / 8)‖ = Real.exp (-Real.pi / 2) := by
    rw [norm_nomePow]; congr 1
    have h : ((1 / 8 : ℂ) * (2 * Complex.I)).im = 1 / 4 := by
      rw [show (1 / 8 : ℂ) * (2 * Complex.I) = ((1 / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [h]; ring
  have hq_norm : ‖q‖ < 1 / 3 := by
    dsimp only [q]
    rw [norm_nome]
    have h : -2 * Real.pi * (2 * Complex.I).im < -Real.pi / 2 := by
      simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
        Complex.I_re, mul_zero, add_zero]
      linarith [Real.pi_pos]
    exact (Real.exp_lt_exp.mpr h).trans hexp_pi2
  have hinv_lt : (1 - ‖q‖)⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  rw [hu]
  have hprod1 : 2 * Real.exp (-Real.pi / 2) * ‖∑' n : ℕ, q ^ (n * (n + 1) / 2)‖ ≤
      2 * Real.exp (-Real.pi / 2) * (1 - ‖q‖)⁻¹ := by
    gcongr
  have hprod2 : 2 * Real.exp (-Real.pi / 2) * (1 - ‖q‖)⁻¹ < 2 * (1 / 3) * (3 / 2) := by
    have hp1 : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.mpr (by linarith)
    nlinarith [Real.exp_pos (-Real.pi / 2)]
  linarith

/-- Counterexample to the literal weight $q^{k^2}$ (instead of $q^{k^2/2}$) in Ramanujan's circular
sum under $q = e^{2\pi i\tau}$ at $n = 2$ and $\tau = i$. -/
theorem not_theta3_ramanujan_circular_sum_literal :
    2 ≤ (2 : ℕ) ∧ 0 < Complex.I.im ∧
      ¬ ∃ F : ℂ, ∀ z : ℂ,
        (∑ k ∈ Finset.range 2,
            nome Complex.I ^ (k ^ 2) * Complex.exp (2 * k * Complex.I * z) *
              theta3 (z + k * Real.pi * Complex.I) (2 * Complex.I) ^ 2) =
          theta3 z Complex.I * F := by
  refine ⟨le_rfl, by simp, ?_⟩
  rintro ⟨F, hF⟩
  set L : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range 2,
      nome Complex.I ^ (k ^ 2) * Complex.exp (2 * k * Complex.I * z) *
        theta3 (z + k * Real.pi * Complex.I) (2 * Complex.I) ^ 2
  have hL_simp : ∀ z : ℂ,
      L z = theta3 z (2 * Complex.I) ^ 2 +
        nomePow Complex.I (1 / 2) * theta2 z (2 * Complex.I) ^ 2 := fun z ↦ by
    dsimp only [L]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hk0 : nome Complex.I ^ (0 ^ 2) * Complex.exp (2 * (0 : ℕ) * Complex.I * z) *
        theta3 (z + (0 : ℕ) * Real.pi * Complex.I) (2 * Complex.I) ^ 2 =
          theta3 z (2 * Complex.I) ^ 2 := by simp
    have hk1 : nome Complex.I ^ (1 ^ 2) * Complex.exp (2 * (1 : ℕ) * Complex.I * z) *
        theta3 (z + (1 : ℕ) * Real.pi * Complex.I) (2 * Complex.I) ^ 2 =
          nomePow Complex.I (1 / 2) * theta2 z (2 * Complex.I) ^ 2 := by
      simp only [Nat.cast_one, one_pow, pow_one, one_mul, mul_one]
      rw [show z + Real.pi * Complex.I = z + Real.pi * (2 * Complex.I) / 2 by ring,
        theta3_add_pi_mul_tau_div_two, nomePow_mul_left,
        show (2 : ℂ) * (-1 / 8) = -1 / 4 by norm_num]
      have hpow : nome Complex.I * (nomePow Complex.I (-1 / 4) * nomePow Complex.I (-1 / 4)) =
          nomePow Complex.I (1 / 2) := by
        rw [← nomePow_one Complex.I, ← nomePow_add, ← nomePow_add]; congr 1; norm_num
      have hexp : Complex.exp (2 * Complex.I * z) *
          (Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * z)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add,
          show 2 * Complex.I * z + (-Complex.I * z + -Complex.I * z) = 0 by ring,
          Complex.exp_zero]
      calc nome Complex.I * Complex.exp (2 * Complex.I * z) *
            (nomePow Complex.I (-1 / 4) * Complex.exp (-Complex.I * z) *
              theta2 z (2 * Complex.I)) ^ 2
          = (nome Complex.I * (nomePow Complex.I (-1 / 4) * nomePow Complex.I (-1 / 4))) *
            (Complex.exp (2 * Complex.I * z) *
              (Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * z))) *
            theta2 z (2 * Complex.I) ^ 2 := by ring
        _ = nomePow Complex.I (1 / 2) * theta2 z (2 * Complex.I) ^ 2 := by
            rw [hpow, hexp, mul_one]
    rw [hk0, hk1]
  have hL_piI : L (Real.pi * Complex.I) =
      nomePow Complex.I (-1 / 2) * theta2 0 (2 * Complex.I) ^ 2 +
        theta3 0 (2 * Complex.I) ^ 2 := by
    rw [hL_simp, show Real.pi * Complex.I = 0 + Real.pi * (2 * Complex.I) / 2 by ring,
      theta3_add_pi_mul_tau_div_two, theta2_add_pi_mul_tau_div_two, mul_zero, Complex.exp_zero,
      mul_one, nomePow_mul_left, show (2 : ℂ) * (-1 / 8) = -1 / 4 by norm_num]
    have hm : nomePow Complex.I (-1 / 4) * nomePow Complex.I (-1 / 4) =
        nomePow Complex.I (-1 / 2) := by rw [← nomePow_add]; congr 1; norm_num
    have h1 : nomePow Complex.I (1 / 2) * nomePow Complex.I (-1 / 2) = 1 := by
      rw [← nomePow_add, show (1 / 2 : ℂ) + (-1 / 2) = 0 by norm_num, nomePow_zero]
    calc (nomePow Complex.I (-1 / 4) * theta2 0 (2 * Complex.I)) ^ 2 +
          nomePow Complex.I (1 / 2) * (nomePow Complex.I (-1 / 4) * theta3 0 (2 * Complex.I)) ^ 2
        = (nomePow Complex.I (-1 / 4) * nomePow Complex.I (-1 / 4)) *
            theta2 0 (2 * Complex.I) ^ 2 +
          (nomePow Complex.I (1 / 2) *
            (nomePow Complex.I (-1 / 4) * nomePow Complex.I (-1 / 4))) *
            theta3 0 (2 * Complex.I) ^ 2 := by ring
      _ = _ := by rw [hm, h1, one_mul]
  have hR_piI : L (Real.pi * Complex.I) = nomePow Complex.I (-1 / 2) * L 0 := by
    have h0 : L 0 = theta3 0 Complex.I * F := hF 0
    have h1 : L (Real.pi * Complex.I) = theta3 (Real.pi * Complex.I) Complex.I * F :=
      hF (Real.pi * Complex.I)
    rw [h1, h0, show Real.pi * Complex.I = 0 + Real.pi * Complex.I by ring,
      theta3_add_pi_mul_tau 0 Complex.I, mul_zero, Complex.exp_zero, mul_one, mul_assoc]
  rw [hL_piI, hL_simp 0] at hR_piI
  have hsq_eq : theta3 0 (2 * Complex.I) ^ 2 = theta2 0 (2 * Complex.I) ^ 2 := by
    have h1 : nomePow Complex.I (1 / 2) * nomePow Complex.I (-1 / 2) = 1 := by
      rw [← nomePow_add, show (1 / 2 : ℂ) + (-1 / 2) = 0 by norm_num, nomePow_zero]
    have hdiff : (nomePow Complex.I (1 / 2) - 1) *
        (theta3 0 (2 * Complex.I) ^ 2 - theta2 0 (2 * Complex.I) ^ 2) = 0 := by
      have hm := congrArg (nomePow Complex.I (1 / 2) * ·) hR_piI
      have hstep : nomePow Complex.I (1 / 2) *
          (nomePow Complex.I (-1 / 2) * theta2 0 (2 * Complex.I) ^ 2 +
            theta3 0 (2 * Complex.I) ^ 2) =
          theta2 0 (2 * Complex.I) ^ 2 +
            nomePow Complex.I (1 / 2) * theta3 0 (2 * Complex.I) ^ 2 := by
        linear_combination theta2 0 (2 * Complex.I) ^ 2 * h1
      have hstep2 : nomePow Complex.I (1 / 2) *
          (nomePow Complex.I (-1 / 2) *
            (theta3 0 (2 * Complex.I) ^ 2 +
              nomePow Complex.I (1 / 2) * theta2 0 (2 * Complex.I) ^ 2)) =
          theta3 0 (2 * Complex.I) ^ 2 +
            nomePow Complex.I (1 / 2) * theta2 0 (2 * Complex.I) ^ 2 := by
        linear_combination
          (theta3 0 (2 * Complex.I) ^ 2 +
            nomePow Complex.I (1 / 2) * theta2 0 (2 * Complex.I) ^ 2) * h1
      rw [hstep, hstep2] at hm
      linear_combination hm
    have hq_ne : nomePow Complex.I (1 / 2) - 1 ≠ 0 := by
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0)
      have hlt : ‖nomePow Complex.I ((1 / 2 : ℝ) : ℂ)‖ < 1 :=
        norm_nomePow_lt_one (by simp) (by norm_num)
      norm_num at hlt hnorm
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hq_ne)
  have hth3_ge : 1 ≤ ‖theta3 0 (2 * Complex.I)‖ := by
    rw [show (2 : ℂ) * Complex.I = ((2 : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      theta3_zero_mul_I_eq_real_tsum 2, Complex.norm_real]
    have hs : Summable fun n : ℤ ↦ Real.exp (-Real.pi * 2 * (n : ℝ) ^ 2) := by
      have h := summable_norm_theta3_series (τ := ((2 : ℝ) : ℂ) * Complex.I) (by simp) 0
      refine h.congr fun n ↦ ?_
      rw [mul_zero, Complex.exp_zero, mul_one, norm_nomePow]; congr 1
      have him : ((n : ℂ) ^ 2 / 2 * (((2 : ℝ) : ℂ) * Complex.I)).im = (n : ℝ) ^ 2 := by
        rw [show (n : ℂ) ^ 2 / 2 * (((2 : ℝ) : ℂ) * Complex.I) =
            (((n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.im_ofReal_mul, Complex.I_im, mul_one]
      rw [him]; ring
    have hge1 : 1 ≤ ∑' n : ℤ, Real.exp (-Real.pi * 2 * (n : ℝ) ^ 2) := by
      have h := hs.le_tsum 0 (fun n _ ↦ (Real.exp_pos _).le)
      simpa using h
    rw [Real.norm_of_nonneg (by linarith)]; exact hge1
  have hth2_lt : ‖theta2 0 (2 * Complex.I)‖ < 1 := norm_theta2_zero_two_mul_I_lt_one
  have hnorm_sq := congrArg norm hsq_eq
  rw [norm_pow, norm_pow] at hnorm_sq
  nlinarith [norm_nonneg (theta2 0 (2 * Complex.I))]

/-- Counterexample to the literal denominator $q^{n-1}$ (instead of $q^{(n-1)/2}$) in Ramanujan's
asymptotic formula under $q = e^{2\pi i\tau}$ at $n = 3$. -/
theorem not_tendsto_ramanujanCircularF_sub_one_div_literal :
    ¬ Filter.Tendsto
      (fun τ : ℂ ↦ (ramanujanCircularF 3 τ - 1) / nome τ ^ (3 - 1))
      (Filter.comap Complex.im Filter.atTop) (nhds (2 * (3 : ℂ))) := by
  intro hlit
  have htrue := tendsto_ramanujanCircularF_sub_one_div (n := 3) (by decide)
  have htrue' : Filter.Tendsto
      (fun τ : ℂ ↦ (ramanujanCircularF 3 τ - 1) / nome τ)
      (Filter.comap Complex.im Filter.atTop) (nhds (2 * (3 : ℂ))) := by
    simpa [show ((3 : ℂ) - 1) / 2 = 1 by norm_num] using htrue
  have hnome_zero : Filter.Tendsto nome (Filter.comap Complex.im Filter.atTop) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_nome]
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_comap.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  have hmul : Filter.Tendsto
      (fun τ : ℂ ↦ ((ramanujanCircularF 3 τ - 1) / nome τ ^ (3 - 1)) * nome τ)
      (Filter.comap Complex.im Filter.atTop) (nhds (2 * (3 : ℂ) * 0)) :=
    hlit.mul hnome_zero
  have hfun_eq : (fun τ : ℂ ↦ ((ramanujanCircularF 3 τ - 1) / nome τ ^ (3 - 1)) * nome τ) =
      fun τ : ℂ ↦ (ramanujanCircularF 3 τ - 1) / nome τ := by
    ext τ
    have hq : nome τ ≠ 0 := nome_ne_zero τ
    change ((ramanujanCircularF 3 τ - 1) / nome τ ^ 2) * nome τ = _
    field_simp [hq]
  rw [hfun_eq, mul_zero] at hmul
  have hneBot : (Filter.comap Complex.im Filter.atTop).NeBot := by
    refine Filter.comap_neBot fun S hS ↦ ?_
    obtain ⟨y, hy⟩ := Filter.atTop_neBot.nonempty_of_mem hS
    exact ⟨(y : ℂ) * Complex.I, by simpa using hy⟩
  have h60 : (2 * (3 : ℂ)) = 0 := tendsto_nhds_unique htrue' hmul
  norm_num at h60

end Papers.arxiv_2106_14034
