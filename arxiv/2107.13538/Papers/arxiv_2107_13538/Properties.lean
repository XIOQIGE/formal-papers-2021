module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2107_13538.Constructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic

/-!
# Properties of Self-Dual Generalized Bent Functions

This module formalizes Section 6 (``,
numbered Section 6 in the compiled `.tex`) of arXiv:2107.13538v1:

1. **Upper bound for the number of self-dual gbent functions (Subsection 6.1 Proposition)**:
   For $q = 2^k$ ($k \in \mathbb{N}$) and even $n$, writing each $f \in \mathrm{SB}_{2^k}^+(n)$ in
   its unique binary expansion $f(x) = \sum_{j=0}^{k-1} 2^j a_j(x)$ ($a_j \in \mathcal{F}_n$),
   using the $\mathbb{Q}$-linear independence of $\{1, \omega_{2^k}, \dots,
   \omega_{2^k}^{2^{k-1} - 1}\}$ (via the irreducibility of the $2^k$-th cyclotomic polynomial
   $\Phi_{2^k}(X) = X^{2^{k-1}} + 1$ over $\mathbb{Q}$), we prove from first principles that
   $a_{k-1} \in \mathrm{SB}_2^+(n)$ and $a_{k-1} \oplus a_j \in \mathrm{SB}_2^+(n)$ for every
   $j < k - 1$. The resulting injective map into $(\mathrm{SB}_2^+(n))^k$ proves
   $$|\mathrm{SB}_{2^k}^+(n)| \le |\mathrm{SB}_2^+(n)|^k.$$
   We also exhibit an explicit self-dual gbent function in $n = 3$ variables for $q = 8$ ($k = 3$),
   demonstrating that the standing assumption `Even n` of Subsection 6.1 is essential
   ($|\mathrm{SB}_8^+(3)| \ge 1 > 0 = |\mathrm{SB}_2^+(3)|^3$).
2. **Non-existence of affine self-dual gbent functions (Subsection 6.2 Theorem)**:
   For any $n \ge 1$, positive even $q$, and $\lambda_0, \lambda_1, \dots, \lambda_n \in
   \mathbb{Z}_q$, the affine generalized Boolean function
   $f(x) = \sum_{i=1}^n \lambda_i x_i + \lambda_0$ is never self-dual gbent (nor anti-self-dual
   gbent).
3. **Self-dual gbent functions symmetric with respect to two variables (Subsection 6.3 Theorem)**:
   For $f, g, s \in \mathcal{GF}_n^q$ (with $q \ge 2$ even), consider the function
   $h(z, y, x) = f(x) + (y \oplus z) g(x) + y z s(x)$ on $\mathbb{F}_2^{2 + n}$ symmetric in its
   first two variables $(z, y)$. We prove directly via Parseval's identity (without even needing
   to assume $h$ is gbent in advance) that $h$ is self-dual gbent if and only if $f$ is regular
   gbent with dual $\widetilde{f}$, $g = \widetilde{f} + (q - 1) f$ ($= \widetilde{f} - f$), and
   $s(x) = q / 2$ for all $x \in \mathbb{F}_2^n$.

## Main declarations

- `Papers.arxiv_2107_13538.card_selfDualGbentSet_two_pow_le`: Subsection 6.1 Proposition
  ($|\mathrm{SB}_{2^k}^+(n)| \le |\mathrm{SB}_2^+(n)|^k$ for even $n$).
- `Papers.arxiv_2107_13538.exists_selfDualGbent_three_eight`: explicit witness in
  $\mathrm{SB}_8^+(3)$ showing sharpness of `Even n` in Subsection 6.1.
- `Papers.arxiv_2107_13538.genAffineFun`,
  `Papers.arxiv_2107_13538.not_isSelfDualGbent_genAffineFun`,
  `Papers.arxiv_2107_13538.not_isAntiSelfDualGbent_genAffineFun`: Subsection 6.2 Theorem (no
  affine self-dual or anti-self-dual gbent functions in $n \ge 1$ variables).
- `Papers.arxiv_2107_13538.twoVarSymmetricFun`,
  `Papers.arxiv_2107_13538.isSelfDualGbent_twoVarSymmetricFun_iff`: Subsection 6.3 Theorem
  (generalizes by dropping the redundant `IsGbent h` assumption).

## Source correspondence

Section 6 (``, lines 699–895) of Aleksandr
Kutsenko, *On constructions and properties of self-dual generalized bent functions*
(`arXiv:2107.13538v1`):
- Subsection 6.1 Proposition (lines 712–714, under standing context `Even n` of line 707):
  `card_selfDualGbentSet_two_pow_le`.
- Subsection 6.2 Theorem (``, lines 726–786):
  `not_isSelfDualGbent_genAffineFun`.
- Subsection 6.3 Theorem
  (``,
  lines 796–895): `isSelfDualGbent_twoVarSymmetricFun_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix ComplexConjugate

/-! ### Subsection 6.1: Upper Bound $|\mathrm{SB}_{2^k}^+(n)| \le |\mathrm{SB}_2^+(n)|^k$ -/

/-- For $k \ge 1$, the powers $1, \omega_{2^k}, \omega_{2^k}^2, \dots, \omega_{2^k}^{2^{k-1} - 1}$
are $\mathbb{Q}$-linearly independent in $\mathbb{C}$ (since $\Phi_{2^k}(X) = X^{2^{k-1}} + 1$ is
irreducible over $\mathbb{Q}$ of degree $\varphi(2^k) = 2^{k-1}$). -/
private lemma rat_linearIndependent_omega_two_pow {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℚ (fun i : Fin (2 ^ (k - 1)) ↦ omega (2 ^ k) ^ i.val) := by
  have hpos : 0 < 2 ^ k := by positivity
  have hprim : IsPrimitiveRoot (omega (2 ^ k)) (2 ^ k) := isPrimitiveRoot_omega hpos
  have htot : Nat.totient (2 ^ k) = 2 ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two hk]
    simp
  have hdeg : (minpoly ℚ (omega (2 ^ k))).natDegree = 2 ^ (k - 1) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hprim hpos, Polynomial.natDegree_cyclotomic, htot]
  have hli : LinearIndependent ℚ
      (fun i : Fin (minpoly ℚ (omega (2 ^ k))).natDegree ↦ omega (2 ^ k) ^ i.val) :=
    linearIndependent_pow (omega (2 ^ k))
  let e : Fin (2 ^ (k - 1)) ≃ Fin (minpoly ℚ (omega (2 ^ k))).natDegree := finCongr hdeg.symm
  exact hli.comp e e.injective

/-- Extracting the $j$-th binary bit ($j < k$) of $a \in \mathbb{Z}_{2^k}$ as an element of
$\mathbb{Z}_2$: `bitAt a j = ((a.val / 2 ^ j) % 2 : ZMod 2)`. -/
def zmodBit {k : ℕ} (a : ZMod (2 ^ k)) (j : ℕ) : ZMod 2 :=
  ((a.val / 2 ^ j : ℕ) : ZMod 2)

/-- Two elements of $\mathbb{Z}_{2^k}$ are equal if and only if all $k$ of their binary bits
`zmodBit a j` ($j < k$) agree. -/
private lemma eq_of_zmodBit_eq {k : ℕ} {a b : ZMod (2 ^ k)}
    (h : ∀ j : Fin k, zmodBit a j.val = zmodBit b j.val) : a = b := by
  apply ZMod.val_injective (2 ^ k)
  have hbits : ∀ j < k, (a.val / 2 ^ j) % 2 = (b.val / 2 ^ j) % 2 := by
    intro j hj
    have hj_eq := h ⟨j, hj⟩
    simp only [zmodBit] at hj_eq
    have ha2 : (a.val / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hb2 : (b.val / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hva : (((a.val / 2 ^ j : ℕ) : ZMod 2)).val = (((b.val / 2 ^ j : ℕ) : ZMod 2)).val :=
      congrArg ZMod.val hj_eq
    rw [← ZMod.natCast_mod (a.val / 2 ^ j) 2, ← ZMod.natCast_mod (b.val / 2 ^ j) 2,
      ZMod.val_natCast_of_lt ha2, ZMod.val_natCast_of_lt hb2] at hva
    exact hva
  -- Standard induction: if x, y < 2^k have equal bits for j < k, then x = y
  have hind : ∀ (m x y : ℕ), x < 2 ^ m → y < 2 ^ m →
      (∀ j < m, (x / 2 ^ j) % 2 = (y / 2 ^ j) % 2) → x = y := by
    intro m
    induction m with
    | zero => intro x y hx hy _; simp at hx hy; omega
    | succ m ih =>
      intro x y hx hy hb
      have h0 := hb 0 (by omega)
      simp only [pow_zero, Nat.div_one] at h0
      have hdiv : x / 2 = y / 2 := by
        apply ih (x / 2) (y / 2)
        · rw [pow_succ'] at hx; omega
        · rw [pow_succ'] at hy; omega
        · intro j hj
          have hbj := hb (j + 1) (by omega)
          rw [pow_succ', ← Nat.div_div_eq_div_mul x 2 (2 ^ j),
            ← Nat.div_div_eq_div_mul y 2 (2 ^ j)] at hbj
          exact hbj
      omega
  exact hind k a.val b.val a.val_lt b.val_lt hbits

/-- Key lemma (Hodžić–Meidl–Pasalic for self-dual gbent functions, proved from first principles):
For $k \ge 1$, even $n = 2m$, and any $f \in \mathrm{SB}_{2^k}^+(n)$, let
$a_j(x) = \mathrm{zmodBit}(f(x), j)$ ($j < k$). Then:
1. $a_{k - 1} \in \mathrm{SB}_2^+(n)$, and
2. for every $j < k - 1$, $a_{k - 1} + a_j \in \mathrm{SB}_2^+(n)$. -/
private theorem bit_components_selfDual_of_selfDualGbent_two_pow {k m : ℕ} (hk : 1 ≤ k)
    {f : GenBoolFun (2 * m) (2 ^ k)} (hf : IsSelfDualGbent f) :
    IsSelfDualGbent (fun x ↦ zmodBit (f x) (k - 1)) ∧
    ∀ j < k - 1, IsSelfDualGbent (fun x ↦ zmodBit (f x) (k - 1) + zmodBit (f x) j) := by
  classical
  set N := 2 ^ (k - 1)
  have h2k : 2 ^ k = 2 * N := by
    dsimp only [N]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  -- Decompose (f x).val = r x + N * bit_{k-1}(x) where r x = (f x).val % N < N
  let r : (Fin (2 * m) → ZMod 2) → Fin N :=
    fun x ↦ ⟨(f x).val % N, Nat.mod_lt _ (by positivity)⟩
  let topBit : GenBoolFun (2 * m) 2 := fun x ↦ zmodBit (f x) (k - 1)
  have hval_decomp : ∀ x : Fin (2 * m) → ZMod 2,
      omega (2 ^ k) ^ (f x).val = signFun topBit x * omega (2 ^ k) ^ (r x).val := by
    intro x
    have hlt : (f x).val < 2 * N := by rw [← h2k]; exact (f x).val_lt
    have hN_pos : 0 < N := by positivity
    have hdiv_lt : (f x).val / N < 2 :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hmod_div : ((f x).val / N) % 2 = (f x).val / N := Nat.mod_eq_of_lt hdiv_lt
    have hdiv_mod : (f x).val = N * ((f x).val / N) + (r x).val := (Nat.div_add_mod _ N).symm
    rw [hdiv_mod, pow_add, pow_mul]
    have homN : omega (2 ^ k) ^ N = -1 := by
      have hhalf : 2 ^ k / 2 = N := by omega
      rw [← hhalf]
      exact omega_pow_half (by positivity) ⟨N, by omega⟩
    have hom2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    rw [homN, signFun_def, hom2]
    congr 1
    dsimp only [topBit, zmodBit]
    rw [← ZMod.natCast_mod _ 2, hmod_div, ZMod.val_natCast_of_lt hdiv_lt]
  -- Expand genWalshHadamard f y in the Q-basis {omega (2 ^ k) ^ t.val | t : Fin N}!
  -- Note walshChar x y and signFun topBit x are ±1 (integers!).
  let intSign : GenBoolFun (2 * m) 2 → (Fin (2 * m) → ZMod 2) → ℤ :=
    fun g x ↦ if g x = 0 then 1 else -1
  have hintSign_eq : ∀ (g : GenBoolFun (2 * m) 2) (x : Fin (2 * m) → ZMod 2),
      (intSign g x : ℂ) = signFun g x := by
    intro g x
    have hom2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    rw [signFun_def, hom2]
    rcases zmod2_eq_zero_or_one (g x) with h0 | h1
    · simp [intSign, h0]
    · simp [intSign, h1, ZMod.val_one, show (1 : ZMod 2) ≠ 0 by decide]
  let intChar : (Fin (2 * m) → ZMod 2) → (Fin (2 * m) → ZMod 2) → ℤ :=
    fun x y ↦ if x ⬝ᵥ y = 0 then 1 else -1
  have hintChar_eq : ∀ x y : Fin (2 * m) → ZMod 2, (intChar x y : ℂ) = walshChar x y := by
    intro x y
    rw [walshChar_def]
    rcases zmod2_eq_zero_or_one (x ⬝ᵥ y) with h0 | h1
    · simp [intChar, h0]
    · simp [intChar, h1, ZMod.val_one, show (1 : ZMod 2) ≠ 0 by decide]
  -- Coefficient of omega^t in H_f(y) is c_coeff y t ∈ ℤ:
  let cCoeff (y : Fin (2 * m) → ZMod 2) (t : Fin N) : ℤ :=
    ∑ x ∈ Finset.univ.filter (fun x ↦ r x = t), intSign topBit x * intChar x y
  have hli := rat_linearIndependent_omega_two_pow hk
  have hrpow_even : (((2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) : ℝ) : ℂ) = ((2 ^ m : ℤ) : ℂ) := by
    have hr : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
      have hexp : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    exact_mod_cast hr
  have hcoeff_eq : ∀ (y : Fin (2 * m) → ZMod 2) (t : Fin N),
      cCoeff y t = if r y = t then (2 ^ m : ℤ) * intSign topBit y else 0 := by
    intro y t
    have hfy := hf y
    rw [genWalshHadamard_def, hrpow_even, signFun_def, hval_decomp y] at hfy
    have hlhs :
        (∑ x : Fin (2 * m) → ZMod 2, signFun f x * walshChar x y) =
          ∑ s : Fin N, ((cCoeff y s : ℚ) : ℂ) * omega (2 ^ k) ^ s.val := by
      simp_rw [signFun_def, hval_decomp, ← hintSign_eq, ← hintChar_eq]
      have hpart :
          (∑ x : Fin (2 * m) → ZMod 2,
              (intSign topBit x : ℂ) * omega (2 ^ k) ^ (r x).val * (intChar x y : ℂ)) =
            ∑ s : Fin N, ∑ x ∈ Finset.univ.filter (fun x ↦ r x = s),
              ((intSign topBit x * intChar x y : ℤ) : ℂ) * omega (2 ^ k) ^ s.val := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := r) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
        push_cast; ring
      rw [hpart]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      dsimp only [cCoeff]
      push_cast; rfl
    have hrhs :
        ((2 ^ m : ℤ) : ℂ) * (signFun topBit y * omega (2 ^ k) ^ (r y).val) =
          ∑ s : Fin N,
            (((if r y = s then (2 ^ m : ℤ) * intSign topBit y else 0 : ℤ) : ℚ) : ℂ) *
              omega (2 ^ k) ^ s.val := by
      rw [Finset.sum_eq_single (r y)]
      · simp only [↓reduceIte, ← hintSign_eq]
        push_cast; ring
      · intro s _ hs
        simp [Ne.symm hs]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hlhs, hrhs] at hfy
    have hq_eq : (cCoeff y t : ℚ) =
        ((if r y = t then (2 ^ m : ℤ) * intSign topBit y else 0 : ℤ) : ℚ) := by
      rw [Fintype.linearIndependent_iff] at hli
      have hsub :
          (∑ s : Fin N,
              ((cCoeff y s : ℚ) -
                ((if r y = s then (2 ^ m : ℤ) * intSign topBit y else 0 : ℤ) : ℚ)) •
                omega (2 ^ k) ^ s.val) = 0 := by
        have hterm_smul : ∀ s : Fin N,
            (((cCoeff y s : ℚ) -
                ((if r y = s then (2 ^ m : ℤ) * intSign topBit y else 0 : ℤ) : ℚ)) •
                omega (2 ^ k) ^ s.val) =
              ((cCoeff y s : ℚ) : ℂ) * omega (2 ^ k) ^ s.val -
                (((if r y = s then (2 ^ m : ℤ) * intSign topBit y else 0 : ℤ) : ℚ) : ℂ) *
                  omega (2 ^ k) ^ s.val := by
          intro s
          rw [Rat.smul_def, Rat.cast_sub, sub_mul]
        simp_rw [hterm_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hfy
      exact sub_eq_zero.mp (hli _ hsub t)
    exact_mod_cast hq_eq
  constructor
  · intro y
    rw [genWalshHadamard_def, hrpow_even]
    have hsum_t : (∑ t : Fin N, (cCoeff y t : ℂ)) =
        ((2 ^ m : ℤ) : ℂ) * signFun topBit y := by
      simp_rw [hcoeff_eq y]
      rw [Finset.sum_eq_single (r y)]
      · simp only [↓reduceIte, Int.cast_mul, hintSign_eq]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum_lhs : (∑ t : Fin N, (cCoeff y t : ℂ)) =
        ∑ x : Fin (2 * m) → ZMod 2, signFun topBit x * walshChar x y := by
      dsimp only [cCoeff]
      simp_rw [Int.cast_sum, Int.cast_mul, hintSign_eq, hintChar_eq]
      exact Finset.sum_fiberwise_of_maps_to (g := r) (fun _ _ ↦ Finset.mem_univ _) _
    rw [← hsum_lhs, hsum_t]
  · intro j hj
    have hbit_r : ∀ x : Fin (2 * m) → ZMod 2,
        zmodBit (f x) j = (((r x).val / 2 ^ j : ℕ) : ZMod 2) := by
      intro x
      dsimp only [zmodBit, r]
      have hdvd : 2 ^ (j + 1) ∣ N := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨c, hc_eq⟩
      have hmod_eq : (((f x).val % N) / 2 ^ j) % 2 = ((f x).val / 2 ^ j) % 2 := by
        conv_rhs => rw [← Nat.div_add_mod (f x).val N]
        have hmul : N * ((f x).val / N) = 2 ^ j * (2 * (c * ((f x).val / N))) := by
          rw [hc_eq, pow_succ]; ring
        rw [hmul, Nat.mul_add_div (by positivity), Nat.mul_add_mod]
      rw [← ZMod.natCast_mod ((f x).val / 2 ^ j) 2,
        ← ZMod.natCast_mod (((f x).val % N) / 2 ^ j) 2, hmod_eq]
    let tSign : Fin N → ℤ := fun t ↦ if (((t.val / 2 ^ j : ℕ) : ZMod 2)) = 0 then 1 else -1
    have htSign_mul : ∀ x : Fin (2 * m) → ZMod 2,
        tSign (r x) * intSign topBit x =
          intSign (fun z ↦ topBit z + zmodBit (f z) j) x := by
      intro x
      dsimp only [tSign, intSign]
      rw [← hbit_r x]
      rcases zmod2_eq_zero_or_one (topBit x) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (zmodBit (f x) j) with hb | hb <;>
        simp [ha, hb, show (1 : ZMod 2) ≠ 0 by decide, show (1 + 1 : ZMod 2) = 0 by decide]
    intro y
    rw [genWalshHadamard_def, hrpow_even]
    have hsum_t : (∑ t : Fin N, ((tSign t * cCoeff y t : ℤ) : ℂ)) =
        ((2 ^ m : ℤ) : ℂ) * signFun (fun z ↦ topBit z + zmodBit (f z) j) y := by
      simp_rw [hcoeff_eq y]
      rw [Finset.sum_eq_single (r y)]
      · simp only [↓reduceIte]
        have hmul : tSign (r y) * ((2 ^ m : ℤ) * intSign topBit y) =
            (2 ^ m : ℤ) * (tSign (r y) * intSign topBit y) := by ring
        rw [hmul, htSign_mul y, Int.cast_mul,
          hintSign_eq (fun z ↦ topBit z + zmodBit (f z) j) y]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum_lhs : (∑ t : Fin N, ((tSign t * cCoeff y t : ℤ) : ℂ)) =
        ∑ x : Fin (2 * m) → ZMod 2,
          signFun (fun z ↦ topBit z + zmodBit (f z) j) x * walshChar x y := by
      dsimp only [cCoeff]
      have h1 : ∀ t : Fin N,
          tSign t * (∑ x ∈ Finset.univ.filter (fun x ↦ r x = t),
            intSign topBit x * intChar x y) =
          ∑ x ∈ Finset.univ.filter (fun x ↦ r x = t),
            intSign (fun z ↦ topBit z + zmodBit (f z) j) x * intChar x y := by
        intro t
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hrx : r x = t := (Finset.mem_filter.mp hx).2
        rw [← hrx, ← mul_assoc, htSign_mul x]
      simp_rw [h1, Int.cast_sum, Int.cast_mul, hintSign_eq, hintChar_eq]
      exact Finset.sum_fiberwise_of_maps_to (g := r) (fun _ _ ↦ Finset.mem_univ _) _
    rw [← hsum_lhs, hsum_t]

/-- **Subsection 6.1 Proposition**: For every even $n$ and every $k \in \mathbb{N}$,
$$|\mathrm{SB}_{2^k}^+(n)| \le |\mathrm{SB}_2^+(n)|^k.$$ -/
theorem card_selfDualGbentSet_two_pow_le {n k : ℕ} (hneven : Even n) :
    Nat.card (selfDualGbentSet n (2 ^ k)) ≤ Nat.card (selfDualGbentSet n 2) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, pow_zero]
    have hle1 : Nat.card (selfDualGbentSet n 1) ≤ Nat.card (GenBoolFun n 1) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hcard1 : Nat.card (GenBoolFun n 1) = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      simp
    omega
  · rcases hneven with ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by ring
    rw [h2m]
    let Φ : selfDualGbentSet (2 * m) (2 ^ k) → (Fin k → selfDualGbentSet (2 * m) 2) :=
      fun ⟨f, hf⟩ j ↦
        if hj : j.val = k - 1 then
          ⟨fun x ↦ zmodBit (f x) (k - 1),
            (bit_components_selfDual_of_selfDualGbent_two_pow hk hf).1⟩
        else
          ⟨fun x ↦ zmodBit (f x) (k - 1) + zmodBit (f x) j.val,
            (bit_components_selfDual_of_selfDualGbent_two_pow hk hf).2 j.val (by omega)⟩
    have hinj : Function.Injective Φ := by
      rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hΦ
      apply Subtype.ext; funext x
      apply eq_of_zmodBit_eq
      intro j
      have htop_eq : zmodBit (f₁ x) (k - 1) = zmodBit (f₂ x) (k - 1) := by
        let jtop : Fin k := ⟨k - 1, by omega⟩
        have h := congrFun (congrArg Subtype.val (congrFun hΦ jtop)) x
        simpa [Φ, jtop] using h
      by_cases hj : j.val = k - 1
      · rw [hj, htop_eq]
      · have h := congrFun (congrArg Subtype.val (congrFun hΦ j)) x
        simp only [Φ, hj, ↓reduceDIte] at h
        rw [htop_eq] at h
        exact add_left_cancel h
    have hle := Nat.card_le_card_of_injective Φ hinj
    have hcard_pi : Nat.card (Fin k → selfDualGbentSet (2 * m) 2) =
        Nat.card (selfDualGbentSet (2 * m) 2) ^ k := by
      classical
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rwa [hcard_pi] at hle

/-- **Sharpness of `Even n` in Subsection 6.1 Proposition**:
For odd $n = 3$ and $k = 3$ ($q = 8$), there exists a self-dual gbent function in
$\mathrm{SB}_8^+(3)$ (for instance, truth table $(0, 1, 1, 4, 2, 7, 7, 6)$), whereas
$\mathrm{SB}_2^+(3) = \emptyset$. -/
theorem exists_selfDualGbent_three_eight :
    (∃ f : GenBoolFun 3 8, IsSelfDualGbent f) ∧ selfDualGbentSet 3 2 = ∅ := by
  constructor
  · let f : GenBoolFun 3 8 := fun x ↦
      if x 0 = 0 then
        if x 1 = 0 then (if x 2 = 0 then 0 else 1)
        else (if x 2 = 0 then 1 else 4)
      else
        if x 1 = 0 then (if x 2 = 0 then 2 else 7)
        else (if x 2 = 0 then 7 else 6)
    refine ⟨f, ?_⟩
    intro y
    have hζ4 : omega 8 ^ 4 = -1 := omega_pow_half (by norm_num : 0 < 8) ⟨4, rfl⟩
    have hζ5 : omega 8 ^ 5 = -omega 8 := by
      calc
        omega 8 ^ 5 = omega 8 ^ 4 * omega 8 := by ring
        _ = -omega 8 := by rw [hζ4]; ring
    have hζ6 : omega 8 ^ 6 = -omega 8 ^ 2 := by
      calc
        omega 8 ^ 6 = omega 8 ^ 4 * omega 8 ^ 2 := by ring
        _ = -omega 8 ^ 2 := by rw [hζ4]; ring
    have hζ7 : omega 8 ^ 7 = -omega 8 ^ 3 := by
      calc
        omega 8 ^ 7 = omega 8 ^ 4 * omega 8 ^ 3 := by ring
        _ = -omega 8 ^ 3 := by rw [hζ4]; ring
    have hζ8 : omega 8 ^ 8 = 1 := by
      calc
        omega 8 ^ 8 = (omega 8 ^ 4) ^ 2 := by ring
        _ = 1 := by rw [hζ4]; ring
    have hζ9 : omega 8 ^ 9 = omega 8 := by
      calc
        omega 8 ^ 9 = omega 8 ^ 8 * omega 8 := by ring
        _ = omega 8 := by rw [hζ8]; ring
    have hζ10 : omega 8 ^ 10 = omega 8 ^ 2 := by
      calc
        omega 8 ^ 10 = omega 8 ^ 8 * omega 8 ^ 2 := by ring
        _ = omega 8 ^ 2 := by rw [hζ8]; ring
    have h2sqrt2 :
        (((2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 2 * (omega 8 - omega 8 ^ 3) := by
      have hconj : omega 8 ^ 7 = conj (omega 8) := by
        have h := (conj_omega_pow_zmod (1 : ZMod 8)).symm
        rwa [show (-1 : ZMod 8).val = 7 by decide, show (1 : ZMod 8).val = 1 by decide,
          pow_one] at h
      have hre : omega 8 + conj (omega 8) = ((2 * Complex.re (omega 8) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [two_mul]
      have hcos : Complex.re (omega 8) = Real.cos (Real.pi / 4) := by
        rw [show omega 8 = Complex.exp (↑(Real.pi / 4) * Complex.I) by
          rw [omega_def]; congr 1; push_cast; ring]
        exact Complex.exp_ofReal_mul_I_re (Real.pi / 4)
      have hr : (2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) = 2 * (2 * (Real.sqrt 2 / 2)) := by
        have h3 : (((3 : ℕ) : ℝ) / 2) = 1 + (1 / 2 : ℝ) := by norm_num
        rw [h3, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
        ring
      have h1 : (((2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) = 2 * (omega 8 + omega 8 ^ 7) := by
        rw [hconj, hre, hcos, Real.cos_pi_div_four]
        exact_mod_cast hr
      rw [h1, hζ7]
      ring
    rw [genWalshHadamard_def, h2sqrt2]
    have hsum8 : ∀ G : (Fin 3 → ZMod 2) → ℂ,
        (∑ x : Fin 3 → ZMod 2, G x) =
          G ![0, 0, 0] + G ![0, 0, 1] + G ![0, 1, 0] + G ![0, 1, 1] +
          G ![1, 0, 0] + G ![1, 0, 1] + G ![1, 1, 0] + G ![1, 1, 1] := by
      intro G
      let e3 : (ZMod 2 × (ZMod 2 × ZMod 2)) ≃ (Fin 3 → ZMod 2) :=
        { toFun := fun ⟨a, b, c⟩ ↦ ![a, b, c]
          invFun := fun x ↦ (x 0, (x 1, x 2))
          left_inv := fun ⟨a, b, c⟩ ↦ rfl
          right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hs2 : ∀ g : ZMod 2 → ℂ, (∑ a : ZMod 2, g a) = g 0 + g 1 := Fin.sum_univ_two
      simp_rw [hs2]
      change ((G ![0, 0, 0] + G ![0, 0, 1]) + (G ![0, 1, 0] + G ![0, 1, 1])) +
        ((G ![1, 0, 0] + G ![1, 0, 1]) + (G ![1, 1, 0] + G ![1, 1, 1])) = _
      ring
    rw [hsum8]
    have hf000 : signFun f ![0, 0, 0] = 1 := by
      rw [signFun_def, show f ![0, 0, 0] = 0 by decide]; rfl
    have hf001 : signFun f ![0, 0, 1] = omega 8 ^ 1 := by
      rw [signFun_def, show f ![0, 0, 1] = 1 by decide]; rfl
    have hf010 : signFun f ![0, 1, 0] = omega 8 ^ 1 := by
      rw [signFun_def, show f ![0, 1, 0] = 1 by decide]; rfl
    have hf011 : signFun f ![0, 1, 1] = omega 8 ^ 4 := by
      rw [signFun_def, show f ![0, 1, 1] = 4 by decide]; rfl
    have hf100 : signFun f ![1, 0, 0] = omega 8 ^ 2 := by
      rw [signFun_def, show f ![1, 0, 0] = 2 by decide]; rfl
    have hf101 : signFun f ![1, 0, 1] = omega 8 ^ 7 := by
      rw [signFun_def, show f ![1, 0, 1] = 7 by decide]; rfl
    have hf110 : signFun f ![1, 1, 0] = omega 8 ^ 7 := by
      rw [signFun_def, show f ![1, 1, 0] = 7 by decide]; rfl
    have hf111 : signFun f ![1, 1, 1] = omega 8 ^ 6 := by
      rw [signFun_def, show f ![1, 1, 1] = 6 by decide]; rfl
    have hw_eval : ∀ a0 a1 a2 b0 b1 b2 : ZMod 2,
        walshChar ![a0, a1, a2] ![b0, b1, b2] =
          (-1 : ℂ) ^ (a0 * b0 + a1 * b1 + a2 * b2).val := by
      intro a0 a1 a2 b0 b1 b2
      rw [walshChar_def, dotProduct, Fin.sum_univ_three]
      rfl
    rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases zmod2_eq_zero_or_one (y 1) with hy1 | hy1 <;>
      rcases zmod2_eq_zero_or_one (y 2) with hy2 | hy2
    all_goals
      have hy_eq : y = ![y 0, y 1, y 2] := by funext i; fin_cases i <;> rfl
      rw [hy_eq, hy0, hy1, hy2]
      simp only [hf000, hf001, hf010, hf011, hf100, hf101, hf110, hf111, hw_eval]
      have h0 : (0 : ZMod 2).val = 0 := rfl
      have h1 : (1 : ZMod 2).val = 1 := rfl
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      simp only [zero_mul, one_mul, zero_add, add_zero, h11, h0, h1, pow_zero, pow_one]
      ring_nf
      simp only [hζ10, hζ9, hζ8, hζ7, hζ6, hζ5, hζ4]
      ring
  · rw [Set.eq_empty_iff_forall_notMem]
    intro f hf
    have h0 := hf 0
    rw [genWalshHadamard_def] at h0
    have hom2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    let S : ℤ := ∑ x : Fin 3 → ZMod 2, if f x = 0 then 1 else -1
    have hS : (∑ x : Fin 3 → ZMod 2, signFun f x * walshChar x 0) = (S : ℂ) := by
      dsimp only [S]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [walshChar_zero_right, mul_one, signFun_def, hom2]
      rcases zmod2_eq_zero_or_one (f x) with hx | hx
      · simp [hx]
      · simp [hx, ZMod.val_one, show (1 : ZMod 2) ≠ 0 by decide]
    rw [hS] at h0
    have hsq_c : ((S : ℂ)) ^ 2 = 8 := by
      have hsq : ((S : ℂ)) ^ 2 =
          ((((2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * signFun f 0) ^ 2 :=
        congrArg (· ^ 2) h0
      have hsign_sq : (signFun f 0) ^ 2 = 1 := by
        rw [signFun_def, hom2]
        rcases zmod2_eq_zero_or_one (f 0) with hx | hx <;> simp [hx, ZMod.val_one]
      have hr_sq : (((2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) ^ 2 = 8 := by
        have hr : ((2 : ℝ) ^ (((3 : ℕ) : ℝ) / 2)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        exact_mod_cast hr
      rw [mul_pow, hr_sq, hsign_sq, mul_one] at hsq
      exact hsq
    have hsq_z : S ^ 2 = 8 := by exact_mod_cast hsq_c
    have hle : S ≤ 3 → S ^ 2 ≠ 8 := by
      intro h
      by_cases hn : -3 ≤ S
      · interval_cases S <;> norm_num
      · nlinarith
    by_cases h3 : S ≤ 3
    · exact hle h3 hsq_z
    · nlinarith

/-! ### Subsection 6.2: Non-Existence of Affine Self-Dual Gbent Functions -/

/-- An affine generalized Boolean function in $n$ variables over $\mathbb{Z}_q$:
$$f(x) = \sum_{i = 0}^{n - 1} \lambda_i x_i + \lambda_0, \qquad
\lambda \in \mathbb{Z}_q^n,\; \lambda_0 \in \mathbb{Z}_q.$$ -/
def genAffineFun {n q : ℕ} (lam : Fin n → ZMod q) (lam₀ : ZMod q) : GenBoolFun n q :=
  fun x ↦ (∑ i : Fin n, lam i * ((x i).val : ZMod q)) + lam₀

/-- Definitional unfolding of `genAffineFun`. -/
lemma genAffineFun_def {n q : ℕ} (lam : Fin n → ZMod q) (lam₀ : ZMod q) (x : Fin n → ZMod 2) :
    genAffineFun lam lam₀ x = (∑ i : Fin n, lam i * ((x i).val : ZMod q)) + lam₀ :=
  rfl

/-- Exact product factorization of the generalized Walsh–Hadamard transform of an affine function:
$$H_f(y) = \omega_q^{\lambda_0} \prod_{i = 0}^{n - 1}
\bigl(1 + (-1)^{y_i} \omega_q^{\lambda_i}\bigr).$$ -/
theorem genWalshHadamard_genAffineFun {n q : ℕ} [NeZero q]
    (lam : Fin n → ZMod q) (lam₀ : ZMod q) (y : Fin n → ZMod 2) :
    genWalshHadamard (genAffineFun lam lam₀) y =
      omega q ^ lam₀.val *
        ∏ i : Fin n, (1 + (-1 : ℂ) ^ (y i).val * omega q ^ (lam i).val) := by
  rw [genWalshHadamard_def]
  have hterm : ∀ x : Fin n → ZMod 2,
      signFun (genAffineFun lam lam₀) x * walshChar x y =
        omega q ^ lam₀.val *
          ∏ i : Fin n,
            ((-1 : ℂ) ^ (x i * y i).val * omega q ^ (lam i * ((x i).val : ZMod q)).val) := by
    intro x
    rw [signFun_def, genAffineFun_def, omega_pow_zmod_add, walshChar_eq_prod]
    have hprod_om :
        omega q ^ (∑ i : Fin n, lam i * ((x i).val : ZMod q)).val =
          ∏ i : Fin n, omega q ^ (lam i * ((x i).val : ZMod q)).val := by
      have hind : ∀ s : Finset (Fin n),
          omega q ^ (∑ i ∈ s, lam i * ((x i).val : ZMod q)).val =
            ∏ i ∈ s, omega q ^ (lam i * ((x i).val : ZMod q)).val := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, omega_pow_zmod_add, Finset.prod_insert ha, ih]
      exact hind Finset.univ
    rw [hprod_om]
    have hrearr :
        (∏ i : Fin n, omega q ^ (lam i * ((x i).val : ZMod q)).val) * omega q ^ lam₀.val *
            (∏ i : Fin n, (-1 : ℂ) ^ (x i * y i).val) =
          omega q ^ lam₀.val *
            ((∏ i : Fin n, (-1 : ℂ) ^ (x i * y i).val) *
              (∏ i : Fin n, omega q ^ (lam i * ((x i).val : ZMod q)).val)) := by
      ring
    rw [hrearr, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [(Fintype.prod_sum (fun (i : Fin n) (b : ZMod 2) ↦
    (-1 : ℂ) ^ (b * y i).val * omega q ^ (lam i * (b.val : ZMod q)).val)).symm]
  have hs2 : ∀ g : ZMod 2 → ℂ, (∑ b : ZMod 2, g b) = g 0 + g 1 := Fin.sum_univ_two
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hs2]
  simp only [zero_mul, one_mul, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, pow_zero]

/-- Helper: no complex number $z$ of unit norm $\|z\| = 1$ satisfies $1 - z = (1 + z) z$. -/
private lemma not_unit_norm_quad_eq {z : ℂ} (hnorm : ‖z‖ = 1) :
    1 - z ≠ (1 + z) * z := by
  intro h
  have hsq : (z + 1) ^ 2 = 2 := by linear_combination -h
  have him : Complex.im ((z + 1) ^ 2) = 0 := by rw [hsq]; simp
  have hre : Complex.re ((z + 1) ^ 2) = 2 := by rw [hsq]; simp
  have hnorm_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 := Complex.normSq_eq_norm_sq z
    rw [hnorm, one_pow] at h1
    simpa [Complex.normSq_apply, sq] using h1
  have him_exp : Complex.im ((z + 1) ^ 2) = 2 * (z.re + 1) * z.im := by
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.one_re, Complex.one_im]
    ring
  have hre_exp : Complex.re ((z + 1) ^ 2) = (z.re + 1) ^ 2 - z.im ^ 2 := by
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  rw [him_exp] at him
  rw [hre_exp] at hre
  rcases mul_eq_zero.mp him with ha0 | hb0
  · have ha : z.re + 1 = 0 := (mul_eq_zero.mp ha0).resolve_left (by norm_num)
    nlinarith
  · rw [hb0] at hnorm_sq hre
    nlinarith

/-- **Subsection 6.2 Theorem**: For $n \ge 1$ and any positive $q$, no affine generalized Boolean
function $f(x) = \sum_{i=1}^n \lambda_i x_i + \lambda_0$ is self-dual gbent. -/
theorem not_isSelfDualGbent_genAffineFun {n q : ℕ} [NeZero q] (hn : 1 ≤ n)
    (lam : Fin n → ZMod q) (lam₀ : ZMod q) :
    ¬ IsSelfDualGbent (genAffineFun lam lam₀) := by
  intro hf
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  have h0 := hf 0
  have he := hf e₀
  rw [genWalshHadamard_genAffineFun] at h0 he
  let P : ℂ := ∏ i ∈ Finset.univ.erase i₀, (1 + omega q ^ (lam i).val)
  let z : ℂ := omega q ^ (lam i₀).val
  have hprod0 :
      (∏ i : Fin n, (1 + (-1 : ℂ) ^ ((0 : Fin n → ZMod 2) i).val * omega q ^ (lam i).val)) =
        (1 + z) * P := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [z]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
  have hprode :
      (∏ i : Fin n, (1 + (-1 : ℂ) ^ (e₀ i).val * omega q ^ (lam i).val)) =
        (1 - z) * P := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [e₀, z, ZMod.val_one, sub_eq_add_neg]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [e₀, Pi.single_eq_of_ne hne]
  rw [hprod0] at h0
  rw [hprode] at he
  have hval0 : signFun (genAffineFun lam lam₀) 0 = omega q ^ lam₀.val := by
    simp [signFun_def, genAffineFun_def]
  have hvale : signFun (genAffineFun lam lam₀) e₀ = omega q ^ lam₀.val * z := by
    rw [signFun_def, genAffineFun_def, Finset.sum_eq_single i₀]
    · simp [e₀, z, ZMod.val_one, add_comm, omega_pow_zmod_add]
    · intro j _ hj; simp [e₀, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hval0] at h0
  rw [hvale] at he
  -- Notice RHS of h0 is nonzero, so omega q ^ lam₀.val * P ≠ 0!
  have hrhs_ne : (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * omega q ^ lam₀.val ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact pow_ne_zero _ (omega_ne_zero q)
  have hP_ne : omega q ^ lam₀.val * P ≠ 0 := by
    intro hzero
    have : omega q ^ lam₀.val * ((1 + z) * P) = 0 := by linear_combination (1 + z) * hzero
    rw [h0] at this
    exact hrhs_ne this
  have hrel : (omega q ^ lam₀.val * P) * (1 - z) = (omega q ^ lam₀.val * P) * ((1 + z) * z) := by
    calc
      (omega q ^ lam₀.val * P) * (1 - z) = omega q ^ lam₀.val * ((1 - z) * P) := by ring
      _ = (((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (omega q ^ lam₀.val * z) := he
      _ = ((((2 : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * omega q ^ lam₀.val) * z := by ring
      _ = (omega q ^ lam₀.val * ((1 + z) * P)) * z := by rw [← h0]
      _ = (omega q ^ lam₀.val * P) * ((1 + z) * z) := by ring
  have hquad : 1 - z = (1 + z) * z := mul_left_cancel₀ hP_ne hrel
  exact not_unit_norm_quad_eq (norm_omega_pow q (lam i₀).val) hquad

/-- Companion result: for $n \ge 1$ and positive even $q$, no affine generalized Boolean function
is anti-self-dual gbent either. -/
theorem not_isAntiSelfDualGbent_genAffineFun {n q : ℕ} [NeZero q] (hn : 1 ≤ n) (heven : Even q)
    (lam : Fin n → ZMod q) (lam₀ : ZMod q) :
    ¬ IsAntiSelfDualGbent (genAffineFun lam lam₀) := by
  intro hf
  let i₀ : Fin n := ⟨0, by omega⟩
  let c₀ : Fin n → ZMod 2 := Pi.single i₀ 1
  have hc₀ : Odd (hammingNorm c₀) := by
    rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single i₀]
    · simp [c₀]
    · intro j _ hj; simp [c₀, Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsd := isSelfDualGbent_extendedOrthAction_of_odd heven (Submonoid.one_mem _) hc₀ 0 hf
  -- Note extendedOrthAction 1 c₀ 0 (genAffineFun lam lam₀) is again an affine function!
  let lam' : Fin n → ZMod q := fun i ↦
    if i = i₀ then ((q / 2 : ℕ) : ZMod q) - lam i₀ else lam i
  let lam₀' : ZMod q := lam₀ + lam i₀
  have heq : extendedOrthAction 1 c₀ 0 (genAffineFun lam lam₀) = genAffineFun lam' lam₀' := by
    funext x
    rw [extendedOrthAction_def, Matrix.one_mulVec, add_zero, genAffineFun_def, genAffineFun_def]
    have hdot : c₀ ⬝ᵥ x = x i₀ := by
      rw [dotProduct, Finset.sum_eq_single i₀]
      · simp [c₀]
      · intro j _ hj; simp [c₀, Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hdot]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have herase :
        (∑ i ∈ Finset.univ.erase i₀, lam i * (((x + c₀) i).val : ZMod q)) =
          ∑ i ∈ Finset.univ.erase i₀, lam' i * ((x i).val : ZMod q) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [c₀, lam', hne]
    rw [herase]
    have hi₀_flip : lam i₀ * (((x + c₀) i₀).val : ZMod q) =
        lam i₀ - lam i₀ * ((x i₀).val : ZMod q) := by
      simp only [Pi.add_apply, c₀, Pi.single_eq_same]
      rcases zmod2_eq_zero_or_one (x i₀) with hx | hx
      · simp [hx, ZMod.val_one]
      · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [hx, h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
          sub_self]
    rw [hi₀_flip]
    dsimp only [lam', lam₀']
    simp only [↓reduceIte]
    ring
  rw [heq] at hsd
  exact not_isSelfDualGbent_genAffineFun hn lam' lam₀' hsd

/-! ### Subsection 6.3: Self-Dual Gbent Functions Symmetric in Two Variables -/

/-- A generalized Boolean function in $n + 2$ variables symmetric with respect to its first two
variables $(z, y) \in \mathbb{F}_2^2$ (``):
$$h(z, y, x) = f(x) + (y \oplus z) g(x) + y z s(x), \qquad
f, g, s \in \mathcal{GF}_n^q.$$ -/
def twoVarSymmetricFun {n q : ℕ} (f g s : GenBoolFun n q) : GenBoolFun (2 + n) q :=
  fun w ↦
    let z := w ⟨0, by omega⟩
    let y := w ⟨1, by omega⟩
    let x : Fin n → ZMod 2 := fun j ↦ w (Fin.natAdd 2 j)
    f x + ((y + z).val : ZMod q) * g x + ((y * z).val : ZMod q) * s x

/-- Definitional unfolding of `twoVarSymmetricFun`. -/
lemma twoVarSymmetricFun_def {n q : ℕ} (f g s : GenBoolFun n q) (w : Fin (2 + n) → ZMod 2) :
    twoVarSymmetricFun f g s w =
      f (fun j ↦ w (Fin.natAdd 2 j)) +
        ((w ⟨1, by omega⟩ + w ⟨0, by omega⟩).val : ZMod q) * g (fun j ↦ w (Fin.natAdd 2 j)) +
        ((w ⟨1, by omega⟩ * w ⟨0, by omega⟩).val : ZMod q) * s (fun j ↦ w (Fin.natAdd 2 j)) :=
  rfl

/-- Equivalence of `twoVarSymmetricFun f g s` with `concatFour f (f + g) (f + g) (f + s)`. -/
lemma twoVarSymmetricFun_eq_concatFour {n q : ℕ} (f g s : GenBoolFun n q) :
    twoVarSymmetricFun f g s =
      concatFour f (fun x ↦ f x + g x) (fun x ↦ f x + g x) (fun x ↦ f x + s x) := by
  funext w
  rw [twoVarSymmetricFun_def, concatFour_def]
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_eq_zero_or_one (w ⟨0, by omega⟩) with hz | hz <;>
    rcases zmod2_eq_zero_or_one (w ⟨1, by omega⟩) with hy | hy <;>
    rw [hz, hy]
  · simp
  · simp [ZMod.val_one]
  · simp [h01, ZMod.val_one]
  · simp [h01, h11, ZMod.val_one]

/-- **Subsection 6.3 Theorem (unconditional sharp form)**:
For even $q \ge 2$ and any $f, g, s \in \mathcal{GF}_n^q$, the two-variable-symmetric function
$h(z, y, x) = f(x) + (y \oplus z) g(x) + y z s(x)$ is self-dual gbent if and only if $f$ is
regular gbent with dual $\widetilde{f}$ satisfying
$g(x) = \widetilde{f}(x) + ((q - 1 : \mathbb{N}) : \mathbb{Z}_q) \cdot f(x)$ and
$s(x) = (q / 2 : \mathbb{Z}_q)$ for all $x \in \mathbb{F}_2^n$. -/
theorem isSelfDualGbent_twoVarSymmetricFun_iff {n q : ℕ} [NeZero q] (heven : Even q)
    (f g s : GenBoolFun n q) :
    IsSelfDualGbent (twoVarSymmetricFun f g s) ↔
      ∃ fDual : GenBoolFun n q,
        IsDualGbent f fDual ∧
        (∀ x : Fin n → ZMod 2, g x = fDual x + ((q - 1 : ℕ) : ZMod q) * f x) ∧
        (∀ x : Fin n → ZMod 2, s x = ((q / 2 : ℕ) : ZMod q)) := by
  have hq1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have hq : 1 ≤ q := NeZero.one_le
    have h1 : ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hq, ZMod.natCast_self]
    rw [Nat.cast_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [twoVarSymmetricFun_eq_concatFour]
  constructor
  · intro hh
    rw [isSelfDualGbent_iff_normHadamard, signFun_concatFour, normHadamard_concatFourVec] at hh
    -- Extract the middle and outer block equations via splitTwoEquiv n:
    have h01 : ∀ y : Fin n → ZMod 2,
        (1 / 2 : ℂ) * (normHadamard (signFun f) y - normHadamard (signFun (fun x ↦ f x + s x)) y) =
          signFun (fun x ↦ f x + g x) y := by
      intro y
      have hy := congrFun hh (splitTwoEquiv n ((0, 1), y))
      have h10ne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [concatFourVec_split, h10ne, ↓reduceIte] at hy
      linear_combination hy
    -- Apply normHadamard to both sides of 2 * signFun (f+g) = H f - H (f+s):
    let D : (Fin n → ZMod 2) → ℂ := signFun f - signFun (fun x ↦ f x + s x)
    have hHD : normHadamard D = (2 : ℂ) • signFun (fun x ↦ f x + g x) := by
      have hsub : D = signFun f + (-1 : ℂ) • signFun (fun x ↦ f x + s x) := by
        funext x; simp [D, sub_eq_add_neg]
      have h1 : normHadamard D =
          normHadamard (signFun f) + (-1 : ℂ) • normHadamard (signFun (fun x ↦ f x + s x)) := by
        rw [hsub, normHadamard_add, normHadamard_smul]
      funext y
      rw [h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination 2 * h01 y
    -- By Parseval: ∑ x ‖D x‖^2 = ∑ y ‖(H D) y‖^2 = 4 * 2^n!
    have hparseval := normHadamard_parseval D
    rw [hHD] at hparseval
    have hrhs_norm : (∑ y : Fin n → ZMod 2, ‖((2 : ℂ) • signFun (fun x ↦ f x + g x)) y‖ ^ 2) =
        ∑ _ : Fin n → ZMod 2, (4 : ℝ) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_signFun]
      norm_num
    rw [hrhs_norm] at hparseval
    -- Yet for EVERY x, ‖D x‖ ≤ ‖signFun f x‖ + ‖signFun (f+s) x‖ = 2, so ‖D x‖^2 ≤ 4!
    have hle4 : ∀ x : Fin n → ZMod 2, ‖D x‖ ^ 2 ≤ 4 := by
      intro x
      have htri : ‖D x‖ ≤ 2 := by
        calc
          ‖D x‖ = ‖signFun f x - signFun (fun z ↦ f z + s z) x‖ := rfl
          _ ≤ ‖signFun f x‖ + ‖signFun (fun z ↦ f z + s z) x‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_signFun, norm_signFun]; norm_num
      have hnn : 0 ≤ ‖D x‖ := norm_nonneg _
      nlinarith
    -- Since ∑ x (4 - ‖D x‖^2) = 0 with each term ≥ 0, ‖D x‖^2 = 4 for every x!
    have heq4 : ∀ x : Fin n → ZMod 2, ‖D x‖ ^ 2 = 4 := by
      intro x
      have hsum_zero : (∑ z : Fin n → ZMod 2, (4 - ‖D z‖ ^ 2)) = 0 := by
        rw [Finset.sum_sub_distrib, hparseval, sub_self]
      have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sub_nonneg.mpr (hle4 z)).mp
        hsum_zero x (Finset.mem_univ x)
      linarith
    -- Parallelogram law at each x: ‖F(x) + FS(x)‖^2 + ‖D x‖^2 = 4 => F(x) + FS(x) = 0!
    have hs_eq : ∀ x : Fin n → ZMod 2, s x = ((q / 2 : ℕ) : ZMod q) := by
      intro x
      set u := signFun f x
      set v := signFun (fun z ↦ f z + s z) x
      have hu : ‖u‖ ^ 2 = 1 := by simp [u]
      have hv : ‖v‖ ^ 2 = 1 := by simp [v]
      have hd : ‖u - v‖ ^ 2 = 4 := heq4 x
      have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        have hc : (‖u + v‖ ^ 2 : ℂ) + (‖u - v‖ ^ 2 : ℂ) =
            2 * ((‖u‖ ^ 2 : ℂ) + (‖v‖ ^ 2 : ℂ)) := by
          simp_rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
            map_add, map_sub]
          ring
        exact_mod_cast hc
      have hsum0 : ‖u + v‖ ^ 2 = 0 := by linarith
      have huv : v = -u := by
        have h1 : u + v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0)
        linear_combination h1
      -- Since v = omega^(f x + s x) and -u = omega^(f x + q/2), injectivity gives s x = q/2!
      have hv_om : v = omega q ^ (f x + s x).val := rfl
      have hu_om : -u = omega q ^ (f x + ((q / 2 : ℕ) : ZMod q)).val :=
        (omega_pow_add_half heven (f x)).symm
      rw [hv_om, hu_om] at huv
      exact add_left_cancel (omega_pow_zmod_inj huv)
    -- Now s x = q/2 gives signFun (f + s) = -signFun f, so H f = signFun (f + g):
    let fDual : GenBoolFun n q := fun x ↦ f x + g x
    have hdual : IsDualGbent f fDual := by
      rw [isDualGbent_iff_normHadamard]
      have hfs : signFun (fun x ↦ f x + s x) = -signFun f := by
        funext x
        rw [signFun_def, hs_eq x, omega_pow_add_half heven, Pi.neg_apply, signFun_def]
      have hHneg : normHadamard (signFun (fun x ↦ f x + s x)) = -normHadamard (signFun f) := by
        rw [hfs]
        have : -signFun f = (-1 : ℂ) • signFun f := by
          funext x; rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
        rw [this, normHadamard_smul]
        funext y; rw [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_one_mul]
      funext y
      have hy := h01 y
      rw [hHneg] at hy
      simp only [Pi.neg_apply] at hy
      dsimp only [fDual]
      linear_combination hy
    refine ⟨fDual, hdual, fun x ↦ ?_, hs_eq⟩
    rw [hq1]
    dsimp only [fDual]
    ring
  · rintro ⟨fDual, hdual, hg_eq, hs_eq⟩
    have hfg : (fun x ↦ f x + g x) = fDual := by
      funext x; rw [hg_eq x, hq1]; ring
    have hfs : (fun x ↦ f x + s x) = fun x ↦ f x + ((q / 2 : ℕ) : ZMod q) := by
      funext x; rw [hs_eq x]
    rw [hfg, hfs]
    exact isSelfDualGbent_iterative_one heven hdual

end Papers.arxiv_2107_13538
