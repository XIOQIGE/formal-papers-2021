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

public import Papers.arxiv_2106_14034.ThetaFunctions

/-!
# General Alternate Circular Summation Formula for Jacobi Theta Functions

This module formalizes the general alternate circular summation formula for $\theta_3$, its
quasi-periodic rescaled formulation, its parity specializations, its single-factor specialization,
and a concrete non-degenerate intended-domain witness from Jun-Ming Zhu, *An alternate circular
summation formula of theta functions and its applications* (`arXiv:2106.14034v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.«arxiv-2106.14034».altCircularCoeff`, `Papers.«arxiv-2106.14034».altCircularCoeffZero`:
  the constrained lattice-hyperplane theta series $H_{m,n}(y_1, \dots, y_n \mid \tau)$ and its
  zero-shift specialization $H_{m,n}(\tau) = H_{m,n}(0, \dots, 0 \mid \tau)$, with norm summability,
  series summability, and unconstrained indicator `tsum` representation.
- `Papers.«arxiv-2106.14034».theta3_alt_circular_sum`: the main alternate circular summation
  identity expressing
  $\sum_{k=0}^{mn-1} (-1)^k \prod_{j=1}^n \theta_3(z + y_j + k\pi/(mn) \mid \tau)$ as
  $H_{m,n}(y_1, \dots, y_n \mid \tau)\,\theta_2(mnz \mid m^2 n \tau)$ for positive $m, n$ with
  $mn$ even, $\sum_j y_j = 0$, and $\mathrm{Im}\,\tau > 0$.
- `Papers.«arxiv-2106.14034».rescaledAltSum`, `Papers.«arxiv-2106.14034».rescaledAltSum_add_pi`,
  `Papers.«arxiv-2106.14034».rescaledAltSum_add_pi_mul_tau`,
  `Papers.«arxiv-2106.14034».rescaledAltSum_eq`: the rescaled auxiliary sum $g(z)$, its period and
  quasi-period shift laws under $z \mapsto z + \pi$ and $z \mapsto z + \pi\tau$, and its
  factorization $g(z) = H_{m,n}(y \mid \tau / (m^2 n))\,\theta_2(z \mid \tau)$.
- `Papers.«arxiv-2106.14034».theta3_alt_circular_sum_two_mul_left`,
  `Papers.«arxiv-2106.14034».theta3_alt_circular_sum_two_mul_right`: the even-first-parameter and
  even-factor-count specializations of the alternate circular summation formula.
- `Papers.«arxiv-2106.14034».theta3_alt_circular_sum_single`: the single-factor alternate summation
  formula
  $\sum_{k=0}^{2m-1} (-1)^k \theta_3(z + k\pi/(2m) \mid \tau) = 2m\,\theta_2(2mz \mid 4m^2\tau)$
  for positive integers $m$.
- `Papers.«arxiv-2106.14034».theta3_alt_circular_sum_witness`: concrete non-vacuity witness at
  $m = 2$, $n = 2$, $y = (\pi/6, -\pi/6)$, $\tau = i$, $z = 0$ where both sides are equal and
  strictly nonzero.

## Source correspondence

- `main.tex`, Section 1: lines 259--265 (`\label{boona}`,
  `\eqref{boon2}`, `theta3_alt_circular_sum_single`), lines 269--289 (`\label{fund}`,
  `\eqref{alter}`, `\eqref{coe}`, `altCircularCoeff`, `altCircularCoeffZero`,
  `theta3_alt_circular_sum`).
- `main.tex`, Section 2: lines 346--398 (`rescaledAltSum`,
  `rescaledAltSum_add_pi`, `rescaledAltSum_add_pi_mul_tau`, `\eqref{con}`, `rescaledAltSum_eq`),
  lines 450--475 (`\eqref{alter1}`, `theta3_alt_circular_sum_two_mul_left`, `\eqref{alter2}`,
  `theta3_alt_circular_sum_two_mul_right`).
- `main.tex`, Section 3: lines 481--483 (deduction of `\label{boona}`
  from `\eqref{alter1}` at $n = 1$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14034

/-! ### 1. Alternate Circular Summation Coefficient $H_{m,n}(y_1, \dots, y_n \mid \tau)$ -/

/-- Multilinear norm summability and product-of-series factorization on
$\mathrm{Fin}\,n \to \mathbb{Z}$. -/
private lemma summable_norm_and_tsum_prod_fin_int :
    ∀ (n : ℕ) (f : Fin n → ℤ → ℂ), (∀ j, Summable fun x : ℤ ↦ ‖f j x‖) →
      (Summable fun s : Fin n → ℤ ↦ ‖∏ j : Fin n, f j (s j)‖) ∧
        (∑' s : Fin n → ℤ, ∏ j : Fin n, f j (s j)) = ∏ j : Fin n, ∑' x : ℤ, f j x
  | 0, f, _ => by
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    simp
  | n + 1, f, hf => by
    obtain ⟨hsum_tail, htsum_tail⟩ :=
      summable_norm_and_tsum_prod_fin_int n (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    have h0 : Summable fun x : ℤ ↦ ‖f 0 x‖ := hf 0
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    have hprod_eq : ∀ p : ℤ × (Fin n → ℤ),
        (∏ j : Fin (n + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := fun p ↦ by
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv]
    have hpair_norm : Summable fun p : ℤ × (Fin n → ℤ) ↦ ‖∏ j : Fin (n + 1), f j (e p j)‖ := by
      have hm := summable_mul_of_summable_norm (f := fun x : ℤ ↦ ‖f 0 x‖)
        (g := fun s : Fin n → ℤ ↦ ‖∏ j : Fin n, f j.succ (s j)‖)
        (by simpa using h0) (by simpa using hsum_tail)
      exact hm.congr fun p ↦ by rw [hprod_eq p, norm_mul]
    refine ⟨e.summable_iff.mp hpair_norm, ?_⟩
    rw [← e.tsum_eq, tsum_congr hprod_eq, ← tsum_mul_tsum_of_summable_norm h0 hsum_tail,
      htsum_tail, Fin.prod_univ_succ (fun j : Fin (n + 1) ↦ ∑' x : ℤ, f j x)]

private lemma prod_theta3_term_eq {n : ℕ} (w : Fin n → ℂ) (τ : ℂ) (s : Fin n → ℤ) :
    (∏ j : Fin n,
        (nomePow τ ((s j : ℂ) ^ 2 / 2) * Complex.exp (2 * (s j : ℂ) * Complex.I * w j))) =
      nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * w j) := by
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ j : Fin n, nomePow τ ((s j : ℂ) ^ 2 / 2)) =
      nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) := by
    simp_rw [nomePow_def]
    rw [← Complex.exp_sum, Finset.sum_div]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : (∏ j : Fin n, Complex.exp (2 * (s j : ℂ) * Complex.I * w j)) =
      Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * w j) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2]

/-- The alternate circular summation coefficient
$H_{m,n}(y_1, \dots, y_n \mid \tau) = mn q^{-m^2 n / 8}
\sum_{s_1 + \dots + s_n = \lfloor mn / 2 \rfloor}
q^{(s_1^2 + \dots + s_n^2)/2} e^{2i(s_1 y_1 + \dots + s_n y_n)}$. -/
noncomputable def altCircularCoeff (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) : ℂ :=
  (m * n : ℂ) * nomePow τ (-((m : ℂ) ^ 2 * n / 8)) *
    ∑' s : {s : Fin n → ℤ // ∑ j, s j = ((m * n : ℕ) : ℤ) / 2},
      nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s.1 j : ℂ) * y j)

/-- Zero-shift specialization $H_{m,n}(\tau) = H_{m,n}(0, \dots, 0 \mid \tau)$ of the alternate
circular summation coefficient. -/
noncomputable def altCircularCoeffZero (m n : ℕ) (τ : ℂ) : ℂ :=
  altCircularCoeff m n 0 τ

/-- Defining hyperplane lattice series formula for `altCircularCoeff`. -/
theorem altCircularCoeff_def (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) :
    altCircularCoeff m n y τ =
      (m * n : ℂ) * nomePow τ (-((m : ℂ) ^ 2 * n / 8)) *
        ∑' s : {s : Fin n → ℤ // ∑ j, s j = ((m * n : ℕ) : ℤ) / 2},
          nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) *
            Complex.exp (2 * Complex.I * ∑ j, (s.1 j : ℂ) * y j) := rfl

/-- Defining formula `altCircularCoeffZero m n τ = altCircularCoeff m n 0 τ`. -/
theorem altCircularCoeffZero_def (m n : ℕ) (τ : ℂ) :
    altCircularCoeffZero m n τ = altCircularCoeff m n 0 τ := rfl

/-- Evaluating `altCircularCoeff` at the zero shift vector $y = 0$ gives `altCircularCoeffZero`. -/
@[simp, grind =] theorem altCircularCoeff_zero_shift (m n : ℕ) (τ : ℂ) :
    altCircularCoeff m n 0 τ = altCircularCoeffZero m n τ := rfl

/-- Explicit hyperplane lattice series formula for `altCircularCoeffZero`. -/
theorem altCircularCoeffZero_eq_tsum (m n : ℕ) (τ : ℂ) :
    altCircularCoeffZero m n τ =
      (m * n : ℂ) * nomePow τ (-((m : ℂ) ^ 2 * n / 8)) *
        ∑' s : {s : Fin n → ℤ // ∑ j, s j = ((m * n : ℕ) : ℤ) / 2},
          nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) := by
  simp [altCircularCoeffZero_def, altCircularCoeff_def]

/-- Norm summability of the hyperplane lattice series defining `altCircularCoeff` for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_norm_altCircularCoeff_series (m n : ℕ) (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun s : {s : Fin n → ℤ // ∑ j, s j = ((m * n : ℕ) : ℤ) / 2} ↦
      ‖nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s.1 j : ℂ) * y j)‖ := by
  have huniv : Summable fun s : Fin n → ℤ ↦
      ‖nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * y j)‖ :=
    (summable_norm_and_tsum_prod_fin_int n
      (fun j x ↦ nomePow τ ((x : ℂ) ^ 2 / 2) * Complex.exp (2 * (x : ℂ) * Complex.I * y j))
      (fun j ↦ summable_norm_theta3_series hτ (y j))).1.congr fun s ↦
        congrArg norm (prod_theta3_term_eq y τ s)
  exact huniv.subtype fun s ↦ ∑ j, s j = ((m * n : ℕ) : ℤ) / 2

/-- Summability of the hyperplane lattice series defining `altCircularCoeff` for
$\mathrm{Im}\,\tau > 0$. -/
theorem summable_altCircularCoeff_series (m n : ℕ) (y : Fin n → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun s : {s : Fin n → ℤ // ∑ j, s j = ((m * n : ℕ) : ℤ) / 2} ↦
      nomePow τ ((∑ j, (s.1 j : ℂ) ^ 2) / 2) *
        Complex.exp (2 * Complex.I * ∑ j, (s.1 j : ℂ) * y j) :=
  (summable_norm_altCircularCoeff_series m n y hτ).of_norm

/-- Unconstrained indicator `tsum` representation of `altCircularCoeff` over
$\mathrm{Fin}\,n \to \mathbb{Z}$. -/
theorem altCircularCoeff_eq_tsum_ite (m n : ℕ) (y : Fin n → ℂ) (τ : ℂ) :
    altCircularCoeff m n y τ =
      (m * n : ℂ) * nomePow τ (-((m : ℂ) ^ 2 * n / 8)) *
        ∑' s : Fin n → ℤ,
          if ∑ j, s j = ((m * n : ℕ) : ℤ) / 2 then
            nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
              Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * y j)
          else 0 := by
  rw [altCircularCoeff_def]
  congr 1
  have h := tsum_subtype {s : Fin n → ℤ | ∑ j, s j = ((m * n : ℕ) : ℤ) / 2}
    (fun s : Fin n → ℤ ↦ nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * y j))
  refine h.trans (tsum_congr fun s ↦ ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-! ### 2. Direct Proof of the Main Alternate Circular Summation Formula -/

/-- Alternating roots-of-unity orthogonality over $\mathrm{range}\,N$ for positive even $N$. -/
private lemma sum_neg_one_pow_mul_exp_eq {N : ℕ} (hN : 0 < N) (hEven : Even N) (S : ℤ) :
    (∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * k * S / N)) =
      if (N : ℤ) ∣ (S - (N : ℤ) / 2) then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2M : 2 * ((N : ℤ) / 2) = (N : ℤ) := by
    obtain ⟨r, hr⟩ := hEven
    omega
  have h2Mc : (2 : ℂ) * (((N : ℤ) / 2 : ℤ) : ℂ) = (N : ℂ) := by exact_mod_cast h2M
  let d : ℤ := S - (N : ℤ) / 2
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / N)
  have hterm : ∀ k : ℕ,
      (-1 : ℂ) ^ k * Complex.exp (2 * Real.pi * Complex.I * k * S / N) = ω ^ k := fun k ↦ by
    have hneg1 : (-1 : ℂ) ^ k = Complex.exp (-(k : ℂ) * (Real.pi * Complex.I)) := by
      have h1 : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [← h1, ← Complex.exp_nat_mul]
      congr 1; ring
    rw [hneg1, ← Complex.exp_add, show ω ^ k =
      Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / N)) by
        rw [Complex.exp_nat_mul]]
    congr 1
    simp only [d, Int.cast_sub]
    field_simp [hNc]
    rw [← h2Mc]
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨l, hl⟩ := hdvd
    have hω : ω = 1 := by
      refine Complex.exp_eq_one_iff.mpr ⟨l, ?_⟩
      change 2 * (Real.pi : ℂ) * Complex.I * (((S - (N : ℤ) / 2 : ℤ) : ℂ)) / N = _
      rw [hl, Int.cast_mul, Int.cast_natCast]
      field_simp [hNc]
    simp [hω]
  · have hω1 : ω ≠ 1 := by
      intro hω
      obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.mp hω
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have heq : (d : ℂ) = (((N : ℤ) * l : ℤ) : ℂ) := by
        have hl' : (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / N) =
            (2 * (Real.pi : ℂ) * Complex.I) * (l : ℂ) := by
          linear_combination hl
        have hdiv := mul_left_cancel₀ h2piI hl'
        rw [div_eq_iff hNc] at hdiv
        push_cast
        linear_combination hdiv
      exact hdvd ⟨l, Int.cast_injective heq⟩
    have hωN : ω ^ N = 1 := by
      rw [show ω ^ N = Complex.exp ((N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / N)) by
        rw [Complex.exp_nat_mul]]
      refine Complex.exp_eq_one_iff.mpr ⟨d, ?_⟩
      field_simp [hNc]
    rw [geom_sum_eq hω1, hωN, sub_self, zero_div]

/-- Lattice-coset decomposition bijection $(u, l) \mapsto u + l m \mathbf{1}$ between
$\{u : \mathrm{Fin}\,n \to \mathbb{Z} \mid \sum_j u_j = \lfloor mn/2 \rfloor\} \times \mathbb{Z}$
and $\{s : \mathrm{Fin}\,n \to \mathbb{Z} \mid mn \mid (\sum_j s_j - \lfloor mn/2 \rfloor)\}$. -/
private def altSumSplitEquiv {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ({u : Fin n → ℤ // ∑ j, u j = ((m * n : ℕ) : ℤ) / 2} × ℤ) ≃
      {s : Fin n → ℤ // ((m * n : ℕ) : ℤ) ∣ (∑ j, s j - ((m * n : ℕ) : ℤ) / 2)} where
  toFun p :=
    ⟨fun j ↦ p.1.1 j + p.2 * (m : ℤ), p.2, by
      rw [Finset.sum_add_distrib, p.1.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring⟩
  invFun s :=
    let l : ℤ := (∑ i, s.1 i - ((m * n : ℕ) : ℤ) / 2) / ((m * n : ℕ) : ℤ)
    (⟨fun j ↦ s.1 j - l * (m : ℤ), by
        dsimp only
        have hl : ((m * n : ℕ) : ℤ) * l = ∑ i, s.1 i - ((m * n : ℕ) : ℤ) / 2 :=
          Int.mul_ediv_cancel' s.2
        have hsum : (∑ j : Fin n, (s.1 j - l * (m : ℤ))) =
            (∑ j : Fin n, s.1 j) - ((m * n : ℕ) : ℤ) * l := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; ring
        linarith⟩,
      l)
  left_inv p := by
    have hmn_pos : (0 : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hm hn
    have hsum : (∑ i : Fin n, (p.1.1 i + p.2 * (m : ℤ))) - ((m * n : ℕ) : ℤ) / 2 =
        ((m * n : ℕ) : ℤ) * p.2 := by
      rw [Finset.sum_add_distrib, p.1.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hl : ((∑ i : Fin n, (p.1.1 i + p.2 * (m : ℤ))) - ((m * n : ℕ) : ℤ) / 2) /
        ((m * n : ℕ) : ℤ) = p.2 := by
      rw [hsum, Int.mul_ediv_cancel_left _ hmn_pos.ne']
    ext j
    · dsimp only
      rw [hl, add_sub_cancel_right]
    · exact hl
  right_inv s := Subtype.ext (funext fun _ ↦ sub_add_cancel _ _)

/-- General alternate circular summation formula for $\theta_3$: for positive integers $m, n$ with
$mn$ even, shifts $y_1, \dots, y_n \in \mathbb{C}$ satisfying $\sum_{j=1}^n y_j = 0$, and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{mn-1} (-1)^k \prod_{j=1}^n \theta_3(z + y_j + k\pi/(mn) \mid \tau)
= H_{m,n}(y_1, \dots, y_n \mid \tau)\,\theta_2(mnz \mid m^2 n \tau)$. -/
theorem theta3_alt_circular_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Even (m * n))
    {y : Fin n → ℂ} (hy : ∑ j, y j = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range (m * n),
        (-1 : ℂ) ^ k * ∏ j : Fin n, theta3 (z + y j + k * Real.pi / (m * n)) τ) =
      altCircularCoeff m n y τ * theta2 (m * n * z) ((m : ℂ) ^ 2 * n * τ) := by
  have hN : 0 < m * n := Nat.mul_pos hm hn
  have hNc : ((m * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2M : 2 * (((m * n : ℕ) : ℤ) / 2) = ((m * n : ℕ) : ℤ) := by
    obtain ⟨r, hr⟩ := hmn
    omega
  have h2Mc : (2 : ℂ) * ((((m * n : ℕ) : ℤ) / 2 : ℤ) : ℂ) = (m : ℂ) * (n : ℂ) := by
    have h : (2 : ℂ) * ((((m * n : ℕ) : ℤ) / 2 : ℤ) : ℂ) = ((m * n : ℕ) : ℂ) := by
      exact_mod_cast h2M
    simpa [Nat.cast_mul] using h
  let A : (Fin n → ℤ) → ℂ := fun s ↦
    nomePow τ ((∑ j, (s j : ℂ) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * y j + 2 * Complex.I * z * ∑ j, (s j : ℂ))
  have hprod_k : ∀ k : ℕ,
      (-1 : ℂ) ^ k * (∏ j : Fin n, theta3 (z + y j + k * Real.pi / (m * n)) τ) =
        ∑' s : Fin n → ℤ,
          A s * ((-1 : ℂ) ^ k *
            Complex.exp (2 * Real.pi * Complex.I * k * ((∑ j, s j : ℤ) : ℂ) / (m * n : ℕ))) := by
    intro k
    have htsum := (summable_norm_and_tsum_prod_fin_int n
      (fun j x ↦ nomePow τ ((x : ℂ) ^ 2 / 2) *
        Complex.exp (2 * (x : ℂ) * Complex.I * (z + y j + k * Real.pi / (m * n))))
      (fun j ↦ summable_norm_theta3_series hτ _)).2
    simp_rw [← theta3_def] at htsum
    rw [← htsum, ← tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    rw [prod_theta3_term_eq]
    have hexp : Complex.exp (2 * Complex.I *
          ∑ j : Fin n, (s j : ℂ) * (z + y j + k * Real.pi / (m * n))) =
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * y j + 2 * Complex.I * z * ∑ j, (s j : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * k * ((∑ j, s j : ℤ) : ℂ) / (m * n : ℕ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      have hlin : (∑ j : Fin n, (s j : ℂ) * (z + y j + (k : ℂ) * Real.pi / ((m : ℂ) * n))) =
          z * (∑ j : Fin n, (s j : ℂ)) + (∑ j : Fin n, (s j : ℂ) * y j) +
            ((k : ℂ) * Real.pi / ((m : ℂ) * n)) * (∑ j : Fin n, (s j : ℂ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hlin]
      ring
    simp only [A]
    rw [hexp]
    ring
  have hsum_k : ∀ k : ℕ, Summable fun s : Fin n → ℤ ↦
      A s * ((-1 : ℂ) ^ k *
        Complex.exp (2 * Real.pi * Complex.I * k * ((∑ j, s j : ℤ) : ℂ) / (m * n : ℕ))) := by
    intro k
    have hn_prod := (summable_norm_and_tsum_prod_fin_int n
      (fun j x ↦ nomePow τ ((x : ℂ) ^ 2 / 2) *
        Complex.exp (2 * (x : ℂ) * Complex.I * (z + y j + k * Real.pi / (m * n))))
      (fun j ↦ summable_norm_theta3_series hτ _)).1.of_norm.mul_left ((-1 : ℂ) ^ k)
    refine hn_prod.congr fun s ↦ ?_
    rw [prod_theta3_term_eq]
    have hexp : Complex.exp (2 * Complex.I *
          ∑ j : Fin n, (s j : ℂ) * (z + y j + k * Real.pi / (m * n))) =
        Complex.exp (2 * Complex.I * ∑ j, (s j : ℂ) * y j + 2 * Complex.I * z * ∑ j, (s j : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * k * ((∑ j, s j : ℤ) : ℂ) / (m * n : ℕ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      have hlin : (∑ j : Fin n, (s j : ℂ) * (z + y j + (k : ℂ) * Real.pi / ((m : ℂ) * n))) =
          z * (∑ j : Fin n, (s j : ℂ)) + (∑ j : Fin n, (s j : ℂ) * y j) +
            ((k : ℂ) * Real.pi / ((m : ℂ) * n)) * (∑ j : Fin n, (s j : ℂ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      rw [hlin]
      ring
    simp only [A]
    rw [hexp]
    ring
  simp_rw [hprod_k]
  rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_k k)]
  have horth : ∀ s : Fin n → ℤ,
      (∑ k ∈ Finset.range (m * n),
          A s * ((-1 : ℂ) ^ k *
            Complex.exp (2 * Real.pi * Complex.I * k * ((∑ j, s j : ℤ) : ℂ) / (m * n : ℕ)))) =
        Set.indicator {s : Fin n → ℤ | ((m * n : ℕ) : ℤ) ∣ (∑ j, s j - ((m * n : ℕ) : ℤ) / 2)}
          (fun s ↦ ((m * n : ℕ) : ℂ) * A s) s := fun s ↦ by
    rw [← Finset.mul_sum, sum_neg_one_pow_mul_exp_eq hN hmn (∑ j, s j)]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring
  simp_rw [horth]
  rw [← tsum_subtype {s : Fin n → ℤ | ((m * n : ℕ) : ℤ) ∣ (∑ j, s j - ((m * n : ℕ) : ℤ) / 2)}
    (fun s ↦ ((m * n : ℕ) : ℂ) * A s)]
  change (∑' x : {s : Fin n → ℤ // ((m * n : ℕ) : ℤ) ∣ (∑ j, s j - ((m * n : ℕ) : ℤ) / 2)},
      ((m * n : ℕ) : ℂ) * A x.1) = _
  rw [← (altSumSplitEquiv hm hn).tsum_eq]
  let τ' : ℂ := (m : ℂ) ^ 2 * n * τ
  have hτ' : 0 < τ'.im := by
    have hpos : (0 : ℝ) < (m : ℝ) ^ 2 * (n : ℝ) := by positivity
    have hcast : τ' = (((m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) * τ := by
      simp only [τ']; push_cast; ring
    rw [hcast, Complex.im_ofReal_mul]
    exact mul_pos hpos hτ
  have hsplit_term : ∀ p : {u : Fin n → ℤ // ∑ j, u j = ((m * n : ℕ) : ℤ) / 2} × ℤ,
      ((m * n : ℕ) : ℂ) * A ((altSumSplitEquiv hm hn p).1) =
        ((m * n : ℂ) * nomePow τ (-((m : ℂ) ^ 2 * n / 8)) * nomePow τ' (1 / 8)) *
          ((nomePow τ ((∑ j, (p.1.1 j : ℂ) ^ 2) / 2) *
              Complex.exp (2 * Complex.I * ∑ j, (p.1.1 j : ℂ) * y j)) *
            (nomePow τ' ((p.2 : ℂ) * ((p.2 : ℂ) + 1) / 2) *
              Complex.exp ((2 * (p.2 : ℂ) + 1) * Complex.I * (m * n * z)))) := by
    intro ⟨u, l⟩
    have hu_sum : (∑ j : Fin n, (u.1 j : ℂ)) = ((((m * n : ℕ) : ℤ) / 2 : ℤ) : ℂ) := by
      exact_mod_cast u.2
    have hs_sum : (∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ))) =
        ((((m * n : ℕ) : ℤ) / 2 : ℤ) : ℂ) + (l : ℂ) * (m : ℂ) * (n : ℂ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [Finset.sum_add_distrib, hu_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    have hs_y : (∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ)) * y j) =
        ∑ j : Fin n, (u.1 j : ℂ) * y j := by
      push_cast
      have hlin : (∑ j : Fin n, ((u.1 j : ℂ) + (l : ℂ) * m) * y j) =
          (∑ j : Fin n, (u.1 j : ℂ) * y j) + (l : ℂ) * m * ∑ j : Fin n, y j := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hy, mul_zero, add_zero]
    have hs_sq : (∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ)) ^ 2) / 2 =
        -((m : ℂ) ^ 2 * n / 8) + (∑ j : Fin n, (u.1 j : ℂ) ^ 2) / 2 +
          ((m : ℂ) ^ 2 * n) * (1 / 8 + (l : ℂ) * ((l : ℂ) + 1) / 2) := by
      push_cast
      have hexpand : (∑ j : Fin n, ((u.1 j : ℂ) + (l : ℂ) * m) ^ 2) =
          (∑ j : Fin n, (u.1 j : ℂ) ^ 2) + 2 * (l : ℂ) * m * (∑ j : Fin n, (u.1 j : ℂ)) +
            (n : ℂ) * ((l : ℂ) * m) ^ 2 := by
        have hpt : ∀ j : Fin n, ((u.1 j : ℂ) + (l : ℂ) * m) ^ 2 =
            (u.1 j : ℂ) ^ 2 + 2 * (l : ℂ) * m * (u.1 j : ℂ) + ((l : ℂ) * m) ^ 2 :=
          fun _ ↦ by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
      rw [hexpand, hu_sum]
      linear_combination (l : ℂ) * (m : ℂ) * h2Mc / 2
    have hexp_z : 2 * Complex.I * z * (∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ))) =
        (2 * (l : ℂ) + 1) * Complex.I * (m * n * z) := by
      rw [hs_sum]
      linear_combination Complex.I * z * h2Mc
    change ((m * n : ℕ) : ℂ) * (nomePow τ
        ((∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ)) ^ 2) / 2) *
      Complex.exp (2 * Complex.I * (∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ)) * y j) +
        2 * Complex.I * z * ∑ j : Fin n, (((u.1 j + l * (m : ℤ) : ℤ) : ℂ)))) = _
    rw [hs_sq, hs_y, hexp_z, nomePow_add, nomePow_add, Complex.exp_add,
      ← nomePow_mul_left ((m : ℂ) ^ 2 * n) τ, nomePow_add]
    simp only [τ', Nat.cast_mul]
    ring
  simp_rw [hsplit_term, tsum_mul_left,
    ← tsum_mul_tsum_of_summable_norm (summable_norm_altCircularCoeff_series m n y hτ)
      (summable_norm_theta2_series hτ' (m * n * z)),
    altCircularCoeff_def, theta2_def]
  simp only [τ']
  ring

/-! ### 3. Auxiliary Rescaled Sum $g(z)$ and Quasi-Periodicity -/

private lemma theta3_add_nat_mul_pi_mul_tau (w τ : ℂ) (m : ℕ) :
    theta3 (w + (m : ℂ) * (Real.pi * τ)) τ =
      nomePow τ (-((m : ℂ) ^ 2 / 2)) *
        Complex.exp (-2 * Complex.I * (m : ℂ) * w) * theta3 w τ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one,
      show w + ((m : ℂ) + 1) * (Real.pi * τ) =
        (w + (m : ℂ) * (Real.pi * τ)) + Real.pi * τ by ring,
      theta3_add_pi_mul_tau, ih]
    have hfac : nomePow τ (-1 / 2) *
          Complex.exp (-2 * Complex.I * (w + (m : ℂ) * (Real.pi * τ))) *
          (nomePow τ (-((m : ℂ) ^ 2 / 2)) * Complex.exp (-2 * Complex.I * (m : ℂ) * w)) =
        nomePow τ (-(((m : ℂ) + 1) ^ 2 / 2)) *
          Complex.exp (-2 * Complex.I * ((m : ℂ) + 1) * w) := by
      simp only [nomePow_def]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    rw [← mul_assoc, hfac]

/-- Rescaled alternate circular sum
$g(z) = \sum_{k=0}^{mn-1} (-1)^k \prod_{j=1}^n
\theta_3(z/(mn) + y_j + k\pi/(mn) \mid \tau/(m^2 n))$. -/
noncomputable def rescaledAltSum (m n : ℕ) (y : Fin n → ℂ) (τ z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m * n),
    (-1 : ℂ) ^ k *
      ∏ j : Fin n, theta3 (z / (m * n) + y j + k * Real.pi / (m * n)) (τ / ((m : ℂ) ^ 2 * n))

/-- Defining finite-sum formula for `rescaledAltSum`. -/
theorem rescaledAltSum_def (m n : ℕ) (y : Fin n → ℂ) (τ z : ℂ) :
    rescaledAltSum m n y τ z =
      ∑ k ∈ Finset.range (m * n),
        (-1 : ℂ) ^ k *
          ∏ j : Fin n,
            theta3 (z / (m * n) + y j + k * Real.pi / (m * n)) (τ / ((m : ℂ) ^ 2 * n)) := rfl

/-- Anti-periodicity $g(z + \pi) = -g(z)$ of `rescaledAltSum` for positive integers $m, n$ with
$mn$ even. -/
theorem rescaledAltSum_add_pi {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Even (m * n))
    (y : Fin n → ℂ) (τ z : ℂ) :
    rescaledAltSum m n y τ (z + Real.pi) = -rescaledAltSum m n y τ z := by
  have hN : 0 < m * n := Nat.mul_pos hm hn
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let F : ℕ → ℂ := fun k ↦
    ∏ j : Fin n, theta3 (z / (m * n) + y j + k * Real.pi / (m * n)) (τ / ((m : ℂ) ^ 2 * n))
  have hshift : ∀ k : ℕ,
      (∏ j : Fin n,
        theta3 ((z + Real.pi) / (m * n) + y j + k * Real.pi / (m * n))
          (τ / ((m : ℂ) ^ 2 * n))) = F (k + 1) := fun k ↦ by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    field_simp [hmc, hnc]
    ring
  have hFN : F (m * n) = F 0 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have harg : z / ((m : ℂ) * n) + y j + ((m * n : ℕ) : ℂ) * Real.pi / ((m : ℂ) * n) =
        (z / ((m : ℂ) * n) + y j + (0 : ℕ) * Real.pi / ((m : ℂ) * n)) + Real.pi := by
      push_cast
      field_simp [hmc, hnc]
      ring
    rw [harg, theta3_add_pi]
  obtain ⟨d, hd⟩ : ∃ d, m * n = d + 1 := ⟨m * n - 1, (Nat.sub_add_cancel hN).symm⟩
  have hd_pow : (-1 : ℂ) ^ d = -1 := by
    have hev : (-1 : ℂ) ^ (d + 1) = 1 := by
      rw [← hd]
      exact hmn.neg_one_pow
    rw [pow_succ] at hev
    linear_combination -hev
  rw [rescaledAltSum_def, rescaledAltSum_def]
  simp_rw [hshift]
  change (∑ k ∈ Finset.range (m * n), (-1 : ℂ) ^ k * F (k + 1)) =
    -(∑ k ∈ Finset.range (m * n), (-1 : ℂ) ^ k * F k)
  rw [hd, Finset.sum_range_succ, Finset.sum_range_succ', ← hd, hFN, hd_pow]
  have hneg_sum : (∑ k ∈ Finset.range d, (-1 : ℂ) ^ (k + 1) * F (k + 1)) =
      -(∑ k ∈ Finset.range d, (-1 : ℂ) ^ k * F (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  rw [hneg_sum, pow_zero, one_mul]
  ring

/-- Quasi-periodicity $g(z + \pi\tau) = q^{-1/2} e^{-2iz} g(z)$ of `rescaledAltSum` for positive
integers $m, n$ and shifts satisfying $\sum_{j=1}^n y_j = 0$. -/
theorem rescaledAltSum_add_pi_mul_tau {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : Fin n → ℂ} (hy : ∑ j, y j = 0) (τ z : ℂ) :
    rescaledAltSum m n y τ (z + Real.pi * τ) =
      nomePow τ (-1 / 2) * Complex.exp (-2 * Complex.I * z) * rescaledAltSum m n y τ z := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [rescaledAltSum_def, rescaledAltSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let τ' : ℂ := τ / ((m : ℂ) ^ 2 * n)
  have hfactor : ∀ j : Fin n,
      theta3 ((z + Real.pi * τ) / (m * n) + y j + k * Real.pi / (m * n)) τ' =
        (nomePow τ (-1 / (2 * (n : ℂ))) *
            Complex.exp (-2 * Complex.I * (m : ℂ) *
              (z / (m * n) + y j + k * Real.pi / (m * n)))) *
          theta3 (z / (m * n) + y j + k * Real.pi / (m * n)) τ' := fun j ↦ by
    have harg : (z + Real.pi * τ) / ((m : ℂ) * n) + y j + (k : ℂ) * Real.pi / ((m : ℂ) * n) =
        (z / ((m : ℂ) * n) + y j + (k : ℂ) * Real.pi / ((m : ℂ) * n)) +
          (m : ℂ) * (Real.pi * τ') := by
      simp only [τ']
      field_simp [hmc, hnc]
      ring
    have hnome : nomePow τ' (-((m : ℂ) ^ 2 / 2)) = nomePow τ (-1 / (2 * (n : ℂ))) := by
      simp only [nomePow_def, τ']
      congr 1
      field_simp [hmc, hnc]
    rw [harg, theta3_add_nat_mul_pi_mul_tau, hnome]
  simp_rw [show τ / ((m : ℂ) ^ 2 * n) = τ' from rfl, hfactor, Finset.prod_mul_distrib]
  have hprod_nome : (∏ _ : Fin n, nomePow τ (-1 / (2 * (n : ℂ)))) = nomePow τ (-1 / 2) := by
    simp_rw [nomePow_def, Finset.prod_const, Finset.card_fin, ← Complex.exp_nat_mul]
    congr 1
    field_simp [hnc]
  have hprod_exp : (∏ j : Fin n,
        Complex.exp (-2 * Complex.I * (m : ℂ) * (z / (m * n) + y j + k * Real.pi / (m * n)))) =
      Complex.exp (-2 * Complex.I * z) := by
    rw [← Complex.exp_sum]
    have hsum : (∑ j : Fin n,
          (-2 * Complex.I * (m : ℂ) *
            (z / ((m : ℂ) * n) + y j + (k : ℂ) * Real.pi / ((m : ℂ) * n)))) =
        -2 * Complex.I * z + (-(k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hsplit : (∑ j : Fin n,
            (-2 * Complex.I * (m : ℂ) *
              (z / ((m : ℂ) * n) + y j + (k : ℂ) * Real.pi / ((m : ℂ) * n)))) =
          (∑ _ : Fin n, (-2 * Complex.I * (m : ℂ) * (z / ((m : ℂ) * n) +
              (k : ℂ) * Real.pi / ((m : ℂ) * n)))) +
            (-2 * Complex.I * (m : ℂ)) * (∑ j : Fin n, y j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsplit, hy, mul_zero, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hmc, hnc]
      ring
    rw [hsum, Complex.exp_add,
      show Complex.exp ((-(k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 from
        Complex.exp_eq_one_iff.mpr ⟨-(k : ℤ), by push_cast; rfl⟩,
      mul_one]
  rw [hprod_nome, hprod_exp]
  ring

/-- Factorization $g(z) = H_{m,n}(y \mid \tau / (m^2 n))\,\theta_2(z \mid \tau)$ of `rescaledAltSum`
for positive $m, n$ with $mn$ even, $\sum_{j=1}^n y_j = 0$, and $\mathrm{Im}\,\tau > 0$. -/
theorem rescaledAltSum_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Even (m * n))
    {y : Fin n → ℂ} (hy : ∑ j, y j = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    rescaledAltSum m n y τ z = altCircularCoeff m n y (τ / ((m : ℂ) ^ 2 * n)) * theta2 z τ := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hτ' : 0 < (τ / ((m : ℂ) ^ 2 * n)).im := by
    have hpos : (0 : ℝ) < (m : ℝ) ^ 2 * (n : ℝ) := by positivity
    rw [show ((m : ℂ) ^ 2 * n) = (((m : ℝ) ^ 2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      Complex.div_ofReal_im]
    exact div_pos hτ hpos
  have hmain := theta3_alt_circular_sum hm hn hmn hy hτ' (z / (m * n))
  rw [rescaledAltSum_def, hmain]
  congr 2
  · field_simp [hmc, hnc]
  · field_simp [hmc, hnc]

/-! ### 4. Parity Cases, Single-Factor Summation, and Non-Vacuity Witness -/

/-- Even-first-parameter alternate circular summation formula: for all positive integers $m, n$,
shifts $y_1, \dots, y_n \in \mathbb{C}$ with $\sum_{j=1}^n y_j = 0$, and $\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2mn-1} (-1)^k \prod_{j=1}^n \theta_3(z + y_j + k\pi/(2mn) \mid \tau)
= H_{2m,n}(y_1, \dots, y_n \mid \tau)\,\theta_2(2mnz \mid 4 m^2 n \tau)$. -/
theorem theta3_alt_circular_sum_two_mul_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : Fin n → ℂ} (hy : ∑ j, y j = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range (2 * m * n),
        (-1 : ℂ) ^ k * ∏ j : Fin n, theta3 (z + y j + k * Real.pi / (2 * m * n)) τ) =
      altCircularCoeff (2 * m) n y τ * theta2 (2 * m * n * z) (4 * (m : ℂ) ^ 2 * n * τ) := by
  have h := theta3_alt_circular_sum (m := 2 * m) (n := n)
    (Nat.mul_pos two_pos hm) hn ⟨m * n, by ring⟩ hy hτ z
  convert h using 2
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; push_cast; ring
  · congr 1
    · push_cast; ring
    · push_cast; ring

/-- Even-factor-count alternate circular summation formula: for all positive integers $m, n$,
shifts $y_1, \dots, y_{2n} \in \mathbb{C}$ with $\sum_{j=1}^{2n} y_j = 0$, and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2mn-1} (-1)^k \prod_{j=1}^{2n} \theta_3(z + y_j + k\pi/(2mn) \mid \tau)
= H_{m,2n}(y_1, \dots, y_{2n} \mid \tau)\,\theta_2(2mnz \mid 2 m^2 n \tau)$. -/
theorem theta3_alt_circular_sum_two_mul_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {y : Fin (2 * n) → ℂ} (hy : ∑ j, y j = 0) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range (2 * m * n),
        (-1 : ℂ) ^ k * ∏ j : Fin (2 * n), theta3 (z + y j + k * Real.pi / (2 * m * n)) τ) =
      altCircularCoeff m (2 * n) y τ * theta2 (2 * m * n * z) (2 * (m : ℂ) ^ 2 * n * τ) := by
  have h := theta3_alt_circular_sum (m := m) (n := 2 * n)
    hm (Nat.mul_pos two_pos hn) ⟨m * n, by ring⟩ hy hτ z
  rw [show m * (2 * n) = 2 * m * n by ring] at h
  convert h using 2
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; push_cast; ring
  · congr 1
    · push_cast; ring
    · push_cast; ring

/-- Single-variable evaluation $H_{2m, 1}(0 \mid \tau) = 2m$. -/
theorem altCircularCoeff_two_mul_one_zero (m : ℕ) (τ : ℂ) :
    altCircularCoeff (2 * m) 1 0 τ = 2 * (m : ℂ) := by
  rw [altCircularCoeff_def]
  have hhalf : ((2 * m * 1 : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
  let s₀ : {s : Fin 1 → ℤ // ∑ j, s j = ((2 * m * 1 : ℕ) : ℤ) / 2} :=
    ⟨fun _ ↦ (m : ℤ), by simp⟩
  have huniq : ∀ s : {s : Fin 1 → ℤ // ∑ j, s j = ((2 * m * 1 : ℕ) : ℤ) / 2}, s = s₀ := by
    intro s
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hs := s.2
    simpa [hhalf] using hs
  rw [tsum_eq_single s₀ (fun s hs ↦ absurd (huniq s) hs)]
  simp only [s₀, Fin.sum_univ_one, Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_assoc, ← nomePow_add,
    show -((2 * (m : ℂ)) ^ 2 / 8) + (m : ℂ) ^ 2 / 2 = 0 by ring,
    nomePow_zero, mul_one]

/-- Single-factor alternate circular summation formula: for any positive integer $m$ and
$\mathrm{Im}\,\tau > 0$,
$\sum_{k=0}^{2m-1} (-1)^k \theta_3(z + k\pi/(2m) \mid \tau) = 2m\,\theta_2(2mz \mid 4m^2\tau)$. -/
theorem theta3_alt_circular_sum_single {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∑ k ∈ Finset.range (2 * m), (-1 : ℂ) ^ k * theta3 (z + k * Real.pi / (2 * m)) τ) =
      2 * (m : ℂ) * theta2 (2 * m * z) (4 * (m : ℂ) ^ 2 * τ) := by
  have h := theta3_alt_circular_sum_two_mul_left hm zero_lt_one (y := (0 : Fin 1 → ℂ))
    (by simp) hτ z
  rw [altCircularCoeff_two_mul_one_zero] at h
  simpa [mul_one] using h

private def twoTwoSumEquiv : ℤ ≃ {s : Fin 2 → ℤ // ∑ j, s j = ((2 * 2 : ℕ) : ℤ) / 2} where
  toFun l := ⟨![1 + l, 1 - l], by simp [Fin.sum_univ_two]⟩
  invFun s := s.1 0 - 1
  left_inv l := by simp
  right_inv s := by
    have hs : s.1 0 + s.1 1 = 2 := by
      have h := s.2
      simpa [Fin.sum_univ_two] using h
    ext j
    fin_cases j
    · simp
    · simp; omega

/-- Closed-form evaluation $H_{2, 2}(w, -w \mid \tau) = 4\,\theta_3(2w \mid 2\tau)$. -/
theorem altCircularCoeff_two_two_pair (w τ : ℂ) :
    altCircularCoeff 2 2 ![w, -w] τ = 4 * theta3 (2 * w) (2 * τ) := by
  rw [altCircularCoeff_def, ← twoTwoSumEquiv.tsum_eq]
  push_cast
  have hpre : ((2 : ℂ) * 2 * nomePow τ (-((2 : ℂ) ^ 2 * 2 / 8))) = 4 * nomePow τ (-1) := by
    congr 1
    · norm_num
    · congr 1; norm_num
  rw [hpre, mul_assoc, ← tsum_mul_left, theta3_def]
  congr 1
  refine tsum_congr fun l ↦ ?_
  simp only [twoTwoSumEquiv, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_add, Int.cast_sub, Int.cast_one]
  rw [← mul_assoc, ← nomePow_add,
    show (-1 : ℂ) + (((1 + (l : ℂ)) ^ 2 + (1 - (l : ℂ)) ^ 2) / 2) = 2 * ((l : ℂ) ^ 2 / 2) by ring,
    ← nomePow_mul_left 2 τ,
    show 2 * Complex.I * ((1 + (l : ℂ)) * w + (1 - (l : ℂ)) * -w) =
      2 * (l : ℂ) * Complex.I * (2 * w) by ring]

/-- Nonvanishing of $\theta_3(x \mid \tau)$ for all real arguments $x \in \mathbb{R}$ when
$\mathrm{Im}\,\tau > 0$. -/
theorem theta3_ofReal_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (x : ℝ) : theta3 (x : ℂ) τ ≠ 0 := by
  have hq : ‖nome τ‖ < 1 := norm_nome_lt_one hτ
  have hq_half : ‖nomePow τ (1 / 2)‖ < 1 := by
    simpa using norm_nomePow_lt_one hτ (by norm_num : (0 : ℝ) < 1 / 2)
  have hexp_pos : ‖Complex.exp (2 * Complex.I * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (2 * Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]
  have hexp_neg : ‖Complex.exp (-2 * Complex.I * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (-2 * Complex.I * (x : ℂ)).re = 0 by simp, Real.exp_zero]
  rw [theta3_eq_qPochhammerInf hτ]
  refine mul_ne_zero (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq) ?_) ?_
  · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    rw [norm_mul, norm_neg, hexp_pos, mul_one]
    exact hq_half
  · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    rw [norm_mul, norm_neg, hexp_neg, mul_one]
    exact hq_half

/-- Concrete non-degenerate intended-domain witness for `theta3_alt_circular_sum` at $m = 2$,
$n = 2$, nontrivial shift $y = (\pi/6, -\pi/6)$, $\tau = i$, and $z = 0$, establishing that all
hypotheses hold and both sides are equal and strictly nonzero. -/
theorem theta3_alt_circular_sum_witness :
    let y : Fin 2 → ℂ := ![(Real.pi : ℂ) / 6, -(Real.pi : ℂ) / 6]
    y 0 ≠ 0 ∧ ∑ j, y j = 0 ∧ 0 < Complex.I.im ∧
      (∑ k ∈ Finset.range (2 * 2),
          (-1 : ℂ) ^ k * ∏ j : Fin 2, theta3 (0 + y j + k * Real.pi / (2 * 2)) Complex.I) =
        altCircularCoeff 2 2 y Complex.I *
          theta2 (2 * 2 * 0) ((2 : ℂ) ^ 2 * 2 * Complex.I) ∧
      (∑ k ∈ Finset.range (2 * 2),
          (-1 : ℂ) ^ k * ∏ j : Fin 2, theta3 (0 + y j + k * Real.pi / (2 * 2)) Complex.I) ≠ 0 ∧
      altCircularCoeff 2 2 y Complex.I *
          theta2 (2 * 2 * 0) ((2 : ℂ) ^ 2 * 2 * Complex.I) ≠ 0 := by
  let y : Fin 2 → ℂ := ![(Real.pi : ℂ) / 6, -(Real.pi : ℂ) / 6]
  have hy0 : y 0 ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hysum : ∑ j, y j = 0 := by
    simp only [y, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hI : 0 < Complex.I.im := by simp
  have heq := theta3_alt_circular_sum two_pos two_pos ⟨2, rfl⟩ hysum hI 0
  have hrhs_ne : altCircularCoeff 2 2 y Complex.I *
      theta2 (2 * 2 * 0) ((2 : ℂ) ^ 2 * 2 * Complex.I) ≠ 0 := by
    have hy_pair : y = ![(Real.pi : ℂ) / 6, -((Real.pi : ℂ) / 6)] := by
      ext i
      fin_cases i <;> simp [y]; ring
    have hcoeff : altCircularCoeff 2 2 y Complex.I ≠ 0 := by
      rw [hy_pair, altCircularCoeff_two_two_pair]
      refine mul_ne_zero (by norm_num) ?_
      rw [show 2 * ((Real.pi : ℂ) / 6) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring]
      exact theta3_ofReal_ne_zero (by simp) (Real.pi / 3)
    have hth2 : theta2 (2 * 2 * (0 : ℂ)) ((2 : ℂ) ^ 2 * 2 * Complex.I) ≠ 0 := by
      rw [mul_zero, show (2 : ℂ) ^ 2 * 2 * Complex.I = 8 * Complex.I by ring]
      exact theta2_zero_ne_zero (by simp)
    exact mul_ne_zero hcoeff hth2
  exact ⟨hy0, hysum, hI, heq, heq.symm ▸ hrhs_ne, hrhs_ne⟩

end Papers.arxiv_2106_14034
