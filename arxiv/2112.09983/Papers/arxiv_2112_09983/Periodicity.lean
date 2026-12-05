module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erkan Taşdemir, Melih Göcen, and Yüksel Soykan, "Global Dynamical Behaviours and Periodicity of a
Certain Quadratic-Rational Difference Equation with Delay", arXiv:2112.09983,
https://arxiv.org/abs/2112.09983. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_09983.Basic

/-!
# Nonexistence and Sharpness of Prime Period-Two Solutions (`arXiv:2112.09983`)

Period-two analysis for the quadratic-rational delay difference equation
$x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ ($A, B > 0$, $m \ge 1$) and its rescaled normal form
$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ ($p = B / A^2 > 0$):

1. **Prime period-two predicates (`IsPrimeTwoPeriodicOn`, `IsEventuallyPrimeTwoPeriodic`)**:
   2-periodicity on $[-m, \infty)$ (or eventually on $[N, \infty)$) paired with non-constancy
   $y_0 \ne y_1$ (respectively $y_N \ne y_{N+1}$), plus rescaling invariance under $y_k = x_k / A$.
2. **Theorem 9 — Nonexistence of prime period-two solutions for even delay $m$**:
   when `Even m` and $p > 0$, no positive solution of `IsReducedRatDelaySol p m` or
   `IsQuadRatDelaySol A B m` ($A, B > 0$) can be prime period-two on $[-m, \infty)$ or even
   eventually prime period-two.
3. **Sharpness for odd delay $m$ (`oddDelayPeriodTwoSeq`, `exists_isPrimeTwoPeriodicOn_of_odd`)**:
   for every `Odd m` and $p = 5 / 6 \in (0, 1)$, the alternating sequence taking values
   $\alpha = \frac{5 + 5 / \sqrt{3}}{2}$ and $\beta = \frac{5 - 5 / \sqrt{3}}{2}$ is a genuine
   prime period-two positive solution on $[-m, \infty)$, proving that the evenness hypothesis in
   Theorem 9 is sharp.

## Main declarations

- `IsPrimeTwoPeriodicOn`, `isPrimeTwoPeriodicOn_def`, `isPrimeTwoPeriodicOn_iff`,
  `IsEventuallyPrimeTwoPeriodic`, `isEventuallyPrimeTwoPeriodic_def`,
  `isEventuallyPrimeTwoPeriodic_iff`, `IsPrimeTwoPeriodicOn.isEventuallyPrimeTwoPeriodic`,
  `isPrimeTwoPeriodicOn_div_iff`, `isEventuallyPrimeTwoPeriodic_div_iff`: prime period-two
  predicates and rescaling equivalences.
- `IsReducedRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even`,
  `IsReducedRatDelaySol.not_isPrimeTwoPeriodicOn_of_even`,
  `IsQuadRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even`,
  `IsQuadRatDelaySol.not_isPrimeTwoPeriodicOn_of_even`: Theorem 9 for reduced and general
  equations when `Even m`.
- `oddDelayPeriodTwoSeq`, `isPrimeTwoPeriodicOn_oddDelayPeriodTwoSeq`,
  `isReducedRatDelaySol_oddDelayPeriodTwoSeq`, `exists_isPrimeTwoPeriodicOn_of_odd`,
  `exists_quadRat_isPrimeTwoPeriodicOn_of_odd`: explicit prime period-two positive solutions
  for every `Odd m` at $p = 5 / 6$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09983v1`), Section 4
(lines 445–481):
- Theorem 9 (lines 449–452) and proof via Eq. (`\label{eqobm7per2}`, lines 454–481):
  `IsReducedRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even`,
  `IsReducedRatDelaySol.not_isPrimeTwoPeriodicOn_of_even`,
  `IsQuadRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even`,
  `IsQuadRatDelaySol.not_isPrimeTwoPeriodicOn_of_even`.
- Sharpness for odd $m$ (implicit in the evenness hypothesis of Theorem 9):
  `oddDelayPeriodTwoSeq`, `exists_isPrimeTwoPeriodicOn_of_odd`,
  `exists_quadRat_isPrimeTwoPeriodicOn_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_09983

section Definitions

/-- A sequence `y : ℤ → ℝ` is prime period-two on `[-m, ∞)` if $y_{k+2} = y_k$ for all
$k \ge -m$ and $y_0 \ne y_1$. -/
def IsPrimeTwoPeriodicOn (m : ℕ) (y : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, -(m : ℤ) ≤ k → y (k + 2) = y k) ∧ y 0 ≠ y 1

/-- Definitional unfolding of `IsPrimeTwoPeriodicOn`. -/
theorem isPrimeTwoPeriodicOn_def (m : ℕ) (y : ℤ → ℝ) :
    IsPrimeTwoPeriodicOn m y = ((∀ k : ℤ, -(m : ℤ) ≤ k → y (k + 2) = y k) ∧ y 0 ≠ y 1) := rfl

@[simp, grind =]
theorem isPrimeTwoPeriodicOn_iff {m : ℕ} {y : ℤ → ℝ} :
    IsPrimeTwoPeriodicOn m y ↔ (∀ k : ℤ, -(m : ℤ) ≤ k → y (k + 2) = y k) ∧ y 0 ≠ y 1 := Iff.rfl

/-- A sequence `y : ℤ → ℝ` is eventually prime period-two if there exists $N \in \mathbb{Z}$ such
that $y_{k+2} = y_k$ for all $k \ge N$ and $y_N \ne y_{N+1}$. -/
def IsEventuallyPrimeTwoPeriodic (y : ℤ → ℝ) : Prop :=
  ∃ N : ℤ, (∀ k : ℤ, N ≤ k → y (k + 2) = y k) ∧ y N ≠ y (N + 1)

/-- Definitional unfolding of `IsEventuallyPrimeTwoPeriodic`. -/
theorem isEventuallyPrimeTwoPeriodic_def (y : ℤ → ℝ) :
    IsEventuallyPrimeTwoPeriodic y =
      ∃ N : ℤ, (∀ k : ℤ, N ≤ k → y (k + 2) = y k) ∧ y N ≠ y (N + 1) := rfl

@[simp, grind =]
theorem isEventuallyPrimeTwoPeriodic_iff {y : ℤ → ℝ} :
    IsEventuallyPrimeTwoPeriodic y ↔
      ∃ N : ℤ, (∀ k : ℤ, N ≤ k → y (k + 2) = y k) ∧ y N ≠ y (N + 1) := Iff.rfl

/-- Every sequence that is prime period-two on `[-m, ∞)` is eventually prime period-two (with
threshold $N = 0$). -/
theorem IsPrimeTwoPeriodicOn.isEventuallyPrimeTwoPeriodic {m : ℕ} {y : ℤ → ℝ}
    (hy : IsPrimeTwoPeriodicOn m y) : IsEventuallyPrimeTwoPeriodic y :=
  ⟨0, fun k hk ↦ hy.1 k (by omega), hy.2⟩

/-- Rescaling by a nonzero constant `A ≠ 0` preserves `IsPrimeTwoPeriodicOn m`. -/
theorem isPrimeTwoPeriodicOn_div_iff {A : ℝ} (hA : A ≠ 0) (m : ℕ) (x : ℤ → ℝ) :
    IsPrimeTwoPeriodicOn m (fun k ↦ x k / A) ↔ IsPrimeTwoPeriodicOn m x := by
  simp only [isPrimeTwoPeriodicOn_iff, div_left_inj₀ hA, ne_eq]

/-- Rescaling by a nonzero constant `A ≠ 0` preserves `IsEventuallyPrimeTwoPeriodic`. -/
theorem isEventuallyPrimeTwoPeriodic_div_iff {A : ℝ} (hA : A ≠ 0) (x : ℤ → ℝ) :
    IsEventuallyPrimeTwoPeriodic (fun k ↦ x k / A) ↔ IsEventuallyPrimeTwoPeriodic x := by
  simp only [isEventuallyPrimeTwoPeriodic_iff, div_left_inj₀ hA, ne_eq]

end Definitions

section TheoremNine

private lemma shift_two_mul_nat_eq {y : ℤ → ℝ} {N : ℤ}
    (hper : ∀ k : ℤ, N ≤ k → y (k + 2) = y k) {j : ℤ} (hj : N ≤ j) (r : ℕ) :
    y (j + 2 * (r : ℤ)) = y j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_add_one, show j + 2 * ((r : ℤ) + 1) = (j + 2 * (r : ℤ)) + 2 by omega,
      hper _ (by omega), ih]

private lemma sub_even_eq_of_ge {y : ℤ → ℝ} {N : ℤ}
    (hper : ∀ k : ℤ, N ≤ k → y (k + 2) = y k) {m : ℕ} (hm : Even m) {k : ℤ}
    (hk : N + (m : ℤ) ≤ k) : y (k - (m : ℤ)) = y k := by
  obtain ⟨r, rfl⟩ := hm
  have hshift := shift_two_mul_nat_eq hper (j := k - ((r + r : ℕ) : ℤ)) (by omega) r
  have hid : k - ((r + r : ℕ) : ℤ) + 2 * (r : ℤ) = k := by omega
  rw [hid] at hshift
  exact hshift.symm

private lemma eq_of_primeTwoPeriodic_system {p α β : ℝ} (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β)
    (heq₁ : β = 1 + p * (α / α ^ 2)) (heq₂ : α = 1 + p * (β / β ^ 2)) : α = β := by
  by_contra hne
  have hαβ_ne : α * β ≠ 0 := mul_ne_zero hα.ne' hβ.ne'
  have h1 : β = 1 + p / α := by
    convert heq₁ using 2; field_simp [hα.ne']
  have h2 : α = 1 + p / β := by
    convert heq₂ using 2; field_simp [hβ.ne']
  have hfac : (α - β) * (1 - p / (α * β)) = 0 := by
    have hdiff : α - β = p / β - p / α := by linarith
    have hrewrite : p / β - p / α = (α - β) * (p / (α * β)) := by
      field_simp [hα.ne', hβ.ne']
    linarith
  have hprod_eq : α * β = p := by
    have hzero : 1 - p / (α * β) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    field_simp [hαβ_ne] at hzero
    linarith
  have hmul : α * β = β + p := by
    have hm := congrArg (· * β) h2
    field_simp [hβ.ne'] at hm
    linarith
  linarith

/-- **Theorem 9 (eventual form)**: For $p > 0$ and `Even m`, no positive solution of
$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ is eventually prime period-two. -/
theorem IsReducedRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : Even m) (hy : IsReducedRatDelaySol p m y) :
    ¬ IsEventuallyPrimeTwoPeriodic y := by
  rintro ⟨N, hper, hne⟩
  let M : ℤ := max N 0
  have hMN : N ≤ M := le_max_left N 0
  have hM0 : 0 ≤ M := le_max_right N 0
  have hyM2 : y (M + 2) = y M := hper M hMN
  let k₀ : ℤ := M + (m : ℤ)
  let k₁ : ℤ := M + (m : ℤ) + 1
  have hk₀_eq : y k₀ = y M := by
    have hs := sub_even_eq_of_ge hper hm (k := k₀) (by omega)
    rw [show k₀ - (m : ℤ) = M by omega] at hs
    exact hs.symm
  have hk₁_eq : y k₁ = y (M + 1) := by
    have hs := sub_even_eq_of_ge hper hm (k := k₁) (by omega)
    rw [show k₁ - (m : ℤ) = M + 1 by omega] at hs
    exact hs.symm
  have hstep₀ : y (M + 1) = 1 + p * (y M / (y M) ^ 2) := by
    have hs := hy.step_int (k := k₀) (by omega)
    rw [show k₀ + 1 = k₁ by omega, show k₀ - (m : ℤ) = M by omega, hk₁_eq, hk₀_eq] at hs
    exact hs
  have hstep₁ : y M = 1 + p * (y (M + 1) / (y (M + 1)) ^ 2) := by
    have hs := hy.step_int (k := k₁) (by omega)
    have hshift := sub_even_eq_of_ge hper hm (k := k₁ + 1) (by omega)
    rw [show k₁ + 1 - (m : ℤ) = M + 2 by omega, hyM2] at hshift
    rw [show k₁ - (m : ℤ) = M + 1 by omega, hk₁_eq] at hs
    exact hshift.trans hs
  have hα : 0 < y M := hy.pos_of_ge hp (by omega)
  have hβ : 0 < y (M + 1) := hy.pos_of_ge hp (by omega)
  have heq : y M = y (M + 1) := eq_of_primeTwoPeriodic_system hp hα hβ hstep₀ hstep₁
  have hN_eq : y N = y (N + 1) := by
    rcases le_total N 0 with hN0 | h0N
    · have hM_eq : M = 0 := max_eq_right hN0
      have h01 : y 0 = y 1 := by simpa [hM_eq] using heq
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = -N := ⟨(-N).toNat, Int.toNat_of_nonneg (by omega)⟩
      rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hs0 := shift_two_mul_nat_eq hper (j := N) le_rfl r
        have hs1 := shift_two_mul_nat_eq hper (j := N + 1) (by omega) r
        rw [show N + 2 * (r : ℤ) = 0 by omega] at hs0
        rw [show N + 1 + 2 * (r : ℤ) = 1 by omega] at hs1
        linarith
      · have hs0 := shift_two_mul_nat_eq hper (j := N) le_rfl (r + 1)
        have hs1 := shift_two_mul_nat_eq hper (j := N + 1) (by omega) r
        rw [show N + 2 * ((r + 1 : ℕ) : ℤ) = 1 by omega] at hs0
        rw [show N + 1 + 2 * (r : ℤ) = 0 by omega] at hs1
        linarith
    · have hM_eq : M = N := max_eq_left h0N
      simpa [hM_eq] using heq
  exact hne hN_eq

/-- **Theorem 9**: For $p > 0$ and `Even m`, no positive solution of
$y_{n+1} = 1 + p \frac{y_{n-m}}{y_n^2}$ is prime period-two on `[-m, ∞)`. -/
theorem IsReducedRatDelaySol.not_isPrimeTwoPeriodicOn_of_even {p : ℝ} {m : ℕ} {y : ℤ → ℝ}
    (hp : 0 < p) (hm : Even m) (hy : IsReducedRatDelaySol p m y) :
    ¬ IsPrimeTwoPeriodicOn m y := fun hper ↦
  hy.not_isEventuallyPrimeTwoPeriodic_of_even hp hm hper.isEventuallyPrimeTwoPeriodic

/-- **Theorem 9 (general equation, eventual form)**: For $A, B > 0$ and `Even m`, no positive
solution of $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ is eventually prime period-two. -/
theorem IsQuadRatDelaySol.not_isEventuallyPrimeTwoPeriodic_of_even {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hm : Even m) (hx : IsQuadRatDelaySol A B m x) :
    ¬ IsEventuallyPrimeTwoPeriodic x := by
  intro hper
  exact ((isReducedRatDelaySol_div_iff hA).mpr hx).not_isEventuallyPrimeTwoPeriodic_of_even
    (div_pos hB (pow_pos hA 2)) hm ((isEventuallyPrimeTwoPeriodic_div_iff hA.ne' x).mpr hper)

/-- **Theorem 9 (general equation)**: For $A, B > 0$ and `Even m`, no positive solution of
$x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ is prime period-two on `[-m, ∞)`. -/
theorem IsQuadRatDelaySol.not_isPrimeTwoPeriodicOn_of_even {A B : ℝ} {m : ℕ} {x : ℤ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hm : Even m) (hx : IsQuadRatDelaySol A B m x) :
    ¬ IsPrimeTwoPeriodicOn m x := fun hper ↦
  hx.not_isEventuallyPrimeTwoPeriodic_of_even hA hB hm hper.isEventuallyPrimeTwoPeriodic

end TheoremNine

section OddDelayPeriodTwo

/-- Explicit prime period-two sequence alternating between $\beta = (5 - 5/\sqrt{3})/2$ at even
indices and $\alpha = (5 + 5/\sqrt{3})/2$ at odd indices, solving
$y_{n+1} = 1 + \frac{5}{6} \frac{y_{n-m}}{y_n^2}$ for every odd $m$. -/
noncomputable def oddDelayPeriodTwoSeq (k : ℤ) : ℝ :=
  if Even k then (5 - 5 / √3) / 2 else (5 + 5 / √3) / 2

/-- Definitional unfolding of `oddDelayPeriodTwoSeq`. -/
theorem oddDelayPeriodTwoSeq_def (k : ℤ) :
    oddDelayPeriodTwoSeq k = if Even k then (5 - 5 / √3) / 2 else (5 + 5 / √3) / 2 := rfl

/-- Value of `oddDelayPeriodTwoSeq` at $0$. -/
@[simp, grind =]
theorem oddDelayPeriodTwoSeq_zero : oddDelayPeriodTwoSeq 0 = (5 - 5 / √3) / 2 := by
  simp [oddDelayPeriodTwoSeq_def]

/-- Value of `oddDelayPeriodTwoSeq` at $1$. -/
@[simp, grind =]
theorem oddDelayPeriodTwoSeq_one : oddDelayPeriodTwoSeq 1 = (5 + 5 / √3) / 2 := by
  simp [oddDelayPeriodTwoSeq_def]

/-- `oddDelayPeriodTwoSeq` has period $2$ on all of `ℤ`. -/
@[simp, grind =]
theorem oddDelayPeriodTwoSeq_add_two (k : ℤ) :
    oddDelayPeriodTwoSeq (k + 2) = oddDelayPeriodTwoSeq k := by
  simp [oddDelayPeriodTwoSeq_def]

/-- Every term of `oddDelayPeriodTwoSeq` is strictly positive. -/
theorem oddDelayPeriodTwoSeq_pos (k : ℤ) : 0 < oddDelayPeriodTwoSeq k := by
  have hsqrt : 1 < √3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hdiv0 : 0 < 5 / √3 := div_pos (by norm_num) (zero_lt_one.trans hsqrt)
  have hdiv : 5 / √3 < 5 := by
    rw [div_lt_iff₀ (zero_lt_one.trans hsqrt)]
    linarith
  rw [oddDelayPeriodTwoSeq_def]
  split_ifs <;> linarith

/-- `oddDelayPeriodTwoSeq` is prime period-two on `[-m, ∞)` for every `m : ℕ`. -/
theorem isPrimeTwoPeriodicOn_oddDelayPeriodTwoSeq (m : ℕ) :
    IsPrimeTwoPeriodicOn m oddDelayPeriodTwoSeq := by
  refine ⟨fun k _ ↦ oddDelayPeriodTwoSeq_add_two k, ?_⟩
  have hsqrt_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [oddDelayPeriodTwoSeq_zero, oddDelayPeriodTwoSeq_one]
  intro heq
  have hdiv0 : 5 / √3 = 0 := by linarith
  exact (div_ne_zero (by norm_num) hsqrt_pos.ne') hdiv0

private lemma oddDelayPeriodTwo_step_even :
    (5 + 5 / √3) / 2 =
      1 + (5 / 6) * (((5 + 5 / √3) / 2) / ((5 - 5 / √3) / 2) ^ 2) := by
  have hsqrt : 1 < √3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsqrt_ne : √3 ≠ 0 := (zero_lt_one.trans hsqrt).ne'
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsub_ne : √3 - 1 ≠ 0 := sub_ne_zero.mpr hsqrt.ne'
  have hden_ne : (5 - 5 / √3) / 2 ≠ 0 := by
    have hdiv : 5 / √3 < 5 := by rw [div_lt_iff₀ (zero_lt_one.trans hsqrt)]; linarith
    linarith
  field_simp [hsqrt_ne, hden_ne, hsub_ne]
  nlinarith [sq_nonneg (√3 - 1)]

private lemma oddDelayPeriodTwo_step_odd :
    (5 - 5 / √3) / 2 =
      1 + (5 / 6) * (((5 - 5 / √3) / 2) / ((5 + 5 / √3) / 2) ^ 2) := by
  have hsqrt : 1 < √3 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hsqrt_ne : √3 ≠ 0 := (zero_lt_one.trans hsqrt).ne'
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hadd_ne : √3 + 1 ≠ 0 := by linarith
  have hden_ne : (5 + 5 / √3) / 2 ≠ 0 := by
    have hdiv0 : 0 < 5 / √3 := div_pos (by norm_num) (zero_lt_one.trans hsqrt)
    linarith
  field_simp [hsqrt_ne, hden_ne, hadd_ne]
  nlinarith [sq_nonneg (√3 + 1)]

/-- For every `Odd m`, `oddDelayPeriodTwoSeq` satisfies `IsReducedRatDelaySol (5 / 6) m`. -/
theorem isReducedRatDelaySol_oddDelayPeriodTwoSeq {m : ℕ} (hm : Odd m) :
    IsReducedRatDelaySol (5 / 6) m oddDelayPeriodTwoSeq := by
  refine ⟨fun k _ _ ↦ oddDelayPeriodTwoSeq_pos k, fun n ↦ ?_⟩
  have hm_int : Odd (m : ℤ) := by
    obtain ⟨r, rfl⟩ := hm; exact ⟨(r : ℤ), by push_cast; ring⟩
  rcases Nat.even_or_odd n with hn | hn
  · have hne : Even (n : ℤ) := by
      obtain ⟨r, rfl⟩ := hn; exact ⟨(r : ℤ), by push_cast; ring⟩
    have hne1 : ¬ Even ((n : ℤ) + 1) := by
      rw [Int.even_add_one]; exact not_not.mpr hne
    have hnem : ¬ Even ((n : ℤ) - (m : ℤ)) := by
      rw [← Int.not_odd_iff_even, not_not]
      exact hne.sub_odd hm_int
    simp only [oddDelayPeriodTwoSeq_def, hne, hne1, hnem, ↓reduceIte]
    exact oddDelayPeriodTwo_step_even
  · have hno : Odd (n : ℤ) := by
      obtain ⟨r, rfl⟩ := hn; exact ⟨(r : ℤ), by push_cast; ring⟩
    have hno_ne : ¬ Even (n : ℤ) := Int.not_even_iff_odd.mpr hno
    have hne1 : Even ((n : ℤ) + 1) := hno.add_one
    have hnem : Even ((n : ℤ) - (m : ℤ)) := hno.sub_odd hm_int
    simp only [oddDelayPeriodTwoSeq_def, hno_ne, hne1, hnem, ↓reduceIte]
    exact oddDelayPeriodTwo_step_odd

/-- **Sharpness of Theorem 9**: for every `Odd m`, the reduced equation
$y_{n+1} = 1 + \frac{5}{6} \frac{y_{n-m}}{y_n^2}$ admits a prime period-two positive solution on
`[-m, ∞)`. -/
theorem exists_isPrimeTwoPeriodicOn_of_odd {m : ℕ} (hm : Odd m) :
    ∃ y : ℤ → ℝ, IsReducedRatDelaySol (5 / 6) m y ∧ IsPrimeTwoPeriodicOn m y :=
  ⟨oddDelayPeriodTwoSeq, isReducedRatDelaySol_oddDelayPeriodTwoSeq hm,
    isPrimeTwoPeriodicOn_oddDelayPeriodTwoSeq m⟩

/-- **Sharpness of Theorem 9 (general equation)**: for every `Odd m` and $A > 0$,
$B = \frac{5}{6} A^2$, the equation $x_{n+1} = A + B \frac{x_{n-m}}{x_n^2}$ admits a prime
period-two positive solution on `[-m, ∞)`. -/
theorem exists_quadRat_isPrimeTwoPeriodicOn_of_odd {A B : ℝ} {m : ℕ}
    (hA : 0 < A) (hB : B = (5 / 6) * A ^ 2) (hm : Odd m) :
    ∃ x : ℤ → ℝ, IsQuadRatDelaySol A B m x ∧ IsPrimeTwoPeriodicOn m x := by
  refine ⟨fun k ↦ A * oddDelayPeriodTwoSeq k, ?_, ?_⟩
  · have hp : B / A ^ 2 = 5 / 6 := by rw [hB]; field_simp [hA.ne']
    rw [isQuadRatDelaySol_mul_iff hA, hp]
    exact isReducedRatDelaySol_oddDelayPeriodTwoSeq hm
  · have hdiv : (fun k : ℤ ↦ (A * oddDelayPeriodTwoSeq k) / A) = oddDelayPeriodTwoSeq :=
      funext fun k ↦ mul_div_cancel_left₀ _ hA.ne'
    rw [← isPrimeTwoPeriodicOn_div_iff hA.ne', hdiv]
    exact isPrimeTwoPeriodicOn_oddDelayPeriodTwoSeq m

end OddDelayPeriodTwo

end Papers.arxiv_2112_09983
