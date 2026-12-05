module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_13307.KolbergTheorem

/-!
# Kolberg's Transcendence Theorem over `ℝ`, Remark 1 (`a ≤ 0`), and Erratum Witness

Real counterparts of `Papers.arxiv_2103_13307.KolbergTheorem`, together with `Remarque 1`
($a \le 0$) and the exact corrected identity and erratum witness for lines 151 and 607 of Labib
Haddad, *"Des critères de transcendance inspirés par un texte de Kolberg daté de 1962"*
(`arXiv:2103.13307v1`, lines 140–155, 573–652, and 676–678):

1. `kolbergSeriesPoly`, `kolbergSeriesPolyComplex_ofReal`, `summable_kolbergSeriesPolyTerm`,
   and `tendsto_kolbergSeriesPoly_ratio`.
2. **Real decompositions**: `kolbergSeriesPoly_T_decomp_of_ne_zero`,
   `kolbergSeriesPoly_decomp_of_ne_zero` ($L = x^r (S + r^{-a} P(0))$), and
   `kolbergSeriesPoly_decomp_zero` ($L = S$).
3. **Real main theorem (`Théorème`)**: `transcendental_kolbergSeriesPoly` (all $a \in \mathbb{Z}$,
   generalizing the $a > 0$ statement).
4. **Remark 1 (`Remarques complémentaires 1`, $a \le 0$)**: `kolbergSeriesPolyComplex_nonpos_eq`,
   `kolbergSeriesPoly_nonpos_eq`, `transcendental_kolbergSeriesPolyComplex_nonpos`, and
   `transcendental_kolbergSeriesPoly_nonpos` via polynomial reduction $Q(z) = (z + r)^{-a + 1} P(z)$
   to $a = 1$.
5. **Erratum witness (lines 151 and 607)**: `kolbergK_one_eq_rpow_mul_kolbergSeriesPoly_add_inv`,
   `not_kolbergL_eq_rpow_mul_kolbergSeriesPoly_of_eval_zero_ne_zero`, and concrete refutation
   `kolbergK_one_quarter_ne_mul_kolbergSeriesPoly`.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `Théorème`, `Brève esquisse`, and `Démonstration` (lines 140–155, 573–652):
    `kolbergSeriesPoly`, `summable_kolbergSeriesPolyTerm`, `tendsto_kolbergSeriesPoly_ratio`,
    `kolbergSeriesPoly_decomp_of_ne_zero`, `kolbergSeriesPoly_decomp_zero`,
    `transcendental_kolbergSeriesPoly`.
  - `Remarques complémentaires 1` (lines 676–678): `kolbergSeriesPolyComplex_nonpos_eq`,
    `kolbergSeriesPoly_nonpos_eq`, `transcendental_kolbergSeriesPolyComplex_nonpos`,
    `transcendental_kolbergSeriesPoly_nonpos`.

## Formalization notes

* In `main.tex`, lines 151 and 607 (`arXiv:2103.13307v1`), the
  displayed identity $L = x^r S$ omits the $n = 0$ term $x^r r^{-a} P(0)$ whenever $P(0) \neq 0$.
  The exact identity is $L = x^r (S + r^{-a} P(0))$ (`kolbergSeriesPoly_decomp_of_ne_zero`,
  `kolbergK_one_eq_rpow_mul_kolbergSeriesPoly_add_inv`), and
  `not_kolbergL_eq_rpow_mul_kolbergSeriesPoly_of_eval_zero_ne_zero` with
  `kolbergK_one_quarter_ne_mul_kolbergSeriesPoly` refutes $L = x^r S$.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped _root_.Polynomial Topology

/-! ### 1. Real series definition, compatibility, and convergence -/

/-- Kolberg's real power series
$S = \sum_{n=1}^\infty \frac{(n + r)^{n - a} P(n)}{n!} x^n$. -/
noncomputable def kolbergSeriesPoly (a : ℤ) (r : ℚ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
    P.eval ((n + 1 : ℕ) : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ)

/-- Explicit series definition of `kolbergSeriesPoly`. -/
theorem kolbergSeriesPoly_def (a : ℤ) (r : ℚ) (P : Polynomial ℝ) (x : ℝ) :
    kolbergSeriesPoly a r P x =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
        P.eval ((n + 1 : ℕ) : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rfl

/-- Vanishing of `kolbergSeriesPoly` at $x = 0$. -/
@[simp]
theorem kolbergSeriesPoly_zero (a : ℤ) (r : ℚ) (P : Polynomial ℝ) :
    kolbergSeriesPoly a r P 0 = 0 := by
  simp [kolbergSeriesPoly_def]

private lemma eval_map_ofReal_eq (P : Polynomial ℝ) (y : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (y : ℂ) = ((P.eval y : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, ← Complex.coe_algebraMap]
  simpa [Polynomial.eval₂_id] using
    (Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) y).symm

/-- Compatibility of `kolbergSeriesPolyComplex` and `kolbergSeriesPoly` along
$\mathbb{R} \to \mathbb{C}$. -/
theorem kolbergSeriesPolyComplex_ofReal (a : ℤ) (r : ℚ) (P : Polynomial ℝ) (x : ℝ) :
    kolbergSeriesPolyComplex a r (P.map (algebraMap ℝ ℂ)) (x : ℂ) =
      (kolbergSeriesPoly a r P x : ℂ) := by
  rw [kolbergSeriesPolyComplex_def, kolbergSeriesPoly_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hPe : (P.map (algebraMap ℝ ℂ)).eval ((n + 1 : ℕ) : ℂ) =
      ((P.eval ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simpa using eval_map_ofReal_eq P ((n + 1 : ℕ) : ℝ)
  rw [hPe]
  push_cast
  rfl

/-- Summability of Kolberg's real series `kolbergSeriesPoly` for $|x| < e^{-1}$. -/
theorem summable_kolbergSeriesPolyTerm (a : ℤ) (r : ℚ) (P : Polynomial ℝ) {x : ℝ}
    (hx : |x| < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
        P.eval ((n + 1 : ℕ) : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  rw [← Complex.summable_ofReal]
  refine (summable_kolbergSeriesPolyTerm_complex a r (P.map (algebraMap ℝ ℂ)) hxC).congr
    fun n ↦ ?_
  have hPe : (P.map (algebraMap ℝ ℂ)).eval ((n + 1 : ℕ) : ℂ) =
      ((P.eval ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simpa using eval_map_ofReal_eq P ((n + 1 : ℕ) : ℝ)
  rw [hPe]
  push_cast
  rfl

/-- **Real ratio test for Kolberg's series `S`**: for $P \neq 0$, the ratio $u_{n+1} / u_n$ of
$u_n = (n + r)^{n - a} P(n) / n!$ converges to $e$. -/
theorem tendsto_kolbergSeriesPoly_ratio (a : ℤ) (r : ℚ) {P : Polynomial ℝ} (hP : P ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        ((((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
            P.eval ((n + 1 : ℕ) : ℝ) / ((n + 1).factorial : ℝ)) /
          (((n : ℝ) + (r : ℝ)) ^ ((n : ℤ) - a) * P.eval (n : ℝ) / (n.factorial : ℝ)))
      atTop (𝓝 (Real.exp 1)) := by
  have hP_ne : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
  have hC := (Complex.continuous_re.tendsto (Complex.exp 1)).comp
    (tendsto_kolbergSeriesPoly_ratio_complex a r hP_ne)
  have hexp : (Complex.exp 1).re = Real.exp 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hexp] at hC
  refine hC.congr fun n ↦ ?_
  have hP1 : (P.map (algebraMap ℝ ℂ)).eval ((n + 1 : ℕ) : ℂ) =
      ((P.eval ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    simpa using eval_map_ofReal_eq P ((n + 1 : ℕ) : ℝ)
  have hP0 : (P.map (algebraMap ℝ ℂ)).eval (n : ℂ) = ((P.eval (n : ℝ) : ℝ) : ℂ) := by
    simpa using eval_map_ofReal_eq P (n : ℝ)
  have hcast :
      ((((((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
            P.eval ((n + 1 : ℕ) : ℝ) / ((n + 1).factorial : ℝ)) /
          (((n : ℝ) + (r : ℝ)) ^ ((n : ℤ) - a) * P.eval (n : ℝ) / (n.factorial : ℝ)) : ℝ) : ℂ) =
        ((((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
            (P.map (algebraMap ℝ ℂ)).eval ((n + 1 : ℕ) : ℂ) / ((n + 1).factorial : ℂ)) /
          (((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - a) *
            (P.map (algebraMap ℝ ℂ)).eval (n : ℂ) / (n.factorial : ℂ)) := by
    rw [hP1, hP0]
    push_cast
    rfl
  rw [Function.comp_apply, ← hcast, Complex.ofReal_re]

/-! ### 2. Real polynomial decompositions -/

private lemma natTrailingDegree_map_eq_of_injective {R S : Type*} [Semiring R] [Semiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpf : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
    refine le_antisymm ?_ ?_
    · refine Polynomial.natTrailingDegree_le_of_ne_zero ?_
      rw [Polynomial.coeff_map]
      exact fun h ↦ Polynomial.trailingCoeff_ne_zero.mpr hp (hf (h.trans (map_zero f).symm))
    · refine Polynomial.natTrailingDegree_le_of_ne_zero fun h0 ↦ ?_
      have := Polynomial.trailingCoeff_ne_zero.mpr hpf
      rw [Polynomial.trailingCoeff, Polynomial.coeff_map, h0, map_zero] at this
      exact this rfl

/-- **Real $T$-series decomposition for $r \neq 0$**: writing
$P(z) = \sum_{j=q}^m p_j (z + r)^j$ via $Q(z) = P(z - r)$, with $b = a - m$ and $c = a - q$,
$\sum_{k=b}^c p_{a - k} T_k(x, r) = S + r^{-a} P(0)$ for $|x| < e^{-1}$. -/
theorem kolbergSeriesPoly_T_decomp_of_ne_zero (a : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) (P : Polynomial ℝ)
    {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    let Q := P.comp (Polynomial.X - Polynomial.C (r : ℝ))
    let b := a - (Q.natDegree : ℤ)
    let c := a - (Q.natTrailingDegree : ℤ)
    ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergT k x (r : ℝ) =
      kolbergSeriesPoly a r P x + (r : ℝ) ^ (-a) * P.eval 0 := by
  intro Q b c
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hQ_map : Q.map φ = (P.map φ).comp (Polynomial.X - Polynomial.C (r : ℂ)) := by
    dsimp only [Q]; rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    simp [φ]
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := kolbergSeriesPolyComplex_decomp_of_ne_zero a hr0 hr (P.map φ) hxC
  dsimp only at hC
  rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective φ.injective,
    natTrailingDegree_map_eq_of_injective φ.injective] at hC
  dsimp only [φ] at hC
  apply Complex.ofReal_injective
  push_cast
  rw [← kolbergSeriesPolyComplex_ofReal, ← show (P.map (algebraMap ℝ ℂ)).eval 0 =
      ((P.eval 0 : ℝ) : ℂ) by simpa using eval_map_ofReal_eq P 0, ← hC]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← kolbergTComplex_ofReal, Polynomial.coeff_map]
  simp

/-- **Real $K$-series decomposition for $r \neq 0$** (correcting line 607 of the source paper):
for $0 < x < e^{-1}$, $\sum_{k=b}^c p_{a - k} f_k(x, r) = x^r (S + r^{-a} P(0))$. -/
theorem kolbergSeriesPoly_decomp_of_ne_zero (a : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) (P : Polynomial ℝ)
    {x : ℝ} (hx0 : 0 < x) (hx : x < (Real.exp 1)⁻¹) :
    let Q := P.comp (Polynomial.X - Polynomial.C (r : ℝ))
    let b := a - (Q.natDegree : ℤ)
    let c := a - (Q.natTrailingDegree : ℤ)
    ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergK k x (r : ℝ) =
      x ^ (r : ℝ) * (kolbergSeriesPoly a r P x + (r : ℝ) ^ (-a) * P.eval 0) := by
  intro Q b c
  have habs : |x| < (Real.exp 1)⁻¹ := by rwa [abs_of_pos hx0]
  rw [← kolbergSeriesPoly_T_decomp_of_ne_zero a hr0 hr P habs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kolbergK_def]; ring

/-- **Real decomposition for $r = 0$**: writing
$P(z) = \sum_{j=q}^m p_j z^j$, with $b = a - m$ and $c = a - q$,
$\sum_{k=b}^c p_{a - k} f_k^\vee(x) = S$ for $|x| < e^{-1}$. -/
theorem kolbergSeriesPoly_decomp_zero (a : ℤ) (P : Polynomial ℝ)
    {x : ℝ} (hx : |x| < (Real.exp 1)⁻¹) :
    let b := a - (P.natDegree : ℤ)
    let c := a - (P.natTrailingDegree : ℤ)
    ∑ k ∈ Finset.Icc b c, P.coeff (a - k).toNat * kolbergOpus2 k x =
      kolbergSeriesPoly a 0 P x := by
  intro b c
  let φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := kolbergSeriesPolyComplex_decomp_zero a (P.map φ) hxC
  dsimp only at hC
  rw [Polynomial.natDegree_map_eq_of_injective φ.injective,
    natTrailingDegree_map_eq_of_injective φ.injective] at hC
  apply Complex.ofReal_injective
  rw [← kolbergSeriesPolyComplex_ofReal, ← hC]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← kolbergOpus2Complex_ofReal, Polynomial.coeff_map]
  simp [φ]

/-! ### 3. Real main theorem (`Théorème`) -/

private lemma isAlgebraic_ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (x : ℂ) := by
  simpa using hx.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)

private lemma transcendental_of_ofReal {y : ℝ} (hy : Transcendental ℚ (y : ℂ)) :
    Transcendental ℚ y :=
  fun halg ↦ hy (isAlgebraic_ofReal halg)

/-- **Kolberg's Theorem (`Théorème`) over $\mathbb{R}$** (generalized to all $a \in \mathbb{Z}$):
for any integer $a \in \mathbb{Z}$, a rational $r \notin \{-1, -2, \dots, -a + 1\}$, a nonzero
polynomial $P$ with algebraic coefficients, and an algebraic $x \in \mathbb{R}$ with
$0 < |x| < e^{-1}$, `kolbergSeriesPoly a r P x` is transcendental over $\mathbb{Q}$. -/
theorem transcendental_kolbergSeriesPoly (a : ℤ) {r : ℚ}
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) {x : ℝ} (hx_alg : IsAlgebraic ℚ x)
    (hx0 : x ≠ 0) (hx : |x| < (Real.exp 1)⁻¹) :
    Transcendental ℚ (kolbergSeriesPoly a r P x) := by
  apply transcendental_of_ofReal
  rw [← kolbergSeriesPolyComplex_ofReal]
  have hP_ne : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
  have hP_algC : ∀ i : ℕ, IsAlgebraic ℚ ((P.map (algebraMap ℝ ℂ)).coeff i) := fun i ↦ by
    rw [Polynomial.coeff_map, Complex.coe_algebraMap]
    exact isAlgebraic_ofReal (hP_alg i)
  exact transcendental_kolbergSeriesPolyComplex a hr hP_ne hP_algC
    (isAlgebraic_ofReal hx_alg) (Complex.ofReal_ne_zero.mpr hx0)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)

/-! ### 4. Remark 1 (`a ≤ 0`, lines 676–678) -/

private lemma isAlgebraic_finsetSum {K : Type*} [Field K] [CharZero K] {ι : Type*}
    (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlgebraic_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isAlgebraic_coeff_mul {K : Type*} [Field K] [CharZero K]
    {P Q : Polynomial K} (hP : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    (hQ : ∀ i : ℕ, IsAlgebraic ℚ (Q.coeff i)) (i : ℕ) :
    IsAlgebraic ℚ ((P * Q).coeff i) := by
  rw [Polynomial.coeff_mul]
  exact isAlgebraic_finsetSum _ _ fun ij _ ↦ (hP ij.1).mul (hQ ij.2)

private lemma isAlgebraic_coeff_pow {K : Type*} [Field K] [CharZero K]
    {P : Polynomial K} (hP : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) (m i : ℕ) :
    IsAlgebraic ℚ ((P ^ m).coeff i) := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero]
  | succ m ih =>
    rw [pow_succ]
    exact isAlgebraic_coeff_mul ih hP i

private lemma isAlgebraic_coeff_X_add_C_rat {K : Type*} [Field K] [CharZero K]
    (r : ℚ) (i : ℕ) :
    IsAlgebraic ℚ ((Polynomial.X + Polynomial.C (r : K)).coeff i) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  exact IsAlgebraic.add (by split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero])
    (by split_ifs <;> [simpa using isAlgebraic_algebraMap (R := ℚ) (A := K) r;
      exact isAlgebraic_zero])

/-- **Remark 1 (`Remarques complémentaires 1`) complex series identity**: for $a \le 0$,
$(n + r)^{n - a} P(n) = (n + r)^{n - 1} Q(n)$ with $Q(z) = (z + r)^{-a + 1} P(z)$, giving
`kolbergSeriesPolyComplex a r P x = kolbergSeriesPolyComplex 1 r Q x`. -/
theorem kolbergSeriesPolyComplex_nonpos_eq {a : ℤ} (ha : a ≤ 0) (r : ℚ)
    (P : Polynomial ℂ) (x : ℂ) :
    kolbergSeriesPolyComplex a r P x =
      kolbergSeriesPolyComplex 1 r
        ((Polynomial.X + Polynomial.C (r : ℂ)) ^ (-a + 1).toNat * P) x := by
  rw [kolbergSeriesPolyComplex_def, kolbergSeriesPolyComplex_def]
  refine tsum_congr fun n ↦ ?_
  let k : ℕ := (-a + 1).toNat
  let z : ℂ := ((n + 1 : ℕ) : ℂ) + (r : ℂ)
  have h1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  have ha_eq : ((n + 1 : ℕ) : ℤ) - a = ((n + k : ℕ) : ℤ) := by omega
  have hzpow : z ^ (((n + 1 : ℕ) : ℤ) - a) = z ^ (((n + 1 : ℕ) : ℤ) - 1) * z ^ k := by
    rw [ha_eq, h1, zpow_natCast, zpow_natCast, pow_add]
  have hQ : (((Polynomial.X + Polynomial.C (r : ℂ)) ^ k * P).eval ((n + 1 : ℕ) : ℂ)) =
      z ^ k * P.eval ((n + 1 : ℕ) : ℂ) := by
    simp [z]
  change z ^ (((n + 1 : ℕ) : ℤ) - a) * P.eval ((n + 1 : ℕ) : ℂ) * x ^ (n + 1) /
      ((n + 1).factorial : ℂ) =
    z ^ (((n + 1 : ℕ) : ℤ) - 1) * _ * x ^ (n + 1) / ((n + 1).factorial : ℂ)
  rw [hQ, hzpow]; ring

/-- **Remark 1 (`Remarques complémentaires 1`) real series identity**: for $a \le 0$,
`kolbergSeriesPoly a r P x = kolbergSeriesPoly 1 r ((X + r) ^ (-a + 1).toNat * P) x`. -/
theorem kolbergSeriesPoly_nonpos_eq {a : ℤ} (ha : a ≤ 0) (r : ℚ)
    (P : Polynomial ℝ) (x : ℝ) :
    kolbergSeriesPoly a r P x =
      kolbergSeriesPoly 1 r
        ((Polynomial.X + Polynomial.C (r : ℝ)) ^ (-a + 1).toNat * P) x := by
  apply Complex.ofReal_injective
  rw [← kolbergSeriesPolyComplex_ofReal, ← kolbergSeriesPolyComplex_ofReal]
  have hmap : ((Polynomial.X + Polynomial.C (r : ℝ)) ^ (-a + 1).toNat * P).map
      (algebraMap ℝ ℂ) =
      (Polynomial.X + Polynomial.C (r : ℂ)) ^ (-a + 1).toNat * P.map (algebraMap ℝ ℂ) := by
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
  rw [hmap]
  exact kolbergSeriesPolyComplex_nonpos_eq ha r (P.map (algebraMap ℝ ℂ)) (x : ℂ)

/-- **Remark 1 (`Remarques complémentaires 1`) over $\mathbb{C}$**: Kolberg's theorem remains
valid for $a \le 0$ and every $r \in \mathbb{Q}$ (without exclusions), proved via the reduction
$Q(z) = (z + r)^{-a + 1} P(z)$ to $a = 1$. -/
theorem transcendental_kolbergSeriesPolyComplex_nonpos {a : ℤ} (ha : a ≤ 0) (r : ℚ)
    {P : Polynomial ℂ} (hP : P ≠ 0) (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    {x : ℂ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Transcendental ℚ (kolbergSeriesPolyComplex a r P x) := by
  let Q : Polynomial ℂ := (Polynomial.X + Polynomial.C (r : ℂ)) ^ (-a + 1).toNat * P
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_add_C_ne_zero (r : ℂ))) hP
  have hQ_alg : ∀ i : ℕ, IsAlgebraic ℚ (Q.coeff i) :=
    isAlgebraic_coeff_mul (isAlgebraic_coeff_pow (isAlgebraic_coeff_X_add_C_rat r) _) hP_alg
  rw [kolbergSeriesPolyComplex_nonpos_eq ha r P x]
  exact transcendental_kolbergSeriesPolyComplex 1 (fun _ hj1 hjt ↦ by omega)
    hQ_ne hQ_alg hx_alg hx0 hx

/-- **Remark 1 (`Remarques complémentaires 1`) over $\mathbb{R}$**: Kolberg's theorem remains
valid for $a \le 0$ and every $r \in \mathbb{Q}$ (without exclusions), proved via the reduction
$Q(z) = (z + r)^{-a + 1} P(z)$ to $a = 1$. -/
theorem transcendental_kolbergSeriesPoly_nonpos {a : ℤ} (ha : a ≤ 0) (r : ℚ)
    {P : Polynomial ℝ} (hP : P ≠ 0) (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    {x : ℝ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : |x| < (Real.exp 1)⁻¹) :
    Transcendental ℚ (kolbergSeriesPoly a r P x) := by
  let Q : Polynomial ℝ := (Polynomial.X + Polynomial.C (r : ℝ)) ^ (-a + 1).toNat * P
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Polynomial.X_add_C_ne_zero (r : ℝ))) hP
  have hQ_alg : ∀ i : ℕ, IsAlgebraic ℚ (Q.coeff i) :=
    isAlgebraic_coeff_mul (isAlgebraic_coeff_pow (isAlgebraic_coeff_X_add_C_rat r) _) hP_alg
  rw [kolbergSeriesPoly_nonpos_eq ha r P x]
  exact transcendental_kolbergSeriesPoly 1 (fun _ hj1 hjt ↦ by omega)
    hQ_ne hQ_alg hx_alg hx0 hx

/-! ### 5. Erratum witness for lines 151 and 607 (`L ≠ x^r S` when `P(0) ≠ 0`) -/

/-- **Exact corrected relation at $a = 1, P = 1$**: for $r \in \mathbb{Q} \setminus \{0\}$ and
$0 < x < e^{-1}$, $f_1(x, r) = x^r (S + r^{-1})$. -/
theorem kolbergK_one_eq_rpow_mul_kolbergSeriesPoly_add_inv {r : ℚ} (hr0 : r ≠ 0)
    {x : ℝ} (hx0 : 0 < x) (hx : x < (Real.exp 1)⁻¹) :
    kolbergK 1 x (r : ℝ) = x ^ (r : ℝ) * (kolbergSeriesPoly 1 r 1 x + (r : ℝ)⁻¹) := by
  have h := kolbergSeriesPoly_decomp_of_ne_zero 1 hr0 (fun _ hj1 hjt ↦ by omega) 1 hx0 hx
  dsimp only at h
  have hQ : (1 : Polynomial ℝ).comp (Polynomial.X - Polynomial.C (r : ℝ)) = 1 :=
    Polynomial.one_comp
  rw [hQ, Polynomial.natDegree_one, Polynomial.natTrailingDegree_one, Nat.cast_zero, sub_zero,
    show Finset.Icc (1 : ℤ) 1 = {1} from rfl, Finset.sum_singleton, sub_self, Int.toNat_zero,
    AddMonoidAlgebra.coeff_one_zero, one_mul, Polynomial.eval_one, mul_one, zpow_neg_one] at h
  exact h

/-- **Refutation of $L = x^r S$ (lines 151 and 607) whenever $P(0) \neq 0$**: under all
hypotheses of Kolberg's theorem with $r \neq 0$, $0 < x < e^{-1}$, and $P(0) \neq 0$, the
combination $L = \sum_{k=b}^c p_{a - k} f_k(x, r)$ strictly differs from $x^r S$ by the $n = 0$
term $x^r r^{-a} P(0)$. -/
theorem not_kolbergL_eq_rpow_mul_kolbergSeriesPoly_of_eval_zero_ne_zero
    (a : ℤ) {r : ℚ} (hr0 : r ≠ 0) (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ))
    {P : Polynomial ℝ} (hP0 : P.eval 0 ≠ 0) {x : ℝ} (hx0 : 0 < x) (hx : x < (Real.exp 1)⁻¹) :
    let Q := P.comp (Polynomial.X - Polynomial.C (r : ℝ))
    let b := a - (Q.natDegree : ℤ)
    let c := a - (Q.natTrailingDegree : ℤ)
    ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergK k x (r : ℝ) ≠
      x ^ (r : ℝ) * kolbergSeriesPoly a r P x := by
  intro Q b c heq
  have h := kolbergSeriesPoly_decomp_of_ne_zero a hr0 hr P hx0 hx
  dsimp only at h
  rw [heq, mul_add] at h
  have hdiff : x ^ (r : ℝ) * ((r : ℝ) ^ (-a) * P.eval 0) = 0 := by linarith
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
  exact mul_ne_zero (Real.rpow_pos_of_pos hx0 _).ne'
    (mul_ne_zero (zpow_ne_zero (-a) hrR) hP0) hdiff

/-- **Concrete witness at $a = 1, r = 1, P = 1, x = 1 / 4$**: all hypotheses of Kolberg's
theorem hold, $f_1(1/4, 1) = \frac{1}{4}(S + 1)$, and $f_1(1/4, 1) \neq \frac{1}{4} S$. -/
theorem kolbergK_one_quarter_ne_mul_kolbergSeriesPoly :
    (0 : ℤ) < 1 ∧ (∀ j : ℕ, 1 ≤ j → (j : ℤ) < 1 → (1 : ℚ) ≠ -(j : ℚ)) ∧
      (1 : Polynomial ℝ) ≠ 0 ∧ (∀ i : ℕ, IsAlgebraic ℚ ((1 : Polynomial ℝ).coeff i)) ∧
      IsAlgebraic ℚ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≠ 0 ∧ |(1 / 4 : ℝ)| < (Real.exp 1)⁻¹ ∧
      kolbergK 1 (1 / 4 : ℝ) (1 : ℚ) =
        (1 / 4 : ℝ) ^ ((1 : ℚ) : ℝ) * (kolbergSeriesPoly 1 1 1 (1 / 4 : ℝ) + ((1 : ℚ) : ℝ)⁻¹) ∧
      kolbergK 1 (1 / 4 : ℝ) (1 : ℚ) ≠
        (1 / 4 : ℝ) ^ ((1 : ℚ) : ℝ) * kolbergSeriesPoly 1 1 1 (1 / 4 : ℝ) := by
  have hx0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hx_lt : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [one_div] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).mpr he4
  have hx_abs : |(1 / 4 : ℝ)| < (Real.exp 1)⁻¹ := by rwa [abs_of_pos hx0]
  have h1_alg : ∀ i : ℕ, IsAlgebraic ℚ ((1 : Polynomial ℝ).coeff i) := fun i ↦ by
    rw [Polynomial.coeff_one]
    split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero]
  have hL := not_kolbergL_eq_rpow_mul_kolbergSeriesPoly_of_eval_zero_ne_zero
    1 one_ne_zero (fun _ hj1 hjt ↦ by omega) (P := (1 : Polynomial ℝ)) (by simp) hx0 hx_lt
  dsimp only at hL
  rw [Polynomial.one_comp, Polynomial.natDegree_one, Polynomial.natTrailingDegree_one,
    Nat.cast_zero, sub_zero, show Finset.Icc (1 : ℤ) 1 = {1} from rfl, Finset.sum_singleton,
    sub_self, Int.toNat_zero, AddMonoidAlgebra.coeff_one_zero, one_mul] at hL
  refine ⟨zero_lt_one, fun _ hj1 hjt ↦ by omega, one_ne_zero, h1_alg, ?_, by norm_num,
    hx_abs, kolbergK_one_eq_rpow_mul_kolbergSeriesPoly_add_inv one_ne_zero hx0 hx_lt, hL⟩
  simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 4 : ℚ)

/-! ### 6. Real rational representation `L(t e^{-t}) = t^r g(t)` and transcendence witness -/

private lemma ratFunc_eval_finsetSum_real.{u} {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (t : L) {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, (f i).denom.eval₂ φ t ≠ 0) :
    (∑ i ∈ s, f i).denom.eval₂ φ t ≠ 0 ∧
      RatFunc.eval φ t (∑ i ∈ s, f i) = ∑ i ∈ s, RatFunc.eval φ t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_den := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_den, hs_eval⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hsum_den : (f a + ∑ i ∈ s, f i).denom.eval₂ φ t ≠ 0 := fun h0 ↦
      mul_ne_zero ha_den hs_den <| by
        rw [← Polynomial.eval₂_mul]
        exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t (RatFunc.denom_add_dvd _ _) h0
    rw [Finset.sum_insert ha]
    exact ⟨hsum_den, by rw [RatFunc.eval_add φ t ha_den hs_den, hs_eval, Finset.sum_insert ha]⟩

private lemma ratFunc_denom_C_mul_real {K : Type*} [Field K] (c : K) (g : RatFunc K) :
    (RatFunc.C c * g).denom ∣ g.denom := by
  have h := RatFunc.denom_mul_dvd (RatFunc.C c) g
  rwa [RatFunc.denom_C, one_mul] at h

private noncomputable def kolbergRatPieceReal (k : ℤ) (r : ℚ) : RatFunc ℚ :=
  if 1 ≤ k then
    let m : ℕ := (k - 1).toNat
    algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (m + 1),
      Polynomial.C (RatFunc.eval (RingHom.id ℚ) r ((kolbergPolyQ m).coeff j)) *
        Polynomial.X ^ j)
  else
    let m : ℕ := (-k).toNat
    algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (((kolbergPolyP m).coeff j).eval r) * (1 - Polynomial.X) ^ (m - j)) /
      algebraMap ℚ[X] (RatFunc ℚ) ((1 - Polynomial.X) ^ (2 * m + 1))

private lemma kolbergRatPieceReal_denom_eval₂_ne_zero {L : Type*} [Field L] (φ : ℚ →+* L)
    (k : ℤ) (r : ℚ) {t : L} (ht : 1 - t ≠ 0) :
    (kolbergRatPieceReal k r).denom.eval₂ φ t ≠ 0 := by
  by_cases hk : 1 ≤ k
  · simp only [kolbergRatPieceReal, ite_eq_left hk, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero
  · let Q : Polynomial ℚ := (1 - Polynomial.X) ^ (2 * (-k).toNat + 1)
    have hQ0 : Q ≠ 0 := pow_ne_zero _ fun h ↦ by
      have := congrArg (Polynomial.eval 0) h; simp at this
    have hdvd : (kolbergRatPieceReal k r).denom ∣ Q := by
      simp only [kolbergRatPieceReal, ite_eq_right hk]
      exact (RatFunc.denom_dvd hQ0).mpr ⟨_, rfl⟩
    intro h0
    have hQe := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t hdvd h0
    dsimp only [Q] at hQe
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at hQe
    exact pow_ne_zero _ ht hQe

private lemma ratFunc_eval_map_self_real {L : Type} [Field L] (f : ℚ →+* L) (r : ℚ)
    (c : RatFunc ℚ) :
    RatFunc.eval f (f r) c = f (RatFunc.eval (RingHom.id ℚ) r c) := by
  rw [RatFunc.eval, RatFunc.eval, map_div₀]
  have h1 : c.num.eval₂ f (f r) = f (c.num.eval r) := by
    rw [← Polynomial.eval₂_id (p := c.num), Polynomial.hom_eval₂, RingHom.comp_id]
  have h2 : c.denom.eval₂ f (f r) = f (c.denom.eval r) := by
    rw [← Polynomial.eval₂_id (p := c.denom), Polynomial.hom_eval₂, RingHom.comp_id]
  rw [h1, h2]; rfl

private lemma eval_kolbergRatPieceReal_eq (k : ℤ) {r : ℚ}
    (hr_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ)) (hr0 : r ≠ 0)
    {t : ℝ} (ht : 1 - t ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℝ) t (kolbergRatPieceReal k r) =
      RatFunc.eval (algebraMap ℚ ℝ) t (kolbergRatFuncAt k r) := by
  by_cases hk : 1 ≤ k
  · let m : ℕ := (k - 1).toNat
    have hr_add : ∀ j : ℕ, j ≤ m → r + (j : ℚ) ≠ 0 := fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; simpa using hr0
      · exact fun h0 ↦ hr_poles j (by omega) (by omega) (eq_neg_of_add_eq_zero_left h0)
    rw [show k = (m : ℤ) + 1 by omega, eval_kolbergRatFuncAt_succ_nat (algebraMap ℚ ℝ) m hr_add t]
    simp only [kolbergRatPieceReal, ite_eq_left (by omega : (1 : ℤ) ≤ (m : ℤ) + 1),
      show ((m : ℤ) + 1 - 1).toNat = m by omega]
    rw [RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_finsetSum]
    rw [Polynomial.sum_def, Finset.sum_subset (s₂ := Finset.range (m + 1))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((natDegree_kolbergPolyQ m) ▸ Polynomial.le_natDegree_of_mem_supp j hj)))
      (fun j _ hj ↦ by simp [Polynomial.notMem_support_iff.mp hj])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [ratFunc_eval_map_self_real (algebraMap ℚ ℝ) r]
  · let m : ℕ := (-k).toNat
    rw [show k = -(m : ℤ) by omega, eval_kolbergRatFuncAt_neg_nat (algebraMap ℚ ℝ) m r ht]
    simp only [kolbergRatPieceReal, ite_eq_right (by omega : ¬ (1 : ℤ) ≤ -(m : ℤ)), neg_neg,
      Int.toNat_natCast]
    rw [ratFunc_eval_div_algebraMap (algebraMap ℚ ℝ) _ _ (by
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
        exact pow_ne_zero _ ht),
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_eq_sum_range' _ (n := m + 1)
        (by rw [natDegree_kolbergPolyP]; exact Nat.lt_succ_self m),
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.eval_map]
    have hcoeff : (algebraMap ℚ ℝ) (((kolbergPolyP m).coeff j).eval r) =
        ((kolbergPolyP m).coeff j).eval₂ (algebraMap ℚ ℝ) (algebraMap ℚ ℝ r) := by
      rw [← Polynomial.eval₂_id (p := (kolbergPolyP m).coeff j), Polynomial.hom_eval₂,
        RingHom.comp_id]
    have hexp : (1 - t) ^ (m - j) / (1 - t) ^ (2 * m + 1) =
        (1 - t) ^ (-((m : ℤ) + 1)) * ((1 - t)⁻¹) ^ j := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ht, inv_pow, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ ht]; congr 1; omega
    rw [hcoeff, mul_div_assoc, hexp]; ring

private noncomputable def ratFuncAlgMapReal : RatFunc ℚ →+* RatFunc (algebraicClosure ℚ ℝ) :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ (algebraicClosure ℚ ℝ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ (algebraicClosure ℚ ℝ)).injective))

private lemma mapRatFunc_denom_eval₂_ne_zero_real {K L : Type*} [Field K] [Field L]
    (f : ℚ →+* K)
    (hf : nonZeroDivisors (Polynomial ℚ) ≤
      (nonZeroDivisors (Polynomial K)).comap (Polynomial.mapRingHom f))
    (φ : K →+* L) (t : L) (g₀ : RatFunc ℚ) (hg₀ : g₀.denom.eval₂ (φ.comp f) t ≠ 0) :
    (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g₀).denom.eval₂ φ t ≠ 0 := by
  let ψ := RatFunc.mapRingHom (Polynomial.mapRingHom f) hf
  have hden0 : g₀.denom.map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff f.injective).mpr (RatFunc.denom_ne_zero g₀)
  have hdiv : ψ g₀ = algebraMap K[X] (RatFunc K) (g₀.num.map f) /
      algebraMap K[X] (RatFunc K) (g₀.denom.map f) := by
    conv_lhs => rw [← RatFunc.num_div_denom g₀]
    simpa [ψ, RatFunc.coe_mapRingHom_eq_coe_map] using
      RatFunc.map_apply_div (Polynomial.mapRingHom f) hf g₀.num g₀.denom
  have hdvd : (ψ g₀).denom ∣ g₀.denom.map f := (RatFunc.denom_dvd hden0).mpr ⟨g₀.num.map f, hdiv⟩
  intro h0; apply hg₀; rw [← Polynomial.eval₂_map]
  exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t hdvd h0

private lemma evalAlgRatFunc_sum_C_mul_ratFuncAlgMapReal {ι : Type*} (s : Finset ι)
    (c : ι → algebraicClosure ℚ ℝ) (f : ι → RatFunc ℚ) {t : ℝ}
    (ht : ∀ k ∈ s, (f k).denom.eval₂ (algebraMap ℚ ℝ) t ≠ 0) :
    Real.evalAlgRatFunc (∑ k ∈ s, RatFunc.C (c k) * ratFuncAlgMapReal (f k)) t =
      ∑ k ∈ s, (algebraMap (algebraicClosure ℚ ℝ) ℝ (c k)) *
        RatFunc.eval (algebraMap ℚ ℝ) t (f k) := by
  let φ := algebraMap (algebraicClosure ℚ ℝ) ℝ
  have hmap_den : ∀ k ∈ s, (ratFuncAlgMapReal (f k)).denom.eval₂ φ t ≠ 0 := fun k hk ↦ by
    refine mapRatFunc_denom_eval₂_ne_zero_real (algebraMap ℚ (algebraicClosure ℚ ℝ)) _ φ t _ ?_
    rw [← IsScalarTower.algebraMap_eq ℚ (algebraicClosure ℚ ℝ) ℝ]; exact ht k hk
  have hterm_den : ∀ k ∈ s, (RatFunc.C (c k) * ratFuncAlgMapReal (f k)).denom.eval₂ φ t ≠ 0 :=
    fun k hk h0 ↦ hmap_den k hk
      (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t (ratFunc_denom_C_mul_real _ _) h0)
  rw [Real.evalAlgRatFunc_def, (ratFunc_eval_finsetSum_real φ t s _ hterm_den).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [RatFunc.eval_mul φ t (by simp) (hmap_den k hk), RatFunc.eval_C, ← Real.evalAlgRatFunc_def]
  congr 1
  exact Real.evalAlgRatFunc_map_rat (f k) t

private noncomputable def liftAlgPolyReal (P : Polynomial ℝ)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) : Polynomial (algebraicClosure ℚ ℝ) :=
  ∑ i ∈ P.support,
    Polynomial.monomial i (⟨P.coeff i, (hP_alg i).isIntegral⟩ : algebraicClosure ℚ ℝ)

private lemma liftAlgPolyReal_map (P : Polynomial ℝ)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    (liftAlgPolyReal P hP_alg).map (algebraMap (algebraicClosure ℚ ℝ) ℝ) = P := by
  rw [liftAlgPolyReal, Polynomial.map_sum]; simp_rw [Polynomial.map_monomial]
  exact P.as_sum_support.symm

private def algClosureRealToComplex : algebraicClosure ℚ ℝ →+* algebraicClosure ℚ ℂ where
  toFun x := ⟨((x : ℝ) : ℂ), x.2.algebraMap⟩
  map_one' := Subtype.ext Complex.ofReal_one
  map_mul' x y := Subtype.ext (Complex.ofReal_mul (x : ℝ) (y : ℝ))
  map_zero' := Subtype.ext Complex.ofReal_zero
  map_add' x y := Subtype.ext (Complex.ofReal_add (x : ℝ) (y : ℝ))

private noncomputable def mapRatFuncRealToComplex :
    RatFunc (algebraicClosure ℚ ℝ) →+* RatFunc (algebraicClosure ℚ ℂ) :=
  RatFunc.mapRingHom (Polynomial.mapRingHom algClosureRealToComplex)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ algClosureRealToComplex.injective))

private lemma complex_evalAlgRatFunc_mapRatFuncRealToComplex
    (g : RatFunc (algebraicClosure ℚ ℝ)) (t : ℝ) :
    Complex.evalAlgRatFunc (mapRatFuncRealToComplex g) (t : ℂ) =
      ((Real.evalAlgRatFunc g t : ℝ) : ℂ) := by
  rw [Complex.evalAlgRatFunc_def, mapRatFuncRealToComplex, RatFunc.eval_mapRingHom]
  have hcomp :
      (algebraMap (algebraicClosure ℚ ℂ) ℂ).comp algClosureRealToComplex =
        (algebraMap ℝ ℂ).comp (algebraMap (algebraicClosure ℚ ℝ) ℝ) := by
    ext x; rfl
  rw [hcomp, Real.evalAlgRatFunc_def, RatFunc.eval, RatFunc.eval, Complex.ofReal_div,
    ← Complex.coe_algebraMap, ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂]

private lemma eq_of_evalAlgRatFunc_eq_seq {g₁ g₂ : RatFunc (algebraicClosure ℚ ℂ)}
    {u : ℕ → ℂ} (hu : Function.Injective u)
    (h : ∀ j : ℕ, Complex.evalAlgRatFunc g₁ (u j) = Complex.evalAlgRatFunc g₂ (u j)) :
    g₁ = g₂ := by
  let K := algebraicClosure ℚ ℂ
  let φ : K →+* ℂ := algebraMap K ℂ
  let D : Polynomial ℂ := g₁.denom.map φ * g₂.denom.map φ
  have hD1 : g₁.denom.map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr (RatFunc.denom_ne_zero g₁)
  have hD2 : g₂.denom.map φ ≠ 0 :=
    (Polynomial.map_ne_zero_iff φ.injective).mpr (RatFunc.denom_ne_zero g₂)
  have hD : D ≠ 0 := mul_ne_zero hD1 hD2
  let H : Polynomial K := g₁.num * g₂.denom - g₂.num * g₁.denom
  let P₀ : Polynomial ℂ := H.map φ * D
  have hP₀_eval : ∀ j : ℕ, P₀.eval (u j) = 0 := fun j ↦ by
    have hj := h j
    simp only [Complex.evalAlgRatFunc_def, RatFunc.eval] at hj
    simp only [P₀, H, D, Polynomial.eval_mul, Polynomial.eval_map]
    by_cases h1 : g₁.denom.eval₂ φ (u j) = 0
    · simp [h1]
    · by_cases h2 : g₂.denom.eval₂ φ (u j) = 0
      · simp [h2]
      · have hcross : g₁.num.eval₂ φ (u j) * g₂.denom.eval₂ φ (u j) =
            g₂.num.eval₂ φ (u j) * g₁.denom.eval₂ φ (u j) :=
          (div_eq_div_iff h1 h2).mp hj
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, hcross, sub_self, zero_mul]
  have hP₀ : P₀ = 0 := by
    by_contra hP₀_ne
    let S : Finset ℂ := (Finset.range (P₀.natDegree + 1)).image u
    have hsub : S ⊆ P₀.roots.toFinset := fun z hz ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₀_ne).mpr (hP₀_eval j))
    have hcard := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P₀.roots)
    rw [Finset.card_image_of_injective _ hu, Finset.card_range] at hcard
    linarith [Polynomial.card_roots' P₀]
  have hH_map : H.map φ = 0 := (mul_eq_zero.mp hP₀).resolve_right hD
  have hH : H = 0 := Polynomial.map_injective φ φ.injective (by simpa using hH_map)
  have hnum_eq : g₁.num * g₂.denom = g₂.num * g₁.denom := sub_eq_zero.mp hH
  have hd1 : algebraMap K[X] (RatFunc K) g₁.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g₁)
  have hd2 : algebraMap K[X] (RatFunc K) g₂.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g₂)
  rw [← RatFunc.num_div_denom g₁, ← RatFunc.num_div_denom g₂, div_eq_div_iff hd1 hd2,
    ← map_mul, ← map_mul, hnum_eq]

/-- **Real rational representation for $r \neq 0$** (`main.tex`, lines 151 and 610): for
$r \in \mathbb{Q} \setminus \{0\}$ avoiding $\{-1, \dots, -(a - 1)\}$ and $P \neq 0$ with real
algebraic coefficients, there exists a nonzero rational function $g \in (\overline{\mathbb{Q}} \cap
\mathbb{R})(t)$ with $r \notin E(g)$ such that
$\sum_{k=b}^c p_{a - k} F_k(t, r) = t^r g(t)$ for all $t \in (0, 1)$. -/
theorem kolbergL_comp_eq_rpow_mul_evalAlgRatFunc_of_ne_zero (a : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ g : RatFunc (algebraicClosure ℚ ℝ),
      g ≠ 0 ∧ (∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) ∧
        ∀ {t : ℝ}, 0 < t → t < 1 →
          let Q := P.comp (Polynomial.X - Polynomial.C (r : ℝ))
          let b := a - (Q.natDegree : ℤ)
          let c := a - (Q.natTrailingDegree : ℤ)
          ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergF k t (r : ℝ) =
            t ^ (r : ℝ) * Real.evalAlgRatFunc g t := by
  let K := algebraicClosure ℚ ℝ
  let φ : K →+* ℝ := algebraMap K ℝ
  let Q_alg := (liftAlgPolyReal P hP_alg).comp (Polynomial.X - Polynomial.C (algebraMap ℚ K r))
  let Q := P.comp (Polynomial.X - Polynomial.C (r : ℝ))
  have hQ_map : Q_alg.map φ = Q := by
    dsimp only [Q_alg, Q]; rw [Polynomial.map_comp, liftAlgPolyReal_map, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]; rfl
  have hdeg : Q.natDegree = Q_alg.natDegree := by
    rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective φ.injective]
  have htrail : Q.natTrailingDegree = Q_alg.natTrailingDegree := by
    rw [← hQ_map, natTrailingDegree_map_eq_of_injective φ.injective]
  let b : ℤ := a - (Q_alg.natDegree : ℤ)
  let c : ℤ := a - (Q_alg.natTrailingDegree : ℤ)
  let g : RatFunc K := ∑ k ∈ Finset.Icc b c,
    RatFunc.C (Q_alg.coeff (a - k).toNat) * ratFuncAlgMapReal (kolbergRatPieceReal k r)
  have hid : ∀ {t : ℝ}, 0 < t → t < 1 →
      ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergF k t (r : ℝ) =
        t ^ (r : ℝ) * Real.evalAlgRatFunc g t := by
    intro t ht0 ht1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
    rw [evalAlgRatFunc_sum_C_mul_ratFuncAlgMapReal _ _ _
        (fun k _ ↦ kolbergRatPieceReal_denom_eval₂_ne_zero (algebraMap ℚ ℝ) k r h1t),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ a := by rw [Finset.mem_Icc] at hk; dsimp only [c] at hk; omega
    have hk_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ) := fun j hj1 hjk ↦
      hr j hj1 (lt_of_lt_of_le hjk hk_le)
    rw [kolbergF_eq_rpow_mul_evalRatFunc k hr0 hk_poles ht0 ht1,
      ← eval_kolbergRatPieceReal_eq k hk_poles hr0 h1t, ← hQ_map, Polynomial.coeff_map]
    change _ = t ^ (r : ℝ) * (φ (Q_alg.coeff (a - k).toNat) * _); ring
  have hP_ne : P.map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
  have hP_algC : ∀ i : ℕ, IsAlgebraic ℚ ((P.map (algebraMap ℝ ℂ)).coeff i) := fun i ↦ by
    rw [Polynomial.coeff_map, Complex.coe_algebraMap]
    exact isAlgebraic_ofReal (hP_alg i)
  obtain ⟨g', hg'_ne, hg'_exc, hg'_id⟩ :=
    kolbergSeriesPolyComplex_comp_eq_exp_mul_evalAlgRatFunc_of_ne_zero a hr0 hr hP_ne hP_algC
  let u : ℕ → ℂ := fun j ↦ ((1 / ((j + 10 : ℕ) : ℝ) : ℝ) : ℂ)
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    have h1 : (1 / ((i + 10 : ℕ) : ℝ) : ℝ) = 1 / ((j + 10 : ℕ) : ℝ) :=
      Complex.ofReal_injective hij
    have h2 : ((i + 10 : ℕ) : ℝ) = ((j + 10 : ℕ) : ℝ) := by simpa using congrArg Inv.inv h1
    exact Nat.add_right_cancel (Nat.cast_injective h2)
  have hg_eq : mapRatFuncRealToComplex g = g' := by
    refine eq_of_evalAlgRatFunc_eq_seq hu_inj fun j ↦ ?_
    let tj : ℝ := 1 / ((j + 10 : ℕ) : ℝ)
    have htj0 : 0 < tj := by positivity
    have htj1 : tj < 1 := by dsimp only [tj]; rw [one_div, inv_lt_one_iff₀]; right; norm_cast; omega
    let xj : ℝ := tj * Real.exp (-tj)
    have hxj0 : 0 < xj := mul_pos htj0 (Real.exp_pos _)
    have hxj_lt : xj < (Real.exp 1)⁻¹ := Real.mul_exp_neg_lt_exp_neg_one htj0.le htj1
    have hL_f := hid htj0 htj1
    have hL_k := kolbergSeriesPoly_decomp_of_ne_zero a hr0 hr P hxj0 hxj_lt
    dsimp only [Q] at hL_k
    rw [hdeg, htrail] at hL_k
    have hfk : ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergF k tj (r : ℝ) =
        ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergK k xj (r : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [kolbergF_def]
    have hx_pow : xj ^ (r : ℝ) = tj ^ (r : ℝ) * Real.exp (-(r : ℝ) * tj) := by
      dsimp only [xj]
      rw [Real.mul_rpow htj0.le (Real.exp_pos (-tj)).le, ← Real.exp_mul]; ring
    have h_real_ev : Real.evalAlgRatFunc g tj =
        Real.exp (-(r : ℝ) * tj) * (kolbergSeriesPoly a r P xj + (r : ℝ) ^ (-a) * P.eval 0) := by
      apply mul_left_cancel₀ (Real.rpow_pos_of_pos htj0 (r : ℝ)).ne'
      rw [← hL_f, hfk, hL_k, hx_pow, mul_assoc]
    have h_real_exp : Real.exp ((r : ℝ) * tj) * Real.evalAlgRatFunc g tj =
        kolbergSeriesPoly a r P xj + (r : ℝ) ^ (-a) * P.eval 0 := by
      rw [h_real_ev, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    obtain ⟨hu1, hux⟩ := mem_treeDomain_iff.mp (ofReal_mem_treeDomain htj0.le htj1)
    have hC1 : Complex.exp ((r : ℂ) * u j) *
        Complex.evalAlgRatFunc (mapRatFuncRealToComplex g) (u j) =
        kolbergSeriesPolyComplex a r (P.map (algebraMap ℝ ℂ)) (u j * Complex.exp (-u j)) +
          (r : ℂ) ^ (-a) * (P.map (algebraMap ℝ ℂ)).eval 0 := by
      have hcast := congrArg (algebraMap ℝ ℂ) h_real_exp
      have hP0 : (P.map (algebraMap ℝ ℂ)).eval 0 = ((P.eval 0 : ℝ) : ℂ) := by
        simpa using eval_map_ofReal_eq P 0
      have hxjC : u j * Complex.exp (-u j) = (xj : ℂ) := by
        dsimp only [u, xj, tj]; simp [Complex.ofReal_exp]
      rw [complex_evalAlgRatFunc_mapRatFuncRealToComplex g tj, hxjC,
        kolbergSeriesPolyComplex_ofReal, hP0]
      simpa [u, tj, Complex.ofReal_exp] using hcast
    have hC2 := hg'_id hu1 hux
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hC1.trans hC2)
  refine ⟨g, fun hg0 ↦ hg'_ne ?_, fun n hn ↦ ?_, fun ht0 ht1 ↦ ?_⟩
  · rw [← hg_eq, hg0, map_zero]
  · have hex := RatFunc.exceptionalExponents_map algClosureRealToComplex
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ algClosureRealToComplex.injective)) g
    change RatFunc.exceptionalExponents (mapRatFuncRealToComplex g) =
      RatFunc.exceptionalExponents g at hex
    rw [← hex, hg_eq] at hn
    exact hg'_exc n hn
  · dsimp only
    rw [hdeg, htrail]
    exact hid ht0 ht1

/-- **Real rational identity for $r = 0$** (`main.tex`, line 644): for $P \neq 0$ with real
algebraic coefficients, there exists a non-constant rational function
$g \in (\overline{\mathbb{Q}} \cap \mathbb{R})(t)$ ($0 \notin E(g)$) such that
$S(t e^{-t}) = g(t)$ for all $t \in \mathbb{R}$ with $|t| < 1$ and $|t e^{-t}| < e^{-1}$. -/
theorem kolbergSeriesPoly_comp_eq_evalAlgRatFunc_zero (a : ℤ) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ g : RatFunc (algebraicClosure ℚ ℝ),
      0 ∉ RatFunc.exceptionalExponents g ∧
        ∀ {t : ℝ}, |t| < 1 → |t * Real.exp (-t)| < (Real.exp 1)⁻¹ →
          kolbergSeriesPoly a 0 P (t * Real.exp (-t)) = Real.evalAlgRatFunc g t := by
  let K := algebraicClosure ℚ ℝ
  let φ : K →+* ℝ := algebraMap K ℝ
  let P_alg := liftAlgPolyReal P hP_alg
  have hP_map : P_alg.map φ = P := liftAlgPolyReal_map P hP_alg
  have hdeg : P.natDegree = P_alg.natDegree := by
    rw [← hP_map, Polynomial.natDegree_map_eq_of_injective φ.injective]
  have htrail : P.natTrailingDegree = P_alg.natTrailingDegree := by
    rw [← hP_map, natTrailingDegree_map_eq_of_injective φ.injective]
  let b : ℤ := a - (P_alg.natDegree : ℤ)
  let c : ℤ := a - (P_alg.natTrailingDegree : ℤ)
  let g : RatFunc K := ∑ k ∈ Finset.Icc b c,
    RatFunc.C (P_alg.coeff (a - k).toNat) * ratFuncAlgMapReal (kolbergOpus2RatFunc k)
  have hid : ∀ {t : ℝ}, |t| < 1 → |t * Real.exp (-t)| < (Real.exp 1)⁻¹ →
      kolbergSeriesPoly a 0 P (t * Real.exp (-t)) = Real.evalAlgRatFunc g t := by
    intro t ht1 htx
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, abs_one] at ht1
      exact lt_irrefl _ ht1
    have hdecomp := kolbergSeriesPoly_decomp_zero a P htx
    dsimp only at hdecomp
    rw [hdeg, htrail] at hdecomp
    rw [← hdecomp, evalAlgRatFunc_sum_C_mul_ratFuncAlgMapReal _ _ _
      (fun k _ ↦ kolbergOpus2RatFunc_denom_eval₂_ne_zero (algebraMap ℚ ℝ) k h1t)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← kolbergOpus2F_def, kolbergOpus2F_eq_evalRatFunc k ht1 htx, ← hP_map, Polynomial.coeff_map]
  obtain ⟨g', hg'_exc, hg'_id⟩ := kolbergSeriesPolyComplex_comp_eq_evalAlgRatFunc_zero a
    ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP)
    fun i ↦ by
      simpa only [Polynomial.coeff_map, Complex.coe_algebraMap] using isAlgebraic_ofReal (hP_alg i)
  let u : ℕ → ℂ := fun j ↦ ((1 / ((j + 10 : ℕ) : ℝ) : ℝ) : ℂ)
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    have h1 : (1 / ((i + 10 : ℕ) : ℝ) : ℝ) = 1 / ((j + 10 : ℕ) : ℝ) :=
      Complex.ofReal_injective hij
    have h2 : ((i + 10 : ℕ) : ℝ) = ((j + 10 : ℕ) : ℝ) := by simpa using congrArg Inv.inv h1
    exact Nat.add_right_cancel (Nat.cast_injective h2)
  have hg_eq : mapRatFuncRealToComplex g = g' := by
    refine eq_of_evalAlgRatFunc_eq_seq hu_inj fun j ↦ ?_
    let tj : ℝ := 1 / ((j + 10 : ℕ) : ℝ)
    have htj0 : 0 < tj := by positivity
    have htj1 : tj < 1 := by
      dsimp only [tj]
      rw [one_div, inv_lt_one_iff₀]
      right
      norm_cast
      omega
    have htj_abs : |tj| < 1 := by rwa [abs_of_pos htj0]
    let xj : ℝ := tj * Real.exp (-tj)
    have hxj0 : 0 ≤ xj := mul_nonneg htj0.le (Real.exp_pos _).le
    have hxj_lt : xj < (Real.exp 1)⁻¹ := Real.mul_exp_neg_lt_exp_neg_one htj0.le htj1
    have hxj_abs : |xj| < (Real.exp 1)⁻¹ := by rwa [abs_of_nonneg hxj0]
    have h_real := hid htj_abs hxj_abs
    obtain ⟨hu1, hux⟩ := mem_treeDomain_iff.mp (ofReal_mem_treeDomain htj0.le htj1)
    have hC1 : Complex.evalAlgRatFunc (mapRatFuncRealToComplex g) (u j) =
        kolbergSeriesPolyComplex a 0 (P.map (algebraMap ℝ ℂ)) (u j * Complex.exp (-u j)) := by
      have hxjC : u j * Complex.exp (-u j) = (xj : ℂ) := by
        dsimp only [u, xj, tj]
        simp [Complex.ofReal_exp]
      rw [complex_evalAlgRatFunc_mapRatFuncRealToComplex g tj, hxjC,
        kolbergSeriesPolyComplex_ofReal, h_real]
    exact hC1.trans (hg'_id hu1 hux)
  refine ⟨g, fun h0 ↦ hg'_exc ?_, hid⟩
  have hex := RatFunc.exceptionalExponents_map algClosureRealToComplex
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ algClosureRealToComplex.injective)) g
  change RatFunc.exceptionalExponents (mapRatFuncRealToComplex g) =
    RatFunc.exceptionalExponents g at hex
  rwa [← hex, hg_eq] at h0

/-- **Positive non-degenerate joint-hypothesis witness for Kolberg's real theorem** at
$a = 2, r = 1 / 2, P(z) = z + 1, x = 1 / 4$. -/
theorem exists_transcendental_kolbergSeriesPoly :
    (0 : ℤ) < 2 ∧
      (∀ j : ℕ, 1 ≤ j → (j : ℤ) < 2 → (1 / 2 : ℚ) ≠ -(j : ℚ)) ∧
      Polynomial.X + (1 : Polynomial ℝ) ≠ 0 ∧
      (∀ i : ℕ, IsAlgebraic ℚ ((Polynomial.X + (1 : Polynomial ℝ)).coeff i)) ∧
      IsAlgebraic ℚ (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) ≠ 0 ∧
      |(1 / 4 : ℝ)| < (Real.exp 1)⁻¹ ∧
      Transcendental ℚ (kolbergSeriesPoly 2 (1 / 2) (Polynomial.X + 1) (1 / 4)) := by
  have ha : (0 : ℤ) < 2 := by norm_num
  have hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < 2 → (1 / 2 : ℚ) ≠ -(j : ℚ) := fun j hj1 hj2 ↦ by
    have : j = 1 := by omega
    subst this
    norm_num
  have hP : Polynomial.X + (1 : Polynomial ℝ) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hP_alg : ∀ i : ℕ, IsAlgebraic ℚ ((Polynomial.X + (1 : Polynomial ℝ)).coeff i) := fun i ↦ by
    simpa using isAlgebraic_coeff_X_add_C_rat (K := ℝ) (1 : ℚ) i
  have hx_alg : IsAlgebraic ℚ (1 / 4 : ℝ) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (1 / 4 : ℚ)
  have hx0' : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hx0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hx_lt : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa [one_div] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).mpr he4
  have hx_abs : |(1 / 4 : ℝ)| < (Real.exp 1)⁻¹ := by rwa [abs_of_pos hx0]
  exact ⟨ha, hr, hP, hP_alg, hx_alg, hx0', hx_abs,
    transcendental_kolbergSeriesPoly 2 hr hP hP_alg hx_alg hx0' hx_abs⟩

end Papers.arxiv_2103_13307

