module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Aharonov, F. Colombo, I. Sabadini, T.
   Shushi, D. C. Struppa, J. Tollaksen, "A new method to generate superoscillating functions and
   supershifts", arXiv:2101.06416 (v1), https://arxiv.org/abs/2101.06416, DOI:
   https://doi.org/10.1098/rspa.2021.0020. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06416.PrototypicalMoments

/-!
# Lagrange Extrapolation Superoscillations and Moment Systems

Formalization of Problem 1.1, Remark 1.2, Section 1(III), Section 2 (Theorems 2.1 and 2.2), and
Section 3(III) of Y. Aharonov, F. Colombo, I. Sabadini, T. Shushi, D. C. Struppa, and J. Tollaksen,
*A new method to generate superoscillating functions and supershifts*
(`main.tex`, `arXiv:2101.06416v1`), proved under standard Lean
axioms.

## Main declarations

- **Lagrange superoscillation functions, Vandermonde systems, and Taylor matching**:
  - `Papers.«arxiv-2101.06416».lagrangeSuperoscFun_eq_sum_prod`.
  - `Papers.«arxiv-2101.06416».iteratedDeriv_fourierSum_zero_eq_iff_sum_mul_pow_eq`,
    `Papers.«arxiv-2101.06416».forall_iteratedDeriv_fourierSum_zero_eq_iff_mulVec`.
  - `Papers.«arxiv-2101.06416».iteratedDeriv_cexp_I_mul_real`,
    `Papers.«arxiv-2101.06416».taylorPoly_fourierSum_eq_sum_pow_of_deriv_eq`,
    `Papers.«arxiv-2101.06416».taylorPoly_fourierSum_eq_exp_of_deriv_eq`,
    `Papers.«arxiv-2101.06416».taylorPoly_lagrangeSuperoscFun_eq_exp`.
- **Existence, uniqueness, sharp converse, explicit Cramer solution, and convergence**:
  - `Papers.«arxiv-2101.06416».existsUnique_deriv_fourierSum_zero_eq`,
    `Papers.«arxiv-2101.06416».existsUnique_deriv_fourierSum_zero_eq_le`,
    `Papers.«arxiv-2101.06416».exists_deriv_fourierSum_zero_eq_iff_injective`,
    `Papers.«arxiv-2101.06416».exists_deriv_fourierSum_zero_eq_iff_injective_of_mem_Icc`.
  - `Papers.«arxiv-2101.06416».deriv_fourierSum_zero_eq_iff_eq_cramerWeight`,
    `Papers.«arxiv-2101.06416».iteratedDeriv_lagrangeSuperoscFun_zero`,
    `Papers.«arxiv-2101.06416».cramerWeight_real_eq_det_div_det`.
  - `Papers.«arxiv-2101.06416».cramerWeight_equidistantBandFreq_ne_aharonovBerryCoeff`.
  - `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun`,
    `Papers.«arxiv-2101.06416».tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually`,
    `Papers.«arxiv-2101.06416».tendsto_lagrangeSuperoscFun`,
    `Papers.«arxiv-2101.06416».tendsto_lagrangeSuperoscFun_of_eventually`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_lagrangeSuperoscFun`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingOn_lagrangeSuperoscFun_of_injective`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_lagrangeSuperoscFun`,
    `Papers.«arxiv-2101.06416».isSuperoscillatingSeq_lagrangeSuperoscFun_of_injective`,
    `Papers.«arxiv-2101.06416».lagrangeSuperoscFun_section2_witness`.

## Source correspondence

- `\label{gsgdfaA}`, Remark 1.2, `\label{linsyst}`, `\label{sistlin}`, `\label{LSYT}`, and
  Section 3(III) (`main.tex`, Sections 1–3):
  origin derivative matching, equivalence with power-moment and transposed Vandermonde systems,
  and order-$n$ Taylor polynomial agreement with $x \mapsto e^{iax}$.
- `\label{gsgdfathm}`, `\label{exsolution}`, `\label{sxplsolut}`, and `\label{gghhhh}`
  (`main.tex`, Section 2):
  existence and uniqueness of solutions to Problem 1.1 for distinct nodes, sharp off-node
  injectivity converse, explicit Cramer determinant-ratio and product formulas, distinctness from
  the Aharonov–Berry binomial weights (`Section 1(III)`), superoscillation convergence, and
  explicit non-vacuity witness on `canonicalBandNodes`.

## Formalization notes

None in this module (see `README.md#formalization-notes` for node-family errata).
-/

public section

namespace Papers.arxiv_2101_06416

/-! ### 1. Lagrange Superoscillation Sequence, Linear Systems, and Taylor Matching -/

/-- Explicit double sum-product representation
$f_n(x) = \sum_{j=0}^n \left(\prod_{k \neq j} \frac{h_k - a}{h_k - h_j}\right) e^{i h_j x}$
of `lagrangeSuperoscFun`. -/
theorem lagrangeSuperoscFun_eq_sum_prod {n : ℕ} (h : Fin (n + 1) → ℝ) (a x : ℝ) :
    lagrangeSuperoscFun h a x =
      ∑ j : Fin (n + 1),
        (∏ k ∈ Finset.univ.erase j,
          (((h k : ℂ) - (a : ℂ)) / ((h k : ℂ) - (h j : ℂ)))) *
          Complex.exp (Complex.I * (h j : ℂ) * (x : ℂ)) := by
  rw [lagrangeSuperoscFun_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_cramerWeight, Lagrange.cramerWeight_apply]

/-- Equivalence between the $p$-th origin derivative condition
$f_n^{(p)}(0) = (ia)^p$ and the $p$-th power-moment equation $\sum_{j=0}^n X_j h_j^p = a^p$. -/
theorem iteratedDeriv_fourierSum_zero_eq_iff_sum_mul_pow_eq {n : ℕ}
    (X : Fin (n + 1) → ℂ) (h : Fin (n + 1) → ℝ) (a : ℝ) (p : ℕ) :
    iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p ↔
      ∑ j : Fin (n + 1), X j * (h j : ℂ) ^ p = (a : ℂ) ^ p := by
  rw [iteratedDeriv_fourierSum_zero, mul_pow]
  have hlhs : (∑ j : Fin (n + 1), X j * (Complex.I * (h j : ℂ)) ^ p) =
      Complex.I ^ p * ∑ j : Fin (n + 1), X j * (h j : ℂ) ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rw [hlhs, mul_right_inj' (pow_ne_zero p Complex.I_ne_zero)]

/-- Equivalence between the $(n+1)$ origin derivative conditions
$f_n^{(p)}(0) = (ia)^p$ ($0 \le p \le n$) and the transposed Vandermonde matrix equation
$H(n) X = B(a)$. -/
theorem forall_iteratedDeriv_fourierSum_zero_eq_iff_mulVec {n : ℕ}
    (X : Fin (n + 1) → ℂ) (h : Fin (n + 1) → ℝ) (a : ℝ) :
    (∀ p : Fin (n + 1),
        iteratedDeriv (p : ℕ) (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ (p : ℕ)) ↔
      (Lagrange.vandermondeTranspose (fun j ↦ (h j : ℂ))).mulVec X =
        fun p : Fin (n + 1) ↦ (a : ℂ) ^ (p : ℕ) := by
  rw [funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [iteratedDeriv_fourierSum_zero_eq_iff_sum_mul_pow_eq, Lagrange.vandermondeTranspose_mulVec]

/-- Explicit $p$-th real derivative of the plane wave $t \mapsto e^{iat}$ as $(ia)^p e^{iax}$. -/
theorem iteratedDeriv_cexp_I_mul_real (p : ℕ) (a x : ℝ) :
    iteratedDeriv p (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) x =
      (Complex.I * (a : ℂ)) ^ p * Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) := by
  have hsingle : (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) =
      fourierSum (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ a) := by
    ext t
    simp [fourierSum_apply]
  rw [hsingle, iteratedDeriv_fourierSum]
  simp

/-- If `fourierSum X h` satisfies $f_n^{(p)}(0) = (ia)^p$ for all $p \le n$, then its
order-$n$ Maclaurin polynomial equals $\sum_{p=0}^n (ia)^p x^p / p!$. -/
theorem taylorPoly_fourierSum_eq_sum_pow_of_deriv_eq {n : ℕ} {X : Fin (n + 1) → ℂ}
    {h : Fin (n + 1) → ℝ} {a : ℝ}
    (hderiv : ∀ p ≤ n, iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p)
    (x : ℝ) :
    ∑ p ∈ Finset.range (n + 1),
        iteratedDeriv p (fourierSum X h) 0 * (x : ℂ) ^ p / (p.factorial : ℂ) =
      ∑ p ∈ Finset.range (n + 1),
        (Complex.I * (a : ℂ)) ^ p * (x : ℂ) ^ p / (p.factorial : ℂ) := by
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [hderiv p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]

/-- If `fourierSum X h` satisfies $f_n^{(p)}(0) = (ia)^p$ for all $p \le n$, then
`fourierSum X h` and $t \mapsto e^{iat}$ have identical Maclaurin polynomials of degree at most
$n$. -/
theorem taylorPoly_fourierSum_eq_exp_of_deriv_eq {n : ℕ} {X : Fin (n + 1) → ℂ}
    {h : Fin (n + 1) → ℝ} {a : ℝ}
    (hderiv : ∀ p ≤ n, iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p)
    (x : ℝ) :
    ∑ p ∈ Finset.range (n + 1),
        iteratedDeriv p (fourierSum X h) 0 * (x : ℂ) ^ p / (p.factorial : ℂ) =
      ∑ p ∈ Finset.range (n + 1),
        iteratedDeriv p (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) 0 *
          (x : ℂ) ^ p / (p.factorial : ℂ) := by
  rw [taylorPoly_fourierSum_eq_sum_pow_of_deriv_eq hderiv x]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [iteratedDeriv_cexp_I_mul_real]

/-! ### 2. Unique Solvability, Sharp Converse, Cramer Solution, and Convergence -/

private lemma forall_fin_succ_iff_forall_le {n : ℕ} {P : ℕ → Prop} :
    (∀ p : Fin (n + 1), P (p : ℕ)) ↔ ∀ p ≤ n, P p :=
  ⟨fun H p hp ↦ H ⟨p, Nat.lt_succ_of_le hp⟩, fun H p ↦ H (p : ℕ) (Nat.lt_succ_iff.mp p.isLt)⟩

/-- For pairwise distinct nodes `h : Fin (n + 1) → ℝ` and any `a : ℝ`, there exists a unique
coefficient vector `X : Fin (n + 1) → ℂ` satisfying $f_n^{(p)}(0) = (ia)^p$ for all
`p : Fin (n + 1)`. -/
theorem existsUnique_deriv_fourierSum_zero_eq {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : Function.Injective h) (a : ℝ) :
    ∃! X : Fin (n + 1) → ℂ,
      ∀ p : Fin (n + 1),
        iteratedDeriv (p : ℕ) (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ (p : ℕ) := by
  have hhC : Function.Injective (fun j : Fin (n + 1) ↦ (h j : ℂ)) :=
    Complex.ofReal_injective.comp hh
  simpa only [iteratedDeriv_fourierSum_zero_eq_iff_sum_mul_pow_eq] using
    Lagrange.existsUnique_sum_mul_pow_eq hhC (a : ℂ)

/-- Bounded-exponent form of unique solvability: for injective `h : Fin (n + 1) → ℝ` and any
`a : ℝ`, there exists a unique `X : Fin (n + 1) → ℂ` satisfying $f_n^{(p)}(0) = (ia)^p$ for all
`p ≤ n`. -/
theorem existsUnique_deriv_fourierSum_zero_eq_le {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : Function.Injective h) (a : ℝ) :
    ∃! X : Fin (n + 1) → ℂ,
      ∀ p ≤ n, iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p := by
  simp_rw [← forall_fin_succ_iff_forall_le]
  exact existsUnique_deriv_fourierSum_zero_eq hh a

/-- **Sharp off-node converse for origin derivative matching.** Whenever `a ∉ Set.range h`,
there exists `X : Fin (n + 1) → ℂ` satisfying $f_n^{(p)}(0) = (ia)^p$ for all `p ≤ n` if and
only if `h` is injective. -/
theorem exists_deriv_fourierSum_zero_eq_iff_injective {n : ℕ} {h : Fin (n + 1) → ℝ}
    {a : ℝ} (ha : a ∉ Set.range h) :
    (∃ X : Fin (n + 1) → ℂ,
        ∀ p ≤ n, iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p) ↔
      Function.Injective h := by
  have haC : (a : ℂ) ∉ Set.range (fun j : Fin (n + 1) ↦ (h j : ℂ)) := by
    rintro ⟨j, hj⟩
    exact ha ⟨j, Complex.ofReal_injective hj⟩
  have hinj_iff :
      Function.Injective (fun j : Fin (n + 1) ↦ (h j : ℂ)) ↔ Function.Injective h :=
    ⟨fun hC i j hij ↦ hC (congrArg Complex.ofReal hij),
      fun hh ↦ Complex.ofReal_injective.comp hh⟩
  simp only [← forall_fin_succ_iff_forall_le,
    iteratedDeriv_fourierSum_zero_eq_iff_sum_mul_pow_eq]
  exact (Lagrange.exists_sum_mul_pow_eq_iff_injective haC).trans hinj_iff

/-- **Sharp injectivity converse under unit-band hypotheses.** When every node `h j` lies
in `[-1, 1]` and `1 < |a|`, the derivative system $f_n^{(p)}(0) = (ia)^p$ (`p ≤ n`) admits a
solution `X : Fin (n + 1) → ℂ` if and only if `h` is injective. -/
theorem exists_deriv_fourierSum_zero_eq_iff_injective_of_mem_Icc {n : ℕ}
    {h : Fin (n + 1) → ℝ} (hh_mem : ∀ j, h j ∈ Set.Icc (-1) 1) {a : ℝ} (ha : 1 < |a|) :
    (∃ X : Fin (n + 1) → ℂ,
        ∀ p ≤ n, iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p) ↔
      Function.Injective h := by
  have ha_notMem : a ∉ Set.range h := by
    rintro ⟨j, rfl⟩
    exact not_lt_of_ge (abs_le.mpr (hh_mem j)) ha
  exact exists_deriv_fourierSum_zero_eq_iff_injective ha_notMem

/-- **Explicit Cramer weight characterization.** When `h : Fin (n + 1) → ℝ` is injective, a
coefficient vector `X : Fin (n + 1) → ℂ` satisfies $f_n^{(p)}(0) = (ia)^p$ for all `p ≤ n`
if and only if `X j = Lagrange.cramerWeight h a j` for all `j`. -/
theorem deriv_fourierSum_zero_eq_iff_eq_cramerWeight {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : Function.Injective h) (a : ℝ) (X : Fin (n + 1) → ℂ) :
    (∀ p ≤ n, iteratedDeriv p (fourierSum X h) 0 = (Complex.I * (a : ℂ)) ^ p) ↔
      X = fun j ↦ ((Lagrange.cramerWeight h a j : ℝ) : ℂ) := by
  have hhC : Function.Injective (fun j : Fin (n + 1) ↦ (h j : ℂ)) :=
    Complex.ofReal_injective.comp hh
  simp only [← forall_fin_succ_iff_forall_le,
    iteratedDeriv_fourierSum_zero_eq_iff_sum_mul_pow_eq]
  rw [Lagrange.forall_sum_mul_pow_eq_iff_eq_cramerWeight hhC (a : ℂ) X]
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩ <;> subst hX <;> ext j
  · exact (Complex.ofReal_cramerWeight h a j).symm
  · exact Complex.ofReal_cramerWeight h a j

/-- For injective nodes `h : Fin (n + 1) → ℝ`, the $p$-th derivative of
`lagrangeSuperoscFun h a` at the origin equals `(ia)^p` for every `p ≤ n`. -/
theorem iteratedDeriv_lagrangeSuperoscFun_zero {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : Function.Injective h) (a : ℝ) {p : ℕ} (hp : p ≤ n) :
    iteratedDeriv p (lagrangeSuperoscFun h a) 0 = (Complex.I * (a : ℂ)) ^ p := by
  rw [lagrangeSuperoscFun_eq_fourierSum]
  exact (deriv_fourierSum_zero_eq_iff_eq_cramerWeight hh a _).mpr rfl p hp

/-- For injective nodes `h : Fin (n + 1) → ℝ`, `lagrangeSuperoscFun h a` and
$t \mapsto e^{iat}$ have identical order-$n$ Maclaurin polynomials. -/
theorem taylorPoly_lagrangeSuperoscFun_eq_exp {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : Function.Injective h) (a x : ℝ) :
    ∑ p ∈ Finset.range (n + 1),
        iteratedDeriv p (lagrangeSuperoscFun h a) 0 * (x : ℂ) ^ p / (p.factorial : ℂ) =
      ∑ p ∈ Finset.range (n + 1),
        iteratedDeriv p (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) 0 *
          (x : ℂ) ^ p / (p.factorial : ℂ) := by
  rw [lagrangeSuperoscFun_eq_fourierSum]
  exact taylorPoly_fourierSum_eq_exp_of_deriv_eq
    ((deriv_fourierSum_zero_eq_iff_eq_cramerWeight hh a _).mpr rfl) x

/-- Cramer determinant-ratio formula for real node tuples: when `h : Fin (n + 1) → ℝ` is
injective, `Lagrange.cramerWeight h a j` equals
`(Lagrange.vandermondeColUpdate h a j).det / (Lagrange.vandermondeTranspose h).det`. -/
theorem cramerWeight_real_eq_det_div_det {n : ℕ} {h : Fin (n + 1) → ℝ}
    (hh : Function.Injective h) (a : ℝ) (j : Fin (n + 1)) :
    Lagrange.cramerWeight h a j =
      (Lagrange.vandermondeColUpdate h a j).det / (Lagrange.vandermondeTranspose h).det :=
  Lagrange.cramerWeight_eq_det_vandermondeColUpdate_div_det hh a j

/-- For every $n \ge 2$ and $|a| > 1$, the Lagrange extrapolation weights
`Lagrange.cramerWeight (equidistantBandFreq n) a` strictly differ from the Aharonov–Berry
binomial coefficients `aharonovBerryCoeff n a`. -/
theorem cramerWeight_equidistantBandFreq_ne_aharonovBerryCoeff {n : ℕ} (hn : 2 ≤ n)
    {a : ℝ} (ha : 1 < |a|) :
    Lagrange.cramerWeight (equidistantBandFreq n) a ≠ aharonovBerryCoeff n a := by
  intro heq
  have hn1 : 1 ≤ n := by omega
  have hfun : lagrangeSuperoscFun (equidistantBandFreq n) a = aharonovBerrySeq n a := by
    ext x
    rw [lagrangeSuperoscFun_apply, aharonovBerrySeq_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [congrFun heq j]
  have hd_lag :=
    iteratedDeriv_lagrangeSuperoscFun_zero (injective_equidistantBandFreq hn1) a hn
  rw [hfun] at hd_lag
  exact iteratedDeriv_two_aharonovBerrySeq_zero_ne hn1 ha hd_lag

/-- Uniform convergence on compact subsets of `ℝ` of `lagrangeSuperoscFun (h n) a` to
$x \mapsto e^{iax}$ for any uniformly bounded sequence of levelwise injective node tuples `h`. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ n, Function.Injective (h n)) {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B)
    (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSuperoscFun (h n) a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K := by
  have hG : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z)) :=
    Complex.differentiable_exp.comp (differentiable_id.const_mul Complex.I)
  have hconv := Complex.tendstoUniformlyOn_sum_cramerWeight_mul_entire_real hG hh_inj hh_bdd a hK
  simpa only [lagrangeSuperoscFun_apply, mul_assoc] using hconv

/-- Uniform convergence on compact subsets of `ℝ` of `lagrangeSuperoscFun (h n) a` to
$x \mapsto e^{iax}$ when `h n` is uniformly bounded and eventually injective as $n \to \infty$. -/
theorem tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ᶠ n in Filter.atTop, Function.Injective (h n))
    {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B) (a : ℝ) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ lagrangeSuperoscFun (h n) a x)
      (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ))) Filter.atTop K := by
  classical
  let fallback : ∀ n : ℕ, Fin (n + 1) → ℝ := fun n j ↦ (j : ℝ) / ((n + 1 : ℕ) : ℝ)
  let h' : ∀ n : ℕ, Fin (n + 1) → ℝ :=
    fun n ↦ if Function.Injective (h n) then h n else fallback n
  have hfb_inj : ∀ n, Function.Injective (fallback n) := by
    intro n i j hij
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hpos.ne').mp hij))
  have hh'_inj : ∀ n, Function.Injective (h' n) := by
    intro n
    dsimp only [h']
    split_ifs with hn
    · exact hn
    · exact hfb_inj n
  have hh'_bdd : ∀ n j, |h' n j| ≤ max B 1 := by
    intro n j
    dsimp only [h']
    split_ifs with hn
    · exact (hh_bdd n j).trans (le_max_left B 1)
    · have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h0 : 0 ≤ fallback n j := div_nonneg (Nat.cast_nonneg _) hpos.le
      have h1 : fallback n j ≤ 1 := by
        rw [div_le_one hpos]
        exact_mod_cast j.isLt.le
      rw [abs_of_nonneg h0]
      exact h1.trans (le_max_right B 1)
  refine (tendstoUniformlyOn_lagrangeSuperoscFun hh'_inj hh'_bdd a hK).congr ?_
  filter_upwards [hh_inj] with n hn x _
  simp only [h', hn, ↓reduceIte]

/-- Pointwise convergence $\lim_{n \to \infty} f_n(x) = e^{iax}$ for uniformly bounded levelwise
injective node tuples. -/
theorem tendsto_lagrangeSuperoscFun {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ n, Function.Injective (h n)) {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B)
    (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ lagrangeSuperoscFun (h n) a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_lagrangeSuperoscFun hh_inj hh_bdd a
    (isCompact_singleton (x := x))).tendsto_at (Set.mem_singleton x)

/-- Pointwise convergence $\lim_{n \to \infty} f_n(x) = e^{iax}$ for uniformly bounded eventually
injective node tuples. -/
theorem tendsto_lagrangeSuperoscFun_of_eventually {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_inj : ∀ᶠ n in Filter.atTop, Function.Injective (h n))
    {B : ℝ} (hh_bdd : ∀ n j, |h n j| ≤ B) (a x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ lagrangeSuperoscFun (h n) a x)
      Filter.atTop (nhds (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) :=
  (tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually hh_inj hh_bdd a
    (isCompact_singleton (x := x))).tendsto_at (Set.mem_singleton x)

/-- For any unit-band node sequence `h` (`h n j ∈ [-1, 1]`) that is eventually injective, any
`|a| > 1`, and any compact set `K ⊆ ℝ`, the Lagrange sequence is superoscillating on `K`. -/
theorem isSuperoscillatingOn_lagrangeSuperoscFun {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_mem : ∀ n j, h n j ∈ Set.Icc (-1) 1)
    (hh_inj : ∀ᶠ n in Filter.atTop, Function.Injective (h n))
    {a : ℝ} (ha : 1 < |a|) {K : Set ℝ} (hK : IsCompact K) :
    IsSuperoscillatingOn
      (fun n j ↦ ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ)) h id a K := by
  have hh_abs : ∀ n j, |h n j| ≤ 1 := fun n j ↦ abs_le.mpr (hh_mem n j)
  rw [isSuperoscillatingOn_iff]
  refine ⟨hh_abs, hK, continuous_id, ha, ?_⟩
  have hgen : genFourierSeq (fun n j ↦ ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ)) h =
      fun n x ↦ lagrangeSuperoscFun (h n) a x := by
    ext n x
    rw [genFourierSeq_apply, lagrangeSuperoscFun_def]
  rw [hgen]
  exact tendstoUniformlyOn_lagrangeSuperoscFun_of_eventually hh_inj hh_abs a hK

/-- Specialization of `isSuperoscillatingOn_lagrangeSuperoscFun` when `h n` is injective at
every level `n`. -/
theorem isSuperoscillatingOn_lagrangeSuperoscFun_of_injective {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_mem : ∀ n j, h n j ∈ Set.Icc (-1) 1) (hh_inj : ∀ n, Function.Injective (h n))
    {a : ℝ} (ha : 1 < |a|) {K : Set ℝ} (hK : IsCompact K) :
    IsSuperoscillatingOn
      (fun n j ↦ ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ)) h id a K :=
  isSuperoscillatingOn_lagrangeSuperoscFun hh_mem (Filter.Eventually.of_forall hh_inj) ha hK

/-- For any unit-band node sequence `h` (`h n j ∈ [-1, 1]`) that is eventually injective and any
`|a| > 1`, the Lagrange extrapolation sequence is a superoscillating sequence. -/
theorem isSuperoscillatingSeq_lagrangeSuperoscFun {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_mem : ∀ n j, h n j ∈ Set.Icc (-1) 1)
    (hh_inj : ∀ᶠ n in Filter.atTop, Function.Injective (h n))
    {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦ ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ)) h id a :=
  (isSuperoscillatingOn_lagrangeSuperoscFun hh_mem hh_inj ha
    (K := Set.Icc (-1) 1) isCompact_Icc).isSuperoscillatingSeq_of_interior_nonempty
    (by rw [interior_Icc]; exact ⟨0, by norm_num, by norm_num⟩)

/-- Specialization of `isSuperoscillatingSeq_lagrangeSuperoscFun` when `h n` is injective at
every level `n`. -/
theorem isSuperoscillatingSeq_lagrangeSuperoscFun_of_injective {h : ∀ n : ℕ, Fin (n + 1) → ℝ}
    (hh_mem : ∀ n j, h n j ∈ Set.Icc (-1) 1) (hh_inj : ∀ n, Function.Injective (h n))
    {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq
      (fun n j ↦ ((Lagrange.cramerWeight (h n) a j : ℝ) : ℂ)) h id a :=
  isSuperoscillatingSeq_lagrangeSuperoscFun hh_mem (Filter.Eventually.of_forall hh_inj) ha

private lemma canonicalBandNodes_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    canonicalBandNodes n j ∈ Set.Icc (-1) 1 := by
  rw [canonicalBandNodes_apply]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hj_le : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast j.isLt.le
  have h0 : 0 ≤ 2 * (j : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : 2 * (j : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma injective_canonicalBandNodes (n : ℕ) :
    Function.Injective (canonicalBandNodes n) := by
  refine StrictAnti.injective fun i j hij ↦ ?_
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [canonicalBandNodes_apply, canonicalBandNodes_apply]
  exact sub_lt_sub_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) two_pos) hn_pos) 1

/-- Explicit Section 2 unconditional non-vacuity witness on the strictly decreasing unit-band
nodes `canonicalBandNodes n j = 1 - 2j/(n + 1)` and exterior target frequency `a = 2`. -/
theorem lagrangeSuperoscFun_section2_witness :
    (∀ n j, canonicalBandNodes n j ∈ Set.Icc (-1) 1) ∧
      (∀ n, Function.Injective (canonicalBandNodes n)) ∧
      (1 : ℝ) < |(2 : ℝ)| ∧
      (∀ n : ℕ, ∃! X : Fin (n + 1) → ℂ,
        ∀ p ≤ n, iteratedDeriv p (fourierSum X (canonicalBandNodes n)) 0 =
          (Complex.I * (2 : ℂ)) ^ p) ∧
      (∀ x : ℝ, Filter.Tendsto (fun n ↦ lagrangeSuperoscFun (canonicalBandNodes n) 2 x)
        Filter.atTop (nhds (Complex.exp (Complex.I * (2 : ℂ) * (x : ℂ))))) ∧
      IsSuperoscillatingSeq
        (fun n j ↦ ((Lagrange.cramerWeight (canonicalBandNodes n) 2 j : ℝ) : ℂ))
        canonicalBandNodes id 2 := by
  have ha : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hbdd : ∀ n j, |canonicalBandNodes n j| ≤ 1 :=
    fun n j ↦ abs_le.mpr (canonicalBandNodes_mem_Icc n j)
  refine ⟨canonicalBandNodes_mem_Icc, injective_canonicalBandNodes, ha,
    fun n ↦ existsUnique_deriv_fourierSum_zero_eq_le (injective_canonicalBandNodes n) 2,
    fun x ↦ tendsto_lagrangeSuperoscFun injective_canonicalBandNodes hbdd 2 x,
    isSuperoscillatingSeq_lagrangeSuperoscFun_of_injective
      canonicalBandNodes_mem_Icc injective_canonicalBandNodes ha⟩

end Papers.arxiv_2101_06416
end
