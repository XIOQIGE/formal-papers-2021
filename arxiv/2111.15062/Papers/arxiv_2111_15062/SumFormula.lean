module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2111_15062.Basic

/-!
# Continuous Multiple Zeta Values: Sum Formulas and Examples

This module formalizes Section 3.3 (and the corresponding statement in Section 1) of Jiangtao Li's
paper on continuous multiple zeta functions and multiple zeta values (`arXiv:2111.15062`,
`main.tex`, v2 `lines 161–188` and `580–661`):

- the telescoping partial-fraction identity (Lemma `\label{slem}`),
- the $\mathbb{Q}$-linear subspace ${\bf V} \le \mathbb{Q}(X)$ spanned by $(x + n)^{-(l + 1)}$
  ($n, l \in \mathbb{N}$), its linear independence, the $\mathbb{Q}$-linear endomorphism
  $\eta : {\bf V} \to_{\mathbb{Q}} {\bf V}$, positive-point evaluation $\alpha(x)|_{x = t}$, and
  improper integration on $[1, +\infty)$,
- the continuous multiple zeta value sum formula (Theorem `\label{sum}`), and
- its explicit specializations for depths $r = 2, 3, 4$ (Example (i)–(iii)).

## Main declarations

- `Papers.arxiv_2111_15062.sum_inv_pow_mul_add_pow`: telescoping identity
  $\sum_{n_1 + n_2 = K} x^{-n_1}(x + c)^{-n_2} = c^{-1}(x^{-(K - 1)} - (x + c)^{-(K - 1)})$.
- `Papers.arxiv_2111_15062.poleRatFunc`,
  `Papers.arxiv_2111_15062.linearIndependent_poleRatFunc`,
  `Papers.arxiv_2111_15062.sumFormulaSpace`, `Papers.arxiv_2111_15062.poleRatFuncMem`,
  `Papers.arxiv_2111_15062.sumFormulaSpaceBasis`, `Papers.arxiv_2111_15062.sumFormulaEta`,
  `Papers.arxiv_2111_15062.sumFormulaEta_poleRatFuncMem`: the rational function space ${\bf V}$
  and linear operator $\eta$.
- `Papers.arxiv_2111_15062.eval₂_denom_ne_zero_of_mem_sumFormulaSpace`,
  `Papers.arxiv_2111_15062.evalSumFormulaSpace`, `Papers.arxiv_2111_15062.eval_poleRatFunc`,
  `Papers.arxiv_2111_15062.poleOrderShift`, `Papers.arxiv_2111_15062.homogeneousSumSpace`,
  `Papers.arxiv_2111_15062.integrableOn_eval_of_mem_homogeneousSumSpace`,
  `Papers.arxiv_2111_15062.integral_eval_of_mem_homogeneousSumSpace`: evaluation at $t > 0$ and
  improper integration on $[1, +\infty)$.
- `Papers.arxiv_2111_15062.sumFormulaWeight`, `Papers.arxiv_2111_15062.posCompositions`,
  `Papers.arxiv_2111_15062.tailInc`, `Papers.arxiv_2111_15062.sumFormula_contMZVReal`:
  the polynomial weight $f$, positive compositions, and Theorem `\label{sum}`.
- `Papers.arxiv_2111_15062.sumFormula_example_two`,
  `Papers.arxiv_2111_15062.sumFormula_example_three`,
  `Papers.arxiv_2111_15062.sumFormula_example_four`: explicit evaluations for $r = 2, 3, 4$.

## Source correspondence

- `main.tex` (`arXiv:2111.15062` v2):
  - Lemma `\label{slem}` (`lines 581–595`): `sum_inv_pow_mul_add_pow`.
  - Theorem `\label{sum}` (`lines 166–188`, `598–641`): `sumFormulaSpace`, `sumFormulaEta`,
    `sumFormulaWeight`, `sumFormula_contMZVReal`.
  - Example (i)–(iii) (`lines 646–661`): `sumFormula_example_two`, `sumFormula_example_three`,
    `sumFormula_example_four`.

## Formalization Notes

All statements in Section 3.3 hold verbatim in `v2`. In the proof of Theorem `\label{sum}`,
`v2 line 636` displays the exponent $k - 2r + 1$ instead of $k - 2r + 3$ inside the final
one-dimensional integral before integrating $x_1 \in [1, +\infty)$ to yield the stated exponent
$k - 2(r - 1)$ on `line 637`.
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Set

/-! ### 1. Telescoping Partial-Fraction Identity (Lemma `\label{slem}`) -/

section TelescopingLemma

/-- Telescoping partial-fraction identity: for $K \ge 2$ and $x, c, x + c \neq 0$ in a field,
$\sum_{n_1 = 1}^{K - 1} x^{-n_1}(x + c)^{-(K - n_1)}
= c^{-1}\bigl(x^{-(K - 1)} - (x + c)^{-(K - 1)}\bigr)$. -/
theorem sum_inv_pow_mul_add_pow {K : ℕ} (hK : 2 ≤ K) {𝕜 : Type*} [Field 𝕜] {x c : 𝕜}
    (hx : x ≠ 0) (hc : c ≠ 0) (hxc : x + c ≠ 0) :
    ∑ n₁ ∈ Finset.Icc 1 (K - 1), (x ^ n₁ * (x + c) ^ (K - n₁))⁻¹ =
      c⁻¹ * ((x ^ (K - 1))⁻¹ - ((x + c) ^ (K - 1))⁻¹) := by
  let g : ℕ → 𝕜 := fun j ↦ (x ^ j * (x + c) ^ (K - 1 - j))⁻¹
  have hterm : ∀ j ∈ Finset.range (K - 1),
      (x ^ (j + 1) * (x + c) ^ (K - (j + 1)))⁻¹ = c⁻¹ * (g (j + 1) - g j) := fun j hj ↦ by
    have hjlt : j < K - 1 := Finset.mem_range.mp hj
    dsimp only [g]
    rw [show K - 1 - j = K - (j + 1) by omega, pow_succ x j,
      show K - (j + 1) = (K - 1 - (j + 1)) + 1 by omega, pow_succ (x + c)]
    have h1 : x ^ j ≠ 0 := pow_ne_zero j hx
    have h2 : (x + c) ^ (K - 1 - (j + 1)) ≠ 0 := pow_ne_zero _ hxc
    field_simp [hx, hc, hxc, h1, h2]; ring
  have hbij : ∑ n₁ ∈ Finset.Icc 1 (K - 1), (x ^ n₁ * (x + c) ^ (K - n₁))⁻¹ =
      ∑ j ∈ Finset.range (K - 1), (x ^ (j + 1) * (x + c) ^ (K - (j + 1)))⁻¹ := by
    refine Finset.sum_bij (fun n₁ _ ↦ n₁ - 1) ?_ ?_ ?_ ?_
    · intro n₁ hn₁; rcases Finset.mem_Icc.mp hn₁ with ⟨_, h2⟩; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩; rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩; omega
    · intro j hj; have := Finset.mem_range.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n₁ hn₁; rcases Finset.mem_Icc.mp hn₁ with ⟨h1, _⟩
      rw [show n₁ - 1 + 1 = n₁ by omega]
  rw [hbij, Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_range_sub g (K - 1)]
  simp only [g, Nat.sub_self, pow_zero, mul_one, Nat.sub_zero, one_mul]

end TelescopingLemma

/-! ### 2. Rational Function Space ${\bf V} \le \mathbb{Q}(X)$ and Operator $\eta$ -/

section RatFuncSpace

/-- The basis rational function $(x + n)^{-(l + 1)} \in \mathbb{Q}(X)$ for $n, l \in \mathbb{N}$. -/
noncomputable def poleRatFunc (n l : ℕ) : RatFunc ℚ :=
  ((RatFunc.X + RatFunc.C (n : ℚ)) ^ (l + 1))⁻¹

/-- Definitional characterization of `poleRatFunc`. -/
lemma poleRatFunc_def (n l : ℕ) :
    poleRatFunc n l = ((RatFunc.X + RatFunc.C (n : ℚ)) ^ (l + 1))⁻¹ := by rfl

private noncomputable def linPoly (n : ℕ) : Polynomial ℚ := Polynomial.X + Polynomial.C (n : ℚ)

private lemma linPoly_ne_zero (n : ℕ) : linPoly n ≠ 0 :=
  (Polynomial.monic_X_add_C (n : ℚ)).ne_zero

private lemma poleRatFunc_eq_inv_algebraMap (n l : ℕ) :
    poleRatFunc n l = (algebraMap (Polynomial ℚ) (RatFunc ℚ) (linPoly n ^ (l + 1)))⁻¹ := by
  simp only [poleRatFunc_def, linPoly, map_pow, map_add, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C]

private lemma eval_linPoly (n : ℕ) (q : ℚ) : Polynomial.eval q (linPoly n) = q + (n : ℚ) := by
  simp [linPoly]

private lemma eval₂_linPoly_real (n : ℕ) (t : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) t (linPoly n) = t + (n : ℝ) := by
  simp [linPoly]

private lemma ratCast_eq_C (q : ℚ) : (q : RatFunc ℚ) = RatFunc.C q := by
  simpa only [Rat.cast_id] using (map_ratCast (RatFunc.C (K := ℚ)) q).symm

/-- The family $\{(x + n)^{-(l + 1)}\}_{n, l \in \mathbb{N}}$ is $\mathbb{Q}$-linearly independent
in $\mathbb{Q}(X)$. -/
theorem linearIndependent_poleRatFunc :
    LinearIndependent ℚ (fun p : ℕ × ℕ ↦ poleRatFunc p.1 p.2) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne; push Not at hne; obtain ⟨p₁, hp₁s, hgp₁⟩ := hne
  let t : Finset (ℕ × ℕ) := s.filter fun p ↦ g p ≠ 0
  have ht_nonempty : t.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁s, hgp₁⟩⟩
  have hsum_C : ∑ p ∈ s, RatFunc.C (g p) * poleRatFunc p.1 p.2 = 0 := by
    simpa only [Rat.smul_def, ratCast_eq_C] using hsum
  have htsum : ∑ p ∈ t, RatFunc.C (g p) * poleRatFunc p.1 p.2 = 0 := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun p hps hpt ↦ ?_).trans hsum_C
    have hgp : g p = 0 := by by_contra hne0; exact hpt (Finset.mem_filter.mpr ⟨hps, hne0⟩)
    simp [hgp]
  obtain ⟨p₀, hp₀t, hp₀max⟩ := Finset.exists_max_image t Prod.snd ht_nonempty
  let N : Finset ℕ := t.image Prod.fst
  let Q : Polynomial ℚ := ∏ m ∈ N, linPoly m ^ (p₀.2 + 1)
  let R : ℕ × ℕ → Polynomial ℚ := fun p ↦
    linPoly p.1 ^ (p₀.2 - p.2) * ∏ m ∈ N.erase p.1, linPoly m ^ (p₀.2 + 1)
  have hQ_eq : ∀ p ∈ t, Q = linPoly p.1 ^ (p.2 + 1) * R p := fun p hpt ↦ by
    have hp1N : p.1 ∈ N := Finset.mem_image.mpr ⟨p, hpt, rfl⟩
    have hle : p.2 ≤ p₀.2 := hp₀max p hpt
    dsimp only [Q, R]
    rw [← Finset.mul_prod_erase N (fun m ↦ linPoly m ^ (p₀.2 + 1)) hp1N,
      show p₀.2 + 1 = (p.2 + 1) + (p₀.2 - p.2) by omega, pow_add, mul_assoc]
  have hmul_term : ∀ p ∈ t,
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Q * (RatFunc.C (g p) * poleRatFunc p.1 p.2) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (g p) * R p) := fun p hpt ↦ by
    have hne0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (linPoly p.1 ^ (p.2 + 1)) ≠ 0 := fun hz ↦
      pow_ne_zero _ (linPoly_ne_zero p.1)
        (RatFunc.algebraMap_injective ℚ (hz.trans (map_zero _).symm))
    rw [hQ_eq p hpt, map_mul, poleRatFunc_eq_inv_algebraMap]
    conv_rhs => rw [map_mul, RatFunc.algebraMap_C]
    have hcancel := mul_inv_cancel₀ hne0
    linear_combination RatFunc.C (g p) * algebraMap (Polynomial ℚ) (RatFunc ℚ) (R p) * hcancel
  have hpoly_sum : ∑ p ∈ t, Polynomial.C (g p) * R p = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_sum, ← Finset.sum_congr rfl hmul_term, ← Finset.mul_sum, htsum, mul_zero, map_zero]
  have heval_zero : Polynomial.eval (-(p₀.1 : ℚ)) (∑ p ∈ t, Polynomial.C (g p) * R p) = 0 := by
    rw [hpoly_sum, Polynomial.eval_zero]
  have heval_other : ∀ p ∈ t, p ≠ p₀ → Polynomial.eval (-(p₀.1 : ℚ)) (R p) = 0 := by
    intro p hpt hpne; dsimp only [R]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_linPoly, Polynomial.eval_prod]
    by_cases h1 : p.1 = p₀.1
    · have hle : p.2 ≤ p₀.2 := hp₀max p hpt
      have hne2 : p.2 ≠ p₀.2 := fun heq ↦ hpne (Prod.ext h1 heq)
      rw [h1, neg_add_cancel, zero_pow (by omega), zero_mul]
    · have hn₀_mem : p₀.1 ∈ N.erase p.1 :=
        Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_image.mpr ⟨p₀, hp₀t, rfl⟩⟩
      rw [Finset.prod_eq_zero hn₀_mem (by rw [Polynomial.eval_pow, eval_linPoly, neg_add_cancel,
        zero_pow (Nat.succ_ne_zero _)]), mul_zero]
  have heval_p0_ne : Polynomial.eval (-(p₀.1 : ℚ)) (R p₀) ≠ 0 := by
    dsimp only [R]; rw [Nat.sub_self, pow_zero, one_mul, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_
    have hmn : m ≠ p₀.1 := (Finset.mem_erase.mp hm).1
    rw [Polynomial.eval_pow, eval_linPoly]
    exact pow_ne_zero _ fun h0 ↦ hmn (Nat.cast_injective (by linarith : (m : ℚ) = (p₀.1 : ℚ)))
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single p₀
    (fun p hpt hpne ↦ by simp [heval_other p hpt hpne])
    (fun hnot ↦ absurd hp₀t hnot)] at heval_zero
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] at heval_zero
  exact mul_ne_zero (Finset.mem_filter.mp hp₀t).2 heval_p0_ne heval_zero

/-- The $\mathbb{Q}$-linear subspace ${\bf V} \le \mathbb{Q}(X)$ spanned by
$\{(x + n)^{-(l + 1)} \mid n, l \in \mathbb{N}\}$. -/
noncomputable def sumFormulaSpace : Submodule ℚ (RatFunc ℚ) :=
  Submodule.span ℚ (Set.range fun p : ℕ × ℕ ↦ poleRatFunc p.1 p.2)

/-- Definitional characterization of `sumFormulaSpace`. -/
lemma sumFormulaSpace_def :
    sumFormulaSpace = Submodule.span ℚ (Set.range fun p : ℕ × ℕ ↦ poleRatFunc p.1 p.2) := by rfl

/-- Every basis rational function $(x + n)^{-(l + 1)}$ belongs to `sumFormulaSpace`. -/
lemma poleRatFunc_mem_sumFormulaSpace (n l : ℕ) : poleRatFunc n l ∈ sumFormulaSpace := by
  rw [sumFormulaSpace_def]; exact Submodule.subset_span ⟨(n, l), rfl⟩

/-- The basis element $(x + n)^{-(l + 1)}$ viewed as a member of `sumFormulaSpace`. -/
noncomputable def poleRatFuncMem (n l : ℕ) : sumFormulaSpace :=
  ⟨poleRatFunc n l, poleRatFunc_mem_sumFormulaSpace n l⟩

/-- Definitional characterization of `poleRatFuncMem`. -/
lemma poleRatFuncMem_def (n l : ℕ) :
    poleRatFuncMem n l = ⟨poleRatFunc n l, poleRatFunc_mem_sumFormulaSpace n l⟩ := by rfl

@[simp]
lemma coe_poleRatFuncMem (n l : ℕ) : (poleRatFuncMem n l : RatFunc ℚ) = poleRatFunc n l := by
  rw [poleRatFuncMem_def]

/-- The canonical $\mathbb{Q}$-basis of `sumFormulaSpace` indexed by
$\mathbb{N} \times \mathbb{N}$. -/
noncomputable def sumFormulaSpaceBasis : Module.Basis (ℕ × ℕ) ℚ sumFormulaSpace :=
  (Module.Basis.span linearIndependent_poleRatFunc).map
    (LinearEquiv.ofEq _ _ sumFormulaSpace_def.symm)

/-- Definitional characterization of `sumFormulaSpaceBasis`. -/
lemma sumFormulaSpaceBasis_def :
    sumFormulaSpaceBasis =
      (Module.Basis.span linearIndependent_poleRatFunc).map
        (LinearEquiv.ofEq _ _ sumFormulaSpace_def.symm) := by rfl

@[simp]
lemma sumFormulaSpaceBasis_apply (p : ℕ × ℕ) :
    sumFormulaSpaceBasis p = poleRatFuncMem p.1 p.2 := by
  apply Subtype.ext
  rw [sumFormulaSpaceBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.span_apply, coe_poleRatFuncMem]

/-- The $\mathbb{Q}$-linear transformation $\eta : {\bf V} \to_{\mathbb{Q}} {\bf V}$ defined on the
basis by $\eta((x + n)^{-(l + 1)}) = \frac{1}{n + 1}(x^{-(l + 1)} - (x + n + 1)^{-(l + 1)})$. -/
noncomputable def sumFormulaEta : sumFormulaSpace →ₗ[ℚ] sumFormulaSpace :=
  sumFormulaSpaceBasis.constr ℚ fun p : ℕ × ℕ ↦
    ((p.1 + 1 : ℚ)⁻¹) • (poleRatFuncMem 0 p.2 - poleRatFuncMem (p.1 + 1) p.2)

/-- Definitional characterization of `sumFormulaEta`. -/
lemma sumFormulaEta_def :
    sumFormulaEta = sumFormulaSpaceBasis.constr ℚ fun p : ℕ × ℕ ↦
      ((p.1 + 1 : ℚ)⁻¹) • (poleRatFuncMem 0 p.2 - poleRatFuncMem (p.1 + 1) p.2) := by rfl

/-- Action of $\eta$ on the basis elements $(x + n)^{-(l + 1)}$ of ${\bf V}$. -/
@[simp]
theorem sumFormulaEta_poleRatFuncMem (n l : ℕ) :
    sumFormulaEta (poleRatFuncMem n l) =
      ((n + 1 : ℚ)⁻¹) • (poleRatFuncMem 0 l - poleRatFuncMem (n + 1) l) := by
  rw [sumFormulaEta_def, ← sumFormulaSpaceBasis_apply (n, l), Module.Basis.constr_basis]

private lemma eval₂_denom_ne_zero_of_mem_span {q : RatFunc ℚ}
    (hq : q ∈ Submodule.span ℚ (Set.range fun p : ℕ × ℕ ↦ poleRatFunc p.1 p.2))
    {t : ℝ} (ht : 0 < t) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) t (RatFunc.denom q) ≠ 0 := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨n, l⟩, rfl⟩
    have hdvd : RatFunc.denom (poleRatFunc n l) ∣ linPoly n ^ (l + 1) := by
      rw [poleRatFunc_eq_inv_algebraMap, ← one_div, ← map_one (algebraMap (Polynomial ℚ) _)]
      exact RatFunc.denom_div_dvd 1 (linPoly n ^ (l + 1))
    intro h0
    have hpow0 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℝ) t hdvd h0
    rw [Polynomial.eval₂_pow, eval₂_linPoly_real] at hpow0
    exact pow_ne_zero (l + 1) (add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n)).ne' hpow0
  | zero => simp
  | add x y _ _ hx hy =>
    intro h0
    have hmul0 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℝ) t
      (RatFunc.denom_add_dvd x y) h0
    rw [Polynomial.eval₂_mul] at hmul0
    exact (mul_eq_zero.mp hmul0).elim hx hy
  | smul c x _ hx =>
    intro h0; rw [Rat.smul_def, ratCast_eq_C] at h0
    have hdvd : RatFunc.denom (RatFunc.C c * x) ∣ RatFunc.denom x := by
      simpa only [RatFunc.denom_C, one_mul] using RatFunc.denom_mul_dvd (RatFunc.C c) x
    exact hx (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℝ) t hdvd h0)

/-- Every element of `sumFormulaSpace` has a denominator that does not vanish at any $t > 0$. -/
theorem eval₂_denom_ne_zero_of_mem_sumFormulaSpace {v : sumFormulaSpace} {t : ℝ} (ht : 0 < t) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) t (RatFunc.denom v.1) ≠ 0 :=
  eval₂_denom_ne_zero_of_mem_span (sumFormulaSpace_def ▸ v.2) ht

/-- Evaluation of elements of `sumFormulaSpace` at a positive real point $t > 0$ as a
$\mathbb{Q}$-linear functional ${\bf V} \to_{\mathbb{Q}} \mathbb{R}$. -/
noncomputable def evalSumFormulaSpace (t : ℝ) (ht : 0 < t) : sumFormulaSpace →ₗ[ℚ] ℝ where
  toFun v := RatFunc.eval (algebraMap ℚ ℝ) t v.1
  map_add' u v :=
    RatFunc.eval_add (algebraMap ℚ ℝ) t
      (eval₂_denom_ne_zero_of_mem_sumFormulaSpace (v := u) ht)
      (eval₂_denom_ne_zero_of_mem_sumFormulaSpace (v := v) ht)
  map_smul' q v := by
    simp only [RingHom.id_apply, SetLike.val_smul]
    conv_lhs => rw [Rat.smul_def, ratCast_eq_C]
    rw [RatFunc.eval_mul (algebraMap ℚ ℝ) t (x := RatFunc.C q) (by rw [RatFunc.denom_C]; simp)
      (eval₂_denom_ne_zero_of_mem_sumFormulaSpace (v := v) ht), RatFunc.eval_C, Rat.smul_def]
    rfl

/-- Definitional characterization of `evalSumFormulaSpace`. -/
lemma evalSumFormulaSpace_def (t : ℝ) (ht : 0 < t) (v : sumFormulaSpace) :
    evalSumFormulaSpace t ht v = RatFunc.eval (algebraMap ℚ ℝ) t v.1 := by rfl

@[simp]
lemma evalSumFormulaSpace_apply (t : ℝ) (ht : 0 < t) (v : sumFormulaSpace) :
    evalSumFormulaSpace t ht v = RatFunc.eval (algebraMap ℚ ℝ) t v.1 := by rfl

/-- Evaluation of the basis element $(x + n)^{-(l + 1)}$ at any positive real $t > 0$. -/
@[simp]
theorem eval_poleRatFunc {t : ℝ} (ht : 0 < t) (n l : ℕ) :
    RatFunc.eval (algebraMap ℚ ℝ) t (poleRatFunc n l) = ((t + (n : ℝ)) ^ (l + 1))⁻¹ := by
  have hne_poly : algebraMap (Polynomial ℚ) (RatFunc ℚ) (linPoly n ^ (l + 1)) ≠ 0 := fun h0 ↦
    pow_ne_zero _ (linPoly_ne_zero n)
      (RatFunc.algebraMap_injective ℚ (h0.trans (map_zero _).symm))
  have hmul :
      poleRatFunc n l * algebraMap (Polynomial ℚ) (RatFunc ℚ) (linPoly n ^ (l + 1)) = 1 := by
    rw [poleRatFunc_eq_inv_algebraMap, inv_mul_cancel₀ hne_poly]
  have hden1 := eval₂_denom_ne_zero_of_mem_sumFormulaSpace (v := poleRatFuncMem n l) ht
  rw [coe_poleRatFuncMem] at hden1
  have hden2 : Polynomial.eval₂ (algebraMap ℚ ℝ) t
      (RatFunc.denom (algebraMap (Polynomial ℚ) (RatFunc ℚ) (linPoly n ^ (l + 1)))) ≠ 0 := by
    rw [RatFunc.denom_algebraMap]; simp
  have heval : RatFunc.eval (algebraMap ℚ ℝ) t (poleRatFunc n l) *
      RatFunc.eval (algebraMap ℚ ℝ) t
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (linPoly n ^ (l + 1))) = 1 := by
    rw [← RatFunc.eval_mul (algebraMap ℚ ℝ) t hden1 hden2, hmul, RatFunc.eval_one]
  rw [RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval₂_pow,
    eval₂_linPoly_real] at heval
  exact eq_inv_of_mul_eq_one_left heval

/-- The degree-lowering $\mathbb{Q}$-linear endomorphism on ${\bf V}$ sending
$(x + n)^{-(l + 2)}$ to $(x + n)^{-(l + 1)}$ and $(x + n)^{-1}$ to $0$. -/
noncomputable def poleOrderShift : sumFormulaSpace →ₗ[ℚ] sumFormulaSpace :=
  sumFormulaSpaceBasis.constr ℚ fun p : ℕ × ℕ ↦
    match p.2 with
    | 0 => 0
    | l + 1 => poleRatFuncMem p.1 l

/-- Definitional characterization of `poleOrderShift`. -/
lemma poleOrderShift_def :
    poleOrderShift = sumFormulaSpaceBasis.constr ℚ fun p : ℕ × ℕ ↦
      match p.2 with
      | 0 => 0
      | l + 1 => poleRatFuncMem p.1 l := by rfl

@[simp]
lemma poleOrderShift_poleRatFuncMem_zero (n : ℕ) :
    poleOrderShift (poleRatFuncMem n 0) = 0 := by
  rw [poleOrderShift_def, ← sumFormulaSpaceBasis_apply (n, 0), Module.Basis.constr_basis]

@[simp]
lemma poleOrderShift_poleRatFuncMem_succ (n l : ℕ) :
    poleOrderShift (poleRatFuncMem n (l + 1)) = poleRatFuncMem n l := by
  rw [poleOrderShift_def, ← sumFormulaSpaceBasis_apply (n, l + 1), Module.Basis.constr_basis]

/-- The degree-lowering operator `poleOrderShift` commutes with `sumFormulaEta`. -/
theorem poleOrderShift_comp_sumFormulaEta :
    poleOrderShift.comp sumFormulaEta = sumFormulaEta.comp poleOrderShift := by
  apply sumFormulaSpaceBasis.ext; rintro ⟨n, (_ | l')⟩ <;>
    simp [LinearMap.comp_apply]

/-- The $\mathbb{Q}$-linear subspace of ${\bf V}$ of homogeneous pole order $l + 1$, spanned by
$\{(x + n)^{-(l + 1)} \mid n \in \mathbb{N}\}$. -/
noncomputable def homogeneousSumSpace (l : ℕ) : Submodule ℚ sumFormulaSpace :=
  Submodule.span ℚ (Set.range fun n : ℕ ↦ poleRatFuncMem n l)

/-- Definitional characterization of `homogeneousSumSpace`. -/
lemma homogeneousSumSpace_def (l : ℕ) :
    homogeneousSumSpace l = Submodule.span ℚ (Set.range fun n : ℕ ↦ poleRatFuncMem n l) := by rfl

/-- Every element of `homogeneousSumSpace (l + 1)` (pole order $l + 2 \ge 2$) evaluates to an
integrable function on $[1, +\infty)$. -/
theorem integrableOn_eval_of_mem_homogeneousSumSpace {l : ℕ} {v : sumFormulaSpace}
    (hv : v ∈ homogeneousSumSpace (l + 1)) :
    IntegrableOn (fun x : ℝ ↦ RatFunc.eval (algebraMap ℚ ℝ) x v.1) (Set.Ici 1) := by
  rw [homogeneousSumSpace_def] at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨n, rfl⟩
    have hint : IntegrableOn (fun x : ℝ ↦ ((n : ℝ) + x) ^ (-((l + 2 : ℕ) : ℝ))) (Set.Ici 1) :=
      integrableOn_Ici_add_rpow (by exact_mod_cast (by omega : 1 < l + 2)) (by positivity)
    refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    have hx_pos : (0 : ℝ) < x := zero_lt_one.trans_le (mem_Ici.mp hx)
    dsimp only
    rw [coe_poleRatFuncMem, eval_poleRatFunc hx_pos, add_comm (n : ℝ) x,
      Real.rpow_neg (add_pos_of_pos_of_nonneg hx_pos (Nat.cast_nonneg n)).le, Real.rpow_natCast]
  | zero =>
    have h0 : (fun x : ℝ ↦ RatFunc.eval (algebraMap ℚ ℝ) x (0 : sumFormulaSpace).1) = 0 := by
      ext x; simp
    rw [h0]; exact integrableOn_zero
  | add u w _ _ hu hw =>
    refine (hu.add hw).congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    simpa only [Pi.add_apply, evalSumFormulaSpace_apply] using
      (map_add (evalSumFormulaSpace x (zero_lt_one.trans_le (mem_Ici.mp hx))) u w).symm
  | smul q u _ hu =>
    have hq : IntegrableOn (fun x : ℝ ↦ (q : ℝ) * RatFunc.eval (algebraMap ℚ ℝ) x u.1)
        (Set.Ici 1) := hu.const_mul (q : ℝ)
    refine hq.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    simpa only [evalSumFormulaSpace_apply, Rat.smul_def] using
      (map_smul (evalSumFormulaSpace x (zero_lt_one.trans_le (mem_Ici.mp hx))) q u).symm

/-- For every $v \in {\bf V}$ of homogeneous pole order $l + 2 \ge 2$,
$(l + 1) \int_1^\infty v(x)\,dx = (\mathrm{poleOrderShift}\,v)(1)$. -/
theorem integral_eval_of_mem_homogeneousSumSpace {l : ℕ} {v : sumFormulaSpace}
    (hv : v ∈ homogeneousSumSpace (l + 1)) :
    ((l + 1 : ℕ) : ℝ) * ∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x v.1 =
      RatFunc.eval (algebraMap ℚ ℝ) 1 (poleOrderShift v).1 := by
  rw [homogeneousSumSpace_def] at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨n, rfl⟩
    have hcongr :
        ∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x (poleRatFuncMem n (l + 1)).1 =
          ∫ x in Set.Ici (1 : ℝ), (((n : ℝ) + x) ^ (l + 2))⁻¹ :=
      setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by
        rw [coe_poleRatFuncMem, eval_poleRatFunc (zero_lt_one.trans_le (mem_Ici.mp hx)), add_comm]
    rw [hcongr, integral_Ici_add_natCast_pow (by omega : 2 ≤ l + 2) (by positivity)]
    have hsub : ((l + 2 : ℕ) : ℝ) - 1 = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
      poleOrderShift_poleRatFuncMem_succ, coe_poleRatFuncMem, eval_poleRatFunc zero_lt_one,
      add_comm, show l + 2 - 1 = l + 1 from rfl]
  | zero => simp
  | add u w hu_mem hw_mem hu hw =>
    have hu_int := integrableOn_eval_of_mem_homogeneousSumSpace (homogeneousSumSpace_def _ ▸ hu_mem)
    have hw_int := integrableOn_eval_of_mem_homogeneousSumSpace (homogeneousSumSpace_def _ ▸ hw_mem)
    have hcongr : ∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x (u + w).1 =
        (∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x u.1) +
          (∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x w.1) := by
      rw [← integral_add hu_int hw_int]
      refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
      simpa only [evalSumFormulaSpace_apply] using
        map_add (evalSumFormulaSpace x (zero_lt_one.trans_le (mem_Ici.mp hx))) u w
    rw [hcongr, mul_add, hu, hw, map_add]
    simpa only [evalSumFormulaSpace_apply] using
      (map_add (evalSumFormulaSpace 1 zero_lt_one) (poleOrderShift u) (poleOrderShift w)).symm
  | smul q u _ hu =>
    have hcongr : ∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x (q • u).1 =
        (q : ℝ) * ∫ x in Set.Ici (1 : ℝ), RatFunc.eval (algebraMap ℚ ℝ) x u.1 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
      simpa only [evalSumFormulaSpace_apply, Rat.smul_def] using
        map_smul (evalSumFormulaSpace x (zero_lt_one.trans_le (mem_Ici.mp hx))) q u
    rw [hcongr, mul_left_comm, hu, map_smul]
    simpa only [evalSumFormulaSpace_apply, Rat.smul_def] using
      (map_smul (evalSumFormulaSpace 1 zero_lt_one) q (poleOrderShift u)).symm

end RatFuncSpace

/-! ### 3. Polynomial Weight, Positive Compositions, and Theorem `\label{sum}` -/

section SumFormulaTheorem

/-- The polynomial weight
$f(x_1, \dots, x_r) = \prod_{j=1}^r \left(\sum_{i=j}^r x_i - 2(r - j)\right)$
appearing in the continuous multiple zeta value sum formula. -/
def sumFormulaWeight {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, ((∑ i ∈ Finset.Ici j, x i) - 2 * ((r - 1 - j.1 : ℕ) : ℝ))

/-- Definitional characterization of `sumFormulaWeight`. -/
lemma sumFormulaWeight_def {r : ℕ} (x : Fin r → ℝ) :
    sumFormulaWeight x =
      ∏ j : Fin r, ((∑ i ∈ Finset.Ici j, x i) - 2 * ((r - 1 - j.1 : ℕ) : ℝ)) := by rfl

/-- The finite set of positive compositions of $k$ into $r$ parts: tuples
$c : \mathrm{Fin}\,r \to \mathbb{N}$ with $c_i \ge 1$ for all $i$ and $\sum_i c_i = k$. -/
def posCompositions (r k : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 k).filter fun c ↦ ∑ i, c i = k

/-- Definitional characterization of `posCompositions`. -/
lemma posCompositions_def (r k : ℕ) :
    posCompositions r k =
      (Fintype.piFinset fun _ : Fin r ↦ Finset.Icc 1 k).filter fun c ↦ ∑ i, c i = k := by rfl

@[simp, grind =]
lemma mem_posCompositions_iff {r k : ℕ} {c : Fin r → ℕ} :
    c ∈ posCompositions r k ↔ (∀ i, 1 ≤ c i) ∧ ∑ i, c i = k := by
  rw [posCompositions_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (Finset.mem_Icc.mp (h1 i)).1, h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨fun i ↦ Finset.mem_Icc.mpr ⟨h1 i, h2 ▸ Finset.single_le_sum
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩, h2⟩⟩

/-- Increment the last coordinate of a tuple $c : \mathrm{Fin}\,r \to \mathbb{N}$ by $1$,
sending $(k_1, \dots, k_{r-1}, k_r)$ to $(k_1, \dots, k_{r-1}, 1 + k_r)$. -/
def tailInc {r : ℕ} (c : Fin r → ℕ) : Fin r → ℕ :=
  fun i ↦ if i.1 + 1 = r then c i + 1 else c i

/-- Definitional characterization of `tailInc`. -/
lemma tailInc_def {r : ℕ} (c : Fin r → ℕ) :
    tailInc c = fun i ↦ if i.1 + 1 = r then c i + 1 else c i := by rfl

@[simp]
lemma tailInc_last {r : ℕ} (c : Fin (r + 1) → ℕ) :
    tailInc c (Fin.last r) = c (Fin.last r) + 1 := by simp [tailInc_def]

@[simp]
lemma tailInc_castSucc {r : ℕ} (c : Fin (r + 1) → ℕ) (j : Fin r) :
    tailInc c j.castSucc = c j.castSucc := by simp [tailInc_def, j.isLt.ne]

private lemma tailInc_mem_cmzvRealConvRegion {r k : ℕ} {c : Fin r → ℕ}
    (hc : c ∈ posCompositions r k) :
    (fun j ↦ (tailInc c j : ℝ)) ∈ cmzvRealConvRegion r := by
  have h1 := (mem_posCompositions_iff.mp hc).1
  refine admissible_tail_two_mem_cmzvRealConvRegion (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rw [tailInc_def]; simp only [show j.1 + 1 ≠ r by omega, ↓reduceIte]; exact h1 j
  · rw [tailInc_def]; simp only [hj, ↓reduceIte]; have := h1 j; omega

private noncomputable def lastShiftIntegrand {r' : ℕ} (n : ℕ) (k : Fin (r' + 1) → ℕ)
    (x : Fin (r' + 1) → ℝ) : ℝ :=
  (∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, x i) ^ k j.castSucc)⁻¹) *
    (((∑ i : Fin (r' + 1), x i) + (n : ℝ)) ^ k (Fin.last r'))⁻¹

private noncomputable def lastShiftIntegral {r' : ℕ} (n : ℕ) (k : Fin (r' + 1) → ℕ) : ℝ :=
  ∫ x in cmzvDomain (r' + 1), lastShiftIntegrand n k x

private lemma lastShiftIntegrand_zero {r' : ℕ} (k : Fin (r' + 1) → ℕ) (x : Fin (r' + 1) → ℝ) :
    lastShiftIntegrand 0 k x = cmzvRealIntegrand k x := by
  rw [lastShiftIntegrand, cmzvRealIntegrand_apply, Fin.prod_univ_castSucc]
  have hlast : Finset.Iic (Fin.last r') = Finset.univ := by ext i; simp [Fin.le_last]
  simp [hlast]

private lemma lastShiftIntegral_zero {r' : ℕ} (k : Fin (r' + 1) → ℕ) :
    lastShiftIntegral 0 k = contMZVReal k := by
  rw [lastShiftIntegral, contMZVReal_def]
  exact setIntegral_congr_fun (measurableSet_cmzvDomain (r' + 1)) fun x _ ↦
    lastShiftIntegrand_zero k x

private lemma sum_Iic_pos_of_mem_cmzvDomain {r : ℕ} {x : Fin r → ℝ} (hx : x ∈ cmzvDomain r)
    (j : Fin r) : 0 < ∑ i ∈ Finset.Iic j, x i :=
  Finset.sum_pos (fun i _ ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx i))
    ⟨j, Finset.mem_Iic.mpr le_rfl⟩

private lemma sum_univ_pos_of_mem_cmzvDomain {r' : ℕ} {x : Fin (r' + 1) → ℝ}
    (hx : x ∈ cmzvDomain (r' + 1)) : 0 < ∑ i : Fin (r' + 1), x i :=
  Finset.sum_pos (fun i _ ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx i))
    ⟨0, Finset.mem_univ 0⟩

private lemma continuousOn_sum_Iic {r : ℕ} (j : Fin r) :
    ContinuousOn (fun x : Fin r → ℝ ↦ ∑ i ∈ Finset.Iic j, x i) (cmzvDomain r) :=
  continuousOn_finsetSum _ fun i _ ↦ (continuous_apply i).continuousOn

private lemma continuousOn_sum_univ {r : ℕ} :
    ContinuousOn (fun x : Fin r → ℝ ↦ ∑ i : Fin r, x i) (cmzvDomain r) :=
  continuousOn_finsetSum _ fun i _ ↦ (continuous_apply i).continuousOn

private lemma integrableOn_lastShiftIntegrand {r' : ℕ} (n : ℕ) {k : Fin (r' + 1) → ℕ}
    (hk : (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion (r' + 1)) :
    IntegrableOn (lastShiftIntegrand n k) (cmzvDomain (r' + 1)) := by
  have hcont : ContinuousOn (lastShiftIntegrand n k) (cmzvDomain (r' + 1)) := by
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetProd _ fun j _ ↦ ContinuousOn.inv₀
        ((continuousOn_sum_Iic j.castSucc).pow _) fun x hx ↦
        pow_ne_zero _ (sum_Iic_pos_of_mem_cmzvDomain hx j.castSucc).ne'
    · exact ContinuousOn.inv₀ ((continuousOn_sum_univ.add continuousOn_const).pow _) fun x hx ↦
        pow_ne_zero _ (add_pos_of_pos_of_nonneg (sum_univ_pos_of_mem_cmzvDomain hx)
          (Nat.cast_nonneg n)).ne'
  refine (integrableOn_cmzvRealIntegrand hk).mono'
    (hcont.aestronglyMeasurable (measurableSet_cmzvDomain (r' + 1))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain (r' + 1))] with x hx
  have hsum_pos := sum_univ_pos_of_mem_cmzvDomain hx
  have hprod_nn : 0 ≤ ∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, x i) ^ k j.castSucc)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr
      (pow_nonneg (sum_Iic_pos_of_mem_cmzvDomain hx j.castSucc).le _)
  have hnn : 0 ≤ lastShiftIntegrand n k x :=
    mul_nonneg hprod_nn (inv_nonneg.mpr (pow_nonneg (add_nonneg hsum_pos.le (Nat.cast_nonneg n)) _))
  rw [Real.norm_of_nonneg hnn, ← lastShiftIntegrand_zero k x, lastShiftIntegrand,
    lastShiftIntegrand]
  refine mul_le_mul_of_nonneg_left ?_ hprod_nn
  simp only [Nat.cast_zero, add_zero]
  exact inv_anti₀ (pow_pos hsum_pos _)
    (pow_le_pow_left₀ hsum_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n]) _)

private lemma sum_Iic_castSucc_snoc {r : ℕ} (y : Fin r → ℝ) (z : ℝ) (j : Fin r) :
    ∑ i ∈ Finset.Iic j.castSucc, Fin.snoc y z i = ∑ i ∈ Finset.Iic j, y i := by
  have hIic : Finset.Iic j.castSucc = (Finset.Iic j).map Fin.castSuccEmb := by
    ext i; constructor
    · intro hi; obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · exact Finset.mem_map.mpr ⟨m, Finset.mem_Iic.mpr
          (Fin.castSucc_le_castSucc_iff.mp (Finset.mem_Iic.mp hi)), rfl⟩
      · have hle := Finset.mem_Iic.mp hi
        rw [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at hle; omega
    · intro hi; rcases Finset.mem_map.mp hi with ⟨m, hm, rfl⟩
      exact Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hm))
  rw [hIic, Finset.sum_map]; simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]

private lemma lastShiftIntegrand_snoc {r' : ℕ} (n : ℕ) (c : Fin (r' + 2) → ℕ)
    (y : Fin (r' + 1) → ℝ) (z : ℝ) :
    lastShiftIntegrand n (tailInc c) (Fin.snoc y z) =
      cmzvRealIntegrand (fun j ↦ c j.castSucc) y *
        ((((∑ i : Fin (r' + 1), y i) + (n : ℝ)) + z) ^ (c (Fin.last (r' + 1)) + 1))⁻¹ := by
  rw [lastShiftIntegrand, cmzvRealIntegrand_apply, tailInc_last]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [tailInc_castSucc, sum_Iic_castSucc_snoc]
  · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring_nf

private lemma lastShiftIntegral_peel {r' k n : ℕ} {c : Fin (r' + 2) → ℕ}
    (hc : c ∈ posCompositions (r' + 2) k) :
    (c (Fin.last (r' + 1)) : ℝ) * lastShiftIntegral n (tailInc c) =
      ∫ y in cmzvDomain (r' + 1),
        (∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c j.castSucc.castSucc)⁻¹) *
          ((∑ i : Fin (r' + 1), y i) ^ c (Fin.last r').castSucc *
            ((∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ)) ^ c (Fin.last (r' + 1)))⁻¹ := by
  have hint := integrableOn_lastShiftIntegrand n (tailInc_mem_cmzvRealConvRegion hc)
  rw [cmzvDomain_eq_shiftedCmzvDomain] at hint
  have ha1 : 1 ≤ c (Fin.last (r' + 1)) := (mem_posCompositions_iff.mp hc).1 (Fin.last (r' + 1))
  have ha_ne : (c (Fin.last (r' + 1)) : ℝ) ≠ 0 := by exact_mod_cast (by omega : c _ ≠ 0)
  rw [lastShiftIntegral, cmzvDomain_eq_shiftedCmzvDomain,
    integral_shiftedCmzvDomain_snoc (fun _ ↦ (1 : ℝ)) hint, ← cmzvDomain_eq_shiftedCmzvDomain,
    ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_cmzvDomain (r' + 1)) fun y hy ↦ ?_
  have hfun := funext (lastShiftIntegrand_snoc n c y)
  have hpos : 0 < (∑ i : Fin (r' + 1), y i + (n : ℝ)) + 1 := by
    have := sum_univ_pos_of_mem_cmzvDomain hy; positivity
  rw [hfun, integral_const_mul,
    integral_Ici_add_natCast_pow (by omega : 2 ≤ c (Fin.last (r' + 1)) + 1) hpos]
  have hsub : ((c (Fin.last (r' + 1)) + 1 : ℕ) : ℝ) - 1 = (c (Fin.last (r' + 1)) : ℝ) := by
    push_cast; ring
  have hadd : (∑ i : Fin (r' + 1), y i + (n : ℝ)) + 1 =
      (∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hIic : Finset.Iic (Fin.last r') = Finset.univ := by ext i; simp [Fin.le_last]
  rw [hsub, hadd, Nat.add_sub_cancel, cmzvRealIntegrand_apply, Fin.prod_univ_castSucc, hIic,
    mul_inv]
  field_simp [ha_ne]

private lemma sum_Ici_castSucc_real {r : ℕ} (f : Fin (r + 1) → ℝ) (j : Fin r) :
    ∑ i ∈ Finset.Ici j.castSucc, f i = (∑ i ∈ Finset.Ici j, f i.castSucc) + f (Fin.last r) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Ici.mpr (Fin.le_last _))]
  have hmap : (Finset.Ici j.castSucc).erase (Fin.last r) = (Finset.Ici j).map Fin.castSuccEmb := by
    ext i; constructor
    · intro hi; obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · simp only [Finset.mem_erase, Finset.mem_Ici, Fin.castSucc_le_castSucc_iff] at hi
        exact Finset.mem_map.mpr ⟨m, Finset.mem_Ici.mpr hi.2, rfl⟩
      · simp at hi
    · intro hi; rcases Finset.mem_map.mp hi with ⟨m, hm, rfl⟩
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last m,
        Finset.mem_Ici.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Ici.mp hm))⟩
  rw [hmap, Finset.sum_map, add_comm]; rfl

private lemma sumFormulaWeight_eq_zero_of_tail_eq_two {r' : ℕ} {c : Fin (r' + 2) → ℕ}
    (htail : c (Fin.last r').castSucc + c (Fin.last (r' + 1)) = 2) :
    sumFormulaWeight (fun i ↦ (c i : ℝ)) = 0 := by
  rw [sumFormulaWeight_def]
  refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last r').castSucc) ?_
  have hIci : Finset.Ici (Fin.last r').castSucc = {(Fin.last r').castSucc, Fin.last (r' + 1)} := by
    ext i
    simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_singleton, Fin.le_iff_val_le_val,
      Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
  rw [hIci, Finset.sum_pair (Fin.castSucc_ne_last (Fin.last r')),
    show r' + 2 - 1 - ((Fin.last r').castSucc : Fin (r' + 2)).1 = 1 by simp]
  have hcast : (c (Fin.last r').castSucc : ℝ) + (c (Fin.last (r' + 1)) : ℝ) = 2 := by
    exact_mod_cast htail
  push_cast; linarith

private def expandComp {r' : ℕ} (c' : Fin (r' + 1) → ℕ) (a : ℕ) : Fin (r' + 2) → ℕ :=
  Fin.snoc (Function.update c' (Fin.last r') a) (c' (Fin.last r') + 2 - a)

private lemma expandComp_castSucc_castSucc {r' : ℕ} (c' : Fin (r' + 1) → ℕ) (a : ℕ) (j : Fin r') :
    expandComp c' a j.castSucc.castSucc = c' j.castSucc := by
  simp [expandComp, Fin.castSucc_ne_last]

private lemma expandComp_last_castSucc {r' : ℕ} (c' : Fin (r' + 1) → ℕ) (a : ℕ) :
    expandComp c' a (Fin.last r').castSucc = a := by simp [expandComp]

private lemma expandComp_last {r' : ℕ} (c' : Fin (r' + 1) → ℕ) (a : ℕ) :
    expandComp c' a (Fin.last (r' + 1)) = c' (Fin.last r') + 2 - a := by simp [expandComp]

private lemma expandComp_mem_posCompositions {r' k : ℕ} (hk : 2 ≤ k) {c' : Fin (r' + 1) → ℕ}
    (hc' : c' ∈ posCompositions (r' + 1) (k - 2)) {a : ℕ} (ha1 : 1 ≤ a)
    (ha2 : a ≤ c' (Fin.last r') + 1) :
    expandComp c' a ∈ posCompositions (r' + 2) k := by
  rcases mem_posCompositions_iff.mp hc' with ⟨hc'1, hc'sum⟩
  refine mem_posCompositions_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · rw [expandComp_castSucc_castSucc]; exact hc'1 m.castSucc
      · rw [expandComp_last_castSucc]; exact ha1
    · rw [expandComp_last]; omega
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, expandComp_last, expandComp_last_castSucc,
      Finset.sum_congr rfl fun m _ ↦ expandComp_castSucc_castSucc c' a m]
    rw [Fin.sum_univ_castSucc] at hc'sum; omega

private lemma sumFormulaWeight_expandComp {r' : ℕ} (c' : Fin (r' + 1) → ℕ) {a : ℕ}
    (ha : a ≤ c' (Fin.last r') + 1) :
    sumFormulaWeight (fun i ↦ (expandComp c' a i : ℝ)) =
      sumFormulaWeight (fun i ↦ (c' i : ℝ)) * (expandComp c' a (Fin.last (r' + 1)) : ℝ) := by
  rw [sumFormulaWeight_def, Fin.prod_univ_castSucc, sumFormulaWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [sum_Ici_castSucc_real]
    have hlast_mem : Fin.last r' ∈ Finset.Ici j := Finset.mem_Ici.mpr (Fin.le_last j)
    rw [← Finset.add_sum_erase _ _ hlast_mem,
      ← Finset.add_sum_erase (Finset.Ici j) (fun i ↦ (c' i : ℝ)) hlast_mem]
    have herase : ∑ i ∈ (Finset.Ici j).erase (Fin.last r'), (expandComp c' a i.castSucc : ℝ) =
        ∑ i ∈ (Finset.Ici j).erase (Fin.last r'), (c' i : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · rw [expandComp_castSucc_castSucc]
        · exact absurd rfl (Finset.mem_erase.mp hi).1
    have hpair : (expandComp c' a (Fin.last r').castSucc : ℝ) +
        (expandComp c' a (Fin.last (r' + 1)) : ℝ) = (c' (Fin.last r') : ℝ) + 2 := by
      rw [expandComp_last_castSucc, expandComp_last]
      exact_mod_cast (by omega : a + (c' (Fin.last r') + 2 - a) = c' (Fin.last r') + 2)
    have hsub : ((r' + 2 - 1 - j.castSucc.1 : ℕ) : ℝ) = ((r' + 1 - 1 - j.1 : ℕ) : ℝ) + 1 := by
      have hj : j.1 ≤ r' := Nat.le_of_lt_succ j.isLt
      exact_mod_cast (by simp only [Fin.val_castSucc]; omega :
        r' + 2 - 1 - j.castSucc.1 = (r' + 1 - 1 - j.1) + 1)
    rw [herase, hsub]; linarith
  · have hIci : Finset.Ici (Fin.last (r' + 1)) = {Fin.last (r' + 1)} := by
      ext i; simp only [Finset.mem_Ici, Finset.mem_singleton]
      exact ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
    rw [hIci, Finset.sum_singleton]; simp

private lemma integrableOn_peeled_term {r' k' : ℕ} (n : ℕ) {c' : Fin (r' + 1) → ℕ}
    (hc' : c' ∈ posCompositions (r' + 1) k') {a : ℕ} (ha2 : a ≤ c' (Fin.last r') + 1) :
    IntegrableOn
      (fun y : Fin (r' + 1) → ℝ ↦
        (∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c' j.castSucc)⁻¹) *
          ((∑ i : Fin (r' + 1), y i) ^ a *
            ((∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ)) ^ (c' (Fin.last r') + 2 - a))⁻¹)
      (cmzvDomain (r' + 1)) := by
  let L : ℕ := c' (Fin.last r') + 2
  let cdom : Fin (r' + 1) → ℕ := Function.update c' (Fin.last r') L
  have hcdom_adm : (fun j ↦ (cdom j : ℝ)) ∈ cmzvRealConvRegion (r' + 1) := by
    have h1 := (mem_posCompositions_iff.mp hc').1
    refine admissible_tail_two_mem_cmzvRealConvRegion (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hne : j ≠ Fin.last r' := fun h ↦ by rw [h, Fin.val_last] at hj; omega
      simpa [cdom, hne] using h1 j
    · rw [show j = Fin.last r' from Fin.ext (by rw [Fin.val_last]; omega)]
      simp only [cdom, Function.update_self, L]; omega
  have hcont : ContinuousOn
      (fun y : Fin (r' + 1) → ℝ ↦
        (∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c' j.castSucc)⁻¹) *
          ((∑ i : Fin (r' + 1), y i) ^ a *
            ((∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ)) ^ (L - a))⁻¹)
      (cmzvDomain (r' + 1)) := by
    refine ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetProd _ fun j _ ↦ ContinuousOn.inv₀
        ((continuousOn_sum_Iic j.castSucc).pow _) fun y hy ↦
        pow_ne_zero _ (sum_Iic_pos_of_mem_cmzvDomain hy j.castSucc).ne'
    · exact ContinuousOn.inv₀
        ((continuousOn_sum_univ.pow _).mul ((continuousOn_sum_univ.add continuousOn_const).pow _))
        fun y hy ↦ mul_ne_zero (pow_ne_zero _ (sum_univ_pos_of_mem_cmzvDomain hy).ne')
          (pow_ne_zero _ (add_pos_of_pos_of_nonneg (sum_univ_pos_of_mem_cmzvDomain hy)
            (Nat.cast_nonneg (n + 1))).ne')
  refine (integrableOn_cmzvRealIntegrand hcdom_adm).mono'
    (hcont.aestronglyMeasurable (measurableSet_cmzvDomain (r' + 1))) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain (r' + 1))] with y hy
  have hA_pos := sum_univ_pos_of_mem_cmzvDomain hy
  have hprod_nn : 0 ≤ ∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c' j.castSucc)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr
      (pow_nonneg (sum_Iic_pos_of_mem_cmzvDomain hy j.castSucc).le _)
  have hden_pos : 0 < (∑ i : Fin (r' + 1), y i) ^ a *
      ((∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ)) ^ (L - a) :=
    mul_pos (pow_pos hA_pos a) (pow_pos (add_pos_of_pos_of_nonneg hA_pos (Nat.cast_nonneg _)) _)
  have hprod_eq : ∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ cdom j.castSucc)⁻¹ =
      ∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c' j.castSucc)⁻¹ :=
    Finset.prod_congr rfl fun j _ ↦ by simp [cdom, Fin.castSucc_ne_last]
  have hIic : Finset.Iic (Fin.last r') = Finset.univ := by ext i; simp [Fin.le_last]
  rw [Real.norm_of_nonneg (mul_nonneg hprod_nn (inv_nonneg.mpr hden_pos.le)),
    cmzvRealIntegrand_apply, Fin.prod_univ_castSucc, hprod_eq, hIic]
  simp only [cdom, Function.update_self]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hA_pos L) ?_) hprod_nn
  conv_lhs => rw [show L = a + (L - a) by dsimp only [L]; omega, pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hA_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)]) _)
    (pow_nonneg hA_pos.le a)

private lemma sum_posCompositions_succ_eq_sigma {r' k : ℕ} (hk : 2 ≤ k)
    (F : (Fin (r' + 2) → ℕ) → ℝ)
    (hzero : ∀ c ∈ posCompositions (r' + 2) k,
      c (Fin.last r').castSucc + c (Fin.last (r' + 1)) = 2 → F c = 0) :
    ∑ c ∈ posCompositions (r' + 2) k, F c =
      ∑ c' ∈ posCompositions (r' + 1) (k - 2),
        ∑ a ∈ Finset.Icc 1 (c' (Fin.last r') + 1), F (expandComp c' a) := by
  let A := (posCompositions (r' + 2) k).filter fun c ↦
    3 ≤ c (Fin.last r').castSucc + c (Fin.last (r' + 1))
  have hfilter : ∑ c ∈ posCompositions (r' + 2) k, F c = ∑ c ∈ A, F c := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnotA ↦ ?_).symm
    have h1 := (mem_posCompositions_iff.mp hc).1
    have hlt : ¬ (3 ≤ c (Fin.last r').castSucc + c (Fin.last (r' + 1))) := fun h3 ↦
      hnotA (Finset.mem_filter.mpr ⟨hc, h3⟩)
    exact hzero c hc (by have := h1 (Fin.last r').castSucc; have := h1 (Fin.last (r' + 1)); omega)
  let B : Finset (Σ c' : Fin (r' + 1) → ℕ, ℕ) :=
    (posCompositions (r' + 1) (k - 2)).sigma fun c' ↦ Finset.Icc 1 (c' (Fin.last r') + 1)
  have hsig := Finset.sum_sigma (posCompositions (r' + 1) (k - 2))
    (fun c' ↦ Finset.Icc 1 (c' (Fin.last r') + 1)) (fun p ↦ F (expandComp p.1 p.2))
  rw [hfilter, ← hsig]
  refine (Finset.sum_bij (fun (p : Σ _ : Fin (r' + 1) → ℕ, ℕ) _ ↦ expandComp p.1 p.2)
    ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · rintro ⟨c', a⟩ hp; rcases Finset.mem_sigma.mp hp with ⟨hc', ha⟩
    dsimp only at hc' ha ⊢; rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
    refine Finset.mem_filter.mpr ⟨expandComp_mem_posCompositions hk hc' ha1 ha2, ?_⟩
    rw [expandComp_last_castSucc, expandComp_last]
    have := (mem_posCompositions_iff.mp hc').1 (Fin.last r'); omega
  · rintro ⟨c₁, a₁⟩ hp₁ ⟨c₂, a₂⟩ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨_, ha₁⟩; rcases Finset.mem_sigma.mp hp₂ with ⟨_, ha₂⟩
    dsimp only at ha₁ ha₂ heq
    rcases Finset.mem_Icc.mp ha₁ with ⟨_, ha₁2⟩; rcases Finset.mem_Icc.mp ha₂ with ⟨_, ha₂2⟩
    have ha_eq : a₁ = a₂ := by
      simpa [expandComp_last_castSucc] using congrFun heq (Fin.last r').castSucc
    have hlast_eq : c₁ (Fin.last r') = c₂ (Fin.last r') := by
      have h := congrFun heq (Fin.last (r' + 1))
      rw [expandComp_last, expandComp_last, ha_eq] at h; omega
    have hc_eq : c₁ = c₂ := by
      ext j; obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · simpa [expandComp_castSucc_castSucc] using congrFun heq m.castSucc.castSucc
      · exact hlast_eq
    cases hc_eq; cases ha_eq; rfl
  · intro c hcA
    rcases Finset.mem_filter.mp hcA with ⟨hc, h3⟩
    rcases mem_posCompositions_iff.mp hc with ⟨hc1, hcsum⟩
    let c' : Fin (r' + 1) → ℕ :=
      Function.update (fun j : Fin (r' + 1) ↦ c j.castSucc) (Fin.last r')
        (c (Fin.last r').castSucc + c (Fin.last (r' + 1)) - 2)
    refine ⟨⟨c', c (Fin.last r').castSucc⟩,
      Finset.mem_sigma.mpr ⟨mem_posCompositions_iff.mpr ⟨fun j ↦ ?_, ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
      · simp only [c', Function.update_of_ne (Fin.castSucc_ne_last m)]; exact hc1 _
      · simp only [c', Function.update_self]; omega
    · have hpref : ∑ m : Fin r', c' m.castSucc = ∑ m : Fin r', c m.castSucc.castSucc :=
        Finset.sum_congr rfl fun m _ ↦ by
          simp only [c', Function.update_of_ne (Fin.castSucc_ne_last m)]
      rw [Fin.sum_univ_castSucc, hpref]
      simp only [c', Function.update_self]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hcsum; omega
    · refine Finset.mem_Icc.mpr ⟨hc1 _, ?_⟩
      simp only [c', Function.update_self]; have := hc1 (Fin.last (r' + 1)); omega
    · dsimp only; ext i
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
        · rw [expandComp_castSucc_castSucc]
          simp only [c', Function.update_of_ne (Fin.castSucc_ne_last m)]
        · rw [expandComp_last_castSucc]
      · rw [expandComp_last]; simp only [c', Function.update_self]; omega

private lemma sumFormula_lastShiftIntegral_base {k n : ℕ} (hk : 0 < k) :
    ∑ c ∈ posCompositions 1 k,
      sumFormulaWeight (fun i ↦ (c i : ℝ)) * lastShiftIntegral n (tailInc c) =
    RatFunc.eval (algebraMap ℚ ℝ) 1
      ((sumFormulaEta ^ 0) (poleRatFuncMem n (k - 1))).1 := by
  have hpos_eq : posCompositions 1 k = {fun _ : Fin 1 ↦ k} := by
    ext c; simp only [mem_posCompositions_iff, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun ⟨_, hc0⟩ ↦ by ext i; fin_cases i; exact hc0, fun h ↦ h ▸ ⟨fun _ ↦ hk, rfl⟩⟩
  have hw : sumFormulaWeight (fun _ : Fin 1 ↦ (k : ℝ)) = (k : ℝ) := by
    rw [sumFormulaWeight_def, Fin.prod_univ_one]
    have h0 : Finset.Ici (0 : Fin 1) = {0} := by ext i; fin_cases i; simp
    simp [h0]
  rw [hpos_eq, Finset.sum_singleton, hw, lastShiftIntegral]
  let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp : MeasurePreserving em volume volume := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  have hpre : em.symm ⁻¹' cmzvDomain 1 = Set.Ici (1 : ℝ) := by ext u; simp [em, mem_cmzvDomain_iff]
  rw [← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding
    (lastShiftIntegrand n (tailInc fun _ : Fin 1 ↦ k)) (cmzvDomain 1), hpre]
  have hfun : (fun u : ℝ ↦ lastShiftIntegrand n (tailInc fun _ : Fin 1 ↦ k) (em.symm u)) =
      fun u : ℝ ↦ (((n : ℝ) + u) ^ (k + 1))⁻¹ := by
    ext u; simp only [lastShiftIntegrand, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      tailInc_last, em, MeasurableEquiv.piUnique_symm_apply]
    rw [Fin.sum_univ_one]; simp [add_comm]
  rw [hfun, integral_Ici_add_natCast_pow (by omega : 2 ≤ k + 1) (by positivity)]
  have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hk.ne'), one_mul, Nat.add_sub_cancel,
    pow_zero, one_apply_eq_self, coe_poleRatFuncMem, eval_poleRatFunc zero_lt_one,
    Nat.sub_add_cancel hk, add_comm]

private lemma sumFormula_lastShiftIntegral :
    ∀ (r' k n : ℕ), 2 * r' < k →
      ∑ c ∈ posCompositions (r' + 1) k,
        sumFormulaWeight (fun i ↦ (c i : ℝ)) * lastShiftIntegral n (tailInc c) =
      RatFunc.eval (algebraMap ℚ ℝ) 1
        ((sumFormulaEta ^ r') (poleRatFuncMem n (k - 2 * r' - 1))).1 := by
  intro r'
  induction r' with
  | zero =>
    intro k n hk
    simpa only [mul_zero, Nat.sub_zero] using sumFormula_lastShiftIntegral_base (by omega : 0 < k)
  | succ r' ih =>
    intro k n hk
    rw [sum_posCompositions_succ_eq_sigma (by omega : 2 ≤ k) _ fun c _ htail ↦ by
      rw [sumFormulaWeight_eq_zero_of_tail_eq_two htail, zero_mul]]
    have hinner : ∀ c' ∈ posCompositions (r' + 1) (k - 2),
        ∑ a ∈ Finset.Icc 1 (c' (Fin.last r') + 1),
          sumFormulaWeight (fun i ↦ (expandComp c' a i : ℝ)) *
            lastShiftIntegral n (tailInc (expandComp c' a)) =
        sumFormulaWeight (fun i ↦ (c' i : ℝ)) *
          (((n + 1 : ℕ) : ℝ)⁻¹ *
            (lastShiftIntegral 0 (tailInc c') - lastShiftIntegral (n + 1) (tailInc c'))) := by
      intro c' hc'
      let L : ℕ := c' (Fin.last r') + 2
      have hterm : ∀ a ∈ Finset.Icc 1 (c' (Fin.last r') + 1),
          sumFormulaWeight (fun i ↦ (expandComp c' a i : ℝ)) *
            lastShiftIntegral n (tailInc (expandComp c' a)) =
          sumFormulaWeight (fun i ↦ (c' i : ℝ)) *
            ∫ y in cmzvDomain (r' + 1),
              (∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c' j.castSucc)⁻¹) *
                ((∑ i : Fin (r' + 1), y i) ^ a *
                  ((∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ)) ^ (L - a))⁻¹ := by
        intro a ha; rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
        rw [sumFormulaWeight_expandComp c' ha2, mul_assoc,
          lastShiftIntegral_peel (expandComp_mem_posCompositions (by omega) hc' ha1 ha2)]
        congr 1
        refine setIntegral_congr_fun (measurableSet_cmzvDomain (r' + 1)) fun y _ ↦ ?_
        rw [expandComp_last_castSucc, expandComp_last]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [expandComp_castSucc_castSucc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
      rw [← integral_finsetSum (Finset.Icc 1 (c' (Fin.last r') + 1)) fun a ha ↦
        integrableOn_peeled_term n hc' (Finset.mem_Icc.mp ha).2]
      have hsub_int : ∫ y in cmzvDomain (r' + 1),
          ∑ a ∈ Finset.Icc 1 (c' (Fin.last r') + 1),
            (∏ j : Fin r', ((∑ i ∈ Finset.Iic j.castSucc, y i) ^ c' j.castSucc)⁻¹) *
              ((∑ i : Fin (r' + 1), y i) ^ a *
                ((∑ i : Fin (r' + 1), y i) + ((n + 1 : ℕ) : ℝ)) ^ (L - a))⁻¹ =
          ∫ y in cmzvDomain (r' + 1),
            ((n + 1 : ℕ) : ℝ)⁻¹ *
              (lastShiftIntegrand 0 (tailInc c') y -
                lastShiftIntegrand (n + 1) (tailInc c') y) := by
        refine setIntegral_congr_fun (measurableSet_cmzvDomain (r' + 1)) fun y hy ↦ ?_
        rw [← Finset.mul_sum]
        have hA_pos := sum_univ_pos_of_mem_cmzvDomain hy
        have hc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hLsub : L - 1 = c' (Fin.last r') + 1 := by dsimp only [L]; omega
        rw [← hLsub, sum_inv_pow_mul_add_pow (by dsimp only [L]; omega) hA_pos.ne' hc_pos.ne'
          (add_pos hA_pos hc_pos).ne', hLsub]
        simp only [lastShiftIntegrand, tailInc_castSucc, tailInc_last, Nat.cast_zero, add_zero]
        ring
      rw [hsub_int, integral_const_mul, integral_sub
        (integrableOn_lastShiftIntegrand 0 (tailInc_mem_cmzvRealConvRegion hc'))
        (integrableOn_lastShiftIntegrand (n + 1) (tailInc_mem_cmzvRealConvRegion hc'))]; rfl
    rw [Finset.sum_congr rfl fun c' hc' ↦ hinner c' hc']
    have hsplit_sum :
        ∑ c' ∈ posCompositions (r' + 1) (k - 2),
          sumFormulaWeight (fun i ↦ (c' i : ℝ)) *
            (((n + 1 : ℕ) : ℝ)⁻¹ *
              (lastShiftIntegral 0 (tailInc c') - lastShiftIntegral (n + 1) (tailInc c'))) =
        ((n + 1 : ℕ) : ℝ)⁻¹ *
          ((∑ c' ∈ posCompositions (r' + 1) (k - 2),
              sumFormulaWeight (fun i ↦ (c' i : ℝ)) * lastShiftIntegral 0 (tailInc c')) -
           (∑ c' ∈ posCompositions (r' + 1) (k - 2),
              sumFormulaWeight (fun i ↦ (c' i : ℝ)) * lastShiftIntegral (n + 1) (tailInc c'))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ ↦ by ring
    rw [hsplit_sum, ih (k - 2) 0 (by omega), ih (k - 2) (n + 1) (by omega),
      show k - 2 - 2 * r' - 1 = k - 2 * (r' + 1) - 1 by omega]
    set l : ℕ := k - 2 * (r' + 1) - 1
    have hlin :
        ((n + 1 : ℕ) : ℝ)⁻¹ *
          (RatFunc.eval (algebraMap ℚ ℝ) 1 ((sumFormulaEta ^ r') (poleRatFuncMem 0 l)).1 -
            RatFunc.eval (algebraMap ℚ ℝ) 1 ((sumFormulaEta ^ r') (poleRatFuncMem (n + 1) l)).1) =
        evalSumFormulaSpace 1 zero_lt_one
          (((n + 1 : ℚ)⁻¹) • ((sumFormulaEta ^ r') (poleRatFuncMem 0 l) -
            (sumFormulaEta ^ r') (poleRatFuncMem (n + 1) l))) := by
      rw [map_smul, map_sub, Rat.smul_def, evalSumFormulaSpace_apply, evalSumFormulaSpace_apply]
      push_cast; rfl
    rw [hlin, ← map_sub, ← map_smul, ← sumFormulaEta_poleRatFuncMem n l, ← mul_apply_eq_comp,
      ← pow_succ, evalSumFormulaSpace_apply]

/-- **Sum formula for continuous multiple zeta values** (Theorem `\label{sum}`):
for $r \ge 2$ and $k > 2(r - 1)$,
$$\sum_{\substack{k_1 + \cdots + k_r = k \\ k_1, \dots, k_r \ge 1}}
  f(k_1, \dots, k_r)\,\zeta^{\mathcal{C}}(k_1, \dots, k_{r - 1}, 1 + k_r)
= \eta^{r - 1}\!\left(\frac{1}{x^{k - 2(r - 1)}}\right)\Bigg|_{x = 1}.$$ -/
theorem sumFormula_contMZVReal {r k : ℕ} (hr : 2 ≤ r) (hk : 2 * (r - 1) < k) :
    ∑ c ∈ posCompositions r k,
      sumFormulaWeight (fun i ↦ (c i : ℝ)) * contMZVReal (tailInc c) =
    RatFunc.eval (algebraMap ℚ ℝ) 1
      ((sumFormulaEta ^ (r - 1)) (poleRatFuncMem 0 (k - 2 * (r - 1) - 1))).1 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk ⊢
  rw [← sumFormula_lastShiftIntegral r' k 0 hk]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [lastShiftIntegral_zero]

end SumFormulaTheorem

/-! ### 4. Explicit Examples for Depths $r = 2, 3, 4$ (Example (i)–(iii)) -/

section Examples

private lemma sumFormulaEta_pow_one_zero (l : ℕ) :
    (sumFormulaEta ^ 1) (poleRatFuncMem 0 l) =
      poleRatFuncMem 0 l - poleRatFuncMem 1 l := by
  rw [pow_one, sumFormulaEta_poleRatFuncMem]; norm_num

private lemma sumFormulaEta_pow_two_zero (l : ℕ) :
    (sumFormulaEta ^ 2) (poleRatFuncMem 0 l) =
      (1 / 2 : ℚ) • poleRatFuncMem 0 l - poleRatFuncMem 1 l +
        (1 / 2 : ℚ) • poleRatFuncMem 2 l := by
  rw [pow_succ', mul_apply_eq_comp, sumFormulaEta_pow_one_zero, map_sub,
    sumFormulaEta_poleRatFuncMem, sumFormulaEta_poleRatFuncMem]; module

private lemma sumFormulaEta_pow_three_zero (l : ℕ) :
    (sumFormulaEta ^ 3) (poleRatFuncMem 0 l) =
      (1 / 6 : ℚ) • poleRatFuncMem 0 l - (1 / 2 : ℚ) • poleRatFuncMem 1 l +
        (1 / 2 : ℚ) • poleRatFuncMem 2 l - (1 / 6 : ℚ) • poleRatFuncMem 3 l := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', mul_apply_eq_comp, sumFormulaEta_pow_two_zero,
    map_add, map_sub, map_smul, map_smul, sumFormulaEta_poleRatFuncMem,
    sumFormulaEta_poleRatFuncMem, sumFormulaEta_poleRatFuncMem]; module

/-- Depth-$2$ sum formula (Example (i)): for $k > 2$,
$(k - 2) \sum_{k_1 + k_2 = k} k_2\,\zeta^{\mathcal{C}}(k_1, 1 + k_2) = 1 - 2^{-(k - 2)}$. -/
theorem sumFormula_example_two {k : ℕ} (hk : 2 < k) :
    ((k - 2 : ℕ) : ℝ) * ∑ c ∈ posCompositions 2 k, (c 1 : ℝ) * contMZVReal ![c 0, 1 + c 1] =
      1 - ((2 : ℝ) ^ (k - 2))⁻¹ := by
  have hmain := sumFormula_contMZVReal (r := 2) (k := k) le_rfl (by omega)
  have hlhs : ((k - 2 : ℕ) : ℝ) *
      ∑ c ∈ posCompositions 2 k, (c 1 : ℝ) * contMZVReal ![c 0, 1 + c 1] =
      ∑ c ∈ posCompositions 2 k,
        sumFormulaWeight (fun i ↦ (c i : ℝ)) * contMZVReal (tailInc c) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum : (c 0 : ℝ) + (c 1 : ℝ) = (k : ℝ) := by
      exact_mod_cast (by simpa [Fin.sum_univ_two] using (mem_posCompositions_iff.mp hc).2)
    have htail : tailInc c = ![c 0, 1 + c 1] := by
      ext i; fin_cases i <;> simp [tailInc_def, add_comm]
    have hw : sumFormulaWeight (fun i ↦ (c i : ℝ)) = ((k - 2 : ℕ) : ℝ) * (c 1 : ℝ) := by
      rw [sumFormulaWeight_def, Fin.prod_univ_two,
        show Finset.Ici (0 : Fin 2) = {0, 1} by decide, show Finset.Ici (1 : Fin 2) = {1} by decide,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, Nat.cast_one, Nat.cast_zero, mul_one,
        mul_zero, sub_zero, hk2]
      linear_combination (c 1 : ℝ) * hsum
    rw [htail, hw]; ring
  rw [hlhs, hmain, show (2 : ℕ) - 1 = 1 from rfl, sumFormulaEta_pow_one_zero,
    ← evalSumFormulaSpace_apply 1 zero_lt_one, map_sub]
  simp only [evalSumFormulaSpace_apply, coe_poleRatFuncMem, eval_poleRatFunc zero_lt_one,
    show k - 2 * (2 - 1) - 1 + 1 = k - 2 by omega]
  norm_num

/-- Depth-$3$ sum formula (Example (ii)): for $k > 4$,
$(k - 4) \sum_{k_1 + k_2 + k_3 = k} k_3(k_2 + k_3 - 2)\,\zeta^{\mathcal{C}}(k_1, k_2, 1 + k_3)
= \frac{1}{2} - 2^{-(k - 4)} + \frac{1}{2} \cdot 3^{-(k - 4)}$. -/
theorem sumFormula_example_three {k : ℕ} (hk : 4 < k) :
    ((k - 4 : ℕ) : ℝ) *
        ∑ c ∈ posCompositions 3 k,
          (c 2 : ℝ) * ((c 1 : ℝ) + (c 2 : ℝ) - 2) * contMZVReal ![c 0, c 1, 1 + c 2] =
      1 / 2 - ((2 : ℝ) ^ (k - 4))⁻¹ + (1 / 2) * ((3 : ℝ) ^ (k - 4))⁻¹ := by
  have hmain := sumFormula_contMZVReal (r := 3) (k := k) (by decide) (by omega)
  have hlhs : ((k - 4 : ℕ) : ℝ) *
      ∑ c ∈ posCompositions 3 k,
        (c 2 : ℝ) * ((c 1 : ℝ) + (c 2 : ℝ) - 2) * contMZVReal ![c 0, c 1, 1 + c 2] =
      ∑ c ∈ posCompositions 3 k,
        sumFormulaWeight (fun i ↦ (c i : ℝ)) * contMZVReal (tailInc c) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum : (c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ) = (k : ℝ) := by
      exact_mod_cast (by simpa [Fin.sum_univ_three] using (mem_posCompositions_iff.mp hc).2)
    have htail : tailInc c = ![c 0, c 1, 1 + c 2] := by
      ext i; fin_cases i <;> simp [tailInc_def, add_comm]
    have hw : sumFormulaWeight (fun i ↦ (c i : ℝ)) =
        ((k - 4 : ℕ) : ℝ) * ((c 1 : ℝ) + (c 2 : ℝ) - 2) * (c 2 : ℝ) := by
      rw [sumFormulaWeight_def, Fin.prod_univ_three,
        show Finset.Ici (0 : Fin 3) = {0, 1, 2} by decide,
        show Finset.Ici (1 : Fin 3) = {1, 2} by decide,
        show Finset.Ici (2 : Fin 3) = {2} by decide]
      have hk4 : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
      simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Finset.sum_singleton, Fin.val_zero,
        Fin.val_one, Fin.val_two, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
        mul_one, mul_zero, sub_zero, hk4]
      linear_combination ((c 1 : ℝ) + (c 2 : ℝ) - 2) * (c 2 : ℝ) * hsum
    rw [htail, hw]; ring
  rw [hlhs, hmain, show (3 : ℕ) - 1 = 2 from rfl, sumFormulaEta_pow_two_zero,
    ← evalSumFormulaSpace_apply 1 zero_lt_one, map_add, map_sub, map_smul, map_smul]
  simp only [Rat.smul_def, evalSumFormulaSpace_apply, coe_poleRatFuncMem,
    eval_poleRatFunc zero_lt_one, show k - 2 * (3 - 1) - 1 + 1 = k - 4 by omega]
  norm_num

/-- Depth-$4$ sum formula (Example (iii)): for $k > 6$,
$(k - 6) \sum_{k_1 + k_2 + k_3 + k_4 = k} k_4(k_3 + k_4 - 2)(k_2 + k_3 + k_4 - 4)\,
\zeta^{\mathcal{C}}(k_1, k_2, k_3, 1 + k_4)
= \frac{1}{6} - \frac{1}{2} \cdot 2^{-(k - 6)} + \frac{1}{2} \cdot 3^{-(k - 6)}
- \frac{1}{6} \cdot 4^{-(k - 6)}$. -/
theorem sumFormula_example_four {k : ℕ} (hk : 6 < k) :
    ((k - 6 : ℕ) : ℝ) *
        ∑ c ∈ posCompositions 4 k,
          (c 3 : ℝ) * ((c 2 : ℝ) + (c 3 : ℝ) - 2) *
            ((c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) - 4) *
            contMZVReal ![c 0, c 1, c 2, 1 + c 3] =
      1 / 6 - (1 / 2) * ((2 : ℝ) ^ (k - 6))⁻¹ + (1 / 2) * ((3 : ℝ) ^ (k - 6))⁻¹ -
        (1 / 6) * ((4 : ℝ) ^ (k - 6))⁻¹ := by
  have hmain := sumFormula_contMZVReal (r := 4) (k := k) (by decide) (by omega)
  have hlhs : ((k - 6 : ℕ) : ℝ) *
      ∑ c ∈ posCompositions 4 k,
        (c 3 : ℝ) * ((c 2 : ℝ) + (c 3 : ℝ) - 2) *
          ((c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) - 4) *
          contMZVReal ![c 0, c 1, c 2, 1 + c 3] =
      ∑ c ∈ posCompositions 4 k,
        sumFormulaWeight (fun i ↦ (c i : ℝ)) * contMZVReal (tailInc c) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsum : (c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) = (k : ℝ) := by
      exact_mod_cast (by simpa [Fin.sum_univ_four] using (mem_posCompositions_iff.mp hc).2)
    have htail : tailInc c = ![c 0, c 1, c 2, 1 + c 3] := by
      ext i; fin_cases i <;> simp [tailInc_def, add_comm]
    have hw : sumFormulaWeight (fun i ↦ (c i : ℝ)) =
        ((k - 6 : ℕ) : ℝ) * ((c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) - 4) *
          ((c 2 : ℝ) + (c 3 : ℝ) - 2) * (c 3 : ℝ) := by
      rw [sumFormulaWeight_def, Fin.prod_univ_four,
        show Finset.Ici (0 : Fin 4) = {0, 1, 2, 3} by decide,
        show Finset.Ici (1 : Fin 4) = {1, 2, 3} by decide,
        show Finset.Ici (2 : Fin 4) = {2, 3} by decide,
        show Finset.Ici (3 : Fin 4) = {3} by decide]
      have hk6 : ((k - 6 : ℕ) : ℝ) = (k : ℝ) - 6 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton, Fin.val_zero,
        Fin.val_one, Fin.val_two, hval3, Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one,
        Nat.cast_zero, mul_one, mul_zero, sub_zero, hk6]
      linear_combination
        ((c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) - 4) * ((c 2 : ℝ) + (c 3 : ℝ) - 2) * (c 3 : ℝ) * hsum
    rw [htail, hw]; ring
  rw [hlhs, hmain, show (4 : ℕ) - 1 = 3 from rfl, sumFormulaEta_pow_three_zero,
    ← evalSumFormulaSpace_apply 1 zero_lt_one, map_sub, map_add, map_sub, map_smul, map_smul,
    map_smul, map_smul]
  simp only [Rat.smul_def, evalSumFormulaSpace_apply, coe_poleRatFuncMem,
    eval_poleRatFunc zero_lt_one, show k - 2 * (4 - 1) - 1 + 1 = k - 6 by omega]
  norm_num

end Examples

end Papers.arxiv_2111_15062
