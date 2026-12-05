module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Saeid Hashemi Karouei,
Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, "On Reversing Operator
Choi-Davis-Jensen inequality", arXiv:2104.02350 (v1), https://arxiv.org/abs/2104.02350.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Kantorovich
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.InnerProductSpace.OperatorConvex.ChoiDavisJensen
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Additive Kantorovich Difference Bounds, Non-Commutative Benchmark, and Furuta Refinements

This module formalizes the second half of Section 2 (lines 320–419) of Seyyed Saeid Hashemi
Karouei, Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, *On Reversing Operator
Choi-Davis-Jensen inequality* (arXiv:2104.02350v1):

1. **Additive Kantorovich difference bounds for unital positive linear maps**: for self-adjoint
   $A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($0 < m < M$)
   and unital positive $\Phi : \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$, the
   $t$-power chord operator interpolates between $\Phi(A^r)$ and
   $C(m, M, r)\mathbf{1}_{\mathcal{K}} + \Phi(A)^r$ both for $t \in (0, 1)$ with $1 / t \le r$
   (with quadratic specialization $t = 1 / 2$ for $2 \le r$) and for negative exponents $r < 0$.
2. **Concrete $2 \times 2$ matrix benchmark and strict Loewner inequalities**: on
   $\mathbb{C}^2 = \text{`EuclideanSpace ℂ (Fin 2)`}$, the self-adjoint matrix operator
   $A = \begin{bmatrix} 2 & -1 \\ -1 & 3 \end{bmatrix}$
   (`Papers.arxiv_2104_02350.exampleTwoByTwoOp`) satisfies
   $\sigma_{\mathbb{R}}(A) \subseteq [27/20, 19/5]$, normalized trace
   $\Phi(T) = \frac{1}{2}\mathrm{tr}(T)\mathbf{1}_{\mathbb{C}}$
   (`Papers.arxiv_2104_02350.normalizedTraceFin2`) gives
   $\Phi(A^{-1}) = \frac{1}{2}\mathbf{1}_{\mathbb{C}}$, and the quadratic chord refinement
   satisfies both strict Loewner inequalities between $\Phi(A^{-1})$ and
   $\frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$.
3. **Furuta's power inequality, Mond–Pečarić vector Jensen inequality, and two-operator Furuta
   refinements**: the background Furuta inequality $A^r \le K(m, M, r) B^r$ ($1 < r$, plus
   $A^1 \le B^1$) for $A \le B$, the unit-vector Mond–Pečarić operator Jensen inequality together
   with a counterexample when $\|x\| = 1$ is omitted, the repaired two-operator power-chord bound
   for $A \le B$ together with a counterexample when $A \le B$ is omitted, and the resulting
   multiplicative ($K(m, M, r)$) and additive ($C(m, M, r)$) power-chord refinements of Furuta's
   inequality.

## Main declarations

- `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovichDiff_add`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovichDiff_add`,
  `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovichDiff_add_of_neg`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovichDiff_add_of_neg`: additive
  Kantorovich difference constant $C(m, M, r)$ bounds for $1 / t \le r$, $2 \le r$, and $r < 0$.
- `Papers.arxiv_2104_02350.exampleTwoByTwoOp`,
  `Papers.arxiv_2104_02350.isSelfAdjoint_exampleTwoByTwoOp`,
  `Papers.arxiv_2104_02350.spectrum_exampleTwoByTwoOp_subset_Icc`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_one`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_inverse_exampleTwoByTwoOp`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_exampleTwoByTwoOp_strict_bounds`: $2 \times 2$
  benchmark operator, normalized trace map, exact inverse trace, and strict Loewner inequalities.
- `Papers.arxiv_2104_02350.rpow_le_kantorovich_smul_rpow_of_le`,
  `Papers.arxiv_2104_02350.rpow_one_le_rpow_one_of_le`: Furuta's operator power inequality for
  $A \le B$.
- `Papers.arxiv_2104_02350.mond_pecaric_jensen_le`,
  `Papers.arxiv_2104_02350.ofReal_mond_pecaric_jensen_le`,
  `Papers.arxiv_2104_02350.not_lemma_2_10_without_unit_norm`: unit-vector Mond–Pečarić operator
  Jensen inequality and non-unit-vector counterexample.
- `Papers.arxiv_2104_02350.cfc_le_rpow_chord_le_sSup_add_smul_of_le`,
  `Papers.arxiv_2104_02350.not_theorem_2_11_without_le`: two-operator power-chord secant
  refinement under $A \le B$, and counterexample without $A \le B$.
- `Papers.arxiv_2104_02350.rpow_le_rpow_chord_le_kantorovich_smul_of_le`,
  `Papers.arxiv_2104_02350.rpow_le_rpow_chord_le_kantorovichDiff_add_of_le`,
  `Papers.arxiv_2104_02350.rpow_le_rpow_chord_le_kantorovich_and_diff_of_le`,
  `Papers.arxiv_2104_02350.exists_noncommuting_furuta_pair`: multiplicative and additive
  Kantorovich power-chord refinements for $A \le B$, together with a non-commuting $2 \times 2$
  intended-domain witness.

## Source correspondence

Read against `main.tex` (arXiv:2104.02350v1):

- Section 2, Corollary 2.8 and equation `(2.10)` (``, lines 320–338):
  `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovichDiff_add`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovichDiff_add`,
  `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovichDiff_add_of_neg`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovichDiff_add_of_neg`.
- Section 2, Example 2.9 (lines 340–353): `Papers.arxiv_2104_02350.exampleTwoByTwoOp`,
  `Papers.arxiv_2104_02350.exampleTwoByTwoOp_def`,
  `Papers.arxiv_2104_02350.exampleTwoByTwoOp_apply_zero`,
  `Papers.arxiv_2104_02350.exampleTwoByTwoOp_apply_one`,
  `Papers.arxiv_2104_02350.isSelfAdjoint_exampleTwoByTwoOp`,
  `Papers.arxiv_2104_02350.spectrum_exampleTwoByTwoOp_subset_Icc`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_def`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_apply`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_one`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_inverse_exampleTwoByTwoOp`,
  `Papers.arxiv_2104_02350.normalizedTraceFin2_exampleTwoByTwoOp_strict_bounds`.
- Section 2, Furuta background inequality `(2.11)` (``, lines 355–358):
  `Papers.arxiv_2104_02350.rpow_le_kantorovich_smul_rpow_of_le`,
  `Papers.arxiv_2104_02350.rpow_one_le_rpow_one_of_le`.
- Section 2, Lemma 2.10 (lines 360–363): `Papers.arxiv_2104_02350.mond_pecaric_jensen_le`,
  `Papers.arxiv_2104_02350.ofReal_mond_pecaric_jensen_le`,
  `Papers.arxiv_2104_02350.not_lemma_2_10_without_unit_norm`.
- Section 2, Theorem 2.11 (``, lines 365–402):
  `Papers.arxiv_2104_02350.cfc_le_rpow_chord_le_sSup_add_smul_of_le`,
  `Papers.arxiv_2104_02350.not_theorem_2_11_without_le`.
- Section 2, Corollary 2.12 (lines 406–418):
  `Papers.arxiv_2104_02350.rpow_le_rpow_chord_le_kantorovich_smul_of_le`,
  `Papers.arxiv_2104_02350.rpow_le_rpow_chord_le_kantorovichDiff_add_of_le`,
  `Papers.arxiv_2104_02350.rpow_le_rpow_chord_le_kantorovich_and_diff_of_le`,
  `Papers.arxiv_2104_02350.exists_noncommuting_furuta_pair` (non-commuting intended-domain
  witness).

## Formalization Notes

- **Statement note on Section 2, Corollary 2.8 (lines 320–338)**: Corollary 2.8 writes
  "Let the hypothesis of Corollary 2.5 be satisfied" while introducing real powers $A^r$ and
  $m^{t r}, M^{t r}$, inheriting the positivity condition $0 < m < M$ and exponent condition
  $1 < 1 / t \le r$ (or $r < 0$ at line 337) from the preceding paragraph (line 285) and
  Corollary 2.6. Notice also that Corollary 2.8 is structurally an instance of Corollary 2.4
  ($\alpha = 1$, additive constant) rather than Corollary 2.5 ($\beta = 0$, multiplicative
  constant).
- **Formalization note on Furuta inequality `(2.11)` (``, line 357)**: Line 357 contains
  a minor typographical slip $A^p \le K(m, M, r) B^r$ for $A^r \le K(m, M, r) B^r$. In addition,
  formula `(2.7)` (``) for $K(m, M, r)$ has a removable $0 / 0$ singularity at $r = 1$
  ($\lim_{r \to 1} K(m, M, r) = 1$), so we state $1 < r$ in
  `Papers.arxiv_2104_02350.rpow_le_kantorovich_smul_rpow_of_le` and provide the $r = 1$ case
  separately in `Papers.arxiv_2104_02350.rpow_one_le_rpow_one_of_le`.
- **Statement discrepancy in Section 2, Lemma 2.10 (lines 360–363)**: When recalling the
  Mond–Pečarić operator Jensen inequality (`\cite[Theorem 1.2]{book}`), the statement writes
  "let $x \in \mathcal{H}$" without the unit-norm hypothesis $\|x\| = 1$ (which the proof of
  Theorem 2.11 supplies at line 380) and omits continuity of $f$ on $J$ needed for the continuous
  functional calculus $f(A)$ on closed intervals. Without $\|x\| = 1$, the inequality fails even
  when $f$ is smooth and $\langle A x, x \rangle \in J$, as shown in
  `Papers.arxiv_2104_02350.not_lemma_2_10_without_unit_norm`.
- **Statement discrepancy in Section 2, Theorem 2.11 (``, lines 365–372)**: The displayed
  statement omits the Loewner order hypothesis $A \le B$ that is used explicitly in the proof at
  lines 391 and 394 ("since $A \le B$ and $f$ is increasing and convex") and present in Corollary
  2.12 (line 407); it also retains an unused unital positive linear map binder $\Phi$ from Theorem
  2.3. Without $A \le B$, the conclusion fails on $2 \times 2$ diagonal operators satisfying all
  printed hypotheses, as proved in `Papers.arxiv_2104_02350.not_theorem_2_11_without_le`.
  `Papers.arxiv_2104_02350.cfc_le_rpow_chord_le_sSup_add_smul_of_le` adds `hAB : A ≤ B` and omits
  the unused $\Phi$ binder; "increasing" at lines 366 and 394 is formalized in the weak sense
  `MonotoneOn f (Set.Icc m M)`, which suffices for the proof while the counterexample uses
  `Real.exp` (strictly increasing).
-/

public section

namespace Papers.arxiv_2104_02350

open PaperLib
open scoped InnerProductSpace ComplexOrder ComplexConjugate

private lemma re_inner_real_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (r : ℝ) (u v : E) : RCLike.re ⟪r • u, v⟫_ℂ = r * RCLike.re ⟪u, v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
  simp

/-! ### Additive Kantorovich difference bounds for unital positive linear maps -/

section KantorovichDiff

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Additive Kantorovich difference refinement for unital positive linear maps and positive real
powers: if $0 < m < M$, $A \in \mathcal{B}(\mathcal{H})$ is self-adjoint with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$, $\Phi : \mathcal{B}(\mathcal{H}) \to
\mathcal{B}(\mathcal{K})$ is positive and unital, $t \in (0, 1)$, and $1 / t \le r$, then the
image under $\Phi$ of the $t$-power chord operator interpolates between $\Phi(A^r)$ and
$C(m, M, r)\mathbf{1}_{\mathcal{K}} + \Phi(A)^r$. -/
theorem apply_rpow_le_rpow_chord_le_kantorovichDiff_add
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} {m M t r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc m M)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 / t ≤ r) :
    Φ (A ^ r) ≤
        Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        Real.kantorovichDiffConstant m M r • (1 : K →L[ℂ] K) + (Φ A) ^ r := by
  have hmain := PaperLib.PositiveLinearMap.apply_powerChord_rpow_le_kantorovichDiffConstant_add
    Φ hΦ hm hmM (Or.inl (((one_lt_div ht.1).mpr ht.2).trans_le hr)) ht (Or.inl hr) hA hspec
  rw [ContinuousLinearMap.powerChord_def, ← Real.rpow_mul hm.le,
    ← Real.rpow_mul (hm.trans hmM).le, mul_comm r t] at hmain
  exact hmain

/-- Quadratic chord ($t = 1 / 2$) additive Kantorovich difference bound for $2 \le r$: if
$0 < m < M$, $A \in \mathcal{B}(\mathcal{H})$ is self-adjoint with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$, and $\Phi : \mathcal{B}(\mathcal{H}) \to
\mathcal{B}(\mathcal{K})$ is positive and unital, then the squared chord operator interpolates
between $\Phi(A^r)$ and $C(m, M, r)\mathbf{1}_{\mathcal{K}} + \Phi(A)^r$. -/
theorem apply_rpow_le_sq_chord_le_kantorovichDiff_add
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} {m M r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hr : 2 ≤ r) :
    Φ (A ^ r) ≤
        Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ∧
      Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ≤
        Real.kantorovichDiffConstant m M r • (1 : K →L[ℂ] K) + (Φ A) ^ r := by
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr' : 1 / (1 / 2 : ℝ) ≤ r := by norm_num; exact hr
  have hmain := apply_rpow_le_rpow_chord_le_kantorovichDiff_add Φ hΦ hm hmM hA hspec ht hr'
  have hdiv : (1 / 2 : ℝ) * r = r / 2 := one_div_mul_eq_div 2 r
  have hinv : (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨hmA, hAM⟩ := (ContinuousLinearMap.spectrum_subset_Icc_iff hA).mp hspec
  have hbase_nonneg :
      0 ≤ (m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H)) :=
    add_nonneg
      (smul_nonneg (div_nonneg (Real.rpow_nonneg hm.le _) (sub_pos.mpr hmM).le)
        (sub_nonneg.mpr hAM))
      (smul_nonneg (div_nonneg (Real.rpow_nonneg (hm.trans hmM).le _) (sub_pos.mpr hmM).le)
        (sub_nonneg.mpr hmA))
  rw [hdiv, hinv, CFC.rpow_natCast _ 2 hbase_nonneg] at hmain
  exact hmain

/-- Negative-exponent ($r < 0$) additive Kantorovich difference refinement for unital positive
linear maps: for $0 < m < M$, self-adjoint $A \in \mathcal{B}(\mathcal{H})$ with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$, unital positive $\Phi$, and $t \in (0, 1)$, the image
of the $t$-power chord operator interpolates between $\Phi(A^r)$ and
$C(m, M, r)\mathbf{1}_{\mathcal{K}} + \Phi(A)^r$. -/
theorem apply_rpow_le_rpow_chord_le_kantorovichDiff_add_of_neg
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} {m M t r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc m M)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : r < 0) :
    Φ (A ^ r) ≤
        Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        Real.kantorovichDiffConstant m M r • (1 : K →L[ℂ] K) + (Φ A) ^ r := by
  have hmain := PaperLib.PositiveLinearMap.apply_powerChord_rpow_le_kantorovichDiffConstant_add
    Φ hΦ hm hmM (Or.inr hr) ht (Or.inr hr.le) hA hspec
  rw [ContinuousLinearMap.powerChord_def, ← Real.rpow_mul hm.le,
    ← Real.rpow_mul (hm.trans hmM).le, mul_comm r t] at hmain
  exact hmain

/-- Quadratic chord ($t = 1 / 2$) additive Kantorovich difference bound for negative exponents
$r < 0$ and unital positive linear maps $\Phi$. -/
theorem apply_rpow_le_sq_chord_le_kantorovichDiff_add_of_neg
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    {A : H →L[ℂ] H} {m M r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A)
    (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hr : r < 0) :
    Φ (A ^ r) ≤
        Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ∧
      Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ≤
        Real.kantorovichDiffConstant m M r • (1 : K →L[ℂ] K) + (Φ A) ^ r := by
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmain := apply_rpow_le_rpow_chord_le_kantorovichDiff_add_of_neg Φ hΦ hm hmM hA hspec ht hr
  have hdiv : (1 / 2 : ℝ) * r = r / 2 := one_div_mul_eq_div 2 r
  have hinv : (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨hmA, hAM⟩ := (ContinuousLinearMap.spectrum_subset_Icc_iff hA).mp hspec
  have hbase_nonneg :
      0 ≤ (m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H)) :=
    add_nonneg
      (smul_nonneg (div_nonneg (Real.rpow_nonneg hm.le _) (sub_pos.mpr hmM).le)
        (sub_nonneg.mpr hAM))
      (smul_nonneg (div_nonneg (Real.rpow_nonneg (hm.trans hmM).le _) (sub_pos.mpr hmM).le)
        (sub_nonneg.mpr hmA))
  rw [hdiv, hinv, CFC.rpow_natCast _ 2 hbase_nonneg] at hmain
  exact hmain

end KantorovichDiff

/-! ### Concrete $2 \times 2$ benchmark operator and strict Kantorovich inequalities -/

section BenchmarkFin2

/-- The concrete self-adjoint $2 \times 2$ operator
$A = \begin{bmatrix} 2 & -1 \\ -1 & 3 \end{bmatrix}$ on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`).
-/
noncomputable def exampleTwoByTwoOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (2 : ℂ) else -1)
    else (if j = 0 then -1 else 3)).toEuclideanLin.toContinuousLinearMap

/-- Explicit matrix unfolding of `exampleTwoByTwoOp`. -/
theorem exampleTwoByTwoOp_def :
    exampleTwoByTwoOp =
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (2 : ℂ) else -1)
        else (if j = 0 then -1 else 3)).toEuclideanLin.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem exampleTwoByTwoOp_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    exampleTwoByTwoOp x 0 = 2 * x 0 - x 1 := by
  simp only [exampleTwoByTwoOp_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  ring

@[simp, grind =]
theorem exampleTwoByTwoOp_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    exampleTwoByTwoOp x 1 = -x 0 + 3 * x 1 := by
  simp only [exampleTwoByTwoOp_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]
  ring

/-- The $2 \times 2$ benchmark operator `exampleTwoByTwoOp` is self-adjoint. -/
theorem isSelfAdjoint_exampleTwoByTwoOp : IsSelfAdjoint exampleTwoByTwoOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪exampleTwoByTwoOp x, y⟫_ℂ = ⟪x, exampleTwoByTwoOp y⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one,
    exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one]
  simp only [RCLike.inner_apply', map_sub, map_add, map_mul, map_neg, RCLike.conj_ofNat]
  ring

/-- The real spectrum of `exampleTwoByTwoOp` is contained in $[27 / 20, 19 / 5] = [1.35, 3.8]$. -/
theorem spectrum_exampleTwoByTwoOp_subset_Icc :
    spectrum ℝ exampleTwoByTwoOp ⊆ Set.Icc (27 / 20 : ℝ) (19 / 5 : ℝ) := by
  rw [ContinuousLinearMap.spectrum_subset_Icc_iff isSelfAdjoint_exampleTwoByTwoOp]
  have h1sa : IsSelfAdjoint (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    .one _
  have hquad (x : EuclideanSpace ℂ (Fin 2)) :
      RCLike.re ⟪exampleTwoByTwoOp x, x⟫_ℂ =
        2 * ((x 0).re ^ 2 + (x 0).im ^ 2) -
          2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
          3 * ((x 1).re ^ 2 + (x 1).im ^ 2) ∧
      RCLike.re ⟪x, x⟫_ℂ =
        (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one]
    simp only [RCLike.inner_apply', RCLike.re_eq_complex_re, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.neg_re, Complex.add_im, Complex.mul_im, Complex.sub_im,
      Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    constructor <;> ring
  refine ⟨(ContinuousLinearMap.le_iff_re_inner_le ((IsSelfAdjoint.all _).smul h1sa)
    isSelfAdjoint_exampleTwoByTwoOp).mpr fun x ↦ ?_,
    (ContinuousLinearMap.le_iff_re_inner_le isSelfAdjoint_exampleTwoByTwoOp
      ((IsSelfAdjoint.all _).smul h1sa)).mpr fun x ↦ ?_⟩
  · rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, (hquad x).1, (hquad x).2]
    nlinarith [sq_nonneg (13 * (x 0).re - 20 * (x 1).re), sq_nonneg (x 1).re,
      sq_nonneg (13 * (x 0).im - 20 * (x 1).im), sq_nonneg (x 1).im]
  · rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, (hquad x).1, (hquad x).2]
    nlinarith [sq_nonneg (9 * (x 0).re + 5 * (x 1).re), sq_nonneg (x 1).re,
      sq_nonneg (9 * (x 0).im + 5 * (x 1).im), sq_nonneg (x 1).im]

/-- Normalized trace $\Phi(T) = \frac{1}{2}\mathrm{tr}(T)\mathbf{1}_{\mathbb{C}}$ on
$\mathcal{B}(\mathbb{C}^2)$ valued in $\mathcal{B}(\mathbb{C})$ (`ℂ →L[ℂ] ℂ`), bundled as a
positive $\mathbb{C}$-linear map. -/
noncomputable def normalizedTraceFin2 :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ] (ℂ →L[ℂ] ℂ) :=
  PositiveLinearMap.mk₀
    { toFun := fun T ↦
        ((2⁻¹ : ℂ) *
          (⟪EuclideanSpace.single 0 (1 : ℂ), T (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
            ⟪EuclideanSpace.single 1 (1 : ℂ), T (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ)) •
          (1 : ℂ →L[ℂ] ℂ)
      map_add' := fun S T ↦ by
        simp only [add_apply, inner_add_right]
        rw [← add_smul]
        congr 1
        ring
      map_smul' := fun c T ↦ by
        simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_smul]
        congr 1
        ring }
    fun T hT ↦ by
      have hpos : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
      let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
      let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
      have hsym₀ : ⟪T e₀, e₀⟫_ℂ = ⟪e₀, T e₀⟫_ℂ := hpos.1 e₀ e₀
      have hsym₁ : ⟪T e₁, e₁⟫_ℂ = ⟪e₁, T e₁⟫_ℂ := hpos.1 e₁ e₁
      have he₀ : ⟪e₀, T e₀⟫_ℂ = ((RCLike.re ⟪T e₀, e₀⟫_ℂ : ℝ) : ℂ) :=
        hsym₀.symm.trans (hpos.1.coe_re_inner_apply_self e₀).symm
      have he₁ : ⟪e₁, T e₁⟫_ℂ = ((RCLike.re ⟪T e₁, e₁⟫_ℂ : ℝ) : ℂ) :=
        hsym₁.symm.trans (hpos.1.coe_re_inner_apply_self e₁).symm
      have hre₀ : 0 ≤ RCLike.re ⟪T e₀, e₀⟫_ℂ := hpos.2 e₀
      have hre₁ : 0 ≤ RCLike.re ⟪T e₁, e₁⟫_ℂ := hpos.2 e₁
      change 0 ≤ ((2⁻¹ : ℂ) * (⟪e₀, T e₀⟫_ℂ + ⟪e₁, T e₁⟫_ℂ)) • (1 : ℂ →L[ℂ] ℂ)
      have hscalar :
          (2⁻¹ : ℂ) * (⟪e₀, T e₀⟫_ℂ + ⟪e₁, T e₁⟫_ℂ) =
            (((RCLike.re ⟪T e₀, e₀⟫_ℂ + RCLike.re ⟪T e₁, e₁⟫_ℂ) / 2 : ℝ) : ℂ) := by
        rw [he₀, he₁]
        push_cast
        ring
      have hcoe (r : ℝ) : (r : ℂ) • (1 : ℂ →L[ℂ] ℂ) = r • (1 : ℂ →L[ℂ] ℂ) :=
        (RCLike.real_smul_eq_coe_smul (K := ℂ) r (1 : ℂ →L[ℂ] ℂ)).symm
      rw [hscalar, hcoe]
      exact smul_nonneg (by positivity) zero_le_one

/-- Explicit unfolding of `normalizedTraceFin2` on an operator $T \in \mathcal{B}(\mathbb{C}^2)$. -/
theorem normalizedTraceFin2_def
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    normalizedTraceFin2 T =
      ((2⁻¹ : ℂ) *
        (⟪EuclideanSpace.single 0 (1 : ℂ), T (EuclideanSpace.single 0 (1 : ℂ))⟫_ℂ +
          ⟪EuclideanSpace.single 1 (1 : ℂ), T (EuclideanSpace.single 1 (1 : ℂ))⟫_ℂ)) •
        (1 : ℂ →L[ℂ] ℂ) := by
  rfl

@[simp, grind =]
theorem normalizedTraceFin2_apply
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    normalizedTraceFin2 T =
      ((2⁻¹ : ℂ) * ((T (EuclideanSpace.single 0 (1 : ℂ))) 0 +
        (T (EuclideanSpace.single 1 (1 : ℂ))) 1)) • (1 : ℂ →L[ℂ] ℂ) := by
  rw [normalizedTraceFin2_def, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

/-- The normalized trace map `normalizedTraceFin2` is unital: $\Phi(\mathbf{1}) = \mathbf{1}$. -/
@[grind =]
theorem normalizedTraceFin2_one : normalizedTraceFin2 1 = 1 := by
  rw [normalizedTraceFin2_apply]
  simp only [one_apply_eq_self, PiLp.single_apply, ↓reduceIte]
  norm_num

private noncomputable def exampleTwoByTwoInv :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (3 / 5 : ℂ) else 1 / 5)
    else (if j = 0 then 1 / 5 else 2 / 5)).toEuclideanLin.toContinuousLinearMap

private lemma exampleTwoByTwoInv_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    exampleTwoByTwoInv x 0 = (3 / 5 : ℂ) * x 0 + (1 / 5 : ℂ) * x 1 := by
  simp only [exampleTwoByTwoInv, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]

private lemma exampleTwoByTwoInv_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    exampleTwoByTwoInv x 1 = (1 / 5 : ℂ) * x 0 + (2 / 5 : ℂ) * x 1 := by
  simp only [exampleTwoByTwoInv, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]

private lemma inverse_exampleTwoByTwoOp_eq :
    Ring.inverse exampleTwoByTwoOp = exampleTwoByTwoInv := by
  have hmul1 : exampleTwoByTwoOp * exampleTwoByTwoInv = 1 := by
    ext x i
    fin_cases i
    · simp only [mul_apply_eq_comp, one_apply_eq_self, Fin.zero_eta,
        Fin.isValue, exampleTwoByTwoOp_apply_zero, exampleTwoByTwoInv_apply_zero,
        exampleTwoByTwoInv_apply_one]
      ring
    · simp only [mul_apply_eq_comp, one_apply_eq_self, Fin.mk_one,
        Fin.isValue, exampleTwoByTwoOp_apply_one, exampleTwoByTwoInv_apply_zero,
        exampleTwoByTwoInv_apply_one]
      ring
  have hmul2 : exampleTwoByTwoInv * exampleTwoByTwoOp = 1 := by
    ext x i
    fin_cases i
    · simp only [mul_apply_eq_comp, one_apply_eq_self, Fin.zero_eta,
        Fin.isValue, exampleTwoByTwoInv_apply_zero, exampleTwoByTwoOp_apply_zero,
        exampleTwoByTwoOp_apply_one]
      ring
    · simp only [mul_apply_eq_comp, one_apply_eq_self, Fin.mk_one,
        Fin.isValue, exampleTwoByTwoInv_apply_one, exampleTwoByTwoOp_apply_zero,
        exampleTwoByTwoOp_apply_one]
      ring
  let u : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ :=
    ⟨exampleTwoByTwoOp, exampleTwoByTwoInv, hmul1, hmul2⟩
  exact Ring.inverse_unit u

/-- Exact normalized trace of the inverse of `exampleTwoByTwoOp`:
$\Phi(A^{-1}) = \frac{1}{2}\mathbf{1}_{\mathbb{C}}$. -/
theorem normalizedTraceFin2_inverse_exampleTwoByTwoOp :
    normalizedTraceFin2 (Ring.inverse exampleTwoByTwoOp) = (1 / 2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
  rw [inverse_exampleTwoByTwoOp_eq, normalizedTraceFin2_apply,
    exampleTwoByTwoInv_apply_zero, exampleTwoByTwoInv_apply_one,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
  congr 1
  norm_num

private lemma real_smul_one_lt_iff {r s : ℝ} (h : r < s) :
    r • (1 : ℂ →L[ℂ] ℂ) < s • (1 : ℂ →L[ℂ] ℂ) := by
  refine lt_of_le_of_ne (smul_le_smul_of_nonneg_right h.le zero_le_one) fun heq ↦ h.ne ?_
  have h1 := congr_arg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) heq
  simp only [smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_eq_mul, mul_one] at h1
  exact Complex.ofReal_injective h1

/-- Strict Loewner inequalities on $\mathcal{B}(\mathbb{C})$ for the $2 \times 2$ benchmark
operator `exampleTwoByTwoOp` with $m = 27 / 20$ ($1.35$) and $M = 19 / 5$ ($3.8$): the quadratic
chord trace strictly improves upon the Kantorovich upper bound and strictly exceeds
$\Phi(A^{-1})$. -/
theorem normalizedTraceFin2_exampleTwoByTwoOp_strict_bounds :
    normalizedTraceFin2 (Ring.inverse exampleTwoByTwoOp) <
        normalizedTraceFin2
          ((((1 / Real.sqrt (27 / 20)) / (19 / 5 - 27 / 20)) •
              ((19 / 5 : ℝ) • 1 - exampleTwoByTwoOp) +
            ((1 / Real.sqrt (19 / 5)) / (19 / 5 - 27 / 20)) •
              (exampleTwoByTwoOp - (27 / 20 : ℝ) • 1)) ^ 2) ∧
      normalizedTraceFin2
          ((((1 / Real.sqrt (27 / 20)) / (19 / 5 - 27 / 20)) •
              ((19 / 5 : ℝ) • 1 - exampleTwoByTwoOp) +
            ((1 / Real.sqrt (19 / 5)) / (19 / 5 - 27 / 20)) •
              (exampleTwoByTwoOp - (27 / 20 : ℝ) • 1)) ^ 2) <
        (((19 / 5 + 27 / 20 : ℝ) ^ 2) / (4 * (19 / 5) * (27 / 20))) •
          Ring.inverse (normalizedTraceFin2 exampleTwoByTwoOp) := by
  set c₁ : ℝ := (1 / Real.sqrt (27 / 20)) / (19 / 5 - 27 / 20)
  set c₂ : ℝ := (1 / Real.sqrt (19 / 5)) / (19 / 5 - 27 / 20)
  set p : ℝ := c₁ * (19 / 5) - c₂ * (27 / 20)
  set q : ℝ := c₂ - c₁
  have htr_A : normalizedTraceFin2 exampleTwoByTwoOp = (5 / 2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [normalizedTraceFin2_apply, exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    congr 1
    norm_num
  have htr_A2 : normalizedTraceFin2 (exampleTwoByTwoOp ^ 2) =
      (15 / 2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [normalizedTraceFin2_apply, sq, mul_apply_eq_comp, mul_apply_eq_comp,
      exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one,
      exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one,
      exampleTwoByTwoOp_apply_zero, exampleTwoByTwoOp_apply_one,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
    congr 1
    norm_num
  have hlin :
      c₁ • ((19 / 5 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
          exampleTwoByTwoOp) +
        c₂ • (exampleTwoByTwoOp - (27 / 20 : ℝ) • 1) =
        p • 1 + q • exampleTwoByTwoOp := by
    ext x i
    simp only [p, q, add_apply, sub_apply, smul_apply, one_apply_eq_self, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast
    ring
  have hsq :
      (p • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          q • exampleTwoByTwoOp) ^ 2 =
        (p ^ 2) • 1 + (2 * p * q) • exampleTwoByTwoOp + (q ^ 2) • (exampleTwoByTwoOp ^ 2) := by
    ext x i
    simp only [sq, mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self, map_add,
      ContinuousLinearMap.map_smul_of_tower, PiLp.add_apply, PiLp.smul_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast
    ring
  have hmid_tr :
      normalizedTraceFin2
          ((c₁ • ((19 / 5 : ℝ) • 1 - exampleTwoByTwoOp) +
            c₂ • (exampleTwoByTwoOp - (27 / 20 : ℝ) • 1)) ^ 2) =
        (p ^ 2 + 5 * p * q + (15 / 2) * q ^ 2) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [hlin, hsq, map_add, map_add, normalizedTraceFin2.map_smul_of_tower,
      normalizedTraceFin2.map_smul_of_tower, normalizedTraceFin2.map_smul_of_tower,
      normalizedTraceFin2_one, htr_A, htr_A2, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    ring
  have hinv_tr :
      Ring.inverse (normalizedTraceFin2 exampleTwoByTwoOp) = (2 / 5 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [htr_A]
    let u : (ℂ →L[ℂ] ℂ)ˣ :=
      ⟨(5 / 2 : ℝ) • 1, (2 / 5 : ℝ) • 1,
        by ext; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)],
        by ext; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]⟩
    exact Ring.inverse_unit u
  have hc₁_sq : c₁ ^ 2 = 8000 / 64827 := by
    dsimp only [c₁]
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc₂_sq : c₂ ^ 2 = 2000 / 45619 := by
    dsimp only [c₂]
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt_prod :
      Real.sqrt (27 / 20) * Real.sqrt (19 / 5) = Real.sqrt 513 / 10 := by
    rw [← Real.sqrt_mul (by norm_num),
      show (27 / 20 : ℝ) * (19 / 5) = 513 / 100 by norm_num,
      Real.sqrt_div (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt513_pos : 0 < Real.sqrt 513 := Real.sqrt_pos.mpr (by norm_num)
  have hc₁c₂ : c₁ * c₂ = (4000 / 2401) / Real.sqrt 513 := by
    dsimp only [c₁, c₂]
    have h27_pos : 0 < Real.sqrt (27 / 20) := Real.sqrt_pos.mpr (by norm_num)
    have h19_pos : 0 < Real.sqrt (19 / 5) := Real.sqrt_pos.mpr (by norm_num)
    have hsub : (19 / 5 : ℝ) - 27 / 20 = 49 / 20 := by norm_num
    rw [hsub, div_mul_div_comm, div_mul_div_comm, one_mul, hsqrt_prod]
    field_simp [hsqrt513_pos.ne', h27_pos.ne', h19_pos.ne']
    ring
  have hmid_val :
      p ^ 2 + 5 * p * q + (15 / 2) * q ^ 2 =
        3985 / 8379 + (40 / 49) / Real.sqrt 513 := by
    have hexpand :
        p ^ 2 + 5 * p * q + (15 / 2) * q ^ 2 =
          (147 / 50) * c₁ ^ 2 + (1029 / 400) * c₂ ^ 2 + (49 / 100) * (c₁ * c₂) := by
      dsimp only [p, q]
      ring
    rw [hexpand, hc₁_sq, hc₂_sq, hc₁c₂]
    field_simp [hsqrt513_pos.ne']
    ring
  have h513_gt : (22 : ℝ) < Real.sqrt 513 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h513_lt : Real.sqrt 513 < 23 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [normalizedTraceFin2_inverse_exampleTwoByTwoOp, hmid_tr, hinv_tr, smul_smul, hmid_val]
  refine ⟨real_smul_one_lt_iff ?_, real_smul_one_lt_iff ?_⟩
  · have hdiv_gt : (40 / 49 : ℝ) / 23 < (40 / 49 : ℝ) / Real.sqrt 513 :=
      div_lt_div_of_pos_left (by norm_num) hsqrt513_pos h513_lt
    linarith
  · have hdiv_lt : (40 / 49 : ℝ) / Real.sqrt 513 < (40 / 49 : ℝ) / 22 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) h513_gt
    linarith

end BenchmarkFin2

/-! ### Diagonal $2 \times 2$ counterexample infrastructure -/

section PrivateDiagFin2

private noncomputable def diagOpFin2 (d₀ d₁ : ℝ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (d₀ : ℂ) else (d₁ : ℂ))
    else 0).toEuclideanLin.toContinuousLinearMap

private lemma diagOpFin2_apply_zero (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagOpFin2 d₀ d₁ x 0 = (d₀ : ℂ) * x 0 := by
  simp [diagOpFin2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma diagOpFin2_apply_one (d₀ d₁ : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagOpFin2 d₀ d₁ x 1 = (d₁ : ℂ) * x 1 := by
  simp [diagOpFin2, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma isSelfAdjoint_diagOpFin2 (d₀ d₁ : ℝ) : IsSelfAdjoint (diagOpFin2 d₀ d₁) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagOpFin2 d₀ d₁ x, y⟫_ℂ = ⟪x, diagOpFin2 d₀ d₁ y⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    diagOpFin2_apply_zero, diagOpFin2_apply_one, diagOpFin2_apply_zero, diagOpFin2_apply_one]
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

private lemma diagOpFin2_ne_smul_one {d₀ d₁ : ℝ} (hne : d₀ ≠ d₁) (c : ℂ) :
    diagOpFin2 d₀ d₁ ≠ c • 1 := by
  intro h
  have h0 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 0 (1 : ℂ)) 0) h
  have h1 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single 1 (1 : ℂ)) 1) h
  simp only [diagOpFin2_apply_zero, diagOpFin2_apply_one, smul_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one] at h0 h1
  apply hne
  exact Complex.ofReal_injective (h0.trans h1.symm)

private lemma spectrum_diagOpFin2_subset_Icc {d₀ d₁ m M : ℝ}
    (h₀ : d₀ ∈ Set.Icc m M) (h₁ : d₁ ∈ Set.Icc m M) :
    spectrum ℝ (diagOpFin2 d₀ d₁) ⊆ Set.Icc m M := by
  rw [ContinuousLinearMap.spectrum_subset_Icc_iff (isSelfAdjoint_diagOpFin2 d₀ d₁)]
  have h1sa : IsSelfAdjoint (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    .one _
  have hquad (x : EuclideanSpace ℂ (Fin 2)) :
      RCLike.re ⟪diagOpFin2 d₀ d₁ x, x⟫_ℂ =
        d₀ * ((x 0).re ^ 2 + (x 0).im ^ 2) + d₁ * ((x 1).re ^ 2 + (x 1).im ^ 2) ∧
      RCLike.re ⟪x, x⟫_ℂ =
        (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      diagOpFin2_apply_zero, diagOpFin2_apply_one]
    simp only [RCLike.inner_apply', RCLike.re_eq_complex_re, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    constructor <;> ring
  refine ⟨(ContinuousLinearMap.le_iff_re_inner_le ((IsSelfAdjoint.all _).smul h1sa)
    (isSelfAdjoint_diagOpFin2 d₀ d₁)).mpr fun x ↦ ?_,
    (ContinuousLinearMap.le_iff_re_inner_le (isSelfAdjoint_diagOpFin2 d₀ d₁)
      ((IsSelfAdjoint.all _).smul h1sa)).mpr fun x ↦ ?_⟩
  · rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, (hquad x).1, (hquad x).2]
    nlinarith [h₀.1, h₁.1, sq_nonneg (x 0).re, sq_nonneg (x 0).im,
      sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  · rw [smul_apply, one_apply_eq_self, re_inner_real_smul_left, (hquad x).1, (hquad x).2]
    nlinarith [h₀.2, h₁.2, sq_nonneg (x 0).re, sq_nonneg (x 0).im,
      sq_nonneg (x 1).re, sq_nonneg (x 1).im]

private lemma diagOpFin2_single_zero (d₀ d₁ : ℝ) (c : ℂ) :
    diagOpFin2 d₀ d₁ (EuclideanSpace.single 0 c) = d₀ • EuclideanSpace.single 0 c := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, diagOpFin2_apply_zero, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    rfl
  · simp only [Fin.mk_one, Fin.isValue, diagOpFin2_apply_one, PiLp.smul_apply,
      PiLp.single_apply, one_ne_zero, ↓reduceIte, mul_zero, smul_zero]

private lemma diagOpFin2_single_one (d₀ d₁ : ℝ) (c : ℂ) :
    diagOpFin2 d₀ d₁ (EuclideanSpace.single 1 c) = d₁ • EuclideanSpace.single 1 c := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, diagOpFin2_apply_zero, PiLp.smul_apply,
      PiLp.single_apply, zero_ne_one, ↓reduceIte, mul_zero, smul_zero]
  · simp only [Fin.mk_one, Fin.isValue, diagOpFin2_apply_one, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    rfl

end PrivateDiagFin2

/-! ### Mond–Pečarić vector Jensen inequality, two-operator Furuta refinements, and sharpness -/

section MondPecaricAndFuruta

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Unit-vector Mond–Pečarić operator Jensen inequality: for self-adjoint
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq J$, continuous convex
$f \colon \mathbb{R} \to \mathbb{R}$ on $J$, and $\|x\| = 1$, one has
$f(\mathrm{Re}\langle A x, x \rangle) \le \mathrm{Re}\langle f(A) x, x \rangle$. -/
theorem mond_pecaric_jensen_le {A : H →L[ℂ] H} {J : Set ℝ} {f : ℝ → ℝ} {x : H}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ J)
    (hf_cont : ContinuousOn f J) (hf_conv : ConvexOn ℝ J f) (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪A x, x⟫_ℂ) ≤ RCLike.re ⟪cfc f A x, x⟫_ℂ :=
  ContinuousLinearMap.apply_re_inner_le_re_inner_cfc hA hspec hf_cont hf_conv hx

/-- Complex-order form of the unit-vector Mond–Pečarić operator Jensen inequality: for self-adjoint
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq J$, continuous convex $f$
on $J$, and $\|x\| = 1$, $(f(\mathrm{Re}\langle A x, x \rangle) : \mathbb{C}) \le
\langle f(A) x, x \rangle$ in `ComplexOrder`. -/
theorem ofReal_mond_pecaric_jensen_le {A : H →L[ℂ] H} {J : Set ℝ} {f : ℝ → ℝ} {x : H}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ J)
    (hf_cont : ContinuousOn f J) (hf_conv : ConvexOn ℝ J f) (hx : ‖x‖ = 1) :
    (f (RCLike.re ⟪A x, x⟫_ℂ) : ℂ) ≤ ⟪cfc f A x, x⟫_ℂ :=
  ContinuousLinearMap.ofReal_apply_re_inner_le_inner_cfc hA hspec hf_cont hf_conv hx

/-- Counterexample showing that the unit-norm hypothesis $\|x\| = 1$ in the Mond–Pečarić operator
Jensen inequality cannot be omitted, even on a bounded closed interval $J = [1, 4]$ with a
non-scalar self-adjoint operator $A = \mathrm{diag}(1, 2)$, smooth convex function $f(s) = s^2$,
and a vector $x = (2, 0)$ whose Rayleigh product $\mathrm{Re}\langle A x, x \rangle = 4$ lies
inside $J$. -/
theorem not_lemma_2_10_without_unit_norm :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint A ∧
      (∀ c : ℂ, A ≠ c • 1) ∧
      spectrum ℝ A ⊆ Set.Icc (1 : ℝ) 4 ∧
      Convex ℝ (Set.Icc (1 : ℝ) 4) ∧
      ContinuousOn (fun s : ℝ ↦ s ^ 2) (Set.Icc (1 : ℝ) 4) ∧
      ConvexOn ℝ (Set.Icc (1 : ℝ) 4) (fun s : ℝ ↦ s ^ 2) ∧
      RCLike.re ⟪A x, x⟫_ℂ ∈ Set.Icc (1 : ℝ) 4 ∧
      ¬ ((RCLike.re ⟪A x, x⟫_ℂ) ^ 2 ≤
          RCLike.re ⟪cfc (fun s : ℝ ↦ s ^ 2) A x, x⟫_ℂ) := by
  let A := diagOpFin2 1 2
  let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (2 : ℂ)
  have hA : IsSelfAdjoint A := isSelfAdjoint_diagOpFin2 1 2
  have hspec : spectrum ℝ A ⊆ Set.Icc (1 : ℝ) 4 :=
    spectrum_diagOpFin2_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hAx : A x = (1 : ℝ) • x := diagOpFin2_single_zero 1 2 (2 : ℂ)
  have hxx : RCLike.re ⟪x, x⟫_ℂ = 4 := by
    rw [EuclideanSpace.inner_single_left]
    simp only [x, PiLp.single_apply, ↓reduceIte, RCLike.conj_ofNat, RCLike.re_eq_complex_re]
    norm_num
  have hreAx : RCLike.re ⟪A x, x⟫_ℂ = 4 := by
    rw [hAx, re_inner_real_smul_left, hxx, one_mul]
  have hcfcAx : cfc (fun s : ℝ ↦ s ^ 2) A x = ((1 : ℝ) ^ 2) • x :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA ((continuous_pow 2).continuousOn) hAx
  have hconv_sq : ConvexOn ℝ (Set.Icc (1 : ℝ) 4) (fun s : ℝ ↦ s ^ 2) :=
    (Real.convexOn_rpow_Icc (by norm_num : (0 : ℝ) < 1)
      (Or.inl (by norm_num : (1 : ℝ) ≤ 2))).congr fun s _ ↦ Real.rpow_two s
  refine ⟨A, x, hA, diagOpFin2_ne_smul_one (by norm_num), hspec, convex_Icc 1 4,
    (continuous_pow 2).continuousOn, hconv_sq,
    by rw [hreAx]; exact ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hreAx, hcfcAx, re_inner_real_smul_left, hxx]
  norm_num

/-- Two-operator power-chord secant refinement: if $A, B \in \mathcal{B}(\mathcal{H})$ are
self-adjoint with $\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq [m, M]$ ($m < M$) and
$A \le B$, $f : \mathbb{R} \to \mathbb{R}$ is continuous, monotone, and strictly positive on
$[m, M]$ with $x \mapsto f(x)^t$ convex on $[m, M]$ for $t \in (0, 1)$, and $0 < \alpha$, then the
$t$-power chord operator at $A$ interpolates between $f(A)$ and
$\beta \mathbf{1}_{\mathcal{H}} + \alpha f(B)$, where
$\beta = \sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))$. -/
theorem cfc_le_rpow_chord_le_sSup_add_smul_of_le
    {A B : H →L[ℂ] H} {m M t α : ℝ} {f : ℝ → ℝ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspecA : spectrum ℝ A ⊆ Set.Icc m M) (hspecB : spectrum ℝ B ⊆ Set.Icc m M)
    (hmM : m < M) (hAB : A ≤ B)
    (hf_cont : ContinuousOn f (Set.Icc m M))
    (hf_mono : MonotoneOn f (Set.Icc m M))
    (hf_pos : ∀ x ∈ Set.Icc m M, 0 < f x)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hft : ConvexOn ℝ (Set.Icc m M) (fun x ↦ f x ^ t))
    (hα : 0 < α) :
    cfc f A ≤
        (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        (sSup ((fun s : ℝ ↦ Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) ''
          Set.Icc m M)) • (1 : H →L[ℂ] H) + α • cfc f B := by
  have hmain := ContinuousLinearMap.powerChord_le_sSup_add_smul_cfc_of_le hmM ht hf_cont hf_pos
    hft hf_mono hα.le hA hB hspecA hspecB hAB
  rw [ContinuousLinearMap.powerChord_def] at hmain
  exact hmain

/-- Counterexample showing that the Loewner order hypothesis $A \le B$ in the two-operator
power-chord secant bound cannot be omitted: on $\mathbb{C}^2$ with $[m, M] = [0, 1]$, non-scalar
self-adjoint diagonal operators $A = \mathrm{diag}(1/2, 1)$ and $B = \mathrm{diag}(0, 1/2)$,
$\Phi = \mathrm{id}$, $f = \exp$, $\alpha = 1$, and $t = 1 / 2$, every remaining hypothesis holds
(including convexity of $\exp(\cdot)^s$ for all $s \in (0, 1)$), yet
$f(A) \not\le \beta \mathbf{1} + \alpha f(B)$. -/
theorem not_theorem_2_11_without_le :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (Φ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₚ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      IsSelfAdjoint A ∧
      IsSelfAdjoint B ∧
      (∀ c : ℂ, A ≠ c • 1) ∧
      (∀ c : ℂ, B ≠ c • 1) ∧
      spectrum ℝ A ⊆ Set.Icc (0 : ℝ) 1 ∧
      spectrum ℝ B ⊆ Set.Icc (0 : ℝ) 1 ∧
      (0 : ℝ) < 1 ∧
      Φ 1 = 1 ∧
      ContinuousOn Real.exp (Set.Icc (0 : ℝ) 1) ∧
      StrictMonoOn Real.exp (Set.Icc (0 : ℝ) 1) ∧
      MonotoneOn Real.exp (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < Real.exp x) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp x ^ s)) ∧
      (0 : ℝ) < (1 : ℝ) ∧
      ¬ (cfc Real.exp A ≤
          (sSup ((fun s : ℝ ↦
              Real.secantSlope Real.exp 0 1 * s +
                Real.secantIntercept Real.exp 0 1 - (1 : ℝ) * Real.exp s) ''
            Set.Icc (0 : ℝ) 1)) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (1 : ℝ) • cfc Real.exp B) := by
  let A := diagOpFin2 (1 / 2) 1
  let B := diagOpFin2 0 (1 / 2)
  let Φ := PositiveLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  have hA : IsSelfAdjoint A := isSelfAdjoint_diagOpFin2 (1 / 2) 1
  have hB : IsSelfAdjoint B := isSelfAdjoint_diagOpFin2 0 (1 / 2)
  have hspecA : spectrum ℝ A ⊆ Set.Icc (0 : ℝ) 1 :=
    spectrum_diagOpFin2_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have hspecB : spectrum ℝ B ⊆ Set.Icc (0 : ℝ) 1 :=
    spectrum_diagOpFin2_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hft : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp x ^ s) := by
    intro s _
    have heq : (fun x : ℝ ↦ Real.exp x ^ s) = fun x ↦ Real.exp (s * x) := by
      ext x
      rw [mul_comm, Real.exp_mul]
    rw [heq]
    exact (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ s)).subset
      (Set.subset_univ _) (convex_Icc 0 1)
  refine ⟨A, B, Φ, hA, hB, diagOpFin2_ne_smul_one (by norm_num),
    diagOpFin2_ne_smul_one (by norm_num), hspecA, hspecB, by norm_num, rfl,
    Real.continuous_exp.continuousOn, Real.exp_strictMono.strictMonoOn _,
    Real.exp_monotone.monotoneOn _, fun x _ ↦ Real.exp_pos x, ⟨by norm_num, by norm_num⟩,
    hft, by norm_num, ?_⟩
  intro hle
  set φ : ℝ → ℝ := fun s ↦
    Real.secantSlope Real.exp 0 1 * s +
      Real.secantIntercept Real.exp 0 1 - (1 : ℝ) * Real.exp s
  set β : ℝ := sSup (φ '' Set.Icc (0 : ℝ) 1)
  have he_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp 1
    linarith
  have hβ_le : β ≤ Real.exp 1 - 2 := by
    refine csSup_le ⟨φ 0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only [φ]
    rw [Real.secantSlope_def, Real.secantIntercept_def, Real.exp_zero]
    have hexp_s : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
    have hmul_le : (Real.exp 1 - 2) * s ≤ Real.exp 1 - 2 :=
      mul_le_of_le_one_right (by linarith) hs.2
    linarith
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have he₁_re : RCLike.re ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  have hAe₁ : cfc Real.exp A e₁ = Real.exp 1 • e₁ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA Real.continuous_exp.continuousOn
      (diagOpFin2_single_one (1 / 2) 1 1)
  have hBe₁ : cfc Real.exp B e₁ = Real.exp (1 / 2) • e₁ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hB Real.continuous_exp.continuousOn
      (diagOpFin2_single_one 0 (1 / 2) 1)
  have hrhs_sa :
      IsSelfAdjoint
        (β • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          (1 : ℝ) • cfc Real.exp B) :=
    ((IsSelfAdjoint.all β).smul (.one _)).add ((IsSelfAdjoint.all _).smul (cfc_predicate _ B))
  have hpair := (ContinuousLinearMap.le_iff_re_inner_le (cfc_predicate Real.exp A) hrhs_sa).mp
    hle e₁
  rw [hAe₁, add_apply, smul_apply, smul_apply, one_apply_eq_self, hBe₁, inner_add_left,
    map_add, re_inner_real_smul_left, re_inner_real_smul_left, re_inner_real_smul_left,
    re_inner_real_smul_left, he₁_re, mul_one, mul_one, mul_one, one_mul] at hpair
  have hexp_half_lt_two : Real.exp (1 / 2) < 2 := by
    have hneg := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- Multiplicative Kantorovich power-chord refinement of Furuta's inequality: if $0 < m < M$,
$A, B \in \mathcal{B}(\mathcal{H})$ are self-adjoint with
$\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq [m, M]$ and $A \le B$, $t \in (0, 1)$,
and $1 / t \le r$, then the $t$-power chord operator at $A$ interpolates between $A^r$ and
$K(m, M, r) B^r$. -/
theorem rpow_le_rpow_chord_le_kantorovich_smul_of_le
    {A B : H →L[ℂ] H} {m M t r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspecA : spectrum ℝ A ⊆ Set.Icc m M) (hspecB : spectrum ℝ B ⊆ Set.Icc m M)
    (hAB : A ≤ B) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 / t ≤ r) :
    A ^ r ≤
        (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        Real.kantorovichConstant m M r • B ^ r := by
  have hmain := ContinuousLinearMap.powerChord_rpow_le_kantorovichConstant_smul_rpow hm hmM
    (((one_lt_div ht.1).mpr ht.2).trans_le hr) ht hr hA hB hspecA hspecB hAB
  rw [ContinuousLinearMap.powerChord_def, ← Real.rpow_mul hm.le,
    ← Real.rpow_mul (hm.trans hmM).le, mul_comm r t] at hmain
  exact hmain

/-- Additive Kantorovich difference power-chord refinement of Furuta's inequality: if $0 < m < M$,
$A, B \in \mathcal{B}(\mathcal{H})$ are self-adjoint with
$\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq [m, M]$ and $A \le B$, $t \in (0, 1)$,
and $1 / t \le r$, then the $t$-power chord operator at $A$ interpolates between $A^r$ and
$C(m, M, r)\mathbf{1}_{\mathcal{H}} + B^r$. -/
theorem rpow_le_rpow_chord_le_kantorovichDiff_add_of_le
    {A B : H →L[ℂ] H} {m M t r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspecA : spectrum ℝ A ⊆ Set.Icc m M) (hspecB : spectrum ℝ B ⊆ Set.Icc m M)
    (hAB : A ≤ B) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 / t ≤ r) :
    A ^ r ≤
        (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        Real.kantorovichDiffConstant m M r • (1 : H →L[ℂ] H) + B ^ r := by
  have hmain := ContinuousLinearMap.powerChord_rpow_le_kantorovichDiffConstant_add_rpow hm hmM
    (((one_lt_div ht.1).mpr ht.2).trans_le hr) ht hr hA hB hspecA hspecB hAB
  rw [ContinuousLinearMap.powerChord_def, ← Real.rpow_mul hm.le,
    ← Real.rpow_mul (hm.trans hmM).le, mul_comm r t] at hmain
  exact hmain

/-- Combined multiplicative ($K(m, M, r)$) and additive ($C(m, M, r)$) power-chord refinements of
Furuta's inequality for self-adjoint operators $A \le B$ with spectra in $[m, M]$ ($0 < m < M$),
$t \in (0, 1)$, and $1 / t \le r$. -/
theorem rpow_le_rpow_chord_le_kantorovich_and_diff_of_le
    {A B : H →L[ℂ] H} {m M t r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspecA : spectrum ℝ A ⊆ Set.Icc m M) (hspecB : spectrum ℝ B ⊆ Set.Icc m M)
    (hAB : A ≤ B) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 / t ≤ r) :
    (A ^ r ≤
        (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        Real.kantorovichConstant m M r • B ^ r) ∧
    (A ^ r ≤
        (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
      (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
        Real.kantorovichDiffConstant m M r • (1 : H →L[ℂ] H) + B ^ r) :=
  ⟨rpow_le_rpow_chord_le_kantorovich_smul_of_le hm hmM hA hB hspecA hspecB hAB ht hr,
    rpow_le_rpow_chord_le_kantorovichDiff_add_of_le hm hmM hA hB hspecA hspecB hAB ht hr⟩

/-- Furuta's operator power inequality for $1 < r$: if $0 < m < M$ and
$A, B \in \mathcal{B}(\mathcal{H})$ are self-adjoint operators with
$\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq [m, M]$ satisfying $A \le B$, then
$A^r \le K(m, M, r) B^r$. -/
theorem rpow_le_kantorovich_smul_rpow_of_le
    {A B : H →L[ℂ] H} {m M r : ℝ}
    (hm : 0 < m) (hmM : m < M) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspecA : spectrum ℝ A ⊆ Set.Icc m M) (hspecB : spectrum ℝ B ⊆ Set.Icc m M)
    (hAB : A ≤ B) (hr : 1 < r) :
    A ^ r ≤ Real.kantorovichConstant m M r • B ^ r :=
  ContinuousLinearMap.rpow_le_kantorovichConstant_smul_rpow hm hmM hr hA hB hspecA hspecB hAB

/-- Unit-exponent companion ($r = 1$) to Furuta's operator power inequality: if $0 < m < M$ and
$A, B \in \mathcal{B}(\mathcal{H})$ are self-adjoint with
$\sigma_{\mathbb{R}}(A), \sigma_{\mathbb{R}}(B) \subseteq [m, M]$ and $A \le B$, then
$A^1 \le B^1$. -/
theorem rpow_one_le_rpow_one_of_le
    {A B : H →L[ℂ] H} {m M : ℝ}
    (hm : 0 < m) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspecA : spectrum ℝ A ⊆ Set.Icc m M) (hspecB : spectrum ℝ B ⊆ Set.Icc m M)
    (hAB : A ≤ B) :
    A ^ (1 : ℝ) ≤ B ^ (1 : ℝ) := by
  have hmain := ContinuousLinearMap.rpow_le_ite_kantorovichConstant_smul_rpow hm
    (by linarith [le_max_left m M] : m < max m M + 1) le_rfl hA hB
    (hspecA.trans (Set.Icc_subset_Icc_right (by linarith [le_max_right m M])))
    (hspecB.trans (Set.Icc_subset_Icc_right (by linarith [le_max_right m M]))) hAB
  simpa only [↓reduceIte, one_smul] using hmain

end MondPecaricAndFuruta

/-- Non-commuting $2 \times 2$ intended-domain witness for the two-operator Furuta inequalities:
there exist non-scalar, non-commuting self-adjoint operators $A \le B$ on $\mathbb{C}^2$ whose
real spectra both lie in $[27 / 20, 24 / 5]$. -/
theorem exists_noncommuting_furuta_pair :
    ∃ A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ (∀ c : ℂ, A ≠ c • 1) ∧ (∀ c : ℂ, B ≠ c • 1) ∧
      A * B ≠ B * A ∧ spectrum ℝ A ⊆ Set.Icc (27 / 20 : ℝ) (24 / 5 : ℝ) ∧
      spectrum ℝ B ⊆ Set.Icc (27 / 20 : ℝ) (24 / 5 : ℝ) ∧ A ≤ B := by
  let A := exampleTwoByTwoOp
  let P₀ := diagOpFin2 1 0
  let B := A + P₀
  have hA : IsSelfAdjoint A := isSelfAdjoint_exampleTwoByTwoOp
  have hP₀ : IsSelfAdjoint P₀ := isSelfAdjoint_diagOpFin2 1 0
  have hB : IsSelfAdjoint B := hA.add hP₀
  have hspecP₀ : spectrum ℝ P₀ ⊆ Set.Icc (0 : ℝ) 1 :=
    spectrum_diagOpFin2_subset_Icc ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
  obtain ⟨hP₀_lo, hP₀_hi⟩ := (ContinuousLinearMap.spectrum_subset_Icc_iff hP₀).mp hspecP₀
  have hP₀_nonneg : 0 ≤ P₀ := by simpa only [zero_smul] using hP₀_lo
  have hAB : A ≤ B := le_add_of_nonneg_right hP₀_nonneg
  have hspecA : spectrum ℝ A ⊆ Set.Icc (27 / 20 : ℝ) (24 / 5 : ℝ) :=
    spectrum_exampleTwoByTwoOp_subset_Icc.trans (Set.Icc_subset_Icc_right (by norm_num))
  obtain ⟨hA_lo, hA_hi⟩ := (ContinuousLinearMap.spectrum_subset_Icc_iff hA).mp
    spectrum_exampleTwoByTwoOp_subset_Icc
  have hspecB : spectrum ℝ B ⊆ Set.Icc (27 / 20 : ℝ) (24 / 5 : ℝ) := by
    rw [ContinuousLinearMap.spectrum_subset_Icc_iff hB]
    refine ⟨hA_lo.trans hAB, ?_⟩
    have hsum := add_le_add hA_hi hP₀_hi
    rw [← add_smul, show (19 / 5 : ℝ) + 1 = 24 / 5 by norm_num] at hsum
    exact hsum
  have hA_nsc : ∀ c : ℂ, A ≠ c • 1 := fun c hc ↦ by
    have h1 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 0 (1 : ℂ)) 1) hc
    simp only [A, exampleTwoByTwoOp_apply_one, smul_apply, one_apply_eq_self, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul, mul_zero,
      add_zero] at h1
    norm_num at h1
  have hB_nsc : ∀ c : ℂ, B ≠ c • 1 := fun c hc ↦ by
    have h1 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 0 (1 : ℂ)) 1) hc
    simp only [B, A, P₀, add_apply, PiLp.add_apply, exampleTwoByTwoOp_apply_one,
      diagOpFin2_apply_one, smul_apply, one_apply_eq_self, PiLp.smul_apply, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul, mul_zero, add_zero] at h1
    norm_num at h1
  have hnc : A * B ≠ B * A := fun hcomm ↦ by
    have h0 := congr_arg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (EuclideanSpace.single 1 (1 : ℂ)) 0) hcomm
    simp only [B, A, P₀, mul_apply_eq_comp, add_apply, PiLp.add_apply, exampleTwoByTwoOp_apply_zero,
      exampleTwoByTwoOp_apply_one, diagOpFin2_apply_zero, diagOpFin2_apply_one,
      PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one] at h0
    norm_num at h0
  exact ⟨A, B, hA, hB, hA_nsc, hB_nsc, hnc, hspecA, hspecB, hAB⟩

end Papers.arxiv_2104_02350
