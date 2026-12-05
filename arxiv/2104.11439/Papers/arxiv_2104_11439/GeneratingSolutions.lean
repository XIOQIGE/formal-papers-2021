module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V.A. Bovdi, V.P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group",
   arXiv:2104.11439, https://arxiv.org/abs/2104.11439, DOI:
   https://doi.org/10.1016/j.laa.2021.04.019. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ZeliskoGroup
public import PaperLib.RingTheory.UnimodularRow.AlmostStableRange
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.ZMod.QuotientRing

/-!
# Generating Solutions of Linear Equations in Cyclic Quotients

Formalization of Section 1 background facts and Section 2 preliminary results through Lemma 8 of
V. A. Bovdi and V. P. Shchedryk, *Generating solutions of a linear equation and structure of
elements of the Zelisko group* (`arXiv:2104.11439v1`).

## Main declarations

- **Section 1 background facts**:
  `Papers.arxiv_2104_11439.zeliskoGroup_smithForm_invariant`,
  `Papers.arxiv_2104_11439.zeliskoGroup_domain_diagonal_chain_iff`,
  `Papers.arxiv_2104_11439.leftTransformSet_eq_zeliskoGroup_rightCoset`,
  `Papers.arxiv_2104_11439.fact1_rightAssoc_iff_zeliskoGroup`,
  `Papers.arxiv_2104_11439.fact2_stableRangeOneHalf_tfae_zeliskoGroup_decomp`,
  `Papers.arxiv_2104_11439.fact2_literal_gl_false_counterexample`,
  `Papers.arxiv_2104_11439.fact3_stableRangeOneHalf_iff_borderedCompletion`.
- **Section 2 quotient arithmetic (`LL:1`–`LL:5`, `Example 1`)**:
  `Papers.arxiv_2104_11439.lemma1_lift_mul`,
  `Papers.arxiv_2104_11439.lemma2_associated_iff_gcd_ideal_eq`,
  `Papers.arxiv_2104_11439.lemma3_factor_gcd_mul_unit`,
  `Papers.arxiv_2104_11439.example1_zmod6_factorization`,
  `Papers.arxiv_2104_11439.example1_zmod36_factorization`,
  `Papers.arxiv_2104_11439.lemma4_associated_of_dvd_of_dvd`,
  `Papers.arxiv_2104_11439.lemma5_annihilator_eq_span`.
- **Theorem A and Example 2**:
  `Papers.arxiv_2104_11439.theoremA_exists_generatingSolution`,
  `Papers.arxiv_2104_11439.theoremA_associated_generatingSolutions`,
  `Papers.arxiv_2104_11439.example2_zmod36_generatingSolutions`,
  `Papers.arxiv_2104_11439.example2_zmod72_gcd_two_solutions_not_solution`.
- **Minimal generating solutions, Corollaries 1–2, Lemmas 6–8, and Example 3**:
  `Papers.arxiv_2104_11439.minGeneratingSolution`,
  `Papers.arxiv_2104_11439.corollary1_eq_minGeneratingSolution_mul`,
  `Papers.arxiv_2104_11439.solSet`,
  `Papers.arxiv_2104_11439.lemma6_prod_mem_solSet`,
  `Papers.arxiv_2104_11439.lemma7_mul_minGeneratingSolution_associated`,
  `Papers.arxiv_2104_11439.exists_cocycle_generatingSolutions`,
  `Papers.arxiv_2104_11439.corollary2_exists_coherent_generatingSolutions`,
  `Papers.arxiv_2104_11439.example3_zmod72_product_not_generating`,
  `Papers.arxiv_2104_11439.lemma8_minGeneratingSolution_annihilator_dual`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\eqref{Eq:1}`, `[Shch_Mon, Theorem 2.6 & Property 2.2, p. 63]`, ``,
    ``, ``, ``):
    `zeliskoGroup_smithForm_invariant`, `zeliskoGroup_domain_diagonal_chain_iff`,
    `leftTransformSet_eq_zeliskoGroup_rightCoset`, `fact1_rightAssoc_iff_zeliskoGroup`,
    `fact2_stableRangeOneHalf_tfae_zeliskoGroup_decomp`,
    `fact2_literal_gl_false_counterexample`,
    `fact3_stableRangeOneHalf_iff_borderedCompletion`,
    `theoremA_exists_generatingSolution`, `theoremA_associated_generatingSolutions`.
  - Section 2 (``–``, ``, ``, `\eqref{Eq:5}`,
    `\eqref{Eq:6}`, `Example 1`, `Example 2`, `Example 3`):
    `lemma1_lift_mul`, `lemma2_associated_iff_gcd_ideal_eq`, `lemma3_factor_gcd_mul_unit`,
    `example1_zmod6_factorization`, `example1_zmod36_factorization`,
    `lemma4_associated_of_dvd_of_dvd`, `lemma5_annihilator_eq_span`,
    `example2_zmod36_generatingSolutions`, `example2_zmod72_gcd_two_solutions_not_solution`,
    `minGeneratingSolution`, `corollary1_eq_minGeneratingSolution_mul`, `solSet`,
    `lemma6_prod_mem_solSet`, `lemma7_mul_minGeneratingSolution_associated`,
    `exists_cocycle_generatingSolutions`, `corollary2_exists_coherent_generatingSolutions`,
    `example3_zmod72_product_not_generating`, `lemma8_minGeneratingSolution_annihilator_dual`.

## Formalization Notes

- In `` (`main.tex`, lines 144–146), the matrices
  $\Phi$ are typeset as $\Phi \in \mathrm{GL}_2(R)$ (item (ii)) and $\Phi \in \mathrm{GL}_n(R)$
  (item (iii)) rather than nonsingular Smith-ordered diagonal matrices
  $\Phi = \mathrm{diag}(\varphi_1, \dots, \varphi_n) \in M_n(R)$.
  `fact2_literal_gl_false_counterexample` disproves both items simultaneously for all $n \ge 2$ on
  `Ring.intAddXRatPoly`. See `fact2_stableRangeOneHalf_tfae_zeliskoGroup_decomp` and
  `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2104_11439

open Matrix Ring TauCeti

/-! ### Section 1 background facts -/

section BackgroundFacts

/-- Multiplying a Smith normal form $\Phi$ on the right by an invertible diagonal unit matrix
$\Upsilon = \mathrm{diag}(\varepsilon_1, \dots, \varepsilon_n)$ preserves the Zelisko group:
$\mathbf{G}_{\Phi \Upsilon} = \mathbf{G}_\Phi$. -/
theorem zeliskoGroup_smithForm_invariant {R : Type u} [Ring R] {n : Type*} [Fintype n]
    [DecidableEq n] (Φ : Matrix n n R) (u : n → Rˣ) :
    zeliskoGroup (Φ * (diagGL u : Matrix n n R)) = zeliskoGroup Φ :=
  Matrix.zeliskoGroup_mul_diagGL Φ u

/-- Over a commutative integral domain $R$, if $\Phi = \mathrm{diag}(\varphi_0, \dots,
\varphi_{m-1})$ is a regular Smith-ordered diagonal matrix ($\varphi_i \ne 0$ and
$\varphi_i \mid \varphi_j$ for $i \le j$), then an invertible matrix $H \in \mathrm{GL}_m(R)$
belongs to the Zelisko group $\mathbf{G}_\Phi$ if and only if
$\varphi_i \mid H_{i j} \varphi_j$ strictly below the diagonal ($j < i$). -/
theorem zeliskoGroup_domain_diagonal_chain_iff {R : Type u} [CommRing R] [IsDomain R] {m : ℕ}
    {φ : Fin m → R} (hφ : ∀ i, φ i ≠ 0) (hdvd : ∀ ⦃i j : Fin m⦄, i ≤ j → φ i ∣ φ j)
    {H : GL (Fin m) R} :
    H ∈ zeliskoGroup (Matrix.diagonal φ) ↔
      ∀ ⦃i j : Fin m⦄, j < i → φ i ∣ (H : Matrix (Fin m) (Fin m) R) i j * φ j :=
  Matrix.mem_zeliskoGroup_diagonal_chain_iff hφ hdvd

/-- For any matrices $A, \Phi \in M_n(R)$ over an associative unital ring $R$ with a fixed
reduction $P_A A Q_A = \Phi$ ($P_A, Q_A \in \mathrm{GL}_n(R)$), the set of all left transforming
matrices taking $A$ to $\Phi$ coincides with the right coset $\mathbf{G}_\Phi P_A$ of the Zelisko
group $\mathbf{G}_\Phi$ in $\mathrm{GL}_n(R)$. -/
theorem leftTransformSet_eq_zeliskoGroup_rightCoset {R : Type u} [Ring R]
    {n : Type*} [Fintype n] [DecidableEq n] {A Φ : Matrix n n R} {P_A Q_A : GL n R}
    (hA : (P_A : Matrix n n R) * A * (Q_A : Matrix n n R) = Φ) :
    leftTransformSet A Φ =
      (fun H : GL n R ↦ H * P_A) '' (zeliskoGroup Φ : Set (GL n R)) :=
  Matrix.leftTransformSet_eq_rightCoset_image hA

/-- **Fact 1** (``): Let $R$ be an associative unital ring and let $P_A, P_B \in
\mathrm{GL}_n(R)$ be left transforming matrices reducing $A, B \in M_n(R)$ to a common Smith
form $\Phi = P_A A Q_A = P_B B Q_B$. Then the following are equivalent:
1. $A$ and $B$ are right associates ($A = B U$ for some $U \in \mathrm{GL}_n(R)$);
2. $P_B = H P_A$ for some $H \in \mathbf{G}_\Phi$;
3. $\mathbf{G}_\Phi P_A = \mathbf{G}_\Phi P_B$. -/
theorem fact1_rightAssoc_iff_zeliskoGroup {R : Type u} [Ring R]
    {n : Type*} [Fintype n] [DecidableEq n] {A B Φ : Matrix n n R}
    {P_A Q_A P_B Q_B : GL n R}
    (hA : (P_A : Matrix n n R) * A * (Q_A : Matrix n n R) = Φ)
    (hB : (P_B : Matrix n n R) * B * (Q_B : Matrix n n R) = Φ) :
    List.TFAE
      [∃ U : GL n R, A = B * (U : Matrix n n R),
       ∃ H ∈ zeliskoGroup Φ, P_B = H * P_A,
       (fun H : GL n R ↦ H * P_A) '' (zeliskoGroup Φ : Set (GL n R)) =
         (fun H : GL n R ↦ H * P_B) '' (zeliskoGroup Φ : Set (GL n R))] :=
  Matrix.exists_gl_mul_eq_iff_exists_mem_zeliskoGroup hA hB

/-- **Fact 2** (``, repaired for nonsingular Smith-ordered diagonal $\Phi$): Over a
commutative Bézout domain $R$, the following are equivalent:
1. $R$ has stable range $1.5$ (`Ring.HasStableRangeOneHalf R`);
2. $\mathrm{GL}_2(R) =
   \mathbf{G}_\Phi\,\mathrm{U}_2^{\mathrm{lw}}(R)\,\mathrm{U}_2^{\mathrm{up}}(R)$
   for all regular Smith-ordered diagonal $\Phi = \mathrm{diag}(\varphi_0, \varphi_1)$
   ($\varphi_0, \varphi_1 \ne 0$, $\varphi_0 \mid \varphi_1$);
3. $\mathrm{GL}_n(R) =
   \mathbf{G}_\Phi\,\mathrm{U}_n^{\mathrm{lw}}(R)\,\mathrm{U}_n^{\mathrm{up}}(R)$
   for all $n \ge 2$ and all regular Smith-ordered diagonal $\Phi = \mathrm{diag}(\varphi_0, \dots,
   \varphi_{n-1})$ ($\varphi_i \ne 0$, $\varphi_i \mid \varphi_j$ for $i \le j$). -/
theorem fact2_stableRangeOneHalf_tfae_zeliskoGroup_decomp (R : Type u) [CommRing R]
    [IsDomain R] [IsBezout R] :
    List.TFAE
      [Ring.HasStableRangeOneHalf R,
       ∀ φ : Fin 2 → R, (∀ i, φ i ≠ 0) → φ 0 ∣ φ 1 →
         ∀ A : GL (Fin 2) R,
           ∃ H ∈ zeliskoGroup (Matrix.diagonal φ),
             ∃ L ∈ lowerUnitriangularGroup (Fin 2) R,
               ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin 2) R,
                 A = H * L * U,
       ∀ (n : ℕ), 2 ≤ n → ∀ φ : Fin n → R, (∀ i, φ i ≠ 0) →
         (∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j) →
           ∀ A : GL (Fin n) R,
             ∃ H ∈ zeliskoGroup (Matrix.diagonal φ),
               ∃ L ∈ lowerUnitriangularGroup (Fin n) R,
                 ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin n) R,
                   A = H * L * U] :=
  Matrix.hasStableRangeOneHalf_tfae_zeliskoGroup_decomp R

/-- Counterexample to the literal typeset phrasing of `` with
$\Phi \in \mathrm{GL}_n(R)$ (simultaneously disproving both item (ii) at $n = 2$ and item (iii)
for all $n \ge 2$): on the commutative Bézout domain `Ring.intAddXRatPoly`
($\mathbb{Z} + X\mathbb{Q}[X]$), the decomposition $\mathrm{GL}_n(R) =
\mathbf{G}_\Phi\,\mathrm{U}_n^{\mathrm{lw}}(R)\,\mathrm{U}_n^{\mathrm{up}}(R)$ holds trivially
for every $n \ge 2$ and every $\Phi \in \mathrm{GL}_n(R)$ because
$\mathbf{G}_\Phi = \mathrm{GL}_n(R)$, yet $\mathbb{Z} + X\mathbb{Q}[X]$ does not have stable
range $1.5$. -/
theorem fact2_literal_gl_false_counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsBezout R),
      (∀ (n : ℕ), 2 ≤ n → ∀ (Φ : GL (Fin n) R) (A : GL (Fin n) R),
        ∃ H ∈ zeliskoGroup (Φ : Matrix (Fin n) (Fin n) R),
          ∃ L ∈ lowerUnitriangularGroup (Fin n) R,
            ∃ U ∈ TauCeti.upperUnitriangularGroup (Fin n) R,
              A = H * L * U) ∧
      ¬ Ring.HasStableRangeOneHalf R := by
  refine ⟨Ring.intAddXRatPoly, inferInstance, inferInstance, inferInstance, ?_,
    Ring.not_hasStableRangeOneHalf_intAddXRatPoly⟩
  intro n _ Φ A
  refine ⟨A, ?_, 1, one_mem _, 1, one_mem _, by simp⟩
  rw [Matrix.zeliskoGroup_coe_gl_eq_top Φ]
  exact Subgroup.mem_top A

/-- **Fact 3** (``): Over a commutative ring $R$, $R$ has stable range $1.5$
if and only if for every $n \ge 3$ and every unimodular row $(a_0, \dots, a_{n-1}) \in R^n$ with
$a_0 \ne 0$, there exists $(u_0, \dots, u_{n-1}) \in R^n$ whose bordered matrix
`Matrix.borderedUnitriangularMatrix hn u a` is invertible. -/
theorem fact3_stableRangeOneHalf_iff_borderedCompletion (R : Type u) [CommRing R] :
    Ring.HasStableRangeOneHalf R ↔
      ∀ (n : ℕ) (hn : 3 ≤ n) (a : Fin n → R), a ⟨0, by omega⟩ ≠ 0 →
        Ideal.span (Set.range a) = ⊤ →
          ∃ u : Fin n → R, IsUnit (borderedUnitriangularMatrix hn u a).det :=
  Matrix.hasStableRangeOneHalf_iff_exists_gl_borderedUnitriangularMatrix

end BackgroundFacts

/-! ### Section 2 quotient arithmetic lemmas (`LL:1`–`LL:5`, `Example 1`) -/

section QuotientArithmetic

/-- **Lemma 1** (``): If $\overline{\alpha} = \overline{\beta} \cdot \overline{\sigma}$
in $R_m = R / m R$, there exist preimages $a, b, c \in R$ with $a = b \cdot c$,
$\overline{a} = \overline{\alpha}$, $\overline{b} = \overline{\beta}$, and
$\overline{c} = \overline{\sigma}$. -/
theorem lemma1_lift_mul {R : Type u} [CommRing R] (m α β σ : R)
    (h : Ideal.Quotient.mk (Ideal.span {m}) α =
      Ideal.Quotient.mk (Ideal.span {m}) β * Ideal.Quotient.mk (Ideal.span {m}) σ) :
    ∃ a b c : R, a = b * c ∧
      Ideal.Quotient.mk (Ideal.span {m}) a = Ideal.Quotient.mk (Ideal.span {m}) α ∧
      Ideal.Quotient.mk (Ideal.span {m}) b = Ideal.Quotient.mk (Ideal.span {m}) β ∧
      Ideal.Quotient.mk (Ideal.span {m}) c = Ideal.Quotient.mk (Ideal.span {m}) σ :=
  Ring.exists_mul_eq_and_mk_eq_ideal_span m α β σ h

/-- **Lemma 2** (``): Let $R$ be a commutative Bézout domain of stable range $1.5$ and
$m \in R \setminus \{0\}$. Elements $\overline{a}, \overline{b} \in R_m = R / m R$ are
associates in $R_m$ if and only if $(a, m) = (b, m)$ in $R$. -/
theorem lemma2_associated_iff_gcd_ideal_eq {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0) (a b : R) :
    Associated (Ideal.Quotient.mk (Ideal.span {m}) a) (Ideal.Quotient.mk (Ideal.span {m}) b) ↔
      Ideal.span {a, m} = Ideal.span {b, m} :=
  Ring.associated_quotient_iff_ideal_span_eq hm a b

/-- **Lemma 3** (``): Every element $\overline{a} \in R_m = R / m R$ ($m \ne 0$) over a
Bézout domain $R$ of stable range $1.5$ can be written as $\overline{a} = \overline{\mu}_a \cdot
\overline{e}_a$ where $(\mu_a) = (a, m)$ and $\overline{e}_a \in U(R_m)$. -/
theorem lemma3_factor_gcd_mul_unit {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0) (a : R) :
    ∃ μ_a e_a : R, Ideal.span {a, m} = Ideal.span {μ_a} ∧
      IsUnit (Ideal.Quotient.mk (Ideal.span {m}) e_a) ∧
      Ideal.Quotient.mk (Ideal.span {m}) a =
        Ideal.Quotient.mk (Ideal.span {m}) μ_a * Ideal.Quotient.mk (Ideal.span {m}) e_a :=
  Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm a

/-- **Example 1** (part 1): In $\mathbb{Z}_6$, $\overline{4} = \overline{2} \cdot \overline{2} =
\overline{2} \cdot \overline{5}$ with $\gcd(4, 6) = 2$, $\overline{5} \in U(\mathbb{Z}_6)$, and
$\overline{2} \notin U(\mathbb{Z}_6)$. -/
theorem example1_zmod6_factorization :
    Nat.gcd 4 6 = 2 ∧
      (4 : ZMod 6) = 2 * 2 ∧
      (4 : ZMod 6) = 2 * 5 ∧
      IsUnit (5 : ZMod 6) ∧
      ¬ IsUnit (2 : ZMod 6) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 5 6).mpr rfl
  · intro h
    have hc : Nat.Coprime 2 6 := (ZMod.isUnit_iff_coprime 2 6).mp h
    contradiction

/-- **Example 1** (part 2): In $\mathbb{Z}_{36}$, $\overline{8} = \overline{4} \cdot \overline{11} =
\overline{4} \cdot \overline{29}$ with $\gcd(8, 36) = 4$ and
$\overline{11}, \overline{29} \in U(\mathbb{Z}_{36})$. -/
theorem example1_zmod36_factorization :
    Nat.gcd 8 36 = 4 ∧
      (8 : ZMod 36) = 4 * 11 ∧
      (8 : ZMod 36) = 4 * 29 ∧
      IsUnit (11 : ZMod 36) ∧
      IsUnit (29 : ZMod 36) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact (ZMod.isUnit_iff_coprime 11 36).mpr rfl
  · exact (ZMod.isUnit_iff_coprime 29 36).mpr rfl

/-- **Lemma 4** (``): If $\overline{a}, \overline{b} \in R_m$ ($m \ne 0$) over a Bézout
domain $R$ of stable range $1.5$ divide each other, then $\overline{a}$ and $\overline{b}$ are
associates in $R_m$. -/
theorem lemma4_associated_of_dvd_of_dvd {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0) {a b : R ⧸ Ideal.span {m}}
    (hab : a ∣ b) (hba : b ∣ a) : Associated a b :=
  Ring.associated_of_dvd_of_dvd_quotient_span hm hab hba

/-- **Lemma 5** (``): For $b \in R$ and $m \in R \setminus \{0\}$ over a Bézout
domain $R$, the annihilator $\mathrm{Ann}(\overline{b}) \subseteq R_m$ is the principal ideal
$(\overline{\alpha}_b)$ where $(g) = (b, m)$ and $m = g \alpha_b$. -/
theorem lemma5_annihilator_eq_span {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    {m : R} (hm : m ≠ 0) (b : R) :
    ∃ g α_b : R, Ideal.span {b, m} = Ideal.span {g} ∧ m = g * α_b ∧
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {Ideal.Quotient.mk (Ideal.span {m}) b} =
        Ideal.span {Ideal.Quotient.mk (Ideal.span {m}) α_b} :=
  Ring.exists_annihilator_quotient_span_eq hm b

end QuotientArithmetic

/-! ### Theorem A and Example 2 -/

section TheoremA

/-- **Theorem A(i)** (``): Let $R$ be a commutative Bézout domain with $1 \ne 0$
of stable range $1.5$, let $m \in R \setminus \{0\}$, and let $R_m = R / m R$. Every solvable
linear equation $b = a x$ in $R_m$ admits at least one generating solution. (The paper states the
non-degeneracy hypothesis $m \notin U(R)$; the theorem holds in this strictly more general form
without it.) -/
theorem theoremA_exists_generatingSolution {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm0 : m ≠ 0)
    (a b : R ⧸ Ideal.span {m}) (hsol : ∃ x : R ⧸ Ideal.span {m}, a * x = b) :
    ∃ s : R ⧸ Ideal.span {m}, IsGeneratingSolution a b s :=
  Ring.exists_isGeneratingSolution_quotient_span hm0 a b hsol

/-- **Theorem A(ii)** (``): Any two generating solutions of a solvable linear
equation $b = a x$ in $R_m = R / m R$ ($m \in R \setminus \{0\}$) over a commutative Bézout domain
$R$ with $1 \ne 0$ of stable range $1.5$ are pairwise associates. (The paper states the
non-degeneracy hypothesis $m \notin U(R)$; the theorem holds in this strictly more general form
without it.) -/
theorem theoremA_associated_generatingSolutions {R : Type u} [CommRing R]
    [IsDomain R] [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm0 : m ≠ 0)
    {a b s₁ s₂ : R ⧸ Ideal.span {m}}
    (h₁ : IsGeneratingSolution a b s₁) (h₂ : IsGeneratingSolution a b s₂) :
    Associated s₁ s₂ :=
  Ring.associated_of_isGeneratingSolution_quotient_span hm0 h₁ h₂

/-- **Example 2** (part 1): In $R_m = \mathbb{Z}_{36}$,
$\mathrm{Ann}(\overline{4}) = \{\overline{0}, \overline{9}, \overline{18}, \overline{27}\}$,
the full solution set of $\overline{4}\overline{x} = \overline{24}$ is
$\overline{6} + \mathrm{Ann}(\overline{4}) =
\{\overline{6}, \overline{15}, \overline{24}, \overline{33}\}$,
$\overline{15}$ and $\overline{33}$ are generating solutions, and they are pairwise associates
since $\overline{33} = \overline{15} \cdot \overline{31} = \overline{15} \cdot \overline{7}$ with
$\overline{7}, \overline{31} \in U(\mathbb{Z}_{36})$. -/
theorem example2_zmod36_generatingSolutions :
    (∀ x : ZMod 36, (4 : ZMod 36) * x = 0 ↔ x ∈ ({0, 9, 18, 27} : Finset (ZMod 36))) ∧
      (∀ x : ZMod 36, (4 : ZMod 36) * x = 24 ↔ x ∈ ({6, 15, 24, 33} : Finset (ZMod 36))) ∧
      IsGeneratingSolution (4 : ZMod 36) 24 15 ∧
      IsGeneratingSolution (4 : ZMod 36) 24 33 ∧
      Associated (15 : ZMod 36) 33 ∧
      (33 : ZMod 36) = 15 * 31 ∧
      (33 : ZMod 36) = 15 * 7 ∧
      IsUnit (7 : ZMod 36) ∧
      IsUnit (31 : ZMod 36) := by
  have hann : ∀ x : ZMod 36, (4 : ZMod 36) * x = 0 ↔
      x ∈ ({0, 9, 18, 27} : Finset (ZMod 36)) := by decide
  have hsol : ∀ x : ZMod 36, (4 : ZMod 36) * x = 24 ↔
      x ∈ ({6, 15, 24, 33} : Finset (ZMod 36)) := by decide
  have hu7 : IsUnit (7 : ZMod 36) := (ZMod.isUnit_iff_coprime 7 36).mpr rfl
  have hu31 : IsUnit (31 : ZMod 36) := (ZMod.isUnit_iff_coprime 31 36).mpr rfl
  simp only [isGeneratingSolution_iff]
  refine ⟨hann, hsol, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩,
    ⟨hu31.unit, by simp [IsUnit.unit_spec]; rfl⟩, rfl, rfl, hu7, hu31⟩
  · intro x hx
    have hmem : x ∈ ({6, 15, 24, 33} : Finset (ZMod 36)) := (hsol x).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨10, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨7, rfl⟩
  · intro x hx
    have hmem : x ∈ ({6, 15, 24, 33} : Finset (ZMod 36)) := (hsol x).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨10, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨1, rfl⟩

/-- **Example 2** (part 2): In $R_m = \mathbb{Z}_{72}$, the full solution set of
$\overline{4}\overline{x} = \overline{8}$ is
$\{\overline{2}, \overline{20}, \overline{38}, \overline{56}\}$, $\overline{2}$ is a generating
solution satisfying $(\overline{2}, \overline{20}, \overline{38}, \overline{56}) = (\overline{2})$,
whereas $(\overline{20}, \overline{56}) = (\overline{4})$ and $\overline{4}$ is not a solution of
$\overline{4}\overline{x} = \overline{8}$. -/
theorem example2_zmod72_gcd_two_solutions_not_solution :
    (∀ x : ZMod 72, (4 : ZMod 72) * x = 8 ↔ x ∈ ({2, 20, 38, 56} : Finset (ZMod 72))) ∧
      IsGeneratingSolution (4 : ZMod 72) 8 2 ∧
      Ideal.span {(2 : ZMod 72), 20, 38, 56} = Ideal.span {(2 : ZMod 72)} ∧
      Ideal.span {(20 : ZMod 72), 56} = Ideal.span {(4 : ZMod 72)} ∧
      (4 : ZMod 72) * 4 ≠ 8 := by
  have hsol : ∀ x : ZMod 72, (4 : ZMod 72) * x = 8 ↔
      x ∈ ({2, 20, 38, 56} : Finset (ZMod 72)) := by decide
  simp only [isGeneratingSolution_iff]
  refine ⟨hsol, ⟨rfl, ?_⟩, ?_, ?_, by decide⟩
  · intro x hx
    have hmem : x ∈ ({2, 20, 38, 56} : Finset (ZMod 72)) := (hsol x).mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨19, rfl⟩
    · exact ⟨28, rfl⟩
  · refine le_antisymm ?_ (Ideal.span_mono (by simp))
    rw [Ideal.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨19, rfl⟩
    · exact ⟨28, rfl⟩
  · refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases hy with rfl | rfl
      · exact ⟨5, rfl⟩
      · exact ⟨14, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have h4 : (4 : ZMod 72) = 3 * 20 + (-1) * 56 := by decide
      rw [h4]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ 3 (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ (-1) (Ideal.subset_span (by simp)))

end TheoremA

/-! ### Minimal generating solutions, Corollaries 1–2, Lemmas 6–8, and Example 3 -/

section MinimalAndChains

/-- Given a well-ordering `[LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]`
on $R_m = R / m R$ ($m \ne 0$) over a Bézout domain $R$ of stable range $1.5$, the **minimal
generating solution** $\widetilde{\frac{b}{a}}$ of a solvable linear equation $b = a x$ is the
$\le$-least element of `{s | IsGeneratingSolution a b s}`. -/
noncomputable def minGeneratingSolution {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    (b a : R ⧸ Ideal.span {m}) (hsol : ∃ x : R ⧸ Ideal.span {m}, a * x = b) :
    R ⧸ Ideal.span {m} :=
  WellFounded.min wellFounded_lt {s : R ⧸ Ideal.span {m} | IsGeneratingSolution a b s}
    (Ring.exists_isGeneratingSolution_quotient_span hm a b hsol)

/-- `minGeneratingSolution` is a generating solution of $a x = b$. -/
theorem minGeneratingSolution_isGeneratingSolution {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    (b a : R ⧸ Ideal.span {m}) (hsol : ∃ x : R ⧸ Ideal.span {m}, a * x = b) :
    IsGeneratingSolution a b (minGeneratingSolution hm b a hsol) :=
  WellFounded.min_mem wellFounded_lt {s : R ⧸ Ideal.span {m} | IsGeneratingSolution a b s}
    (Ring.exists_isGeneratingSolution_quotient_span hm a b hsol)

/-- `minGeneratingSolution` is $\le$-minimal among all generating solutions of $a x = b$. -/
theorem minGeneratingSolution_le_of_isGeneratingSolution {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {b a s : R ⧸ Ideal.span {m}} (hsol : ∃ x : R ⧸ Ideal.span {m}, a * x = b)
    (hs : IsGeneratingSolution a b s) :
    minGeneratingSolution hm b a hsol ≤ s :=
  WellFoundedLT.min_le hs

/-- Any generating solution of $a x = b$ in $R_m$ ($m \ne 0$) is associated to
`minGeneratingSolution`. -/
theorem associated_of_isGeneratingSolution_minGeneratingSolution {R : Type u} [CommRing R]
    [IsDomain R] [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {b a s : R ⧸ Ideal.span {m}} (hsol : ∃ x : R ⧸ Ideal.span {m}, a * x = b)
    (hs : IsGeneratingSolution a b s) :
    Associated s (minGeneratingSolution hm b a hsol) :=
  Ring.associated_of_isGeneratingSolution_quotient_span hm hs
    (minGeneratingSolution_isGeneratingSolution hm b a hsol)

/-- **Corollary 1** (``): If $\overline{\varphi}_1, \overline{\varphi}_2 \in R_m$
satisfy $\overline{\varphi}_1 \mid \overline{\varphi}_2$, then
$\overline{\varphi}_2 = \widetilde{\frac{\overline{\varphi}_2}{\overline{\varphi}_1}} \cdot
\overline{\varphi}_1$. (The paper states the non-degeneracy hypothesis $\overline{\varphi}_2 \ne 0$;
the corollary holds in this strictly more general form without it.) -/
theorem corollary1_eq_minGeneratingSolution_mul {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {φ₁ φ₂ : R ⧸ Ideal.span {m}} (hdvd : φ₁ ∣ φ₂) :
    φ₂ = minGeneratingSolution hm φ₂ φ₁ (let ⟨c, hc⟩ := hdvd; ⟨c, hc.symm⟩) * φ₁ := by
  rw [mul_comm]
  exact (minGeneratingSolution_isGeneratingSolution hm φ₂ φ₁
    (let ⟨c, hc⟩ := hdvd; ⟨c, hc.symm⟩)).eq.symm

/-- The solution set $\overline{M}_{ij} = \{ x \in R_m \mid \varphi_i = \varphi_j \cdot x \}$
(`eq. (5)`). -/
def solSet {S : Type u} [Mul S] (φ : ℕ → S) (i j : ℕ) : Set S :=
  {x : S | φ i = φ j * x}

/-- Membership characterization for `solSet`. -/
@[simp, grind =]
theorem mem_solSet_iff {S : Type u} [Mul S] {φ : ℕ → S} {i j : ℕ} {x : S} :
    x ∈ solSet φ i j ↔ φ i = φ j * x :=
  Iff.rfl

/-- **Lemma 6** (``): For any finite segment of elements
$\mu_{p+r, p+r-1} \in \overline{M}_{p+r, p+r-1}$ ($0 \le r \le k$, $p > 0$), the telescoping
product $x_{p,k} := \prod_{r=0}^k \mu_{p+r, p+r-1}$ belongs to $\overline{M}_{p+k, p-1}$. -/
theorem lemma6_prod_mem_solSet {S : Type u} [CommMonoid S] {φ : ℕ → S}
    {μ : ℕ → ℕ → S} {p k : ℕ} (hp : 0 < p)
    (hμ : ∀ r ≤ k, μ (p + r) (p + r - 1) ∈ solSet φ (p + r) (p + r - 1)) :
    (∏ r ∈ Finset.range (k + 1), μ (p + r) (p + r - 1)) ∈ solSet φ (p + k) (p - 1) := by
  induction k with
  | zero =>
    simpa only [zero_add, Finset.range_one, Finset.prod_singleton, add_zero] using hμ 0 (le_refl 0)
  | succ k ih =>
    rw [mem_solSet_iff, Finset.prod_range_succ, ← mul_assoc]
    have hih : φ (p + k) = φ (p - 1) * ∏ r ∈ Finset.range (k + 1), μ (p + r) (p + r - 1) :=
      mem_solSet_iff.mp (ih (fun r hr ↦ hμ r (Nat.le_succ_of_le hr)))
    rw [← hih]
    have hsub : p + (k + 1) - 1 = p + k := by omega
    have hstep := mem_solSet_iff.mp (hμ (k + 1) (le_refl (k + 1)))
    rwa [hsub] at hstep

/-- Helper: if $(a, m) = (\mu_a)$ with $\bar{a} = \bar{\mu}_a u_a$, $(b, m) = (\mu_b)$ with
$\bar{b} = \bar{\mu}_b u_b$, and $\mu_b = \mu_a \sigma$, then $\bar{\sigma} u_b u_a^{-1}$ is a
generating solution of $\bar{a} x = \bar{b}$ in $R / m R$. -/
private lemma unit_mul_quot_gen_isGeneratingSolution {R : Type u} [CommRing R] [IsDomain R]
    {m : R} (hm : m ≠ 0) {a b μa μb σ : R}
    {ua ub : (R ⧸ Ideal.span {m})ˣ}
    (hspan_a : Ideal.span {a, m} = Ideal.span {μa})
    (hspan_b : Ideal.span {b, m} = Ideal.span {μb})
    (hqa : Ideal.Quotient.mk (Ideal.span {m}) a =
      Ideal.Quotient.mk (Ideal.span {m}) μa * (ua : R ⧸ Ideal.span {m}))
    (hqb : Ideal.Quotient.mk (Ideal.span {m}) b =
      Ideal.Quotient.mk (Ideal.span {m}) μb * (ub : R ⧸ Ideal.span {m}))
    (hσ : μb = μa * σ) :
    IsGeneratingSolution (Ideal.Quotient.mk (Ideal.span {m}) a)
      (Ideal.Quotient.mk (Ideal.span {m}) b)
      (Ideal.Quotient.mk (Ideal.span {m}) σ * (ub : R ⧸ Ideal.span {m}) *
        (↑ua⁻¹ : R ⧸ Ideal.span {m})) := by
  let q := Ideal.Quotient.mk (Ideal.span {m})
  have hμa_ne : μa ≠ 0 := by
    rintro rfl
    have hm_mem : m ∈ Ideal.span {(0 : R)} := hspan_a ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  let ψ : R ⧸ Ideal.span {m} :=
    q σ * (ub : R ⧸ Ideal.span {m}) * (↑ua⁻¹ : R ⧸ Ideal.span {m})
  have hsol : q a * ψ = q b := by
    calc q a * ψ
        = (q μa * (ua : R ⧸ Ideal.span {m})) *
            (q σ * (ub : R ⧸ Ideal.span {m}) * (↑ua⁻¹ : R ⧸ Ideal.span {m})) := by
          rw [hqa]
      _ = (q μa * q σ) * (ub : R ⧸ Ideal.span {m}) *
            ((ua : R ⧸ Ideal.span {m}) * (↑ua⁻¹ : R ⧸ Ideal.span {m})) := by ring
      _ = q (μa * σ) * (ub : R ⧸ Ideal.span {m}) * 1 := by rw [← map_mul, Units.mul_inv]
      _ = q b := by rw [← hσ, mul_one, hqb]
  rw [isGeneratingSolution_iff]
  refine ⟨hsol, fun x hx ↦ ?_⟩
  have hsb : q μa * (q σ * (ub : R ⧸ Ideal.span {m})) =
      q μb * (ub : R ⧸ Ideal.span {m}) := by
    calc q μa * (q σ * (ub : R ⧸ Ideal.span {m}))
        = (q μa * q σ) * (ub : R ⧸ Ideal.span {m}) := by ring
      _ = q (μa * σ) * (ub : R ⧸ Ideal.span {m}) := by rw [← map_mul]
      _ = q μb * (ub : R ⧸ Ideal.span {m}) := by rw [← hσ]
  have hx_mul_unit : q μa * ((ua : R ⧸ Ideal.span {m}) * x) =
      q μb * (ub : R ⧸ Ideal.span {m}) := by
    calc q μa * ((ua : R ⧸ Ideal.span {m}) * x)
        = (q μa * (ua : R ⧸ Ideal.span {m})) * x := by ring
      _ = q a * x := by rw [hqa]
      _ = q b := hx
      _ = q μb * (ub : R ⧸ Ideal.span {m}) := hqb
  have h_eq_zero : q μa *
      ((ua : R ⧸ Ideal.span {m}) * x - q σ * (ub : R ⧸ Ideal.span {m})) = 0 := by
    rw [mul_sub, hx_mul_unit, hsb, sub_self]
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective
    ((ua : R ⧸ Ideal.span {m}) * x - q σ * (ub : R ⧸ Ideal.span {m}))
  have hmem_m : μa * d ∈ Ideal.span {m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hd, h_eq_zero]
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hmem_m
  have hm_mem : m ∈ Ideal.span {μb} := hspan_b ▸ Ideal.subset_span (by simp)
  obtain ⟨αb, hαb⟩ := Ideal.mem_span_singleton.mp hm_mem
  have hd_eq : d = (σ * αb) * p := by
    apply mul_left_cancel₀ hμa_ne
    calc μa * d = m * p := hp
      _ = (μb * αb) * p := by rw [hαb]
      _ = ((μa * σ) * αb) * p := by rw [hσ]
      _ = μa * ((σ * αb) * p) := by ring
  have hdvd_diff : q σ ∣ q d :=
    ⟨q (αb * p), by rw [hd_eq, map_mul, map_mul, map_mul]; ring⟩
  have hdiff_eq : (ua : R ⧸ Ideal.span {m}) * x =
      q d + q σ * (ub : R ⧸ Ideal.span {m}) := by
    rw [hd]; ring
  have hψ_dvd_uax : ψ ∣ (ua : R ⧸ Ideal.span {m}) * x := by
    rw [hdiff_eq]
    refine dvd_add ?_ ?_
    · obtain ⟨r, hr⟩ := hdvd_diff
      refine ⟨r * (ua : R ⧸ Ideal.span {m}) * (↑ub⁻¹ : R ⧸ Ideal.span {m}), ?_⟩
      calc q d = q σ * r := hr
        _ = q σ * r * ((ub : R ⧸ Ideal.span {m}) * (↑ub⁻¹ : R ⧸ Ideal.span {m})) *
              ((ua : R ⧸ Ideal.span {m}) * (↑ua⁻¹ : R ⧸ Ideal.span {m})) := by
            rw [Units.mul_inv, Units.mul_inv, mul_one, mul_one]
        _ = ψ * (r * (ua : R ⧸ Ideal.span {m}) * (↑ub⁻¹ : R ⧸ Ideal.span {m})) := by
            simp only [ψ]; ring
    · refine ⟨(ua : R ⧸ Ideal.span {m}), ?_⟩
      calc q σ * (ub : R ⧸ Ideal.span {m})
          = q σ * (ub : R ⧸ Ideal.span {m}) *
              ((↑ua⁻¹ : R ⧸ Ideal.span {m}) * (ua : R ⧸ Ideal.span {m})) := by
            rw [Units.inv_mul, mul_one]
        _ = ψ * (ua : R ⧸ Ideal.span {m}) := by simp only [ψ]; ring
  obtain ⟨w, hw⟩ := hψ_dvd_uax
  refine ⟨w * (↑ua⁻¹ : R ⧸ Ideal.span {m}), ?_⟩
  calc x = ((↑ua⁻¹ : R ⧸ Ideal.span {m}) * (ua : R ⧸ Ideal.span {m})) * x := by
        rw [Units.inv_mul, one_mul]
    _ = (↑ua⁻¹ : R ⧸ Ideal.span {m}) * ((ua : R ⧸ Ideal.span {m}) * x) := by ring
    _ = (↑ua⁻¹ : R ⧸ Ideal.span {m}) * (ψ * w) := by rw [hw]
    _ = ψ * (w * (↑ua⁻¹ : R ⧸ Ideal.span {m})) := by ring

/-- **Lemma 7** (``): Let $\overline{\varphi}_1, \overline{\varphi}_2,
\overline{\varphi}_3 \in R_m$ ($m \ne 0$) with $\overline{\varphi}_1 \mid \overline{\varphi}_2
\mid \overline{\varphi}_3$. Then
$\widetilde{\frac{\overline{\varphi}_2}{\overline{\varphi}_1}} \cdot
\widetilde{\frac{\overline{\varphi}_3}{\overline{\varphi}_2}} =
\widetilde{\frac{\overline{\varphi}_3}{\overline{\varphi}_1}} \cdot \overline{e}$ for some
$\overline{e} \in U(R_m)$, and this product is a generating solution of
$\overline{\varphi}_3 = \overline{\varphi}_1 \overline{x}$. (The paper states the non-degeneracy
hypothesis $\overline{\varphi}_3 \ne 0$; the lemma holds in this strictly more general form
without it.) -/
theorem lemma7_mul_minGeneratingSolution_associated {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {φ₁ φ₂ φ₃ : R ⧸ Ideal.span {m}} (h12 : φ₁ ∣ φ₂) (h23 : φ₂ ∣ φ₃) :
    let hsol12 : ∃ x, φ₁ * x = φ₂ := let ⟨c, hc⟩ := h12; ⟨c, hc.symm⟩
    let hsol23 : ∃ x, φ₂ * x = φ₃ := let ⟨c, hc⟩ := h23; ⟨c, hc.symm⟩
    let hsol13 : ∃ x, φ₁ * x = φ₃ := let ⟨c, hc⟩ := dvd_trans h12 h23; ⟨c, hc.symm⟩
    let s12 := minGeneratingSolution hm φ₂ φ₁ hsol12
    let s23 := minGeneratingSolution hm φ₃ φ₂ hsol23
    let s13 := minGeneratingSolution hm φ₃ φ₁ hsol13
    (∃ e : (R ⧸ Ideal.span {m})ˣ, s12 * s23 = s13 * (e : R ⧸ Ideal.span {m})) ∧
      φ₁ * (s12 * s23) = φ₃ ∧
      IsGeneratingSolution φ₁ φ₃ (s12 * s23) := by
  intro hsol12 hsol23 hsol13 s12 s23 s13
  let q := Ideal.Quotient.mk (Ideal.span {m})
  obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective φ₁
  obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective φ₂
  obtain ⟨a₃, ha₃⟩ := Ideal.Quotient.mk_surjective φ₃
  subst ha₁ ha₂ ha₃
  obtain ⟨μ₁, e₁, hspan₁, he₁_unit, hq₁⟩ :=
    Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm a₁
  obtain ⟨μ₂, e₂, hspan₂, he₂_unit, hq₂⟩ :=
    Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm a₂
  obtain ⟨μ₃, e₃, hspan₃, he₃_unit, hq₃⟩ :=
    Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm a₃
  obtain ⟨c₁₂', hc₁₂'⟩ := h12
  obtain ⟨c₂₃', hc₂₃'⟩ := h23
  obtain ⟨c₁₂, rfl⟩ := Ideal.Quotient.mk_surjective c₁₂'
  obtain ⟨c₂₃, rfl⟩ := Ideal.Quotient.mk_surjective c₂₃'
  have ha₂_span : Ideal.span {a₂, m} ≤ Ideal.span {μ₁} := by
    have hsub : a₂ - a₁ * c₁₂ ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc₁₂', sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
    have ha₂_eq : a₂ = a₁ * c₁₂ + m * t := by linear_combination ht
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, hspan₁ ▸ Ideal.subset_span (by simp)⟩
    rw [ha₂_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hspan₁ ▸ Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (hspan₁ ▸ Ideal.subset_span (by simp)))
  have ha₃_span : Ideal.span {a₃, m} ≤ Ideal.span {μ₂} := by
    have hsub : a₃ - a₂ * c₂₃ ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc₂₃', sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
    have ha₃_eq : a₃ = a₂ * c₂₃ + m * t := by linear_combination ht
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, hspan₂ ▸ Ideal.subset_span (by simp)⟩
    rw [ha₃_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hspan₂ ▸ Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (hspan₂ ▸ Ideal.subset_span (by simp)))
  obtain ⟨σ₁₂, hσ₁₂⟩ := Ideal.mem_span_singleton.mp
    (ha₂_span (hspan₂ ▸ Ideal.mem_span_singleton_self μ₂))
  obtain ⟨σ₂₃, hσ₂₃⟩ := Ideal.mem_span_singleton.mp
    (ha₃_span (hspan₃ ▸ Ideal.mem_span_singleton_self μ₃))
  let u₁ : (R ⧸ Ideal.span {m})ˣ := he₁_unit.unit
  let u₂ : (R ⧸ Ideal.span {m})ˣ := he₂_unit.unit
  let u₃ : (R ⧸ Ideal.span {m})ˣ := he₃_unit.unit
  have hq₁' : q a₁ = q μ₁ * (u₁ : R ⧸ Ideal.span {m}) := hq₁
  have hq₂' : q a₂ = q μ₂ * (u₂ : R ⧸ Ideal.span {m}) := hq₂
  have hq₃' : q a₃ = q μ₃ * (u₃ : R ⧸ Ideal.span {m}) := hq₃
  have hψ₁₂_gen := unit_mul_quot_gen_isGeneratingSolution hm hspan₁ hspan₂ hq₁' hq₂' hσ₁₂
  have hψ₂₃_gen := unit_mul_quot_gen_isGeneratingSolution hm hspan₂ hspan₃ hq₂' hq₃' hσ₂₃
  have hψ₁₃_gen := unit_mul_quot_gen_isGeneratingSolution hm hspan₁ hspan₃ hq₁' hq₃'
    (show μ₃ = μ₁ * (σ₁₂ * σ₂₃) by rw [hσ₂₃, hσ₁₂, mul_assoc])
  let ψ₁₂ : R ⧸ Ideal.span {m} := q σ₁₂ * (u₂ : R ⧸ Ideal.span {m}) * (↑u₁⁻¹ : R ⧸ Ideal.span {m})
  let ψ₂₃ : R ⧸ Ideal.span {m} := q σ₂₃ * (u₃ : R ⧸ Ideal.span {m}) * (↑u₂⁻¹ : R ⧸ Ideal.span {m})
  let ψ₁₃ : R ⧸ Ideal.span {m} :=
    q (σ₁₂ * σ₂₃) * (u₃ : R ⧸ Ideal.span {m}) * (↑u₁⁻¹ : R ⧸ Ideal.span {m})
  have hψ_prod : ψ₁₂ * ψ₂₃ = ψ₁₃ := by
    calc ψ₁₂ * ψ₂₃
        = (q σ₁₂ * q σ₂₃) * (u₃ : R ⧸ Ideal.span {m}) *
            ((u₂ : R ⧸ Ideal.span {m}) * (↑u₂⁻¹ : R ⧸ Ideal.span {m})) *
            (↑u₁⁻¹ : R ⧸ Ideal.span {m}) := by ring
      _ = q (σ₁₂ * σ₂₃) * (u₃ : R ⧸ Ideal.span {m}) * 1 * (↑u₁⁻¹ : R ⧸ Ideal.span {m}) := by
            rw [← map_mul, Units.mul_inv]
      _ = ψ₁₃ := by ring
  have hs_prod_eq : q a₁ * (s12 * s23) = q a₃ := by
    calc q a₁ * (s12 * s23) = (q a₁ * s12) * s23 := by ring
      _ = q a₂ * s23 := by
            rw [(minGeneratingSolution_isGeneratingSolution hm (q a₂) (q a₁) hsol12).eq]
      _ = q a₃ := (minGeneratingSolution_isGeneratingSolution hm (q a₃) (q a₂) hsol23).eq
  have hs12_dvd_ψ₁₂ : s12 ∣ ψ₁₂ :=
    (minGeneratingSolution_isGeneratingSolution hm (q a₂) (q a₁) hsol12).dvd hψ₁₂_gen.eq
  have hs23_dvd_ψ₂₃ : s23 ∣ ψ₂₃ :=
    (minGeneratingSolution_isGeneratingSolution hm (q a₃) (q a₂) hsol23).dvd hψ₂₃_gen.eq
  have hs_prod_dvd_ψ₁₃ : s12 * s23 ∣ ψ₁₃ := by
    rw [← hψ_prod]
    exact mul_dvd_mul hs12_dvd_ψ₁₂ hs23_dvd_ψ₂₃
  have hprod_gen : IsGeneratingSolution (q a₁) (q a₃) (s12 * s23) := by
    rw [isGeneratingSolution_iff]
    refine ⟨hs_prod_eq, fun x hx ↦ ?_⟩
    exact dvd_trans hs_prod_dvd_ψ₁₃ (hψ₁₃_gen.dvd hx)
  have hassoc_13 : Associated s13 (s12 * s23) :=
    Ring.associated_of_isGeneratingSolution_quotient_span hm
      (minGeneratingSolution_isGeneratingSolution hm (q a₃) (q a₁) hsol13) hprod_gen
  obtain ⟨e, he⟩ := hassoc_13
  exact ⟨⟨e, he.symm⟩, hs_prod_eq, hprod_gen⟩

/-- Helper: coherent family of generating solutions along a divisibility chain in $R_m$ ($m \ne 0$).
For any chain $\varphi_0 \mid \varphi_1 \mid \cdots \mid \varphi_{n-1}$ in $R_m$, there exists a
multiplicative cocycle $\psi_{ij} \in R_m$ ($j \le i$) such that $\psi_{ii} = 1$,
$\psi_{ij}$ is a generating solution of $\varphi_j x = \varphi_i$ for $j < i$, and
$\psi_{kj} \cdot \psi_{ik} = \psi_{ij}$ for all $j \le k \le i$. -/
theorem exists_cocycle_generatingSolutions {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
    [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0) {n : ℕ} (φ : Fin n → R ⧸ Ideal.span {m})
    (hdvd : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j) :
    ∃ ψ : Fin n → Fin n → R ⧸ Ideal.span {m},
      (∀ i : Fin n, ψ i i = 1) ∧
      (∀ ⦃i j : Fin n⦄, j < i → IsGeneratingSolution (φ j) (φ i) (ψ i j)) ∧
      (∀ ⦃i j k : Fin n⦄, j ≤ k → k ≤ i → ψ k j * ψ i k = ψ i j) := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {m})
  have hlift : ∀ i : Fin n, ∃ a : R, q a = φ i := fun i ↦ Ideal.Quotient.mk_surjective (φ i)
  let a : Fin n → R := fun i ↦ Classical.choose (hlift i)
  have ha : ∀ i : Fin n, q (a i) = φ i := fun i ↦ Classical.choose_spec (hlift i)
  have hfac : ∀ i : Fin n, ∃ μ e : R, Ideal.span {a i, m} = Ideal.span {μ} ∧
      IsUnit (q e) ∧ q (a i) = q μ * q e :=
    fun i ↦ Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm (a i)
  let μ : Fin n → R := fun i ↦ Classical.choose (hfac i)
  let e : Fin n → R := fun i ↦ Classical.choose (Classical.choose_spec (hfac i))
  have hspan : ∀ i : Fin n, Ideal.span {a i, m} = Ideal.span {μ i} :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hfac i))).1
  have he_unit : ∀ i : Fin n, IsUnit (q (e i)) :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hfac i))).2.1
  have hqa : ∀ i : Fin n, q (a i) = q (μ i) * q (e i) :=
    fun i ↦ (Classical.choose_spec (Classical.choose_spec (hfac i))).2.2
  have hμ_ne : ∀ i : Fin n, μ i ≠ 0 := by
    intro i h0
    have hm_mem : m ∈ Ideal.span {(0 : R)} := h0 ▸ hspan i ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  have hμ_dvd : ∀ ⦃i j : Fin n⦄, i ≤ j → μ i ∣ μ j := by
    intro i j hij
    obtain ⟨c', hc'⟩ := hdvd hij
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    have hsub : a j - a i * c ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ha i, ha j, hc', sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
    have haj_eq : a j = a i * c + m * t := by linear_combination ht
    have hle : Ideal.span {a j, m} ≤ Ideal.span {μ i} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨?_, hspan i ▸ Ideal.subset_span (by simp)⟩
      rw [haj_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hspan i ▸ Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (hspan i ▸ Ideal.subset_span (by simp)))
    exact Ideal.mem_span_singleton.mp (hle (hspan j ▸ Ideal.mem_span_singleton_self (μ j)))
  let σ : Fin n → Fin n → R := fun i j ↦ if hij : j ≤ i then Classical.choose (hμ_dvd hij) else 0
  have hσ : ∀ ⦃i j : Fin n⦄ (hij : j ≤ i), μ i = μ j * σ i j := by
    intro i j hij
    simp only [σ, hij, ↓reduceDIte]
    exact Classical.choose_spec (hμ_dvd hij)
  have hσ_diag : ∀ i : Fin n, σ i i = 1 := by
    intro i
    apply mul_left_cancel₀ (hμ_ne i)
    rw [← hσ (le_refl i), mul_one]
  have hσ_cocycle : ∀ ⦃i j k : Fin n⦄, j ≤ k → k ≤ i → σ k j * σ i k = σ i j := by
    intro i j k hjk hki
    apply mul_left_cancel₀ (hμ_ne j)
    calc μ j * (σ k j * σ i k) = (μ j * σ k j) * σ i k := by ring
      _ = μ k * σ i k := by rw [← hσ hjk]
      _ = μ i := (hσ hki).symm
      _ = μ j * σ i j := hσ (le_trans hjk hki)
  let u : Fin n → (R ⧸ Ideal.span {m})ˣ := fun i ↦ (he_unit i).unit
  let ψ : Fin n → Fin n → R ⧸ Ideal.span {m} := fun i j ↦
    q (σ i j) * (u i : R ⧸ Ideal.span {m}) * (↑(u j)⁻¹ : R ⧸ Ideal.span {m})
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro i
    simp only [ψ, hσ_diag i, map_one, one_mul, Units.mul_inv]
  · intro i j hji
    rw [← ha j, ← ha i]
    exact unit_mul_quot_gen_isGeneratingSolution hm (hspan j) (hspan i) (hqa j) (hqa i)
      (hσ (le_of_lt hji))
  · intro i j k hjk hki
    calc ψ k j * ψ i k
        = (q (σ k j) * q (σ i k)) * (u i : R ⧸ Ideal.span {m}) *
            ((u k : R ⧸ Ideal.span {m}) * (↑(u k)⁻¹ : R ⧸ Ideal.span {m})) *
            (↑(u j)⁻¹ : R ⧸ Ideal.span {m}) := by
          simp only [ψ]; ring
      _ = q (σ k j * σ i k) * (u i : R ⧸ Ideal.span {m}) * 1 * (↑(u j)⁻¹ : R ⧸ Ideal.span {m}) := by
            rw [← map_mul, Units.mul_inv]
      _ = ψ i j := by simp only [ψ, hσ_cocycle hjk hki]; ring

/-- **Corollary 2** (``): Along a divisibility chain $\varphi_0 \mid \varphi_1 \mid
\cdots \mid \varphi_{n-1}$ in $R_m$ ($m \ne 0$), each solution set contains a generating solution
$\psi_{ij}$ ($j < i$) satisfying $\psi_{i,i-1} \cdot \psi_{i+1,i} = \psi_{i+1,i-1}$. -/
theorem corollary2_exists_coherent_generatingSolutions {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0) {n : ℕ}
    (φ : Fin n → R ⧸ Ideal.span {m}) (hdvd : ∀ ⦃i j : Fin n⦄, i ≤ j → φ i ∣ φ j) :
    ∃ ψ : Fin n → Fin n → R ⧸ Ideal.span {m},
      (∀ ⦃i j : Fin n⦄, j < i → IsGeneratingSolution (φ j) (φ i) (ψ i j)) ∧
      (∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 < n),
        ψ ⟨k, by omega⟩ ⟨k - 1, by omega⟩ * ψ ⟨k + 1, hk2⟩ ⟨k, by omega⟩ =
          ψ ⟨k + 1, hk2⟩ ⟨k - 1, by omega⟩) := by
  obtain ⟨ψ, _, hgen, hcocycle⟩ := exists_cocycle_generatingSolutions hm φ hdvd
  refine ⟨ψ, hgen, fun k hk1 hk2 ↦ ?_⟩
  exact hcocycle (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))

/-- **Example 3** (`Example 3`): In $R_m = \mathbb{Z}_{72}$ with
$(\varphi_1, \varphi_2, \varphi_3) = (\overline{4}, \overline{8}, \overline{24})$,
$\overline{2}$ is a generating solution of $\overline{4}\overline{x} = \overline{8}$ and
$\overline{12}$ is a solution of $\overline{8}\overline{x} = \overline{24}$, but their product
$\overline{2} \cdot \overline{12} = \overline{24}$ is not a generating solution of
$\overline{4}\overline{x} = \overline{24}$ (whose generating solutions are $\overline{6}$ and
$\overline{42}$). -/
theorem example3_zmod72_product_not_generating :
    IsGeneratingSolution (4 : ZMod 72) 8 2 ∧
      (8 : ZMod 72) * 12 = 24 ∧
      ¬ IsGeneratingSolution (8 : ZMod 72) 24 12 ∧
      IsGeneratingSolution (4 : ZMod 72) 24 6 ∧
      IsGeneratingSolution (4 : ZMod 72) 24 42 ∧
      ¬ IsGeneratingSolution (4 : ZMod 72) 24 (2 * 12) := by
  simp only [isGeneratingSolution_iff]
  refine ⟨⟨rfl, ?_⟩, rfl, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · intro x hx
    refine ⟨(x.val / 2 : ℕ), ?_⟩
    fin_cases x <;> first | exact absurd hx (by decide) | rfl
  · rintro ⟨_, h⟩
    obtain ⟨c, hc⟩ := h 3 rfl
    fin_cases c <;> exact absurd hc (by decide)
  · intro x hx
    refine ⟨(x.val / 6 : ℕ), ?_⟩
    fin_cases x <;> first | exact absurd hx (by decide) | rfl
  · intro x hx
    refine ⟨31 * (x.val / 6 : ℕ), ?_⟩
    fin_cases x <;> first | exact absurd hx (by decide) | rfl
  · rintro ⟨_, h⟩
    obtain ⟨c, hc⟩ := h 6 rfl
    fin_cases c <;> exact absurd hc (by decide)

/-- Order-independent annihilator duality for generating solutions: if
$\overline{b} \mid \overline{a}$ in $R_m$ ($m \ne 0$) over a Bézout domain $R$ of stable range
$1.5$, with $(g_a) = (a, m)$, $m = g_a \alpha_a$, $(g_b) = (b, m)$, and $m = g_b \alpha_b$, then
$\overline{\alpha}_a \mid \overline{\alpha}_b$ and any generating solution of
$\overline{b} x = \overline{a}$ is associated to any generating solution of
$\overline{\alpha}_a x = \overline{\alpha}_b$. -/
theorem exists_generatingSolution_annihilator_dual {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    {a b g_a α_a g_b α_b : R}
    (hb_dvd_a : Ideal.Quotient.mk (Ideal.span {m}) b ∣ Ideal.Quotient.mk (Ideal.span {m}) a)
    (hspan_a : Ideal.span {a, m} = Ideal.span {g_a}) (hm_a : m = g_a * α_a)
    (hspan_b : Ideal.span {b, m} = Ideal.span {g_b}) (hm_b : m = g_b * α_b) :
    Ideal.Quotient.mk (Ideal.span {m}) α_a ∣ Ideal.Quotient.mk (Ideal.span {m}) α_b ∧
      ∀ {s_ab s_α : R ⧸ Ideal.span {m}},
        IsGeneratingSolution (Ideal.Quotient.mk (Ideal.span {m}) b)
          (Ideal.Quotient.mk (Ideal.span {m}) a) s_ab →
        IsGeneratingSolution (Ideal.Quotient.mk (Ideal.span {m}) α_a)
          (Ideal.Quotient.mk (Ideal.span {m}) α_b) s_α →
        Associated s_ab s_α := by
  let q := Ideal.Quotient.mk (Ideal.span {m})
  have hga_ne : g_a ≠ 0 := by
    rintro rfl
    have hm_mem : m ∈ Ideal.span {(0 : R)} := hspan_a ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  have hgb_ne : g_b ≠ 0 := by
    rintro rfl
    have hm_mem : m ∈ Ideal.span {(0 : R)} := hspan_b ▸ Ideal.subset_span (by simp)
    exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
  obtain ⟨c', hc'⟩ := hb_dvd_a
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
  have ha_span : Ideal.span {a, m} ≤ Ideal.span {g_b} := by
    have hsub : a - b * c ∈ Ideal.span {m} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc', sub_self]
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hsub
    have ha_eq : a = b * c + m * t := by linear_combination ht
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, hspan_b ▸ Ideal.subset_span (by simp)⟩
    rw [ha_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hspan_b ▸ Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (hspan_b ▸ Ideal.subset_span (by simp)))
  obtain ⟨σ, hσ⟩ := Ideal.mem_span_singleton.mp
    (ha_span (hspan_a ▸ Ideal.mem_span_singleton_self g_a))
  have hαb_eq : α_b = α_a * σ := by
    apply mul_left_cancel₀ hgb_ne
    calc g_b * α_b = m := hm_b.symm
      _ = g_a * α_a := hm_a
      _ = (g_b * σ) * α_a := by rw [hσ]
      _ = g_b * (α_a * σ) := by ring
  have hα_dvd : q α_a ∣ q α_b := ⟨q σ, by rw [hαb_eq, map_mul]⟩
  obtain ⟨g_a', ea, hspan_a', hea_unit, hq_a⟩ :=
    Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm a
  obtain ⟨g_b', eb, hspan_b', heb_unit, hq_b⟩ :=
    Ring.exists_ideal_span_eq_and_isUnit_quotient_mul hm b
  obtain ⟨ua, hua⟩ := Ideal.span_singleton_eq_span_singleton.mp (hspan_a.symm.trans hspan_a')
  obtain ⟨ub, hub⟩ := Ideal.span_singleton_eq_span_singleton.mp (hspan_b.symm.trans hspan_b')
  let ua_q : (R ⧸ Ideal.span {m})ˣ := Units.map q.toMonoidHom ua
  let ub_q : (R ⧸ Ideal.span {m})ˣ := Units.map q.toMonoidHom ub
  let ea_q : (R ⧸ Ideal.span {m})ˣ := hea_unit.unit
  let eb_q : (R ⧸ Ideal.span {m})ˣ := heb_unit.unit
  let u_tot : (R ⧸ Ideal.span {m})ˣ := ua_q * ea_q * (ub_q * eb_q)⁻¹
  have hqa_id : q a = q g_a * ((ua_q * ea_q : (R ⧸ Ideal.span {m})ˣ) : R ⧸ Ideal.span {m}) := by
    calc q a = q g_a' * q ea := hq_a
      _ = q (g_a * (ua : R)) * (ea_q : R ⧸ Ideal.span {m}) := by rw [hua]; rfl
      _ = q g_a * ((ua_q : R ⧸ Ideal.span {m}) * (ea_q : R ⧸ Ideal.span {m})) := by
            rw [map_mul, mul_assoc]; rfl
      _ = q g_a * ((ua_q * ea_q : (R ⧸ Ideal.span {m})ˣ) : R ⧸ Ideal.span {m}) := by
            rw [Units.val_mul]
  have hqb_id : q b = q g_b * ((ub_q * eb_q : (R ⧸ Ideal.span {m})ˣ) : R ⧸ Ideal.span {m}) := by
    calc q b = q g_b' * q eb := hq_b
      _ = q (g_b * (ub : R)) * (eb_q : R ⧸ Ideal.span {m}) := by rw [hub]; rfl
      _ = q g_b * ((ub_q : R ⧸ Ideal.span {m}) * (eb_q : R ⧸ Ideal.span {m})) := by
            rw [map_mul, mul_assoc]; rfl
      _ = q g_b * ((ub_q * eb_q : (R ⧸ Ideal.span {m})ˣ) : R ⧸ Ideal.span {m}) := by
            rw [Units.val_mul]
  have hqσ_gen_α : IsGeneratingSolution (q α_a) (q α_b) (q σ) := by
    rw [isGeneratingSolution_iff]
    refine ⟨by rw [hαb_eq, map_mul], fun x' hx' ↦ ?_⟩
    obtain ⟨g_ann, α_ann, hspan_ann, hm_ann, hann⟩ :=
      Ring.exists_annihilator_quotient_span_eq hm α_a
    have hdiff : x' - q σ ∈ (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {q α_a} := by
      rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul, sub_mul, mul_comm x' (q α_a),
        mul_comm (q σ) (q α_a), hx', ← map_mul, ← hαb_eq, sub_self]
    rw [hann, Ideal.mem_span_singleton] at hdiff
    have hspan_αa : Ideal.span {α_a, m} = Ideal.span {α_a} := by
      refine le_antisymm ?_ (Ideal.span_mono (by simp))
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton_self α_a,
        Ideal.mem_span_singleton.mpr ⟨g_a, by rw [hm_a, mul_comm]⟩⟩
    obtain ⟨u_α, hu_α⟩ := Ideal.span_singleton_eq_span_singleton.mp (hspan_αa.symm.trans hspan_ann)
    have hg_ann_ne : g_ann ≠ 0 := by
      rintro rfl
      have hm_mem : m ∈ Ideal.span {(0 : R)} := hspan_ann ▸ Ideal.subset_span (by simp)
      exact hm (by simpa using Ideal.mem_span_singleton.mp hm_mem)
    have hα_ann_eq : α_ann * (u_α : R) = g_a := by
      apply mul_left_cancel₀ hg_ann_ne
      calc g_ann * (α_ann * (u_α : R)) = (g_ann * α_ann) * (u_α : R) := by ring
        _ = m * (u_α : R) := by rw [← hm_ann]
        _ = (α_a * (u_α : R)) * g_a := by rw [hm_a]; ring
        _ = g_ann * g_a := by rw [← hu_α]
    have hσ_dvd_αann : q σ ∣ q α_ann := by
      have hdvd : q σ ∣ q (α_ann * (u_α : R)) := by
        rw [hα_ann_eq, hσ, map_mul]
        exact dvd_mul_left (q σ) (q g_b)
      let u_αq : (R ⧸ Ideal.span {m})ˣ := Units.map q.toMonoidHom u_α
      have hu_eq : q (α_ann * (u_α : R)) = q α_ann * (u_αq : R ⧸ Ideal.span {m}) := by
        rw [map_mul]; rfl
      rw [hu_eq] at hdvd
      exact dvd_trans hdvd ⟨(↑u_αq⁻¹ : R ⧸ Ideal.span {m}), by simp [mul_assoc]⟩
    have hσ_dvd_diff : q σ ∣ x' - q σ := dvd_trans hσ_dvd_αann hdiff
    simpa using dvd_add hσ_dvd_diff dvd_rfl
  refine ⟨hα_dvd, fun {s_ab s_α} hs_ab hs_α ↦ ?_⟩
  have hgen_prod : IsGeneratingSolution (q b) (q a) (q σ * (u_tot : R ⧸ Ideal.span {m})) := by
    convert unit_mul_quot_gen_isGeneratingSolution hm hspan_b hspan_a hqb_id hqa_id hσ using 1
    simp [q, u_tot, Units.val_mul, mul_assoc]
  have hassoc_ab : Associated s_ab (q σ * (u_tot : R ⧸ Ideal.span {m})) :=
    Ring.associated_of_isGeneratingSolution_quotient_span hm hs_ab hgen_prod
  have hassoc_prod : Associated (q σ * (u_tot : R ⧸ Ideal.span {m})) (q σ) :=
    ⟨u_tot⁻¹, by simp [mul_assoc]⟩
  have hassoc_α : Associated (q σ) s_α :=
    Ring.associated_of_isGeneratingSolution_quotient_span hm hqσ_gen_α hs_α
  exact hassoc_ab.trans (hassoc_prod.trans hassoc_α)

/-- **Lemma 8** (``): Let $R$ be a commutative Bézout domain of stable range $1.5$,
$m \in R \setminus \{0\}$, and $a, b \in R$ with $\overline{b} \mid \overline{a}$ in $R_m$. If
$(g_a) = (a, m)$ with $m = g_a \alpha_a$ and $(g_b) = (b, m)$ with $m = g_b \alpha_b$, then
$\overline{\alpha}_a \mid \overline{\alpha}_b$ in $R_m$ and
$\widetilde{\frac{\overline{a}}{\overline{b}}} =
\widetilde{\frac{\overline{\alpha}_b}{\overline{\alpha}_a}} \cdot \overline{e}$ for some
$\overline{e} \in U(R_m)$. -/
theorem lemma8_minGeneratingSolution_annihilator_dual {R : Type u} [CommRing R] [IsDomain R]
    [IsBezout R] [HasStableRangeOneHalf R] {m : R} (hm : m ≠ 0)
    [LinearOrder (R ⧸ Ideal.span {m})] [WellFoundedLT (R ⧸ Ideal.span {m})]
    {a b g_a α_a g_b α_b : R}
    (hb_dvd_a : Ideal.Quotient.mk (Ideal.span {m}) b ∣ Ideal.Quotient.mk (Ideal.span {m}) a)
    (hspan_a : Ideal.span {a, m} = Ideal.span {g_a}) (hm_a : m = g_a * α_a)
    (hspan_b : Ideal.span {b, m} = Ideal.span {g_b}) (hm_b : m = g_b * α_b) :
    ∃ (hsol_α : ∃ x, Ideal.Quotient.mk (Ideal.span {m}) α_a * x =
        Ideal.Quotient.mk (Ideal.span {m}) α_b)
      (e : (R ⧸ Ideal.span {m})ˣ),
      minGeneratingSolution hm (Ideal.Quotient.mk (Ideal.span {m}) a)
          (Ideal.Quotient.mk (Ideal.span {m}) b)
          (let ⟨c, hc⟩ := hb_dvd_a; ⟨c, hc.symm⟩) =
        minGeneratingSolution hm (Ideal.Quotient.mk (Ideal.span {m}) α_b)
          (Ideal.Quotient.mk (Ideal.span {m}) α_a) hsol_α * (e : R ⧸ Ideal.span {m}) := by
  obtain ⟨hα_dvd, hassoc⟩ :=
    exists_generatingSolution_annihilator_dual hm hb_dvd_a hspan_a hm_a hspan_b hm_b
  let hsol_ab : ∃ x, Ideal.Quotient.mk (Ideal.span {m}) b * x =
      Ideal.Quotient.mk (Ideal.span {m}) a := let ⟨c, hc⟩ := hb_dvd_a; ⟨c, hc.symm⟩
  let hsol_α : ∃ x, Ideal.Quotient.mk (Ideal.span {m}) α_a * x =
      Ideal.Quotient.mk (Ideal.span {m}) α_b := let ⟨c, hc⟩ := hα_dvd; ⟨c, hc.symm⟩
  obtain ⟨e, he⟩ := hassoc
    (minGeneratingSolution_isGeneratingSolution hm _ _ hsol_ab)
    (minGeneratingSolution_isGeneratingSolution hm _ _ hsol_α)
  exact ⟨hsol_α, e⁻¹, by rw [← he, mul_assoc, Units.mul_inv, mul_one]⟩

end MinimalAndChains

end Papers.arxiv_2104_11439
