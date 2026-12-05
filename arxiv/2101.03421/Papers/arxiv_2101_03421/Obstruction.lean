module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2101_03421.PartitionRelation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import PaperLib.NumberTheory.Harmonic.OddHarmonic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Algebraic Obstruction to Representing Zeta Products by Nielsen Integrals (`arXiv:2101.03421`)

This module formalizes Theorem 11, Remark 2, and the proof-step discrepancy witness from Section 5
of Xiaowei Wang's preprint
*On Some Integral Representation Of $\zeta(n)$ Involving Nielsen's Generalized Polylogarithms And
The Related Partition Problem* (`arXiv:2101.03421`, lines 703–774):
- the formal polynomial ring $\mathbb{Q}(\pi)[Z_3, Z_5, Z_7, \dots]$ (`FormalZetaPoly`) over
  `QPi = ℚ(π) ⊆ ℝ`, with `evalOddZeta : FormalZetaPoly →ₐ[QPi] ℝ` matching `formalPartProd` to
  `partZetaProd` and `formalNielsenLz` to `nielsenLz`;
- the even-odd partition splitting lemma (`formalPartProd_eq_smul_of_split`,
  `formalPartProd_mem_formalLzSpan_iff_of_split`), separating even-part zeta products in
  $\mathbb{Q}(\pi)^\times$ from odd-part monomials;
- the odd target set $T(N)$ (`oddTargetSet N`), its parity decomposition into
  $\bigsqcup_{t \ge 1} \mathcal{P}\mathcal{O}_3^{2t+1}(2M+1)$ and
  $\bigsqcup_{t \ge 1} \mathcal{P}\mathcal{O}_3^{2t}(2M)$, and uniform combinatorial lower bounds
  `|T(2M + 1)| > M - 2` and `|T(2M)| > M - 1` for all $M \ge 10$;
- Theorem 11 (`exists_not_mem_formalLzSpan`): for every $N > 20$ (in fact for $N \ge 20$), there
  exists $X \in \mathcal{P}_2(N)$ (indeed $X \in T(N)$) whose formal partition product lies
  outside the $\mathbb{Q}(\pi)$-span of the Theorem 7 partition representations of $Lz(a, b)$
  with $a + b \le N$, plus the Remark 2 conditional corollary for real numbers;
- the line-768 erratum counterexample (`card_partOddGeCard_three_two_even_le`,
  `thm11_line768_r2_bound_counterexample`), proving
  $|\mathcal{P}_{\mathcal{O},3}^2(2M)| \le \lfloor (M - 1) / 2 \rfloor \le M - 1$ for $M \ge 2$.

## Main declarations

- `Papers.«arxiv-2101.03421».QPi`, `Papers.«arxiv-2101.03421».OddZetaIdx`,
  `Papers.«arxiv-2101.03421».FormalZetaPoly`, `Papers.«arxiv-2101.03421».partZetaProd`,
  `Papers.«arxiv-2101.03421».partEvenZetaFactor`, `Papers.«arxiv-2101.03421».partOddMonomial`,
  `Papers.«arxiv-2101.03421».formalPartProd`, `Papers.«arxiv-2101.03421».formalNielsenLz`,
  `Papers.«arxiv-2101.03421».evalOddZeta`, `Papers.«arxiv-2101.03421».formalLzSpan`
- `Papers.«arxiv-2101.03421».oddTargetSet`,
  `Papers.«arxiv-2101.03421».card_oddTargetSet_odd_gt`,
  `Papers.«arxiv-2101.03421».card_oddTargetSet_even_gt`
- `Papers.«arxiv-2101.03421».projOddTarget`,
  `Papers.«arxiv-2101.03421».exists_odd_not_mem_formalLzSpan`,
  `Papers.«arxiv-2101.03421».exists_not_mem_formalLzSpan`,
  `Papers.«arxiv-2101.03421».partZetaProd_not_mem_span_of_injOn`,
  `Papers.«arxiv-2101.03421».partZetaProd_not_mem_span_of_linearIndependent`
- `Papers.«arxiv-2101.03421».card_partOddGeCard_three_two_even_le`,
  `Papers.«arxiv-2101.03421».thm11_line768_r2_bound_counterexample`

## Source correspondence

Corresponds to Section 5, Theorem 11 and Remark 2 of `Integral_Representation_zeta.tex`
(`arXiv:2101.03421`, lines 703–774).

## Formalization notes

1. **Two-part odd-partition bound in Theorem 11 proof (line 768)**: the text states that there
   exists $M_2$ such that $M_2 - 2 + 1 < |\mathcal{P}_{\mathcal{O},3}^2(2M_2)|$ for $M > M_2$.
   In fact, $|\mathcal{P}_{\mathcal{O},3}^2(2M)| \le \lfloor (M - 1) / 2 \rfloor \le M - 1$ for
   every $M \ge 2$ (`thm11_line768_r2_bound_counterexample`). The proof conclusion remains valid
   because $|T(2M)| \ge r_2 + r_4 > M - 1$ for $M \ge 10$ (`card_oddTargetSet_even_gt`).
-/

public section

namespace Papers.arxiv_2101_03421

section FormalZetaRing

/-- The intermediate field $\mathbb{Q}(\pi) \subseteq \mathbb{R}$. -/
noncomputable abbrev QPi : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {(Real.pi : ℝ)}

/-- For every integer $k \ge 1$, $\mathrm{Re}\,\zeta(2k)$ lies in $\mathbb{Q}(\pi)$. -/
theorem riemannZeta_two_mul_re_mem_QPi {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta ((2 * k : ℕ) : ℂ)).re ∈ QPi := by
  have hk0 : k ≠ 0 := by omega
  have hpi : (Real.pi : ℝ) ∈ QPi := IntermediateField.mem_adjoin_simple_self ℚ Real.pi
  have hcast : ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) := by push_cast; rfl
  rw [hcast, Harmonic.riemannZeta_two_mul_nat_re hk0]
  have hq : ∀ q : ℚ, (q : ℝ) ∈ QPi := fun q ↦ by simp
  have h1 : (-1 : ℝ) ^ (k + 1) ∈ QPi := by exact_mod_cast hq ((-1) ^ (k + 1))
  have h2 : (2 : ℝ) ^ (2 * k - 1) ∈ QPi := by exact_mod_cast hq (2 ^ (2 * k - 1))
  have h3 : (Real.pi ^ (2 * k)) ∈ QPi := pow_mem hpi (2 * k)
  have h4 : (bernoulli (2 * k) : ℝ) ∈ QPi := hq (bernoulli (2 * k))
  have h5 : (((2 * k).factorial : ℝ)) ∈ QPi := by exact_mod_cast hq ((2 * k).factorial)
  exact div_mem (mul_mem (mul_mem (mul_mem h1 h2) h3) h4) h5

/-- For every even integer $n \ge 2$, $\mathrm{Re}\,\zeta(n)$ lies in $\mathbb{Q}(\pi)$. -/
theorem riemannZeta_even_re_mem_QPi {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    (riemannZeta (n : ℂ)).re ∈ QPi := by
  obtain ⟨k, rfl⟩ := hev
  rw [← two_mul]
  exact riemannZeta_two_mul_re_mem_QPi (by omega)

/-- Indices for odd Riemann zeta values $\zeta(3), \zeta(5), \zeta(7), \dots$. -/
abbrev OddZetaIdx : Type := {n : ℕ // 3 ≤ n ∧ Odd n}

/-- The formal polynomial ring $\mathbb{Q}(\pi)[Z_3, Z_5, Z_7, \dots]$ in formal odd-zeta
variables over $\mathbb{Q}(\pi)$. -/
abbrev FormalZetaPoly : Type := MvPolynomial OddZetaIdx QPi

/-- The real product $\Pi(X) = \prod_{(n, k) \in \mathrm{Supp}(X)} (\mathrm{Re}\,\zeta(n))^k$
associated to a partition $X$ of $N$. -/
noncomputable def partZetaProd {N : ℕ} (X : Nat.Partition N) : ℝ :=
  ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2

/-- Explicit product definition of `partZetaProd`. -/
theorem partZetaProd_def {N : ℕ} (X : Nat.Partition N) :
    partZetaProd X = ∏ ab ∈ partSupp X, (riemannZeta (ab.1 : ℂ)).re ^ ab.2 := by rfl

/-- When all parts of $X$ are at least $2$, `partZetaProd X` is strictly positive. -/
theorem partZetaProd_pos {N : ℕ} {X : Nat.Partition N} (hX : X ∈ partGe 2 N) :
    0 < partZetaProd X := by
  rw [partZetaProd_def]
  refine Finset.prod_pos fun ab hab ↦ ?_
  have hmem : ab.1 ∈ X.parts := partMult_pos_iff.mp (mem_partSupp_iff.mp hab).1
  exact pow_pos (Harmonic.riemannZeta_nat_re_pos (mem_partGe_iff.mp hX ab.1 hmem)) ab.2

private noncomputable def evenZetaPow (n k : ℕ) : QPi :=
  if h : 2 ≤ n ∧ Even n then
    (⟨(riemannZeta (n : ℂ)).re, riemannZeta_even_re_mem_QPi h.1 h.2⟩ : QPi) ^ k
  else 1

private lemma evenZetaPow_zero (n : ℕ) : evenZetaPow n 0 = 1 := by
  dsimp only [evenZetaPow]; split_ifs <;> simp

private lemma evenZetaPow_add (n k₁ k₂ : ℕ) :
    evenZetaPow n (k₁ + k₂) = evenZetaPow n k₁ * evenZetaPow n k₂ := by
  dsimp only [evenZetaPow]
  split_ifs with h
  · exact pow_add _ k₁ k₂
  · simp

private lemma evenZetaPow_ne_zero (n k : ℕ) : evenZetaPow n k ≠ 0 := by
  dsimp only [evenZetaPow]
  split_ifs with h
  · refine pow_ne_zero _ fun h0 ↦ ?_
    exact (Harmonic.riemannZeta_nat_re_pos h.1).ne' (congrArg Subtype.val h0)
  · exact one_ne_zero

/-- The $\mathbb{Q}(\pi)$-valued product of $(\mathrm{Re}\,\zeta(n))^k$ over even parts
$n \ge 2$ in $\mathrm{Supp}(X)$. -/
noncomputable def partEvenZetaFactor {N : ℕ} (X : Nat.Partition N) : QPi :=
  ∏ ab ∈ partSupp X, evenZetaPow ab.1 ab.2

/-- Explicit product definition of `partEvenZetaFactor`. -/
theorem partEvenZetaFactor_def {N : ℕ} (X : Nat.Partition N) :
    partEvenZetaFactor X =
      ∏ ab ∈ partSupp X,
        if h : 2 ≤ ab.1 ∧ Even ab.1 then
          (⟨(riemannZeta (ab.1 : ℂ)).re, riemannZeta_even_re_mem_QPi h.1 h.2⟩ : QPi) ^ ab.2
        else 1 := by rfl

private lemma partEvenZetaFactor_eq_prod_range {N M : ℕ} (hNM : N ≤ M) (X : Nat.Partition N) :
    partEvenZetaFactor X = ∏ n ∈ Finset.range (M + 1), evenZetaPow n (partMult X n) := by
  rw [partEvenZetaFactor_def]
  change (∏ ab ∈ partSupp X, evenZetaPow ab.1 ab.2) = _
  rw [prod_partSupp_eq X evenZetaPow]
  refine Finset.prod_subset (fun n hn ↦ Finset.mem_range.mpr (by
    have := Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hn); omega)) (fun n _ hn' ↦ ?_)
  rw [Multiset.mem_toFinset] at hn'
  rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', evenZetaPow_zero]

private lemma partZetaProd_eq_prod_range {N M : ℕ} (hNM : N ≤ M) (X : Nat.Partition N) :
    partZetaProd X =
      ∏ n ∈ Finset.range (M + 1), (riemannZeta (n : ℂ)).re ^ partMult X n := by
  rw [partZetaProd_def, prod_partSupp_eq X (fun n k ↦ (riemannZeta (n : ℂ)).re ^ k)]
  refine Finset.prod_subset (fun n hn ↦ Finset.mem_range.mpr (by
    have := Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hn); omega)) (fun n _ hn' ↦ ?_)
  rw [Multiset.mem_toFinset] at hn'
  rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', pow_zero]

/-- For every partition $X$, `partEvenZetaFactor X` is nonzero in $\mathbb{Q}(\pi)$. -/
theorem partEvenZetaFactor_ne_zero {N : ℕ} (X : Nat.Partition N) :
    partEvenZetaFactor X ≠ 0 := by
  rw [partEvenZetaFactor_eq_prod_range le_rfl]
  exact Finset.prod_ne_zero_iff.mpr fun n _ ↦ evenZetaPow_ne_zero n (partMult X n)

/-- On an odd partition, the even-part factor `partEvenZetaFactor X` equals $1$. -/
@[simp]
theorem partEvenZetaFactor_eq_one_of_odd {N : ℕ} {X : Nat.Partition N}
    (hodd : ∀ n ∈ X.parts, Odd n) : partEvenZetaFactor X = 1 := by
  rw [partEvenZetaFactor_eq_prod_range le_rfl]
  refine Finset.prod_eq_one fun n _ ↦ ?_
  by_cases hn : n ∈ X.parts
  · have ho : ¬ Even n := Nat.not_even_iff_odd.mpr (hodd n hn)
    dsimp only [evenZetaPow]
    split_ifs with h
    · exact absurd h.2 ho
    · rfl
  · rw [partMult_def, Multiset.count_eq_zero_of_notMem hn, evenZetaPow_zero]

/-- Coercing `partEvenZetaFactor X` to $\mathbb{R}$ gives the product of even-part zeta factors
when $X \in \mathcal{P}_2(N)$. -/
theorem coe_partEvenZetaFactor {N : ℕ} {X : Nat.Partition N} (hX : X ∈ partGe 2 N) :
    (partEvenZetaFactor X : ℝ) =
      ∏ ab ∈ partSupp X, if Even ab.1 then (riemannZeta (ab.1 : ℂ)).re ^ ab.2 else 1 := by
  rw [partEvenZetaFactor_def]
  change algebraMap QPi ℝ (∏ ab ∈ partSupp X, evenZetaPow ab.1 ab.2) = _
  rw [map_prod (algebraMap QPi ℝ)]
  refine Finset.prod_congr rfl fun ab hab ↦ ?_
  have h2 : 2 ≤ ab.1 := mem_partGe_iff.mp hX ab.1 (partMult_pos_iff.mp (mem_partSupp_iff.mp hab).1)
  dsimp only [evenZetaPow]
  split_ifs with h1 h2_ev h2_ev
  · simp
  · exact absurd h1.2 h2_ev
  · exact absurd ⟨h2, h2_ev⟩ h1
  · simp

private lemma coe_partEvenZetaFactor_eq_prod_range {N M : ℕ} (hNM : N ≤ M)
    (X : Nat.Partition N) :
    (partEvenZetaFactor X : ℝ) =
      ∏ n ∈ Finset.range (M + 1),
        if 2 ≤ n ∧ Even n then (riemannZeta (n : ℂ)).re ^ partMult X n else 1 := by
  rw [partEvenZetaFactor_eq_prod_range hNM]
  change algebraMap QPi ℝ (∏ n ∈ Finset.range (M + 1), evenZetaPow n (partMult X n)) = _
  rw [map_prod (algebraMap QPi ℝ)]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  dsimp only [evenZetaPow]
  split_ifs <;> simp

/-- The exponent vector in `OddZetaIdx →₀ ℕ` recording the multiplicities of odd parts
$n \ge 3$ of a partition $X$. -/
noncomputable def partOddMonomial {N : ℕ} (X : Nat.Partition N) : OddZetaIdx →₀ ℕ :=
  Finsupp.onFinset (X.parts.toFinset.subtype fun n ↦ 3 ≤ n ∧ Odd n)
    (fun i ↦ partMult X i.1) fun _ hi ↦
      Finset.mem_subtype.mpr
        (Multiset.mem_toFinset.mpr (partMult_pos_iff.mp (Nat.pos_of_ne_zero hi)))

/-- Explicit definition of `partOddMonomial`. -/
theorem partOddMonomial_def {N : ℕ} (X : Nat.Partition N) :
    partOddMonomial X =
      Finsupp.onFinset (X.parts.toFinset.subtype fun n ↦ 3 ≤ n ∧ Odd n)
        (fun i ↦ partMult X i.1) fun _ hi ↦
          Finset.mem_subtype.mpr
            (Multiset.mem_toFinset.mpr (partMult_pos_iff.mp (Nat.pos_of_ne_zero hi))) := by
  rfl

/-- Evaluation of `partOddMonomial X` at an odd index $i \ge 3$. -/
@[simp]
theorem partOddMonomial_apply {N : ℕ} (X : Nat.Partition N) (i : OddZetaIdx) :
    partOddMonomial X i = partMult X i.1 :=
  Finsupp.onFinset_apply

/-- On $\mathcal{P}\mathcal{O}_3(N)$, the map `X ↦ partOddMonomial X` is injective. -/
theorem partOddMonomial_injOn_odd {N : ℕ} :
    Set.InjOn (partOddMonomial (N := N)) (partOddGe 3 N : Set (Nat.Partition N)) := by
  intro X hX Y hY hEq
  rw [Finset.mem_coe, mem_partOddGe_iff] at hX hY
  ext n
  by_cases hn : 3 ≤ n ∧ Odd n
  · have h1 := congrArg (fun f : OddZetaIdx →₀ ℕ ↦ f ⟨n, hn⟩) hEq
    simpa [partOddMonomial_apply, partMult_def] using h1
  · have hnx : n ∉ X.parts := fun hx ↦ hn ⟨hX.1 n hx, hX.2 n hx⟩
    have hny : n ∉ Y.parts := fun hy ↦ hn ⟨hY.1 n hy, hY.2 n hy⟩
    rw [Multiset.count_eq_zero_of_notMem hnx, Multiset.count_eq_zero_of_notMem hny]

/-- The formal monomial in $\mathbb{Q}(\pi)[Z_3, Z_5, \dots]$ corresponding to a partition $X$,
with coefficient `partEvenZetaFactor X` and exponents `partOddMonomial X`. -/
noncomputable def formalPartProd {N : ℕ} (X : Nat.Partition N) : FormalZetaPoly :=
  MvPolynomial.monomial (partOddMonomial X) (partEvenZetaFactor X)

/-- Explicit definition of `formalPartProd`. -/
theorem formalPartProd_def {N : ℕ} (X : Nat.Partition N) :
    formalPartProd X = MvPolynomial.monomial (partOddMonomial X) (partEvenZetaFactor X) := by
  rfl

/-- When all parts of $X$ are odd, `formalPartProd X` is a monic monomial. -/
@[simp]
theorem formalPartProd_of_odd {N : ℕ} {X : Nat.Partition N} (hodd : ∀ n ∈ X.parts, Odd n) :
    formalPartProd X = MvPolynomial.monomial (partOddMonomial X) 1 := by
  rw [formalPartProd_def, partEvenZetaFactor_eq_one_of_odd hodd]

/-- The formal partition representation of $Lz(a, b)$ in $\mathbb{Q}(\pi)[Z_3, Z_5, \dots]$
expressed via partition coefficients and formal odd-zeta monomials. -/
noncomputable def formalNielsenLz (a b : ℕ) : FormalZetaPoly :=
  ∑ X ∈ partGe 2 (a + b), ((partitionCoeff b X : ℚ) : QPi) • formalPartProd X

/-- Explicit sum definition of `formalNielsenLz`. -/
theorem formalNielsenLz_def (a b : ℕ) :
    formalNielsenLz a b =
      ∑ X ∈ partGe 2 (a + b), ((partitionCoeff b X : ℚ) : QPi) • formalPartProd X := by rfl

private noncomputable def formalNielsenLzOf (n b : ℕ) : FormalZetaPoly :=
  ∑ X ∈ partGe 2 n, ((partitionCoeff b X : ℚ) : QPi) • formalPartProd X

private lemma formalNielsenLzOf_symm {n a b : ℕ} (hab : a + b = n) :
    formalNielsenLzOf n b = formalNielsenLzOf n a := by
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [partitionCoeff_def, partitionCoeff_def]
  have hbn : b ≤ n := by omega
  have hna : n - b = a := by omega
  have hbinom : partBinomCoeff b X = partBinomCoeff a X := by
    simpa [hna] using partBinomCoeff_symm (b := b) (N := n) (X := X) hbn
  rw [hbinom]

/-- Symmetry `formalNielsenLz a b = formalNielsenLz b a`. -/
theorem formalNielsenLz_symm (a b : ℕ) :
    formalNielsenLz a b = formalNielsenLz b a := by
  change formalNielsenLzOf (a + b) b = formalNielsenLzOf (b + a) a
  rw [formalNielsenLzOf_symm rfl, add_comm a b]

/-- Evaluation $\mathbb{Q}(\pi)$-algebra homomorphism sending $Z_n$ ($n \ge 3$ odd) to
$\mathrm{Re}\,\zeta(n) \in \mathbb{R}$. -/
noncomputable def evalOddZeta : FormalZetaPoly →ₐ[QPi] ℝ :=
  MvPolynomial.aeval fun i : OddZetaIdx ↦ (riemannZeta (i.1 : ℂ)).re

/-- Explicit definition of `evalOddZeta`. -/
theorem evalOddZeta_def :
    evalOddZeta =
      MvPolynomial.aeval (R := QPi) fun i : OddZetaIdx ↦ (riemannZeta (i.1 : ℂ)).re := by
  rfl

private lemma prod_partOddMonomial_eq_range {N M : ℕ} (hNM : N ≤ M) (X : Nat.Partition N)
    {R : Type*} [CommMonoid R] (f : ℕ → ℕ → R) (hf0 : ∀ n, f n 0 = 1) :
    (partOddMonomial X).prod (fun i k ↦ f i.1 k) =
      ∏ n ∈ Finset.range (M + 1), if 3 ≤ n ∧ Odd n then f n (partMult X n) else 1 := by
  classical
  let S : Finset OddZetaIdx := (Finset.range (M + 1)).subtype fun n ↦ 3 ≤ n ∧ Odd n
  have hsub : (partOddMonomial X).support ⊆ S := by
    intro i hi
    rw [Finsupp.mem_support_iff, partOddMonomial_apply] at hi
    have hmem : i.1 ∈ X.parts := partMult_pos_iff.mp (Nat.pos_of_ne_zero hi)
    have hle : i.1 ≤ M := (Nat.Partition.le_of_mem_parts hmem).trans hNM
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega))
  rw [Finsupp.prod]
  have h1 : (∏ i ∈ (partOddMonomial X).support, f i.1 (partOddMonomial X i)) =
      ∏ i ∈ S, f i.1 (partOddMonomial X i) := by
    refine Finset.prod_subset hsub fun i _ hi' ↦ ?_
    rw [Finsupp.notMem_support_iff] at hi'
    rw [hi', hf0]
  rw [h1]
  have h2 : (∏ i ∈ S, f i.1 (partOddMonomial X i)) =
      ∏ n ∈ (Finset.range (M + 1)).filter (fun n ↦ 3 ≤ n ∧ Odd n), f n (partMult X n) := by
    have heq : (∏ i ∈ S, f i.1 (partOddMonomial X i)) =
        ∏ i ∈ (Finset.range (M + 1)).subtype (fun n ↦ 3 ≤ n ∧ Odd n),
          f i.1 (partMult X i.1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [partOddMonomial_apply]
    rw [heq, Finset.prod_subtype_eq_prod_filter (fun n ↦ f n (partMult X n))]
  rw [h2, Finset.prod_filter]

/-- Evaluating `formalPartProd X` at odd zeta values yields `partZetaProd X` whenever
$X \in \mathcal{P}_2(N)$. -/
theorem evalOddZeta_formalPartProd {N : ℕ} {X : Nat.Partition N} (hX : X ∈ partGe 2 N) :
    evalOddZeta (formalPartProd X) = partZetaProd X := by
  rw [formalPartProd_def, evalOddZeta_def, MvPolynomial.aeval_monomial]
  have hcoe : algebraMap QPi ℝ (partEvenZetaFactor X) = (partEvenZetaFactor X : ℝ) := rfl
  rw [hcoe, coe_partEvenZetaFactor_eq_prod_range le_rfl X,
    prod_partOddMonomial_eq_range le_rfl X (fun n k ↦ (riemannZeta (n : ℂ)).re ^ k)
      (fun _ ↦ pow_zero _),
    ← Finset.prod_mul_distrib, partZetaProd_eq_prod_range le_rfl X]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ X.parts
  · have h2 : 2 ≤ n := mem_partGe_iff.mp hX n hn
    rcases Nat.even_or_odd n with hev | hodd
    · have ho : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
      simp [h2, hev, ho]
    · have he : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      have h3 : 3 ≤ n := by
        by_contra hlt; have hn2 : n = 2 := by omega
        subst hn2; exact he (by decide)
      simp [h3, hodd, he]
  · have h0 : partMult X n = 0 := by rw [partMult_def, Multiset.count_eq_zero_of_notMem hn]
    rw [h0, pow_zero]
    split_ifs <;> simp

/-- Evaluating `formalNielsenLz a b` at odd zeta values yields `nielsenLz a b` for $a, b \ge 1$.
-/
theorem evalOddZeta_formalNielsenLz {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    evalOddZeta (formalNielsenLz a b) = nielsenLz a b := by
  rw [formalNielsenLz_def, map_sum, nielsenLz_eq_sum_partitionCoeff ha hb]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rw [map_smul, evalOddZeta_formalPartProd hX, partZetaProd_def]
  have hrat : ((((partitionCoeff b X : ℚ) : QPi) : ℝ)) = (partitionCoeff b X : ℝ) := by simp
  change ((((partitionCoeff b X : ℚ) : QPi) : ℝ)) * _ = _
  rw [hrat]

/-- The $\mathbb{Q}(\pi)$-subspace of `FormalZetaPoly` spanned by the formal partition
representations `formalNielsenLz a b` with $a, b \ge 1$ and $a + b \le N$. -/
noncomputable def formalLzSpan (N : ℕ) : Submodule QPi FormalZetaPoly :=
  Submodule.span QPi {p | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ p = formalNielsenLz a b}

/-- Explicit span definition of `formalLzSpan`. -/
theorem formalLzSpan_def (N : ℕ) :
    formalLzSpan N =
      Submodule.span QPi {p | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ p = formalNielsenLz a b} := by
  rfl

end FormalZetaRing

section WeightAndSplitting

/-- The zeta weight $\sum_{n \ge 3 \text{ odd}} n \, k_n$ of a formal odd-zeta monomial
exponent vector. -/
def oddMonomialWeight (m : OddZetaIdx →₀ ℕ) : ℕ :=
  m.sum fun i k ↦ i.1 * k

/-- Explicit definition of `oddMonomialWeight`. -/
theorem oddMonomialWeight_def (m : OddZetaIdx →₀ ℕ) :
    oddMonomialWeight m = m.sum fun i k ↦ i.1 * k := by rfl

private lemma sum_partOddMonomial_eq_range {N M : ℕ} (hNM : N ≤ M) (X : Nat.Partition N)
    {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (hf0 : ∀ n, f n 0 = 0) :
    (partOddMonomial X).sum (fun i k ↦ f i.1 k) =
      ∑ n ∈ Finset.range (M + 1), if 3 ≤ n ∧ Odd n then f n (partMult X n) else 0 := by
  classical
  let S : Finset OddZetaIdx := (Finset.range (M + 1)).subtype fun n ↦ 3 ≤ n ∧ Odd n
  have hsub : (partOddMonomial X).support ⊆ S := by
    intro i hi
    rw [Finsupp.mem_support_iff, partOddMonomial_apply] at hi
    have hmem : i.1 ∈ X.parts := partMult_pos_iff.mp (Nat.pos_of_ne_zero hi)
    have hle : i.1 ≤ M := (Nat.Partition.le_of_mem_parts hmem).trans hNM
    exact Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega))
  rw [Finsupp.sum]
  have h1 : (∑ i ∈ (partOddMonomial X).support, f i.1 (partOddMonomial X i)) =
      ∑ i ∈ S, f i.1 (partOddMonomial X i) := by
    refine Finset.sum_subset hsub fun i _ hi' ↦ ?_
    rw [Finsupp.notMem_support_iff] at hi'
    rw [hi', hf0]
  rw [h1]
  have h2 : (∑ i ∈ S, f i.1 (partOddMonomial X i)) =
      ∑ n ∈ (Finset.range (M + 1)).filter (fun n ↦ 3 ≤ n ∧ Odd n), f n (partMult X n) := by
    have heq : (∑ i ∈ S, f i.1 (partOddMonomial X i)) =
        ∑ i ∈ (Finset.range (M + 1)).subtype (fun n ↦ 3 ≤ n ∧ Odd n), f i.1 (partMult X i.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [partOddMonomial_apply]
    rw [heq, Finset.sum_subtype_eq_sum_filter (fun n ↦ f n (partMult X n))]
  rw [h2, Finset.sum_filter]

private lemma sum_range_mul_partMult {N : ℕ} (X : Nat.Partition N) :
    (∑ n ∈ Finset.range (N + 1), n * partMult X n) = N := by
  calc (∑ n ∈ Finset.range (N + 1), n * partMult X n)
      = ∑ n ∈ X.parts.toFinset, n * partMult X n := by
        refine (Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (by
          have := Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hn); omega))
          fun n _ hn' ↦ ?_).symm
        rw [Multiset.mem_toFinset] at hn'
        rw [partMult_def, Multiset.count_eq_zero_of_notMem hn', mul_zero]
    _ = ∑ ab ∈ partSupp X, ab.1 * ab.2 := (sum_partSupp_eq X (· * ·)).symm
    _ = N := sum_partSupp_mul_eq X

private lemma sum_range_partMult {N : ℕ} (X : Nat.Partition N) :
    (∑ n ∈ Finset.range (N + 1), partMult X n) = partNorm X := by
  calc (∑ n ∈ Finset.range (N + 1), partMult X n)
      = ∑ n ∈ X.parts.toFinset, partMult X n := by
        refine (Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (by
          have := Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hn); omega))
          fun n _ hn' ↦ ?_).symm
        rw [Multiset.mem_toFinset] at hn'
        rw [partMult_def, Multiset.count_eq_zero_of_notMem hn']
    _ = ∑ ab ∈ partSupp X, ab.2 := (sum_partSupp_eq X (fun _ b ↦ b)).symm
    _ = partNorm X := sum_partSupp_snd_eq X

/-- The odd zeta weight of `partOddMonomial X` is at most $N$. -/
theorem oddMonomialWeight_partOddMonomial_le {N : ℕ} (X : Nat.Partition N) :
    oddMonomialWeight (partOddMonomial X) ≤ N := by
  rw [oddMonomialWeight_def, sum_partOddMonomial_eq_range le_rfl X (· * ·) (fun _ ↦ mul_zero _)]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans_eq (sum_range_mul_partMult X)
  split_ifs <;> omega

/-- For an odd partition $X \in \mathcal{P}\mathcal{O}_3(N)$, the odd zeta weight of
`partOddMonomial X` equals $N$. -/
theorem oddMonomialWeight_partOddMonomial_eq {N : ℕ} {X : Nat.Partition N}
    (hX : X ∈ partOddGe 3 N) : oddMonomialWeight (partOddMonomial X) = N := by
  rw [oddMonomialWeight_def, sum_partOddMonomial_eq_range le_rfl X (· * ·) (fun _ ↦ mul_zero _)]
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (sum_range_mul_partMult X)
  by_cases hn : n ∈ X.parts
  · have hmem := mem_partOddGe_iff.mp hX
    rw [ite_eq_left_iff]
    exact fun hnot ↦ absurd ⟨hmem.1 n hn, hmem.2 n hn⟩ hnot
  · rw [partMult_def, Multiset.count_eq_zero_of_notMem hn, mul_zero]
    split_ifs <;> rfl

/-- The monomial degree of `partOddMonomial X` is at most `partNorm X`. -/
theorem degree_partOddMonomial_le {N : ℕ} (X : Nat.Partition N) :
    (partOddMonomial X).degree ≤ partNorm X := by
  rw [Finsupp.degree_apply]
  change (partOddMonomial X).sum (fun _ k ↦ k) ≤ partNorm X
  rw [sum_partOddMonomial_eq_range le_rfl X (fun _ k ↦ k) (fun _ ↦ rfl)]
  refine (Finset.sum_le_sum fun n _ ↦ ?_).trans_eq (sum_range_partMult X)
  split_ifs <;> omega

/-- For $X \in \mathcal{P}\mathcal{O}_3(N)$, `(partOddMonomial X).degree = partNorm X`. -/
theorem degree_partOddMonomial_eq {N : ℕ} {X : Nat.Partition N} (hX : X ∈ partOddGe 3 N) :
    (partOddMonomial X).degree = partNorm X := by
  rw [Finsupp.degree_apply]
  change (partOddMonomial X).sum (fun _ k ↦ k) = partNorm X
  rw [sum_partOddMonomial_eq_range le_rfl X (fun _ k ↦ k) (fun _ ↦ rfl)]
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (sum_range_partMult X)
  by_cases hn : n ∈ X.parts
  · have hmem := mem_partOddGe_iff.mp hX
    rw [ite_eq_left_iff]
    exact fun hnot ↦ absurd ⟨hmem.1 n hn, hmem.2 n hn⟩ hnot
  · rw [partMult_def, Multiset.count_eq_zero_of_notMem hn]
    split_ifs <;> rfl

/-- Every partition $X \in \mathcal{P}_2(N)$ decomposes as an even subpartition $X_1 \in
\mathcal{P}\mathcal{E}_2(N_1)$ plus an odd subpartition $X_2 \in \mathcal{P}\mathcal{O}_3(N_2)$
with $N_1 + N_2 = N$. -/
theorem exists_even_odd_split {N : ℕ} {X : Nat.Partition N} (hX : X ∈ partGe 2 N) :
    ∃ N₁ N₂ : ℕ, ∃ X₁ ∈ partEvenGe 2 N₁, ∃ X₂ ∈ partOddGe 3 N₂,
      N₁ + N₂ = N ∧ X.parts = X₁.parts + X₂.parts := by
  classical
  let p₁ : Multiset ℕ := X.parts.filter Even
  let p₂ : Multiset ℕ := X.parts.filter fun n ↦ ¬ Even n
  let X₁ : Nat.Partition p₁.sum := ⟨p₁, fun hm ↦ X.parts_pos (Multiset.mem_of_mem_filter hm), rfl⟩
  let X₂ : Nat.Partition p₂.sum := ⟨p₂, fun hm ↦ X.parts_pos (Multiset.mem_of_mem_filter hm), rfl⟩
  have hsum : p₁.sum + p₂.sum = N := by
    rw [← Multiset.sum_add, Multiset.filter_add_not, X.parts_sum]
  have hX₁ : X₁ ∈ partEvenGe 2 p₁.sum := by
    rw [mem_partEvenGe_iff]
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp only [X₁] at hn; exact mem_partGe_iff.mp hX n (Multiset.mem_of_mem_filter hn)
    · dsimp only [X₁] at hn; exact (Multiset.mem_filter.mp hn).2
  have hX₂ : X₂ ∈ partOddGe 3 p₂.sum := by
    rw [mem_partOddGe_iff]
    refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp only [X₂] at hn
      have h2 := mem_partGe_iff.mp hX n (Multiset.mem_of_mem_filter hn)
      have hne : ¬ Even n := (Multiset.mem_filter.mp hn).2
      by_contra hlt; have hn2 : n = 2 := by omega
      subst hn2; exact hne (by decide)
    · dsimp only [X₂] at hn; exact Nat.not_even_iff_odd.mp (Multiset.mem_filter.mp hn).2
  exact ⟨p₁.sum, p₂.sum, X₁, hX₁, X₂, hX₂, hsum, (Multiset.filter_add_not Even X.parts).symm⟩

/-- Even-odd splitting of `formalPartProd`: when $X = X_1 + X_2$ with $X_1$ even and $X_2$ odd,
`formalPartProd X` is a nonzero $\mathbb{Q}(\pi)$-scalar multiple of `formalPartProd X₂`. -/
theorem formalPartProd_eq_smul_of_split {N N₁ N₂ : ℕ} {X : Nat.Partition N}
    {X₁ : Nat.Partition N₁} {X₂ : Nat.Partition N₂}
    (hparts : X.parts = X₁.parts + X₂.parts)
    (hX₁ : X₁ ∈ partEvenGe 2 N₁) (hX₂ : X₂ ∈ partOddGe 3 N₂) :
    formalPartProd X = partEvenZetaFactor X₁ • formalPartProd X₂ := by
  have hN₁ : N₁ ≤ N := by
    have := congrArg Multiset.sum hparts
    rw [X.parts_sum, Multiset.sum_add, X₁.parts_sum, X₂.parts_sum] at this; omega
  have hN₂ : N₂ ≤ N := by
    have := congrArg Multiset.sum hparts
    rw [X.parts_sum, Multiset.sum_add, X₁.parts_sum, X₂.parts_sum] at this; omega
  have hmono : partOddMonomial X = partOddMonomial X₂ := by
    ext i
    rw [partOddMonomial_apply, partOddMonomial_apply, partMult_def, partMult_def, hparts,
      Multiset.count_add]
    have h0 : X₁.parts.count i.1 = 0 := Multiset.count_eq_zero.mpr fun hmem ↦
      Nat.not_even_iff_odd.mpr i.2.2 ((mem_partEvenGe_iff.mp hX₁).2 i.1 hmem)
    rw [h0, zero_add]
  have hev : partEvenZetaFactor X = partEvenZetaFactor X₁ := by
    rw [partEvenZetaFactor_eq_prod_range le_rfl X, partEvenZetaFactor_eq_prod_range hN₁ X₁]
    have hX₂_one : (∏ n ∈ Finset.range (N + 1), evenZetaPow n (partMult X₂ n)) = 1 := by
      rw [← partEvenZetaFactor_eq_prod_range hN₂ X₂]
      exact partEvenZetaFactor_eq_one_of_odd (mem_partOddGe_iff.mp hX₂).2
    calc (∏ n ∈ Finset.range (N + 1), evenZetaPow n (partMult X n))
        = ∏ n ∈ Finset.range (N + 1), evenZetaPow n (partMult X₁ n + partMult X₂ n) := by
          refine Finset.prod_congr rfl fun n _ ↦ ?_
          rw [partMult_def, partMult_def, partMult_def, hparts, Multiset.count_add]
      _ = (∏ n ∈ Finset.range (N + 1), evenZetaPow n (partMult X₁ n)) *
            (∏ n ∈ Finset.range (N + 1), evenZetaPow n (partMult X₂ n)) := by
          simp_rw [evenZetaPow_add, Finset.prod_mul_distrib]
      _ = ∏ n ∈ Finset.range (N + 1), evenZetaPow n (partMult X₁ n) := by rw [hX₂_one, mul_one]
  rw [formalPartProd_def, formalPartProd_of_odd (mem_partOddGe_iff.mp hX₂).2,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, hmono, hev]

/-- When $X = X_1 + X_2$ with $X_1$ even and $X_2$ odd, `formalPartProd X` belongs to
`formalLzSpan M` if and only if `formalPartProd X₂` does. -/
theorem formalPartProd_mem_formalLzSpan_iff_of_split {M N N₁ N₂ : ℕ} {X : Nat.Partition N}
    {X₁ : Nat.Partition N₁} {X₂ : Nat.Partition N₂}
    (hparts : X.parts = X₁.parts + X₂.parts)
    (hX₁ : X₁ ∈ partEvenGe 2 N₁) (hX₂ : X₂ ∈ partOddGe 3 N₂) :
    formalPartProd X ∈ formalLzSpan M ↔ formalPartProd X₂ ∈ formalLzSpan M := by
  rw [formalPartProd_eq_smul_of_split hparts hX₁ hX₂]
  exact (formalLzSpan M).smul_mem_iff (partEvenZetaFactor_ne_zero X₁)

/-- When $X = X_1 + X_2$ with $X_1 \in \mathcal{P}\mathcal{E}_2(N_1)$, `partZetaProd X` splits
as `(partEvenZetaFactor X₁ : ℝ) * partZetaProd X₂`. -/
theorem partZetaProd_eq_mul_of_split {N N₁ N₂ : ℕ} {X : Nat.Partition N}
    {X₁ : Nat.Partition N₁} {X₂ : Nat.Partition N₂}
    (hparts : X.parts = X₁.parts + X₂.parts) (hX₁ : X₁ ∈ partEvenGe 2 N₁) :
    partZetaProd X = (partEvenZetaFactor X₁ : ℝ) * partZetaProd X₂ := by
  have hN₁ : N₁ ≤ N := by
    have := congrArg Multiset.sum hparts
    rw [X.parts_sum, Multiset.sum_add, X₁.parts_sum, X₂.parts_sum] at this; omega
  have hN₂ : N₂ ≤ N := by
    have := congrArg Multiset.sum hparts
    rw [X.parts_sum, Multiset.sum_add, X₁.parts_sum, X₂.parts_sum] at this; omega
  have hZ₁ : partZetaProd X₁ = (partEvenZetaFactor X₁ : ℝ) := by
    rw [partZetaProd_eq_prod_range hN₁ X₁, coe_partEvenZetaFactor_eq_prod_range hN₁ X₁]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    by_cases hn : n ∈ X₁.parts
    · simp [(mem_partEvenGe_iff.mp hX₁).1 n hn, (mem_partEvenGe_iff.mp hX₁).2 n hn]
    · rw [partMult_def, Multiset.count_eq_zero_of_notMem hn, pow_zero]
      split_ifs <;> rfl
  rw [← hZ₁, partZetaProd_eq_prod_range le_rfl X, partZetaProd_eq_prod_range hN₁ X₁,
    partZetaProd_eq_prod_range hN₂ X₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [partMult_def, partMult_def, partMult_def, hparts, Multiset.count_add, pow_add]

end WeightAndSplitting

section TargetSetAndCounting

/-- The odd target set $T(N)$ consisting of partitions in $\mathcal{P}\mathcal{O}_3(N)$ with
at least $2$ parts. -/
def oddTargetSet (N : ℕ) : Finset (Nat.Partition N) :=
  (partOddGe 3 N).filter fun X ↦ 2 ≤ partNorm X

/-- Explicit definition of `oddTargetSet`. -/
theorem oddTargetSet_def (N : ℕ) :
    oddTargetSet N = (partOddGe 3 N).filter fun X ↦ 2 ≤ partNorm X := by rfl

/-- Membership characterization for `oddTargetSet N`. -/
@[simp, grind =]
theorem mem_oddTargetSet_iff {N : ℕ} {X : Nat.Partition N} :
    X ∈ oddTargetSet N ↔ X ∈ partOddGe 3 N ∧ 2 ≤ partNorm X := by
  rw [oddTargetSet_def, Finset.mem_filter]

/-- For odd $N = 2M + 1$, $T(N)$ decomposes as
$\bigsqcup_{t \ge 1} \mathcal{P}\mathcal{O}_3^{2t+1}(N)$. -/
theorem mem_oddTargetSet_odd_iff {M : ℕ} {X : Nat.Partition (2 * M + 1)} :
    X ∈ oddTargetSet (2 * M + 1) ↔
      ∃ t : ℕ, 1 ≤ t ∧ X ∈ partOddGeCard 3 (2 * t + 1) (2 * M + 1) := by
  constructor
  · intro hX
    rw [mem_oddTargetSet_iff, mem_partOddGe_iff] at hX
    rcases Nat.even_or_odd (partNorm X) with hev | hodd
    · have hmem : X ∈ partOddGeCard 3 (partNorm X) (2 * M + 1) :=
        mem_partOddGeCard_iff.mpr ⟨hX.1.1, rfl, hX.1.2⟩
      rw [partOddGeCard_eq_empty_of_odd_even (odd_two_mul_add_one M) hev] at hmem
      simp at hmem
    · obtain ⟨t, ht⟩ := hodd
      exact ⟨t, by omega, mem_partOddGeCard_iff.mpr ⟨hX.1.1, ht, hX.1.2⟩⟩
  · rintro ⟨t, ht, hX⟩
    rw [mem_partOddGeCard_iff] at hX
    exact mem_oddTargetSet_iff.mpr ⟨mem_partOddGe_iff.mpr ⟨hX.1, hX.2.2⟩, by omega⟩

/-- For even $N = 2M$ with $M \ge 1$, every partition in $\mathcal{P}\mathcal{O}_3(2M)$ has at
least $2$ parts, so $T(2M) = \mathcal{P}\mathcal{O}_3(2M)$. -/
theorem oddTargetSet_even_eq_partOddGe {M : ℕ} (hM : 1 ≤ M) :
    oddTargetSet (2 * M) = partOddGe 3 (2 * M) := by
  ext X
  rw [mem_oddTargetSet_iff]
  refine ⟨And.left, fun hX ↦ ⟨hX, ?_⟩⟩
  rw [mem_partOddGe_iff] at hX
  rcases Nat.even_or_odd (partNorm X) with ⟨t, ht⟩ | hodd
  · have ht0 : t ≠ 0 := by
      intro h0
      have hparts0 : X.parts = 0 := Multiset.card_eq_zero.mp (by rw [← partNorm_def, ht, h0])
      have hsum := X.parts_sum
      rw [hparts0, Multiset.sum_zero] at hsum; omega
    omega
  · have hmem : X ∈ partOddGeCard 3 (partNorm X) (2 * M) :=
      mem_partOddGeCard_iff.mpr ⟨hX.1, rfl, hX.2⟩
    rw [partOddGeCard_eq_empty_of_even_odd (even_two_mul M) hodd] at hmem
    simp at hmem

/-- For even $N = 2M$, $T(N)$ decomposes as
$\bigsqcup_{t \ge 1} \mathcal{P}\mathcal{O}_3^{2t}(N)$. -/
theorem mem_oddTargetSet_even_iff {M : ℕ} {X : Nat.Partition (2 * M)} :
    X ∈ oddTargetSet (2 * M) ↔
      ∃ t : ℕ, 1 ≤ t ∧ X ∈ partOddGeCard 3 (2 * t) (2 * M) := by
  constructor
  · intro hX
    rw [mem_oddTargetSet_iff, mem_partOddGe_iff] at hX
    rcases Nat.even_or_odd (partNorm X) with ⟨t, ht⟩ | hodd
    · exact ⟨t, by omega, mem_partOddGeCard_iff.mpr ⟨hX.1.1, by rw [ht, two_mul], hX.1.2⟩⟩
    · have hmem : X ∈ partOddGeCard 3 (partNorm X) (2 * M) :=
        mem_partOddGeCard_iff.mpr ⟨hX.1.1, rfl, hX.1.2⟩
      rw [partOddGeCard_eq_empty_of_even_odd (even_two_mul M) hodd] at hmem
      simp at hmem
  · rintro ⟨t, ht, hX⟩
    rw [mem_partOddGeCard_iff] at hX
    exact mem_oddTargetSet_iff.mpr ⟨mem_partOddGe_iff.mpr ⟨hX.1, hX.2.2⟩, by omega⟩

private def mkPart (N : ℕ) (l : List ℕ) (hpos : ∀ n ∈ l, 0 < n) (hsum : l.sum = N) :
    Nat.Partition N where
  parts := (l : Multiset ℕ)
  parts_pos hn := hpos _ (Multiset.mem_coe.mp hn)
  parts_sum := by simpa using hsum

private lemma mkPart_mem_oddTargetSet {N : ℕ} {l : List ℕ} {hpos : ∀ n ∈ l, 0 < n}
    {hsum : l.sum = N} (hl3 : ∀ n ∈ l, 3 ≤ n) (hl_odd : ∀ n ∈ l, Odd n) (hlen : 2 ≤ l.length) :
    mkPart N l hpos hsum ∈ oddTargetSet N := by
  rw [mem_oddTargetSet_iff, mem_partOddGe_iff]
  exact ⟨⟨fun _ hn ↦ hl3 _ (Multiset.mem_coe.mp hn),
    fun _ hn ↦ hl_odd _ (Multiset.mem_coe.mp hn)⟩, by simpa [mkPart, partNorm_def] using hlen⟩

private lemma pair_multiset_eq_false {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < a₂) (h2 : a₂ ≤ b₂)
    (h : (↑[a₁, b₁] : Multiset ℕ) = ↑[a₂, b₂]) : False := by
  have hmem : a₁ ∈ (↑[a₂, b₂] : Multiset ℕ) := by rw [← h]; simp
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
  omega

private lemma count_three_singleton {a : ℕ} (ha : a ≠ 3) : ([a] : List ℕ).count 3 = 0 := by
  simp [ha]

private def oddThreeA (M : ℕ) (j : Fin ((M - 2) / 2)) : Nat.Partition (2 * M + 1) :=
  have hj : 2 * j.1 + 4 ≤ M := by have := j.isLt; omega
  mkPart (2 * M + 1) [3, 2 * j.1 + 3, 2 * M - 2 * j.1 - 5] (fun _ hn ↦ by simp at hn; omega)
    (by simp; omega)

private def oddThreeB (M : ℕ) (j : Fin ((M - 5) / 2)) : Nat.Partition (2 * M + 1) :=
  have hj : 2 * j.1 + 7 ≤ M := by have := j.isLt; omega
  mkPart (2 * M + 1) [5, 2 * j.1 + 5, 2 * M - 2 * j.1 - 9] (fun _ hn ↦ by simp at hn; omega)
    (by simp; omega)

private def oddFiveC (M : ℕ) (hM : 10 ≤ M) (k : Fin 3) : Nat.Partition (2 * M + 1) :=
  match k with
  | ⟨0, _⟩ => mkPart (2 * M + 1) [3, 3, 3, 3, 2 * M - 11] (fun _ hn ↦ by simp at hn; omega)
      (by simp; omega)
  | ⟨1, _⟩ => mkPart (2 * M + 1) [3, 3, 3, 5, 2 * M - 13] (fun _ hn ↦ by simp at hn; omega)
      (by simp; omega)
  | ⟨2, _⟩ => mkPart (2 * M + 1) [3, 3, 5, 5, 2 * M - 15] (fun _ hn ↦ by simp at hn; omega)
      (by simp; omega)

private def oddWitness (M : ℕ) (hM : 10 ≤ M) :
    Fin ((M - 2) / 2) ⊕ (Fin ((M - 5) / 2) ⊕ Fin 3) → Nat.Partition (2 * M + 1)
  | Sum.inl j => oddThreeA M j
  | Sum.inr (Sum.inl j) => oddThreeB M j
  | Sum.inr (Sum.inr k) => oddFiveC M hM k

private lemma oddWitness_mem {M : ℕ} (hM : 10 ≤ M)
    (x : Fin ((M - 2) / 2) ⊕ (Fin ((M - 5) / 2) ⊕ Fin 3)) :
    oddWitness M hM x ∈ oddTargetSet (2 * M + 1) := by
  rcases x with j | j | k
  · have hj : 2 * j.1 + 4 ≤ M := by have := j.isLt; omega
    dsimp only [oddWitness, oddThreeA]
    refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · decide
    · exact ⟨j.1 + 1, by omega⟩
    · exact ⟨M - j.1 - 3, by omega⟩
  · have hj : 2 * j.1 + 7 ≤ M := by have := j.isLt; omega
    dsimp only [oddWitness, oddThreeB]
    refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · decide
    · exact ⟨j.1 + 2, by omega⟩
    · exact ⟨M - j.1 - 5, by omega⟩
  · rcases k with ⟨k, hk⟩
    interval_cases k
    · dsimp only [oddWitness, oddFiveC]
      refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> first | decide | exact ⟨M - 6, by omega⟩
    · dsimp only [oddWitness, oddFiveC]
      refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> first | decide | exact ⟨M - 7, by omega⟩
    · dsimp only [oddWitness, oddFiveC]
      refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl <;> first | decide | exact ⟨M - 8, by omega⟩

private lemma oddWitness_inj {M : ℕ} (hM : 10 ≤ M) : Function.Injective (oddWitness M hM) := by
  have h11 : ([2 * M - 11] : List ℕ).count 3 = 0 := count_three_singleton (by omega)
  have h13 : ([2 * M - 13] : List ℕ).count 3 = 0 := count_three_singleton (by omega)
  have h15 : ([2 * M - 15] : List ℕ).count 3 = 0 := count_three_singleton (by omega)
  rintro (j₁ | j₁ | ⟨k₁, hk₁⟩) (j₂ | j₂ | ⟨k₂, hk₂⟩) hEq
  · refine congrArg Sum.inl (Fin.ext ?_)
    by_contra hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this j₂ j₁ hEq.symm (Ne.symm hne) (by omega)
    have hj₂ : 2 * j₂.1 + 4 ≤ M := by have := j₂.isLt; omega
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only [oddWitness, oddThreeA, mkPart] at hp
    exact pair_multiset_eq_false (by omega) (by omega) ((Multiset.cons_inj_right 3).mp hp)
  · exfalso
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only [oddWitness, oddThreeA, oddThreeB, mkPart] at hp
    have hmem : 3 ∈ (↑[5, 2 * j₂.1 + 5, 2 * M - 2 * j₂.1 - 9] : Multiset ℕ) := by
      rw [← hp]; simp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have := j₂.isLt; omega
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M + 1) ↦ X.parts.card) hEq
    interval_cases k₂ <;> simp [oddWitness, oddThreeA, oddFiveC, mkPart] at hc
  · exfalso
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only [oddWitness, oddThreeA, oddThreeB, mkPart] at hp
    have hmem : 3 ∈ (↑[5, 2 * j₁.1 + 5, 2 * M - 2 * j₁.1 - 9] : Multiset ℕ) := by
      rw [hp]; simp
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have := j₁.isLt; omega
  · refine congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ?_)
    by_contra hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this j₂ j₁ hEq.symm (Ne.symm hne) (by omega)
    have hj₂ : 2 * j₂.1 + 7 ≤ M := by have := j₂.isLt; omega
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only [oddWitness, oddThreeB, mkPart] at hp
    exact pair_multiset_eq_false (by omega) (by omega) ((Multiset.cons_inj_right 5).mp hp)
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M + 1) ↦ X.parts.card) hEq
    interval_cases k₂ <;> simp [oddWitness, oddThreeB, oddFiveC, mkPart] at hc
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M + 1) ↦ X.parts.card) hEq
    interval_cases k₁ <;> simp [oddWitness, oddThreeA, oddFiveC, mkPart] at hc
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M + 1) ↦ X.parts.card) hEq
    interval_cases k₁ <;> simp [oddWitness, oddThreeB, oddFiveC, mkPart] at hc
  · have hc := congrArg (fun X : Nat.Partition (2 * M + 1) ↦ X.parts.count 3) hEq
    interval_cases k₁ <;> interval_cases k₂ <;>
      simp [oddWitness, oddFiveC, mkPart, h11, h13, h15] at hc <;> rfl

/-- For every $M \ge 10$, $|T(2M + 1)| > M - 2$. -/
theorem card_oddTargetSet_odd_gt {M : ℕ} (hM : 10 ≤ M) :
    M - 2 < (oddTargetSet (2 * M + 1)).card := by
  let S := Finset.univ.image (oddWitness M hM)
  have hsub : S ⊆ oddTargetSet (2 * M + 1) := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨x, _, rfl⟩
    exact oddWitness_mem hM x
  have hcard : S.card = (M - 2) / 2 + ((M - 5) / 2 + 3) := by
    rw [Finset.card_image_of_injective _ (oddWitness_inj hM), Finset.card_univ, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hle : S.card ≤ (oddTargetSet (2 * M + 1)).card := Finset.card_le_card hsub
  omega

private def evenPair (M : ℕ) (j : Fin ((M - 1) / 2)) : Nat.Partition (2 * M) :=
  have hj : 2 * j.1 + 3 ≤ M := by have := j.isLt; omega
  mkPart (2 * M) [2 * j.1 + 3, 2 * M - 2 * j.1 - 3] (fun _ hn ↦ by simp at hn; omega)
    (by simp; omega)

private def evenFourB (M : ℕ) (hM : 10 ≤ M) (j : Fin ((M - 4) / 2)) : Nat.Partition (2 * M) :=
  have hj : 2 * j.1 + 6 ≤ M := by have := j.isLt; omega
  mkPart (2 * M) [3, 3, 2 * j.1 + 3, 2 * M - 2 * j.1 - 9] (fun _ hn ↦ by simp at hn; omega)
    (by simp; omega)

private def evenExtraC (M : ℕ) (hM : 10 ≤ M) (k : Fin 3) : Nat.Partition (2 * M) :=
  match k with
  | ⟨0, _⟩ => mkPart (2 * M) [3, 5, 5, 2 * M - 13] (fun _ hn ↦ by simp at hn; omega)
      (by simp; omega)
  | ⟨1, _⟩ => mkPart (2 * M) [5, 5, 5, 2 * M - 15] (fun _ hn ↦ by simp at hn; omega)
      (by simp; omega)
  | ⟨2, _⟩ => mkPart (2 * M) [3, 3, 3, 3, 3, 2 * M - 15] (fun _ hn ↦ by simp at hn; omega)
      (by simp; omega)

private def evenWitness (M : ℕ) (hM : 10 ≤ M) :
    Fin ((M - 1) / 2) ⊕ (Fin ((M - 4) / 2) ⊕ Fin 3) → Nat.Partition (2 * M)
  | Sum.inl j => evenPair M j
  | Sum.inr (Sum.inl j) => evenFourB M hM j
  | Sum.inr (Sum.inr k) => evenExtraC M hM k

private lemma evenWitness_mem {M : ℕ} (hM : 10 ≤ M)
    (x : Fin ((M - 1) / 2) ⊕ (Fin ((M - 4) / 2) ⊕ Fin 3)) :
    evenWitness M hM x ∈ oddTargetSet (2 * M) := by
  rcases x with j | j | k
  · have hj : 2 * j.1 + 3 ≤ M := by have := j.isLt; omega
    dsimp only [evenWitness, evenPair]
    refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · exact ⟨j.1 + 1, by omega⟩
    · exact ⟨M - j.1 - 2, by omega⟩
  · have hj : 2 * j.1 + 6 ≤ M := by have := j.isLt; omega
    dsimp only [evenWitness, evenFourB]
    refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact ⟨j.1 + 1, by omega⟩
    · exact ⟨M - j.1 - 5, by omega⟩
  · rcases k with ⟨k, hk⟩
    interval_cases k
    · dsimp only [evenWitness, evenExtraC]
      refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> first | decide | exact ⟨M - 7, by omega⟩
    · dsimp only [evenWitness, evenExtraC]
      refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> first | decide | exact ⟨M - 8, by omega⟩
    · dsimp only [evenWitness, evenExtraC]
      refine mkPart_mem_oddTargetSet (fun _ hn ↦ by simp at hn; omega) (fun n hn ↦ ?_) (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | exact ⟨M - 8, by omega⟩

private lemma evenWitness_inj {M : ℕ} (hM : 10 ≤ M) : Function.Injective (evenWitness M hM) := by
  have h13 : ([2 * M - 13] : List ℕ).count 3 = 0 := count_three_singleton (by omega)
  have h15 : ([2 * M - 15] : List ℕ).count 3 = 0 := count_three_singleton (by omega)
  rintro (j₁ | j₁ | ⟨k₁, hk₁⟩) (j₂ | j₂ | ⟨k₂, hk₂⟩) hEq
  · refine congrArg Sum.inl (Fin.ext ?_)
    by_contra hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this j₂ j₁ hEq.symm (Ne.symm hne) (by omega)
    have hj₂ : 2 * j₂.1 + 3 ≤ M := by have := j₂.isLt; omega
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only [evenWitness, evenPair, mkPart] at hp
    exact pair_multiset_eq_false (by omega) (by omega) hp
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.card) hEq
    simp [evenWitness, evenPair, evenFourB, mkPart] at hc
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.card) hEq
    interval_cases k₂ <;> simp [evenWitness, evenPair, evenExtraC, mkPart] at hc
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.card) hEq
    simp [evenWitness, evenPair, evenFourB, mkPart] at hc
  · refine congrArg (Sum.inr ∘ Sum.inl) (Fin.ext ?_)
    by_contra hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · exact this j₂ j₁ hEq.symm (Ne.symm hne) (by omega)
    have hj₂ : 2 * j₂.1 + 6 ≤ M := by have := j₂.isLt; omega
    have hp := congrArg Nat.Partition.parts hEq
    dsimp only [evenWitness, evenFourB, mkPart] at hp
    have hp₁ : (↑[3, 2 * j₁.1 + 3, 2 * M - 2 * j₁.1 - 9] : Multiset ℕ) =
        ↑[3, 2 * j₂.1 + 3, 2 * M - 2 * j₂.1 - 9] := (Multiset.cons_inj_right 3).mp hp
    exact pair_multiset_eq_false (by omega) (by omega) ((Multiset.cons_inj_right 3).mp hp₁)
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.card) hEq
    have hc3 := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.count 3) hEq
    interval_cases k₂ <;>
      simp [evenWitness, evenFourB, evenExtraC, mkPart, h13, h15] at hc hc3
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.card) hEq
    interval_cases k₁ <;> simp [evenWitness, evenPair, evenExtraC, mkPart] at hc
  · exfalso
    have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.card) hEq
    have hc3 := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.count 3) hEq
    interval_cases k₁ <;>
      simp [evenWitness, evenFourB, evenExtraC, mkPart, h13, h15] at hc hc3
  · have hc := congrArg (fun X : Nat.Partition (2 * M) ↦ X.parts.count 3) hEq
    interval_cases k₁ <;> interval_cases k₂ <;>
      simp [evenWitness, evenExtraC, mkPart, h13, h15] at hc <;> rfl

/-- For every $M \ge 10$, $|T(2M)| > M - 1$. -/
theorem card_oddTargetSet_even_gt {M : ℕ} (hM : 10 ≤ M) :
    M - 1 < (oddTargetSet (2 * M)).card := by
  let S := Finset.univ.image (evenWitness M hM)
  have hsub : S ⊆ oddTargetSet (2 * M) := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨x, _, rfl⟩
    exact evenWitness_mem hM x
  have hcard : S.card = (M - 1) / 2 + ((M - 4) / 2 + 3) := by
    rw [Finset.card_image_of_injective _ (evenWitness_inj hM), Finset.card_univ, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have hle : S.card ≤ (oddTargetSet (2 * M)).card := Finset.card_le_card hsub
  omega

end TargetSetAndCounting

section ObstructionTheorem

/-- The $\mathbb{Q}(\pi)$-linear projection extracting the coefficients of the odd-zeta
monomials indexed by `oddTargetSet N`. -/
noncomputable def projOddTarget (N : ℕ) : FormalZetaPoly →ₗ[QPi] (oddTargetSet N → QPi) where
  toFun p X := p.coeff (partOddMonomial X.1)
  map_add' p q := funext fun X ↦ by simp
  map_smul' c p := funext fun X ↦ MvPolynomial.coeff_smul (partOddMonomial X.1) c p

/-- Explicit function definition of `projOddTarget`. -/
theorem projOddTarget_def (N : ℕ) :
    ⇑(projOddTarget N) = fun (p : FormalZetaPoly) (X : oddTargetSet N) ↦
      p.coeff (partOddMonomial X.1) := by rfl

/-- Evaluating `projOddTarget N p` at `X : oddTargetSet N`. -/
@[simp]
theorem projOddTarget_apply (N : ℕ) (p : FormalZetaPoly) (X : oddTargetSet N) :
    projOddTarget N p X = p.coeff (partOddMonomial X.1) := by rfl

/-- On an odd target partition `X ∈ oddTargetSet N`, `projOddTarget N (formalPartProd X)` is the
standard basis vector `Pi.single ⟨X, hX⟩ 1`. -/
theorem projOddTarget_formalPartProd {N : ℕ} [DecidableEq (Nat.Partition N)]
    {X : Nat.Partition N} (hX : X ∈ oddTargetSet N) :
    projOddTarget N (formalPartProd X) = Pi.single ⟨X, hX⟩ 1 := by
  classical
  funext Y
  have hX_odd : X ∈ partOddGe 3 N := (mem_oddTargetSet_iff.mp hX).1
  have hY_odd : Y.1 ∈ partOddGe 3 N := (mem_oddTargetSet_iff.mp Y.2).1
  rw [projOddTarget_apply, formalPartProd_of_odd (mem_partOddGe_iff.mp hX_odd).2,
    MvPolynomial.coeff_monomial, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Subtype.ext (partOddMonomial_injOn_odd hX_odd hY_odd h1).symm) h2
  · exact absurd (congrArg (fun Z : oddTargetSet N ↦ partOddMonomial Z.1) h2.symm) h1
  · rfl

private lemma projOddTarget_formalNielsenLz_eq_zero_of {N a b : ℕ}
    (h : ∀ Y ∈ partGe 2 (a + b), partitionCoeff b Y ≠ 0 →
      ∀ X ∈ oddTargetSet N, partOddMonomial Y ≠ partOddMonomial X) :
    projOddTarget N (formalNielsenLz a b) = 0 := by
  classical
  funext X
  rw [projOddTarget_apply, formalNielsenLz_def, MvPolynomial.coeff_sum, Pi.zero_apply]
  refine Finset.sum_eq_zero fun Y hY ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hc : partitionCoeff b Y = 0
  · simp [hc]
  · rw [formalPartProd_def, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq (h Y hY hc X.1 X.2)), mul_zero]

/-- For $a + b < N$, `formalNielsenLz a b` has zero projection onto `oddTargetSet N`. -/
theorem projOddTarget_formalNielsenLz_eq_zero_of_lt {N a b : ℕ} (hab : a + b < N) :
    projOddTarget N (formalNielsenLz a b) = 0 := by
  refine projOddTarget_formalNielsenLz_eq_zero_of fun Y _ _ X hX hEq ↦ ?_
  have hw := congrArg oddMonomialWeight hEq
  rw [oddMonomialWeight_partOddMonomial_eq (mem_oddTargetSet_iff.mp hX).1] at hw
  have hle := oddMonomialWeight_partOddMonomial_le Y
  omega

/-- When $N = 2M + 1$, $b \ge 1$, $a + b = N$, and $\min(a, b) \le 2$, `formalNielsenLz a b`
has zero projection onto `oddTargetSet (2M + 1)`. -/
theorem projOddTarget_formalNielsenLz_eq_zero_of_odd {M a b : ℕ} (hb : 1 ≤ b)
    (hab : a + b = 2 * M + 1) (hmin : min a b ≤ 2) :
    projOddTarget (2 * M + 1) (formalNielsenLz a b) = 0 := by
  refine projOddTarget_formalNielsenLz_eq_zero_of fun Y hY hc X hX hEq ↦ ?_
  have hY2 : ∀ n ∈ Y.parts, 2 ≤ n := mem_partGe_iff.mp hY
  have hbnz : partBinomCoeff b Y ≠ 0 := fun hb0 ↦ hc (by rw [partitionCoeff_def, hb0]; simp)
  have hYb : partNorm Y ≤ b := by
    by_contra hlt
    exact hbnz (partBinomCoeff_eq_zero_of_lt hY2 (by rw [partNorm_def] at hlt; omega))
  have hYa : partNorm Y ≤ a := by
    by_contra hlt
    exact hbnz (partBinomCoeff_eq_zero_of_gt hY2 (by rw [partNorm_def] at hlt; omega))
  have hX_odd : X ∈ partOddGe 3 (2 * M + 1) := (mem_oddTargetSet_iff.mp hX).1
  obtain ⟨t, ht, hXt⟩ := mem_oddTargetSet_odd_iff.mp hX
  have hX3 : 3 ≤ partNorm X := by rw [mem_partOddGeCard_iff] at hXt; omega
  have hdeg := congrArg Finsupp.degree hEq
  rw [degree_partOddMonomial_eq hX_odd] at hdeg
  have hdegY := degree_partOddMonomial_le Y
  omega

/-- When $N = 2M$, $b \ge 1$, $a + b = N$, and $\min(a, b) \le 1$, `formalNielsenLz a b` has
zero projection onto `oddTargetSet (2M)`. -/
theorem projOddTarget_formalNielsenLz_eq_zero_of_even {M a b : ℕ} (hb : 1 ≤ b)
    (hab : a + b = 2 * M) (hmin : min a b ≤ 1) :
    projOddTarget (2 * M) (formalNielsenLz a b) = 0 := by
  refine projOddTarget_formalNielsenLz_eq_zero_of fun Y hY hc X hX hEq ↦ ?_
  have hY2 : ∀ n ∈ Y.parts, 2 ≤ n := mem_partGe_iff.mp hY
  have hbnz : partBinomCoeff b Y ≠ 0 := fun hb0 ↦ hc (by rw [partitionCoeff_def, hb0]; simp)
  have hYb : partNorm Y ≤ b := by
    by_contra hlt
    exact hbnz (partBinomCoeff_eq_zero_of_lt hY2 (by rw [partNorm_def] at hlt; omega))
  have hYa : partNorm Y ≤ a := by
    by_contra hlt
    exact hbnz (partBinomCoeff_eq_zero_of_gt hY2 (by rw [partNorm_def] at hlt; omega))
  have hX_odd : X ∈ partOddGe 3 (2 * M) := (mem_oddTargetSet_iff.mp hX).1
  have hX2 : 2 ≤ partNorm X := (mem_oddTargetSet_iff.mp hX).2
  have hdeg := congrArg Finsupp.degree hEq
  rw [degree_partOddMonomial_eq hX_odd] at hdeg
  have hdegY := degree_partOddMonomial_le Y
  omega

/-- For odd $N = 2M + 1$, the image of `formalLzSpan (2M + 1)` under `projOddTarget (2M + 1)`
has dimension at most $M - 2$ over $\mathbb{Q}(\pi)$. -/
theorem finrank_map_projOddTarget_odd_le (M : ℕ) :
    Module.finrank QPi ((formalLzSpan (2 * M + 1)).map (projOddTarget (2 * M + 1))) ≤ M - 2 := by
  classical
  let S : Finset (oddTargetSet (2 * M + 1) → QPi) :=
    (Finset.Icc 3 M).image fun j ↦
      projOddTarget (2 * M + 1) (formalNielsenLz (2 * M + 1 - j) j)
  have hle_span :
      (formalLzSpan (2 * M + 1)).map (projOddTarget (2 * M + 1)) ≤
        Submodule.span QPi (S : Set (oddTargetSet (2 * M + 1) → QPi)) := by
    rw [formalLzSpan_def, Submodule.map_span_le]
    rintro p ⟨a, b, _, hb, hab, rfl⟩
    by_cases hlt : a + b < 2 * M + 1
    · rw [projOddTarget_formalNielsenLz_eq_zero_of_lt hlt]; exact Submodule.zero_mem _
    · have heq : a + b = 2 * M + 1 := by omega
      by_cases hmin : min a b ≤ 2
      · rw [projOddTarget_formalNielsenLz_eq_zero_of_odd hb heq hmin]
        exact Submodule.zero_mem _
      · have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        refine Submodule.subset_span ?_
        rw [Finset.mem_coe, Finset.mem_image]
        rcases le_or_gt b M with hbM | hbM
        · exact ⟨b, Finset.mem_Icc.mpr ⟨hb3, hbM⟩, by rw [show 2 * M + 1 - b = a by omega]⟩
        · exact ⟨a, Finset.mem_Icc.mpr ⟨ha3, by omega⟩,
            by rw [show 2 * M + 1 - a = b by omega, formalNielsenLz_symm b a]⟩
  refine (Submodule.finrank_mono hle_span).trans ((finrank_span_finset_le_card S).trans ?_)
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Icc]; omega

/-- For even $N = 2M$, the image of `formalLzSpan (2M)` under `projOddTarget (2M)` has
dimension at most $M - 1$ over $\mathbb{Q}(\pi)$. -/
theorem finrank_map_projOddTarget_even_le (M : ℕ) :
    Module.finrank QPi ((formalLzSpan (2 * M)).map (projOddTarget (2 * M))) ≤ M - 1 := by
  classical
  let S : Finset (oddTargetSet (2 * M) → QPi) :=
    (Finset.Icc 2 M).image fun j ↦ projOddTarget (2 * M) (formalNielsenLz (2 * M - j) j)
  have hle_span :
      (formalLzSpan (2 * M)).map (projOddTarget (2 * M)) ≤
        Submodule.span QPi (S : Set (oddTargetSet (2 * M) → QPi)) := by
    rw [formalLzSpan_def, Submodule.map_span_le]
    rintro p ⟨a, b, _, hb, hab, rfl⟩
    by_cases hlt : a + b < 2 * M
    · rw [projOddTarget_formalNielsenLz_eq_zero_of_lt hlt]; exact Submodule.zero_mem _
    · have heq : a + b = 2 * M := by omega
      by_cases hmin : min a b ≤ 1
      · rw [projOddTarget_formalNielsenLz_eq_zero_of_even hb heq hmin]
        exact Submodule.zero_mem _
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        refine Submodule.subset_span ?_
        rw [Finset.mem_coe, Finset.mem_image]
        rcases le_or_gt b M with hbM | hbM
        · exact ⟨b, Finset.mem_Icc.mpr ⟨hb2, hbM⟩, by rw [show 2 * M - b = a by omega]⟩
        · exact ⟨a, Finset.mem_Icc.mpr ⟨ha2, by omega⟩,
            by rw [show 2 * M - a = b by omega, formalNielsenLz_symm b a]⟩
  refine (Submodule.finrank_mono hle_span).trans ((finrank_span_finset_le_card S).trans ?_)
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Icc]; omega

/-- For every integer $N \ge 20$, there exists an odd target partition $X \in T(N)$ whose
formal partition product lies outside `formalLzSpan N`. -/
theorem exists_odd_not_mem_formalLzSpan {N : ℕ} (hN : 20 ≤ N) :
    ∃ X ∈ oddTargetSet N, formalPartProd X ∉ formalLzSpan N := by
  classical
  have hlt : Module.finrank QPi ((formalLzSpan N).map (projOddTarget N)) <
      (oddTargetSet N).card := by
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · exact (finrank_map_projOddTarget_even_le M).trans_lt (card_oddTargetSet_even_gt (by omega))
    · exact (finrank_map_projOddTarget_odd_le M).trans_lt (card_oddTargetSet_odd_gt (by omega))
  by_contra hall
  push Not at hall
  have htop : (formalLzSpan N).map (projOddTarget N) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ x : oddTargetSet N, v x • Pi.single x (1 : QPi) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ (v x) ?_
    rw [← projOddTarget_formalPartProd x.2]
    exact Submodule.mem_map_of_mem (hall x.1 x.2)
  have hdim : Module.finrank QPi ((formalLzSpan N).map (projOddTarget N)) =
      (oddTargetSet N).card := by
    rw [htop, finrank_top, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  omega

/-- Obstruction in the formal odd-zeta polynomial ring: for every integer $N > 20$, there exists
a partition $X \in \mathcal{P}_2(N)$ such that `formalPartProd X` cannot be represented as a
$\mathbb{Q}(\pi)$-linear combination of the formal expressions `formalNielsenLz a b` with
$a, b \ge 1$ and $a + b \le N$. -/
theorem exists_not_mem_formalLzSpan {N : ℕ} (hN : 20 < N) :
    ∃ X ∈ partGe 2 N, formalPartProd X ∉ formalLzSpan N := by
  obtain ⟨X, hX, hnot⟩ := exists_odd_not_mem_formalLzSpan (by omega : 20 ≤ N)
  refine ⟨X, ?_, hnot⟩
  exact partGe_anti (by decide : 2 ≤ 3)
    (mem_partGe_iff.mpr (mem_partOddGe_iff.mp (mem_oddTargetSet_iff.mp hX).1).1)

/-- The $\mathbb{Q}(\pi)$-submodule of `FormalZetaPoly` spanned by monomials of odd zeta weight
at most $N$. -/
noncomputable def oddWeightSubmodule (N : ℕ) : Submodule QPi FormalZetaPoly where
  carrier := {p : FormalZetaPoly | ∀ m ∈ p.support, oddMonomialWeight m ≤ N}
  zero_mem' m hm := by simp at hm
  add_mem' {p q} hp hq m hm := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  smul_mem' _ {_} hp m hm := hp m (MvPolynomial.support_smul hm)

/-- Explicit membership characterization for `oddWeightSubmodule`. -/
@[simp]
theorem mem_oddWeightSubmodule_iff {N : ℕ} {p : FormalZetaPoly} :
    p ∈ oddWeightSubmodule N ↔ ∀ m ∈ p.support, oddMonomialWeight m ≤ N := by rfl

private lemma formalPartProd_mem_oddWeightSubmodule {N M : ℕ} (hNM : N ≤ M)
    (X : Nat.Partition N) : formalPartProd X ∈ oddWeightSubmodule M := by
  rw [mem_oddWeightSubmodule_iff, formalPartProd_def]
  intro m hm
  have hm_eq := MvPolynomial.support_monomial_subset hm
  rw [Finset.mem_singleton] at hm_eq
  subst hm_eq
  exact (oddMonomialWeight_partOddMonomial_le X).trans hNM

private lemma formalLzSpan_le_oddWeightSubmodule (N : ℕ) :
    formalLzSpan N ≤ oddWeightSubmodule N := by
  rw [formalLzSpan_def, Submodule.span_le]
  rintro p ⟨a, b, _, _, hab, rfl⟩
  rw [formalNielsenLz_def]
  refine Submodule.sum_mem _ fun X _ ↦ Submodule.smul_mem _ _ ?_
  exact formalPartProd_mem_oddWeightSubmodule hab X

/-- Conditional real-number obstruction: if `evalOddZeta` is injective on formal zeta polynomials
of weight at most $N$, then for $N \ge 20$ there exists $X \in T(N)$ whose real product
`partZetaProd X` lies outside the $\mathbb{Q}(\pi)$-linear span of
$\{Lz(a, b) : a + b \le N\}$. -/
theorem partZetaProd_not_mem_span_of_injOn {N : ℕ} (hN : 20 ≤ N)
    (hinj : Set.InjOn evalOddZeta (oddWeightSubmodule N)) :
    ∃ X ∈ oddTargetSet N,
      partZetaProd X ∉ Submodule.span QPi
        {r : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ r = nielsenLz a b} := by
  obtain ⟨X, hX, hnot⟩ := exists_odd_not_mem_formalLzSpan hN
  refine ⟨X, hX, fun hmem ↦ hnot ?_⟩
  have hX2 : X ∈ partGe 2 N :=
    partGe_anti (by decide : 2 ≤ 3)
      (mem_partGe_iff.mpr (mem_partOddGe_iff.mp (mem_oddTargetSet_iff.mp hX).1).1)
  have him : evalOddZeta '' {p : FormalZetaPoly | ∃ a b : ℕ,
      1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ p = formalNielsenLz a b} =
      {r : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ r = nielsenLz a b} := by
    ext r
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, evalOddZeta_formalNielsenLz ha hb⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨formalNielsenLz a b, ⟨a, b, ha, hb, hab, rfl⟩, evalOddZeta_formalNielsenLz ha hb⟩
  have hmap : Submodule.span QPi
      {r : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ r = nielsenLz a b} =
      (formalLzSpan N).map evalOddZeta.toLinearMap := by
    rw [formalLzSpan_def, Submodule.map_span, ← him]; rfl
  rw [hmap, Submodule.mem_map] at hmem
  obtain ⟨q, hq, hq_eq⟩ := hmem
  have hq_wt : q ∈ oddWeightSubmodule N := formalLzSpan_le_oddWeightSubmodule N hq
  have hX_wt : formalPartProd X ∈ oddWeightSubmodule N :=
    formalPartProd_mem_oddWeightSubmodule le_rfl X
  have heq : evalOddZeta q = evalOddZeta (formalPartProd X) := by
    change evalOddZeta q = partZetaProd X at hq_eq
    rw [hq_eq, evalOddZeta_formalPartProd hX2]
  rw [← hinj hq_wt hX_wt heq]
  exact hq

/-- Conditional real-number obstruction under $\mathbb{Q}(\pi)$-linear independence of all
odd-zeta monomials of weight at most $N$: for $N \ge 20$, there exists $X \in \mathcal{P}_2(N)$
such that `partZetaProd X` lies outside the $\mathbb{Q}(\pi)$-span of
$\{Lz(a, b) : a + b \le N\}$. -/
theorem partZetaProd_not_mem_span_of_linearIndependent {N : ℕ} (hN : 20 ≤ N)
    (hli : LinearIndependent QPi
      (fun m : {m : OddZetaIdx →₀ ℕ // oddMonomialWeight m ≤ N} ↦
        m.1.prod fun i k ↦ (riemannZeta (i.1 : ℂ)).re ^ k)) :
    ∃ X ∈ partGe 2 N,
      partZetaProd X ∉ Submodule.span QPi
        {r : ℝ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b ≤ N ∧ r = nielsenLz a b} := by
  classical
  have hinj : Set.InjOn evalOddZeta (oddWeightSubmodule N) := by
    intro p hp q hq heq
    let r : FormalZetaPoly := p - q
    have hr_mem : r ∈ oddWeightSubmodule N := (oddWeightSubmodule N).sub_mem hp hq
    have hr0 : evalOddZeta r = 0 := by rw [map_sub, heq, sub_self]
    let c : {m : OddZetaIdx →₀ ℕ // oddMonomialWeight m ≤ N} →₀ QPi :=
      Finsupp.onFinset (r.support.subtype fun m ↦ oddMonomialWeight m ≤ N)
        (fun m ↦ r.coeff m.1) fun _ hm ↦
          Finset.mem_subtype.mpr (MvPolynomial.mem_support_iff.mpr hm)
    have hcomb : Finsupp.linearCombination QPi
        (fun m : {m : OddZetaIdx →₀ ℕ // oddMonomialWeight m ≤ N} ↦
          m.1.prod fun i k ↦ (riemannZeta (i.1 : ℂ)).re ^ k) c = 0 := by
      rw [Finsupp.linearCombination_onFinset]
      have hsub : (∑ m ∈ r.support.subtype fun m ↦ oddMonomialWeight m ≤ N,
          r.coeff m.1 • (m.1.prod fun i k ↦ (riemannZeta (i.1 : ℂ)).re ^ k)) =
          ∑ m ∈ r.support,
            (r.coeff m : ℝ) * (m.prod fun i k ↦ (riemannZeta (i.1 : ℂ)).re ^ k) := by
        rw [Finset.sum_subtype_eq_sum_filter
            (fun m ↦ r.coeff m • (m.prod fun i k ↦ (riemannZeta (i.1 : ℂ)).re ^ k)),
          Finset.filter_eq_self.mpr fun m hm ↦ (mem_oddWeightSubmodule_iff.mp hr_mem) m hm]
        rfl
      rw [hsub]
      calc (∑ m ∈ r.support,
            (r.coeff m : ℝ) * (m.prod fun i k ↦ (riemannZeta (i.1 : ℂ)).re ^ k))
          = evalOddZeta (∑ m ∈ r.support, MvPolynomial.monomial m (r.coeff m)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [evalOddZeta_def, MvPolynomial.aeval_monomial]; rfl
        _ = evalOddZeta r := by conv_rhs => rw [r.as_sum]
        _ = 0 := hr0
    have hc0 : c = 0 := linearIndependent_iff.mp hli c hcomb
    have hr_zero : r = 0 := by
      ext m
      by_cases hm : m ∈ r.support
      · have hcm := congrArg
          (fun f : _ →₀ QPi ↦ f ⟨m, (mem_oddWeightSubmodule_iff.mp hr_mem) m hm⟩) hc0
        simpa [c, Finsupp.onFinset_apply] using hcm
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        simp
    exact sub_eq_zero.mp hr_zero
  obtain ⟨X, hX, hnot⟩ := partZetaProd_not_mem_span_of_injOn hN hinj
  refine ⟨X, ?_, hnot⟩
  exact partGe_anti (by decide : 2 ≤ 3)
    (mem_partGe_iff.mpr (mem_partOddGe_iff.mp (mem_oddTargetSet_iff.mp hX).1).1)

end ObstructionTheorem

section Line768Counterexample

/-- Exact upper bound on two-part odd partitions of $2M$ with parts $\ge 3$:
$|\mathcal{P}_{\mathcal{O},3}^2(2M)| \le \lfloor (M - 1) / 2 \rfloor$. -/
theorem card_partOddGeCard_three_two_even_le (M : ℕ) :
    (partOddGeCard 3 2 (2 * M)).card ≤ (M - 1) / 2 := by
  have hsub : partOddGeCard 3 2 (2 * M) ⊆ Finset.univ.image (evenPair M) := by
    intro X hX
    rw [mem_partOddGeCard_iff, partNorm_def] at hX
    rcases Multiset.card_eq_two.mp hX.2.1 with ⟨a, b, hparts⟩
    let p := min a b
    let q := max a b
    have hpq : p ≤ q := min_le_max
    have hparts_pq : X.parts = (↑[p, q] : Multiset ℕ) := by
      rw [hparts]
      rcases le_total a b with hab | hab
      · simp only [p, q, min_eq_left hab, max_eq_right hab]; rfl
      · simp only [p, q, min_eq_right hab, max_eq_left hab]
        exact Multiset.cons_swap a b 0
    have hp_mem : p ∈ X.parts := by rw [hparts_pq]; simp
    have hp3 : 3 ≤ p := hX.1 p hp_mem
    have hp_odd : Odd p := hX.2.2 p hp_mem
    have hsum : p + q = 2 * M := by
      have := X.parts_sum; rw [hparts_pq] at this; simpa using this
    let j := (p - 3) / 2
    have hjp : 2 * j + 3 = p := by obtain ⟨k, hk⟩ := hp_odd; omega
    have hjlt : j < (M - 1) / 2 := by omega
    rw [Finset.mem_image]
    refine ⟨⟨j, hjlt⟩, Finset.mem_univ _, ?_⟩
    ext n
    have hev_parts : (evenPair M ⟨j, hjlt⟩).parts = (↑[p, q] : Multiset ℕ) := by
      dsimp only [evenPair, mkPart]
      rw [show 2 * j + 3 = p from hjp, show 2 * M - 2 * j - 3 = q by omega]
    rw [hev_parts, hparts_pq]
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp

/-- Lower-bound refutation for two-part odd partitions: for every $M \ge 2$,
$|\mathcal{P}_{\mathcal{O},3}^2(2M)|$ never exceeds $M - 2 + 1 = M - 1$, showing
$M - 2 + 1 < |\mathcal{P}_{\mathcal{O},3}^2(2M)|$ fails for all $M \ge 2$. -/
theorem thm11_line768_r2_bound_counterexample (M : ℕ) (hM : 2 ≤ M) :
    ¬ (M - 2 + 1 < (partOddGeCard 3 2 (2 * M)).card) := by
  have hle := card_partOddGeCard_three_two_even_le M
  omega

end Line768Counterexample

end Papers.arxiv_2101_03421
