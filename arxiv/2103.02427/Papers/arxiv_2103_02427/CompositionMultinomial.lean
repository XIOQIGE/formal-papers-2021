module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galamo Monkam, "The generalization of
   Schr\"oder's theorem (1871): The multinomial theorem for formal power series under
   composition", arXiv:2103.02427 (v1), https://arxiv.org/abs/2103.02427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02427.Defs
public import Papers.arxiv_2103_02427.SimplexCombinatorics
public import Papers.arxiv_2103_02427.RecursiveLemma
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Multinomial Theorem for Formal Power Series Under Composition

This module formalizes the core definitions and Main Theorem (Theorem 7.1.1, the multinomial
theorem for formal power series under composition) of `arXiv:2103.02427v1`, including compact
and expanded forms of $A_{\alpha, k}$, Remark 7.1.2, and polynomiality in
$a_1, \dots, a_{k - \alpha + 1}$.

## Main declarations

* `Papers.arxiv_2103_02427.decreasingChains`: the finite set of strictly decreasing chains
  $k = j_0 > j_1 > \cdots > j_{\alpha - 1} \ge 2$.
* `Papers.arxiv_2103_02427.schroderChainProd`: chain product factor
  $a_{j_{\alpha-1}} a_{j_{\alpha-2}}^{[j_{\alpha-1}]} \cdots a_k^{[j_1]}$.
* `Papers.arxiv_2103_02427.chainLeadTerm`: leading chain factor $B_{\alpha, k}(j)$.
* `Papers.arxiv_2103_02427.compMultinomialTerm` and
  `Papers.arxiv_2103_02427.compMultinomialCompact`: expanded and compact forms of $A_{\alpha, k}$.
* `Papers.arxiv_2103_02427.rem712_explicit_terms`: Remark 7.1.2 formulas for
  $A_{2,k}$, $A_{3,k}$, and $A_{4,k}$.
* `Papers.arxiv_2103_02427.compIter_coeff_eq_multinomial` and
  `Papers.arxiv_2103_02427.compIter_coeff_eq_multinomial_compact`: Theorem 7.1.1.
* `Papers.arxiv_2103_02427.compMultinomialTermMvPoly` and
  `Papers.arxiv_2103_02427.compMultinomialTerm_eq_eval_mvPoly`: polynomiality of
  $A_{\alpha, k}$ in $a_1, \dots, a_{k - \alpha + 1}$.

## Source correspondence

* `main.tex` (`arXiv:2103.02427v1`):
  - Section 7.1, Theorem `` (`main.tex:539-566`, proof `main.tex:746-788`): Main
    Theorem (multinomial theorem under composition).
  - Section 7.1, Remark `` (`main.tex:579-612`): explicit expanded terms
    $A_{2,k}$, $A_{3,k}$, $A_{4,k}$.

## Formalization Notes

None in Section 7.1 and Section 8.3's proof of Theorem ``. (See
`SchroderMultinomial.lean` for typographical errata in Sections 8.2 and 9.2 and the monomial
wording of Proposition 8.3.1.)
-/

public section

namespace Papers.arxiv_2103_02427

open PowerSeries
open scoped BigOperators Nat

section ChainsAndTerms

/-- The finite set of strictly decreasing integer chains
$k = j_0 > j_1 > \cdots > j_{\alpha - 1} \ge 2$ of length $\alpha$ (empty when $\alpha = 0$). -/
def decreasingChains (α k : ℕ) : Finset (Fin α → ℕ) :=
  if hα : 0 < α then
    (Fintype.piFinset fun _ : Fin α ↦ Finset.Icc 2 k).filter
      fun j ↦ j ⟨0, hα⟩ = k ∧ StrictAnti j
  else ∅

/-- Unfolded characterization of `decreasingChains`. -/
lemma decreasingChains_def (α k : ℕ) :
    decreasingChains α k =
      if hα : 0 < α then
        (Fintype.piFinset fun _ : Fin α ↦ Finset.Icc 2 k).filter
          fun j ↦ j ⟨0, hα⟩ = k ∧ StrictAnti j
      else ∅ := by
  simp only [decreasingChains]

/-- At $\alpha = 0$, `decreasingChains 0 k` is empty. -/
@[simp]
lemma decreasingChains_zero (k : ℕ) : decreasingChains 0 k = ∅ := by
  simp [decreasingChains_def]

/-- Membership characterization for `decreasingChains` when $0 < \alpha$. -/
@[simp]
theorem mem_decreasingChains_iff (α k : ℕ) (hα : 0 < α) (j : Fin α → ℕ) :
    j ∈ decreasingChains α k ↔ IsStrictDecrChain k α j := by
  rw [decreasingChains_def]
  split_ifs
  rw [Finset.mem_filter, Fintype.mem_piFinset, isStrictDecrChain_iff]
  constructor
  · rintro ⟨hmem, hj0, hanti⟩
    exact ⟨fun _ ↦ hj0, hanti, fun m ↦ (Finset.mem_Icc.mp (hmem m)).1⟩
  · rintro ⟨hj0, hanti, htwo⟩
    exact ⟨fun m ↦ Finset.mem_Icc.mpr
      ⟨htwo m, le_trans (decreasingChain_upper_bound hj0 hanti m) (Nat.sub_le k m.1)⟩,
      hj0 hα, hanti⟩

/-- When $0 < \alpha$ and $k \le \alpha$, there are no strictly decreasing chains in
`decreasingChains α k`. -/
lemma decreasingChains_eq_empty_of_le {α k : ℕ} (hα : 0 < α) (hk : k ≤ α) :
    decreasingChains α k = ∅ := by
  ext j
  simp only [Finset.notMem_empty, iff_false]
  intro hj
  rw [mem_decreasingChains_iff α k hα] at hj
  have hlb := hj.lower_bound ⟨0, hα⟩
  rw [hj.head hα] at hlb
  dsimp only at hlb
  omega

/-- Product factor $a_{j_{\alpha-1}} a_{j_{\alpha-2}}^{[j_{\alpha-1}]} \cdots a_k^{[j_1]}$
for a chain $j : \mathrm{Fin}\,\alpha \to \mathbb{N}$ (used in Theorem 9.1.1 and Section 7.1). -/
noncomputable def schroderChainProd {R : Type*} [CommRing R]
    (f : R⟦X⟧) (α : ℕ) (j : Fin α → ℕ) : R :=
  if h : 0 < α then
    coeff (j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩) f *
      ∏ m : Fin (α - 1), coeff (j ⟨m.1, by omega⟩) (f ^ j ⟨m.1 + 1, by omega⟩)
  else 0

/-- Defining formula for `schroderChainProd`. -/
lemma schroderChainProd_def {R : Type*} [CommRing R]
    (f : R⟦X⟧) (α : ℕ) (j : Fin α → ℕ) :
    schroderChainProd f α j =
      if h : 0 < α then
        coeff (j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩) f *
          ∏ m : Fin (α - 1), coeff (j ⟨m.1, by omega⟩) (f ^ j ⟨m.1 + 1, by omega⟩)
      else 0 := by
  simp only [schroderChainProd]

/-- Explicit evaluation of `schroderChainProd` for $\alpha = 2$. -/
lemma schroderChainProd_two {R : Type*} [CommRing R]
    (f : R⟦X⟧) (j : Fin 2 → ℕ) :
    schroderChainProd f 2 j = coeff (j 1) f * coeff (j 0) (f ^ j 1) := by
  rw [schroderChainProd_def]
  split_ifs
  · rw [Fin.prod_univ_one]; rfl
  · omega

/-- Explicit evaluation of `schroderChainProd` for $\alpha = 3$. -/
lemma schroderChainProd_three {R : Type*} [CommRing R]
    (f : R⟦X⟧) (j : Fin 3 → ℕ) :
    schroderChainProd f 3 j =
      coeff (j 2) f * coeff (j 1) (f ^ j 2) * coeff (j 0) (f ^ j 1) := by
  rw [schroderChainProd_def]
  split_ifs
  · rw [Fin.prod_univ_two]
    change coeff (j 2) f * (coeff (j 0) (f ^ j 1) * coeff (j 1) (f ^ j 2)) = _
    ring
  · omega

/-- Explicit evaluation of `schroderChainProd` for $\alpha = 4$. -/
lemma schroderChainProd_four {R : Type*} [CommRing R]
    (f : R⟦X⟧) (j : Fin 4 → ℕ) :
    schroderChainProd f 4 j =
      coeff (j 3) f * coeff (j 2) (f ^ j 3) * coeff (j 1) (f ^ j 2) * coeff (j 0) (f ^ j 1) := by
  rw [schroderChainProd_def]
  split_ifs
  · rw [Fin.prod_univ_three]
    change coeff (j 3) f *
      (coeff (j 0) (f ^ j 1) * coeff (j 1) (f ^ j 2) * coeff (j 2) (f ^ j 3)) = _
    ring
  · omega

/-- Leading chain monomial factor $B_{\alpha, k}(j)$ in Theorem 7.1.1:
$a_1^{n-\alpha} a_{j_{\alpha-1}} a_{j_{\alpha-2}}^{[j_{\alpha-1}]} \cdots a_{j_0}^{[j_1]}$. -/
noncomputable def chainLeadTerm {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α : ℕ) (j : Fin α → ℕ) : R :=
  if h : 0 < α then
    (coeff 1 f) ^ (n - α) * coeff (j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩) f *
      ∏ m : Fin (α - 1), coeff (j ⟨m.1, by omega⟩) (f ^ j ⟨m.1 + 1, by omega⟩)
  else 0

/-- Defining formula for `chainLeadTerm`. -/
lemma chainLeadTerm_def {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α : ℕ) (j : Fin α → ℕ) :
    chainLeadTerm f n α j =
      if h : 0 < α then
        (coeff 1 f) ^ (n - α) * coeff (j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩) f *
          ∏ m : Fin (α - 1), coeff (j ⟨m.1, by omega⟩) (f ^ j ⟨m.1 + 1, by omega⟩)
      else 0 := by
  simp only [chainLeadTerm]

/-- Relation between `chainLeadTerm` and `schroderChainProd`:
$B_{\alpha, k}(j) = a_1^{n - \alpha} \cdot \mathrm{schroderChainProd}\,f\,\alpha\,j$. -/
lemma chainLeadTerm_eq_pow_mul_schroderChainProd {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α : ℕ) (j : Fin α → ℕ) :
    chainLeadTerm f n α j = (coeff 1 f) ^ (n - α) * schroderChainProd f α j := by
  rw [chainLeadTerm_def, schroderChainProd_def]
  split_ifs
  · rw [mul_assoc]
  · rw [mul_zero]

/-- Explicit formula for `chainLeadTerm` at $\alpha = 2$. -/
lemma chainLeadTerm_two {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n : ℕ) (j : Fin 2 → ℕ) :
    chainLeadTerm f n 2 j =
      (coeff 1 f) ^ (n - 2) * coeff (j 1) f * coeff (j 0) (f ^ j 1) := by
  rw [chainLeadTerm_eq_pow_mul_schroderChainProd, schroderChainProd_two, mul_assoc]

/-- Explicit formula for `chainLeadTerm` at $\alpha = 3$. -/
lemma chainLeadTerm_three {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n : ℕ) (j : Fin 3 → ℕ) :
    chainLeadTerm f n 3 j =
      (coeff 1 f) ^ (n - 3) * coeff (j 2) f *
        coeff (j 1) (f ^ j 2) * coeff (j 0) (f ^ j 1) := by
  rw [chainLeadTerm_eq_pow_mul_schroderChainProd, schroderChainProd_three]
  ring

/-- Explicit formula for `chainLeadTerm` at $\alpha = 4$. -/
lemma chainLeadTerm_four {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n : ℕ) (j : Fin 4 → ℕ) :
    chainLeadTerm f n 4 j =
      (coeff 1 f) ^ (n - 4) * coeff (j 3) f *
        coeff (j 2) (f ^ j 3) * coeff (j 1) (f ^ j 2) * coeff (j 0) (f ^ j 1) := by
  rw [chainLeadTerm_eq_pow_mul_schroderChainProd, schroderChainProd_four]
  ring

/-- Expanded form of $A_{\alpha, k}$ in Theorem 7.1.1 (`main.tex:570, 581`). -/
noncomputable def compMultinomialTerm {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α k : ℕ) : R :=
  ∑ j ∈ decreasingChains α k,
    chainLeadTerm f n α j *
      nestedRangeSum
        (fun i : Fin α → ℕ ↦ ∏ m : Fin α, (coeff 1 f) ^ ((j m - 1) * i m)) n

/-- Defining formula for `compMultinomialTerm`. -/
lemma compMultinomialTerm_def {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α k : ℕ) :
    compMultinomialTerm f n α k =
      ∑ j ∈ decreasingChains α k,
        chainLeadTerm f n α j *
          nestedRangeSum
            (fun i : Fin α → ℕ ↦ ∏ m : Fin α, (coeff 1 f) ^ ((j m - 1) * i m)) n := by
  simp only [compMultinomialTerm]

/-- Compact double-sum form of $A_{\alpha, k}$ in Theorem 7.1.1 (`main.tex:558`). -/
noncomputable def compMultinomialCompact {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α k : ℕ) : R :=
  ∑ p ∈ simplexTuples α n ×ˢ decreasingChains α k,
    ((coeff 1 f) ^ (n - α) * ∏ m : Fin α, (coeff 1 f) ^ ((p.2 m - 1) * p.1 m)) *
      schroderChainProd f α p.2

/-- Defining formula for `compMultinomialCompact`. -/
lemma compMultinomialCompact_def {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α k : ℕ) :
    compMultinomialCompact f n α k =
      ∑ p ∈ simplexTuples α n ×ˢ decreasingChains α k,
        ((coeff 1 f) ^ (n - α) * ∏ m : Fin α, (coeff 1 f) ^ ((p.2 m - 1) * p.1 m)) *
          schroderChainProd f α p.2 := by
  simp only [compMultinomialCompact]

/-- Equivalence between the compact form `compMultinomialCompact` and expanded form
`compMultinomialTerm` of $A_{\alpha, k}$. -/
theorem compMultinomialCompact_eq_compMultinomialTerm {R : Type*} [CommRing R]
    (f : R⟦X⟧) (n α k : ℕ) :
    compMultinomialCompact f n α k = compMultinomialTerm f n α k := by
  rw [compMultinomialCompact_def, compMultinomialTerm_def, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nestedRangeSum_eq_sum_simplexTuples, chainLeadTerm_eq_pow_mul_schroderChainProd,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_decreasingChains_one {M : Type*} [AddCommMonoid M]
    {k : ℕ} (hk : 2 ≤ k) (F : (Fin 1 → ℕ) → M) :
    ∑ j ∈ decreasingChains 1 k, F j = F (fun _ ↦ k) := by
  have hsing : decreasingChains 1 k = {fun _ ↦ k} := by
    ext j
    rw [mem_decreasingChains_iff 1 k (by omega), Finset.mem_singleton, isStrictDecrChain_iff]
    constructor
    · rintro ⟨hj0, _, _⟩; ext m; fin_cases m; exact hj0 (by omega)
    · rintro rfl
      exact ⟨fun _ ↦ rfl, fun a b hab ↦ by fin_cases a; fin_cases b; omega, fun _ ↦ hk⟩
  rw [hsing, Finset.sum_singleton]

private lemma sum_decreasingChains_succ {M : Type*} [AddCommMonoid M]
    {β k : ℕ} (hβ : 0 < β) (F : (Fin (β + 1) → ℕ) → M) :
    ∑ j ∈ decreasingChains (β + 1) k, F j =
      ∑ j₁ ∈ Finset.Ico 2 k, ∑ j' ∈ decreasingChains β j₁, F (Fin.cons k j') := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun j _ ↦ ⟨j ⟨1, by omega⟩, Fin.tail j⟩) (fun p _ ↦ Fin.cons k p.2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_decreasingChains_iff (β + 1) k (by omega)] at hj
    rw [Finset.mem_sigma, Finset.mem_Ico, mem_decreasingChains_iff β _ hβ, isStrictDecrChain_iff]
    refine ⟨⟨hj.two_le ⟨1, by omega⟩, ?_⟩,
      ⟨fun _ ↦ rfl, fun a b hab ↦ hj.strictAnti (Fin.succ_lt_succ_iff.mpr hab),
       fun m ↦ hj.two_le m.succ⟩⟩
    have hlt := hj.strictAnti (by simp [Fin.lt_def] : (⟨0, by omega⟩ : Fin (β + 1)) < ⟨1, by omega⟩)
    rwa [hj.head (by omega)] at hlt
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_Ico] at hp1
    rw [mem_decreasingChains_iff β p.1 hβ] at hp2
    rw [mem_decreasingChains_iff (β + 1) k (by omega), isStrictDecrChain_iff]
    refine ⟨fun _ ↦ rfl, Fin.cases (fun b hab ↦ ?_) (fun a0 b hab ↦ ?_), Fin.cases ?_ (fun m0 ↦ ?_)⟩
    · cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b0 => have hup := hp2.upper_bound b0; simp; omega
    · cases b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b0 => exact hp2.strictAnti (Fin.succ_lt_succ_iff.mp hab)
    · simp; omega
    · exact hp2.two_le m0
  · intro j hj
    rw [mem_decreasingChains_iff (β + 1) k (by omega)] at hj
    ext m; cases m using Fin.cases with | zero => exact (hj.head (by omega)).symm | succ => rfl
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
    rw [mem_decreasingChains_iff β p.1 hβ] at hp2
    exact Sigma.ext (hp2.head hβ) (heq_of_eq (by ext m; simp))
  · intro j hj
    rw [mem_decreasingChains_iff (β + 1) k (by omega)] at hj
    exact congrArg F
      (by ext m; cases m using Fin.cases with | zero => exact hj.head (by omega) | succ => rfl)

/-- Reduction of sums over `decreasingChains 2 k` to $j_1 \in [2, k - 1]$. -/
lemma sum_decreasingChains_two {M : Type*} [AddCommMonoid M]
    (k : ℕ) (F : (Fin 2 → ℕ) → M) :
    ∑ j ∈ decreasingChains 2 k, F j = ∑ j₁ ∈ Finset.Ico 2 k, F ![k, j₁] := by
  rw [sum_decreasingChains_succ (by omega : 0 < 1)]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  rw [sum_decreasingChains_one (Finset.mem_Ico.mp hj₁).1]
  congr 1; ext m; fin_cases m <;> rfl

/-- Reduction of sums over `decreasingChains 3 k` to pairs $2 \le j_2 < j_1 < k$. -/
lemma sum_decreasingChains_three {M : Type*} [AddCommMonoid M]
    (k : ℕ) (F : (Fin 3 → ℕ) → M) :
    ∑ j ∈ decreasingChains 3 k, F j =
      ∑ j₁ ∈ Finset.Ico 2 k, ∑ j₂ ∈ Finset.Ico 2 j₁, F ![k, j₁, j₂] := by
  rw [sum_decreasingChains_succ (by omega : 0 < 2)]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [sum_decreasingChains_two j₁]
  exact Finset.sum_congr rfl fun j₂ _ ↦ congrArg F (by ext m; fin_cases m <;> rfl)

/-- Reduction of sums over `decreasingChains 4 k` to triples $2 \le j_3 < j_2 < j_1 < k$. -/
lemma sum_decreasingChains_four {M : Type*} [AddCommMonoid M]
    (k : ℕ) (F : (Fin 4 → ℕ) → M) :
    ∑ j ∈ decreasingChains 4 k, F j =
      ∑ j₁ ∈ Finset.Ico 2 k, ∑ j₂ ∈ Finset.Ico 2 j₁, ∑ j₃ ∈ Finset.Ico 2 j₂,
        F ![k, j₁, j₂, j₃] := by
  rw [sum_decreasingChains_succ (by omega : 0 < 3)]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [sum_decreasingChains_three j₁]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦ ?_
  exact congrArg F (by ext m; fin_cases m <;> rfl)

private lemma nestedRangeSum_cons_chain {R : Type*} [CommRing R] (a₁ : R)
    {β k n : ℕ} (j' : Fin β → ℕ) :
    nestedRangeSum
      (fun i : Fin (β + 1) → ℕ ↦
        ∏ m : Fin (β + 1), a₁ ^ (((Fin.cons k j' : Fin (β + 1) → ℕ) m - 1) * i m)) n =
      ∑ i₀ ∈ Finset.range (n - β),
        a₁ ^ ((k - 1) * i₀) *
          nestedRangeSum
            (fun i : Fin β → ℕ ↦ ∏ m : Fin β, a₁ ^ ((j' m - 1) * i m)) (n - i₀ - 1) := by
  rw [nestedRangeSum_succ]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  have hprod : ∀ tail : Fin β → ℕ,
      (∏ m : Fin (β + 1),
        a₁ ^ (((Fin.cons k j' : Fin (β + 1) → ℕ) m - 1) *
          (Fin.cons i₀ tail : Fin (β + 1) → ℕ) m)) =
        a₁ ^ ((k - 1) * i₀) * ∏ m : Fin β, a₁ ^ ((j' m - 1) * tail m) := by
    intro tail
    rw [Fin.prod_univ_succ (fun m : Fin (β + 1) ↦
      a₁ ^ (((Fin.cons k j' : Fin (β + 1) → ℕ) m - 1) *
        (Fin.cons i₀ tail : Fin (β + 1) → ℕ) m))]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp_rw [hprod, nestedRangeSum_mul_left]

private lemma nestedRangeSum_chain_two {R : Type*} [CommRing R]
    (a₁ : R) (k j₁ n : ℕ) :
    nestedRangeSum
      (fun i : Fin 2 → ℕ ↦ ∏ m : Fin 2, a₁ ^ ((![k, j₁] m - 1) * i m)) n =
      ∑ i₀ ∈ Finset.range (n - 1),
        a₁ ^ ((k - 1) * i₀) * ∑ i₁ ∈ Finset.range (n - i₀ - 1), a₁ ^ ((j₁ - 1) * i₁) := by
  rw [nestedRangeSum_succ]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [nestedRangeSum_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by rw [Fin.prod_univ_two]; rfl

private lemma nestedRangeSum_chain_three {R : Type*} [CommRing R]
    (a₁ : R) (k j₁ j₂ n : ℕ) :
    nestedRangeSum
      (fun i : Fin 3 → ℕ ↦ ∏ m : Fin 3, a₁ ^ ((![k, j₁, j₂] m - 1) * i m)) n =
      ∑ i₀ ∈ Finset.range (n - 2),
        a₁ ^ ((k - 1) * i₀) *
          ∑ i₁ ∈ Finset.range (n - i₀ - 2),
            a₁ ^ ((j₁ - 1) * i₁) *
              ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), a₁ ^ ((j₂ - 1) * i₂) := by
  rw [show ![k, j₁, j₂] = Fin.cons k ![j₁, j₂] by ext m; fin_cases m <;> rfl,
    nestedRangeSum_cons_chain]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [nestedRangeSum_chain_two, show n - i₀ - 1 - 1 = n - i₀ - 2 by omega]
  exact congrArg (a₁ ^ ((k - 1) * i₀) * ·) (Finset.sum_congr rfl fun i₁ _ ↦ by
    rw [show n - i₀ - 1 - i₁ - 1 = n - i₀ - i₁ - 2 by omega])

private lemma nestedRangeSum_chain_four {R : Type*} [CommRing R]
    (a₁ : R) (k j₁ j₂ j₃ n : ℕ) :
    nestedRangeSum
      (fun i : Fin 4 → ℕ ↦ ∏ m : Fin 4, a₁ ^ ((![k, j₁, j₂, j₃] m - 1) * i m)) n =
      ∑ i₀ ∈ Finset.range (n - 3),
        a₁ ^ ((k - 1) * i₀) *
          ∑ i₁ ∈ Finset.range (n - i₀ - 3),
            a₁ ^ ((j₁ - 1) * i₁) *
              ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 3),
                a₁ ^ ((j₂ - 1) * i₂) *
                  ∑ i₃ ∈ Finset.range (n - i₀ - i₁ - i₂ - 3), a₁ ^ ((j₃ - 1) * i₃) := by
  rw [show ![k, j₁, j₂, j₃] = Fin.cons k ![j₁, j₂, j₃] by ext m; fin_cases m <;> rfl,
    nestedRangeSum_cons_chain]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  rw [nestedRangeSum_chain_three, show n - i₀ - 1 - 2 = n - i₀ - 3 by omega]
  refine congrArg (a₁ ^ ((k - 1) * i₀) * ·) (Finset.sum_congr rfl fun i₁ _ ↦ ?_)
  rw [show n - i₀ - 1 - i₁ - 2 = n - i₀ - i₁ - 3 by omega]
  refine congrArg (a₁ ^ ((j₁ - 1) * i₁) * ·) (Finset.sum_congr rfl fun i₂ _ ↦ ?_)
  rw [show n - i₀ - 1 - i₁ - i₂ - 2 = n - i₀ - i₁ - i₂ - 3 by omega]

/-- Remark 7.1.2 (``, `main.tex:579-612`): explicit expanded formulas for
$A_{2,k}$, $A_{3,k}$, and $A_{4,k}$. -/
theorem rem712_explicit_terms {R : Type*} [CommRing R] (f : R⟦X⟧) (n k : ℕ) :
    compMultinomialTerm f n 2 k =
      ∑ j₁ ∈ Finset.Ico 2 k,
        ((coeff 1 f) ^ (n - 2) * coeff j₁ f * coeff k (f ^ j₁)) *
          ∑ i₀ ∈ Finset.range (n - 1),
            (coeff 1 f) ^ ((k - 1) * i₀) *
              ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ ((j₁ - 1) * i₁) ∧
    compMultinomialTerm f n 3 k =
      ∑ j₁ ∈ Finset.Ico 2 k, ∑ j₂ ∈ Finset.Ico 2 j₁,
        ((coeff 1 f) ^ (n - 3) * coeff j₂ f * coeff j₁ (f ^ j₂) * coeff k (f ^ j₁)) *
          ∑ i₀ ∈ Finset.range (n - 2),
            (coeff 1 f) ^ ((k - 1) * i₀) *
              ∑ i₁ ∈ Finset.range (n - i₀ - 2),
                (coeff 1 f) ^ ((j₁ - 1) * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 2), (coeff 1 f) ^ ((j₂ - 1) * i₂) ∧
    compMultinomialTerm f n 4 k =
      ∑ j₁ ∈ Finset.Ico 2 k, ∑ j₂ ∈ Finset.Ico 2 j₁, ∑ j₃ ∈ Finset.Ico 2 j₂,
        ((coeff 1 f) ^ (n - 4) * coeff j₃ f * coeff j₂ (f ^ j₃) *
          coeff j₁ (f ^ j₂) * coeff k (f ^ j₁)) *
          ∑ i₀ ∈ Finset.range (n - 3),
            (coeff 1 f) ^ ((k - 1) * i₀) *
              ∑ i₁ ∈ Finset.range (n - i₀ - 3),
                (coeff 1 f) ^ ((j₁ - 1) * i₁) *
                  ∑ i₂ ∈ Finset.range (n - i₀ - i₁ - 3),
                    (coeff 1 f) ^ ((j₂ - 1) * i₂) *
                      ∑ i₃ ∈ Finset.range (n - i₀ - i₁ - i₂ - 3),
                        (coeff 1 f) ^ ((j₃ - 1) * i₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [compMultinomialTerm_def, sum_decreasingChains_two]
    exact Finset.sum_congr rfl fun j₁ _ ↦ by
      rw [chainLeadTerm_two, nestedRangeSum_chain_two]; rfl
  · rw [compMultinomialTerm_def, sum_decreasingChains_three]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by
      rw [chainLeadTerm_three, nestedRangeSum_chain_three]; rfl
  · rw [compMultinomialTerm_def, sum_decreasingChains_four]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun j₃ _ ↦ by
        rw [chainLeadTerm_four, nestedRangeSum_chain_four]; rfl

end ChainsAndTerms

section MainTheorem711

private lemma iterPolyTerm_two_eq_compMultinomialTerm {R : Type*} [CommRing R]
    {k n : ℕ} (hk : 3 ≤ k) (f : R⟦X⟧) :
    ∑ i₀ ∈ Finset.range (n - 1),
      (coeff 1 f) ^ (k * i₀) *
        ∑ j₁ ∈ Finset.Ico 2 k,
          (coeff j₁ f * iterLeadFactor (coeff 1 f) j₁ (n - i₀ - 1)) * coeff k (f ^ j₁) =
      compMultinomialTerm f n 2 k := by
  rw [(rem712_explicit_terms f n k).1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₀ hi₀ ↦ ?_
  rw [Finset.mem_range] at hi₀
  rw [iterLeadFactor_def, show n - i₀ - 1 - 1 = n - i₀ - 2 by omega]
  have hpow : (coeff 1 f) ^ (k * i₀) * (coeff 1 f) ^ (n - i₀ - 2) =
      (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ ((k - 1) * i₀) := by
    have hki : k * i₀ = (k - 1) * i₀ + i₀ := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ k); nlinarith
    rw [← pow_add, ← pow_add, show k * i₀ + (n - i₀ - 2) = n - 2 + (k - 1) * i₀ by omega]
  have hlhs :
      (coeff 1 f) ^ (k * i₀) * (coeff j₁ f * ((coeff 1 f) ^ (n - i₀ - 2) *
          ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (i₁ * (j₁ - 1))) *
          coeff k (f ^ j₁)) =
        ((coeff 1 f) ^ (k * i₀) * (coeff 1 f) ^ (n - i₀ - 2)) *
          coeff j₁ f * coeff k (f ^ j₁) *
          ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (i₁ * (j₁ - 1)) := by ring
  rw [hlhs, hpow,
    show (coeff 1 f) ^ (n - 2) * (coeff 1 f) ^ ((k - 1) * i₀) * coeff j₁ f * coeff k (f ^ j₁) *
        ∑ i₁ ∈ Finset.range (n - i₀ - 1), (coeff 1 f) ^ (i₁ * (j₁ - 1)) =
      ∑ i₁ ∈ Finset.range (n - i₀ - 1),
        (coeff 1 f) ^ (n - 2) * coeff j₁ f * coeff k (f ^ j₁) *
          ((coeff 1 f) ^ ((k - 1) * i₀) * (coeff 1 f) ^ (i₁ * (j₁ - 1))) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Finset.sum_congr rfl fun i₁ _ ↦ by rw [mul_comm i₁ (j₁ - 1)]

private lemma chainLeadTerm_cons {R : Type*} [CommRing R] (f : R⟦X⟧)
    {n β k : ℕ} (hβ : 0 < β) (j' : Fin β → ℕ) :
    chainLeadTerm f n (β + 1) (Fin.cons k j') =
      (coeff 1 f) ^ (n - (β + 1)) * (coeff (j' ⟨β - 1, Nat.sub_lt hβ zero_lt_one⟩) f *
        ∏ m : Fin (β - 1), coeff (j' ⟨m.1, by omega⟩) (f ^ j' ⟨m.1 + 1, by omega⟩)) *
          coeff k (f ^ j' ⟨0, hβ⟩) := by
  rw [chainLeadTerm_def]
  split_ifs with hpos; swap; · omega
  obtain ⟨β', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hβ)
  have hprod :
      (∏ m : Fin ((β' + 1 + 1) - 1),
        coeff ((Fin.cons k j' : Fin (β' + 1 + 1) → ℕ) ⟨m.1, by omega⟩)
          (f ^ (Fin.cons k j' : Fin (β' + 1 + 1) → ℕ) ⟨m.1 + 1, by omega⟩)) =
        coeff k (f ^ j' ⟨0, hβ⟩) *
          ∏ m : Fin β', coeff (j' ⟨m.1, by omega⟩) (f ^ j' ⟨m.1 + 1, by omega⟩) := by
    let g : Fin (β' + 1) → R := fun m ↦
      coeff ((Fin.cons k j' : Fin (β' + 1 + 1) → ℕ) ⟨m.1, by omega⟩)
        (f ^ (Fin.cons k j' : Fin (β' + 1 + 1) → ℕ) ⟨m.1 + 1, by omega⟩)
    change ∏ m : Fin (β' + 1), g m = _
    rw [Fin.prod_univ_succ g]
    rfl
  have hcomm : ∀ a b c d : R, a * b * (c * d) = a * (b * d) * c := fun _ _ _ _ ↦ by ring
  change (coeff 1 f) ^ (n - (β'.succ + 1)) *
      coeff (j' ⟨β'.succ - 1, Nat.sub_lt hβ zero_lt_one⟩) f *
      (∏ m : Fin ((β' + 1 + 1) - 1),
        coeff ((Fin.cons k j' : Fin (β' + 1 + 1) → ℕ) ⟨m.1, by omega⟩)
          (f ^ (Fin.cons k j' : Fin (β' + 1 + 1) → ℕ) ⟨m.1 + 1, by omega⟩)) = _
  rw [hprod]
  exact hcomm _ _ _ _

private lemma iterPolyTerm_step_compMultinomial {R : Type*} [CommRing R]
    (f : R⟦X⟧) {n β k : ℕ} (hβ : 2 ≤ β) (hβk : β < k - 1) :
    ∑ i₀ ∈ Finset.range (n - 1),
      (coeff 1 f) ^ (k * i₀) *
        ∑ j₁ ∈ Finset.Ico (β + 1) k,
          compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁) =
      compMultinomialTerm f n (β + 1) k := by
  let S (j' : Fin β → ℕ) (m : ℕ) :=
    nestedRangeSum (fun i : Fin β → ℕ ↦ ∏ r : Fin β, (coeff 1 f) ^ ((j' r - 1) * i r)) m
  have hswap1 :
      ∑ i₀ ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (k * i₀) *
          ∑ j₁ ∈ Finset.Ico (β + 1) k,
            compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁) =
        ∑ j₁ ∈ Finset.Ico (β + 1) k, ∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (k * i₀) * compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁) :=
    (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans Finset.sum_comm
  rw [hswap1]
  have hinner : ∀ j₁,
      (∑ i₀ ∈ Finset.range (n - 1),
        (coeff 1 f) ^ (k * i₀) * compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁)) =
        ∑ j' ∈ decreasingChains β j₁, ∑ i₀ ∈ Finset.range (n - β),
          (coeff 1 f) ^ (k * i₀) *
            (chainLeadTerm f (n - i₀ - 1) β j' * coeff k (f ^ j₁)) * S j' (n - i₀ - 1) := by
    intro j₁
    simp_rw [compMultinomialTerm_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    by_cases hnβ : β ≤ n
    · rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ n - β)
        (by omega : n - β ≤ n - 1)]
      have htail :
          ∑ i₀ ∈ Finset.Ico (n - β) (n - 1),
            (coeff 1 f) ^ (k * i₀) *
              (chainLeadTerm f (n - i₀ - 1) β j' *
                nestedRangeSum
                  (fun i : Fin β → ℕ ↦ ∏ m : Fin β, (coeff 1 f) ^ ((j' m - 1) * i m))
                  (n - i₀ - 1)) * coeff k (f ^ j₁) = 0 :=
        Finset.sum_eq_zero fun i₀ hi₀ ↦ by
          have := (Finset.mem_Ico.mp hi₀).1
          rw [nestedRangeSum_of_lt _ (by omega : n - i₀ - 1 < β), mul_zero, mul_zero, zero_mul]
      rw [htail, add_zero, ← Finset.range_eq_Ico]
      exact Finset.sum_congr rfl fun i₀ _ ↦ by ring
    · rw [show n - β = 0 by omega, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_eq_zero fun i₀ _ ↦ by
        rw [nestedRangeSum_of_lt _ (by omega : n - i₀ - 1 < β), mul_zero, mul_zero, zero_mul]
  simp_rw [hinner]
  rw [← zero_add (∑ j₁ ∈ Finset.Ico (β + 1) k, _)]
  have hzero :
      ∑ j₁ ∈ Finset.Ico 2 (β + 1),
        ∑ j' ∈ decreasingChains β j₁, ∑ i₀ ∈ Finset.range (n - β),
          (coeff 1 f) ^ (k * i₀) *
            (chainLeadTerm f (n - i₀ - 1) β j' * coeff k (f ^ j₁)) * S j' (n - i₀ - 1) = 0 :=
    Finset.sum_eq_zero fun j₁ hj₁ ↦ by
      rw [decreasingChains_eq_empty_of_le (by omega)
        (by have := (Finset.mem_Ico.mp hj₁).2; omega), Finset.sum_empty]
  rw [← hzero, Finset.sum_Ico_consecutive _ (by omega : 2 ≤ β + 1) (by omega : β + 1 ≤ k),
    compMultinomialTerm_def, sum_decreasingChains_succ (by omega : 0 < β)]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j' hj' ↦ ?_
  have hj'_mem := (mem_decreasingChains_iff β j₁ (by omega) j').mp hj'
  rw [nestedRangeSum_cons_chain (coeff 1 f) j', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ hi₀ ↦ ?_
  rw [Finset.mem_range] at hi₀
  have hpow :
      (coeff 1 f) ^ (k * i₀) * (chainLeadTerm f (n - i₀ - 1) β j' * coeff k (f ^ j₁)) =
        chainLeadTerm f n (β + 1) (Fin.cons k j') * (coeff 1 f) ^ ((k - 1) * i₀) := by
    rw [chainLeadTerm_def]; split_ifs with hpos; swap; · omega
    rw [chainLeadTerm_cons _ (by omega : 0 < β) j', hj'_mem.head (by omega)]
    have hki : k * i₀ = (k - 1) * i₀ + i₀ := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ k); nlinarith
    have hexp : k * i₀ + (n - i₀ - 1 - β) = n - (β + 1) + (k - 1) * i₀ := by omega
    have hpow' : (coeff 1 f) ^ (k * i₀) * (coeff 1 f) ^ (n - i₀ - 1 - β) =
        (coeff 1 f) ^ (n - (β + 1)) * (coeff 1 f) ^ ((k - 1) * i₀) := by
      rw [← pow_add, hexp, pow_add]
    calc _ = ((coeff 1 f) ^ (k * i₀) * (coeff 1 f) ^ (n - i₀ - 1 - β)) *
          (coeff (j' ⟨β - 1, _⟩) f *
            ∏ m : Fin (β - 1), coeff (j' ⟨m.1, _⟩) (f ^ j' ⟨m.1 + 1, _⟩)) *
          coeff k (f ^ j₁) := by ring
      _ = _ := by rw [hpow']; ring
  rw [hpow]; ring

/-- Core identity behind Theorem 7.1.1 (`main.tex:748-788`): for $f \in \mathbb{X}(R)$, $k \ge 3$,
and $n \ge 1$,
$$P_k^{(n)} = \sum_{\alpha = 2}^{k - 1} A_{\alpha, k}.$$ -/
theorem iterPolyTerm_eq_sum_compMultinomialTerm {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    iterPolyTerm f k n = ∑ α ∈ Finset.Ico 2 k, compMultinomialTerm f n α k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    rw [iterPolyTerm_def]
    have hsplit_inner : ∀ i₀ ∈ Finset.range (n - 1),
        ∑ j₁ ∈ Finset.Ico 2 k, coeff j₁ (compIter f (n - i₀ - 1)) * coeff k (f ^ j₁) =
          (∑ j₁ ∈ Finset.Ico 2 k,
            coeff j₁ f * iterLeadFactor (coeff 1 f) j₁ (n - i₀ - 1) * coeff k (f ^ j₁)) +
          ∑ j₁ ∈ Finset.Ico 3 k,
            (∑ β ∈ Finset.Ico 2 j₁, compMultinomialTerm f (n - i₀ - 1) β j₁) *
              coeff k (f ^ j₁) := by
      intro i₀ hi₀
      have hni : 1 ≤ n - i₀ - 1 := by rw [Finset.mem_range] at hi₀; omega
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k),
        coeff_compIter_eq_recursive hf le_rfl hni, iterPolyTerm_two, add_zero]
      conv_rhs => arg 1; rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k)]
      rw [show (2 + 1 : ℕ) = 3 by rfl]
      have hrest :
          ∑ j₁ ∈ Finset.Ico 3 k, coeff j₁ (compIter f (n - i₀ - 1)) * coeff k (f ^ j₁) =
            (∑ j₁ ∈ Finset.Ico 3 k,
              coeff j₁ f * iterLeadFactor (coeff 1 f) j₁ (n - i₀ - 1) * coeff k (f ^ j₁)) +
            ∑ j₁ ∈ Finset.Ico 3 k,
              (∑ β ∈ Finset.Ico 2 j₁, compMultinomialTerm f (n - i₀ - 1) β j₁) *
                coeff k (f ^ j₁) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
        have hj₁' := Finset.mem_Ico.mp hj₁
        rw [coeff_compIter_eq_recursive hf (by omega : 2 ≤ j₁) hni, ih j₁ hj₁'.2 hj₁'.1 hni]
        ring
      rw [hrest]; ring
    have houter :
        ∑ i₀ ∈ Finset.range (n - 1),
          (coeff 1 f) ^ (k * i₀) *
            ∑ j₁ ∈ Finset.Ico 2 k, coeff j₁ (compIter f (n - i₀ - 1)) * coeff k (f ^ j₁) =
          (∑ i₀ ∈ Finset.range (n - 1),
            (coeff 1 f) ^ (k * i₀) *
              ∑ j₁ ∈ Finset.Ico 2 k,
                coeff j₁ f * iterLeadFactor (coeff 1 f) j₁ (n - i₀ - 1) * coeff k (f ^ j₁)) +
          ∑ i₀ ∈ Finset.range (n - 1),
            (coeff 1 f) ^ (k * i₀) *
              ∑ j₁ ∈ Finset.Ico 3 k,
                (∑ β ∈ Finset.Ico 2 j₁, compMultinomialTerm f (n - i₀ - 1) β j₁) *
                  coeff k (f ^ j₁) :=
      (Finset.sum_congr rfl fun i₀ hi₀ ↦ by rw [hsplit_inner i₀ hi₀, mul_add]).trans
        Finset.sum_add_distrib
    rw [houter, iterPolyTerm_two_eq_compMultinomialTerm hk f]
    have hinner_swap : ∀ i₀,
        ∑ j₁ ∈ Finset.Ico 3 k,
          (∑ β ∈ Finset.Ico 2 j₁, compMultinomialTerm f (n - i₀ - 1) β j₁) * coeff k (f ^ j₁) =
          ∑ β ∈ Finset.Ico 2 (k - 1),
            ∑ j₁ ∈ Finset.Ico (β + 1) k,
              compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁) := fun i₀ ↦ by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij' (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
        (fun q _ ↦ (⟨q.2, q.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ (fun p _ ↦ by cases p; rfl)
        (fun q _ ↦ by cases q; rfl) (fun _ _ ↦ rfl)
      · intro p hp; rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_Ico] at hp1 hp2; rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico]
        exact ⟨⟨hp2.1, Nat.lt_of_lt_of_le hp2.2 (Nat.le_sub_one_of_lt hp1.2)⟩,
          ⟨Nat.succ_le_of_lt hp2.2, hp1.2⟩⟩
      · intro q hq; rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
        rw [Finset.mem_Ico] at hq1 hq2; rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico]
        exact ⟨⟨Nat.le_trans (by omega : 3 ≤ q.1 + 1) hq2.1, hq2.2⟩,
          ⟨hq1.1, Nat.lt_of_succ_le hq2.1⟩⟩
    have hswap :
        ∑ i₀ ∈ Finset.range (n - 1), (coeff 1 f) ^ (k * i₀) *
            ∑ j₁ ∈ Finset.Ico 3 k,
              (∑ β ∈ Finset.Ico 2 j₁, compMultinomialTerm f (n - i₀ - 1) β j₁) *
                coeff k (f ^ j₁) =
          ∑ β ∈ Finset.Ico 2 (k - 1), ∑ i₀ ∈ Finset.range (n - 1), (coeff 1 f) ^ (k * i₀) *
              ∑ j₁ ∈ Finset.Ico (β + 1) k,
                compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁) :=
      (Finset.sum_congr rfl fun i₀ _ ↦ by rw [hinner_swap i₀, Finset.mul_sum]).trans
        Finset.sum_comm
    have hterm :
        ∑ β ∈ Finset.Ico 2 (k - 1), ∑ i₀ ∈ Finset.range (n - 1), (coeff 1 f) ^ (k * i₀) *
            ∑ j₁ ∈ Finset.Ico (β + 1) k,
              compMultinomialTerm f (n - i₀ - 1) β j₁ * coeff k (f ^ j₁) =
          ∑ β ∈ Finset.Ico 2 (k - 1), compMultinomialTerm f n (β + 1) k :=
      Finset.sum_congr rfl fun β hβ ↦
        iterPolyTerm_step_compMultinomial f (Finset.mem_Ico.mp hβ).1 (Finset.mem_Ico.mp hβ).2
    have hshift :
        ∑ β ∈ Finset.Ico 2 (k - 1), compMultinomialTerm f n (β + 1) k =
          ∑ α ∈ Finset.Ico 3 k, compMultinomialTerm f n α k :=
      Finset.sum_bij' (fun β _ ↦ β + 1) (fun α _ ↦ α - 1)
        (fun _ hβ ↦ by rw [Finset.mem_Ico] at hβ ⊢; omega)
        (fun _ hα ↦ by rw [Finset.mem_Ico] at hα ⊢; omega)
        (fun _ _ ↦ by omega) (fun _ hα ↦ by rw [Finset.mem_Ico] at hα; omega) (fun _ _ ↦ rfl)
    rw [hswap, hterm, hshift, Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < k)]

/-- Theorem 7.1.1 (``, `main.tex:539-566`, expanded form):
for $f \in \mathbb{X}(R)$,
- if $k = 1$, $f_1^{(n)} = a_1^n$ (for all $n \in \mathbb{N}$);
- if $k = 2$, $f_2^{(n)} = a_2 a_1^{n-1} \sum_{i=0}^{n-1} a_1^i$ (for all $n \in \mathbb{N}$);
- if $k \ge 3$ and $n \ge 1$,
  $f_k^{(n)} = a_k a_1^{n-1} \sum_{i=0}^{n-1} a_1^{(k-1)i} +
    \sum_{\alpha=2}^{k-1} A_{\alpha, k}$. -/
theorem compIter_coeff_eq_multinomial {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) :
    (∀ n : ℕ, coeff 1 (compIter f n) = (coeff 1 f) ^ n) ∧
    (∀ n : ℕ,
      coeff 2 (compIter f n) =
        coeff 2 f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ i) ∧
    (∀ k n : ℕ, 3 ≤ k → 1 ≤ n →
      coeff k (compIter f n) =
        coeff k f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ ((k - 1) * i) +
          ∑ α ∈ Finset.Ico 2 k, compMultinomialTerm f n α k) := by
  refine ⟨fun n ↦ coeff_one_compIter hf n, fun n ↦ ?_, fun k n hk hn ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [compIter_zero, coeff_X]
    · rw [coeff_compIter_eq_recursive hf le_rfl hn, iterPolyTerm_two, add_zero, iterLeadFactor_def]
      simp only [Nat.sub_one, Nat.pred_succ, mul_one, mul_assoc]
  · rw [coeff_compIter_eq_recursive hf (by omega : 2 ≤ k) hn,
      iterPolyTerm_eq_sum_compMultinomialTerm hf hk hn, iterLeadFactor_def]
    simp only [mul_assoc, mul_comm _ (k - 1)]

/-- Compact-form statement of Theorem 7.1.1 (`main.tex:555-565`): for $f \in \mathbb{X}(R)$,
$k \ge 3$, and $n \ge 1$,
$$f_k^{(n)} = a_k a_1^{n-1} \sum_{i=0}^{n-1} a_1^{(k-1)i} +
  \sum_{\alpha=2}^{k-1} \mathrm{compMultinomialCompact}\,f\,n\,\alpha\,k.$$ -/
theorem compIter_coeff_eq_multinomial_compact {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    coeff k (compIter f n) =
      coeff k f * (coeff 1 f) ^ (n - 1) * ∑ i ∈ Finset.range n, (coeff 1 f) ^ ((k - 1) * i) +
        ∑ α ∈ Finset.Ico 2 k, compMultinomialCompact f n α k := by
  rw [(compIter_coeff_eq_multinomial hf).2.2 k n hk hn]
  congr 1
  exact Finset.sum_congr rfl fun α _ ↦
    (compMultinomialCompact_eq_compMultinomialTerm f n α k).symm

/-- Universal integer multivariate polynomial in $(a_1, \dots, a_{k-\alpha+1})$ expressing
`chainLeadTerm f n α j` when $2 \le \alpha \le k - 1$ and
$j \in \mathrm{decreasingChains}\,\alpha\,k$ (using Lemma 8.2.1 `decreasingChain_gap_le` and
Theorem 2.2.2(iii) `multinomialMvPoly`). -/
noncomputable def chainLeadTermMvPoly (n α k : ℕ) (j : Fin α → ℕ) :
    MvPolynomial (Fin (k - α + 1)) ℤ :=
  if h : 0 < α then
    (MvPolynomial.X ⟨0, Nat.succ_pos _⟩) ^ (n - α) *
      (if hlast : j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩ - 1 < k - α + 1 then
        MvPolynomial.X ⟨j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩ - 1, hlast⟩
      else 0) *
      ∏ m : Fin (α - 1),
        if hgap : j ⟨m.1, by omega⟩ - j ⟨m.1 + 1, by omega⟩ + 1 ≤ k - α + 1 then
          MvPolynomial.rename (Fin.castLE hgap)
            (multinomialMvPoly (j ⟨m.1 + 1, by omega⟩) (j ⟨m.1, by omega⟩))
        else 0
  else 0

/-- Unfolded definition of `chainLeadTermMvPoly`. -/
lemma chainLeadTermMvPoly_def (n α k : ℕ) (j : Fin α → ℕ) :
    chainLeadTermMvPoly n α k j =
      if h : 0 < α then
        (MvPolynomial.X ⟨0, Nat.succ_pos _⟩) ^ (n - α) *
          (if hlast : j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩ - 1 < k - α + 1 then
            MvPolynomial.X ⟨j ⟨α - 1, Nat.sub_lt h zero_lt_one⟩ - 1, hlast⟩
          else 0) *
          ∏ m : Fin (α - 1),
            if hgap : j ⟨m.1, by omega⟩ - j ⟨m.1 + 1, by omega⟩ + 1 ≤ k - α + 1 then
              MvPolynomial.rename (Fin.castLE hgap)
                (multinomialMvPoly (j ⟨m.1 + 1, by omega⟩) (j ⟨m.1, by omega⟩))
            else 0
      else 0 := by
  simp only [chainLeadTermMvPoly]

/-- Universal integer multivariate polynomial in $(a_1, \dots, a_{k-\alpha+1})$ expressing
$A_{\alpha, k} = \mathrm{compMultinomialTerm}\,f\,n\,\alpha\,k$ (`main.tex:555, 788`). -/
noncomputable def compMultinomialTermMvPoly (n α k : ℕ) :
    MvPolynomial (Fin (k - α + 1)) ℤ :=
  ∑ j ∈ decreasingChains α k,
    chainLeadTermMvPoly n α k j *
      nestedRangeSum
        (fun i : Fin α → ℕ ↦
          ∏ m : Fin α, (MvPolynomial.X ⟨0, Nat.succ_pos _⟩) ^ ((j m - 1) * i m)) n

/-- Polynomiality of $B_{\alpha, k}(j)$ in $(a_1, \dots, a_{k - \alpha + 1})$ when
$2 \le \alpha \le k - 1$ and $j \in \mathrm{decreasingChains}\,\alpha\,k$. -/
theorem chainLeadTerm_eq_eval_mvPoly {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n α k : ℕ} (hα : 2 ≤ α) (_hαk : α ≤ k - 1)
    {j : Fin α → ℕ} (hj : j ∈ decreasingChains α k) :
    chainLeadTerm f n α j =
      MvPolynomial.eval (fun d : Fin (k - α + 1) ↦ coeff (d.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (chainLeadTermMvPoly n α k j)) := by
  have hj' : IsStrictDecrChain k α j := (mem_decreasingChains_iff α k (by omega) j).mp hj
  have hlast_ge : 2 ≤ j ⟨α - 1, by omega⟩ := hj'.two_le ⟨α - 1, by omega⟩
  have hlast_le : j ⟨α - 1, by omega⟩ ≤ k - (α - 1) := hj'.upper_bound ⟨α - 1, by omega⟩
  have hlast_lt : j ⟨α - 1, by omega⟩ - 1 < k - α + 1 := by omega
  rw [chainLeadTerm_def, chainLeadTermMvPoly_def]
  split_ifs with hpos₁
  · simp only [map_mul, map_pow, map_prod, MvPolynomial.map_X, MvPolynomial.eval_X]
    congr 1
    · congr 1
      by_cases hlast' : j ⟨α - 1, Nat.sub_lt hpos₁ zero_lt_one⟩ - 1 < k - α + 1
      · simp [show (j ⟨α - 1, Nat.sub_lt hpos₁ zero_lt_one⟩ - 1) + 1 =
          j ⟨α - 1, Nat.sub_lt hpos₁ zero_lt_one⟩ by omega]
      · exact absurd hlast_lt hlast'
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hgap : j ⟨m.1, by omega⟩ - j ⟨m.1 + 1, by omega⟩ ≤ k - α := by
        simpa using decreasingChain_gap_le hj' (by omega : 1 ≤ m.1 + 1) (by omega : m.1 + 1 < α)
      have hgap1 : j ⟨m.1, by omega⟩ - j ⟨m.1 + 1, by omega⟩ + 1 ≤ k - α + 1 := by omega
      split_ifs with hgap'
      · rw [MvPolynomial.map_rename, MvPolynomial.eval_rename]
        have hge1 : 1 ≤ j ⟨m.1 + 1, by omega⟩ :=
          le_trans (by omega) (hj'.two_le ⟨m.1 + 1, by omega⟩)
        have hle : j ⟨m.1 + 1, by omega⟩ ≤ j ⟨m.1, by omega⟩ :=
          Nat.le_of_lt (hj'.strictAnti (by simp [Fin.lt_def]))
        rw [coeff_pow_eq_eval_multinomialMvPoly hf hge1 hle]; rfl
      · exact absurd hgap1 hgap'
  · omega

/-- Polynomiality of $A_{\alpha, k}$ (Theorem 7.1.1, `main.tex:555, 788`): for $f \in \mathbb{X}(R)$
and $2 \le \alpha \le k - 1$, $A_{\alpha, k}$ is the evaluation of `compMultinomialTermMvPoly n α k`
at $(a_1, \dots, a_{k - \alpha + 1})$. -/
theorem compMultinomialTerm_eq_eval_mvPoly {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f ∈ zeroConstSeries R) {n α k : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    compMultinomialTerm f n α k =
      MvPolynomial.eval (fun d : Fin (k - α + 1) ↦ coeff (d.1 + 1) f)
        (MvPolynomial.map (Int.castRingHom R) (compMultinomialTermMvPoly n α k)) := by
  rw [compMultinomialTerm_def, compMultinomialTermMvPoly]
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [chainLeadTerm_eq_eval_mvPoly hf hα hαk hj]
  congr 1
  rw [nestedRangeSum_eq_sum_simplexTuples, nestedRangeSum_eq_sum_simplexTuples]
  simp only [map_sum, map_prod, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X]

end MainTheorem711

end Papers.arxiv_2103_02427
