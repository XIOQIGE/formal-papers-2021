module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Papers.arxiv_2103_07831.FaaDiBruno
public import Papers.arxiv_2103_07831.NuIdentity

import Papers.arxiv_2103_07831.ProductIdentity

/-!
# Taylor Coefficient Theorem for Implicit Zeros with General Base Function

This module formalizes Theorem `\ref{t phi F}` (`\eqref{phi F}`) from Section 3 of Mario
DeFranco, *On Taylor series of zeros with general base function* (`arXiv:2103.07831v1`,
`main.tex`, lines 423–526):
$$
\partial(\phi, I) = F\Bigl(\sum_{m \in I} \gamma_m, |I| - 1, 1\Bigr)
$$
for any nonempty ordered multiset $I \in \mathrm{List}(\mathrm{Fin}\, d)$ and holomorphic implicit
zero $\phi : \mathbb{C}^d \to L$ of $g(z^1) + \sum_{i=1}^d a_i z^{\gamma_i} = 0$ near
$\mathbf{a} = \mathbf{0}$ with $\phi(\mathbf{0}) = \alpha$ and $g'(\alpha^1) \neq 0$.

## Main declarations

- `Papers.arxiv_2103_07831.partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF`:
  ordered-multiset form of `\eqref{phi F}` (``).
- `Papers.arxiv_2103_07831.partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF`:
  multi-index form of `\eqref{phi F}`.
- `Papers.arxiv_2103_07831.holomorphicTaylorCoeff_implicit_zero_eq_taylorZeroCoeffF`:
  multivariate Cauchy–Taylor coefficient form of `\eqref{phi F}`.
- `Papers.arxiv_2103_07831.partialDerivTuple_implicit_zero_eq_tsum`:
  infinite-series `CompSeq` form of `\eqref{phi F}`.
- `Papers.arxiv_2103_07831.taylorZeroCoeffF_witness_two`:
  explicit non-vacuity witness at order $2$ on the non-principal sheet $n = 1$ of `LogSurface`.
- `Papers.arxiv_2103_07831.taylorZeroCoeffF_line_415_mu2_typo_counterexample`:
  concrete counterexample showing the `main.tex` lines 415 and 468 $\sum_{i \ge 2} \mu_2$ typo
  differs from $\partial(\phi, I)$ under both finite-sum and infinite-sum readings.

## Source correspondence

- `main.tex` (`arXiv:2103.07831v1`, Section 3, lines 410–526):
  - Theorem `\ref{t phi F}`, equation `\eqref{phi F}` (lines 423–428):
    `partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF`,
    `partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF`,
    `holomorphicTaylorCoeff_implicit_zero_eq_taylorZeroCoeffF`,
    `partialDerivTuple_implicit_zero_eq_tsum`.
  - Lines 430–525: inductive proof using `implicit_zero_deriv_one_eq_neg_div`,
    `implicit_zero_deriv_eq`, `sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset`,
    `ringChoose_add`, and tail-composition coefficient cancellation (`compTailSum` /
    `compTailWeight`).

## Formalization Notes

- In `main.tex` lines 415 and 468, the exponent of $c_1$ in the denominator of $F(x, r, a)$ is
  printed as $r + 1 + \sum_{i \ge 2} \mu_2$ (rather than matching the summation index as in lines
  500, 507, 566, 568, and 572). `taylorZeroCoeffF_line_415_mu2_typo_counterexample` exhibits a
  genuine implicit zero on $d = 1$ with $g(z) = 2(z - 1) + (z - 1)^3$ at $\alpha = (1, 0, 0)$ where
  both finite (`Icc 2 (r + 1)`) and infinite (`∑'`) literal readings of $\sum_{i \ge 2} \mu_2$ yield
  $3/4 \ne 3/8 = \partial(\phi, [0, 0, 0])$.
-/

public section

namespace Papers.arxiv_2103_07831

open Filter Topology
open scoped Finset
open Combinatorics (zChoose zChoose_natCast_right zChoose_of_neg zChoose_zero_left)

/-! ### 1. Composition tail-sequence helpers and binomial identities -/

private lemma compTailSum_le_weight (μ : ℕ →₀ ℕ) : compTailSum μ ≤ compTailWeight μ := by
  rw [compTailSum_def, compTailWeight_def, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact Nat.le_mul_of_pos_left (μ i) (by omega)
  · exact le_rfl

private lemma compTailSum_add (μ₁ μ₂ : ℕ →₀ ℕ) :
    compTailSum (μ₁ + μ₂) = compTailSum μ₁ + compTailSum μ₂ := by
  rw [compTailSum_def, compTailSum_def, compTailSum_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by split_ifs <;> simp)

private lemma compTailWeight_add (μ₁ μ₂ : ℕ →₀ ℕ) :
    compTailWeight (μ₁ + μ₂) = compTailWeight μ₁ + compTailWeight μ₂ := by
  rw [compTailWeight_def, compTailWeight_def, compTailWeight_def]
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by split_ifs <;> simp [mul_add])

private lemma compTailSum_erase_one (μ : ℕ →₀ ℕ) : compTailSum (μ.erase 1) = compTailSum μ := by
  classical
  rw [compTailSum_def, compTailSum_def, Finsupp.sum, Finsupp.sum, Finsupp.support_erase]
  refine Finset.sum_subset_zero_on_sdiff (Finset.erase_subset 1 μ.support)
    (fun i hi ↦ by
      have hi1 : i = 1 := by
        by_contra hne
        exact (Finset.mem_sdiff.mp hi).2
          (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hi).1⟩)
      subst hi1; simp)
    (fun i hi ↦ by simp [Finsupp.erase_ne (Finset.mem_erase.mp hi).1])

private lemma compTailWeight_erase_one (μ : ℕ →₀ ℕ) :
    compTailWeight (μ.erase 1) = compTailWeight μ := by
  classical
  rw [compTailWeight_def, compTailWeight_def, Finsupp.sum, Finsupp.sum, Finsupp.support_erase]
  refine Finset.sum_subset_zero_on_sdiff (Finset.erase_subset 1 μ.support)
    (fun i hi ↦ by
      have hi1 : i = 1 := by
        by_contra hne
        exact (Finset.mem_sdiff.mp hi).2
          (Finset.mem_erase.mpr ⟨hne, (Finset.mem_sdiff.mp hi).1⟩)
      subst hi1; simp)
    (fun i hi ↦ by simp [Finsupp.erase_ne (Finset.mem_erase.mp hi).1])

private lemma compTailSum_single_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    compTailSum (Finsupp.single k 1) = 1 := by
  rw [compTailSum_def, Finsupp.sum_single_index (by simp)]; simp [hk]

private lemma compTailWeight_single_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    compTailWeight (Finsupp.single k 1) = k - 1 := by
  rw [compTailWeight_def, Finsupp.sum_single_index (by simp)]; simp [hk]

private lemma compSeqFinset_apply_zero {r : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ compSeqFinset r) :
    μ 0 = 0 := by
  by_contra h0
  have := Finset.mem_Icc.mp ((mem_compSeqFinset_iff.mp hμ).1 (Finsupp.mem_support_iff.mpr h0))
  omega

private lemma erase_one_support_subset {r : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ compSeqFinset r) :
    (μ.erase 1).support ⊆ Finset.Icc 2 (r + 1) := fun i hi ↦ by
  rw [Finsupp.support_erase, Finset.mem_erase] at hi
  have := Finset.mem_Icc.mp ((mem_compSeqFinset_iff.mp hμ).1 hi.2)
  exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩

private lemma apply_one_compSeqFinset {r : ℕ} {μ : ℕ →₀ ℕ} (hμ : μ ∈ compSeqFinset r) :
    μ 1 + compTailSum μ = r := by
  rw [apply_one_add_compTailSum (compSeqFinset_apply_zero hμ), (mem_compSeqFinset_iff.mp hμ).2]

private lemma prod_Icc_erase_one (c : ℕ → ℂ) (r : ℕ) (μ : ℕ →₀ ℕ) :
    ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ (μ.erase 1 i) / (((μ.erase 1 i).factorial : ℂ))) =
      ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) :=
  Finset.prod_congr rfl fun i hi ↦ by rw [Finsupp.erase_ne (by have := Finset.mem_Icc.mp hi; omega)]

private lemma prod_Icc_mono {c : ℕ → ℂ} {r R : ℕ} (hr : r ≤ R) {μ : ℕ →₀ ℕ}
    (hsupp : μ.support ⊆ Finset.Icc 2 (r + 1)) :
    ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) =
      ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := by
  symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right (by omega)) fun i _ hi ↦ ?_
  have h0 : μ i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hsupp hs)
  simp [h0]

private noncomputable def tailFinset (R : ℕ) : Finset (ℕ →₀ ℕ) :=
  (Finset.univ : Finset (Finset.Icc 2 (R + 1) → Fin (R + 1))).image
    (fun f ↦ Finsupp.onFinset (Finset.Icc 2 (R + 1))
      (fun i ↦ if h : i ∈ Finset.Icc 2 (R + 1) then (f ⟨i, h⟩ : ℕ) else 0)
      (fun _ hi ↦ by by_contra hnot; simp [hnot] at hi))

private lemma mem_tailFinset_iff {R : ℕ} {μ : ℕ →₀ ℕ} :
    μ ∈ tailFinset R ↔ μ.support ⊆ Finset.Icc 2 (R + 1) ∧ ∀ i, μ i ≤ R := by
  simp only [tailFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hi
      by_contra hnot; simp [hnot] at hi
    · rw [Finsupp.onFinset_apply]; split_ifs with hi
      · exact Nat.le_of_lt_succ (f ⟨i, hi⟩).isLt
      · exact Nat.zero_le _
  · rintro ⟨hsupp, hle⟩
    refine ⟨fun i ↦ ⟨μ i.1, Nat.lt_succ_of_le (hle i.1)⟩, ?_⟩
    ext j; rw [Finsupp.onFinset_apply]; split_ifs with hj
    · rfl
    · exact (Finsupp.notMem_support_iff.mp fun hs ↦ hj (hsupp hs)).symm

private lemma tailFinset_sum_weight_Icc {R : ℕ} {ν : ℕ →₀ ℕ}
    (hsupp : ν.support ⊆ Finset.Icc 2 (R + 1)) :
    ∑ k ∈ Finset.Icc 2 (R + 1), (k : ℂ) * (ν k : ℂ) =
      (compTailSum ν : ℂ) + (compTailWeight ν : ℂ) := by
  have hS : compTailSum ν = ∑ k ∈ Finset.Icc 2 (R + 1), ν k := by
    rw [compTailSum_def, Finsupp.sum,
      Finset.sum_subset hsupp (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
  have hW : compTailWeight ν = ∑ k ∈ Finset.Icc 2 (R + 1), (k - 1) * ν k := by
    rw [compTailWeight_def, Finsupp.sum,
      Finset.sum_subset hsupp (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.mp hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).1]
  rw [hS, hW]; push_cast; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring

private lemma smeval_descPochhammer_complex (k : ℕ) (x : ℂ) :
    (descPochhammer ℤ k).smeval x = (descPochhammer ℂ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih]

private lemma descPochhammer_eval_eq_factorial_mul_choose (k : ℕ) (x : ℂ) :
    (descPochhammer ℂ k).eval x = (k.factorial : ℂ) * Ring.choose x k := by
  rw [← smeval_descPochhammer_complex, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

private lemma descPochhammer_succ_eval_eq_mul_sub_one (m : ℕ) (y : ℂ) :
    (descPochhammer ℂ (m + 1)).eval y = y * (descPochhammer ℂ m).eval (y - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, descPochhammer_succ_right,
      Polynomial.eval_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast; ring

private lemma nat_mul_zChoose_eq (x : ℂ) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℂ) * zChoose x (K : ℤ) = x * zChoose (x - 1) ((K - 1 : ℕ) : ℤ) := by
  rw [zChoose_natCast_right, zChoose_natCast_right]
  have hfac : ((K - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K - 1))
  apply mul_left_cancel₀ hfac
  have hKeq : (K - 1) + 1 = K := Nat.sub_add_cancel hK
  have hfacK : ((K - 1).factorial : ℂ) * (K : ℂ) = (K.factorial : ℂ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_factorial_pred (by omega : K ≠ 0))
  calc ((K - 1).factorial : ℂ) * ((K : ℂ) * Ring.choose x K)
      = (K.factorial : ℂ) * Ring.choose x K := by rw [← mul_assoc, hfacK]
    _ = (descPochhammer ℂ K).eval x := (descPochhammer_eval_eq_factorial_mul_choose K x).symm
    _ = x * (descPochhammer ℂ (K - 1)).eval (x - 1) := by
        conv_lhs => rw [← hKeq]; exact descPochhammer_succ_eval_eq_mul_sub_one (K - 1) x
    _ = x * (((K - 1).factorial : ℂ) * Ring.choose (x - 1) (K - 1)) := by
        rw [descPochhammer_eval_eq_factorial_mul_choose]
    _ = ((K - 1).factorial : ℂ) * (x * Ring.choose (x - 1) (K - 1)) := by ring

private lemma zChoose_add_of_le {R : ℕ} {k : ℤ} (hkR : k ≤ R) (a b : ℂ) :
    ∑ j ∈ Finset.range (R + 1), zChoose a j * zChoose b (k - j) = zChoose (a + b) k := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    rw [zChoose_natCast_right, ringChoose_add]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (R + 1) :=
      Finset.range_mono (by exact_mod_cast Nat.add_le_add_right (Int.ofNat_le.mp hkR) 1)
    rw [← Finset.sum_subset hsub (fun j _ hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [zChoose_of_neg _ (by omega : ((k : ℕ) : ℤ) - (j : ℤ) < 0), mul_zero])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zChoose_natCast_right, show (k : ℤ) - j = ((k - j : ℕ) : ℤ) from by omega,
      zChoose_natCast_right]
  · rw [zChoose_of_neg _ (lt_of_not_ge hk)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hk_neg : k < 0 := lt_of_not_ge hk
    rw [zChoose_of_neg _ (by omega : k - (j : ℤ) < 0), mul_zero]

private lemma fin_sum_getElem_eq_map_sum {α M : Type*} [AddCommMonoid M] (L : List α)
    (f : α → M) : (∑ p : Fin L.length, f L[p]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact (Fintype.sum_equiv (finCongr List.length_cons) _
      (fun q : Fin (xs.length + 1) ↦ f (x :: xs)[q.1]) fun _ ↦ rfl).trans
      (by rw [Fin.sum_univ_succ]; rfl)

private lemma map_sum_eraseIdx_add_getElem {α M : Type*} [AddCommMonoid M] (I : List α)
    (f : α → M) (p : Fin I.length) : ((I.eraseIdx p).map f).sum + f I[p] = (I.map f).sum := by
  induction I with
  | nil => exact Fin.elim0 p
  | cons x xs ih =>
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · simp [add_comm]
    · change f x + ((xs.eraseIdx q).map f).sum + f xs[q] = f x + (xs.map f).sum
      rw [add_assoc, ih q]

private lemma list_part_lt_length {d k : ℕ} {L : List (Fin d)} (s : setPartitionsFin L.length k)
    (hk : 2 ≤ k) (i : Fin k) : (multisetPartOfSetPart L s i).length < L.length := by
  rw [length_multisetPartOfSetPart]
  obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (by simp [Fin.ext_iff] at h; exact h.symm)⟩
  have hj_pos := (s.nonempty j).card_pos
  have htot : ∑ m : Fin k, (s.parts m).card = L.length := by simpa using s.sum_card_parts
  have hpair : (s.parts i).card + (s.parts j).card ≤ ∑ m : Fin k, (s.parts m).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    omega
  omega

private lemma cpow_sub_nat_add_eraseIdx {d : ℕ} (α : LogSurface) (γ : Fin d → ℂ)
    {I : List (Fin d)} (p : Fin I.length) (k : ℕ) (K : ℂ) :
    α.cpow (γ I[p] - k) * α.cpow (((I.eraseIdx p).map γ).sum) *
        α.cpow (-(K - (((k : ℤ) : ℂ) - 1))) =
      α.cpow ((I.map γ).sum) * α.cpow (-(K + 1)) := by
  rw [← α.cpow_add, ← α.cpow_add, ← α.cpow_add]
  congr 1
  have hsum : γ I[p] + ((I.eraseIdx p).map γ).sum = (I.map γ).sum := by
    rw [add_comm]; exact map_sum_eraseIdx_add_getElem I γ p
  rw [← hsum]
  push_cast
  ring

/-! ### 2. Three-term decomposition for the inductive step of Theorem `\ref{t phi F}` -/

private noncomputable def taylorCommonTerm (α : LogSurface) (c : ℕ → ℂ) (x : ℂ) (R : ℕ)
    (ν : ℕ →₀ ℕ) : ℂ :=
  α.cpow x * (-1 : ℂ) ^ (R - compTailSum ν) * zChoose x ((R : ℤ) - compTailWeight ν) *
    ((R - 1 + compTailSum ν).factorial : ℂ) *
    (α.cpow (-((R : ℤ) - compTailWeight ν)) / (c 1) ^ (R + compTailSum ν)) *
    ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ))

private lemma taylorCommonTerm_eq_zero_of_lt {α : LogSurface} {c : ℕ → ℂ} {x : ℂ} {R : ℕ}
    {ν : ℕ →₀ ℕ} (hwt : R < compTailWeight ν) :
    taylorCommonTerm α c x R ν = 0 := by
  simp [taylorCommonTerm, zChoose_of_neg _ (by omega : (R : ℤ) - compTailWeight ν < 0)]

private lemma inductive_term1_eq_sum_tailFinset {d : ℕ} (α : LogSurface) (c : ℕ → ℂ)
    (γ : Fin d → ℂ) {I : List (Fin d)} (hI : 2 ≤ I.length) :
    (∑ p : Fin I.length, ∑ k ∈ Finset.Icc 1 (I.length - 1),
      (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
        taylorZeroCoeffF α c (((I.eraseIdx p).map γ).sum) (I.length - 2) k) =
      ∑ ν ∈ tailFinset (I.length - 1),
        (((I.length - 1 : ℕ) : ℂ) - (compTailWeight ν : ℂ)) *
          taylorCommonTerm α c (I.map γ).sum (I.length - 1) ν := by
  let R := I.length - 1
  let r := I.length - 2
  let x := (I.map γ).sum
  have hR1 : 1 ≤ R := by omega
  have hrR : r + 1 = R := by omega
  have hp_rew : ∀ p : Fin I.length,
      (∑ k ∈ Finset.Icc 1 R,
        (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
          taylorZeroCoeffF α c (((I.eraseIdx p).map γ).sum) r k) =
      ∑ μ ∈ compSeqFinset r,
        (if compTailWeight μ ≤ r then
          (γ I[p] * (∑ j ∈ Finset.range R,
            zChoose (γ I[p] - 1) j *
              zChoose (((I.eraseIdx p).map γ).sum) ((r : ℤ) - compTailWeight μ - j))) *
          ((-α.cpow x) * (-1 : ℂ) ^ (μ 1) * ((r + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((R : ℤ) - compTailWeight μ)) / (c 1) ^ (R + compTailSum μ)) *
            ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)))
        else 0) := fun p ↦ by
    let X_p := ((I.eraseIdx p).map γ).sum
    have hinner : ∀ k ∈ Finset.Icc 1 R,
        (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
          taylorZeroCoeffF α c X_p r k =
        ∑ μ ∈ compSeqFinset r,
          (if compTailWeight μ ≤ r then
            (γ I[p] * (zChoose (γ I[p] - 1) ((k - 1 : ℕ) : ℤ) *
              zChoose X_p ((r : ℤ) - compTailWeight μ - ((k - 1 : ℕ) : ℤ)))) *
            ((-α.cpow x) * (-1 : ℂ) ^ (μ 1) * ((r + compTailSum μ).factorial : ℂ) *
              (α.cpow (-((R : ℤ) - compTailWeight μ)) / (c 1) ^ (R + compTailSum μ)) *
              ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)))
          else 0) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [taylorZeroCoeffF_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases hwt : compTailWeight μ ≤ r
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwt h)]
        have hpoch : (descPochhammer ℂ k).eval (γ I[p]) / ((k - 1).factorial : ℂ) =
            γ I[p] * zChoose (γ I[p] - 1) ((k - 1 : ℕ) : ℤ) := by
          have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
          have hfac : ((k - 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
          rw [← hk_eq, descPochhammer_succ_eval_eq_mul_sub_one,
            descPochhammer_eval_eq_factorial_mul_choose, zChoose_natCast_right, hk_eq]
          field_simp [hfac]
        have hcpow := cpow_sub_nat_add_eraseIdx α γ p k
          (((r : ℤ) : ℂ) - (compTailWeight μ : ℂ))
        have hK_eq :
            (((r : ℤ) : ℂ) - (compTailWeight μ : ℂ)) + 1 =
              ((R : ℤ) : ℂ) - (compTailWeight μ : ℂ) := by
          rw [← hrR]; push_cast; ring
        rw [hK_eq] at hcpow
        have hcast_k : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
        rw [hcast_k]
        calc (descPochhammer ℂ k).eval (γ I[p]) * α.cpow (γ I[p] - k) *
              ((-(α.cpow X_p) / ((k - 1).factorial : ℂ)) *
                ((-1 : ℂ) ^ (μ 1) * zChoose X_p ((r : ℤ) - compTailWeight μ - (k - 1 : ℕ)) *
                  ((r + compTailSum μ).factorial : ℂ) *
                  (α.cpow (-(((r : ℤ) : ℂ) - (compTailWeight μ : ℂ) -
                    (((k : ℤ) : ℂ) - 1))) / (c 1) ^ (r + 1 + compTailSum μ)) *
                  ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ))))
            = ((descPochhammer ℂ k).eval (γ I[p]) / ((k - 1).factorial : ℂ)) *
                (α.cpow (γ I[p] - k) * α.cpow X_p *
                  α.cpow (-(((r : ℤ) : ℂ) - (compTailWeight μ : ℂ) -
                    (((k : ℤ) : ℂ) - 1)))) *
                ((-1 : ℂ) * (-1 : ℂ) ^ (μ 1) *
                  zChoose X_p ((r : ℤ) - compTailWeight μ - (k - 1 : ℕ)) *
                  ((r + compTailSum μ).factorial : ℂ) / (c 1) ^ (R + compTailSum μ) *
                  ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) := by
                rw [hrR]; ring
          _ = (γ I[p] * zChoose (γ I[p] - 1) ((k - 1 : ℕ) : ℤ)) *
                (α.cpow x * α.cpow (-((R : ℤ) - compTailWeight μ))) *
                ((-1 : ℂ) * (-1 : ℂ) ^ (μ 1) *
                  zChoose X_p ((r : ℤ) - compTailWeight μ - (k - 1 : ℕ)) *
                  ((r + compTailSum μ).factorial : ℂ) / (c 1) ^ (R + compTailSum μ) *
                  ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) := by
                rw [hpoch, hcpow]
          _ = _ := by ring
      · rw [ite_eq_right hwt]
        have hk_neg : (r : ℤ) - compTailWeight μ - ((k : ℤ) - 1) < 0 := by omega
        simp [zChoose_of_neg _ hk_neg]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    by_cases hwt : compTailWeight μ ≤ r
    · simp only [hwt, ↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j 1⟩)
        (fun _ _ ↦ rfl)
    · simp [hwt]
  rw [Finset.sum_congr rfl (fun p _ ↦ hp_rew p), Finset.sum_comm]
  have hμ_rew : ∀ μ ∈ compSeqFinset r,
      (∑ p : Fin I.length,
        if compTailWeight μ ≤ r then
          (γ I[p] * (∑ j ∈ Finset.range R,
            zChoose (γ I[p] - 1) j *
              zChoose (((I.eraseIdx p).map γ).sum) ((r : ℤ) - compTailWeight μ - j))) *
          ((-α.cpow x) * (-1 : ℂ) ^ (μ 1) * ((r + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((R : ℤ) - compTailWeight μ)) / (c 1) ^ (R + compTailSum μ)) *
            ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)))
        else 0) =
      if compTailWeight μ ≤ r then
        (((R : ℕ) : ℂ) - (compTailWeight μ : ℂ)) *
          taylorCommonTerm α c x R (μ.erase 1)
      else 0 := fun μ hμ ↦ by
    by_cases hwt : compTailWeight μ ≤ r
    · simp only [hwt, ↓reduceIte]
      have hconv : ∀ p : Fin I.length,
          (∑ j ∈ Finset.range R,
            zChoose (γ I[p] - 1) j *
              zChoose (((I.eraseIdx p).map γ).sum) ((r : ℤ) - compTailWeight μ - j)) =
          zChoose (x - 1) ((R - compTailWeight μ - 1 : ℕ) : ℤ) := fun p ↦ by
        have hdeg : ((r : ℤ) - compTailWeight μ) ≤ r := by omega
        have harg : (γ I[p] - 1) + ((I.eraseIdx p).map γ).sum = x - 1 := by
          have hsum := map_sum_eraseIdx_add_getElem I γ p
          dsimp only [x]; linear_combination hsum
        have hcast : ((r : ℤ) - compTailWeight μ) = ((R - compTailWeight μ - 1 : ℕ) : ℤ) := by
          omega
        rw [← hcast, ← harg]
        simpa only [hrR] using
          zChoose_add_of_le (R := r) hdeg (γ I[p] - 1) (((I.eraseIdx p).map γ).sum)
      simp_rw [hconv]
      rw [← Finset.sum_mul, ← Finset.sum_mul, fin_sum_getElem_eq_map_sum I γ]
      change x * zChoose (x - 1) ((R - compTailWeight μ - 1 : ℕ) : ℤ) * _ = _
      have hK1 : 1 ≤ R - compTailWeight μ := by omega
      rw [← nat_mul_zChoose_eq x hK1, show ((R - compTailWeight μ : ℕ) : ℤ) =
        (R : ℤ) - compTailWeight μ by omega]
      have hS_le : compTailSum μ ≤ r := (compTailSum_le_weight μ).trans hwt
      have hμ1 : μ 1 = r - compTailSum μ := by have := apply_one_compSeqFinset hμ; omega
      have hpow_neg1 : -((-1 : ℂ) ^ (μ 1)) = (-1 : ℂ) ^ (R - compTailSum μ) := by
        rw [hμ1, show R - compTailSum μ = (r - compTailSum μ) + 1 by omega, pow_succ]
        ring
      have hmono :
          ∏ i ∈ Finset.Icc 2 (R + 1),
            (c i ^ (μ.erase 1 i) / ((μ.erase 1 i).factorial : ℂ)) =
            ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) := by
        rw [prod_Icc_mono (by omega : r ≤ R) (erase_one_support_subset hμ), prod_Icc_erase_one]
      have hrS : r + compTailSum μ = R - 1 + compTailSum (μ.erase 1) := by
        rw [compTailSum_erase_one]; omega
      simp only [taylorCommonTerm, compTailSum_erase_one, compTailWeight_erase_one, hmono, hrS]
      rw [show (((R - compTailWeight μ : ℕ) : ℂ)) = (R : ℂ) - (compTailWeight μ : ℂ) by
        rw [Nat.cast_sub (by omega)], ← hpow_neg1]
      ring
    · simp [hwt]
  rw [Finset.sum_congr rfl hμ_rew]
  have hfilt_lhs :
      (∑ μ ∈ compSeqFinset r,
        if compTailWeight μ ≤ r then
          ((R : ℂ) - (compTailWeight μ : ℂ)) * taylorCommonTerm α c x R (μ.erase 1)
        else 0) =
      ∑ μ ∈ (compSeqFinset r).filter (fun μ ↦ compTailWeight μ ≤ r),
        ((R : ℂ) - (compTailWeight μ : ℂ)) * taylorCommonTerm α c x R (μ.erase 1) := by
    rw [Finset.sum_filter]
  have hfilt_rhs :
      (∑ ν ∈ tailFinset R, ((R : ℂ) - (compTailWeight ν : ℂ)) * taylorCommonTerm α c x R ν) =
      ∑ ν ∈ (tailFinset R).filter (fun ν ↦ compTailWeight ν ≤ r),
        ((R : ℂ) - (compTailWeight ν : ℂ)) * taylorCommonTerm α c x R ν := by
    rw [← Finset.sum_filter_add_sum_filter_not (tailFinset R) (fun ν ↦ compTailWeight ν ≤ r),
      add_eq_left]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      have hgt : r < compTailWeight ν := lt_of_not_ge (Finset.mem_filter.mp hν).2
      by_cases hR : R = compTailWeight ν
      · simp [← hR]
      · rw [taylorCommonTerm_eq_zero_of_lt (by omega : R < compTailWeight ν), mul_zero]
  rw [hfilt_lhs, hfilt_rhs]
  refine Finset.sum_bij (fun μ _ ↦ μ.erase 1) ?_ ?_ ?_ (fun μ _ ↦ by
    rw [compTailWeight_erase_one])
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨hμ_mem, hwt⟩
    rw [Finset.mem_filter, mem_tailFinset_iff]
    refine ⟨⟨(erase_one_support_subset hμ_mem).trans (Finset.Icc_subset_Icc_right (by omega)),
      fun i ↦ ?_⟩, (compTailWeight_erase_one μ).symm ▸ hwt⟩
    by_cases hi : i = 1
    · subst hi; simp
    · rw [Finsupp.erase_ne hi]
      have hle : μ i ≤ μ.sum (fun _ v ↦ v) := by
        by_cases hm : i ∈ μ.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
        · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _
      have := (mem_compSeqFinset_iff.mp hμ_mem).2
      omega
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    have hsum1 := apply_one_compSeqFinset (Finset.mem_filter.mp hμ₁).1
    have hsum2 := apply_one_compSeqFinset (Finset.mem_filter.mp hμ₂).1
    have hS : compTailSum μ₁ = compTailSum μ₂ := by
      rw [← compTailSum_erase_one μ₁, ← compTailSum_erase_one μ₂, heq]
    ext i; by_cases hi : i = 1
    · subst hi; omega
    · have := DFunLike.congr_fun heq i; simpa [Finsupp.erase_ne hi] using this
  · intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨hν_mem, hwt⟩
    rw [mem_tailFinset_iff] at hν_mem
    have hS : compTailSum ν ≤ r := (compTailSum_le_weight ν).trans hwt
    have h0 : ν 0 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
      have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
    have h1 : ν 1 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
      have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
    have hS_eq : compTailSum ν = ν.sum (fun _ v ↦ v) := by
      have h := apply_one_add_compTailSum h0; omega
    have hw1 : compTailWeight (Finsupp.single 1 (r - compTailSum ν)) = 0 := by
      rw [compTailWeight_def, Finsupp.sum_single_index (by simp)]; simp
    refine ⟨Finsupp.single 1 (r - compTailSum ν) + ν, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply compTailWeight_le_imp_mem_compSeqFinset (by simp [h0])
      · rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          ← hS_eq]; omega
      · rw [compTailWeight_add, hw1]; omega
    · rw [compTailWeight_add, hw1]; omega
    · ext i; by_cases hi : i = 1
      · subst hi; simp [h1]
      · simp [Finsupp.erase_ne hi, Finsupp.add_apply, Ne.symm hi]

private lemma inductive_term2_k_eq_sum_tailFinset (α : LogSurface) (c : ℕ → ℂ) (x : ℂ)
    {R k : ℕ} (hR : 1 ≤ R) (hk2 : 2 ≤ k) (hkR : k ≤ R + 1) :
    (k.factorial : ℂ) * c k * taylorZeroCoeffF α c x R k =
      ∑ ν ∈ tailFinset R, ((k : ℂ) * (ν k : ℂ)) * taylorCommonTerm α c x R ν := by
  let A := (compSeqFinset R).filter (fun η ↦ compTailWeight η + (k - 1) ≤ R)
  let B := (tailFinset R).filter (fun ν ↦ 1 ≤ ν k ∧ compTailWeight ν ≤ R)
  have hlhs : (k.factorial : ℂ) * c k * taylorZeroCoeffF α c x R k =
      ∑ η ∈ A,
        (k.factorial : ℂ) * c k * (-(α.cpow x) / ((k - 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ (η 1) * zChoose x ((R : ℤ) - compTailWeight η - ((k : ℤ) - 1)) *
            ((R + compTailSum η).factorial : ℂ) *
            (α.cpow (-((R : ℤ) - compTailWeight η - ((k : ℤ) - 1))) /
              (c 1) ^ (R + 1 + compTailSum η)) *
            ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ η i / ((η i).factorial : ℂ))) := by
    rw [taylorZeroCoeffF_def, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (compSeqFinset R)
      (fun η ↦ compTailWeight η + (k - 1) ≤ R)]
    conv_lhs =>
      rhs
      rw [Finset.sum_eq_zero fun η hη ↦ by
        have hgt : R < compTailWeight η + (k - 1) := lt_of_not_ge (Finset.mem_filter.mp hη).2
        simp [zChoose_of_neg _ (by omega : (R : ℤ) - compTailWeight η - ((k : ℤ) - 1) < 0)]]
    rw [add_zero]
    dsimp only [A]
    exact Finset.sum_congr rfl fun η _ ↦ by ring
  have hrhs : (∑ ν ∈ tailFinset R, ((k : ℂ) * (ν k : ℂ)) * taylorCommonTerm α c x R ν) =
      ∑ ν ∈ B, ((k : ℂ) * (ν k : ℂ)) * taylorCommonTerm α c x R ν := by
    dsimp only [B]
    rw [← Finset.sum_filter_add_sum_filter_not (tailFinset R)
        (fun ν ↦ 1 ≤ ν k ∧ compTailWeight ν ≤ R),
      add_eq_left]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      have hnot := (Finset.mem_filter.mp hν).2
      by_cases hvk : ν k = 0
      · simp [hvk]
      · have hgt : R < compTailWeight ν := by omega
        rw [taylorCommonTerm_eq_zero_of_lt hgt, mul_zero]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun η _ ↦ η.erase 1 + Finsupp.single k 1) ?_ ?_ ?_ ?_
  · intro η hη
    rcases Finset.mem_filter.mp hη with ⟨hη_mem, hwt⟩
    set ν : ℕ →₀ ℕ := η.erase 1 + Finsupp.single k 1
    have hsupp : ν.support ⊆ Finset.Icc 2 (R + 1) := by
      refine Finsupp.support_add.trans (Finset.union_subset (erase_one_support_subset hη_mem) ?_)
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_Icc.mpr ⟨hk2, hkR⟩))
    have hW : compTailWeight ν ≤ R := by
      rw [compTailWeight_add, compTailWeight_erase_one, compTailWeight_single_of_two_le hk2]
      exact hwt
    have hle : ∀ i, ν i ≤ R := fun i ↦ by
      by_cases hi : i ∈ Finset.Icc 2 (R + 1)
      · have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hs : (if 2 ≤ i then (i - 1) * ν i else 0) ≤ compTailWeight ν := by
          rw [compTailWeight_def, Finsupp.sum]
          by_cases hm : i ∈ ν.support
          · exact Finset.single_le_sum
              (f := fun a ↦ if 2 ≤ a then (a - 1) * ν a else 0) (fun _ _ ↦ Nat.zero_le _) hm
          · have h0 : ν i = 0 := Finsupp.notMem_support_iff.mp hm
            simp [h0]
        simp only [hi2, ↓reduceIte] at hs
        have hmul : ν i ≤ (i - 1) * ν i := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Finsupp.notMem_support_iff.mp fun hs ↦ hi (hsupp hs)]; exact Nat.zero_le _
    refine Finset.mem_filter.mpr ⟨mem_tailFinset_iff.mpr ⟨hsupp, hle⟩, ?_, hW⟩
    simp [ν]
  · intro η₁ hη₁ η₂ hη₂ heq
    have he1 : η₁.erase 1 = η₂.erase 1 := add_right_cancel heq
    have hsum1 := apply_one_compSeqFinset (Finset.mem_filter.mp hη₁).1
    have hsum2 := apply_one_compSeqFinset (Finset.mem_filter.mp hη₂).1
    have hS : compTailSum η₁ = compTailSum η₂ := by
      rw [← compTailSum_erase_one η₁, ← compTailSum_erase_one η₂, he1]
    ext i; by_cases hi : i = 1
    · subst hi; omega
    · have := DFunLike.congr_fun he1 i; simpa [Finsupp.erase_ne hi] using this
  · intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨hν_mem, hk1, hW⟩
    rw [mem_tailFinset_iff] at hν_mem
    let ν' := ν - Finsupp.single k 1
    have hν'_add : ν' + Finsupp.single k 1 = ν := by
      ext i; by_cases hik : i = k
      · subst hik; simp only [ν', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp [ν', hik]
    have h0 : ν' 0 = 0 := by
      have : ν 0 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
        have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
      simp [ν', this]
    have h1 : ν' 1 = 0 := by
      have : ν 1 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
        have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
      simp [ν', this]
    have hW' : compTailWeight ν' + (k - 1) ≤ R := by
      have hadd := compTailWeight_add ν' (Finsupp.single k 1)
      rw [hν'_add, compTailWeight_single_of_two_le hk2] at hadd
      omega
    have hS' : compTailSum ν' ≤ R := by
      have := compTailSum_le_weight ν'; omega
    have hS'_eq : compTailSum ν' = ν'.sum (fun _ v ↦ v) := by
      have h := apply_one_add_compTailSum h0; omega
    have hw1 : compTailWeight (Finsupp.single 1 (R - compTailSum ν')) = 0 := by
      rw [compTailWeight_def, Finsupp.sum_single_index (by simp)]; simp
    let η := Finsupp.single 1 (R - compTailSum ν') + ν'
    refine ⟨η, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply compTailWeight_le_imp_mem_compSeqFinset (by simp [η, h0])
      · rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ← hS'_eq]; omega
      · rw [compTailWeight_add, hw1]; omega
    · rw [compTailWeight_add, hw1, zero_add]; exact hW'
    · have her : η.erase 1 = ν' := by
        ext i; by_cases hi : i = 1
        · subst hi; simp [h1]
        · simp [η, Finsupp.erase_ne hi, Finsupp.add_apply, Ne.symm hi]
      rw [her, hν'_add]
  · intro η hη
    rcases Finset.mem_filter.mp hη with ⟨hη_mem, hwt⟩
    set ν := η.erase 1 + Finsupp.single k 1
    have hS_nu : compTailSum ν = compTailSum η + 1 := by
      rw [compTailSum_add, compTailSum_erase_one, compTailSum_single_of_two_le hk2]
    have hW_nu : compTailWeight ν = compTailWeight η + (k - 1) := by
      rw [compTailWeight_add, compTailWeight_erase_one, compTailWeight_single_of_two_le hk2]
    have hS_le : compTailSum ν ≤ R := (compTailSum_le_weight ν).trans (by omega)
    have hη1 : η 1 = R - compTailSum η := by have := apply_one_compSeqFinset hη_mem; omega
    have hpow_neg1 : -((-1 : ℂ) ^ (η 1)) = (-1 : ℂ) ^ (R - compTailSum ν) := by
      rw [hη1, show R - compTailSum η = (R - compTailSum ν) + 1 by omega, pow_succ]
      ring
    have hz_eq : (R : ℤ) - compTailWeight η - ((k : ℤ) - 1) = (R : ℤ) - compTailWeight ν := by
      rw [hW_nu]; push_cast [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]; ring
    have hfac_eq : R + compTailSum η = R - 1 + compTailSum ν := by omega
    have hc1_eq : R + 1 + compTailSum η = R + compTailSum ν := by omega
    have hfac_k : (k.factorial : ℂ) / ((k - 1).factorial : ℂ) = (k : ℂ) := by
      have hkm1 : ((k - 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      have hmul : (k.factorial : ℂ) = (k : ℂ) * ((k - 1).factorial : ℂ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      rw [hmul, mul_div_cancel_right₀ _ hkm1]
    have hk_mem : k ∈ Finset.Icc 2 (R + 1) := Finset.mem_Icc.mpr ⟨hk2, hkR⟩
    have hνk : ν k = η k + 1 := by simp [ν, Finsupp.erase_ne (by omega : k ≠ 1)]
    have hprod_split :
        c k * ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ η i / ((η i).factorial : ℂ)) =
          (ν k : ℂ) * ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ)) := by
      rw [← Finset.mul_prod_erase (Finset.Icc 2 (R + 1))
          (fun i ↦ c i ^ η i / ((η i).factorial : ℂ)) hk_mem,
        ← Finset.mul_prod_erase (Finset.Icc 2 (R + 1))
          (fun i ↦ c i ^ ν i / ((ν i).factorial : ℂ)) hk_mem]
      have hrest :
          ∏ i ∈ (Finset.Icc 2 (R + 1)).erase k, (c i ^ η i / ((η i).factorial : ℂ)) =
            ∏ i ∈ (Finset.Icc 2 (R + 1)).erase k, (c i ^ ν i / ((ν i).factorial : ℂ)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hik := Finset.ne_of_mem_erase hi
        have hi1 : i ≠ 1 := by have := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi); omega
        simp [ν, Finsupp.erase_ne hi1, Finsupp.single_eq_of_ne hik]
      rw [hrest, hνk]
      have hfac_eta : ((η k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (η k))
      have hfac_succ : (((η k + 1).factorial : ℂ)) = ((η k + 1 : ℕ) : ℂ) * ((η k).factorial : ℂ) :=
        by exact_mod_cast Nat.factorial_succ (η k)
      rw [pow_succ', hfac_succ]
      push_cast; field_simp [hfac_eta]
    have hz_eqC :
        ((R : ℤ) : ℂ) - (compTailWeight η : ℂ) - (((k : ℤ) : ℂ) - 1) =
          ((R : ℤ) : ℂ) - (compTailWeight ν : ℂ) := by
      rw [hW_nu]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ k)]; ring
    rw [hz_eq, hz_eqC, hfac_eq, hc1_eq]
    calc (k.factorial : ℂ) * c k * (-(α.cpow x) / ((k - 1).factorial : ℂ)) *
          ((-1 : ℂ) ^ (η 1) * zChoose x ((R : ℤ) - compTailWeight ν) *
            ((R - 1 + compTailSum ν).factorial : ℂ) *
            (α.cpow (-((R : ℤ) - compTailWeight ν)) / (c 1) ^ (R + compTailSum ν)) *
            ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ η i / ((η i).factorial : ℂ)))
        = ((k.factorial : ℂ) / ((k - 1).factorial : ℂ)) * (-((-1 : ℂ) ^ (η 1))) *
            (α.cpow x * zChoose x ((R : ℤ) - compTailWeight ν) *
              ((R - 1 + compTailSum ν).factorial : ℂ) *
              (α.cpow (-((R : ℤ) - compTailWeight ν)) / (c 1) ^ (R + compTailSum ν))) *
            (c k * ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ η i / ((η i).factorial : ℂ))) := by ring
      _ = (k : ℂ) * (-1 : ℂ) ^ (R - compTailSum ν) *
            (α.cpow x * zChoose x ((R : ℤ) - compTailWeight ν) *
              ((R - 1 + compTailSum ν).factorial : ℂ) *
              (α.cpow (-((R : ℤ) - compTailWeight ν)) / (c 1) ^ (R + compTailSum ν))) *
            ((ν k : ℂ) * ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ ν i / ((ν i).factorial : ℂ))) := by
          rw [hfac_k, hpow_neg1, hprod_split]
      _ = ((k : ℂ) * (ν k : ℂ)) * taylorCommonTerm α c x R ν := by
          simp only [taylorCommonTerm]; ring

private lemma inductive_term3_eq_sum_tailFinset (α : LogSurface) {c : ℕ → ℂ} (hc1 : c 1 ≠ 0)
    (x : ℂ) {R : ℕ} (hR : 1 ≤ R) :
    c 1 * taylorZeroCoeffF α c x R 1 =
      ∑ ν ∈ tailFinset R, -((R : ℂ) + (compTailSum ν : ℂ)) * taylorCommonTerm α c x R ν := by
  let A := (compSeqFinset R).filter (fun μ ↦ compTailWeight μ ≤ R)
  let B := (tailFinset R).filter (fun ν ↦ compTailWeight ν ≤ R)
  have hlhs : c 1 * taylorZeroCoeffF α c x R 1 =
      ∑ μ ∈ A,
        c 1 * (-(α.cpow x) / 1) *
          ((-1 : ℂ) ^ (μ 1) * zChoose x ((R : ℤ) - compTailWeight μ) *
            ((R + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((R : ℤ) - compTailWeight μ)) / (c 1) ^ (R + 1 + compTailSum μ)) *
            ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) := by
    rw [taylorZeroCoeffF_def]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Int.cast_one, sub_self, sub_zero]
    rw [Finset.mul_sum, Finset.mul_sum]
    calc (∑ μ ∈ compSeqFinset R, _)
        = (∑ μ ∈ A, _) + (∑ μ ∈ (compSeqFinset R).filter (fun μ ↦ ¬ compTailWeight μ ≤ R), _) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ = ∑ μ ∈ A, _ := by
            rw [add_eq_left]
            exact Finset.sum_eq_zero fun μ hμ ↦ by
              have hgt : R < compTailWeight μ := lt_of_not_ge (Finset.mem_filter.mp hμ).2
              simp [zChoose_of_neg _ (by omega : (R : ℤ) - compTailWeight μ < 0)]
      _ = _ := Finset.sum_congr rfl fun μ _ ↦ by ring
  have hrhs : (∑ ν ∈ tailFinset R,
        -((R : ℂ) + (compTailSum ν : ℂ)) * taylorCommonTerm α c x R ν) =
      ∑ ν ∈ B, -((R : ℂ) + (compTailSum ν : ℂ)) * taylorCommonTerm α c x R ν := by
    dsimp only [B]
    rw [← Finset.sum_filter_add_sum_filter_not (tailFinset R) (fun ν ↦ compTailWeight ν ≤ R),
      add_eq_left]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      have hgt : R < compTailWeight ν := lt_of_not_ge (Finset.mem_filter.mp hν).2
      rw [taylorCommonTerm_eq_zero_of_lt hgt, mul_zero]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun μ _ ↦ μ.erase 1) ?_ ?_ ?_ ?_
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨hμ_mem, hwt⟩
    rw [Finset.mem_filter, mem_tailFinset_iff]
    refine ⟨⟨erase_one_support_subset hμ_mem, fun i ↦ ?_⟩, (compTailWeight_erase_one μ).symm ▸ hwt⟩
    by_cases hi : i = 1
    · subst hi; simp
    · rw [Finsupp.erase_ne hi]
      have hle : μ i ≤ μ.sum (fun _ v ↦ v) := by
        by_cases hm : i ∈ μ.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
        · rw [Finsupp.notMem_support_iff.mp hm]; exact Nat.zero_le _
      have := (mem_compSeqFinset_iff.mp hμ_mem).2
      omega
  · intro μ₁ hμ₁ μ₂ hμ₂ heq
    have hsum1 := apply_one_compSeqFinset (Finset.mem_filter.mp hμ₁).1
    have hsum2 := apply_one_compSeqFinset (Finset.mem_filter.mp hμ₂).1
    have hS : compTailSum μ₁ = compTailSum μ₂ := by
      rw [← compTailSum_erase_one μ₁, ← compTailSum_erase_one μ₂, heq]
    ext i; by_cases hi : i = 1
    · subst hi; omega
    · have := DFunLike.congr_fun heq i; simpa [Finsupp.erase_ne hi] using this
  · intro ν hν
    rcases Finset.mem_filter.mp hν with ⟨hν_mem, hwt⟩
    rw [mem_tailFinset_iff] at hν_mem
    have hS : compTailSum ν ≤ R := (compTailSum_le_weight ν).trans hwt
    have h0 : ν 0 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
      have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
    have h1 : ν 1 = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
      have := Finset.mem_Icc.mp (hν_mem.1 hs); omega
    have hS_eq : compTailSum ν = ν.sum (fun _ v ↦ v) := by
      have h := apply_one_add_compTailSum h0; omega
    have hw1 : compTailWeight (Finsupp.single 1 (R - compTailSum ν)) = 0 := by
      rw [compTailWeight_def, Finsupp.sum_single_index (by simp)]; simp
    refine ⟨Finsupp.single 1 (R - compTailSum ν) + ν, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply compTailWeight_le_imp_mem_compSeqFinset (by simp [h0])
      · rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
          ← hS_eq]; omega
      · rw [compTailWeight_add, hw1]; omega
    · rw [compTailWeight_add, hw1]; omega
    · ext i; by_cases hi : i = 1
      · subst hi; simp [h1]
      · simp [Finsupp.erase_ne hi, Finsupp.add_apply, Ne.symm hi]
  · intro μ hμ
    rcases Finset.mem_filter.mp hμ with ⟨hμ_mem, _⟩
    have hμ1 : μ 1 = R - compTailSum μ := by have := apply_one_compSeqFinset hμ_mem; omega
    have hfac_eq : ((R + compTailSum μ).factorial : ℂ) =
        ((R : ℂ) + (compTailSum μ : ℂ)) * ((R - 1 + compTailSum μ).factorial : ℂ) := by
      have hsub : (R - 1 + compTailSum μ) + 1 = R + compTailSum μ := by omega
      have hnat : (R + compTailSum μ).factorial =
          (R + compTailSum μ) * (R - 1 + compTailSum μ).factorial := by
        conv_lhs => rw [← hsub, Nat.factorial_succ, hsub]
      exact_mod_cast hnat
    have hc1_pow : c 1 / (c 1) ^ (R + 1 + compTailSum μ) =
        1 / (c 1) ^ (R + compTailSum μ) := by
      rw [show R + 1 + compTailSum μ = (R + compTailSum μ) + 1 by omega, pow_succ]
      have hpow : (c 1) ^ (R + compTailSum μ) ≠ 0 := pow_ne_zero _ hc1
      field_simp [hc1, hpow]
    simp only [taylorCommonTerm, compTailSum_erase_one, compTailWeight_erase_one,
      prod_Icc_erase_one, hμ1]
    calc c 1 * (-(α.cpow x) / 1) *
          ((-1 : ℂ) ^ (R - compTailSum μ) * zChoose x ((R : ℤ) - compTailWeight μ) *
            ((R + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((R : ℤ) - compTailWeight μ)) / (c 1) ^ (R + 1 + compTailSum μ)) *
            ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ)))
        = -((R + compTailSum μ).factorial : ℂ) * (c 1 / (c 1) ^ (R + 1 + compTailSum μ)) *
            (α.cpow x * (-1 : ℂ) ^ (R - compTailSum μ) * zChoose x ((R : ℤ) - compTailWeight μ) *
              α.cpow (-((R : ℤ) - compTailWeight μ)) *
              ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) := by ring
      _ = -((R : ℂ) + (compTailSum μ : ℂ)) *
            (α.cpow x * (-1 : ℂ) ^ (R - compTailSum μ) * zChoose x ((R : ℤ) - compTailWeight μ) *
              ((R - 1 + compTailSum μ).factorial : ℂ) *
              (α.cpow (-((R : ℤ) - compTailWeight μ)) / (c 1) ^ (R + compTailSum μ)) *
              ∏ i ∈ Finset.Icc 2 (R + 1), (c i ^ μ i / ((μ i).factorial : ℂ))) := by
          rw [hfac_eq, hc1_pow]; ring

/-! ### 3. Main Taylor coefficient theorem (``, `\eqref{phi F}`) -/

/-- **Taylor coefficient theorem (ordered-multiset form).** Let $g : \mathbb{C} \to \mathbb{C}$
be analytic at $\alpha^1$ with $g'(\alpha^1) \neq 0$, and let $\phi : \mathbb{C}^d \to L$ be a
holomorphic implicit zero of $g(z^1) + \sum_{i=1}^d a_i z^{\gamma_i} = 0$ near $\mathbf{0}$
with $\phi(\mathbf{0}) = \alpha$. Then for every nonempty ordered multiset
$I \in \mathrm{List}(\mathrm{Fin}\, d)$,
$$\partial(\phi, I) = F\Bigl(\sum_{m \in I} \gamma_m, |I| - 1, 1\Bigr).$$ -/
theorem partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℂ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0)
    {I : List (Fin d)} (hI : 1 ≤ I.length) :
    partialDerivMultiset (fun a ↦ (φ a).proj) I 0 =
      taylorZeroCoeffF α (baseTaylorCoeff g α) (I.map γ).sum (I.length - 1) 1 := by
  let c := baseTaylorCoeff g α
  have hc1 : c 1 ≠ 0 := by simpa [c, baseTaylorCoeff_one] using hg'
  suffices hmain : ∀ (M : ℕ) (L : List (Fin d)), L.length = M → 1 ≤ M →
      partialDerivMultiset (fun a ↦ (φ a).proj) L 0 =
        taylorZeroCoeffF α c (L.map γ).sum (L.length - 1) 1 from hmain I.length I rfl hI
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro L hLlen hM1
    rcases eq_or_lt_of_le hM1 with rfl | hM2
    · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hLlen
      rw [implicit_zero_deriv_one_eq_neg_div hg hg' hφ hφ0 hzero i]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (taylorZeroCoeffF_zero_one α (baseTaylorCoeff g α) (γ i)).symm
    · have hL2 : 2 ≤ L.length := by omega
      have himp := implicit_zero_deriv_eq hg hφ hφ0 hzero hL2
      have hterm1_ih :
          (∑ p : Fin L.length, ∑ k ∈ Finset.Icc 1 (L.length - 1),
            (descPochhammer ℂ k).eval (γ L[p]) * α.cpow (γ L[p] - k) *
              ∑ s : setPartitionsFin (L.eraseIdx p).length k,
                ∏ i : Fin k,
                  partialDerivMultiset (fun a ↦ (φ a).proj)
                    (multisetPartOfSetPart (L.eraseIdx p) s i) 0) =
            ∑ p : Fin L.length, ∑ k ∈ Finset.Icc 1 (L.length - 1),
              (descPochhammer ℂ k).eval (γ L[p]) * α.cpow (γ L[p] - k) *
                taylorZeroCoeffF α c (((L.eraseIdx p).map γ).sum) (L.length - 2) k := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k hk ↦ congrArg _ ?_
        have hlen_p : (L.eraseIdx p).length = L.length - 1 := List.length_eraseIdx_of_lt p.isLt
        have hk_rc := Finset.mem_Icc.mp hk
        have hprod_ih :
            (∑ s : setPartitionsFin (L.eraseIdx p).length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (φ a).proj)
                  (multisetPartOfSetPart (L.eraseIdx p) s i) 0) =
              ∑ s : setPartitionsFin (L.eraseIdx p).length k,
                ∏ i : Fin k,
                  taylorZeroCoeffF α c (((multisetPartOfSetPart (L.eraseIdx p) s i).map γ).sum)
                    ((multisetPartOfSetPart (L.eraseIdx p) s i).length - 1) 1 :=
          Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ by
            let B := multisetPartOfSetPart (L.eraseIdx p) s i
            have hB1 : 1 ≤ B.length :=
              List.length_pos_iff_ne_nil.mpr (multisetPartOfSetPart_ne_nil (L.eraseIdx p) s i)
            have hB_le : B.length ≤ (L.eraseIdx p).length := by
              rw [length_multisetPartOfSetPart]
              exact (Finset.card_le_card (s.subset i)).trans_eq (by simp)
            exact ih B.length (by omega) B rfl hB1
        rw [hprod_ih,
          sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset (L.eraseIdx p) hk_rc.1
            (hlen_p ▸ hk_rc.2) α c γ,
          show (L.eraseIdx p).length - 1 = L.length - 2 by omega]
      have hterm2_ih :
          (∑ k ∈ Finset.Icc 2 L.length, (k.factorial : ℂ) * c k *
            ∑ s : setPartitionsFin L.length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart L s i) 0) =
            ∑ k ∈ Finset.Icc 2 L.length,
              (k.factorial : ℂ) * c k * taylorZeroCoeffF α c (L.map γ).sum (L.length - 1) k := by
        refine Finset.sum_congr rfl fun k hk ↦ congrArg _ ?_
        have hk_rc := Finset.mem_Icc.mp hk
        have hprod_ih :
            (∑ s : setPartitionsFin L.length k,
              ∏ i : Fin k,
                partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart L s i) 0) =
              ∑ s : setPartitionsFin L.length k,
                ∏ i : Fin k,
                  taylorZeroCoeffF α c (((multisetPartOfSetPart L s i).map γ).sum)
                    ((multisetPartOfSetPart L s i).length - 1) 1 :=
          Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ by
            let B := multisetPartOfSetPart L s i
            have hB1 : 1 ≤ B.length :=
              List.length_pos_iff_ne_nil.mpr (multisetPartOfSetPart_ne_nil L s i)
            have hB_lt : B.length < L.length := list_part_lt_length s hk_rc.1 i
            exact ih B.length (by omega) B rfl hB1
        rw [hprod_ih,
          sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset L (by omega : 1 ≤ k) hk_rc.2 α c γ]
      let R := L.length - 1
      let x := (L.map γ).sum
      have hR1 : 1 ≤ R := by omega
      have hT1_sum := inductive_term1_eq_sum_tailFinset α c γ hL2
      have hT2_sum :
          (∑ k ∈ Finset.Icc 2 (R + 1),
            (k.factorial : ℂ) * c k * taylorZeroCoeffF α c x R k) =
            ∑ ν ∈ tailFinset R,
              ((compTailSum ν : ℂ) + (compTailWeight ν : ℂ)) * taylorCommonTerm α c x R ν := by
        have hterm_k : ∀ k ∈ Finset.Icc 2 (R + 1),
            (k.factorial : ℂ) * c k * taylorZeroCoeffF α c x R k =
              ∑ ν ∈ tailFinset R, ((k : ℂ) * (ν k : ℂ)) * taylorCommonTerm α c x R ν :=
          fun k hk ↦ inductive_term2_k_eq_sum_tailFinset α c x hR1
            (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        rw [Finset.sum_congr rfl hterm_k, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        rw [← Finset.sum_mul, tailFinset_sum_weight_Icc (mem_tailFinset_iff.mp hν).1]
      have hT3_sum := inductive_term3_eq_sum_tailFinset α hc1 x hR1
      have hsum_zero :
          (∑ p : Fin L.length, ∑ k ∈ Finset.Icc 1 (L.length - 1),
            (descPochhammer ℂ k).eval (γ L[p]) * α.cpow (γ L[p] - k) *
              taylorZeroCoeffF α c (((L.eraseIdx p).map γ).sum) (L.length - 2) k) +
          (∑ k ∈ Finset.Icc 2 L.length,
            (k.factorial : ℂ) * c k * taylorZeroCoeffF α c x R k) +
          c 1 * taylorZeroCoeffF α c x R 1 = 0 := by
        rw [hT1_sum, show L.length = R + 1 by omega, Nat.add_sub_cancel, hT2_sum, hT3_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun ν _ ↦ ?_
        ring
      change 0 = _ + _ + c 1 * partialDerivMultiset (fun a ↦ (φ a).proj) L 0 at himp
      rw [hterm1_ih, hterm2_ih] at himp
      have hdiff : c 1 *
          (partialDerivMultiset (fun a ↦ (φ a).proj) L 0 - taylorZeroCoeffF α c x R 1) = 0 := by
        change (∑ p : Fin L.length, ∑ k ∈ Finset.Icc 1 (L.length - 1), _) +
          (∑ k ∈ Finset.Icc 2 L.length, _) + c 1 * taylorZeroCoeffF α c x R 1 = 0 at hsum_zero
        linear_combination -himp - hsum_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc1)

private def tupleToList {d : ℕ} (n : Fin d → ℕ) : List (Fin d) :=
  (List.ofFn fun i : Fin d ↦ List.replicate (n i) i).flatten

private lemma length_tupleToList {d : ℕ} (n : Fin d → ℕ) :
    (tupleToList n).length = ∑ i : Fin d, n i := by
  rw [tupleToList, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma count_tupleToList {d : ℕ} (n : Fin d → ℕ) (j : Fin d) :
    (tupleToList n).count j = n j := by
  rw [tupleToList, List.count_flatten, List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [List.count_replicate, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma multisetCount_tupleToList {d : ℕ} (n : Fin d → ℕ) :
    multisetCount (tupleToList n) = n := funext (count_tupleToList n)

private lemma list_map_sum_eq_sum_count {d : ℕ} :
    ∀ (B : List (Fin d)) (f : Fin d → ℂ), (B.map f).sum = ∑ l : Fin d, (B.count l : ℂ) * f l
  | [], _ => by simp
  | x :: xs, f => by
    rw [List.map_cons, List.sum_cons, list_map_sum_eq_sum_count xs f,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    conv_rhs => rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    have hrest : (∑ l ∈ Finset.univ.erase x, (xs.count l : ℂ) * f l) =
        ∑ l ∈ Finset.univ.erase x, (((x :: xs).count l : ℂ) * f l) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hl))]
    rw [hrest, List.count_cons_self]; push_cast; ring

/-- **Taylor coefficient theorem (multi-index form).**
For every multi-index $\mathbf{n} \in \mathbb{N}^d$ with $\sum_{i=1}^d n_i \ge 1$,
$$\partial_{\mathbf{n}}(\phi^1)(\mathbf{0}) =
  F\Bigl(\sum_{i=1}^d n_i \gamma_i, \sum_{i=1}^d n_i - 1, 1\Bigr).$$ -/
theorem partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℂ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      taylorZeroCoeffF α (baseTaylorCoeff g α)
        (∑ i : Fin d, (n i : ℂ) * γ i) ((∑ i : Fin d, n i) - 1) 1 := by
  let I := tupleToList n
  have hlen : I.length = ∑ i : Fin d, n i := length_tupleToList n
  have hderiv : partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 := by
    rw [partialDerivTuple_def, partialDerivMultiset_def, multisetCount_tupleToList]
  have hsum : (I.map γ).sum = ∑ i : Fin d, (n i : ℂ) * γ i := by
    rw [list_map_sum_eq_sum_count]; exact Finset.sum_congr rfl fun i _ ↦ by rw [count_tupleToList]
  rw [hderiv, partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF γ hg hg' hφ hφ0 hzero
    (hlen ▸ hn), hlen, hsum]

/-- **Taylor coefficient theorem (Cauchy–Taylor series coefficient form).** For every multi-index
$\mathbf{n} \in \mathbb{N}^d$ with $\sum_{i=1}^d n_i \ge 1$,
$$\text{holomorphicTaylorCoeff}(\phi^1, \mathbf{0}, \mathbf{n}) =
  \frac{F(\sum_{i=1}^d n_i \gamma_i, \sum_{i=1}^d n_i - 1, 1)}{\prod_{i=1}^d n_i!}.$$ -/
theorem holomorphicTaylorCoeff_implicit_zero_eq_taylorZeroCoeffF {d : ℕ} {g : ℂ → ℂ}
    {α : LogSurface} (γ : Fin d → ℂ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    Complex.holomorphicTaylorCoeff (fun a ↦ (φ a).proj) 0 n =
      taylorZeroCoeffF α (baseTaylorCoeff g α)
          (∑ i : Fin d, (n i : ℂ) * γ i) ((∑ i : Fin d, n i) - 1) 1 /
        ∏ i : Fin d, ((n i).factorial : ℂ) := by
  have hrel := partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
    (analyticAt_proj_of_analyticAt_logVal hφ) n
  have hfac_ne : (∏ i : Fin d, ((n i).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n i))
  rw [← partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF γ hg hg' hφ hφ0 hzero hn,
    partialDerivTuple_def, hrel, smul_eq_mul, MultiIndex.factorial_def, Nat.cast_prod,
    mul_div_cancel_left₀ _ hfac_ne]

/-- Infinite-series (`CompSeq`) version of `partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF`. -/
theorem partialDerivTuple_implicit_zero_eq_tsum {d : ℕ} {g : ℂ → ℂ} {α : LogSurface}
    (γ : Fin d → ℂ) {φ : (Fin d → ℂ) → LogSurface}
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    let r := (∑ i : Fin d, n i) - 1
    let x := ∑ i : Fin d, (n i : ℂ) * γ i
    let c := baseTaylorCoeff g α
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      -(α.cpow x) *
        ∑' μ : CompSeq r,
          (-1 : ℂ) ^ (μ.1 1) * zChoose x ((r : ℤ) - compTailWeight μ.1) *
            ((r + compTailSum μ.1).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight μ.1)) /
              (c 1) ^ (r + 1 + compTailSum μ.1)) *
            ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ)) := by
  dsimp only
  rw [partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF γ hg hg' hφ hφ0 hzero hn,
    taylorZeroCoeffF_eq_tsum α (baseTaylorCoeff g α) _ _ (le_refl 1)]
  simp

/-! ### 4. Non-vacuity witness and line 415/468 $\mu_2$-typo counterexample -/

/-- Concrete non-vacuity witness at order $2$ on the non-principal sheet $n_{\mathrm{sheet}} = 1$
of `LogSurface` for $g(z) = z^2 + z - 2$, $\alpha = (1, 0, 1)$, non-integer exponents
$\boldsymbol{\gamma} = (1/3, -1/2)$, and $\mathbf{n} = (1, 1)$. -/
theorem taylorZeroCoeffF_witness_two :
    let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    let g : ℂ → ℂ := fun z ↦ z ^ 2 + z - 2
    let γ : Fin 2 → ℂ := ![1 / 3, -1 / 2]
    let n : Fin 2 → ℕ := ![1, 1]
    α.n = 1 ∧
    ∃ φ : (Fin 2 → ℂ) → LogSurface,
      AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 ∧ φ 0 = α ∧
      (∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0) ∧
      partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
        taylorZeroCoeffF α (baseTaylorCoeff g α)
          (∑ i : Fin 2, (n i : ℂ) * γ i) ((∑ i : Fin 2, n i) - 1) 1 := by
  let α : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  let g : ℂ → ℂ := fun z ↦ z ^ 2 + z - 2
  let γ : Fin 2 → ℂ := ![1 / 3, -1 / 2]
  let n : Fin 2 → ℕ := ![1, 1]
  have hproj : α.proj = 1 := by rw [LogSurface.proj_eq_polar]; dsimp only [α]; norm_num
  have hg : AnalyticAt ℂ g α.proj :=
    ((analyticAt_id.pow 2).add analyticAt_id).sub analyticAt_const
  have hg0 : g α.proj = 0 := by simp [g, hproj]; norm_num
  have hg' : deriv g α.proj ≠ 0 := by
    have hd : HasDerivAt g (2 * α.proj ^ (2 - 1) + 1) α.proj :=
      ((hasDerivAt_pow 2 α.proj).fun_add (hasDerivAt_id α.proj)).sub_const (2 : ℂ)
    rw [hd.deriv, hproj]; norm_num
  obtain ⟨U, φ, hU_open, h0U, hφ_an, hφ0, hzero_U⟩ :=
    exists_holomorphic_implicit_zero g α γ hg hg0 hg'
  have hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 := hφ_an 0 h0U
  have hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0U) hzero_U
  exact ⟨rfl, φ, hφ, hφ0, hzero,
    partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF γ hg hg' hφ hφ0 hzero (by decide)⟩

/-- Concrete counterexample showing that replacing the denominator exponent $\sum_{i \ge 2} \mu_i$
of $c_1$ in `taylorZeroCoeffF` by $\sum_{i \ge 2} \mu_2$ disagrees with
`partialDerivMultiset (fun a ↦ (φ a).proj) I 0` under both finite-sum and infinite-sum
interpretations on $d = 1$, $g(z) = 2(z - 1) + (z - 1)^3$, $\alpha = (1, 0, 0)$, $\gamma = (0)$,
and $I = [0, 0, 0]$ (giving $3/4 \ne 3/8$). -/
theorem taylorZeroCoeffF_line_415_mu2_typo_counterexample :
    let α : LogSurface := ⟨1, 0, 0, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    let g : ℂ → ℂ := fun z ↦ 2 * (z - 1) + (z - 1) ^ 3
    let γ : Fin 1 → ℂ := fun _ ↦ 0
    let I : List (Fin 1) := [0, 0, 0]
    let c := baseTaylorCoeff g α
    let x := (I.map γ).sum
    let r := I.length - 1
    ∃ φ : (Fin 1 → ℂ) → LogSurface,
      AnalyticAt ℂ g α.proj ∧ g α.proj = 0 ∧ deriv g α.proj ≠ 0 ∧
      AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 ∧ φ 0 = α ∧
      (∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0) ∧
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 = 3 / 8 ∧
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 ≠
        (-(α.cpow x) / (1 : ℂ)) * ∑ μ ∈ compSeqFinset r,
          (-1 : ℂ) ^ (μ 1) * zChoose x ((r : ℤ) - compTailWeight μ) *
            ((r + compTailSum μ).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight μ)) /
              (c 1) ^ (r + 1 + ∑ _i ∈ Finset.Icc 2 (r + 1), μ 2)) *
            ∏ i ∈ Finset.Icc 2 (r + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) ∧
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 ≠
        (-(α.cpow x) / (1 : ℂ)) * ∑' μ : CompSeq r,
          (-1 : ℂ) ^ (μ.1 1) * zChoose x ((r : ℤ) - compTailWeight μ.1) *
            ((r + compTailSum μ.1).factorial : ℂ) *
            (α.cpow (-((r : ℤ) - compTailWeight μ.1)) /
              (c 1) ^ (r + 1 + ∑' _i : {i : ℕ // 2 ≤ i}, μ.1 2)) *
            ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ)) := by
  let α : LogSurface := ⟨1, 0, 0, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  let g : ℂ → ℂ := fun z ↦ 2 * (z - 1) + (z - 1) ^ 3
  let γ : Fin 1 → ℂ := fun _ ↦ 0
  let I : List (Fin 1) := [0, 0, 0]
  let c := baseTaylorCoeff g α
  have hproj : α.proj = 1 := by rw [LogSurface.proj_eq_polar]; dsimp only [α]; norm_num
  have hlog0 : α.logVal = 0 := by rw [LogSurface.logVal_def]; dsimp only [α]; simp
  have hcpow_one : ∀ y : ℂ, α.cpow y = 1 := fun y ↦ by
    rw [α.cpow_def, hlog0, mul_zero, Complex.exp_zero]
  have hg : AnalyticAt ℂ g α.proj :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).add
      ((analyticAt_id.sub analyticAt_const).pow 3)
  have hg0 : g α.proj = 0 := by simp [g, hproj]
  have hd_fun : deriv g = fun z : ℂ ↦ 2 + 3 * (z - 1) ^ 2 := by
    ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * (w - 1)) (2 * 1) z :=
      ((hasDerivAt_id z).sub_const (1 : ℂ)).const_mul (2 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ 3) ((3 : ℕ) * (z - 1) ^ (3 - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const (1 : ℂ)).pow 3
    convert (h1.add h2).deriv using 1
    norm_num
  have hd2_fun : deriv (deriv g) = fun z : ℂ ↦ 6 * (z - 1) := by
    rw [hd_fun]; ext z
    have h : HasDerivAt (fun w : ℂ ↦ 2 + 3 * (w - 1) ^ 2)
        (3 * ((2 : ℕ) * (z - 1) ^ (2 - 1) * 1)) z :=
      ((((hasDerivAt_id z).sub_const (1 : ℂ)).pow 2).const_mul (3 : ℂ)).const_add (2 : ℂ)
    convert h.deriv using 1
    ring
  have hd3_fun : deriv (deriv (deriv g)) = fun _ : ℂ ↦ 6 := by
    rw [hd2_fun]; ext z
    simp
  have hc1 : c 1 = 2 := by
    simp [c, baseTaylorCoeff_def, iteratedDeriv_one, hd_fun, hproj]
  have hc2 : c 2 = 0 := by
    have h2 : iteratedDeriv 2 g α.proj = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_fun, hproj]; ring
    simp [c, baseTaylorCoeff_def, h2]
  have hc3 : c 3 = 1 := by
    have h3 : iteratedDeriv 3 g α.proj = 6 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd3_fun]
    simp [c, baseTaylorCoeff_def, h3]; norm_num
  have hg' : deriv g α.proj ≠ 0 := by
    rw [hd_fun, hproj]; norm_num
  obtain ⟨U, φ, hU_open, h0U, hφ_an, hφ0, hzero_U⟩ :=
    exists_holomorphic_implicit_zero g α γ hg hg0 hg'
  have hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0 := hφ_an 0 h0U
  have hzero : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0U) hzero_U
  have hval := partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF γ hg hg' hφ hφ0 hzero
    (by decide : 1 ≤ I.length)
  have hx0 : (I.map γ).sum = 0 := by simp [I, γ]
  have hr2 : I.length - 1 = 2 := by simp [I]
  let μ₀ : ℕ →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 3 1
  have hμ₀_supp : μ₀.support ⊆ Finset.Icc 1 3 := by
    refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
      exact Finsupp.support_single_subset.trans (by decide)
  have hμ₀_sum : μ₀.sum (fun _ v ↦ v) = 2 := by
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hμ₀_mem : μ₀ ∈ compSeqFinset 2 := mem_compSeqFinset_iff.mpr ⟨hμ₀_supp, hμ₀_sum⟩
  have hμ₀_1 : μ₀ 1 = 1 := by simp [μ₀]
  have hμ₀_2 : μ₀ 2 = 0 := by simp [μ₀]
  have hμ₀_3 : μ₀ 3 = 1 := by simp [μ₀]
  have hμ₀_S : compTailSum μ₀ = 1 := by
    rw [compTailSum_add, compTailSum_def, Finsupp.sum_single_index (by simp),
      compTailSum_single_of_two_le (by omega : 2 ≤ 3)]
    simp
  have hμ₀_W : compTailWeight μ₀ = 2 := by
    rw [compTailWeight_add, compTailWeight_def, Finsupp.sum_single_index (by simp),
      compTailWeight_single_of_two_le (by omega : 2 ≤ 3)]
    simp
  have hterm_unique : ∀ (f : (ℕ →₀ ℕ) → ℂ),
      (∀ μ ∈ compSeqFinset 2,
        f μ = if μ = μ₀ then f μ₀ else
          if compTailWeight μ = 2 ∧ μ 2 = 0 then f μ else 0) →
      (∀ μ ∈ compSeqFinset 2, compTailWeight μ = 2 → μ 2 = 0 → μ = μ₀) := by
    intro f _ μ hμ hW h2
    have hsupp := (mem_compSeqFinset_iff.mp hμ).1
    have hsum := (mem_compSeqFinset_iff.mp hμ).2
    have hS_eq : μ.sum (fun _ v ↦ v) = μ 1 + μ 2 + μ 3 := by
      rw [Finsupp.sum, Finset.sum_subset hsupp (fun _ _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi])]
      simp [Finset.sum_Icc_succ_top]
    have hW_eq : compTailWeight μ = μ 2 + 2 * μ 3 := by
      rw [compTailWeight_def, Finsupp.sum, Finset.sum_subset hsupp (fun _ _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi])]
      simp [Finset.sum_Icc_succ_top]
    have h3 : μ 3 = 1 := by omega
    have h1 : μ 1 = 1 := by omega
    ext i
    by_cases hi : i ∈ Finset.Icc 1 3
    · have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by
        rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩; omega
      rcases hi' with rfl | rfl | rfl <;> simp [h1, h2, h3, μ₀]
    · have hi0 : μ i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hsupp hs)
      have hμ₀_i0 : μ₀ i = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ hi (hμ₀_supp hs)
      rw [hi0, hμ₀_i0]
  have hzero_other : ∀ (μ : ℕ →₀ ℕ) (denom : ℕ), μ ∈ compSeqFinset 2 → μ ≠ μ₀ →
      (-1 : ℂ) ^ (μ 1) * zChoose 0 (2 - compTailWeight μ) *
        ((2 + compTailSum μ).factorial : ℂ) *
        (α.cpow (-(2 - compTailWeight μ)) / (c 1) ^ denom) *
        ∏ i ∈ Finset.Icc 2 3, (c i ^ μ i / ((μ i).factorial : ℂ)) = 0 := by
    intro μ denom hμ hne
    by_cases hW2 : compTailWeight μ = 2
    · by_cases h2 : μ 2 = 0
      · exact absurd (hterm_unique (fun _ ↦ 0) (fun _ _ ↦ by simp) μ hμ hW2 h2) hne
      · have hprod0 : ∏ i ∈ Finset.Icc 2 3, (c i ^ μ i / ((μ i).factorial : ℂ)) = 0 := by
          refine Finset.prod_eq_zero (by decide : 2 ∈ Finset.Icc 2 3) ?_
          rw [hc2, zero_pow h2, zero_div]
        rw [hprod0, mul_zero]
    · have hz0 : zChoose (0 : ℂ) ((2 : ℤ) - compTailWeight μ) = 0 := by
        by_cases hgt : 2 < compTailWeight μ
        · exact zChoose_of_neg _ (by omega)
        · rw [zChoose_zero_left, ite_eq_right (by omega)]
      simp [hz0]
  have hprod_μ₀ : ∏ i ∈ Finset.Icc 2 3, (c i ^ μ₀ i / ((μ₀ i).factorial : ℂ)) = 1 := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_pair (by omega : 2 ≠ 3),
      hμ₀_2, hμ₀_3, hc3]
    simp
  have hF_exact : taylorZeroCoeffF α c 0 2 1 = 3 / 8 := by
    rw [taylorZeroCoeffF_def]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, Int.cast_one, sub_self, sub_zero]
    rw [Finset.sum_eq_single μ₀]
    · rw [hcpow_one, hcpow_one, hμ₀_1, hμ₀_S, hμ₀_W, hprod_μ₀, hc1]
      norm_num
    · intro μ hμ hne
      simpa using hzero_other μ (2 + 1 + compTailSum μ) hμ hne
    · intro hnot
      exact absurd hμ₀_mem hnot
  have hderiv_val : partialDerivMultiset (fun a ↦ (φ a).proj) I 0 = 3 / 8 := by
    rw [hval, hx0, hr2, hF_exact]
  have hval_typo :
      (-(α.cpow (I.map γ).sum) / (1 : ℂ)) * ∑ μ ∈ compSeqFinset (I.length - 1),
          (-1 : ℂ) ^ (μ 1) *
            zChoose (I.map γ).sum (((I.length - 1 : ℕ) : ℤ) - compTailWeight μ) *
            (((I.length - 1) + compTailSum μ).factorial : ℂ) *
            (α.cpow (-(((I.length - 1 : ℕ) : ℤ) - compTailWeight μ)) /
              (c 1) ^ ((I.length - 1) + 1 + ∑ _i ∈ Finset.Icc 2 ((I.length - 1) + 1), μ 2)) *
            ∏ i ∈ Finset.Icc 2 ((I.length - 1) + 1), (c i ^ μ i / ((μ i).factorial : ℂ)) =
        3 / 4 := by
    rw [hx0, hr2, Finset.sum_eq_single μ₀]
    · rw [hcpow_one, hcpow_one, hμ₀_1, hμ₀_2, hμ₀_S, hμ₀_W, hprod_μ₀, hc1]
      norm_num
    · intro μ hμ hne
      simpa using hzero_other μ (2 + 1 + ∑ _i ∈ Finset.Icc 2 3, μ 2) hμ hne
    · intro hnot
      exact absurd hμ₀_mem hnot
  have htsum_typo :
      (-(α.cpow 0) / (1 : ℂ)) * ∑' μ : CompSeq 2,
          (-1 : ℂ) ^ (μ.1 1) * zChoose 0 ((2 : ℤ) - compTailWeight μ.1) *
            ((2 + compTailSum μ.1).factorial : ℂ) *
            (α.cpow (-((2 : ℤ) - compTailWeight μ.1)) /
              (c 1) ^ (2 + 1 + ∑' _i : {i : ℕ // 2 ≤ i}, μ.1 2)) *
            ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ)) = 3 / 4 := by
    have hμ₀_0 : μ₀ 0 = 0 := by simp [μ₀]
    let μ₀C : CompSeq 2 := ⟨μ₀, hμ₀_0, hμ₀_sum⟩
    have hsupp_zero : ∀ μ : CompSeq 2, μ ≠ μ₀C →
        (-1 : ℂ) ^ (μ.1 1) * zChoose 0 ((2 : ℤ) - compTailWeight μ.1) *
          ((2 + compTailSum μ.1).factorial : ℂ) *
          (α.cpow (-((2 : ℤ) - compTailWeight μ.1)) /
            (c 1) ^ (2 + 1 + ∑' _i : {i : ℕ // 2 ≤ i}, μ.1 2)) *
          ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ)) = 0 := by
      intro μ hne
      by_cases hW2 : compTailWeight μ.1 = 2
      · have hmem : μ.1 ∈ compSeqFinset 2 :=
          compTailWeight_le_imp_mem_compSeqFinset μ.2.1 μ.2.2 (by omega)
        by_cases h2 : μ.1 2 = 0
        · exfalso; apply hne; apply Subtype.ext
          exact hterm_unique (fun _ ↦ 0) (fun _ _ ↦ by simp) μ.1 hmem hW2 h2
        · have hfinprod0 :
              (∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ))) = 0 := by
            have hfin := finprod_cond_eq_prod_of_cond_iff
              (fun i ↦ c i ^ μ.1 i / ((μ.1 i).factorial : ℂ))
              (t := Finset.Icc 2 3) (fun {i} hi_ne ↦ by
                have hi_supp : i ∈ μ.1.support := by
                  by_contra hnot
                  rw [Finsupp.notMem_support_iff.mp hnot] at hi_ne; simp at hi_ne
                have hi_icc := (mem_compSeqFinset_iff.mp hmem).1 hi_supp
                exact ⟨fun hi2 ↦ Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp hi_icc).2⟩,
                  fun h ↦ (Finset.mem_Icc.mp h).1⟩)
            rw [hfin]
            refine Finset.prod_eq_zero (by decide : 2 ∈ Finset.Icc 2 3) ?_
            rw [hc2, zero_pow h2, zero_div]
          rw [hfinprod0, mul_zero]
      · have hz0 : zChoose (0 : ℂ) ((2 : ℤ) - compTailWeight μ.1) = 0 := by
          by_cases hgt : 2 < compTailWeight μ.1
          · exact zChoose_of_neg _ (by omega)
          · rw [zChoose_zero_left, ite_eq_right (by omega)]
        simp [hz0]
    have hfinprod_μ₀ :
        (∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ₀ i / ((μ₀ i).factorial : ℂ))) = 1 := by
      have hfin := finprod_cond_eq_prod_of_cond_iff
        (fun i ↦ c i ^ μ₀ i / ((μ₀ i).factorial : ℂ))
        (t := Finset.Icc 2 3) (fun {i} hi_ne ↦ by
          have hi_supp : i ∈ μ₀.support := by
            by_contra hnot
            rw [Finsupp.notMem_support_iff.mp hnot] at hi_ne; simp at hi_ne
          have hi_icc := hμ₀_supp hi_supp
          exact ⟨fun hi2 ↦ Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp hi_icc).2⟩,
            fun h ↦ (Finset.mem_Icc.mp h).1⟩)
      rw [hfin, hprod_μ₀]
    rw [tsum_eq_single μ₀C hsupp_zero]
    have hts0 : (∑' _i : {i : ℕ // 2 ≤ i}, μ₀ 2) = 0 := by simp [hμ₀_2]
    rw [hcpow_one, hcpow_one, hμ₀_1, hμ₀_S, hμ₀_W, hts0, hfinprod_μ₀, hc1]
    norm_num
  refine ⟨φ, hg, hg0, hg', hφ, hφ0, hzero, hderiv_val, ?_, ?_⟩
  · rw [hderiv_val, hval_typo]; norm_num
  · rw [hderiv_val, hx0]
    dsimp only [I, List.length_cons, List.length_nil]
    rw [show (3 - 1 : ℕ) = 2 from rfl]
    have hrhs_eq :
        (-(α.cpow 0) / (1 : ℂ)) * ∑' μ : CompSeq 2,
            (-1 : ℂ) ^ (μ.1 1) * zChoose 0 (((2 : ℕ) : ℤ) - compTailWeight μ.1) *
              ((2 + compTailSum μ.1).factorial : ℂ) *
              (α.cpow (-(((2 : ℕ) : ℤ) - compTailWeight μ.1)) /
                (c 1) ^ (2 + 1 + ∑' _i : {i : ℕ // 2 ≤ i}, μ.1 2)) *
              ∏ᶠ (i) (_ : 2 ≤ i), (c i ^ μ.1 i / ((μ.1 i).factorial : ℂ)) =
          3 / 4 := by
      convert htsum_typo using 2
    change (3 / 8 : ℂ) ≠ _
    rw [hrhs_eq]
    norm_num

end Papers.arxiv_2103_07831
