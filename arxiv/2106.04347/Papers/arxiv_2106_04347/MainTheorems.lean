module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Xue Zhu, "Quasi-Stirling
   Polynomials on Multisets", arXiv:2106.04347, https://arxiv.org/abs/2106.04347, DOI:
   https://doi.org/10.1016/j.aam.2022.102415. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04347.HalfEdgeBijection
public import Papers.arxiv_2106_04347.HalfEdgeTrees
public import Papers.arxiv_2106_04347.PruferBijection
public import Papers.arxiv_2106_04347.TreeBijection
public import PaperLib.Combinatorics.Enumerative.StirlingRealRoots
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Data.Finset.Sort

/-!
# Main Theorems and Corollaries for Quasi-Stirling Polynomials

Formalization of the main generating-function identity (`Theorem \ref{mainth1}`, eq
`(\ref{eqmain})`), equation `(\ref{eqT*})`, Elizalde's formula (`(\ref{eq3})`), the Eulerian
polynomial identity, Corollaries `\ref{coro1}`, `\ref{coro3}`, and `\ref{coro2}`,
Archer–Gregory–Pennington–Slayden's Conjecture `\ref{con1}` and total enumeration formula, and
Elizalde's $k$-generalization from Sherry H. F. Yan and Xue Zhu, "Quasi-Stirling Polynomials on
Multisets" (`arXiv:2106.04347`, Section 1 & Section 2).

All declarations reside in `namespace Papers.arxiv_2106_04347` under standard Lean axioms.

## Main declarations

- `card_halfEdgeTree_mul`, `card_halfEdgeTree_eq_div`: enumeration of
  `\mathcal{T}^*_{\mathcal{M}, m}` (`(\ref{eqT*})`).
- `quasiStirlingPoly_eq_one_sub_pow_mul_gf`, `gf_eq_quasiStirlingPoly_mul_invOneSubPow`,
  `gf_eq_quasiStirlingPoly_mul_inv`: Theorem `\ref{mainth1}` (`(\ref{eqmain})`).
- `elizalde_pair_gf_mul_eq`, `elizalde_pair_gf_eq_mul_inv`: Elizalde's identity (`(\ref{eq3})`).
- `eulerian_quasiStirling_gf_mul_eq`, `eulerian_quasiStirling_gf_eq_mul_inv`,
  `quasiStirlingPoly_Icc_eq_X_mul_hirzebruchEulerianPoly`: Eulerian polynomial specialization.
- `quasiStirlingPoly_eq_reducedStirlingPoly`: Corollary `\ref{coro1}`.
- `exists_stirlingPoly_eq_quasiStirlingPoly`, `isNonposRealRooted_quasiStirlingPoly`,
  `splits_quasiStirlingPoly`, `nodup_roots_quasiStirlingPoly`,
  `zero_mem_roots_quasiStirlingPoly`, `root_le_zero_quasiStirlingPoly`,
  `natDegree_quasiStirlingPoly`, `quasiStirlingPoly_ne_zero`, `coeff_zero_quasiStirlingPoly`:
  Corollary `\ref{coro3}` for arbitrary finite multisets over any linear order.
- `hasUltraLogConcaveCoeffsAt_quasiStirlingPoly`, `hasLogConcaveCoeffsAt_quasiStirlingPoly`,
  `isUnimodalFin_quasiStirlingPoly` (and `_nat` variants): Corollary `\ref{coro2}`.
- `card_quasiStirlingPerms_stirlingDes_eq`, `conjecture_archer_gregory_pennington_slayden`,
  `card_quasiStirlingPerms_pair_eq_factorial_mul_catalan`: Conjecture `\ref{con1}` and the
  Archer et al. / Elizalde enumerations.
- `naiveQuasiStirlingPoly_replicate_four_ne_stirlingPoly`,
  `naiveQuasiStirlingPoly_replicate_four_gf_ne`,
  `quasiStirlingPerms_replicate_three_ne_naive`,
  `quasiStirlingPoly_pair_two_ne_naiveStirlingPoly_reduced`: counterexamples for the prose
  omissions in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2106_04347

public section

open scoped Polynomial PowerSeries

/-! ### 1. Half-Edge Tree Enumeration (`(\ref{eqT*})`) and Theorem 1.2 (`\ref{mainth1}`) -/

private lemma multisetOfMultiplicity_ne_zero {n : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) : multisetOfMultiplicity n k ≠ 0 := by
  intro h0
  have hmem : 1 ∈ multisetOfMultiplicity n k :=
    (mem_multisetOfMultiplicity n k 1).mpr ⟨le_rfl, hn, hk 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)⟩
  rw [h0] at hmem
  exact Multiset.notMem_zero 1 hmem

private lemma pos_of_mem_multisetOfMultiplicity' {n : ℕ} {k : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ multisetOfMultiplicity n k) : 0 < x :=
  pos_of_mem_multisetOfMultiplicity hx

/-- Equation `(\ref{eqT*})` of `multis.tex` (cleared-denominator form in `ℕ`): for `1 ≤ n` and
`∀ i ∈ Icc 1 n, 1 ≤ k i`,
`|T^*_{M, m}| * (K - n + 1) = m ^ n * choose (K - n + m) m`. -/
theorem card_halfEdgeTree_mul {n m : ℕ} {k : ℕ → ℕ} (hn : 1 ≤ n)
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    Fintype.card (HalfEdgeTree (multisetOfMultiplicity n k) m) *
        (∑ i ∈ Finset.Icc 1 n, k i - n + 1) =
      m ^ n * (∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m := by
  rw [Fintype.card_congr (psiEquiv (multisetOfMultiplicity n k) m).symm]
  exact card_blockTree_mul hn hk

/-- Equation `(\ref{eqT*})` of `multis.tex` over any characteristic-zero field `F`:
`|T^*_{M, m}| = m ^ n / (K - n + 1) * choose (K - n + m) m`. -/
theorem card_halfEdgeTree_eq_div (F : Type*) [Field F] [CharZero F] {n m : ℕ} {k : ℕ → ℕ}
    (hn : 1 ≤ n) (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    (Fintype.card (HalfEdgeTree (multisetOfMultiplicity n k) m) : F) =
      (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
        ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F) := by
  rw [Fintype.card_congr (psiEquiv (multisetOfMultiplicity n k) m).symm]
  exact card_blockTree_eq_div hn hk

/-- **Theorem 1.2 (`\ref{mainth1}`, eq `(\ref{eqmain})`)** of `multis.tex` (cleared-denominator form
in `F⟦X⟧`): for `1 ≤ n` and `∀ i ∈ Icc 1 n, 1 ≤ k i` with `K = ∑ i ∈ Icc 1 n, k i`,
`(1 - X) ^ (K + 1) * ∑_{m=0}^∞ (m^n / (K - n + 1)) choose(K - n + m, m) X^m = Qbar_M(X)`. -/
theorem quasiStirlingPoly_eq_one_sub_pow_mul_gf (F : Type*) [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    (1 - PowerSeries.X : F⟦X⟧) ^ (∑ i ∈ Finset.Icc 1 n, k i + 1) *
        PowerSeries.mk (fun m ↦
          (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
            ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F)) =
      (quasiStirlingPoly F (multisetOfMultiplicity n k) : F⟦X⟧) := by
  set M := multisetOfMultiplicity n k
  have hM_pos : ∀ x ∈ M, 0 < x := fun _ hx ↦ pos_of_mem_multisetOfMultiplicity' hx
  have hM_ne : M ≠ 0 := multisetOfMultiplicity_ne_zero hn hk
  have hcard : M.card = ∑ i ∈ Finset.Icc 1 n, k i := card_multisetOfMultiplicity n k
  have hfun : (fun m : ℕ ↦ (Fintype.card (HalfEdgeTree M m) : F)) =
      fun m : ℕ ↦ (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
        ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F) :=
    funext fun m ↦ card_halfEdgeTree_eq_div F hn hk
  have hgf := gf_halfEdgeTree_eq_sum_treeM F hM_pos hM_ne
  rw [hcard, hfun] at hgf
  rw [hgf, quasiStirlingPoly_eq_sum_treeM F hM_pos]

/-- **Theorem 1.2 (`\ref{mainth1}`, eq `(\ref{eqmain})`)** expressed via `PowerSeries.invOneSubPow`:
`∑_{m=0}^∞ (m^n / (K - n + 1)) choose(K - n + m, m) X^m = Qbar_M(X) * (1 - X)^{-(K + 1)}`. -/
theorem gf_eq_quasiStirlingPoly_mul_invOneSubPow (F : Type*) [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    PowerSeries.mk (fun m ↦
        (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
          ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F)) =
      (quasiStirlingPoly F (multisetOfMultiplicity n k) : F⟦X⟧) *
        (PowerSeries.invOneSubPow F (∑ i ∈ Finset.Icc 1 n, k i + 1) : F⟦X⟧) := by
  have h := congrArg (fun p : F⟦X⟧ ↦
    (PowerSeries.invOneSubPow F (∑ i ∈ Finset.Icc 1 n, k i + 1) : F⟦X⟧) * p)
    (quasiStirlingPoly_eq_one_sub_pow_mul_gf F hn hk)
  rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.inv_eq_val_inv,
    Units.mul_inv, one_mul, mul_comm] at h
  exact h

/-- **Theorem 1.2 (`\ref{mainth1}`, eq `(\ref{eqmain})`)** expressed with the ring inverse in
`F⟦X⟧`:
`∑_{m=0}^∞ (m^n / (K - n + 1)) choose(K - n + m, m) X^m = Qbar_M(X) * ((1 - X) ^ (K + 1))⁻¹`. -/
theorem gf_eq_quasiStirlingPoly_mul_inv (F : Type*) [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ → ℕ} (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    PowerSeries.mk (fun m ↦
        (m : F) ^ n / ((∑ i ∈ Finset.Icc 1 n, k i - n + 1 : ℕ) : F) *
          ((∑ i ∈ Finset.Icc 1 n, k i - n + m).choose m : F)) =
      (quasiStirlingPoly F (multisetOfMultiplicity n k) : F⟦X⟧) *
        ((1 - PowerSeries.X : F⟦X⟧) ^ (∑ i ∈ Finset.Icc 1 n, k i + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      ((1 - PowerSeries.X : F⟦X⟧) ^ (∑ i ∈ Finset.Icc 1 n, k i + 1)) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact quasiStirlingPoly_eq_one_sub_pow_mul_gf F hn hk

/-! ### 2. Elizalde's Identity (`(\ref{eq3})`) and Eulerian Polynomial Specialization -/

private lemma sum_Icc_const_two (n : ℕ) : ∑ _i ∈ Finset.Icc 1 n, 2 = 2 * n := by
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega

private lemma sum_Icc_const_one (n : ℕ) : ∑ _i ∈ Finset.Icc 1 n, 1 = n := by
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; omega

/-- **Elizalde's formula** (`multis.tex` eq `(\ref{eq3})`, L148) in cleared-denominator form: for
`1 ≤ n` and `M = {1^2, 2^2, ..., n^2}`,
`(1 - X) ^ (2n + 1) * ∑_{m=0}^∞ (m^n / (n + 1)) choose(n + m, m) X^m = Qbar_M(X)`. -/
theorem elizalde_pair_gf_mul_eq (F : Type*) [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X : F⟦X⟧) ^ (2 * n + 1) *
        PowerSeries.mk (fun m ↦
          (m : F) ^ n / ((n + 1 : ℕ) : F) * ((n + m).choose m : F)) =
      (quasiStirlingPoly F (multisetOfMultiplicity n (fun _ ↦ 2)) : F⟦X⟧) := by
  have h := quasiStirlingPoly_eq_one_sub_pow_mul_gf F hn (k := fun _ ↦ 2) fun _ _ ↦ by omega
  rwa [sum_Icc_const_two, show 2 * n - n = n by omega] at h

/-- **Elizalde's formula** (`multis.tex` eq `(\ref{eq3})`, L148) in inverse-factor form in `F⟦X⟧`.
-/
theorem elizalde_pair_gf_eq_mul_inv (F : Type*) [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.mk (fun m ↦
        (m : F) ^ n / ((n + 1 : ℕ) : F) * ((n + m).choose m : F)) =
      (quasiStirlingPoly F (multisetOfMultiplicity n (fun _ ↦ 2)) : F⟦X⟧) *
        ((1 - PowerSeries.X : F⟦X⟧) ^ (2 * n + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : F⟦X⟧) ^ (2 * n + 1)) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact elizalde_pair_gf_mul_eq F hn

private lemma multisetOfMultiplicity_const_one (n : ℕ) :
    multisetOfMultiplicity n (fun _ ↦ 1) = (Finset.Icc 1 n).val := by
  rw [multisetOfMultiplicity_def]
  induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih, Multiset.replicate_one,
      Finset.insert_val_of_notMem (by simp), ← Multiset.singleton_add]

/-- On `{1, 2, ..., n}`, every permutation is a quasi-Stirling permutation and the quasi-Stirling
polynomial agrees with the Eulerian polynomial `X * hirzebruchEulerianPoly R n` (`multis.tex`
L166-169). -/
theorem quasiStirlingPoly_Icc_eq_X_mul_hirzebruchEulerianPoly (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    quasiStirlingPoly R (multisetOfMultiplicity n (fun _ ↦ 1)) =
      Polynomial.X * Polynomial.hirzebruchEulerianPoly R n := by
  rw [multisetOfMultiplicity_const_one, quasiStirlingPoly_def,
    quasiStirlingPerms_of_nodup (Finset.Icc 1 n).nodup, ← Multiset.stirlingPerms_of_nodup
      (Finset.Icc 1 n).nodup, ← Multiset.stirlingPoly_def]
  exact Multiset.stirlingPoly_Icc_eq_X_mul_hirzebruchEulerianPoly hn

/-- Classical generating identity for Eulerian polynomials (`multis.tex` L166-169, `\cite{Fota}`):
`(1 - X) ^ (n + 1) * ∑_{m=0}^∞ m^n X^m = Qbar_{\{1,...,n\}}(X) = X * p_n(X)`. -/
theorem eulerian_quasiStirling_gf_mul_eq (F : Type*) [Field F] [CharZero F] {n : ℕ}
    (hn : 1 ≤ n) :
    (1 - PowerSeries.X : F⟦X⟧) ^ (n + 1) * PowerSeries.mk (fun m : ℕ ↦ (m : F) ^ n) =
      (quasiStirlingPoly F (multisetOfMultiplicity n (fun _ ↦ 1)) : F⟦X⟧) := by
  have h := quasiStirlingPoly_eq_one_sub_pow_mul_gf F hn (k := fun _ ↦ 1) fun _ _ ↦ le_rfl
  simp only [sum_Icc_const_one, Nat.sub_self, zero_add, Nat.choose_self, Nat.cast_one,
    div_one, mul_one] at h
  exact h

/-- Inverse-factor form of the Eulerian polynomial identity (`multis.tex` L166-169). -/
theorem eulerian_quasiStirling_gf_eq_mul_inv (F : Type*) [Field F] [CharZero F] {n : ℕ}
    (hn : 1 ≤ n) :
    PowerSeries.mk (fun m : ℕ ↦ (m : F) ^ n) =
      ((Polynomial.X * Polynomial.hirzebruchEulerianPoly F n : F[X]) : F⟦X⟧) *
        ((1 - PowerSeries.X : F⟦X⟧) ^ (n + 1))⁻¹ := by
  have hconst : PowerSeries.constantCoeff ((1 - PowerSeries.X : F⟦X⟧) ^ (n + 1)) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm,
    ← quasiStirlingPoly_Icc_eq_X_mul_hirzebruchEulerianPoly F hn]
  exact eulerian_quasiStirling_gf_mul_eq F hn

/-! ### 3. Corollary 1.3 (`\ref{coro1}`): Reduction to Multiset Stirling Polynomials -/

private lemma multisetOfMultiplicity_reduced (n K : ℕ) (hn : 1 ≤ n) (_hK : n ≤ K) :
    multisetOfMultiplicity n (fun i ↦ if i = 1 then K - n + 1 else 1) =
      reducedStirlingMultiset n K := by
  ext x
  rw [count_multisetOfMultiplicity, count_reducedStirlingMultiset]
  rcases eq_or_ne x 1 with rfl | hx1
  · simp [hn]
  · simp only [↓reduceIte, hx1]
    split_ifs with h1 h2 h2 <;> omega

private lemma sum_Icc_reduced (n K : ℕ) (hn : 1 ≤ n) (hK : n ≤ K) :
    ∑ i ∈ Finset.Icc 1 n, (if i = 1 then K - n + 1 else 1) = K := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [← Finset.add_sum_erase _ _ h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hrest : ∑ i ∈ (Finset.Icc 1 n).erase 1, (if i = 1 then K - n + 1 else 1) =
      ∑ _i ∈ (Finset.Icc 1 n).erase 1, 1 :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h1, Nat.card_Icc, smul_eq_mul]; omega

/-- **Corollary 1.3 (`\ref{coro1}`)** of `multis.tex`: over any semiring `R`, for `1 ≤ n` and
`∀ i ∈ Icc 1 n, 1 ≤ k i` with `K = ∑ i ∈ Icc 1 n, k i`,
`\overline{Q}_{\mathcal{M}}(X) = Q_{\mathcal{M}'}(X)` where `\mathcal{M}' = {1^{K-n+1}, 2, ..., n}`.
-/
theorem quasiStirlingPoly_eq_reducedStirlingPoly (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ → ℕ} (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    quasiStirlingPoly R (multisetOfMultiplicity n k) =
      (reducedStirlingMultiset n (∑ i ∈ Finset.Icc 1 n, k i)).stirlingPoly R := by
  set K := ∑ i ∈ Finset.Icc 1 n, k i
  have hK : n ≤ K := by
    calc n = ∑ _i ∈ Finset.Icc 1 n, 1 := (sum_Icc_const_one n).symm
      _ ≤ ∑ i ∈ Finset.Icc 1 n, k i := Finset.sum_le_sum hk
  let k' : ℕ → ℕ := fun i ↦ if i = 1 then K - n + 1 else 1
  have hk' : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k' i := fun i _ ↦ by dsimp only [k']; split_ifs <;> omega
  have hK' : ∑ i ∈ Finset.Icc 1 n, k' i = K := sum_Icc_reduced n K hn hK
  have hgf1 := gf_eq_quasiStirlingPoly_mul_invOneSubPow ℚ hn hk
  have hgf2 := gf_eq_quasiStirlingPoly_mul_invOneSubPow ℚ hn hk'
  change _ = (quasiStirlingPoly ℚ (multisetOfMultiplicity n k') : ℚ⟦X⟧) *
    (PowerSeries.invOneSubPow ℚ (∑ i ∈ Finset.Icc 1 n, k' i + 1) : ℚ⟦X⟧) at hgf2
  rw [hK'] at hgf2
  have heq_ps :
      (quasiStirlingPoly ℚ (multisetOfMultiplicity n k) : ℚ⟦X⟧) *
        (PowerSeries.invOneSubPow ℚ (K + 1) : ℚ⟦X⟧) =
      (quasiStirlingPoly ℚ (multisetOfMultiplicity n k') : ℚ⟦X⟧) *
        (PowerSeries.invOneSubPow ℚ (K + 1) : ℚ⟦X⟧) := hgf1.symm.trans hgf2
  have heq_coe : (quasiStirlingPoly ℚ (multisetOfMultiplicity n k) : ℚ⟦X⟧) =
      (quasiStirlingPoly ℚ (multisetOfMultiplicity n k') : ℚ⟦X⟧) := by
    have hmul := congrArg (· * (1 - PowerSeries.X : ℚ⟦X⟧) ^ (K + 1)) heq_ps
    simpa [mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow] using hmul
  have heq_rat : quasiStirlingPoly ℚ (multisetOfMultiplicity n k) =
      quasiStirlingPoly ℚ (multisetOfMultiplicity n k') := by
    ext d
    simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff d) heq_coe
  have heq_nat : quasiStirlingPoly ℕ (multisetOfMultiplicity n k) =
      quasiStirlingPoly ℕ (multisetOfMultiplicity n k') := by
    apply Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    rwa [map_quasiStirlingPoly, map_quasiStirlingPoly]
  rw [multisetOfMultiplicity_reduced n K hn hK, quasiStirlingPoly_reducedStirlingMultiset]
    at heq_nat
  rw [← map_quasiStirlingPoly (Nat.castRingHom R), heq_nat, Multiset.map_stirlingPoly]

/-! ### 4. Order-Isomorphism Reduction and Corollaries 1.4 (`\ref{coro3}`) & 1.5 (`\ref{coro2}`) -/

private lemma card_toFinset_multisetOfMultiplicity_of_pos {n : ℕ} {k : ℕ → ℕ}
    (hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i) :
    (multisetOfMultiplicity n k).toFinset.card = n := by
  rw [toFinset_multisetOfMultiplicity_of_pos fun i hi ↦ hk i hi, Nat.card_Icc]; omega

private lemma card_toFinset_reducedStirlingMultiset (n K : ℕ) (hn : 1 ≤ n) (_hK : n ≤ K) :
    (reducedStirlingMultiset n K).toFinset.card = n := by
  have hfs : (reducedStirlingMultiset n K).toFinset = Finset.Icc 1 n := by
    ext x; simp only [Multiset.mem_toFinset, mem_reducedStirlingMultiset, Finset.mem_Icc]
    omega
  rw [hfs, Nat.card_Icc]; omega

/-- Order-isomorphism bridge: for any finite multiset `M` over any linear order `α`, there is a
natural-number multiset `M'` with matching support cardinality (`M' = 0 ↔ M = 0`) whose Stirling
polynomial equals `quasiStirlingPoly R M` over every semiring `R`. -/
theorem exists_stirlingPoly_eq_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    ∃ M' : Multiset ℕ, (M' = 0 ↔ M = 0) ∧ M'.toFinset.card = M.toFinset.card ∧
      ∀ (R : Type*) [Semiring R], quasiStirlingPoly R M = M'.stirlingPoly R := by
  by_cases hM : M = 0
  · exact ⟨0, by simp [hM], by simp [hM], fun R _ ↦ by simp [hM]⟩
  · set s := M.toFinset
    set n := s.card
    have hs_ne : s.Nonempty := Multiset.toFinset_nonempty.mpr hM
    have hn : 1 ≤ n := Finset.one_le_card.mpr hs_ne
    let iso : Fin n ≃o s := s.orderIsoOfFin rfl
    let g : ℕ → α := fun i ↦
      if hi : 1 ≤ i ∧ i ≤ n then (iso ⟨i - 1, by omega⟩).1 else s.min' hs_ne
    let k : ℕ → ℕ := fun i ↦ if 1 ≤ i ∧ i ≤ n then M.count (g i) else 1
    have hg_apply : ∀ {i : ℕ} (hi : 1 ≤ i ∧ i ≤ n),
        g i = (iso ⟨i - 1, by omega⟩).1 := fun {i} hi ↦ by
      dsimp only [g]; simp only [hi, and_self, ↓reduceDIte]
    have hk_apply : ∀ {i : ℕ} (hi : 1 ≤ i ∧ i ≤ n), k i = M.count (g i) := fun {i} hi ↦ by
      dsimp only [k]; simp only [hi, and_self, ↓reduceIte]
    have hk : ∀ i ∈ Finset.Icc 1 n, 1 ≤ k i := fun i hi ↦ by
      have hi' := Finset.mem_Icc.mp hi
      rw [hk_apply hi', hg_apply hi']
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (iso ⟨i - 1, by omega⟩).2)
    have hmap_eq : (multisetOfMultiplicity n k).map g = M := by
      ext x
      rw [Multiset.count_map]
      by_cases hx : x ∈ s
      · let idx := (iso.symm ⟨x, hx⟩).val + 1
        have hidx_mem : idx ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (iso.symm ⟨x, hx⟩).isLt⟩
        have hg_idx : g idx = x := by
          rw [hg_apply (Finset.mem_Icc.mp hidx_mem)]
          have hfin : (⟨idx - 1, by omega⟩ : Fin n) = iso.symm ⟨x, hx⟩ :=
            Fin.ext (by simp [idx])
          rw [hfin, iso.apply_symm_apply]
        have hfilt : (multisetOfMultiplicity n k).filter (fun i ↦ x = g i) =
            Multiset.replicate (M.count x) idx := by
          ext y
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases hy : idx = y
          · subst hy
            simp only [hg_idx, ↓reduceIte, count_multisetOfMultiplicity,
              Finset.mem_Icc.mp hidx_mem, and_self]
            rw [hk_apply (Finset.mem_Icc.mp hidx_mem), hg_idx]
          · simp only [hy, ↓reduceIte]
            by_cases hxy : x = g y
            · subst hxy
              by_cases hy_mem : y ∈ Finset.Icc 1 n
              · exfalso; apply hy
                have hg_y := hg_apply (Finset.mem_Icc.mp hy_mem)
                have hxy_sub : (⟨g y, hx⟩ : s) =
                    iso ⟨y - 1, by have := Finset.mem_Icc.mp hy_mem; omega⟩ :=
                  Subtype.ext hg_y
                have hfin := congrArg (fun z : s ↦ (iso.symm z).val) hxy_sub
                simp only [iso.symm_apply_apply] at hfin
                have := (Finset.mem_Icc.mp hy_mem).1; dsimp only [idx]; omega
              · simp only [↓reduceIte, count_multisetOfMultiplicity]
                exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr h) hy_mem
            · simp [hxy]
        rw [hfilt, Multiset.card_replicate]
      · have hzero : (multisetOfMultiplicity n k).filter (fun i ↦ x = g i) = 0 := by
          rw [Multiset.filter_eq_nil]; intro y hy hxy
          have hy_mem := (mem_multisetOfMultiplicity n k y).mp hy
          apply hx; rw [hxy, hg_apply ⟨hy_mem.1, hy_mem.2.1⟩]
          exact (iso ⟨y - 1, by omega⟩).2
        rw [hzero, Multiset.card_zero, Multiset.count_eq_zero.mpr (by simpa [s] using hx)]
    have hg_mono : ∀ i ∈ multisetOfMultiplicity n k,
        ∀ j ∈ multisetOfMultiplicity n k, g i < g j ↔ i < j := fun i hi j hj ↦ by
      have hi' := (mem_multisetOfMultiplicity n k i).mp hi
      have hj' := (mem_multisetOfMultiplicity n k j).mp hj
      rw [hg_apply ⟨hi'.1, hi'.2.1⟩, hg_apply ⟨hj'.1, hj'.2.1⟩]
      change (iso ⟨i - 1, by omega⟩) < (iso ⟨j - 1, by omega⟩) ↔ i < j
      rw [iso.lt_iff_lt, Fin.lt_def]; dsimp only; omega
    set K := ∑ i ∈ Finset.Icc 1 n, k i
    have hK : n ≤ K := by
      calc n = ∑ _i ∈ Finset.Icc 1 n, 1 := (sum_Icc_const_one n).symm
        _ ≤ ∑ i ∈ Finset.Icc 1 n, k i := Finset.sum_le_sum hk
    refine ⟨reducedStirlingMultiset n K, ?_, card_toFinset_reducedStirlingMultiset n K hn hK,
      fun R _ ↦ ?_⟩
    · have hne' : reducedStirlingMultiset n K ≠ 0 := fun h0 ↦ by
        have hmem : 1 ∈ reducedStirlingMultiset n K :=
          (mem_reducedStirlingMultiset n K 1).mpr (.inl rfl)
        rw [h0] at hmem; exact Multiset.notMem_zero 1 hmem
      exact ⟨fun h0 ↦ absurd h0 hne', fun h0 ↦ absurd h0 hM⟩
    · calc quasiStirlingPoly R M
          = quasiStirlingPoly R ((multisetOfMultiplicity n k).map g) := by rw [hmap_eq]
        _ = quasiStirlingPoly R (multisetOfMultiplicity n k) :=
          quasiStirlingPoly_map_of_strictMonoOn R hg_mono
        _ = (reducedStirlingMultiset n K).stirlingPoly R :=
          quasiStirlingPoly_eq_reducedStirlingPoly R hn hk

/-- **Corollary 1.4 (`\ref{coro3}`)** of `multis.tex` (factorization form): for any finite
multiset `M` over any linear order `α`, `quasiStirlingPoly ℝ M = X * q` where `q` has simple
strictly negative real roots. -/
theorem exists_hasSimpleNegRoots_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    ∃ q : ℝ[X],
      quasiStirlingPoly ℝ M = Polynomial.X * q ∧
      q.HasSimpleNegRoots ∧
      (M ≠ 0 → q.natDegree = M.toFinset.card - 1) ∧
      (M = 0 → q = 1) := by
  obtain ⟨M', hzero, hcard, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  obtain ⟨q, hq_eq, hq_simple, hq_deg, hq_zero⟩ :=
    Multiset.exists_hasSimpleNegRoots_stirlingPoly M'
  refine ⟨q, (hpoly ℝ).trans hq_eq, hq_simple, fun hM ↦ ?_, fun hM ↦ hq_zero (hzero.mpr hM)⟩
  rw [hq_deg (mt hzero.mp hM), hcard]

/-- **Corollary 1.4 (`\ref{coro3}`)** of `multis.tex`: for any finite multiset `M` over any
linear order `α`, `quasiStirlingPoly ℝ M` is positive-leading nonpositive real-rooted. -/
theorem isNonposRealRooted_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (quasiStirlingPoly ℝ M).IsNonposRealRooted := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly ℝ]
  exact Multiset.isNonposRealRooted_stirlingPoly M'

/-- **Corollary 1.4 (`\ref{coro3}`)**: for any finite multiset `M` over any linear order `α`,
`quasiStirlingPoly ℝ M` splits over `ℝ`. -/
theorem splits_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (quasiStirlingPoly ℝ M).Splits :=
  (isNonposRealRooted_quasiStirlingPoly M).splits

/-- For any finite multiset `M` over any linear order `α`, `quasiStirlingPoly ℝ M` has simple
real roots. -/
theorem nodup_roots_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (quasiStirlingPoly ℝ M).roots.Nodup := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly ℝ]
  exact Multiset.nodup_roots_stirlingPoly M'

/-- Zero is always a root of `quasiStirlingPoly ℝ M`. -/
theorem zero_mem_roots_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α) :
    (0 : ℝ) ∈ (quasiStirlingPoly ℝ M).roots := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly ℝ]
  exact Multiset.zero_mem_roots_stirlingPoly M'

/-- Every root of `quasiStirlingPoly ℝ M` is nonpositive. -/
theorem root_le_zero_quasiStirlingPoly {α : Type*} [LinearOrder α] {M : Multiset α} {r : ℝ}
    (hr : r ∈ (quasiStirlingPoly ℝ M).roots) : r ≤ 0 :=
  (isNonposRealRooted_quasiStirlingPoly M).root_le_zero hr

/-- Over any characteristic-zero semiring `R`, the degree of `quasiStirlingPoly R M` is `1` if
`M = 0` and `M.toFinset.card` otherwise. -/
theorem natDegree_quasiStirlingPoly {R : Type*} [Semiring R] [CharZero R]
    {α : Type*} [LinearOrder α] (M : Multiset α) :
    (quasiStirlingPoly R M).natDegree = if M = 0 then 1 else M.toFinset.card := by
  obtain ⟨M', hzero, hcard, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly R, Multiset.natDegree_stirlingPoly, hcard]
  by_cases hM : M = 0
  · simp [hM, hzero.mpr hM]
  · simp [hM, mt hzero.mp hM]

/-- Over any characteristic-zero semiring `R`, `quasiStirlingPoly R M` is nonzero. -/
theorem quasiStirlingPoly_ne_zero {R : Type*} [Semiring R] [CharZero R]
    {α : Type*} [LinearOrder α] (M : Multiset α) :
    quasiStirlingPoly R M ≠ 0 := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly R]
  exact Multiset.stirlingPoly_ne_zero M'

/-- Over any semiring `R`, the constant coefficient of `quasiStirlingPoly R M` is `0`. -/
theorem coeff_zero_quasiStirlingPoly (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) :
    (quasiStirlingPoly R M).coeff 0 = 0 := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly R]
  exact Multiset.coeff_zero_stirlingPoly R M'

/-- **Corollary 1.5 (`\ref{coro2}`)** of `multis.tex` (ultra-log-concavity over `ℝ`): the
coefficients of `quasiStirlingPoly ℝ M` are ultra-log-concave of any order `d` at least its degree.
-/
theorem hasUltraLogConcaveCoeffsAt_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (quasiStirlingPoly ℝ M).natDegree ≤ d) :
    (quasiStirlingPoly ℝ M).HasUltraLogConcaveCoeffsAt d :=
  (isNonposRealRooted_quasiStirlingPoly M).hasUltraLogConcaveCoeffsAt hd

/-- **Corollary 1.5 (`\ref{coro2}`)** of `multis.tex` (log-concavity over `ℝ`): for any finite
multiset `M`, the coefficients of `quasiStirlingPoly ℝ M` are log-concave. -/
theorem hasLogConcaveCoeffsAt_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (quasiStirlingPoly ℝ M).natDegree ≤ d) :
    (quasiStirlingPoly ℝ M).HasLogConcaveCoeffsAt d :=
  (hasUltraLogConcaveCoeffsAt_quasiStirlingPoly M hd).hasLogConcaveCoeffsAt

/-- **Corollary 1.5 (`\ref{coro2}`)** of `multis.tex` (unimodality over `ℝ`): for any finite
multiset `M`, the coefficient sequence of `quasiStirlingPoly ℝ M` is unimodal. -/
theorem isUnimodalFin_quasiStirlingPoly {α : Type*} [LinearOrder α] (M : Multiset α)
    {d : ℕ} (hd : (quasiStirlingPoly ℝ M).natDegree ≤ d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ (quasiStirlingPoly ℝ M).coeff i) :=
  (isNonposRealRooted_quasiStirlingPoly M).isUnimodalFin hd

/-- Natural-number ultra-log-concavity of `quasiStirlingPoly ℕ M`. -/
theorem hasUltraLogConcaveCoeffsAt_quasiStirlingPoly_nat {α : Type*} [LinearOrder α]
    (M : Multiset α) {d : ℕ} (hd : (quasiStirlingPoly ℕ M).natDegree ≤ d) :
    (quasiStirlingPoly ℕ M).HasUltraLogConcaveCoeffsAt d := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly ℕ] at hd ⊢
  exact Multiset.hasUltraLogConcaveCoeffsAt_stirlingPoly_nat M' hd

/-- **Corollary 1.5 (`\ref{coro2}`)** (log-concavity over `ℕ`): for any finite multiset `M`,
the natural-number coefficient sequence of `quasiStirlingPoly ℕ M` is log-concave. -/
theorem hasLogConcaveCoeffsAt_quasiStirlingPoly_nat {α : Type*} [LinearOrder α]
    (M : Multiset α) {d : ℕ} (hd : (quasiStirlingPoly ℕ M).natDegree ≤ d) :
    (quasiStirlingPoly ℕ M).HasLogConcaveCoeffsAt d := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly ℕ] at hd ⊢
  exact Multiset.hasLogConcaveCoeffsAt_stirlingPoly_nat M' hd

/-- **Corollary 1.5 (`\ref{coro2}`)** (unimodality over `ℕ`): for any finite multiset `M`,
the natural-number coefficient sequence of `quasiStirlingPoly ℕ M` is unimodal. -/
theorem isUnimodalFin_quasiStirlingPoly_nat {α : Type*} [LinearOrder α]
    (M : Multiset α) {d : ℕ} (hd : (quasiStirlingPoly ℕ M).natDegree ≤ d) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ (quasiStirlingPoly ℕ M).coeff i) := by
  obtain ⟨M', _, _, hpoly⟩ := exists_stirlingPoly_eq_quasiStirlingPoly M
  rw [hpoly ℕ] at hd ⊢
  exact Multiset.isUnimodalFin_stirlingPoly_nat M' hd

/-! ### 5. Conjecture 1.1 (`\ref{con1}`), Elizalde's Theorem, and Archer et al.'s Enumeration -/

private lemma coeff_quasiStirlingPoly_nat {α : Type*} [LinearOrder α] (M : Multiset α) (d : ℕ) :
    (quasiStirlingPoly ℕ M).coeff d =
      ((quasiStirlingPerms M).filter (fun π ↦ π.stirlingDes = d)).card := by
  classical
  rw [quasiStirlingPoly_eq_sum ℕ inferInstance inferInstance M, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_boole, Nat.cast_id]
  congr 1; ext π; simp [eq_comm]

private lemma sum_Icc_const (n k : ℕ) : ∑ _i ∈ Finset.Icc 1 n, k = k * n := by
  rw [Finset.sum_const, Nat.card_Icc]; simp [Nat.mul_comm]

/-- **Elizalde's theorem** (`multis.tex` L140-141, generalized to all `1 ≤ k`): for `1 ≤ n` and
`1 ≤ k`, the number of quasi-Stirling permutations of `{1^k, 2^k, ..., n^k}` with `n` descents is
`((k - 1) * n + 1) ^ (n - 1)`. -/
theorem card_quasiStirlingPerms_stirlingDes_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((quasiStirlingPerms (multisetOfMultiplicity n (fun _ ↦ k))).filter
        (fun π ↦ π.stirlingDes = n)).card = ((k - 1) * n + 1) ^ (n - 1) := by
  rw [← coeff_quasiStirlingPoly_nat,
    quasiStirlingPoly_eq_reducedStirlingPoly ℕ hn (k := fun _ ↦ k) fun _ _ ↦ hk,
    sum_Icc_const, reducedStirlingMultiset_def,
    show k * n - n + 1 = (k - 1) * n + 1 by rw [← Nat.sub_one_mul k n]]
  exact Multiset.coeff_top_stirlingPoly_replicate_add_Icc (by omega) hn

/-- **Conjecture 1.1 (`\ref{con1}`)** of Archer–Gregory–Pennington–Slayden (`multis.tex` L137-139):
for `1 ≤ n`, the number of quasi-Stirling permutations of `{1^2, 2^2, ..., n^2}` with `n` descents
is `(n + 1) ^ (n - 1)`. -/
theorem conjecture_archer_gregory_pennington_slayden {n : ℕ} (hn : 1 ≤ n) :
    ((quasiStirlingPerms (multisetOfMultiplicity n (fun _ ↦ 2))).filter
        (fun π ↦ π.stirlingDes = n)).card = (n + 1) ^ (n - 1) := by
  simpa using card_quasiStirlingPerms_stirlingDes_eq (k := 2) hn (by omega)

private lemma card_stirlingPerms_replicate_add_Icc (c n : ℕ) (hn : 1 ≤ n) :
    (Multiset.replicate c 1 + (Finset.Icc 2 n).val).stirlingPerms.card =
      ∏ j ∈ Finset.range (n - 1), (c + 1 + j) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.empty_val, add_zero, Multiset.stirlingPerms_replicate,
      Finset.card_singleton, Nat.sub_self, Finset.range_zero, Finset.prod_empty]
  | succ m hm ih =>
    set M := Multiset.replicate c 1 + (Finset.Icc 2 m).val
    have hsplit : Multiset.replicate c 1 + (Finset.Icc 2 (m + 1)).val =
        M + Multiset.replicate 1 (m + 1) := by
      have hins : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.insert_val_of_notMem (by simp), Multiset.replicate_one,
        ← Multiset.singleton_add, add_comm {(m + 1)}, ← add_assoc]
    have hlt : ∀ x ∈ M, x < m + 1 := fun x hx ↦ by
      rcases Multiset.mem_add.mp hx with h1 | h2
      · rw [(Multiset.mem_replicate.mp h1).2]; omega
      · have := Finset.mem_Icc.mp (Finset.mem_val.mp h2); omega
    have hcard : M.card = c + (m - 1) := by
      rw [Multiset.card_add, Multiset.card_replicate]
      change c + (Finset.Icc 2 m).card = c + (m - 1)
      rw [Nat.card_Icc]; omega
    have heqv := Multiset.stirlingInsertMaxEquiv hlt (le_rfl : 1 ≤ 1)
    rw [hsplit, ← Fintype.card_coe (M + Multiset.replicate 1 (m + 1)).stirlingPerms,
      ← Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, ih,
      hcard, Nat.add_sub_cancel]
    conv_rhs => rw [show m = (m - 1) + 1 by omega, Finset.prod_range_succ]
    rw [show c + (m - 1) + 1 = c + 1 + (m - 1) by omega]

private lemma prod_range_add_eq_factorial_div (a k : ℕ) :
    a.factorial * ∏ j ∈ Finset.range k, (a + 1 + j) = (a + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ, mul_comm]
    congr 1; omega

/-- Total count of quasi-Stirling permutations on `{1^2, 2^2, ..., n^2}` (`multis.tex` L132-136,
\cite{Archer}): `|\overline{\mathcal{Q}}_{\{1^2,...,n^2\}}| * (n + 1) = n! * choose (2n) n`. -/
theorem card_quasiStirlingPerms_pair_mul_eq (n : ℕ) :
    (quasiStirlingPerms (multisetOfMultiplicity n (fun _ ↦ 2))).card * (n + 1) =
      n.factorial * (2 * n).choose n := by
  cases n with
  | zero => simp
  | succ n =>
    set m := n + 1
    have hm : 1 ≤ m := Nat.succ_pos n
    have hpoly := quasiStirlingPoly_eq_reducedStirlingPoly ℕ hm (k := fun _ ↦ 2) fun _ _ ↦ by omega
    have hev := congrArg (Polynomial.eval 1) hpoly
    rw [eval_one_quasiStirlingPoly, Multiset.eval_one_stirlingPoly, sum_Icc_const_two,
      reducedStirlingMultiset_def, show 2 * m - m + 1 = m + 1 by omega,
      card_stirlingPerms_replicate_add_Icc (m + 1) m hm] at hev
    simp only [Nat.cast_id] at hev
    have hprod : (m + 1).factorial * ∏ j ∈ Finset.range (m - 1), (m + 1 + 1 + j) =
        (2 * m).factorial := by
      have h := prod_range_add_eq_factorial_div (m + 1) (m - 1)
      rwa [show m + 1 + (m - 1) = 2 * m by omega] at h
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at hch
    have h1 : (quasiStirlingPerms (multisetOfMultiplicity m (fun _ ↦ 2))).card * (m + 1) *
        m.factorial = m.factorial * (2 * m).choose m * m.factorial := by
      calc (quasiStirlingPerms (multisetOfMultiplicity m (fun _ ↦ 2))).card * (m + 1) *
            m.factorial
          = (∏ j ∈ Finset.range (m - 1), (m + 1 + 1 + j)) * ((m + 1) * m.factorial) := by
              rw [hev]; ring
        _ = (m + 1).factorial * ∏ j ∈ Finset.range (m - 1), (m + 1 + 1 + j) := by
              rw [← Nat.factorial_succ, mul_comm]
        _ = (2 * m).factorial := hprod
        _ = (2 * m).choose m * m.factorial * m.factorial := hch.symm
        _ = m.factorial * (2 * m).choose m * m.factorial := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) h1

/-- Total count of quasi-Stirling permutations on `{1^2, 2^2, ..., n^2}` in Catalan form
(`multis.tex` L132-136, \cite{Archer}):
`|\overline{\mathcal{Q}}_{\{1^2,...,n^2\}}| = n! * C_n`. -/
theorem card_quasiStirlingPerms_pair_eq_factorial_mul_catalan (n : ℕ) :
    (quasiStirlingPerms (multisetOfMultiplicity n (fun _ ↦ 2))).card =
      n.factorial * catalan n := by
  have h1 := card_quasiStirlingPerms_pair_mul_eq n
  rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at h1
  have h2 : (quasiStirlingPerms (multisetOfMultiplicity n (fun _ ↦ 2))).card * (n + 1) =
      n.factorial * catalan n * (n + 1) := by
    calc _ = n.factorial * ((n + 1) * catalan n) := h1
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h2

/-! ### 6. Joint Non-Vacuity Witness and Errata Counterexamples -/

/-- Joint intended-domain witness on `M = {1, 2^2, 3}` (`multis.tex` L145): satisfies all standing
hypotheses of `mainth1`, `coro1`, `coro3`, and `coro2`, evaluates to `X + 7X^2 + 4X^3`, and is
both nonpositive real-rooted and unimodal. -/
theorem joint_witness_1223 :
    let k : ℕ → ℕ := fun i ↦ if i = 2 then 2 else 1
    1 ≤ 3 ∧ (∀ i ∈ Finset.Icc 1 3, 1 ≤ k i) ∧
      quasiStirlingPoly ℝ (multisetOfMultiplicity 3 k) =
        Polynomial.X + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 ∧
      (quasiStirlingPoly ℝ (multisetOfMultiplicity 3 k)).IsNonposRealRooted ∧
      IsUnimodalFin (fun i : Fin 4 ↦
        (quasiStirlingPoly ℕ (multisetOfMultiplicity 3 k)).coeff i) := by
  intro k
  have hk : ∀ i ∈ Finset.Icc 1 3, 1 ≤ k i := fun i _ ↦ by
    dsimp only [k]; split_ifs <;> omega
  have hM : multisetOfMultiplicity 3 k = ({1, 2, 2, 3} : Multiset ℕ) := by
    simp only [multisetOfMultiplicity_succ, multisetOfMultiplicity_zero]; decide
  have hpolyN : quasiStirlingPoly ℕ (multisetOfMultiplicity 3 k) =
      Polynomial.X + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 := by
    rw [hM, quasiStirlingPoly_example_1223]
  have hpolyR : quasiStirlingPoly ℝ (multisetOfMultiplicity 3 k) =
      Polynomial.X + 7 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3 := by
    rw [← map_quasiStirlingPoly (Nat.castRingHom ℝ), hpolyN]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
  refine ⟨by decide, hk, hpolyR, isNonposRealRooted_quasiStirlingPoly _,
    isUnimodalFin_quasiStirlingPoly_nat _ ?_⟩
  rw [hpolyN]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  · exact Polynomial.natDegree_mul_le.trans (by simp)

/-- Naive quasi-Stirling permutation set using the literal prose predicate
`IsNaiveQuasiStirlingWord` from `multis.tex` L79 and L128 (omitting `\pi_i \ne \pi_j`). -/
noncomputable def naiveQuasiStirlingPerms {α : Type*} [DecidableEq α] (M : Multiset α) :
    Finset (List α) := by
  classical exact M.permutations.filter IsNaiveQuasiStirlingWord

/-- Naive quasi-Stirling polynomial defined over `naiveQuasiStirlingPerms`. -/
noncomputable def naiveQuasiStirlingPoly (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) : R[X] := by
  classical exact ∑ π ∈ naiveQuasiStirlingPerms M, Polynomial.X ^ π.stirlingDes

private lemma naiveQuasiStirlingPoly_replicate_four (R : Type*) [Semiring R] :
    naiveQuasiStirlingPoly R (Multiset.replicate 4 1) = 0 := by
  classical
  have hemp : naiveQuasiStirlingPerms (Multiset.replicate 4 1) = ∅ := by
    rw [naiveQuasiStirlingPerms]
    ext π
    simp only [Finset.mem_filter, Multiset.permutations_replicate, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro rfl hnaive
    exact not_isNaiveQuasiStirlingWord_replicate_four hnaive
  rw [naiveQuasiStirlingPoly, hemp, Finset.sum_empty]

/-- Under the literal prose condition omitting `\pi_i \ne \pi_j`, `M = {1^4}` (`n = 1`, `k 1 = 4`)
has `naiveQuasiStirlingPerms M = ∅` and `naiveQuasiStirlingPoly ℚ M = 0`, contradicting both
Corollary `\ref{coro1}` and the `L174` claim (`Qbar_{\{1^4\}} = Q_{\{1^4\}} = X`). -/
theorem naiveQuasiStirlingPoly_replicate_four_ne_stirlingPoly :
    naiveQuasiStirlingPoly ℚ (multisetOfMultiplicity 1 (fun _ ↦ 4)) ≠
      (reducedStirlingMultiset 1 4).stirlingPoly ℚ := by
  have hM : multisetOfMultiplicity 1 (fun _ ↦ 4) = Multiset.replicate 4 1 := by
    simp [multisetOfMultiplicity_succ]
  have hst : (reducedStirlingMultiset 1 4).stirlingPoly ℚ = Polynomial.X := by
    have hred : reducedStirlingMultiset 1 4 = Multiset.replicate 4 1 := by
      rw [reducedStirlingMultiset_def, show Finset.Icc 2 1 = ∅ from Finset.Icc_eq_empty (by omega),
        Finset.empty_val, add_zero]
    rw [hred, Multiset.stirlingPoly_replicate]
  rw [hM, naiveQuasiStirlingPoly_replicate_four, hst]
  exact Polynomial.X_ne_zero.symm

/-- Under the literal prose condition omitting `\pi_i \ne \pi_j`, Theorem `\ref{mainth1}` fails on
`M = {1^4}` (`n = 1`, `k 1 = 4`): `(1 - X)^5 * ∑_{m=0}^∞ (m/4) choose(3 + m, m) X^m ≠ 0`. -/
theorem naiveQuasiStirlingPoly_replicate_four_gf_ne :
    (1 - PowerSeries.X : ℚ⟦X⟧) ^ (∑ _i ∈ Finset.Icc 1 1, (4 : ℕ) + 1) *
        PowerSeries.mk (fun m ↦
          (m : ℚ) ^ 1 / ((∑ _i ∈ Finset.Icc 1 1, (4 : ℕ) - 1 + 1 : ℕ) : ℚ) *
            ((∑ _i ∈ Finset.Icc 1 1, (4 : ℕ) - 1 + m).choose m : ℚ)) ≠
      (naiveQuasiStirlingPoly ℚ (multisetOfMultiplicity 1 (fun _ ↦ 4)) : ℚ⟦X⟧) := by
  have hM : multisetOfMultiplicity 1 (fun _ ↦ 4) = Multiset.replicate 4 1 := by
    simp [multisetOfMultiplicity_succ]
  rw [quasiStirlingPoly_eq_one_sub_pow_mul_gf ℚ (by decide : 1 ≤ 1)
    (k := fun _ ↦ 4) (fun _ _ ↦ by omega), hM, quasiStirlingPoly_replicate,
    naiveQuasiStirlingPoly_replicate_four]
  intro h
  have hc := congrArg (PowerSeries.coeff 1) h
  simp at hc

/-- Naive Stirling permutation set using the literal strict-`>` predicate `IsNaiveStirlingWord`
from `multis.tex` L99 (`\pi_j > \pi_i`). -/
noncomputable def naiveStirlingPerms {α : Type*} [DecidableEq α] [LT α] (M : Multiset α) :
    Finset (List α) := by
  classical exact M.permutations.filter IsNaiveStirlingWord

/-- Naive Stirling polynomial defined over `naiveStirlingPerms`. -/
noncomputable def naiveStirlingPoly (R : Type*) [Semiring R] {α : Type*} [LinearOrder α]
    (M : Multiset α) : R[X] := by
  classical exact ∑ π ∈ naiveStirlingPerms M, Polynomial.X ^ π.stirlingDes

private lemma naiveStirlingPerms_eq_empty_of_three_le_count {α : Type*} [DecidableEq α]
    [Preorder α] {M : Multiset α} {x : α} (hx : 3 ≤ M.count x) :
    naiveStirlingPerms M = ∅ := by
  classical
  rw [naiveStirlingPerms]
  ext π
  simp only [Finset.mem_filter, Multiset.mem_permutations, Finset.notMem_empty, iff_false, not_and]
  intro hπ hnaive
  have hcnt : 3 ≤ π.count x := by rw [← Multiset.coe_count, hπ]; exact hx
  exact not_isNaiveStirlingWord_of_three_le_count hcnt hnaive

/-- Under the literal strict-`>` condition of `multis.tex` L99, `M = {1^3}` (`n = 1`, `k 1 = 3`)
has `[1, 1, 1] ∈ quasiStirlingPerms M` while `naiveStirlingPerms M = ∅`, refuting `multis.tex`
L174 ("the quasi-Stirling permutations of `M` are equivalent to Stirling permutations of `M`").
-/
theorem quasiStirlingPerms_replicate_three_ne_naive :
    quasiStirlingPerms (multisetOfMultiplicity 1 (fun _ ↦ 3)) ≠
      naiveStirlingPerms (multisetOfMultiplicity 1 (fun _ ↦ 3)) := by
  have hM : multisetOfMultiplicity 1 (fun _ ↦ 3) = Multiset.replicate 3 1 := by
    simp [multisetOfMultiplicity_succ]
  have hcnt : 3 ≤ (Multiset.replicate 3 1).count 1 := by simp
  rw [hM, quasiStirlingPerms_replicate, naiveStirlingPerms_eq_empty_of_three_le_count hcnt]
  exact Finset.singleton_ne_empty _

/-- Under the literal strict-`>` condition of `multis.tex` L99, Corollary `\ref{coro1}` fails
even on `M = {1^2, 2^2}` (`n = 2`, `k i = 2`, `K = 4`): `reducedStirlingMultiset 2 4 = {1^3, 2}`
has `naiveStirlingPerms = ∅` and `naiveStirlingPoly ℚ = 0`, whereas `quasiStirlingPoly ℚ M`
evaluates to `4` at `1`. -/
theorem quasiStirlingPoly_pair_two_ne_naiveStirlingPoly_reduced :
    quasiStirlingPoly ℚ (multisetOfMultiplicity 2 (fun _ ↦ 2)) ≠
      naiveStirlingPoly ℚ (reducedStirlingMultiset 2 4) := by
  have hcnt : 3 ≤ (reducedStirlingMultiset 2 4).count 1 := by
    rw [count_reducedStirlingMultiset]; decide
  have hemp : naiveStirlingPerms (reducedStirlingMultiset 2 4) = ∅ :=
    naiveStirlingPerms_eq_empty_of_three_le_count hcnt
  have hzero : naiveStirlingPoly ℚ (reducedStirlingMultiset 2 4) = 0 := by
    rw [naiveStirlingPoly, hemp, Finset.sum_empty]
  rw [hzero]
  intro h
  have hev := congrArg (Polynomial.eval 1) h
  rw [eval_one_quasiStirlingPoly, card_quasiStirlingPerms_pair_eq_factorial_mul_catalan 2,
    Polynomial.eval_zero] at hev
  norm_num [Nat.factorial, catalan] at hev

end
end Papers.arxiv_2106_04347
