module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Papers.arxiv_2112_13799.DualNormEquality

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sidon Multiplicity Equivalence and Cesàro Convergence of $L^{2j}$ Power Norms

Provides the $B_j$ multiplicity equivalence and $L^2$-norm Cesàro convergence lemmas for
$j$-th powers of $L^{2j}$ functions used in the Section 5 higher-order Sidon characterization of
John J. F. Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`,
2021-12-24):

* `isAddSidonOfOrder_iff_unique_coeff_mult`: equivalence between `Set.IsAddSidonOfOrder S j 1`
  ($B_j$ / Sidon set of order $j$) and uniqueness of nonnegative multiplicity functions $\alpha$
  on $S$ with $\sum \alpha(k) = j$ and $\sum \alpha(k) k = n$.
* `fourierCoeff_trigExpSum_pow`, `fourierCoeff_circleCesaroMean_Ioo`,
  `circleCesaroMean_eq_trigExpSum_of_subset`: Fourier coefficients of $k$-th powers of
  trigonometric polynomials and truncated Cesàro expansions.
* `tendsto_norm_sq_circleCesaroMean_pow`, `norm_sq_toLp_pow_eq_hs`: $L^2$ convergence of
  `circleCesaroMean N u ^ j` to `u ^ j` for $u \in L^{2j}$ ($1 \le j$).

## Source correspondence

* Section 5 (`\eqref{eq:Order j}`, `\eqref{PowerProduct}`, L3755–3850)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section HigherSidonCesaro

private lemma toFinsupp_sum_smul_eq_multiset_sum (s : Multiset ℤ) :
    (Multiset.toFinsupp s).sum (fun k c ↦ (c : ℤ) * k) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
      Finsupp.sum_add_index']
    · rw [Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, ih, Multiset.sum_add,
        Multiset.sum_singleton]
    · intro _; simp
    · intro k b₁ b₂; push_cast; ring

/-- Equivalence between `Set.IsAddSidonOfOrder S j 1` ($B_j$ sets via `Sym ℤ j`) and
uniqueness of nonnegative multiplicity maps `α : ℤ →₀ ℕ` with support in `S`, total mass `j`,
and weighted sum `n`. -/
theorem isAddSidonOfOrder_iff_unique_coeff_mult (S : Set ℤ) (j : ℕ) :
    Set.IsAddSidonOfOrder S j 1 ↔
      ∀ n : ℤ, ∀ α₁ α₂ : ℤ →₀ ℕ,
        (↑α₁.support : Set ℤ) ⊆ S → α₁.sum (fun _ c ↦ c) = j →
        α₁.sum (fun k c ↦ (c : ℤ) * k) = n →
        (↑α₂.support : Set ℤ) ⊆ S → α₂.sum (fun _ c ↦ c) = j →
        α₂.sum (fun k c ↦ (c : ℤ) * k) = n →
        α₁ = α₂ := by
  classical
  constructor
  · intro hS n α₁ α₂ hS₁ hj₁ hn₁ hS₂ hj₂ hn₂
    have hcard₁ : (Finsupp.toMultiset α₁).card = j :=
      (Finsupp.card_toMultiset α₁).trans hj₁
    have hcard₂ : (Finsupp.toMultiset α₂).card = j :=
      (Finsupp.card_toMultiset α₂).trans hj₂
    let m₁ : Sym ℤ j := ⟨Finsupp.toMultiset α₁, hcard₁⟩
    let m₂ : Sym ℤ j := ⟨Finsupp.toMultiset α₂, hcard₂⟩
    have hm₁ : (∀ a ∈ m₁, a ∈ S) ∧ (m₁ : Multiset ℤ).sum = n := by
      refine ⟨fun a ha ↦ hS₁ (Finset.mem_coe.mpr ((Finsupp.mem_toMultiset α₁ a).mp
        (Sym.mem_coe.mp ha))), ?_⟩
      calc (m₁ : Multiset ℤ).sum
          = (Multiset.toFinsupp (m₁ : Multiset ℤ)).sum (fun k c ↦ (c : ℤ) * k) :=
              (toFinsupp_sum_smul_eq_multiset_sum _).symm
        _ = α₁.sum (fun k c ↦ (c : ℤ) * k) := by
              rw [show (m₁ : Multiset ℤ) = Finsupp.toMultiset α₁ from rfl,
                Finsupp.toMultiset_toFinsupp]
        _ = n := hn₁
    have hm₂ : (∀ a ∈ m₂, a ∈ S) ∧ (m₂ : Multiset ℤ).sum = n := by
      refine ⟨fun a ha ↦ hS₂ (Finset.mem_coe.mpr ((Finsupp.mem_toMultiset α₂ a).mp
        (Sym.mem_coe.mp ha))), ?_⟩
      calc (m₂ : Multiset ℤ).sum
          = (Multiset.toFinsupp (m₂ : Multiset ℤ)).sum (fun k c ↦ (c : ℤ) * k) :=
              (toFinsupp_sum_smul_eq_multiset_sum _).symm
        _ = α₂.sum (fun k c ↦ (c : ℤ) * k) := by
              rw [show (m₂ : Multiset ℤ) = Finsupp.toMultiset α₂ from rfl,
                Finsupp.toMultiset_toFinsupp]
        _ = n := hn₂
    have hcard_le := hS n {m₁, m₂} fun m hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hm₁
      · rw [Finset.mem_singleton.mp hm']; exact hm₂
    have hm_eq : m₁ = m₂ := by
      by_contra hne
      rw [Finset.card_pair hne] at hcard_le
      omega
    have hmult : (m₁ : Multiset ℤ) = (m₂ : Multiset ℤ) := congrArg Sym.toMultiset hm_eq
    calc α₁ = Multiset.toFinsupp (Finsupp.toMultiset α₁) := (Finsupp.toMultiset_toFinsupp α₁).symm
      _ = Multiset.toFinsupp (m₁ : Multiset ℤ) := rfl
      _ = Multiset.toFinsupp (m₂ : Multiset ℤ) := by rw [hmult]
      _ = α₂ := Finsupp.toMultiset_toFinsupp α₂
  · intro huniq p F hF
    refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
    let α₁ := Multiset.toFinsupp (m₁ : Multiset ℤ)
    let α₂ := Multiset.toFinsupp (m₂ : Multiset ℤ)
    have hS₁ : (↑α₁.support : Set ℤ) ⊆ S := fun a ha ↦ by
      rw [Finset.mem_coe, Multiset.toFinsupp_support, Multiset.mem_toFinset, Sym.mem_coe] at ha
      exact (hF m₁ hm₁).1 a ha
    have hS₂ : (↑α₂.support : Set ℤ) ⊆ S := fun a ha ↦ by
      rw [Finset.mem_coe, Multiset.toFinsupp_support, Multiset.mem_toFinset, Sym.mem_coe] at ha
      exact (hF m₂ hm₂).1 a ha
    have hj₁ : α₁.sum (fun _ c ↦ c) = j :=
      (Multiset.toFinsupp_sum_eq (m₁ : Multiset ℤ)).trans m₁.2
    have hj₂ : α₂.sum (fun _ c ↦ c) = j :=
      (Multiset.toFinsupp_sum_eq (m₂ : Multiset ℤ)).trans m₂.2
    have hn₁ : α₁.sum (fun k c ↦ (c : ℤ) * k) = p :=
      (toFinsupp_sum_smul_eq_multiset_sum _).trans (hF m₁ hm₁).2
    have hn₂ : α₂.sum (fun k c ↦ (c : ℤ) * k) = p :=
      (toFinsupp_sum_smul_eq_multiset_sum _).trans (hF m₂ hm₂).2
    have hα : α₁ = α₂ := huniq p α₁ α₂ hS₁ hj₁ hn₁ hS₂ hj₂ hn₂
    exact Sym.coe_injective (Multiset.toFinsupp.injective hα)

private lemma prod_fourier_eq_hs {T : ℝ} {m : ℕ} (a : Fin m → ℤ) (x : AddCircle T) :
    (∏ i, (fourier (a i) x : ℂ)) = fourier (∑ i, a i) x := by
  induction m with
  | zero => simp
  | succ r ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, fourier_add, ih]

/-- Fourier coefficient at `n` of the `k`-th power of a finite trigonometric exponential sum
`AddCircle.trigExpSum S d`. -/
theorem fourierCoeff_trigExpSum_pow {T : ℝ} [Fact (0 < T)] (S : Finset ℤ) (d : ℤ → ℂ)
    (k : ℕ) (n : ℤ) :
    fourierCoeff ((AddCircle.trigExpSum (T := T) S d) ^ k) n =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin k ↦ S).filter (fun a ↦ ∑ i, a i = n),
        ∏ i, d (a i) := by
  classical
  have hprod : (AddCircle.trigExpSum (T := T) S d) ^ k =
      ∑ a ∈ Fintype.piFinset fun _ : Fin k ↦ S,
        fun x : AddCircle T ↦ (∏ i, d (a i)) * fourier (∑ i, a i) x := by
    ext x
    rw [Pi.pow_apply, Finset.sum_apply, AddCircle.trigExpSum_apply,
      Finset.sum_pow' S (fun m ↦ d m * fourier m x) k]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, prod_fourier_eq_hs]
  rw [hprod, fourierCoeff.sum]
  · rw [Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fourierCoeff.const_mul (fun x : AddCircle T ↦ fourier (∑ i, a i) x),
      fourierCoeff_fourier, Pi.single_apply]
    split_ifs with h₁ h₂ h₂
    · rw [mul_one]
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rw [mul_zero]
  · intro a _
    exact (continuous_const.mul ((fourier _).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

private lemma circleCesaroMean_eq_trigExpSum_weighted {T : ℝ} [Fact (0 < T)] (N : ℕ)
    (u : AddCircle T → ℂ) :
    AddCircle.circleCesaroMean N u =
      AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
        (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff u m) := by
  ext x
  rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul]; ring

/-- Fourier coefficient formula for `AddCircle.circleCesaroMean N u` supported on
`Finset.Ioo (-N) N`. -/
theorem fourierCoeff_circleCesaroMean_Ioo {T : ℝ} [Fact (0 < T)] (N : ℕ)
    (u : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (AddCircle.circleCesaroMean N u) n =
      if n ∈ Finset.Ioo (-(N : ℤ)) N then
        ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff u n
      else 0 := by
  rw [circleCesaroMean_eq_trigExpSum_weighted, AddCircle.fourierCoeff_trigExpSum]

/-- Express `AddCircle.circleCesaroMean N u` as `trigExpSum S` for any `S : Finset ℤ` containing
all active frequencies of `u` inside `Finset.Ioo (-N) N`. -/
theorem circleCesaroMean_eq_trigExpSum_of_subset {T : ℝ} [Fact (0 < T)] (N : ℕ)
    {u : AddCircle T → ℂ} {S : Finset ℤ}
    (hS : ∀ m ∈ Finset.Ioo (-(N : ℤ)) N, m ∉ S → fourierCoeff u m = 0) :
    AddCircle.circleCesaroMean N u =
      AddCircle.trigExpSum S (fourierCoeff (AddCircle.circleCesaroMean N u)) := by
  ext x
  rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
  let A := Finset.Ioo (-(N : ℤ)) N
  have h1 : (∑ m ∈ A, (fourierCoeff (AddCircle.circleCesaroMean (T := T) N u) m) *
      fourier m x) =
      ∑ m ∈ A, (((1 - |(m : ℝ)| / N : ℝ) : ℂ) • (fourier m x • fourierCoeff u m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [fourierCoeff_circleCesaroMean_Ioo, ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [← h1]
  refine Finset.sum_bij_ne_zero (fun m _ _ ↦ m) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ ?_
  · intro m hm hne
    refine Finset.mem_coe.mpr ?_
    by_contra hmS
    have hm0 : fourierCoeff u m = 0 := hS m hm hmS
    have hcoeff0 : fourierCoeff (AddCircle.circleCesaroMean (T := T) N u) m = 0 := by
      rw [fourierCoeff_circleCesaroMean_Ioo, ite_eq_left_iff.mpr fun h ↦ absurd hm h, hm0,
        mul_zero]
    exact hne (by simp [hcoeff0])
  · intro m hm hne
    have hmA : m ∈ A := by
      by_contra hnot
      have hcoeff0 : fourierCoeff (AddCircle.circleCesaroMean (T := T) N u) m = 0 := by
        rw [fourierCoeff_circleCesaroMean_Ioo, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      exact hne (by simp [hcoeff0])
    exact ⟨m, hmA, hne, rfl⟩
  · intro _ _ _; rfl

private lemma norm_pow_sub_pow_le_hs (z₁ z₂ : ℂ) (m : ℕ) :
    ‖z₁ ^ m - z₂ ^ m‖ ≤ (m : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k'
    · simp
    · have hdecomp : z₁ ^ (k' + 2) - z₂ ^ (k' + 2) =
          (z₁ - z₂) * z₁ ^ (k' + 1) + z₂ * (z₁ ^ (k' + 1) - z₂ ^ (k' + 1)) := by ring
      have hM : 0 ≤ ‖z₁‖ + ‖z₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hz₂_le : ‖z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := le_add_of_nonneg_left (norm_nonneg _)
      have hpow₁ : ‖z₁ ^ (k' + 1)‖ ≤ (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) (k' + 1)
      have htri : ‖z₁ ^ (k' + 2) - z₂ ^ (k' + 2)‖ ≤
          ‖z₁ - z₂‖ * ‖z₁ ^ (k' + 1)‖ + ‖z₂‖ * ‖z₁ ^ (k' + 1) - z₂ ^ (k' + 1)‖ := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      have hterm1 : ‖z₁ - z₂‖ * ‖z₁ ^ (k' + 1)‖ ≤ ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) :=
        mul_le_mul_of_nonneg_left hpow₁ (norm_nonneg _)
      have hterm2 : ‖z₂‖ * ‖z₁ ^ (k' + 1) - z₂ ^ (k' + 1)‖ ≤
          ((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
        have hih := mul_le_mul hz₂_le ih (norm_nonneg _) hM
        calc ‖z₂‖ * ‖z₁ ^ (k' + 1) - z₂ ^ (k' + 1)‖
            ≤ (‖z₁‖ + ‖z₂‖) * (((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ *
                (‖z₁‖ + ‖z₂‖) ^ k') := by
              simpa [Nat.succ_sub_one] using hih
          _ = ((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
              rw [pow_succ]; ring
      calc ‖z₁ ^ (k' + 2) - z₂ ^ (k' + 2)‖
          ≤ ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) +
              ((k' + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) :=
            htri.trans (add_le_add hterm1 hterm2)
        _ = ((k' + 1 + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖) ^ (k' + 1) := by
            push_cast; ring

/-- For `u ∈ L^{2j}` (`1 ≤ j`), the squared $L^2$ norm of `circleCesaroMean N u ^ j` converges
to `‖u ^ j‖_2 ^ 2` as `N → ∞`. -/
theorem tendsto_norm_sq_circleCesaroMean_pow {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 ≤ j)
    {u : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (huj : MemLp (u ^ j) 2 AddCircle.haarAddCircle) :
    Tendsto (fun N : ℕ ↦
        ‖(memLp_pow_two_of_memLp_two_mul hj le_rfl
          ((isTrigPoly_circleCesaroMean (T := T) N u).memLp
            (ENNReal.ofReal (2 * (j : ℝ))))).toLp
          (AddCircle.circleCesaroMean (T := T) N u ^ j)‖ ^ 2)
      atTop (𝓝 (‖huj.toLp (u ^ j)‖ ^ 2)) := by
  have h2j_pos : (0 : ℝ) < 2 * (j : ℝ) := by positivity
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := one_le_two.trans h2_le
  let uN := fun N : ℕ ↦ AddCircle.circleCesaroMean (T := T) N u
  have huN_mem : ∀ N : ℕ, MemLp (uN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
    fun N ↦ (isTrigPoly_circleCesaroMean N u).memLp _
  have huNj_mem : ∀ N : ℕ, MemLp (uN N ^ j) 2 AddCircle.haarAddCircle :=
    fun N ↦ memLp_pow_two_of_memLp_two_mul hj le_rfl (huN_mem N)
  have htend_2j : Tendsto (fun N ↦ (eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub h2j1 ENNReal.ofReal_ne_top hu)
  have htend_2 : Tendsto (fun N : ℕ ↦ (eLpNorm (uN N ^ j - u ^ j) 2
        AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hj with rfl | hj1
    · simpa [show (2 * ((1 : ℕ) : ℝ)) = 2 by norm_num, ENNReal.ofReal_ofNat] using htend_2j
    · have hj_real : (1 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      let r₁ : ℝ := (j : ℝ)
      let r₂ : ℝ := (j : ℝ) / ((j : ℝ) - 1)
      have hr₁_pos : 0 < r₁ := by positivity
      have hden_pos : 0 < (j : ℝ) - 1 := sub_pos.mpr hj_real
      have hr₂_pos : 0 < r₂ := div_pos hr₁_pos hden_pos
      have hr12 : Real.HolderConjugate r₁ r₂ := by
        refine ⟨?_, hr₁_pos, hr₂_pos⟩
        dsimp only [r₁, r₂]
        rw [inv_one, inv_div]
        field_simp [hr₁_pos.ne']
        ring
      have : ENNReal.HolderConjugate (ENNReal.ofReal r₁) (ENNReal.ofReal r₂) :=
        ennreal_holderConjugate_ofReal hr12
      have hbound : ∀ N : ℕ,
          (eLpNorm (uN N ^ j - u ^ j) 2 AddCircle.haarAddCircle).toReal ^ 2 ≤
            (j : ℝ) ^ 2 *
              (eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ)))
                AddCircle.haarAddCircle).toReal ^ 2 *
              (2 * (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ)))
                AddCircle.haarAddCircle).toReal) ^ (2 * (j - 1)) := fun N ↦ by
        have hdiff_Lp : MemLp (uN N ^ j - u ^ j) 2 AddCircle.haarAddCircle :=
          (huNj_mem N).sub huj
        have hsq_eq : (eLpNorm (uN N ^ j - u ^ j) 2 AddCircle.haarAddCircle).toReal ^ 2 =
            ∫ x, ‖uN N x ^ j - u x ^ j‖ ^ 2 ∂AddCircle.haarAddCircle := by
          have h1 := hdiff_Lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
          rw [ENNReal.toReal_ofNat] at h1
          have hi_nn : 0 ≤ ∫ x, ‖(uN N ^ j - u ^ j) x‖ ^ (2 : ℝ) ∂AddCircle.haarAddCircle :=
            integral_nonneg fun _ ↦ by positivity
          rw [h1, ENNReal.toReal_ofReal (Real.rpow_nonneg hi_nn _), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hi_nn, show (2 : ℝ)⁻¹ * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
          congr 1 with x
          simp
        let f₁ : AddCircle T → ℝ := fun x ↦ ‖uN N x - u x‖ ^ 2
        let f₂ : AddCircle T → ℝ := fun x ↦ (‖uN N x‖ + ‖u x‖) ^ (2 * (j - 1))
        have hf₁_mem : MemLp f₁ (ENNReal.ofReal r₁) AddCircle.haarAddCircle := by
          have hsub := (huN_mem N).sub hu
          have hm : AEStronglyMeasurable f₁ AddCircle.haarAddCircle :=
            (continuous_pow 2 |>.comp continuous_norm).comp_aestronglyMeasurable
              hsub.aestronglyMeasurable
          rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
            (ENNReal.ofReal_pos.mpr hr₁_pos).ne' ENNReal.ofReal_ne_top hm,
            ENNReal.toReal_ofReal hr₁_pos.le]
          have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
            (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
            hsub.aestronglyMeasurable).mp hsub.eLpNorm_lt_top
          rw [ENNReal.toReal_ofReal h2j_pos.le] at hlt
          refine lt_of_le_of_lt (le_of_eq ?_) hlt
          congr 1 with x
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hr₁_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2j_pos.le]
          congr 1
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
          simp [r₁]
        have hf₂_mem : MemLp f₂ (ENNReal.ofReal r₂) AddCircle.haarAddCircle := by
          have hsum_mem : MemLp (fun x ↦ ‖uN N x‖ + ‖u x‖) (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle :=
            (huN_mem N).norm.add hu.norm
          have hm : AEStronglyMeasurable f₂ AddCircle.haarAddCircle :=
            (continuous_pow (2 * (j - 1))).comp_aestronglyMeasurable hsum_mem.aestronglyMeasurable
          rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
            (ENNReal.ofReal_pos.mpr hr₂_pos).ne' ENNReal.ofReal_ne_top hm,
            ENNReal.toReal_ofReal hr₂_pos.le]
          have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
            (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top
            hsum_mem.aestronglyMeasurable).mp hsum_mem.eLpNorm_lt_top
          rw [ENNReal.toReal_ofReal h2j_pos.le] at hlt
          refine lt_of_le_of_lt (le_of_eq ?_) hlt
          congr 1 with x
          have hnn : 0 ≤ ‖uN N x‖ + ‖u x‖ := by positivity
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg hnn _),
            Real.norm_of_nonneg hnn,
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hnn _) hr₂_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hnn h2j_pos.le]
          congr 1
          rw [← Real.rpow_natCast _ (2 * (j - 1)), ← Real.rpow_mul hnn]
          congr 1
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj, Nat.cast_one]
          dsimp only [r₂]
          field_simp [hden_pos.ne']
        have hf₁_norm : (eLpNorm f₁ (ENNReal.ofReal r₁) AddCircle.haarAddCircle).toReal =
            (eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal ^ 2 := by
          rw [hf₁_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr₁_pos).ne'
              ENNReal.ofReal_ne_top,
            ((huN_mem N).sub hu).eLpNorm_eq_integral_rpow_norm
              (ENNReal.ofReal_pos.mpr h2j_pos).ne' ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hr₁_pos.le, ENNReal.toReal_ofReal h2j_pos.le]
          have hi1 : 0 ≤ ∫ x, ‖f₁ x‖ ^ r₁ ∂AddCircle.haarAddCircle :=
            integral_nonneg fun _ ↦ by positivity
          have hi2 : 0 ≤ ∫ x, ‖(uN N - u) x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
            integral_nonneg fun _ ↦ by positivity
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi1 _),
            ENNReal.toReal_ofReal (Real.rpow_nonneg hi2 _)]
          have hint_eq : (∫ x, ‖f₁ x‖ ^ r₁ ∂AddCircle.haarAddCircle) =
              ∫ x, ‖(uN N - u) x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle := by
            congr 1 with x
            dsimp only [f₁]
            rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _)]
            simp [r₁, mul_comm]
          rw [hint_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hi2,
            show (2 * (j : ℝ))⁻¹ * (2 : ℕ) = r₁⁻¹ by dsimp only [r₁]; push_cast; ring]
        have hf₂_norm : (eLpNorm f₂ (ENNReal.ofReal r₂) AddCircle.haarAddCircle).toReal ≤
            (2 * (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal) ^ (2 * (j - 1)) := by
          have hf₂_eq : (eLpNorm f₂ (ENNReal.ofReal r₂) AddCircle.haarAddCircle).toReal =
              (eLpNorm (fun x ↦ ‖uN N x‖ + ‖u x‖) (ENNReal.ofReal (2 * (j : ℝ)))
                AddCircle.haarAddCircle).toReal ^ (2 * (j - 1)) := by
            have hsum_mem : MemLp (fun x ↦ ‖uN N x‖ + ‖u x‖) (ENNReal.ofReal (2 * (j : ℝ)))
                AddCircle.haarAddCircle :=
              (huN_mem N).norm.add hu.norm
            rw [hf₂_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr₂_pos).ne'
                ENNReal.ofReal_ne_top,
              hsum_mem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr h2j_pos).ne'
                ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hr₂_pos.le, ENNReal.toReal_ofReal h2j_pos.le]
            have hi1 : 0 ≤ ∫ x, ‖f₂ x‖ ^ r₂ ∂AddCircle.haarAddCircle :=
              integral_nonneg fun _ ↦ by positivity
            have hi2 : 0 ≤ ∫ x, ‖‖uN N x‖ + ‖u x‖‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle :=
              integral_nonneg fun _ ↦ by positivity
            rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi1 _),
              ENNReal.toReal_ofReal (Real.rpow_nonneg hi2 _)]
            have hint_eq : (∫ x, ‖f₂ x‖ ^ r₂ ∂AddCircle.haarAddCircle) =
                ∫ x, ‖‖uN N x‖ + ‖u x‖‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle := by
              congr 1 with x
              have hnn : 0 ≤ ‖uN N x‖ + ‖u x‖ := by positivity
              dsimp only [f₂]
              rw [Real.norm_of_nonneg (pow_nonneg hnn _), Real.norm_of_nonneg hnn,
                ← Real.rpow_natCast _ (2 * (j - 1)), ← Real.rpow_mul hnn]
              congr 1
              rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj, Nat.cast_one]
              dsimp only [r₂]
              field_simp [hden_pos.ne']
            rw [hint_eq, ← Real.rpow_natCast _ (2 * (j - 1)), ← Real.rpow_mul hi2]
            congr 1
            rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hj, Nat.cast_one]
            dsimp only [r₂]
            field_simp [hr₁_pos.ne']
          rw [hf₂_eq]
          refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ _
          have htri := eLpNorm_add_le (f := fun x ↦ ‖uN N x‖) (g := fun x ↦ ‖u x‖)
            (p := ENNReal.ofReal (2 * (j : ℝ))) (μ := AddCircle.haarAddCircle) (by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (by linarith [hj_real]))
          have htri_r : (eLpNorm (fun x ↦ ‖uN N x‖ + ‖u x‖) (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal ≤
              (eLpNorm (uN N) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal +
                (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal := by
            have h1 := ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨(huN_mem N).norm.eLpNorm_ne_top, hu.norm.eLpNorm_ne_top⟩)
              htri
            rw [ENNReal.toReal_add (huN_mem N).norm.eLpNorm_ne_top hu.norm.eLpNorm_ne_top,
              eLpNorm_norm, eLpNorm_norm] at h1
            · exact h1
            · exact hu.aestronglyMeasurable
            · exact (huN_mem N).aestronglyMeasurable
          have hces : (eLpNorm (uN N) (ENNReal.ofReal (2 * (j : ℝ)))
              AddCircle.haarAddCircle).toReal ≤
              (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal :=
            ENNReal.toReal_mono hu.eLpNorm_ne_top
              (AddCircle.eLpNorm_circleCesaroMean_le h2j1 N hu)
          linarith
        have hint_pw : ∫ x, ‖uN N x ^ j - u x ^ j‖ ^ 2 ∂AddCircle.haarAddCircle ≤
            (j : ℝ) ^ 2 * ∫ x, f₁ x * f₂ x ∂AddCircle.haarAddCircle := by
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            ((hf₁_mem.integrable_mul hf₂_mem).const_mul _) (ae_of_all _ fun x ↦ ?_)
          have hpw := norm_pow_sub_pow_le_hs (uN N x) (u x) j
          have hsq : ‖uN N x ^ j - u x ^ j‖ ^ 2 ≤
              ((j : ℝ) * ‖uN N x - u x‖ * (‖uN N x‖ + ‖u x‖) ^ (j - 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpw 2
          calc ‖uN N x ^ j - u x ^ j‖ ^ 2
              ≤ ((j : ℝ) * ‖uN N x - u x‖ * (‖uN N x‖ + ‖u x‖) ^ (j - 1)) ^ 2 := hsq
            _ = (j : ℝ) ^ 2 * (f₁ x * f₂ x) := by
                dsimp only [f₁, f₂]
                rw [mul_pow, mul_pow, ← pow_mul, mul_comm (j - 1) 2, mul_assoc]
        have hholder := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
          (p := ENNReal.ofReal r₁) (q := ENNReal.ofReal r₂) (u := f₁) (v := f₂)
        have htoReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hf₁_mem.eLpNorm_ne_top hf₂_mem.eLpNorm_ne_top) hholder
        rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, ENNReal.toReal_mul,
          Real.norm_of_nonneg (integral_nonneg fun x ↦
            mul_nonneg (sq_nonneg _) (pow_nonneg (by positivity) _)),
          hf₁_norm] at htoReal
        calc (eLpNorm (uN N ^ j - u ^ j) 2 AddCircle.haarAddCircle).toReal ^ 2
            = ∫ x, ‖uN N x ^ j - u x ^ j‖ ^ 2 ∂AddCircle.haarAddCircle := hsq_eq
          _ ≤ (j : ℝ) ^ 2 * ∫ x, f₁ x * f₂ x ∂AddCircle.haarAddCircle := hint_pw
          _ ≤ (j : ℝ) ^ 2 *
                ((eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ)))
                  AddCircle.haarAddCircle).toReal ^ 2 *
                  (eLpNorm f₂ (ENNReal.ofReal r₂) AddCircle.haarAddCircle).toReal) :=
              mul_le_mul_of_nonneg_left htoReal (by positivity)
          _ ≤ (j : ℝ) ^ 2 *
                ((eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ)))
                  AddCircle.haarAddCircle).toReal ^ 2 *
                  (2 * (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ)))
                    AddCircle.haarAddCircle).toReal) ^ (2 * (j - 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hf₂_norm (by positivity)) (by positivity)
          _ = (j : ℝ) ^ 2 *
                (eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ)))
                  AddCircle.haarAddCircle).toReal ^ 2 *
                (2 * (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ)))
                  AddCircle.haarAddCircle).toReal) ^ (2 * (j - 1)) := by ring
      have h0_sq : Tendsto (fun N : ℕ ↦ (j : ℝ) ^ 2 *
            (eLpNorm (uN N - u) (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ 2 *
            (2 * (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
              (2 * (j - 1))) atTop (𝓝 0) := by
        simpa using (((htend_2j.pow 2).const_mul ((j : ℝ) ^ 2)).mul_const
          ((2 * (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal) ^
            (2 * (j - 1))))
      have htend_sq : Tendsto (fun N : ℕ ↦
          (eLpNorm (uN N ^ j - u ^ j) 2 AddCircle.haarAddCircle).toReal ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_sq
          (fun _ ↦ sq_nonneg _) hbound
      simpa using (htend_sq.sqrt).congr fun N ↦ Real.sqrt_sq ENNReal.toReal_nonneg
  have hnorm_tend : Tendsto (fun N : ℕ ↦ ‖(huNj_mem N).toLp (uN N ^ j)‖) atTop
      (𝓝 ‖huj.toLp (u ^ j)‖) := by
    have hdiff : ∀ N : ℕ, |‖(huNj_mem N).toLp (uN N ^ j)‖ - ‖huj.toLp (u ^ j)‖| ≤
        (eLpNorm (uN N ^ j - u ^ j) 2 AddCircle.haarAddCircle).toReal := fun N ↦ by
      have hrev := abs_norm_sub_norm_le ((huNj_mem N).toLp (uN N ^ j)) (huj.toLp (u ^ j))
      refine hrev.trans_eq ?_
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((huNj_mem N).toLp (uN N ^ j)) (huj.toLp (u ^ j)),
        (huNj_mem N).coeFn_toLp, huj.coeFn_toLp] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
      rfl
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_2
      (fun _ ↦ norm_nonneg _) hdiff
  exact hnorm_tend.pow 2

/-- Relate `‖huj.toLp (u ^ j)‖ ^ 2` to `(eLpNorm u (ENNReal.ofReal (2 * j))).toReal ^ (2 * j)`. -/
theorem norm_sq_toLp_pow_eq_hs {T : ℝ} [Fact (0 < T)] {j : ℕ} (hj : 1 ≤ j)
    {u : AddCircle T → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (huj : MemLp (u ^ j) 2 AddCircle.haarAddCircle) :
    ‖huj.toLp (u ^ j)‖ ^ 2 =
      (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle).toReal ^ (2 * j) := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (huj.toLp (u ^ j))]
  have hint : (∫ t, ‖(huj.toLp (u ^ j)) t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ x, ‖u x‖ ^ (2 * (j : ℝ)) ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae ?_
    filter_upwards [huj.coeFn_toLp] with x hx
    rw [hx, Pi.pow_apply, norm_pow, ← pow_mul, mul_comm j 2, ← Real.rpow_natCast,
      Nat.cast_mul, Nat.cast_ofNat]
  exact hint.trans (integral_norm_rpow_two_mul_eq hj hu)

end HigherSidonCesaro

end Papers.arxiv_2112_13799
