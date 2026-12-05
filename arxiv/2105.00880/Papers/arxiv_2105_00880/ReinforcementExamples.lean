module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Papers.arxiv_2105_00880.GraphPrelims

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reinforcement Weight Examples and Condition (4.5) Criteria (Proposition 4.4 & Theorem 4.3)

This module formalizes Appendix A (`\label{sec:proofexamples}`, Proposition 4.4) together with
the degree-three consequence of condition (4.5) in
Theorem 4.3 and its sharpness in maximum degree `2` from Dirk
Erhard and Guilherme Reis, *Stochastic processes with competing reinforcements*,
`arXiv:2105.00880` (*Ann. Appl. Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.phiPosSum`, `phiNegSum`: positive and nonpositive total crossing
  flows $\mathcal{F}_+(\phi)$ and $-\mathcal{F}_-(\phi)$ along `IsPhiSeq N d φ`.
- `Papers.arxiv_2105_00880.satisfiesA2_implies_summable_inv`,
  `satisfiesA2_implies_seriesSum_inv_lt_top`: if `3 ≤ Δ` and `SatisfiesA2 Δ N W₁ W₂`, then
  $\Sigma(W_1^{-1}) < \infty$ (Theorem 4.3).
- `Papers.arxiv_2105_00880.exists_satisfiesA2_dim_two_not_summable_inv`: sharpness at `Δ = 2`
  with $W_1 \equiv 1$ and $W_2(k) = (1/2)^k$.
- `Papers.arxiv_2105_00880.three_le_maxDegree_of_not_subsingleton_undirectedCircuit`: any
  finite connected simple graph with at least two undirected circuits satisfies `3 ≤ G.maxDegree`.
- `Papers.arxiv_2105_00880.satisfiesA2_of_summable_inv_of_antitone`: Proposition 4.4(a).
- `Papers.arxiv_2105_00880.memPLe_rpow_add_one`, `memPGe_rpow_add_one`,
  `shiftBounded_rpow_add_one`, `satisfiesA2_rpow_add_one`, `memPLe_polynomial_of_pos`,
  `memPGe_polynomial_of_pos`, `shiftBounded_polynomial_of_pos`, `satisfiesA2_polynomial_of_pos`:
  Proposition 4.4(b) for powers $k^p + 1$ and positive polynomials.
- `Papers.arxiv_2105_00880.logPlus`, `satisfiesA2_mul_logPlus_rpow`: Proposition 4.4(c).
- `Papers.arxiv_2105_00880.satisfiesA2_of_memPGe_memPLe`: Proposition 4.4(d).
- `Papers.arxiv_2105_00880.satisfiesA2_exp`: Proposition 4.4(e).

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4 and Appendix A.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level formalization notes.
-/

public section

namespace Papers.arxiv_2105_00880

/-! ### Private API Accessors & Flow Sequence Invariants -/

private theorem memPLe_pos {f : ℕ → ℝ} (hf : MemPLe f) (k : ℕ) : 0 < f k :=
  (memPLe_def f).mp hf |>.1 k

private theorem memPLe_bound {f : ℕ → ℝ} (hf : MemPLe f) {i : ℕ} (hi : 1 ≤ i) :
    ∃ C > 0, ∀ a : Fin i → ℕ, ∑ j : Fin i, f (a j) ≤ C * f (∑ j : Fin i, a j) :=
  (memPLe_def f).mp hf |>.2 i hi

private theorem memPGe_pos {f : ℕ → ℝ} (hf : MemPGe f) (k : ℕ) : 0 < f k :=
  (memPGe_def f).mp hf |>.1 k

private theorem memPGe_bound {f : ℕ → ℝ} (hf : MemPGe f) {i : ℕ} (hi : 1 ≤ i) :
    ∃ c > 0, ∀ a : Fin i → ℕ, c * f (∑ j : Fin i, a j) ≤ ∑ j : Fin i, f (a j) :=
  (memPGe_def f).mp hf |>.2 i hi

private theorem isPhiSeq_sum_bounds {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    (n : ℕ) : -(N : ℤ) ≤ ∑ j : Fin d, φ n j ∧ ∑ j : Fin d, φ n j ≤ N :=
  (isPhiSeq_def N d φ).mp hφ |>.1 n

private theorem isPhiSeq_step {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ) (n : ℕ) :
    ∃ j₁ j₂ : Fin d, 0 < φ n j₁ ∧ φ (n + 1) j₁ = φ n j₁ + 1 ∧
      φ n j₂ ≤ 0 ∧ φ (n + 1) j₂ = φ n j₂ - 1 ∧
      ∀ j : Fin d, j ≠ j₁ → j ≠ j₂ → φ (n + 1) j = φ n j :=
  (isPhiSeq_def N d φ).mp hφ |>.2 n

/-- Total positive crossing flow $\mathcal{F}_+(\phi) = \sum_{i : \phi(i) > 0} \phi(i)$ as a
natural number. -/
def phiPosSum {d : ℕ} (φ : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, if 0 < φ i then (φ i).toNat else 0

theorem phiPosSum_def {d : ℕ} (φ : Fin d → ℤ) :
    phiPosSum φ = ∑ i : Fin d, if 0 < φ i then (φ i).toNat else 0 := by rfl

/-- Total nonpositive crossing magnitude
$-\mathcal{F}_-(\phi) = \sum_{i : \phi(i) \le 0} (-\phi(i))$ as a natural number. -/
def phiNegSum {d : ℕ} (φ : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, if φ i ≤ 0 then (-φ i).toNat else 0

theorem phiNegSum_def {d : ℕ} (φ : Fin d → ℤ) :
    phiNegSum φ = ∑ i : Fin d, if φ i ≤ 0 then (-φ i).toNat else 0 := by rfl

private theorem phiPosSum_sub_phiNegSum {d : ℕ} (φ : Fin d → ℤ) :
    (phiPosSum φ : ℤ) - (phiNegSum φ : ℤ) = ∑ i : Fin d, φ i := by
  rw [phiPosSum_def, phiNegSum_def]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : 0 < φ i
  · have hnot : ¬ φ i ≤ 0 := not_le.mpr hi
    simp only [hi, ↓reduceIte, hnot, Int.ofNat_toNat]
    rw [max_eq_left hi.le, sub_zero]
  · have hle : φ i ≤ 0 := le_of_not_gt hi
    simp only [hi, ↓reduceIte, hle, Int.ofNat_toNat]
    rw [max_eq_left (neg_nonneg.mpr hle)]
    ring

theorem IsPhiSeq.phiNegSum_le_phiPosSum_add {N d : ℕ} {φ : ℕ → Fin d → ℤ}
    (hφ : IsPhiSeq N d φ) (n : ℕ) :
    phiNegSum (φ n) ≤ phiPosSum (φ n) + N := by
  have h1 := (isPhiSeq_sum_bounds hφ n).1
  have h2 := phiPosSum_sub_phiNegSum (φ n)
  omega

theorem IsPhiSeq.phiPosSum_le_phiNegSum_add {N d : ℕ} {φ : ℕ → Fin d → ℤ}
    (hφ : IsPhiSeq N d φ) (n : ℕ) :
    phiPosSum (φ n) ≤ phiNegSum (φ n) + N := by
  have h1 := (isPhiSeq_sum_bounds hφ n).2
  have h2 := phiPosSum_sub_phiNegSum (φ n)
  omega

theorem IsPhiSeq.phiPosSum_succ {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    (n : ℕ) : phiPosSum (φ (n + 1)) = phiPosSum (φ n) + 1 := by
  rcases isPhiSeq_step hφ n with ⟨j₁, j₂, hj₁, h1, hj₂, h2, hother⟩
  rw [phiPosSum_def, phiPosSum_def]
  have hterm : ∀ j : Fin d,
      (if 0 < φ (n + 1) j then (φ (n + 1) j).toNat else 0) =
        (if 0 < φ n j then (φ n j).toNat else 0) + (if j = j₁ then 1 else 0) := by
    intro j
    by_cases hjj₁ : j = j₁
    · subst hjj₁; have : 0 < φ (n + 1) j := by omega
      simp only [this, hj₁, ↓reduceIte]; omega
    · by_cases hjj₂ : j = j₂
      · subst hjj₂
        have hn1 : ¬ 0 < φ (n + 1) j := by omega
        have hn0 : ¬ 0 < φ n j := by omega
        simp [hn1, hn0, hjj₁]
      · rw [hother j hjj₁ hjj₂]; simp [hjj₁]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp

theorem IsPhiSeq.phiPosSum_eq {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ) (n : ℕ) :
    phiPosSum (φ n) = phiPosSum (φ 0) + n := by
  induction n with
  | zero => simp
  | succ k ih => rw [hφ.phiPosSum_succ k, ih, Nat.add_assoc]

theorem IsPhiSeq.one_le_phiPosSum {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    (n : ℕ) : 1 ≤ phiPosSum (φ n) := by
  rcases isPhiSeq_step hφ n with ⟨j₁, _, hj₁, _, _, _, _⟩
  rw [phiPosSum_def]
  have hle : (if 0 < φ n j₁ then (φ n j₁).toNat else 0) ≤
      ∑ i : Fin d, if 0 < φ n i then (φ n i).toNat else 0 :=
    Finset.single_le_sum (f := fun i : Fin d ↦ if 0 < φ n i then (φ n i).toNat else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₁)
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)] at hle
  omega

theorem IsPhiSeq.add_one_le_phiPosSum {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    (n : ℕ) : n + 1 ≤ phiPosSum (φ n) := by
  have h0 := hφ.one_le_phiPosSum 0
  rw [hφ.phiPosSum_eq n]
  omega

private theorem isPhiSeq_pos_mono {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    {j : Fin d} {m n : ℕ} (hm : 0 < φ m j) (hmn : m ≤ n) :
    0 < φ n j ∧ φ m j ≤ φ n j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact ⟨hm, le_rfl⟩
  | succ k ih =>
    rcases ih (Nat.le_add_right m k) with ⟨hkpos, hkle⟩
    rcases isPhiSeq_step hφ (m + k) with ⟨j₁, j₂, hj₁, h1, hj₂, h2, hother⟩
    have hj₂ne : j ≠ j₂ := by intro h; subst h; omega
    rw [← Nat.add_assoc]
    by_cases hj₁eq : j = j₁
    · subst hj₁eq; omega
    · have := hother j hj₁eq hj₂ne; omega

private theorem exists_coord_le_phiPosSum {N d : ℕ} {φ : ℕ → Fin d → ℤ} (hφ : IsPhiSeq N d φ)
    (n : ℕ) : ∃ i₀ : Fin d, 0 < φ n i₀ ∧ phiPosSum (φ n) ≤ d * (φ n i₀).toNat := by
  let Spos : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < φ n i
  have hSpos_ne : Spos.Nonempty := by
    rcases isPhiSeq_step hφ n with ⟨j₁, _, hj₁, _, _, _, _⟩
    exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
  obtain ⟨i₀, hi₀, hi₀max⟩ := Finset.exists_max_image Spos (fun i ↦ (φ n i).toNat) hSpos_ne
  refine ⟨i₀, (Finset.mem_filter.mp hi₀).2, ?_⟩
  have hS_card : Spos.card ≤ d := (Finset.card_le_univ Spos).trans_eq (Fintype.card_fin d)
  calc
    phiPosSum (φ n) = ∑ i ∈ Spos, (φ n i).toNat := by
      rw [phiPosSum_def, ← Finset.sum_filter (p := fun i ↦ 0 < φ n i)]
    _ ≤ ∑ _ ∈ Spos, (φ n i₀).toNat := Finset.sum_le_sum fun i hi ↦ hi₀max i hi
    _ = Spos.card * (φ n i₀).toNat := by simp
    _ ≤ d * (φ n i₀).toNat := Nat.mul_le_mul_right _ hS_card

/-! ### Degree Three Consequence of `(4.5)` and Sharpness at Degree Two -/

/-- If `3 ≤ Δ` and `(W₁, W₂)` satisfies `(4.5)` (`SatisfiesA2`), then
$\sum_{k=0}^\infty W_1(k)^{-1}$ converges
(`ER_Polynomial_Reinforcement_RW-R2.tex`, Theorem 4.3). -/
theorem satisfiesA2_implies_summable_inv {Δ N : ℕ} (hΔ : 3 ≤ Δ) {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (hA2 : SatisfiesA2 Δ N W₁ W₂) :
    Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
  let φ : ℕ → Fin 3 → ℤ := fun n ↦ ![(n : ℤ) + 1, -((n : ℤ) + 1), 0]
  have hφ : IsPhiSeq N 3 φ := by
    rw [isPhiSeq_def]
    refine ⟨fun n ↦ ?_, fun n ↦ ⟨0, 1, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have hsum : ∑ j : Fin 3, φ n j = 0 := by simp [φ, Fin.sum_univ_three]
      rw [hsum]; omega
    · simp [φ]
    · simp [φ]
    · simp [φ]
    · simp [φ]; ring
    · intro j hj0 hj1; fin_cases j <;> simp_all [φ]
  obtain ⟨B, _, hB⟩ := (satisfiesA2_iff_exists_bound hW₁ hW₂).mp hA2
  obtain ⟨hs, _⟩ := hB 3 (by decide) hΔ φ hφ
  have hterm : ∀ n : ℕ,
      W₂ 0 * (W₁ (n + 1))⁻¹ ≤ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) := fun n ↦ by
    have hup : upsilonPlus W₁ (φ n) = W₁ (n + 1) := by
      rw [upsilonPlus_def, Fin.sum_univ_three]
      have h0 : 0 < φ n 0 := by simp [φ]
      have h1 : ¬ 0 < φ n 1 := by simp [φ]
      have h2 : ¬ 0 < φ n 2 := by simp [φ]
      have hto : (φ n 0).toNat = n + 1 := by simp [φ]
      simp [h0, h1, h2, hto]
    have hum : W₂ 0 ≤ upsilonMinus W₂ (φ n) := by
      rw [upsilonMinus_def, Fin.sum_univ_three]
      have h0 : ¬ φ n 0 ≤ 0 := by simp [φ]
      have h1 : φ n 1 ≤ 0 := by simp [φ]
      have h2 : φ n 2 ≤ 0 := by simp [φ]
      have hto : (-φ n 2).toNat = 0 := by simp [φ]
      simp only [h0, h1, h2, hto, ↓reduceIte, zero_add]
      linarith [(hW₂ (-φ n 1).toNat).le]
    rw [hup, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hum (inv_nonneg.mpr (hW₁ (n + 1)).le)
  have hmul : Summable (fun n : ℕ ↦ W₂ 0 * (W₁ (n + 1))⁻¹) :=
    hs.of_nonneg_of_le (fun n ↦ mul_nonneg (hW₂ 0).le (inv_nonneg.mpr (hW₁ (n + 1)).le)) hterm
  have hshift : Summable (fun n : ℕ ↦ (W₁ (n + 1))⁻¹) := by
    simpa [inv_mul_cancel_left₀ (hW₂ 0).ne'] using hmul.const_smul (W₂ 0)⁻¹
  exact (summable_nat_add_iff 1).mp hshift

/-- Extended-nonnegative formulation of `satisfiesA2_implies_summable_inv`: `seriesSum (W₁⁻¹) < ⊤`
whenever `3 ≤ Δ` and `SatisfiesA2 Δ N W₁ W₂`. -/
theorem satisfiesA2_implies_seriesSum_inv_lt_top {Δ N : ℕ} (hΔ : 3 ≤ Δ) {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (hA2 : SatisfiesA2 Δ N W₁ W₂) :
    seriesSum (fun k : ℕ ↦ (W₁ k)⁻¹) < ⊤ :=
  (seriesSum_lt_top_iff (fun k ↦ inv_nonneg.mpr (hW₁ k).le)).mpr
    (satisfiesA2_implies_summable_inv hΔ hW₁ hW₂ hA2)

/-- For `Δ = 2`, `W₁ ≡ 1` and `W₂ k = (1 / 2) ^ k` satisfy `SatisfiesA2 2 N W₁ W₂` for every
`N : ℕ`, showing that `3 ≤ Δ` in `satisfiesA2_implies_summable_inv` is sharp. -/
theorem satisfiesA2_dim_two_const_one_half_pow (N : ℕ) :
    SatisfiesA2 2 N (fun _ ↦ (1 : ℝ)) (fun k ↦ (1 / 2 : ℝ) ^ k) := by
  let W₁ : ℕ → ℝ := fun _ ↦ 1
  let W₂ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hW₁ : ∀ k, 0 < W₁ k := fun _ ↦ zero_lt_one
  have hW₂ : ∀ k, 0 < W₂ k := fun k ↦ by positivity
  rw [satisfiesA2_iff_exists_bound hW₁ hW₂]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨(2 : ℝ) ^ N * ∑' n : ℕ, (1 / 2 : ℝ) ^ n, by positivity, ?_⟩
  intro d hd₁ hd₂ φ hφ
  have hd2 : d = 2 := by have := hφ.two_le_dim; omega
  subst hd2
  have hbound : ∀ n : ℕ,
      upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by
    intro n
    rcases isPhiSeq_step hφ n with ⟨j₁, j₂, hj₁, _, hj₂, _, _⟩
    have hne : j₁ ≠ j₂ := by intro h; subst h; omega
    have hup : upsilonPlus W₁ (φ n) = 1 := by
      rw [upsilonPlus_def, Fin.sum_univ_two]
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hne
      · change 0 < φ n 0 at hj₁; change φ n 1 ≤ 0 at hj₂
        dsimp only [W₁]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hj₂)), add_zero]
      · change 0 < φ n 1 at hj₁; change φ n 0 ≤ 0 at hj₂
        dsimp only [W₁]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hj₂)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h), zero_add]
      · exact absurd rfl hne
    have hum : upsilonMinus W₂ (φ n) = (1 / 2 : ℝ) ^ phiNegSum (φ n) := by
      rw [upsilonMinus_def, phiNegSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hne
      · change 0 < φ n 0 at hj₁; change φ n 1 ≤ 0 at hj₂
        have hn0 : ¬ φ n 0 ≤ 0 := not_le.mpr hj₁
        dsimp only [W₂]
        simp only [hn0, hj₂, ↓reduceIte, zero_add]
      · change 0 < φ n 1 at hj₁; change φ n 0 ≤ 0 at hj₂
        have hn1 : ¬ φ n 1 ≤ 0 := not_le.mpr hj₁
        dsimp only [W₂]
        simp only [hn1, hj₂, ↓reduceIte, add_zero]
      · exact absurd rfl hne
    rw [hup, div_one, hum]
    have hle_exp : n ≤ phiNegSum (φ n) + N := by
      have := hφ.add_one_le_phiPosSum n
      have := hφ.phiPosSum_le_phiNegSum_add n
      omega
    have hpow := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hle_exp
    have hone : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (1 / 2 : ℝ) ^ phiNegSum (φ n)
        = (1 / 2 : ℝ) ^ phiNegSum (φ n) * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by
          rw [hone, mul_one]
      _ = (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ phiNegSum (φ n) * (1 / 2 : ℝ) ^ N) := by ring
      _ = (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (phiNegSum (φ n) + N) := by rw [pow_add]
      _ ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmaj : Summable (fun n : ℕ ↦ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n) :=
    hgeom.const_smul ((2 : ℝ) ^ N)
  have hs : Summable (fun n : ℕ ↦ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) :=
    hmaj.of_nonneg_of_le
      (fun n ↦ div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ.upsilonPlus_pos hW₁ n).le)
      hbound
  refine ⟨hs, ?_⟩
  calc
    ∑' n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
      ≤ ∑' n : ℕ, (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := hs.tsum_le_tsum hbound hmaj
    _ = (2 : ℝ) ^ N * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left

/-- Existential sharpness witness for `Δ = 2`: positive weights `W₁, W₂` satisfying
`SatisfiesA2 2 N W₁ W₂` for every `N : ℕ` while `∑ (W₁ k)⁻¹` diverges. -/
theorem exists_satisfiesA2_dim_two_not_summable_inv :
    ∃ W₁ W₂ : ℕ → ℝ, (∀ k, 0 < W₁ k) ∧ (∀ k, 0 < W₂ k) ∧
      (∀ N : ℕ, SatisfiesA2 2 N W₁ W₂) ∧ ¬ Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
  refine ⟨fun _ ↦ 1, fun k ↦ (1 / 2 : ℝ) ^ k, fun _ ↦ zero_lt_one, fun _ ↦ by positivity,
    satisfiesA2_dim_two_const_one_half_pow, ?_⟩
  intro hs
  have hlim := hs.tendsto_atTop_zero
  simp only [inv_one] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Any finite connected simple graph `G` with at least two distinct undirected circuits has a
vertex of degree at least `3`, so `3 ≤ G.maxDegree`. -/
theorem three_le_maxDegree_of_not_subsingleton_undirectedCircuit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (htwo : ¬ Subsingleton (UndirectedCircuit G)) :
    3 ≤ G.maxDegree := by
  classical
  by_contra hlt
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by have := G.degree_le_maxDegree v; omega
  apply htwo
  have hcycle_eq : ∀ C : UndirectedCircuit G, C.edgeSet = G.edgeSet := by
    intro C
    rcases C.exists_walk with ⟨u₀, c, hc, hc_edges⟩
    have hc_len : 3 ≤ c.length := hc.three_le_length
    have hv_two : ∀ w ∈ C.vertexSet,
        ∃ a b : V, a ≠ b ∧ s(w, a) ∈ C.edgeSet ∧ s(w, b) ∈ C.edgeSet := by
      intro w hw
      have hcw : UndirectedCircuit.ofWalk c hc = C :=
        UndirectedCircuit.ext (by rw [UndirectedCircuit.edgeSet_ofWalk]; exact hc_edges)
      have hsupp : w ∈ c.support := by
        rw [← hcw, UndirectedCircuit.vertexSet_ofWalk] at hw
        exact hw
      obtain ⟨i, hgi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hsupp
      by_cases hi0 : i = 0 ∨ i = c.length
      · have hw0 : u₀ = w := by
          rcases hi0 with rfl | rfl
          · simpa [SimpleGraph.Walk.getVert_zero] using hgi
          · simpa [SimpleGraph.Walk.getVert_length] using hgi
        refine ⟨c.getVert 1, c.getVert (c.length - 1), ?_, ?_, ?_⟩
        · intro heq
          have hne : (1 : ℕ) ≠ c.length - 1 := by omega
          exact hne (hc.getVert_injOn ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ heq)
        · rw [← hc_edges, ← hw0]
          exact (c.mk_mem_edges_iff_exists).mpr ⟨0, by omega, by simp⟩
        · rw [← hc_edges, ← hw0]
          refine (c.mk_mem_edges_iff_exists).mpr ⟨c.length - 1, by omega, ?_⟩
          have hsub : c.length - 1 + 1 = c.length := by omega
          rw [hsub, SimpleGraph.Walk.getVert_length, Sym2.eq_swap]
      · have hilt : i < c.length := by omega
        refine ⟨c.getVert (i - 1), c.getVert (i + 1),
          hc.getVert_sub_one_ne_getVert_add_one hilt.le, ?_, ?_⟩
        · rw [← hc_edges]
          refine (c.mk_mem_edges_iff_exists).mpr ⟨i - 1, by omega, ?_⟩
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub, hgi, Sym2.eq_swap]
        · rw [← hc_edges]
          refine (c.mk_mem_edges_iff_exists).mpr ⟨i, hilt, ?_⟩
          rw [hgi]
    have hstep : ∀ ⦃x y : V⦄, x ∈ C.vertexSet → G.Adj x y →
        s(x, y) ∈ C.edgeSet ∧ y ∈ C.vertexSet := by
      intro x y hx hxy
      obtain ⟨a, b, hab, ha, hb⟩ := hv_two x hx
      have ha' : a ∈ G.neighborFinset x :=
        (G.mem_neighborFinset x a).mpr ((SimpleGraph.mem_edgeSet G).mp (C.edgeSet_subset ha))
      have hb' : b ∈ G.neighborFinset x :=
        (G.mem_neighborFinset x b).mpr ((SimpleGraph.mem_edgeSet G).mp (C.edgeSet_subset hb))
      have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard : (G.neighborFinset x).card ≤ ({a, b} : Finset V).card := by
        rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg x
      have hy_mem : y ∈ ({a, b} : Finset V) := by
        rw [Finset.eq_of_subset_of_card_le hsub hcard, SimpleGraph.mem_neighborFinset]
        exact hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      have hedge : s(x, y) ∈ C.edgeSet := by rcases hy_mem with rfl | rfl <;> assumption
      exact ⟨hedge, (UndirectedCircuit.mem_vertexSet_iff).mpr
        ⟨s(x, y), hedge, Sym2.mem_mk_right x y⟩⟩
    have hu0 : u₀ ∈ C.vertexSet := by
      have he : s(u₀, c.getVert 1) ∈ C.edgeSet := by
        rw [← hc_edges]
        exact (c.mk_mem_edges_iff_exists).mpr ⟨0, by omega, by simp⟩
      exact (UndirectedCircuit.mem_vertexSet_iff).mpr
        ⟨s(u₀, c.getVert 1), he, Sym2.mem_mk_left _ _⟩
    have hreach : ∀ {a b : V} (p : G.Walk a b), a ∈ C.vertexSet → b ∈ C.vertexSet := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons x y z hxy _ ih => exact ih (hstep ha hxy).2
    have hall : ∀ v : V, v ∈ C.vertexSet := fun v ↦ hreach (hconn u₀ v).some hu0
    ext e
    refine ⟨fun he ↦ C.edgeSet_subset he, fun he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y => exact (hstep (hall x) ((SimpleGraph.mem_edgeSet G).mp he)).1
  refine ⟨fun C₁ C₂ ↦ UndirectedCircuit.ext ?_⟩
  rw [hcycle_eq C₁, hcycle_eq C₂]

/-! ### Comparison Transfer Helpers for `MemPLe`, `MemPGe`, `ShiftBounded`, `SatisfiesA2` -/

private theorem memPLe_of_equiv {f g : ℕ → ℝ} (hf : MemPLe f) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hfg : ∀ k : ℕ, c₁ * f k ≤ g k ∧ g k ≤ c₂ * f k) : MemPLe g := by
  rw [memPLe_def]
  refine ⟨fun k ↦ (mul_pos hc₁ (memPLe_pos hf k)).trans_le (hfg k).1, fun i hi ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := memPLe_bound hf hi
  refine ⟨(c₂ * C) / c₁, by positivity, fun a ↦ ?_⟩
  calc
    ∑ j : Fin i, g (a j) ≤ ∑ j : Fin i, c₂ * f (a j) :=
        Finset.sum_le_sum fun j _ ↦ (hfg (a j)).2
    _ = c₂ * ∑ j : Fin i, f (a j) := (Finset.mul_sum _ _ _).symm
    _ ≤ c₂ * (C * f (∑ j : Fin i, a j)) := mul_le_mul_of_nonneg_left (h a) hc₂.le
    _ = ((c₂ * C) / c₁) * (c₁ * f (∑ j : Fin i, a j)) := by field_simp
    _ ≤ ((c₂ * C) / c₁) * g (∑ j : Fin i, a j) :=
        mul_le_mul_of_nonneg_left (hfg _).1 (by positivity)

private theorem memPGe_of_equiv {f g : ℕ → ℝ} (hf : MemPGe f) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hfg : ∀ k : ℕ, c₁ * f k ≤ g k ∧ g k ≤ c₂ * f k) : MemPGe g := by
  rw [memPGe_def]
  refine ⟨fun k ↦ (mul_pos hc₁ (memPGe_pos hf k)).trans_le (hfg k).1, fun i hi ↦ ?_⟩
  obtain ⟨c, hc, h⟩ := memPGe_bound hf hi
  refine ⟨(c₁ * c) / c₂, by positivity, fun a ↦ ?_⟩
  calc
    ((c₁ * c) / c₂) * g (∑ j : Fin i, a j)
      ≤ ((c₁ * c) / c₂) * (c₂ * f (∑ j : Fin i, a j)) :=
        mul_le_mul_of_nonneg_left (hfg _).2 (by positivity)
    _ = c₁ * (c * f (∑ j : Fin i, a j)) := by field_simp
    _ ≤ c₁ * ∑ j : Fin i, f (a j) := mul_le_mul_of_nonneg_left (h a) hc₁.le
    _ = ∑ j : Fin i, c₁ * f (a j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin i, g (a j) := Finset.sum_le_sum fun j _ ↦ (hfg (a j)).1

private theorem shiftBounded_of_equiv {f g : ℕ → ℝ} {N : ℕ} (hf : ShiftBounded f N) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hfg : ∀ k : ℕ, c₁ * f k ≤ g k ∧ g k ≤ c₂ * f k) :
    ShiftBounded g N := by
  rw [shiftBounded_iff_abs_sub_le] at hf ⊢
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨(c₂ * C) / c₁, by positivity, fun m n hmn ↦ ?_⟩
  calc
    g m ≤ c₂ * f m := (hfg m).2
    _ ≤ c₂ * (C * f n) := mul_le_mul_of_nonneg_left (h m n hmn) hc₂.le
    _ = ((c₂ * C) / c₁) * (c₁ * f n) := by field_simp
    _ ≤ ((c₂ * C) / c₁) * g n := mul_le_mul_of_nonneg_left (hfg n).1 (by positivity)

private theorem satisfiesA2_of_le {Δ N : ℕ} {W₁ W₁' W₂ W₂' : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (hW₁' : ∀ k, 0 < W₁' k) (hW₂' : ∀ k, 0 < W₂' k)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (h1 : ∀ k, c₁ * W₁ k ≤ W₁' k)
    (h2 : ∀ k, W₂' k ≤ c₂ * W₂ k) (hA2 : SatisfiesA2 Δ N W₁ W₂) :
    SatisfiesA2 Δ N W₁' W₂' := by
  obtain ⟨B, _, hB⟩ := (satisfiesA2_iff_exists_bound hW₁ hW₂).mp hA2
  rw [satisfiesA2_iff_exists_bound hW₁' hW₂']
  refine ⟨(c₂ / c₁) * B, by positivity, fun d hd₁ hd₂ φ hφ ↦ ?_⟩
  obtain ⟨hs, htsum⟩ := hB d hd₁ hd₂ φ hφ
  have hterm : ∀ n : ℕ, upsilonMinus W₂' (φ n) / upsilonPlus W₁' (φ n) ≤
      (c₂ / c₁) * (upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) := fun n ↦ by
    have hum : upsilonMinus W₂' (φ n) ≤ c₂ * upsilonMinus W₂ (φ n) := by
      rw [upsilonMinus_def, upsilonMinus_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [h2 _, by rw [mul_zero]]
    have hup : c₁ * upsilonPlus W₁ (φ n) ≤ upsilonPlus W₁' (φ n) := by
      rw [upsilonPlus_def, upsilonPlus_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [h1 _, by rw [mul_zero]]
    have hum_nn := mul_nonneg hc₂.le (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂)
    calc
      upsilonMinus W₂' (φ n) / upsilonPlus W₁' (φ n)
        ≤ (c₂ * upsilonMinus W₂ (φ n)) / (c₁ * upsilonPlus W₁ (φ n)) :=
          div_le_div₀ hum_nn hum (mul_pos hc₁ (hφ.upsilonPlus_pos hW₁ n)) hup
      _ = (c₂ / c₁) * (upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)) := by ring
  have hmaj := hs.const_smul (c₂ / c₁)
  have hs' := hmaj.of_nonneg_of_le
    (fun n ↦ div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂') (hφ.upsilonPlus_pos hW₁' n).le)
    hterm
  refine ⟨hs', (hs'.tsum_le_tsum hterm hmaj).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left htsum (by positivity)

/-! ### Proposition 4.4(a) and Proposition 4.4(d) -/

/-- **Proposition 4.4(a)** (`ER_Polynomial_Reinforcement_RW-R2.tex`,
line 1013): if `∑' k, (W₁ k)⁻¹` converges and `W₂` is non-increasing (`Antitone`), then `(W₁, W₂)`
satisfies condition (4.5) (`SatisfiesA2`). -/
theorem satisfiesA2_of_summable_inv_of_antitone {Δ N : ℕ} {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (hsum : Summable (fun k : ℕ ↦ (W₁ k)⁻¹))
    (hanti : Antitone W₂) : SatisfiesA2 Δ N W₁ W₂ := by
  rw [satisfiesA2_iff_exists_bound hW₁ hW₂]
  have htsum_nn : 0 ≤ ∑' k : ℕ, (W₁ k)⁻¹ := tsum_nonneg fun k ↦ inv_nonneg.mpr (hW₁ k).le
  have hB_nn : 0 ≤ (Δ : ℝ) * W₂ 0 * ((Δ : ℝ) * ∑' k : ℕ, (W₁ k)⁻¹) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hW₂ 0).le)
      (mul_nonneg (Nat.cast_nonneg _) htsum_nn)
  refine ⟨(Δ : ℝ) * W₂ 0 * ((Δ : ℝ) * ∑' k : ℕ, (W₁ k)⁻¹), hB_nn, ?_⟩
  intro d _ hd₂ φ hφ
  let stepIdx : ℕ → Fin d := fun n ↦ (isPhiSeq_step hφ n).choose
  have hstepIdx : ∀ n : ℕ, 0 < φ n (stepIdx n) ∧ φ (n + 1) (stepIdx n) = φ n (stepIdx n) + 1 :=
    fun n ↦ let h := (isPhiSeq_step hφ n).choose_spec.choose_spec; ⟨h.1, h.2.1⟩
  have hstep_inj : ∀ (j : Fin d) {n₁ n₂ : ℕ},
      stepIdx n₁ = j → stepIdx n₂ = j → n₁ < n₂ → (φ n₁ j).toNat < (φ n₂ j).toNat := by
    intro j n₁ n₂ hj₁ hj₂ hlt
    have hpos₁ : 0 < φ n₁ j := by simpa [hj₁] using (hstepIdx n₁).1
    have hsucc₁ : φ (n₁ + 1) j = φ n₁ j + 1 := by simpa [hj₁] using (hstepIdx n₁).2
    have := (isPhiSeq_pos_mono hφ (by omega : 0 < φ (n₁ + 1) j) hlt).2
    omega
  have hum_le : ∀ n : ℕ, upsilonMinus W₂ (φ n) ≤ (Δ : ℝ) * W₂ 0 := fun n ↦ by
    rw [upsilonMinus_def]
    calc
      ∑ i : Fin d, (if φ n i ≤ 0 then W₂ (-φ n i).toNat else 0)
        ≤ ∑ _ : Fin d, W₂ 0 := Finset.sum_le_sum fun i _ ↦ by
            split_ifs; exacts [hanti (Nat.zero_le _), (hW₂ 0).le]
      _ = (d : ℝ) * W₂ 0 := by simp
      _ ≤ (Δ : ℝ) * W₂ 0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hd₂) (hW₂ 0).le
  have hup_ge : ∀ n : ℕ, W₁ (φ n (stepIdx n)).toNat ≤ upsilonPlus W₁ (φ n) := fun n ↦ by
    rw [upsilonPlus_def]
    have hpos : 0 < φ n (stepIdx n) := (hstepIdx n).1
    have hle := Finset.single_le_sum
      (f := fun i : Fin d ↦ if 0 < φ n i then W₁ (φ n i).toNat else 0)
      (fun i _ ↦ by split_ifs; exacts [(hW₁ _).le, le_rfl]) (Finset.mem_univ (stepIdx n))
    simpa [hpos] using hle
  have hpartial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (W₁ (φ n (stepIdx n)).toNat)⁻¹ ≤ (Δ : ℝ) * ∑' k, (W₁ k)⁻¹ := by
    intro M
    calc
      ∑ n ∈ Finset.range M, (W₁ (φ n (stepIdx n)).toNat)⁻¹
        = ∑ n ∈ Finset.range M, ∑ j : Fin d,
            if j = stepIdx n then (W₁ (φ n j).toNat)⁻¹ else 0 :=
          Finset.sum_congr rfl fun n _ ↦ by simp
      _ = ∑ j : Fin d, ∑ n ∈ (Finset.range M).filter (fun n ↦ j = stepIdx n),
            (W₁ (φ n j).toNat)⁻¹ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ ∑ _ : Fin d, ∑' k : ℕ, (W₁ k)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hinj : Set.InjOn (fun n ↦ (φ n j).toNat)
              ((Finset.range M).filter (fun n ↦ j = stepIdx n)) := by
            intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
            · exact absurd heq (hstep_inj j hn₁.2.symm hn₂.2.symm hlt).ne
            · rfl
            · exact absurd heq.symm (hstep_inj j hn₂.2.symm hn₁.2.symm hgt).ne
          rw [← Finset.sum_image (f := fun k ↦ (W₁ k)⁻¹) hinj]
          exact hsum.sum_le_tsum _ (fun k _ ↦ inv_nonneg.mpr (hW₁ k).le)
      _ = (d : ℝ) * ∑' k : ℕ, (W₁ k)⁻¹ := by simp
      _ ≤ (Δ : ℝ) * ∑' k : ℕ, (W₁ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd₂) htsum_nn
  have hrange : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤
        (Δ : ℝ) * W₂ 0 * ((Δ : ℝ) * ∑' k : ℕ, (W₁ k)⁻¹) := fun M ↦ by
    calc
      ∑ n ∈ Finset.range M, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
        ≤ ∑ n ∈ Finset.range M, ((Δ : ℝ) * W₂ 0) * (W₁ (φ n (stepIdx n)).toNat)⁻¹ := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul (hum_le n) (inv_anti₀ (hW₁ _) (hup_ge n))
            (inv_nonneg.mpr (hφ.upsilonPlus_pos hW₁ n).le)
            (mul_nonneg (Nat.cast_nonneg _) (hW₂ 0).le)
      _ = (Δ : ℝ) * W₂ 0 * ∑ n ∈ Finset.range M, (W₁ (φ n (stepIdx n)).toNat)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (Δ : ℝ) * W₂ 0 * ((Δ : ℝ) * ∑' k : ℕ, (W₁ k)⁻¹) :=
          mul_le_mul_of_nonneg_left (hpartial M) (mul_nonneg (Nat.cast_nonneg _) (hW₂ 0).le)
  have hnn : ∀ n : ℕ, 0 ≤ upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) := fun n ↦
    div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ.upsilonPlus_pos hW₁ n).le
  exact ⟨summable_of_sum_range_le hnn hrange, Real.tsum_le_of_sum_range_le hnn hrange⟩

/-- Extended-nonnegative variant of Proposition 4.4(a) using `seriesSum (W₁⁻¹) < ⊤`. -/
theorem satisfiesA2_of_seriesSum_inv_lt_top_of_antitone {Δ N : ℕ} {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k)
    (hsum : seriesSum (fun k : ℕ ↦ (W₁ k)⁻¹) < ⊤) (hanti : Antitone W₂) :
    SatisfiesA2 Δ N W₁ W₂ :=
  satisfiesA2_of_summable_inv_of_antitone hW₁ hW₂
    ((seriesSum_lt_top_iff (fun k ↦ inv_nonneg.mpr (hW₁ k).le)).mp hsum) hanti

/-- **Proposition 4.4(d)** (`ER_Polynomial_Reinforcement_RW-R2.tex`,
line 1025): if `W₁ ∈ MemPGe`, `W₂ ∈ MemPLe`, `ShiftBounded W₂ N`, and `∑' k, W₂ k / W₁ k`
converges, then `(W₁, W₂)` satisfies condition (4.5) (`SatisfiesA2`). -/
theorem satisfiesA2_of_memPGe_memPLe {Δ N : ℕ} {W₁ W₂ : ℕ → ℝ} (h₁ : MemPGe W₁) (h₂ : MemPLe W₂)
    (h₃ : ShiftBounded W₂ N) (hsum : Summable (fun k : ℕ ↦ W₂ k / W₁ k)) :
    SatisfiesA2 Δ N W₁ W₂ := by
  have hW₁ := memPGe_pos h₁
  have hW₂ := memPLe_pos h₂
  rw [satisfiesA2_iff_exists_bound hW₁ hW₂]
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · exact ⟨0, le_rfl, fun d hd₁ hd₂ ↦ by omega⟩
  · classical
    let cFun : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then (memPGe_bound h₁ hm).choose else 1
    let CFun : ℕ → ℝ := fun m ↦ if hm : 1 ≤ m then (memPLe_bound h₂ hm).choose else 1
    have hcFun_pos : ∀ m, 0 < cFun m := fun m ↦ by
      dsimp only [cFun]; split_ifs with hm
      · exact (memPGe_bound h₁ hm).choose_spec.1
      · exact zero_lt_one
    have hCFun_pos : ∀ m, 0 < CFun m := fun m ↦ by
      dsimp only [CFun]; split_ifs with hm
      · exact (memPLe_bound h₂ hm).choose_spec.1
      · exact zero_lt_one
    have hIcc_ne : (Finset.Icc 1 Δ).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hΔ⟩⟩
    let c₀ : ℝ := (Finset.Icc 1 Δ).inf' hIcc_ne cFun
    let C₀ : ℝ := (Finset.Icc 1 Δ).sup' hIcc_ne CFun
    have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hIcc_ne).mpr fun m _ ↦ hcFun_pos m
    have hC₀_pos : 0 < C₀ :=
      (hCFun_pos 1).trans_le (Finset.le_sup' CFun (Finset.mem_Icc.mpr ⟨le_rfl, hΔ⟩))
    obtain ⟨Cs, hCs_pos, hCs⟩ := (shiftBounded_iff_abs_sub_le W₂ N).mp h₃
    have hsum_nn : ∀ k, 0 ≤ W₂ k / W₁ k := fun k ↦ div_nonneg (hW₂ k).le (hW₁ k).le
    have htsum_nn : 0 ≤ ∑' k, W₂ k / W₁ k := tsum_nonneg hsum_nn
    have hB_nn : 0 ≤ ((C₀ * Cs) / c₀) * ∑' k, W₂ k / W₁ k :=
      mul_nonneg (div_nonneg (mul_nonneg hC₀_pos.le hCs_pos.le) hc₀_pos.le) htsum_nn
    refine ⟨((C₀ * Cs) / c₀) * ∑' k, W₂ k / W₁ k, hB_nn, fun d _ hd₂ φ hφ ↦ ?_⟩
    have hterm : ∀ n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤
        ((C₀ * Cs) / c₀) * (W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n))) := fun n ↦ by
      let Spos : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ 0 < φ n i
      have hSpos_ne : Spos.Nonempty := by
        rcases isPhiSeq_step hφ n with ⟨j₁, _, hj₁, _, _, _, _⟩
        exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
      have hSpos_mem : Spos.card ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr
        ⟨Finset.card_pos.mpr hSpos_ne, (Finset.card_le_univ Spos).trans (by simpa using hd₂)⟩
      let ePos := Spos.equivFin
      let aPos : Fin Spos.card → ℕ := fun k ↦ (φ n (ePos.symm k).1).toNat
      have haPos_sum : ∑ k : Fin Spos.card, aPos k = phiPosSum (φ n) := by
        rw [phiPosSum_def, ← Finset.sum_filter (p := fun i ↦ 0 < φ n i)]
        exact (Fintype.sum_equiv ePos.symm aPos (fun x ↦ (φ n x.1).toNat)
          (fun _ ↦ rfl)).trans (Finset.sum_coe_sort Spos fun i ↦ (φ n i).toNat)
      have hW₁_eq : ∑ k : Fin Spos.card, W₁ (aPos k) = upsilonPlus W₁ (φ n) := by
        rw [upsilonPlus_def, ← Finset.sum_filter (p := fun i ↦ 0 < φ n i)]
        exact (Fintype.sum_equiv ePos.symm (fun k ↦ W₁ (aPos k))
          (fun x ↦ W₁ (φ n x.1).toNat) (fun _ ↦ rfl)).trans
          (Finset.sum_coe_sort Spos fun i ↦ W₁ (φ n i).toNat)
      have hc_le : c₀ * W₁ (phiPosSum (φ n)) ≤ upsilonPlus W₁ (φ n) := by
        have hS1 : 1 ≤ Spos.card := Finset.card_pos.mpr hSpos_ne
        have h2 : cFun Spos.card * W₁ (phiPosSum (φ n)) ≤ upsilonPlus W₁ (φ n) := by
          simpa [cFun, hS1, haPos_sum, hW₁_eq] using (memPGe_bound h₁ hS1).choose_spec.2 aPos
        exact (mul_le_mul_of_nonneg_right (Finset.inf'_le cFun hSpos_mem) (hW₁ _).le).trans h2
      let Sneg : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ φ n i ≤ 0
      have hum_le : upsilonMinus W₂ (φ n) ≤ C₀ * Cs * W₂ (phiPosSum (φ n)) := by
        by_cases hSneg_ne : Sneg.Nonempty
        · have hSneg_mem : Sneg.card ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr
            ⟨Finset.card_pos.mpr hSneg_ne, (Finset.card_le_univ Sneg).trans (by simpa using hd₂)⟩
          let eNeg := Sneg.equivFin
          let aNeg : Fin Sneg.card → ℕ := fun k ↦ (-φ n (eNeg.symm k).1).toNat
          have haNeg_sum : ∑ k : Fin Sneg.card, aNeg k = phiNegSum (φ n) := by
            rw [phiNegSum_def, ← Finset.sum_filter (p := fun i ↦ φ n i ≤ 0)]
            exact (Fintype.sum_equiv eNeg.symm aNeg (fun x ↦ (-φ n x.1).toNat)
              (fun _ ↦ rfl)).trans (Finset.sum_coe_sort Sneg fun i ↦ (-φ n i).toNat)
          have hW₂_eq : ∑ k : Fin Sneg.card, W₂ (aNeg k) = upsilonMinus W₂ (φ n) := by
            rw [upsilonMinus_def, ← Finset.sum_filter (p := fun i ↦ φ n i ≤ 0)]
            exact (Fintype.sum_equiv eNeg.symm (fun k ↦ W₂ (aNeg k))
              (fun x ↦ W₂ (-φ n x.1).toNat) (fun _ ↦ rfl)).trans
              (Finset.sum_coe_sort Sneg fun i ↦ W₂ (-φ n i).toNat)
          have hC_le : upsilonMinus W₂ (φ n) ≤ C₀ * W₂ (phiNegSum (φ n)) := by
            have hS1 : 1 ≤ Sneg.card := Finset.card_pos.mpr hSneg_ne
            have h2 : upsilonMinus W₂ (φ n) ≤ CFun Sneg.card * W₂ (phiNegSum (φ n)) := by
              simpa [CFun, hS1, haNeg_sum, hW₂_eq] using (memPLe_bound h₂ hS1).choose_spec.2 aNeg
            exact h2.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' CFun hSneg_mem) (hW₂ _).le)
          have habs : |(phiNegSum (φ n) : ℤ) - (phiPosSum (φ n) : ℤ)| ≤ N := by
            rw [abs_le]
            have := hφ.phiNegSum_le_phiPosSum_add n
            have := hφ.phiPosSum_le_phiNegSum_add n
            omega
          exact hC_le.trans ((mul_le_mul_of_nonneg_left (hCs _ _ habs) hC₀_pos.le).trans_eq
            (by ring))
        · rw [Finset.not_nonempty_iff_eq_empty] at hSneg_ne
          rw [upsilonMinus_def, ← Finset.sum_filter (p := fun i ↦ φ n i ≤ 0)]
          change ∑ i ∈ Sneg, W₂ (-φ n i).toNat ≤ _
          simp only [hSneg_ne, Finset.sum_empty]
          exact mul_nonneg (mul_nonneg hC₀_pos.le hCs_pos.le) (hW₂ _).le
      have hnum_nn : 0 ≤ C₀ * Cs * W₂ (phiPosSum (φ n)) :=
        mul_nonneg (mul_nonneg hC₀_pos.le hCs_pos.le) (hW₂ _).le
      calc
        upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
          ≤ (C₀ * Cs * W₂ (phiPosSum (φ n))) / (c₀ * W₁ (phiPosSum (φ n))) :=
            div_le_div₀ hnum_nn hum_le (mul_pos hc₀_pos (hW₁ _)) hc_le
        _ = ((C₀ * Cs) / c₀) * (W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n))) := by ring
    have hshift_sum : Summable (fun n ↦ W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n))) := by
      have hfn : (fun n ↦ W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n))) =
          fun n ↦ W₂ (n + phiPosSum (φ 0)) / W₁ (n + phiPosSum (φ 0)) := by
        ext n; rw [hφ.phiPosSum_eq n, Nat.add_comm]
      rw [hfn]
      exact (summable_nat_add_iff (phiPosSum (φ 0))).mpr hsum
    have hmaj := hshift_sum.const_smul ((C₀ * Cs) / c₀)
    have hs := hmaj.of_nonneg_of_le
      (fun n ↦ div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ.upsilonPlus_pos hW₁ n).le)
      hterm
    refine ⟨hs, ?_⟩
    have htsum_le : ∑' n, W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n)) ≤ ∑' k, W₂ k / W₁ k := by
      refine Real.tsum_le_of_sum_range_le (fun _ ↦ hsum_nn _) fun M ↦ ?_
      have hfn : ∑ n ∈ Finset.range M, W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n)) =
          ∑ k ∈ Finset.Ico (phiPosSum (φ 0)) (phiPosSum (φ 0) + M), W₂ k / W₁ k := by
        refine Finset.sum_bij (fun n _ ↦ phiPosSum (φ 0) + n) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega
        · intro _ _ _ _ heq; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - phiPosSum (φ 0),
            Finset.mem_range.mpr (by omega), by omega⟩
        · intro n _; rw [hφ.phiPosSum_eq n]
      rw [hfn]
      exact hsum.sum_le_tsum _ (fun k _ ↦ hsum_nn k)
    calc
      ∑' n, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
        ≤ ∑' n, ((C₀ * Cs) / c₀) * (W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n))) :=
          hs.tsum_le_tsum hterm hmaj
      _ = ((C₀ * Cs) / c₀) * ∑' n, W₂ (phiPosSum (φ n)) / W₁ (phiPosSum (φ n)) := tsum_mul_left
      _ ≤ ((C₀ * Cs) / c₀) * ∑' k, W₂ k / W₁ k := mul_le_mul_of_nonneg_left htsum_le
          (div_nonneg (mul_nonneg hC₀_pos.le hCs_pos.le) hc₀_pos.le)

/-- Extended-nonnegative variant of Proposition 4.4(d) using `seriesSum (W₂ / W₁) < ⊤`. -/
theorem satisfiesA2_of_memPGe_memPLe_seriesSum {Δ N : ℕ} {W₁ W₂ : ℕ → ℝ}
    (h₁ : MemPGe W₁) (h₂ : MemPLe W₂) (h₃ : ShiftBounded W₂ N)
    (hsum : seriesSum (fun k : ℕ ↦ W₂ k / W₁ k) < ⊤) : SatisfiesA2 Δ N W₁ W₂ :=
  satisfiesA2_of_memPGe_memPLe h₁ h₂ h₃
    ((seriesSum_lt_top_iff
      (fun k ↦ div_nonneg (memPLe_pos h₂ k).le (memPGe_pos h₁ k).le)).mp hsum)

/-! ### Proposition 4.4(b): Power Weights and Positive Polynomials -/

theorem memPLe_rpow_add_one {p : ℝ} (hp : 0 ≤ p) :
    MemPLe (fun k : ℕ ↦ (k : ℝ) ^ p + 1) := by
  rw [memPLe_def]
  refine ⟨fun k ↦ by positivity, fun i hi ↦ ⟨(i : ℝ), by exact_mod_cast hi, fun a ↦ ?_⟩⟩
  have hle : ∀ j : Fin i, (a j : ℝ) ^ p + 1 ≤ ((∑ l : Fin i, a l : ℕ) : ℝ) ^ p + 1 := fun j ↦ by
    have hsum_le : (a j : ℝ) ≤ ((∑ l : Fin i, a l : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact add_le_add (Real.rpow_le_rpow (Nat.cast_nonneg _) hsum_le hp) le_rfl
  calc
    ∑ j : Fin i, ((a j : ℝ) ^ p + 1)
      ≤ ∑ _ : Fin i, (((∑ l : Fin i, a l : ℕ) : ℝ) ^ p + 1) :=
        Finset.sum_le_sum fun j _ ↦ hle j
    _ = (i : ℝ) * (((∑ l : Fin i, a l : ℕ) : ℝ) ^ p + 1) := by simp; ring

theorem memPGe_rpow_add_one {p : ℝ} (hp : 0 ≤ p) :
    MemPGe (fun k : ℕ ↦ (k : ℝ) ^ p + 1) := by
  rw [memPGe_def]
  refine ⟨fun k ↦ by positivity, fun i hi ↦ ?_⟩
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  refine ⟨(2 * (i : ℝ) ^ p)⁻¹, by positivity, fun a ↦ ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  set S : ℕ := ∑ j : Fin i, a j
  have hsum_ge_one : 1 ≤ ∑ j : Fin i, ((a j : ℝ) ^ p + 1) := by
    calc
      (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      _ = ∑ _ : Fin i, (1 : ℝ) := by simp
      _ ≤ ∑ j : Fin i, ((a j : ℝ) ^ p + 1) :=
          Finset.sum_le_sum fun j _ ↦ by linarith [Real.rpow_nonneg (Nat.cast_nonneg (a j)) p]
  have hi_rpow : (1 : ℝ) ≤ (i : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hi) hp
  rcases Nat.eq_zero_or_pos S with hS0 | hSpos
  · rw [hS0]
    have h0le : ((0 : ℕ) : ℝ) ^ p + 1 ≤ 2 := by
      have : (0 : ℝ) ^ p ≤ 1 := by
        rcases eq_or_lt_of_le hp with rfl | hp'
        · simp
        · simp [Real.zero_rpow hp'.ne']
      rw [Nat.cast_zero]
      linarith
    calc
      ((0 : ℕ) : ℝ) ^ p + 1 ≤ 2 := h0le
      _ = 2 * 1 * 1 := by ring
      _ ≤ 2 * (i : ℝ) ^ p * ∑ j : Fin i, ((a j : ℝ) ^ p + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hi_rpow (by norm_num)) hsum_ge_one
            zero_le_one (by positivity)
  · have huniv : (Finset.univ : Finset (Fin i)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hi)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin i)) a huniv
    have hS_le : S ≤ i * a j₀ := by
      calc
        S = ∑ j : Fin i, a j := rfl
        _ ≤ ∑ _ : Fin i, a j₀ := Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)
        _ = i * a j₀ := by simp
    have hSrpow : (S : ℝ) ^ p ≤ (i : ℝ) ^ p * (a j₀ : ℝ) ^ p := by
      calc
        (S : ℝ) ^ p ≤ ((i : ℝ) * (a j₀ : ℝ)) ^ p :=
            Real.rpow_le_rpow (Nat.cast_nonneg S) (by exact_mod_cast hS_le) hp
        _ = (i : ℝ) ^ p * (a j₀ : ℝ) ^ p := Real.mul_rpow hi_pos.le (Nat.cast_nonneg _)
    have hj₀_le : (a j₀ : ℝ) ^ p + 1 ≤ ∑ j : Fin i, ((a j : ℝ) ^ p + 1) :=
      Finset.single_le_sum (f := fun j : Fin i ↦ (a j : ℝ) ^ p + 1)
        (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
    calc
      (S : ℝ) ^ p + 1 ≤ (i : ℝ) ^ p * (a j₀ : ℝ) ^ p + (i : ℝ) ^ p * 1 :=
          add_le_add hSrpow (by simpa using hi_rpow)
      _ = (i : ℝ) ^ p * ((a j₀ : ℝ) ^ p + 1) := by ring
      _ ≤ (2 * (i : ℝ) ^ p) * ∑ j : Fin i, ((a j : ℝ) ^ p + 1) :=
          mul_le_mul (by linarith) hj₀_le (by positivity) (by positivity)

theorem shiftBounded_rpow_add_one {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ShiftBounded (fun k : ℕ ↦ (k : ℝ) ^ p + 1) N := by
  rw [shiftBounded_iff_abs_sub_le]
  refine ⟨(1 + (N : ℝ)) ^ p + 1, by positivity, fun m n hmn ↦ ?_⟩
  rw [abs_le] at hmn
  have hm_le : m ≤ n + N := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmn' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m ≤ N)
    have hpow : (m : ℝ) ^ p ≤ (1 + (N : ℝ)) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) (by linarith) hp
    have h0ge : (1 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ p + 1 := by
      simpa using add_le_add (Real.rpow_nonneg (Nat.cast_nonneg (0 : ℕ)) p) (le_rfl : (1 : ℝ) ≤ 1)
    calc
      (m : ℝ) ^ p + 1 ≤ (1 + (N : ℝ)) ^ p + 1 := add_le_add hpow le_rfl
      _ = ((1 + (N : ℝ)) ^ p + 1) * 1 := (mul_one _).symm
      _ ≤ ((1 + (N : ℝ)) ^ p + 1) * (((0 : ℕ) : ℝ) ^ p + 1) :=
          mul_le_mul_of_nonneg_left h0ge (by positivity)
  · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hml : (m : ℝ) ≤ (1 + (N : ℝ)) * (n : ℝ) := by
      have : (m : ℝ) ≤ (n : ℝ) + (N : ℝ) := by exact_mod_cast hm_le
      nlinarith
    have hpow : (m : ℝ) ^ p ≤ (1 + (N : ℝ)) ^ p * (n : ℝ) ^ p := by
      calc
        (m : ℝ) ^ p ≤ ((1 + (N : ℝ)) * (n : ℝ)) ^ p :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hml hp
        _ = (1 + (N : ℝ)) ^ p * (n : ℝ) ^ p := Real.mul_rpow (by positivity) (Nat.cast_nonneg n)
    have h1 : (1 : ℝ) ≤ (1 + (N : ℝ)) ^ p := Real.one_le_rpow (by linarith) hp
    calc
      (m : ℝ) ^ p + 1 ≤ (1 + (N : ℝ)) ^ p * (n : ℝ) ^ p + (1 + (N : ℝ)) ^ p :=
          add_le_add hpow h1
      _ = (1 + (N : ℝ)) ^ p * ((n : ℝ) ^ p + 1) := by ring
      _ ≤ ((1 + (N : ℝ)) ^ p + 1) * ((n : ℝ) ^ p + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **Proposition 4.4(b)** (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1014--1019) for power weights $W_1(k) = k^p + 1$, $W_2(k) = k^q + 1$: if `0 ≤ p`,
`0 ≤ q`, and `1 < p - q`, then `(W₁, W₂)` satisfies `(4.5)` (`SatisfiesA2`). -/
theorem satisfiesA2_rpow_add_one {Δ N : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 1 < p - q) :
    SatisfiesA2 Δ N (fun k : ℕ ↦ (k : ℝ) ^ p + 1) (fun k : ℕ ↦ (k : ℝ) ^ q + 1) := by
  refine satisfiesA2_of_memPGe_memPLe (memPGe_rpow_add_one hp) (memPLe_rpow_add_one hq)
    (shiftBounded_rpow_add_one hq N) ?_
  have hp_base : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (p - q)) :=
    Real.summable_one_div_nat_rpow.mpr hpq
  have hshift : Summable (fun k : ℕ ↦ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ (p - q))) :=
    ((summable_nat_add_iff 1).mpr hp_base).mul_left 2
  rw [← summable_nat_add_iff 1]
  refine hshift.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hnum : ((k + 1 : ℕ) : ℝ) ^ q + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ q := by
    linarith [Real.one_le_rpow hk_ge hq]
  have hden : ((k + 1 : ℕ) : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ p + 1 := by linarith
  have hsub : ((k + 1 : ℕ) : ℝ) ^ q / ((k + 1 : ℕ) : ℝ) ^ p =
      1 / ((k + 1 : ℕ) : ℝ) ^ (p - q) := by
    rw [← Real.rpow_sub hk_pos, one_div, ← Real.rpow_neg hk_pos.le]; congr 1; ring
  calc
    (((k + 1 : ℕ) : ℝ) ^ q + 1) / (((k + 1 : ℕ) : ℝ) ^ p + 1)
      ≤ (2 * ((k + 1 : ℕ) : ℝ) ^ q) / ((k + 1 : ℕ) : ℝ) ^ p :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * (((k + 1 : ℕ) : ℝ) ^ q / ((k + 1 : ℕ) : ℝ) ^ p) := by ring
    _ = 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ (p - q)) := by rw [hsub]

/-- Any polynomial `P : Polynomial ℝ` that is strictly positive on `ℕ` is uniformly comparable on
all of `ℕ` to `k ↦ (k : ℝ) ^ P.natDegree + 1`. -/
theorem poly_pos_nat_equiv {P : Polynomial ℝ} (hP : ∀ k : ℕ, 0 < P.eval (k : ℝ)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ,
      c₁ * ((k : ℝ) ^ (P.natDegree : ℝ) + 1) ≤ P.eval (k : ℝ) ∧
        P.eval (k : ℝ) ≤ c₂ * ((k : ℝ) ^ (P.natDegree : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg_pos
  · let c := P.coeff 0
    have hPeq : P = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hcpos : 0 < c := by simpa [hPeq] using hP 0
    refine ⟨c / 2, by positivity, c / 2, by positivity, fun k ↦ ?_⟩
    rw [hdeg0, hPeq, Polynomial.eval_C, Nat.cast_zero, Real.rpow_zero]
    constructor <;> linarith
  · have hPne : P ≠ 0 := fun h0 ↦ by
      have h0p := hP 0
      rw [h0, Polynomial.eval_zero] at h0p
      exact lt_irrefl 0 h0p
    have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    let M : ℝ := ∑ i ∈ Finset.range P.natDegree, |P.coeff i|
    have hrem : ∀ k : ℕ, 1 ≤ k →
        |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
          M * (k : ℝ) ^ (P.natDegree - 1) := fun k hk ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
        add_sub_cancel_right]
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc
        |∑ i ∈ Finset.range P.natDegree, P.coeff i * (k : ℝ) ^ i|
          ≤ ∑ i ∈ Finset.range P.natDegree, |P.coeff i * (k : ℝ) ^ i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range P.natDegree, |P.coeff i| * (k : ℝ) ^ i :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [abs_mul, abs_of_nonneg (a := (k : ℝ) ^ i) (pow_nonneg (Nat.cast_nonneg k) i)]
        _ ≤ ∑ i ∈ Finset.range P.natDegree, |P.coeff i| * (k : ℝ) ^ (P.natDegree - 1) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hk_ge (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)
        _ = M * (k : ℝ) ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    let K : ℕ := max 1 (Nat.ceil (2 * M / |P.leadingCoeff|) + 1)
    have hK_ge1 : 1 ≤ K := le_max_left _ _
    have hK_gt : 2 * M / |P.leadingCoeff| < (K : ℝ) := by
      have h1 : 2 * M / |P.leadingCoeff| ≤ (Nat.ceil (2 * M / |P.leadingCoeff|) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (2 * M / |P.leadingCoeff|) : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast le_max_right 1 (Nat.ceil (2 * M / |P.leadingCoeff|) + 1)
      linarith
    have hrem_K : ∀ k : ℕ, K ≤ k →
        |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
          (|P.leadingCoeff| / 2) * (k : ℝ) ^ P.natDegree := fun k hk ↦ by
      have hM_le : M ≤ (|P.leadingCoeff| / 2) * (k : ℝ) := by
        have hmul := (div_lt_iff₀ (abs_pos.mpr hlead_ne)).mp
          (hK_gt.trans_le (by exact_mod_cast hk : (K : ℝ) ≤ (k : ℝ)))
        linarith
      have hpow_eq : (k : ℝ) ^ P.natDegree = (k : ℝ) * (k : ℝ) ^ (P.natDegree - 1) := by
        have hsub : P.natDegree = (P.natDegree - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ']
      calc
        |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree|
          ≤ M * (k : ℝ) ^ (P.natDegree - 1) := hrem k (hK_ge1.trans hk)
        _ ≤ ((|P.leadingCoeff| / 2) * (k : ℝ)) * (k : ℝ) ^ (P.natDegree - 1) :=
            mul_le_mul_of_nonneg_right hM_le (pow_nonneg (Nat.cast_nonneg k) _)
        _ = (|P.leadingCoeff| / 2) * (k : ℝ) ^ P.natDegree := by rw [hpow_eq]; ring
    have hlead_pos : 0 < P.leadingCoeff := by
      by_contra hle
      have hneg : P.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hle) hlead_ne
      have hK_pos : 0 < (K : ℝ) ^ P.natDegree := pow_pos (by exact_mod_cast hK_ge1) _
      have hbd := abs_le.mp (hrem_K K le_rfl)
      rw [abs_of_neg hneg] at hbd
      exact absurd (hP K) (not_lt.mpr (by nlinarith : P.eval (K : ℝ) < 0).le)
    have htail : ∀ k : ℕ, K ≤ k →
        (P.leadingCoeff / 4) * ((k : ℝ) ^ (P.natDegree : ℝ) + 1) ≤ P.eval (k : ℝ) ∧
          P.eval (k : ℝ) ≤ (3 * P.leadingCoeff / 2) * ((k : ℝ) ^ (P.natDegree : ℝ) + 1) := by
      intro k hk
      have hbd := abs_le.mp (hrem_K k hk)
      rw [abs_of_pos hlead_pos] at hbd
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK_ge1.trans hk
      have hpow_ge : (1 : ℝ) ≤ (k : ℝ) ^ P.natDegree := one_le_pow₀ hk_ge
      rw [Real.rpow_natCast]
      constructor <;> nlinarith
    let r : ℕ → ℝ := fun k ↦ P.eval (k : ℝ) / ((k : ℝ) ^ (P.natDegree : ℝ) + 1)
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ div_pos (hP k) (by positivity)
    have hne_range : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK_ge1⟩
    let m₀ : ℝ := (Finset.range K).inf' hne_range r
    let M₀ : ℝ := (Finset.range K).sup' hne_range r
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hne_range).mpr fun k _ ↦ hr_pos k
    have hM₀_pos : 0 < M₀ := (hr_pos 0).trans_le (Finset.le_sup' r (Finset.mem_range.mpr hK_ge1))
    refine ⟨min m₀ (P.leadingCoeff / 4), lt_min hm₀_pos (by positivity),
      max M₀ (3 * P.leadingCoeff / 2), lt_max_iff.mpr (Or.inl hM₀_pos), fun k ↦ ?_⟩
    by_cases hk : k < K
    · have hkmem := Finset.mem_range.mpr hk
      have hden : 0 < (k : ℝ) ^ (P.natDegree : ℝ) + 1 := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hden.le).trans
          ((le_div_iff₀ hden).mp (Finset.inf'_le r hkmem)),
        ((div_le_iff₀ hden).mp (Finset.le_sup' r hkmem)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le)⟩
    · obtain ⟨hl, hu⟩ := htail k (not_lt.mp hk)
      have hden : 0 ≤ (k : ℝ) ^ (P.natDegree : ℝ) + 1 := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hden).trans hl,
        hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hden)⟩

theorem memPLe_polynomial_of_pos {P : Polynomial ℝ} (hP : ∀ k : ℕ, 0 < P.eval (k : ℝ)) :
    MemPLe (fun k : ℕ ↦ P.eval (k : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := poly_pos_nat_equiv hP
  exact memPLe_of_equiv (memPLe_rpow_add_one (Nat.cast_nonneg _)) hc₁ hc₂ h

theorem memPGe_polynomial_of_pos {P : Polynomial ℝ} (hP : ∀ k : ℕ, 0 < P.eval (k : ℝ)) :
    MemPGe (fun k : ℕ ↦ P.eval (k : ℝ)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := poly_pos_nat_equiv hP
  exact memPGe_of_equiv (memPGe_rpow_add_one (Nat.cast_nonneg _)) hc₁ hc₂ h

theorem shiftBounded_polynomial_of_pos {P : Polynomial ℝ} (hP : ∀ k : ℕ, 0 < P.eval (k : ℝ))
    (N : ℕ) : ShiftBounded (fun k : ℕ ↦ P.eval (k : ℝ)) N := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := poly_pos_nat_equiv hP
  exact shiftBounded_of_equiv (shiftBounded_rpow_add_one (Nat.cast_nonneg _) N) hc₁ hc₂ h

/-- **Proposition 4.4(b)** (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1019) for general
positive polynomials on `ℕ`: if `P, Q : Polynomial ℝ` are strictly positive on `ℕ` and
`Q.natDegree + 1 < P.natDegree`, then `(P, Q)` satisfies `(4.5)` (`SatisfiesA2`). -/
theorem satisfiesA2_polynomial_of_pos {Δ N : ℕ} {P Q : Polynomial ℝ}
    (hP : ∀ k : ℕ, 0 < P.eval (k : ℝ)) (hQ : ∀ k : ℕ, 0 < Q.eval (k : ℝ))
    (hdeg : Q.natDegree + 1 < P.natDegree) :
    SatisfiesA2 Δ N (fun k : ℕ ↦ P.eval (k : ℝ)) (fun k : ℕ ↦ Q.eval (k : ℝ)) := by
  obtain ⟨c₁, hc₁, _, _, hPeq⟩ := poly_pos_nat_equiv hP
  obtain ⟨_, _, d₂, hd₂, hQeq⟩ := poly_pos_nat_equiv hQ
  have hpq : (1 : ℝ) < (P.natDegree : ℝ) - (Q.natDegree : ℝ) := by
    have : (Q.natDegree : ℝ) + 1 < (P.natDegree : ℝ) := by exact_mod_cast hdeg
    linarith
  exact satisfiesA2_of_le (fun _ ↦ by positivity) (fun _ ↦ by positivity) hP hQ hc₁ hd₂
    (fun k ↦ (hPeq k).1) (fun k ↦ (hQeq k).2)
    (satisfiesA2_rpow_add_one (Nat.cast_nonneg _) (Nat.cast_nonneg _) hpq)

/-- Companion equivalence between `nczrCreateWeight p` and `k ↦ k^p + 1` for `0 ≤ p`, yielding
`MemPLe`, `MemPGe`, `ShiftBounded`, and `SatisfiesA2` for `nczrCreateWeight`. -/
theorem nczrCreateWeight_rpow_add_one_equiv {p : ℝ} (hp : 0 ≤ p) (k : ℕ) :
    (1 / 2 : ℝ) * ((k : ℝ) ^ p + 1) ≤ nczrCreateWeight p k ∧
      nczrCreateWeight p k ≤ 1 * ((k : ℝ) ^ p + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [nczrCreateWeight_zero]
    have h0 : (0 : ℝ) ^ p ≤ 1 := by
      rcases eq_or_lt_of_le hp with rfl | hp'
      · simp
      · simp [Real.zero_rpow hp'.ne']
    have hnn : 0 ≤ (0 : ℝ) ^ p := Real.rpow_nonneg le_rfl p
    simp only [CharP.cast_eq_zero, one_mul]
    constructor <;> linarith
  · rw [nczrCreateWeight_of_pos p hk]
    have hk_pow : (1 : ℝ) ≤ (k : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hk) hp
    constructor <;> linarith

theorem memPLe_nczrCreateWeight {p : ℝ} (hp : 0 ≤ p) : MemPLe (nczrCreateWeight p) :=
  memPLe_of_equiv (memPLe_rpow_add_one hp) (by norm_num) zero_lt_one
    (nczrCreateWeight_rpow_add_one_equiv hp)

theorem memPGe_nczrCreateWeight {p : ℝ} (hp : 0 ≤ p) : MemPGe (nczrCreateWeight p) :=
  memPGe_of_equiv (memPGe_rpow_add_one hp) (by norm_num) zero_lt_one
    (nczrCreateWeight_rpow_add_one_equiv hp)

theorem shiftBounded_nczrCreateWeight {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ShiftBounded (nczrCreateWeight p) N :=
  shiftBounded_of_equiv (shiftBounded_rpow_add_one hp N) (by norm_num) zero_lt_one
    (nczrCreateWeight_rpow_add_one_equiv hp)

theorem satisfiesA2_nczrCreateWeight {Δ N : ℕ} {p q : ℝ} (hpq : 1 + max q 0 < p) :
    SatisfiesA2 Δ N (nczrCreateWeight p) (nczrCreateWeight q) := by
  have hp1 : 1 < p := by linarith [le_max_right q 0]
  have hp0 : 0 ≤ p := by linarith
  rcases le_or_gt q 0 with hq_le | hq_pos
  · have hsum_w1 : Summable (fun k : ℕ ↦ (nczrCreateWeight p k)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp1)
      refine hs.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (nczrCreateWeight_pos p _).le) fun k ↦ ?_
      rw [nczrCreateWeight_of_pos p (Nat.succ_pos k), one_div]
    have hanti : Antitone (nczrCreateWeight q) := fun m n hmn ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact le_rfl
        · rw [nczrCreateWeight_zero, nczrCreateWeight_of_pos q hn]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) hq_le
      · rw [nczrCreateWeight_of_pos q hm, nczrCreateWeight_of_pos q (lt_of_lt_of_le hm hmn)]
        exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn) hq_le
    exact satisfiesA2_of_summable_inv_of_antitone
      (nczrCreateWeight_pos p) (nczrCreateWeight_pos q) hsum_w1 hanti
  · have hpq' : 1 < p - q := by linarith [le_max_left q 0]
    exact satisfiesA2_of_le (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (nczrCreateWeight_pos p) (nczrCreateWeight_pos q) (by norm_num) zero_lt_one
      (fun k ↦ (nczrCreateWeight_rpow_add_one_equiv hp0 k).1)
      (fun k ↦ (nczrCreateWeight_rpow_add_one_equiv hq_pos.le k).2)
      (satisfiesA2_rpow_add_one hp0 hq_pos.le hpq')

/-! ### Proposition 4.4(c): Log-Polynomial Weights -/

/-- Truncated logarithm $\log^+ k = \max(\log k, 1)$ (`ER_Polynomial_Reinforcement_RW-R2.tex`,
line 1020). -/
noncomputable def logPlus (k : ℕ) : ℝ :=
  max (Real.log (k : ℝ)) 1

theorem logPlus_def (k : ℕ) : logPlus k = max (Real.log (k : ℝ)) 1 := by rfl

@[simp]
theorem logPlus_apply (k : ℕ) : logPlus k = max (Real.log (k : ℝ)) 1 := by rfl

theorem one_le_logPlus (k : ℕ) : 1 ≤ logPlus k := le_max_right _ _

theorem logPlus_pos (k : ℕ) : 0 < logPlus k := zero_lt_one.trans_le (one_le_logPlus k)

theorem logPlus_monotone : Monotone logPlus := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [logPlus_apply]
  · rw [logPlus_apply, logPlus_apply]
    exact max_le_max (Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)) le_rfl

private theorem logPlus_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    logPlus (a * b) ≤ (logPlus a + 1) * logPlus b := by
  rw [logPlus_apply]
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le (by linarith [one_le_logPlus a])
    (one_le_logPlus b))
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    Real.log ((a * b : ℕ) : ℝ)
      = Real.log ((a : ℝ) * (b : ℝ)) := by push_cast; rfl
    _ = Real.log (a : ℝ) + Real.log (b : ℝ) := Real.log_mul ha_pos.ne' hb_pos.ne'
    _ ≤ logPlus a + logPlus b := add_le_add (le_max_left _ _) (le_max_left _ _)
    _ ≤ logPlus a * logPlus b + 1 * logPlus b :=
        add_le_add (le_mul_of_one_le_right (logPlus_pos a).le (one_le_logPlus b))
          (le_of_eq (one_mul _).symm)
    _ = (logPlus a + 1) * logPlus b := by ring

private theorem nat_lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; omega

private theorem summable_bertrand_of_one_lt {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ s)) := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ s)
  have hf_nn : ∀ n : ℕ, 0 ≤ f (n + 2) := fun n ↦ by
    have hgt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 2 by omega)
    have hlog := Real.log_pos hgt
    dsimp only [f]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdyadic : ∀ k : ℕ, 1 ≤ k →
      ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m ≤ ((Real.log 2) ^ s)⁻¹ * (1 / (k : ℝ) ^ s) := by
    intro k hk
    have hterm : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        f m ≤ 1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2) ^ s) := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have h2k_ge : (2 : ℕ) ≤ 2 ^ k := by
        calc
          2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2k_ge.trans hm.1
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hlog_ge : (k : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
        rw [← Real.log_pow 2 k]
        exact Real.log_le_log h2k_pos (by exact_mod_cast hm.1)
      have hlog_m : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hrpow_ge : ((k : ℝ) * Real.log 2) ^ s ≤ (Real.log (m : ℝ)) ^ s :=
        Real.rpow_le_rpow (by positivity) hlog_ge (by linarith)
      have hm_ge : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hden_le := mul_le_mul hm_ge hrpow_ge (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) hden_le
    calc
      ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m
        ≤ ∑ _ ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2) ^ s) := Finset.sum_le_sum hterm
      _ = (2 ^ k : ℝ) * (1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2) ^ s)) := by
          have hcard : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
            rw [Nat.card_Ico, pow_succ']; omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
      _ = ((Real.log 2) ^ s)⁻¹ * (1 / (k : ℝ) ^ s) := by
          rw [Real.mul_rpow (Nat.cast_nonneg k) hlog2.le]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          field_simp [h2k]
  have hpser := Real.summable_one_div_nat_rpow.mpr hs
  have hf_sum : Summable (fun n : ℕ ↦ f (n + 2)) := by
    refine summable_of_sum_range_le
      (c := ((Real.log 2) ^ s)⁻¹ * ∑' k : ℕ, 1 / (k : ℝ) ^ s) hf_nn fun M ↦ ?_
    let K : ℕ := M + 2
    have hshift_eq : ∑ n ∈ Finset.range M, f (n + 2) = ∑ m ∈ Finset.Ico 2 (M + 2), f m := by
      refine Finset.sum_bij (fun n _ ↦ n + 2) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Ico]; omega
      · intro _ _ _ _ heq; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hpart_ico : ∀ m, (∑ k ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f j) =
        ∑ j ∈ Finset.Ico (2 ^ 1) (2 ^ (max 1 m)), f j := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
        · simp
        · have hsplit : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
            ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih, max_eq_right hm,
            max_eq_right (by omega : 1 ≤ m + 1), add_comm,
            Finset.sum_Ico_consecutive f (Nat.pow_le_pow_right (by norm_num) hm)
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))]
    calc
      ∑ n ∈ Finset.range M, f (n + 2)
        = ∑ m ∈ Finset.Ico 2 (M + 2), f m := hshift_eq
      _ ≤ ∑ m ∈ Finset.Ico (2 ^ 1) (2 ^ K), f m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico (by norm_num) (nat_lt_two_pow K).le) fun m hm _ ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hgt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
          have hlog := Real.log_pos hgt
          dsimp only [f]; positivity
      _ = ∑ k ∈ Finset.Ico 1 K, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m := by
          rw [hpart_ico K, max_eq_right (by omega : 1 ≤ K)]
      _ ≤ ∑ k ∈ Finset.Ico 1 K, ((Real.log 2) ^ s)⁻¹ * (1 / (k : ℝ) ^ s) :=
          Finset.sum_le_sum fun k hk ↦ hdyadic k (Finset.mem_Ico.mp hk).1
      _ = ((Real.log 2) ^ s)⁻¹ * ∑ k ∈ Finset.Ico 1 K, (1 / (k : ℝ) ^ s) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((Real.log 2) ^ s)⁻¹ * ∑' k : ℕ, 1 / (k : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (hpser.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  simpa [f] using hf_sum

/-- **Proposition 4.4(c)** (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1020--1024): for `0 ≤ p`, `0 ≤ q` with `1 < p - q`, the log-polynomial weights
$W_1(k) = k (\log^+ k)^p + 1$ and $W_2(k) = (\log^+ k)^q$ satisfy `(4.5)` (`SatisfiesA2`). -/
theorem satisfiesA2_mul_logPlus_rpow {Δ N : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 1 < p - q) :
    SatisfiesA2 Δ N (fun k : ℕ ↦ (k : ℝ) * (logPlus k) ^ p + 1)
      (fun k : ℕ ↦ (logPlus k) ^ q) := by
  let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) * (logPlus k) ^ p + 1
  let W₂ : ℕ → ℝ := fun k ↦ (logPlus k) ^ q
  have hW₁ : ∀ k, 0 < W₁ k := fun k ↦ by have := (logPlus_pos k).le; dsimp only [W₁]; positivity
  have hW₂ : ∀ k, 0 < W₂ k := fun k ↦ Real.rpow_pos_of_pos (logPlus_pos k) q
  rw [satisfiesA2_iff_exists_bound hW₁ hW₂]
  have hbert := summable_bertrand_of_one_lt hpq
  have hlogPlus_ser :
      Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q))) := by
    rw [← summable_nat_add_iff 1]
    refine hbert.of_nonneg_of_le
      (fun m ↦ by have := (logPlus_pos (m + 2)).le; positivity) fun m ↦ ?_
    have hgt : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < m + 2 by omega)
    have hlog_pos := Real.log_pos hgt
    have hrpow := Real.rpow_le_rpow hlog_pos.le (le_max_left _ _ : Real.log _ ≤ logPlus (m + 2))
      (by linarith : 0 ≤ p - q)
    have hden : ((m + 2 : ℕ) : ℝ) * (Real.log ((m + 2 : ℕ) : ℝ)) ^ (p - q) ≤
        ((m + 1 + 1 : ℕ) : ℝ) * (logPlus (m + 1 + 1)) ^ (p - q) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hden
  let C₀ : ℝ := (Δ : ℝ) * (logPlus (N + 1) + 1) ^ q * ((Δ : ℝ) * (logPlus Δ + 1) ^ p)
  have hC₀_nn : 0 ≤ C₀ := by
    have := (logPlus_pos (N + 1)).le
    have := (logPlus_pos Δ).le
    dsimp only [C₀]; positivity
  have htsum_nn : 0 ≤ ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q)) :=
    tsum_nonneg fun n ↦ by have := (logPlus_pos (n + 1)).le; positivity
  refine ⟨C₀ * ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q)),
    mul_nonneg hC₀_nn htsum_nn, ?_⟩
  intro d hd₁ hd₂ φ hφ
  have hΔ1 : 1 ≤ Δ := hd₁.trans hd₂
  have hterm : ∀ n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤
      C₀ * (1 / (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q))) := fun n ↦ by
    let F : ℕ := phiPosSum (φ n)
    have hF1 : 1 ≤ F := hφ.one_le_phiPosSum n
    have hFn : n + 1 ≤ F := hφ.add_one_le_phiPosSum n
    have hneg_le : phiNegSum (φ n) ≤ F * (N + 1) :=
      (hφ.phiNegSum_le_phiPosSum_add n).trans (by nlinarith)
    have hq_nn : 0 ≤ (logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q := by
      have := (logPlus_pos (N + 1)).le; have := (logPlus_pos F).le; positivity
    have hnum_nn : 0 ≤ (Δ : ℝ) * (logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q :=
      mul_nonneg (Nat.cast_nonneg Δ) hq_nn |>.trans_eq (mul_assoc _ _ _).symm
    have hum : upsilonMinus W₂ (φ n) ≤
        (Δ : ℝ) * (logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q := by
      rw [upsilonMinus_def]
      calc
        ∑ i : Fin d, (if φ n i ≤ 0 then W₂ (-φ n i).toNat else 0)
          ≤ ∑ _ : Fin d, ((logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs
            · have hi_le : (-φ n i).toNat ≤ phiNegSum (φ n) := by
                rw [phiNegSum_def]
                have := Finset.single_le_sum
                  (f := fun j : Fin d ↦ if φ n j ≤ 0 then (-φ n j).toNat else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                simpa [*] using this
              have hlog_le : logPlus (-φ n i).toNat ≤ (logPlus (N + 1) + 1) * logPlus F :=
                (logPlus_monotone (hi_le.trans hneg_le)).trans
                  (by rw [Nat.mul_comm]; exact logPlus_mul_le (Nat.succ_pos N) hF1)
              calc
                W₂ (-φ n i).toNat = (logPlus (-φ n i).toNat) ^ q := rfl
                _ ≤ ((logPlus (N + 1) + 1) * logPlus F) ^ q :=
                    Real.rpow_le_rpow (logPlus_pos _).le hlog_le hq
                _ = (logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q :=
                    Real.mul_rpow (by linarith [one_le_logPlus (N + 1)]) (logPlus_pos F).le
            · exact hq_nn
        _ = (d : ℝ) * ((logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q) := by simp
        _ ≤ (Δ : ℝ) * (logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd₂) hq_nn
    obtain ⟨i₀, hi₀_pos, hFm⟩ := exists_coord_le_phiPosSum hφ n
    have hm1 : 1 ≤ (φ n i₀).toNat := by omega
    have hFmΔ : F ≤ Δ * (φ n i₀).toNat := hFm.trans (Nat.mul_le_mul_right _ hd₂)
    have hFlog : logPlus F ≤ (logPlus Δ + 1) * logPlus (φ n i₀).toNat :=
      (logPlus_monotone hFmΔ).trans (logPlus_mul_le hΔ1 hm1)
    have hΔlp_nn : 0 ≤ (logPlus Δ + 1) ^ p :=
      Real.rpow_nonneg (by linarith [one_le_logPlus Δ]) p
    have hmlp_nn : 0 ≤ (logPlus (φ n i₀).toNat) ^ p := Real.rpow_nonneg (logPlus_pos _).le p
    have hp_Δ : 0 < (Δ : ℝ) * (logPlus Δ + 1) ^ p := by
      have h1 : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
      have h2 := (logPlus_pos Δ).le
      positivity
    have hup : (F : ℝ) * (logPlus F) ^ p ≤
        ((Δ : ℝ) * (logPlus Δ + 1) ^ p) * upsilonPlus W₁ (φ n) := by
      have hrpow_F : (logPlus F) ^ p ≤ (logPlus Δ + 1) ^ p * (logPlus (φ n i₀).toNat) ^ p :=
        (Real.rpow_le_rpow (logPlus_pos F).le hFlog hp).trans_eq
          (Real.mul_rpow (by linarith [one_le_logPlus Δ]) (logPlus_pos _).le)
      have hWm_le : W₁ (φ n i₀).toNat ≤ upsilonPlus W₁ (φ n) := by
        rw [upsilonPlus_def]
        have := Finset.single_le_sum
          (f := fun i : Fin d ↦ if 0 < φ n i then W₁ (φ n i).toNat else 0)
          (fun i _ ↦ by split_ifs; exacts [(hW₁ _).le, le_rfl]) (Finset.mem_univ i₀)
        simpa [hi₀_pos] using this
      have hm_le_Wm : ((φ n i₀).toNat : ℝ) * (logPlus (φ n i₀).toNat) ^ p ≤
          upsilonPlus W₁ (φ n) :=
        (by linarith : ((φ n i₀).toNat : ℝ) * (logPlus (φ n i₀).toNat) ^ p ≤
          W₁ (φ n i₀).toNat).trans hWm_le
      calc
        (F : ℝ) * (logPlus F) ^ p
          ≤ ((Δ : ℝ) * ((φ n i₀).toNat : ℝ)) *
              ((logPlus Δ + 1) ^ p * (logPlus (φ n i₀).toNat) ^ p) :=
            mul_le_mul (by exact_mod_cast hFmΔ) hrpow_F (Real.rpow_nonneg (logPlus_pos F).le p)
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = ((Δ : ℝ) * (logPlus Δ + 1) ^ p) *
              (((φ n i₀).toNat : ℝ) * (logPlus (φ n i₀).toNat) ^ p) := by ring
        _ ≤ ((Δ : ℝ) * (logPlus Δ + 1) ^ p) * upsilonPlus W₁ (φ n) :=
            mul_le_mul_of_nonneg_left hm_le_Wm hp_Δ.le
    have hF_pos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF1
    have hFlp_pos : 0 < (F : ℝ) * (logPlus F) ^ p :=
      mul_pos hF_pos (Real.rpow_pos_of_pos (logPlus_pos F) p)
    have hdiv_F : upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤
        C₀ * (1 / ((F : ℝ) * (logPlus F) ^ (p - q))) := by
      have hsub : (logPlus F) ^ q / ((F : ℝ) * (logPlus F) ^ p) =
          1 / ((F : ℝ) * (logPlus F) ^ (p - q)) := by
        rw [Real.rpow_sub (logPlus_pos F)]
        field_simp
      have hup_low : ((F : ℝ) * (logPlus F) ^ p) / ((Δ : ℝ) * (logPlus Δ + 1) ^ p) ≤
          upsilonPlus W₁ (φ n) := (div_le_iff₀ hp_Δ).mpr (by linarith)
      calc
        upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
          ≤ ((Δ : ℝ) * (logPlus (N + 1) + 1) ^ q * (logPlus F) ^ q) /
              (((F : ℝ) * (logPlus F) ^ p) / ((Δ : ℝ) * (logPlus Δ + 1) ^ p)) :=
            div_le_div₀ hnum_nn hum (div_pos hFlp_pos hp_Δ) hup_low
        _ = C₀ * ((logPlus F) ^ q / ((F : ℝ) * (logPlus F) ^ p)) := by
            dsimp only [C₀]; rw [div_div_eq_mul_div]; ring
        _ = C₀ * (1 / ((F : ℝ) * (logPlus F) ^ (p - q))) := by rw [hsub]
    have hmono_den : (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q)) ≤
        (F : ℝ) * (logPlus F) ^ (p - q) :=
      mul_le_mul (by exact_mod_cast hFn)
        (Real.rpow_le_rpow (logPlus_pos _).le (logPlus_monotone hFn) (by linarith))
        (by have := (logPlus_pos (n + 1)).le; positivity) (by positivity)
    have hn_pos : 0 < (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q)) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (logPlus_pos _) _)
    exact hdiv_F.trans
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hn_pos hmono_den) hC₀_nn)
  have hmaj := hlogPlus_ser.const_smul C₀
  have hs := hmaj.of_nonneg_of_le
    (fun n ↦ div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂) (hφ.upsilonPlus_pos hW₁ n).le)
    hterm
  refine ⟨hs, ?_⟩
  calc
    ∑' n, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
      ≤ ∑' n, C₀ * (1 / (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q))) :=
        hs.tsum_le_tsum hterm hmaj
    _ = C₀ * ∑' n, 1 / (((n + 1 : ℕ) : ℝ) * (logPlus (n + 1)) ^ (p - q)) := tsum_mul_left

/-! ### Proposition 4.4(e): Exponential Weights -/

/-- **Proposition 4.4(e)** (`ER_Polynomial_Reinforcement_RW-R2.tex`,
line 1026): if $W_1(k) = e^{\beta k}$ and $0 < W_2(k) \le e^{\alpha k}$ with $\alpha > 0$ and
$\beta > \Delta \alpha$, then `(W₁, W₂)` satisfies `(4.5)` (`SatisfiesA2`). -/
theorem satisfiesA2_exp {Δ N : ℕ} {W₁ W₂ : ℕ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hβ : (Δ : ℝ) * α < β) (hW₁ : ∀ k : ℕ, W₁ k = Real.exp (β * (k : ℝ)))
    (hW₂ : ∀ k : ℕ, 0 < W₂ k ∧ W₂ k ≤ Real.exp (α * (k : ℝ))) :
    SatisfiesA2 Δ N W₁ W₂ := by
  have hW₁_pos : ∀ k, 0 < W₁ k := fun k ↦ by rw [hW₁ k]; exact Real.exp_pos _
  have hW₂_pos : ∀ k, 0 < W₂ k := fun k ↦ (hW₂ k).1
  rw [satisfiesA2_iff_exists_bound hW₁_pos hW₂_pos]
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · exact ⟨0, le_rfl, fun d hd₁ hd₂ ↦ by omega⟩
  · have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
    have hβpos : 0 < β := (mul_pos hΔpos hα).trans hβ
    let δ : ℝ := β / (Δ : ℝ) - α
    have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hΔpos).mpr (by linarith))
    let r : ℝ := Real.exp (-δ)
    have hgeom : Summable (fun n : ℕ ↦ r ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos (-δ)).le (Real.exp_lt_one_iff.mpr (by linarith))
    let B : ℝ := (Δ : ℝ) * Real.exp (α * (N : ℝ)) * ∑' n : ℕ, r ^ n
    refine ⟨B, by positivity, fun d _ hd₂ φ hφ ↦ ?_⟩
    have hterm : ∀ n : ℕ, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n) ≤
        (Δ : ℝ) * Real.exp (α * (N : ℝ)) * r ^ n := fun n ↦ by
      let F : ℕ := phiPosSum (φ n)
      have hum : upsilonMinus W₂ (φ n) ≤
          (Δ : ℝ) * Real.exp (α * (N : ℝ)) * Real.exp (α * (F : ℝ)) := by
        rw [upsilonMinus_def]
        calc
          ∑ i : Fin d, (if φ n i ≤ 0 then W₂ (-φ n i).toNat else 0)
            ≤ ∑ _ : Fin d, Real.exp (α * ((F : ℝ) + (N : ℝ))) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              split_ifs
              · have hi_le : (-φ n i).toNat ≤ phiNegSum (φ n) := by
                  rw [phiNegSum_def]
                  have := Finset.single_le_sum
                    (f := fun j : Fin d ↦ if φ n j ≤ 0 then (-φ n j).toNat else 0)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                  simpa [*] using this
                have hcast : ((-φ n i).toNat : ℝ) ≤ (F : ℝ) + (N : ℝ) := by
                  exact_mod_cast hi_le.trans (hφ.phiNegSum_le_phiPosSum_add n)
                exact (hW₂ _).2.trans
                  (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hcast hα.le))
              · positivity
          _ = (d : ℝ) * Real.exp (α * ((F : ℝ) + (N : ℝ))) := by simp
          _ ≤ (Δ : ℝ) * Real.exp (α * ((F : ℝ) + (N : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hd₂) (Real.exp_pos _).le
          _ = (Δ : ℝ) * Real.exp (α * (N : ℝ)) * Real.exp (α * (F : ℝ)) := by
              rw [mul_add, Real.exp_add]; ring
      obtain ⟨i₀, hi₀_pos, hFm⟩ := exists_coord_le_phiPosSum hφ n
      have hFmΔ : F ≤ (φ n i₀).toNat * Δ :=
        (hFm.trans (Nat.mul_le_mul_right _ hd₂)).trans_eq (Nat.mul_comm _ _)
      have hup : Real.exp ((β / (Δ : ℝ)) * (F : ℝ)) ≤ upsilonPlus W₁ (φ n) := by
        have hexp : Real.exp ((β / (Δ : ℝ)) * (F : ℝ)) ≤ W₁ (φ n i₀).toNat := by
          rw [hW₁]
          apply Real.exp_le_exp_of_le
          have hFm' : (F : ℝ) / (Δ : ℝ) ≤ ((φ n i₀).toNat : ℝ) :=
            (div_le_iff₀ hΔpos).mpr (by exact_mod_cast hFmΔ)
          calc
            (β / (Δ : ℝ)) * (F : ℝ) = β * ((F : ℝ) / (Δ : ℝ)) := by ring
            _ ≤ β * ((φ n i₀).toNat : ℝ) := mul_le_mul_of_nonneg_left hFm' hβpos.le
        have hmem : W₁ (φ n i₀).toNat ≤ upsilonPlus W₁ (φ n) := by
          rw [upsilonPlus_def]
          have := Finset.single_le_sum
            (f := fun i : Fin d ↦ if 0 < φ n i then W₁ (φ n i).toNat else 0)
            (fun i _ ↦ by split_ifs; exacts [(hW₁_pos _).le, le_rfl]) (Finset.mem_univ i₀)
          simpa [hi₀_pos] using this
        exact hexp.trans hmem
      have hr_pow : Real.exp (-(δ * (F : ℝ))) ≤ r ^ n := by
        have hFn : (n : ℝ) ≤ (F : ℝ) :=
          by exact_mod_cast (Nat.le_succ n).trans (hφ.add_one_le_phiPosSum n)
        have heq_r : r ^ n = Real.exp (-(δ * (n : ℝ))) := by
          dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [heq_r]
        exact Real.exp_le_exp_of_le (neg_le_neg (mul_le_mul_of_nonneg_left hFn hδ.le))
      calc
        upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
          ≤ ((Δ : ℝ) * Real.exp (α * (N : ℝ)) * Real.exp (α * (F : ℝ))) /
              Real.exp ((β / (Δ : ℝ)) * (F : ℝ)) :=
            div_le_div₀ (by positivity) hum (Real.exp_pos _) hup
        _ = (Δ : ℝ) * Real.exp (α * (N : ℝ)) *
              (Real.exp (α * (F : ℝ)) / Real.exp ((β / (Δ : ℝ)) * (F : ℝ))) := by ring
        _ = (Δ : ℝ) * Real.exp (α * (N : ℝ)) * Real.exp (-(δ * (F : ℝ))) := by
            rw [← Real.exp_sub]; congr 2; dsimp only [δ]; ring
        _ ≤ (Δ : ℝ) * Real.exp (α * (N : ℝ)) * r ^ n :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
    have hmaj := hgeom.const_smul ((Δ : ℝ) * Real.exp (α * (N : ℝ)))
    have hs := hmaj.of_nonneg_of_le
      (fun n ↦ div_nonneg (IsPhiSeq.upsilonMinus_nonneg (φ n) hW₂_pos)
        (hφ.upsilonPlus_pos hW₁_pos n).le)
      hterm
    refine ⟨hs, ?_⟩
    calc
      ∑' n, upsilonMinus W₂ (φ n) / upsilonPlus W₁ (φ n)
        ≤ ∑' n, (Δ : ℝ) * Real.exp (α * (N : ℝ)) * r ^ n := hs.tsum_le_tsum hterm hmaj
      _ = B := tsum_mul_left

end Papers.arxiv_2105_00880
