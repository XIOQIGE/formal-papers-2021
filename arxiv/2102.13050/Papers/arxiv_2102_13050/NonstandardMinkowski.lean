module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13050.DyadicCubes
public import Papers.arxiv_2102_13050.UltrafilterLimits

/-!
# Nonstandard Minkowski Dimension and Product-Summability

Formalizes Section 3.2 of Machiel van Frankenhuijsen and Clayton Moore Williams, *The Fractal
Dimension of Product Sets* (arXiv:2102.13050v2): the nonstandard Minkowski dimension via dyadic
covering ratios and ultrafilter function limits (lines 378–386), exact product-summability across
Euclidean Cartesian products (lines 387–400, proved for all ultrafilters `Q : Ultrafilter ℕ`
as well as the free-ultrafilter specialization), and agreement with standard, lower, and upper
Minkowski dimensions (lines 397–398).

Supplementary geometric invariance and shift/scale-dependence results retained from
`arXiv:2102.13050v1` live in `Papers.«arxiv-2102.13050».NonstandardMinkowskiInvariance` and
`Papers.«arxiv-2102.13050».NonstandardMinkowskiCounterexamples`.

## Main declarations

* `nonstdMinkowskiDim`, `nonstdMinkowskiDim_def`, `nonstdMinkowskiDim_empty`,
  `exists_bound_dyadicLogRatio`
* `nonstdMinkowskiDim_eq_nonstdFunLimit_minkowskiLogRatio`,
  `lowerMinkowskiDim_le_nonstdMinkowskiDim`,
  `nonstdMinkowskiDim_le_upperMinkowskiDim`,
  `HasMinkowskiDim.nonstdMinkowskiDim_eq`,
  `HasMinkowskiDim.nonstdMinkowskiDim_eq_minkowskiDim`,
  `nonstdMinkowskiDim_nonneg`, `nonstdMinkowskiDim_le_euclidean`,
  `nonstdMinkowskiDim_unitInterval_euclidean`
* `nonstdMinkowskiDim_euclideanProdSet`, `nonstdMinkowskiDim_euclideanProdSet_of_ultrafilter`,
  `isProductSummable_nonstdMinkowskiDim`, `not_isProductSummableAll_nonstdMinkowskiDim`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 3.2, Definition `\label{nonstd mink dim}` (lines 378–386) and agreement remark
    (lines 397–398): `nonstdMinkowskiDim`, `nonstdMinkowskiDim_def`,
    `nonstdMinkowskiDim_empty`, `exists_bound_dyadicLogRatio`,
    `nonstdMinkowskiDim_eq_nonstdFunLimit_minkowskiLogRatio`,
    `lowerMinkowskiDim_le_nonstdMinkowskiDim`, `nonstdMinkowskiDim_le_upperMinkowskiDim`,
    `HasMinkowskiDim.nonstdMinkowskiDim_eq`,
    `HasMinkowskiDim.nonstdMinkowskiDim_eq_minkowskiDim`,
    `nonstdMinkowskiDim_nonneg`, `nonstdMinkowskiDim_le_euclidean`,
    `nonstdMinkowskiDim_unitInterval_euclidean`
  - Section 3.2, Theorem `\label{nonstdmink product summable}` (lines 387–400):
    `nonstdMinkowskiDim_euclideanProdSet_of_ultrafilter`,
    `nonstdMinkowskiDim_euclideanProdSet`, `isProductSummable_nonstdMinkowskiDim`,
    `not_isProductSummableAll_nonstdMinkowskiDim`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped NNReal Topology

/-! ### Definition and Boundedness of the Dyadic Log Ratio -/

section DefinitionAndBounds

/-- The nonstandard Minkowski dimension of `A ⊆ EuclideanSpace ℝ (Fin k)` relative to an
ultrafilter `Q` on `ℕ` and a scale sequence `ε : ℕ → ℝ`, defined as the nonstandard function limit
`nonstdFunLimit Q ε (dyadicLogRatio A)`. -/
noncomputable def nonstdMinkowskiDim (Q : Ultrafilter ℕ) (ε : ℕ → ℝ) {k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin k))) : ℝ :=
  nonstdFunLimit Q ε (dyadicLogRatio A)

/-- Definitional unfolding of `nonstdMinkowskiDim`. -/
theorem nonstdMinkowskiDim_def (Q : Ultrafilter ℕ) (ε : ℕ → ℝ) {k : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin k))) :
    nonstdMinkowskiDim Q ε A = nonstdFunLimit Q ε (dyadicLogRatio A) :=
  rfl

@[simp]
theorem nonstdMinkowskiDim_empty (Q : Ultrafilter ℕ) (ε : ℕ → ℝ) {k : ℕ} :
    nonstdMinkowskiDim Q ε (∅ : Set (EuclideanSpace ℝ (Fin k))) = 0 := by
  have hzero : (fun n ↦ dyadicLogRatio (∅ : Set (EuclideanSpace ℝ (Fin k))) (ε n)) =
      fun _ ↦ (0 : ℝ) := by
    ext n
    rw [dyadicLogRatio_def, dyadicCoverNumber_empty, Nat.cast_zero, Real.log_zero, zero_div]
  rw [nonstdMinkowskiDim_def, nonstdFunLimit_def, hzero]
  exact tendsto_const_nhds.limUnder_eq

private lemma log_natCast_nonneg_aux (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

private lemma log_natCast_mono_aux {m n : ℕ} (h : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using log_natCast_nonneg_aux n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

private lemma log_one_div_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < Real.log (1 / r) := by
  rw [one_div, Real.log_inv]
  exact neg_pos.mpr (Real.log_neg hr0 hr1)

private lemma tendsto_const_div_log_one_div (C : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ C / Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Filter.Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [one_div, Real.log_inv] using tendsto_const_nhds.div_atTop hneg

/-- For every bounded subset `A ⊆ EuclideanSpace ℝ (Fin k)`, `dyadicLogRatio A` is
nonnegative and uniformly bounded above on `Set.Ioo (0 : ℝ) (1 / 2)`. -/
theorem exists_bound_dyadicLogRatio {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) :
    ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ dyadicLogRatio A r ∧ dyadicLogRatio A r ≤ M := by
  obtain ⟨M₀, hM₀⟩ := exists_bound_minkowskiLogRatio_euclidean hA
  let C : ℝ := ((4 ^ k : ℕ) : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hC_ge1 : 1 ≤ C := by dsimp [C]; exact_mod_cast Nat.one_le_pow k 4 (by positivity)
  have hM₀_nonneg : 0 ≤ M₀ := by
    have hmem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num
    exact (hM₀ (1 / 4) hmem).1.trans (hM₀ (1 / 4) hmem).2
  refine ⟨Real.log C / Real.log 2 + M₀, fun r hr ↦ ?_⟩
  have hr1 : r < 1 := hr.2.trans (by norm_num)
  have hlog_pos : 0 < Real.log (1 / r) := log_one_div_pos hr.1 hr1
  have hlog2_le : Real.log 2 ≤ Real.log (1 / r) :=
    Real.log_le_log two_pos ((le_one_div two_pos hr.1).mpr hr.2.le)
  have hnonneg : 0 ≤ dyadicLogRatio A r := by
    rw [dyadicLogRatio_def]
    exact div_nonneg (log_natCast_nonneg_aux _) hlog_pos.le
  refine ⟨hnonneg, ?_⟩
  rcases Nat.eq_zero_or_pos (dyadicCoverNumber A r) with hdy0 | hdy_pos
  · rw [dyadicLogRatio_def, hdy0, Nat.cast_zero, Real.log_zero, zero_div]
    exact add_nonneg (div_nonneg (Real.log_nonneg hC_ge1) (Real.log_pos one_lt_two).le) hM₀_nonneg
  · have hcov_le : dyadicCoverNumber A r ≤ 4 ^ k * ballCoverNumber A r := calc
      dyadicCoverNumber A r ≤ 2 ^ k * cubeCoverNumber A r :=
        dyadicCoverNumber_le_two_pow_mul_cubeCoverNumber hA hr.1
      _ ≤ 2 ^ k * (2 ^ k * ballCoverNumber A r) :=
        Nat.mul_le_mul_left (2 ^ k) (cubeCoverNumber_le_two_pow_mul_ballCoverNumber hA hr.1)
      _ = 4 ^ k * ballCoverNumber A r := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    have hball_pos : 0 < ballCoverNumber A r := by
      by_contra hball0
      have h0 : ballCoverNumber A r = 0 := Nat.eq_zero_of_not_pos hball0
      rw [h0, mul_zero] at hcov_le
      omega
    have hcast_le : (dyadicCoverNumber A r : ℝ) ≤ C * (ballCoverNumber A r : ℝ) := by
      dsimp [C]; exact_mod_cast hcov_le
    have hlog_le : Real.log (dyadicCoverNumber A r : ℝ) ≤
        Real.log C + Real.log (ballCoverNumber A r : ℝ) := by
      calc Real.log (dyadicCoverNumber A r : ℝ)
        _ ≤ Real.log (C * (ballCoverNumber A r : ℝ)) :=
          Real.log_le_log (by exact_mod_cast hdy_pos) hcast_le
        _ = Real.log C + Real.log (ballCoverNumber A r : ℝ) :=
          Real.log_mul hC_pos.ne' (by exact_mod_cast hball_pos.ne')
    calc dyadicLogRatio A r
      _ ≤ (Real.log C + Real.log (ballCoverNumber A r : ℝ)) / Real.log (1 / r) := by
        rw [dyadicLogRatio_def]
        exact div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = Real.log C / Real.log (1 / r) + minkowskiLogRatio A r := by
        rw [add_div, minkowskiLogRatio_def]
      _ ≤ Real.log C / Real.log 2 + M₀ :=
        add_le_add (div_le_div_of_nonneg_left (Real.log_nonneg hC_ge1)
          (Real.log_pos one_lt_two) hlog2_le) (hM₀ r hr).2

private lemma eventually_mem_Ioo_half {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    ∀ᶠ n in (Q : Filter ℕ), ε n ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hlt : ∀ᶠ n in (Q : Filter ℕ), ε n < 1 / 2 :=
    (hε_zero.mono_left hQ.le_atTop).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt] with n hn
  exact ⟨hε_pos n, hn⟩

private lemma eventually_bounded_dyadicLogRatio {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |dyadicLogRatio A (ε n)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_dyadicLogRatio hA
  refine ⟨M, ?_⟩
  filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
  rw [abs_of_nonneg (hM (ε n) hn).1]
  exact (hM (ε n) hn).2

private lemma eventually_bounded_minkowskiLogRatio {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |minkowskiLogRatio A (ε n)| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio_euclidean hA
  refine ⟨M, ?_⟩
  filter_upwards [eventually_mem_Ioo_half hQ hε_pos hε_zero] with n hn
  rw [abs_of_nonneg (hM (ε n) hn).1]
  exact (hM (ε n) hn).2

end DefinitionAndBounds

/-! ### Agreement with Standard, Lower, and Upper Minkowski Dimension -/

section AgreementWithMinkowski

/-- Along any free ultrafilter `Q` and positive scale sequence `ε → 0`, `nonstdMinkowskiDim`
agrees with the `Q`-limit of `minkowskiLogRatio` for every bounded `A ⊆ ℝᵏ`. -/
theorem nonstdMinkowskiDim_eq_nonstdFunLimit_minkowskiLogRatio {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε A = nonstdFunLimit Q ε (minkowskiLogRatio A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [nonstdMinkowskiDim_empty, nonstdFunLimit_def]
    have hzero : (fun n ↦ minkowskiLogRatio (∅ : Set (EuclideanSpace ℝ (Fin k))) (ε n)) =
        fun _ ↦ (0 : ℝ) := by
      ext n
      rw [minkowskiLogRatio_def, ballCoverNumber_empty, Nat.cast_zero, Real.log_zero, zero_div]
    rw [hzero]
    exact tendsto_const_nhds.limUnder_eq.symm
  · have hdiff_zero :
        nonstdFunLimit Q ε (fun r ↦ dyadicLogRatio A r - minkowskiLogRatio A r) = 0 :=
      nonstdFunLimit_eq_of_tendsto_nhdsGT hQ hε_pos hε_zero
        (tendsto_dyadicLogRatio_sub_minkowskiLogRatio hA hne)
    have hdiff_bdd : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ),
        |dyadicLogRatio A (ε n) - minkowskiLogRatio A (ε n)| ≤ M := by
      obtain ⟨M₁, hM₁⟩ := eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hA
      obtain ⟨M₂, hM₂⟩ := eventually_bounded_minkowskiLogRatio hQ hε_pos hε_zero hA
      refine ⟨M₁ + M₂, ?_⟩
      filter_upwards [hM₁, hM₂] with n hn₁ hn₂
      exact (abs_sub _ _).trans (add_le_add hn₁ hn₂)
    have hsum : dyadicLogRatio A =
        fun r ↦ (dyadicLogRatio A r - minkowskiLogRatio A r) + minkowskiLogRatio A r := by
      ext r; ring
    rw [nonstdMinkowskiDim_def, hsum,
      nonstdFunLimit_add hdiff_bdd
        (eventually_bounded_minkowskiLogRatio hQ hε_pos hε_zero hA),
      hdiff_zero, zero_add]

/-- Lower Minkowski dimension bounds nonstandard Minkowski dimension from below for every bounded
subset `A ⊆ EuclideanSpace ℝ (Fin k)` along a free ultrafilter `Q` and positive `ε → 0`. -/
theorem lowerMinkowskiDim_le_nonstdMinkowskiDim {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    lowerMinkowskiDim A ≤ nonstdMinkowskiDim Q ε A := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio_euclidean hA
  rw [lowerMinkowskiDim_def, nonstdMinkowskiDim_eq_nonstdFunLimit_minkowskiLogRatio hQ hε_pos
    hε_zero hA]
  refine liminf_le_nonstdFunLimit hQ hε_pos hε_zero ⟨M, 1 / 2, by norm_num, ?_⟩
  intro r hr
  rw [abs_of_nonneg (hM r hr).1]
  exact (hM r hr).2

/-- Upper Minkowski dimension bounds nonstandard Minkowski dimension from above for every bounded
subset `A ⊆ EuclideanSpace ℝ (Fin k)` along a free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_le_upperMinkowskiDim {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε A ≤ upperMinkowskiDim A := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio_euclidean hA
  rw [upperMinkowskiDim_def, nonstdMinkowskiDim_eq_nonstdFunLimit_minkowskiLogRatio hQ hε_pos
    hε_zero hA]
  refine nonstdFunLimit_le_limsup hQ hε_pos hε_zero ⟨M, 1 / 2, by norm_num, ?_⟩
  intro r hr
  rw [abs_of_nonneg (hM r hr).1]
  exact (hM r hr).2

/-- When a bounded subset `A ⊆ EuclideanSpace ℝ (Fin k)` has standard Minkowski dimension `d`, its
nonstandard Minkowski dimension equals `d` for every free ultrafilter `Q` and positive `ε → 0`. -/
theorem HasMinkowskiDim.nonstdMinkowskiDim_eq {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    {d : ℝ} (h : HasMinkowskiDim A d) {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε A = d := by
  rw [nonstdMinkowskiDim_eq_nonstdFunLimit_minkowskiLogRatio hQ hε_pos hε_zero hA]
  exact nonstdFunLimit_eq_of_tendsto_nhdsGT hQ hε_pos hε_zero
    ((hasMinkowskiDim_iff A d).mp h)

/-- When a bounded subset `A ⊆ EuclideanSpace ℝ (Fin k)` admits a standard Minkowski dimension,
`nonstdMinkowskiDim Q ε A` agrees with `minkowskiDim A`. -/
theorem HasMinkowskiDim.nonstdMinkowskiDim_eq_minkowskiDim {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} {d : ℝ} (h : HasMinkowskiDim A d)
    {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0)) (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε A = minkowskiDim A :=
  (h.nonstdMinkowskiDim_eq hQ hε_pos hε_zero hA).trans h.minkowskiDim_eq.symm

/-- Nonnegativity of `nonstdMinkowskiDim` for bounded subsets of `EuclideanSpace ℝ (Fin k)`
along a free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_nonneg {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    0 ≤ nonstdMinkowskiDim Q ε A :=
  (lowerMinkowskiDim_nonneg (hasFiniteUpperBoxDim_of_isBounded_euclidean hA)).trans
    (lowerMinkowskiDim_le_nonstdMinkowskiDim hQ hε_pos hε_zero hA)

/-- Ambient Euclidean upper bound `nonstdMinkowskiDim Q ε A ≤ k` for bounded subsets
`A ⊆ EuclideanSpace ℝ (Fin k)` along a free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_le_euclidean {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) :
    nonstdMinkowskiDim Q ε A ≤ k :=
  (nonstdMinkowskiDim_le_upperMinkowskiDim hQ hε_pos hε_zero hA).trans
    (upperMinkowskiDim_le_euclidean hA)

/-- The embedded unit interval `[0, 1] ⊆ EuclideanSpace ℝ (Fin 1)` has nonstandard Minkowski
dimension `1` along every free ultrafilter `Q` and positive `ε → 0`. -/
theorem nonstdMinkowskiDim_unitInterval_euclidean {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    nonstdMinkowskiDim Q ε {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} = 1 := by
  let I : Set (EuclideanSpace ℝ (Fin 1)) := {x | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
  have hI_bdd : Bornology.IsBounded I := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
      (r := 1)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp only [Fin.sum_univ_one, Real.norm_of_nonneg hx.1]
    nlinarith [hx.1, hx.2]
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hf_img : f '' Set.Icc (0 : ℝ) 1 = I := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, I]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨x.ofLp 0, hx, ?_⟩⟩
    apply WithLp.ofLp_injective 2
    ext i
    rw [Fin.eq_zero i]
  have hf_bi : BiLipschitzOnWith 1 1 f (Set.Icc (0 : ℝ) 1) := by
    refine biLipschitzOnWith_iff_dist.mpr fun t₁ _ t₂ _ ↦ ?_
    have hdist : dist (f t₁) (f t₂) = dist t₁ t₂ := by
      rw [EuclideanSpace.dist_eq]
      simp [f, Real.sqrt_sq dist_nonneg]
    simp [hdist]
  have hlow_box : Metric.lowerBoxDim I = 1 := by
    rw [← hf_img, hf_bi.lowerBoxDim_image, Metric.lowerBoxDim_Icc_zero_one]
  have hlow : lowerMinkowskiDim I = 1 := by
    have h1 := ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim_euclidean hI_bdd
    rw [hlow_box] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have hle1 : nonstdMinkowskiDim Q ε I ≤ 1 := by
    simpa using nonstdMinkowskiDim_le_euclidean hQ hε_pos hε_zero hI_bdd
  have hge1 : 1 ≤ nonstdMinkowskiDim Q ε I :=
    hlow ▸ lowerMinkowskiDim_le_nonstdMinkowskiDim hQ hε_pos hε_zero hI_bdd
  exact le_antisymm hle1 hge1

end AgreementWithMinkowski

/-! ### Product-Summability of the Nonstandard Minkowski Dimension -/

section ProductSummability

/-- Exact additivity of `nonstdMinkowskiDim` over Cartesian products of bounded nonempty
Euclidean subsets along any free ultrafilter `Q` and positive scale sequence `ε → 0`. -/
theorem nonstdMinkowskiDim_euclideanProdSet {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {m n : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    nonstdMinkowskiDim Q ε (euclideanProdSet A B) =
      nonstdMinkowskiDim Q ε A + nonstdMinkowskiDim Q ε B := by
  have hfn_eq : dyadicLogRatio (euclideanProdSet A B) =
      fun r ↦ dyadicLogRatio A r + dyadicLogRatio B r := by
    ext r
    have hposA : (0 : ℝ) < (dyadicCoverNumber A r : ℝ) := by
      exact_mod_cast dyadicCoverNumber_pos_of_nonempty hA hAne r
    have hposB : (0 : ℝ) < (dyadicCoverNumber B r : ℝ) := by
      exact_mod_cast dyadicCoverNumber_pos_of_nonempty hB hBne r
    rw [dyadicLogRatio_def, dyadicLogRatio_def, dyadicLogRatio_def,
      dyadicCoverNumber_euclideanProdSet hA hB r, Nat.cast_mul,
      Real.log_mul hposA.ne' hposB.ne', add_div]
  rw [nonstdMinkowskiDim_def, nonstdMinkowskiDim_def, nonstdMinkowskiDim_def, hfn_eq]
  exact nonstdFunLimit_add
    (eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hA)
    (eventually_bounded_dyadicLogRatio hQ hε_pos hε_zero hB)

/-- Exact additivity of `nonstdMinkowskiDim` over Cartesian products of bounded nonempty Euclidean
subsets for every ultrafilter `Q : Ultrafilter ℕ` (free or principal) and positive scale sequence
`ε → 0` (product-summability of nonstandard Minkowski dimension). -/
theorem nonstdMinkowskiDim_euclideanProdSet_of_ultrafilter (Q : Ultrafilter ℕ)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_tend : Filter.Tendsto ε Filter.atTop (𝓝 0))
    {m n : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    nonstdMinkowskiDim Q ε (euclideanProdSet A B) =
      nonstdMinkowskiDim Q ε A + nonstdMinkowskiDim Q ε B := by
  by_cases hQ : Q.IsFree
  · exact nonstdMinkowskiDim_euclideanProdSet hQ hε_pos hε_tend hA hB hAne hBne
  · obtain ⟨k, hk⟩ := (Ultrafilter.le_cofinite_or_eq_pure Q).resolve_left
      ((Ultrafilter.isFree_iff Q).not.mp hQ)
    have hlim {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
        nonstdMinkowskiDim Q ε X = dyadicLogRatio X (ε k) := by
      rw [hk, nonstdMinkowskiDim_def, nonstdFunLimit_def, Ultrafilter.coe_pure]
      exact (tendsto_pure_nhds (fun r ↦ dyadicLogRatio X (ε r)) k).limUnder_eq
    have hposA : (0 : ℝ) < (dyadicCoverNumber A (ε k) : ℝ) := by
      exact_mod_cast dyadicCoverNumber_pos_of_nonempty hA hAne (ε k)
    have hposB : (0 : ℝ) < (dyadicCoverNumber B (ε k) : ℝ) := by
      exact_mod_cast dyadicCoverNumber_pos_of_nonempty hB hBne (ε k)
    rw [hlim (euclideanProdSet A B), hlim A, hlim B,
      dyadicLogRatio_def, dyadicLogRatio_def, dyadicLogRatio_def,
      dyadicCoverNumber_euclideanProdSet hA hB (ε k), Nat.cast_mul,
      Real.log_mul hposA.ne' hposB.ne', add_div]

/-- For every free ultrafilter `Q` on `ℕ` and positive sequence `ε → 0`,
`nonstdMinkowskiDim Q ε` is product-summable over bounded nonempty Euclidean subsets. -/
theorem isProductSummable_nonstdMinkowskiDim {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    IsProductSummable (fun _ A ↦ nonstdMinkowskiDim Q ε A) := by
  rw [isProductSummable_iff]
  intro m n A B hA hB hAne hBne
  exact (nonstdMinkowskiDim_euclideanProdSet hQ hε_pos hε_zero hA hB hAne hBne).symm

/-- Nonemptiness of the factors is necessary for product-summability: `nonstdMinkowskiDim`
does not satisfy unconditional `IsProductSummableAll` when empty factors are allowed. -/
theorem not_isProductSummableAll_nonstdMinkowskiDim {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_zero : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    ¬ IsProductSummableAll (fun _ A ↦ nonstdMinkowskiDim Q ε A) := by
  refine not_isProductSummableAll_of_empty_const _ (fun _ ↦ nonstdMinkowskiDim_empty Q ε) ?_
  rw [nonstdMinkowskiDim_unitInterval_euclidean hQ hε_pos hε_zero]
  exact one_ne_zero

end ProductSummability

end Papers.arxiv_2102_13050

end
