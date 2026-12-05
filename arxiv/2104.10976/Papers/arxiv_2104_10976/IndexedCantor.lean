module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.LocalizationOperator
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2104_10976.CantorOperators
public import Papers.arxiv_2104_10976.CantorSet
public import Papers.arxiv_2104_10976.GammaDensity
public import Papers.arxiv_2104_10976.RelativeAreas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Indexed Cantor Sets: Decay Conditions, Positive-Measure Examples, and Counterexamples

This module formalizes Section 4 of Helge Knutsen, "Daubechies' time-frequency localization
operator on Cantor type sets II" (`arXiv:2104.10976`), entirely under standard Lean axioms:

1. Recursive and multiplicative identities for the zeroth eigenvalue of indexed Cantor-set
   localization operators, including the square-root ratio form under the natural radius scaling.
2. Positive-measure indexed Cantor sets with fixed and increasing radii, together with an explicit
   nontrivial positive-measure construction.
3. Exponential operator-norm decay under bounded relative alphabet sizes and polynomially bounded
   base ratios.
4. A counterexample sequence with uniformly bounded alphabet density whose localization operator
   norm stays strictly bounded away from zero along the square-root radius scaling.
5. Exact formalization of the literal index ordering written in the source paper's discrete indexed
   Cantor definition, proving both the failure of the recursive identity at `n = 2` and universal
   operator-norm convergence to zero for every sequence of bases `M j ≥ 2`.
-/

open MeasureTheory Filter Topology

namespace Papers.arxiv_2104_10976

public section

/-! ### 1. Recursive and Multiplicative Identities for Indexed Cantor Eigenvalues -/

/-- Recursive identity for the zeroth eigenvalue of an indexed Cantor localization operator when
subdividing from iterate `n` to `n + 1`. -/
theorem indexedCantorEigenvalue_succ_zero (n : ℕ) {R : ℝ} (hR : 0 < R) {M : ℕ → ℕ}
    {A : ℕ → Finset ℕ} (hM : ∀ j < n + 1, 0 < M j) (hA : ∀ j < n + 1, A j ⊆ Finset.range (M j)) :
    indexedCantorEigenvalue (n + 1) R M A 0 =
      relativeArea 0 (M n) (A n) 0 (Real.pi * R ^ 2 / ∏ j ∈ Finset.range n, (M j : ℝ)) *
        indexedCantorEigenvalue n R M A 0 := by
  rw [indexedCantorEigenvalue_eq_setIntegral, indexedCantorEigenvalue_eq_setIntegral]
  exact setIntegral_indexedCantorSet_succ_zero n (by positivity) hM (hA n (Nat.lt_succ_self n))

/-- Multiplicative product representation of the canonical zeroth eigenvalue of an indexed Cantor
localization operator in terms of zeroth canonical relative areas. -/
theorem indexedCantorEigenvalue_zero_canonical_eq_prod (n : ℕ) {R : ℝ} (hR : 0 < R)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (A j).card) 0 =
      (1 - Real.exp (-(Real.pi * R ^ 2))) *
        ∏ j ∈ Finset.range n,
          relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
            (Real.pi * R ^ 2 / ∏ l ∈ Finset.range j, (M l : ℝ)) := by
  rw [indexedCantorEigenvalue_eq_setIntegral]
  exact setIntegral_indexedCantorSet_zero_eq_prod n (by positivity) hM hA

/-- Square-root product form of the canonical zeroth eigenvalue when
`π R^2 = γ · √(∏_{j < n} M_j)`. -/
theorem indexedCantorEigenvalue_zero_canonical_eq_sqrt_prod (n : ℕ) {R γ : ℝ} (hR : 0 < R)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hM : ∀ j < n, 0 < M j)
    (hA : ∀ j < n, A j ⊆ Finset.range (M j))
    (hRg : Real.pi * R ^ 2 = γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))) :
    indexedCantorEigenvalue n R M (fun j ↦ canonicalAlphabet (A j).card) 0 =
      (1 - Real.exp (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))))) *
        ∏ j ∈ Finset.range n,
          relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
            (γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M l : ℝ)) /
              (∏ l ∈ Finset.range j, (M l : ℝ)))) := by
  rw [indexedCantorEigenvalue_zero_canonical_eq_prod n hR hM hA, hRg]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hP1 : 0 < ∏ l ∈ Finset.range j, (M l : ℝ) :=
    Finset.prod_pos fun l hl ↦ Nat.cast_pos.mpr (hM l (lt_trans (Finset.mem_range.mp hl) hjn))
  have hP2 : 0 < ∏ l ∈ Finset.Ico j n, (M l : ℝ) :=
    Finset.prod_pos fun l hl ↦ Nat.cast_pos.mpr (hM l (Finset.mem_Ico.mp hl).2)
  congr 1
  rw [(Finset.prod_range_mul_prod_Ico (fun l ↦ (M l : ℝ)) hjn.le).symm,
    Real.sqrt_mul hP1.le, Real.sqrt_div hP2.le]
  have hs1 : Real.sqrt (∏ l ∈ Finset.range j, (M l : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hP1).ne'
  field_simp [hs1, hP1.ne']
  exact congrArg (γ * ·) (Real.sq_sqrt hP1.le)

/-! ### 2. Positive-Measure Indexed Cantor Sets (Example 4.1) -/

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) hf

private lemma prod_le_prod_subset_of_mem_Icc {ι : Type*} {s t : Finset ι}
    (hts : t ⊆ s) {f : ι → ℝ} (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hts]
  have h1 : ∏ i ∈ s \ t, f i ≤ 1 := by
    simpa [Finset.prod_const_one] using Finset.prod_le_prod₀
      (fun i hi ↦ hf0 i (Finset.mem_sdiff.mp hi).1) (fun i hi ↦ hf1 i (Finset.mem_sdiff.mp hi).1)
  simpa using mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i hi ↦ hf0 i (hts hi))

private lemma opNorm_indexedDaubechiesCantorOp_le_one (n : ℕ) (R : ℝ) (M : ℕ → ℕ)
    (A : ℕ → Finset ℕ) : ‖indexedDaubechiesCantorOp n R M A‖ ≤ 1 := by
  obtain ⟨k, hk⟩ := exists_eq_opNorm_indexedDaubechiesCantorOp n R M A
  rw [hk, indexedCantorEigenvalue_apply]
  have hsub : indexedCantorSet n (R ^ 2) M A ⊆ Set.Ici (0 : ℝ) := by
    rintro r hr
    simp only [indexedCantorSet_def, Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨_, _, h1, _⟩
    exact le_trans (by positivity) h1
  have hfin : volume (indexedCantorSet n (R ^ 2) M A) ≠ ⊤ := by
    rw [indexedCantorSet_def]
    exact ((measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Icc_lt_top)).ne
  have hball := optimal_localization_ball (measurableSet_indexedCantorSet n (R ^ 2) M A) hsub hfin k
  linarith [Real.exp_pos (-(Real.pi * volume.real (indexedCantorSet n (R ^ 2) M A)))]

private lemma isCoboundedUnder_ge_opNorm (R : ℕ → ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun n ↦ ‖indexedDaubechiesCantorOp n (R n) M A‖) :=
  ⟨1, fun _ ha ↦ let ⟨n, hn⟩ := (Filter.eventually_map.mp ha).exists
    hn.trans (opNorm_indexedDaubechiesCantorOp_le_one n (R n) M A)⟩

private lemma indexedCantorEigenvalue_zero_ge_exp_mul_volume (n : ℕ) {R ρ : ℝ} (hR : 0 < R)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hA : ∀ j < n, A j ⊆ Finset.range (M j))
    (hmeas : ρ ≤ ∏ j ∈ Finset.range n, ((A j).card : ℝ) / (M j : ℝ)) :
    Real.exp (-(Real.pi * R ^ 2)) * (Real.pi * R ^ 2 * ρ) ≤
      indexedCantorEigenvalue n R M A 0 := by
  rw [indexedCantorEigenvalue_eq_setIntegral]
  set E : Set ℝ := indexedCantorSet n (Real.pi * R ^ 2) M A
  have hL : 0 ≤ Real.pi * R ^ 2 := by positivity
  have hsub : E ⊆ Set.Icc 0 (Real.pi * R ^ 2) := indexedCantorSet_subset_Icc n hL hA
  have hEfin : volume E < ⊤ := (measure_mono hsub).trans_lt measure_Icc_lt_top
  have hmono : ∫ _ in E, Real.exp (-(Real.pi * R ^ 2)) ≤ ∫ r in E, gammaDensity 0 r := by
    refine setIntegral_mono_on (integrableOn_const hEfin.ne)
      (((continuous_gammaDensity 0).continuousOn.integrableOn_Icc).mono_set hsub)
      (measurableSet_indexedCantorSet n (Real.pi * R ^ 2) M A) fun r hr ↦ ?_
    rw [gammaDensity_zero]
    exact Real.exp_le_exp.mpr (neg_le_neg (hsub hr).2)
  rw [setIntegral_const, smul_eq_mul, volume_real_indexedCantorSet n hL hA] at hmono
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmeas hL)
    (Real.exp_pos (-(Real.pi * R ^ 2))).le
  linarith

/-- For an indexed Cantor set with positive limiting density `ρ > 0` and fixed radius `R > 0`, the
operator norm stays uniformly bounded away from zero. -/
theorem example_positive_measure_fixed_radius {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hA : ∀ j, A j ⊆ Finset.range (M j))
    (hmeas : ∀ n, ρ ≤ ∏ j ∈ Finset.range n, ((A j).card : ℝ) / (M j : ℝ)) :
    (∀ n : ℕ, Real.exp (-(Real.pi * R ^ 2)) * (Real.pi * R ^ 2 * ρ) ≤
        ‖indexedDaubechiesCantorOp n R M A‖) ∧
    0 < Filter.liminf (fun n ↦ ‖indexedDaubechiesCantorOp n R M A‖) Filter.atTop := by
  have hlb : ∀ n : ℕ, Real.exp (-(Real.pi * R ^ 2)) * (Real.pi * R ^ 2 * ρ) ≤
      ‖indexedDaubechiesCantorOp n R M A‖ := fun n ↦
    (indexedCantorEigenvalue_zero_ge_exp_mul_volume n hR (fun j _ ↦ hA j)
      (hmeas n)).trans (indexedCantorEigenvalue_le_opNorm n R M A 0)
  exact ⟨hlb, lt_of_lt_of_le (by positivity)
    (Filter.le_liminf_of_le (isCoboundedUnder_ge_opNorm (fun _ ↦ R) M A)
      (Filter.Eventually.of_forall hlb))⟩

/-- For canonical indexed alphabets with positive limiting density `ρ > 0` and radii `R(n) ≥ R(0)`,
the operator norm remains uniformly bounded away from zero. -/
theorem example_positive_measure_increasing_radius {R : ℕ → ℝ} {ρ : ℝ} (hR0 : 0 < R 0)
    (hRmono : ∀ n, R 0 ≤ R n) (hρ : 0 < ρ) {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hM : ∀ j, 0 < M j) (hA : ∀ j, A j ⊆ Finset.range (M j))
    (hmeas : ∀ n, ρ ≤ ∏ j ∈ Finset.range n, ((A j).card : ℝ) / (M j : ℝ)) :
    (∀ n : ℕ, Real.exp (-(Real.pi * (R 0) ^ 2)) * (Real.pi * (R 0) ^ 2 * ρ) ≤
        ‖indexedDaubechiesCantorOp n (R n) M (fun j ↦ canonicalAlphabet (A j).card)‖) ∧
    0 < Filter.liminf
      (fun n ↦ ‖indexedDaubechiesCantorOp n (R n) M (fun j ↦ canonicalAlphabet (A j).card)‖)
      Filter.atTop := by
  have hlb : ∀ n : ℕ, Real.exp (-(Real.pi * (R 0) ^ 2)) * (Real.pi * (R 0) ^ 2 * ρ) ≤
      ‖indexedDaubechiesCantorOp n (R n) M (fun j ↦ canonicalAlphabet (A j).card)‖ := fun n ↦
    calc Real.exp (-(Real.pi * (R 0) ^ 2)) * (Real.pi * (R 0) ^ 2 * ρ)
        ≤ indexedCantorEigenvalue n (R 0) M (fun j ↦ canonicalAlphabet (A j).card) 0 :=
          indexedCantorEigenvalue_zero_ge_exp_mul_volume n hR0
            (fun j _ ↦ canonicalAlphabet_subset_range (by simpa using Finset.card_le_card (hA j)))
            (by simpa only [card_canonicalAlphabet] using hmeas n)
      _ ≤ indexedCantorEigenvalue n (R n) M (fun j ↦ canonicalAlphabet (A j).card) 0 :=
          indexedCantorEigenvalue_zero_canonical_mono_radius n hR0.le (hRmono n)
            (fun j _ ↦ hM j) (fun j _ ↦ hA j)
      _ ≤ ‖indexedDaubechiesCantorOp n (R n) M (fun j ↦ canonicalAlphabet (A j).card)‖ :=
          indexedCantorEigenvalue_le_opNorm n (R n) M _ 0
  exact ⟨hlb, lt_of_lt_of_le (by positivity)
    (Filter.le_liminf_of_le
      (isCoboundedUnder_ge_opNorm R M (fun j ↦ canonicalAlphabet (A j).card))
      (Filter.Eventually.of_forall hlb))⟩

/-- Concrete existence of a proper indexed Cantor set with positive limiting measure (`≥ 1/2`),
constructed from bases `M_j = (j + 2)^2` and alphabets of size `(j + 2)^2 - 1`. -/
theorem exists_positive_measure_indexed_cantor_set :
    ∃ (M : ℕ → ℕ) (A : ℕ → Finset ℕ),
      (∀ j, 1 < M j ∧ (A j).Nonempty ∧ A j ⊂ Finset.range (M j)) ∧
      (∀ n, (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range n, ((A j).card : ℝ) / (M j : ℝ)) := by
  refine ⟨fun j ↦ (j + 2) ^ 2, fun j ↦ canonicalAlphabet ((j + 2) ^ 2 - 1), fun j ↦ ?_, fun n ↦ ?_⟩
  · have hge : 4 ≤ (j + 2) ^ 2 := by rw [sq]; nlinarith
    dsimp only
    refine ⟨by omega, ⟨0, by rw [mem_canonicalAlphabet]; omega⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨canonicalAlphabet_subset_range (by omega), fun heq ↦ ?_⟩⟩
    have hcard := congrArg Finset.card heq
    rw [card_canonicalAlphabet, Finset.card_range] at hcard; omega
  · have hprod : ∏ j ∈ Finset.range n,
        (((canonicalAlphabet ((j + 2) ^ 2 - 1)).card : ℝ) / (((j + 2) ^ 2 : ℕ) : ℝ)) =
        ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, card_canonicalAlphabet,
          Nat.cast_sub (show 1 ≤ (n + 2) ^ 2 by rw [sq]; nlinarith)]
        push_cast
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hn1, hn2]; ring
    rw [hprod, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

/-! ### 3. Exponential Operator-Norm Decay (Theorem 4.1) -/

/-- Sufficient conditions for exponential decay of indexed Cantor localization operator norms:
when `|A_j| / M_j ≤ ε < 1`, bases lie in `[M₀, M₀^(1+δ)]`, and `π R(n)^2 ≤ γ √(∏_{j < n} M_j)`,
the operator norm decays at rate `α exp(-β n)` with `α, β > 0` depending only on `ε, δ, γ`. -/
theorem theorem_indexed_cantor_set_exponential_decay {ε δ γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hγ : 0 < γ) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ (M₀ : ℝ), 1 < M₀ →
        ∀ (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (R : ℕ → ℝ),
          (∀ j, M₀ ≤ (M j : ℝ) ∧ (M j : ℝ) ≤ M₀ ^ (1 + δ)) →
          (∀ j, A j ⊆ Finset.range (M j)) →
          (∀ j, ((A j).card : ℝ) / (M j : ℝ) ≤ ε) →
          (∀ n, Real.pi * (R n) ^ 2 ≤ γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))) →
          ∀ n : ℕ, ‖indexedDaubechiesCantorOp n (R n) M A‖ ≤ α * Real.exp (-β * (n : ℝ)) := by
  set q : ℝ := relativeAreaCanonicalZero ε γ
  have hq0 : 0 < q := relativeAreaCanonicalZero_pos hε0 hγ
  have hq1 : q < 1 := relativeAreaCanonicalZero_lt_one hε1 hγ
  refine ⟨2 / q, -Real.log q / (2 + δ), div_pos two_pos hq0,
    div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) (by linarith), ?_⟩
  intro M₀ hM₀ M A R hMbnd hA hcard hRbnd n
  have hM₀_pos : 0 < M₀ := by linarith
  have hMpos : ∀ j, 0 < M j := fun j ↦ by
    exact_mod_cast lt_of_lt_of_le hM₀_pos (hMbnd j).1
  set R' : ℝ := Real.sqrt (γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)) / Real.pi)
  have hPpos : 0 < ∏ j ∈ Finset.range n, (M j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hMpos j)
  have hR'pos : 0 < R' := Real.sqrt_pos.mpr (div_pos (mul_pos hγ (Real.sqrt_pos.mpr hPpos))
    Real.pi_pos)
  have hR'sq : Real.pi * R' ^ 2 = γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)) := by
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hγ.le (Real.sqrt_nonneg _)) Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hop_le : ‖indexedDaubechiesCantorOp n (R n) M A‖ ≤
      2 * indexedCantorEigenvalue n R' M (fun j ↦ canonicalAlphabet (A j).card) 0 := by
    refine (indexed_operator_norm_eigenvalue_bound n (R n) (fun j _ ↦ hMpos j)
      (fun j _ ↦ hA j)).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rw [indexedCantorEigenvalue_eq_setIntegral, indexedCantorEigenvalue_eq_setIntegral]
    exact setIntegral_indexedCantorSet_canonical_mono_radius n (by positivity)
      (by rw [hR'sq]; exact hRbnd n) (fun j _ ↦ hMpos j) (fun j _ ↦ hA j)
  rw [indexedCantorEigenvalue_zero_canonical_eq_sqrt_prod n hR'pos
    (fun j _ ↦ hMpos j) (fun j _ ↦ hA j) hR'sq] at hop_le
  set f : ℕ → ℝ := fun j ↦
    relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
      (γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M l : ℝ)) / (∏ l ∈ Finset.range j, (M l : ℝ))))
  have hTpos : ∀ j ∈ Finset.range n,
      0 < γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M l : ℝ)) /
        (∏ l ∈ Finset.range j, (M l : ℝ))) := fun j _ ↦
    mul_pos hγ (Real.sqrt_pos.mpr (div_pos
      (Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hMpos l))
      (Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hMpos l))))
  have hf0 : ∀ j ∈ Finset.range n, 0 ≤ f j := fun j hj ↦
    relativeAreaCanonicalZero_nonneg (by positivity) (hTpos j hj)
  have hf1 : ∀ j ∈ Finset.range n, f j ≤ 1 := fun j hj ↦
    relativeAreaCanonicalZero_le_one ((hcard j).trans hε1.le) (hTpos j hj)
  set k : ℕ := Nat.ceil ((1 + δ) / (2 + δ) * (n : ℝ))
  have hk_le_n : k ≤ n := Nat.ceil_le.mpr (by
    have hfrac : (1 + δ) / (2 + δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) n])
  set S : Finset ℕ := Finset.Ico k n
  have hSsub : S ⊆ Finset.range n := fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hf_le_q : ∀ j ∈ S, f j ≤ q := fun j hj ↦ by
    have hj_ge : k ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
    have hnum : ∏ l ∈ Finset.Ico j n, (M l : ℝ) ≤ M₀ ^ ((1 + δ) * ((n : ℝ) - (j : ℝ))) := by
      calc ∏ l ∈ Finset.Ico j n, (M l : ℝ)
          ≤ ∏ _l ∈ Finset.Ico j n, M₀ ^ (1 + δ) :=
            Finset.prod_le_prod₀ (fun l _ ↦ Nat.cast_nonneg _) (fun l _ ↦ (hMbnd l).2)
        _ = (M₀ ^ (1 + δ)) ^ (n - j) := by rw [Finset.prod_const, Nat.card_Ico]
        _ = M₀ ^ ((1 + δ) * ((n - j : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM₀_pos.le]
        _ = M₀ ^ ((1 + δ) * ((n : ℝ) - (j : ℝ))) := by rw [Nat.cast_sub hj_lt.le]
    have hden : M₀ ^ (j : ℝ) ≤ ∏ l ∈ Finset.range j, (M l : ℝ) := by
      calc M₀ ^ (j : ℝ) = ∏ _l ∈ Finset.range j, M₀ := by
            rw [Real.rpow_natCast, Finset.prod_const, Finset.card_range]
        _ ≤ ∏ l ∈ Finset.range j, (M l : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hM₀_pos.le) (fun l _ ↦ (hMbnd l).1)
    have hratio : (∏ l ∈ Finset.Ico j n, (M l : ℝ)) / (∏ l ∈ Finset.range j, (M l : ℝ)) ≤ 1 := by
      have hexp : (1 + δ) * ((n : ℝ) - (j : ℝ)) - (j : ℝ) ≤ 0 := by
        have hk2 : (1 + δ) / (2 + δ) * (n : ℝ) ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hj_ge)
        have hmul := mul_le_mul_of_nonneg_left hk2 (show (0 : ℝ) ≤ 2 + δ by linarith)
        have h2 : (2 + δ) * ((1 + δ) / (2 + δ) * (n : ℝ)) = (1 + δ) * (n : ℝ) := by
          field_simp [show (2 + δ : ℝ) ≠ 0 by linarith]
        linarith
      calc (∏ l ∈ Finset.Ico j n, (M l : ℝ)) / (∏ l ∈ Finset.range j, (M l : ℝ))
          ≤ M₀ ^ ((1 + δ) * ((n : ℝ) - (j : ℝ))) / M₀ ^ (j : ℝ) :=
            div_le_div₀ (Real.rpow_nonneg hM₀_pos.le _) hnum (Real.rpow_pos_of_pos hM₀_pos _) hden
        _ = M₀ ^ ((1 + δ) * ((n : ℝ) - (j : ℝ)) - (j : ℝ)) := (Real.rpow_sub hM₀_pos _ _).symm
        _ ≤ M₀ ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM₀.le hexp
        _ = 1 := Real.rpow_zero M₀
    have hT_le : γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M l : ℝ)) /
        (∏ l ∈ Finset.range j, (M l : ℝ))) ≤ γ := by
      simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) hγ.le
    exact (relativeAreaCanonicalZero_mono_param (hcard j) (hTpos j (hSsub hj))).trans
      (monotoneOn_relativeAreaCanonicalZero hε0.le hε1.le (hTpos j (hSsub hj)) hγ hT_le)
  have hprod_le : ∏ j ∈ Finset.range n, f j ≤ q ^ S.card :=
    (prod_le_prod_subset_of_mem_Icc hSsub hf0 hf1).trans
      ((Finset.prod_le_prod₀ (fun j hj ↦ hf0 j (hSsub hj)) hf_le_q).trans_eq (Finset.prod_const q))
  have hcard_ge : (n : ℝ) / (2 + δ) - 1 ≤ (S.card : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hk_le_n]
    have hk_lt : (k : ℝ) < (1 + δ) / (2 + δ) * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsimp : (n : ℝ) - ((1 + δ) / (2 + δ) * (n : ℝ) + 1) = (n : ℝ) / (2 + δ) - 1 := by
      field_simp [show (2 + δ : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hqpow : q ^ S.card ≤ q⁻¹ * Real.exp (-(-Real.log q / (2 + δ)) * (n : ℝ)) := by
    calc q ^ S.card = q ^ (S.card : ℝ) := (Real.rpow_natCast q S.card).symm
      _ ≤ q ^ ((n : ℝ) / (2 + δ) - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hcard_ge
      _ = q ^ ((n : ℝ) / (2 + δ)) / q ^ (1 : ℝ) := Real.rpow_sub hq0 _ _
      _ = q⁻¹ * Real.exp (-(-Real.log q / (2 + δ)) * (n : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_def_of_pos hq0, div_eq_inv_mul]; congr 2; ring
  have hpref : 1 - Real.exp (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)))) ≤ 1 := by
    linarith [Real.exp_pos (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))))]
  calc ‖indexedDaubechiesCantorOp n (R n) M A‖
      ≤ 2 * ((1 - Real.exp (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))))) *
          ∏ j ∈ Finset.range n, f j) := hop_le
    _ ≤ 2 * (1 * q ^ S.card) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hpref (Finset.prod_nonneg hf0)).trans
          (by simpa using hprod_le)) two_pos.le
    _ ≤ 2 * (q⁻¹ * Real.exp (-(-Real.log q / (2 + δ)) * (n : ℝ))) := by
        simpa using mul_le_mul_of_nonneg_left hqpow two_pos.le
    _ = 2 / q * Real.exp (-(-Real.log q / (2 + δ)) * (n : ℝ)) := by ring

/-! ### 4. Non-Decaying Counterexample Under Bounded Density (Theorem 4.2) -/

private def counterexampleBase (M₀ : ℕ) : ℕ → ℕ
  | 0 => M₀
  | 1 => M₀
  | j + 2 => (counterexampleBase M₀ (j + 1)) ^ 2

private lemma counterexampleBase_dvd (M₀ : ℕ) : ∀ j : ℕ, M₀ ∣ counterexampleBase M₀ j
  | 0 => dvd_refl M₀
  | 1 => dvd_refl M₀
  | j + 2 => dvd_pow (counterexampleBase_dvd M₀ (j + 1)) (by decide)

private lemma le_counterexampleBase {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ∀ j : ℕ, M₀ ≤ counterexampleBase M₀ j
  | 0 => le_rfl
  | 1 => le_rfl
  | j + 2 => by
      have ih := le_counterexampleBase hM₀ (j + 1)
      have hsq : counterexampleBase M₀ (j + 1) ≤ (counterexampleBase M₀ (j + 1)) ^ 2 := by
        nlinarith [le_trans hM₀ ih]
      exact ih.trans hsq

private lemma prod_counterexampleBase (M₀ : ℕ) :
    ∀ j : ℕ, ∏ l ∈ Finset.range (j + 1), counterexampleBase M₀ l = counterexampleBase M₀ (j + 1)
  | 0 => by simp [counterexampleBase]
  | j + 1 => by
      rw [Finset.prod_range_succ, prod_counterexampleBase M₀ j]
      simp [counterexampleBase, pow_two]

private lemma log_one_sub_ge {x : ℝ} (hx1 : x < 1) : -(x / (1 - x)) ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hinv : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at hinv
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
  linarith

private lemma tail_exp_prod_lower_bound {θ γ N : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hN : 1 < N)
    (k : ℕ) :
    Real.exp (-((1 - Real.exp (-θ * γ))⁻¹ *
        (Real.exp (-θ * γ) / (1 - Real.exp (-θ * γ * (N - 1)))))) ≤
      ∏ m ∈ Finset.range k, (1 - Real.exp (-θ * γ * N ^ m)) := by
  have hθγ : 0 < θ * γ := mul_pos hθ hγ
  set r : ℝ := Real.exp (-θ * γ * (N - 1))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hden0 : 0 < 1 - Real.exp (-θ * γ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hterm_pos : ∀ m : ℕ, 0 < 1 - Real.exp (-θ * γ * N ^ m) := fun m ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [one_le_pow₀ (n := m) hN.le]))
  have hexp_eq : ∏ m ∈ Finset.range k, (1 - Real.exp (-θ * γ * N ^ m)) =
      Real.exp (∑ m ∈ Finset.range k, Real.log (1 - Real.exp (-θ * γ * N ^ m))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun m _ ↦ (Real.exp_log (hterm_pos m)).symm
  rw [hexp_eq]
  refine Real.exp_le_exp.mpr (le_trans ?_
    (Finset.sum_le_sum fun m _ ↦ log_one_sub_ge (Real.exp_lt_one_iff.mpr
      (by nlinarith [one_le_pow₀ (n := m) hN.le]))))
  rw [Finset.sum_neg_distrib, neg_le_neg_iff]
  have h2 : ∑ m ∈ Finset.range k, Real.exp (-θ * γ * N ^ m) / (1 - Real.exp (-θ * γ * N ^ m)) ≤
      (1 - Real.exp (-θ * γ))⁻¹ * ∑ m ∈ Finset.range k, Real.exp (-θ * γ) * r ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hNm : 1 ≤ N ^ m := one_le_pow₀ hN.le
    have hber : 1 + (m : ℝ) * (N - 1) ≤ N ^ m := by
      simpa [add_sub_cancel] using one_add_mul_le_pow (show (-2 : ℝ) ≤ N - 1 by linarith) m
    have hexp_le : Real.exp (-θ * γ * N ^ m) ≤ Real.exp (-θ * γ) * r ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hden_ge : 1 - Real.exp (-θ * γ) ≤ 1 - Real.exp (-θ * γ * N ^ m) := by
      linarith [Real.exp_le_exp.mpr (show -θ * γ * N ^ m ≤ -θ * γ by nlinarith)]
    calc Real.exp (-θ * γ * N ^ m) / (1 - Real.exp (-θ * γ * N ^ m))
        ≤ (Real.exp (-θ * γ) * r ^ m) / (1 - Real.exp (-θ * γ)) :=
          div_le_div₀ (by positivity) hexp_le hden0 hden_ge
      _ = (1 - Real.exp (-θ * γ))⁻¹ * (Real.exp (-θ * γ) * r ^ m) := by ring
  refine h2.trans ?_
  rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
  have hgeom_le : (r ^ k - 1) / (r - 1) ≤ 1 / (1 - r) := by
    rw [show (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le k]) (sub_pos.mpr hr1).le
  have := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hgeom_le (Real.exp_pos (-θ * γ)).le) (inv_nonneg.mpr hden0.le)
  simpa [div_eq_mul_inv] using this

/-- Counterexample showing that uniformly bounded ratios `|A_j| / M_j ≤ ε` (and `< 1`) together
with `π R(n)^2 = γ √(∏_{j < n} M_j)` do not force the operator norm of an indexed Cantor
localization operator to vanish: for every `γ > 0` and `ε > 0`, there exist bases and alphabets
whose operator norms stay uniformly bounded away from zero. -/
theorem theorem_indexed_cantor_set_counterexample {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε) :
    ∃ (M : ℕ → ℕ) (A : ℕ → Finset ℕ) (R : ℕ → ℝ) (c : ℝ),
      0 < c ∧
      (∀ j, 1 < M j) ∧
      (∀ j, (A j).Nonempty ∧ A j ⊆ Finset.range (M j) ∧
        ((A j).card : ℝ) / (M j : ℝ) ≤ ε ∧ ((A j).card : ℝ) / (M j : ℝ) < 1) ∧
      (∀ n, 0 < R n ∧
        Real.pi * (R n) ^ 2 = γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))) ∧
      (∀ n, 1 ≤ n → c ≤ ‖indexedDaubechiesCantorOp n (R n) M A‖) ∧
      0 < Filter.liminf (fun n ↦ ‖indexedDaubechiesCantorOp n (R n) M A‖) Filter.atTop := by
  set M₀ : ℕ := max 2 (Nat.ceil (1 / ε))
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ by omega)
  have hθ_le : (1 : ℝ) / (M₀ : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (M₀ : ℝ) := (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hM₀_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hε0.le
    rw [mul_div_cancel₀ _ hε0.ne'] at h2; linarith
  have hθ_lt1 : (1 : ℝ) / (M₀ : ℝ) < 1 := by
    rw [div_lt_one hM₀_pos]; exact_mod_cast (show 1 < M₀ by omega)
  set M : ℕ → ℕ := counterexampleBase M₀
  set A : ℕ → Finset ℕ := fun j ↦ canonicalAlphabet (M j / M₀)
  set R : ℕ → ℝ := fun n ↦
    Real.sqrt (γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)) / Real.pi)
  have hM_ge : ∀ j, M₀ ≤ M j := le_counterexampleBase (by omega)
  have hM_gt1 : ∀ j, 1 < M j := fun j ↦ lt_of_lt_of_le (by omega) (hM_ge j)
  have hM_pos : ∀ j, 0 < M j := fun j ↦ lt_trans zero_lt_one (hM_gt1 j)
  have hcard_eq : ∀ j, ((A j).card : ℝ) / (M j : ℝ) = 1 / (M₀ : ℝ) := fun j ↦ by
    rw [card_canonicalAlphabet]
    have hmulR : ((M j / M₀ : ℕ) : ℝ) * (M₀ : ℝ) = (M j : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (counterexampleBase_dvd M₀ j)
    field_simp [(Nat.cast_pos.mpr (hM_pos j)).ne', hM₀_pos.ne']; linarith
  set θ : ℝ := 1 / (M₀ : ℝ)
  have hθ0 : 0 < θ := one_div_pos.mpr hM₀_pos
  have hθγ : 0 < θ * γ := mul_pos hθ0 hγ
  set N : ℝ := Real.sqrt (M₀ : ℝ)
  have hN1 : 1 < N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < M₀ by omega))
  set B : ℝ := (1 - Real.exp (-θ * γ))⁻¹ *
    (Real.exp (-θ * γ) / (1 - Real.exp (-θ * γ * (N - 1))))
  set c : ℝ := (1 - Real.exp (-γ)) * (1 - Real.exp (-θ * γ)) * Real.exp (-B)
  have h1_pos : 0 < 1 - Real.exp (-γ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2_pos : 0 < 1 - Real.exp (-θ * γ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hc_pos : 0 < c := mul_pos (mul_pos h1_pos h2_pos) (Real.exp_pos _)
  have hRprop : ∀ n, 0 < R n ∧
      Real.pi * (R n) ^ 2 = γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)) := fun n ↦ by
    have hPpos : 0 < ∏ j ∈ Finset.range n, (M j : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hM_pos j)
    refine ⟨Real.sqrt_pos.mpr (div_pos (mul_pos hγ (Real.sqrt_pos.mpr hPpos)) Real.pi_pos), ?_⟩
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg hγ.le (Real.sqrt_nonneg _)) Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hAprop : ∀ j, (A j).Nonempty ∧ A j ⊆ Finset.range (M j) ∧
      ((A j).card : ℝ) / (M j : ℝ) ≤ ε ∧ ((A j).card : ℝ) / (M j : ℝ) < 1 := fun j ↦
    ⟨⟨0, by rw [mem_canonicalAlphabet]; exact Nat.div_pos (hM_ge j) (by omega)⟩,
      canonicalAlphabet_subset_range (Nat.div_le_self (M j) M₀),
      by rw [hcard_eq j]; exact hθ_le,
      by rw [hcard_eq j]; exact hθ_lt1⟩
  have hlb : ∀ n, 1 ≤ n → c ≤ ‖indexedDaubechiesCantorOp n (R n) M A‖ := fun n hn ↦ by
    have hAcan : (fun j ↦ canonicalAlphabet (M j / M₀)) =
        fun j ↦ canonicalAlphabet (A j).card := by
      ext j x; simp only [A, card_canonicalAlphabet]
    rw [(indexed_canonical_alphabet_largest_eigenvalue n (R n) (fun j _ ↦ hM_pos j)
        (fun j _ ↦ Nat.div_le_self (M j) M₀)).2, hAcan,
      indexedCantorEigenvalue_zero_canonical_eq_sqrt_prod n (hRprop n).1
        (fun j _ ↦ hM_pos j) (fun j _ ↦ (hAprop j).2.1) (hRprop n).2]
    have hPn_ge1 : 1 ≤ ∏ j ∈ Finset.range n, (M j : ℝ) :=
      one_le_finset_prod _ fun j _ ↦ by exact_mod_cast (hM_pos j)
    have hsq1 : 1 ≤ Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)) := by
      simpa using Real.sqrt_le_sqrt hPn_ge1
    have hfirst : 1 - Real.exp (-γ) ≤
        1 - Real.exp (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ)))) := by
      linarith [Real.exp_le_exp.mpr (show -(γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))) ≤ -γ
        by nlinarith)]
    have hrange_split : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    conv_rhs => arg 2; rw [hrange_split, Finset.prod_insert (by simp)]
    have hj0_ge : 1 - Real.exp (-θ * γ) ≤
        relativeAreaCanonicalZero (((A 0).card : ℝ) / (M 0 : ℝ))
          (γ * Real.sqrt ((∏ l ∈ Finset.Ico 0 n, (M l : ℝ)) /
            (∏ l ∈ Finset.range 0, (M l : ℝ)))) := by
      rw [hcard_eq 0, Finset.prod_range_zero, div_one, Nat.Ico_zero_eq_range]
      have hT : 0 < γ * Real.sqrt (∏ l ∈ Finset.range n, (M l : ℝ)) :=
        mul_pos hγ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hPn_ge1))
      refine le_trans ?_ (relativeAreaCanonicalZero_ge_one_sub_exp hθ0.le hT)
      linarith [Real.exp_le_exp.mpr
        (show -θ * (γ * Real.sqrt (∏ l ∈ Finset.range n, (M l : ℝ))) ≤ -θ * γ by nlinarith)]
    have htail_ge : Real.exp (-B) ≤
        ∏ j ∈ Finset.Ico 1 n,
          relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
            (γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M l : ℝ)) /
              (∏ l ∈ Finset.range j, (M l : ℝ)))) := by
      have hterm : ∀ j ∈ Finset.Ico 1 n,
          1 - Real.exp (-θ * γ * N ^ (n - 1 - j)) ≤
            relativeAreaCanonicalZero (((A j).card : ℝ) / (M j : ℝ))
              (γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M l : ℝ)) /
                (∏ l ∈ Finset.range j, (M l : ℝ)))) := fun j hj ↦ by
        rw [hcard_eq j]
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjn : j < n := (Finset.mem_Ico.mp hj).2
        have hden_eq : ∏ l ∈ Finset.range j, (M l : ℝ) = (M j : ℝ) := by
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          exact_mod_cast prod_counterexampleBase M₀ j'
        have hIco_eq : Finset.Ico j n = insert j (Finset.Ico (j + 1) n) := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco_eq, Finset.prod_insert (by simp), hden_eq,
          mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (hM_pos j)).ne']
        have hPtail_ge : (M₀ : ℝ) ^ (n - 1 - j) ≤ ∏ l ∈ Finset.Ico (j + 1) n, (M l : ℝ) := by
          calc (M₀ : ℝ) ^ (n - 1 - j) = ∏ _l ∈ Finset.Ico (j + 1) n, (M₀ : ℝ) := by
                rw [Finset.prod_const, Nat.card_Ico]; congr 1; omega
            _ ≤ ∏ l ∈ Finset.Ico (j + 1) n, (M l : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hM₀_pos.le) (fun l _ ↦ Nat.cast_le.mpr (hM_ge l))
        have hsqrt_ge : N ^ (n - 1 - j) ≤ Real.sqrt (∏ l ∈ Finset.Ico (j + 1) n, (M l : ℝ)) :=
          Real.le_sqrt_of_sq_le (by
            have hsq : (N ^ (n - 1 - j)) ^ 2 = (M₀ : ℝ) ^ (n - 1 - j) := by
              rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hM₀_pos.le]
            linarith)
        have hTpos : 0 < γ * Real.sqrt (∏ l ∈ Finset.Ico (j + 1) n, (M l : ℝ)) :=
          mul_pos hγ (Real.sqrt_pos.mpr (Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hM_pos l)))
        refine le_trans ?_ (relativeAreaCanonicalZero_ge_one_sub_exp hθ0.le hTpos)
        linarith [Real.exp_le_exp.mpr
          (show -θ * (γ * Real.sqrt (∏ l ∈ Finset.Ico (j + 1) n, (M l : ℝ))) ≤
            -θ * γ * N ^ (n - 1 - j) by nlinarith)]
      have hreindex : ∏ m ∈ Finset.range (n - 1), (1 - Real.exp (-θ * γ * N ^ m)) =
          ∏ j ∈ Finset.Ico 1 n, (1 - Real.exp (-θ * γ * N ^ (n - 1 - j))) := by
        refine (Finset.prod_bij (fun j _ ↦ n - 1 - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)).symm
        · simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · simp only [Finset.mem_range] at hm
          exact ⟨n - 1 - m, by simp only [Finset.mem_Ico]; omega, by omega⟩
      exact (tail_exp_prod_lower_bound hθ0 hγ hN1 (n - 1)).trans
        (hreindex.le.trans (Finset.prod_le_prod₀ (fun j _ ↦ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
          (by nlinarith [one_le_pow₀ (n := n - 1 - j) hN1.le]))).le) hterm))
    calc c = (1 - Real.exp (-γ)) * ((1 - Real.exp (-θ * γ)) * Real.exp (-B)) := by
            simp only [c]; ring
      _ ≤ _ := mul_le_mul hfirst
          (mul_le_mul hj0_ge htail_ge (Real.exp_pos _).le (le_trans h2_pos.le hj0_ge))
          (mul_nonneg h2_pos.le (Real.exp_pos _).le) (le_trans h1_pos.le hfirst)
  exact ⟨M, A, R, c, hc_pos, hM_gt1, hAprop, hRprop, hlb,
    lt_of_lt_of_le hc_pos (Filter.le_liminf_of_le (isCoboundedUnder_ge_opNorm R M A)
      (Filter.eventually_atTop.mpr ⟨1, hlb⟩))⟩

/-! ### 5. Errata for the Literal Index Ordering in Equation (4.1) -/

/-- The reverse-ordered discrete indexed Cantor set `∑_{j=0}^{n-1} a_j ∏_{l=0}^{j-1} M_l`, which
places the outermost coarse digit at index `n - 1` rather than index `0`. -/
def literalIndexedDiscreteCantorSet : ℕ → (ℕ → ℕ) → (ℕ → Finset ℕ) → Finset ℕ
  | 0, _, _ => {0}
  | n + 1, M, A =>
      (literalIndexedDiscreteCantorSet n M A).biUnion fun y ↦
        (A n).image fun a ↦ y + a * ∏ l ∈ Finset.range n, M l

@[simp]
theorem literalIndexedDiscreteCantorSet_zero (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    literalIndexedDiscreteCantorSet 0 M A = {0} := by rfl

theorem literalIndexedDiscreteCantorSet_succ (n : ℕ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    literalIndexedDiscreteCantorSet (n + 1) M A =
      (literalIndexedDiscreteCantorSet n M A).biUnion fun y ↦
        (A n).image fun a ↦ y + a * ∏ l ∈ Finset.range n, M l := by rfl

theorem mem_literalIndexedDiscreteCantorSet_iff {n : ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ} {y : ℕ} :
    y ∈ literalIndexedDiscreteCantorSet n M A ↔
      ∃ a : Fin n → ℕ, (∀ j : Fin n, a j ∈ A j) ∧
        y = ∑ j : Fin n, a j * ∏ l ∈ Finset.range j, M l := by
  induction n generalizing y with
  | zero =>
    simp only [literalIndexedDiscreteCantorSet_zero, Finset.mem_singleton, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact ⟨fun hy ↦ ⟨Fin.elim0, fun j ↦ j.elim0, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
  | succ n ih =>
    simp only [literalIndexedDiscreteCantorSet_succ, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, d, hd, rfl⟩
      refine ⟨Fin.snoc a d,
        fun j ↦ Fin.lastCases (by simpa using hd) (fun i ↦ by simpa using ha i) j,
        by rw [Fin.sum_univ_castSucc]; simp⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨∑ i : Fin n, a i.castSucc * ∏ l ∈ Finset.range i, M l,
        ⟨fun i ↦ a i.castSucc, fun i ↦ ha i.castSucc, rfl⟩,
        a (Fin.last n), ha (Fin.last n), by rw [Fin.sum_univ_castSucc]; simp⟩

theorem literalIndexedDiscreteCantorSet_eq_rev (n : ℕ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    literalIndexedDiscreteCantorSet n M A =
      indexedDiscreteCantorSet n (fun j ↦ M (n - 1 - j)) (fun j ↦ A (n - 1 - j)) := by
  ext y
  rw [mem_literalIndexedDiscreteCantorSet_iff, mem_indexedDiscreteCantorSet_iff]
  have hprod : ∀ i : Fin n,
      ∏ k ∈ Finset.Ioi i, M (n - 1 - (k : ℕ)) = ∏ l ∈ Finset.range (i.rev : ℕ), M l := fun i ↦ by
    have hi := i.2
    refine Finset.prod_bij (fun k _ ↦ n - 1 - (k : ℕ)) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_Ioi, Fin.lt_def] at hk
      simp only [Finset.mem_range, Fin.val_rev]; omega
    · exact Fin.ext (by omega)
    · simp only [Finset.mem_range, Fin.val_rev] at hl
      refine ⟨⟨n - 1 - l, by omega⟩, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_Ioi, Fin.lt_def]; omega
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i ↦ a i.rev, fun i ↦ ?_, ?_⟩
    · have h := ha i.rev; simp only [Fin.val_rev] at h
      have hsub : n - (i.1 + 1) = n - 1 - i.1 := by omega
      rwa [← hsub]
    · conv_rhs => arg 2; ext i; rw [hprod i]
      exact (Equiv.sum_comp Fin.revPerm fun j : Fin n ↦ a j * ∏ l ∈ Finset.range j, M l).symm
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun j ↦ b j.rev, fun j ↦ ?_, ?_⟩
    · have h := hb j.rev; simp only [Fin.val_rev] at h
      have hsub : n - 1 - (n - (j.1 + 1)) = j.1 := by omega
      rwa [hsub] at h
    · conv_lhs => arg 2; ext i; rw [hprod i]
      exact (Equiv.sum_comp Fin.revPerm fun i : Fin n ↦
        b i * ∏ l ∈ Finset.range (i.rev : ℕ), M l).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp)

/-- The continuous `n`-iterate indexed Cantor set built from `literalIndexedDiscreteCantorSet`. -/
noncomputable def literalIndexedCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    Set ℝ :=
  ⋃ x ∈ literalIndexedDiscreteCantorSet n M A,
    Set.Icc ((x : ℝ) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))
      (((x : ℝ) + 1) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))

theorem literalIndexedCantorSet_eq_rev (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    literalIndexedCantorSet n R M A =
      indexedCantorSet n R (fun j ↦ M (n - 1 - j)) (fun j ↦ A (n - 1 - j)) := by
  rw [literalIndexedCantorSet, indexedCantorSet_def, literalIndexedDiscreteCantorSet_eq_rev,
    Finset.prod_range_reflect (fun j ↦ (M j : ℝ)) n]

/-- Daubechies' localization operator for the reverse-ordered indexed Cantor set
`literalIndexedCantorSet`. -/
noncomputable def literalIndexedDaubechiesCantorOp (n : ℕ) (R : ℝ) (M : ℕ → ℕ)
    (A : ℕ → Finset ℕ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Gabor.localizationOperator
    (Gabor.radialLocalizationWeight
      (Set.indicator (literalIndexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))))
    Gabor.gaussianWindowLp

theorem literalIndexedDaubechiesCantorOp_eq_rev (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    literalIndexedDaubechiesCantorOp n R M A =
      indexedDaubechiesCantorOp n R (fun j ↦ M (n - 1 - j)) (fun j ↦ A (n - 1 - j)) := by
  rw [literalIndexedDaubechiesCantorOp, indexedDaubechiesCantorOp_def,
    literalIndexedCantorSet_eq_rev]

/-- The `k`-th eigenvalue of `literalIndexedDaubechiesCantorOp n R M A`. -/
noncomputable def literalIndexedCantorEigenvalue (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (k : ℕ) : ℝ :=
  Gabor.radialLocalizationEigenvalue
    (Set.indicator (literalIndexedCantorSet n (R ^ 2) M A) (fun _ ↦ (1 : ℝ))) k

theorem literalIndexedCantorEigenvalue_eq_rev (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (k : ℕ) :
    literalIndexedCantorEigenvalue n R M A k =
      indexedCantorEigenvalue n R (fun j ↦ M (n - 1 - j)) (fun j ↦ A (n - 1 - j)) k := by
  rw [literalIndexedCantorEigenvalue, indexedCantorEigenvalue_apply,
    literalIndexedCantorSet_eq_rev]

/-- Counterexample at `n = 2` (`M₀ = 2`, `M₁ = 3`, `A₀ = {0}`, `A₁ = {0, 1}`, `R = 1`) showing
that the reverse-ordered discrete indexed Cantor set fails the multiplicative zeroth-eigenvalue
recursion. -/
theorem errata_literal_eq41_recursion_fails_at_n2 :
    let M : ℕ → ℕ := fun j ↦ if j = 0 then 2 else 3
    let A : ℕ → Finset ℕ := fun j ↦ if j = 0 then {0} else {0, 1}
    let R : ℝ := 1
    literalIndexedCantorEigenvalue 2 R M A 0 ≠
      relativeArea 0 (M 1) (A 1) 0 (Real.pi * R ^ 2 / (M 0 : ℝ)) *
        literalIndexedCantorEigenvalue 1 R M A 0 := by
  intro M A R
  rw [literalIndexedCantorEigenvalue_eq_rev, literalIndexedCantorEigenvalue_eq_rev]
  have hAcan : ∀ j : ℕ, A j = canonicalAlphabet (A j).card := fun j ↦ by
    by_cases hj : j = 0 <;> simp only [A, hj, ↓reduceIte, canonicalAlphabet_def] <;> decide
  have hMrev2 : ∀ j < 2, 0 < M (2 - 1 - j) := fun j _ ↦ by
    by_cases h : 2 - 1 - j = 0 <;> simp [M, h]
  have hArev2 : ∀ j < 2, A (2 - 1 - j) ⊆ Finset.range (M (2 - 1 - j)) := fun j _ ↦ by
    by_cases h : 2 - 1 - j = 0 <;> simp only [M, A, h, ↓reduceIte] <;> decide
  have hMrev1 : ∀ j < 1, 0 < M (1 - 1 - j) := fun j _ ↦ by simp [M]
  have hArev1 : ∀ j < 1, A (1 - 1 - j) ⊆ Finset.range (M (1 - 1 - j)) := fun j _ ↦ by simp [M, A]
  have hAeq2 : (fun j ↦ A (2 - 1 - j)) = fun j ↦ canonicalAlphabet (A (2 - 1 - j)).card :=
    funext fun j ↦ hAcan (2 - 1 - j)
  have hAeq1 : (fun j ↦ A (1 - 1 - j)) = fun j ↦ canonicalAlphabet (A (1 - 1 - j)).card :=
    funext fun j ↦ hAcan (1 - 1 - j)
  rw [hAeq2, indexedCantorEigenvalue_zero_canonical_eq_prod 2 zero_lt_one hMrev2 hArev2,
    hAeq1, indexedCantorEigenvalue_zero_canonical_eq_prod 1 zero_lt_one hMrev1 hArev1,
    hAcan 1, relativeArea_zero_canonical_eq]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, div_one, R, M, A,
    relativeAreaCanonicalZero_apply]
  norm_num
  set x : ℝ := Real.exp (-(Real.pi / 6))
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hp6 : Real.exp (-Real.pi) = x ^ 6 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hp3 : Real.exp (-(Real.pi / 2)) = x ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hp2 : Real.exp (-(Real.pi / 3)) = x ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hp4 : Real.exp (-(2 / 3 * Real.pi)) = x ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hp1 : Real.exp (-(1 / 2 * (Real.pi / 3))) = x := by congr 1; ring
  have hp3' : Real.exp (-(1 / 2 * Real.pi)) = x ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hp6, hp4, hp2, hp1, hp3', hp3]
  have hx6 : x ^ 6 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
  have hx3 : x ^ 3 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
  have hx2 : x ^ 2 < 1 := pow_lt_one₀ hx0.le hx1 (by decide)
  intro heq
  field_simp [ne_of_gt (sub_pos.mpr hx2), ne_of_gt (sub_pos.mpr hx3),
    ne_of_gt (sub_pos.mpr hx6)] at heq
  have hfac : (1 - x ^ 4) * (1 - x) - (1 - x ^ 2) ^ 2 = -x * (1 - x ^ 2) * (1 - x) ^ 2 := by ring
  have h2 : 0 < 1 - x ^ 2 := sub_pos.mpr hx2
  have hsq : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1.ne')
  have hneg : -x * (1 - x ^ 2) * (1 - x) ^ 2 < 0 := by
    have : 0 < x * (1 - x ^ 2) * (1 - x) ^ 2 := mul_pos (mul_pos hx0 h2) hsq
    linarith
  linarith

/-- Universal vanishing for the reverse-ordered indexed Cantor localization operator: for every
sequence of bases `M_j ≥ 2`, alphabets with `|A_j| / M_j ≤ ε < 1`, and square-root radius
`π R(n)^2 = γ √(∏_{j < n} M_j)`, the operator norm converges to `0` as `n → ∞`. -/
theorem errata_literal_eq41_opNorm_tendsto_zero {γ ε : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε)
    (hε1 : ε < 1) {M : ℕ → ℕ} (hM : ∀ j, 2 ≤ M j) {A : ℕ → Finset ℕ}
    (hA : ∀ j, A j ⊆ Finset.range (M j))
    (hcard : ∀ j, ((A j).card : ℝ) / (M j : ℝ) ≤ ε)
    {R : ℕ → ℝ}
    (hR : ∀ n, Real.pi * (R n) ^ 2 = γ * Real.sqrt (∏ j ∈ Finset.range n, (M j : ℝ))) :
    Filter.Tendsto (fun n ↦ ‖literalIndexedDaubechiesCantorOp n (R n) M A‖)
      Filter.atTop (nhds 0) := by
  set q : ℝ := relativeAreaCanonicalZero ε γ
  have hq0 : 0 < q := relativeAreaCanonicalZero_pos hε0 hγ
  have hq1 : q < 1 := relativeAreaCanonicalZero_lt_one hε1 hγ
  rw [Metric.tendsto_atTop]
  intro η hη
  have hq_tends : Filter.Tendsto (fun K : ℕ ↦ 2 * q ^ K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul 2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hq_tends (η / 2) (half_pos hη)
  have h2qK : 2 * q ^ K < η := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; linarith
  set QK : ℝ := ∏ m ∈ Finset.range K, (M m : ℝ)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (QK ^ 2))
  refine ⟨max K N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
    literalIndexedDaubechiesCantorOp_eq_rev]
  have hKn : K ≤ n := le_trans (le_max_left K N₁) hn
  have hN₁n : N₁ ≤ n := le_trans (le_max_right K N₁) hn
  set M' : ℕ → ℕ := fun j ↦ M (n - 1 - j)
  set A' : ℕ → Finset ℕ := fun j ↦ A (n - 1 - j)
  have hM'pos : ∀ j, 0 < M' j := fun j ↦ lt_of_lt_of_le (by decide) (hM _)
  have hRabs_pos : 0 < |R n| := by
    have hP : 0 < ∏ j ∈ Finset.range n, (M j : ℝ) :=
      Finset.prod_pos fun j _ ↦ by exact_mod_cast lt_of_lt_of_le (by decide) (hM j)
    have h1 : 0 < Real.pi * (R n) ^ 2 := by rw [hR n]; exact mul_pos hγ (Real.sqrt_pos.mpr hP)
    exact abs_pos.mpr (sq_pos_iff.mp ((mul_pos_iff_of_pos_left Real.pi_pos).mp h1))
  have hR'sq : Real.pi * |R n| ^ 2 = γ * Real.sqrt (∏ j ∈ Finset.range n, (M' j : ℝ)) := by
    rw [sq_abs, hR n, Finset.prod_range_reflect (fun j ↦ (M j : ℝ)) n]
  have hop_le : ‖indexedDaubechiesCantorOp n (R n) M' A'‖ ≤
      2 * indexedCantorEigenvalue n |R n| M' (fun j ↦ canonicalAlphabet (A' j).card) 0 := by
    refine (indexed_operator_norm_eigenvalue_bound n (R n) (fun j _ ↦ hM'pos j)
      (fun j _ ↦ hA _)).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    rw [indexedCantorEigenvalue_eq_setIntegral, indexedCantorEigenvalue_eq_setIntegral, sq_abs]
  rw [indexedCantorEigenvalue_zero_canonical_eq_sqrt_prod n hRabs_pos
    (fun j _ ↦ hM'pos j) (fun j _ ↦ hA _) hR'sq] at hop_le
  set f : ℕ → ℝ := fun j ↦
    relativeAreaCanonicalZero (((A' j).card : ℝ) / (M' j : ℝ))
      (γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M' l : ℝ)) / (∏ l ∈ Finset.range j, (M' l : ℝ))))
  have hTpos : ∀ j ∈ Finset.range n,
      0 < γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M' l : ℝ)) /
        (∏ l ∈ Finset.range j, (M' l : ℝ))) := fun j _ ↦
    mul_pos hγ (Real.sqrt_pos.mpr (div_pos
      (Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hM'pos l))
      (Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hM'pos l))))
  have hf0 : ∀ j ∈ Finset.range n, 0 ≤ f j := fun j hj ↦
    relativeAreaCanonicalZero_nonneg (by positivity) (hTpos j hj)
  have hf1 : ∀ j ∈ Finset.range n, f j ≤ 1 := fun j hj ↦
    relativeAreaCanonicalZero_le_one ((hcard _).trans hε1.le) (hTpos j hj)
  set T : Finset ℕ := Finset.Ico (n - K) n
  have hTsub : T ⊆ Finset.range n := fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hPn_ge : QK ^ 2 ≤ ∏ m ∈ Finset.range n, (M m : ℝ) := by
    calc QK ^ 2 ≤ (2 : ℝ) ^ n := hN₁ n hN₁n
      _ = ∏ _m ∈ Finset.range n, (2 : ℝ) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ m ∈ Finset.range n, (M m : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) (fun m _ ↦ by exact_mod_cast hM m)
  have hf_le_q : ∀ j ∈ T, f j ≤ q := fun j hj ↦ by
    have hj_ge : n - K ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < n := (Finset.mem_Ico.mp hj).2
    have hIco_rev : ∏ l ∈ Finset.Ico j n, (M' l : ℝ) = ∏ m ∈ Finset.range (n - j), (M m : ℝ) := by
      refine Finset.prod_bij (fun l _ ↦ n - 1 - l) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
        (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Ico] at hl; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_Ico] at hl₁ hl₂; omega
      · simp only [Finset.mem_range] at hm
        exact ⟨n - 1 - m, by simp only [Finset.mem_Ico]; omega, by omega⟩
    have hsplit : (∏ l ∈ Finset.range j, (M' l : ℝ)) * (∏ l ∈ Finset.Ico j n, (M' l : ℝ)) =
        ∏ m ∈ Finset.range n, (M m : ℝ) := by
      rw [Finset.prod_range_mul_prod_Ico (fun l ↦ (M' l : ℝ)) hj_lt.le,
        Finset.prod_range_reflect (fun m ↦ (M m : ℝ)) n]
    have hQr_le : ∏ m ∈ Finset.range (n - j), (M m : ℝ) ≤ ∏ m ∈ Finset.range K, (M m : ℝ) := by
      have hsub : Finset.range (n - j) ⊆ Finset.range K := Finset.range_mono (by omega)
      rw [← Finset.prod_sdiff hsub]
      simpa using mul_le_mul_of_nonneg_right
        (one_le_finset_prod _ fun m _ ↦ by exact_mod_cast le_trans (by decide : 1 ≤ 2) (hM m))
        (Finset.prod_nonneg fun m _ ↦ Nat.cast_nonneg _)
    have hPnum_pos : 0 < ∏ l ∈ Finset.Ico j n, (M' l : ℝ) :=
      Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hM'pos l)
    have hPden_pos : 0 < ∏ l ∈ Finset.range j, (M' l : ℝ) :=
      Finset.prod_pos fun l _ ↦ Nat.cast_pos.mpr (hM'pos l)
    have hratio_le : (∏ l ∈ Finset.Ico j n, (M' l : ℝ)) /
        (∏ l ∈ Finset.range j, (M' l : ℝ)) ≤ 1 := by
      rw [div_le_one hPden_pos]
      have hsq : (∏ l ∈ Finset.Ico j n, (M' l : ℝ)) ^ 2 ≤
          (∏ l ∈ Finset.range j, (M' l : ℝ)) * (∏ l ∈ Finset.Ico j n, (M' l : ℝ)) := by
        rw [hsplit, hIco_rev]
        exact (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hQr_le 2).trans
          hPn_ge
      nlinarith
    have hT_le : γ * Real.sqrt ((∏ l ∈ Finset.Ico j n, (M' l : ℝ)) /
        (∏ l ∈ Finset.range j, (M' l : ℝ))) ≤ γ := by
      simpa using mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio_le) hγ.le
    exact (relativeAreaCanonicalZero_mono_param (hcard _) (hTpos j (hTsub hj))).trans
      (monotoneOn_relativeAreaCanonicalZero hε0.le hε1.le (hTpos j (hTsub hj)) hγ hT_le)
  have hprod_le : ∏ j ∈ Finset.range n, f j ≤ q ^ K := by
    have hcardT : T.card = K := by rw [Nat.card_Ico]; omega
    exact (prod_le_prod_subset_of_mem_Icc hTsub hf0 hf1).trans
      ((Finset.prod_le_prod₀ (fun j hj ↦ hf0 j (hTsub hj)) hf_le_q).trans_eq
        (by rw [Finset.prod_const, hcardT]))
  have hpref : 1 - Real.exp (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M' j : ℝ)))) ≤ 1 := by
    linarith [Real.exp_pos (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M' j : ℝ))))]
  have hfinal : ‖indexedDaubechiesCantorOp n (R n) M' A'‖ ≤ 2 * q ^ K := by
    calc ‖indexedDaubechiesCantorOp n (R n) M' A'‖
        ≤ 2 * ((1 - Real.exp (-(γ * Real.sqrt (∏ j ∈ Finset.range n, (M' j : ℝ))))) *
            ∏ j ∈ Finset.range n, f j) := hop_le
      _ ≤ 2 * (1 * q ^ K) := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right hpref (Finset.prod_nonneg hf0)).trans
            (by simpa using hprod_le)) two_pos.le
      _ = 2 * q ^ K := by ring
  exact lt_of_le_of_lt hfinal h2qK

end

end Papers.arxiv_2104_10976
