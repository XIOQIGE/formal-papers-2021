module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safari Mukeru, "Some applications of the
   Menshov-Rademacher theorem", arXiv:2103.09594, https://arxiv.org/abs/2103.09594, DOI:
   https://doi.org/10.5802/crmath.225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09594.MenshovRademacher
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Particular Cases of the Generalized Menshov–Rademacher Theorem

Formalization of Section 4 ("Some important particular cases": Corollaries 1, 2, and 3) of
Safari Mukeru, *Some applications of the Menshov–Rademacher theorem* (`arXiv:2103.09594`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.09594».corollary1_negatively_correlated`: almost sure convergence for
  negatively correlated real `L²` random variables with unit second moments (Corollary 1).
- `Papers.«arxiv-2103.09594».corollary2_bounded_weighted_gram`: almost sure convergence when
  the weighted Gram matrix `|γ(n, m)| n^{-b} m^{-b}` defines a bounded operator on `ℓ²`
  (Corollary 2).
- `Papers.«arxiv-2103.09594».corollary2_bounded_gram`: `b = 0` specialization of Corollary 2.
- `Papers.«arxiv-2103.09594».corollary2_circle_L2`: `L²(𝕋)` specialization of Corollary 2.
- `Papers.«arxiv-2103.09594».schur_test_bounded_operator`: symmetric Schur test producing a
  bounded linear operator on `ℓ²(ℕ⁺, ℝ)`.
- `Papers.«arxiv-2103.09594».corollary3_power_decay_gram` and
  `Papers.«arxiv-2103.09594».corollary3_unit_second_moment`: repaired power-decay correlation
  criterion (Corollary 3, with `0 ≤ b` and bounded diagonal).
- `Papers.«arxiv-2103.09594».counterexample_corollary3_neg_b`: counterexample showing that the
  literal statement of Corollary 3 without `0 ≤ b` fails on `(AddCircle 1, haarAddCircle)`.
- `Papers.«arxiv-2103.09594».corollary1_nonvacuous_witness` and
  `Papers.«arxiv-2103.09594».corollary3_nonvacuous_witness`: explicit non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators ENNReal
open MeasureTheory Filter AddCircle

/-! ### Auxiliary `ℓ²`, real-embedding, and `ℕ⁺` arithmetic helpers -/

private lemma lp_two_summable_sq (u : lp (fun _ : ℕ+ ↦ ℝ) 2) :
    Summable fun n : ℕ+ ↦ (u n) ^ 2 := by
  have h := (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  exact h.congr fun n ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma lp_two_norm_sq_eq_tsum (u : lp (fun _ : ℕ+ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = ∑' n : ℕ+, (u n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at h
  calc ‖u‖ ^ 2
      = ‖u‖ ^ (2 : ℝ) := (Real.rpow_two ‖u‖).symm
    _ = ∑' n : ℕ+, ‖u n‖ ^ (2 : ℝ) := h
    _ = ∑' n : ℕ+, (u n) ^ 2 := by
        congr 1; ext n; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma memℓp_two_of_sum_sq_le {f : ℕ+ → ℝ} {C : ℝ}
    (h : ∀ s : Finset ℕ+, ∑ n ∈ s, (f n) ^ 2 ≤ C) : Memℓp f 2 := by
  refine memℓp_gen' (C := C) fun s ↦ ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have heq : ∑ n ∈ s, ‖f n‖ ^ (2 : ℝ) = ∑ n ∈ s, (f n) ^ 2 :=
    Finset.sum_congr rfl fun n _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact h s

private lemma lp_two_norm_le_of_sum_sq_le {u : lp (fun _ : ℕ+ ↦ ℝ) 2} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ s : Finset ℕ+, ∑ n ∈ s, (u n) ^ 2 ≤ B ^ 2) : ‖u‖ ≤ B := by
  have hsq : ‖u‖ ^ 2 ≤ B ^ 2 := by
    rw [lp_two_norm_sq_eq_tsum]
    exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h
  nlinarith [norm_nonneg u]

private lemma memLp_of_integral_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_meas : AEStronglyMeasurable f P) (hf_sq : ∫ ω, (f ω) ^ 2 ∂P = 1) :
    MemLp f 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hf_meas]
  have heq : (fun ω ↦ ‖f ω‖ ^ 2) = fun ω ↦ (f ω) ^ 2 := by
    ext ω; rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  by_contra hnot
  have h0 : ∫ ω, (f ω) ^ 2 ∂P = 0 := integral_undef hnot
  linarith

private lemma memLp_ofReal_two {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp (fun ω ↦ (f ω : 𝕜)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (f ω : 𝕜)) P :=
    RCLike.ofRealCLM.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
  simp [Real.norm_eq_abs]

private lemma gramEntry_ofReal {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (n m : ℕ) :
    gramEntry P (fun k ω ↦ (X k ω : 𝕜)) n m = ((∫ ω, X n ω * X m ω ∂P : ℝ) : 𝕜) := by
  rw [gramEntry_def]
  have hpt : (fun ω ↦ (X n ω : 𝕜) * starRingEnd 𝕜 (X m ω : 𝕜)) =
      fun ω ↦ ((X n ω * X m ω : ℝ) : 𝕜) := by
    ext ω
    rw [RCLike.conj_ofReal, RCLike.ofReal_mul]
  rw [hpt]
  exact integral_ofReal

private lemma integral_fourier_ne_zero (n : ℤ) (hn : n ≠ 0) :
    ∫ t : AddCircle (1 : ℝ), (fourier (T := (1 : ℝ)) n t : ℂ) ∂haarAddCircle = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
    (fourier_add_half_inv_index hn (by norm_num : (0 : ℝ) < 1))

private lemma gramEntry_fourier_pnat_eq_zero {n m : ℕ+} (hne : n ≠ m) :
    gramEntry haarAddCircle (fun k t ↦ (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ)) n m = 0 := by
  rw [gramEntry_def]
  change ∫ t : AddCircle (1 : ℝ),
    (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ) *
      starRingEnd ℂ (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ) ∂haarAddCircle = 0
  rw [gramEntry_fourier, circleMeasureFourier_def]
  have hneZ : ((n : ℕ) : ℤ) - ((m : ℕ) : ℤ) ≠ 0 := by
    intro h
    exact hne (PNat.eq (Int.ofNat.inj (sub_eq_zero.mp h)))
  exact integral_fourier_ne_zero _ hneZ

private lemma div_two_rpow_neg {x α : ℝ} (hx : 0 ≤ x) :
    (x / 2) ^ (-α) = (2 : ℝ) ^ α * x ^ (-α) := by
  rw [div_eq_mul_inv, Real.mul_rpow hx (by norm_num), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]

private lemma abs_pnat_sub_eq_sub_of_lt {n m : ℕ+} (hlt : (m : ℕ) < (n : ℕ)) :
    |(n : ℝ) - (m : ℝ)| = (((n : ℕ) - (m : ℕ) : ℕ) : ℝ) := by
  have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
  rw [abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub hlt.le]

private lemma one_le_abs_pnat_sub {n m : ℕ+} (hne : n ≠ m) :
    (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
  have hne' : (n : ℕ) ≠ (m : ℕ) := fun h ↦ hne (PNat.eq h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · rw [abs_sub_comm, abs_pnat_sub_eq_sub_of_lt hlt]
    exact_mod_cast (Nat.sub_pos_of_lt hlt)
  · rw [abs_pnat_sub_eq_sub_of_lt hgt]
    exact_mod_cast (Nat.sub_pos_of_lt hgt)

/-! ### Corollary 1: Negatively correlated real `L²` random variables -/

/-- **Corollary 1** (`main.tex:221-224`, label: `th02`): almost sure convergence for a series of
negatively correlated real `L²` random variables with unit second moments under the weighted `ℓ²`
log condition `∑ |a_n|² (log₂(n + 1))² < ∞`. -/
theorem corollary1_negatively_correlated {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) P)
    (hX_sq : ∀ n : ℕ+, ∫ ω, (X n ω) ^ 2 ∂P = 1)
    (hneg : ∀ n m : ℕ+, n ≠ m → ∫ ω, X n ω * X m ω ∂P ≤ 0)
    (ha : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2 * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) :
    Summable (menshovWeight P a (fun n ω ↦ (X n ω : 𝕜))) ∧
      ∀ᵐ ω ∂P, ∃ S : 𝕜,
        Tendsto (fun N : ℕ ↦ partialSum a (fun n ω ↦ (X n ω : 𝕜)) N ω) atTop (nhds S) := by
  let Xk : ℕ → Ω → 𝕜 := fun n ω ↦ (X n ω : 𝕜)
  have hX_mem : ∀ n : ℕ+, MemLp (X n) 2 P := fun n ↦
    memLp_of_integral_sq_eq_one (hX_meas n) (hX_sq n)
  have hXk_mem : ∀ n : ℕ+, MemLp (Xk n) 2 P := fun n ↦ memLp_ofReal_two (hX_mem n)
  let c : ℕ+ → ℝ := fun n ↦ ‖a n‖ * Real.logb 2 ((n : ℝ) + 1)
  have hc_sq_sum : Summable fun n : ℕ+ ↦ (c n) ^ 2 :=
    ha.congr fun n ↦ by dsimp only [c]; ring
  have hgram_diag : ∀ n : ℕ+, ‖gramEntry P Xk n n‖ = 1 := fun n ↦ by
    rw [gramEntry_ofReal (X := X) n n, RCLike.norm_ofReal]
    have hmul : (fun ω ↦ X n ω * X n ω) = fun ω ↦ (X n ω) ^ 2 := by ext ω; ring
    rw [hmul, hX_sq n, abs_one]
  have hgram_off : ∀ n m : ℕ+, n ≠ m →
      ‖gramEntry P Xk n m‖ = -(∫ ω, X n ω * X m ω ∂P) := fun n m hne ↦ by
    rw [gramEntry_ofReal (X := X) n m, RCLike.norm_ofReal, abs_of_nonpos (hneg n m hne)]
  have hweight_eq : ∀ p : ℕ+ × ℕ+,
      menshovWeight P a Xk p = c p.1 * c p.2 * ‖gramEntry P Xk p.1 p.2‖ := fun p ↦ by
    rw [menshovWeight_def]; dsimp only [c]; ring
  have hL : Summable (menshovWeight P a Xk) := by
    refine summable_of_sum_le (c := 2 * ∑' n : ℕ+, (c n) ^ 2)
      (fun p ↦ menshovWeight_nonneg P a Xk p) fun F ↦ ?_
    let s : Finset ℕ+ := F.image Prod.fst ∪ F.image Prod.snd
    have hF_sub : F ⊆ s ×ˢ s := fun p hp ↦ Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
    have hterm_int : ∀ n ∈ s, ∀ m ∈ s,
        Integrable (fun ω ↦ c n * c m * (X n ω * X m ω)) P :=
      fun n _ m _ ↦ ((hX_mem n).integrable_mul (hX_mem m)).const_mul _
    have hquad_nonneg :
        0 ≤ ∑ n ∈ s, ∑ m ∈ s, c n * c m * ∫ ω, X n ω * X m ω ∂P := by
      have hexp : (fun ω ↦ (∑ n ∈ s, c n * X n ω) ^ 2) =
          fun ω ↦ ∑ n ∈ s, ∑ m ∈ s, c n * c m * (X n ω * X m ω) := by
        ext ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hint : ∫ ω, (∑ n ∈ s, c n * X n ω) ^ 2 ∂P =
          ∑ n ∈ s, ∑ m ∈ s, c n * c m * ∫ ω, X n ω * X m ω ∂P := by
        rw [hexp, integral_finsetSum s fun n hn ↦
          integrable_finsetSum s fun m hm ↦ hterm_int n hn m hm]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [integral_finsetSum s fun m hm ↦ hterm_int n hn m hm]
        exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
      rw [← hint]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have hbound_sq :
        ∑ n ∈ s, ∑ m ∈ s, c n * c m * ‖gramEntry P Xk n m‖ ≤
          2 * ∑ n ∈ s, (c n) ^ 2 := by
      have hterm_rel : ∀ n ∈ s, ∀ m ∈ s,
          c n * c m * ‖gramEntry P Xk n m‖ + c n * c m * ∫ ω, X n ω * X m ω ∂P =
            if n = m then 2 * (c n) ^ 2 else 0 := fun n _ m _ ↦ by
        split_ifs with hnm
        · subst hnm
          have hmul : (fun ω ↦ X n ω * X n ω) = fun ω ↦ (X n ω) ^ 2 := by ext ω; ring
          rw [hgram_diag n, hmul, hX_sq n]; ring
        · rw [hgram_off n m hnm]; ring
      have hsum_add :
          (∑ n ∈ s, ∑ m ∈ s, c n * c m * ‖gramEntry P Xk n m‖) +
            (∑ n ∈ s, ∑ m ∈ s, c n * c m * ∫ ω, X n ω * X m ω ∂P) =
          2 * ∑ n ∈ s, (c n) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ n ∈ s,
                ((∑ m ∈ s, c n * c m * ‖gramEntry P Xk n m‖) +
                  ∑ m ∈ s, c n * c m * ∫ ω, X n ω * X m ω ∂P)
            = ∑ n ∈ s, ∑ m ∈ s,
                (c n * c m * ‖gramEntry P Xk n m‖ +
                  c n * c m * ∫ ω, X n ω * X m ω ∂P) :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
          _ = ∑ n ∈ s, ∑ m ∈ s, (if n = m then 2 * (c n) ^ 2 else 0) :=
              Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦
                hterm_rel n hn m hm
          _ = ∑ n ∈ s, 2 * (c n) ^ 2 := Finset.sum_congr rfl fun n hn ↦ by simp [hn]
          _ = 2 * ∑ n ∈ s, (c n) ^ 2 := (Finset.mul_sum s _ _).symm
      linarith
    calc ∑ p ∈ F, menshovWeight P a Xk p
        ≤ ∑ p ∈ s ×ˢ s, menshovWeight P a Xk p :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun p _ _ ↦ menshovWeight_nonneg P a Xk p
      _ = ∑ n ∈ s, ∑ m ∈ s, c n * c m * ‖gramEntry P Xk n m‖ := by
          rw [Finset.sum_product]
          exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ hweight_eq (n, m)
      _ ≤ 2 * ∑ n ∈ s, (c n) ^ 2 := hbound_sq
      _ ≤ 2 * ∑' n : ℕ+, (c n) ^ 2 := by
          gcongr; exact hc_sq_sum.sum_le_tsum s fun _ _ ↦ sq_nonneg _
  exact ⟨hL, (theorem1_ae_convergent_and_maximal_bound hXk_mem hL).1⟩

/-! ### Corollary 2: Bounded weighted Gram operators on `ℓ²` -/

/-- **Corollary 2** (`main.tex:238-250`, Eq. (2), label: `VK1`): almost sure convergence when the
weighted Gram matrix `‖γ(n, m)‖ n^{-b} m^{-b}` (`b ≥ 0`) represents a bounded linear operator on
`ℓ²(ℕ⁺, ℝ)` and `∑ |a_n|² n^{2b} (log₂(n + 1))² < ∞`. -/
theorem corollary2_bounded_weighted_gram {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {b : ℝ}
    (_hb : 0 ≤ b) (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (T : lp (fun _ : ℕ+ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2)
    (hT : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      HasSum (fun m : ℕ+ ↦ ‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * u m)
        (T u n))
    (ha : Summable fun n : ℕ+ ↦
      ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) :
    Summable (menshovWeight P a X) ∧
      ∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a X N ω) atTop (nhds S) := by
  let u_fn : ℕ+ → ℝ := fun n ↦ ‖a n‖ * (n : ℝ) ^ b * Real.logb 2 ((n : ℝ) + 1)
  have hu_nonneg : ∀ n : ℕ+, 0 ≤ u_fn n := fun n ↦ by
    have hlog : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      le_trans zero_le_one (one_le_logb_two_pnat_add_one n)
    dsimp only [u_fn]; positivity
  have hu_sq : ∀ n : ℕ+, (u_fn n) ^ 2 =
      ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := fun n ↦ by
    dsimp only [u_fn]
    have hpow : ((n : ℝ) ^ b) ^ 2 = (n : ℝ) ^ (2 * b) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, mul_comm]
    calc (‖a n‖ * (n : ℝ) ^ b * Real.logb 2 ((n : ℝ) + 1)) ^ 2
        = ‖a n‖ ^ 2 * ((n : ℝ) ^ b) ^ 2 * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by ring
      _ = ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by rw [hpow]
  have hu_mem : Memℓp u_fn 2 := by
    refine memℓp_two_of_sum_sq_le
      (C := ∑' n : ℕ+, ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2)
      fun s ↦ ?_
    simp_rw [hu_sq]
    exact ha.sum_le_tsum s fun n _ ↦ by
      have hlog : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
        le_trans zero_le_one (one_le_logb_two_pnat_add_one n)
      positivity
  let u : lp (fun _ : ℕ+ ↦ ℝ) 2 := ⟨u_fn, hu_mem⟩
  have hweight_eq : ∀ n m : ℕ+,
      menshovWeight P a X (n, m) =
        u n * (‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * u m) := fun n m ↦ by
    rw [menshovWeight_def]
    have hn_cancel : (n : ℝ) ^ b * (n : ℝ) ^ (-b) = 1 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr n.pos), add_neg_cancel, Real.rpow_zero]
    have hm_cancel : (m : ℝ) ^ b * (m : ℝ) ^ (-b) = 1 := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr m.pos), add_neg_cancel, Real.rpow_zero]
    change _ = u_fn n * (‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * u_fn m)
    dsimp only [u_fn]
    calc ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ *
            Real.logb 2 ((n : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 1)
        = ‖a n‖ * ‖a m‖ * ‖gramEntry P X n m‖ *
            Real.logb 2 ((n : ℝ) + 1) * Real.logb 2 ((m : ℝ) + 1) *
            ((n : ℝ) ^ b * (n : ℝ) ^ (-b)) * ((m : ℝ) ^ b * (m : ℝ) ^ (-b)) := by
          rw [hn_cancel, hm_cancel, mul_one, mul_one]
      _ = ‖a n‖ * (n : ℝ) ^ b * Real.logb 2 ((n : ℝ) + 1) *
            (‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) *
              (‖a m‖ * (m : ℝ) ^ b * Real.logb 2 ((m : ℝ) + 1))) := by ring
  have hL : Summable (menshovWeight P a X) := by
    refine summable_of_sum_le (c := ‖T‖ * ‖u‖ ^ 2)
      (fun p ↦ menshovWeight_nonneg P a X p) fun F ↦ ?_
    let s : Finset ℕ+ := F.image Prod.fst ∪ F.image Prod.snd
    have hF_sub : F ⊆ s ×ˢ s := fun p hp ↦ Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
    have hrow : ∀ n ∈ s,
        ∑ m ∈ s, menshovWeight P a X (n, m) ≤ u n * T u n := fun n _ ↦ by
      have hsum_le :
          ∑ m ∈ s, ‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * u m ≤ T u n := by
        rw [← (hT u n).tsum_eq]
        exact (hT u n).summable.sum_le_tsum s fun m _ ↦ by have := hu_nonneg m; positivity
      calc ∑ m ∈ s, menshovWeight P a X (n, m)
          = ∑ m ∈ s, u n * (‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * u m) :=
            Finset.sum_congr rfl fun m _ ↦ hweight_eq n m
        _ = u n * ∑ m ∈ s, ‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * u m :=
            (Finset.mul_sum s _ _).symm
        _ ≤ u n * T u n := mul_le_mul_of_nonneg_left hsum_le (hu_nonneg n)
    have hcs : ∑ n ∈ s, u n * T u n ≤ ‖u‖ * ‖T u‖ := by
      have hsq : (∑ n ∈ s, u n * T u n) ^ 2 ≤ (‖u‖ * ‖T u‖) ^ 2 := by
        calc (∑ n ∈ s, u n * T u n) ^ 2
            ≤ (∑ n ∈ s, (u n) ^ 2) * (∑ n ∈ s, (T u n) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ u n) (fun n ↦ T u n)
          _ ≤ (∑' n : ℕ+, (u n) ^ 2) * (∑' n : ℕ+, (T u n) ^ 2) :=
              mul_le_mul ((lp_two_summable_sq u).sum_le_tsum s fun _ _ ↦ sq_nonneg _)
                ((lp_two_summable_sq (T u)).sum_le_tsum s fun _ _ ↦ sq_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (tsum_nonneg fun _ ↦ sq_nonneg _)
          _ = ‖u‖ ^ 2 * ‖T u‖ ^ 2 := by
              rw [← lp_two_norm_sq_eq_tsum u, ← lp_two_norm_sq_eq_tsum (T u)]
          _ = (‖u‖ * ‖T u‖) ^ 2 := by ring
      have hprod_nn : 0 ≤ ‖u‖ * ‖T u‖ := mul_nonneg (norm_nonneg u) (norm_nonneg (T u))
      nlinarith
    calc ∑ p ∈ F, menshovWeight P a X p
        ≤ ∑ p ∈ s ×ˢ s, menshovWeight P a X p :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun p _ _ ↦ menshovWeight_nonneg P a X p
      _ = ∑ n ∈ s, ∑ m ∈ s, menshovWeight P a X (n, m) := Finset.sum_product _ _ _
      _ ≤ ∑ n ∈ s, u n * T u n := Finset.sum_le_sum hrow
      _ ≤ ‖u‖ * ‖T u‖ := hcs
      _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u)
      _ = ‖T‖ * ‖u‖ ^ 2 := by ring
  exact ⟨hL, (theorem1_ae_convergent_and_maximal_bound hX hL).1⟩

/-- Specialization of the bounded-Gram convergence criterion to `b = 0`. -/
theorem corollary2_bounded_gram {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜}
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (T : lp (fun _ : ℕ+ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2)
    (hT : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      HasSum (fun m : ℕ+ ↦ ‖gramEntry P X n m‖ * u m) (T u n))
    (ha : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2 * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) :
    Summable (menshovWeight P a X) ∧
      ∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a X N ω) atTop (nhds S) :=
  corollary2_bounded_weighted_gram (b := 0) le_rfl hX T
    (fun u n ↦ by simpa using hT u n) (by simpa using ha)

/-- Almost sure convergence in `L²(𝕋)` for a sequence of functions whose Gram matrix
`γ(n, m) = ∫_𝕋 φ_n(x) \overline{φ_m(x)} dx` defines a bounded operator on `ℓ²`. -/
theorem corollary2_circle_L2 {𝕜 : Type*} [RCLike 𝕜]
    {a : ℕ → 𝕜} {φ : ℕ → AddCircle (1 : ℝ) → 𝕜}
    (hφ : ∀ n : ℕ+, MemLp (φ n) 2 haarAddCircle)
    (T : lp (fun _ : ℕ+ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2)
    (hT : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      HasSum (fun m : ℕ+ ↦ ‖gramEntry haarAddCircle φ n m‖ * u m) (T u n))
    (ha : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2 * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) :
    Summable (menshovWeight haarAddCircle a φ) ∧
      ∀ᵐ x ∂haarAddCircle, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a φ N x) atTop (nhds S) :=
  corollary2_bounded_gram hφ T hT ha

/-! ### Symmetric Schur test on `ℓ²(ℕ⁺, ℝ)` -/

/-- Symmetric Schur test: a nonnegative symmetric kernel `β` admitting a positive weight `p`
with uniform row bound `∑_m β(n, m) p(m) ≤ C p(n)` induces a bounded linear operator `T` on
`ℓ²(ℕ⁺, ℝ)` with `‖T‖ ≤ C` represented by `HasSum (fun m ↦ β n m * u m) (T u n)`. -/
theorem schur_test_bounded_operator
    {β : ℕ+ → ℕ+ → ℝ} {p : ℕ+ → ℝ} {C : ℝ}
    (hβ_nonneg : ∀ n m, 0 ≤ β n m)
    (hβ_symm : ∀ n m, β n m = β m n)
    (hp_pos : ∀ n, 0 < p n)
    (hC : 0 ≤ C)
    (hrow : ∀ n, Summable (fun m ↦ β n m * p m) ∧ ∑' m, β n m * p m ≤ C * p n) :
    ∃ T : lp (fun _ : ℕ+ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2,
      ‖T‖ ≤ C ∧ ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
        HasSum (fun m : ℕ+ ↦ β n m * u m) (T u n) := by
  have hg_summ : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      Summable fun m : ℕ+ ↦ β n m * (p n / p m) * (u m) ^ 2 := fun u n ↦ by
    refine summable_of_sum_le (c := C * ‖u‖ ^ 2)
      (fun m ↦ by have := hβ_nonneg n m; have := hp_pos n; have := hp_pos m; positivity)
      fun t ↦ ?_
    have hterm : ∀ m ∈ t, β n m * (p n / p m) * (u m) ^ 2 ≤ C * (u m) ^ 2 := fun m _ ↦ by
      have hle : β m n * p n ≤ C * p m :=
        le_trans (le_of_eq (by rw [← Finset.sum_singleton (f := fun k ↦ β m k * p k) n]) |>.trans
          ((hrow m).1.sum_le_tsum {n} fun k _ ↦
            mul_nonneg (hβ_nonneg m k) (hp_pos k).le)) (hrow m).2
      have hdiv : β n m * (p n / p m) ≤ C := by
        rw [hβ_symm n m, ← mul_div_assoc, div_le_iff₀ (hp_pos m)]
        exact hle
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc ∑ m ∈ t, β n m * (p n / p m) * (u m) ^ 2
        ≤ ∑ m ∈ t, C * (u m) ^ 2 := Finset.sum_le_sum hterm
      _ = C * ∑ m ∈ t, (u m) ^ 2 := (Finset.mul_sum t _ _).symm
      _ ≤ C * ∑' m : ℕ+, (u m) ^ 2 :=
          mul_le_mul_of_nonneg_left ((lp_two_summable_sq u).sum_le_tsum t fun _ _ ↦ sq_nonneg _) hC
      _ = C * ‖u‖ ^ 2 := by rw [← lp_two_norm_sq_eq_tsum u]
  have hrow_abs_sq : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+) (t : Finset ℕ+),
      (∑ m ∈ t, β n m * |u m|) ^ 2 ≤
        C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 := fun u n t ↦ by
    have hsplit : ∀ m : ℕ+, β n m * |u m| =
        Real.sqrt (β n m * p m) * Real.sqrt (β n m * (p m)⁻¹ * (u m) ^ 2) := fun m ↦ by
      have hβm := hβ_nonneg n m
      have hpm := hp_pos m
      rw [← Real.sqrt_mul (mul_nonneg hβm hpm.le)]
      have hprod : β n m * p m * (β n m * (p m)⁻¹ * (u m) ^ 2) = (β n m * |u m|) ^ 2 := by
        rw [mul_pow, sq_abs]; field_simp [hpm.ne']
      rw [hprod, Real.sqrt_sq (mul_nonneg hβm (abs_nonneg _))]
    have hinv_summ : Summable fun m : ℕ+ ↦ β n m * (p m)⁻¹ * (u m) ^ 2 := by
      have hrew : (fun m : ℕ+ ↦ β n m * (p m)⁻¹ * (u m) ^ 2) =
          fun m : ℕ+ ↦ (p n)⁻¹ * (β n m * (p n / p m) * (u m) ^ 2) := by
        ext m; field_simp [(hp_pos n).ne']
      rw [hrew]; exact (hg_summ u n).mul_left _
    have hcs : (∑ m ∈ t, β n m * |u m|) ^ 2 ≤
        (∑ m ∈ t, β n m * p m) * (∑ m ∈ t, β n m * (p m)⁻¹ * (u m) ^ 2) := by
      calc (∑ m ∈ t, β n m * |u m|) ^ 2
          = (∑ m ∈ t, Real.sqrt (β n m * p m) *
              Real.sqrt (β n m * (p m)⁻¹ * (u m) ^ 2)) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun m _ ↦ hsplit m
        _ ≤ (∑ m ∈ t, (Real.sqrt (β n m * p m)) ^ 2) *
              (∑ m ∈ t, (Real.sqrt (β n m * (p m)⁻¹ * (u m) ^ 2)) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ m ∈ t, β n m * p m) * (∑ m ∈ t, β n m * (p m)⁻¹ * (u m) ^ 2) := by
            congr 1
            · exact Finset.sum_congr rfl fun m _ ↦
                Real.sq_sqrt (mul_nonneg (hβ_nonneg n m) (hp_pos m).le)
            · exact Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (by
                have := hβ_nonneg n m; have := hp_pos m; positivity)
    have htsum_eq : p n * ∑' m : ℕ+, β n m * (p m)⁻¹ * (u m) ^ 2 =
        ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 := by
      rw [← tsum_mul_left]; congr 1; ext m; ring
    calc (∑ m ∈ t, β n m * |u m|) ^ 2
        ≤ (∑ m ∈ t, β n m * p m) * (∑ m ∈ t, β n m * (p m)⁻¹ * (u m) ^ 2) := hcs
      _ ≤ (C * p n) * (∑' m : ℕ+, β n m * (p m)⁻¹ * (u m) ^ 2) :=
          mul_le_mul
            (le_trans ((hrow n).1.sum_le_tsum t fun m _ ↦
              mul_nonneg (hβ_nonneg n m) (hp_pos m).le) (hrow n).2)
            (hinv_summ.sum_le_tsum t fun m _ ↦ by
              have := hβ_nonneg n m; have := hp_pos m; positivity)
            (Finset.sum_nonneg fun m _ ↦ by have := hβ_nonneg n m; have := hp_pos m; positivity)
            (mul_nonneg hC (hp_pos n).le)
      _ = C * (p n * ∑' m : ℕ+, β n m * (p m)⁻¹ * (u m) ^ 2) := by ring
      _ = C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 := by rw [htsum_eq]
  have hrow_abs_summ : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      Summable fun m : ℕ+ ↦ β n m * |u m| := fun u n ↦ by
    refine summable_of_sum_le
      (c := Real.sqrt (C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2))
      (fun m ↦ mul_nonneg (hβ_nonneg n m) (abs_nonneg _)) fun t ↦ ?_
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hβ_nonneg n m) (abs_nonneg _))]
    exact Real.sqrt_le_sqrt (hrow_abs_sq u n t)
  have hrow_summ : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      Summable fun m : ℕ+ ↦ β n m * u m := fun u n ↦
    Summable.of_abs ((hrow_abs_summ u n).congr fun m ↦ by
      rw [abs_mul, abs_of_nonneg (hβ_nonneg n m)])
  have hrow_sq_bound : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (n : ℕ+),
      (∑' m : ℕ+, β n m * u m) ^ 2 ≤
        C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 := fun u n ↦ by
    have habs_le : |∑' m : ℕ+, β n m * u m| ≤ ∑' m : ℕ+, β n m * |u m| := by
      have h1 : ‖∑' m : ℕ+, β n m * u m‖ ≤ ∑' m : ℕ+, ‖β n m * u m‖ :=
        norm_tsum_le_tsum_norm (hrow_summ u n).norm
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ_nonneg n _)] using h1
    have htsum_abs_le : ∑' m : ℕ+, β n m * |u m| ≤
        Real.sqrt (C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2) :=
      Real.tsum_le_of_sum_le (fun m ↦ mul_nonneg (hβ_nonneg n m) (abs_nonneg _)) fun t ↦ by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hβ_nonneg n m) (abs_nonneg _))]
        exact Real.sqrt_le_sqrt (hrow_abs_sq u n t)
    have hrhs_nonneg : 0 ≤ C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 :=
      mul_nonneg hC (tsum_nonneg fun m ↦ by
        have := hβ_nonneg n m; have := hp_pos n; have := hp_pos m; positivity)
    calc (∑' m : ℕ+, β n m * u m) ^ 2
        = |∑' m : ℕ+, β n m * u m| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (le_trans habs_le htsum_abs_le) 2
      _ = C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 := Real.sq_sqrt hrhs_nonneg
  have hsum_sq_le : ∀ (u : lp (fun _ : ℕ+ ↦ ℝ) 2) (s : Finset ℕ+),
      ∑ n ∈ s, (∑' m : ℕ+, β n m * u m) ^ 2 ≤ (C * ‖u‖) ^ 2 := fun u s ↦ by
    have hswap : ∑ n ∈ s, ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 ≤ C * ‖u‖ ^ 2 := by
      rw [← Summable.tsum_finsetSum (fun n _ ↦ hg_summ u n)]
      have hpt : ∀ m : ℕ+,
          ∑ n ∈ s, β n m * (p n / p m) * (u m) ^ 2 ≤ C * (u m) ^ 2 := fun m ↦ by
        have hfactor : ∑ n ∈ s, β n m * (p n / p m) * (u m) ^ 2 =
            ((u m) ^ 2 / p m) * ∑ n ∈ s, β m n * p n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by rw [hβ_symm n m]; ring
        rw [hfactor]
        have hcol : ∑ n ∈ s, β m n * p n ≤ C * p m :=
          le_trans ((hrow m).1.sum_le_tsum s fun n _ ↦
            mul_nonneg (hβ_nonneg m n) (hp_pos n).le) (hrow m).2
        calc ((u m) ^ 2 / p m) * ∑ n ∈ s, β m n * p n
            ≤ ((u m) ^ 2 / p m) * (C * p m) :=
              mul_le_mul_of_nonneg_left hcol (div_nonneg (sq_nonneg _) (hp_pos m).le)
          _ = C * (u m) ^ 2 := by field_simp [(hp_pos m).ne']
      have hs_summ : Summable fun m : ℕ+ ↦ ∑ n ∈ s, β n m * (p n / p m) * (u m) ^ 2 :=
        (hasSum_sum fun n _ ↦ (hg_summ u n).hasSum).summable
      calc ∑' m : ℕ+, ∑ n ∈ s, β n m * (p n / p m) * (u m) ^ 2
          ≤ ∑' m : ℕ+, C * (u m) ^ 2 :=
            hs_summ.tsum_le_tsum hpt ((lp_two_summable_sq u).mul_left C)
        _ = C * ∑' m : ℕ+, (u m) ^ 2 := tsum_mul_left
        _ = C * ‖u‖ ^ 2 := by rw [← lp_two_norm_sq_eq_tsum u]
    calc ∑ n ∈ s, (∑' m : ℕ+, β n m * u m) ^ 2
        ≤ ∑ n ∈ s, C * ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hrow_sq_bound u n
      _ = C * ∑ n ∈ s, ∑' m : ℕ+, β n m * (p n / p m) * (u m) ^ 2 :=
          (Finset.mul_sum s _ _).symm
      _ ≤ C * (C * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hswap hC
      _ = (C * ‖u‖) ^ 2 := by ring
  let f_lin : lp (fun _ : ℕ+ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ+ ↦ ℝ) 2 :=
    { toFun := fun u ↦ ⟨fun n ↦ ∑' m : ℕ+, β n m * u m, memℓp_two_of_sum_sq_le (hsum_sq_le u)⟩
      map_add' := fun u v ↦ by
        ext n
        change ∑' m : ℕ+, β n m * (u m + v m) =
          (∑' m : ℕ+, β n m * u m) + ∑' m : ℕ+, β n m * v m
        simp_rw [mul_add]
        exact (hrow_summ u n).tsum_add (hrow_summ v n)
      map_smul' := fun r u ↦ by
        ext n
        change ∑' m : ℕ+, β n m * (r * u m) = r * ∑' m : ℕ+, β n m * u m
        have hrew : (fun m : ℕ+ ↦ β n m * (r * u m)) = fun m : ℕ+ ↦ r * (β n m * u m) := by
          ext m; ring
        rw [hrew, tsum_mul_left] }
  have hnorm_bound : ∀ u : lp (fun _ : ℕ+ ↦ ℝ) 2, ‖f_lin u‖ ≤ C * ‖u‖ := fun u ↦
    lp_two_norm_le_of_sum_sq_le (mul_nonneg hC (norm_nonneg u)) (hsum_sq_le u)
  exact ⟨f_lin.mkContinuous C hnorm_bound, f_lin.mkContinuous_norm_le hC hnorm_bound,
    fun u n ↦ (hrow_summ u n).hasSum⟩

/-! ### Power-decay kernel estimates and Corollary 3 -/

private lemma summable_pnat_rpow {s : ℝ} (hs : s < -1) :
    Summable fun m : ℕ+ ↦ (m : ℝ) ^ s :=
  (Real.summable_nat_rpow.mpr hs).comp_injective PNat.coe_injective

private lemma sum_Icc_rpow_neg_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-γ) ≤ (1 / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by
  set θ := 1 - γ
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ (-γ) ≤ (1 / θ) * ((m : ℝ) ^ θ - ((m - 1 : ℕ) : ℝ) ^ θ) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hs_ge : (-1 : ℝ) ≤ -(1 / (m : ℝ)) := by
      have : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm_ge1 hm_pos.le
      linarith
    have hbern : (1 + -(1 / (m : ℝ))) ^ θ ≤ 1 + θ * (-(1 / (m : ℝ))) :=
      rpow_one_add_le_one_add_mul_self hs_ge hθ0.le hθ1
    have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) * (1 + -(1 / (m : ℝ))) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      field_simp [hm_pos.ne']
      ring
    have hpow_sub : ((m - 1 : ℕ) : ℝ) ^ θ ≤ (m : ℝ) ^ θ - θ * (m : ℝ) ^ (-γ) := by
      rw [hcast_sub, Real.mul_rpow hm_pos.le (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hm_pos.le θ)
      have h1 : (m : ℝ) ^ θ * (1 / (m : ℝ)) = (m : ℝ) ^ (-γ) := by
        rw [mul_one_div, ← Real.rpow_sub_one hm_pos.ne']
        congr 1; dsimp only [θ]; ring
      have hrew : (m : ℝ) ^ θ * (1 + θ * (-(1 / (m : ℝ)))) =
          (m : ℝ) ^ θ - θ * (m : ℝ) ^ (-γ) := by
        calc (m : ℝ) ^ θ * (1 + θ * (-(1 / (m : ℝ))))
            = (m : ℝ) ^ θ - θ * ((m : ℝ) ^ θ * (1 / (m : ℝ))) := by ring
          _ = (m : ℝ) ^ θ - θ * (m : ℝ) ^ (-γ) := by rw [h1]
      rwa [hrew] at hmul
    rw [one_div_mul_eq_div, le_div_iff₀ hθ0]
    linarith
  calc ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-γ)
      ≤ ∑ m ∈ Finset.Icc 1 N, (1 / θ) * ((m : ℝ) ^ θ - ((m - 1 : ℕ) : ℝ) ^ θ) :=
        Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Icc.mp hm).1
    _ = (1 / θ) * ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ θ - ((m - 1 : ℕ) : ℝ) ^ θ) :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / θ) * ∑ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) ^ θ - (i : ℝ) ^ θ) := by
        congr 1
        refine Finset.sum_nbij (fun m ↦ m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂; dsimp only at h; omega
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_range] at hi
          exact ⟨i + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega,
            by dsimp only; omega⟩
        · intro m hm
          have h1 : m - 1 + 1 = m := Nat.sub_add_cancel (Finset.mem_Icc.mp hm).1
          rw [h1]
    _ = (1 / θ) * ((N : ℝ) ^ θ - ((0 : ℕ) : ℝ) ^ θ) := by
        rw [Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ θ) N]
    _ = (1 / (1 - γ)) * (N : ℝ) ^ (1 - γ) := by
        rw [Nat.cast_zero, Real.zero_rpow hθ0.ne', sub_zero]

private lemma sum_abs_sub_rpow_le_two_Icc (α : ℝ) (n : ℕ+) {s : Finset ℕ+} {N : ℕ}
    (hmem : ∀ m ∈ s, m ≠ n ∧ (m : ℕ) ≤ (n : ℕ) + N ∧ (n : ℕ) ≤ (m : ℕ) + N) :
    ∑ m ∈ s, |(n : ℝ) - (m : ℝ)| ^ (-α) ≤ 2 * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-α) := by
  let sL := s.filter fun m : ℕ+ ↦ (m : ℕ) < (n : ℕ)
  let sR := s.filter fun m : ℕ+ ↦ (n : ℕ) < (m : ℕ)
  have hsplit : s = sL ∪ sR := by
    ext m
    simp only [sL, sR, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      rcases lt_or_gt_of_ne (fun h ↦ (hmem m hm).1 (PNat.eq h)) with hlt | hgt
      · exact Or.inl ⟨hm, hlt⟩
      · exact Or.inr ⟨hm, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro m h1 h2; simp only [sL, sR, Finset.mem_filter] at h1 h2; omega
  have hL : ∑ m ∈ sL, |(n : ℝ) - (m : ℝ)| ^ (-α) ≤ ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-α) := by
    have himg : sL.image (fun m : ℕ+ ↦ (n : ℕ) - (m : ℕ)) ⊆ Finset.Icc 1 N := by
      intro d hd
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      have hm' := Finset.mem_filter.mp hm
      have hb := (hmem m hm'.1).2.2
      simp only [Finset.mem_Icc]; omega
    have heq : ∑ m ∈ sL, |(n : ℝ) - (m : ℝ)| ^ (-α) =
        ∑ d ∈ sL.image (fun m : ℕ+ ↦ (n : ℕ) - (m : ℕ)), (d : ℝ) ^ (-α) := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun m hm ↦ by
          rw [abs_pnat_sub_eq_sub_of_lt (Finset.mem_filter.mp hm).2]
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 : (m₁ : ℕ) < (n : ℕ) := (Finset.mem_filter.mp hm₁).2
        have h2 : (m₂ : ℕ) < (n : ℕ) := (Finset.mem_filter.mp hm₂).2
        dsimp only at heq; exact PNat.eq (by omega)
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  have hR : ∑ m ∈ sR, |(n : ℝ) - (m : ℝ)| ^ (-α) ≤ ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-α) := by
    have himg : sR.image (fun m : ℕ+ ↦ (m : ℕ) - (n : ℕ)) ⊆ Finset.Icc 1 N := by
      intro d hd
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      have hm' := Finset.mem_filter.mp hm
      have hb := (hmem m hm'.1).2.1
      simp only [Finset.mem_Icc]; omega
    have heq : ∑ m ∈ sR, |(n : ℝ) - (m : ℝ)| ^ (-α) =
        ∑ d ∈ sR.image (fun m : ℕ+ ↦ (m : ℕ) - (n : ℕ)), (d : ℝ) ^ (-α) := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun m hm ↦ by
          rw [abs_sub_comm, abs_pnat_sub_eq_sub_of_lt (Finset.mem_filter.mp hm).2]
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 : (n : ℕ) < (m₁ : ℕ) := (Finset.mem_filter.mp hm₁).2
        have h2 : (n : ℕ) < (m₂ : ℕ) := (Finset.mem_filter.mp hm₂).2
        dsimp only at heq; exact PNat.eq (by omega)
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
  rw [hsplit, Finset.sum_union hdisj]
  linarith

private lemma row_sum_power_kernel_strict {α' β' : ℝ}
    (hα0 : 0 < α') (hα1 : α' < 1) (hβ0 : 0 < β') (hβ1 : β' < 1) (hsum : 1 < α' + β') :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ+) (s : Finset ℕ+),
      ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤ M := by
  have htail_summ : Summable fun m : ℕ+ ↦ (m : ℝ) ^ (-(α' + β')) :=
    summable_pnat_rpow (by linarith)
  let M₁ := (2 : ℝ) ^ α' / (1 - β')
  let M₂ := 2 * (2 : ℝ) ^ β' / (1 - α')
  let M₃ := (2 : ℝ) ^ α' * ∑' m : ℕ+, (m : ℝ) ^ (-(α' + β'))
  have hM1 : 0 ≤ M₁ := div_nonneg (by positivity) (by linarith)
  have hM2 : 0 ≤ M₂ := div_nonneg (by positivity) (by linarith)
  have hM3 : 0 ≤ M₃ := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  refine ⟨M₁ + M₂ + M₃, by linarith, fun n s ↦ ?_⟩
  let s1 := (s.erase n).filter fun m : ℕ+ ↦ 2 * (m : ℕ) ≤ (n : ℕ)
  let s2 := (s.erase n).filter fun m : ℕ+ ↦ (n : ℕ) < 2 * (m : ℕ) ∧ (m : ℕ) < 2 * (n : ℕ)
  let s3 := (s.erase n).filter fun m : ℕ+ ↦ 2 * (n : ℕ) ≤ (m : ℕ)
  have hsub_union : s.erase n ⊆ s1 ∪ (s2 ∪ s3) := by
    intro m hm
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, hm, true_and]
    omega
  have hdisj1 : Disjoint s1 (s2 ∪ s3) := by
    rw [Finset.disjoint_left]
    intro m h1 h23
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter] at h1 h23
    have := n.pos; have := m.pos; omega
  have hdisj23 : Disjoint s2 s3 := by
    rw [Finset.disjoint_left]
    intro m h2 h3
    simp only [s2, s3, Finset.mem_filter] at h2 h3; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hn_decay : (n : ℝ) ^ (1 - α' - β') ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
  have hbound1 : ∑ m ∈ s1, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤ M₁ := by
    have hpt : ∀ m ∈ s1,
        |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤
          (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') * (m : ℝ) ^ (-β') := fun m hm ↦ by
      have hm_le : 2 * (m : ℕ) ≤ (n : ℕ) := (Finset.mem_filter.mp hm).2
      have hge : (n : ℝ) / 2 ≤ |(n : ℝ) - (m : ℝ)| := by
        have hleR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le
        rw [abs_of_nonneg (by linarith)]; linarith
      have hpow : |(n : ℝ) - (m : ℝ)| ^ (-α') ≤ (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') := by
        rw [← div_two_rpow_neg hn_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have himg : s1.image (fun m : ℕ+ ↦ (m : ℕ)) ⊆ Finset.Icc 1 (n : ℕ) := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hm_le : 2 * (m : ℕ) ≤ (n : ℕ) := (Finset.mem_filter.mp hm).2
      have hm_pos : 1 ≤ (m : ℕ) := m.pos
      simp only [Finset.mem_Icc]; omega
    calc ∑ m ∈ s1, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')
        ≤ ∑ m ∈ s1, (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') * (m : ℝ) ^ (-β') := Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') * ∑ m ∈ s1, (m : ℝ) ^ (-β') :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') *
            ∑ k ∈ s1.image (fun m : ℕ+ ↦ (m : ℕ)), (k : ℝ) ^ (-β') := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ PNat.eq h]
      _ ≤ (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') * ∑ k ∈ Finset.Icc 1 (n : ℕ), (k : ℝ) ^ (-β') :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') * ((1 / (1 - β')) * (n : ℝ) ^ (1 - β')) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hβ0 hβ1 n) (by positivity)
      _ = M₁ * (n : ℝ) ^ (1 - α' - β') := by
          have hpow : (n : ℝ) ^ (-α') * (n : ℝ) ^ (1 - β') = (n : ℝ) ^ (1 - α' - β') := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          dsimp only [M₁]
          calc (2 : ℝ) ^ α' * (n : ℝ) ^ (-α') * ((1 / (1 - β')) * (n : ℝ) ^ (1 - β'))
              = ((2 : ℝ) ^ α' / (1 - β')) * ((n : ℝ) ^ (-α') * (n : ℝ) ^ (1 - β')) := by ring
            _ = ((2 : ℝ) ^ α' / (1 - β')) * (n : ℝ) ^ (1 - α' - β') := by rw [hpow]
      _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left hn_decay hM1
      _ = M₁ := mul_one _
  have hbound2 : ∑ m ∈ s2, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤ M₂ := by
    have hpt : ∀ m ∈ s2,
        |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤
          (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * |(n : ℝ) - (m : ℝ)| ^ (-α') := fun m hm ↦ by
      have hm_gt : (n : ℕ) < 2 * (m : ℕ) := (Finset.mem_filter.mp hm).2.1
      have hge : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_gt.le
        linarith
      have hpow : (m : ℝ) ^ (-β') ≤ (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') := by
        rw [← div_two_rpow_neg hn_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
      calc |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')
          ≤ |(n : ℝ) - (m : ℝ)| ^ (-α') * ((2 : ℝ) ^ β' * (n : ℝ) ^ (-β')) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * |(n : ℝ) - (m : ℝ)| ^ (-α') := by ring
    have hsum2 : ∑ m ∈ s2, |(n : ℝ) - (m : ℝ)| ^ (-α') ≤
        2 * ∑ d ∈ Finset.Icc 1 (n : ℕ), (d : ℝ) ^ (-α') :=
      sum_abs_sub_rpow_le_two_Icc α' n fun m hm ↦ by
        simp only [s2, Finset.mem_filter, Finset.mem_erase] at hm
        exact ⟨hm.1.1, by omega, by omega⟩
    calc ∑ m ∈ s2, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')
        ≤ ∑ m ∈ s2, (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * |(n : ℝ) - (m : ℝ)| ^ (-α') :=
          Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * ∑ m ∈ s2, |(n : ℝ) - (m : ℝ)| ^ (-α') :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * (2 * ∑ d ∈ Finset.Icc 1 (n : ℕ), (d : ℝ) ^ (-α')) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ ≤ (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * (2 * ((1 / (1 - α')) * (n : ℝ) ^ (1 - α'))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hα0 hα1 n) (by norm_num))
            (by positivity)
      _ = M₂ * (n : ℝ) ^ (1 - α' - β') := by
          have hpow : (n : ℝ) ^ (-β') * (n : ℝ) ^ (1 - α') = (n : ℝ) ^ (1 - α' - β') := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          dsimp only [M₂]
          calc (2 : ℝ) ^ β' * (n : ℝ) ^ (-β') * (2 * ((1 / (1 - α')) * (n : ℝ) ^ (1 - α')))
              = (2 * (2 : ℝ) ^ β' / (1 - α')) * ((n : ℝ) ^ (-β') * (n : ℝ) ^ (1 - α')) := by ring
            _ = (2 * (2 : ℝ) ^ β' / (1 - α')) * (n : ℝ) ^ (1 - α' - β') := by rw [hpow]
      _ ≤ M₂ * 1 := mul_le_mul_of_nonneg_left hn_decay hM2
      _ = M₂ := mul_one _
  have hbound3 : ∑ m ∈ s3, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤ M₃ := by
    have hpt : ∀ m ∈ s3,
        |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') ≤
          (2 : ℝ) ^ α' * (m : ℝ) ^ (-(α' + β')) := fun m hm ↦ by
      have hm_ge : 2 * (n : ℕ) ≤ (m : ℕ) := (Finset.mem_filter.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
      have hge : (m : ℝ) / 2 ≤ |(n : ℝ) - (m : ℝ)| := by
        have hleR : 2 * (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      have hpow : |(n : ℝ) - (m : ℝ)| ^ (-α') ≤ (2 : ℝ) ^ α' * (m : ℝ) ^ (-α') := by
        rw [← div_two_rpow_neg hm_pos.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
      calc |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')
          ≤ ((2 : ℝ) ^ α' * (m : ℝ) ^ (-α')) * (m : ℝ) ^ (-β') :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 : ℝ) ^ α' * ((m : ℝ) ^ (-α') * (m : ℝ) ^ (-β')) := by ring
        _ = (2 : ℝ) ^ α' * (m : ℝ) ^ (-(α' + β')) := by rw [← Real.rpow_add hm_pos, neg_add]
    calc ∑ m ∈ s3, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')
        ≤ ∑ m ∈ s3, (2 : ℝ) ^ α' * (m : ℝ) ^ (-(α' + β')) := Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ α' * ∑ m ∈ s3, (m : ℝ) ^ (-(α' + β')) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ α' * ∑' m : ℕ+, (m : ℝ) ^ (-(α' + β')) :=
          mul_le_mul_of_nonneg_left
            (htail_summ.sum_le_tsum s3 fun _ _ ↦ by positivity) (by positivity)
  calc ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')
      ≤ ∑ m ∈ s1 ∪ (s2 ∪ s3), |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β') :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by positivity
    _ = (∑ m ∈ s1, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')) +
          ((∑ m ∈ s2, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')) +
            ∑ m ∈ s3, |(n : ℝ) - (m : ℝ)| ^ (-α') * (m : ℝ) ^ (-β')) := by
        rw [Finset.sum_union hdisj1, Finset.sum_union hdisj23]
    _ ≤ M₁ + M₂ + M₃ := by linarith

private lemma row_sum_power_kernel_uniform {α b : ℝ}
    (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : (1 - α) / 2 < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ+) (s : Finset ℕ+),
      ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α) * (m : ℝ) ^ (-(2 * b)) ≤ M := by
  by_cases h2b : 1 < 2 * b
  · have hsumm : Summable fun m : ℕ+ ↦ (m : ℝ) ^ (-(2 * b)) := summable_pnat_rpow (by linarith)
    refine ⟨∑' m : ℕ+, (m : ℝ) ^ (-(2 * b)), tsum_nonneg fun _ ↦ by positivity, fun n s ↦ ?_⟩
    calc ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α) * (m : ℝ) ^ (-(2 * b))
        ≤ ∑ m ∈ s.erase n, (m : ℝ) ^ (-(2 * b)) := Finset.sum_le_sum fun m hm ↦ by
          have hle1 : |(n : ℝ) - (m : ℝ)| ^ (-α) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos
              (one_le_abs_pnat_sub (Finset.mem_erase.mp hm).1.symm) (by linarith)
          simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ (m : ℝ) ^ (-(2 * b)))
      _ ≤ ∑' m : ℕ+, (m : ℝ) ^ (-(2 * b)) :=
          hsumm.sum_le_tsum (s.erase n) fun _ _ ↦ by positivity
  · by_cases hα1 : 1 < α
    · have hsumm : Summable fun d : ℕ+ ↦ (d : ℝ) ^ (-α) := summable_pnat_rpow (by linarith)
      refine ⟨2 * ∑' d : ℕ+, (d : ℝ) ^ (-α),
        mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity), fun n s ↦ ?_⟩
      let N := s.sup PNat.val + (n : ℕ)
      have hIcc_le : ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-α) ≤ ∑' d : ℕ+, (d : ℝ) ^ (-α) := by
        let emb : ℕ → ℕ+ := fun d ↦ ⟨max d 1, by omega⟩
        have heq : ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-α) =
            ∑ d ∈ (Finset.Icc 1 N).image emb, (d : ℝ) ^ (-α) := by
          rw [Finset.sum_image]
          · exact Finset.sum_congr rfl fun d hd ↦ by
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
              have hval : (emb d : ℕ) = d := by change max d 1 = d; omega
              rw [hval]
          · intro d₁ hd₁ d₂ hd₂ heq
            have h1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁).1
            have h2 : 1 ≤ d₂ := (Finset.mem_Icc.mp hd₂).1
            have hv : (emb d₁ : ℕ) = (emb d₂ : ℕ) := congrArg PNat.val heq
            change max d₁ 1 = max d₂ 1 at hv; omega
        rw [heq]
        exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
      calc ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α) * (m : ℝ) ^ (-(2 * b))
          ≤ ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α) := Finset.sum_le_sum fun m _ ↦ by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
            have hle1 : (m : ℝ) ^ (-(2 * b)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
            simpa using mul_le_mul_of_nonneg_left hle1
              (by positivity : 0 ≤ |(n : ℝ) - (m : ℝ)| ^ (-α))
        _ ≤ 2 * ∑ d ∈ Finset.Icc 1 N, (d : ℝ) ^ (-α) :=
            sum_abs_sub_rpow_le_two_Icc α n fun m hm ↦ by
              have hle : (m : ℕ) ≤ s.sup PNat.val :=
                Finset.le_sup (f := PNat.val) (Finset.mem_erase.mp hm).2
              exact ⟨(Finset.mem_erase.mp hm).1, by dsimp only [N]; omega, by dsimp only [N]; omega⟩
        _ ≤ 2 * ∑' d : ℕ+, (d : ℝ) ^ (-α) := by linarith
    · push Not at h2b hα1
      let δ := (α + 2 * b - 1) / 3
      let α' := min α (1 - δ)
      let β' := min (2 * b) (1 - δ)
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      have hα'_pos : 0 < α' := lt_min (by linarith) (by dsimp only [δ]; linarith)
      have hα'_lt1 : α' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hβ'_pos : 0 < β' := lt_min (by linarith) (by dsimp only [δ]; linarith)
      have hβ'_lt1 : β' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hsum' : 1 < α' + β' := by
        dsimp only [α', β', δ]
        rcases le_total α (1 - (α + 2 * b - 1) / 3) with h1 | h1 <;>
          rcases le_total (2 * b) (1 - (α + 2 * b - 1) / 3) with h2 | h2 <;>
          simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith
      obtain ⟨M, hM0, hM⟩ := row_sum_power_kernel_strict hα'_pos hα'_lt1 hβ'_pos hβ'_lt1 hsum'
      refine ⟨M, hM0, fun n s ↦ le_trans (Finset.sum_le_sum fun m hm ↦ ?_) (hM n s)⟩
      have hge1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| :=
        one_le_abs_pnat_sub (Finset.mem_erase.mp hm).1.symm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.pos
      exact mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hge1 (neg_le_neg (min_le_left _ _)))
        (Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_neg (min_le_left _ _)))
        (by positivity) (by positivity)

/-- **Corollary 3** (`main.tex:267-269`, label: `Ferdinand`, repaired with `0 ≤ b`): power-decay
Gram convergence criterion for `L²` random sequences with uniformly bounded diagonal second moments
`‖γ(n, n)‖ ≤ D` and off-diagonal power decay `‖γ(n, m)‖ ≤ K |n - m|^{-α}`
(`K > 0`, `α ≥ 0`, `b ≥ 0`, `b > (1 - α) / 2`). -/
theorem corollary3_power_decay_gram {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {K D α b : ℝ}
    (hK : 0 < K) (hD : 0 ≤ D) (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : (1 - α) / 2 < b)
    (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (hdiag : ∀ n : ℕ+, ‖gramEntry P X n n‖ ≤ D)
    (hoff : ∀ n m : ℕ+, n ≠ m → ‖gramEntry P X n m‖ ≤ K * |(n : ℝ) - (m : ℝ)| ^ (-α))
    (ha : Summable fun n : ℕ+ ↦
      ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) :
    Summable (menshovWeight P a X) ∧
      ∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N ↦ partialSum a X N ω) atTop (nhds S) := by
  obtain ⟨M, hM0, hM⟩ := row_sum_power_kernel_uniform hα hb0 hb
  let β : ℕ+ → ℕ+ → ℝ := fun n m ↦ ‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b)
  let p : ℕ+ → ℝ := fun n ↦ (n : ℝ) ^ (-b)
  let C : ℝ := D + K * M
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hβ_nonneg : ∀ n m, 0 ≤ β n m := fun n m ↦ by dsimp only [β]; positivity
  have hβ_symm : ∀ n m, β n m = β m n := fun n m ↦ by
    dsimp only [β]; rw [norm_gramEntry_comm P X n m]; ring
  have hp_pos : ∀ n, 0 < p n := fun n ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) (-b)
  have hrow : ∀ n, Summable (fun m ↦ β n m * p m) ∧ ∑' m, β n m * p m ≤ C * p n := fun n ↦ by
    have hsum_le : ∀ s : Finset ℕ+, ∑ m ∈ s, β n m * p m ≤ C * p n := fun s ↦ by
      have hterm_eq : ∀ m : ℕ+, β n m * p m =
          p n * (‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b))) := fun m ↦ by
        have hpow : (m : ℝ) ^ (-b) * (m : ℝ) ^ (-b) = (m : ℝ) ^ (-(2 * b)) := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr m.pos)]; congr 1; ring
        dsimp only [β, p]
        calc ‖gramEntry P X n m‖ * (n : ℝ) ^ (-b) * (m : ℝ) ^ (-b) * (m : ℝ) ^ (-b)
            = (n : ℝ) ^ (-b) * (‖gramEntry P X n m‖ * ((m : ℝ) ^ (-b) * (m : ℝ) ^ (-b))) := by
              ring
          _ = (n : ℝ) ^ (-b) * (‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b))) := by rw [hpow]
      have hinner : ∑ m ∈ s, ‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b)) ≤ C := by
        have hoff_sum : ∑ m ∈ s.erase n, ‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b)) ≤ K * M := by
          calc ∑ m ∈ s.erase n, ‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b))
              ≤ ∑ m ∈ s.erase n, K * (|(n : ℝ) - (m : ℝ)| ^ (-α) * (m : ℝ) ^ (-(2 * b))) :=
                Finset.sum_le_sum fun m hm ↦ by
                  calc ‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b))
                      ≤ (K * |(n : ℝ) - (m : ℝ)| ^ (-α)) * (m : ℝ) ^ (-(2 * b)) :=
                        mul_le_mul_of_nonneg_right
                          (hoff n m (Finset.mem_erase.mp hm).1.symm) (by positivity)
                    _ = K * (|(n : ℝ) - (m : ℝ)| ^ (-α) * (m : ℝ) ^ (-(2 * b))) := by ring
            _ = K * ∑ m ∈ s.erase n, |(n : ℝ) - (m : ℝ)| ^ (-α) * (m : ℝ) ^ (-(2 * b)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ K * M := mul_le_mul_of_nonneg_left (hM n s) hK.le
        by_cases hn : n ∈ s
        · rw [← Finset.add_sum_erase s _ hn]
          have hdiag_term : ‖gramEntry P X n n‖ * (n : ℝ) ^ (-(2 * b)) ≤ D := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
            have hle1 : (n : ℝ) ^ (-(2 * b)) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
            simpa using mul_le_mul (hdiag n) hle1 (by positivity) hD
          dsimp only [C]; linarith
        · rw [Finset.erase_eq_of_notMem hn] at hoff_sum
          dsimp only [C]; linarith
      calc ∑ m ∈ s, β n m * p m
          = ∑ m ∈ s, p n * (‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b))) :=
            Finset.sum_congr rfl fun m _ ↦ hterm_eq m
        _ = p n * ∑ m ∈ s, ‖gramEntry P X n m‖ * (m : ℝ) ^ (-(2 * b)) :=
            (Finset.mul_sum s _ _).symm
        _ ≤ p n * C := mul_le_mul_of_nonneg_left hinner (hp_pos n).le
        _ = C * p n := mul_comm _ _
    exact ⟨summable_of_sum_le (fun m ↦ mul_nonneg (hβ_nonneg n m) (hp_pos m).le) hsum_le,
      Real.tsum_le_of_sum_le (fun m ↦ mul_nonneg (hβ_nonneg n m) (hp_pos m).le) hsum_le⟩
  obtain ⟨T, _, hT⟩ := schur_test_bounded_operator hβ_nonneg hβ_symm hp_pos hC hrow
  exact corollary2_bounded_weighted_gram hb0 hX T hT ha

/-- **Corollary 3** (`main.tex:267-269`, label: `Ferdinand`, repaired with `0 ≤ b`): power-decay
Gram convergence criterion under the unit second-moment condition `𝔼[‖X_n‖^2] = 1`
(`K > 0`, `α ≥ 0`, `b ≥ 0`, `b > (1 - α) / 2`). -/
theorem corollary3_unit_second_moment {Ω 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
    {P : Measure Ω} {a : ℕ → 𝕜} {X : ℕ → Ω → 𝕜} {K α b : ℝ}
    (hK : 0 < K) (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : (1 - α) / 2 < b)
    (hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) P)
    (hX_sq : ∀ n : ℕ+, ∫ ω, ‖X n ω‖ ^ 2 ∂P = 1)
    (hoff : ∀ n m : ℕ+, n ≠ m → ‖gramEntry P X n m‖ ≤ K * |(n : ℝ) - (m : ℝ)| ^ (-α))
    (ha : Summable fun n : ℕ+ ↦
      ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) :
    Summable (menshovWeight P a X) ∧
      ∀ᵐ ω ∂P, ∃ S : 𝕜, Tendsto (fun N : ℕ ↦ partialSum a X N ω) atTop (nhds S) := by
  have hX : ∀ n : ℕ+, MemLp (X n) 2 P := fun n ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hX_meas n)]
    by_contra hnot
    have h0 : ∫ ω, ‖X n ω‖ ^ 2 ∂P = 0 := integral_undef hnot
    linarith [hX_sq n]
  have hdiag : ∀ n : ℕ+, ‖gramEntry P X n n‖ ≤ 1 := fun n ↦ by
    rw [gramEntry_def]
    have hpt : (fun ω ↦ X n ω * starRingEnd 𝕜 (X n ω)) =
        fun ω ↦ ((‖X n ω‖ ^ 2 : ℝ) : 𝕜) := by
      ext ω; rw [RCLike.mul_conj]; norm_cast
    rw [hpt, integral_ofReal, hX_sq n, RCLike.norm_ofReal, abs_one]
  exact corollary3_power_decay_gram hK zero_le_one hα hb0 hb hX hdiag hoff ha

/-! ### Counterexample to the literal statement of Corollary 3 without `0 ≤ b` -/

/-- Counterexample showing that dropping `0 ≤ b` from the power-decay correlation criterion
allows `b = -1`, `α = 4`, `K = 1`, `a_n = 1` with orthonormal Fourier characters on
`AddCircle (1 : ℝ)`, satisfying every literal hypothesis while diverging everywhere. -/
theorem counterexample_corollary3_neg_b :
    ∃ (a : ℕ → ℂ) (X : ℕ → AddCircle (1 : ℝ) → ℂ) (K α b : ℝ),
      0 < K ∧ 0 ≤ α ∧ (1 - α) / 2 < b ∧
      (∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle) ∧
      (∀ n : ℕ+, ∫ t, ‖X n t‖ ^ 2 ∂haarAddCircle = 1) ∧
      (∀ n m : ℕ+, n ≠ m →
        ‖gramEntry haarAddCircle X n m‖ ≤ K * |(n : ℝ) - (m : ℝ)| ^ (-α)) ∧
      Summable (fun n : ℕ+ ↦
        ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) ∧
      (∀ t : AddCircle (1 : ℝ),
        ¬ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ partialSum a X N t) atTop (nhds S)) ∧
      ¬ ∀ᵐ t ∂haarAddCircle,
          ∃ S : ℂ, Tendsto (fun N : ℕ ↦ partialSum a X N t) atTop (nhds S) := by
  let a : ℕ → ℂ := fun _ ↦ 1
  let X : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ)
  have hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle := fun n ↦
    (fourier (T := (1 : ℝ)) (n : ℤ)).continuous.aestronglyMeasurable
  have hX_sq : ∀ n : ℕ+, ∫ t, ‖X n t‖ ^ 2 ∂haarAddCircle = 1 := fun n ↦ by
    have hpt : (fun t : AddCircle (1 : ℝ) ↦ ‖X n t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext t; simp [X, Circle.norm_coe]
    rw [hpt]; simp
  have hoff : ∀ n m : ℕ+, n ≠ m →
      ‖gramEntry haarAddCircle X n m‖ ≤ (1 : ℝ) * |(n : ℝ) - (m : ℝ)| ^ (-(4 : ℝ)) :=
    fun n m hne ↦ by rw [gramEntry_fourier_pnat_eq_zero hne, norm_zero]; positivity
  have ha_summ : Summable fun n : ℕ+ ↦
      ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * (-1 : ℝ)) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by
    have hbase : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      summable_pnat_rpow (by norm_num)
    let C₀ : ℝ := (4 * (2 : ℝ) ^ (1 / 4 : ℝ) / Real.log 2) ^ 2
    refine Summable.of_nonneg_of_le (f := fun n : ℕ+ ↦ C₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)))
      (fun n ↦ by positivity) (fun n ↦ ?_) (hbase.mul_left C₀)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : Real.logb 2 ((n : ℝ) + 1) ≤
        (4 * (2 : ℝ) ^ (1 / 4 : ℝ) / Real.log 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.logb]
      have h1 : Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / (1 / 4) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      have h2 : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h3 : (2 * (n : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) hn_pos.le
      have h4 : Real.log ((n : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        linarith
      calc Real.log ((n : ℝ) + 1) / Real.log 2
          ≤ (4 * (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_right h4 hlog2_pos.le
        _ = (4 * (2 : ℝ) ^ (1 / 4 : ℝ) / Real.log 2) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) + 1) :=
      le_trans zero_le_one (one_le_logb_two_pnat_add_one n)
    have hsq_le : (Real.logb 2 ((n : ℝ) + 1)) ^ 2 ≤ C₀ * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hpow : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
      calc (Real.logb 2 ((n : ℝ) + 1)) ^ 2
          ≤ ((4 * (2 : ℝ) ^ (1 / 4 : ℝ) / Real.log 2) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlog_nonneg hlog_le 2
        _ = C₀ * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by dsimp only [C₀]; ring
        _ = C₀ * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow]
    have hpow_comb : (n : ℝ) ^ (2 * (-1 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) =
        (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    calc ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * (-1 : ℝ)) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2
        = (n : ℝ) ^ (2 * (-1 : ℝ)) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by simp [a]
      _ ≤ (n : ℝ) ^ (2 * (-1 : ℝ)) * (C₀ * (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = C₀ * ((n : ℝ) ^ (2 * (-1 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = C₀ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow_comb]
  have hdiv_all : ∀ t : AddCircle (1 : ℝ),
      ¬ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ partialSum a X N t) atTop (nhds S) := by
    intro t ⟨S, hS⟩
    have hdiff : Tendsto (fun N : ℕ ↦ partialSum a X (N + 1) t - partialSum a X N t)
        atTop (nhds 0) := by
      simpa [sub_self] using (hS.comp (tendsto_add_atTop_nat 1)).sub hS
    have hterm : (fun N : ℕ ↦ partialSum a X (N + 1) t - partialSum a X N t) =
        fun N : ℕ ↦ X (N + 1) t := by
      ext N; rw [partialSum_succ]; simp [a]
    rw [hterm] at hdiff
    have hnorm0 : Tendsto (fun N : ℕ ↦ ‖X (N + 1) t‖) atTop (nhds 0) := by
      simpa using hdiff.norm
    have hnorm1 : (fun N : ℕ ↦ ‖X (N + 1) t‖) = fun _ ↦ (1 : ℝ) := by
      ext N; simp [X, Circle.norm_coe]
    rw [hnorm1] at hnorm0
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm0
    norm_num at h10
  have hdiv_ae : ¬ ∀ᵐ t ∂haarAddCircle,
      ∃ S : ℂ, Tendsto (fun N : ℕ ↦ partialSum a X N t) atTop (nhds S) :=
    fun hae ↦ let ⟨t, ht⟩ := hae.exists; hdiv_all t ht
  exact ⟨a, X, 1, 4, -1, by norm_num, by norm_num, by norm_num,
    hX_meas, hX_sq, hoff, ha_summ, hdiv_all, hdiv_ae⟩

/-! ### Explicit non-vacuity witnesses -/

/-- Explicit non-vacuity witness for `corollary1_negatively_correlated` on
`(AddCircle (1 : ℝ), haarAddCircle)` using normalized real cosine characters. -/
theorem corollary1_nonvacuous_witness :
    ∃ (a : ℕ → ℂ) (X : ℕ → AddCircle (1 : ℝ) → ℝ),
      a 1 ≠ 0 ∧ a 2 ≠ 0 ∧
      (∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle) ∧
      (∀ n : ℕ+, ∫ t, (X n t) ^ 2 ∂haarAddCircle = 1) ∧
      (∀ n m : ℕ+, n ≠ m → ∫ t, X n t * X m t ∂haarAddCircle ≤ 0) ∧
      Summable (fun n : ℕ+ ↦ ‖a n‖ ^ 2 * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) ∧
      Summable (menshovWeight haarAddCircle a (fun n t ↦ (X n t : ℂ))) ∧
      ∀ᵐ t ∂haarAddCircle, ∃ S : ℂ,
        Tendsto (fun N : ℕ ↦ partialSum a (fun n t ↦ (X n t : ℂ)) N t) atTop (nhds S) := by
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (1 / 2 : ℂ) else 0
  let X : ℕ → AddCircle (1 : ℝ) → ℝ :=
    fun n t ↦ Real.sqrt 2 * (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ).re
  have hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle := fun n ↦
    (continuous_const.mul
      (Complex.continuous_re.comp (fourier (T := (1 : ℝ)) (n : ℤ)).continuous)).aestronglyMeasurable
  have hprod_re : ∀ (n m : ℕ+) (t : AddCircle (1 : ℝ)),
      X n t * X m t =
        ((fourier (T := (1 : ℝ)) ((n : ℤ) + (m : ℤ)) t : ℂ).re +
          (fourier (T := (1 : ℝ)) ((n : ℤ) - (m : ℤ)) t : ℂ).re) := fun n m t ↦ by
    dsimp only [X]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul : (Real.sqrt 2 * (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ).re) *
        (Real.sqrt 2 * (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ).re) =
        2 * ((fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ).re *
          (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ).re) := by
      calc _ = (Real.sqrt 2 * Real.sqrt 2) * ((fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ).re *
            (fourier (T := (1 : ℝ)) (m : ℤ) t : ℂ).re) := by ring
        _ = _ := by rw [h2]
    rw [hmul, fourier_add, sub_eq_add_neg, fourier_add, fourier_neg]
    simp [Complex.mul_re]; ring
  have hint_re_zero : ∀ k : ℤ, k ≠ 0 →
      ∫ t : AddCircle (1 : ℝ), (fourier (T := (1 : ℝ)) k t : ℂ).re ∂haarAddCircle = 0 :=
    fun k hk ↦ by
      have hint_f : Integrable (fun t : AddCircle (1 : ℝ) ↦ (fourier (T := (1 : ℝ)) k t : ℂ))
          haarAddCircle :=
        (fourier (T := (1 : ℝ)) k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change ∫ t : AddCircle (1 : ℝ),
        Complex.reCLM (fourier (T := (1 : ℝ)) k t : ℂ) ∂haarAddCircle = 0
      rw [Complex.reCLM.integral_comp_comm hint_f, integral_fourier_ne_zero k hk, map_zero]
  have hint_re_int : ∀ k : ℤ,
      Integrable (fun t : AddCircle (1 : ℝ) ↦ (fourier (T := (1 : ℝ)) k t : ℂ).re)
        haarAddCircle := fun k ↦
    (Complex.continuous_re.comp
      (fourier (T := (1 : ℝ)) k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hX_sq : ∀ n : ℕ+, ∫ t, (X n t) ^ 2 ∂haarAddCircle = 1 := fun n ↦ by
    have hpt : (fun t : AddCircle (1 : ℝ) ↦ (X n t) ^ 2) =
        fun t ↦ (fourier (T := (1 : ℝ)) ((n : ℤ) + (n : ℤ)) t : ℂ).re +
          (fourier (T := (1 : ℝ)) ((n : ℤ) - (n : ℤ)) t : ℂ).re := by
      ext t; rw [sq, hprod_re n n t]
    rw [hpt, integral_add (hint_re_int _) (hint_re_int _),
      hint_re_zero _ (by have := n.pos; omega), zero_add, sub_self]
    simp
  have hneg : ∀ n m : ℕ+, n ≠ m → ∫ t, X n t * X m t ∂haarAddCircle ≤ 0 := fun n m hne ↦ by
    have hpt : (fun t : AddCircle (1 : ℝ) ↦ X n t * X m t) =
        fun t ↦ (fourier (T := (1 : ℝ)) ((n : ℤ) + (m : ℤ)) t : ℂ).re +
          (fourier (T := (1 : ℝ)) ((n : ℤ) - (m : ℤ)) t : ℂ).re :=
      funext (hprod_re n m)
    have hneZ : ((n : ℕ) : ℤ) - ((m : ℕ) : ℤ) ≠ 0 :=
      fun h ↦ hne (PNat.eq (Int.ofNat.inj (sub_eq_zero.mp h)))
    rw [hpt, integral_add (hint_re_int _) (hint_re_int _),
      hint_re_zero _ (by have := n.pos; have := m.pos; omega),
      hint_re_zero _ hneZ, add_zero]
  have ha_summ : Summable fun n : ℕ+ ↦ ‖a n‖ ^ 2 * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by
    refine summable_of_ne_finset_zero (s := {(1 : ℕ+), (2 : ℕ+)}) fun n hn ↦ ?_
    have h1 : (n : ℕ) ≠ 1 := fun h ↦ hn (Finset.mem_insert.mpr (Or.inl (PNat.eq h)))
    have h2 : (n : ℕ) ≠ 2 := fun h ↦
      hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (PNat.eq h))))
    simp [a, h1, h2]
  obtain ⟨hL, hconv⟩ := corollary1_negatively_correlated hX_meas hX_sq hneg ha_summ
  refine ⟨a, X, ?_, ?_, hX_meas, hX_sq, hneg, ha_summ, hL, hconv⟩ <;> simp [a]

/-- Explicit non-vacuity witness for `corollary3_unit_second_moment` on
`(AddCircle (1 : ℝ), haarAddCircle)` using Fourier characters with `K = 1`, `α = 1 / 2`,
`b = 1 / 2`. -/
theorem corollary3_nonvacuous_witness :
    ∃ (a : ℕ → ℂ) (X : ℕ → AddCircle (1 : ℝ) → ℂ) (K α b : ℝ),
      a 1 ≠ 0 ∧ a 2 ≠ 0 ∧
      0 < K ∧ 0 ≤ α ∧ 0 ≤ b ∧ (1 - α) / 2 < b ∧
      (∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle) ∧
      (∀ n : ℕ+, ∫ t, ‖X n t‖ ^ 2 ∂haarAddCircle = 1) ∧
      (∀ n m : ℕ+, n ≠ m →
        ‖gramEntry haarAddCircle X n m‖ ≤ K * |(n : ℝ) - (m : ℝ)| ^ (-α)) ∧
      Summable (fun n : ℕ+ ↦
        ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2) ∧
      Summable (menshovWeight haarAddCircle a X) ∧
      ∀ᵐ t ∂haarAddCircle, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ partialSum a X N t) atTop (nhds S) := by
  let a : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (1 / 2 : ℂ) else 0
  let X : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ)
  have hX_meas : ∀ n : ℕ+, AEStronglyMeasurable (X n) haarAddCircle := fun n ↦
    (fourier (T := (1 : ℝ)) (n : ℤ)).continuous.aestronglyMeasurable
  have hX_sq : ∀ n : ℕ+, ∫ t, ‖X n t‖ ^ 2 ∂haarAddCircle = 1 := fun n ↦ by
    have hpt : (fun t : AddCircle (1 : ℝ) ↦ ‖X n t‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext t; simp [X, Circle.norm_coe]
    rw [hpt]; simp
  have hoff : ∀ n m : ℕ+, n ≠ m →
      ‖gramEntry haarAddCircle X n m‖ ≤ (1 : ℝ) * |(n : ℝ) - (m : ℝ)| ^ (-(1 / 2 : ℝ)) :=
    fun n m hne ↦ by rw [gramEntry_fourier_pnat_eq_zero hne, norm_zero]; positivity
  have ha_summ : Summable fun n : ℕ+ ↦
      ‖a n‖ ^ 2 * (n : ℝ) ^ (2 * (1 / 2 : ℝ)) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by
    refine summable_of_ne_finset_zero (s := {(1 : ℕ+), (2 : ℕ+)}) fun n hn ↦ ?_
    have h1 : (n : ℕ) ≠ 1 := fun h ↦ hn (Finset.mem_insert.mpr (Or.inl (PNat.eq h)))
    have h2 : (n : ℕ) ≠ 2 := fun h ↦
      hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (PNat.eq h))))
    simp [a, h1, h2]
  obtain ⟨hL, hconv⟩ := corollary3_unit_second_moment
    (K := 1) (α := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hX_meas hX_sq hoff ha_summ
  refine ⟨a, X, 1, 1 / 2, 1 / 2, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    hX_meas, hX_sq, hoff, ha_summ, hL, hconv⟩ <;> simp [a]

end Papers.arxiv_2103_09594
