module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.Defs
public import Papers.arxiv_2109_01635.SphereConcentration
public import Papers.arxiv_2109_01635.SymmetricLevelSets
public import Papers.arxiv_2109_01635.SymmetricNorms
public import Papers.arxiv_2109_01635.SymmetricNormsSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Norm

/-!
# Applications to `Q'`-Norms, `L_p` Norms, and Top-`k` Norms (Section 4.1, `arXiv:2109.01635`)

Formalizes all lemmas and corollaries of Section 4.1 of Braverman–Wei–Zhou (`arXiv:2109.01635`):

- **Lemma `lem:mmc:qnorm`** (`main.tex:820-824`): `mmc_le_of_isQPrimeNorm` and
  `mmc_le_log_of_isQPrimeNorm`, proving `mmc ℓ ≤ 6 √(log (9 n)) ≤ 20 log n` for every `Q'`-norm `ℓ`.
- `lpSymmetricNorm_isQPrimeNorm`: every `L_p` norm with `1 ≤ p ≤ 2` is a `Q'`-norm (`main.tex:815`).
- **Corollary `cor:qnorm`** (`main.tex:827-830`): `poly(1 / ε, log (m + n))`-space sliding-window
  `(1 + ε)`-approximation for every `Q'`-norm (and in particular every `L_p` norm, `1 ≤ p ≤ 2`).
- **Lemma `lem:mmc:lp`** (`main.tex:834-838`) and **Corollary `cor:lp`** (`main.tex:840-843`):
  `mmc (L_p) ≤ n ^ (1 / 2 - 1 / p)` and `n ^ (1 - 2 / p) · poly(1 / ε, log (m + n))`-space
  sliding-window `(1 + ε)`-approximation for `p > 2`.
- **Lemma `lem:mmc:topk`** (`main.tex:853-857`) and **Corollary `cor:topk`** (`main.tex:860-863`):
  `mmc (top-k) ≤ 4 √(n / k)` and `(n / k) · poly(1 / ε, log (m + n))`-space sliding-window
  `(1 + ε)`-approximation.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-! ### `Q'`-Norms (`lem:mmc:qnorm`, `cor:qnorm`, `main.tex:815-830`) -/

/-- **Lemma `lem:mmc:qnorm` (sharp form, `main.tex:820-824`)**:
Every `Q'`-norm `ℓ` on `ℝⁿ` (`n ≥ 1`) satisfies `mmc ℓ ≤ 6 √(log (9 n))`. -/
theorem mmc_le_of_isQPrimeNorm {n : ℕ} (hn : 1 ≤ n) {ℓ : SymmetricNorm n} (hQ' : IsQPrimeNorm ℓ) :
    mmc ℓ ≤ 6 * Real.sqrt (Real.log (9 * (n : ℝ))) := by
  rw [mmc_le_iff hn ℓ]
  intro k hk1 hkn
  set ℓk : SymmetricNorm k := ℓ.restrict hkn
  have hQ'k : IsQPrimeNorm ℓk := hQ'.restrict hkn
  obtain ⟨L, hL⟩ := isQNorm_iff.mp (isQPrimeNorm_iff.mp hQ'k)
  have hL1_pos : 0 < L (prefixOnesVec k k) := by
    refine L.apply_pos_of_ne_zero fun h0 ↦ ?_
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk1⟩) h0
    simp [prefixOnesVec_apply] at hval
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  -- Step 1: `sphereMax ℓk ≤ √(k / L(1_k))`.
  have hmax_le : sphereMax ℓk ≤ Real.sqrt ((k : ℝ) / L (prefixOnesVec k k)) := by
    obtain ⟨u, hu⟩ := exists_mem_sphere_eq_sphereMax hk1 ℓk
    rw [← hu, ← dualSymmetricNorm_dualSymmetricNorm ℓk, dualSymmetricNorm_le_iff]
    intro y hy
    have hLy : L (sqVec y) ≤ 1 := by
      rw [hL y] at hy
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
      rwa [Real.sq_sqrt (L.apply_nonneg _), one_pow] at hsq
    have havg := L.sum_div_card_mul_ones_le hk1 (sqVec y)
    have hsum_sq : ∑ j : Fin k, |(sqVec y) j| = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [sqVec_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (y j))]
    rw [hsum_sq] at havg
    have hnorm_sq : ‖y‖ ^ 2 ≤ (k : ℝ) / L (prefixOnesVec k k) := by
      have h1 : ‖y‖ ^ 2 / (k : ℝ) * L (prefixOnesVec k k) ≤ 1 := havg.trans hLy
      rw [le_div_iff₀ hL1_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hk_pos.le
      have h3 : ‖y‖ ^ 2 / (k : ℝ) * L (prefixOnesVec k k) * (k : ℝ) =
          ‖y‖ ^ 2 * L (prefixOnesVec k k) := by field_simp [hk_pos.ne']
      linarith
    have hnorm_y : ‖y‖ ≤ Real.sqrt ((k : ℝ) / L (prefixOnesVec k k)) := by
      have h := Real.sqrt_le_sqrt hnorm_sq
      rwa [Real.sqrt_sq (norm_nonneg y)] at h
    have hcs : ⟪y, (u : EuclideanSpace ℝ (Fin k))⟫ ≤ ‖y‖ * ‖(u : EuclideanSpace ℝ (Fin k))‖ :=
      real_inner_le_norm y u
    rw [mem_sphere_zero_iff_norm.mp u.property, mul_one] at hcs
    exact hcs.trans hnorm_y
  -- Step 2: `sphereMedian ℓk ≥ 1 / (B * √(L(1_k)))` with `B = 6 √(log (9 k) / k)`.
  set B : ℝ := 6 * Real.sqrt (Real.log (9 * (k : ℝ)) / (k : ℝ))
  have hlogk_pos : 0 < Real.log (9 * (k : ℝ)) := lt_trans (by norm_num) (two_lt_log_nine_mul hk1)
  have hB_pos : 0 < B := by positivity
  have hmed_ge : 1 / (B * Real.sqrt (L (prefixOnesVec k k))) ≤ sphereMedian ℓk := by
    refine le_sphereMedian_of_measureReal_ge_gt_half hk1 ℓk ?_
    refine lt_of_lt_of_le (sphere_max_coord_prob_gt_half hk1) ?_
    refine measureReal_mono fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hL_sq_le : L (sqVec (u : EuclideanSpace ℝ (Fin k))) ≤ B ^ 2 * L (prefixOnesVec k k) := by
      rw [← abs_of_pos (sq_pos_of_pos hB_pos), ← L.map_smul_eq_mul]
      refine L.le_of_abs_le fun j ↦ ?_
      simp only [sqVec_apply, PiLp.smul_apply, smul_eq_mul, prefixOnesVec_apply, j.isLt,
        ↓reduceIte, mul_one, abs_of_nonneg (sq_nonneg ((u : EuclideanSpace ℝ (Fin k)) j)),
        abs_of_pos (sq_pos_of_pos hB_pos)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
      rwa [sq_abs] at hsq
    have hdual_le : dualSymmetricNorm ℓk u ≤ B * Real.sqrt (L (prefixOnesVec k k)) := by
      rw [hL u]
      calc Real.sqrt (L (sqVec (u : EuclideanSpace ℝ (Fin k))))
          ≤ Real.sqrt (B ^ 2 * L (prefixOnesVec k k)) := Real.sqrt_le_sqrt hL_sq_le
        _ = B * Real.sqrt (L (prefixOnesVec k k)) := by
            rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB_pos.le]
    have hdual_pos : 0 < dualSymmetricNorm ℓk u := by
      refine (dualSymmetricNorm ℓk).apply_pos_of_ne_zero fun h0 ↦ ?_
      have hnorm := mem_sphere_zero_iff_norm.mp u.property
      simp [h0] at hnorm
    have hinner1 : (1 : ℝ) ≤ ℓk u * dualSymmetricNorm ℓk u := by
      have h1 := inner_le_mul_dualNormFun ℓk (u : EuclideanSpace ℝ (Fin k)) u
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow,
        ← dualSymmetricNorm_apply] at h1
      exact h1
    have h2 : 1 ≤ ℓk u * (B * Real.sqrt (L (prefixOnesVec k k))) :=
      hinner1.trans (mul_le_mul_of_nonneg_left hdual_le (ℓk.apply_nonneg u))
    exact (div_le_iff₀ (mul_pos hB_pos (Real.sqrt_pos.mpr hL1_pos))).mpr (by linarith)
  -- Step 3: divide `sphereMax` by `sphereMedian`.
  rw [mc_eq, div_le_iff₀ (sphereMedian_pos hk1 ℓk)]
  have hlog_mono : Real.log (9 * (k : ℝ)) ≤ Real.log (9 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hB_mul : Real.sqrt ((k : ℝ) / L (prefixOnesVec k k)) =
      (6 * Real.sqrt (Real.log (9 * (k : ℝ)))) * (1 / (B * Real.sqrt (L (prefixOnesVec k k)))) := by
    dsimp only [B]
    rw [Real.sqrt_div hk_pos.le, Real.sqrt_div hlogk_pos.le]
    have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsL : 0 < Real.sqrt (L (prefixOnesVec k k)) := Real.sqrt_pos.mpr hL1_pos
    have hslog : 0 < Real.sqrt (Real.log (9 * (k : ℝ))) := Real.sqrt_pos.mpr hlogk_pos
    field_simp [hsk.ne', hsL.ne', hslog.ne']
  calc sphereMax ℓk
      ≤ Real.sqrt ((k : ℝ) / L (prefixOnesVec k k)) := hmax_le
    _ = (6 * Real.sqrt (Real.log (9 * (k : ℝ)))) *
          (1 / (B * Real.sqrt (L (prefixOnesVec k k)))) := hB_mul
    _ ≤ (6 * Real.sqrt (Real.log (9 * (n : ℝ)))) * sphereMedian ℓk := by
        gcongr

/-- **Lemma `lem:mmc:qnorm` (`main.tex:820-824`)**:
For `n ≥ 2`, every `Q'`-norm `ℓ` on `ℝⁿ` satisfies `mmc ℓ ≤ 20 * Real.log n`. -/
theorem mmc_le_log_of_isQPrimeNorm {n : ℕ} (hn : 2 ≤ n) {ℓ : SymmetricNorm n}
    (hQ' : IsQPrimeNorm ℓ) :
    mmc ℓ ≤ 20 * Real.log (n : ℝ) := by
  have h1 := mmc_le_of_isQPrimeNorm (by omega) hQ'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using log_one_add_ge_half zero_le_one le_rfl
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := hlog2.trans (Real.log_le_log (by norm_num) hn2)
  have h9n : 9 * (n : ℝ) ≤ (n : ℝ) ^ 5 := by
    have h4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hn2 4; linarith
    nlinarith
  have hlog9n : Real.log (9 * (n : ℝ)) ≤ 5 * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity) h9n
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hsq : (6 * Real.sqrt (Real.log (9 * (n : ℝ)))) ^ 2 ≤ (20 * Real.log (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Real.log_nonneg (by linarith))]
    nlinarith
  have h2 : 6 * Real.sqrt (Real.log (9 * (n : ℝ))) ≤ 20 * Real.log (n : ℝ) := by
    nlinarith [Real.sqrt_nonneg (Real.log (9 * (n : ℝ)))]
  exact h1.trans h2

/-- Every `L_p` norm with `1 ≤ p ≤ 2` is a `Q'`-norm (`main.tex:815`). -/
theorem lpSymmetricNorm_isQPrimeNorm (n : ℕ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    IsQPrimeNorm (lpSymmetricNorm n hp1) := by
  by_cases hp_eq1 : p = 1
  · subst hp_eq1
    rw [isQPrimeNorm_iff, isQNorm_iff]
    refine ⟨dualSymmetricNorm (lpSymmetricNorm n le_rfl), fun y ↦ ?_⟩
    -- Identify `dualSymmetricNorm L_1` with `L_∞`: `L_∞(y) = √(L_∞(y²))`.
    by_cases hn0 : n = 0
    · subst hn0
      have hy0 : y = 0 := Subsingleton.elim _ _
      subst hy0
      have hsq0 : sqVec (0 : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
      simp [hsq0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hinf_eq : ∀ z : EuclideanSpace ℝ (Fin n),
          dualSymmetricNorm (lpSymmetricNorm n le_rfl) z =
            Finset.univ.sup' ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ |z i|) := by
        intro z
        set M : ℝ := Finset.univ.sup' ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ |z i|)
        refine le_antisymm ?_ ?_
        · rw [dualSymmetricNorm_le_iff]
          intro x hx
          rw [lpSymmetricNorm_apply, lpVecNorm_one] at hx
          have hM_nn : 0 ≤ M := le_trans (abs_nonneg (z ⟨0, hn1⟩))
            (Finset.le_sup' (fun i : Fin n ↦ |z i|) (Finset.mem_univ ⟨0, hn1⟩))
          calc ⟪x, z⟫
              = ∑ i : Fin n, z i * x i := by
                simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            _ ≤ ∑ i : Fin n, |z i| * |x i| := Finset.sum_le_sum fun i _ ↦ by
                rw [← abs_mul]; exact le_abs_self _
            _ ≤ ∑ i : Fin n, M * |x i| := Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (fun j : Fin n ↦ |z j|) (Finset.mem_univ i)) (abs_nonneg _)
            _ = M * ∑ i : Fin n, |x i| := (Finset.mul_sum _ _ _).symm
            _ ≤ M * 1 := mul_le_mul_of_nonneg_left hx hM_nn
            _ = M := mul_one M
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          let s : ℝ := if 0 ≤ z i then 1 else -1
          let x : EuclideanSpace ℝ (Fin n) := s • EuclideanSpace.single i (1 : ℝ)
          have hx1 : lpSymmetricNorm n le_rfl x ≤ 1 := by
            rw [lpSymmetricNorm_apply, lpVecNorm_one]
            have hsum : ∑ j : Fin n, |x j| = |s| := by
              rw [Finset.sum_eq_single i]
              · simp [x, EuclideanSpace.single]
              · intro j _ hji; simp [x, EuclideanSpace.single, Ne.symm hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hsum]; dsimp only [s]; split_ifs <;> norm_num
          have hle := inner_le_dualNormFun (lpSymmetricNorm n le_rfl) hx1 z
          have hinner : ⟪x, z⟫ = |z i| := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, x]
            rw [Finset.sum_eq_single i]
            · simp only [PiLp.smul_apply, smul_eq_mul, s]
              have hsingle : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
                simp [EuclideanSpace.single]
              rw [hsingle, mul_one]
              split_ifs with hz
              · rw [abs_of_nonneg hz, mul_one]
              · rw [abs_of_neg (not_le.mp hz)]; ring
            · intro j _ hji; simp [EuclideanSpace.single, Ne.symm hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hinner, ← dualSymmetricNorm_apply] at hle
          exact hle
      rw [hinf_eq y, hinf_eq (sqVec y)]
      set M : ℝ := Finset.univ.sup' ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ |y i|)
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg (y ⟨0, hn1⟩))
        (Finset.le_sup' (fun i : Fin n ↦ |y i|) (Finset.mem_univ ⟨0, hn1⟩))
      have hsup_sq :
          Finset.univ.sup' ⟨⟨0, hn1⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ |(sqVec y) i|) =
          M ^ 2 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          rw [sqVec_apply, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (Finset.le_sup' (fun j : Fin n ↦ |y j|) (Finset.mem_univ i)) 2
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
            (fun i : Fin n ↦ |y i|)
          change M = |y i₀| at hi₀
          rw [hi₀, sq_abs]
          have hle := Finset.le_sup' (fun i : Fin n ↦ |(sqVec y) i|) (Finset.mem_univ i₀)
          rwa [sqVec_apply, abs_of_nonneg (sq_nonneg _)] at hle
      rw [hsup_sq, Real.sqrt_sq hM_nn]
  · have hp_gt1 : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq1)
    set q : ℝ := p / (p - 1)
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq_ge2 : 2 ≤ q := by
      dsimp only [q]; rw [le_div_iff₀ (by linarith)]; linarith
    have hq2_ge1 : 1 ≤ q / 2 := by linarith
    have hpq : Real.HolderConjugate p q :=
      (Real.holderConjugate_iff_eq_conjExponent hp_gt1).mpr rfl
    rw [isQPrimeNorm_iff, isQNorm_iff]
    refine ⟨lpSymmetricNorm n hq2_ge1, fun y ↦ ?_⟩
    -- Identify `dualSymmetricNorm L_p` with `L_q`.
    have hdual_eq : dualSymmetricNorm (lpSymmetricNorm n hp1) y = lpVecNorm q y := by
      refine le_antisymm ?_ ?_
      · rw [dualSymmetricNorm_le_iff]
        intro x hx
        rw [lpSymmetricNorm_apply] at hx
        have h1 : ⟪x, y⟫ ≤ ∑ i : Fin n, |x i| * |y i| := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_comm, ← abs_mul]; exact le_abs_self _
        have hhold := Real.inner_le_Lp_mul_Lq Finset.univ (fun i ↦ |x i|) (fun i ↦ |y i|) hpq
        simp only [abs_abs] at hhold
        calc ⟪x, y⟫ ≤ ∑ i : Fin n, |x i| * |y i| := h1
          _ ≤ lpVecNorm p x * lpVecNorm q y := by simpa [lpVecNorm_eq] using hhold
          _ ≤ 1 * lpVecNorm q y := mul_le_mul_of_nonneg_right hx (lpVecNorm_nonneg q y)
          _ = lpVecNorm q y := one_mul _
      · by_cases hy0 : y = 0
        · subst hy0
          rw [(lpVecNorm_eq_zero_iff hq_pos).mpr rfl]
          exact (dualSymmetricNorm (lpSymmetricNorm n hp1)).apply_nonneg 0
        · have hyq_pos : 0 < lpVecNorm q y := by
            have hne : lpVecNorm q y ≠ 0 := mt (lpVecNorm_eq_zero_iff hq_pos).mp hy0
            exact lt_of_le_of_ne (lpVecNorm_nonneg q y) (Ne.symm hne)
          let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
            (if 0 ≤ y i then (1 : ℝ) else -1) * (|y i| ^ (q - 1) / (lpVecNorm q y) ^ (q - 1))
          have hqp_eq : (q - 1) * p = q := by
            dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring
          have hx_norm : lpSymmetricNorm n hp1 x = 1 := by
            rw [lpSymmetricNorm_apply, lpVecNorm_eq]
            have hsum_q : ∑ i : Fin n, |y i| ^ q = (lpVecNorm q y) ^ q := by
              rw [lpVecNorm_eq, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            have hterm : ∀ i : Fin n, |x i| ^ p = |y i| ^ q / (lpVecNorm q y) ^ q := fun i ↦ by
              have hsign : |if 0 ≤ y i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
              have hxi : |x i| = |y i| ^ (q - 1) / (lpVecNorm q y) ^ (q - 1) := by
                simp only [x, abs_mul, hsign, one_mul]
                exact abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                  (Real.rpow_nonneg hyq_pos.le _))
              rw [hxi, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg hyq_pos.le _), ← Real.rpow_mul (abs_nonneg _),
                ← Real.rpow_mul hyq_pos.le, hqp_eq]
            simp_rw [hterm, ← Finset.sum_div, hsum_q,
              div_self (Real.rpow_pos_of_pos hyq_pos q).ne', Real.one_rpow]
          have hle := inner_le_dualNormFun (lpSymmetricNorm n hp1) hx_norm.le y
          have hinner : ⟪x, y⟫ = lpVecNorm q y := by
            have hsum_q : ∑ i : Fin n, |y i| ^ q = (lpVecNorm q y) ^ q := by
              rw [lpVecNorm_eq, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, x]
            have hterm : ∀ i : Fin n,
                y i * ((if 0 ≤ y i then (1 : ℝ) else -1) *
                  (|y i| ^ (q - 1) / (lpVecNorm q y) ^ (q - 1))) =
                |y i| ^ q / (lpVecNorm q y) ^ (q - 1) := fun i ↦ by
              have hsy : y i * (if 0 ≤ y i then (1 : ℝ) else -1) = |y i| := by
                split_ifs with hyi
                · rw [mul_one, abs_of_nonneg hyi]
                · rw [abs_of_neg (not_le.mp hyi)]; ring
              rw [← mul_assoc, hsy, mul_div_assoc']
              congr 1
              by_cases hyi0 : y i = 0
              · rw [hyi0, abs_zero, zero_mul, Real.zero_rpow hq_pos.ne']
              · have habs_pos : 0 < |y i| := abs_pos.mpr hyi0
                conv_lhs => lhs; rw [← Real.rpow_one |y i|]
                rw [← Real.rpow_add habs_pos, show (1 : ℝ) + (q - 1) = q by ring]
            simp_rw [hterm, ← Finset.sum_div, hsum_q]
            rw [← Real.rpow_sub hyq_pos, show q - (q - 1) = 1 by ring, Real.rpow_one]
          rw [hinner, ← dualSymmetricNorm_apply] at hle
          exact hle
    rw [hdual_eq, lpSymmetricNorm_apply, lpVecNorm_eq, lpVecNorm_eq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    have hexp : 1 / (q / 2) * (1 / 2) = 1 / q := by field_simp [hq_pos.ne']
    rw [hexp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sqVec_apply, abs_of_nonneg (sq_nonneg (y i)), ← sq_abs, ← Real.rpow_natCast |y i| 2,
      ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ q two_ne_zero]

/-- **Corollary `cor:qnorm` (`main.tex:827-830`)**:
For any `Q'`-norm `ℓ` (including every `L_p` norm with `1 ≤ p ≤ 2`), `symNorm W m ε ℓ` outputs a
`(1 + ε)`-approximation on sliding windows of length `≤ m` with failure probability `≤ 1 / 3` using
`poly(1 / ε, log (m + n))` bits of space (`C * (max 1 (1 / ε)) ^ 16 * (log (m + n)) ^ 10`). -/
theorem cor_qnorm :
    ∃ C : ℝ, 0 < C ∧ ∀ {n W m : ℕ} {ε : ℝ},
      2 ≤ n → 1 ≤ m → 0 < ε → ∀ {ℓ : SymmetricNorm n}, IsQPrimeNorm ℓ →
      (symNorm W m ε ℓ).Solves (1 / 3)
        (fun s y ↦ ℓ (windowFreqVec W s) ≤ y ∧ y ≤ (1 + ε) * ℓ (windowFreqVec W s)) m ∧
      ∃ b : ℕ,
        (symNorm W m ε ℓ).SpaceLE m b ∧
        (b : ℝ) ≤ C * (max 1 (1 / ε)) ^ 16 * (Real.log ((m : ℝ) + (n : ℝ))) ^ 10 := by
  obtain ⟨C, hC, hsp⟩ := spaceLE_symNorm
  refine ⟨108 * C, by positivity, fun {n W m ε} hn hm hε {ℓ} hQ' ↦ ?_⟩
  refine ⟨solves_symNorm hn hm hε ℓ, ?_⟩
  obtain ⟨b, hb_sp, hb_le⟩ := hsp (W := W) hn hm hε ℓ
  refine ⟨b, hb_sp, hb_le.trans ?_⟩
  have hmmc := mmc_le_of_isQPrimeNorm (by omega) hQ'
  have h9n : 9 * (n : ℝ) ≤ ((m : ℝ) + (n : ℝ)) ^ 3 := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h3 : ((n : ℝ) + 1) ^ 3 ≤ ((m : ℝ) + (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h4 : 9 * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    linarith
  have hlog9n : Real.log (9 * (n : ℝ)) ≤ 3 * Real.log ((m : ℝ) + (n : ℝ)) := by
    have h := Real.log_le_log (by positivity) h9n
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hmmc2 : (mmc ℓ) ^ 2 ≤ 108 * Real.log ((m : ℝ) + (n : ℝ)) := by
    have hsq := pow_le_pow_left₀ (zero_le_one.trans (one_le_mmc ℓ)) hmmc 2
    have h9n_ge1 : (1 : ℝ) ≤ 9 * (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [mul_pow, Real.sq_sqrt (Real.log_nonneg h9n_ge1)] at hsq
    linarith
  have hL_nn : 0 ≤ Real.log ((m : ℝ) + (n : ℝ)) :=
    Real.log_nonneg (by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
  calc C * (mmc ℓ) ^ 2 * (max 1 (1 / ε)) ^ 16 * (Real.log ((m : ℝ) + (n : ℝ))) ^ 9
      ≤ C * (108 * Real.log ((m : ℝ) + (n : ℝ))) * (max 1 (1 / ε)) ^ 16 *
          (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by gcongr
    _ = 108 * C * (max 1 (1 / ε)) ^ 16 * (Real.log ((m : ℝ) + (n : ℝ))) ^ 10 := by ring

/-! ### `L_p` Norms for `p > 2` (`lem:mmc:lp`, `cor:lp`, `main.tex:834-844`) -/

/-- **Lemma `lem:mmc:lp` (`main.tex:834-838`)**:
For every `p > 2` and `n ≥ 1`, `mmc (lpSymmetricNorm n hp) ≤ n ^ (1 / 2 - 1 / p)`. -/
theorem mmc_lp_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 2 < p) :
    mmc (lpSymmetricNorm n (by linarith : 1 ≤ p)) ≤ (n : ℝ) ^ (1 / 2 - 1 / p) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  rw [mmc_le_iff hn (lpSymmetricNorm n hp1)]
  intro k hk1 hkn
  set ℓk : SymmetricNorm k := (lpSymmetricNorm n hp1).restrict hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hℓk_eq : ∀ x : EuclideanSpace ℝ (Fin k), ℓk x = lpVecNorm p x := by
    intro x
    rw [SymmetricNorm.restrict_apply, lpSymmetricNorm_apply, lpVecNorm_eq, lpVecNorm_eq]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k),
        |embedPrefix hkn x i| ^ p = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [embedPrefix_apply_ge hkn x i (Nat.not_lt.mp (Finset.mem_filter.mp hi).2),
        abs_zero, Real.zero_rpow hp_pos.ne']
    rw [h0, add_zero]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, by simp [j.isLt], rfl⟩)
      (fun i hi ↦ by rw [embedPrefix_apply_lt hkn x i (Finset.mem_filter.mp hi).2])
  -- Upper bound: `sphereMax ℓk ≤ 1`.
  have hmax_le : sphereMax ℓk ≤ 1 := by
    obtain ⟨u, hu⟩ := exists_mem_sphere_eq_sphereMax hk1 ℓk
    rw [← hu, hℓk_eq, lpVecNorm_eq]
    have hnorm_sq : ∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ 2 = 1 := by
      have h1 : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs] using h2
    have hsum_le : ∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ p ≤ 1 := by
      calc ∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ p
          ≤ ∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj_le1 : |(u : EuclideanSpace ℝ (Fin k)) j| ≤ 1 := by
              have h := PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin k)) j
              rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.property] at h
            by_cases hj0 : (u : EuclideanSpace ℝ (Fin k)) j = 0
            · rw [hj0, abs_zero, Real.zero_rpow hp_pos.ne', zero_pow two_ne_zero]
            · rw [← Real.rpow_natCast |(u : EuclideanSpace ℝ (Fin k)) j| 2, Nat.cast_ofNat]
              exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hj0) hj_le1 hp.le
        _ = 1 := hnorm_sq
    calc (∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ p) ^ (1 / p)
        ≤ (1 : ℝ) ^ (1 / p) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_le (by positivity)
      _ = 1 := Real.one_rpow _
  -- Lower bound: `∀ u ∈ S^{k-1}, k ^ (1 / p - 1 / 2) ≤ ℓk u`.
  have hmed_ge : (k : ℝ) ^ (1 / p - 1 / 2) ≤ sphereMedian ℓk := by
    refine le_sphereMedian_of_forall_le hk1 ℓk fun u ↦ ?_
    rw [hℓk_eq, lpVecNorm_eq]
    set r : ℝ := p / 2
    set s : ℝ := p / (p - 2)
    have hrs : Real.HolderConjugate r s :=
      (Real.holderConjugate_iff_eq_conjExponent (by dsimp only [r]; linarith)).mpr (by
        dsimp only [r, s]
        field_simp [hp_pos.ne', show p - 2 ≠ 0 by linarith])
    have hnorm_sq : ∑ j : Fin k, ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2 = 1 := by
      have h1 : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hhold := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun j : Fin k ↦ ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2) (fun _ ↦ (1 : ℝ)) hrs
    have hlhs : ∑ j : Fin k, ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2 * 1 = 1 := by
      simpa using hnorm_sq
    have hterm1 : (∑ j : Fin k, |((u : EuclideanSpace ℝ (Fin k)) j) ^ 2| ^ r) ^ (1 / r) =
        ((∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ p) ^ (1 / p)) ^ 2 := by
      have hinner : ∀ j : Fin k, |((u : EuclideanSpace ℝ (Fin k)) j) ^ 2| ^ r =
          |(u : EuclideanSpace ℝ (Fin k)) j| ^ p := fun j ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs,
          ← Real.rpow_natCast |(u : EuclideanSpace ℝ (Fin k)) j| 2,
          ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
        dsimp only [r]; rw [mul_div_cancel₀ p two_ne_zero]
      simp_rw [hinner]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _), Nat.cast_ofNat]
      congr 1; dsimp only [r]; field_simp [hp_pos.ne']
    have hterm2 : (∑ _j : Fin k, |(1 : ℝ)| ^ s) ^ (1 / s) = (k : ℝ) ^ (1 - 2 / p) := by
      simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1; dsimp only [s]; field_simp [hp_pos.ne', show p - 2 ≠ 0 by linarith]
    rw [hlhs, hterm1, hterm2] at hhold
    have hsq : ((k : ℝ) ^ (1 / p - 1 / 2)) ^ 2 ≤
        ((∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ p) ^ (1 / p)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le, Nat.cast_ofNat,
        show (1 / p - 1 / 2) * 2 = -(1 - 2 / p) by ring, Real.rpow_neg hk_pos.le,
        inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hk_pos _)]
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Real.rpow_nonneg hk_pos.le _),
      Real.sqrt_sq (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)] at hrt
  rw [mc_eq, div_le_iff₀ (sphereMedian_pos hk1 ℓk)]
  have hexp_nn : 0 ≤ 1 / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp.le
    linarith
  have hk_le_n : (k : ℝ) ^ (1 / 2 - 1 / p) ≤ (n : ℝ) ^ (1 / 2 - 1 / p) :=
    Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hkn) hexp_nn
  have hprod1 : (k : ℝ) ^ (1 / 2 - 1 / p) * (k : ℝ) ^ (1 / p - 1 / 2) = 1 := by
    rw [← Real.rpow_add hk_pos, show 1 / 2 - 1 / p + (1 / p - 1 / 2) = 0 by ring, Real.rpow_zero]
  calc sphereMax ℓk ≤ 1 := hmax_le
    _ = (k : ℝ) ^ (1 / 2 - 1 / p) * (k : ℝ) ^ (1 / p - 1 / 2) := hprod1.symm
    _ ≤ (n : ℝ) ^ (1 / 2 - 1 / p) * sphereMedian ℓk :=
        mul_le_mul hk_le_n hmed_ge (Real.rpow_nonneg hk_pos.le _) (by positivity)

/-- **Corollary `cor:lp` (`main.tex:840-843`)**:
For `p > 2`, `symNorm W m ε (lpSymmetricNorm n hp)` outputs a `(1 + ε)`-approximation to the `L_p`
norm on sliding windows of length `≤ m` with failure probability `≤ 1 / 3` using
`n ^ (1 - 2 / p) · poly(1 / ε, log (m + n))` bits of space. -/
theorem cor_lp :
    ∃ C : ℝ, 0 < C ∧ ∀ {n W m : ℕ} {ε p : ℝ},
      2 ≤ n → 1 ≤ m → 0 < ε → (hp : 2 < p) →
      (symNorm W m ε (lpSymmetricNorm n (by linarith : 1 ≤ p))).Solves (1 / 3)
        (fun s y ↦ lpSymmetricNorm n (by linarith : 1 ≤ p) (windowFreqVec W s) ≤ y ∧
          y ≤ (1 + ε) * lpSymmetricNorm n (by linarith : 1 ≤ p) (windowFreqVec W s)) m ∧
      ∃ b : ℕ,
        (symNorm W m ε (lpSymmetricNorm n (by linarith : 1 ≤ p))).SpaceLE m b ∧
        (b : ℝ) ≤ C * (n : ℝ) ^ (1 - 2 / p) * (max 1 (1 / ε)) ^ 16 *
          (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by
  obtain ⟨C, hC, hsp⟩ := spaceLE_symNorm
  refine ⟨C, hC, fun {n W m ε p} hn hm hε hp ↦ ?_⟩
  refine ⟨solves_symNorm hn hm hε (lpSymmetricNorm n (by linarith : 1 ≤ p)), ?_⟩
  obtain ⟨b, hb_sp, hb_le⟩ := hsp (W := W) hn hm hε (lpSymmetricNorm n (by linarith : 1 ≤ p))
  refine ⟨b, hb_sp, hb_le.trans ?_⟩
  have hmmc := mmc_lp_le (n := n) (by omega) hp
  have hmmc2 : (mmc (lpSymmetricNorm n (by linarith : 1 ≤ p))) ^ 2 ≤ (n : ℝ) ^ (1 - 2 / p) := by
    have h1 := pow_le_pow_left₀ (zero_le_one.trans (one_le_mmc _)) hmmc 2
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 - 1 / p)) 2, ← Real.rpow_mul (Nat.cast_nonneg n),
      Nat.cast_ofNat, show (1 / 2 - 1 / p) * 2 = 1 - 2 / p by ring] at h1
    exact h1
  have hL_nn : 0 ≤ Real.log ((m : ℝ) + (n : ℝ)) :=
    Real.log_nonneg (by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
  gcongr

/-! ### Top-`k` Norms (`lem:mmc:topk`, `cor:topk`, `main.tex:853-863`) -/

/-- Reverse-Markov lower bound on the uniform-sphere probability that `‖u‖₁ ≥ (1 / 4) * √m`:
`Pr[‖u‖₁ ≥ (1 / 4) * √m] > 1 / 2`. -/
private theorem l1_sphere_measureReal_gt_half {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) <
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).real
        {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 |
          (1 / 4 : ℝ) * Real.sqrt m ≤ lpSymmetricNorm m le_rfl u} := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  let p1 : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) := (lpSymmetricNorm m le_rfl).toSeminorm
  -- Step 1: `∫ u, ‖u‖₁ ∂μ ≥ (3 / 4) * √m` via `TauCeti`'s Gaussian comparison.
  have hgauss_int : ∫ x, p1 x ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      (m : ℝ) * Real.sqrt (2 / Real.pi) := by
    let P : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m ↦ gaussianReal 0 1)
    have hmap : P.map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin m)) :=
      ProbabilityTheory.map_pi_eq_stdGaussian
    have hp1_cont : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ p1 x) :=
      (lpSymmetricNorm m le_rfl).continuous
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable
    rw [← hmap, MeasureTheory.integral_map htoLp_meas.aemeasurable hp1_cont.aestronglyMeasurable]
    have hfun : (fun v : Fin m → ℝ ↦ p1 (WithLp.toLp 2 v)) = fun v ↦ ∑ j : Fin m, |v j| := by
      ext v
      exact (lpSymmetricNorm_apply m le_rfl (WithLp.toLp 2 v)).trans
        (lpVecNorm_one (WithLp.toLp 2 v))
    rw [hfun, MeasureTheory.integral_finsetSum]
    · have heach : ∀ j : Fin m, ∫ v, |v j| ∂P = Real.sqrt (2 / Real.pi) := by
        intro j
        have hmp : MeasurePreserving (Function.eval j) P (gaussianReal 0 1) :=
          MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
        have h1 : ∫ v, |v j| ∂P = ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by
          symm
          rw [← hmp.map_eq]
          exact MeasureTheory.integral_map (measurable_pi_apply j).aemeasurable
            continuous_abs.aestronglyMeasurable
        rw [h1, TauCeti.Probability.integral_abs_gaussianReal 1]
        simp
      simp [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    · intro j _
      have hmp : MeasurePreserving (Function.eval j) P (gaussianReal 0 1) :=
        MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) j
      have habs_int : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
        ((ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
      exact hmp.integrable_comp_of_integrable habs_int
  have hmean_ge : (3 / 4 : ℝ) * Real.sqrt m ≤ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      lpSymmetricNorm m le_rfl u ∂μ := by
    have hcmp := Seminorm.div_sqrt_finrank_le_integral_seminorm_uniformSphereMeasure p1
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by
      simp
    rw [hfin, hgauss_int] at hcmp
    have hsqrt_pi : (3 / 4 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hdiv : (9 / 16 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) hpi_pos]; linarith
      have hrt := Real.sqrt_le_sqrt hdiv
      rwa [show Real.sqrt (9 / 16 : ℝ) = 3 / 4 by
        rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hrt
    have hdiv_eq : (m : ℝ) * Real.sqrt (2 / Real.pi) / Real.sqrt m =
        Real.sqrt (2 / Real.pi) * Real.sqrt m := by
      have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hsm_pos.ne']
      nlinarith
    rw [hdiv_eq] at hcmp
    exact (mul_le_mul_of_nonneg_right hsqrt_pi hsm_pos.le).trans hcmp
  -- Step 2: Reverse Markov on `g u = √m - ‖u‖₁ ≥ 0` gives `Pr[‖u‖₁ ≥ (1 / 4) √m] ≥ 2 / 3 > 1 / 2`.
  have hl1_le : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      lpSymmetricNorm m le_rfl u ≤ Real.sqrt m := by
    intro u
    rw [lpSymmetricNorm_apply, lpVecNorm_one]
    have hnorm_u : ∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2 = 1 := by
      have h1 : ‖(u : EuclideanSpace ℝ (Fin m))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs] using h2
    have hcs : (∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j| * (1 : ℝ)) ^ 2 ≤
        (∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2) * (∑ _j : Fin m, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    simp only [mul_one, hnorm_u, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, one_mul] at hcs
    have hrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hrt
  set A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    {u | (1 / 4 : ℝ) * Real.sqrt m ≤ lpSymmetricNorm m le_rfl u}
  have hcont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      lpSymmetricNorm m le_rfl u) :=
    (lpSymmetricNorm m le_rfl).continuous.comp continuous_subtype_val
  have hmeas_A : MeasurableSet A := (isClosed_le continuous_const hcont).measurableSet
  have hμ_int : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      Real.sqrt m - lpSymmetricNorm m le_rfl u) μ :=
    (continuous_const.sub hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg_nn : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      0 ≤ Real.sqrt m - lpSymmetricNorm m le_rfl u := fun u ↦
    sub_nonneg.mpr (hl1_le u)
  have hint_g : ∫ u, (Real.sqrt m - lpSymmetricNorm m le_rfl u) ∂μ ≤ (1 / 4 : ℝ) * Real.sqrt m := by
    have h1 := MeasureTheory.integral_sub (integrable_const (μ := μ) (Real.sqrt m))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [h1, MeasureTheory.integral_const, uniformSphereMeasure_real_univ hm, one_smul]
    linarith
  have hmarkov : ((3 / 4 : ℝ) * Real.sqrt m) * μ.real Aᶜ ≤
      ∫ u, (Real.sqrt m - lpSymmetricNorm m le_rfl u) ∂μ := by
    have hset_le : ∫ u in Aᶜ, ((3 / 4 : ℝ) * Real.sqrt m) ∂μ ≤
        ∫ u in Aᶜ, (Real.sqrt m - lpSymmetricNorm m le_rfl u) ∂μ := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
        hμ_int.integrableOn hmeas_A.compl fun u hu ↦ ?_
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hu
      linarith
    have hconst : ∫ _u in Aᶜ, ((3 / 4 : ℝ) * Real.sqrt m) ∂μ =
        ((3 / 4 : ℝ) * Real.sqrt m) * μ.real Aᶜ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    have hle_tot : ∫ u in Aᶜ, (Real.sqrt m - lpSymmetricNorm m le_rfl u) ∂μ ≤
        ∫ u, (Real.sqrt m - lpSymmetricNorm m le_rfl u) ∂μ :=
      MeasureTheory.setIntegral_le_integral hμ_int (Filter.Eventually.of_forall hg_nn)
    linarith
  have hcompl_le : μ.real Aᶜ ≤ 1 / 3 := by
    have h1 : ((3 / 4 : ℝ) * Real.sqrt m) * μ.real Aᶜ ≤ (1 / 4 : ℝ) * Real.sqrt m :=
      hmarkov.trans hint_g
    have hpos : 0 < (3 / 4 : ℝ) * Real.sqrt m := by positivity
    nlinarith
  have hsum_meas : μ.real A + μ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hmeas_A.compl, Set.union_compl_self,
      uniformSphereMeasure_real_univ hm]
  linarith

/-- **Lemma `lem:mmc:topk` (`main.tex:853-857`)**:
For every `1 ≤ k ≤ n`, `mmc (topKSymmetricNorm n k hk) ≤ 4 √(n / k)`. -/
theorem mmc_topK_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    mmc (topKSymmetricNorm n k hk) ≤ 4 * Real.sqrt ((n : ℝ) / (k : ℝ)) := by
  have hn : 1 ≤ n := hk.trans hkn
  rw [mmc_le_iff hn (topKSymmetricNorm n k hk)]
  intro m hm1 hmn
  set ℓm : SymmetricNorm m := (topKSymmetricNorm n k hk).restrict hmn
  set r : ℕ := min k m
  have hr1 : 1 ≤ r := le_min hk hm1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hℓm_eq : ∀ x : EuclideanSpace ℝ (Fin m), ℓm x = topKNormFun k x := by
    intro x
    rw [SymmetricNorm.restrict_apply, topKSymmetricNorm_apply]
    refine le_antisymm ?_ ?_
    · rw [topKNormFun_le_iff]
      intro s hs
      let sm : Finset (Fin m) := (s.filter fun i : Fin n ↦ i.val < m).attach.image
        fun i ↦ ⟨i.val.val, (Finset.mem_filter.mp
          (i.property : i.val ∈ s.filter fun k : Fin n ↦ k.val < m)).2⟩
      have hsm_card : sm.card ≤ k := by
        calc sm.card ≤ (s.filter fun i : Fin n ↦ i.val < m).attach.card := Finset.card_image_le
          _ = (s.filter fun i : Fin n ↦ i.val < m).card := Finset.card_attach
          _ ≤ s.card := Finset.card_filter_le _ _
          _ ≤ k := hs
      have hsum_eq : ∑ i ∈ s, |embedPrefix hmn x i| = ∑ j ∈ sm, |x j| := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun i : Fin n ↦ i.val < m)]
        have h0 : ∑ i ∈ s.filter (fun i : Fin n ↦ ¬i.val < m), |embedPrefix hmn x i| = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [embedPrefix_apply_ge hmn x i (Nat.not_lt.mp (Finset.mem_filter.mp hi).2), abs_zero]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          rcases Finset.mem_image.mp hj with ⟨⟨i, hi⟩, -, rfl⟩
          exact ⟨i, hi, rfl⟩
        · intro i hi
          rw [embedPrefix_apply_lt hmn x i (Finset.mem_filter.mp hi).2]
      rw [hsum_eq]
      exact sum_le_topKNormFun hsm_card x
    · rw [topKNormFun_le_iff]
      intro s hs
      let sn : Finset (Fin n) := s.image fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
      have hsn_card : sn.card ≤ k := Finset.card_image_le.trans hs
      have hsum_eq : ∑ j ∈ s, |x j| = ∑ i ∈ sn, |embedPrefix hmn x i| := by
        refine Finset.sum_bij (fun j _ ↦ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩)
          (fun j hj ↦ Finset.mem_image_of_mem _ hj)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi ↦ by rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
          (fun j _ ↦ by rw [embedPrefix_apply_lt hmn x _ j.isLt])
      rw [hsum_eq]
      exact sum_le_topKNormFun hsn_card (embedPrefix hmn x)
  -- Step 1: `sphereMax ℓm ≤ √r`.
  have hmax_le : sphereMax ℓm ≤ Real.sqrt r := by
    obtain ⟨u, hu⟩ := exists_mem_sphere_eq_sphereMax hm1 ℓm
    rw [← hu, hℓm_eq, topKNormFun_le_iff]
    intro s hs
    have hs_ler : s.card ≤ r := le_min hs (by simpa using Finset.card_le_univ s)
    have hcs : (∑ j ∈ s, |(u : EuclideanSpace ℝ (Fin m)) j| * (1 : ℝ)) ^ 2 ≤
        (∑ j ∈ s, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2) * (∑ _j ∈ s, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
    have hnorm_s : ∑ j ∈ s, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2 ≤ 1 := by
      have htot : ∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2 = 1 := by
        have h1 : ‖(u : EuclideanSpace ℝ (Fin m))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
        have h2 := congrArg (· ^ 2) h1
        rw [EuclideanSpace.norm_sq_eq] at h2
        simpa [Real.norm_eq_abs] using h2
      calc ∑ j ∈ s, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2
          ≤ ∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = 1 := htot
    have hsq : (∑ j ∈ s, |(u : EuclideanSpace ℝ (Fin m)) j|) ^ 2 ≤ (r : ℝ) := by
      have hcard_r : (s.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs_ler
      have h1 : (∑ j ∈ s, |(u : EuclideanSpace ℝ (Fin m)) j| ^ 2) * (s.card : ℝ) ≤ 1 * (r : ℝ) :=
        mul_le_mul hnorm_s hcard_r (Nat.cast_nonneg _) zero_le_one
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hrt
  -- Step 2: `ℓm(1_m) = r`, so `ℓm(u) ≥ (r / m) * ‖u‖₁`, hence `sphereMedian ℓm ≥ r / (4 √m)`.
  have hones_eq : ℓm (prefixOnesVec m m) = (r : ℝ) := by
    rw [hℓm_eq]
    refine le_antisymm ?_ ?_
    · rw [topKNormFun_le_iff]
      intro s hs
      have hle : s.card ≤ r := le_min hs (by simpa using Finset.card_le_univ s)
      have hsum : ∑ j ∈ s, |(prefixOnesVec m m) j| = (s.card : ℝ) := by
        simp [prefixOnesVec_apply, Finset.sum_const]
      rw [hsum]; exact_mod_cast hle
    · let sr : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.val < r
      have hsr_card : sr.card = r := by
        have hrm : r ≤ m := min_le_right k m
        calc sr.card = (Finset.univ : Finset (Fin r)).card :=
              Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hrm⟩, by simp [sr, j.isLt], rfl⟩)
          _ = r := Finset.card_fin r
      have hle := sum_le_topKNormFun (k := k) (s := sr) (hsr_card ▸ min_le_left k m)
        (prefixOnesVec m m)
      have hsum : ∑ j ∈ sr, |(prefixOnesVec m m) j| = (r : ℝ) := by
        simp [prefixOnesVec_apply, Finset.sum_const, hsr_card]
      linarith
  have hmed_ge : (r : ℝ) / (4 * Real.sqrt m) ≤ sphereMedian ℓm := by
    refine le_sphereMedian_of_measureReal_ge_gt_half hm1 ℓm ?_
    refine lt_of_lt_of_le (l1_sphere_measureReal_gt_half hm1) (measureReal_mono fun u hu ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hdom : ((r : ℝ) / (m : ℝ)) * lpSymmetricNorm m le_rfl u ≤ ℓm u := by
      have havg := ℓm.sum_div_card_mul_ones_le hm1 (u : EuclideanSpace ℝ (Fin m))
      rw [hones_eq] at havg
      rw [lpSymmetricNorm_apply, lpVecNorm_one]
      linarith [show (∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j|) / (m : ℝ) * (r : ℝ) =
        (r : ℝ) / (m : ℝ) * ∑ j : Fin m, |(u : EuclideanSpace ℝ (Fin m)) j| by ring]
    have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hstep := (mul_le_mul_of_nonneg_left hu (div_nonneg hr_pos.le hm_pos.le)).trans hdom
    have heq : (r : ℝ) / (m : ℝ) * ((1 / 4 : ℝ) * Real.sqrt m) = (r : ℝ) / (4 * Real.sqrt m) := by
      have hsq : Real.sqrt m * Real.sqrt m = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsm_pos.ne']
      nlinarith
    linarith
  -- Step 3: divide `√r` by `r / (4 √m)`.
  rw [mc_eq, div_le_iff₀ (sphereMedian_pos hm1 ℓm)]
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hratio_eq : Real.sqrt r = (4 * Real.sqrt ((m : ℝ) / (r : ℝ))) *
      ((r : ℝ) / (4 * Real.sqrt m)) := by
    rw [Real.sqrt_div hm_pos.le]
    have hsq : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    field_simp [hsm_pos.ne', hsr_pos.ne']
    nlinarith
  have hmr_le : (m : ℝ) / (r : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    by_cases hmk : m ≤ k
    · have hr_eq : r = m := min_eq_right hmk
      rw [hr_eq, div_self hm_pos.ne', one_le_div (by exact_mod_cast (by omega : 0 < k))]
      exact_mod_cast hkn
    · have hr_eq : r = k := min_eq_left (le_of_not_ge hmk)
      rw [hr_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) (by positivity)
  calc sphereMax ℓm ≤ Real.sqrt r := hmax_le
    _ = (4 * Real.sqrt ((m : ℝ) / (r : ℝ))) * ((r : ℝ) / (4 * Real.sqrt m)) := hratio_eq
    _ ≤ (4 * Real.sqrt ((n : ℝ) / (k : ℝ))) * sphereMedian ℓm := by gcongr

/-- **Corollary `cor:topk` (`main.tex:860-863`)**:
For `1 ≤ k ≤ n`, `symNorm W m ε (topKSymmetricNorm n k hk)` outputs a `(1 + ε)`-approximation to
the top-`k` norm on sliding windows of length `≤ m` with failure probability `≤ 1 / 3` using
`(n / k) · poly(1 / ε, log (m + n))` bits of space. -/
theorem cor_topk :
    ∃ C : ℝ, 0 < C ∧ ∀ {n k W m : ℕ} {ε : ℝ},
      2 ≤ n → (hk : 1 ≤ k) → k ≤ n → 1 ≤ m → 0 < ε →
      (symNorm W m ε (topKSymmetricNorm n k hk)).Solves (1 / 3)
        (fun s y ↦ topKSymmetricNorm n k hk (windowFreqVec W s) ≤ y ∧
          y ≤ (1 + ε) * topKSymmetricNorm n k hk (windowFreqVec W s)) m ∧
      ∃ b : ℕ,
        (symNorm W m ε (topKSymmetricNorm n k hk)).SpaceLE m b ∧
        (b : ℝ) ≤ C * ((n : ℝ) / (k : ℝ)) * (max 1 (1 / ε)) ^ 16 *
          (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by
  obtain ⟨C, hC, hsp⟩ := spaceLE_symNorm
  refine ⟨16 * C, by positivity, fun {n k W m ε} hn hk hkn hm hε ↦ ?_⟩
  refine ⟨solves_symNorm hn hm hε (topKSymmetricNorm n k hk), ?_⟩
  obtain ⟨b, hb_sp, hb_le⟩ := hsp (W := W) hn hm hε (topKSymmetricNorm n k hk)
  refine ⟨b, hb_sp, hb_le.trans ?_⟩
  have hmmc := mmc_topK_le hk hkn
  have hmmc2 : (mmc (topKSymmetricNorm n k hk)) ^ 2 ≤ 16 * ((n : ℝ) / (k : ℝ)) := by
    have h1 := pow_le_pow_left₀ (zero_le_one.trans (one_le_mmc _)) hmmc 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / (k : ℝ))] at h1
    linarith
  have hL_nn : 0 ≤ Real.log ((m : ℝ) + (n : ℝ)) :=
    Real.log_nonneg (by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
  calc C * (mmc (topKSymmetricNorm n k hk)) ^ 2 * (max 1 (1 / ε)) ^ 16 *
        (Real.log ((m : ℝ) + (n : ℝ))) ^ 9
      ≤ C * (16 * ((n : ℝ) / (k : ℝ))) * (max 1 (1 / ε)) ^ 16 *
          (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by gcongr
    _ = 16 * C * ((n : ℝ) / (k : ℝ)) * (max 1 (1 / ε)) ^ 16 *
          (Real.log ((m : ℝ) + (n : ℝ))) ^ 9 := by ring

end Papers.arxiv_2109_01635
