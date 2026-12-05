module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.UniformBinomial

/-!
# Rigidity Upper Bounds for Kronecker Products of Matrices of Uniform Size

This module proves Theorems 4.1 and 4.2 (and sharpens Alman's Theorem 1.2) of Bohdan Kivva,
*"Improved upper bounds for the rigidity of Kronecker products"* (`arXiv:2103.05631`), under
standard Lean axioms, with absolute constants independent of `d`, `ε`, `k`, and `F`.

## Main definitions

* `uniformKroneckerGamma`: explicit rank-reduction exponent
  $\gamma(d, \varepsilon) = \mathrm{uniformVMatrixGamma}(d, \varepsilon / 2) / 3$ for uniform-size
  Kronecker products (**Theorem 4.2**).

## Main results

* `rowColumnRigidity_vMatrixKroneckerUniform_le_uniformVMatrixGamma`,
  `rowColumnRigidity_vMatrixKroneckerUniform_le`,
  `rowColumnRigidity_vMatrixKroneckerUniform_le_half`: **Theorem 4.1** (`\label{thm:Gdnonrigid}`),
  giving absolute constants $c_1, c_2 > 0$ such that for all $d \ge 2$ and $0 < \varepsilon < 1$,
  $\gamma = \Theta\!\left(\frac{\varepsilon^2}{d \log d \log^2(e/\varepsilon)}\right)$ satisfies
  $R_{\mathbb{F}}^{rc}(G_{d,k}(X), \lfloor n^{1-\gamma} \rfloor) \le n^{\varepsilon/d}$ for all
  $k \ge 1$ and $X \in \mathbb{F}^{d \times k}$ ($n = d^k$).
* `rowColumnRigidity_uniformKronecker_le_uniformKroneckerGamma`,
  `rowColumnRigidity_uniformKronecker_le`, `rowColumnRigidity_uniformKronecker_le_half`,
  `rigidity_uniformKronecker_le_uniformKroneckerGamma`, `rigidity_uniformKronecker_le`,
  `rigidity_uniformKronecker_le_half`: **Theorem 4.2** (`\label{thm:equal-sizes}`), establishing
  $R_{\mathbb{F}}^{rc}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{\varepsilon}$ and
  $R_{\mathbb{F}}(\bigotimes_i M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{1+\varepsilon}$ for
  $k > 1/\gamma$ (sharpening Alman's **Theorem 1.2**, `\label{thm:Alman}`).
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators

/-! ### 1. Row–column rigidity of uniform-size V-matrices (Theorem 4.1) -/

section UniformVMatrixTheorem

/-- Concrete form of **Theorem 4.1 (`\label{thm:Gdnonrigid}`)**: for all $d \ge 2$,
$0 < \varepsilon < 1$, $k \ge 1$, and $X : \mathrm{Fin}\,k \to \mathrm{Fin}\,d \to \mathbb{F}$,
with $n = d^k$ and $\gamma = \mathrm{uniformVMatrixGamma}(d, \varepsilon) =
\frac{\varepsilon^2}{262144 \, d \log d \cdot \log^2(e / \varepsilon)}$,
$$R_{\mathbb{F}}^{rc}(G_{d,k}(X), \lfloor n^{1-\gamma} \rfloor) \le n^{\varepsilon/d}.$$ -/
theorem rowColumnRigidity_vMatrixKroneckerUniform_le_uniformVMatrixGamma
    {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Fin d → F) :
    let n : ℝ := (d : ℝ) ^ k
    (rowColumnRigidity (vMatrixKroneckerUniform d k X)
      ⌊n ^ (1 - uniformVMatrixGamma d ε)⌋₊ : ℝ) ≤ n ^ (ε / (d : ℝ)) := by
  intro n
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hn_pos : 0 < n := pow_pos hd_pos k
  have hn_ge1 : 1 ≤ n := one_le_pow₀ (by linarith)
  set δ : ℝ := uniformVMatrixDelta d ε
  have hδ_pos : 0 < δ := uniformVMatrixDelta_pos hd hε0 hε1
  have hδ_lt : δ < 1 / (d : ℝ) := uniformVMatrixDelta_lt_inv hd hε0 hε1
  have hδd_lt : δ * (d : ℝ) < 1 / 32 := uniformVMatrixDelta_mul_lt hd hε0 hε1
  have hfinish_score :
      ((highScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card +
        (lowScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card : ℝ) ≤
        n ^ (1 - uniformVMatrixGamma d ε) →
      (rowColumnRigidity (vMatrixKroneckerUniform d k X)
        ⌊n ^ (1 - uniformVMatrixGamma d ε)⌋₊ : ℝ) ≤ n ^ (ε / (d : ℝ)) := fun hsum ↦ by
    have hfl : (highScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card +
        (lowScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card ≤
        ⌊n ^ (1 - uniformVMatrixGamma d ε)⌋₊ := Nat.le_floor (by push_cast; exact hsum)
    have hrc : rowColumnRigidity (vMatrixKroneckerUniform d k X)
        ⌊n ^ (1 - uniformVMatrixGamma d ε)⌋₊ ≤
        max (maxColCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k))
          (maxRowCandidates (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)) := by
      rw [vMatrixKroneckerUniform_def]
      exact (rowColumnRigidity_anti _ hfl).trans
        (rowColumnRigidity_vMatrixKronecker_le (fun _ ↦ 1) (δ * k) X)
    exact (Nat.cast_le.mpr hrc).trans (by push_cast; exact maxCandidates_uniform_le hd hε0 hε1)
  by_cases h1 : 6 * Real.log 2 ≤ δ ^ 2 * (d : ℝ) * (k : ℝ)
  · -- Regime 1: large `δ² d k` via Bernstein tail bound
    refine hfinish_score ?_
    have hhigh := card_highScoreSet_uniform_le (k := k) hd hδ_pos hδ_lt
    have hlow := card_lowScoreSet_uniform_le (k := k) hd hδ_pos hδ_lt
    have h2exp : 2 * Real.exp ((Real.log d - δ ^ 2 * d / 3) * k) =
        (d : ℝ) ^ k * Real.exp (-(δ ^ 2 * (d : ℝ) * (k : ℝ) / 3 - Real.log 2)) := by
      have hdk : (d : ℝ) ^ k = Real.exp (Real.log d * k) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos]
      have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      rw [hdk, ← Real.exp_add]
      conv_lhs => rw [h2, ← Real.exp_add]
      congr 1; ring
    refine (by linarith : _ ≤ 2 * Real.exp ((Real.log d - δ ^ 2 * d / 3) * k)).trans
      (h2exp.trans_le (mul_exp_neg_le_rpow_one_sub_gamma hd hε0 hε1 ?_))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  · push Not at h1
    by_cases h2 : 2 ≤ δ ^ 2 * (d : ℝ) * (k : ℝ)
    · -- Regime 2: `2 ≤ δ² d k < 6 log 2` via Chebyshev inequality
      refine hfinish_score ?_
      rw [card_scoreSets_sum_eq_sdiff hd hδ_pos hk]
      set Mid := (Finset.range (k + 1)).filter fun j : ℕ ↦ |(j : ℝ) - (k : ℝ) / (d : ℝ)| < δ * k
      set T'' : ℝ := Real.sqrt ((3 / 2) * (k : ℝ) / (d : ℝ))
      have hT''_pos : 0 < T'' := Real.sqrt_pos.mpr (by positivity)
      have hT''_lt : T'' < δ * (k : ℝ) := by
        have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
        rw [← Real.sqrt_sq (by positivity : 0 ≤ δ * (k : ℝ))]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rw [div_lt_iff₀ hd_pos]
        have : 2 * (k : ℝ) ≤ (δ * (k : ℝ)) ^ 2 * (d : ℝ) := by
          have := mul_le_mul_of_nonneg_right h2 hk_pos.le
          linarith [show δ ^ 2 * (d : ℝ) * (k : ℝ) * (k : ℝ) = (δ * (k : ℝ)) ^ 2 * (d : ℝ) by ring]
        linarith
      have hMid_ge : (1 / 3) * (d : ℝ) ^ k ≤ ∑ j ∈ Mid, (binomCount d k j : ℝ) := by
        have hch := sum_binomCount_chebyshev_ge (k := k) hd hT''_pos
        have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
        have hcoef : 1 - (k : ℝ) / ((d : ℝ) * T'' ^ 2) = 1 / 3 := by
          dsimp only [T'']; rw [Real.sq_sqrt (by positivity)]
          field_simp [hd_pos.ne', hk_pos.ne']; ring
        rw [hcoef] at hch
        exact hch.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hj).1, lt_of_le_of_lt (Finset.mem_filter.mp hj).2 hT''_lt⟩)
          fun _ _ _ ↦ Nat.cast_nonneg _)
      have hlog2_lt1 : Real.log 2 < 1 :=
        (Real.log_lt_iff_lt_exp (by norm_num)).mpr
          (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
      have hdk_pos : 0 < (d : ℝ) ^ k := pow_pos hd_pos k
      refine (by linarith : _ ≤ (d : ℝ) ^ k * (1 - 1 / 3)).trans
        (mul_one_sub_le_rpow_one_sub_gamma hd hε0 hε1 (by linarith))
    · push Not at h2
      by_cases h3 : δ * (k : ℝ) < 5
      · -- Regime 3: `δ k < 5` via binomial mode split (`maxRowColSupport ≤ 1`)
        set m₀ : ℕ := (k + 1) / d
        set p : ℝ := (1 / 8) * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ)))
        have hmode := mode_prob_lower_bound hd hk
        have hp_ge : δ ^ 2 * (d : ℝ) * (k : ℝ) / 256 ≤ p := by
          dsimp only [p]
          have hsq : (δ ^ 2 * (d : ℝ) * (k : ℝ)) ^ 2 * (((k : ℝ) + (d : ℝ)) / (d : ℝ)) ≤
            16 ^ 2 := by
            have hid : (δ ^ 2 * (d : ℝ) * (k : ℝ)) ^ 2 * (((k : ℝ) + (d : ℝ)) / (d : ℝ)) =
                (δ * (k : ℝ)) ^ 3 * (δ * (d : ℝ)) + (δ * (k : ℝ)) ^ 2 * (δ * (d : ℝ)) ^ 2 := by
              field_simp [hd_pos.ne']
            have hdk3 : (δ * (k : ℝ)) ^ 3 ≤ 125 :=
              (pow_le_pow_left₀ (by positivity) h3.le 3).trans_eq (by norm_num)
            have hdk2 : (δ * (k : ℝ)) ^ 2 ≤ 25 := by nlinarith [show 0 < δ * k by positivity]
            have hdd2 : (δ * (d : ℝ)) ^ 2 ≤ 1 := by nlinarith [show 0 < δ * d by positivity]
            rw [hid]; nlinarith [show 0 ≤ (δ * (k : ℝ)) ^ 3 by positivity,
              show 0 ≤ (δ * (k : ℝ)) ^ 2 by positivity, show 0 < δ * d by positivity]
          have hsqrt_le : δ ^ 2 * (d : ℝ) * (k : ℝ) ≤
              16 * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))) := by
            have hdiv : (δ ^ 2 * (d : ℝ) * (k : ℝ)) ^ 2 ≤
                16 ^ 2 * ((d : ℝ) / ((k : ℝ) + (d : ℝ))) := by
              have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
              rw [mul_div_assoc', le_div_iff₀ (by positivity)]
              have := (div_le_iff₀ hd_pos).mp
                (show (δ ^ 2 * (d : ℝ) * (k : ℝ)) ^ 2 * ((k : ℝ) + (d : ℝ)) / (d : ℝ) ≤ 16 ^ 2 by
                  simpa [mul_div_assoc] using hsq)
              linarith
            have h16 : 16 * Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))) =
                Real.sqrt (16 ^ 2 * ((d : ℝ) / ((k : ℝ) + (d : ℝ)))) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
            rw [h16, ← Real.sqrt_sq (by positivity : 0 ≤ δ ^ 2 * (d : ℝ) * (k : ℝ))]
            exact Real.sqrt_le_sqrt hdiv
          have hnn : 0 ≤ Real.sqrt ((d : ℝ) / ((k : ℝ) + (d : ℝ))) := Real.sqrt_nonneg _
          linarith
        have hfl : d ^ k - binomCount d k m₀ ≤ ⌊n ^ (1 - uniformVMatrixGamma d ε)⌋₊ := by
          refine Nat.le_floor ?_
          have hbm_le : binomCount d k m₀ ≤ d ^ k := by
            have hmem : m₀ ∈ Finset.range (k + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by nlinarith)))
            have hr : (binomCount d k m₀ : ℝ) ≤ (d : ℝ) ^ k :=
              (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hmem).trans_eq
                (sum_binomCount_eq d k hd)
            exact_mod_cast hr
          rw [Nat.cast_sub hbm_le, Nat.cast_pow]
          have hmode' : p * (d : ℝ) ^ k ≤ (binomCount d k m₀ : ℝ) := hmode
          have hsub : (d : ℝ) ^ k - (binomCount d k m₀ : ℝ) ≤ (d : ℝ) ^ k * (1 - p) := by
            linarith [show (d : ℝ) ^ k * (1 - p) = (d : ℝ) ^ k - p * (d : ℝ) ^ k by ring]
          exact hsub.trans (mul_one_sub_le_rpow_one_sub_gamma hd hε0 hε1 hp_ge)
        have hrc1 : rowColumnRigidity (vMatrixKroneckerUniform d k X)
            ⌊n ^ (1 - uniformVMatrixGamma d ε)⌋₊ ≤ 1 :=
          (rowColumnRigidity_anti _ hfl).trans
            (rowColumnRigidity_vMatrixKroneckerUniform_mode_le hd m₀ X)
        exact (show (_ : ℝ) ≤ 1 by exact_mod_cast hrc1).trans
          (Real.one_le_rpow hn_ge1 (by positivity))
      · -- Regime 4: `5 ≤ δ k` and `δ² d k < 2` via Chebyshev + unimodality
        push Not at h3
        refine hfinish_score ?_
        rw [card_scoreSets_sum_eq_sdiff hd hδ_pos hk]
        have hmid := mid_prob_lower_bound_of_intermediate hd hk hδ_pos h3 h2
        exact (by linarith :
          _ ≤ (d : ℝ) ^ k * (1 - δ ^ 2 * (d : ℝ) * (k : ℝ) / 256)).trans
          (mul_one_sub_le_rpow_one_sub_gamma hd hε0 hε1 le_rfl)

/-- **Theorem 4.1 (`\label{thm:Gdnonrigid}`)**: there exist absolute constants $c_1, c_2 > 0$ such
that for every field $\mathbb{F}$, every $d \ge 2$, and every $0 < \varepsilon < 1$, there exists
$\gamma > 0$ with
$$c_1 \cdot \frac{\varepsilon^2}{d \log d \cdot \log^2(e / \varepsilon)} \le \gamma \le
  c_2 \cdot \frac{\varepsilon^2}{d \log d \cdot \log^2(e / \varepsilon)}$$
such that for all $k \ge 1$ and $X : \mathrm{Fin}\,k \to \mathrm{Fin}\,d \to \mathbb{F}$, letting
$n = d^k$,
$$R_{\mathbb{F}}^{rc}(G_{d,k}(X), \lfloor n^{1-\gamma} \rfloor) \le n^{\varepsilon/d}.$$ -/
theorem rowColumnRigidity_vMatrixKroneckerUniform_le {F : Type*} [Field F] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ, 0 < γ ∧
          c₁ * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) ≤ γ ∧
          γ ≤ c₂ * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) ∧
          ∀ {k : ℕ}, 1 ≤ k → ∀ (X : Fin k → Fin d → F),
            let n : ℝ := (d : ℝ) ^ k
            (rowColumnRigidity (vMatrixKroneckerUniform d k X) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤
              n ^ (ε / (d : ℝ)) :=
  ⟨1 / 262144, 1 / 262144, by norm_num, by norm_num, fun {d} hd {ε} hε0 hε1 ↦
    ⟨uniformVMatrixGamma d ε, uniformVMatrixGamma_pos hd hε0 hε1,
      (uniformVMatrixGamma_eq d ε).ge, (uniformVMatrixGamma_eq d ε).le,
      fun {_} hk X ↦
        rowColumnRigidity_vMatrixKroneckerUniform_le_uniformVMatrixGamma hd hε0 hε1 hk X⟩⟩

/-- **Theorem 4.1 (`\label{thm:Gdnonrigid}`, literal `log²(1/ε)` form for `0 < ε ≤ 1 / 2`)**: gives
absolute constants $c_1, c_2 > 0$ independent of $d, \varepsilon, k, \mathbb{F}$ such that
$\gamma = \Theta\!\left(\frac{1}{d \log d} \cdot
\frac{\varepsilon^2}{\log^2(1/\varepsilon)}\right)$. -/
theorem rowColumnRigidity_vMatrixKroneckerUniform_le_half {F : Type*} [Field F] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ γ : ℝ, 0 < γ ∧
          c₁ * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2)) ≤ γ ∧
          γ ≤ c₂ * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2)) ∧
          ∀ {k : ℕ}, 1 ≤ k → ∀ (X : Fin k → Fin d → F),
            let n : ℝ := (d : ℝ) ^ k
            (rowColumnRigidity (vMatrixKroneckerUniform d k X) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤
              n ^ (ε / (d : ℝ)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hthm⟩ := rowColumnRigidity_vMatrixKroneckerUniform_le (F := F)
  refine ⟨c₁ / 9, c₂, by positivity, hc₂, fun {d} hd {ε} hε0 hε_half ↦ ?_⟩
  have hε1 : ε < 1 := by linarith
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hL_inv_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hL_le3 := log_exp_one_div_le_three_mul_log_inv hε0 hε_half
  have hL_ge1 : Real.log (1 / ε) ≤ Real.log (Real.exp 1 / ε) :=
    Real.log_le_log (one_div_pos.mpr hε0)
      (div_le_div_of_nonneg_right (Real.one_le_exp zero_le_one) hε0.le)
  have hL_pos : 0 < Real.log (Real.exp 1 / ε) := lt_of_lt_of_le hL_inv_pos hL_ge1
  obtain ⟨γ, hγ, hlow, hhigh, hmain⟩ := hthm hd hε0 hε1
  refine ⟨γ, hγ, ?_, ?_, hmain⟩
  · refine le_trans ?_ hlow
    have hsq : Real.log (Real.exp 1 / ε) ^ 2 ≤ 9 * Real.log (1 / ε) ^ 2 := by nlinarith
    have hden : (d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2 ≤
        9 * ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2) := by
      nlinarith [mul_pos hd_pos hlogd]
    rw [show (c₁ / 9) * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2)) =
      c₁ * (ε ^ 2 / (9 * ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2))) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) hden)
      hc₁.le
  · refine hhigh.trans (mul_le_mul_of_nonneg_left ?_ hc₂.le)
    have hsq : Real.log (1 / ε) ^ 2 ≤ Real.log (Real.exp 1 / ε) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
      (by nlinarith [mul_pos hd_pos hlogd])

end UniformVMatrixTheorem

/-! ### 2. Rigidity of Kronecker products of uniform-size matrices (Theorem 4.2 & Theorem 1.2) -/

section UniformKroneckerTheorem

/-- Explicit rank-reduction exponent $\gamma(d, \varepsilon) = \gamma'(d, \varepsilon / 2) / 3$
for Kronecker products of $d \times d$ matrices in Theorem 4.2. -/
noncomputable def uniformKroneckerGamma (d : ℕ) (ε : ℝ) : ℝ :=
  uniformVMatrixGamma d (ε / 2) / 3

/-- Positivity of `uniformKroneckerGamma d ε` for `d ≥ 2` and `0 < ε < 1`. -/
theorem uniformKroneckerGamma_pos {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < uniformKroneckerGamma d ε :=
  div_pos (uniformVMatrixGamma_pos hd (by linarith) (by linarith)) (by norm_num)

/-- Concrete row–column rigidity bound in **Theorem 4.2 (`\label{thm:equal-sizes}`)**: for
$d \ge 2$, $0 < \varepsilon < 1$, $\gamma = \mathrm{uniformKroneckerGamma}(d, \varepsilon)$, and
$k > 1/\gamma$, any $M_0, \dots, M_{k-1} \in \mathbb{F}^{d \times d}$ satisfy
$R_{\mathbb{F}}^{rc}(\bigotimes_{i=0}^{k-1} M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{\varepsilon}$
($n = d^k$). -/
theorem rowColumnRigidity_uniformKronecker_le_uniformKroneckerGamma
    {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : 1 / uniformKroneckerGamma d ε < (k : ℝ))
    (M : Fin k → Matrix (Fin d) (Fin d) F) :
    let n : ℝ := (d : ℝ) ^ k
    (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - uniformKroneckerGamma d ε)⌋₊ : ℝ) ≤ n ^ ε := by
  intro n
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  set γ : ℝ := uniformKroneckerGamma d ε
  set γ' : ℝ := uniformVMatrixGamma d (ε / 2)
  have hγ_pos : 0 < γ := uniformKroneckerGamma_pos hd hε0 hε1
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_trans (one_div_pos.mpr hγ_pos) hk))
  have hn_pos : 0 < n := pow_pos hd_pos k
  have hn_ge1 : 1 ≤ n := one_le_pow₀ (by linarith)
  have hred := rowColumnRigidity_uniformKronecker_le_vMatrix hd M ⌊n ^ (1 - γ')⌋₊
    ⌊n ^ ((ε / 2) / (d : ℝ))⌋₊ fun X ↦ Nat.le_floor
      (rowColumnRigidity_vMatrixKroneckerUniform_le_uniformVMatrixGamma hd
        (by linarith) (by linarith) hk1 X)
  have hrank_le : (2 * d - 2) * ⌊n ^ (1 - γ')⌋₊ ≤ ⌊n ^ (1 - γ)⌋₊ := by
    refine Nat.le_floor ?_
    have h2d_le : ((2 * d - 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.sub_le (2 * d) 2
    have hfl_le : (⌊n ^ (1 - γ')⌋₊ : ℝ) ≤ n ^ (1 - γ') :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hγ'_eq : γ' = 3 * γ := by dsimp only [γ, uniformKroneckerGamma, γ']; ring
    have hsplit : n ^ (1 - γ') = (d : ℝ) ^ (-2 * γ * (k : ℝ)) * n ^ (1 - γ) := by
      dsimp only [n]
      rw [← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hd_pos.le,
        ← Real.rpow_add hd_pos, hγ'_eq]
      congr 1; ring
    have hpow_le : (d : ℝ) ^ (-2 * γ * (k : ℝ)) ≤ (d : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [(div_lt_iff₀ hγ_pos).mp hk])
    have h2d_pow : 2 * (d : ℝ) * (d : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      have hneg2 : (d : ℝ) ^ (-2 : ℝ) = 1 / (d : ℝ) ^ 2 := by
        rw [Real.rpow_neg hd_pos.le, inv_eq_one_div]; norm_num
      rw [hneg2, mul_one_div, div_le_iff₀ (sq_pos_of_pos hd_pos)]; nlinarith
    calc (((2 * d - 2) * ⌊n ^ (1 - γ')⌋₊ : ℕ) : ℝ)
        = ((2 * d - 2 : ℕ) : ℝ) * (⌊n ^ (1 - γ')⌋₊ : ℝ) := Nat.cast_mul _ _
      _ ≤ (2 * (d : ℝ)) * n ^ (1 - γ') :=
          mul_le_mul h2d_le hfl_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (d : ℝ) * (d : ℝ) ^ (-2 * γ * (k : ℝ))) * n ^ (1 - γ) := by rw [hsplit]; ring
      _ ≤ 1 * n ^ (1 - γ) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans h2d_pow)
          (Real.rpow_nonneg hn_pos.le _)
      _ = n ^ (1 - γ) := one_mul _
  have hrc_nat := (rowColumnRigidity_anti (piKronecker M) hrank_le).trans hred
  calc (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ)
      ≤ (⌊n ^ ((ε / 2) / (d : ℝ))⌋₊ : ℝ) ^ (2 * d - 2) := by exact_mod_cast hrc_nat
    _ ≤ (n ^ ((ε / 2) / (d : ℝ))) ^ (2 * d - 2) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hn_pos.le _)) _
    _ = n ^ (((ε / 2) / (d : ℝ)) * ((2 * d - 2 : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ _).symm.trans (Real.rpow_mul hn_pos.le _ _).symm
    _ ≤ n ^ ε := by
        refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
        have h2d_le : ((2 * d - 2 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.sub_le (2 * d) 2
        exact (mul_le_mul_of_nonneg_left h2d_le (by positivity)).trans_eq
          (by field_simp [hd_pos.ne'])

private lemma uniformKroneckerGamma_ge {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 / 12582912) * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) ≤
      uniformKroneckerGamma d ε := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hL : 1 < Real.log (Real.exp 1 / ε) := one_lt_log_exp_one_div hε0 hε1
  have hL2 : Real.log (Real.exp 1 / (ε / 2)) ≤ 2 * Real.log (Real.exp 1 / ε) := by
    have hrw : Real.exp 1 / (ε / 2) = 2 * (Real.exp 1 / ε) := by ring
    rw [hrw, Real.log_mul (by norm_num) (by positivity)]
    have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    linarith
  have hL2_pos : 0 < Real.log (Real.exp 1 / (ε / 2)) :=
    zero_lt_one.trans (one_lt_log_exp_one_div (by linarith) (by linarith))
  have hsq : Real.log (Real.exp 1 / (ε / 2)) ^ 2 ≤ 4 * Real.log (Real.exp 1 / ε) ^ 2 := by
    nlinarith
  rw [uniformKroneckerGamma, uniformVMatrixGamma_eq]
  rw [show (1 / 262144) * ((ε / 2) ^ 2 /
      ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / (ε / 2)) ^ 2)) / 3 =
    ε ^ 2 / (3145728 * ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / (ε / 2)) ^ 2)) by ring,
    show (1 / 12582912) * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) =
    ε ^ 2 / (12582912 * ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) by ring]
  refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
  nlinarith [mul_pos hd_pos hlogd]

/-- **Theorem 4.2 (`\label{thm:equal-sizes}`, row–column rigidity)**: there exists an absolute
constant $c > 0$ such that for every field $\mathbb{F}$, every $d \ge 2$, and every
$0 < \varepsilon < 1$, there exists
$$\gamma \ge c \cdot \frac{\varepsilon^2}{d \log d \cdot \log^2(e / \varepsilon)}$$
such that for all $k > 1/\gamma$ and $M : \mathrm{Fin}\,k \to \mathrm{Matrix}\,(\mathrm{Fin}\,d)\,
(\mathrm{Fin}\,d)\,\mathbb{F}$, letting $n = d^k$,
$R_{\mathbb{F}}^{rc}(\bigotimes_{i=0}^{k-1} M_i,
  \lfloor n^{1-\gamma} \rfloor) \le n^{\varepsilon}$. -/
theorem rowColumnRigidity_uniformKronecker_le {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ, 0 < γ ∧
          c * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) ≤ γ ∧
          ∀ {k : ℕ}, 1 / γ < (k : ℝ) → ∀ (M : Fin k → Matrix (Fin d) (Fin d) F),
            let n : ℝ := (d : ℝ) ^ k
            (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε :=
  ⟨1 / 12582912, by norm_num, fun {d} hd {ε} hε0 hε1 ↦
    ⟨uniformKroneckerGamma d ε, uniformKroneckerGamma_pos hd hε0 hε1,
      uniformKroneckerGamma_ge hd hε0 hε1,
      fun {_} hk M ↦
        rowColumnRigidity_uniformKronecker_le_uniformKroneckerGamma hd hε0 hε1 hk M⟩⟩

/-- **Theorem 4.2 (`\label{thm:equal-sizes}`, row–column rigidity for `0 < ε ≤ 1 / 2`)**: gives an
absolute constant $c > 0$ with literal $\gamma \ge c \frac{1}{d \log d} \cdot
\frac{\varepsilon^2}{\log^2(1/\varepsilon)}$ lower bound. -/
theorem rowColumnRigidity_uniformKronecker_le_half {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ γ : ℝ, 0 < γ ∧
          c * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2)) ≤ γ ∧
          ∀ {k : ℕ}, 1 / γ < (k : ℝ) → ∀ (M : Fin k → Matrix (Fin d) (Fin d) F),
            let n : ℝ := (d : ℝ) ^ k
            (rowColumnRigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ ε := by
  obtain ⟨c, hc, hthm⟩ := rowColumnRigidity_uniformKronecker_le (F := F)
  refine ⟨c / 9, by positivity, fun {d} hd {ε} hε0 hε_half ↦ ?_⟩
  obtain ⟨γ, hγ, hlow, hmain⟩ := hthm hd hε0 (by linarith)
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hL_inv_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hL_le3 := log_exp_one_div_le_three_mul_log_inv hε0 hε_half
  have hL_pos : 0 < Real.log (Real.exp 1 / ε) :=
    zero_lt_one.trans (one_lt_log_exp_one_div hε0 (by linarith))
  refine ⟨γ, hγ, le_trans ?_ hlow, hmain⟩
  rw [show (c / 9) * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2)) =
    c * (ε ^ 2 / (9 * ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2))) by ring]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_)
    hc.le
  have hsq : Real.log (Real.exp 1 / ε) ^ 2 ≤ 9 * Real.log (1 / ε) ^ 2 := by nlinarith
  nlinarith [mul_pos hd_pos hlogd]

private lemma rigidity_piKronecker_le_of_rowColumnRigidity_le
    {F : Type*} [Field F] {d k r : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (M : Fin k → Matrix (Fin d) (Fin d) F)
    (hrc : (rowColumnRigidity (piKronecker M) r : ℝ) ≤ ((d : ℝ) ^ k) ^ ε) :
    (rigidity (piKronecker M) r : ℝ) ≤ ((d : ℝ) ^ k) ^ (1 + ε) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (d : ℝ) ^ k := pow_pos hd_pos k
  have hcard : (Fintype.card (TupleIndex fun _ : Fin k ↦ d) : ℝ) = (d : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  calc (rigidity (piKronecker M) r : ℝ)
      ≤ (Fintype.card (TupleIndex fun _ : Fin k ↦ d) : ℝ) *
          (rowColumnRigidity (piKronecker M) r : ℝ) := by
        exact_mod_cast rigidity_le_card_mul_rowColumnRigidity (piKronecker M) r
    _ ≤ (d : ℝ) ^ k * ((d : ℝ) ^ k) ^ ε := by
        rw [hcard]; exact mul_le_mul_of_nonneg_left hrc hn_pos.le
    _ = ((d : ℝ) ^ k) ^ (1 + ε) := by rw [Real.rpow_add hn_pos, Real.rpow_one]

/-- Concrete Valiant rigidity bound in **Theorem 4.2 (`\label{thm:equal-sizes}`)**:
$R_{\mathbb{F}}(\bigotimes_{i=0}^{k-1} M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{1+\varepsilon}$. -/
theorem rigidity_uniformKronecker_le_uniformKroneckerGamma
    {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {k : ℕ} (hk : 1 / uniformKroneckerGamma d ε < (k : ℝ))
    (M : Fin k → Matrix (Fin d) (Fin d) F) :
    let n : ℝ := (d : ℝ) ^ k
    (rigidity (piKronecker M) ⌊n ^ (1 - uniformKroneckerGamma d ε)⌋₊ : ℝ) ≤ n ^ (1 + ε) :=
  rigidity_piKronecker_le_of_rowColumnRigidity_le hd M
    (rowColumnRigidity_uniformKronecker_le_uniformKroneckerGamma hd hε0 hε1 hk M)

/-- **Theorem 4.2 (`\label{thm:equal-sizes}`, Valiant matrix rigidity; strictly strengthens Alman's
Theorem 1.2, `\label{thm:Alman}`)**: there exists an absolute constant $c > 0$ such that for every
field $\mathbb{F}$, every $d \ge 2$, and every $0 < \varepsilon < 1$, there exists
$$\gamma \ge c \cdot \frac{\varepsilon^2}{d \log d \cdot \log^2(e / \varepsilon)}$$
such that for all $k > 1/\gamma$ and $M : \mathrm{Fin}\,k \to \mathrm{Matrix}\,(\mathrm{Fin}\,d)\,
(\mathrm{Fin}\,d)\,\mathbb{F}$, letting $n = d^k$,
$R_{\mathbb{F}}(\bigotimes_{i=0}^{k-1} M_i, \lfloor n^{1-\gamma} \rfloor) \le n^{1+\varepsilon}$. -/
theorem rigidity_uniformKronecker_le {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ γ : ℝ, 0 < γ ∧
          c * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (Real.exp 1 / ε) ^ 2)) ≤ γ ∧
          ∀ {k : ℕ}, 1 / γ < (k : ℝ) → ∀ (M : Fin k → Matrix (Fin d) (Fin d) F),
            let n : ℝ := (d : ℝ) ^ k
            (rigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ (1 + ε) := by
  obtain ⟨c, hc, hrc⟩ := rowColumnRigidity_uniformKronecker_le (F := F)
  refine ⟨c, hc, fun {d} hd {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨γ, hγ, hlow, hbound⟩ := hrc hd hε0 hε1
  exact ⟨γ, hγ, hlow, fun {_} hk M ↦
    rigidity_piKronecker_le_of_rowColumnRigidity_le hd M (hbound hk M)⟩

/-- **Theorem 4.2 (`\label{thm:equal-sizes}`, Valiant rigidity for `0 < ε ≤ 1 / 2`)**: gives an
absolute constant $c > 0$ with literal $\gamma \ge c \frac{1}{d \log d} \cdot
\frac{\varepsilon^2}{\log^2(1/\varepsilon)}$ lower bound. -/
theorem rigidity_uniformKronecker_le_half {F : Type*} [Field F] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ∃ γ : ℝ, 0 < γ ∧
          c * (ε ^ 2 / ((d : ℝ) * Real.log d * Real.log (1 / ε) ^ 2)) ≤ γ ∧
          ∀ {k : ℕ}, 1 / γ < (k : ℝ) → ∀ (M : Fin k → Matrix (Fin d) (Fin d) F),
            let n : ℝ := (d : ℝ) ^ k
            (rigidity (piKronecker M) ⌊n ^ (1 - γ)⌋₊ : ℝ) ≤ n ^ (1 + ε) := by
  obtain ⟨c, hc, hrc⟩ := rowColumnRigidity_uniformKronecker_le_half (F := F)
  refine ⟨c, hc, fun {d} hd {ε} hε0 hεh ↦ ?_⟩
  obtain ⟨γ, hγ, hlow, hbound⟩ := hrc hd hε0 hεh
  exact ⟨γ, hγ, hlow, fun {_} hk M ↦
    rigidity_piKronecker_le_of_rowColumnRigidity_le hd M (hbound hk M)⟩

end UniformKroneckerTheorem

end Papers.arxiv_2103_05631
